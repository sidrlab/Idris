// SPDX-License-Identifier: MPL-2.0
//! The key store on Android: files encrypted with keys of the Android Keystore
//! (docs/specs/signer.md, «Где лежит seed»).

use std::fs::{self, File};
use std::io::{self, ErrorKind, Write};
use std::path::PathBuf;

use idris_core::Digest;
use jni::errors::{Error, Result as JniResult};
use jni::objects::{JByteArray, JObject};
use jni::{JNIEnv, JavaVM};
use zeroize::Zeroizing;

use crate::key::hex;
use crate::{KeyStore, Seed, Unavailable};

const KEYSTORE: &str = "AndroidKeyStore";
const BUILDER: &str = "android/security/keystore/KeyGenParameterSpec$Builder";
/// The constants of `KeyProperties` and `Cipher`.
const PURPOSE_ENCRYPT_DECRYPT: i32 = 1 | 2;
const ENCRYPT_MODE: i32 = 1;
const DECRYPT_MODE: i32 = 2;

/// The nonce of GCM, which the Keystore chooses.
const NONCE: usize = 12;
const TAG_BITS: i32 = 128;
/// The encrypted seed and the tag.
const SEALED: usize = 32 + 16;

/// The Android Keystore. A seed is a file in `noBackupFilesDir`, encrypted with a key of
/// AES-256-GCM of its own, which the Keystore does not give out. Both have the name
/// `release-key-` and the key_id in hex, and both are removed with the seed.
///
/// It asks the user for nothing. [`Unavailable`]: the Keystore refuses for another reason than
/// a wrong tag, even if it will always refuse, or the file cannot be read or written.
pub struct AndroidKeys {
    vm: JavaVM,
    dir: PathBuf,
}

impl AndroidKeys {
    /// `context` is a `Context` of the app, for instance its activity.
    pub fn new(env: &mut JNIEnv, context: &JObject) -> Result<AndroidKeys, Unavailable> {
        let vm = env.get_java_vm().map_err(|_| Unavailable)?;
        let dir: String = in_frame(env, |env| {
            let dir = env.call_method(context, "getNoBackupFilesDir", "()Ljava/io/File;", &[]);
            let path = env.call_method(dir?.l()?, "getPath", "()Ljava/lang/String;", &[]);
            let path = path?.l()?.into();
            Ok(env.get_string(&path)?.into())
        })?;
        let dir = PathBuf::from(dir);
        Ok(AndroidKeys { vm, dir })
    }

    /// The answer of `f`, on any thread.
    fn java<T>(&self, f: impl FnOnce(&mut JNIEnv) -> JniResult<T>) -> Result<T, Unavailable> {
        let mut env = self.vm.attach_current_thread().map_err(|_| Unavailable)?;
        in_frame(&mut env, f)
    }

    /// The file is on the disk when this returns: the public key goes to the database next.
    fn write(&self, name: &str, content: &[u8]) -> io::Result<()> {
        let mut file = File::create(self.dir.join(name))?;
        file.write_all(content)?;
        file.sync_all()?;
        File::open(&self.dir)?.sync_all()
    }
}

impl KeyStore for AndroidKeys {
    fn put(&self, key_id: &Digest, seed: &Seed) -> Result<(), Unavailable> {
        let name = name(key_id);
        let content = self.java(|env| {
            let key = new_key(env, &name)?;
            let cipher = cipher(env)?;
            let init = "(ILjava/security/Key;)V";
            env.call_method(&cipher, "init", init, &[ENCRYPT_MODE.into(), (&key).into()])?;
            let seed = env.byte_array_from_slice(seed.as_bytes())?;
            let sealed = env.call_method(&cipher, "doFinal", "([B)[B", &[(&seed).into()])?;
            let nonce = env.call_method(&cipher, "getIV", "()[B", &[])?;
            let mut content = env.convert_byte_array(JByteArray::from(nonce.l()?))?;
            content.extend(env.convert_byte_array(JByteArray::from(sealed.l()?))?);
            Ok(content)
        })?;
        self.write(&name, &content).map_err(|_| Unavailable)
    }

    fn get(&self, key_id: &Digest) -> Result<Option<Seed>, Unavailable> {
        let name = name(key_id);
        let content = match fs::read(self.dir.join(&name)) {
            Ok(content) => content,
            Err(e) if e.kind() == ErrorKind::NotFound => return Ok(None),
            Err(_) => return Err(Unavailable),
        };
        let Some((nonce, sealed)) = content.split_first_chunk::<NONCE>() else {
            return Ok(None);
        };
        // The Keystore answers a wrong length with another error than a wrong tag.
        if sealed.len() != SEALED {
            return Ok(None);
        }
        self.java(|env| {
            let get = "(Ljava/lang/String;[C)Ljava/security/Key;";
            let (keystore, name) = (keystore(env)?, env.new_string(&name)?);
            let password = JObject::null();
            let key = env.call_method(
                keystore,
                "getKey",
                get,
                &[(&name).into(), (&password).into()],
            );
            let key = key?.l()?;
            if key.is_null() {
                return Ok(None);
            }
            let nonce = env.byte_array_from_slice(nonce)?;
            let spec = "javax/crypto/spec/GCMParameterSpec";
            let spec = env.new_object(spec, "(I[B)V", &[TAG_BITS.into(), (&nonce).into()])?;
            let cipher = cipher(env)?;
            let init = "(ILjava/security/Key;Ljava/security/spec/AlgorithmParameterSpec;)V";
            let mode = DECRYPT_MODE.into();
            env.call_method(
                &cipher,
                "init",
                init,
                &[mode, (&key).into(), (&spec).into()],
            )?;
            let sealed = env.byte_array_from_slice(sealed)?;
            let seed = match env.call_method(&cipher, "doFinal", "([B)[B", &[(&sealed).into()]) {
                Err(Error::JavaException) if is_wrong_tag(env)? => return Ok(None),
                seed => seed?.l()?,
            };
            let seed = Zeroizing::new(env.convert_byte_array(JByteArray::from(seed))?);
            Ok(Seed::from_slice(&seed))
        })
    }

    /// The key first: without it the file is worth nothing.
    fn delete(&self, key_id: &Digest) -> Result<(), Unavailable> {
        let name = name(key_id);
        self.java(|env| {
            let (keystore, name) = (keystore(env)?, env.new_string(&name)?);
            env.call_method(
                keystore,
                "deleteEntry",
                "(Ljava/lang/String;)V",
                &[(&name).into()],
            )?;
            Ok(())
        })?;
        match fs::remove_file(self.dir.join(&name)) {
            Err(e) if e.kind() != ErrorKind::NotFound => Err(Unavailable),
            _ => Ok(()),
        }
    }
}

/// With another name the seeds that are kept already would be lost.
fn name(key_id: &Digest) -> String {
    format!("release-key-{}", hex(key_id))
}

/// The answer of `f`. What it has taken from Java is freed, and its exception is cleared: the
/// next call with an exception in the thread would end the app.
fn in_frame<T>(
    env: &mut JNIEnv,
    f: impl FnOnce(&mut JNIEnv) -> JniResult<T>,
) -> Result<T, Unavailable> {
    let answer = env.with_local_frame(32, f);
    if answer.is_err() {
        let _ = env.exception_clear();
    }
    answer.map_err(|_| Unavailable)
}

/// `KeyStore.getInstance("AndroidKeyStore")`, loaded.
fn keystore<'l>(env: &mut JNIEnv<'l>) -> JniResult<JObject<'l>> {
    let class = "java/security/KeyStore";
    let provider = env.new_string(KEYSTORE)?;
    let get = "(Ljava/lang/String;)Ljava/security/KeyStore;";
    let keystore = env.call_static_method(class, "getInstance", get, &[(&provider).into()]);
    let keystore = keystore?.l()?;
    let load = "(Ljava/security/KeyStore$LoadStoreParameter;)V";
    env.call_method(&keystore, "load", load, &[(&JObject::null()).into()])?;
    Ok(keystore)
}

/// A new key of AES-256-GCM in the Keystore, in place of the one of this name.
fn new_key<'l>(env: &mut JNIEnv<'l>, name: &str) -> JniResult<JObject<'l>> {
    let name = env.new_string(name)?;
    let purposes = PURPOSE_ENCRYPT_DECRYPT.into();
    let builder = env.new_object(
        BUILDER,
        "(Ljava/lang/String;I)V",
        &[(&name).into(), purposes],
    )?;
    let set = format!("([Ljava/lang/String;)L{BUILDER};");
    for (method, value) in [
        ("setBlockModes", "GCM"),
        ("setEncryptionPaddings", "NoPadding"),
    ] {
        let value = env.new_string(value)?;
        let values = env.new_object_array(1, "java/lang/String", value)?;
        env.call_method(&builder, method, &set, &[(&values).into()])?;
    }
    let size = format!("(I)L{BUILDER};");
    env.call_method(&builder, "setKeySize", size, &[256.into()])?;
    let build = "()Landroid/security/keystore/KeyGenParameterSpec;";
    let spec = env.call_method(&builder, "build", build, &[])?.l()?;

    let class = "javax/crypto/KeyGenerator";
    let (aes, provider) = (env.new_string("AES")?, env.new_string(KEYSTORE)?);
    let get = "(Ljava/lang/String;Ljava/lang/String;)Ljavax/crypto/KeyGenerator;";
    let args = [(&aes).into(), (&provider).into()];
    let generator = env
        .call_static_method(class, "getInstance", get, &args)?
        .l()?;
    let init = "(Ljava/security/spec/AlgorithmParameterSpec;)V";
    env.call_method(&generator, "init", init, &[(&spec).into()])?;
    env.call_method(&generator, "generateKey", "()Ljavax/crypto/SecretKey;", &[])?
        .l()
}

fn cipher<'l>(env: &mut JNIEnv<'l>) -> JniResult<JObject<'l>> {
    let name = env.new_string("AES/GCM/NoPadding")?;
    let get = "(Ljava/lang/String;)Ljavax/crypto/Cipher;";
    env.call_static_method("javax/crypto/Cipher", "getInstance", get, &[(&name).into()])?
        .l()
}

/// Whether the exception in the thread, which is cleared, says that the file was not encrypted
/// with this key or has changed since.
fn is_wrong_tag(env: &mut JNIEnv) -> JniResult<bool> {
    let exception = env.exception_occurred()?;
    env.exception_clear()?;
    env.is_instance_of(&exception, "javax/crypto/AEADBadTagException")
}
