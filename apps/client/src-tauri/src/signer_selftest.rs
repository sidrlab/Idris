// SPDX-License-Identifier: MPL-2.0
//! The device check of the key store on Android (docs/specs/signer.md, «Где лежит seed»),
//! debug builds only. Run by `tools/android-signer-check.sh`: `am start --es
//! signer-selftest F` makes PdfDebug.kt add the path of F to the intent, and the result of
//! every case is written there as JSON.

#![expect(
    clippy::unwrap_used,
    reason = "a check, not the product: a case fails by a panic"
)]

use std::any::Any;
use std::fs;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::path::{Path, PathBuf};
use std::sync::Mutex;
use std::thread;
use std::time::Instant;

use idris_core::{Digest, Time};
use idris_signer::{AndroidKeys, KeyStore, Seed, Unavailable, ensure_key, replace_key};
use idris_storage::Store;
use serde_json::{Value, json};
use tauri::{App, Manager, Runtime};

/// It is named by the rule that it checks, and passes if it does not panic.
type Case = (&'static str, fn(&Check));

const CASES: [Case; 12] = [
    ("a seed is kept until it is removed", kept_until_removed),
    ("a seed takes the place of the last one", takes_the_place),
    ("a removed seed cannot be restored", not_restored),
    ("a key without its file is no seed", no_file),
    ("the file of another key is no seed", file_of_another_key),
    ("a file with a changed byte is no seed", changed_byte),
    ("a file of another length is no seed", another_length),
    ("a file that cannot be read is unavailable", unreadable_file),
    (
        "a refusal of the Keystore is unavailable",
        refused_by_keystore,
    ),
    ("a seed is in no file of the app", in_no_file),
    ("calls of several threads do not mix", several_threads),
    (
        "the key is created, and replaced when it is lost",
        created_and_replaced,
    ),
];

/// The key that stays for the next start of the app; PdfDebug.kt describes it.
const STAYS: u8 = 0xdd;
/// A key of the Keystore that may only encrypt, made by PdfDebug.kt.
const ENCRYPT_ONLY: u8 = 0xee;
/// The nonce, the seed and the tag of AES-GCM.
const SEALED: usize = 12 + 32 + 16;

struct Check {
    keys: AndroidKeys,
    /// All of the app's internal storage.
    data: PathBuf,
    /// What the Keystore says of the key that the last start has left, if it is there.
    key: Option<String>,
}

/// Starts the check if the app was launched for it.
pub fn start<R: Runtime>(app: &App<R>) -> tauri::Result<()> {
    let data = app.path().app_data_dir()?;
    let window = app.get_webview_window("main").expect("the window");
    window.with_webview(move |webview| {
        webview.jni_handle().exec(move |env, activity, _| {
            let mut extra = |name: &str| -> Option<String> {
                let get = "(Ljava/lang/String;)Ljava/lang/String;";
                let intent =
                    env.call_method(activity, "getIntent", "()Landroid/content/Intent;", &[]);
                let intent = intent.expect("the intent").l().expect("the intent");
                let name = env.new_string(name).expect("a name");
                let text = env.call_method(intent, "getStringExtra", get, &[(&name).into()]);
                let text = text.expect("the extra").l().expect("the extra");
                let found = !text.is_null();
                found.then(|| env.get_string(&text.into()).expect("a text").into())
            };
            let (Some(out), key) = (extra("signer-report"), extra("signer-key")) else {
                return;
            };
            let out = PathBuf::from(out);
            let keys = AndroidKeys::new(env, activity).expect("the key store");
            let check = Check { keys, data, key };
            // Java has attached this thread, and an exception left in it ends the app.
            let main = case("the key store answers the main thread", || {
                file_of_another_key(&check);
                refused_by_keystore(&check);
                kept_until_removed(&check);
            });
            thread::spawn(move || {
                let text = serde_json::to_string_pretty(&run(&check, main)).expect("json");
                let part = out.with_extension("part");
                fs::write(&part, text).expect("the report");
                fs::rename(&part, &out).expect("the report");
            });
        });
    })
}

fn run(check: &Check, main: Value) -> Value {
    let mut stayed = false;
    let stays = case("a seed is there for the next start", || {
        stayed = check.kept(STAYS) == Some(seed(STAYS));
        // Always anew: the next start is to judge the key of this build.
        check.put(STAYS, STAYS);
    });
    let mut cases = vec![main, stays];
    cases.extend(CASES.map(|(name, f)| case(name, || f(check))));
    let (mut put, mut get, mut delete) = (0.0, 0.0, 0.0);
    cases.push(case("the time of a call is measured", || {
        put = median(|| check.put(0, 0));
        get = median(|| assert!(check.kept(0).is_some()));
        delete = median(|| check.delete(0));
    }));
    json!({
        "stayed": stayed,
        "key": check.key,
        "put_ms": put,
        "get_ms": get,
        "delete_ms": delete,
        "cases": cases,
    })
}

fn case(name: &str, f: impl FnOnce()) -> Value {
    let begin = Instant::now();
    let result = catch_unwind(AssertUnwindSafe(f));
    json!({
        "name": name,
        "ok": result.is_ok(),
        "ms": begin.elapsed().as_millis(),
        "result": result.err().map(|panic| message(&*panic)),
    })
}

fn message(panic: &(dyn Any + Send)) -> String {
    let text = panic.downcast_ref::<String>().map(String::as_str);
    let text = text.or_else(|| panic.downcast_ref::<&str>().copied());
    text.unwrap_or("a panic").to_owned()
}

/// Of 21 runs, in milliseconds.
fn median(f: impl Fn()) -> f64 {
    let mut times: Vec<f64> = (0..21)
        .map(|_| {
            let begin = Instant::now();
            f();
            begin.elapsed().as_secs_f64() * 1000.0
        })
        .collect();
    times.sort_by(f64::total_cmp);
    times[times.len() / 2]
}

/// The seed `n` of the check; it does not look like anything else in a file.
fn seed(n: u8) -> [u8; 32] {
    let mut seed = [0; 32];
    for (byte, i) in seed.iter_mut().zip(0u8..) {
        *byte = i.wrapping_mul(73).wrapping_add(n) ^ 0xa5;
    }
    seed
}

/// The name `n` of the check, which is the address of no key.
fn key_id(n: u8) -> Digest {
    Digest([n; 32])
}

impl Check {
    /// Where the contract puts the seed under `key_id`.
    fn file(&self, key_id: &Digest) -> PathBuf {
        let hex: String = key_id.0.iter().map(|b| format!("{b:02x}")).collect();
        self.data
            .join("no_backup")
            .join(format!("release-key-{hex}"))
    }

    #[track_caller]
    fn put(&self, name: u8, n: u8) {
        let seed = Seed::from_slice(&seed(n)).unwrap();
        self.keys.put(&key_id(name), &seed).unwrap();
    }

    #[track_caller]
    fn kept(&self, name: u8) -> Option<[u8; 32]> {
        let seed = self.keys.get(&key_id(name)).unwrap();
        seed.map(|seed| *seed.as_bytes())
    }

    #[track_caller]
    fn delete(&self, name: u8) {
        self.keys.delete(&key_id(name)).unwrap();
    }

    /// The files of the app that contain `bytes`, as they are or in hex.
    fn files_with(&self, bytes: &[u8]) -> Vec<PathBuf> {
        let lower: String = bytes.iter().map(|b| format!("{b:02x}")).collect();
        let upper = lower.to_uppercase();
        let forms = [bytes, lower.as_bytes(), upper.as_bytes()];
        let mut found = Vec::new();
        files(&self.data, &mut |path| {
            let content = fs::read(path).unwrap_or_default();
            let has = |form: &[u8]| content.windows(form.len()).any(|part| part == form);
            if forms.into_iter().any(has) {
                found.push(path.to_owned());
            }
        });
        found
    }
}

fn files(dir: &Path, f: &mut impl FnMut(&Path)) {
    for entry in fs::read_dir(dir).into_iter().flatten().flatten() {
        match entry.file_type() {
            Ok(kind) if kind.is_dir() => files(&entry.path(), f),
            Ok(kind) if kind.is_file() => f(&entry.path()),
            _ => (),
        }
    }
}

fn kept_until_removed(c: &Check) {
    c.delete(0);
    assert_eq!(c.kept(0), None);
    c.put(0, 0);
    c.put(1, 1);
    assert_eq!(c.kept(0), Some(seed(0)));
    assert_eq!(c.kept(1), Some(seed(1)));
    c.delete(0);
    assert_eq!(c.kept(0), None);
    assert!(!c.file(&key_id(0)).exists());
    assert_eq!(c.kept(1), Some(seed(1)));
    // There is none.
    c.delete(0);
}

fn takes_the_place(c: &Check) {
    c.put(0, 0);
    c.put(0, 1);
    assert_eq!(c.kept(0), Some(seed(1)));
}

/// The key that encrypts it is removed too, so a copy of the file is worth nothing.
fn not_restored(c: &Check) {
    c.put(0, 0);
    let file = c.file(&key_id(0));
    let copy = fs::read(&file).unwrap();
    c.delete(0);
    fs::write(&file, copy).unwrap();
    assert_eq!(c.kept(0), None);
}

fn no_file(c: &Check) {
    c.put(0, 0);
    fs::remove_file(c.file(&key_id(0))).unwrap();
    assert_eq!(c.kept(0), None);
}

fn file_of_another_key(c: &Check) {
    c.put(0, 0);
    c.put(1, 1);
    fs::copy(c.file(&key_id(1)), c.file(&key_id(0))).unwrap();
    assert_eq!(c.kept(0), None);
    assert_eq!(c.kept(1), Some(seed(1)));
}

fn changed_byte(c: &Check) {
    c.put(0, 0);
    let file = c.file(&key_id(0));
    let sealed = fs::read(&file).unwrap();
    assert_eq!(sealed.len(), SEALED);
    for i in 0..SEALED {
        let mut changed = sealed.clone();
        changed[i] ^= 1;
        fs::write(&file, changed).unwrap();
        assert_eq!(c.kept(0), None, "the byte {i}");
    }
    fs::write(&file, sealed).unwrap();
    assert_eq!(c.kept(0), Some(seed(0)));
}

fn another_length(c: &Check) {
    c.put(0, 0);
    let file = c.file(&key_id(0));
    let mut sealed = fs::read(&file).unwrap();
    sealed.push(0);
    for len in [0, 1, 11, 12, 13, 28, SEALED - 1, SEALED + 1] {
        fs::write(&file, &sealed[..len]).unwrap();
        assert_eq!(c.kept(0), None, "the length {len}");
    }
}

/// Not `None`, which would mean that the key is lost.
fn unreadable_file(c: &Check) {
    c.delete(2);
    let file = c.file(&key_id(2));
    fs::create_dir(&file).unwrap();
    let get = c.keys.get(&key_id(2)).err();
    let put = c.keys.put(&key_id(2), &Seed::from_slice(&seed(2)).unwrap());
    let delete = c.keys.delete(&key_id(2));
    fs::remove_dir(&file).unwrap();
    assert_eq!(get, Some(Unavailable));
    assert_eq!(put, Err(Unavailable));
    assert_eq!(delete, Err(Unavailable));
}

fn refused_by_keystore(c: &Check) {
    fs::write(c.file(&key_id(ENCRYPT_ONLY)), [0; SEALED]).unwrap();
    for _ in 0..2 {
        let get = c.keys.get(&key_id(ENCRYPT_ONLY)).err();
        assert_eq!(get, Some(Unavailable));
    }
}

fn in_no_file(c: &Check) {
    c.put(0, 0);
    let file = c.file(&key_id(0));
    // The search sees the files of the app.
    let sealed = fs::read(&file).unwrap();
    assert_eq!(c.files_with(&sealed), [file]);
    for n in [0, 1, 2, STAYS] {
        assert_eq!(c.files_with(&seed(n)), [] as [PathBuf; 0], "the seed {n}");
    }
}

fn several_threads(c: &Check) {
    thread::scope(|scope| {
        for name in 10..18 {
            scope.spawn(move || {
                for n in 0..5 {
                    c.put(name, name + n);
                    assert_eq!(c.kept(name), Some(seed(name + n)));
                }
                c.delete(name);
                assert_eq!(c.kept(name), None);
            });
        }
    });
}

/// With a real database, as at the first start and on the command of the user.
fn created_and_replaced(c: &Check) {
    let database = |end: &str| {
        c.data
            .join(format!("no_backup/signer-selftest.sqlite{end}"))
    };
    let remove = || {
        for end in ["", "-wal", "-shm"] {
            let _ = fs::remove_file(database(end));
        }
    };
    remove();
    let store = Mutex::new(Store::open(&database("")).unwrap());
    let current = || {
        let key = store.lock().unwrap().current_release_key().unwrap();
        key.unwrap().key_id
    };
    let kept = |key_id| c.keys.get(&key_id).unwrap().map(|seed| *seed.as_bytes());

    ensure_key(&store, &c.keys, || Time(1)).unwrap();
    let old = current();
    let old_seed = kept(old).unwrap();
    // A key that works stays.
    replace_key(&store, &c.keys, || Time(2)).unwrap();
    assert_eq!(current(), old);
    // Of the lost seed only a damaged file is left, and it goes too.
    fs::write(c.file(&old), [0; SEALED]).unwrap();
    replace_key(&store, &c.keys, || Time(3)).unwrap();
    let new = current();
    let new_seed = kept(new).unwrap();
    assert_ne!(old, new);
    assert!(!c.file(&old).exists());

    assert!(!c.files_with(&new.0).is_empty());
    for seed in [old_seed, new_seed] {
        assert_eq!(c.files_with(&seed), [] as [PathBuf; 0]);
    }
    c.keys.delete(&new).unwrap();
    drop(store);
    remove();
}
