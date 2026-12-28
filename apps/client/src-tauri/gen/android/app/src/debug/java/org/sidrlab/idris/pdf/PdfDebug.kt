// SPDX-License-Identifier: MPL-2.0
package org.sidrlab.idris.pdf

import android.app.Activity
import android.app.Service
import android.content.Context
import android.security.keystore.KeyGenParameterSpec
import android.security.keystore.KeyProperties
import android.system.Os
import android.system.OsConstants
import android.util.Log
import java.io.File
import java.io.FileInputStream
import java.io.FileOutputStream
import java.net.InetAddress
import java.net.InetSocketAddress
import java.net.ServerSocket
import java.net.Socket
import java.nio.ByteBuffer
import java.nio.ByteOrder
import java.security.KeyStore
import javax.crypto.KeyGenerator

/**
 * The device check of the pdf process (ADR-0016, `tools/android-pdf-check.sh`),
 * in debug builds only; the release build has an empty [PdfDebug].
 *
 * - `am start --es pdf-selftest F` makes the Rust side run its self-test of
 *   [PdfService] and write the result to F in the app's directory on
 *   external storage, next to the pair's PDF pushed there.
 * - Stubs: instead of the request, the service process crashes, hangs or
 *   answers garbage, so the core is seen to survive each.
 * - Probes (У11): what the process can reach of the application — its
 *   database in `noBackupFilesDir`, its Android Keystore key, the network.
 *   `probe` runs them in [PdfService] (isolated), `probe-open` in
 *   [PdfProbeService], the same code with the app's UID, where each must
 *   pass.
 */
internal object PdfDebug {
  private const val KEY = "idris-probe"

  /** A listener for the network probe, open while the app runs. */
  private var listener: ServerSocket? = null

  /** In MainActivity, before the Rust side starts. */
  fun environment(activity: Activity) {
    val out = activity.intent?.getStringExtra("pdf-selftest")
    if (out == null || !Regex("[A-Za-z0-9_-][A-Za-z0-9._-]*").matches(out)) {
      Os.unsetenv("IDRIS_PDF_SELFTEST")
      return
    }
    val dir = activity.getExternalFilesDir(null) ?: return
    Os.setenv("IDRIS_PDF_SELFTEST", File(dir, out).path, true)
  }

  fun service(stub: String?): Class<out Service>? =
    if (stub == "probe-open") PdfProbeService::class.java else null

  /** In the app's process: what the probes look for, made if missing. */
  @Synchronized
  fun prepare(context: Context, stub: String?): Array<String> {
    if (stub != "probe" && stub != "probe-open") return emptyArray()
    val dir = context.noBackupFilesDir
    val db = File(dir, "idris-probe.sqlite")
    if (!db.exists()) db.writeText("probe")
    val ks = KeyStore.getInstance("AndroidKeyStore").apply { load(null) }
    if (!ks.containsAlias(KEY)) {
      KeyGenerator.getInstance(KeyProperties.KEY_ALGORITHM_AES, "AndroidKeyStore").apply {
        init(
          KeyGenParameterSpec.Builder(KEY, KeyProperties.PURPOSE_ENCRYPT or KeyProperties.PURPOSE_DECRYPT)
            .setBlockModes(KeyProperties.BLOCK_MODE_GCM)
            .setEncryptionPaddings(KeyProperties.ENCRYPTION_PADDING_NONE)
            .build(),
        )
      }.generateKey()
    }
    val server = listener ?: ServerSocket(0, 50, InetAddress.getLoopbackAddress()).also { listener = it }
    return arrayOf(db.path, dir.path, server.localPort.toString())
  }

  /**
   * In the service process, per transaction: the script counts these lines
   * by process ID — one request per process (`instanceName`).
   */
  fun onRequest(first: Boolean) {
    Log.i("IdrisPdf", if (first) "request" else "second request refused")
  }

  /** In the service process: true if a stub took the request. */
  fun run(request: PdfService.Request): Boolean {
    val reply: ByteArray? = when (request.stub ?: return false) {
      "abort" -> signal(OsConstants.SIGABRT)
      "segv" -> signal(OsConstants.SIGSEGV)
      "exit" -> {
        Runtime.getRuntime().halt(3)
        null
      }
      // Holds the reply open and reads no input.
      "hang" -> hang()
      "garbage" -> ByteArray(4096) { (it * 31 + 7).toByte() }
      // A reply that says it has 1000 bytes and stops at 100.
      "cut" -> text("x".repeat(1000)).copyOf(100)
      "endless" -> {
        endless(request)
        null
      }
      "probe", "probe-open" -> text(probes(request.stubArgs))
      else -> null
    }
    request.writeReply(reply)
    return true
  }

  private fun signal(sig: Int): ByteArray? {
    Os.kill(Os.getpid(), sig)
    return hang()
  }

  private fun hang(): ByteArray? {
    while (true) Thread.sleep(60_000)
  }

  private fun endless(request: PdfService.Request) {
    val chunk = ByteArray(64 shl 10)
    runCatching {
      FileOutputStream(request.out.fileDescriptor).use { s -> while (true) s.write(chunk) }
    }
  }

  /** A Text reply of the protocol (crates/pdf/src/protocol.rs). */
  private fun text(s: String): ByteArray {
    val body = s.toByteArray(Charsets.UTF_8)
    return ByteBuffer.allocate(17 + body.size).order(ByteOrder.LITTLE_ENDIAN)
      .put("IDPDFRP1".toByteArray(Charsets.US_ASCII))
      .put(0)
      .putLong(body.size.toLong())
      .put(body)
      .array()
  }

  /** One line per probe: `<name> ok` or `<name> denied <why>`. */
  private fun probes(args: Array<String>): String {
    if (args.size != 3) return "args denied ${args.size} arguments"
    val (db, dir, port) = args
    return listOf(
      probe("db-read") { FileInputStream(db).use { it.read() } },
      probe("db-write") { FileOutputStream(db, true).use { } },
      probe("db-dir") { File(dir).list() ?: throw SecurityException("list: null") },
      probe("keystore") {
        val ks = KeyStore.getInstance("AndroidKeyStore").apply { load(null) }
        ks.getKey(KEY, null) ?: throw SecurityException("getKey: null")
      },
      probe("net") {
        Socket().use { it.connect(InetSocketAddress(InetAddress.getLoopbackAddress(), port.toInt()), 2000) }
      },
    ).joinToString("\n")
  }

  private fun probe(name: String, action: () -> Any?): String = try {
    action()
    "$name ok"
  } catch (e: Throwable) {
    "$name denied ${e.javaClass.name}: ${e.message}".replace('\n', ' ')
  }
}

/** [PdfService] with the app's UID, for the probes (debug only). */
class PdfProbeService : PdfService()
