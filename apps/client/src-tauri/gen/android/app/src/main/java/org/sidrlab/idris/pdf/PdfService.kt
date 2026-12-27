// SPDX-License-Identifier: MPL-2.0
package org.sidrlab.idris.pdf

import android.app.Service
import android.content.Intent
import android.os.Binder
import android.os.IBinder
import android.os.Parcel
import android.os.ParcelFileDescriptor
import android.os.Process
import android.system.Os
import android.system.OsConstants
import java.io.ByteArrayOutputStream
import java.io.FileInputStream
import java.util.concurrent.atomic.AtomicBoolean

/**
 * The pdf process on Android (ADR-0016): an isolated service
 * (`android:isolatedProcess`, `android:process=":pdf"`, not exported). The
 * core binds a new instance per request ([PdfPlugin], `bindIsolatedService`
 * with its own `instanceName`), so each request gets a new process with a
 * random UID and no permissions, and the process ends once unbound.
 *
 * One transaction per process: the request arguments, the most bytes to read,
 * the PDF (read-only) and the write end of the core's reply pipe. The
 * process reads the PDF, gives it to the native side ([PdfWorker], PDFium)
 * and writes the reply bytes to the pipe, unchecked: the core checks them.
 */
open class PdfService : Service() {
  private val served = AtomicBoolean(false)

  private val binder = object : Binder() {
    override fun onTransact(code: Int, data: Parcel, reply: Parcel?, flags: Int): Boolean {
      if (code != REQUEST) return super.onTransact(code, data, reply, flags)
      // Only the application binds it (not exported); the check keeps it so.
      if (Binder.getCallingUid() != applicationInfo.uid) return false
      val request = Request.read(data) ?: return true
      // A second request in the same process is refused: its pipe closes
      // without a reply.
      val first = served.compareAndSet(false, true)
      PdfDebug.onRequest(first)
      if (!first) {
        request.close()
        return true
      }
      // PDFium needs more stack than a Binder thread has; 8 MiB as the main
      // thread of the Linux process.
      Thread(null, { serve(request) }, "pdf", 8L shl 20).start()
      return true
    }
  }

  override fun onBind(intent: Intent): IBinder = binder

  private fun serve(request: Request) {
    val reply: ByteArray? = try {
      if (PdfDebug.run(request)) return
      PdfWorker.run(request.args, read(request))
    } catch (e: Throwable) {
      null
    }
    request.writeReply(reply)
  }

  /**
   * The PDF, at most `inputLimit + 1` bytes (the native side refuses more);
   * null if the descriptor is a file open for writing (ADR-0016: through it
   * the process would change the file).
   */
  private fun read(request: Request): ByteArray? {
    val fd = request.pdf.fileDescriptor
    val mode = Os.fstat(fd).st_mode
    val access = Os.fcntlInt(fd, OsConstants.F_GETFL, 0) and OsConstants.O_ACCMODE
    if (OsConstants.S_ISREG(mode) && access != OsConstants.O_RDONLY) return null
    val cap = request.inputLimit + 1
    val out = ByteArrayOutputStream()
    val buf = ByteArray(64 shl 10)
    FileInputStream(fd).use { input ->
      while (out.size() < cap) {
        val n = input.read(buf, 0, minOf(buf.size.toLong(), cap - out.size()).toInt())
        if (n < 0) break
        out.write(buf, 0, n)
      }
    }
    return out.toByteArray()
  }

  /** One request as it arrives in the transaction. */
  class Request(
    val args: Array<String>,
    val inputLimit: Long,
    val pdf: ParcelFileDescriptor,
    val out: ParcelFileDescriptor,
    /** Debug builds only ([PdfDebug]); ignored in release. */
    val stub: String?,
    val stubArgs: Array<String>,
  ) {
    fun close() {
      runCatching { pdf.close() }
      runCatching { out.close() }
    }

    /** Writes `reply` (null: none) and closes both descriptors. */
    fun writeReply(reply: ByteArray?) {
      runCatching { pdf.close() }
      runCatching {
        ParcelFileDescriptor.AutoCloseOutputStream(out).use { s -> if (reply != null) s.write(reply) }
      }
    }

    companion object {
      fun read(data: Parcel): Request? {
        val args = data.createStringArray() ?: return null
        val inputLimit = data.readLong()
        val pdf = data.readFileDescriptor() ?: return null
        val out = data.readFileDescriptor() ?: run { pdf.close(); return null }
        val stub = data.readString()
        val stubArgs = data.createStringArray() ?: emptyArray()
        if (inputLimit < 0 || inputLimit == Long.MAX_VALUE) {
          runCatching { pdf.close() }
          runCatching { out.close() }
          return null
        }
        return Request(args, inputLimit, pdf, out, stub, stubArgs)
      }

      fun write(
        data: Parcel,
        args: Array<String>,
        inputLimit: Long,
        pdf: ParcelFileDescriptor,
        out: ParcelFileDescriptor,
        stub: String?,
        stubArgs: Array<String>,
      ) {
        data.writeStringArray(args)
        data.writeLong(inputLimit)
        data.writeFileDescriptor(pdf.fileDescriptor)
        data.writeFileDescriptor(out.fileDescriptor)
        data.writeString(stub)
        data.writeStringArray(stubArgs)
      }
    }
  }

  companion object {
    const val REQUEST = IBinder.FIRST_CALL_TRANSACTION
  }
}

/**
 * The native side of [PdfService] (crates/pdf-worker, ADR-0016). Private to
 * this file, and refuses to load outside an isolated process: PDFium never
 * enters a process with the application's UID (rule 6 of
 * tools/check-workspace.py).
 */
private object PdfWorker {
  init {
    check(Process.isIsolated()) { "pdf: not an isolated process" }
    System.loadLibrary("idris_pdf_worker")
  }

  /** The encoded reply to `args` on `pdf` (null: the input was refused). */
  @JvmStatic external fun run(args: Array<String>, pdf: ByteArray?): ByteArray?
}
