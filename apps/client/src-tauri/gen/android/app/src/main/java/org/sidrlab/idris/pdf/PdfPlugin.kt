// SPDX-License-Identifier: MPL-2.0
package org.sidrlab.idris.pdf

import android.app.Activity
import android.content.ComponentName
import android.content.Context
import android.content.Intent
import android.content.ServiceConnection
import android.os.IBinder
import android.os.Parcel
import android.os.ParcelFileDescriptor
import app.tauri.annotation.Command
import app.tauri.annotation.InvokeArg
import app.tauri.annotation.TauriPlugin
import app.tauri.plugin.Invoke
import app.tauri.plugin.JSObject
import app.tauri.plugin.Plugin
import java.util.concurrent.ConcurrentHashMap
import java.util.concurrent.atomic.AtomicLong

@InvokeArg
class StartArgs {
  var pdf: Int = -1
  var reply: Int = -1
  var args: Array<String> = emptyArray()
  var inputLimit: Long = 0
  /** Debug builds only ([PdfDebug]). */
  var stub: String? = null
}

@InvokeArg
class FinishArgs {
  var id: Long = 0
}

/**
 * The bridge from the core (Rust, `idris_pdf::android::Launcher`) to
 * [PdfService] (ADR-0016). Called from Rust only (`run_mobile_plugin`): no
 * capability grants its commands to the WebView, so Tauri's ACL rejects them
 * there. The descriptors are the core's, by number, in this process; they
 * are duplicated before `start` returns.
 */
@TauriPlugin
class PdfPlugin(activity: Activity) : Plugin(activity) {
  private val context: Context = activity.applicationContext
  private val bindings = ConcurrentHashMap<Long, Binding>()

  /** Where the installer put the native libraries (libpdfium.so). */
  @Command
  fun libraryDir(invoke: Invoke) {
    invoke.resolve(JSObject().put("path", context.applicationInfo.nativeLibraryDir))
  }

  /** Binds a new isolated process for one request; resolves with its id. */
  @Command
  fun start(invoke: Invoke) {
    val a = invoke.parseArgs(StartArgs::class.java)
    val id = ids.incrementAndGet()
    // Copies of the core's descriptors; closed here if the binding is not made.
    var pdf: ParcelFileDescriptor? = null
    var reply: ParcelFileDescriptor? = null
    val binding = try {
      pdf = ParcelFileDescriptor.fromFd(a.pdf)
      reply = ParcelFileDescriptor.fromFd(a.reply)
      Binding(pdf, reply, a.args, a.inputLimit, a.stub, PdfDebug.prepare(context, a.stub))
    } catch (e: Exception) {
      runCatching { pdf?.close() }
      runCatching { reply?.close() }
      invoke.reject("pdf: descriptors: $e")
      return
    }
    bindings[id] = binding
    val service = PdfDebug.service(a.stub) ?: PdfService::class.java
    val intent = Intent(context, service)
    val bound = try {
      if (service == PdfService::class.java) {
        // A new instance name, so a new process (API 29, minSdk).
        context.bindIsolatedService(intent, Context.BIND_AUTO_CREATE, "r$id", context.mainExecutor, binding)
      } else {
        context.bindService(intent, binding, Context.BIND_AUTO_CREATE)
      }
    } catch (e: Exception) {
      false
    }
    if (!bound) {
      release(id)
      invoke.reject("pdf: the service is not bound")
      return
    }
    invoke.resolve(JSObject().put("id", id))
  }

  /** Unbinds; the system then ends the isolated process. */
  @Command
  fun finish(invoke: Invoke) {
    release(invoke.parseArgs(FinishArgs::class.java).id)
    invoke.resolve()
  }

  private fun release(id: Long) {
    val binding = bindings.remove(id) ?: return
    binding.close()
    runCatching { context.unbindService(binding) }
  }

  companion object {
    /**
     * Instance names of the isolated processes, unique in this process even
     * if the plugin is created again: a reused name would reach a process
     * still bound.
     */
    private val ids = AtomicLong()
  }

  /** One binding: sends the request once connected, then drops its copies. */
  private class Binding(
    private val pdf: ParcelFileDescriptor,
    private val reply: ParcelFileDescriptor,
    private val args: Array<String>,
    private val inputLimit: Long,
    private val stub: String?,
    private val stubArgs: Array<String>,
  ) : ServiceConnection {
    private var closed = false

    override fun onServiceConnected(name: ComponentName, service: IBinder) {
      synchronized(this) {
        if (closed) return
        val data = Parcel.obtain()
        try {
          PdfService.Request.write(data, args, inputLimit, pdf, reply, stub, stubArgs)
          service.transact(PdfService.REQUEST, data, null, IBinder.FLAG_ONEWAY)
        } catch (e: Exception) {
          // The process died: the core sees its reply end.
        } finally {
          data.recycle()
        }
      }
      // The service holds its own copies now; ours would keep the reply open.
      close()
    }

    override fun onServiceDisconnected(name: ComponentName) = close()

    override fun onBindingDied(name: ComponentName) = close()

    override fun onNullBinding(name: ComponentName) = close()

    @Synchronized
    fun close() {
      if (closed) return
      closed = true
      runCatching { pdf.close() }
      runCatching { reply.close() }
    }
  }
}
