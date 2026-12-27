// SPDX-License-Identifier: MPL-2.0
package org.sidrlab.idris.pdf

import android.app.Activity
import android.app.Service
import android.content.Context

/** The device check of the pdf process exists in debug builds only. */
internal object PdfDebug {
  fun environment(activity: Activity) {}

  fun service(stub: String?): Class<out Service>? = null

  fun prepare(context: Context, stub: String?): Array<String> = emptyArray()

  fun onRequest(first: Boolean) {}

  fun run(request: PdfService.Request): Boolean = false
}
