package org.sidrlab.idris

import android.os.Bundle
import android.webkit.WebView
import androidx.activity.addCallback
import androidx.activity.enableEdgeToEdge
import org.sidrlab.idris.pdf.PdfDebug

class MainActivity : TauriActivity() {
  override fun onCreate(savedInstanceState: Bundle?) {
    enableEdgeToEdge()
    // Debug builds: the device check of the pdf process (ADR-0016), before
    // super.onCreate starts the Rust side; nothing in release.
    PdfDebug.environment(this)
    super.onCreate(savedInstanceState)
  }

  // Back of the system: to the screen before, and out of the app from the first one. The
  // interface knows which it is (ui/src/main.ts); an event asks it, because the history of
  // the window stays empty and a Tauri listener would need one more permission.
  override fun onWebViewCreate(webView: WebView) {
    onBackPressedDispatcher.addCallback(this) {
      webView.evaluateJavascript("dispatchEvent(new Event('back', { cancelable: true }))") { left ->
        // False: the interface has gone back itself.
        if (left != "false") {
          isEnabled = false
          onBackPressedDispatcher.onBackPressed()
          isEnabled = true
        }
      }
    }
  }
}
