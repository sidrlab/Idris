package org.sidrlab.idris

import android.os.Bundle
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
}
