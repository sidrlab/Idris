package org.sidrlab.idris.spikep0

import android.os.Bundle
import android.system.Os
import android.view.View
import android.view.WindowManager
import androidx.activity.enableEdgeToEdge
import androidx.core.view.ViewCompat
import androidx.core.view.WindowInsetsCompat
import java.io.File

class MainActivity : TauriActivity() {
  override fun onCreate(savedInstanceState: Bundle?) {
    val interactive = spikeEnvironment()
    enableEdgeToEdge()
    super.onCreate(savedInstanceState)
    if (interactive) offSystemBars()
  }

  // Interactive mode (#48): the content stays off the status and navigation
  // bars (and a display cutout), as padding of the window's content view;
  // the insets go on, for the keyboard (androidx webkit test app,
  // WebkitDemoAppHelpers.kt). The other modes keep the window as their
  // results were taken: edge to edge.
  private fun offSystemBars() {
    ViewCompat.setOnApplyWindowInsetsListener(findViewById<View>(android.R.id.content)) { v, insets ->
      val b = insets.getInsets(WindowInsetsCompat.Type.systemBars() or WindowInsetsCompat.Type.displayCutout())
      v.setPadding(b.left, b.top, b.right, b.bottom)
      insets
    }
  }

  // Spike P0 (run.sh android): the extras of `am start` become the variables
  // the Rust side reads (app/src/lib.rs), as on the desktop, before
  // super.onCreate starts the Rust side.
  //   --es mode M  -> IDRIS_SPIKE_MODE=M (interactive, selftest, bench, input)
  //   --es out F   -> IDRIS_SPIKE_OUT=<getExternalFilesDir(null)>/F: the app's
  //                   directory on external storage, which adb pull reads
  // In the bench mode (criterion 2) and the interactive one, with or without
  // the extra (#48), also, as IDRIS_SPIKE_PDFIUM and IDRIS_SPIKE_DATA on the
  // desktop:
  //   libpdfium.so of the APK by its absolute path in nativeLibraryDir
  //     (extracted at install: useLegacyPackaging), so no other library of
  //     that name is taken (DEPENDENCIES.md, risk 7);
  //   <getExternalFilesDir(null)>/data, where run.sh pushes the bench data.
  // A debug APK has no libpdfium.so: the interactive mode then says the page
  // cannot be shown.
  // A launch without an extra clears its variable: a launch from the home
  // screen is interactive even in a process that ran the self-test. Outside
  // the interactive mode the screen stays on while the app is in front.
  /** Sets the variables; true in the interactive mode. */
  private fun spikeEnvironment(): Boolean {
    val mode = intent?.getStringExtra("mode")
    val out = intent?.getStringExtra("out")
    require(mode == null || mode in setOf("interactive", "selftest", "bench", "input")) { "mode: $mode" }
    require(out == null || (Regex("[A-Za-z0-9_-][A-Za-z0-9._-]*").matches(out))) {
      "out: a file name, got $out"
    }
    if (mode == null) Os.unsetenv("IDRIS_SPIKE_MODE") else Os.setenv("IDRIS_SPIKE_MODE", mode, true)
    if (mode != null && mode != "interactive") {
      window.addFlags(WindowManager.LayoutParams.FLAG_KEEP_SCREEN_ON)
    }
    val files by lazy { getExternalFilesDir(null) ?: error("no app directory on external storage") }
    if (out == null) {
      Os.unsetenv("IDRIS_SPIKE_OUT")
    } else {
      Os.setenv("IDRIS_SPIKE_OUT", File(files, out).path, true)
    }
    if (mode == null || mode == "bench" || mode == "interactive") {
      Os.setenv("IDRIS_SPIKE_PDFIUM", File(applicationInfo.nativeLibraryDir, "libpdfium.so").path, true)
      Os.setenv("IDRIS_SPIKE_DATA", File(files, "data").path, true)
    } else {
      Os.unsetenv("IDRIS_SPIKE_PDFIUM")
      Os.unsetenv("IDRIS_SPIKE_DATA")
    }
    return mode == null || mode == "interactive"
  }
}
