import java.util.Properties
import org.jetbrains.kotlin.gradle.dsl.JvmTarget

plugins {
    id("com.android.application")
    id("org.jetbrains.kotlin.android")
    id("rust")
}

val tauriProperties = Properties().apply {
    val propFile = file("tauri.properties")
    if (propFile.exists()) {
        propFile.inputStream().use { load(it) }
    }
}

// Idris (ADR-0016): the native libraries of PdfService, arm64-v8a only —
// the cdylib of crates/pdf-worker and the pinned PDFium — built by
// tools/android-pdf-libs.sh before the native libraries are merged.
fun pdfJniLibs(profile: String) = layout.buildDirectory.dir("idris-pdf/$profile/jniLibs").get().asFile

val repoRoot = rootDir.resolve("../../../../..").normalize()
for (profile in listOf("debug", "release")) {
    val cap = profile.replaceFirstChar { it.uppercase() }
    val libs = tasks.register<Exec>("idrisPdfLibs$cap") {
        group = "idris"
        description = "Build the native libraries of PdfService ($profile)"
        workingDir = repoRoot
        commandLine("bash", "tools/android-pdf-libs.sh", profile, pdfJniLibs(profile).path)
    }
    tasks.matching { it.name.startsWith("merge") && it.name.endsWith("${cap}JniLibFolders") }
        .configureEach { dependsOn(libs) }
}

android {
    compileSdk = 37
    namespace = "org.sidrlab.idris"
    defaultConfig {
        manifestPlaceholders["usesCleartextTraffic"] = "false"
        applicationId = "org.sidrlab.idris"
        // 29: bindIsolatedService, one process per pdf request (ADR-0016,
        // owner's decision in #75, 2026-12-13).
        minSdk = 29
        targetSdk = 37
        versionCode = tauriProperties.getProperty("tauri.android.versionCode", "1").toInt()
        versionName = tauriProperties.getProperty("tauri.android.versionName", "1.0")
    }
    buildTypes {
        getByName("debug") {
            manifestPlaceholders["usesCleartextTraffic"] = "true"
            isDebuggable = true
            isJniDebuggable = true
            isMinifyEnabled = false
            packaging {
                jniLibs.keepDebugSymbols.add("*/arm64-v8a/*.so")
                jniLibs.keepDebugSymbols.add("*/armeabi-v7a/*.so")
                jniLibs.keepDebugSymbols.add("*/x86/*.so")
                jniLibs.keepDebugSymbols.add("*/x86_64/*.so")
            }
        }
        getByName("release") {
            optimization {
               enable = true
            }
            proguardFiles(
                *fileTree(".") {
                  include("**/*.pro")
                  exclude("build/**")
                }.files.toTypedArray()
            )
        }
    }
    packaging {
        jniLibs {
            // ADR-0016: the core names libpdfium.so by its absolute path in
            // nativeLibraryDir, where the installer extracts it and the app
            // cannot write.
            useLegacyPackaging = true
            // libpdfium.so goes in as pinned (tools/fetch-pdfium.sh).
            keepDebugSymbols.add("**/libpdfium.so")
        }
    }
    sourceSets {
        getByName("debug").jniLibs.directories.add(pdfJniLibs("debug").path)
        getByName("release").jniLibs.directories.add(pdfJniLibs("release").path)
    }
    compileOptions {
        sourceCompatibility = JavaVersion.VERSION_1_8
        targetCompatibility = JavaVersion.VERSION_1_8
    }
    buildFeatures {
        buildConfig = true
    }
}

kotlin {
    compilerOptions {
        jvmTarget = JvmTarget.JVM_1_8
    }
}

rust {
    rootDirRel = "../../../"
}

dependencies {
    implementation("androidx.webkit:webkit:1.14.0")
    implementation("androidx.appcompat:appcompat:1.7.1")
    implementation("androidx.activity:activity-ktx:1.10.1")
    implementation("com.google.android.material:material:1.12.0")
    implementation("androidx.lifecycle:lifecycle-process:2.10.0")
    // Idris: the Tauri Android library pulls in jackson-databind and
    // jackson-datatype-json-org 2.15.3, with 7 high and 8 medium advisories
    // (research/spikes/p0/DEPENDENCIES.md, risk 1); all are fixed by 2.18.11.
    // The BOM lifts every Jackson module to the last 2.18 patch. Remove it
    // when Tauri itself requires 2.18.11 or newer.
    implementation(platform("com.fasterxml.jackson:jackson-bom:2.18.13"))
    testImplementation("junit:junit:4.13.2")
    androidTestImplementation("androidx.test.ext:junit:1.1.4")
    androidTestImplementation("androidx.test.espresso:espresso-core:3.5.0")
}

apply(from = file("tauri.build.gradle.kts"))
