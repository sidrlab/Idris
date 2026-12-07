# Проверка зависимостей spike P0

- **Дата проверки:** 2026-12-07. Состояние пакетов Arch — на 00:52 MSK. Во время проверки на машине доустановлены `webkit2gtk-4.1`, `typst`, `leptonica`, `jbig2enc-git` (00:39–00:47).
- **Правило:** [DECISION §27](../../../docs/architecture-v0.2/DECISION.md#27-2026-12-06--уточнения-spike-p0-до-начала). В поставляемом бинарнике (десктоп, APK) нет стороннего кода под GPL, AGPL или LGPL. Инструменты и тестовые зависимости проверяются как обычно. Системные движки отображения в бинарник не входят. Задание — [README](README.md).
- **Роли:** **П** — поставляется (бинарник, APK, фронтенд); **С** — инструмент сборки или CI; **Т** — тест; **Г** — генератор синтетических данных; **Р** — ручная проверка; **Сис** — системный компонент, в бинарник не входит.
- **Как проверялось:**
  - Реестры: crates.io API, npm registry, POM из Google Maven и Maven Central, Homebrew API, AUR RPC, `pacman -Si/-Qi`.
  - GitHub API: релизы, digest ассетов, advisories репозиториев, глобальная база GHSA, attestations.
  - Клон RustSec advisory-db (коммит `7720381b`, 2026-12-05) и NVD API.
  - Дерево Cargo — пробный манифест вне репозитория: `tauri =2.13.0`, `tauri-build =2.8.0`, `pdfium-render =0.9.7`, `icu_segmenter =2.4.0`, `sha2 =0.11.3`, все с умолчаниями. Команда — `cargo tree -e normal,no-proc-macro` для четырёх целей. Это только разрешение зависимостей, без сборки.
  - Лицензии крейтов взяты из поля `license` метаданных; тексты LICENSE каждого крейта не читались.
  - Ссылки [n] ведут в раздел «Источники».

## Поставляется

| Зависимость | Версия-кандидат | Лицензия | §27 | Безопасность | Платформы | Примечание |
|---|---|---|---|---|---|---|
| `tauri` | 2.13.0 (2026-11-28), MSRV 1.92 | Apache-2.0 OR MIT [1] | да | GHSA-w28w-mhc8-qvjv (high, ≤2.11.5, исправлено в 2.11.6) и GHSA-7gmj-67g7-phm9 / CVE-2026-42184 (medium, ≤2.11.0) в 2.13.0 закрыты [2]. GHSA-w28w нет ни в глобальной базе GHSA, ни в RustSec. Приватные отчёты — по SECURITY.md [1] | все четыре: wry 0.58.2, tao 0.38.0; Linux — webkit2gtk-rs 3.1.0, gtk 0.19.0; Windows — webview2-com 0.39.1 | `tauri-build` 2.8.0 — build-dependency (С), в бинарник не входит |
| Транзитивное дерево Cargo | по `Cargo.lock` пробы | В поставляемой части 186 / 194 / 162 / 163 крейта (Linux / Android / Windows / macOS). Лицензии: MIT, Apache-2.0, BSD-3-Clause, ISC (`libloading`), Zlib, Unlicense OR MIT, CC0-1.0 OR MIT-0 OR Apache-2.0, Unicode-3.0. **MPL-2.0:** `option-ext` 0.2.0 — на всех целях, через `dirs`; `cssparser` 0.38.0, `selectors` 0.41.0, `dtoa-short` 0.3.5 — только на Android, через `wry` → `dom_query` [3] | да. MPL-2.0 §27 не запрещает, но MPL §3.2 требует сообщить получателю, где взять исходники [4]. Решает владелец к P1 | RustSec: одно совпадение — `chrono` 0.4.45, RUSTSEC-2026-0543 (unmaintained). Он лежит в lock через `serde_with`, но в граф сборки четырёх целей не входит. RUSTSEC-2024-0415 (gtk) отозван 2026-08-14; `glib` 0.22.11 вне RUSTSEC-2024-0429 [5] | все четыре | GPL, LGPL и AGPL в графе нет. `r-efi` (MIT OR Apache-2.0 OR LGPL-2.1-or-later) есть в lock (getrandom для UEFI), но в граф четырёх целей не входит. `libappindicator` (GPL-3.0, системная библиотека, загружается через dlopen) нужна только с feature `tray-icon` — эту feature не включать [3][6] |
| Загрузчик WebView2 (`WebView2LoaderStatic.lib` из NuGet `Microsoft.Web.WebView2`) | из `webview2-com-sys` 0.39.1; SDK в `main` webview2-rs — 1.0.3800.47 | Лицензия Microsoft, похожая на BSD-3-Clause (LICENSE.txt в nupkg 1.0.3800.47). NOTICE: Antlr3.Runtime, StringTemplate4 — BSD-3-Clause [7] | да | — | Windows x64 | На `*-msvc` загрузчик статически линкуется в exe, `WebView2Loader.dll` не нужна [7]. Версия SDK внутри крейта 0.39.1 не проверена. По умолчанию `build.windows.staticVCRuntime = true` — MSVC runtime тоже статически входит в exe [8]; условия Microsoft на его распространение не проверялись |
| Android-зависимости шаблона `tauri android init` (CLI 2.13.0) | `androidx.webkit:webkit` 1.14.0, `androidx.appcompat:appcompat` 1.7.1, `androidx.activity:activity-ktx` 1.10.1, `com.google.android.material:material` 1.12.0, `androidx.lifecycle:lifecycle-process` 2.10.0 [9] | Apache-2.0 (POM) [10] | да | в GHSA нет | Android arm64 | Всё дерево runtime classpath APK — отчёт Gradle `android-gradle-deps.txt` (80 артефактов). `run.sh android` сверяет его с каждой сборкой. Лицензии транзитивных артефактов не проверены |
| Android-библиотека Tauri (`app.tauri`) и её зависимости | из `tauri` 2.13.0: `androidx.core:core-ktx` 1.7.0, `appcompat` 1.6.0, `material` 1.7.0, `jackson-databind` 2.15.3, `jackson-datatype-json-org` 2.15.3; `kotlin-stdlib` 2.2.10 [11] | Tauri — Apache-2.0 OR MIT [1]; остальные — Apache-2.0 (POM) [10] | да | **jackson-databind и jackson-core 2.15.3 уязвимы:** GHSA-cxp5-3px4-pw24, GHSA-wv8q-qhhj-9h54, GHSA-q4xh-88c3-wmh7, GHSA-7hhh-6rmp-j9qf, GHSA-p6pp-m3f8-5c89 — все high. Исправлено в 2.18.11 / 2.21.7 / 2.22.3 [12] | Android arm64 | см. «Открытые вопросы», п. 1 |
| `pdfium-render` | 0.9.7 (2026-12-06), MSRV 1.70 | MIT OR Apache-2.0 (LICENSE.md) [13] | да | в RustSec и GHSA записей нет [5][12]. В 0.9.7 `chrono` убран из умолчаний — ответ на RUSTSEC-2026-0543 [13] | все четыре. Загрузка — через `libloading` (`Pdfium::bind_to_library`). Системный `libpdfium.so` Android приложениям недоступен, поэтому своя библиотека едет в APK [13] | Фичи версий API: `pdfium_5961`…`pdfium_8179`; `pdfium_latest` = `pdfium_8179`. По умолчанию тянет `image` 0.25 и `zune-jpeg`. Рекомендую `default-features = false, features = ["pdfium_8179", "thread_safe"]` — тогда `image` не нужен [3][13] |
| PDFium из `bblanchon/pdfium-binaries` | тег `chromium/8179` (PDFium 160.0.8179.0, 2026-11-23). Тег `chromium/8193` (2026-11-30) новее, но `pdfium-render` 0.9.7 рассчитан на API 8179 | PDFium — BSD-3-Clause + Apache-2.0. В архиве также [14]: abseil, highway, cpu_features — Apache-2.0; dragonbox — Apache-2.0 WITH LLVM-exception / BSL-1.0; llvm-libc, libunwind — Apache-2.0 WITH LLVM-exception; FreeType — **FTL**; libjpeg-turbo — IJG / BSD-3 / Zlib; OpenJPEG — BSD-2; lcms2, HarfBuzz, fast_float, simdutf, libpng, zlib — разрешительные; ICU — Unicode-3.0; agg23, catapult — BSD-подобные. В icu.txt есть тексты GPL, но они относятся к файлам сборки ICU4C (`aclocal.m4`, `config.guess`), а не к компилируемому коду | да. FreeType распространяется под FTL или GPLv2 на выбор; сборщик кладёт в архив FTL.TXT, то есть выбрана FTL [14][16]. FTL требует упомянуть FreeType в документации [16] | Уязвимости находят часто: в NVD с 2026-01-01 — 29 CVE «… in PDFium in Google Chrome», из них 27 High [17]. Песочница разбора PDF — открытый риск P1 | linux-x64, android-arm64, win-x64, mac-arm64. Android-сборка: NDK r30, min API 23, выравнивание сегментов 16 КБ, зависит только от libc, libm, libdl | Закрепить по sha256 и attestation — раздел «Доверие к сборщику PDFium». Папку `licenses/` из архива положить рядом с библиотекой |
| `icu_segmenter` (ICU4X) | 2.4.0 (2026-10-22), MSRV 1.88 | Unicode-3.0 [18] | да | в RustSec и GHSA записей нет | все четыре | Встроенные данные — **Unicode 18.0.0**, CLDR 49 (CHANGELOG 2.4; `icu_segmenter_data` 2.4.0, `unicode_tag!()`) [18]. `GraphemeClusterSegmenter::new()` использует данные V1, `new_neo()` — V2 и требует feature `unstable`; оба из Unicode 18. **Проверено в spike:** на GraphemeBreakTest-18.0.0 `new()` расходится в 10 строках из 853 (все — GB9c, индийские конъюнкты), `new_neo()` проходит все 853. Оракул spike — `new_neo()`: `default-features = false, features = ["compiled_data", "unstable"]`, без LSTM; API под `unstable` может меняться, поэтому версия закреплена точно |
| `sha2` (RustCrypto) | 0.11.3 (2026-11-30), MSRV 1.88 | MIT OR Apache-2.0 [19] | да | RUSTSEC-2021-0100 касается только 0.9.7 [5]. Версия 0.11.2 отозвана (yanked) [19] | все четыре | — |
| `@tauri-apps/api` (npm) | 2.13.0 | Apache-2.0 OR MIT [20] | да | в GHSA нет; есть npm provenance [20] | все | Без зависимостей |
| Шрифт Amiri | 1.003 (2025-06-13), `Amiri-1.003.zip`, sha256 `81af0aff7d2086d8af24cea7202f7546130997982534691373485cd96744d05e` (digest GitHub совпал с локальным пересчётом) | OFL-1.1 [21] | да | — | все | OFL §2 разрешает встраивать шрифт и распространять с ПО, если приложены копирайт и лицензия; §1 запрещает продавать шрифт отдельно. Reserved Font Name в OFL.txt Amiri не объявлено [21] |

## Инструменты, тесты, генераторы данных

Вердикт по §27 для всех строк: не поставляется, лицензия указана, допустимо.

| Зависимость | Роль | Версия-кандидат | Лицензия | Безопасность | Платформы | Примечание |
|---|---|---|---|---|---|---|
| `@tauri-apps/cli` (npm) | С | 2.13.0 (совпадает с крейтом `tauri-cli`) | Apache-2.0 OR MIT [20] | GHSA-2rcp-jvr4-r259 (2023) касается только alpha и 1.x. Платформенные пакеты — с npm provenance [20] | Нативные бинарники приходят через `optionalDependencies`: `@tauri-apps/cli-linux-x64-gnu`, `-darwin-arm64`, `-win32-x64-msvc` и ещё 8 [20] | Закрепить в `package-lock.json`. `cargo-tauri` 2.11.5 из pacman не брать: его Android-шаблон старше — AGP 8.11.0, Kotlin 1.9.25, Gradle 8.14.3, compileSdk 36, а платформы android-36 на машине нет [9] |
| Node.js | С, Т | 26.14.0 (2026-11-30, pacman) | MIT [22] | Ветка 26 «Lithium» — Active LTS с 2026-10-28, Maintenance с 2027-10-20, EOL 2029-04-30 [22] | На runners Node 26 нет (кэш — 22.23.5 и 24.22.3). `setup-node` скачает 26.14.0: сборки для linux-x64, darwin-arm64 и win32-x64 есть [27][28] | Type stripping — Stable, работает без флага, только для стираемого синтаксиса: нельзя `enum`, `namespace` с кодом, parameter properties, import aliases. Флаг `--experimental-transform-types` удалён в 26.0.0; tsconfig игнорируется. `node --test` — Stable; без аргументов находит и `**/*.test.{ts,mts,cts}` [23] |
| npm | С | 12.2.3 (pacman) | Artistic-2.0 [24] | — | — | — |
| `typescript` | С | 7.0.2 (2026-07-08, нативный порт на Go) | Apache-2.0 [25] | в GHSA нет; npm provenance нет | бинарники через `optionalDependencies` `@typescript/typescript-<os>-<arch>` | У 7.0 нет программного API. Если он понадобится инструменту — брать 6.0.3. Для spike хватает `tsc --noEmit` и type stripping в Node |
| `cargo-deny` | С | 0.22.3 (2026-12-03), MSRV 1.95. В Arch extra есть 0.22.3-1, не установлен. В релизе бинарники с файлами `.sha256` | MIT OR Apache-2.0 [26] | — | linux-musl x64/arm64, darwin-arm64, windows-msvc-x64 | Подходит для лицензий и advisories всего `Cargo.lock`; в `[graph] targets` указать четыре цели. Источник advisories — RustSec DB: CC0-1.0, импорт из GHSA — CC-BY-4.0 [5][26]. Не охватывает npm, Gradle, PDFium, WebView2 SDK и GHSA-w28w-mhc8-qvjv |
| `actions/checkout` | С (CI) | v7.0.1 (2026-07-20) → `3d3c42e5aac5ba805825da76410c181273ba90b1` | MIT [27] | — | — | Лёгкий тег, SHA указывает прямо на коммит |
| `actions/setup-node` | С (CI) | v7.2.0 (2026-12-02) → `8fccf151e3ba8038c300f83b40c8fd1e94f9c5ce` | MIT [27] | — | — | То же |
| Runner `macos-latest` | С (CI) | macOS 26.7.2 arm64, образ 20261130.0538.1; 3 ядра M1, 7 ГБ | — | — | — | Rust 1.100.1, rustup 1.29.3, Node 24.22.3, Xcode 26.6 по умолчанию (есть 26.0.1–26.6), Homebrew 7.0.17 [28] |
| Runner `windows-latest` | С (CI) | Windows Server 2025 (10.0.26100.33828), образ 20261123.321.1, VS 2026; x64, 4 ядра, 16 ГБ | — | — | — | Rust 1.100.0, Node 22.23.5, Edge 158.0.4370.33 [28]. В README образа WebView2 Runtime не указан. По ответу сопровождающих он ставится как Evergreen, образ его не устанавливает и не закрепляет; в 2026-09 стоял 152.0.4191.66 [29] |
| Rust | С | 1.100.1 (локально, macOS runner; на Windows runner — 1.100.0) | MIT OR Apache-2.0 | — | — | Наибольший MSRV среди кандидатов — 1.95 (`cargo-deny` при сборке из исходников) |
| Gradle, AGP, KGP | С | Gradle 9.9.2, AGP 9.5.2, KGP 2.2.10 — из шаблона CLI 2.13.0 [9] | Apache-2.0 (POM AGP и KGP) [10] | — | — | `gradle-wrapper.jar` шаблона (sha256 `497c8c2a…a9c7`) совпадает с официальной суммой wrapper Gradle 9.6.x [30]. В `gradle-wrapper.properties` задана `distributionSha256Sum` дистрибутива 9.9.2 (ниже). Совместимость — в разделе ниже |
| JDK | С | 17.0.21 (`jdk17-openjdk`) | в Arch — `LicenseRef-Java` | — | — | Рекомендация — в разделе ниже |
| Android NDK | С | r30 30.0.16248370 (2026-09-08) | не проверялась | — | — | Разделяемых библиотек NDK в APK нет: в `lib/arm64-v8a` только `libspike_app_lib.so`, ему нужны системные `libc`, `libm`, `libdl`, `liblog`, `libandroid` (`llvm-readelf -d`, 2026-12-07). Статически в неё входит LLVM libunwind из NDK (`lib/clang/21/lib/linux/aarch64/libunwind.a`, символы `__unw_*`); лицензия LLVM — Apache-2.0 WITH LLVM-exception, NOTICE NDK не сверялся |
| Typst CLI | Г | 0.15.1 (2026-07-17); Arch extra 1:0.15.1-3 (установлен); Homebrew 0.15.1 с bottle для arm64 | Apache-2.0 [31] | GHSA-rw6x-h3xm-cvq5 (low): path traversal в `typst init` для 0.11.0–0.15.1, исправлено только в `main`; на `compile` не влияет [31] | Ассеты: `typst-x86_64-unknown-linux-musl.tar.xz`, `typst-aarch64-apple-darwin.tar.xz`, `typst-x86_64-pc-windows-msvc.zip`. Отдельного файла сумм и attestations нет, есть только digest GitHub [31] | **Проверено локально:** арабский с огласовками, лигатуры لا и «الله» шейпятся (rustybuzz 0.20, unicode-bidi 0.3.18). Amiri встраивается подмножеством: CID TrueType, Identity-H, ToUnicode (по `pdffonts`). С `SOURCE_DATE_EPOCH=0` или `--creation-timestamp` два прогона дают побайтово одинаковый PDF; без них в PDF попадает дата сборки. `--format png --ppi 300` работает. Typst вставляет только PNG, JPG, GIF, WebP, SVG и PDF — **JPEG 2000 и JBIG2 вставить нельзя** [31] |
| OpenJPEG `opj_compress` | Г | 2.5.4 (2025-09-20); Arch `openjpeg2` 2.5.4-1 (установлен); Homebrew `openjpeg` 2.5.4 | BSD-2-Clause [32] | CVE-2025-54874 (critical, 2.5.1–2.5.3) закрыта в 2.5.4. Для 2.5.4 открыты CVE-2026-6192 (low, кодер) и CVE-2026-107080 (medium, кодер, `dwt.c`). Вход синтетический, риск низкий [17] | Linux, macOS | — |
| `jbig2enc` (`jbig2`) | Г | 0.32 (2026-06-19). В официальных репозиториях Arch нет, только AUR: `jbig2enc` 0.32-2 и `jbig2enc-git`. На машине стоит `jbig2enc-git` 0.32.21.g8b0e39e (HEAD, «Validated By: None»). Homebrew `jbig2enc` 0.32 | Apache-2.0 (COPYING) [33] | CVE-2023-46362 и CVE-2023-46363 (0.28) [17]. В doc/PATENTS: для использования могут понадобиться патентные лицензии (JBIG2, Annex I) [33] | Linux (AUR), macOS (Homebrew) | Проект жив: релизы 0.30–0.32 в 2024–2026, последний коммит 2026-11-10. Ключи: `-p` — данные для PDF; без `-s` — generic region; `-s` — symbol mode (text region); `-r` — refinement, по README ломает Acrobat. PDF собирает `jbig2topdf.py` (Python 3, Apache-2.0). Альтернативы на Rust — `jbig2enc-rust` 0.6.2 (MIT AND Apache-2.0, с 2026-03) и `jbig2enc` 0.1.2 (Apache-2.0, с 2026-02): молодые, по одному автору — не рекомендую |
| Leptonica | Г (для `jbig2enc`) | 1.87.0; Arch extra 1.87.0-2 (установлен); Homebrew 1.87.0 | BSD-2-Clause (`leptonica-license.txt`; в Arch указано «custom») [34] | CVE-2026-112213 (OOB read в `pixReadMemJp2kCore`) [17] | Linux, macOS | — |
| `cjpeg` (libjpeg-turbo) | Г | 3.2.1 (2026-10-27); Arch 3.2.1-1 (установлен); Homebrew `jpeg-turbo` 3.2.1 | IJG AND BSD-3-Clause AND Zlib [35] | CVE-2026-75466 (medium, загрузчик PNG `tj3LoadImage*`, 3.2.0) [17] | Linux, macOS | — |
| GNU FriBidi | Т (только Linux) | 1.0.18 (2026-10-29), установлен | LGPL-2.1-or-later [36]; Homebrew указывает GPL-2.0-or-later AND LGPL-2.1-or-later | — | Linux; в Homebrew есть для macOS | Линковать только в тестовый бинарник. Данные — Unicode 18.0.0 (`fribidi-unicode-version.h`), как у ICU4X 2.4. Уровни встраивания абзаца: `fribidi_get_bidi_types` → `fribidi_get_bracket_types` → `fribidi_get_par_embedding_levels_ex(types, brackets, len, &base_dir, levels)` — правила P2–I1 и L1, части 1–3. `fribidi_reorder_line` — L1, часть 4, и L2. `fribidi_get_par_embedding_levels` устарела. Крейты `fribidi` 0.1.2 и `fribidi-sys` 0.1.0 (MIT, 2023, bindgen 0.53) заброшены. Проще своё `extern "C"` на три функции и `pkg-config` |
| WebKitGTK `webkit2gtk-4.1` | Сис (Linux) | 2.54.4 (установлен 2026-12-07 00:39) | LGPL-2.1, BSD-подобные и др. — полный список в pacman [37] | WSA-2026-0007 (2026-11-18): исправления вышли не позже 2.54.3, поэтому в 2.54.4 они есть [38] | Linux | Системный движок, не поставляется |
| Orca | Р | 51.2 (Arch extra), **не установлен** | LGPL-2.1-or-later [37] | — | Linux | Только для сведения |

**Системные пакеты Tauri 2 для Arch** [39] (`pacman -Q`): все установлены — `webkit2gtk-4.1` 2.54.4, `base-devel`, `curl` 8.23.0, `wget` 1.25.0, `file` 5.48, `openssl` 4.1.1, `appmenu-gtk-module` 26.11.1, `libappindicator-gtk3` (его предоставляет `libappindicator` 12.10.1, GPL-3.0), `librsvg` 2.63.4, `xdotool`. В начале проверки `webkit2gtk-4.1` не было, его поставили в 00:39. Не установлены `orca` и `cargo-deny`. Переменная `NDK_HOME` не задана; `JAVA_HOME` указывает на java-17, а `archlinux-java` по умолчанию — java-25. Rust targets: `aarch64-linux-android` установлен.

## Доверие к сборщику PDFium

- **Публичный CI.** Сборка идёт в публичном GitHub Actions: workflow `build-all.yml` запускает `trigger.yml` по cron `0 4 * * 1` (понедельник, 04:00 UTC). Workflow берёт последний тег `*.*.*.0` из chromium/src и собирает ветку PDFium `chromium/NNNN`. Runners — GitHub-hosted (ubuntu-24.04, windows-2022, macos-15). Исходники тянутся командой `gclient sync -r origin/chromium/NNNN --no-history`, затем применяются патчи из `patches/`. Ключевые `args.gn`: `is_debug=false`, `pdf_enable_v8=false`, `pdf_enable_xfa=false`, `pdf_use_partition_alloc=false`, для Android `default_min_sdk_version=23`. Файл `args.gn` лежит в архиве [14].
- **Публикация.** Job `publish` упаковывает tgz, считает `sha256sum`, вызывает `actions/attest-build-provenance@v3` (SLSA provenance v1, Sigstore bundle) и выкладывает ассет `pdfium-attestation.json`. Релиз создаёт `github-actions[bot]` [14].
- **Проверено.** `gh attestation verify <tgz> --repo bblanchon/pdfium-binaries --signer-workflow bblanchon/pdfium-binaries/.github/workflows/build-all.yml` вернула код 0 для всех четырёх архивов 8179. Подписант — `build-all.yml@refs/heads/master`, коммит pdfium-binaries `02feff9f75486f5caac18147db45087b6ffbbec6`, запуск `actions/runs/45190086436`.
- **Суммы sha256 для `chromium/8179`.** Отдельного файла сумм в релизе нет. Значения ниже совпадают в трёх местах: digest ассета GitHub, subjects attestation и локальный пересчёт:
  - `pdfium-linux-x64.tgz` — `b4766a6bf2856efbcc6c3cc7d6ae9022bdc6bb36ddc1acdd92d1f1873f773f4b`
  - `pdfium-android-arm64.tgz` — `e74f8d3deb968dcf7e09a15152f19393df932ffc4e519149e61e8e0ee15c9753`
  - `pdfium-win-x64.tgz` — `836a77c9053f624839c66010cddea7b675628a36b8831d2330178bb169d241b6`
  - `pdfium-mac-arm64.tgz` — `44b7c6f55dd33454d0909728bd0adf6c86a8e141b36f07a6b6f50e228e1dfb46`
- **Пределы доверия:**
  - Attestation связывает архив с коммитом скриптов, но не с коммитом исходников PDFium. Точный SHA PDFium нигде не записан — есть только ветка и `VERSION` 160.0.8179.0.
  - Actions внутри workflow закреплены тегами (`checkout@v6`, `upload-artifact@v6`, `download-artifact@v7`), а не SHA.
  - Скрипты под MIT, автор — Benoit Blanchon.
- **Как быстро сборки следуют за Chromium.**
  - Релизы выходят раз в неделю: от 8100 до 8193 — с 2026-10-12 по 2026-11-30, интервал 6–8 дней.
  - Собирается ветка новейшего milestone (160). Это впереди stable Chrome: на runners стоит 158.
  - На каждую ветку — один релиз. Исправления, влитые в ветку после сборки, в этот релиз не попадают — их приносит только следующий недельный релиз.
  - Попадание каждого исправленного CVE в 8179 не проверялось.
- **Лицензии в архиве** собирает `steps/08-licenses.sh` по `build.ninja`; для FreeType он кладёт FTL.TXT [14][16].

## Совместимость Android-сборки

| Компонент | Шаблон CLI 2.13.0 [9] | Требование | На машине | Итог |
|---|---|---|---|---|
| Gradle wrapper | 9.9.2 | AGP 9.5 требует Gradle ≥ 9.6.0 [40]. Gradle 9.9 запускается на JDK 17–27 [41] | скачал сам wrapper | совместимо. `distributionSha256Sum` в `gradle-wrapper.properties` задана: sha256 `gradle-9.9.2-bin.zip` = `971fcd7150ca4ba04852c0b2ca0d2d0ab9468e14b03473eab19528809914c76b` [30], сверено с `.sha256` на services.gradle.org 2026-12-07 |
| AGP | 9.5.2 | JDK ≥ 17 (по умолчанию 17); build-tools ≥ 36.0.0; NDK по умолчанию 28.2.13676358; максимальный API — 37 [40] | build-tools 34.0.0, 36.0.0, 36.1.0, 37.0.0; NDK 30.0.16248370 | build-tools есть. Без NDK 28.2 отладочная сборка прошла (2026-12-07): AGP не потребовал NDK, библиотеку собирает Tauri CLI через `NDK_HOME`. Релизная сборка, где AGP может снимать отладочные символы, не проверялась |
| Kotlin Gradle plugin | 2.2.10 | Kotlin заявляет для 2.2.0–2.2.10 Gradle 7.6.3–8.14 и AGP 7.3.1–8.10.0 [42] | — | **вне заявленной матрицы Kotlin.** Шаблон Tauri ставит `android.builtInKotlin=false` и `android.newDsl=false` ради совместимости с Gradle 9 [9]. Первая сборка прошла (2026-12-07): только предупреждения об устаревшем DSL и API, ошибок нет |
| compileSdk / targetSdk / minSdk | 37 / 37 / 24 (минимум по умолчанию в Tauri) [9][43] | платформа API 37 | android-35, android-36, android-36.1, android-37.0 | сборка с `compileSdk = 37` прошла, каталог `android-37.0` найден. Телефон с API 33 проходит по minSdk 24 |
| Android-библиотека Tauri | compileSdk 36, minSdk 21, target 1.8 [11] | платформа API 36 | android-36 (установлена 2026-12-07 02:04, до первой сборки) | сборка прошла; без android-36 не проверялась |
| NDK для Rust | — | Tauri берёт NDK из `NDK_HOME` [39] | r30 30.0.16248370, стабильный, API 21–37 [44]; в оболочке `NDK_HOME` пуст | `run.sh android` задаёт `NDK_HOME=$ANDROID_HOME/ndk/30.0.16248370`. PDFium для Android собран тем же NDK r30 |
| JDK | — | AGP — от 17; Gradle — от 17 до 27 | 17.0.21 в `JAVA_HOME`; 25.0.5 — по умолчанию в `archlinux-java` | формально подходят оба; `run.sh android` явно задаёт JDK 17 и проверяет версию |

**Рекомендация: JDK 17.** Это минимум и значение по умолчанию для AGP 9.5, оно в диапазоне Gradle 9.9 и уже указано в `JAVA_HOME`. Связку JDK 25 и KGP 2.2.10 я не проверял: в сообществе пишут, что старые версии Kotlin не разбирают строку версии «25», но первичный источник этого не подтверждает. В сценарии сборки задавать `JAVA_HOME` явно, потому что системный `java` по умолчанию — 25.

## Открытые вопросы и риски

1. **jackson 2.15.3 в Android-библиотеке Tauri.** Пять advisories уровня high (см. таблицу). Jackson разбирает IPC от собственного фронтенда. Можно поднять версию Gradle-ограничением в `gen/android` до 2.18.11 или новее, но совместимость с Tauri не проверена; стоит сообщить в Tauri. Отчёт Gradle подтверждает 2.15.3 в APK (`android-gradle-deps.txt`).
2. **MPL-2.0 в поставляемом бинарнике:** `option-ext` на всех целях; `cssparser`, `selectors`, `dtoa-short` на Android. §27 их не запрещает, но нужно уведомление по MPL §3.2. Решение владельца к P1.
3. **Закрытый код Microsoft в Windows-exe:** `WebView2LoaderStatic.lib` и статический MSVC runtime. §27 это не нарушает; условия распространения MSVC runtime не проверены.
4. **Linux-упаковка в P1.** По документации Tauri AppImage включает все зависимости [45], значит, внутрь попадут LGPL-библиотеки (WebKitGTK, GTK) — это противоречит §27. У deb и rpm эти зависимости остаются системными. Spike не затронут: он ничего не распространяет.
5. **Автотесты 3(а) и (б) без WebDriver.**
   - WebView2 на `windows-latest` — Evergreen, его версия плавает.
   - Автоматизация через msedgedriver и tauri-driver ломается начиная с runtime 133: WebView2Feedback #5415 открыт, runner-images #14738 закрыт как not planned [29].
   - Для WKWebView у tauri-driver нет драйвера [46].
   - Поэтому тесты лучше запускать внутри страницы и возвращать результат через IPC.
   - Закрепить версию WebView2 можно только через Fixed Version runtime; его лицензия и статус по §27 не проверены.
6. **PDFium.**
   - Коммит исходников PDFium не фиксируется, поэтому закрепляем архивы по sha256 и attestation.
   - Сочетание 8193 с `pdfium_8179` не проверено. Держать 8179, пока `pdfium-render` не выпустит фичу под новую версию.
   - Патентный статус декодера JBIG2 в PDFium не проверялся.
7. **Своя `libpdfium.so` на Android.** Как она загрузится при одноимённой системной библиотеке, не проверено. Надёжнее загружать по абсолютному пути из `nativeLibraryDir`.
8. **Сканы JPEG 2000 и JBIG2.** Typst их не вставляет. Для JBIG2 есть `jbig2topdf.py`, а инструмент для JPX не выбран — это новая зависимость или свой код записи PDF, проверить по правилу 10. Версии jbig2enc расходятся: на Linux — git HEAD из AUR, на macOS — Homebrew 0.32. Закрепить 0.32 (AUR `jbig2enc`, не `-git`) или генерировать данные один раз и закрепить суммы файлов.
9. **GHSA-w28w-mhc8-qvjv нет в RustSec и в глобальной GHSA**, поэтому `cargo deny` её не поймает. Нижнюю границу `tauri >= 2.11.6` держать вручную; кандидат 2.13.0 её выполняет.
10. **Сборка Android:** связка Gradle 9.9.2, AGP 9.5.2 и KGP 2.2.10 вне матрицы Kotlin. Отладочная сборка APK прошла (см. «Совместимость»); релизная, с подписью и снятием символов, не проверялась.
11. **Что не проверялось:** лицензии транзитивных зависимостей Gradle (их список — `android-gradle-deps.txt`) и npm (во фронтенде пока только `@tauri-apps/api`), тексты LICENSE крейтов, лицензия Android SDK и NDK. Это закроют `cargo deny` и проверка по отчёту Gradle.

## Источники

1. Tauri: https://github.com/tauri-apps/tauri/tree/tauri-v2.13.0 (LICENSE-APACHE-2.0, LICENSE-MIT, LICENSE.spdx, SECURITY.md); https://crates.io/crates/tauri/2.13.0
2. Advisories Tauri: https://github.com/tauri-apps/tauri/security/advisories/GHSA-w28w-mhc8-qvjv ; https://github.com/advisories/GHSA-7gmj-67g7-phm9 ; https://github.com/advisories/GHSA-2rcp-jvr4-r259
3. Дерево зависимостей: `cargo tree` по пробному манифесту; метаданные https://crates.io/api/v1/crates/<имя>
4. MPL-2.0: https://www.mozilla.org/en-US/MPL/2.0/ (§3.2)
5. RustSec: https://github.com/rustsec/advisory-db (коммит 7720381ba9643c278c87f0a39c94c5e129d1522d; LICENSE.txt); https://rustsec.org/advisories/RUSTSEC-2026-0543 ; https://rustsec.org/advisories/RUSTSEC-2024-0415 ; https://rustsec.org/advisories/RUSTSEC-2024-0429 ; https://rustsec.org/advisories/RUSTSEC-2021-0100
6. Пакеты Arch: `pacman -Si` (libappindicator, libayatana-appindicator — GPL-3.0); https://archlinux.org/packages/
7. webview2-rs: https://github.com/wravery/webview2-rs (README, `crates/update-bindings/src/main.rs`); крейт `webview2-com-sys` 0.39.1 (`src/lib.rs`); NuGet: https://www.nuget.org/packages/Microsoft.Web.WebView2/1.0.3800.47 (LICENSE.txt, NOTICE.txt)
8. `tauri-build` 2.8.0, `src/lib.rs` (`should_static_link_vc_runtime`); https://github.com/tauri-apps/tauri/blob/tauri-v2.13.0/crates/tauri-utils/src/config.rs (`staticVCRuntime`, `default_true`)
9. Шаблон Android: https://github.com/tauri-apps/tauri/tree/tauri-cli-v2.13.0/crates/tauri-cli/templates/mobile/android ; для сравнения тег `tauri-cli-v2.11.5`
10. POM: https://dl.google.com/android/maven2/ (androidx.webkit 1.14.0, appcompat 1.7.1, activity-ktx 1.10.1, material 1.12.0, lifecycle-process 2.10.0, core-ktx 1.7.0, com.android.tools.build:gradle 9.5.2); https://repo1.maven.org/maven2/ (kotlin-stdlib 2.2.10, kotlin-gradle-plugin 2.2.10, jackson-* 2.15.3)
11. https://github.com/tauri-apps/tauri/blob/tauri-v2.13.0/crates/tauri/mobile/android/build.gradle.kts
12. GHSA: https://github.com/advisories/GHSA-cxp5-3px4-pw24 ; …/GHSA-wv8q-qhhj-9h54 ; …/GHSA-q4xh-88c3-wmh7 ; …/GHSA-7hhh-6rmp-j9qf ; …/GHSA-p6pp-m3f8-5c89 ; запросы `gh api /advisories?ecosystem=…&affects=…`
13. pdfium-render: https://crates.io/crates/pdfium-render/0.9.7 ; https://github.com/ajrcarey/pdfium-render (README, LICENSE.md, Cargo.toml)
14. pdfium-binaries: https://github.com/bblanchon/pdfium-binaries/releases/tag/chromium/8179 ; `.github/workflows/build-all.yml`, `build.yml`, `trigger.yml`; `steps/02-checkout.sh`, `05-configure.sh`, `08-licenses.sh`; README; содержимое архивов (`licenses/`, `args.gn`, `VERSION`)
15. ICU License: `licenses/icu.txt` из архива PDFium
16. FreeType: https://github.com/freetype/freetype/blob/master/LICENSE.TXT ; FTL.TXT в архиве
17. NVD: https://services.nvd.nist.gov/rest/json/cves/2.0?keywordSearch=pdfium (а также openjpeg, libjpeg-turbo, jbig2enc); https://nvd.nist.gov/vuln/detail/CVE-2025-54874
18. ICU4X: https://github.com/unicode-org/icu4x/blob/icu%402.4.0/CHANGELOG.md ; https://github.com/unicode-org/icu4x/releases/tag/icu%402.4.0 ; LICENSE; `icu_segmenter_data` 2.4.0 (`src/lib.rs`, README); `icu_segmenter` 2.4.0 (`src/grapheme.rs`, Cargo.toml)
19. sha2: https://github.com/RustCrypto/hashes/blob/master/sha2/CHANGELOG.md ; https://crates.io/crates/sha2/0.11.3
20. npm: https://www.npmjs.com/package/@tauri-apps/cli ; https://www.npmjs.com/package/@tauri-apps/api (`npm view`, attestations)
21. Amiri: https://github.com/aliftype/amiri/releases/tag/1.003 ; https://github.com/aliftype/amiri/blob/main/OFL.txt
22. Node.js: https://github.com/nodejs/Release/blob/main/schedule.json ; https://nodejs.org/dist/index.json ; https://github.com/nodejs/node/blob/main/LICENSE
23. https://nodejs.org/docs/latest-v26.x/api/typescript.html ; https://nodejs.org/docs/latest-v26.x/api/test.html
24. npm: https://github.com/npm/cli/blob/latest/LICENSE
25. TypeScript: https://www.npmjs.com/package/typescript ; https://devblogs.microsoft.com/typescript/announcing-typescript-7-0/
26. cargo-deny: https://github.com/EmbarkStudios/cargo-deny/releases/tag/0.22.3 ; https://embarkstudios.github.io/cargo-deny/checks/cfg.html ; https://embarkstudios.github.io/cargo-deny/checks/advisories/cfg.html
27. https://github.com/actions/checkout/releases/tag/v7.0.1 ; https://github.com/actions/setup-node/releases/tag/v7.2.0 ; https://github.com/actions/node-versions/blob/main/versions-manifest.json
28. https://github.com/actions/runner-images (README; images/macos/macos-26-arm64-Readme.md; images/windows/Windows2025-VS2026-Readme.md); https://docs.github.com/en/actions/reference/runners/github-hosted-runners
29. https://github.com/actions/runner-images/issues/14738 ; https://github.com/MicrosoftEdge/WebView2Feedback/issues/5415
30. Gradle: https://services.gradle.org/versions/all ; https://services.gradle.org/distributions/gradle-9.9.2-bin.zip.sha256 ; `…-wrapper.jar.sha256`
31. Typst: https://github.com/typst/typst/releases/tag/v0.15.1 ; `crates/typst-cli/src/args.rs`, `Cargo.toml`, `crates/typst-library/src/visualize/image/` на теге v0.15.1; https://github.com/typst/typst/security/advisories/GHSA-rw6x-h3xm-cvq5 ; локальный прогон `typst 0.15.1 (9dfd3a08)`
32. OpenJPEG: https://github.com/uclouvain/openjpeg (LICENSE, релиз v2.5.4); https://formulae.brew.sh/formula/openjpeg
33. jbig2enc: https://github.com/agl/jbig2enc (COPYING, README.md, doc/PATENTS, src/jbig2.cc, jbig2topdf.py); https://aur.archlinux.org/packages/jbig2enc ; https://formulae.brew.sh/formula/jbig2enc ; https://crates.io/crates/jbig2enc-rust ; https://crates.io/crates/jbig2enc
34. Leptonica: https://github.com/DanBloomberg/leptonica/blob/master/leptonica-license.txt
35. libjpeg-turbo: https://github.com/libjpeg-turbo/libjpeg-turbo/blob/main/LICENSE.md ; https://formulae.brew.sh/formula/jpeg-turbo
36. FriBidi: https://github.com/fribidi/fribidi (README, «License»); заголовки `/usr/include/fribidi/` 1.0.18; https://crates.io/crates/fribidi-sys
37. Arch: `pacman -Si webkit2gtk-4.1 orca typst openjpeg2 libjpeg-turbo leptonica fribidi nodejs npm cargo-tauri cargo-deny`
38. https://webkitgtk.org/security/WSA-2026-0007.html
39. https://v2.tauri.app/start/prerequisites/
40. https://developer.android.com/build/releases/gradle-plugin (AGP 9.5)
41. https://docs.gradle.org/current/userguide/compatibility.html
42. https://kotlinlang.org/docs/gradle-configure-project.html
43. https://github.com/tauri-apps/tauri/blob/tauri-v2.13.0/crates/tauri-utils/src/config.rs (`default_min_sdk_version` = 24)
44. https://github.com/android/ndk/releases/tag/r30 ; `$ANDROID_HOME/ndk/30.0.16248370/meta/platforms.json`
45. https://v2.tauri.app/distribute/appimage/
46. https://v2.tauri.app/develop/tests/webdriver/
