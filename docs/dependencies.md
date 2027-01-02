# Зависимости продукта

Правило 10 [AGENTS](../AGENTS.md#правила): каждая зависимость — с причиной и проверкой лицензии, безопасности и платформ. Подробная проверка стека Tauri (версии, лицензии, advisories, Gradle) сделана в spike P0 — [DEPENDENCIES spike](../research/spikes/p0/DEPENDENCIES.md), 2026-12-12. Здесь — что из него вошло в продукт, чем продукт отличается и как решены риски spike (DECISION §42: риск решается в подзадаче, которая первой вводит зависимость). Строки правятся на месте, когда зависимость меняется.

Роли: **П** — поставляется; **С** — сборка или CI; **Сис** — системный компонент, не поставляется.

## Введены в #71

| Зависимость | Роль | Версия | Лицензия | Безопасность и проверка | Причина |
|---|---|---|---|---|---|
| `tauri`, `tauri-build` | П, С | `=2.13.0`, `=2.8.0` — как в spike | Apache-2.0 OR MIT | `cargo deny` (ниже). GHSA-w28w-mhc8-qvjv закрыта с 2.11.6, в RustSec её нет — нижняя граница держится закреплённой версией (риск 9 spike) | оболочка приложения (DECISION §29, §36) |
| Транзитивный граф Cargo | П | `Cargo.lock` | разрешённые в `deny.toml`, без GPL, AGPL, LGPL (§27, §39) | `cargo deny --locked check licenses advisories bans sources` 0.22.3 на пяти целях `deny.toml`: `advisories ok, bans ok, licenses ok, sources ok` (2026-12-13) | — |
| MPL-2.0 в поставляемом | П | `option-ext` 0.2.0 на Linux; на Android ещё `cssparser` 0.38.0, `selectors` 0.41.0, `dtoa-short` 0.3.5 (`cargo tree -e normal,no-proc-macro`) | MPL-2.0 | — | транзитивно от Tauri; уведомление по MPL §3.2 — экран «Лицензии» (§39) до первого распространения сборки |
| Android-проект шаблона `tauri android init` (CLI 2.13.0) | П, С | AndroidX и Material, Gradle 9.9.2, AGP 9.5.2, KGP 2.2.10 — как в spike | Apache-2.0 (POM) | `gradle-wrapper.jar` sha256 `497c8c2a…a9c7` — тот же, что в spike; `distributionSha256Sum` дистрибутива 9.9.2 задана и сверена с services.gradle.org (2026-12-13) | шаблон Tauri; сборка вне матрицы Kotlin — риск 10 spike, CI собирает APK при каждом прогоне |
| Jackson (из Android-библиотеки Tauri) | П | BOM `com.fasterxml.jackson:jackson-bom:2.18.13` в `gen/android/app/build.gradle.kts`: `jackson-databind` и `jackson-datatype-json-org` 2.15.3 → 2.18.13 (`gradlew :app:dependencies`) | Apache-2.0 | у 2.15.3 — 15 GHSA, 7 high и 8 medium (databind 5 и 7, core 2 и 1), все исправлены не позже 2.18.11; у модулей 2.18.13 записей GHSA нет (`gh api /advisories?ecosystem=maven&affects=…`, 2026-12-13) | риск 1 spike. С 2.18.13 на A32 работают команды IPC и мост процесса pdf, который разбирает аргументы через Jackson (#104, 2027-01-02, отладочная сборка). Убрать BOM, когда Tauri сам потребует ≥ 2.18.11 |
| `@tauri-apps/cli`, `typescript` (npm) | С | 2.13.0, 7.0.2 — как в spike | Apache-2.0 OR MIT; Apache-2.0 | `package-lock.json` | сборка; во фронтенде npm-зависимостей нет |
| `cargo-deny` | С | 0.22.3; в CI — релизный архив с проверкой sha256 | MIT OR Apache-2.0 | — | правило 10 в CI |
| GitHub Actions `checkout`, `setup-node`, `upload-artifact` | С | закреплены по SHA, те же, что в spike | MIT | — | CI |
| Rust, Node, Android NDK | С | 1.100.1, 26.14.0, r30 30.0.16248370 — как в spike | — | — | сборка |
| WebKitGTK 4.1, `libxdo`, `librsvg` | Сис | пакеты Ubuntu 24.04 в CI; на устройстве — системные | LGPL и др. | — | deb ссылается на системные библиотеки; AppImage не собирается, потому что внёс бы LGPL-библиотеки в пакет (риск 4 spike) |

## Введены в #74

| Зависимость | Роль | Версия | Лицензия | Безопасность и проверка | Причина |
|---|---|---|---|---|---|
| `rusqlite` без функций по умолчанию, с `bundled` | П | `=0.44.0` | MIT | `cargo deny` (строка графа выше): `advisories ok, bans ok, licenses ok, sources ok` (2026-12-13) | хранилище ядра — SQLite через `rusqlite` (DECISION §42, [ADR-0015](adr/0015-core-storage.md)). Функции по умолчанию добавляют сборку SQLite для WASM — в P1 не нужна |
| `libsqlite3-sys` и SQLite из него | П | 0.41.0; SQLite 3.55.0 (`bundled`) | MIT; SQLite — общественное достояние | то же | одна закреплённая SQLite на всех платформах (ADR-0015). Сборка для `aarch64-linux-android` с NDK r30 и `minSdk` 24 проходит, тесты на Android не запускались: устройства не было (2026-12-13) |
| `sha2` | П | `=0.11.3` — как в spike | MIT OR Apache-2.0 | то же; выбор SHA-256 — [модель угроз](specs/security.md#алгоритмы-и-ключи) | кодек вычисляет адреса всех объектов схемы ([codec](specs/codec.md)); хранилищу sha2 нужен только в тестах |
| `cc`, `pkg-config`, `vcpkg` | С | 1.14.0, 0.3.34, 0.2.15 | MIT OR Apache-2.0 | то же | сборка SQLite из исходников (`libsqlite3-sys`) |

## Введены в #75

| Зависимость | Роль | Версия | Лицензия | Безопасность и проверка | Причина |
|---|---|---|---|---|---|
| `pdfium-render` без функций по умолчанию, с `pdfium_8179`, `thread_safe` | П | `=0.9.7` — как в spike | MIT OR Apache-2.0 | `cargo deny` (строка графа #71): `advisories ok, bans ok, licenses ok, sources ok` (2026-12-13); только в `idris-pdf-worker` — `tools/check-workspace.py`, правило 6 | PDFium из Rust в процессе pdf ([ADR-0016](adr/0016-pdf-process.md)). `thread_safe` нужен не ради потоков: в 0.9.7 только с ним `Pdfium::new` вызывает `FPDF_InitLibrary`, без неё первый закрытый документ падает в `CPDF_FontGlobals::Clear` (проверено 2026-12-13) |
| Транзитивно от `pdfium-render` | П | `libloading` 0.9.1, `bitflags`, `bytemuck`, `bytes`, `itertools`, `either`, `log`, `maybe-owned`, `once_cell`, `utf16string`, `byteorder`, `vecmath`, `piston-float` | ISC (`libloading`, разрешена в `deny.toml` как в spike), MIT, MIT OR Apache-2.0, Zlib OR Apache-2.0 OR MIT, Unlicense OR MIT | то же | загрузка библиотеки и типы обёртки. `console_log`, `console_error_panic_hook` в lock только для WASM, в граф целей не входят |
| PDFium `chromium/8179` из `bblanchon/pdfium-binaries` | П | `linux-x64` sha256 `b4766a6b…3f4b`, `android-arm64` `e74f8d3d…9753` — как в spike, `tools/fetch-pdfium.sh`; в APK — через `tools/android-pdf-libs.sh`, только arm64-v8a | BSD-3-Clause + Apache-2.0 и компоненты архива ([DEPENDENCIES spike](../research/spikes/p0/DEPENDENCIES.md), строка PDFium) | sha256 при каждой загрузке. Attestation сборщика и `licenses/` рядом с библиотекой — [#84](https://github.com/sidrlab/Idris/issues/84) | разбор PDF (§42) |
| `landlock` | П (Linux) | `=0.4.8` | MIT OR Apache-2.0 | `cargo deny` — то же | песочница процесса pdf: запрет файловой системы и сети (ADR-0016) |
| `seccompiler` | П (Linux) | `=0.5.0` | Apache-2.0 OR BSD-3-Clause | то же | список запрещённых системных вызовов (ADR-0016); код rust-vmm (Firecracker) без C-библиотеки `libseccomp` |
| `rustix` с `process`, `fs`; на Android в `pdf` — `event`, `fs`, `net`, `pipe`, и с ними же в тестах `pdf` на Linux (dev-зависимость) | П | `=1.1.6`; на Linux `linux-raw-sys` 0.12.1, на Android `errno` 0.3.15 | Apache-2.0 WITH LLVM-exception OR Apache-2.0 OR MIT | то же | в процессе pdf на Linux — rlimits, `PR_SET_DUMPABLE`, `PR_SET_PDEATHSIG`, режим stdin; на Android — rlimits. В `pdf` на Linux — убийство группы процесса pdf; на Android — канал ответа, сокет входа и ожидание с пределом времени (`poll`); те же функции в тестах `pdf` на Linux проверяют сторону ядра на Android с фиктивным `Launcher`, в обычную сборку на Linux они не попадают. Без своего `unsafe`: `unsafe` продукта — `close_range` и точка входа JNI (ADR-0016) |
| `libc` | П (Linux) | `=0.2.191`, уже в графе | MIT OR Apache-2.0 | то же | номера системных вызовов для списка seccomp и вызов `close_range` |
| `enumflags2`, `thiserror` | П (Linux) | 0.7.12, 2.0.21 | MIT OR Apache-2.0 | то же | транзитивно от `landlock` |
| `serde_json` | dev | `=1.0.157`, уже в графе (Tauri) | MIT OR Apache-2.0 | — | тест читает `manifest.json` пары |
| `jni` | П (Android) | `=0.21.1` без функций по умолчанию, уже в графе (Tauri на Android: `tao`, `wry`); транзитивно `jni-sys` 0.3.1 и 0.4.1 (с proc-macro `jni-sys-macros`: `syn`, `quote`, `proc-macro2`, `unicode-ident`), `cesu8`, `cfg-if`, `combine` (`bytes`, `memchr`), `log`, `thiserror` 1; для сборки `walkdir`, `same-file` | MIT OR Apache-2.0; `combine`, `bytes` MIT; `memchr`, `walkdir`, `same-file` Unlicense OR MIT; `unicode-ident` ещё Unicode-3.0 | `cargo deny` — то же | точка входа JNI в cdylib `idris-pdf-worker`, через которую `PdfService` вызывает PDFium (ADR-0016). Только безопасный API крейта; `unsafe` — один экспорт `no_mangle` |
| `serde` с `derive`, `serde_json` в `idris-client` | П (Android) | `=1.0.230`, `=1.0.157`, уже в графе (Tauri) | MIT OR Apache-2.0 | то же | данные моста к `PdfPlugin` (ADR-0016) и JSON самопроверки в debug-сборке |

## Введены в #76

| Зависимость | Роль | Версия | Лицензия | Безопасность и проверка | Причина |
|---|---|---|---|---|---|
| Файлы Unicode Character Database | С; таблица из них — П | 18.0.0, в git: [`crates/graphemes/ucd/`](../crates/graphemes/ucd/SHA256SUMS), там же адрес и sha256 | Unicode-3.0 | суммы и класс каждого скаляра сверяет тест крейта; уведомление для экрана «Лицензии» — [#82](https://github.com/sidrlab/Idris/issues/82) | границы графем ([graphemes](specs/graphemes.md#данные)) |
| `sha2` в тестах `idris-graphemes` | С | `=0.11.3`, уже в графе (#74) | MIT OR Apache-2.0 | `cargo deny` | суммы файлов Unicode |
| `field-offset` (транзитивно: Tauri → `gtk` на Linux) | П | 0.3.6 → 0.3.8 в `Cargo.lock` | MIT OR Apache-2.0 | 2026-12-27 автор отозвал 0.3.2–0.3.7, поэтому `cargo deny` отклонял 0.3.6. Причина — [use-after-free](https://github.com/Diggsey/rust-field-offset/issues/31) в безопасном коде; 0.3.8 её исправляет и убирает `build.rs`. Код 0.3.8 сравнён с 0.3.6; `cargo deny`, clippy и тесты проходят (2026-12-29) | отозванная версия |

Выбраны для [signer и V4](specs/signer.md#решения) и проверены до кода, 2026-12-30. `ed25519-dalek` и `curve25519-dalek` вошли с кодом `idris-verifier`, `zeroize`, `getrandom` и `dbus-secret-service` — с `idris-signer`. `cargo deny` с `deny.toml` продукта запущен на отдельном пробном проекте с этими версиями: `advisories ok, bans ok, licenses ok, sources ok`. В OSV записей о них нет.

| Зависимость | Роль | Версия | Лицензия | Безопасность и проверка | Причина |
|---|---|---|---|---|---|
| `ed25519-dalek` с `fast`, в signer ещё и `zeroize`; транзитивно `ed25519` и `signature` 3.0.0, `subtle` 2.6.1 | П | `=3.0.0` | BSD-3-Clause, `subtle` тоже; `ed25519` и `signature` — Apache-2.0 OR MIT | sha256 архива сходится с индексом crates.io. Прочитаны `verify_strict`, чтение S и ключа, `Drop`: S сверяется с порядком группы, точки малого порядка отклоняются, R сравнивается байтами, seed затирается. `VerifyingKey::from_bytes` принимает и неканоническую запись точки, поэтому её проверяет `ReleaseKey` в `idris-verifier` | подпись и V4 |
| `curve25519-dalek`; на x86_64 ещё `curve25519-dalek-derive` 0.1.1 | П | не ниже 5.1.1 | BSD-3-Clause; `-derive` — MIT/Apache-2.0 | sha256 сходится. RUSTSEC-2026-0620 исправлена в 5.1.0; 5.1.1 исправляет только сборку для AVX-512. Нижняя граница — в `deny.toml` | арифметика `ed25519-dalek` |
| `dbus-secret-service` без функций; транзитивно `zeroize_derive` 1.5.0, `dbus` 0.9.12 и `libdbus-sys` 0.2.7 уже в графе (Tauri) | П (Linux) | `=4.2.1` | MIT OR Apache-2.0 | sha256 сходится. Прочитаны сеанс, поиск, чтение и запись секрета, окно с паролем; обёртки вызовов D-Bus (`src/proxy`) — нет. `unsafe` — только в соединении с пределом времени. `get_secret` отдаёт обычный `Vec<u8>`, затирает его signer. По истечении предела окно с паролем библиотека не закрывает, хотя её описание это обещает | Secret Service на Linux |
| Векторы Ed25519: Wycheproof `ed25519_test.json` (коммит `cb2308fa`) и `cases.json` из `ed25519-speccheck` (`65519336`, «Taming the many EdDSAs») | С | в git в другой форме: [`vectors.txt`](../crates/verifier/tests/ed25519/vectors.txt), адреса и sha256 — в [`vectors.py`](../crates/verifier/tests/ed25519/vectors.py) рядом | Apache-2.0, оба набора; текст лицензии — `crates/verifier/LICENSE` | ответы вычислены из правила контракта, а не взяты из наборов. Из пяти векторов RFC 8032 §7.1 четыре есть в Wycheproof; пятый, `SHA(abc)`, не взят: в RFC лицензия на код не названа | краевые случаи подписи |
| `jni` в `idris-signer` | П (Android) | `=0.21.1`, уже в графе (#75) | MIT OR Apache-2.0 | как в #75; только безопасный API крейта. `convert_byte_array` отдаёт обычный `Vec`, затирает его signer | Android Keystore ([причина](specs/signer.md#решения)) |
| `libdbus` | Сис | системная, `vendored` не включена | (AFL-2.1 OR GPL-2.0-or-later) AND GPL-2.0-or-later — у пакета Fedora | — | уже нужна Tauri |
| `zeroize` с `alloc`, `getrandom` | П | `=1.9.2`; `=0.4.4`, уже в графе | Apache-2.0 OR MIT | — | затирание seed; 32 случайных байта от ОС для seed и `rqid` |

## Введены в #78

Проверены до кода, 2026-12-31.

| Зависимость | Роль | Версия | Лицензия | Безопасность и проверка | Причина |
|---|---|---|---|---|---|
| `serde` без `derive`, `serde_json` в `idris-package`; транзитивно `serde_core` 1.0.230, `itoa` 1.0.19, `memchr` 2.8.4, `zmij` 1.0.23 | П | `=1.0.230`, `=1.0.157`, уже в графе (Tauri) | MIT OR Apache-2.0; `memchr` — Unlicense OR MIT, `zmij` — MIT | sha256 архивов сходятся с `Cargo.lock`, в OSV записей о них нет. Прочитаны разбор чисел и структур, предел вложенности (128; функция `unbounded_depth`, включённая Tauri, его сама не снимает) и сборочные скрипты: сети нет, пишут только в `OUT_DIR`, запускают только `rustc --version`. Платформы — те же, что у Tauri. Не взяты `derive`: он принимает массив вместо объекта, а `null` — за пропущенное поле; и `Value`: из повторных полей он молча оставляет последнее | чтение `manifest.json` [книжного пакета](specs/book-package.md) |

## Открыто

- **Арабский на Linux зависит от шрифтов системы.** Приложение шрифт не встраивает. На машине владельца WebKitGTK подставлял для арабского GNU FreeFont, и буквы не соединялись. Исправлено только на этой машине: Amiri в `~/.local/share/fonts` и правило fontconfig, которое ставит Noto Arabic и Amiri раньше FreeFont (2026-12-13). Встраивать ли шрифт в приложение (spike встраивал Amiri 1.003, OFL-1.1), решается вместе с отображением текста источника.
