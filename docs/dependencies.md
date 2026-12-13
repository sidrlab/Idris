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
| Jackson (из Android-библиотеки Tauri) | П | BOM `com.fasterxml.jackson:jackson-bom:2.18.13` в `gen/android/app/build.gradle.kts`: `jackson-databind` и `jackson-datatype-json-org` 2.15.3 → 2.18.13 (`gradlew :app:dependencies`) | Apache-2.0 | у 2.15.3 — 15 GHSA, 7 high и 8 medium (databind 5 и 7, core 2 и 1), все исправлены не позже 2.18.11; у модулей 2.18.13 записей GHSA нет (`gh api /advisories?ecosystem=maven&affects=…`, 2026-12-13) | риск 1 spike. Приложение с 2.18.13 запускается на A32; IPC на Android в #71 нет, поэтому совместимость под IPC проверяет первая подзадача с командой IPC. Убрать BOM, когда Tauri сам потребует ≥ 2.18.11 |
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
| `sha2` | П | `=0.11.3` — как в spike | MIT OR Apache-2.0 | то же; выбор SHA-256 — [модель угроз](specs/security.md#алгоритмы-и-ключи) | хранилище заново вычисляет адрес ревизии Π (S2) |
| `cc`, `pkg-config`, `vcpkg` | С | 1.14.0, 0.3.34, 0.2.15 | MIT OR Apache-2.0 | то же | сборка SQLite из исходников (`libsqlite3-sys`) |

## Открыто

- **Арабский на Linux зависит от шрифтов системы.** Приложение шрифт не встраивает. На машине владельца WebKitGTK подставлял для арабского GNU FreeFont, и буквы не соединялись. Исправлено только на этой машине: Amiri в `~/.local/share/fonts` и правило fontconfig, которое ставит Noto Arabic и Amiri раньше FreeFont (2026-12-13). Встраивать ли шрифт в приложение (spike встраивал Amiri 1.003, OFL-1.1), решается вместе с отображением текста источника.
