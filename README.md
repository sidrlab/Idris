# Idris — إدريس

Intelligent Islamic Digital Library and Research Environment.

Кроссплатформенная среда поиска, чтения, перевода, комментирования и исследования исламского письменного наследия. В центре интерфейса — оригинальная книга, а не сгенерированный ответ.

- [VISION.md](VISION.md) — назначение, принципы, исследовательская цель R6.
- [AGENTS.md](AGENTS.md) — карта документов и правила работы.
- [ROADMAP.md](ROADMAP.md#статус) — этапы и их статус.

Лицензии: код — MPL-2.0, кроме крейта проверяющего модуля evidence-core (`crates/verifier`) под Apache-2.0 ([DECISION §31](docs/architecture-v0.2/DECISION.md#31-2026-12-06--лицензия-проверяющего-модуля-серверный-корпус-d05)), документация и данные — CC BY 4.0 ([DECISION §39](docs/architecture-v0.2/DECISION.md#39-2026-12-12--лицензии-mpl-20-для-кода-cc-by-40-для-документации-и-данных)); подробности — [LICENSE-DATA.md](LICENSE-DATA.md).

## Сборка

Rust workspace (`crates/`, `apps/client` на Tauri 2) с инструментами spike P0: Rust из `rust-toolchain.toml`, Node из `apps/client/.node-version`, для Android — SDK и NDK (`NDK_HOME`). Те же шаги выполняет CI [product](.github/workflows/product.yml) — по тегу, когда подзадаче он нужен (DECISION §44); зависимости и их проверка — [docs/dependencies.md](docs/dependencies.md).

```sh
tools/fetch-pdfium.sh                      # закреплённый PDFium для процесса pdf (ADR-0016)
cargo test --workspace --locked
python3 -I tools/check-workspace.py        # направление зависимостей, лицензии крейтов, SPDX
cargo deny --locked check licenses advisories bans sources
cd apps/client && npm ci && npm run build:ui && npm run test:ui
npx tauri dev                              # Linux
npx tauri android build --debug --apk      # Android; Gradle собирает и библиотеки процесса pdf (tools/android-pdf-libs.sh)
tools/android-pdf-check.sh                 # процесс pdf на телефоне arm64 по adb (ADR-0016)
```
