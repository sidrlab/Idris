# Idris — إدريس

Intelligent Islamic Digital Library and Research Environment.

Кроссплатформенная среда поиска, чтения, перевода, комментирования и исследования исламского письменного наследия. В центре интерфейса — оригинальная книга, а не сгенерированный ответ.

- [VISION.md](VISION.md) — назначение, принципы, исследовательская цель R6.
- [AGENTS.md](AGENTS.md) — карта документов и правила работы.
- [ROADMAP.md](ROADMAP.md#статус) — этапы и их статус.

Лицензии: код — MPL-2.0, кроме крейта проверяющего модуля evidence-core (`crates/verifier`) под Apache-2.0 ([DECISION §31](docs/architecture-v0.2/DECISION.md#31-2026-12-06--лицензия-проверяющего-модуля-серверный-корпус-d05)), документация и данные — CC BY 4.0 ([DECISION §39](docs/architecture-v0.2/DECISION.md#39-2026-12-12--лицензии-mpl-20-для-кода-cc-by-40-для-документации-и-данных)); подробности — [LICENSE-DATA.md](LICENSE-DATA.md).

## Сборка

Rust workspace (`crates/`, `apps/client` на Tauri 2) с инструментами spike P0: Rust из `rust-toolchain.toml`, Node из `apps/client/.node-version`, для Android — SDK и NDK (`NDK_HOME`). Зависимости и их проверка — [docs/dependencies.md](docs/dependencies.md).

```sh
tools/fetch-pdfium.sh                      # закреплённый PDFium для процесса pdf (ADR-0016)
cd apps/client && npm ci
npx tauri dev                              # Linux
npx tauri android build --debug --apk --target aarch64  # Android, только arm64; Gradle собирает и библиотеки процесса pdf (tools/android-pdf-libs.sh)
```

## Проверки

Перед сдачей подзадачи с кодом — все одной командой; сами проверки перечислены в [скрипте](tools/check.sh):

```sh
tools/check.sh
```

Быстрые из них запускает сам git. В каждом клоне один раз:

```sh
git config core.hooksPath .githooks
```

Перед commit — формат, документы и правила workspace; перед push, если в нём есть Rust, — clippy всего workspace. Обходить их (`--no-verify`) — только с причиной в отчёте.

Только документы — `python3 -I tools/check-docs.py` (локальные ссылки и якоря). CI [product](.github/workflows/product.yml) выполняет те же проверки, кроме документов, — по тегу, когда подзадаче он нужен (DECISION §44).

Если менялся процесс pdf на Android — ещё `tools/android-pdf-check.sh` на телефоне arm64 по adb (ADR-0016), если хранилище ключей на Android — `tools/android-signer-check.sh`; в CI их нет.
