# Лицензии Idris: что чем покрывается

Решения владельца — [DECISION §26](docs/architecture-v0.2/DECISION.md#26-2026-12-06--лицензии-юрисдикция-права-на-контент), [§31](docs/architecture-v0.2/DECISION.md#31-2026-12-06--лицензия-проверяющего-модуля-серверный-корпус-d05) и [§39](docs/architecture-v0.2/DECISION.md#39-2026-12-12--лицензии-mpl-20-для-кода-cc-by-40-для-документации-и-данных). Idris — некоммерческий проект: это политика проекта, а не условие лицензий.

| Что | Лицензия |
|---|---|
| Исходный код, доказательства Rocq, сценарии, конфигурация сборки | [MPL-2.0](LICENSE) |
| Крейт проверяющего модуля evidence-core ([ADR-0012](docs/adr/0012-open-core-web.md)) | [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0) |
| `verification/evidence-agent/refinement/lib/Primitives.v` и её продолжения `verification/evidence-agent/refinement/admitq/lib/Primitives.v` и `verification/evidence-agent/refinement/gatea/lib/Primitives.v`: имена и часть определений из Aeneas | [Apache-2.0](verification/evidence-agent/refinement/lib/LICENSE) |
| Документация (файлы Markdown, кроме `LICENSE*`, и изображения в `docs/`) | [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode) |
| Данные и разметка, созданные проектом: **Frame**, **Anchor**, результаты **Alignment**, глоссарии перевода, синтетические fixtures | [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode) |

Если данные получены из источника, лицензия которого ставит условия, действуют и условия источника: например, данные по текстам корпуса OpenITI подпадают под NC и SA его лицензии CC BY-NC-SA 4.0 ([условия библиотек](research/libraries/TERMS_2026-12-06.md)).

Уведомление MPL-2.0 для кода — этот корневой `LICENSE`; новые файлы продуктового кода несут строку `SPDX-License-Identifier: MPL-2.0`.

Не покрываются ни одной из лицензий Idris:

- **Тексты и факсимиле источников** и метаданные библиотек: права остаются у правообладателей, операции с ними разрешает политика прав ([security](docs/specs/security.md)), а не лицензия Idris. Материал в общественном достоянии или с явным разрешением распространять (например, эталонная пара P0-source) хранится с записанным основанием и условиями разрешения; лицензия Idris на него не распространяется.
- **Annotation** пользователя: принадлежит пользователю. При экспорте или публикации пользователь сам выбирает лицензию (по умолчанию CC BY 4.0); цитаты источника в ней проходят проверку прав как передача третьим лицам.

Имя и знак «Idris إدريس» лицензиями не передаются.
