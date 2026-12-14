# Исходные материалы экспертизы

Снимок на 2026-12-14. Все команды ниже выполняются от корня репозитория. Используй точные SHA, даже если ветки продвинулись.

| Материал | Коммит | Что читать |
|---|---|---|
| База ветки экспертизы | `96e03c64028f8984e9626aa39644a58f17a60e52` | [DECISION §10.1–10.2](../../../docs/architecture-v0.2/DECISION.md#10-приёмка-w2-нормативные-errata-a1-r5-и-разрешение-w3), [PROOF_PLAN](../../../verification/evidence-agent/PROOF_PLAN.md), [проверка Rocq](../../../verification/evidence-agent/README.md) |
| `e0a-a1-r5-frozen` | `474ea4e340b28c14b8a61ce51185461ad15be751` | [A1-r5](../A1_SPECIFICATION_R5_CANDIDATE.md) с обоими нормативными уточнениями §10 |
| `e0a-w8-accepted` | `34f4b7dce0afd70b010084e6d8554bf779b226ad` | [Исходники Rocq](../../../verification/evidence-agent/rocq/) W0–W8, включая формулировки и аудиты |
| Продукт P1 | `efea310aa55622df20abddb3bf63d92778f74938` | VISION, ARCHITECTURE, DECISION §§14, 42–48, ADR и docs/specs по своей теме |

В рабочем дереве на шаге 00 blob A1-r5 — `ac7cbdbecb2ff2bf871a76edd3e95ea0c8abbec5`. Сравнения ниже не показали различий. Это проверка исходных файлов. Сборка и проверка доказательств на шаге 00 не выполнялись.

```sh
git diff --exit-code e0a-a1-r5-frozen 96e03c6 -- research/evidence-agent/A1_SPECIFICATION_R5_CANDIDATE.md
git diff --exit-code e0a-w8-accepted 96e03c6 -- 'verification/evidence-agent/rocq/*.v'
git diff --exit-code 96e03c6 efea310 -- research/evidence-agent/A1_SPECIFICATION_R5_CANDIDATE.md verification/evidence-agent/rocq
```

## Как читать продукт

В рабочей копии экспертизы отсутствуют ADR-0014–0016, отличаются ADR-0013, domain.md и security.md. Используй Git без смены ветки. Пример чтения нужных диапазонов из одного снимка:

```sh
product=efea310aa55622df20abddb3bf63d92778f74938
git show "$product:docs/architecture-v0.2/DECISION.md" | sed -n '355,450p'
git ls-tree --name-only "$product:docs/adr"
git show "$product:docs/adr/0015-core-storage.md" | nl -ba | sed -n '1,60p'
```

Перед работой проверь ветку, доступность нужных объектов и локальные изменения в читаемых исходниках. Если рабочая копия отличается, читай материал через `git show SHA:путь`. Не подменяй недоступный объект свежей версией. Ссылки в заключениях давай в виде SHA, пути, раздела и при необходимости строк или имени определения. Для продукта различай принятое решение, проект контракта и наблюдение о коде.
