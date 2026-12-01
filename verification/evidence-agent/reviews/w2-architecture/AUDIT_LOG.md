# Фактические результаты проверок

- GitHub compare approved base..candidate: 3 commits, 25 files, +1776/-1; точный head PR15 и base подтверждены. Все 25 патчей получены.
- Git blob comparisons: W0 18/18 unchanged; W1 30/30 unchanged (29 project plus IndependentW1R5). Frozen r4 f549e4266778ed9e96235ba97fa9ad2c38f915f8; r5 ac7cbdbecb2ff2bf871a76edd3e95ea0c8abbec5 — identical. Все 47 project .v присутствуют в _CoqProject.
- Граф зависимости из фактического candidate CI: 48 nodes, 0 cycles, 0 missing local dependencies, 0 forbidden paths from Spec to Alg/GateA. Лексический поиск по новым модулям и релевантным W1 файлам без запрещенных глобальных объявлений; candidate CI осуществляет дополнительный исходный аудит. Print Assumptions и rocq check — основное свидетельство замыкания заявленных результатов.
- Candidate https://github.com/sidrlab/Idris/actions/runs/46741245797 job 142978700666: completed/success, head 5d7f13cd73c1db1ba99dd4f59d2b6066358fd704. 637 строк полученного журнала; 68 Closed under the global context с повторами, в том числе 18 W2. 59 Example declarations. Rocq 9.1.1. Успешный silent kernel check установлен по прохождению fail-fast script; mutant sort_uniq→sort отвергнут.
- Independent https://github.com/sidrlab/Idris/actions/runs/46744700638 job 142991077324: completed/success, head 8824b85a0f97ca4b783a7a49c006149b341b2692; 9 примеров, 4 аудита Closed under the global context, kernel check success; omit_anchor_lease и bypass_display отвергнуты на предназначенных примерах. Файл INDEPENDENT_CI_EXCERPT.log — реальные строки журнала.
- Finite-model experiment executed independently: 28 928 page cases, 21 845 segment cases, zero differences; 12 mutants caught. Exact machine results: FINITE_MODEL_RESULTS.json. Это модель JS, не Rocq.
- Локальная среда чата не имеет Rocq, Docker, opam и доступного git clone; локальная независимая сборка не заявляется. Собственная сборка в GitHub Actions выполнена и завершена успешно. Не все ранее принятые доказательства повторно семантически рецензированы, а E0b не является объектом настоящей экспертизы.

Отдельный review workflow выполняет проверку, не меняя кандидата; мутации локальны временной копии.
