# Единая библиография фундаментального исследования Idris

## Аннотация

Единая выверенная библиография всех научных работ, стандартов, корпусов, репозиториев, продуктов и технических спецификаций, на которые ссылаются четырнадцать документов `research/foundations/`. Это десять исследований этапов I–II и четыре новых документа этапа III, не считая самой библиографии и отчётов этапов. На этапе III каждая запись сверена автоматическими запросами к реестрам метаданных, а опорные утверждения — с аннотациями или текстом первоисточника. Ни одна цитируемая работа не оказалась несуществующей. Найдено и исправлено 29 ошибок и неточностей: год, название, место публикации, мёртвые адреса. Снято одно утверждение, которого нет в первоисточнике (число ошибочных доказательств, найденных CeTA). Три утверждения понижены до рабочего пересказа: их источники проверены только по метаданным, а текст не перечитан.

## 1. Методология сверки

**Даты.** 2026-11-29 и 2026-11-30. Все адреса проверены в эти даты.

**Процедура.** Скрипты на Python из рабочего каталога сессии (вне репозитория) выполнили следующие шаги.

1. Для DOI — запрос `api.crossref.org/works/{doi}`; для DOI Zenodo и Mendeley Data — `api.datacite.org/dois/{doi}`.
2. Для ACL Anthology — BibTeX `aclanthology.org/{id}.bib` и аннотация со страницы `aclanthology.org/{id}/`.
3. Для arXiv — `export.arxiv.org/api/query?id_list=…`: название, авторы, даты, комментарий, аннотация.
4. Для записей без идентификатора — поиск `api.openalex.org/works?search=…` и `api.crossref.org/works?query.bibliographic=…`; для книг — `openlibrary.org/search.json`; для части аннотаций — `api.semanticscholar.org`.
5. Для веб-ресурсов — HTTP GET и фиксация кода ответа (191 из 196 извлечённых адресов; исключены примеры `example.org` и адреса пространств имён).
6. Для опорных чисел — поиск фрагмента в аннотации; для трёх работ — в PDF через `pdftotext` (Mr. TyDi, ACDC, CeTA).
7. Для лицензий программных компонентов — `api.github.com/repos/{owner}/{repo}/license` и чтение файла лицензии.

Название сравнивалось после нормализации регистра и диакритики, первый автор — по фамилии, год — с допуском ±1 (препринт и публикация). Все расхождения разобраны вручную.

**Уровни проверки** (колонка «Статус»):

| Код | Значение |
|---|---|
| П | Первичный текст прочитан в релевантной части на этапе II; на этапе III не перечитывался |
| Т | Опорное утверждение сверено с аннотацией или текстом первоисточника на этапе III; найден подтверждающий фрагмент |
| М | Метаданные сверены с реестром на этапе III (в скобках — реестр); содержание не перепроверялось |
| Р | Веб-ресурс отвечает HTTP 200; содержание учитывается только в объёме цитируемого утверждения этапов I–II |
| Р× | Автоматическое получение отклонено (403) или не завершилось (тайм-аут); существование подтверждено иным путём, если он указан |
| Рц | Подтверждено независимой рецензией этапа I или II |

**Критерии включения.** Работа или ресурс прямо цитируется хотя бы в одном документе `research/foundations/`, и его существование и метаданные подтверждены хотя бы одним реестром или первичной страницей. Сомнительные записи исключаются, а не угадываются.

**Ограничения.** Совпадение метаданных не подтверждает содержательных утверждений, приписанных работе. Поэтому статус «М» без «Т» или «П» означает: работа существует и описана верно, но пересказ её содержания не перепроверен. Код HTTP 200 не означает, что прочитаны условия использования. Тайм-аут не означает, что ресурс недоступен.

## 2. Итоги сверки

| Показатель | Значение |
|---|---|
| Записей научных работ и книг (строк раздела 3) | 156 |
| Из них с метаданными, подтверждёнными реестром | 156 |
| Опорных утверждений, сверенных с аннотацией или текстом (раздел 7) | 51 |
| Из них подтверждено | 47 |
| Не подтверждено первоисточником и снято | 1 |
| Понижено до рабочего пересказа | 3 |
| Уникальных веб-адресов извлечено; проверено (без примеров example.org и пространств имён) | 196; 191 |
| HTTP 200 | 164 |
| 403 (отказ автоматическому получению) | 14, из них 7 — DOI-редиректы издателей при подтверждённых метаданных |
| Тайм-аут или неразрешимый адрес | 5 |
| 404 | 4, из них 2 — мёртвые страницы (заменены), 1 — базовый адрес API Qaf, 1 — артефакт разбора скобки в DOI |
| 405 на GET | 3 — конечные точки MCP, ответ ожидаем |
| Исправлений метаданных и адресов | 29 (раздел 8) |

## 3. Научные публикации и книги

Колонка «Где» — документы-источники: AR — ARABIC_RETRIEVAL, TA — TEXT_ALIGNMENT, DA — DIGITAL_ANNOTATION, LR — LIBRARY_REGISTRY, AL — API_AND_LICENSING, RW — RELATED_WORK, KR — KNOWLEDGE_REPRESENTATION, EG — EVIDENCE_GROUNDED_AI, FV — FORMAL_VERIFICATION, SN — SCIENTIFIC_NOVELTY, AU — ARCHITECTURE_AUDIT, RE — RECOMMENDATIONS, OP — OPEN_PROBLEMS, ES — EXECUTIVE_SUMMARY. Синонимы локальных идентификаторов указаны через «=».

### 3.1 RAG, атрибуция и проверка утверждений

| ID | Запись | Идентификатор | Статус | Где |
|---|---|---|---|---|
| RW14 = EG1 | Lewis, Perez, Piktus et al. (2020). Retrieval-Augmented Generation for Knowledge-Intensive NLP Tasks. NeurIPS 2020 | arXiv:2005.11401 | М (arXiv, OpenAlex); Р× страница NeurIPS (тайм-аут) | RW, EG |
| RW15 = EG2 | Gao, Yen, Yu, Chen (2023). Enabling Large Language Models to Generate Text with Citations. EMNLP 2023, pp. 6465–6488 | ACL 2023.emnlp-main.398 | М (ACL), Т | RW, EG |
| RW16 = EG3 | Min, Krishna, Lyu et al. (2023). FActScore: Fine-grained Atomic Evaluation of Factual Precision in Long Form Text Generation. EMNLP 2023, pp. 12076–12100 | ACL 2023.emnlp-main.741 | М (ACL) | RW, EG, SN |
| RW17 | Saad-Falcon, Khattab, Potts, Zaharia (2024). ARES: An Automated Evaluation Framework for Retrieval-Augmented Generation Systems. NAACL 2024, pp. 338–354 | ACL 2024.naacl-long.20 | М (ACL) | RW |
| RW18 | Liu, Lin, Hewitt et al. (2024). Lost in the Middle: How Language Models Use Long Contexts. TACL 12, pp. 157–173 | ACL 2024.tacl-1.9 | М (ACL), Т | RW |
| EG4 | Liu, Zhang, Liang (2023). Evaluating Verifiability in Generative Search Engines. Findings of EMNLP 2023, pp. 7001–7025 | ACL 2023.findings-emnlp.467 | М (ACL), Т | EG, AU, OP |
| EG5 | Rashkin, Nikolaev, Lamm et al. (2023). Measuring Attribution in Natural Language Generation Models. Computational Linguistics 49(4):777–840 | doi:10.1162/coli_a_00486 | М (Crossref) | EG, SN |
| EG6 | Bohnet, Tran, Verga et al. (2022). Attributed Question Answering: Evaluation and Modeling for Attributed Large Language Models | arXiv:2212.08037 | М (arXiv) | EG |
| EG7 | Wallat, Heuss, de Rijke, Anand (2025). Correctness is not Faithfulness in Retrieval Augmented Generation Attributions. ICTIR '25, pp. 22–32 | doi:10.1145/3731120.3744592; arXiv:2412.18004 | М (Crossref, arXiv), Т | EG |
| EG8 | Thorne, Vlachos, Christodoulopoulos, Mittal (2018). FEVER: a Large-scale Dataset for Fact Extraction and VERification. NAACL 2018, pp. 809–819 | ACL N18-1074 | М (ACL) | EG |
| EG9 | Wadden, Lin, Lo et al. (2020). Fact or Fiction: Verifying Scientific Claims. EMNLP 2020, pp. 7534–7550 | ACL 2020.emnlp-main.609 | М (ACL) | EG |
| EG10 | Honovich, Aharoni, Herzig et al. (2022). TRUE: Re-evaluating Factual Consistency Evaluation. NAACL 2022, pp. 3905–3920 | ACL 2022.naacl-main.287 | М (ACL) | EG |
| EG11 | Laban, Schnabel, Bennett, Hearst (2022). SummaC: Re-Visiting NLI-based Models for Inconsistency Detection in Summarization. TACL 10, pp. 163–177 | ACL 2022.tacl-1.10 | М (ACL) | EG |
| EG12 | Zha, Yang, Li, Hu (2023). AlignScore: Evaluating Factual Consistency with A Unified Alignment Function. ACL 2023, pp. 11328–11348 | ACL 2023.acl-long.634 | М (ACL) | EG |
| EG13 | Tang, Laban, Durrett (2024). MiniCheck: Efficient Fact-Checking of LLMs on Grounding Documents. EMNLP 2024, pp. 8818–8847 | ACL 2024.emnlp-main.499 | М (ACL) | EG |
| EG14 | Gururangan, Swayamdipta, Levy et al. (2018). Annotation Artifacts in Natural Language Inference Data. NAACL 2018, pp. 107–112 | ACL N18-2017 | М (ACL) | EG |
| EG15 | McCoy, Pavlick, Linzen (2019). Right for the Wrong Reasons: Diagnosing Syntactic Heuristics in Natural Language Inference. ACL 2019, pp. 3428–3448 | ACL P19-1334 | М (ACL) | EG |
| EG16 | Pavlick, Kwiatkowski (2019). Inherent Disagreements in Human Textual Inferences. TACL 7, pp. 677–694 | ACL Q19-1043; doi:10.1162/tacl_a_00293 | М (ACL), Т | EG, AU, OP |
| EG17 | Conneau, Rinott, Lample et al. (2018). XNLI: Evaluating Cross-lingual Sentence Representations. EMNLP 2018, pp. 2475–2485 | ACL D18-1269 | М (ACL) | EG, OP |
| EG18 | Manakul, Liusie, Gales (2023). SelfCheckGPT: Zero-Resource Black-Box Hallucination Detection for Generative Large Language Models. EMNLP 2023, pp. 9004–9017 | ACL 2023.emnlp-main.557 | М (ACL) | EG |
| EG19 | Dhuliawala, Komeili, Xu et al. (2024). Chain-of-Verification Reduces Hallucination in Large Language Models. Findings of ACL 2024, pp. 3563–3578 | ACL 2024.findings-acl.212 | М (ACL) | EG |
| EG20 | Asai, Wu, Wang, Sil, Hajishirzi (2023). Self-RAG: Learning to Retrieve, Generate, and Critique through Self-Reflection | arXiv:2310.11511 | М (arXiv), Т; площадка ICLR 2024 — по этапу II, не перепроверена | EG |
| EG21 | Gao, Dai, Pasupat et al. (2023). RARR: Researching and Revising What Language Models Say, Using Language Models. ACL 2023, pp. 16477–16508 | ACL 2023.acl-long.910 | М (ACL) | EG |
| EG22 | Huang, Chen, Mishra et al. (2024). Large Language Models Cannot Self-Correct Reasoning Yet. ICLR 2024 | arXiv:2310.01798 | М (arXiv, комментарий «ICLR 2024»), Т | EG |
| EG23 | Zheng, Chiang, Sheng et al. (2023). Judging LLM-as-a-Judge with MT-Bench and Chatbot Arena. NeurIPS 2023 Datasets and Benchmarks | arXiv:2306.05685 | М (arXiv) | EG |
| EG24 | Panickssery, Bowman, Feng (2024). LLM Evaluators Recognize and Favor Their Own Generations. NeurIPS 2024 | arXiv:2404.13076 | М (arXiv, OpenAlex), Т | EG, OP |
| RW11 | Nicholson, Mordaunt, Lopez et al. (2021). scite: A smart citation index that displays the context of citations and classifies their intent using deep learning. Quantitative Science Studies 2(3):882–898 | doi:10.1162/qss_a_00146 | М (Crossref) | RW |

### 3.2 Неопределённость, воздержание, статистические гарантии

| ID | Запись | Идентификатор | Статус | Где |
|---|---|---|---|---|
| EG25 | Farquhar, Kossen, Kuhn, Gal (2024). Detecting hallucinations in large language models using semantic entropy. Nature 630(8017):625–630 | doi:10.1038/s41586-024-07421-0 | М (Crossref), Т | EG |
| EG26a | Geifman, El-Yaniv (2017). Selective Classification for Deep Neural Networks. NeurIPS 2017 | arXiv:1705.08500 | М (arXiv, OpenAlex), Т | EG, RE |
| EG26b | El-Yaniv, Wiener (2010). On the Foundations of Noise-free Selective Classification. JMLR 11 | OpenAlex (JMLR без DOI) | М (OpenAlex) | EG |
| EG27a | Vovk, Gammerman, Shafer (2005). Algorithmic Learning in a Random World. Springer; 2-е изд. 2022 | doi:10.1007/b106715; 2-е изд. doi:10.1007/978-3-031-06649-8 | М (Crossref) | EG, RE |
| EG27b | Angelopoulos, Bates (2023). Conformal Prediction: A Gentle Introduction. Foundations and Trends in Machine Learning 16(4):494–591 | doi:10.1561/2200000101; arXiv:2107.07511 | М (Crossref, arXiv) | EG |
| EG28 | Mohri, Hashimoto (2024). Language Models with Conformal Factuality Guarantees. ICML 2024, PMLR 235:36029–36047 | PMLR v235/mohri24a; arXiv:2402.10978 | М (arXiv), Р, Т | EG, SN, AU, OP |
| EG29 | Angelopoulos, Bates, Fisch, Lei, Schuster (2024). Conformal Risk Control. ICLR 2024 | arXiv:2208.02814 | М (arXiv, OpenAlex) | EG |
| EG30 | Cherian, Gibbs, Candès (2024). Large language model validity via enhanced conformal prediction methods. NeurIPS 2024 | arXiv:2406.09714 | М (arXiv) | EG |
| EG31 | Kamath, Jia, Liang (2020). Selective Question Answering under Domain Shift. ACL 2020, pp. 5684–5696 | ACL 2020.acl-main.503 | М (ACL), Т | EG, OP |
| EG32 | Wen, Yao, Feng et al. (2025). Know Your Limits: A Survey of Abstention in Large Language Models. TACL | doi:10.1162/tacl_a_00754; arXiv:2407.18418 | М (Crossref, arXiv) | EG |
| SN1 | Rubin-Toles, Gambhir, Ramji, Roth, Goel (2025). Conformal Language Model Reasoning with Coherent Factuality. ICLR 2025 | arXiv:2505.17126 | М (arXiv, OpenAlex), Т, Рц; Р× страница proceedings.iclr.cc (тайм-аут) | SN, AU, OP |
| SN2 | Stutz, Roy, Matejovicova et al. (2023). Conformal prediction under ambiguous ground truth. TMLR | arXiv:2307.09302 | М (arXiv, OpenAlex), Т | SN, OP |

### 3.3 Пределы генерации

| ID | Запись | Идентификатор | Статус | Где |
|---|---|---|---|---|
| EG48 | Kalai, Vempala (2024). Calibrated Language Models Must Hallucinate. STOC '24, pp. 160–171 | doi:10.1145/3618260.3649777; arXiv:2311.14648 | М (Crossref, arXiv), Т | EG |
| EG49 | Xu, Jain, Kankanhalli (2024). Hallucination is Inevitable: An Innate Limitation of Large Language Models | arXiv:2401.11817 | М (arXiv), Т | EG |
| EG50 | Kalai, Nachum, Vempala, Zhang (2025). Why Language Models Hallucinate | arXiv:2509.04664 | М (arXiv), Т | EG |

### 3.4 Нейросимволика, логика, прагматика, философия языка

| ID | Запись | Идентификатор | Статус | Где |
|---|---|---|---|---|
| EG33 | Kautz (2022). The Third AI Summer: AAAI Robert S. Engelmore Memorial Lecture. AI Magazine 43(1):105–125 | doi:10.1002/aaai.12036 | М (Crossref); утверждение о таксономии в аннотации не найдено, понижено | EG |
| EG34 | Garcez, Lamb (2023). Neurosymbolic AI: the 3rd wave. Artificial Intelligence Review 56(11):12387–12406 | doi:10.1007/s10462-023-10448-w | М (Crossref) | EG |
| EG35 | Manhaeve, Dumančić, Kimmig, Demeester, De Raedt (2018). DeepProbLog: Neural Probabilistic Logic Programming. NeurIPS 2018 | arXiv:1805.10872 | М (arXiv, OpenAlex) | EG |
| EG36 | Badreddine, d'Avila Garcez, Serafini, Spranger (2022). Logic Tensor Networks. Artificial Intelligence 303:103649 | doi:10.1016/j.artint.2021.103649 | М (Crossref) | EG |
| EG37 | Olausson, Gu, Lipkin et al. (2023). LINC: A Neurosymbolic Approach for Logical Reasoning by Combining Language Models with First-Order Logic Provers. EMNLP 2023, pp. 5153–5176 | ACL 2023.emnlp-main.313 | М (ACL) | EG |
| EG38 | Pan, Albalak, Wang, Wang (2023). Logic-LM: Empowering Large Language Models with Symbolic Solvers for Faithful Logical Reasoning. Findings of EMNLP 2023, pp. 3806–3824 | ACL 2023.findings-emnlp.248 | М (ACL) | EG |
| EG39 | Artemov (2008). The Logic of Justification. Review of Symbolic Logic 1(4):477–513 | doi:10.1017/S1755020308090060 | М (Crossref), Т | EG |
| EG40 | Belnap (1977). A Useful Four-Valued Logic. In: Dunn, Epstein (eds.), Modern Uses of Multiple-Valued Logic, Reidel | doi:10.1007/978-94-010-1161-7_2 | М (Crossref) | EG, FV |
| EG57 | Grice (1975). Logic and Conversation. In: Cole, Morgan (eds.), Syntax and Semantics 3: Speech Acts | doi:10.1163/9789004368811_003 | М (Crossref) | EG |
| EG58 | Quine (1960). Word and Object. MIT Press | Open Library | М (Open Library) | EG |

### 3.5 Безопасность, монитор обращений, сертифицирующие архитектуры

| ID | Запись | Идентификатор | Статус | Где |
|---|---|---|---|---|
| EG41a | Anderson (1972). Computer Security Technology Planning Study. ESD-TR-73-51 | DTIC, т. 2: doi:10.21236/ad0772806; PDF в архиве NIST CSRC | М (OpenAlex), Р | EG |
| EG41b | Saltzer, Schroeder (1975). The Protection of Information in Computer Systems. Proceedings of the IEEE 63(9):1278–1308 | doi:10.1109/PROC.1975.9939 | М (Crossref) | EG |
| EG42a | Denning (1976). A Lattice Model of Secure Information Flow. CACM 19(5):236–243 | doi:10.1145/360051.360056 | М (Crossref) | EG |
| EG42b | Biba (1977). Integrity Considerations for Secure Computer Systems. Технический отчёт MITRE | OpenAlex | М (OpenAlex); номер отчёта этапа II не перепроверен | EG |
| EG42c = FV11 | Goguen, Meseguer (1982). Security Policies and Security Models. IEEE S&P 1982 | doi:10.1109/SP.1982.10014 | М (Crossref) | EG, FV |
| EG42d = FV11 | Sabelfeld, Myers (2003). Language-based information-flow security. IEEE JSAC 21(1):5–19 | doi:10.1109/JSAC.2002.806121 | М (Crossref) | EG, FV |
| EG43 = FV10 | Debenedetti, Shumailov, Fan et al. (2025). Defeating Prompt Injections by Design (CaMeL) | arXiv:2503.18813 (версия от 2025-06-24) | М (arXiv), Т | EG, FV, SN, OP |
| EG44 = FV7 | Necula (1997). Proof-Carrying Code. POPL '97, pp. 106–119 | doi:10.1145/263699.263712 | М (Crossref), Т | EG, FV |
| EG45 = FV7 | McConnell, Mehlhorn, Näher, Schweitzer (2011). Certifying algorithms. Computer Science Review 5(2):119–161 | doi:10.1016/j.cosrev.2010.09.009 | М (Crossref); аннотация в реестрах отсутствует | EG, FV |
| EG46 = FV8 | Thiemann, Sternagel (2009). Certification of Termination Proofs Using CeTA. TPHOLs 2009, LNCS 5674:452–468 | doi:10.1007/978-3-642-03359-9_31 | М (Crossref) | EG, FV |
| EG46b | Sternagel, Thiemann, Winkler, Zankl (2012). CeTA — A Tool for Certified Termination Analysis. Workshop on Termination 2009 | arXiv:1208.1591 | М (arXiv), Т; утверждение о числе ошибочных доказательств не найдено и снято | EG |
| FV8b | Tan, Heule, Myreen (2021). cake_lpr: Verified Propagation Redundancy Checking in CakeML. TACAS 2021 | doi:10.1007/978-3-030-72013-1_12 | М (OpenAlex) | FV |
| EG47a | Torres-Arias, Afzali, Kuppusamy, Curtmola et al. (2019). in-toto: Providing farm-to-table guarantees for bits and bytes. USENIX Security 2019 | OpenAlex (без DOI) | М (OpenAlex) | EG, SN |
| EG47b | Laurie, Langley, Kasper (2013). Certificate Transparency. RFC 6962 | rfc-editor.org/info/rfc6962 | Р | EG, SN, OP |

### 3.6 Формальные методы и верификация Rust

| ID | Запись | Идентификатор | Статус | Где |
|---|---|---|---|---|
| FV2 | Forster, Sozeau, Tabareau (2024). Verified Extraction from Coq to OCaml. PACMPL 8(PLDI):52–75 | doi:10.1145/3656379 | М (Crossref), Т | FV, AU, OP |
| FV2b | Sozeau, Anand, Boulier et al. (2020). The MetaCoq Project. Journal of Automated Reasoning 64(5):947–999 | doi:10.1007/s10817-019-09540-0 | М (Crossref) | FV |
| FV2c | Sozeau, Boulier, Forster, Tabareau, Winterhalter (2020). Coq Coq correct! Verification of type checking and erasure for Coq, in Coq. PACMPL 4(POPL):1–28 | doi:10.1145/3371076 | М (Crossref) | FV |
| FV3 | Ho, Protzenko (2022). Aeneas: Rust Verification by Functional Translation. PACMPL 6(ICFP):711–741 | doi:10.1145/3547647; arXiv:2206.07185 | М (Crossref, arXiv), Т, Рц | FV, AU, RE, OP |
| FV5a | Lattuada, Hance, Cho et al. (2023). Verus: Verifying Rust Programs using Linear Ghost Types. PACMPL 7(OOPSLA1):286–315 | doi:10.1145/3586037 | М (Crossref) | FV, AU |
| FV5b | Denis, Jourdan, Marché (2022). Creusot: A Foundry for the Deductive Verification of Rust Programs. ICFEM 2022, LNCS, pp. 90–105 | doi:10.1007/978-3-031-17244-1_6 | М (Crossref) | FV |
| FV5c | Astrauskas, Müller, Poli, Summers (2019). Leveraging Rust Types for Modular Specification and Verification (Prusti). PACMPL 3(OOPSLA):1–30 | doi:10.1145/3360573 | М (Crossref) | FV |
| FV5d | VanHattum, Schwartz-Narbonne, Chong, Sampson (2022). Verifying Dynamic Trait Objects in Rust (Kani). ICSE-SEIP 2022, pp. 321–330 | doi:10.1145/3510457.3513031 | М (Crossref) | FV |
| FV5e | Jung, Jourdan, Krebbers, Dreyer (2018). RustBelt: Securing the Foundations of the Rust Programming Language. PACMPL 2(POPL):1–34 | doi:10.1145/3158154 | М (Crossref) | FV |
| FV5f | Gäher, Sammler, Jung et al. (2024). RefinedRust: A Type System for High-Assurance Verification of Rust Programs. PACMPL 8(PLDI):1115–1139 | doi:10.1145/3656422 | М (Crossref) | FV |
| FV6 | Lampropoulos, Pierce. QuickChick: Property-Based Testing in Rocq. Software Foundations, vol. 4, версия 2.1 (2026-08-24) | softwarefoundations.cis.upenn.edu/qc-current | Р (название тома обновлено: «in Rocq») | FV |
| FV9a | Leroy (2009). Formal Verification of a Realistic Compiler. CACM 52(7):107–115 | doi:10.1145/1538788.1538814 | М (Crossref) | FV, OP |
| FV9b | Klein, Elphinstone, Heiser et al. (2009). seL4: Formal Verification of an OS Kernel. SOSP 2009, pp. 207–220 | doi:10.1145/1629575.1629596 | М (Crossref) | FV |
| FV11a | Azevedo de Amorim, Collins, DeHon et al. (2014). A Verified Information-Flow Architecture. POPL 2014, pp. 165–178 | doi:10.1145/2535838.2535839 | М (Crossref) | FV |
| FV11b | Alpern, Schneider (1985). Defining Liveness. Information Processing Letters 21(4):181–185 | doi:10.1016/0020-0190(85)90056-0 | М (Crossref) | FV |
| FV12 | Rice (1953). Classes of Recursively Enumerable Sets and Their Decision Problems. Trans. AMS 74(2):358–366 | doi:10.1090/S0002-9947-1953-0053041-6 | М (Crossref) | FV |
| FV15 | Barendregt, Wiedijk (2005). The Challenge of Computer Mathematics. Phil. Trans. R. Soc. A 363(1835):2351–2375 | doi:10.1098/rsta.2005.1650 | М (Crossref) | FV |
| FV16 | Stanford Encyclopedia of Philosophy. Recursive Functions, Summer 2020 Edition | plato.stanford.edu/archives/sum2020/entries/recursive-functions | Р, Рц | FV |

### 3.7 Исламский ИИ: бенчмарки, общие задачи, системы

| ID | Запись | Идентификатор | Статус | Где |
|---|---|---|---|---|
| EG52 | Mubarak, Al-Khalifa, Alkhalefah (2024). Halwasa: Quantify and Analyze Hallucinations in Large Language Models: Arabic as a Case Study. LREC-COLING 2024, pp. 8008–8015 | ACL 2024.lrec-main.705 | М (ACL), Т | EG, SN |
| EG53 = FV13 | Bouchekif, Rashwani, Mohamed et al. (2025). QIAS 2025: Overview of the Shared Task on Islamic Inheritance Reasoning and Knowledge Assessment. ArabicNLP 2025, pp. 851–860 | ACL 2025.arabicnlp-sharedtasks.117 | М (ACL), Т | EG, FV, SN, RE |
| EG56 | Mouhoub (2026). Islamic Large Language Models: From Knowledge Acquisition to Trustworthy and Hallucination-Resistant AI | arXiv:2606.16629 | М (arXiv), П (этап II) | EG |
| RW24 = EG55 = FV14 | Abbas, Ouzzani, Eltabakh et al. (2026). Fanar-Sadiq: A Multi-Agent Architecture for Grounded Islamic QA (препринт) | arXiv:2603.08501 | М (arXiv), П (этап II, разд. 1–3.5), Т | RW, EG, FV, SN |
| RW24a | Те же авторы (2026). Fanar-Sadiq … ACL 2026, Volume 6: Industry Track, pp. 1567–1588 | ACL 2026.acl-industry.109 | М (ACL), Т (аннотация), Рц | RW, EG, SN |
| RW25 = EG54 | Bhatia, Mubarak, Jarrar et al. (2026). From RAG to Agentic RAG for Faithful Islamic Question Answering | arXiv:2601.07528 | М (arXiv), П (этап II), Т (3 810 вопросов) | RW, EG, SN |
| RW26 = EG51 | Mubarak, Malhas, Mansour et al. (2025). IslamicEval 2025: The First Shared Task of Capturing LLMs Hallucination in Islamic Content. ArabicNLP 2025, pp. 480–493 | ACL 2025.arabicnlp-sharedtasks.67 | М (ACL), Т | RW, EG, SN, OP |
| RW28 | Alharbi, Alturki, Mansour, Malhas, Mubarak, Darwish, Elsayed, Magdy (2026). IslamicEval 2026: The Second Shared Task of Capturing LLMs Hallucination in Islamic Content. ArabicNLP 2026 Shared Tasks, pp. 1022–1034 | ACL 2026.arabicnlp-sharedtasks.125; [репозиторий набора](https://github.com/Watheq9/IslamicEval2026) | М (ACL), Т, Рц, Р | RW, EG, SN, OP |
| RW29 | Alansari, Bouchekif, Hasanaath et al. (2026). Halluscoring 2026: The First Shared Task on LLM Hallucination Detection Answer Verification. Там же, pp. 1106–1119 | ACL 2026.arabicnlp-sharedtasks.137 | М (ACL), Т, Рц | RW, EG, SN, OP |
| RW30 | Sonbol (2026). HIAST at IslamicEval 2026: Context-Aware Hallucination Detection and Evidence-Guided Verification for Arabic Islamic Question Answering. Там же, pp. 1040–1044 | ACL 2026.arabicnlp-sharedtasks.127 | М (ACL), Т | RW, SN |
| RW31 | Alsuhaibani, Alkaoud (2026). Yaqeen at IslamicEval 2026: From Contextual Detection to Retrieval-Based Verification and Canonical Correction of LLM-Generated Arabic Islamic Citations. Там же, pp. 1050–1054 | ACL 2026.arabicnlp-sharedtasks.129 | М (ACL), Т | RW, SN |
| RW32 | Korched (2026). SanadAI at IslamicEval 2026: Detecting Hallucinations in Arabic Islamic Citations through Span Detection and Hybrid Verification. Там же, pp. 1067–1074 | ACL 2026.arabicnlp-sharedtasks.131 | М (ACL), Т | RW, EG, SN, OP |
| RW33 | Mohamed Emad Elden, Elhosiny, Al Jallad, Nacar (2026). Namaa Community at IslamicEval 2026: Retrieval-Grounded Verification of Qur'anic and Hadith Citations for Hallucination Identification. Там же, pp. 1098–1105 | ACL 2026.arabicnlp-sharedtasks.136 | М (ACL), Т | RW, SN, OP |

### 3.8 Представление знаний

| ID | Запись | Идентификатор | Статус | Где |
|---|---|---|---|---|
| KR4 | Carroll, Bizer, Hayes, Stickler (2005). Named Graphs, Provenance and Trust. WWW 2005, p. 613 и далее | doi:10.1145/1060745.1060835 | М (Crossref) | KR, SN |
| KR5 | Groth, Gibson, Velterop (2010). The Anatomy of a Nanopublication. Information Services & Use 30(1–2):51–56 | doi:10.3233/ISU-2010-0613 | М (Crossref) | KR |
| KR6 | Kuhn, Dumontier (2014). Trusty URIs: Verifiable, Immutable, and Permanent Digital Artifacts for Linked Data. ESWC 2014, LNCS, pp. 395–410 | doi:10.1007/978-3-319-07443-6_27 | М (Crossref) | KR |
| KR8 | Clark, Ciccarese, Goble (2014). Micropublications: a semantic model for claims, evidence, arguments and annotations in biomedical communications. J. Biomedical Semantics 5:28 | doi:10.1186/2041-1480-5-28 | М (Crossref), Т | KR, SN |
| KR9 | Pasin, Bradley (2015). Factoid-based prosopography and computer ontologies: towards an integrated approach. Digital Scholarship in the Humanities 30(1):86–97 | doi:10.1093/llc/fqt037 | М (Crossref), Т (упоминание CIDOC CRM в аннотации не найдено) | KR, SN |
| KR10 | Dung (1995). On the acceptability of arguments and its fundamental role in nonmonotonic reasoning, logic programming and n-person games. Artificial Intelligence 77(2):321–357 | doi:10.1016/0004-3702(94)00041-X | М (Crossref) | KR |
| KR11 | Chesñevar, McGinnis, Modgil et al. (2006). Towards an argument interchange format. Knowledge Engineering Review 21(4):293–316 | doi:10.1017/S0269888906001044 | М (Crossref) | KR |
| KR12 | Vrandečić, Krötzsch (2014). Wikidata: a free collaborative knowledgebase. CACM 57(10):78–85 | doi:10.1145/2629489 | М (Crossref) | KR |
| KR14 | Hartig (2017). Foundations of RDF* and SPARQL* (An Alternative Approach to Statement-Level Metadata in RDF). AMW 2017, CEUR-WS 1912 | ceur-ws.org/Vol-1912/paper12.pdf | Р, М (PDF: название и автор) | KR |
| KR18 | Allen (1983). Maintaining Knowledge about Temporal Intervals. CACM 26(11):832–843 | doi:10.1145/182.358434 | М (Crossref) | KR |
| KR21 | Cai, Xiang, Gao et al. (2023). Temporal Knowledge Graph Completion: A Survey. IJCAI-23, pp. 6545–6553 | doi:10.24963/ijcai.2023/734 | М (Crossref), Т | KR |
| KR22 | Snodgrass (1999). Developing Time-Oriented Database Applications in SQL. Morgan Kaufmann | Open Library | М (Open Library; запись OL дополнительно называет C. S. Jensen, расхождение не разрешено) | KR |
| KR35 | Roos, Heikkilä (2009). Evaluating methods for computer-assisted stemmatology using artificial benchmark data sets. Literary and Linguistic Computing 24(4):417–433 | doi:10.1093/llc/fqp002 | М (Crossref), Т | KR |
| KR36 | Dong, Berti-Equille, Srivastava (2009). Integrating Conflicting Data: The Role of Source Dependence. PVLDB 2(1):550–561 | doi:10.14778/1687627.1687690 | М (Crossref), Т | KR, SN, OP |
| KR37 | Hamilton, Leskovec, Jurafsky (2016). Diachronic Word Embeddings Reveal Statistical Laws of Semantic Change. ACL 2016, pp. 1489–1501 | ACL P16-1141 | М (ACL) | KR, OP |
| KR38 | Kutuzov, Øvrelid, Szymanski, Velldal (2018). Diachronic word embeddings and semantic shifts: a survey. COLING 2018, pp. 1384–1397 | ACL C18-1117 | М (ACL) | KR, OP |
| KR39 | Wang, Schlobach, Klein (2011). Concept drift and how to identify it. Journal of Web Semantics 9(3):247–265 | doi:10.1016/j.websem.2011.05.003 | М (Crossref) | KR |

### 3.9 Исламоведение и цифровая гуманитаристика

| ID | Запись | Идентификатор | Статус | Где |
|---|---|---|---|---|
| KR23 = RW9 | Kamran, Abro, Basharat (2023). SemanticHadith: An ontology-driven knowledge graph for the hadith corpus. Journal of Web Semantics 78:100797 | doi:10.1016/j.websem.2023.100797; [данные V2](https://github.com/A-Kamran/SemanticHadith-V2) | М (Crossref), Р | KR, RW, AL |
| KR24 | Mahmoud, Saif, Nabil et al. (2022). AR-Sanad 280K: A Novel 280K Artificial Sanads Dataset for Hadith Narrator Disambiguation. Information 13(2):55 | doi:10.3390/info13020055 | М (Crossref), Т; Р× mdpi.com (403) | KR |
| KR25 = AL25 | Mghari, Bouras, El Hibaoui (2022). Sanadset 650K: Data on Hadith Narrators. Mendeley Data v5; статья в Data in Brief | doi:10.17632/5xth87zwb5.5; doi:10.1016/j.dib.2022.108540 | М (DataCite, Crossref), Т, П (этап II) | KR, AL, LR |
| KR26a | Mabrouk (2017). A Model-based Semantic Network for Smart Representation and the Inference of Islamic Law. American Journal of Islam and Society 33(4) | doi:10.35632/ajis.v33i4.249 | М (OpenAlex), Р | KR |
| KR26b | Bendjamaa, Taleb (2018). Computational Ontologies for a Semantic Representation of the Islamic Knowledge. IFIP CIIA 2018, IFIP AICT 522 | doi:10.1007/978-3-319-89743-1_4; HAL hal-01913891 | М (OpenAlex), Р | KR |
| KR27 | El Shamsy (2020). Rediscovering the Islamic Classics: How Editors and Print Culture Transformed an Intellectual Tradition. Princeton University Press | doi:10.2307/j.ctvp2n411 | М (Crossref); Р× press.princeton.edu (403) | KR |
| KR28 | Brown (2009). Hadith: Muhammad's Legacy in the Medieval and Modern World. Oneworld | Open Library | М (Open Library) | KR, EG |
| KR29 | Rahman, Iqbal, Soufi (2019). Inferences by Parallel Reasoning in Islamic Jurisprudence: Al-Shīrāzī's Insights into the Dialectical Constitution of Meaning and Knowledge. Springer, серия Logic, Argumentation & Reasoning | doi:10.1007/978-3-030-22382-3 | М (Crossref); номер тома в серии не перепроверен | KR, SN |
| KR30 | Komath (2024). Defeasible Reasoning in Islamic Legal Theory. Informal Logic 44(3) | doi:10.22329/il.v44i3.8910 | М (OpenAlex), Т, Р | KR |
| KR31 | Motzki (2005). Dating Muslim Traditions: A Survey. Arabica 52(2):204–253 | doi:10.1163/1570058053640349 | М (Crossref); аннотации в реестрах нет, пересказ понижен | KR |
| KR32 | Cook (1992). Eschatology and the Dating of Traditions. Princeton Papers in Near Eastern Studies 1:23–47; переиздание в сборнике «Hadith», Routledge, 2016, pp. 217–242 | doi:10.4324/9781315253695-11 (переиздание) | М (Crossref, переиздание); Р× relbib.de (тайм-аут); пересказ понижен | KR |
| KR33 | Schacht (1950). The Origins of Muhammadan Jurisprudence. Clarendon Press | Open Library | М (Open Library) | KR |
| KR34 | Juynboll (1983). Muslim Tradition: Studies in Chronology, Provenance and Authorship of Early Ḥadīth. Cambridge University Press | doi:10.1017/CBO9780511752155 | М (Crossref) | KR |
| DA1 | El-Rouayheb (2015). Islamic Intellectual History in the Seventeenth Century: Scholarly Currents in the Ottoman Empire and the Maghreb. Cambridge University Press | doi:10.1017/CBO9781107337657 | М (Crossref); Р× страница автора (403) | DA |
| RW1 = LR1 | Verkinderen (2020). Al-Maktaba al-Shamila: a short history. Публикация проекта KITAB | kitab-project.org/Al-Maktaba-al-Shāmila-a-short-history | Р | RW, LR, AL |
| LR17 | KITAB. Bias in the OpenITI corpus | kitab-project.org/Bias-in-the-OpenITI-corpus | Р | LR |

### 3.10 Арабский поиск и обработка языка

| ID | Запись | Идентификатор | Статус | Где |
|---|---|---|---|---|
| AR2 | Obeid, Zalmout, Khalifa et al. (2020). CAMeL Tools: An Open Source Python Toolkit for Arabic Natural Language Processing. LREC 2020, pp. 7022–7032 | ACL 2020.lrec-1.868 | М (ACL) | AR |
| AR5 | Robertson, Zaragoza (2009). The Probabilistic Relevance Framework: BM25 and Beyond. Foundations and Trends in Information Retrieval 3(4):333–389 | doi:10.1561/1500000019 | М (Crossref) | AR |
| AR6 | Larkey, Ballesteros, Connell (2002). Improving Stemming for Arabic Information Retrieval: Light Stemming and Co-occurrence Analysis. SIGIR 2002, pp. 275–282 | doi:10.1145/564376.564425 | М (Crossref), Т | AR |
| AR7 | Zhang, Ma, Shi, Lin (2021). Mr. TyDi: A Multi-lingual Benchmark for Dense Retrieval. MRL 2021, pp. 127–137 | ACL 2021.mrl-1.12 | М (ACL), Т (табл. 2 по PDF) | AR, AU, OP |
| AR8 | Chen, Xiao, Zhang et al. (2024). M3-Embedding: Multi-Linguality, Multi-Functionality, Multi-Granularity Text Embeddings Through Self-Knowledge Distillation. Findings of ACL 2024, pp. 2318–2335 | ACL 2024.findings-acl.137; arXiv:2402.03216 | М (ACL, arXiv); название исправлено | AR |
| AR9 | Zhang, Thakur, Ogundepo et al. (2023). MIRACL: A Multilingual Retrieval Dataset Covering 18 Diverse Languages. TACL 11, pp. 1114–1131 | ACL 2023.tacl-1.63 | М (ACL) | AR, OP |
| AR10 | Cormack, Clarke, Büttcher (2009). Reciprocal Rank Fusion Outperforms Condorcet and Individual Rank Learning Methods. SIGIR 2009, pp. 758–759 | doi:10.1145/1571941.1572114 | М (Crossref), Р | AR |
| AR11 | Nogueira, Cho (2019). Passage Re-ranking with BERT | arXiv:1901.04085 | М (arXiv) | AR |
| AR12 | Gey, Oard (2002). The TREC-2001 Cross-Language Information Retrieval Track: Searching Arabic using English, French or Arabic Queries. TREC 2001, NIST | trec.nist.gov/pubs/trec10/papers/clirtrack.pdf | Р, М (PDF: название, авторы) | AR, OP |
| AR13 | Elmallah, Reda, Darwish et al. (2024). Arabic Diacritization Using Morphologically Informed Character-Level Model. LREC-COLING 2024, pp. 1446–1454 | ACL 2024.lrec-main.128 | М (ACL), Т, Рц | AR |
| AR14 | Belinkov, Magidow, Barrón-Cedeño et al. (2019). Studying the history of the Arabic language: language technology and a large-scale historical corpus. Language Resources and Evaluation 53(4):771–805 | doi:10.1007/s10579-019-09460-w | М (Crossref), Т (Semantic Scholar) | AR |
| AR15 | Khairallah, Khalifa, Marzouk, Nassar, Habash (2024). Camel Morph MSA: A Large-Scale Open-Source Morphological Analyzer for Modern Standard Arabic. LREC-COLING 2024, pp. 2683–2691 | ACL 2024.lrec-main.240 | М (ACL), Т | AR |

### 3.11 OCR, HTR и выравнивание

| ID | Запись | Идентификатор | Статус | Где |
|---|---|---|---|---|
| TA6 | Alghamdi, Teahan (2017). Experimental evaluation of Arabic OCR systems. PSU Research Review 1(3):229 | doi:10.1108/PRR-05-2017-0026 | М (Crossref); Р× emerald.com (403) | TA |
| TA7 = LR18 | Kiessling, Kurin, Miller, Smail (2021). Advances and Limitations in Open Source Arabic-Script OCR: A Case Study. Digital Studies / Le champ numérique 11(1) | doi:10.16995/dscn.8094 | М (Crossref), Т; год исправлен | TA, LR |
| TA8 | Smith, Murel, Parkes Allen, Miller (2023). Automatic Collation for Diversifying Corpora: Commonly Copied Texts as Distant Supervision for Handwritten Text Recognition. CHR 2023, CEUR Workshop Proceedings | khoury.northeastern.edu/home/dasmith/smith-chr-2023.pdf | М (OpenAlex), Р, Т (по PDF) | TA, OP |
| TA9 = LR19 | Allen, Mullan, Nigst et al. (2026). OpenITI MAKHZAN: An Open Annotated Dataset of Arabic, Persian, Ottoman Turkish, and Urdu Print and Manuscript Data. Journal of Open Humanities Data 12; данные на Zenodo | doi:10.5334/johd.465; doi:10.5281/zenodo.19861912 | М (Crossref, DataCite), Т, Рц | TA, LR, OP |
| TA11 | Smith, Waterman (1981). Identification of Common Molecular Subsequences. Journal of Molecular Biology 147(1):195–197 | doi:10.1016/0022-2836(81)90087-5 | М (Crossref) | TA |
| TA13 | Vogler, Allen, Miller, Berg-Kirkpatrick (2022). Lacuna Reconstruction: Self-Supervised Pre-Training for Low-Resource Historical Document Transcription. Findings of NAACL 2022, pp. 206–216 | ACL 2022.findings-naacl.15 | М (ACL), Т | TA |
| TA14 | Haentjens Dekker, van Hulle, Middell et al. (2015). Computer-supported collation of modern manuscripts: CollateX and the Beckett Digital Manuscript Project. Digital Scholarship in the Humanities 30(3):452–470 | doi:10.1093/llc/fqu007 | М (Crossref) | TA |

### 3.12 Статистика и методология (добавлены на этапе III)

| ID | Запись | Идентификатор | Статус | Где |
|---|---|---|---|---|
| ST1 | Hanley, Lippman-Hand (1983). If Nothing Goes Wrong, Is Everything All Right? Interpreting Zero Numerators. JAMA 249(13):1743 | doi:10.1001/jama.1983.03330370053031 | М (Crossref) | RE |
| ST2 | Wilson (1927). Probable Inference, the Law of Succession, and Statistical Inference. JASA 22(158):209–212 | doi:10.1080/01621459.1927.10502953 | М (Crossref) | RE |
| ST3 | Cohen (1960). A Coefficient of Agreement for Nominal Scales. Educational and Psychological Measurement 20(1):37–46 | doi:10.1177/001316446002000104 | М (Crossref) | RE |
| ST4 | Hayes, Krippendorff (2007). Answering the Call for a Standard Reliability Measure for Coding Data. Communication Methods and Measures 1(1):77–89 | doi:10.1080/19312450709336664 | М (Crossref) | RE |
| ST5 | Nosek, Ebersole, DeHaven, Mellor (2018). The preregistration revolution. PNAS 115(11):2600–2606 | doi:10.1073/pnas.1708274114 | М (Crossref) | RE |
| ST6 | McNemar (1947). Note on the Sampling Error of the Difference Between Correlated Proportions or Percentages. Psychometrika 12(2):153–157 | doi:10.1007/BF02295996 | М (Crossref) | RE |
| ST7 | Kish (1965). Survey Sampling. Wiley | Рецензия в American Political Science Review, doi:10.1017/s0003055400132113 | М (Crossref, по рецензии) | RE |

## 4. Стандарты и спецификации

| ID | Документ | Адрес | Статус | Где |
|---|---|---|---|---|
| KR1 | IFLA LRMoo WG, CIDOC CRM SIG. LRMoo 1.0 (апрель 2024) | cidoc-crm.org/sites/default/files/LRMoo_V1.0.pdf; запись IFLA repository | П (этап II), Р | KR, AU |
| KR1a | CIDOC CRM SIG. LRMoo 1.1.1, Classes & Properties Declarations (ноябрь 2025) | cidoc-crm.org/extensions/lrmoo/html/LRMoo_v1.1.1.html | Р, Рц | KR |
| KR2 | CIDOC CRM SIG. ISO 21127:2023 publication announcement | cidoc-crm.org/node/8920 | Р | KR |
| KR7 | CIDOC CRM SIG. CRMinf: the Argumentation Model v1.2.1 | cidoc-crm.org/extensions/crminf/ и PDF | Р; определение I7 не перепроверено | KR |
| KR3 = RW13 | W3C (2013). PROV-O: The PROV Ontology | w3.org/TR/prov-o/ | Р | KR, RW |
| KR13 | W3C. RDF 1.2 Concepts and Abstract Data Model: WD 20.11.2025; текущая версия — Candidate Recommendation Draft 16.11.2026 | w3.org/TR/2025/WD-rdf12-concepts-20251120/; w3.org/TR/rdf12-concepts/ | Р; статус обновлён | KR, AU |
| KR15 | W3C (2012). OWL 2 Web Ontology Language Document Overview (Second Edition) | w3.org/TR/owl2-overview/ | Р | KR |
| KR16 | W3C (2017). Shapes Constraint Language (SHACL) | w3.org/TR/shacl/ | Р | KR |
| KR17 | W3C (2009). SKOS Reference | w3.org/TR/skos-reference/ | Р | KR |
| KR19 | W3C. Time Ontology in OWL | w3.org/TR/owl-time/ | Р | KR |
| KR20 | Library of Congress. EDTF; ISO 8601-2:2019 | loc.gov/standards/datetime/ | Р | KR |
| DA4 = RW12 | W3C (2017). Web Annotation Data Model | w3.org/TR/annotation-model/ | Р, Рц | DA, RW |
| DA5 | W3C (2017). Web Annotation Protocol | w3.org/TR/annotation-protocol/ | Р | DA |
| DA6 = TA5 = AL12 | IIIF. Presentation API 3.0 | iiif.io/api/presentation/3.0/ | Р | DA, TA, AL, RW |
| DA7 | IIIF. Image API 3.0 | iiif.io/api/image/3.0/ | Р | DA, TA, AL |
| DA8 | IIIF. Content Search API 2.0 | iiif.io/api/search/2.0/ | Р | DA, AL |
| AL12b | IIIF. Rights in IIIF resources | iiif.io/api/annex/notes/rights/ | Р | AL |
| DA9 | Unicode. UAX #9: Unicode Bidirectional Algorithm | unicode.org/reports/tr9/ | Р | DA |
| AR1 | Unicode. UAX #15 (Normalization Forms), UAX #29 (Text Segmentation) | unicode.org/reports/tr15/, tr29/ | Р | AR |
| DA10 | W3C. WCAG 2.2 | w3.org/TR/WCAG22/ | Р | DA, AU |
| DA11 | W3C. Media Fragments URI 1.0 (basic) | w3.org/TR/media-frags/ | Р | DA |
| TA2 = DA2 = AL17 | TEI Consortium. TEI P5: Representation of Primary Sources | tei-c.org/…/PH.html | Р | TA, DA, AL |
| DA3 | TEI Consortium. TEI P5: Critical Apparatus | tei-c.org/…/TC.html | Р | DA, AL |
| TA3 | Library of Congress. ALTO | loc.gov/standards/alto/ | Р | TA, AL |
| TA4 | PRImA Research Lab. PAGE XML; OCR-D Ground Truth guidelines | github.com/PRImA-Research-Lab/PAGE-XML; ocr-d.de/en/gt-guidelines/trans/ | Р; прежний адрес OCR-D — 404, заменён | TA, AL |
| AL13 | WIPO. Berne Convention for the Protection of Literary and Artistic Works | wipo.int/wipolex/en/text/283698 | Р | AL |
| AL14 | EU (2019). Directive (EU) 2019/790 | eur-lex.europa.eu/eli/dir/2019/790/oj/eng | Р× (202, проверка от ботов); адрес ELI стабилен | AL, OP |
| AL15 | Creative Commons. BY-NC-SA 4.0 legal code | creativecommons.org/licenses/by-nc-sa/4.0/legalcode | Р | AL |
| FV1 | The Rocq Prover. Release 9.0 (12.03.2025); changelog; список выпусков (до 9.3.0 на 2026-11-30); Zenodo | rocq-prover.org/releases; doi:10.5281/zenodo.15149629 | П (этап II), Р, М (DataCite: «The Rocq Prover», версия 9.0, 2025) | FV, AU |

## 5. Корпуса, библиотеки, продукты и API

| ID | Ресурс | Адрес | Статус 2026-11-29/30 | Где |
|---|---|---|---|---|
| RW1 = LR1 = AL3 | Shamela: каталог и архивная страница загрузки | shamela.ws; old.shamela.ws/…/download-shamela | Р | RW, LR, AL |
| RW22 | Shamela MCP: руководство, условия, политика (19.09.2026) | shamela.ws/mcp-guide/; /page/terms; /page/privacy; mcp.shamela.ws | Р; endpoint — 405 на GET, ожидаемо; Рц | RW, AL, LR |
| RW21 | Shamela Link: руководство, условия, политика (29.08.2026) | shamela.link/en/guide; /terms; /privacy; /mcp | Р; endpoint — 405 на GET | RW, AL |
| RW20 | Takhrij Hadith Lab. Shamela Agent: главная, FAQ, changelog, условия | shamelaagent.com | Р; Рц | RW, AL, SN |
| RW19, RW23 | Qaf: справочный центр, руководство по цитированию, API v1, quickstart, changelog 14.11.2026, лимиты | help.qaf.ai; docs.qaf.ai | Р; базовый адрес api.qaf.ai/v1 — 404 на GET без ключа, ожидаемо; Рц | RW, AL, LR |
| RW2 = AL4 = LR4 | Nuqayah. Turath; коллекция Waqfeya в Turath | nuqayah.com/en/docs/projects/turath; turath.io | Р | RW, AL, LR |
| LR5 = AL5 | Waqfeya | waqfeya.com | Р | LR, AL |
| RW3 = TA10 = AL2 | KITAB: корпус, OCR, text reuse, загрузка данных | kitab-project.org | Р | RW, TA, AL |
| LR2 = AL1 | Nigst, Romanov, Savant, Seydi, Verkinderen (2025). OpenITI: a Machine-Readable Corpus of Islamicate Texts, v2025.1.9; Primary Version | doi:10.5281/zenodo.17767721; doi:10.5281/zenodo.18613982 | М (DataCite), Р, Рц | LR, AL |
| LR3 = AL16 | OpenITI: документация, mARkdown, TEI, RELEASE | openiti.org/documentation/; github.com/OpenITI | Р | LR, AL, TA |
| RW4 = AR4 = LR15 = AL24 | University of Leeds. Quranic Arabic Corpus: главная, лицензия, загрузка | corpus.quran.com | Р | RW, AR, LR, AL |
| RW5 | BBAW. Corpus Coranicum | corpuscoranicum.de/en/about | Р | RW, AL |
| RW6 = LR8 = AL8 = AL20 | NYU. Arabic Collections Online: About | aco.dlib.nyu.edu/about | Р | RW, LR, AL |
| RW7 = LR13 = AL23 | British Library, Qatar National Library. Qatar Digital Library | qdl.qa/en/about | Р× (403) | RW, LR, AL |
| RW8 = LR16 = AL10 | Sunnah.com. Developers | sunnah.com/developers | Р (на этапе II — 403); условия не читались | RW, LR, AL |
| LR10 = AL22 | Dorar | dorar.net | Р (на этапе II — 403); условия не читались | LR, AL |
| LR9 = AL21 | KetabOnline (جامع الكتب الإسلامية) | ketabonline.com | Р | LR, AL |
| LR6 = AL7 | Noor Book | noor-book.com/en | Р× (403) | LR, AL |
| LR7 = TA1 = AL6 | King Saud University. Makhtota; годовой отчёт 1438–1439 гг. х. | makhtota.ksu.edu.sa; library.ksu.edu.sa | Р | LR, TA, AL |
| LR11 = AL11 | Al-Furqan Digital Library | digitallibrary.al-furqan.com | Р× (403) | LR, AL |
| LR12 = AL11 | Fihrist; TEI-каталог | fihrist.org.uk; github.com/fihristorg/fihrist-mss | Р× fihrist.org.uk (тайм-аут); Р GitHub | LR, AL |
| LR14 = AL9 | Internet Archive. Developer Portal, Metadata API, Search APIs | archive.org/developers/ | Р | LR, AL |
| AL24 | Tanzil Project. Quran text license | tanzil.net/docs/text_license | Р | AL |
| AL19 | Сторонние SDK ragaeeb/shamela и ragaeeb/turath-sdk | github.com/ragaeeb | Р | AL |
| RW10 | Elicit: продукт и документация API | elicit.com; docs.elicit.com | Р | RW |
| RW12 = DA12 | Hypothesis. Fuzzy Anchoring | web.hypothes.is/blog/fuzzy-anchoring/ | Р | RW, DA, OP |
| RW27 | Usul; Vision; блог ZMO | usul.ai; usul.ai/vision; zmo.de/…/zmo-blog/18 | Р; usul.ai/about — 404, заменён | RW, AL |
| TA7b | Kraken: документация | kraken.re/main/ | Р | TA |
| TA12 | eScriptorium: About | escriptorium.eu/about/ | Р | TA |
| AR3 | CAMeL Tools: документация | camel-tools.readthedocs.io/en/latest/ | Р; прежний адрес страницы Morphology Database не разрешается, заменён | AR |
| FV3b | Aeneas: документация и репозиторий | aeneasverif.github.io/aeneas/; github.com/AeneasVerif/aeneas | Р, Рц | FV, AU |
| FV4 | Formal Land. rocq-of-rust (прежнее имя coq-of-rust) | github.com/formal-land/rocq-of-rust | Р | FV, AU |
| FV2d | Rocq. Страница статьи «Verified Extraction from Coq to OCaml» | rocq-prover.org/papers/verified-extraction-from-coq-to-ocaml | Р | FV |

## 6. Лицензии программных компонентов

Источник для таблицы лицензий в [ARCHITECTURE_AUDIT §3.2](ARCHITECTURE_AUDIT.md#32-лицензии-библиотек-и-инструментов-кандидатов). Все данные получены 2026-11-30.

| ID | Компонент | Источник | Результат |
|---|---|---|---|
| LIC1 | Flutter | api.github.com/repos/flutter/flutter/license | BSD-3-Clause |
| LIC2 | Rust | api.github.com/repos/rust-lang/rust/license | Apache-2.0 (LICENSE-APACHE) |
| LIC3 | PostgreSQL | raw файл COPYRIGHT в postgres/postgres | Текст лицензии PostgreSQL |
| LIC4 | pgvector | raw файл LICENSE | Тот же текст |
| LIC5 | SQLite | sqlite.org/copyright.html | Public domain |
| LIC6 | OpenSearch | API GitHub | Apache-2.0 |
| LIC7 | Tantivy | API GitHub | MIT |
| LIC8 | PDFium | pdfium.googlesource.com, файл LICENSE | BSD-подобная, три условия |
| LIC9 | pdfrx; pdfium-binaries | API GitHub | MIT; MIT |
| LIC10 | flutter_rust_bridge; drift | API GitHub | MIT; MIT |
| LIC11 | ICU4X | raw файл LICENSE | Unicode License v3 |
| LIC12 | CAMeL Tools | API GitHub | MIT |
| LIC13 | Kraken | API GitHub | Apache-2.0 |
| LIC14 | Rocq | API GitHub rocq-prover/rocq | LGPL-2.1 |
| LIC15 | Aeneas; Charon | API GitHub | Apache-2.0; Apache-2.0 |
| LIC16 | rocq-of-rust | README, раздел License | MIT (библиотеки Rocq), AGPL-3.0 (транслятор) |
| LIC17 | Kani | API GitHub | Apache-2.0 (LICENSE-APACHE) |
| LIC18 | Verus | API GitHub | MIT |
| LIC19 | Creusot | API GitHub | LGPL-2.1 |
| LIC20 | TLA+ tools | API GitHub | MIT |
| LIC21 | Alloy | raw файл LICENSE | Неоднозначно: пометка «NOT VALID YET … CURRENTLY … MIT» и текст Apache-2.0 |
| LIC22 | Prusti | API GitHub | Не установлено (репозиторий перемещён) |

## 7. Сверка опорных утверждений

Утверждения, на которые опираются выводы документов. «Т» — фрагмент найден в аннотации или тексте; «П» — подтверждено чтением на этапе II; «✗» — не подтверждено, утверждение снято или понижено.

| № | Утверждение | Документ | Источник | Результат |
|---|---|---|---|---|
| 1 | 51,5% предложений полностью поддержаны ссылками, 74,5% ссылок поддерживают своё предложение; аудит четырёх генеративных поисковых систем | EG §2.1 | EG4 | Т |
| 2 | До 57% ссылок неверны в смысле faithfulness | EG §2.1 | EG7 | Т |
| 3 | Несогласие людей в выводимости сохраняется при увеличении числа оценок и контекста | EG §2.2 | EG16 | Т |
| 4 | Без внешней обратной связи самокоррекция не улучшает рассуждение и иногда ухудшает | EG §2.3 | EG22 | Т |
| 5 | После дообучения найдена линейная корреляция способности узнавать свой текст и силы самопредпочтения | EG §2.3 | EG24 | Т |
| 6 | Конформная фактичность: корректность как задача неопределённости, алгоритм отступления делает вывод менее конкретным; 80–90% гарантии корректности | EG §2.4 | EG28 | Т |
| 7 | Вероятность галлюцинации близка к доле фактов, встречающихся в обучении ровно один раз; оговорка о систематических фактах | EG P7 | EG48 | Т |
| 8 | В формальном мире галлюцинацию нельзя устранить | EG P7 | EG49 | Т |
| 9 | Оценивание вознаграждает угадывание вместо признания неопределённости | EG P7 | EG50 | Т |
| 10 | Сертификаторы нашли восемь ошибочных доказательств на соревновании 2009 года | EG §2.6 (этап II) | EG46 | ✗ — в аннотациях нет; снято |
| 11 | Семантическая энтропия обнаруживает подмножество галлюцинаций — конфабуляции | EG §2.4 | EG25 | Т |
| 12 | Политики воздержания по softmax работают плохо при сдвиге домена | EG §2.4, OP | EG31 | Т |
| 13 | Coherent factuality на графе выводимости; 90% фактичности при сохранении 80% утверждений | SN, OP | SN1 | Т |
| 14 | Конформное предсказание при метках, полученных голосованием экспертов | SN, OP | SN2 | Т |
| 15 | Лучший light stemmer эффективнее морфологического анализатора в межъязыковом поиске TREC-2001 | AR | AR6 | Т |
| 16 | Mr. TyDi, арабский: MRR@100 0,367 / 0,260 / 0,491; Recall@100 0,800 / 0,620 / 0,863 для BM25 / mDPR / гибрида | AR, AU | AR7 | Т (табл. 2, PDF) |
| 17 | Word-level DER 5,4% для классического арабского и 3,4% для MSA | AR | AR13 | Т, Рц |
| 18 | Camel Morph MSA: более 100 тыс. лемм; примерно на 36% меньше OOV, чем SAMA | AR | AR15 | Т |
| 19 | Корпус письменного арабского за 1 400 лет; периодизация подтверждает деление на MSA и классический | AR | AR14 | Т |
| 20 | ACDC: 59 рукописей; рост точности символов на 19,6 и 15,9 п. п. | TA | TA8 | Т (PDF) |
| 21 | Улучшение HTR при 30 размеченных строках | TA | TA13 | Т |
| 22 | MAKHZAN: около 1 500 изображений, 208 документов, 30 собраний; 292 полностью сегментированные страницы | TA, LR | TA9 | Т (аннотация); 292 — Рц |
| 23 | Исследование точности Kraken на журнале al-Abhath | TA, LR | TA7 | Т |
| 24 | Превосходство максимальной экономии и метода сжатия на искусственных стеммах | KR | KR35 | Т |
| 25 | Копирование распространяет ложные значения; байесовское обнаружение зависимости | KR | KR36 | Т |
| 26 | Микропубликации сериализуются в RDF, есть словарь OWL 2 | KR | KR8 | Т |
| 27 | Отображение факторной модели на формальные онтологии | KR | KR9 | Т (упоминание CIDOC CRM в аннотации не найдено) |
| 28 | Отменяемое рассуждение у аль-Джувайни и аль-Газали | KR | KR30 | Т |
| 29 | Логика обоснований формализует пример Геттиера | EG | EG39 | Т |
| 30 | AR-Sanad: около 280 тыс. искусственных санадов, 18 298 передатчиков | KR | KR24 | Т |
| 31 | Sanadset: 650 986 записей из 926 книг | KR, AL | KR25 | Т |
| 32 | QIAS 2025: 44 команды на разработке, 18 в финале | EG | EG53 | Т |
| 33 | IslamicEval 2025: 13 команд в финальной фазе | RW, EG | RW26 | Т |
| 34 | Halwasa: 10 тыс. предложений; 25% фактически неверны | EG | EG52 | Т |
| 35 | IslamicFaithQA: 3 810 вопросов; большинство моделей без retrieval ниже 30% | RW, EG | RW25 | Т (3 810); П (30%) |
| 36 | CaMeL: 77% задач AgentDojo с доказуемой безопасностью против 84% без защиты | EG, OP | EG43 | Т |
| 37 | Fanar-Sadiq ACL: компоненты, более 1,9 млн обращений | RW, EG | RW24a | Т |
| 38 | IslamicEval 2026: четыре подзадачи, 16 команд | RW, EG, SN | RW28 | Т |
| 39 | HalluScoring 2026: 13 команд, AUC-ROC 0,772 и 0,767; 0,882 и 0,857 | RW, EG, OP | RW29 | Т |
| 40 | SanadAI: иснад 77,42% — худшая категория; порядок цепочки не моделируется | RW, EG, OP | RW32 | Т |
| 41 | Namaa: детерминированно, без LLM; 0,846 dev, 0,668 test | RW, SN | RW33 | Т |
| 42 | Проверенное извлечение безопасно для данных первого порядка; высший порядок может вести к неверному поведению | FV, AU | FV2 | Т |
| 43 | Aeneas: безопасный Rust без внутренней изменяемости; бэкенды coq, fstar, hol4, lean; документация о Lean | FV, AU | FV3 | Т |
| 44 | rocq-of-rust: MIT для библиотек, AGPL-3.0 для транслятора | FV, AU | FV4 | Т |
| 45 | RDF 1.2 Concepts — Candidate Recommendation Draft 16.11.2026 | KR, AU | KR13 | Т |
| 46 | LRMoo 1.1.1 выпущена в ноябре 2025 | KR | KR1a | Т |
| 47 | ALCE: на ELI5 даже лучшие модели в 50% случаев не имеют полной поддержки ссылками | RW | RW15 | Т |
| 48 | Lost in the Middle: качество падает, когда нужная информация в середине контекста | RW | RW18 | Т |
| 49 | Таксономия нейросимволических систем Kautz | EG | EG33 | ✗ — в аннотации нет; понижено |
| 50 | Cook: теория общего звена работает плохо на трёх эсхатологических преданиях | KR | KR32 | ✗ — аннотации нет; понижено |
| 51 | Motzki критикует отождествление общего звена с автором | KR | KR31 | ✗ — аннотации нет; понижено |

## 8. Исправления (errata)

| № | Запись | Было | Стало | Документы |
|---|---|---|---|---|
| 1 | EG46 | Число ошибочных доказательств CeTA на соревновании 2009 года | Снято: в первоисточнике не найдено | EG |
| 2 | AR8 | «BGE M3-Embedding», авторский препринт | «M3-Embedding», Findings of ACL 2024, pp. 2318–2335 | AR |
| 3 | TA7 = LR18 | Без года | 2021, Digital Studies 11(1) | TA, LR |
| 4 | TA6 | Ссылка на страницу Emerald без года | DOI 10.1108/PRR-05-2017-0026, 2017, 1(3) | TA |
| 5 | AR3 | Мёртвый адрес документации CAMeL Tools | Корень документации | AR |
| 6 | TA4, AL18 | Страница OCR-D о PAGE XML (404) | PRImA PAGE-XML и OCR-D GT guidelines | TA, AL |
| 7 | RW27 | usul.ai/about (404) | usul.ai | RW |
| 8 | FV4 | coq-of-rust, лицензия «по агрегаторам» | rocq-of-rust; MIT + AGPL-3.0 по README | FV |
| 9 | FV3 | ICFP 2022, сведения о бэкендах по вторичным источникам | PACMPL 6(ICFP):711–741; бэкенды по репозиторию | FV |
| 10 | KR13 | Статус RDF 1.2 не подтверждён | Candidate Recommendation Draft 16.11.2026 | KR |
| 11 | KR1 | LRMoo 1.1.1 «(2026)» | Выпуск ноября 2025 | KR |
| 12 | KR26b | Ссылка только на страницу IFIP | Добавлены DOI и HAL | KR |
| 13 | KR26a | Год 2017 без тома | Том 33(4), DOI 10.35632/ajis.v33i4.249 | — |
| 14 | KR30 | «Komath (2024)» без DOI | DOI 10.22329/il.v44i3.8910 | — |
| 15 | KR32 | Только relbib.de | Добавлено переиздание Routledge с DOI | KR |
| 16 | EG5 | Без DOI и страниц | CL 49(4):777–840, DOI 10.1162/coli_a_00486 | — |
| 17 | EG27 | 2005 без DOI | DOI 1-го и 2-го изданий | — |
| 18 | EG33 | Краткое название | Полное название лекции, 43(1):105–125 | — |
| 19 | FV8b | Без идентификатора | DOI 10.1007/978-3-030-72013-1_12 | — |
| 20 | RW24 | Только препринт | Опубликованная версия ACL 2026 Industry (RW24a) | RW, EG, SN |
| 21 | Sunnah.com, Dorar | HTTP 403 на этапе II | HTTP 200 на этапе III; условия не читались | — |
| 22 | EG7 | ICTIR '25 без страниц | pp. 22–32 | — |
| 23 | TA8 | CHR без серии | CEUR Workshop Proceedings | — |
| 24 | FV1 | Rocq 9.0 | Добавлен список выпусков до 9.3.0 | FV |
| 25 | KR31, KR32 | Пересказ как установленный результат | Рабочий пересказ: текст не перечитан | KR |
| 26 | EG33 | Таксономия как результат | Помечено: в аннотации не найдено | EG |
| 27 | P2, P3, P4, P6, P8, FV §4.3 | Условная неразрешимость и тезис Куайна как основания | Переформулировано (F2-02) | EG, FV |
| 28 | KR §4.4 | Независимость по непересекающимся предкам без самой вершины; «классы независимости» | Предки вместе с вершиной; нетранзитивность; NP-полнота задачи решения | KR, SN |
| 29 | FV §5.1 | Решётка Белнапа с порядком structural < reviewed < formal | Произведение независимых проверок | FV, SN |

## 9. Непроверенное и ограничения

- Полные тексты статей IslamicEval 2026, HalluScoring 2026, систем-участников и опубликованной версии Fanar-Sadiq не читались; использованы аннотации.
- Содержание LRMoo 1.1.1 не сравнивалось с 1.0 для классов F2, F3, F5, F33; определение CRMinf I7 не проверено.
- Номер отчёта Biba (EG42b), номер тома KR29 в серии, соавтор KR22 и том AR5 не разрешены.
- Условия использования Sunnah.com, Dorar, QDL, KetabOnline, Turath, Waqfeya не прочитаны.
- Лицензии весов моделей (например, BGE-M3) и условия поставщиков LLM не проверялись.
- Утверждения о продуктах (Shamela Agent, Qaf, Shamela Link, Usul) — заявления операторов; продукты не запускались, API не вызывались.
- Систематического обзора по PRISMA и патентного поиска нет.
