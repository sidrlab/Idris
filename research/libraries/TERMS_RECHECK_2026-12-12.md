> Повторная проверка на 2026-12-12: (A) поиск современного набранного издания голого матна «аль-Аджуррумийи», которое сам издатель выпустил как вакф или для свободного распространения, на IslamHouse и в аль-Мактаба аль-Вакфийя; (B) сверка с живыми сайтами того, что библиотеки говорят о скачивании и личном, учебном, исследовательском использовании, против [TERMS_2026-12-06.md](TERMS_2026-12-06.md) (таблица Summary). Собрано субагентом по первоисточникам через `curl`, API и рендер страниц PDF; цитаты скопированы из полученного текста или прочитаны с изображений страниц. Это сведения на дату, а не юридическое заключение. Скачанные файлы лежат вне репозитория, в `/tmp` (список внизу).

# Rights recheck and Ajurrumiyya edition search

Accessed 2026-12-12. Arabic quotes carry an English gloss in brackets. "Not found" means the item was looked for and not seen. Source ids [S], [O], [I], [W], [T] and [A] continue those of TERMS_2026-12-06.md. New ids: [H] IslamHouse, [P] the publisher of the IslamHouse matn, [F] downloaded files.

---

## Part A. Bare matn al-Ajurrumiyya editions

### Summary

| # | Edition | Where | Typeset / vocalized | Rights statement in the file | Rights statement on the page or publisher site |
|---|---|---|---|---|---|
| 1 | المقدمة الآجرومية, "سلسلة متون معهد السنة - رقم (2)", "النسخة الأولى (1442)"; reviewed by هيثم سرحان | IslamHouse item 2832482 [H1]; also the publisher's own site [P2] | Yes, digitally typeset with embedded fonts. Fully vocalized. | None found (all 30 pages rendered or text-searched) | Publisher site banner: "يحق لكل مسلم طباعة المواد المنشورة في الموقع شريطة عدم التغيير في المحتوى" [P1]. IslamHouse FAQ condition of open rights [H3]. Not labelled "وقف". |
| 2 | جامع المتون للحفظ (five mutun; the Ajurrumiyya is the last), "الطبعة الثانية: 1442/6", إعداد جمعية الدعوة والإرشاد وتوعية الجاليات بالزلفي | IslamHouse item 2831210 [H7] | Yes, typeset. Fully vocalized. | Saudi CIP block on p. 3 headed "ح شعبة توعية الجاليات بالزلفي", ISBN 9960-864-10-3. No waqf or free-distribution statement found. | IslamHouse FAQ [H3] only. |
| 3 | الآجرومية, ت: حايف النبهان, تقديم محمد حسان الطيان, 1431/2010 | Waqfeya [W5], file on archive.org `WAQ110718` | Yes, a scan of a typeset print. Vocalized, with critical footnotes. | None seen on the pages viewed. p. 104: "الطبعة الأولى ١٤٣١هـ - ٢٠١٠م". | Waqfeya page: none. Publisher field empty. |
| 4 | متن الآجرومية ويليه ملحة الإعراب, دار الصميعي, 1419/1998 | Waqfeya [W6], archive.org `waqmamme` | Yes, a scan of a typeset print. Fully vocalized. | p. 2: "جميع الحقوق محفوظة" [all rights reserved]. | None. |

No Waqfeya entry for the bare matn carries a waqf or free-distribution statement from its publisher (see A2). The owner's recollection could not be confirmed. The closest items there are two commentaries printed by ministries of awqaf, and neither is a waqf grant: one says "حقوق الطبع محفوظة" (A2.4).

### A1. IslamHouse (islamhouse.com)

#### How the search was done
- The site search behind https://islamhouse.com/ar/search/ is `POST https://islamhouse.com/search/search_v2.php`, found in the page's `app.2b39dfae.js`. It was queried with "الآجرومية", "الأجرومية", "متن الآجرومية" and "آجروم", pages 1-3: 45 hits for "الآجرومية".
- Public API v3, documented at https://documenter.getpostman.com/view/7929737/TzkyMfPc [H6]: `get-item`, and `get-category-items` for category 729177 "متون النحو".
- Author page https://islamhouse.com/ar/author/2828148/ (ابن آجروم) lists "عدد العناصر : 1" [number of items: 1], namely item 2832482.
- Bare-matn books found: 2832482. Collections containing the matn: 2831210. All other hits are sharh, nazm, hashiya, audio or video.

#### [H1] Item 2832482: المقدمة الآجرومية
- Page: https://islamhouse.com/ar/books/2832482 (short URL https://islamhouse.com/2832482).
- Title: "المقدمة الآجرومية". Date shown: "20 / 3 / 1443 , 27/10/2021".
- People, per the API [H2] (https://api3.islamhouse.com/v3/paV29H2gm56kvLPy/main/get-item/2832482/ar/json):
  - author: "أبي عبدالله محمد بن محمد بن داود الصنهاجي"
  - reviewer: "هيثم سرحان"
  - publisher: "موقع الشيخ هيثم سرحان https://sarhaan.com/"
- Description: "راجعه ودققه الشيخ الدكتور هيثم سرحان" [reviewed and checked by Shaykh Dr Haitham Sarhan].
- Attachment: one PDF, "777.53 KB", https://d1.islamhouse.com/data/ar/ih_books/single_010/ar-almuqadimat-alajrumia.pdf. No DOC on IslamHouse.
- Rights text on the page: only the site footer [H4]. No item-level licence.
- File [F1]:
  - 30 pages, A4. PDF CreationDate 2021-10-27. 11 embedded fonts (Lotus, AdwaaElsalaf and others), so the text is digitally typeset, not handwritten or lithographed.
  - p. 1 is a cover with "سلسلة متون معهد السنة - رقم 2 / النسخة الأولى - 1442" and the logo "معهد السنة As-Sunnah College".
  - p. 2 is the title page: "المقدّمةُ الآجُرُّومِيّةُ / لأَبي عَبد الله محمَّد بن محمَّد الصِّنهَاجي (ابن آجرُّوم) / توفي سنة ٧٢٣ هـ".
  - pp. 3-29 hold the matn (printed page numbers 2-28), 27 pages. It ends with "[وَاللهُ أَعْلَمُ / تَمَّتْ بِحَمْدِ اللهِ]".
  - p. 30 is the back cover, with "mahadsunnah.com" and "بإشراف الشيخ الدكتور هيثم سرحان" [under the supervision of Shaykh Dr Haitham Sarhan].
  - The text is fully vocalized. There is light apparatus: bracketed words, and footnote (1) on p. 3, "ساقط من بعض النسخ" [missing from some copies].
  - The text layer extracts with defects: lam-alif ligatures are broken and diacritics are misplaced, e.g. the title page extracts as "املقَدَمةََاآلجَرَومَيَةَََ".
  - Searching the text for "حقوق", "وقف", "يجوز", "لكل مسلم", "مجان", "توزيع" and "طبع" found no rights statement. The covers (pp. 1 and 30) are images and were read visually; they carry no rights statement either.
- Same edition at the publisher [P2]: https://sarhaan.com/ab/المقدمة-الآجرومية/ (percent-encoded in the fetch). It offers "PDF / DOC 764 KB / 11 MB" and is labelled "Free Islamic Book" and "Free Download".
  - Its PDF [F2] has 28 pages (CreationDate 2021-06-07). Its text layer is byte-identical to IslamHouse pp. 2-29; the IslamHouse file adds the two covers.
  - Its DOC [F3] is a Word 97-2003 file with "Number of Pages: 20" and "Last Saved Time/Date: Sat Oct 2 21:29:00 2021" (from `file`). It was not opened further.
- Publisher statements:
  - [P1] https://sarhaan.com/ home page banner, repeated on every page fetched, including [P2]: "كتب الشيخ هيثم سرحان حفظه الله متوفرة مجانًا في المسجد النبوي … متوفرة بجميع اللغات | يحق لكل مسلم طباعة المواد المنشورة في الموقع شريطة عدم التغيير في المحتوى" [Shaykh Haitham Sarhan's books are available free of charge in the Prophet's Mosque … available in all languages | every Muslim has the right to print the materials published on the site, provided the content is not changed].
  - [P3] https://mahadsunnah.com/ (the "معهد السنة" named on the covers), footer: "© 2025 Mahad Sunnah. All Rights Reserved. Empowering Learning Worldwide." This is a website footer. It does not refer to the matn.
- Assessment (no legal opinion): the only express permission found is the publisher's site-wide "يحق لكل مسلم طباعة … شريطة عدم التغيير". It is not worded as waqf and does not mention digital reuse. IslamHouse's FAQ [H3] says it publishes others' works only when their rights are fully open (quoted in B7).

#### [H7] Item 2831210: جامع المتون للحفظ
- Page: https://islamhouse.com/ar/books/2831210. Date: "18 / 8 / 1442 , 1/4/2021". Publisher: "جمعية الدعوة والإرشاد وتوعية الجاليات بالزلفي". Description: "هذه متون في العقيدة و متن في النحو ومتن في الحديث ومتن في المصطلح ليسهل على طالب العلم حفظها" [these are mutun in creed, one in grammar, one in hadith and one in hadith terminology, for the student to memorise easily].
- Attachment: one PDF, "622.76 KB", https://d1.islamhouse.com/data/ar/ih_books/single_010/ar-gam3-almtoon.pdf.
- File [F4]:
  - 129 pages, page size about 8 x 12 cm. Producer iLovePDF.
  - p. 1 is the cover, listing "الأصول الثلاثة / القواعد الأربع / الأربعون النووية / منظومة البيقوني / متن الآجرومية".
  - p. 3 is the imprint: "جامع المتون للحفظ / إعداد: جمعية الدعوة والإرشاد وتوعية الجاليات بالزلفي / الطبعة الثانية: 1442/6", then the King Fahd National Library CIP block beginning "ح شعبة توعية الجاليات بالزلفي … ردمك 9960-864-10-3 … رقم الإيداع: 23/1918". My reading, not stated in the file: in that CIP format "ح" precedes the rights holder.
  - The matn occupies pp. 97-128 (printed 96-127), 32 small pages, typeset and fully vocalized. It ends "تَمَّ بِحَمْدِ اللهِ".
  - p. 129 is the contents page.
  - No "وقف", "مجان", "يوزع" or "لا يباع" was found in the text layer or on the rendered pages 1-5, 97-98 and 128-129.

#### Not found on IslamHouse
- No other bare-matn Ajurrumiyya book item.
- No item carrying "وقف" or a Creative Commons licence.

### A2. al-Maktaba al-Waqfiyya (waqfeya.net)

#### How the search was done
- The site search (https://waqfeya.net/search?q=…) and category paging are rendered client-side. The HTML returned no results, and `?page=N` returned the same first 30 items.
- The site's backend API is undocumented and was not queried.
- Items were found with a web search (`site:waqfeya.net` with "الآجرومية", "المقدمة الآجرومية" and "متن الآجرومية") and from the Waqfeya author page for Ibn Ajurrum: https://waqfeya.net/authors/ابن-آجروم-97bab07338df440e9b76c2770eb3ef3b. Its payload has `"bookCount":2` and lists exactly the two items below.

#### [W5] الآجرومية - ت: النبهان
- Page: https://waqfeya.net/books/الآجرومية-ت-النبهان-dc14ac9fe5f44635b09e2c0bc0343fb9 (legacy https://waqfeya.net/book.php?bid=8362 redirects here).
- Fields: "المحقق حايف النبهان", "تاريخ النشر 1431 - 2010", "عدد الصفحات 104", "أُضيف للمكتبة 02/11/2014". The page payload has `"publisher":""` and `"description":""`.
- Download: https://archive.org/download/WAQ110718/110718.pdf. The first attempt returned HTTP 500; the retry succeeded.
- archive.org metadata (https://archive.org/metadata/WAQ110718): `uploader: waqfeya2up@gmail.com`, `addeddate: 2014-02-11`. No `licenseurl`, `rights` or `possible-copyright-status`.
- File [F5]: 104 pages, image-only scan (Acrobat 7.0 Image Conversion, 2010-06-19) of a typeset print.
  - p. 1 is the title page: "الآجرومية … تحقيق حايف النبهان / تقديم د. محمد حسان الطيان". pp. 2 and 4 are blank.
  - p. 5 opens "تصدير بقلم د. محمد حسان الطيان".
  - p. 36 shows manuscript plates of commentaries. The vocalized edited text with variant-reading footnotes was seen on pp. 50 and 95. The exact range of the matn was not determined.
  - p. 104: "الطبعة الأولى ١٤٣١هـ - ٢٠١٠م".
  - No rights or waqf statement on pp. 1-6 and 103-104. The archive.org OCR (`110718_djvu.txt`) contains none of the keywords searched.

#### [W6] متن الآجرومية ويليه ملحة الإعراب
- Page: https://waqfeya.net/books/متن-الآجرومية-ويليه-ملحة-الإعراب-1888f19b510e4821bd47d552f42391fd (legacy bid=5966).
- Fields: "الناشر دار الصميعي", "تاريخ النشر 1419 - 1998", "عدد الصفحات 51".
- archive.org item `waqmamme`: `uploader: waqfeya2up@gmail.com`, added 2011-01-02. No licence or rights fields.
- File [F6]: 51 pages, image-only scan (Acrobat 7.05, 2008-10-28) of a typeset print.
  - p. 1 is the series cover "متون النحو (1) متن الآجرومية … ويليه (2) ملحة الإعراب … دار الصميعي للنشر والتوزيع".
  - p. 2 is the imprint: "جميع الحقوق محفوظة / الطبعة الأولى / ١٤١٩هـ - ١٩٩٨م / دار الصميعي للنشر والتوزيع / … الرياض …".
  - The contents on p. 51 put the matn at p. 3 and the Mulha at p. 25, so the matn is about 22 pages. It is fully vocalized (p. 6 viewed).

#### Related Waqfeya items (sharh, not bare matn), checked because they are ministry-of-awqaf prints
- [W8] التحفة السنية بشرح المقدمة الآجرومية - ط. أوقاف قطر (bid=8940; archive.org `WAQ86779`, uploader `waqfeya4u@gmail.com`, no licence fields). File [F7], 183 pages:
  - Cover (p. 1): "طبع على نفقة وزارة الأوقاف والشؤون الإسلامية / إدارة الشؤون الإسلامية / دولة قطر" [printed at the expense of the Ministry of Awqaf …].
  - p. 4: "حُقوقُ الطَّبْعِ مَحْفُوظَة ١٤٢٨هـ - ٢٠٠٧م" [printing rights reserved].
- [W9] شرح متن الآجرومية - ط. الأوقاف السعودية (al-Kafrawi; bid=10768; archive.org `fp144441_202604`, `uploader: galissaleh@gmail.com`, added 2026-04-27, no licence fields). File [F8], 222 pages:
  - The cover (p. 1) reads, as far as legible at 60 dpi, "من إصدارات وزارة الشؤون الإسلامية والأوقاف والدعوة والإرشاد – المملكة العربية السعودية".
  - pp. 2-4 hold the title page and the introduction. No imprint page is in the scan. No waqf statement on pp. 1-4 or 221-222.

---

## Part B. Recheck of library terms (download; personal, educational, research use)

### B1. Shamela: confirmed
- [S1] https://shamela.ws/page/terms is unchanged: still "آخر تحديث: 19 سبتمبر 2026", MCP scope. "يجوز استخدام الخدمة للبحث والقراءة والتوثيق المشروع" / "You may use the service for lawful research, reading, and citation." The content-rights clause is unchanged.
- [S2] robots.txt and [S3] llms.txt are unchanged in substance. robots.txt now also says "The site's only host is https://shamela.ws; www, read, ftp and mail redirect to it."
- New sources read, none with a download or study grant:
  - [S9] https://shamela.ws/page/privacy, "سياسة الخصوصية لخدمة الشاملة MCP", dated "آخر تحديث: 19 سبتمبر 2026". It covers data handling only.
  - [S5] About modal: "مشروع مجاني لا يهدف للربح، لخدمة طلاب العلم والباحثين." [a free non-profit project serving students and researchers]. This states the project's purpose; it is not a licence.
  - [S10] Home meta description: "مكتبة إسلامية مجانية … بنصوص كاملة قابلة للبحث والنسخ" [a free Islamic library … with full texts that can be searched and copied]. This describes a feature, not a grant.
  - [S11] https://shamela.ws/ai and https://shamela.ws/page/contribute: only the non-profit wording.
  - [S12] Legacy FAQ https://old.shamela.ws/index.php/page/faq2: about import and versions, no rights statement. The footer is the same as [S7].
- [S4] The download page offers installers and "مجلد البيانات التام" [the full data folder] with no terms. Downloading is still "not stated".
- Failed: /page/about, /page/faq, /page/contact (404).

### B2. OpenITI: confirmed
- [O1] https://zenodo.org/api/records/17767721: `"license": {"id": "cc-by-nc-sa-4.0"}`, `access_right: open`, version "2025.1.9", record modified 2026-02-11. `/versions/latest` resolves to the same record, so there is no newer release.
- [O3] The KITAB FAQ text is verbatim as before ("OpenITI is published under the CC BY-NC-SA 4.0 license. You can use the corpus and publish or share your works based on it according to the license. …").
- The first Zenodo API request returned a 403 "unusual traffic" page. It succeeded with `Accept: application/json`.

### B3. Internet Archive: confirmed
- [I1] Item `ia-page-terms`: `item_last_updated` is still 1746141055, and the text still reads "Terms of Use 31 Dec 2014". "Access to the Archive's Collections is provided at no cost to you and is granted for scholarship and research purposes only." and "… limited to noninfringing or fair use under copyright law." are unchanged.
- The prior note's "unclear" for download stands. The grant is access "for scholarship and research purposes only", so research use is expressly in scope. The prior note did record this.
- [I6] https://help.archive.org/help/downloading-a-basic-guide/ covers mechanics only ("Are all the files on the Internet Archive downloadable? No, not all files are downloadable."). It says nothing about rights.
- [I3] The rights page is unchanged.
- All four archive.org items in Part A have no `licenseurl` or `rights` field.

### B4. Waqfeya: confirmed, with one missed item
- [W1] The footer is unchanged: "© 2026 المكتبة الوقفية. جميع الحقوق محفوظة" and "مشروع غير ربحي لخدمة طلبة العلم والباحثين". "سياسة الخصوصية" and "اتصل بنا" still point to `href="#"`, "عن المكتبة" points to `/categories`, and "الأرشيف" points to `/books`.
- [W2] robots.txt is unchanged. [W3] /about, /terms, /privacy and /contact still return 404, as does /llms.txt.
- Missed earlier: the book pages' meta description, e.g. [W5], reads "اقرأ أو حمل الكتاب من مكتبة الوقفية - الآجرومية - ت: النبهان" [read or download the book from the Waqfiyya library - …]. The home page meta reads "مكتبة وقفية للكتب المصوّرة والفهارس" [a waqf library of scanned books and catalogues].
- These are the operator's invitation to read or download and its self-description as a waqf library. They are not a licence, and the content-level rights stay with each publisher (see the Dar al-Sumay'i "جميع الحقوق محفوظة" in A2).

### B5. turath.io: confirmed (no terms), with operator statements missed earlier
- [T2] robots.txt is unchanged.
- [T3] /terms, /about and /privacy return 404, as do /llms.txt and /faq. nuqayah.com /terms and /privacy also return 404.
- Missed earlier:
  - [T7] https://turath.io/ meta description: "اقرأ وحمّل أكثر من ٦٧٤٣٠ كتاب من كتب التراث الإسلامي" [read and download more than 67,430 books of Islamic heritage].
  - [T7] The collection blurb for Waqfeya: "كتب مصورة من المكتبة الوقفية، مع نصها المستخرج آليًا من الصور (OCR) للقراءة والتصفح، وروابط تحميل النسخ المصورة." [scanned books from al-Maktaba al-Waqfiyya, with text machine-extracted (OCR) for reading and browsing, and download links for the scans].
  - [T8] Google Play description of `com.nuqayah.turath` (https://play.google.com/store/apps/details?id=com.nuqayah.turath&hl=ar): "«تراث» مكتبة مجانية …", "• تحميل الكتب لقراءتها دون إنترنت." [download books to read offline] and "نصوص الكتب من المكتبة الشاملة." [the book texts are from al-Maktaba al-Shamela].
  - [T5] https://nuqayah.com/about: "نطوّر أدوات للقراءة والبحث والتعلم ينتفع بها الناس في دراستهم وبحثهم وتدبرهم" [we build tools for reading, search and learning that people use in their study, research and reflection]. Also "جميع مشاريعنا مجانية بالكامل وخالية من الإعلانات" [all our projects are entirely free and ad-free]. The footer still has "جميع الحقوق محفوظة.".
- None of these is a licence. They are invitations and feature descriptions.

### B6. ACO (NYU): confirmed, with statements missed earlier and a dead link
- [A1] https://aco.dlib.nyu.edu/about: the public-domain statement is unchanged, in English and Arabic.
- Missed earlier, on the same page:
  - "ACO aims to digitize, preserve, and provide free open access to a wide variety of Arabic language books …"
  - "ACO can be used by anyone, anywhere in the world, who is interested in Arabic language works. Specifically, the target audience is for students, scholars, academics, researchers, librarians, and general interest readers."
  - The Arabic: "يهدف … إلى رقمنة وحفظ وتوفير الولوج المفتوح" [aims to digitise, preserve and provide open access].
- [A3] The item viewer still offers "Download: High resolution PDF / Low resolution PDF".
- Changed: the takedown link http://dlib.nyu.edu/aco/takedownpolicy/ now redirects to https://aco.dlib.nyu.edu/takedownpolicy, which returns 404 ("The route takedownpolicy could not be found."). /takedown and /takedown-policy also return 404.
- [A5] The policy text, read from the Wayback snapshot http://web.archive.org/web/20251108212843/http://dlib.nyu.edu/aco/takedownpolicy/:
  - "If you are a rights holder and are concerned that you have found material on this website for which you have not granted permission (or is not covered by a copyright exception under applicable copyright laws), you may request the removal of the material from our site by submitting a notice … to lib-collectionsrights@nyu.edu."
  - "Upon receiving a notice that includes the details listed above, we will remove the allegedly infringing material from public view while we assess the issues identified in your notice."
- [A2] robots.txt is unchanged (empty `Disallow:`).

### B7. IslamHouse (new to this series)
- [H3] FAQ, https://d1.islamhouse.com/html/faq.htm, linked as "أسئلة متكررة" from the about page [H5]. It shows "آخر تحديث: 26-10-2011".
  - Q: "هل تنشرون إنتاجات الآخرين ؟ وهل حقوق إنتاجاتكم مفتوحة ؟ …" A: "نعم نحن ننشر إنتاجات الآخرين على أن تكون حقوقهم مفتوحة بالكامل قبل أن ننشرها، أي أنه يحق لزائر الموقع الاستفادة من محتويات الموقع ونشرها بمختلف الوسائل دون تغيير في المحتوى العلمي شرط الإشارة إلى المصدر." [Yes, we publish others' works provided their rights are fully open before we publish them; that is, a visitor has the right to benefit from the site's contents and to publish them by any means, without changing the scholarly content, on condition of citing the source.]
  - Q: "هل يحق لي المتاجرة بالمواد التي تنشرونها ؟" [may I trade in the materials you publish?] A: "لا مانع إن كانت المادة من إنتاج المكتب التعاوني للدعوة والإرشاد وتوعية الجاليات بحي الربوة في مدينة الرياض، شريطة الإشارة إلى المصدر ودون تغيير في محتوى المادة … وأما إذا كان مصدر المادة جهة أخرى غير مكتب الربوة فنرجو التباحث معهم." [No objection if the material is produced by the Rabwah office, with attribution and without changing the content …; if the source is another body, please negotiate with them.]
  - Q: "أريد الحصول على نسخة كاملة من الموقع ؟" A: "… أو اطلع على بوابة التورنت" [… or see the torrent portal].
  - Q: "لم أستطع تنزيل مادة …" A: "بزر الفأرة الأيمن اختر "حفظ باسم" …" [right-click and choose "save as"]. This is a download instruction.
- [H4] Footer on every item page: "يلتزم الموقع بحفظ حقوق الملكية الفكرية للجهات والأفراد وفق نظام حماية حقوق المؤلف بالمملكة العربية السعودية ولائحته التنفيذية. ونأمل ممن لديه ملاحظة على أي مادة في الموقع تخالف نظام حقوق الملكية الفكرية مراسلتنا على هذا النموذج" [the site undertakes to protect IP rights under the Saudi copyright law and its implementing regulations; anyone with a concern … please write via this form (https://islamhouse.com/ar/tawasal)]. Also "© موقع IslamHouse.com".
- [H5] About, https://d1.islamhouse.com/data/ar/about_us/index_about.html:
  - title "مرجعية مجانية للتعريف بالإسلام بلغات العالم" [a free reference for introducing Islam in the world's languages]
  - aims include "إثراء ساحة الإنترنت بالمادة العلمية الدعوية المجانية الموثوقة" [enriching the internet with free, reliable material]
  - operator: "جمعية الدعوة وتوعيــة الجاليات بالربــوة"
- [H6] API docs (Postman): "Public API key used for calling all API requests. It's free to use".
- [H8] Robots, https://islamhouse.com/robots.txt: `User-agent: *`, `Content-Signal: search=yes,ai-train=no,use=reference`, `Allow: /`. It then disallows named AI and training crawlers, including GPTBot, ClaudeBot, anthropic-ai, CCBot and Google-Extended.
- [H9] Google Play description of `com.islamhouse`: "وصول مجاني: يتمتع المستخدمون بإمكانية الوصول إلى كامل محتوى التطبيق مجاناً، مع خيارات تحميل صيغ متعددة" [free access to all content, with options to download multiple formats].
- Failed: https://islamhouse.com/ar/terms, /en/terms, /terms, /ar/about, /en/about (404), and https://d1.islamhouse.com/data/en/about_us/index_about.html (404). No separate terms-of-use page was found.

### Delta table against TERMS_2026-12-06.md Summary

| Library | (1) Download | (2) Personal / educational / research use | Status |
|---|---|---|---|
| Shamela | not stated; download page offers program and data [S4] | research, reading, citation permitted for the MCP service [S1]; purpose "لخدمة طلاب العلم والباحثين" [S5] | confirmed; purpose line, privacy page and meta noted |
| OpenITI | allowed (CC BY-NC-SA) [O1, O3] | allowed non-commercially [O3, O5] | confirmed; 2025.1.9 still latest |
| Internet Archive | unclear (per-item) [I1] | access "granted for scholarship and research purposes only" [I1] | confirmed, terms unchanged |
| Waqfeya | not stated; meta "اقرأ أو حمل الكتاب" is an invitation [W5] | not stated; footer "لخدمة طلبة العلم والباحثين" is purpose [W1] | confirmed; meta invitation missed earlier |
| turath.io | not stated; "اقرأ وحمّل" and offline download are invitations and features [T7, T8] | not stated; operator "ينتفع بها الناس في دراستهم وبحثهم" is purpose [T5] | confirmed; invitations missed earlier |
| ACO | not stated as a grant; PDFs offered [A3] | "can be used by anyone … students, scholars …", "free open access" [A1] | confirmed; audience/purpose lines missed; takedown page now 404 [A5] |
| IslamHouse | download instructions and API "free to use" [H3, H6]; FAQ open-rights condition | FAQ: visitors may benefit and republish by any means, unchanged, with attribution [H3]; commercial only for Rabwah works [H3] | new; the only explicit reuse permission found in Part B |

No source in Part B was found to have been recorded wrongly in the prior note. The prior note did not cover IslamHouse.

---

## Downloaded files (not in git)

All are in `/tmp/ajurrum.ojUlg2/pdf/`, a directory created with `mktemp -d`.

| id | file | bytes | SHA-256 | source URL |
|---|---|---|---|---|
| F1 | ih_2832482_ar-almuqadimat-alajrumia.pdf | 796188 | 55137f0f68f77ce63541286e6cedf934a9bf20c6aa7ceeb21a13a146f1a3a8e0 | https://d1.islamhouse.com/data/ar/ih_books/single_010/ar-almuqadimat-alajrumia.pdf |
| F2 | sarhaan_ajr.pdf | 782129 | 7e782091842b44f56fb3d7c2915e2f2b5be810928fdaad0cbdad42963ae57a30 | sarhaan.com [P2], `?wpdmdl=774&ind=9570` |
| F3 | sarhaan_ajr.doc | 11557888 | c58fcb27d512c48be423c2ec6073cf965fd393e23077c91bd11adb25eb659358 | sarhaan.com [P2], `?wpdmdl=774&ind=50750` |
| F4 | ih_2831210_ar-gam3-almtoon.pdf | 637709 | 79074e129b73e29d887cf8c9a681334578da476dc8dd8e843d5e6b87708e296c | https://d1.islamhouse.com/data/ar/ih_books/single_010/ar-gam3-almtoon.pdf |
| F5 | wq_WAQ110718_110718.pdf | 2058908 | a3adad8a845a61e805da7e8feeacc73934a958de3749d3666b4efe2138194283 | https://archive.org/download/WAQ110718/110718.pdf |
| F6 | wq_waqmamme_mamme.pdf | 633742 | 1d1c8fdd8445ebbaa301de260912cf70183091085f77fded8f2f9f1235874c11 | https://archive.org/download/waqmamme/mamme.pdf |
| F7 | wq_WAQ86779_86779.pdf | 3080008 | e07c666e36985e9e123e4bd0fb8f6e48207ad81ee60952e7ff4f51f3a58823e8 | https://archive.org/download/WAQ86779/86779.pdf |
| F8 | wq_fp144441_144441.pdf | 5202602 | 7f55e7e433369e38919b0a55c338a30a2f0b0634650d9468652bbf23285d82a1 | https://archive.org/download/fp144441_202604/144441.pdf |

F5 and F6 also match the SHA-1 values in their archive.org file lists. Page renders (60 dpi) are in `/tmp/ajurrum.ojUlg2/img/`.

## Limits of this check
- The Waqfeya search is client-side, and its backend API was not queried. Bare-matn coverage there rests on the Ibn Ajurrum author page (`bookCount: 2`) and web search. Collection volumes that contain the matn under another title, e.g. majmu'at al-mutun, were not searched on Waqfeya.
- On IslamHouse, only items under the Ibn Ajurrum author page, the "متون النحو" category and the site search were checked.
- The Nabhan scan [F5] was viewed on pp. 1-6, 36, 50, 95 and 103-104 only.
- App stores: only the Google Play pages of IslamHouse and turath were read. The Shamela and Waqfeya apps and the Apple App Store pages were not checked.
- No publisher or library was contacted.
