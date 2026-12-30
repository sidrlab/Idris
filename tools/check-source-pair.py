#!/usr/bin/env python3
"""Check a P0-source reference pair (fixtures/source/<id>/) against its manifest.

Usage:
  python3 -I tools/check-source-pair.py PAIR_DIR            check one pair
  python3 -I tools/check-source-pair.py --self-test PAIR_DIR check the pair, then corrupted copies must fail

Python stdlib only. Exit code 0 when every check passes, 1 otherwise.
Checks: FacsimileRevision bytes and SHA-256, page count read from the PDF, matn range;
for every TextRevision its SHA-256, scalar count and page spans; verified Page-Anchor
cover the text without gaps or overlaps on every matn page; the encoding convention
(#61 Q26, Q29) for letter-level text; illegible marks inside the text; the rights table
holds each of the 11 operations of docs/specs/security.md exactly once; the fields that make
the pair a book package, with the numbers of docs/specs/book-package.md, and printed labels
that go up by one with the page. The product reads the package with its own code, crates/package.
"""
import copy
import hashlib
import json
import pathlib
import re
import shutil
import sys
import tempfile
import zlib

OPERATIONS = ('discovery', 'remote view', 'citation', 'storage', 'index', 'OCR',
              'external model', 'translation', 'offline', 'export', 'redistribution')
DECISIONS = ('allow', 'deny', 'unknown')
CONDITIONS = ('attribution', 'unchanged', 'no training', 'original shown unchanged')
# The numbers of docs/specs/book-package.md.
BASIS_IDS, METHODS, REVIEWERS = (1,), (1,), (1,)
TATWEEL = 'ـ'
# Vowel marks and other Arabic diacritics: absent from letter-level text (Q29).
MARKS = re.compile('[ؐ-ًؚ-ٰٟۖ-ۭ]')
PUNCT = set(' \n()[]«»-.:!?,;"\'/*') | {'،', '؛', '؟'} | set('0123456789')


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def inside(root, rel, errors, what):
    """Resolve a manifest path; it must stay inside the pair directory."""
    p = pathlib.PurePosixPath(rel)
    if p.is_absolute() or '..' in p.parts:
        errors.append(f'{what}: path {rel!r} leaves the pair directory')
        return None
    path = root / p
    if not path.is_file():
        errors.append(f'{what}: file {rel!r} is missing')
        return None
    return path


def pdf_pages(data):
    """Count page leaves of a PDF, including objects packed in Flate object streams."""
    bodies = [data]
    for m in re.finditer(rb'/Type\s*/ObjStm.*?stream\r?\n', data, re.S):
        end = data.find(b'endstream', m.end())
        try:
            bodies.append(zlib.decompress(data[m.end():end]))
        except zlib.error:
            return None, 'unreadable object stream'
    leaves = sum(len(re.findall(rb'/Type\s*/Page(?![a-zA-Z])', b)) for b in bodies)
    counts = [int(c) for b in bodies for c in re.findall(rb'/Type\s*/Pages\b[^>]*?/Count\s+(\d+)', b)]
    counts += [int(c) for b in bodies for c in re.findall(rb'/Count\s+(\d+)[^>]*?/Type\s*/Pages\b', b)]
    if not counts:
        return None, 'no /Pages /Count found'
    if leaves != max(counts):
        return None, f'{leaves} page objects but root /Count {max(counts)}'
    return leaves, None


def check_spans(spans, text, matn, what, verified, errors):
    pages = [s.get('page') for s in spans]
    if pages != list(range(matn[0], matn[1] + 1)):
        errors.append(f'{what}: pages {pages} are not exactly matn pages {matn[0]}..{matn[1]} in order')
    n = len(text)
    prev = 0
    for s in spans:
        a, b, p = s.get('start'), s.get('end'), s.get('page')
        if not (isinstance(a, int) and isinstance(b, int)) or not 0 <= a < b <= n:
            errors.append(f'{what}: page {p} span [{a}, {b}) outside the text [0, {n}) or empty')
            return
        if a < prev:
            errors.append(f'{what}: page {p} span starts at {a}, overlaps the previous page ending at {prev}')
        elif a > prev:
            gap = text[prev:a]
            if verified:
                errors.append(f'{what}: gap [{prev}, {a}) before page {p}')
            elif set(gap) != {'\n'} or len(gap) != 1:
                errors.append(f'{what}: gap [{prev}, {a}) before page {p} is not a single joining LF')
        if verified and text[b - 1] != '\n':
            errors.append(f'{what}: page {p} does not end with LF')
        prev = b
    tail = n - prev
    if verified and tail:
        errors.append(f'{what}: last {tail} scalars are not covered by any page')
    if not verified and text[prev:] not in ('', '\n'):
        errors.append(f'{what}: text after the last page span')


def check_labels(anchors, what, errors):
    """Who checked the pages, and the numbers printed on them."""
    for field, known in (('method', METHODS), ('reviewer', REVIEWERS)):
        if anchors.get(field) not in known:
            errors.append(f'{what}: {field} {anchors.get(field)!r} not in {known}')
    prev = None
    for s in anchors.get('spans') or []:
        page, label = s.get('page'), s.get('label')
        if not isinstance(label, str) or len(label) > 32:
            errors.append(f'{what}: page {page} label {label!r} is not a string of at most 32 scalars')
            return
        number = int(label) if label.isdecimal() else None
        if None not in (prev, number) and number - prev[1] != page - prev[0]:
            errors.append(f'{what}: page {page} label {label} does not follow {prev[1]} of page {prev[0]}')
        prev = None if number is None else (page, number)


def check_package(m, errors):
    package, bases = m.get('package') or {}, m.get('bases') or {}
    if package.get('format') != 1:
        errors.append(f'package: format {package.get("format")!r}, must be 1')
    named = [t for t in m.get('text_revisions') or [] if t.get('id') == package.get('text_revision')]
    if len(named) != 1 or not named[0].get('page_anchors'):
        errors.append(f'package: {package.get("text_revision")!r} is not one TextRevision with Page-Anchor')
    attribution = package.get('attribution')
    if not isinstance(attribution, str) or not 1 <= len(attribution) <= 500:
        errors.append('package: attribution is not a string of 1 to 500 scalars')
    for name, number in bases.items():
        if number not in BASIS_IDS:
            errors.append(f'bases: {name!r} has BasisId {number!r}, not in {BASIS_IDS}')
    for r in m.get('rights') or []:
        if r.get('basis') is not None and r['basis'] not in bases:
            errors.append(f'rights: {r.get("operation")!r} has basis {r["basis"]!r}, not in bases')
        if not isinstance(r.get('conditions'), list) or not set(r['conditions']) <= set(CONDITIONS):
            errors.append(f'rights: {r.get("operation")!r} conditions {r.get("conditions")!r} not in {CONDITIONS}')


def check_letters(text, what, errors):
    """Encoding convention Q26 and letter level Q29."""
    if text.startswith('﻿'):
        errors.append(f'{what}: byte order mark')
    if not text.endswith('\n'):
        errors.append(f'{what}: text does not end with LF')
    if '\n\n' in text or text.startswith('\n'):
        errors.append(f'{what}: empty print line')
    for i, c in enumerate(text):
        o = ord(c)
        if c == TATWEEL:
            reason = 'tatweel'
        elif 0xFB50 <= o <= 0xFDFF or 0xFE70 <= o <= 0xFEFF:
            reason = 'presentation form'
        elif MARKS.match(c):
            reason = 'vowel mark or diacritic below letter level'
        elif 0x0600 <= o <= 0x06FF or c in PUNCT:
            continue
        else:
            reason = 'outside U+0600-06FF and the allowed punctuation'
        errors.append(f'{what}: scalar {i} U+{o:04X} — {reason}')
        return


def check_pair(root):
    root = pathlib.Path(root)
    errors = []
    try:
        m = json.loads((root / 'manifest.json').read_text(encoding='utf-8'))
    except (OSError, ValueError) as e:
        return [f'manifest.json: {e}']

    fr = m.get('facsimile_revision', {})
    pdf = inside(root, fr.get('path', ''), errors, 'facsimile')
    matn = (fr.get('matn_pages', {}).get('first'), fr.get('matn_pages', {}).get('last'))
    if pdf:
        data = pdf.read_bytes()
        if len(data) != fr.get('bytes'):
            errors.append(f'facsimile: {len(data)} bytes, manifest says {fr.get("bytes")}')
        if hashlib.sha256(data).hexdigest() != fr.get('sha256'):
            errors.append('facsimile: SHA-256 differs from manifest')
        pages, why = pdf_pages(data)
        if pages is None:
            errors.append(f'facsimile: page count not determined ({why})')
        elif pages != fr.get('pages'):
            errors.append(f'facsimile: PDF has {pages} pages, manifest says {fr.get("pages")}')
    if not (isinstance(matn[0], int) and isinstance(matn[1], int)
            and 1 <= matn[0] <= matn[1] <= (fr.get('pages') or 0)):
        errors.append(f'facsimile: matn pages {matn} outside 1..{fr.get("pages")}')
        return errors

    revisions = m.get('text_revisions') or []
    if not any(t.get('page_anchors', {}).get('status') == 'verified' for t in revisions):
        errors.append('text: no TextRevision with verified Page-Anchor')
    ids = [t.get('id') for t in revisions]
    if len(set(ids)) != len(ids):
        errors.append(f'text: duplicate TextRevision ids {ids}')
    for t in revisions:
        what = f'text {t.get("id")}'
        path = inside(root, t.get('path', ''), errors, what)
        if not path:
            continue
        raw = path.read_bytes()
        if hashlib.sha256(raw).hexdigest() != t.get('sha256'):
            errors.append(f'{what}: SHA-256 differs from manifest')
        try:
            text = raw.decode('utf-8')
        except UnicodeDecodeError as e:
            errors.append(f'{what}: not UTF-8 ({e})')
            continue
        if '\r' in text:
            errors.append(f'{what}: CR in text, lines must be LF')
        if len(text) != t.get('scalars'):
            errors.append(f'{what}: {len(text)} scalars, manifest says {t.get("scalars")}')
        anchors = t.get('page_anchors')
        if anchors is not None:
            if anchors.get('status') != 'verified' or anchors.get('unit') != 'Unicode scalar':
                errors.append(f'{what}: Page-Anchor must be verified and in Unicode scalars')
            check_spans(anchors.get('spans') or [], text, matn, what + ' Page-Anchor', True, errors)
            check_labels(anchors, what + ' Page-Anchor', errors)
        elif 'page_spans' in t:
            check_spans(t['page_spans'], text, matn, what + ' page_spans', False, errors)
        else:
            errors.append(f'{what}: neither page_anchors nor page_spans')
        if 'no vowel marks' in t.get('level', ''):
            check_letters(text, what, errors)
        prev = 0
        for k in t.get('illegible_marks', []):
            a, b = k.get('start'), k.get('end')
            if not (isinstance(a, int) and isinstance(b, int)) or not prev <= a < b <= len(text):
                errors.append(f'{what}: illegible mark [{a}, {b}) outside the text, empty or overlapping')
            else:
                prev = b

    rights = m.get('rights') or []
    ops = [r.get('operation') for r in rights]
    for op in OPERATIONS:
        if ops.count(op) != 1:
            errors.append(f'rights: operation {op!r} appears {ops.count(op)} times, must be once')
    for op in sorted(set(ops) - set(OPERATIONS), key=str):
        errors.append(f'rights: unknown operation {op!r}')
    for r in rights:
        if r.get('decision') not in DECISIONS:
            errors.append(f'rights: {r.get("operation")!r} decision {r.get("decision")!r} not in {DECISIONS}')
        if r.get('decision') == 'allow' and not r.get('basis'):
            errors.append(f'rights: {r.get("operation")!r} allowed without basis')
    check_package(m, errors)
    return errors


# ---- self-test: each corruption must be caught -------------------------------------------

def _verified(m):
    return next(t for t in m['text_revisions'] if t.get('page_anchors'))


def _rewrite_text(d, m, fn):
    """Change the verified text and refresh its hash and length, so only the content check can fail."""
    t = _verified(m)
    p = d / t['path']
    text = fn(p.read_text(encoding='utf-8'))
    p.write_bytes(text.encode('utf-8'))
    t['sha256'] = sha256(p)
    t['scalars'] = len(text)


def _first_letter(text, c):
    i = next(i for i, x in enumerate(text) if 'ء' <= x <= 'ي')
    return text[:i] + c + text[i + 1:]


def _flip_byte(d, m):
    p = d / m['facsimile_revision']['path']
    b = bytearray(p.read_bytes())
    b[len(b) // 2] ^= 0x01
    p.write_bytes(bytes(b))


def _span(m, page):
    return next(s for s in _verified(m)['page_anchors']['spans'] if s['page'] == page)


def _drop_page(m):
    spans = _verified(m)['page_anchors']['spans']
    i = len(spans) // 2
    spans[i - 1]['end'] = spans[i]['end']
    del spans[i]


CASES = [
    ('facsimile byte flipped', _flip_byte, 'facsimile: SHA-256'),
    ('facsimile page count in manifest', lambda d, m: m['facsimile_revision'].update(pages=29), 'PDF has 30 pages'),
    ('text byte changed, manifest kept', lambda d, m: (d / _verified(m)['path']).write_bytes(
        (d / _verified(m)['path']).read_bytes().replace('ا'.encode(), 'أ'.encode(), 1)), 'SHA-256 differs'),
    ('page missing from Page-Anchor', lambda d, m: _drop_page(m), 'not exactly matn pages'),
    ('Page-Anchor beyond the text', lambda d, m: _span(m, 29).update(end=_span(m, 29)['end'] + 5), 'outside the text'),
    ('Page-Anchor overlap', lambda d, m: _span(m, 10).update(start=_span(m, 10)['start'] - 1), 'overlaps'),
    ('Page-Anchor gap', lambda d, m: _span(m, 10).update(start=_span(m, 10)['start'] + 1), 'gap'),
    ('Page-Anchor not verified', lambda d, m: _verified(m)['page_anchors'].update(status='draft'), 'must be verified'),
    ('tatweel in text', lambda d, m: _rewrite_text(d, m, lambda t: _first_letter(t, TATWEEL)), 'tatweel'),
    ('presentation form in text', lambda d, m: _rewrite_text(d, m, lambda t: _first_letter(t, 'ﺍ')), 'presentation form'),
    ('vowel mark in text', lambda d, m: _rewrite_text(d, m, lambda t: _first_letter(t, 'َ')), 'vowel mark'),
    ('Latin letter in text', lambda d, m: _rewrite_text(d, m, lambda t: _first_letter(t, 'n')), 'outside U+0600'),
    ('empty print line', lambda d, m: _rewrite_text(d, m, lambda t: t.replace('\n', '\n\n', 1)), 'empty print line'),
    ('illegible mark out of range', lambda d, m: _verified(m).update(
        illegible_marks=[{'start': 5, 'end': _verified(m)['scalars'] + 1}]), 'illegible mark'),
    ('rights operation missing', lambda d, m: m['rights'].pop(), "'redistribution' appears 0 times"),
    ('rights operation duplicated', lambda d, m: m['rights'].append(copy.deepcopy(m['rights'][0])), "'discovery' appears 2 times"),
    ('rights decision invalid', lambda d, m: m['rights'][0].update(decision='maybe'), 'decision'),
    ('rights condition unknown', lambda d, m: m['rights'][0].update(conditions=['paid']), "conditions ['paid']"),
    ('basis without a number', lambda d, m: m['bases'].clear(), 'not in bases'),
    ('basis with an unknown number', lambda d, m: m['bases'].update(B1=2), 'has BasisId 2'),
    ('package format', lambda d, m: m['package'].update(format=2), 'format 2'),
    ('package names the raw OCR', lambda d, m: m['package'].update(text_revision='ocr-raw'), "'ocr-raw' is not one"),
    ('package without attribution', lambda d, m: m['package'].update(attribution=''), 'attribution'),
    ('method unknown', lambda d, m: _verified(m)['page_anchors'].update(method=2), 'method 2'),
    ('reviewer missing', lambda d, m: _verified(m)['page_anchors'].pop('reviewer'), 'reviewer None'),
    ('label missing', lambda d, m: _span(m, 12).pop('label'), 'page 12 label None'),
    ('label of the PDF page', lambda d, m: _span(m, 12).update(label='١٢'), 'page 12 label ١٢ does not follow 10'),
    ('path leaves pair directory', lambda d, m: _verified(m).update(path='../x.txt'), 'leaves the pair directory'),
]


def self_test(root):
    root = pathlib.Path(root)
    failed = 0
    with tempfile.TemporaryDirectory() as tmp:
        for name, mutate, expect in CASES:
            d = pathlib.Path(tmp) / 'pair'
            if d.exists():
                shutil.rmtree(d)
            shutil.copytree(root, d)
            m = json.loads((d / 'manifest.json').read_text(encoding='utf-8'))
            mutate(d, m)
            (d / 'manifest.json').write_text(json.dumps(m, ensure_ascii=False), encoding='utf-8')
            errors = check_pair(d)
            ok = any(expect in e for e in errors)
            failed += not ok
            print(f'{"caught" if ok else "MISSED"}  {name}' + ('' if ok else f'  (errors: {errors})'))
    return failed


def main(argv):
    test = argv[:1] == ['--self-test']
    args = argv[1:] if test else argv
    if len(args) != 1:
        print(__doc__.strip().split('\n\n')[1], file=sys.stderr)
        return 2
    errors = check_pair(args[0])
    for e in errors:
        print('FAIL ' + e)
    print(f'{args[0]}: ' + ('ok' if not errors else f'{len(errors)} failure(s)'))
    if test:
        missed = self_test(args[0])
        print(f'self-test: {len(CASES) - missed}/{len(CASES)} corruptions caught')
        return 1 if errors or missed else 0
    return 1 if errors else 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
