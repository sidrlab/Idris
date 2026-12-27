#!/usr/bin/env python3
# SPDX-License-Identifier: MPL-2.0
"""Check local links and anchors in every Markdown file tracked by git.

Usage (from the repository root):
  python3 -I tools/check-docs.py              every broken link as FILE:LINE, exit code 1
  python3 -I tools/check-docs.py --self-test  the parser on synthetic files, broken ones included

Python stdlib only. A link is local when it has no scheme (https:, mailto:). Its
target must be tracked by git, in the same letter case, or it is dead on GitHub.
An anchor of a Markdown file must be one of its headings or an HTML id; anchors of
other files (#L10) are not checked. Code blocks, code spans and HTML comments hold
no links. Anchors follow GitHub: the heading text in lower case, letters, marks,
digits, "_" and "-" kept, a space becomes "-", a repeated anchor gets -1, -2, ...

Accepted review materials must not be edited (AGENTS, rule 3), so their broken links
are listed in ACCEPTED one by one. Any other broken link there is still an error.
"""
import pathlib
import posixpath
import re
import subprocess
import sys
import unicodedata
import urllib.parse

FENCE = re.compile(r'^[ \t>]*(?:(?:[-*+]|\d+[.)])[ \t]+)*(`{3,}|~{3,})(.*)$')
COMMENT = re.compile(r'<!--.*?-->', re.S)
CODE_SPAN = re.compile(r'(?<![`\\])(`+)(?!`)((?:(?!\n[ \t]*\n).)+?)(?<!`)\1(?!`)', re.S)
URL = r'(<[^<>\n]*>|[^\s()<>]*(?:\([^\s()]*\)[^\s()]*)*)'
TITLE = r'''(?:\s+(?:"[^"]*"|'[^']*'))?'''
INLINE = re.compile(r'(?<!\\)\]\(\s*' + URL + TITLE + r'\s*\)')
DEFINITION = re.compile(r'^[ >]{0,3}\[[^\]\n]+\]:[ \t]*' + URL + TITLE + r'[ \t]*$', re.M)
HTML_LINK = re.compile(r'<(?:a|img)\b[^>]*?\b(?:href|src)="([^"]*)"')
HTML_ID = re.compile(r'<[a-z][^>]*?\b(?:id|name)="([^"]*)"')
HEADING = re.compile(r'^[ >]*#{1,6}[ \t]+(.*?)(?:[ \t]+#+)?[ \t]*$', re.M)
SCHEME = re.compile(r'[a-zA-Z][a-zA-Z0-9+.-]*:|//')

# (file, URL) of the broken links in the accepted reviews of E0, merged with PR #99.
F_018 = 'research/evidence-agent/a1-r5-review/counterexamples/F-018/CHECK.md'
F_026 = 'research/evidence-agent/a1-r5-review/counterexamples/F-026/CHECK.md'
ACCEPTED = {
    (F_018, '../../reviews/R4-architecture/REPORT.md#L44'),
    (F_026, '../../reviews/R1-mathematics/REPORT.md#L48-L50'),
    (F_026, '../../reviews/R2-rocq/REPORT.md#L79-L85'),
    (F_026, '../../reviews/R3-refinement/REPORT.md#L92'),
    (F_026, '../../reviews/R4-architecture/REPORT.md#L40'),
    ('verification/evidence-agent/reviews/w11-review/FINDINGS-definitions-2.md',
     '/home/ali/projects/Idris/Idris-spec-review/research/evidence-agent/codec-review/README.md'),
}


def blank(match):
    """Spaces in place of the text, so that offsets and line numbers stay."""
    return re.sub(r'[^\n]', ' ', match.group())


def without_code_blocks(text):
    lines, fence = text.split('\n'), None
    for i, line in enumerate(lines):
        m = FENCE.match(line)
        if fence:
            if m and m[1].startswith(fence) and not m[2].strip():
                fence = None
        elif m and not (m[1][0] == '`' and '`' in m[2]):
            fence = m[1]
        else:
            continue
        lines[i] = ''
    return '\n'.join(lines)


def anchors(text):
    """Anchors that GitHub gives to the headings, and explicit HTML ids."""
    text = COMMENT.sub(blank, without_code_blocks(text))
    found, seen = set(HTML_ID.findall(CODE_SPAN.sub(blank, text))), {}
    for m in HEADING.finditer(text):
        # Code spans keep their text as it is; the rest loses its markup.
        parts = re.split(r'(`+)(.+?)\1', m[1])
        for i in range(0, len(parts), 3):
            s = re.sub(r'!\[[^\]]*\]\([^)]*\)', '', parts[i])
            s = re.sub(r'\[([^\]]*)\]\([^)]*\)', r'\1', s)
            s = re.sub(r'<[^>]+>|\*+', '', s)
            parts[i] = re.sub(r'(?<!\w)_+(?=\S)|(?<=\S)_+(?!\w)', '', s)
        del parts[1::3]
        slug = ''.join('-' if c == ' ' else c for c in ''.join(parts).strip().lower()
                       if c in ' -' or unicodedata.category(c)[0] in 'LMN'
                       or unicodedata.category(c) == 'Pc')
        n = seen.get(slug, 0)
        seen[slug] = n + 1
        found.add(f'{slug}-{n}' if n else slug)
    return found


def links(text):
    """(line number, URL) of every link and image."""
    text = CODE_SPAN.sub(blank, COMMENT.sub(blank, without_code_blocks(text)))
    found = [(m.start(1), m[1]) for r in (INLINE, DEFINITION, HTML_LINK) for m in r.finditer(text)]
    return [(text.count('\n', 0, at) + 1, url.strip('<>')) for at, url in sorted(found)]


def check(texts, files, accepted=ACCEPTED):
    """Broken links of the Markdown files texts {path: text}, except the accepted ones;
    files are all tracked paths."""
    paths = set(files) | {'.'}
    for f in files:
        paths.update(str(p) for p in pathlib.PurePosixPath(f).parents)
    known = {path: anchors(text) for path, text in texts.items()}
    errors = []
    for path, text in sorted(texts.items()):
        for line, url in links(text):
            if SCHEME.match(url) or (path, url) in accepted:
                continue
            target, _, anchor = urllib.parse.unquote(url).partition('#')
            target = target.partition('?')[0]
            if target.startswith('/'):
                full = posixpath.normpath(target.lstrip('/') or '.')
            else:
                full = posixpath.normpath(posixpath.join(posixpath.dirname(path), target)) if target else path
            if full not in paths:
                errors.append(f'{path}:{line}: no file in git: {url}')
            elif anchor and full in known and anchor not in known[full]:
                errors.append(f'{path}:{line}: no anchor in {full}: {url}')
    return errors


# ---- self-test: every broken link must be caught, every good one must pass ---------------

OTHER = '''# Раздел 2. «Права» — и `код_1`!
## Повтор
## Повтор
## بابُ الطهارة
<a id="явный"></a>
```sh
# not a heading
```
'''
GOOD = [
    '[a](docs/other.md)', '[a](docs)', '[a](docs/#x)', '![a](/docs/p.png "title")', '[a](<docs/other.md>)',
    '[a](https://example.org/none.md#none)', '[a](mailto:a@example.org)', '[a](#здесь)',
    '[a](docs/other.md#раздел-2-права--и-код_1)', '[a](docs/other.md#повтор-1)',
    '[a](docs/other.md#%D0%BF%D0%BE%D0%B2%D1%82%D0%BE%D1%80)', '[a](docs/other.md#بابُ-الطهارة)',
    '[a](docs/other.md#явный)', '`[a](none.md)`', '```\n[a](none.md)\n```', '- x\n  ~~~\n  [a](none.md)\n  ~~~',
    '<!-- [a](none.md) -->',
]
BAD = [
    ('missing file', '[a](none.md)', 'README.md:3: no file'),
    ('missing image', '[![a](none.png)](docs)', 'README.md:3: no file'),
    ('other letter case', '[a](docs/Other.md)', 'README.md:3: no file'),
    ('path outside the repository', '[a](../none.md)', 'README.md:3: no file'),
    ('reference definition', '[a][b]\n\n[b]: none.md', 'README.md:5: no file'),
    ('HTML link', '<a href="none.md">a</a>', 'README.md:3: no file'),
    ('link text of two lines', '[a\nb](none.md)', 'README.md:4: no file'),
    ('link after a code block', '```\nx\n```\n[a](none.md)', 'README.md:6: no file'),
    ('missing anchor here', '[a](#нет)', 'README.md:3: no anchor'),
    ('missing anchor there', '[a](docs/other.md#нет)', 'README.md:3: no anchor'),
    ('anchor in capitals', '[a](docs/other.md#Повтор)', 'README.md:3: no anchor'),
    ('one repeat too many', '[a](docs/other.md#повтор-2)', 'README.md:3: no anchor'),
    ('heading inside a code block', '[a](docs/other.md#not-a-heading)', 'README.md:3: no anchor'),
    ('accepted link', '[a](accepted.md)', None),
    ('another link in the same file', '[a](accepted.md)\n[a](none.md)', 'README.md:4: no file'),
    ('link accepted in another file', '[a](elsewhere.md)', 'README.md:3: no file'),
]
ACCEPTED_IN_TEST = {('README.md', 'accepted.md'), ('docs/other.md', 'elsewhere.md')}


def self_test():
    cases = [(f'good link {body!r}', body, None) for body in GOOD] + BAD
    failed = 0
    for name, body, expect in cases:
        texts = {'README.md': f'# Здесь\n\n{body}\n', 'docs/other.md': OTHER}
        errors = check(texts, [*texts, 'docs/p.png'], ACCEPTED_IN_TEST)
        ok = len(errors) == 1 and errors[0].startswith(expect) if expect else not errors
        failed += not ok
        print(f'{"ok    " if ok else "FAILED"}  {name}' + ('' if ok else f'  (errors: {errors})'))
    print(f'self-test: {len(cases) - failed}/{len(cases)} cases')
    return failed


def main(argv):
    if argv == ['--self-test']:
        return 1 if self_test() else 0
    if argv:
        print(__doc__.strip().split('\n\n')[1], file=sys.stderr)
        return 2
    files = subprocess.run(['git', 'ls-files', '-z'], check=True, capture_output=True,
                           encoding='utf-8').stdout.split('\0')[:-1]
    files = [f for f in files if pathlib.Path(f).exists()]
    texts = {f: pathlib.Path(f).read_text(encoding='utf-8') for f in files if f.endswith('.md')}
    errors = check(texts, files)
    print('\n'.join(errors + [f'{len(texts)} files, ' + (f'{len(errors)} broken' if errors else 'ok')]))
    return 1 if errors else 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
