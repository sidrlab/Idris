#!/usr/bin/env python3
"""W9. The cumulative audit of E0: the tables of AUDIT.md against the repository and the compiled modules.

    python3 -I audit.py CHECKOUT BUILD

CHECKOUT is a checkout of the revision, with the whole history and the tags of the accepted stages.
BUILD has its modules compiled with their .glob files, and AuditE0.log, the output of AuditE0.v. The
scenario of W9 gives its own build. Neither directory is changed.

The audit passes at the candidate and at later revisions, which add the recorded run and the
acceptance of W9. Otherwise it lists every difference. The meaning of the formulas and of their
premises is not compared, that is the subject of the review."""
import collections
import concurrent.futures
import hashlib
import os
import pathlib
import re
import subprocess
import sys
import tempfile
import time

EA = 'verification/evidence-agent'
RESEARCH = 'research/evidence-agent'
DECISION = 'docs/architecture-v0.2/DECISION.md'
BASE = '5c950378fe40bb0106ffb9ad447ec64b01d91d2a'   # e0a-w9-base, DECISION §65
FROZEN = {'A1_SPECIFICATION_R5_CANDIDATE.md': 'e0a-a1-r5-frozen', 'E0B.md': 'e0b-frozen'}
AUDITS = (8, 10, 13, 11)      # the accepted audits with the goals of E0a
LOCAL = 9                     # since W9 and W10 a stage is accepted on a recorded local run, not on CI
SPEC = ('ReviewSpec', 'AdmissibleB', 'ViewSpecB', 'CodecSpecB', 'RegistrySpec', 'StatementsB', 'T5AdmissibleB')
REGIONS = ('accepted', 'definitions', 'properties', 'output')
PROOFS = {'Lemma', 'Theorem', 'Corollary', 'Example', 'Fact', 'Remark', 'Proposition'}
NAME = re.compile(r"`([A-Z]\w*\.[\w']+)`")

root, build = (pathlib.Path(a).resolve() for a in sys.argv[1:])
problems = []


def expect(condition, problem):
    if not condition:
        problems.append(problem)


def same(found, wanted, what):
    found, wanted = set(found), set(wanted)
    expect(found == wanted, f'{what}: not expected {sorted(found - wanted)}, missing {sorted(wanted - found)}')


def git(*args):
    return subprocess.run(['git', '-C', str(root), *args], check=True, stdout=subprocess.PIPE, encoding='utf-8').stdout


def commit(revision):   # its SHA, '' if there is none
    return subprocess.run(['git', '-C', str(root), 'rev-parse', '-q', '--verify', revision + '^{commit}'],
                          stdout=subprocess.PIPE, encoding='utf-8').stdout.strip()


def follows(old, new):
    return subprocess.run(['git', '-C', str(root), 'merge-base', '--is-ancestor', old, new]).returncode == 0


def tree(revision, *paths):   # path -> blob
    rows = git('ls-tree', '-r', '-z', revision, '--', *paths).split('\0')[:-1]
    return {path: header.split()[2] for header, path in (row.split('\t', 1) for row in rows)}


def read(path):
    return (root / path).read_text(encoding='utf-8')


def unchanged(blobs, what):   # the files of the checkout, byte for byte
    for path, blob in blobs.items():
        file = root / path
        data = file.read_bytes() if file.is_file() else None
        expect(data is not None and hashlib.sha1(b'blob %d\0' % len(data) + data).hexdigest() == blob,
               f'{path} differs from {what}')
    return len(blobs)


def regions(text):   # region -> its lines, between the marks of the audits
    region, lines = None, collections.defaultdict(list)
    for line in text.splitlines():
        if m := re.fullmatch(r'<!-- rocq-names: (\w+) -->', line):
            region = m[1]
        elif line == '<!-- /rocq-names -->':
            region = None
        elif region:
            lines[region].append(line)
    return lines


def rows(lines):   # the cells of the tables, a pipe inside of a cell is written \|
    return [[cell.strip() for cell in re.split(r'(?<!\\)\|', line)[1:-1]]
            for line in lines if line.startswith('|') and not re.fullmatch(r'[-|: ]+', line)]


def sections(text):   # anchor of GitHub -> title and lines of a section of the second level
    found, lines = {}, []
    for line in text.splitlines():
        if line.startswith('## '):
            title, lines = line[3:].strip(), []
            found[re.sub(r'[^\w\- ]', '', title.lower()).replace(' ', '-')] = title, lines
        lines.append(line)
    return found


# ---------- accepted stages ----------

def accepts(n, sha, title, lines):   # a decision that accepts Wn at this revision
    return re.search(rf'\bW{n}\b', title) and any(
        re.search(r'принят|принял|при[её]мк|accepted', line, re.I)
        and any(sha.startswith(short) for short in re.findall(r'`([0-9a-f]{7,40})`', line))
        and set(re.findall(r'e0a-w(\d+)-accepted', line)) <= {str(n)} for line in lines)


def audit_names(text):   # as in tools/check-package.sh, the text around the names may be corrected
    return {region: sorted(set(NAME.findall('\n'.join(lines)))) for region, lines in regions(text).items()}


def check_stages(audit):
    decisions = sections(read(DECISION))
    expect(commit('refs/tags/e0a-w9-base') == BASE, 'e0a-w9-base is not the base of W9')
    stages = {}
    for line in audit.splitlines():
        if m := re.fullmatch(r'\| W(\d+) \| `([0-9a-f]{40})` \| \[§(\d+)\]\([^)#]*DECISION\.md#([^)]+)\) \| .+ \|', line):
            stages[int(m[1])] = m[2]
            title, lines = decisions.get(m[4], ('', []))
            expect(title.startswith(m[3] + '.') and accepts(int(m[1]), m[2], title, lines),
                   f'W{m[1]}: DECISION §{m[3]} does not accept {m[2]}')
    tags = git('tag', '--merged', BASE, '-l', 'e0a-w*-accepted').split()
    same((f'e0a-w{n}-accepted' for n in stages), tags, 'Stages of the table and tags accepted before W9')
    chain = [*stages.values(), BASE]
    print(f'Stages accepted before W9: {len(stages)}, W' + ', W'.join(map(str, stages)))
    # The acceptance of W9 itself is not in the candidate. A later revision records it in DECISION.
    own = [(title, lines) for title, lines in decisions.values()
           if any('`e0a-w9-accepted`' in line and re.search(r'`[0-9a-f]{7,40}`', line) for line in lines)]
    if own:
        stages[9] = sha = commit('refs/tags/e0a-w9-accepted')
        expect(sha and any(accepts(9, sha, *decision) for decision in own), f'W9: DECISION does not accept {sha or "the tag"}')
        chain.append(sha or BASE)
        print(f'W9 is accepted at {sha}')
    else:
        print('W9: DECISION has no acceptance at this revision')
    chain.append('HEAD')
    for old, new in zip(chain, chain[1:]):
        expect(follows(old, new), f'{old} is not an ancestor of {new}')

    project, count, first = read(f'{EA}/rocq/_CoqProject'), {}, {}
    for n, sha in stages.items():
        if not expect_tag(n, sha):
            continue
        files = tree(sha, EA)
        for path in files:
            first.setdefault(path, n)
        count.update({path: blob for path, blob in files.items() if path.endswith('.v')
                      or path.startswith(f'{EA}/reviews/') and not path.endswith('.md')})
        unchanged({path: blob for path, blob in files.items() if path in count}, f'W{n}, accepted at {sha}')
        expect(project.startswith(git('show', f'{sha}:{EA}/rocq/_CoqProject')), f'_CoqProject does not continue the one of W{n}')
        if n in (*AUDITS, 9):
            path = f'{EA}/reviews/w{n}/AUDIT.md'
            expect(audit_names(git('show', f'{sha}:{path}')) == audit_names(read(path)), f'{path}: other names than accepted')
        if n >= LOCAL:
            path, script = f'{EA}/reviews/w{n}-review/LOCAL-{sha}.log', f'{EA}/reviews/w{n}/reproduce.sh'
            log = read(path).splitlines() if (root / path).is_file() else ['']
            expect(f'Revision {sha} = {sha}' in log and log[-1] == f'LOCAL PASS {sha} {script}', f'{path}: no successful run')
            expect(git('rev-list', '--count', 'HEAD', '--', path).strip() == '1', f'{path} was not recorded exactly once')
    print(f'Tags, decisions and order of the stages agree, {len(count)} accepted sources, scenarios and logs unchanged')
    print('Recorded runs with LOCAL PASS: W' + ', W'.join(str(n) for n in stages if n >= LOCAL))

    base = tree(BASE, f'{EA}/reviews', RESEARCH)
    print(f'As at the base of W9: {unchanged(base, "the base of W9")} files of {EA}/reviews and {RESEARCH}')
    for name, tag in FROZEN.items():
        expect(tree(f'refs/tags/{tag}', f'{RESEARCH}/{name}') == {f'{RESEARCH}/{name}': base.get(f'{RESEARCH}/{name}')},
               f'{name} differs from {tag}')
    print('Frozen texts: ' + ', '.join(FROZEN))
    return first


def expect_tag(n, sha):
    found = commit(f'refs/tags/e0a-w{n}-accepted')
    expect(found and found == sha, f'W{n}: e0a-w{n}-accepted is {found or "missing"}, not {sha}')
    return found and found == sha


# ---------- names ----------

def declarations():   # Module.name -> the word before it, by the lists of the compiler
    found = {}
    modules = re.findall(r'^(\w+)\.v$', read(f'{EA}/rocq/_CoqProject'), re.M)
    for m in modules:
        source, glob = (build / f'{m}.v').read_bytes(), (build / f'{m}.glob').read_text(encoding='utf-8')
        expect(source == (root / EA / 'rocq' / f'{m}.v').read_bytes()
               and glob.startswith(f'DIGEST {hashlib.md5(source).hexdigest()}\n'), f'{m}: the build has another source')
        for start, name in re.findall(r'^(?:prf|def|ind|rec) (\d+):\d+ \S+ (\S+)$', glob, re.M):
            before = re.search(rb'(\w+)\s+$', source[max(0, int(start) - 200):int(start)])
            expect(before and source.startswith(name.encode(), int(start)), f'{m}.glob: {name} is not at {start}')
            found[f'{m}.{name}'] = before[1].decode() if before else ''
    print(f'Declarations of {len(modules)} modules: {len(found)}')
    return found


def check_names(audit, first):
    declared, table = declarations(), {region: rows(lines) for region, lines in regions(audit).items()}
    listed = {r: list(dict.fromkeys(NAME.findall(' '.join(cell for row in table[r] for cell in row)))) for r in REGIONS}
    every = [name for r in REGIONS for name in listed[r]]
    expect(len(every) == len(set(every)), 'A name stands in two regions of AUDIT.md')
    same((n for n in every if n not in declared), (), 'Names without a declaration')
    same((n for r in REGIONS for n in listed[r] if (declared.get(n) in PROOFS) == (r == 'definitions')), (),
         'Theorems among the definitions or definitions among the theorems')

    commands = re.findall(r'^Print Assumptions (\S+)\.$', read(f'{EA}/rocq/AuditE0.v'), re.M)
    expect(len(commands) == len(set(commands)), 'AuditE0.v repeats a name')
    same(commands, every, 'AuditE0.v')
    closed = (build / 'AuditE0.log').read_text(encoding='utf-8').splitlines().count('Closed under the global context')
    expect(closed == len(commands), f'AuditE0.log: {closed} of {len(commands)} closed')
    print(f'AUDIT.md and AuditE0.v: {len(every)} names, {closed} closed under the global context')

    goals = {name for n in AUDITS for row in rows(regions(read(f'{EA}/reviews/w{n}/AUDIT.md'))['goals'])
             for name in NAME.findall(row[1]) if declared.get(name) in PROOFS}
    same(listed['accepted'], goals, 'Goals of the accepted audits')
    for row in table['accepted'][1:]:
        files = {EA + '/rocq/' + name.split('.')[0] + '.v' for name in NAME.findall(row[1])}
        same(row[column(table['accepted'], 'Этап')].split(', '), {f'W{first.get(file)}' for file in files}, f'Stage of {row[0]}')
    spec = {name for name, word in declared.items() if name.split('.')[0] in SPEC and word not in PROOFS}
    same(spec - set(listed['definitions']), (), 'Definitions of E0b outside of the table')
    print(f'Goals of the accepted audits: {len(goals)}, definitions of the {len(SPEC)} modules of E0b: {len(spec)}')

    # Two sections of the list for the freeze have no formulas, AUDIT.md says where they are treated.
    freeze = read(f'{RESEARCH}/e0b-review/README.md').split('\n## Перечень для заморозки\n')[1].split('\n## ')[0]
    freeze = [re.sub(r'\[([^]]*)\]\([^)]*\)', r'\1', row[0]) for row in rows(freeze.splitlines())[1:]]
    expect([row[0] for row in table['definitions'][1:]] + ['Внешние предпосылки', 'Соответствие A1-r5'] == freeze,
           'The table of definitions does not follow the list for the freeze')
    return listed, table


def column(table, title):
    return table[0].index(title)


# ---------- types and supports ----------

def ask(names, outputs):   # one run of Rocq: the types of the statements about the output, the opaque constants of all
    with tempfile.TemporaryDirectory() as work:
        query = pathlib.Path(work, 'Query.v')
        modules = sorted({name.split('.')[0] for name in names})
        query.write_text(''.join(f'From Idris Require {m}.\n' for m in modules) + ''.join(
            f'Goal True. idtac "=== {name}". exact I. Qed.\n' + (f'Check @{name}.\n' if name in outputs else '')
            + f'Goal True. idtac "--- {name}". exact I. Qed.\nPrint Opaque Dependencies {name}.\n' for name in names))
        run = subprocess.run(['rocq', 'compile', '-q', '-Q', str(build), 'Idris', str(query)],
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT, encoding='utf-8')
    if run.returncode:
        sys.exit(run.stdout[-4000:] + '\nThe questions about the statements were not compiled')
    found = {}
    for part in re.split(r'^=== ', run.stdout, flags=re.M)[1:]:
        name, rest = part.split('\n', 1)
        printed, constants = rest.split(f'--- {name}\n', 1)
        # A name is printed with its module, more of the path is cut off.
        used = re.findall(r"^(?:\w+\.)*([A-Z]\w*\.[\w']+)(?: :|\s*$)", constants, re.M)
        expect(used or 'Closed under the global context' in constants, f'{name}: no list of opaque constants')
        found[name] = printed, set(used)
    return found


def answers(names, outputs):   # the questions are independent, each process takes a share
    share = min(4, os.cpu_count() or 1)
    parts = [part for part in (names[i::share] for i in range(share)) if part]
    with concurrent.futures.ThreadPoolExecutor(share) as pool:
        return {name: answer for part in pool.map(ask, parts, [outputs] * len(parts)) for name, answer in part.items()}


def check_proofs(listed, table):
    own, outputs = listed['properties'] + listed['output'], set(listed['output'])
    watched = set(listed['accepted'] + own)
    answer = answers(own, outputs)
    same(answer, own, 'Answers of Rocq')
    # A goal of E0a matters only if a proof of E0b uses it.
    used = sorted(set().union(*(constants for _, constants in answer.values())) & watched - set(own))
    answer.update(answers(used, ()))
    for name in listed['output']:
        expect(re.search(r'\bGateB\.gate_b\b', answer[name][0]), f'The type of {name} does not speak of GateB.gate_b')
    print(f'Types that speak of GateB.gate_b: {len(outputs)}')

    short = {name: name.split('.')[1] for name in watched}
    expect(len(set(short.values())) == len(short), 'Two statements have the same short name')
    under = {name: (constants & watched) - {name} for name, (_, constants) in answer.items()}
    count = 0
    for region in ('properties', 'output'):
        place = column(table[region], 'Опирается на')
        for row in table[region][1:]:
            names = NAME.findall(row[1])
            nearest = {d for name in names for d in under[name] if not any(d in under[e] for e in under[name])}
            wanted = sorted(short[d] for d in nearest - set(names))
            count += len(names)
            expect(row[place] == '—' if not wanted else sorted(re.findall(r'`([^`]+)`', row[place])) == wanted,
                   f'Supports of {row[0]}: {row[place]}, found ' + (', '.join(f'`{d}`' for d in wanted) or '—'))
    print(f'Supports: {count} statements of E0b by the opaque constants of their proofs, {len(used)} goals of E0a among them')


began = time.monotonic()
audit_text = read(f'{EA}/reviews/w9/AUDIT.md')
created = check_stages(audit_text)
check_proofs(*check_names(audit_text, created))
if problems:
    print(*(f'FAIL  {problem}' for problem in problems), sep='\n')
    sys.exit(f'CUMULATIVE AUDIT FAIL: {len(problems)} differences')
print(f'CUMULATIVE AUDIT PASS in {time.monotonic() - began:.0f}s (names, stages and supports, not the meaning)')
