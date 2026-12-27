#!/usr/bin/env python3
"""W9. The tables that TablesW9.v prints against those of research/evidence-agent/e0b-review/README.md.

    python3 -I tables.py README.md TablesW9.log

Every row of the six tables is compared by its number: the reports in force, the status at each tick, the
decision of gate_b with the reports in V and vu, the rows and the revisions that S8 accepts."""
import re
import sys

text, printed = (open(name, encoding='utf-8').read() for name in sys.argv[1:])
SIZES = {'Разбор случаев': 41, 'Статус по тактам': 20, 'Выпуск по тактам': 9, 'Свидетель NV_b': 8,
         'Приём строки': 31, 'Приём ревизии': 37}
NAMES = {'unavailable': 'review_unavailable', 'negative': 'review_negative',
         'unreviewed': 'Unreviewed', 'reviewed': 'Reviewed'}


def numbers(s):
    return sorted(map(int, re.findall(r'\d+', s)))


def table(title):   # the last cell of every numbered row
    part = text.split(f'\n## {title}\n', 1)[1].split('\n## ', 1)[0]
    cells = [[c.strip() for c in line.strip('| ').split('|')] for line in part.splitlines()]
    return {int(c[0]): c[-1] for c in cells if c[0].isdigit()}


def decisions(cell):   # «39 — Reviewed 2, 6 до 14; 40 — Unreviewed»
    found = []
    for part in cell.replace('`', '').split(';'):
        t, name, ids, end = re.fullmatch(r'\s*(\d+) — (\w+)((?: \d+,?)*)(?: до (\d+))?\s*', part).groups()
        found.append((int(t), name, numbers(ids), int(end or 0)))
    return found


def verdict(cell):
    return {'принята': True, 'отклонена': False}[cell]


def computed(answer, item, read):   # «[(1, …); (2, …)]», every row a list of items
    plain = re.sub(r'(?<!\\)\((?!\?)', '(?:', item)
    return {int(n): [read(*x) for x in re.findall(item, row)]
            for n, row in re.findall(rf'\((\d+),\[((?:{plain};?)+)\]\)', answer)}


def status(t, name, ids):
    return int(t), NAMES[name], numbers(ids), 0


def release(t, name, ids, end):
    return int(t), name, numbers(ids), int(end)


def admitted(answer):
    return {int(n): word == 'true' for n, word in re.findall(r'\((\d+),(true|false)\)', answer)}


answers = [re.sub(r'\s', '', a) for a in re.findall(r'^ += (.*?)^ +: ', printed, re.M | re.S)]
if len(answers) != len(SIZES) + 1:   # the bytes are the last answer
    sys.exit(f'{len(answers)} answers instead of {len(SIZES) + 1}')
TICK = r'\((\d+),([a-z]+)((?:\[[\d;]*\])?)\)'
RELEASE = r'\((\d+),\("(\w+)"%string,\(\[([\d;]*)\],(\d+)\)\)\)'
results = [
    {int(n): numbers(a + ' ' + b) for n, a, b in re.findall(r'\((\d+),\(\[([\d;]*)\],\[([\d;]*)\]\)\)', answers[0])},
    computed(answers[1], TICK, status), computed(answers[2], RELEASE, release),
    computed(answers[3], RELEASE, release), admitted(answers[4]), admitted(answers[5])]
readers = [numbers, decisions, decisions, decisions, verdict, verdict]
failed = False
for (title, size), read, got in zip(SIZES.items(), readers, results):
    wanted = {n: read(cell) for n, cell in table(title).items()}
    bad = [n for n in range(1, size + 1) if n not in got or got[n] != wanted.get(n)]
    failed |= bool(bad) or len(got) != size or len(wanted) != size
    print(f'{title}: {len(got)} computed, {len(wanted)} in the table, differ: {bad or "none"}')
sys.exit(failed)
