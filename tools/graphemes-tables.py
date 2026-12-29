#!/usr/bin/env python3
# SPDX-License-Identifier: MPL-2.0
"""Write crates/graphemes/src/tables.rs from the files in crates/graphemes/ucd.

Usage (from anywhere): python3 -I tools/graphemes-tables.py

Python stdlib only, no network. The class of a scalar joins three properties of the
Unicode Character Database: Grapheme_Cluster_Break, Indic_Conjunct_Break (InCB) and
Extended_Pictographic. A combination that is not in CLASSES stops the script: a new
version of Unicode may need a new class and a new look at the rules.

The table is checked by a test of the crate, which parses the same files itself; this
script checks neither its output nor the sums of the files.
"""
import sys
from pathlib import Path

CRATE = Path(__file__).resolve().parent.parent / "crates/graphemes"
SCALARS = 0x110000
BLOCK = 256

# (Grapheme_Cluster_Break, InCB, Extended_Pictographic): (the variant of Class, its name in the table).
CLASSES = {
    ("Other", "None", False): ("Other", "O"),
    ("CR", "None", False): ("Cr", "CR"),
    ("LF", "None", False): ("Lf", "LF"),
    ("Control", "None", False): ("Control", "CN"),
    ("Extend", "Extend", False): ("Extend", "E"),
    ("Extend", "Linker", False): ("ExtendLinker", "EL"),
    ("Extend", "None", False): ("Zwnj", "NJ"),
    ("ZWJ", "Extend", False): ("Zwj", "J"),
    ("SpacingMark", "None", False): ("SpacingMark", "S"),
    ("Prepend", "None", False): ("Prepend", "P"),
    ("Regional_Indicator", "None", False): ("RegionalIndicator", "RI"),
    ("L", "None", False): ("L", "L"),
    ("V", "None", False): ("V", "V"),
    ("T", "None", False): ("T", "T"),
    ("LV", "None", False): ("Lv", "LV"),
    ("LVT", "None", False): ("Lvt", "LT"),
    ("Other", "Consonant", False): ("Consonant", "C"),
    ("Other", "Linker", False): ("Linker", "K"),
    ("Other", "None", True): ("Pictographic", "X"),
}


def read(name: str, prop: str | None = None) -> dict[int, str]:
    """The last field of each line `range ; ... ; value`; with `prop`, only of the lines of
    that property. A code point given twice is an error."""
    values: dict[int, str] = {}
    for line in (CRATE / "ucd" / name).read_text(encoding="utf-8").splitlines():
        fields = [f.strip() for f in line.partition("#")[0].split(";")]
        if fields == [""] or prop not in (None, fields[1]):
            continue
        first, _, last = fields[0].partition("..")
        for c in range(int(first, 16), int(last or first, 16) + 1):
            if c in values:
                sys.exit(f"{name}: {c:04X} is given twice")
            values[c] = fields[-1]
    return values


def rows(cells: list[str], indent: str) -> str:
    """The cells, 32 to a line."""
    return "".join(f"{indent}{', '.join(cells[i:i + 32])},\n" for i in range(0, len(cells), 32))


def main() -> None:
    gcb = read("auxiliary/GraphemeBreakProperty.txt")
    incb = read("DerivedCoreProperties.txt", "InCB")
    pictographic = read("emoji/emoji-data.txt", "Extended_Pictographic")

    names = []
    for c in range(SCALARS):
        key = (gcb.get(c, "Other"), incb.get(c, "None"), c in pictographic)
        if key not in CLASSES:
            sys.exit(f"{c:04X}: no class for {key}")
        names.append(CLASSES[key][1])

    numbers: dict[tuple[str, ...], int] = {}
    index = [numbers.setdefault(tuple(names[i:i + BLOCK]), len(numbers))
             for i in range(0, SCALARS, BLOCK)]
    if len(numbers) > 256:
        sys.exit(f"{len(numbers)} blocks do not fit into u8")

    aliases = ", ".join(v if v == a else f"{v} as {a}" for v, a in CLASSES.values())
    out = f"""\
// SPDX-License-Identifier: MPL-2.0 AND Unicode-3.0
//! Written by tools/graphemes-tables.py from the files of Unicode 18.0.0 in ucd/,
//! whose licence is ucd/LICENSE. Not edited by hand.

use crate::class::Class::{{self, {aliases}}};

/// For the scalars from 256 * i to 256 * i + 255: the number of their block in BLOCKS.
pub(crate) static INDEX: [u8; {len(index)}] = [
{rows([str(n) for n in index], "    ")}];

/// The classes of 256 scalars in a row; equal blocks are kept once.
pub(crate) static BLOCKS: [[Class; {BLOCK}]; {len(numbers)}] = [
"""
    for block in numbers:
        out += f"    [\n{rows(list(block), '        ')}    ],\n"
    out += "];\n"
    (CRATE / "src/tables.rs").write_text(out, encoding="utf-8")
    print(f"{len(numbers)} blocks, {len(index) + len(numbers) * BLOCK} bytes")


if __name__ == "__main__":
    main()
