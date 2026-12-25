"""The mutants of the W9 task, each on a copy of its own, three at a time.

Usage: python3 -B -I run.py LIBRARY [NAME...]
LIBRARY is the build directory of ../reproduce.sh with every module compiled, NAME is a mutant as
status/Disowned or a group as status. A mutant is a file GROUP/NAME.v. Its first comment has a title and
the lines
  change MODULE          a module that is changed, then for each place in it
  - OLD                  the only occurrence of this text in the module, ⏎ ends a line of it
  + NEW                  what stands there instead
  target MODULE NAME     the statement whose proof has to reject the change
The rest refutes the changed formula on the case of the task. It may use three modules:
  Before                 the target module up to the target, compiled after the change
  Common                 GROUP/Common.v, the statements and the tactics of the group
  ExamplesB, ExamplesS8  the data of the cases, without the proofs (and the releases) of these files
Modules that do not depend on the change are links to the library. Checked for each mutant:
  1. every module between the change and the target compiles;
  2. NAME.v compiles, closed, and against the library itself fails inside the proof of refuted;
  3. the target module fails, and its first error is inside the proof of the target.
"""
import concurrent.futures as futures, os, pathlib, re, subprocess, sys, tempfile, threading, time

HERE = pathlib.Path(__file__).resolve().parent
LIBRARY = pathlib.Path(sys.argv[1]).resolve()
WORKERS = 3
PROJECT = [x[:-2] for x in (LIBRARY / "_CoqProject").read_text().split() if x.endswith(".v")]
DATA = ("ExamplesB", "ExamplesS8")
OWN = ("Before", "Common")


class Failed(Exception):
    pass


def check(ok, message):
    if not ok:
        raise Failed(message)


def requires(text):
    text = re.sub(r"\(\*.*?\*\)", " ", text, flags=re.S)
    found = []
    for names in re.findall(r"From Idris Require(?: Import| Export)?\s+([^.]*)\.", text):
        found += names.split()
    return found


def data_module(name):
    """The module of the examples without its proofs, so that it needs only the definitions."""
    text = (LIBRARY / f"{name}.v").read_text()
    text = re.sub(r"^Example .*?Qed\.\n", "", text, flags=re.S | re.M)
    if name == "ExamplesB":         # the mutants do not use the data of the releases
        text, found, _ = text.partition("(* ---------- Release:")
        check(found and text.count(" ViewSpecB\n  ReviewAlg GateB.") == 1, "ExamplesB has changed, see data_module")
        text = text.replace(" ViewSpecB\n  ReviewAlg GateB.", "\n  ReviewAlg.")
    if name == "ExamplesS8":        # it takes one definition from NonVacuityB
        source = (LIBRARY / "NonVacuityB.v").read_text()
        hash_ = re.findall(r"^Definition sum_hash .*?\.\n", source, flags=re.S | re.M)
        check(len(hash_) == 1 and text.count("\n  NonVacuityB.\nImport ListNotations.\n") == 1,
              "ExamplesS8 has changed, see data_module")
        text = text.replace("\n  NonVacuityB.\nImport ListNotations.\n",
                            ".\nImport ListNotations.\n" + hash_[0])
    return text


SOURCE = {m: data_module(m) if m in DATA else (LIBRARY / f"{m}.v").read_text() for m in PROJECT}
REQUIRES = {m: [r for r in requires(SOURCE[m]) if r in SOURCE] for m in PROJECT}


def closure(names):
    seen, todo = set(), list(names)
    while todo:
        m = todo.pop()
        if m not in seen:
            seen.add(m)
            todo += REQUIRES[m]
    return seen


def statement(module, name):
    """The lines of the statement, of `Proof` and of the end of the proof, from 1."""
    lines = SOURCE[module].split("\n")
    start = [i for i, x in enumerate(lines) if re.match(rf"(Lemma|Theorem|Corollary) {re.escape(name)}[ :]", x)]
    check(len(start) == 1, f"{module}.{name} is not found once")
    proof = next(i for i in range(start[0], len(lines)) if lines[i].startswith("Proof."))
    end = next(i for i in range(proof, len(lines)) if re.search(r"(^|\s)Qed\.$", lines[i]))
    return start[0] + 1, proof + 1, end + 1


def before(module, name):
    text = "\n".join(SOURCE[module].split("\n")[:statement(module, name)[0] - 1]) + "\n"
    opened = []
    for kind, section in re.findall(r"^(Section|End) (\w+)\.", text, flags=re.M):
        opened.append(section) if kind == "Section" else opened.pop()
    return text + "".join(f"End {s}.\n" for s in reversed(opened))


def compiled(folder, module):
    run = subprocess.run(["rocq", "compile", "-q", "-w", "-abstract-large-number", "-Q", ".", "Idris",
                          f"{module}.v"], cwd=folder, capture_output=True, text=True, timeout=90)
    return run.returncode == 0, run.stdout + run.stderr


def must(folder, module):
    ok, out = compiled(folder, module)
    check(ok, f"{module} does not compile\n{out[:1500]}")
    return out


def first_error(module, out):
    check("inconsistent assumptions" not in out, out[:800])
    line = None
    for x in out.split("\n"):
        at = re.match(r'File "\./([^"]+)\.v", line (\d+),', x)
        if at:
            line = (at.group(1), int(at.group(2)))
        if x.startswith("Error"):
            break
    check(line and line[0] == module, f"no place of the error in {module}\n{out[:800]}")
    return line[1]


class Mutant:
    def __init__(self, path):
        self.group, self.name = path.parent.name, path.stem
        self.id, self.text = f"{self.group}/{self.name}", path.read_text()
        head = re.match(r"\(\*(.*?)\*\)", self.text, flags=re.S).group(1).split("\n")
        self.title, self.changes = head[0].strip(), []
        for line in map(str.strip, head[1:]):
            word, _, rest = line.partition(" ")
            if word == "change":
                module = rest
            elif word == "-":
                self.changes.append([module, rest.replace("⏎", "\n"), None])
            elif word == "+":
                self.changes[-1][2] = rest.replace("⏎", "\n")
            elif word == "target":
                self.target = tuple(rest.split())
        common = path.parent / "Common.v"
        self.common = common.read_text() if "Common" in requires(self.text) else ""
        self.wanted = {r for r in requires(self.text) + requires(self.common) if r not in OWN}

    def enter(self, folder, changed):
        """Links to what the change leaves as it was, the sources of the rest in order."""
        folder.mkdir(parents=True)
        need = closure(self.wanted | {self.target[0]})
        new = []
        for m in PROJECT:
            if m in need and (m in changed or m in DATA or any(r in new for r in REQUIRES[m])):
                new.append(m)
        for m in PROJECT:
            if m not in new:
                os.symlink(LIBRARY / f"{m}.vo", folder / f"{m}.vo")
        for m in new:
            (folder / f"{m}.v").write_text(changed.get(m, SOURCE[m]))
        (folder / "Before.v").write_text(before(*self.target))
        for m in new:
            if m != self.target[0]:
                must(folder, m)
        must(folder, "Before")
        if self.common:
            (folder / "Common.v").write_text(self.common)
            must(folder, "Common")

    def control(self, work):
        """The refutation does not hold for the library. One folder serves a group and a target."""
        key = "-".join((self.group,) + self.target + (("Common",) if self.common else ()))
        with LOCK:
            lock = CONTROLS.setdefault(key, threading.Lock())
        folder = work / "control" / key
        with lock:
            if not folder.exists():
                self.enter(folder, {})
        (folder / f"{self.name}.v").write_text(self.text)
        ok, out = compiled(folder, self.name)
        check(not ok, f"{self.id}.v also compiles without the change")
        lines = self.text.split("\n")
        start = next(i for i, x in enumerate(lines, 1) if x.startswith("Theorem refuted"))
        check(first_error(self.name, out) > start, f"the control fails before refuted\n{out[:800]}")

    def run(self, work):
        began, folder = time.time(), work / self.group / self.name
        changed = {}
        for module, old, new in self.changes:
            source = changed.get(module, SOURCE[module])
            check(source.count(old) == 1, f"{source.count(old)} occurrences of {old}")
            changed[module] = source.replace(old, new)
        self.enter(folder, changed)
        (folder / f"{self.name}.v").write_text(self.text)
        out = must(folder, self.name)
        check(out.count("Closed under the global context") == 1, f"not closed\n{out[:800]}")
        self.control(work)
        module, name = self.target
        ok, out = compiled(folder, module)
        check(not ok, f"escaped: {module} compiles")
        line = first_error(module, out)
        _, proof, end = statement(module, name)
        check(proof <= line <= end, f"{module}.v:{line} is outside of the proof of {name}\n{out[:800]}")
        return f"{module}.{name} rejects it in line {line}, {time.time() - began:.0f}s"


LOCK, CONTROLS = threading.Lock(), {}


def main():
    every = [Mutant(p) for p in sorted(HERE.glob("*/*.v")) if p.stem != "Common"]
    names = sys.argv[2:]
    chosen = [m for m in every if not names or m.id in names or m.group in names]
    check(chosen and all(any(n in (m.id, m.group) for m in every) for n in names), "no such mutant")
    began, failed = time.time(), 0
    with tempfile.TemporaryDirectory() as work, futures.ThreadPoolExecutor(WORKERS) as pool:
        for m, job in [(m, pool.submit(m.run, pathlib.Path(work))) for m in chosen]:
            try:
                print(f"{m.id}: PASS. {m.title} {job.result()}", flush=True)
            except (Failed, subprocess.TimeoutExpired) as error:
                failed += 1
                print(f"{m.id}: FAIL. {m.title}\n{error}", flush=True)
    print(f"{len(chosen) - failed} of {len(chosen)} mutants rejected and refuted "
          f"in {time.time() - began:.0f}s")
    return 1 if failed else 0


sys.exit(main())
