# verto - Copyright (C) 2026 Douglas Quigg (dstroy0) <dquigg123@gmail.com>
# SPDX-License-Identifier: AGPL-3.0-or-later OR LicenseRef-Commercial OR LicenseRef-Educational
"""harness.py lng: the target tables of src/lng, a language's symbols each with the transpiler word it bridges to.

    harness.py lng witness              every target table's probes run, each witness cell written
    harness.py lng witness c python     the tables of those targets alone

    harness.py lng translate FILE TARGET [--out PATH]  one source written in the language TARGET

    harness.py lng round FILE TARGET    a source taken to TARGET and back, and each program run

A target table is a file src/lng/<target>_lng.tsv with a `witness` column. Each row gives a symbol of the target's
language and the transpiler word it bridges to. The bridge word's ladder anchor, the `anchor` column of
src/lng/transpiler_lng.tsv, takes the symbol to gsm. The cases of that anchor in transpiler_ladder_calls.h are its gsm, as gsm_write
writes them: 1,1->2 for add.

A relation's probe is a template that sets `answer` from `left` and `right`. The command runs it on each case of the
anchor at the ladder's word of 32 bits. A case of one word gives `left`, and `right` is 0. A predicate answers the target's true or 0, and the target's true is what its
`==` answers for 1,1, as the ladder reads SAME. A type's probe prints its expected output.

Where every answer is the case's answer, the witness cell gets the tool and its version. Else the cell is empty. That
row is a hole, and no lift goes through it. lng_check (src/lng/lng_check.sh) reads the tables and reports each hole.

The command harness.py lng prove writes the cases of transpiler_ladder_calls.h into theory/lng/Lng/ladder_cases.lean. It writes the
rows of gnascor_asm_lng.tsv into theory/lng/Lng/matrix_rows.lean. The high order words go into
theory/lng/Lng/g_rows.lean. The anchors of the transpiler's words and the cases of each .gsm file go with them. The
proofs of .g in g_lng.lean read them. Then the command builds theory/lng with lake.

A dirty table, src/lng/<target>_dirty.tsv, gives each known defect of a language and the canonical symbol that it
stands for. Its `form` takes the place of the defect. The names `answer` and `left` in a defect stand for a variable,
and `right` stands for an expression. The text `text` stands for any text with no character of `refuses`.

The command harness.py lng translate runs lng_text, which theory/lng/LngText.lean holds. It takes each symbol of a
source to its canonical symbol and lifts it with the proved lift. It halts on a symbol of neither table, and names
its line.

The command harness.py lng round takes a source to TARGET and back. It runs the three programs, and their
outputs must be the same. The source that comes back is canonical. A second trip must then change nothing.

Each target has a Lean file, theory/lng/Lng/<target>_lng.lean. That file has a theorem for each witnessed relation,
with the name of its bridge word. lng_check reports each relation with none."""

import concurrent.futures
import ctypes
import glob
import os
import platform
import re
import subprocess
import sys

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))

from utils.tools import findroot  # noqa: E402

if os.name == "nt":
    # A probe of a step with no value stops on a trap. Windows shows a box for it, and holds the program until a person
    # closes the box. Each program that this one starts takes this mode from it, and then ends with no box. The bits are
    # SEM_FAILCRITICALERRORS, SEM_NOGPFAULTERRORBOX and SEM_NOOPENFILEERRORBOX
    ctypes.windll.kernel32.SetErrorMode(0x0001 | 0x0002 | 0x8000)

ROOT = findroot.root()
TABLES = os.path.join(ROOT, "src", "lng")
TRANSPILER = os.path.join(TABLES, "transpiler_lng.tsv")
COMPOUNDS = os.path.join(TABLES, "compound_lng.tsv")
LADDER = os.path.join(ROOT, "includes", "compute", "transpiler", "transpiler_ladder", "transpiler_ladder_calls.h")
OUT = os.path.join(ROOT, "build", "lng", "witness")

# the text a C probe goes into: the probe is the body of main
C_FRAME = "#include <stdint.h>\n#include <stdio.h>\n\nint main(void)\n{\n    %s\n    return 0;\n}\n"

# the text a relation's template goes into for one case, in C and in Python
C_CASE = 'uint32_t left = %su; uint32_t right = %su; uint32_t answer = 0u; %s printf("%%u", (unsigned)answer);'
PYTHON_CASE = "left = %s; right = %s; answer = 0; %s; print(int(answer))"

# the ladder anchors whose answer is a predicate, true or false
PREDICATES = {"same", "less", "at_max", "more", "at_least", "apart", "zero"}


def ladder():
    """Each ladder anchor's text and its cases, each case its words and its answer, read from transpiler_ladder_calls.h."""
    with open(LADDER, encoding="utf-8") as handle:
        text = handle.read()
    names = dict(re.findall(r'anchor_\((\w+), "(\w+)"', text))
    cases = {}
    for name, words, answer in re.findall(r"\{LADDER_(\w+), \{([^}]*)\}, \d+u, (0x[0-9a-fA-F]+|\d+)u", text):
        values = [int(word.strip().rstrip("u"), 0) for word in words.split(",") if word.strip()]
        cases.setdefault(names[name], []).append((values, int(answer, 0)))
    return cases


def anchors():
    """Each transpiler word with a ladder anchor, and its anchor's text."""
    with open(TRANSPILER, encoding="utf-8") as handle:
        lines = [line.split("\t") for line in handle.read().split("\n") if line != ""]
    head = lines[0]
    word, anchor, target = head.index("word"), head.index("anchor"), head.index("target")
    return {cells[word]: cells[anchor] for cells in lines[1:] if cells[anchor] != "" and cells[target] == ""}


def tables():
    """Each target table's name and path, in the order of the names."""
    found = []
    for path in sorted(glob.glob(os.path.join(TABLES, "*_lng.tsv"))):
        with open(path, encoding="utf-8") as handle:
            head = handle.readline().rstrip("\n").split("\t")
        if "witness" in head:
            found.append((os.path.basename(path)[: -len("_lng.tsv")], path))
    return found


def c_tool():
    """The C compiler's witness text, or None where cc does not run."""
    try:
        version = subprocess.run(["cc", "-dumpfullversion"], capture_output=True, text=True, check=True).stdout
    except (OSError, subprocess.CalledProcessError):
        return None
    return "cc %s -std=c11 -O0" % version.strip()


def c_output(probe, folder, name):
    """What the C probe prints, or None where it does not compile or does not exit 0."""
    source = os.path.join(folder, name + ".c")
    binary = os.path.join(folder, name + ".exe")
    with open(source, "w", encoding="utf-8", newline="\n") as handle:
        # a probe with a main of its own is a whole program
        handle.write(C_FRAME.split("int main")[0] + probe + "\n" if "int main(" in probe else C_FRAME % probe)
    built = subprocess.run(["cc", "-std=c11", "-O0", "-o", binary, source], capture_output=True, text=True)
    if built.returncode != 0:
        print("  %s: %s" % (name, built.stderr.strip().splitlines()[0] if built.stderr.strip() else "no build"))
        return None
    ran = subprocess.run([binary], capture_output=True, text=True)
    return ran.stdout.strip() if ran.returncode == 0 else None


def python_tool():
    """The Python witness text."""
    return "python %s" % platform.python_version()


def python_output(probe, folder, name):
    """What the Python probe prints, or None where it does not exit 0."""
    source = os.path.join(folder, name + ".py")
    with open(source, "w", encoding="utf-8", newline="\n") as handle:
        handle.write(probe + "\n")
    ran = subprocess.run([sys.executable, "-I", source], capture_output=True, text=True)
    return ran.stdout.strip() if ran.returncode == 0 else None


# each target's tool: the witness text, and the run of one probe
RUNNERS = {"c": (c_tool, c_output), "python": (python_tool, python_output)}


def case_body(name, template, cases):
    """The probe body that runs `template` on each of `cases`, one answer a line. A case of one word puts 0 in
    `right`."""
    pairs = [(words[0], words[1] if len(words) > 1 else 0) for words, _ in cases]
    if name == "c":
        return " ".join("{ " + C_CASE % (left, right, template) + ' printf("\\n"); }' for left, right in pairs)
    return "\n".join(PYTHON_CASE % (left, right, template) for left, right in pairs)


def relation_answers(name, output, folder, number, template, cases):
    """What the template answers on each case, or None where the probe does not run."""
    got = output(case_body(name, template, cases), folder, "row_%d" % number)
    return None if got is None else got.split()


def witness(name, path):
    """The probes of one table run, its witness cells written. 0 where the command writes the table, and 2 where the
    host has no tool for it."""
    tool, output = RUNNERS[name]
    text = tool()
    if text is None:
        print("lng witness: %s has no tool on this host, and its witnesses stay as written" % name)
        return 2
    cases = ladder()
    anchor_of = anchors()
    with open(path, encoding="utf-8", newline="") as handle:
        lines = handle.read().split("\n")
    head = lines[0].split("\t")
    at = {column: place for place, column in enumerate(head)}
    folder = os.path.join(OUT, name)
    os.makedirs(folder, exist_ok=True)
    rows = [(number, line.split("\t")) for number, line in enumerate(lines[1:], start=1) if line != ""]
    # the target's true: what its symbol for eq answers on the first case of same, 1,1
    truth = None
    for number, cells in rows:
        if (cells[at["transpiler"]] == "eq") and (cells[at["probe"]] != ""):
            got = relation_answers(name, output, folder, number, cells[at["probe"]], cases["same"][:1])
            truth = got[0] if got else None
    witnessed = 0
    for number, cells in rows:
        probe = cells[at["probe"]]
        anchor = anchor_of.get(cells[at["transpiler"]], "")
        passed = False
        if cells[at["type"]] == "type":
            got = output(probe, folder, "row_%d" % number) if probe != "" else None
            passed = (got is not None) and (got == cells[at["expected"]])
        elif (anchor != "") and (probe != ""):
            want = [str(answer) for _, answer in cases[anchor]]
            if anchor in PREDICATES:
                want = [(truth if answer != 0 else "0") for _, answer in cases[anchor]]
            got = relation_answers(name, output, folder, number, probe, cases[anchor])
            passed = (got is not None) and (truth is not None or anchor not in PREDICATES) and (got == want)
            if (got is not None) and not passed:
                wrong = [(case, given) for case, given, wanted in zip(cases[anchor], got, want) if given != wanted]
                if wrong:
                    (words, answer), given = wrong[0]
                    print("  %s: %s answers %s for %s, and gsm's %s answers %s" % (
                        name, cells[at["word"]], given, ",".join(str(word) for word in words), anchor,
                        want[cases[anchor].index((words, answer))]))
        cells[at["witness"]] = text if passed else ""
        witnessed += 1 if passed else 0
        lines[number] = "\t".join(cells)
    with open(path, "w", encoding="utf-8", newline="") as handle:
        handle.write("\n".join(lines))
    print("lng witness: %s, %d rows, %d witnessed by %s" % (name, len(rows), witnessed, text))
    return 0


# The tables of the operators apart from <name>_lng.tsv: the places of a word there, and whether its high place is a sign
KINDS = {"signed": (32, True), "wide": (64, False), "signed_wide": (64, True)}
# The words that break an operator, past the cases of the ladder. A float holds each whole number up to 2**53 alone, and a
# form that goes through one breaks after that
EDGES = {32: (0, 1, 2, 7, 31, 0x7fffffff, 0x80000000, 0x80000001, 0xfffffff9, 0xfffffffe, 0xffffffff),
         64: (0, 1, 2, 7, 31, 63, 0x80000000, 0xffffffff, 0x100000000, (1 << 53) + 1, (1 << 62) + 1, (1 << 63) - 1, 1 << 63,
              (1 << 63) + 1, (1 << 64) - (1 << 53) - 1, (1 << 64) - 7, (1 << 64) - 2, (1 << 64) - 1)}
KIND_CASE = {
    "c": '{ %(type)s left = (%(type)s)%(a)dull; %(type)s right = (%(type)s)%(b)dull; %(type)s answer = 0; %(probe)s printf("%%llu\\n", (unsigned long long)(%(word)s)answer); }',
    "python": "left = %(x)d; right = %(y)d; %(probe)s; print(int(answer) & %(mask)d)"}
# the same probe where C gives no value: the C program stops on a trap of gcc, and the line of Python on an error
KIND_STOP = {
    "c": "case %(at)d: { %(type)s left = (%(type)s)%(a)dull; %(type)s right = (%(type)s)%(b)dull; %(type)s answer = 0; %(probe)s return (%(word)s)answer == 77u; }",
    "python": "try:\n    left = %(x)d; right = %(y)d; %(probe)s\n    print('value')\nexcept (ArithmeticError, ValueError, struct.error):\n    print('stop')"}
PYTHON_MODULES = "import ctypes, fractions, math, struct\n"


def read_as(word, kind):
    """The int of a word, as its kind reads it."""
    places, sign = KINDS[kind]
    return word - (1 << places) if sign and word >> (places - 1) else word


def case_of(kind, probe, a, b, at_=0):
    """What a template of KIND_CASE or KIND_STOP takes for one case."""
    places, sign = KINDS[kind]
    return {"type": "%sint%d_t" % ("" if sign else "u", places), "word": "uint%d_t" % places, "a": a, "b": b, "x": read_as(a, kind),
            "y": read_as(b, kind), "probe": probe, "mask": (1 << places) - 1, "at": at_}


def kind_answer(anchor, a, b, kind):
    """The answer of the anchor on two words, or None where C gives it no value. A predicate gives 1 or 0."""
    places, sign = KINDS[kind]
    x, y, count, mask = read_as(a, kind), read_as(b, kind), b % places, (1 << places) - 1
    most = mask >> 1 if sign else mask
    if anchor in ("quotient", "remainder"):
        if y == 0:
            return None
        cut = abs(x) // abs(y) * (-1 if (x < 0) != (y < 0) else 1)
        # C11 6.5.5 paragraph 6: the remainder has a value only where the quotient has one
        return None if cut > most else (cut if anchor == "quotient" else x - cut * y) & mask
    if anchor == "up" and x < 0:
        return None
    answer = {"add": x + y, "take": x - y, "product": x * y, "both": x & y, "either": x | y, "differ": x ^ y, "up": x << count,
              "down": x >> count, "negate": -x, "invert": ~x, "less": x < y, "at_max": x <= y, "more": x > y,
              "at_least": x >= y, "same": x == y, "apart": x != y, "zero": x == 0}[anchor]
    # a word with no sign wraps, and each of its answers has a value
    return answer & mask if not sign or -most - 1 <= answer <= most else None


def kind_given(name, probe, pairs, folder, stem, kind):
    """The pairs with no value on which the probe gives one."""
    if not pairs:
        return []
    if name != "c":
        body = PYTHON_MODULES + "\n".join(KIND_STOP[name] % case_of(kind, probe, a, b) for a, b in pairs)
        said = (RUNNERS[name][1](body, folder, stem) or "").split()
        return [pair for pair, word in zip(pairs, said + ["value"] * len(pairs)) if word != "stop"]
    source, program = os.path.join(folder, stem + ".c"), os.path.join(folder, stem + (".exe" if os.name == "nt" else ""))
    cases = "\n".join(KIND_STOP["c"] % case_of(kind, probe, a, b, at_) for at_, (a, b) in enumerate(pairs))
    with open(source, "w", encoding="utf-8", newline="\n") as handle:
        handle.write("#include <stdint.h>\n#include <stdlib.h>\nint main(int count, char **words)\n{\nswitch (atoi(words[count - 1])) {\n%s\n}\nreturn 0;\n}\n" % cases)
    built = subprocess.run(["gcc", "-std=c11", "-w", "-O0", "-fsanitize=undefined", "-fsanitize-trap=all", "-o", program, source], capture_output=True, text=True)
    if built.returncode != 0:
        return pairs
    with concurrent.futures.ThreadPoolExecutor(8) as pool:
        ends = list(pool.map(lambda at_: subprocess.run([program, str(at_)], capture_output=True).returncode, range(len(pairs))))
    return [pair for pair, end in zip(pairs, ends) if end in (0, 1)]


def witness_row(name, kind, cells, at, number, folder):
    """1 where the probe of one row gives the answer of its anchor on each case, and stops on each case with no value. The
    count of the cases with no value goes with it."""
    places = KINDS[kind][0]
    anchor, probe = anchors()[cells[at["transpiler"]]], cells[at["probe"]]
    # a case of the ladder is on 32 places, and its words are words of 64 places too
    pairs = [(words[0], words[1] if len(words) > 1 else 0) for words, _ in ladder().get(anchor, [])]
    pairs = list(dict.fromkeys([(a, b) for a in EDGES[places] for b in EDGES[places]] + pairs))
    # a shift takes a count below the places of its word
    pairs = [(a, b) for a, b in pairs if anchor not in ("up", "down") or b < places]
    valued = [(a, b) for a, b in pairs if kind_answer(anchor, a, b, kind) is not None]
    gone = [(a, b) for a, b in pairs if kind_answer(anchor, a, b, kind) is None]
    body = ("" if name == "c" else PYTHON_MODULES) + "\n".join(KIND_CASE[name] % case_of(kind, probe, a, b) for a, b in valued)
    got = RUNNERS[name][1](body, folder, "%s_%d" % (kind, number))
    want = [str(kind_answer(anchor, a, b, kind)) for a, b in valued]
    passed = got is not None and got.split() == want
    if got is not None and not passed:
        wrong = next((pair, g, w) for pair, g, w in zip(valued, got.split(), want) if g != w)
        print("  %s %s %s: %s answers %s, and the relation answers %s" % (name, kind, cells[0], wrong[0], wrong[1], wrong[2]))
    given = kind_given(name, probe, gone, folder, "%s_stop_%d" % (kind, number), kind)
    for a, b in given:
        print("  %s %s %s: %d and %d have no value, and the probe gives one" % (name, kind, cells[0], read_as(a, kind), read_as(b, kind)))
    return passed and not given, len(gone)


def witness_kind(name, kind):
    """The probes of src/lng/<name>_<kind>.tsv run, and its witness cells written. Each probe must give the answer of its
    anchor. It runs on the cases of the ladder and on EDGES."""
    text = RUNNERS[name][0]()
    path = os.path.join(TABLES, "%s_%s.tsv" % (name, kind))
    if text is None or not os.path.isfile(path):
        return 2
    with open(path, encoding="utf-8", newline="") as handle:
        lines = handle.read().split("\n")
    at = {column: place for place, column in enumerate(lines[0].split("\t"))}
    folder = os.path.join(OUT, name)
    os.makedirs(folder, exist_ok=True)
    rows = [(number, line.split("\t")) for number, line in enumerate(lines[1:], start=1) if line != ""]
    with concurrent.futures.ThreadPoolExecutor(4) as pool:
        ends = list(pool.map(lambda row: witness_row(name, kind, row[1], at, row[0], folder), rows))
    for (number, cells), (passed, _) in zip(rows, ends):
        cells[at["witness"]] = text if passed else ""
        lines[number] = "\t".join(cells)
    with open(path, "w", encoding="utf-8", newline="") as handle:
        handle.write("\n".join(lines))
    print("lng witness: %s %s, %d rows, %d witnessed by %s, and %d steps with no value stop"
          % (name, kind, len(rows), sum(passed for passed, _ in ends), text, sum(stops for _, stops in ends)))
    return 0


def cmd_witness(a):
    """The probes of each table the command names run, or of every table where it names none."""
    known = tables()
    chosen = [(name, path) for name, path in known if (not a.targets) or (name in a.targets)]
    for name in a.targets:
        if name not in {table for table, _ in known}:
            print("lng witness: no target table is named %s" % name)
            return 2
    code = 0
    for name, path in chosen:
        if name not in RUNNERS:
            print("lng witness: %s has no runner, and its witnesses stay as written" % name)
            code = 2
            continue
        code = max(code, witness(name, path), *(witness_kind(name, kind) for kind in KINDS))
    return code


THEORY = os.path.join(ROOT, "theory", "lng")
ASM = os.path.join(TABLES, "gnascor_asm_lng.tsv")


def lean_text(text):
    """`text` as a Lean string literal."""
    return '"' + text.replace("\\", "\\\\").replace('"', '\\"') + '"'


def write_ladder_cases():
    """Lng/ladder_cases.lean: every case of transpiler_ladder_calls.h as Lean data, its anchor's text, its words and its answer."""
    lines = ["/-! The cases of transpiler_ladder_calls.h, written by harness.py lng prove. Each is an anchor, its words and its answer. -/",
             "", "namespace Lng.LadderCases", "", "def cases : List (String × List Nat × Nat) := ["]
    entries = []
    for anchor, cases in ladder().items():
        for words, answer in cases:
            entries.append("  (%s, [%s], %d)" % (lean_text(anchor), ", ".join(str(word) for word in words), answer))
    lines.append(",\n".join(entries))
    lines += ["]", "", "end Lng.LadderCases", ""]
    with open(os.path.join(THEORY, "Lng", "ladder_cases.lean"), "w", encoding="utf-8", newline="\n") as handle:
        handle.write("\n".join(lines))
    return len(entries)


def write_matrix_rows():
    """Lng/matrix_rows.lean: every row of gnascor_asm_lng.tsv as Lean data, each cell a string."""
    with open(ASM, encoding="utf-8") as handle:
        rows = [line.split("\t") for line in handle.read().split("\n") if line != ""]
    head = rows[0]
    fields = ["mnemonic", "table", "past", "present", "past left", "past right", "present left", "present right",
              "left", "right", "arrow"]
    at = [head.index(field) if field in head else None for field in fields]
    lines = ["/-! The rows of gnascor_asm_lng.tsv, written by harness.py lng prove. Each cell is a string. -/", "",
             "namespace Lng.MatrixRows", "",
             "structure Row where",
             "  mnemonic : String", "  table : String", "  past : String", "  present : String",
             "  pastLeft : String", "  pastRight : String", "  presentLeft : String", "  presentRight : String",
             "  left : String", "  right : String", "  arrow : String", "",
             "def rows : List Row := ["]
    entries = []
    for cells in rows[1:]:
        values = [cells[place] if (place is not None and place < len(cells)) else "" for place in at]
        entries.append("  ⟨" + ", ".join(lean_text(value) for value in values) + "⟩")
    lines.append(",\n".join(entries))
    lines += ["]", "", "end Lng.MatrixRows", ""]
    with open(os.path.join(THEORY, "Lng", "matrix_rows.lean"), "w", encoding="utf-8", newline="\n") as handle:
        handle.write("\n".join(lines))
    return len(entries)


HOL = os.path.join(TABLES, "gnascor_hol_lng.tsv")
GSM_FILES = os.path.join(ROOT, "deps", "base", "includes", "file_defs", "table")


def tsv_rows(path):
    """The head and the rows of the tsv at `path`, each row a dict from the head's cells to its cells."""
    with open(path, encoding="utf-8") as handle:
        lines = [line.split("\t") for line in handle.read().split("\n") if line != ""]
    head = lines[0]
    return head, [dict(zip(head, cells + [""] * (len(head) - len(cells)))) for cells in lines[1:]]


def write_g_rows():
    """Lng/g_rows.lean: the rows of gnascor_hol_lng.tsv, each with the operators it marks. With them go the
    transpiler's own words that have an anchor, and the compounds with their parts. The cases of each .gsm file of the
    protocol's tables go last."""
    head, hol = tsv_rows(HOL)
    operators = head[head.index("transpiler") + 1:]
    lines = ["/-! The high order words, the anchors of the transpiler's words and the .gsm files, written by harness.py",
             "lng prove. -/", "", "namespace Lng.GRows", "",
             "structure HolRow where", "  word : String", "  type : String", "  bits : String", "  signed : String",
             "  transpiler : String", "  symbols : List String", "", "def holRows : List HolRow := ["]
    entries = []
    for row in hol:
        marked = [operator for operator in operators if row[operator] == "1"]
        entries.append("  ⟨%s, %s, %s, %s, %s, [%s]⟩" % (lean_text(row["word"]), lean_text(row["type"]),
                                                        lean_text(row["bits"]), lean_text(row["signed"]),
                                                        lean_text(row["transpiler"]),
                                                        ", ".join(lean_text(operator) for operator in marked)))
    lines += [",\n".join(entries), "]", "", "def anchors : List (String × String) := ["]
    _, transpiler = tsv_rows(TRANSPILER)
    pairs = ["  (%s, %s)" % (lean_text(row["word"]), lean_text(row["anchor"])) for row in transpiler
             if row["target"] == "" and row["anchor"] != ""]
    _, compounds = tsv_rows(COMPOUNDS)
    parted = ["  (%s, [%s])" % (lean_text(row["word"]), ", ".join(lean_text(part) for part in row["word"].split("_"))) for row in compounds]
    lines += [",\n".join(pairs), "]", "", "def compounds : List (String × List String) := [", ",\n".join(parted), "]", "",
              "def gsmFiles : List (String × List (List Nat × Nat)) := ["]
    files = []
    for path in sorted(glob.glob(os.path.join(GSM_FILES, "*.gsm"))):
        cases = []
        with open(path, encoding="utf-8") as handle:
            for line in handle.read().split("\n"):
                if "->" in line:
                    words, answer = line.split("->")
                    cases.append("([%s], %s)" % (words.replace(",", ", "), answer.strip()))
        files.append("  (%s, [%s])" % (lean_text(os.path.basename(path)), ", ".join(cases)))
    lines += [",\n".join(files), "]", "", "end Lng.GRows", ""]
    with open(os.path.join(THEORY, "Lng", "g_rows.lean"), "w", encoding="utf-8", newline="\n") as handle:
        handle.write("\n".join(lines))
    return len(entries), len(files)


def write_charts():
    """Lng/charts.lean: each row of each target table, its target, its symbol, its type, its bridge word and its
    witness."""
    lines = ["import LngLift", "",
             "/-! The rows of each target table and of the transpiler table, written by harness.py lng prove. -/", "",
             "namespace Lng.Charts", "",
             "structure ChartRow where", "  target : String", "  symbol : String", "  type : String",
             "  bridge : String", "  witness : String", "", "def charts : List ChartRow := ["]
    entries = []
    for name, path in tables():
        _, rows = tsv_rows(path)
        for row in rows:
            entries.append("  ⟨%s, %s, %s, %s, %s⟩" % (lean_text(name), lean_text(row["word"]), lean_text(row["type"]),
                                                    lean_text(row["transpiler"]), lean_text(row["witness"])))
    lines += [",\n".join(entries), "]", "", "def crossings : List LngLift.Crossing := ["]
    _, transpiler = tsv_rows(TRANSPILER)
    crossed = ["  ⟨%s, %s, %s, %s⟩" % (lean_text(row["word"]), lean_text(row["type"]), lean_text(row["anchor"]),
                                      lean_text(row["target"])) for row in transpiler]
    lines += [",\n".join(crossed), "]", "", "end Lng.Charts", ""]
    with open(os.path.join(THEORY, "Lng", "charts.lean"), "w", encoding="utf-8", newline="\n") as handle:
        handle.write("\n".join(lines))
    return len(entries)


def write_words():
    """LngWords.lean: the names, the marks and the texts of the languages, which the Lean code of the transpiler reads."""
    lines = ["/-! The names, the marks and the texts of the languages, written by harness.py lng prove from name.tsv, mark.tsv,",
             "<language>_text.tsv and python_chain.tsv of src/lng. -/", "", "namespace LngText", ""]
    _, names = tsv_rows(os.path.join(TABLES, "name.tsv"))
    for word, kind, said in (("reserved", "reserved", "The words that no variable has, since one of the languages uses each of them."),
                             ("given_", "given", "The names that Python gives a value before a program starts."),
                             ("library", "library", "The functions of the library of C (7.1.3), and those that gcc knows with no header."),
                             ("mathematics", "mathematics", "The functions of its mathematics, which have two more forms each."),
                             ("headed", "start", "The starts of the names that the headers of C define.")):
        held = [lean_text(row["name"]) for row in names if row["kind"] == kind]
        lines += ["/-- %s -/" % said, "def %s : List String := [" % word]
        lines += ["  " + ", ".join(held[at:at + 8]) + ("," if at + 8 < len(held) else "]") for at in range(0, len(held), 8)] + [""]
    _, marks = tsv_rows(os.path.join(TABLES, "mark.tsv"))
    lines += ["/-- The marks of more than one character, the longest first. -/", "def marks : List (List Char) :=",
              "  [%s].map String.toList" % ", ".join(lean_text(row["mark"]) for row in marks if len(row["mark"]) > 1 and not row["mark"].isalpha()), "",
              "/-- How tight each mark holds its two sides in each language, the tightest highest. -/", "def levels : List (String × List (String × Nat)) := ["]
    lines += ["  (%s, [%s])%s" % (lean_text(name), ", ".join("(%s, %s)" % (lean_text(row["mark"]), row[name]) for row in marks if row[name] != ""), end)
              for name, end in (("c", ","), ("python", "]"))] + [""]
    lines += ["/-- The texts of each language, by their parts. -/", "def texts : List (String × List (String × String)) := ["]
    for name, end in (("c", ","), ("python", "]")):
        _, parts = tsv_rows(os.path.join(TABLES, name + "_text.tsv"))
        lines += ["  (%s, [" % lean_text(name), ",\n".join("    (%s, %s)" % (lean_text(row["part"]), lean_text(row["text"])) for row in parts), "  ])" + end]
    _, chain = tsv_rows(os.path.join(TABLES, "python_chain.tsv"))
    lines += ["", "/-- The loop that runs a chain of calls. -/", "def chainText : String := String.join [",
              ",\n".join("  %s ++ \"\\n\"" % lean_text(row["line"]) for row in chain) + "]", "", "end LngText", ""]
    with open(os.path.join(THEORY, "LngWords.lean"), "w", encoding="utf-8", newline="\n") as handle:
        handle.write("\n".join(lines))
    return len(names) + len(marks)


def write_dirty_rows():
    """Lng/dirty_rows.lean: each row of each dirty table, the probe of each row of each target table, and each key of
    each flavor."""
    lines = ["/-! The rows of each dirty table and the probes of each target table, written by harness.py lng prove. -/", "",
             "namespace Lng.DirtyRows", "", "structure DirtyRow where", "  target : String", "  defect : String",
             "  symbol : String", "", "def rows : List DirtyRow := ["]
    entries = []
    probes = []
    keys = []
    for name, path in tables():
        _, dirty = tsv_rows(path.replace("_lng.tsv", "_dirty.tsv"))
        # the rows of each flavor obey the same laws as those of its language
        for flavor in sorted(glob.glob(os.path.join(TABLES, "flavors", name + "_*_dirty.tsv"))):
            flavored = tsv_rows(flavor)[1]
            dirty = dirty + flavored
            keys += ["  " + lean_text(row["key"]) for row in flavored if row.get("key", "") != ""]
        entries += ["  ⟨%s, %s, %s⟩" % (lean_text(name), lean_text(row["defect"]), lean_text(row["symbol"])) for row in dirty]
        _, canonical = tsv_rows(path)
        probes += ["  (%s, %s)" % (lean_text(name), lean_text(row["probe"])) for row in canonical]
    lines += [",\n".join(entries), "]", "", "def probes : List (String × String) := [", ",\n".join(probes), "]", "",
              "def keys : List String := [", ",\n".join(keys), "]", "",
              "end Lng.DirtyRows", ""]
    with open(os.path.join(THEORY, "Lng", "dirty_rows.lean"), "w", encoding="utf-8", newline="\n") as handle:
        handle.write("\n".join(lines))
    return len(entries)


def cmd_prove(a):
    """The ladder's cases, the matrix rows and the .g rows written as Lean data, the proofs built, and no proof left
    open."""
    cases = write_ladder_cases()
    rows = write_matrix_rows()
    words, files = write_g_rows()
    charted = write_charts()
    dirty = write_dirty_rows()
    write_words()
    print("lng prove: %d ladder cases, %d matrix rows, %d high order words, %d .gsm files, %d chart rows and %d dirty rows written"
          % (cases, rows, words, files, charted, dirty))
    built = subprocess.run(["lake", "build"], cwd=THEORY)
    if built.returncode != 0:
        print("lng prove: lake build failed")
        return 1
    # lake build passes a theorem that sorry closes, and only shows a warning; this fails on it
    open_proofs = []
    for path in glob.glob(os.path.join(THEORY, "Lng", "*.lean")) + glob.glob(os.path.join(THEORY, "*.lean")):
        with open(path, encoding="utf-8") as handle:
            for number, line in enumerate(handle, start=1):
                if re.search(r"\bsorry\b", line):
                    open_proofs.append("%s:%d" % (os.path.relpath(path, ROOT).replace("\\", "/"), number))
    for place in open_proofs:
        print("lng prove: a proof is open at %s" % place)
    if open_proofs:
        return 1
    print("lng prove: every proof is closed")
    return 0


# the suffix of a source of each language
SUFFIXES = {".c": "c", ".py": "python"}
ROUND = os.path.join(ROOT, "build", "lng", "round")


def text_program():
    """The path of lng_text, which lake builds, or None where the build fails."""
    if subprocess.run(["lake", "build", "lng_text"], cwd=THEORY, stdout=subprocess.DEVNULL).returncode != 0:
        print("lng: lake did not build lng_text")
        return None
    return os.path.join(THEORY, ".lake", "build", "bin", "lng_text" + (".exe" if os.name == "nt" else ""))


def language_of(path):
    """The language of a source by its suffix, or None."""
    name = SUFFIXES.get(os.path.splitext(path)[1])
    if name is None:
        print("lng: no language has the suffix of %s" % path)
    return name


def translated(program, source, origin, target, out, flavor=None):
    """The source of the language `origin` written to `out` in the language `target`: 1 where lng_text gives it. `flavor` names
    the dirty table of the author of the source."""
    os.makedirs(os.path.dirname(os.path.abspath(out)), exist_ok=True)
    return subprocess.run([program, TABLES, origin, target, source, out] + ([flavor] if flavor else [])).returncode == 0


def cmd_translate(a):
    """One source written in the language of a.target."""
    origin = language_of(a.file)
    program = text_program() if origin else None
    if program is None:
        return 2
    suffix = next(one for one, name in SUFFIXES.items() if name == a.target)
    out = a.out or os.path.join(ROOT, "build", "lng", "translate", os.path.splitext(os.path.basename(a.file))[0] + suffix)
    if not translated(program, a.file, origin, a.target, out, a.flavor):
        return 1
    print("lng translate: %s" % os.path.relpath(out, ROOT).replace("\\", "/"))
    return 0


def program_output(path, folder, strict):
    """What the program of the source at `path` writes, or None where it does not build or does not exit 0. A warning
    fails a source that lng_text wrote, which is `strict`."""
    command = [sys.executable, "-I", path]
    if language_of(path) == "c":
        command = [os.path.join(folder, os.path.basename(path) + ".exe")]
        built = subprocess.run(["cc", "-std=c11", *(["-Wall", "-Wextra", "-Werror"] if strict else []), "-o", command[0], path])
        if built.returncode != 0:
            return None
    ran = subprocess.run(command, capture_output=True, text=True)
    return ran.stdout if ran.returncode == 0 else None


def cmd_round(a):
    """The source taken to a.target and back twice, each program run, and each file beside the source compared."""
    origin = language_of(a.file)
    program = text_program() if origin else None
    if program is None:
        return 2
    there = next(one for one, name in SUFFIXES.items() if name == a.target)
    here = os.path.splitext(a.file)[1]
    stem = os.path.splitext(os.path.basename(a.file))[0]
    folder = os.path.join(ROUND, stem)
    first, back = os.path.join(folder, stem + there), os.path.join(folder, stem + "_back" + here)
    second, again = os.path.join(folder, stem + "_second" + there), os.path.join(folder, stem + "_again" + here)
    trips = ((a.file, origin, a.target, first), (first, a.target, origin, back), (back, origin, a.target, second),
             (second, a.target, origin, again))
    # the flavor of the author goes with the program on each trip
    if not all(translated(program, *trip, a.flavor) for trip in trips):
        return 1
    failed = 0

    def check(passed, what):
        nonlocal failed
        failed += 0 if passed else 1
        print("  %s %s" % ("ok  " if passed else "FAIL", what))

    def same(left, right):
        with open(left, "rb") as one, open(right, "rb") as other:
            return one.read() == other.read()

    outputs = [program_output(path, folder, path != a.file) for path in (a.file, first, back)]
    check(outputs[0] is not None and outputs.count(outputs[0]) == 3, "the three programs write the same: %r" % outputs[0])
    check(same(first, second) and same(back, again), "a second trip changes nothing")
    checks = 2
    # the example holds the two files that the trip writes
    for made in (first, back):
        kept = os.path.join(os.path.dirname(os.path.abspath(a.file)), os.path.basename(made))
        if os.path.isfile(kept):
            checks += 1
            check(same(made, kept), "%s is the file of the tree" % os.path.basename(made))
    print("lng round: %d checks, %d failed, %s" % (checks, failed, os.path.relpath(folder, ROOT).replace("\\", "/")))
    return 1 if failed else 0


def register(sub):
    """The lng group's commands added to harness.py's subparsers."""
    group = sub.add_parser("lng", help="the target tables of src/lng, each symbol bridged to a transpiler word")
    lng = group.add_subparsers(dest="command", required=True)
    p = lng.add_parser("witness", help="every target table's probes run, each witness cell written")
    p.add_argument("targets", nargs="*", help="the targets whose tables run, every table where none is named")
    p.set_defaults(fn=cmd_witness)
    p = lng.add_parser("prove", help="the ladder's cases and the matrix rows written as Lean data, and the proofs of "
                       "theory/lng built with no proof open")
    p.set_defaults(fn=cmd_prove)
    p = lng.add_parser("translate", help="one source written in another language")
    p.add_argument("file", help="the source, whose suffix gives its language")
    p.add_argument("target", choices=sorted(SUFFIXES.values()), help="the language to write")
    p.add_argument("--out", default="", help="the file written, under build/lng/translate where none is named")
    p.add_argument("--flavor", default="", help="the dirty table of the author of the source, src/lng/flavors/<language>_<flavor>_dirty.tsv")
    p.set_defaults(fn=cmd_translate)
    p = lng.add_parser("round", help="a source taken to another language and back, and each program run")
    p.add_argument("file", help="the source, whose suffix gives its language")
    p.add_argument("target", choices=sorted(SUFFIXES.values()), help="the language in the middle")
    p.add_argument("--flavor", default="", help="the dirty table of the author of the source, src/lng/flavors/<language>_<flavor>_dirty.tsv")
    p.set_defaults(fn=cmd_round)
