# verto - Copyright (C) 2026 Douglas Quigg (dstroy0) <dquigg123@gmail.com>
# SPDX-License-Identifier: AGPL-3.0-or-later OR LicenseRef-Commercial OR LicenseRef-Educational
"""harness.py moves: adversarial programs taken from one language to the other and back, and each one run.

    harness.py moves fuzz [--count N] [--seed S]      random programs of C

    harness.py moves fuzzpy [--count N] [--seed S]    random programs of Python

    harness.py moves fuzzint [--count N] [--seed S]   random programs of C with signed words and functions

    harness.py moves fuzzarray [--count N] [--seed S]  random programs of C with arrays

    harness.py moves deep [--count N] [--seed S]      programs that pass the limits of Python on calls and parentheses

    harness.py moves stops          each step that C gives no value, and the last step beside it that has one

    harness.py moves fuzzfile [--count N] [--seed S]  random programs of C whose functions share variables

    harness.py moves fuzzwrap [--count N] [--seed S]  random programs of C in the flavor whose signed sums wrap

    harness.py moves fuzzstep [--count N] [--seed S]  random programs of C whose expressions change variables

    harness.py moves fuzznote [--count N] [--seed S]  random programs of C with comments and the words of declarations

    harness.py moves fuzzedge [--count N] [--seed S]  random programs of C close to those steps

    harness.py moves fuzzwide [--count N] [--seed S]  random programs of C that mix words of 32 places and of 64

    harness.py moves torture        the execution tests of GCC, as they are

    harness.py moves delight        the reference functions of the Hacker's Delight files of SyGuS

    harness.py moves transcoder     the functions of the TransCoder evaluation set whose parameters are all int

A program passes where five runs write the same. They are the source, its target and the source that comes back. gcc
builds each C program with -O0 and with -O2. A division by 0 stops all of them, and that is one answer too.

A program that asks does not fail. The command counts what each one asks. A person answers a question in the
canonical table or in the dirty table of the language.

The random programs hold edge values and long expressions with few parentheses. gcc and Python thus decide how the
marks hold. The two sets come from their repositories at the commits of SETS_AT, into build/sets.

A source that leaves the values of C is no judge, as a signed sum past its type is. Where the runs differ, gcc builds the
source with its trap for such a step. Python must stop there too, and a target that gives a value there fails."""

import collections
import concurrent.futures
import io
import os
import pathlib
import random
import re
import shutil
import subprocess
import sys
import tokenize

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))

from utils.tools import findroot  # noqa: E402

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import harness_lng  # noqa: E402

TOP = pathlib.Path(findroot.root())
SETS = TOP / "build" / "sets"
# each set: its repository, its commit, and its folder
SETS_AT = {
    "torture": ("https://github.com/gcc-mirror/gcc.git", "70fee45079182a3f4c51d5500723c38df55d03fb",
                "gcc/testsuite/gcc.c-torture/execute"),
    "transcoder": ("https://github.com/facebookresearch/CodeGen.git", "e3e8855c4abbd7d19c8fec36b49d7e7fe7479dbf",
                   "data/transcoder_evaluation_gfg/cpp"),
    "sygus": ("https://github.com/SyGuS-Org/benchmarks.git", "13c8deb68a873635879c9a69bc78caebd340f646",
              "lib/General_Track/from_2018"),
}
EXE = ".exe" if os.name == "nt" else ""
# the words that break a translation: the ends of a word, the ends of a signed word, and the counts of a shift
EDGES = [0, 1, 2, 3, 5, 7, 31, 32, 33, 255, 256, 65535, 65536, 0x7fffffff, 0x80000000, 0x80000001, 0xaaaaaaaa,
         0x55555555, 0xfffffffe, 0xffffffff, 123456789, 2463534242]


def fetched(name):
    """The folder of a set at its commit, from its repository where build/sets does not hold it."""
    url, commit, part = SETS_AT[name]
    folder = SETS / name
    if not (folder / ".git").is_dir():
        folder.mkdir(parents=True, exist_ok=True)
        for words in (["init", "-q"], ["remote", "add", "origin", url], ["sparse-checkout", "set", part]):
            subprocess.run(["git", *words], cwd=folder, check=True)
    held = subprocess.run(["git", "rev-parse", "-q", "--verify", "HEAD"], cwd=folder, capture_output=True, text=True)
    if held.stdout.strip() != commit:
        subprocess.run(["git", "fetch", "-q", "--depth", "1", "--filter=blob:none", "origin", commit], cwd=folder, check=True)
        subprocess.run(["git", "checkout", "-q", "--detach", commit], cwd=folder, check=True)
    return folder


FRAME = "#include <stdint.h>\n#include <stdio.h>\n\nint main(void)\n{\n%s\n    return 0;\n}\n"


def transcoder():
    """Each function of the set whose parameters are all int, as it is, with the inputs of the set. The program shows each
    answer. The headers of C++ give way to those of C."""
    for path in sorted((fetched("transcoder") / SETS_AT["transcoder"][2]).glob("*.cpp")):
        text = path.read_text(encoding="utf-8")
        whole = text[text.index("using namespace std;") + len("using namespace std;"):text.index("//TOFILL")]
        found = re.search(r"\b(int|unsigned int)\s+f_gold\s*\(([^)]*)\)", whole)
        if not found:
            continue
        parameters = [p.split() for p in found.group(2).split(",") if p.strip()]
        if not parameters or any(p[:-1] not in (["int"], ["unsigned", "int"]) for p in parameters):
            continue
        given = [re.search(r"param%d\s*\{([^}]*)\}" % at, text) for at in range(len(parameters))]
        if not all(given) or any("." in g.group(1) for g in given):
            continue
        columns = [[int(v) for v in g.group(1).split(",")] for g in given]
        shown = "%u" if found.group(1) != "int" else "%d"
        calls = ['    printf("%s\\n", f_gold(%s));' % (shown, ", ".join(map(str, values))) for values in list(zip(*columns))[:10]]
        yield path.stem, "c", "#include <stdint.h>\n#include <stdio.h>\n#include <stdlib.h>\n#include <string.h>\n" + whole + "\nint main(void)\n{\n%s\n    return 0;\n}\n" % "\n".join(calls)


def torture():
    """Each execution test of GCC, as it is. A test ends with the status 0 where it passes, and else it aborts."""
    for path in sorted((fetched("torture") / SETS_AT["torture"][2]).glob("*.c")):
        yield path.stem, "c", path.read_text(encoding="utf-8", errors="replace")


def fuzzarray(count, seed):
    """Random programs of C with arrays: fixed and variable sizes, one size to four sizes, arrays as arguments, and memset."""
    for at in range(count):
        dice = random.Random("array %d %d" % (seed, at))
        size = dice.randrange(3, 9)
        rows, columns = dice.randrange(2, 5), dice.randrange(2, 5)
        first = ", ".join(str(dice.randrange(-50, 50)) for _ in range(dice.randrange(1, size + 1)))
        shape = lambda: dice.choice(["int *a", "int a[]", "int a[%d]" % dice.randrange(1, 12)])
        lines = ["#include <stdio.h>", "#include <string.h>", "",
                 "void swap(%s, int i, int j)" % shape(), "{", "    int t = a[i];", "    a[i] = a[j];", "    a[j] = t;", "}", "",
                 "int sum(int a[], int n)", "{", "    int s = 0;", "    for (int i = 0; i < n; i++)", "        s += a[i];", "    return s;", "}", "",
                 "void turn(%s, int n)" % dice.choice(["unsigned m[][%d]" % columns, "unsigned (*m)[%d]" % columns, "unsigned m[%d][%d]" % (rows, columns)]), "{", "    for (int i = 0; i < n; i++)", "        for (int j = 0; j < %d; j++)" % columns,
                 "            m[i][j] = m[i][j] * %du + j;" % dice.choice(EDGES), "}", "",
                 "int main(void)", "{", "    int n = %d, k = %d;" % (size, dice.randrange(size)),
                 "    int a[%d] = {%s};" % (size, first), "    int v[n + 1];", "    unsigned m[%d][%d];" % (rows, columns),
                 "    int g[n][n + 2];", "    memset(m, %d, sizeof(m));" % dice.choice([0, 1, 255]),
                 "    for (int i = 0; i <= n; i++)", "        v[i] = i * %d - 7;" % dice.randrange(1, 90),
                 "    for (int i = 0; i < n; i++)", "        for (int j = 0; j < n + 2; j++)", "            g[i][j] = (i + 1) * j;"]
        element = lambda: dice.choice(["a[%s]" % index("n"), "v[%s]" % index("n + 1"), "g[%s][%s]" % (index("n"), index("n + 2"))])

        def index(bound):
            return dice.choice(["k", "0", "1", "(k + %d) %% (%s)" % (dice.randrange(9), bound), "n - 1", "n - 1 - k"])

        for _ in range(dice.randrange(8, 20)):
            pick = dice.random()
            if pick < 0.25:
                lines.append("    %s = (%s %s %s) %% 1009;" % (element(), element(), dice.choice("+-*"), dice.choice([element(), str(dice.randrange(99))])))
            elif pick < 0.40:
                lines.append("    %s %s %s;" % (element(), dice.choice(["+=", "-=", "^=", "|="]), dice.choice(["k", "n", element()])))
            elif pick < 0.50:
                lines.append("    %s;" % dice.choice([element() + "++", "--" + element()]))
            elif pick < 0.60:
                lines.append("    swap(%s, %s, %s);" % (dice.choice(["a", "v"]), dice.choice(["0", "k"]), dice.choice(["n - 1", "1"])))
            elif pick < 0.68:
                lines.append("    turn(m, %d);" % rows)
            elif pick < 0.76:
                lines.append("    m[%d][%d] ^= %s;" % (dice.randrange(rows), dice.randrange(columns), element()))
            elif pick < 0.84:
                lines.append("    %s = %s = %s;" % (element(), element(), dice.choice(["k", "-1", element()])))
            elif pick < 0.90:
                lines.append("    k = (k + 1) % n;")
            else:
                lines.append('    printf("%%d\\n", sum(%s, n) %% 1009);' % dice.choice(["a", "v"]))
            lines.append('    printf("%%d\\n", %s);' % element())
        sizes = [dice.randrange(1, 4) for _ in range(dice.choice([3, 3, 4]))]
        place = lambda: "".join("[%s]" % dice.choice([str(dice.randrange(s)), "k %% %d" % s]) for s in sizes)
        lines.append("    unsigned q%s;" % "".join("[%d]" % s for s in sizes))
        for _ in range(2):
            lines += ["    memset(q, %d, sizeof(q));" % dice.choice([0, 1, 127, 255]), "    q%s += %du;" % (place(), dice.choice(EDGES))]
            lines += ['    printf("%%u\\n", q%s);' % place() for _ in range(3)]
        lines += ["    for (int i = 0; i < (int)(sizeof(a) / sizeof(a[0])); i++)", '        printf("%d\\n", a[i]);',
                  "    for (int i = 0; i < %d; i++)" % rows, "        for (int j = 0; j < %d; j++)" % columns, '            printf("%u\\n", m[i][j]);',
                  "    return %d;" % dice.choice([0, 0, 7]), "}"]
        yield "fuzzarray_%d_%d" % (seed, at), "c", "\n".join(lines) + "\n"


def deep(count, seed):
    """Programs that pass the limits of Python. Some have calls that wait for calls, and some have parentheses in each
    other. The last ones have functions that call the next one in a long row."""
    dice = random.Random("deep %d" % seed)
    head = "#include <stdio.h>\n\n"
    yield "deep_down", "c", head + """int down(int n)
{
    if (n == 0)
        return 0;
    return down(n - 1) + n % 7;
}

int main(void)
{
    printf("%d\\n", down(20000));
    return 0;
}
"""
    yield "deep_even", "c", head + """int odd(int n);

int even(int n)
{
    return n == 0 ? 1 : odd(n - 1);
}

int odd(int n)
{
    return n == 0 ? 0 : even(n - 1);
}

void count(int n)
{
    if (n > 0)
    {
        count(n - 1);
        if (n % 5000 == 0)
            printf("%d\\n", n);
    }
}

int main(void)
{
    printf("%d\\n", even(15001));
    count(15000);
    return 0;
}
"""
    for at in range(count):
        terms = ["a"]
        for _ in range(400):
            terms.append("%s %s" % (dice.choice(["+", "-", "^", "|"]), dice.choice(["a", "b", "%du" % dice.choice(EDGES), "(a * b)", "(b >> 3)"])))
        inside = "b"
        for _ in range(300):
            inside = "(%s %s %s)" % (dice.choice(["a", "b", "%du" % dice.choice(EDGES)]), dice.choice(["+", "-", "*", "^"]), inside)
        signed = "s"
        for _ in range(250):
            signed = "(%s %s %s)" % (signed, dice.choice(["/ 3 +", "- 2 *", "% 1009 +"]), dice.choice(["s", "7", "-5"]))
        yield "deep_expression_%d_%d" % (seed, at), "c", head + "int main(void)\n{\n    unsigned a = %du, b = %du;\n    int s = %d;\n" % (
            dice.choice(EDGES), dice.choice(EDGES), dice.randrange(-99, 99)) + "    printf(\"%%u\\n\", %s);\n    printf(\"%%u\\n\", %s);\n    printf(\"%%d\\n\", %s);\n    return 0;\n}\n" % (
            " ".join(terms), inside, signed)
    row = ["def f0(x):\n    return (x + 1) & 0xffffffff\n"]
    for at in range(1, 900):
        row.append("def f%d(x):\n    return (f%d(x) %s) & 0xffffffff\n" % (at, at - 1, dice.choice(["+ 3", "* 5", "- 7", "+ x"])))
    yield "deep_row", "python", "\n\n".join(row) + "\n\nprint(f899(5))\n"
    nested = "x"
    for at in range(60):
        nested = "g%d(%s)" % (at, nested)
    yield "deep_nested", "python", "\n\n".join(
        "def g%d(x):\n    return %s\n" % (at, dice.choice(["(x * 3) & 0xffffffff", "x ^ 0x5a5a5a5a", "x >> 1", "(x + %d) & 0xffffffff" % at])) for at in range(60)
    ) + "\n\nx = 123456789\nprint(%s)\n" % nested


def atoms(text):
    """An s-expression file as nested lists."""
    stack = [[]]
    for token in re.findall(r"\(|\)|[^\s()]+", re.sub(r";.*", "", text)):
        if token == "(":
            stack.append([])
        elif token == ")":
            last = stack.pop()
            stack[-1].append(last)
        else:
            stack[-1].append(token)
    return stack[0]


WORDS = {"bvand": "&", "bvor": "|", "bvxor": "^", "bvadd": "+", "bvsub": "-", "bvmul": "*", "bvudiv": "/", "bvurem": "%",
         "bvshl": "<<", "bvlshr": ">>"}
TESTS = {"bvult": "<", "bvule": "<=", "bvugt": ">", "bvuge": ">=", "=": "=="}


def delight():
    """The reference function of each Hacker's Delight file of SyGuS as a program of C over the edge values."""
    seen = set()
    for path in sorted((fetched("sygus") / SETS_AT["sygus"][2]).glob("hd-*-d0-prog.sl")):
        text = path.read_text(encoding="utf-8")
        functions = {f[1]: f for f in atoms(text) if f and f[0] == "define-fun"}
        target = next((f for n, f in functions.items() if re.fullmatch(r"hd\d+", n)), None)
        if target is None or target[1] in seen:
            continue
        seen.add(target[1])
        lines = []
        place = [0]

        def put(value):
            place[0] += 1
            lines.append("    uint32_t t%d = %s;" % (place[0], value))
            return "t%d" % place[0]

        def make(node, scope):
            if isinstance(node, str):
                if node in scope:
                    return scope[node]
                if node.startswith("#x"):
                    return "0x%su" % node[2:]
                if node.startswith("#b"):
                    return "%du" % int(node[2:], 2)
                raise KeyError(node)
            word = node[0]
            if word == "let":
                inner = dict(scope)
                for variable in node[1]:
                    inner[variable[0]] = make(variable[-1], scope)
                return make(node[2], inner)
            if word == "ite":
                test, yes, no = (make(n, scope) for n in node[1:])
                result = put(no)
                lines.append("    if (%s)\n        %s = %s;" % (test, result, yes))
                return result
            sides = [make(n, scope) for n in node[1:]]
            if word in ("bvneg", "bvnot"):
                return put({"bvneg": "-", "bvnot": "~"}[word] + sides[0])
            if word in WORDS:
                return put(" ".join((sides[0], WORDS[word], sides[1])))
            if word in TESTS:
                return put(" ".join((sides[0], TESTS[word], sides[1])))
            if word in functions:
                return make(functions[word][-1], dict(zip([p[0] for p in functions[word][2]], sides)))
            # an operator that the program has no word for stays in the source, which then asks
            return put("%s(%s)" % (word, ", ".join(sides)))

        count = len(target[2])
        cases = [(a,) for a in EDGES] if count == 1 else [(a, b) for a in EDGES[::2] for b in EDGES[1::3]]
        cases = [case + (3,) * (count - len(case)) for case in cases]
        blocks = []
        for case in cases:
            lines.clear()
            place[0] = 0
            scope = {}
            for (parameter, *_), value in zip(target[2], case):
                scope[parameter] = put("%du" % value)
            result = make(target[-1], scope)
            blocks.append("    {\n" + "\n".join(lines) + '\n    printf("%%u\\n", %s);\n    }' % result)
        yield target[1], "c", FRAME % "\n".join(blocks)


def fuzz(count, seed):
    """Random programs of C with long expressions and no parentheses past the ones that keep them defined."""
    for at in range(count):
        dice = random.Random("%d %d" % (seed, at))
        names = ["a", "b", "c", "d", "e"]
        number = lambda: dice.choice(["%du", "0x%xu", "%dU"]) % dice.choice(EDGES + [dice.getrandbits(32), dice.getrandbits(8)])
        lines = ["    uint32_t %s = %s;" % (n, number()) for n in names]

        def side(depth):
            pick = dice.random()
            if pick < 0.45:
                return dice.choice(names)
            if pick < 0.65:
                return number()
            if pick < 0.75:
                return dice.choice("-~") + dice.choice(names)
            if depth <= 0:
                return dice.choice(names)
            return "(" + value(depth - 1) + ")"

        def value(depth):
            text = side(depth)
            shifted = False
            for _ in range(dice.randrange(1, 6)):
                # an operator after a shift that holds tighter would join the count
                op = dice.choice(["&", "|", "^", "<<", ">>"] if shifted else ["+", "-", "*", "&", "|", "^", "/", "%", "<<", ">>"])
                shifted = op in ("<<", ">>")
                if op in ("/", "%"):
                    text += " %s (%s | %du)" % (op, side(depth - 1), dice.choice([1, 2, 16, 0x80000000]))
                elif op in ("<<", ">>"):
                    text += " %s %s" % (op, dice.choice(["%d" % dice.randrange(32), "(%s & 31u)" % dice.choice(names), "(%s %% 32u)" % dice.choice(names)]))
                else:
                    text += " %s %s" % (op, side(depth))
            return text

        def test(depth):
            pick = dice.random()
            if pick < 0.15:
                return dice.choice(["", "!"]) + dice.choice(names)
            if pick < 0.25:
                return "!(%s %s %s)" % (side(depth), dice.choice(["<", "<=", ">", ">=", "==", "!="]), side(depth))
            arithmetic = lambda: "%s %s %s" % (side(depth), dice.choice("+-*"), side(depth))
            return "%s %s %s" % (arithmetic(), dice.choice(["<", "<=", ">", ">=", "==", "!="]), arithmetic())

        loops = [0]

        def block(depth, margin):
            for _ in range(dice.randrange(2, 6)):
                pick = dice.random()
                x = dice.choice(names)
                if pick < 0.35:
                    lines.append("%s%s = %s;" % (margin, x, value(2)))
                elif pick < 0.55:
                    op = dice.choice(["+", "-", "*", "&", "|", "^"])
                    lines.append("%s%s %s= %s;" % (margin, x, op, value(1)))
                elif pick < 0.62:
                    lines.append("%s%s %s= %d;" % (margin, x, dice.choice(["<<", ">>"]), dice.randrange(32)))
                elif pick < 0.67:
                    lines.append("%s%s;" % (margin, dice.choice([x + "++", "--" + x])))
                elif pick < 0.72:
                    lines.append("%s%s = %s;" % (margin, x, test(1)))
                elif pick < 0.86 and depth > 0:
                    lines.append("%sif (%s)\n%s{" % (margin, test(1), margin))
                    block(depth - 1, margin + "    ")
                    if dice.random() < 0.5:
                        lines.append("%s}\n%selse\n%s{" % (margin, margin, margin))
                        block(depth - 1, margin + "    ")
                    lines.append(margin + "}")
                elif depth > 0:
                    loops[0] += 1
                    i = "i%d" % loops[0]
                    lines.append("%sfor (uint32_t %s = 0; %s < %d; %s++)\n%s{" % (margin, i, i, dice.randrange(1, 6), i, margin))
                    names.append(i)
                    names.pop()
                    lines.append("%s    %s ^= %s;" % (margin, x, i))
                    block(depth - 1, margin + "    ")
                    lines.append(margin + "}")
                lines.append('%sprintf("%%u\\n", %s);' % (margin, x))

        block(3, "    ")
        for n in names:
            lines.append('    printf("%%u\\n", %s);' % n)
        yield "fuzz_%d_%d" % (seed, at), "c", FRAME % "\n".join(lines)


def fuzzpy(count, seed):
    """Random programs of Python, with no parentheses past the masks, over the operators that need none."""
    for at in range(count):
        dice = random.Random("python %d %d" % (seed, at))
        names = ["a", "b", "c", "d"]
        number = lambda: dice.choice(["%d", "0x%x"]) % dice.choice(EDGES + [dice.getrandbits(32)])
        lines = ["%s = %s" % (n, number()) for n in names]
        side = lambda: dice.choice(names + [number(), "(%s + %s & 0xffffffff)" % (dice.choice(names), number()),
                                            "((%s * %s) & 0xffffffff)" % (dice.choice(names), dice.choice(names)),
                                            "(-%s & 0xffffffff)" % dice.choice(names), "(~%s & 0xffffffff)" % dice.choice(names)])

        def value():
            text = side()
            shifted = False
            for _ in range(dice.randrange(1, 6)):
                op = dice.choice(["&", "|", "^", ">>"] if shifted else ["&", "|", "^", "//", "%", ">>"])
                shifted = op == ">>"
                text += " %s %s" % (op, "(%s | 1)" % side() if op in ("//", "%") else str(dice.randrange(32)) if op == ">>" else side())
            return text

        margin = ""
        for _ in range(12):
            pick = dice.random()
            x = dice.choice(names)
            if pick < 0.5:
                lines.append("%s%s = %s" % (margin, x, value()))
            elif pick < 0.7:
                lines.append("%s%s %s= %s" % (margin, x, dice.choice("&|^"), value()))
            elif margin == "":
                lines.append("if %s%s %s %s:" % (dice.choice(["", "not "]), value(), dice.choice(["<", "<=", ">", ">=", "==", "!="]), value()))
                margin = "    "
                lines.append("    %s = %s" % (x, value()))
            else:
                margin = ""
            lines.append("%sprint(%s)" % (margin, x))
        yield "fuzzpy_%d_%d" % (seed, at), "python", "\n".join(lines) + "\n"


def fuzzint(count, seed):
    """Random programs of C with signed words, words with no sign and functions. Each signed value stays small, since C
    gives no value to a sum that leaves the type."""
    for at in range(count):
        dice = random.Random("int %d %d" % (seed, at))
        functions = []
        lines = []

        class Scope:
            def __init__(self, signed, unsigned):
                self.signed, self.unsigned, self.loops = signed, unsigned, 0

        def small(scope):
            return dice.choice(scope.signed) if scope.signed and dice.random() < 0.7 else str(dice.choice([0, 1, 2, 3, 7, 10, 255, 999, -1, -2, -7, -1000]))

        def term(scope, depth):
            pick = dice.random()
            if pick < 0.40 or depth <= 0:
                return small(scope)
            if pick < 0.55:
                return "%s * %s" % (small(scope), small(scope))
            if pick < 0.65:
                return "(%s) %s (%s | 1)" % (value(scope, depth - 1), dice.choice("/%"), small(scope))
            if pick < 0.72:
                return "((%s) >> %d)" % (value(scope, depth - 1), dice.randrange(8))
            if pick < 0.78:
                return "((%s & 255) << %d)" % (small(scope), dice.randrange(10))
            if pick < 0.84:
                return "(%s ? %s : %s)" % (test(scope, depth - 1), value(scope, depth - 1), value(scope, depth - 1))
            if pick < 0.90:
                return "(%s)" % test(scope, depth - 1)
            if pick < 0.94:
                return "(int)(%s %% 1000u)" % word(scope, depth - 1)
            quiet = [f for f in functions if not f["writes"] and f["answer"] == "int"]
            return "%s %% 1009" % call(scope, dice.choice(quiet), depth - 1) if quiet else small(scope)

        def value(scope, depth):
            return " ".join([term(scope, depth)] + ["%s %s" % (dice.choice("+-"), term(scope, depth)) for _ in range(dice.randrange(3))])

        def word(scope, depth):
            side = lambda: dice.choice(scope.unsigned) if scope.unsigned and dice.random() < 0.7 else "%du" % dice.choice(EDGES)
            parts = [side()]
            for _ in range(dice.randrange(1, 4)):
                other = side() if dice.random() < 0.7 or depth <= 0 else "(%s)" % value(scope, depth - 1)
                parts.append("%s %s" % (dice.choice(["+", "-", "*", "&", "|", "^"]), other))
            return "(%s)" % " ".join(parts)

        def test(scope, depth):
            pick = dice.random()
            order = dice.choice(["<", "<=", ">", ">=", "==", "!="])
            if pick < 0.5 or depth <= 0:
                return "%s %s %s" % (small(scope), order, small(scope))
            if pick < 0.62:
                return "%s %s %s" % (word(scope, depth - 1), order, small(scope))
            if pick < 0.72:
                return dice.choice(["%s", "!%s"]) % dice.choice(scope.signed or ["1"])
            if pick < 0.78:
                return "!(%s)" % test(scope, depth - 1)
            return "%s %s %s" % (test(scope, depth - 1), dice.choice(["&&", "||"]), test(scope, depth - 1))

        def call(scope, f, depth):
            return "%s(%s)" % (f["name"], ", ".join(
                "(%s) %% 1009" % value(scope, depth) if t == "int" else word(scope, depth) for t in f["types"]))

        def block(scope, depth, margin, inside, answer, writes):
            for _ in range(dice.randrange(1, 5)):
                pick = dice.random()
                if pick < 0.34:
                    lines.append("%s%s = (%s) %% 1009;" % (margin, dice.choice(scope.signed), value(scope, 2)))
                elif pick < 0.48:
                    lines.append("%s%s %s= %s;" % (margin, dice.choice(scope.unsigned), dice.choice("+-*&|^"), dice.choice([word, value])(scope, 1)))
                elif pick < 0.54:
                    x = dice.choice(scope.signed)
                    lines.append("%s%s %s= %s;" % (margin, x, dice.choice("+-"), small(scope)))
                    lines.append("%s%s %%= 1009;" % (margin, x))
                elif pick < 0.60 and writes:
                    if dice.random() < 0.5:
                        lines.append('%sprintf("%%d\\n", %s);' % (margin, value(scope, 1)))
                    else:
                        lines.append('%sprintf("%%u\\n", %s);' % (margin, word(scope, 1)))
                elif pick < 0.66 and functions:
                    f = dice.choice([f for f in functions if writes or not f["writes"]] or [None])
                    if f:
                        quiet = Scope(scope.signed, scope.unsigned)
                        arguments = ", ".join("%s %% 1009" % dice.choice(quiet.signed) if t == "int" else dice.choice(quiet.unsigned) for t in f["types"])
                        lines.append("%s%s(%s);" % (margin, f["name"], arguments))
                elif pick < 0.80 and depth > 0:
                    lines.append("%sif (%s)" % (margin, test(scope, 2)))
                    lines.append(margin + "{")
                    block(scope, depth - 1, margin + "    ", inside, answer, writes)
                    if inside and dice.random() < 0.3:
                        lines.append(margin + "    " + dice.choice(["break;", "continue;"]))
                    elif answer and dice.random() < 0.3:
                        lines.append("%s    return %s;" % (margin, "(%s) %% 1009" % value(scope, 1) if answer == "int" else word(scope, 1)))
                    lines.append(margin + "}")
                    if dice.random() < 0.5:
                        lines.append(margin + "else")
                        lines.append("%s    %s = (%s) %% 1009;" % (margin, dice.choice(scope.signed), value(scope, 1)))
                elif depth > 0:
                    i = "i%d" % depth
                    lines.append("%sfor (int %s = %d; %s < %d; %s++)" % (margin, i, dice.randrange(-2, 2), i, dice.randrange(1, 5), i))
                    lines.append(margin + "{")
                    lines.append("%s    %s = (%s + %s) %% 1009;" % (margin, scope.signed[0], scope.signed[0], i))
                    block(scope, depth - 1, margin + "    ", True, answer, writes)
                    lines.append(margin + "}")

        for number in range(dice.randrange(1, 4)):
            types = [dice.choice(["int", "unsigned"]) for _ in range(dice.randrange(1, 4))]
            answer = dice.choice(["int", "int", "unsigned", ""])
            writes = answer == "" or dice.random() < 0.2
            name = "f%d" % number
            names = ["p%d" % at_ for at_ in range(len(types))]
            f = {"name": name, "types": types, "answer": answer, "writes": writes}
            scope = Scope(["s"] + [n for n, t in zip(names, types) if t == "int"], ["u"] + [n for n, t in zip(names, types) if t != "int"])
            lines.append("%s %s(%s)" % (answer or "void", name, ", ".join("%s %s" % pair for pair in zip(types, names))))
            lines += ["{", "    int s = %d;" % dice.randrange(-50, 50), "    unsigned u = %du;" % dice.choice(EDGES)]
            if answer == "int" and types[0] == "int" and dice.random() < 0.6:
                rest = ", ".join([""] + ["(%s + 1) %% 1009" % n if t == "int" else n + " * 3u" for n, t in list(zip(names, types))[1:]])
                lines += ["    if (p0 <= 0)", "        return %s;" % small(scope), "    s = %s(p0 / 2 - 1%s) %% 1009;" % (name, rest)]
                f["writes"] = f["writes"]
            block(scope, 2, "    ", False, answer, writes)
            if answer:
                lines.append("    return %s;" % ("(%s) %% 1009" % value(scope, 1) if answer == "int" else word(scope, 1)))
            lines += ["}", ""]
            functions.append(f)
        lines += ["int main(void)", "{", "    int a = %d, b = %d;" % (dice.randrange(-999, 999), dice.randrange(-9, 9)),
                  "    unsigned c = %du, d = %du;" % (dice.choice(EDGES), dice.choice(EDGES))]
        scope = Scope(["a", "b"], ["c", "d"])
        block(scope, 3, "    ", False, "", True)
        for f in functions:
            shown = {"int": '    printf("%%d\\n", %s);', "unsigned": '    printf("%%u\\n", %s);', "": "    %s;"}[f["answer"]]
            for _ in range(3):
                lines.append(shown % call(scope, f, 1))
        lines += ['    printf("%d\\n", a);', '    printf("%d\\n", b);', '    printf("%u\\n", c);', '    printf("%u\\n", d);', "    return 0;", "}"]
        yield "fuzzint_%d_%d" % (seed, at), "c", "#include <stdio.h>\n\n" + "\n".join(lines) + "\n"


VALUE = {
    'length': 'int a[4] = {0}; int i = 1; int n = sizeof(a) / sizeof(a[0]); printf("%d\\n", n + i);',
    'length_rows': 'int k = id(3); int a[2][5]; unsigned v[k]; a[1][4] = 7; for (unsigned i = 0; i < sizeof(v) / sizeof(v[0]); i++) v[i] = i; printf("%d\\n", (int)(sizeof(a) / sizeof(a[0]) + v[2]));',
    'value_post': 'int x = 5; int y = x++; printf("%d\\n", x); printf("%d\\n", y);',
    'value_pre': 'int x = 5; int y = ++x; printf("%d\\n", x); printf("%d\\n", y);',
    'value_post_down': 'unsigned x = 0; unsigned y = x--; printf("%u\\n", x); printf("%u\\n", y);',
    'value_pre_down': 'unsigned x = 0; unsigned y = --x; printf("%u\\n", x); printf("%u\\n", y);',
    'value_assign': 'int x = 5, z; int y = (x = x + 1) * 2; z = (x = 9); printf("%d\\n", x); printf("%d\\n", y); printf("%d\\n", z);',
    'value_assign_op': 'int x = 5; int y = (x += 3) + 1; unsigned u = 3; int z = (u <<= 2) > 11; printf("%d\\n", x); printf("%d\\n", y); printf("%d\\n", z);',
    'value_assign_converts': 'unsigned u; int y = (u = -1) > 0; printf("%d\\n", y); printf("%u\\n", u);',
    'value_in_test': 'int n = 3; while (n--) printf("%d\\n", n); printf("%d\\n", n);',
    'value_in_test_assign': 'int n = 20; while ((n = n / 2) != 0) printf("%d\\n", n);',
    'value_in_index': 'int a[4]; int i = 0; a[i++] = 7; a[i++] = 8; printf("%d\\n", a[0]); printf("%d\\n", a[1]); printf("%d\\n", i); printf("%d\\n", a[--i]);',
    'value_in_call': 'int x = 2; printf("%d\\n", id(x++)); printf("%d\\n", x);',
    'value_not_run': 'int x = 1, y = 0; if (y && x++) y = 5; if (x || ++y) x += 0; printf("%d\\n", x); printf("%d\\n", y);',
    'value_in_choice': 'int x = 1; int y = x > 0 ? x++ : x--; printf("%d\\n", x); printf("%d\\n", y);',
    'value_two': 'int x = 1, z = 5; int y = x++ + --z; printf("%d\\n", x); printf("%d\\n", y); printf("%d\\n", z);',
    'value_nested': 'int x, y, z; y = (x = (z = 3) + 1); printf("%d\\n", x + y + z);',
    'value_in_for': 'int j = 9; for (int i = 0; i < 3; i++) if (j-- == 8) printf("%d\\n", i); printf("%d\\n", j);',
    'value_moves_bound': 'int n = 6; for (int i = 0; i < n; i++) printf("%d\\n", n-- + i);',
    'value_order_after': 'int x = 1; int y = x++ && x == 2; printf("%d\\n", y);',
    'block_alone': 'int a = 1; { int b = a + 1; printf("%d\\n", b); a = b; } { int b = 7; printf("%d\\n", a + b); }',
    'block_inside': 'for (int i = 0; i < 2; i++) { int s = i; for (int j = 0; j < 2; j++) s = s + j; { int s2 = s; if (s2 > 1) s = 9; } printf("%d\\n", s); }',
    'block_break': 'for (;;) { { int a = 3; if (a > 2) break; } } printf("%d\\n", 4);',
    'for_continue': 'for (int i = 0; i < 4; i++) { if (i == 1) continue; printf("%d\\n", i); }',
    'for_continue_step': 'for (int i = 0; i < 9; i += 2) { if (i == 4) continue; printf("%d\\n", i); }',
    'for_break': 'int i; for (i = 0; i < 4; i++) if (i == 2) break; printf("%d\\n", i);',
    'for_twice': 'for (int i = 0; i < 2; i++) printf("%d\\n", i); for (int i = 5; i < 7; i++) printf("%d\\n", i);',
    'for_no_test': 'for (int i = 0; ; i++) { if (i > 2) break; printf("%d\\n", i); }',
    'for_no_parts': 'int i = 0; for (;;) { i++; if (i > 2) break; } printf("%d\\n", i);',
    'for_body_changes_it': 'for (int i = 0; i < 9; i++) { printf("%d\\n", i); i = i * 2; }',
    'for_bound_changes': 'int n = 5; for (int i = 0; i < n; i++) { n--; printf("%d\\n", i); }',
    'for_bound_in_array': 'int n[1] = {5}; for (int i = 0; i < n[0]; i++) { n[0]--; printf("%d\\n", i); }',
    'for_bound_called': 'for (int i = 0; i < id(3); i++) printf("%d\\n", i);',
    'for_value_after': 'int i; for (i = 0; i < 3; i++) ; printf("%d\\n", i);',
    'for_no_turn': 'int i = 8; for (i = 5; i < 3; i++) printf("%d\\n", 1); printf("%d\\n", i);',
    'for_two': 'for (int i = 0, j = 9; i < j; i++, j--) printf("%d\\n", i * j);',
    'for_down': 'for (int i = 3; i >= 0; i--) printf("%d\\n", i);',
    'for_unsigned': 'unsigned n = 3; for (unsigned i = 0; i < n; i++) printf("%u\\n", i);',
    'for_inside': 'for (int i = 0; i < 3; i++) for (int j = i; j < 3; j++) { if (j == 1) continue; printf("%d\\n", i * 10 + j); }',
    'for_same_step': 'for (int i = 0; i < 6; i++) { if (i == 2) { i++; continue; } printf("%d\\n", i); }',
    'for_to_top': 'for (int i = 2147483645; i < 2147483647; i++) printf("%d\\n", i);',
    'unset_unread': 'int x; int a[3]; if (id(0)) x = 1; a[0] = 2; printf("%d\\n", a[id(0)]);',
    'set_late': 'int x; if (id(1)) x = 4; printf("%d\\n", x);',
    'unset_filled': 'int a[2][3]; memset(a, 255, sizeof(a)); printf("%d\\n", a[id(1)][2]);',
    'unset_zeros': 'int n = id(3); int a[n][n + 1]; memset(a, 0, sizeof(a)); a[2][3] = 7; printf("%d\\n", a[id(2)][3] + a[0][0]);',
    'unset_filled_three': 'unsigned a[2][3][4]; memset(a, 1, sizeof(a)); a[id(1)][2][3] = 7; printf("%u\\n", a[1][2][3] + a[0][2][3]);',
    'filled_again_four': 'int a[2][1][2][3]; memset(a, 0, sizeof(a)); a[1][0][1][2] = 5; printf("%d\\n", a[1][0][id(1)][2]); memset(a, 255, sizeof(a)); printf("%d\\n", a[1][0][id(1)][2]);',
    'row_of_one': 'int a[3][1] = {{4}, {5}}; printf("%d\\n", a[id(1)][0] + a[2][0]);',
    'add_top': 'int a = id(2147483646); printf("%d\\n", a + 1);',
    'wrap_words': 'int a = id(2147483647); printf("%d\\n", (int)((unsigned)a + 1u));',
    'rem_low': 'int a = id(-2147483647) - 1; printf("%d\\n", a % id(-2));',
    'count_top': 'unsigned a = 1; printf("%u\\n", a << id(31));',
    'shift_top': 'int a = id(1); printf("%d\\n", a << id(30));',
    'size_one': 'int n = id(1); int a[n]; a[0] = 6; printf("%d\\n", a[id(0)]);',
}
# programs of Python that have no form in C: a stop, or a second value of a const. Beside them are some that have one
PYTHON_STOPS = {
    'file_no_global': 'x = 5\n\n\ndef f():\n    x = 6\n    print(x)\n\n\nf()\nprint(x)\n',
    'file_later': 'def f():\n    return x\n\n\nx = 5\nprint(f())\n',
    'walrus_new': 'y = (x := 5)\nprint(y)\n',
    'walrus_order': 'x = 5\ny = ((x := 7) + x) & 0xffffffff\nprint(y)\n',
    'range_read_after': 'for i in range(3):\n    print(i)\nprint(i)\n',
    'range_end_changes': 'n = 3\nfor i in range(n):\n    n = 1\n    print(i)\n',
    'range_variable_changes': 'for i in range(3):\n    i = 7\n    print(i)\n',
    'range_name_before': 'i = 9\nfor i in range(3):\n    print(i)\nprint(i)\n',
    'range_step': 'for i in range(0, 9, 2):\n    print(i)\n',
    'const': 'import ctypes\nimport typing\n\nx: typing.Annotated[ctypes.c_int32, "const"] = 5\nx = 6\nprint(x)\n',
    'const_element': 'import ctypes\nimport typing\n\na: typing.Annotated[ctypes.Array[ctypes.c_int32], "const"] = (ctypes.c_int32 * 2)(1, 2)\na[0] = 6\nprint(a[0])\n',
    'const_block': 'import ctypes\nimport typing\n\nif 1 < 2:\n    x: typing.Annotated[ctypes.c_int32, "const"] = 5\nprint(x)\n',
    'word': 'import ctypes\nimport typing\n\nx: typing.Annotated[ctypes.c_int32, "volatile"] = 5\nprint(x)\n',
    'index': 'import ctypes\n\na = (ctypes.c_int32 * 3)(1, 2, 3)\ni = 5\nprint(7)\nprint(a[i])\n',
    'store': 'import ctypes\n\na = (ctypes.c_int32 * 3)(1, 2, 3)\ni = 5\na[i] = 4\nprint(a[0])\n',
    'divide': 'a = 7\nb = 0\nprint(a // b)\n',
    'divide_assign': 'a = 7\nb = 0\na //= b\nprint(a)\n',
    'count': 'a = 7\nb = 40\nprint(a >> range(32).index(b))\n',
    'signed': 'import struct\nimport ctypes\n\na: ctypes.c_int32 = 2147483647\nprint(struct.unpack("i", struct.pack("i", a + 1))[0])\n',
    'unset': 'a = 7\nif a < 5:\n    b = 1\nprint(b)\n',
    'size': 'import ctypes\n\nn: ctypes.c_int32 = 0\na = (ctypes.c_int32 * (n or None))()\nprint(5)\n',
    'called': 'def f(x):\n    return x\n\n\na = 0\nprint(f(7 // a))\n',
}
PYTHON_GOES = {
    "builtin_flavor": "import os\nimport sys\nimport typing\n\nx = 3\nif x < 2:\n    typing.Annotated[None, \"__builtin_abort\"]; os.abort()\nif x < 1:\n    os.abort()\nprint(x)\ntyping.Annotated[None, \"__builtin_exit\"]; sys.exit(3)\n",
    'file': 'x = 5\n\n\ndef f():\n    global x\n    x = (x + 2) & 0xffffffff\n\n\ndef g():\n    return x\n\n\nf()\nprint(g())\n',
    'file_array': 'import ctypes\n\n# the row\na = (ctypes.c_uint32 * 3)()\n\n\ndef f(v):\n    a[1] = v\n\n\nf(7)\nprint(a[1])\n',
    "shapes": "\"\"\"C11 gives some steps no value, and this program stops at each of them.\"\"\"\n\nimport ctypes\n\n\ndef f(a: ctypes.c_uint32 * 2, b: ctypes.Array[ctypes.c_uint32 * 3], c: ctypes.POINTER(ctypes.c_uint32)):\n    c[0] = a[1]\n    b[1][2] = 7\n\n\n"
              "x = (ctypes.c_uint32 * 2)(4, 5)\ny = (ctypes.c_uint32 * 3 * 2)((1, 2, 3), (4,))\nz = (ctypes.c_uint32 * 1)(9)\nf(x, y, z)\nprint(y[1][2])\nprint(z[0])\n",
    'length': 'import ctypes\n\na = (ctypes.c_uint32 * 5)(1, 2)\nprint(a._length_)\n',
    'walrus': 'x = 5\ny = (x := (x + 2) & 0xffffffff)\nprint(x)\nprint(y)\n',
    'walrus_before': 'x = 5\ny = (x, x := (x + 1) & 0xffffffff)[0]\nprint(x)\nprint(y)\n',
    'walrus_test': 'n = 9\nwhile (n := n // 2) != 0:\n    print(n)\n',
    'range': 'for i in range(3):\n    print(i)\n',
    'range_start': 'n = 6\nfor i in range(2, n):\n    if i == 3:\n        continue\n    if i == 5:\n        break\n    print(i)\n',
    'range_signed': 'import ctypes\n\ni: ctypes.c_int32\nfor i in range(-2, 2):\n    print(i)\n',
    'range_inside': 'for i in range(3):\n    for j in range(i, 3):\n        print((i * 10) & 0xffffffff)\n        print(j)\n',
    'range_none': 'for i in range(5, 2):\n    print(i)\nprint(9)\n',
    'notes': '# the top\n\n# before a\na = 7  # beside a\nif a < 9:  # small\n    # inside\n    print(a)\n    # last inside\n# before the else\nelse:\n    print(1)\n# after\nwhile a > 5:\n    # step\n    a -= 1; a &= 0xffffffff  # down\n# the end\n',
    'notes_function': '# before f\n# and more\ndef f(x):  # its head\n    # only a comment and an answer\n    return x\n    # after the answer\n\n\n# before the program\nprint(f(3))\n',
    'notes_alone': '# only a comment\n',
    'index': 'import ctypes\n\na = (ctypes.c_int32 * 3)(1, 2, 3)\nprint(a[2])\n',
    'divide': 'a = 7\nprint(a // 2)\n',
    'count': 'a = 7\nb = 40\nprint(a >> (b & 31))\n',
    'wrap': 'import ctypes\n\na: ctypes.c_int32 = 2147483647\nprint(ctypes.c_int32(a + 1).value)\n',
}


# sources of C that take a value away, or that Python reads another way
C_ASKED = {
    "flavor": "int main(void)\n{\n    __builtin_abort ();\n}\n",
    'file_hidden': 'int x = 1;\n\nint main(void)\n{\n    int x = 2;\n    return x;\n}\n',
    'file_hidden_argument': 'int x = 1;\n\nint f(int x)\n{\n    return x;\n}\n\nint main(void)\n{\n    return f(2);\n}\n',
    'file_hidden_later': 'int f(void)\n{\n    int x = 3;\n    return x;\n}\n\nint x = 1;\n\nint main(void)\n{\n    return f() + 0;\n}\n',
    'file_not_fixed': 'int x = 1;\nint y = x;\n\nint main(void)\n{\n    return y;\n}\n',
    'size_runs': 'int f(int i, int a[i++])\n{\n    return i;\n}\n\nint main(void)\n{\n    int a[3];\n    return f(3, a);\n}\n',
    'length_argument': 'int f(int a[3])\n{\n    return sizeof(a) / sizeof(a[0]);\n}\n\nint main(void)\n{\n    int a[3];\n    return f(a);\n}\n',
    'clash_pre': 'int f(int a, int b)\n{\n    return a + b;\n}\n\nint main(void)\n{\n    int x = 1, y = 0;\n    int a[3] = {1, 2, 3};\n    x = ++x + 1;\n    return y + a[0] + f(x, y);\n}\n',
    'clash_op': 'int f(int a, int b)\n{\n    return a + b;\n}\n\nint main(void)\n{\n    int x = 1, y = 0;\n    int a[3] = {1, 2, 3};\n    x += x++;\n    return y + a[0] + f(x, y);\n}\n',
    'const_value': 'int main(void)\n{\n    const int x = 1;\n    int y = x++;\n    return y;\n}\n',
    "const": "int main(void)\n{\n    const int x = 1;\n    x = 2;\n    return 0;\n}\n",
    "const_step": "int main(void)\n{\n    const int x = 1;\n    x++;\n    return 0;\n}\n",
    "const_element": "int main(void)\n{\n    const int a[2] = {1, 2};\n    a[1] = 2;\n    return 0;\n}\n",
    "const_passed": "void f(const int *a)\n{\n    a[0] = 1;\n}\n\nint main(void)\n{\n    return 0;\n}\n",
    "encoding": "// coding: x\nint main(void)\n{\n    return 0;\n}\n"}

# whole sources of C with variables outside the functions
C_FILES = {
    "builtin_both": "#include <stdlib.h>\n\nint main(void)\n{\n    int x = 4;\n    if (x < 3)\n        __builtin_abort(); // of GNU\n    if (x < 2)\n        abort(); // of C\n    exit(x);\n}\n",
    "inline": "#include <stdio.h>\n\nextern inline int f(int x)\n{\n    return x + 1;\n}\n\nstatic inline int g(int x)\n{\n    return f(x);\n}\n\nint main(void)\n{\n    printf(\"%d\\n\", g(1));\n    return 0;\n}\n",
    'builtin_abort': '#include <stdio.h>\n\nint main(void)\n{\n    int x = 3;\n    if (x != 3)\n        __builtin_abort ();\n    for (int i = 0; i < 2; i++)\n        if (i > 5) __builtin_abort();\n    printf("%d\\n", x);\n    return 0;\n}\n',
    'builtin_abort_runs': 'int main(void)\n{\n    __builtin_abort ();\n}\n',
    'builtin_exit': '#include <stdio.h>\n\nint main(void)\n{\n    printf("%d\\n", 1);\n    __builtin_exit (2 + 1);\n}\n',
    'file_change': '#include <stdio.h>\n\nint x = 5;\n\nvoid f(void)\n{\n    x = x + 1;\n}\n\nint main(void)\n{\n    f(); f(); printf("%d\\n", x); x = 1; f(); printf("%d\\n", x);\n    return 0;\n}\n',
    'file_zero': '#include <stdio.h>\n\nint x;\nunsigned u, v = 3;\nint a[4];\n\nint main(void)\n{\n    printf("%d\\n", x + a[3]); printf("%u\\n", u + v);\n    return 0;\n}\n',
    'file_words': '#include <stdio.h>\n\nstatic int x = -5; // beside\n/* before */\nstatic const unsigned u = 7u;\nconst int t[3] = {1, 2, 3};\n\n// the function\nint f(int i)\n{\n    return t[i] + x;\n}\n\nint main(void)\n{\n    printf("%d\\n", f(2)); printf("%u\\n", u);\n    return 0;\n}\n',
    'file_no_function': '#include <stdio.h>\n\nint x = 2;\nint a[2] = {7, 8};\n\nint main(void)\n{\n    int y = x; x = 4; a[1] = x; printf("%d\\n", x + y + a[0] + a[1]);\n    return 0;\n}\n',
    'file_array': '#include <stdio.h>\n\nint a[3][2];\nint n;\n\nvoid put(int i, int v)\n{\n    a[i][1] = v;\n    n++;\n}\n\nint sum(void)\n{\n    int s = 0;\n    for (int i = 0; i < 3; i++)\n        s += a[i][1];\n    return s;\n}\n\nint main(void)\n{\n    put(0, 5); put(2, 6); printf("%d\\n", sum()); printf("%d\\n", n);\n    return 0;\n}\n',
    'file_recursion': '#include <stdio.h>\n\nint deepest;\n\nint down(int n)\n{\n    if (n > deepest)\n        deepest = n;\n    return n >= 3000 ? 0 : down(n + 1);\n}\n\nint main(void)\n{\n    printf("%d\\n", down(0)); printf("%d\\n", deepest);\n    return 0;\n}\n',
    'file_bound': '#include <stdio.h>\n\nint n = 6;\n\nvoid less(void)\n{\n    n--;\n}\n\nint main(void)\n{\n    for (int i = 0; i < n; i++) { less(); printf("%d\\n", i); }\n    return 0;\n}\n',
    'file_between': '#include <stdio.h>\n\nint x = 1;\n\nint f(void)\n{\n    return x;\n}\n\nint y = 2;\n\nint g(void)\n{\n    return f() + y;\n}\n\nint main(void)\n{\n    printf("%d\\n", g());\n    return 0;\n}\n',
    'file_value': '#include <stdio.h>\n\nint x = 1;\n\nint next(void)\n{\n    return x++;\n}\n\nint main(void)\n{\n    int a = next(); int b = next(); printf("%d\\n", a); printf("%d\\n", b); printf("%d\\n", x);\n    return 0;\n}\n',
    'file_again': '#include <stdio.h>\n\nint x;\nint x;\n\nint main(void)\n{\n    printf("%d\\n", x);\n    return 0;\n}\n',
}

# a source in the flavor that takes an expression from left to right, and the same source with that order written out
C_LEFT = {
    'add': ('#include <stdio.h>\n\nint x = 1;\n\nint f(void)\n{\n    x = x * 3 + 7;\n    return x % 5;\n}\n\nint g(void)\n{\n    return x;\n}\n\nint h(int a, int b)\n{\n    return a * 10 - b;\n}\n\nint main(void)\n{\n    int y = 0;\n    int z = 4;\n    y = x + f();\n    printf("%d\\n", y);\n    printf("%d\\n", x);\n    printf("%d\\n", z);\n    return 0;\n}\n', '#include <stdio.h>\n\nint x = 1;\n\nint f(void)\n{\n    x = x * 3 + 7;\n    return x % 5;\n}\n\nint g(void)\n{\n    return x;\n}\n\nint h(int a, int b)\n{\n    return a * 10 - b;\n}\n\nint main(void)\n{\n    int y = 0;\n    int z = 4;\n    int p = x; y = p + f();\n    printf("%d\\n", y);\n    printf("%d\\n", x);\n    printf("%d\\n", z);\n    return 0;\n}\n'),
    'calls': ('#include <stdio.h>\n\nint x = 1;\n\nint f(void)\n{\n    x = x * 3 + 7;\n    return x % 5;\n}\n\nint g(void)\n{\n    return x;\n}\n\nint h(int a, int b)\n{\n    return a * 10 - b;\n}\n\nint main(void)\n{\n    int y = 0;\n    int z = 4;\n    y = g() + f();\n    printf("%d\\n", y);\n    printf("%d\\n", x);\n    printf("%d\\n", z);\n    return 0;\n}\n', '#include <stdio.h>\n\nint x = 1;\n\nint f(void)\n{\n    x = x * 3 + 7;\n    return x % 5;\n}\n\nint g(void)\n{\n    return x;\n}\n\nint h(int a, int b)\n{\n    return a * 10 - b;\n}\n\nint main(void)\n{\n    int y = 0;\n    int z = 4;\n    int p = g(); y = p + f();\n    printf("%d\\n", y);\n    printf("%d\\n", x);\n    printf("%d\\n", z);\n    return 0;\n}\n'),
    'calls_other': ('#include <stdio.h>\n\nint x = 1;\n\nint f(void)\n{\n    x = x * 3 + 7;\n    return x % 5;\n}\n\nint g(void)\n{\n    return x;\n}\n\nint h(int a, int b)\n{\n    return a * 10 - b;\n}\n\nint main(void)\n{\n    int y = 0;\n    int z = 4;\n    y = f() - g();\n    printf("%d\\n", y);\n    printf("%d\\n", x);\n    printf("%d\\n", z);\n    return 0;\n}\n', '#include <stdio.h>\n\nint x = 1;\n\nint f(void)\n{\n    x = x * 3 + 7;\n    return x % 5;\n}\n\nint g(void)\n{\n    return x;\n}\n\nint h(int a, int b)\n{\n    return a * 10 - b;\n}\n\nint main(void)\n{\n    int y = 0;\n    int z = 4;\n    int p = f(); y = p - g();\n    printf("%d\\n", y);\n    printf("%d\\n", x);\n    printf("%d\\n", z);\n    return 0;\n}\n'),
    'op': ('#include <stdio.h>\n\nint x = 1;\n\nint f(void)\n{\n    x = x * 3 + 7;\n    return x % 5;\n}\n\nint g(void)\n{\n    return x;\n}\n\nint h(int a, int b)\n{\n    return a * 10 - b;\n}\n\nint main(void)\n{\n    int y = 0;\n    int z = 4;\n    x += f();\n    printf("%d\\n", y);\n    printf("%d\\n", x);\n    printf("%d\\n", z);\n    return 0;\n}\n', '#include <stdio.h>\n\nint x = 1;\n\nint f(void)\n{\n    x = x * 3 + 7;\n    return x % 5;\n}\n\nint g(void)\n{\n    return x;\n}\n\nint h(int a, int b)\n{\n    return a * 10 - b;\n}\n\nint main(void)\n{\n    int y = 0;\n    int z = 4;\n    int p = x; x = p + f();\n    printf("%d\\n", y);\n    printf("%d\\n", x);\n    printf("%d\\n", z);\n    return 0;\n}\n'),
    'step': ('#include <stdio.h>\n\nint x = 1;\n\nint f(void)\n{\n    x = x * 3 + 7;\n    return x % 5;\n}\n\nint g(void)\n{\n    return x;\n}\n\nint h(int a, int b)\n{\n    return a * 10 - b;\n}\n\nint main(void)\n{\n    int y = 0;\n    int z = 4;\n    y = z++ + z;\n    printf("%d\\n", y);\n    printf("%d\\n", x);\n    printf("%d\\n", z);\n    return 0;\n}\n', '#include <stdio.h>\n\nint x = 1;\n\nint f(void)\n{\n    x = x * 3 + 7;\n    return x % 5;\n}\n\nint g(void)\n{\n    return x;\n}\n\nint h(int a, int b)\n{\n    return a * 10 - b;\n}\n\nint main(void)\n{\n    int y = 0;\n    int z = 4;\n    int p = z; z = z + 1; y = p + z;\n    printf("%d\\n", y);\n    printf("%d\\n", x);\n    printf("%d\\n", z);\n    return 0;\n}\n'),
    'steps': ('#include <stdio.h>\n\nint x = 1;\n\nint f(void)\n{\n    x = x * 3 + 7;\n    return x % 5;\n}\n\nint g(void)\n{\n    return x;\n}\n\nint h(int a, int b)\n{\n    return a * 10 - b;\n}\n\nint main(void)\n{\n    int y = 0;\n    int z = 4;\n    y = z++ - z++;\n    printf("%d\\n", y);\n    printf("%d\\n", x);\n    printf("%d\\n", z);\n    return 0;\n}\n', '#include <stdio.h>\n\nint x = 1;\n\nint f(void)\n{\n    x = x * 3 + 7;\n    return x % 5;\n}\n\nint g(void)\n{\n    return x;\n}\n\nint h(int a, int b)\n{\n    return a * 10 - b;\n}\n\nint main(void)\n{\n    int y = 0;\n    int z = 4;\n    int p = z; z = z + 1; int q = z; z = z + 1; y = p - q;\n    printf("%d\\n", y);\n    printf("%d\\n", x);\n    printf("%d\\n", z);\n    return 0;\n}\n'),
    'arguments': ('#include <stdio.h>\n\nint x = 1;\n\nint f(void)\n{\n    x = x * 3 + 7;\n    return x % 5;\n}\n\nint g(void)\n{\n    return x;\n}\n\nint h(int a, int b)\n{\n    return a * 10 - b;\n}\n\nint main(void)\n{\n    int y = 0;\n    int z = 4;\n    y = h(z++, z);\n    printf("%d\\n", y);\n    printf("%d\\n", x);\n    printf("%d\\n", z);\n    return 0;\n}\n', '#include <stdio.h>\n\nint x = 1;\n\nint f(void)\n{\n    x = x * 3 + 7;\n    return x % 5;\n}\n\nint g(void)\n{\n    return x;\n}\n\nint h(int a, int b)\n{\n    return a * 10 - b;\n}\n\nint main(void)\n{\n    int y = 0;\n    int z = 4;\n    int p = z; z = z + 1; y = h(p, z);\n    printf("%d\\n", y);\n    printf("%d\\n", x);\n    printf("%d\\n", z);\n    return 0;\n}\n'),
    'step_call': ('#include <stdio.h>\n\nint x = 1;\n\nint f(void)\n{\n    x = x * 3 + 7;\n    return x % 5;\n}\n\nint g(void)\n{\n    return x;\n}\n\nint h(int a, int b)\n{\n    return a * 10 - b;\n}\n\nint main(void)\n{\n    int y = 0;\n    int z = 4;\n    y = x++ + g();\n    printf("%d\\n", y);\n    printf("%d\\n", x);\n    printf("%d\\n", z);\n    return 0;\n}\n', '#include <stdio.h>\n\nint x = 1;\n\nint f(void)\n{\n    x = x * 3 + 7;\n    return x % 5;\n}\n\nint g(void)\n{\n    return x;\n}\n\nint h(int a, int b)\n{\n    return a * 10 - b;\n}\n\nint main(void)\n{\n    int y = 0;\n    int z = 4;\n    int p = x; x = x + 1; y = p + g();\n    printf("%d\\n", y);\n    printf("%d\\n", x);\n    printf("%d\\n", z);\n    return 0;\n}\n'),
    'three': ('#include <stdio.h>\n\nint x = 1;\n\nint f(void)\n{\n    x = x * 3 + 7;\n    return x % 5;\n}\n\nint g(void)\n{\n    return x;\n}\n\nint h(int a, int b)\n{\n    return a * 10 - b;\n}\n\nint main(void)\n{\n    int y = 0;\n    int z = 4;\n    y = x * 2 + f() * x;\n    printf("%d\\n", y);\n    printf("%d\\n", x);\n    printf("%d\\n", z);\n    return 0;\n}\n', '#include <stdio.h>\n\nint x = 1;\n\nint f(void)\n{\n    x = x * 3 + 7;\n    return x % 5;\n}\n\nint g(void)\n{\n    return x;\n}\n\nint h(int a, int b)\n{\n    return a * 10 - b;\n}\n\nint main(void)\n{\n    int y = 0;\n    int z = 4;\n    int p = x * 2; int q = f(); y = p + q * x;\n    printf("%d\\n", y);\n    printf("%d\\n", x);\n    printf("%d\\n", z);\n    return 0;\n}\n'),
    'test': ('#include <stdio.h>\n\nint x = 1;\n\nint f(void)\n{\n    x = x * 3 + 7;\n    return x % 5;\n}\n\nint g(void)\n{\n    return x;\n}\n\nint h(int a, int b)\n{\n    return a * 10 - b;\n}\n\nint main(void)\n{\n    int y = 0;\n    int z = 4;\n    if (x == f()) y = 5; else y = 6;\n    printf("%d\\n", y);\n    printf("%d\\n", x);\n    printf("%d\\n", z);\n    return 0;\n}\n', '#include <stdio.h>\n\nint x = 1;\n\nint f(void)\n{\n    x = x * 3 + 7;\n    return x % 5;\n}\n\nint g(void)\n{\n    return x;\n}\n\nint h(int a, int b)\n{\n    return a * 10 - b;\n}\n\nint main(void)\n{\n    int y = 0;\n    int z = 4;\n    int p = x; int q = f(); if (p == q) y = 5; else y = 6;\n    printf("%d\\n", y);\n    printf("%d\\n", x);\n    printf("%d\\n", z);\n    return 0;\n}\n'),
}
# sources in the flavor whose signed sums wrap
C_WRAPS = {
    'add': '/* { dg-options "-fwrapv" } */\n#include <stdio.h>\n\nint id(int x)\n{\n    return x;\n}\n\nint main(void)\n{\n    int a = id(2147483647); int b = a + 1; printf("%d\\n", b);\n    return 0;\n}\n',
    'sub': '/* { dg-options "-fwrapv" } */\n#include <stdio.h>\n\nint id(int x)\n{\n    return x;\n}\n\nint main(void)\n{\n    int a = id(-2147483647); printf("%d\\n", a - 5);\n    return 0;\n}\n',
    'mul': '/* { dg-options "-fwrapv" } */\n#include <stdio.h>\n\nint id(int x)\n{\n    return x;\n}\n\nint main(void)\n{\n    int a = id(65537); printf("%d\\n", a * a * a);\n    return 0;\n}\n',
    'neg': '/* { dg-options "-fwrapv" } */\n#include <stdio.h>\n\nint id(int x)\n{\n    return x;\n}\n\nint main(void)\n{\n    int a = id(-2147483647) - 1; printf("%d\\n", -a);\n    return 0;\n}\n',
    'op': '/* { dg-options "-fwrapv" } */\n#include <stdio.h>\n\nint id(int x)\n{\n    return x;\n}\n\nint main(void)\n{\n    int a = id(2147483647); a += 7; printf("%d\\n", a); a -= -9; a *= 3; printf("%d\\n", a);\n    return 0;\n}\n',
    'step': '/* { dg-options "-fwrapv" } */\n#include <stdio.h>\n\nint id(int x)\n{\n    return x;\n}\n\nint main(void)\n{\n    int a = id(2147483647); a++; printf("%d\\n", a); --a; printf("%d\\n", a);\n    return 0;\n}\n',
    'step_value': '/* { dg-options "-fwrapv" } */\n#include <stdio.h>\n\nint id(int x)\n{\n    return x;\n}\n\nint main(void)\n{\n    int a = id(2147483647); int b = ++a; printf("%d\\n", b);\n    return 0;\n}\n',
    'loop': '/* { dg-options "-fwrapv" } */\n#include <stdio.h>\n\nint id(int x)\n{\n    return x;\n}\n\nint main(void)\n{\n    int s = 1; for (int i = 0; i < 40; i++) s = s * 31 + i; printf("%d\\n", s);\n    return 0;\n}\n',
    'test': '/* { dg-options "-fwrapv" } */\n#include <stdio.h>\n\nint id(int x)\n{\n    return x;\n}\n\nint main(void)\n{\n    int a = id(2147483647); if (a + 1 < a) printf("%d\\n", 1); else printf("%d\\n", 0);\n    return 0;\n}\n',
    'constants': '/* { dg-options "-fwrapv" } */\n#include <stdio.h>\n\nint id(int x)\n{\n    return x;\n}\n\nint main(void)\n{\n    int a = 2147483647 + 1; printf("%d\\n", a + 0);\n    return 0;\n}\n',
}
# the flavor does not say what a quotient past its type is
C_WRAP_STOP = '/* { dg-options "-fwrapv" } */\n#include <stdio.h>\n\nint id(int x)\n{\n    return x;\n}\n\nint main(void)\n{\n    int a = id(-2147483647) - 1; printf("%d\\n", 1); printf("%d\\n", a / id(-1));\n    return 0;\n}\n'


def stops():
    """Each step that C gives no value, and beside it the last steps that have one. A program of Python with a stop of its
    own must be a question."""
    head = ("#include <stdio.h>\n#include <string.h>\n\nint id(int x)\n{\n    return x;\n}\n\nint first(int *a, int i)\n{\n    return a[i];\n}\n\n"
            "int main(void)\n{\n    printf(\"%%d\\n\", 1);\n    %s\n    return 0;\n}\n")
    for name, body in VALUE.items():
        yield "stops_some_" + name, "c", head % body
    # each step that C leaves open has a row in the dirty table, with a program that comes to it
    _, rows = harness_lng.tsv_rows(os.path.join(harness_lng.TABLES, "c_dirty.tsv"))
    for number, row in enumerate(row for row in rows if row["step"]):
        name = "stops_%s_%s_%d" % ({"stop": "none", "ask": "asked"}[row["answer"]], row["step"], number)
        yield name, "c", row["probe"] + "\n" if "int main(" in row["probe"] else head % row["probe"]
    for name, (body, _) in C_LEFT.items():
        yield "stops_some_left_" + name, "c", body
        yield "stops_asked_left_%s_plain" % name, "c", body
    for name, body in C_WRAPS.items():
        yield "stops_some_wrap_" + name, "c", body
    yield "stops_none_wrap_quotient", "c", C_WRAP_STOP
    for name, body in C_FILES.items():
        yield "stops_some_" + name, "c", body
    for name, body in C_ASKED.items():
        yield "stops_asked_c_" + name, "c", body
    for group, cases in (("asked", PYTHON_STOPS), ("goes", PYTHON_GOES)):
        for name, body in cases.items():
            yield "stops_%s_%s" % (group, name), "python", body


def fuzzedge(count, seed):
    """Random programs of C close to each step that has no value. Many of them reach one, and the others do not. Each step
    shows its value, so that a stop at the wrong step shows too. It also shows each element that it reads before it reads it.
    A read of one with no value then reaches the outputs of C."""
    for at in range(count):
        dice = random.Random("edge %d %d" % (seed, at))
        near = lambda: dice.choice([2147483647, 2147483646, -2147483647, 1073741823, 1073741824, 65535, 65536, 46340, 46341, -46341, 1, 2, -1, -2, 0, 3, 31, 7])
        size = dice.randrange(2, 5)
        lines = ["    int a = %d, b = %d, c = %d;" % (near(), near(), dice.randrange(-3, 9)), "    unsigned u = %du;" % dice.choice(EDGES),
                 "    int k = %d;" % dice.randrange(size), "    int n = %d;" % dice.choice([1, 2, 3, 3, 4, 5, 0, -1] if dice.random() < 0.3 else [2, 3, 4]),
                 "    int late;", "    int part[%d];" % size, "    int full[2][%d] = {{%d}, {%d, %d}};" % (size, near(), near(), near()), "    int open[n];",
                 "    for (int i = 0; i < %d; i++)" % dice.choice([size, size - 1]), "        part[i] = i * %d;" % near(),
                 "    for (int i = 0; i < n; i++)", "        open[i] = i;",
                 "    if (%s)" % dice.choice(["a > 0", "b > 0", "c > 0", "u > 5u"]), "        late = c;"]
        index = lambda: dice.choice(["k", "k", "0", "1", "c", "k + 1", "%d - 1" % size])
        read = []

        def signed():
            side = dice.choice(["a", "b", "c", "full[%s][%s]" % (dice.choice(["0", "1"]), index()), "part[%s]" % index(), str(near()), "c"])
            read.extend([side] if "[" in side else [])
            return side

        for step in range(dice.randrange(6, 14)):
            pick, start = dice.random(), len(lines)
            read.clear()
            if pick < 0.30:
                lines.append("    %s = %s %s %s;" % (dice.choice("abc"), signed(), dice.choice(["+", "-", "*", "/", "%"]), signed()))
            elif pick < 0.38:
                lines.append("    %s %s %s;" % (dice.choice("abc"), dice.choice(["+=", "-="]), signed()))
            elif pick < 0.46:
                lines.append("    a = %s %s %s;" % (dice.choice(["c", "k", "b", "1"]), dice.choice(["<<", ">>"]), dice.choice(["c", "k", "31", "30", "k + 28"])))
            elif pick < 0.54:
                lines.append("    u = u %s %s;" % (dice.choice(["<<", ">>"]), dice.choice(["c", "k", "(u & 31)", "(k + 29)", "(b & 63)"])))
            elif pick < 0.60:
                lines.append("    b = -%s;" % dice.choice(["a", "b", "c"]))
            elif pick < 0.70:
                lines.append("    full[%s][%s] = %s;" % (dice.choice(["0", "1", "k %% 2" .replace("%%", "%")]), index(), signed()))
            elif pick < 0.76:
                lines.append("    part[%s] = %s;" % (index(), signed()))
            elif pick < 0.80:
                lines.append('    printf("%d\\n", late);')
            elif pick < 0.86:
                lines.append('    printf("%%d\\n", open[%s]);' % index())
            elif pick < 0.93:
                lines.append("    a = (int)((unsigned)a %s (unsigned)%s);" % (dice.choice("+-*"), signed()))
            else:
                lines.append("    c = c %s;" % dice.choice(["% 5", "+ 1", "/ 2"]))
            lines[start:start] = ['    printf("%%d\\n", %s);' % side for side in read]
            lines.append('    printf("%%d\\n", %s);' % dice.choice(["a", "b", "c", "(int)(u >> 1)", signed()]))
        yield "fuzzedge_%d_%d" % (seed, at), "c", "#include <stdio.h>\n\nint main(void)\n{\n" + "\n".join(lines) + "\n    return 0;\n}\n"


# what a comment can hold that a reader or a writer can take for code
REMARKS = ["the sum so far", "/* open", "/ *", "\\\\ in it", "x = 1; y = 2;", 'a "text" in quotes', "it's here", "#include <x.h>", "end }", "{", "ctypes.c_int32(x).value", "%d \\n",
           "yield from ()", "two  blanks", "gr\u00f6\u00dfer", "import os", "if (x) {", "else:", "return 0;", "// again", "# again", "*", "int32_t *p = 0;", "\"\"\"",
           "TODO: why 7?", "-----", "???"]


# The words that break a translation between 32 places and 64: the ends of each type, and the first whole number that no float has
WIDE_EDGES = [0, 1, 2, 3, 7, 31, 32, 33, 63, 64, 0x7fffffff, 0x80000000, 0xffffffff, 0x100000000, 0x100000001, (1 << 53) + 1,
              (1 << 62) + 1, (1 << 63) - 1, 1 << 63, (1 << 63) + 1, (1 << 64) - (1 << 53) - 1, (1 << 64) - 2, (1 << 64) - 1]
# each type of C with its places, 1 where it has a sign, and the two forms of its output
WIDE_TYPES = {"uint32_t": (32, False, 'printf("%%u\\n", %s);'), "int32_t": (32, True, 'printf("%%d\\n", %s);'),
              "uint64_t": (64, False, 'printf("%%llu\\n", (unsigned long long)(%s));'), "int64_t": (64, True, 'printf("%%lld\\n", (long long)(%s));')}


def fuzzwide(count, seed):
    """Random programs of C whose expressions mix words of 32 places and of 64, with a sign and with none. C takes the two
    sides of an operator to one type (C11 6.3.1.8), and a program that takes them to another one gives other outputs. In one
    program of eight, no guard is on the signed operators, and it can come to a step with no value."""
    for at in range(count):
        dice = random.Random("wide %d %d" % (seed, at))
        guarded = dice.random() >= 0.125
        names = {t: ["%s%d" % (short, n) for n in range(2)] for t, short in zip(WIDE_TYPES, "uswl")}
        functions, lines = [], []

        def number(kind):
            places, sign, _ = WIDE_TYPES[kind]
            word = dice.choice(WIDE_EDGES + [dice.getrandbits(places)]) & ((1 << places) - 1)
            if not sign:
                return "%d%s" % (word, "u" if places == 32 else "ull")
            value = word - (1 << places) if word >> (places - 1) else word
            if value == -(1 << (places - 1)):
                return "(-%d%s - 1)" % (-value - 1, "" if places == 32 else "ll")
            return ("(%d%s)" if value < 0 else "%d%s") % (value, "" if places == 32 else "ll")

        def kinds():
            return dice.choice(list(WIDE_TYPES))

        def leaf(scope, kind):
            return dice.choice(scope[kind]) if scope[kind] and dice.random() < 0.75 else number(kind)

        def side(scope, depth, kind=None):
            """An expression with its type of C, in parentheses where it needs them."""
            kind = kind or kinds()
            pick = dice.random()
            if depth <= 0 or pick < 0.35:
                return leaf(scope, kind), kind
            if pick < 0.50:
                return "(%s)(%s)" % (kind, made(scope, depth - 1)[0]), kind
            if pick < 0.58 and functions:
                f = dice.choice(functions)
                return "%s(%s)" % (f["name"], ", ".join(made(scope, depth - 1)[0] for _ in f["types"])), f["answer"]
            if pick < 0.64:
                return "(%s)" % test(scope, depth - 1), "int32_t"
            if pick < 0.70:
                (a, one_), (b, other) = side(scope, depth - 1), side(scope, depth - 1)
                return "(%s ? %s : %s)" % (test(scope, depth - 1), a, b), common(one_, other)
            if pick < 0.76:
                a, kind = side(scope, depth - 1)
                return "(~%s)" % a, kind
            a, kind = made(scope, depth - 1)
            return "(%s)" % a, kind

        def common(a, b):
            order = ["int32_t", "uint32_t", "int64_t", "uint64_t"]
            return max(a, b, key=order.index)

        def made(scope, depth):
            """An operator on two sides, with the type that C gives it."""
            (a, one_), (b, other) = side(scope, depth), side(scope, depth)
            kind = common(one_, other)
            op = dice.choice(["+", "-", "*", "&", "|", "^", "/", "%", "<<", ">>"])
            places, sign, _ = WIDE_TYPES[one_ if op in ("<<", ">>") else kind]
            if op in ("<<", ">>"):
                # a count of any type, below the places of the first side
                count_ = str(dice.choice([0, 1, 31, 32, 33, 63]) % places) if dice.random() < 0.5 else "(%s & %d)" % (b, places - 1)
                if op == "<<" and sign and guarded:
                    return "(%s & 255) << (%s & 15)" % (a, b), one_
                return "%s %s %s" % (a, op, count_), one_
            if op in ("/", "%"):
                return ("%s %s (%s & 1023 | 1)" if guarded or dice.random() < 0.6 else "%s %s %s") % (a, op, b), kind
            if op in "+-*" and sign and guarded:
                small = "(%s %% 30011)" if places == 32 else "(%s %% 2000000011)"
                return "%s %s %s" % (small % a, op, small % b), "int64_t" if places == 64 else kind
            return "%s %s %s" % (a, op, b), kind

        def test(scope, depth):
            a, b = side(scope, depth)[0], side(scope, depth)[0]
            pick = dice.random()
            if pick < 0.7 or depth <= 0:
                return "%s %s %s" % (a, dice.choice(["<", "<=", ">", ">=", "==", "!="]), b)
            return "!%s" % a if pick < 0.8 else "%s %s %s" % (a, dice.choice(["&&", "||"]), b)

        def block(scope, margin, answer, turns):
            for _ in range(turns):
                pick = dice.random()
                kind = kinds()
                x = dice.choice(scope[kind])
                if pick < 0.45:
                    lines.append("%s%s = %s;" % (margin, x, made(scope, 2)[0]))
                elif pick < 0.65:
                    op = dice.choice("&|^/%" if WIDE_TYPES[kind][1] and guarded else "+-*&|^/%")
                    lines.append("%s%s %s= %s;" % (margin, x, op, side(scope, 1)[0] if op not in "/%" else "(%s & 1023 | 1)" % side(scope, 1)[0]))
                elif pick < 0.78 and len(margin) < 9:
                    lines.append("%sif (%s) {" % (margin, test(scope, 2)))
                    block(scope, margin + "    ", answer, 2)
                    lines.append("%s}" % margin)
                elif not answer:
                    value, kind = made(scope, 2)
                    lines.append(margin + WIDE_TYPES[kind][2] % value)

        for n in range(dice.randrange(3)):
            types = [kinds() for _ in range(dice.randrange(1, 4))]
            scope = {t: [] for t in WIDE_TYPES}
            for place, t in enumerate(types):
                scope[t].append("p%d" % place)
            answer = kinds()
            lines.append("%s f%d(%s)\n{" % (answer, n, ", ".join("%s p%d" % (t, place) for place, t in enumerate(types))))
            for t in WIDE_TYPES:
                lines.append("    %s v%s = %s;" % (t, t[0] + t[-4:-2], number(t)))
                scope[t] = scope[t] + ["v%s" % (t[0] + t[-4:-2])]
            block(scope, "    ", True, 3)
            lines.append("    return %s;\n}\n" % made(scope, 2)[0])
            functions.append({"name": "f%d" % n, "types": types, "answer": answer})
        lines.append("int main(void)\n{")
        for t in WIDE_TYPES:
            for x in names[t]:
                lines.append("    %s %s = %s;" % (t, x, number(t)))
        block(names, "    ", False, 12)
        for t in WIDE_TYPES:
            for x in names[t]:
                lines.append("    " + WIDE_TYPES[t][2] % x)
        yield "fuzzwide_%d_%d" % (seed, at), "c", "#include <stdint.h>\n#include <stdio.h>\n\n" + "\n".join(lines) + "\n    return 0;\n}\n"


def fuzznote(count, seed):
    """Random programs of C with comments in each kind of place, and with the words of a declaration that change no output. C
    allows a comment between any two tokens, and what stands in one is any text with no end of a comment."""
    makers = [fuzzint(count, seed), fuzzarray(count, seed)]
    for at in range(count):
        _, _, body = next(makers[at % 2])
        dice = random.Random("note %d %d" % (seed, at))
        said = lambda: dice.choice(REMARKS) + dice.choice(["", " %d" % dice.randrange(99)])
        lines = []
        if dice.random() < 0.5:
            lines += dice.choice([["/*", " * " + said(), " *", " * " + said(), " */"], ["// " + said(), "//" + said()], ["/* %s */" % said()],
                                  ["/** " + said(), "\t  " + said() + "  ", "", "**/"], ["/**/"], ["/*/ " + said() + " /*/"], ["//"]])
            lines += [""] * dice.randrange(2)
        for line in body.split("\n"):
            margin = line[:len(line) - len(line.lstrip())]
            if re.match(r"(int|unsigned|void) \w+\((?!void)", line):
                line = dice.choice(["", "static ", "static inline "]) + line
            line = re.sub(r"\bint a\[\], int n", dice.choice(["const int a[], const int n", "const int a[], int n", "int a[], int n"]), line)
            if re.match(r"    (int|unsigned) [stu] = ", line) and dice.random() < 0.5:
                line = "    register " + line.strip()
            if line.strip() and dice.random() < 0.15:
                lines.append(margin + dice.choice(["// %s", "/* %s */", "//%s", "/*%s*/", "///  %s  "]) % said())
            if line.strip() and dice.random() < 0.04:
                lines += [margin + "/* " + said(), margin + "   " + said() + " */"]
            if " = " in line and "(" in line and "for" not in line and dice.random() < 0.1:
                line = line.replace("(", dice.choice(["( /* %s */ ", "(/*%s*/"]) % said(), 1)
            if line.strip() and dice.random() < 0.15:
                line += dice.choice(["  // %s", " /* %s */", "//%s", "/*%s*/", " /* %s\n\t   more */", " /**/ /* %s */"]) % said()
            lines.append(line)
            if re.match(r"\s+(s|a|b|c|k) [-+*]?= .*;", line) and dice.random() < 0.15:
                name = "fixed%d" % len(lines)
                lines.append("%s%s int %s = %d;" % (margin, dice.choice(["const", "const register"]), name, dice.randrange(-9, 99)))
                lines.append('%sprintf("%%d\\n", %s %% 7);' % (margin, name) if "void" not in body else "%s(void)%s;" % (margin, name))
                if lines[-1].endswith("(void)%s;" % name):
                    lines.pop()
        if dice.random() < 0.3:
            lines.append("// " + said())
        yield "fuzznote_%d_%d" % (seed, at), "c", "\n".join(lines) + "\n"


COMMENTS = re.compile(r'"(?:\\.|[^"\\\n])*"|\'(?:\\.|[^\'\\\n])*\'|//[^\n]*|/\*.*?\*/', re.S)


# the sign at each end of a comment of Python that takes more lines
QUOTES = '"' * 3


def remarks(path):
    """Each comment of a source, whole and as C has it. The tokenizer of Python reads those of Python."""
    text = path.read_text(encoding="utf-8", errors="replace")
    if path.suffix == ".c":
        return collections.Counter(one_ for one_ in COMMENTS.findall(text) if one_[0] == "/")
    found, open_, before = [], None, tokenize.NEWLINE
    for token in tokenize.generate_tokens(io.StringIO(text).readline):
        start, before = before in (tokenize.NEWLINE, tokenize.INDENT, tokenize.DEDENT), before if token.type in (tokenize.NL, tokenize.COMMENT) else token.type
        # a statement that is a text between three quotes is a comment of more lines
        if start and token.type == tokenize.STRING and token.string[:3] == QUOTES and "C11 gives some steps no value" not in token.string:
            found.append("/*" + token.string[3:-3] + "*/")
        if token.type != tokenize.COMMENT:
            continue
        # the tokenizer takes the blanks at the end of a comment off
        said = token.line[token.start[1] + 1:].rstrip("\n")
        if open_ is not None:
            # a line that only seems to close the comment has one more sign at its end
            open_ = re.sub("(%s)((?: #)*) #$" % QUOTES, r"\1\2", open_) + "\n" + said
        elif said.startswith(" " + QUOTES):
            open_ = said[4:]
        else:
            found.append("//" + (said[2:] if said.startswith(" #") else said))
            continue
        if open_.endswith(QUOTES):
            found.append("/*" + open_[:-3] + "*/")
            open_ = None
    return collections.Counter(found + ([open_] if open_ is not None else []))


def forms(path):
    """How often each form of GNU stands in a source of C, with no comment and no text."""
    return collections.Counter(re.findall(r"\b__builtin_(?:abort|exit)\b", COMMENTS.sub(" ", path.read_text(encoding="utf-8", errors="replace"))))


def loops(path):
    """How many loops of each kind a source of C has, with no comment and no text."""
    return collections.Counter(re.findall(r"\b(for|while)\s*\(", COMMENTS.sub(" ", path.read_text(encoding="utf-8", errors="replace"))))


def shapes(path):
    """How each array argument of a source of C stands there: with a star, with no size, or with one."""
    text = COMMENTS.sub(" ", path.read_text(encoding="utf-8", errors="replace"))
    heads = [re.sub(r"\s+", "", head) for name, head in re.findall(r"\b(\w+)\s*\(([^()]*(?:\(\s*\*\w+\)[^()]*)*)\)\s*\{", text)
             if name not in ("for", "while", "if", "switch")]
    found = [re.sub(r"\w+", "", re.sub(r"\[(\d+)\]", lambda m: "[" + "#" * int(m.group(1)) + "]", one)) for head in heads for one in head.split(",") if "*" in one or "[" in one]
    return collections.Counter(found)


def marks(path):
    """How often each word of a declaration stands in a source of C, with no comment and no text."""
    return collections.Counter(re.findall(r"\b(const|register|static|inline|extern)\b", COMMENTS.sub(" ", path.read_text(encoding="utf-8"))))


def fuzzfile(count, seed):
    """Random programs of C whose functions share variables: words, signed words and arrays, some with the words of a
    declaration. A statement holds one call at most, since C fixes no order of two."""
    for at in range(count):
        dice = random.Random("file %d %d" % (seed, at))
        shared = {"g%d" % n: dice.choice(["int", "unsigned"]) for n in range(dice.randrange(2, 5))}
        size = dice.randrange(2, 6)
        lines = ["#include <stdio.h>", ""]
        for x, kind in shared.items():
            first = dice.choice(["", " = %d" % dice.randrange(-9, 99) if kind == "int" else " = %du" % dice.choice(EDGES)])
            lines.append(dice.choice(["", "static ", "// before\n"]) + "%s %s%s;%s" % (kind, x, first, dice.choice(["", "  // beside"])))
        lines += [dice.choice(["int row[%d];" % size, "static int row[%d] = {4, 5};" % size]), "const int fixed = %d;" % dice.randrange(1, 9), ""]
        side = lambda names: dice.choice(names + ["fixed", str(dice.randrange(1, 20)), "row[%d]" % dice.randrange(size)])

        def change(margin, names):
            x = dice.choice(list(shared))
            value = "(%s %s %s) %% 1009" % (side(names), dice.choice("+-*"), side(names))
            return margin + dice.choice(["%s = %s;" % (x, value), "%s = %s %% 1009;" % (x, side(names)), "%s ^= %s;" % (x, side(names)) if shared[x] == "unsigned" else "%s = %s;" % (x, value),
                                         "row[%d] = %s;" % (dice.randrange(size), value)])

        functions = []
        for n in range(dice.randrange(2, 5)):
            names = list(shared) + ["p"]
            answer = dice.choice(["int", "void"])
            lines += ["%s f%d(int p)" % (answer, n), "{"]
            if dice.random() < 0.5:
                lines.append("    int own = %s;" % side(names))
                names.append("own")
            for _ in range(dice.randrange(1, 4)):
                lines.append(change("    ", names))
            if functions and dice.random() < 0.6:
                lines.append("    if (p > %d)" % dice.randrange(3))
                lines.append("        %s(p - 1);" % dice.choice(functions)[0])
            if answer == "int":
                lines.append("    return %s %% 1009;" % side(names))
            lines += ["}", ""]
            functions.append(("f%d" % n, answer))
        lines += ["int main(void)", "{", "    int y = 1;"]
        for _ in range(dice.randrange(4, 9)):
            name, answer = dice.choice(functions)
            pick = dice.random()
            if pick < 0.5:
                lines.append("    %s%s(%s %% 9);" % ("y = " if answer == "int" else "", name, dice.choice(["y", "3", "row[0]"])))
            elif pick < 0.7:
                lines.append("    for (int i = 0; i < 3; i++)\n        %s(i);" % name)
            else:
                lines.append(change("    ", list(shared) + ["y"]))
            for x, kind in shared.items():
                lines.append('    printf("%%%s\\n", %s);' % ("d" if kind == "int" else "u", x))
            lines.append('    printf("%d\\n", row[1] + y);')
        yield "fuzzfile_%d_%d" % (seed, at), "c", "\n".join(lines) + "\n    return 0;\n}\n"


def fuzzwrap(count, seed):
    """Random programs of C in the flavor whose signed sums wrap. Their sums, products and negations go past the type at will."""
    for at in range(count):
        dice = random.Random("wrap %d %d" % (seed, at))
        near = lambda: dice.choice([2147483647, -2147483647, 1073741824, 65536, 46341, -7, 3, 1, 0, 123456789])
        names = ["a", "b", "c"]
        side = lambda depth: dice.choice(names + [str(near())]) if depth <= 0 or dice.random() < 0.3 else dice.choice(
            ["(%s %s %s)" % (side(depth - 1), dice.choice("+-*"), side(depth - 1)), "(-%s)" % dice.choice(names), "(%s & 65535)" % side(depth - 1),
             "(int)((unsigned)%s * %du)" % (dice.choice(names), dice.choice(EDGES))])
        lines = ["    int a = %d, b = %d, c = %d;" % (near(), near(), near()), "    unsigned u = 5;"]
        for _ in range(dice.randrange(5, 12)):
            pick, x = dice.random(), dice.choice(names)
            lines.append("    " + ("%s = %s;" % (x, side(3)) if pick < 0.45 else "%s %s %s;" % (x, dice.choice(["+=", "-=", "*="]), side(1)) if pick < 0.6 else
                                   dice.choice(["%s++;", "--%s;"]) % x if pick < 0.7 else "u = u + %s;" % side(1) if pick < 0.8 else
                                   "for (int i = 0; i < 4; i++) %s = %s * 31 + i;" % (x, x) if pick < 0.9 else "if (%s + 1 < %s) %s = %s;" % (x, x, x, side(2))))
            lines.append('    printf("%%d\\n", %s);' % dice.choice(names + [side(1)]))
        yield "fuzzwrap_%d_%d" % (seed, at), "c", '/* { dg-options "-fwrapv" } */\n#include <stdio.h>\n\nint main(void)\n{\n' + "\n".join(lines) + '\n    printf("%u\\n", u);\n    return 0;\n}\n'


def fuzzstep(count, seed):
    """Random programs of C whose expressions change variables: steps before and after, and assignments as values. No
    expression reads a variable that another part of it changes, since C gives that no value."""
    for at in range(count):
        dice = random.Random("step %d %d" % (seed, at))
        types = {"a": "int", "b": "int", "c": "int", "u": "unsigned", "v": "unsigned"}
        lines = ["    int a = %d, b = %d, c = %d;" % tuple(dice.randrange(-9, 9) for _ in range(3)), "    unsigned u = %du, v = %du;" % (dice.choice(EDGES), dice.choice(EDGES)),
                 "    int t[8] = {3, 1, 4, 1, 5, 9, 2, 6};", "    int i = 0;"]

        def part(free, depth):
            """An expression that takes its variables out of `free`, so that no two parts share one."""
            pick = dice.random()
            if not free or pick < 0.15:
                return str(dice.randrange(1, 9))
            x = free.pop(dice.randrange(len(free)))
            if pick < 0.35:
                return x
            if pick < 0.55:
                return x + dice.choice(["++", "--"])
            if pick < 0.70:
                return "(" + dice.choice(["++", "--"]) + x + ")"
            if depth <= 0:
                return x
            if pick < 0.80:
                return "(%s %s %s)" % (x, dice.choice(["+=", "-=", "^=", "&="]), part(free, depth - 1))
            if pick < 0.90:
                return "(%s = %s %% 1009)" % (x, whole(free, depth - 1))
            return "(%s %s 0 %s %s : %s)" % (x, dice.choice("<>"), "?", part(free, depth - 1), part(free, depth - 1))

        def whole(free, depth):
            return "(" + " ".join([part(free, depth)] + ["%s %s" % (dice.choice(["+", "-", "^", "&", "<", "=="]), part(free, depth)) for _ in range(dice.randrange(1, 3))]) + ")"

        for step in range(dice.randrange(5, 11)):
            pick = dice.random()
            free = list(types)
            if pick < 0.45:
                x = free.pop(dice.randrange(len(free)))
                lines.append("    %s = %s %% 1009;" % (x, whole(free, 2)))
            elif pick < 0.60:
                lines.append("    if (%s %s %s)" % (whole(free[:2], 1), dice.choice(["&&", "||"]), whole(free[:3], 1)))
                lines.append("        c = c / 2;")
            elif pick < 0.72:
                lines.append("    t[i++ & 7] = %s %% 1009;" % whole(free, 1))
            elif pick < 0.84:
                lines += ["    c = %d;" % dice.randrange(1, 5), "    while (c--)", "        a = (a + %s) %% 1009;" % part(["b", "u"], 0)]
            else:
                lines.append('    printf("%%d\\n", t[%s & 7]);' % dice.choice(["i++", "--i", "i"]))
            for x, kind in types.items():
                lines.append('    printf("%%%s\\n", %s);' % ("d" if kind == "int" else "u", x))
                if kind == "int":
                    lines.append("    %s = %s %% 1009;" % (x, x))
        yield "fuzzstep_%d_%d" % (seed, at), "c", "#include <stdio.h>\n\nint main(void)\n{\n" + "\n".join(lines) + "\n    return 0;\n}\n"


SUFFIX = {"c": ".c", "python": ".py"}


def named(path):
    """The options that a test of GCC names for its compiler. They are the flavor of its author."""
    text = path.read_text(encoding="utf-8", errors="replace")
    return [flag for line in re.findall(r'dg-(?:additional-)?options "([^"]*)"', text) for flag in line.split() if flag in FLAVORS]


# each option of a compiler that is a flavor of C, and its table
FLAVORS = {"-fgnu89-inline": "gnu89", "-std=gnu89": "gnu89", "-fwrapv": "wrapv"}


def left_name(stem):
    """The case of C_LEFT that a program is, or None."""
    return stem[len("stops_some_left_"):] if stem.startswith("stops_some_left_") else None


def flavors(path, folder):
    """The names of the dirty tables of the author of a source of C."""
    said = sorted({FLAVORS[flag] for flag in named(path)}) if path.suffix == ".c" else []
    if folder.name != "torture":
        return said + (["gnu"] if "_builtin_" in path.name else ["left"] if left_name(path.stem) else [])
    return ["gnu"] + said


def untyped(path):
    """1 where a source leaves out the type of main, which C allowed before C99. A main with a type then ends with 0 where it
    has no return."""
    return re.search(r"(?:^|[;}])\s*main\s*\(", COMMENTS.sub(" ", re.sub(r"^\s*#.*", ";", path.read_text(encoding="utf-8", errors="replace"), flags=re.M))) is not None


def built(path, program, flags, compiler="gcc"):
    """1 where the compiler builds the source of C. An old source leaves out the type of main, and a source of TransCoder is C++."""
    old = untyped(path)
    return any(subprocess.run([compiler, *words, *named(path), "-w", *flags, "-o", str(program), str(path)], capture_output=True, text=True).returncode == 0
               for words in (["-std=gnu89" if old else "-std=gnu11"], ["-x", "c++"]))


def ran(command):
    """The end of a command, or None where it does not end in time."""
    try:
        return subprocess.run(command, capture_output=True, text=True, timeout=40)
    except subprocess.TimeoutExpired:
        return None


TRAPS = (3221225620, 3221225501, 3221225725, 3221225477, -8, -4, -5, -11)


# a run of C that stops loses what its buffer holds, and so these runs have no buffer
UNBUFFERED = """#include <stdio.h>

__attribute__((constructor)) static void unbuffered(void)
{
    setvbuf(stdout, NULL, _IONBF, 0);
}
"""


def trapped(path, folder, compiler="gcc"):
    """The outputs of a source of C before the step with no value that a compiler has a trap for. None where it reaches
    none."""
    # A busy system can fail to build or to start a program. A run that ends with a status of its own
    # shows that the source has no trap. Each other end runs again, with a file of a new name
    for attempt in range(4):
        program = folder / ("%s-trap-%s%d%s" % (path.stem, compiler, attempt, EXE))
        if not built(path, program, ["-O0", "-fsanitize=undefined", "-fsanitize-trap=all", "-include", str(folder / "unbuffered.h")], compiler):
            continue
        end = ran([str(program)])
        if end is not None and end.returncode in TRAPS:
            return end.stdout
        if end is None or 0 <= end.returncode < 256:
            return None
    return None


def unset(path, folder):
    """1 where a source of C reads a variable or an element with no value. gcc has no trap for it. Its runs then differ
    where gcc gives such places zeros and where it gives them another value. The value can also have no effect on the
    outputs, and there the warning of gcc is the witness."""
    seen = []
    for kind in ("zero", "pattern"):
        program = folder / (path.stem + "-" + kind + EXE)
        if not built(path, program, ["-O0", "-ftrivial-auto-var-init=" + kind]):
            return False
        end = ran([str(program)])
        seen.append(None if end is None else (end.stdout, end.returncode))
    if seen[0] != seen[1]:
        return True
    said = [subprocess.run(["gcc", "-std=gnu11", level, "-Wuninitialized", "-Wmaybe-uninitialized", "-c", "-o", os.devnull, str(path)],
                           capture_output=True, text=True).stderr for level in ("-O1", "-O2", "-O3")]
    return any("uninitialized" in one_ for one_ in said)


def folded(path):
    """1 where gcc works a step with no value out while it compiles, as it does with two constants. No trap is there in the
    run, and the warning of gcc is the witness."""
    said = subprocess.run(["gcc", "-std=gnu11", "-O0", "-c", "-o", os.devnull, str(path)], capture_output=True, text=True).stderr
    return re.search(r"-W(?:overflow|shift-overflow|shift-count-(?:overflow|negative)|div-by-zero)", said) is not None


# the errors of Python at the steps with no value
STOPS = re.compile(r"^(struct\.error|IndexError|ZeroDivisionError|UnboundLocalError|NameError): |^ValueError: (range\.index|-?\d+ is not in range|PyObject is NULL|Array length|"
                   r"expected a nonzero|math domain)|^TypeError: can't multiply sequence by non-int of type 'NoneType'", re.M)
READS = re.compile(r"^(UnboundLocalError|NameError|ValueError: PyObject is NULL)", re.M)


def steps(source, target, back, language, folder):
    """None where each program has a value at each step. Empty where each language has none at the same step, and else what
    differs there."""
    python = target if language == "c" else source
    end = ran([sys.executable, "-I", str(python)])
    stop = end is not None and end.returncode != 0 and STOPS.search(end.stderr)
    sources = [source, back] if language == "c" else [target]
    traps = [trapped(path, folder) for path in sources]
    if not stop:
        return None if traps == [None] * len(traps) else "C has no value at a step, and Python gives one: " + (
            "it does not end" if end is None else repr(end.stdout[-60:]))
    reads = READS.search(end.stderr) and all(unset(path, folder) for path in sources)
    for path, trap in zip(sources, traps):
        if trap == end.stdout:
            continue
        # gcc takes a sum on 64 places that goes to 32 at 32 places, and has no trap for it. clang takes it as C has it
        if trap is None and shutil.which("clang") and trapped(path, folder, "clang") == end.stdout:
            continue
        if not reads and not folded(path):
            return "Python stops, and C has a value at each step: " + end.stderr.strip().splitlines()[-1] if trap is None else (
                "the outputs before the stop differ: %r in Python and %r in C" % (end.stdout[-60:], trap[-60:]))
        # gcc has no trap for such a step, and so C goes on past it
        program = folder / (path.stem + "-whole" + EXE)
        whole = ran([str(program)]) if built(path, program, ["-O0", "-include", str(folder / "unbuffered.h")]) else None
        if whole is None or not whole.stdout.startswith(end.stdout):
            return "the outputs before the stop differ: %r in Python" % end.stdout[-60:]
    return ""


def ended(ran):
    """How a run ended: with a status, with a failure, or with an error of Python."""

    # abort ends a run with a signal on Linux, and with the status 3 or a code of its own on Windows
    if ran.returncode in (-6, 134, 3, 3221226505):
        return "aborted"
    return "status %d" % (ran.returncode & 0xff) if "Error" not in ran.stderr and "error" not in ran.stderr else "error " + ran.stderr[-200:]


def outputs(path, language, folder):
    """What the program writes and how it ends, under each optimization for C. An abort, or a step with no value, can
    lose the outputs that the buffer holds."""
    if language == "python":
        commands = [[sys.executable, "-I", str(path)]]
    else:
        commands = []
        for level in ("-O0", "-O2"):
            program = folder / (path.stem + level + EXE)
            # an old source leaves out the type of main, and a source of TransCoder is C++
            old = untyped(path)
            for words in (["-std=gnu89" if old else "-std=gnu11"], ["-x", "c++"]):
                built = subprocess.run(["gcc", *words, *named(path), "-w", level, "-o", str(program), str(path)], capture_output=True, text=True)
                if built.returncode == 0:
                    break
            else:
                return ["gcc: " + built.stderr[:200]]
            commands.append([str(program)])
    found = []
    for command in commands:
        try:
            ran = subprocess.run(command, capture_output=True, text=True, timeout=40)
            end = ended(ran)
            found.append((ran.stdout if end.startswith("status") else "") + end)
        except subprocess.TimeoutExpired:
            found.append("timeout")
    return found


def one(job):
    program, name, language, text, folder = job
    other = "python" if language == "c" else "c"
    source = folder / (name + SUFFIX[language])
    target = folder / (name + "_there" + SUFFIX[other])
    back = folder / (name + "_back" + SUFFIX[language])
    source.write_bytes(text.encode("utf-8"))
    move = lambda a, b, x, y, *flavor: subprocess.run([program, harness_lng.TABLES, a, b, str(x), str(y), *flavor], capture_output=True, text=True, timeout=120)
    # the flavor of the author goes with the program on each trip
    flavor = flavors(source, folder)
    ran = move(language, other, source, target, *flavor)
    if ran.returncode != 0:
        return name, "asked", [re.sub(r"^.*?\.(c|py): ", "", line) for line in ran.stderr.splitlines()]
    ran = move(other, language, target, back, *flavor)
    if ran.returncode != 0:
        return name, "FAILED", ["the way back asked: " + ran.stderr[:300]]
    lost = [path.name for path in (target, back) if remarks(path) != remarks(source)]
    if lost:
        return name, "FAILED", ["the comments differ in %s: %s" % (lost, dict((remarks(source) - remarks(folder / lost[0])) or (remarks(folder / lost[0]) - remarks(source))))]
    if language == "c" and forms(source) != forms(back):
        return name, "FAILED", ["the flavor of the author differs: %s and %s" % (dict(forms(source)), dict(forms(back)))]
    if language == "c" and loops(source) != loops(back):
        return name, "FAILED", ["the loops differ: %s and %s" % (dict(loops(source)), dict(loops(back)))]
    if name.startswith(("fuzznote", "fuzzarray", "stops")) and language == "c" and shapes(source) != shapes(back):
        return name, "FAILED", ["the array arguments differ: %s and %s" % (dict(shapes(source)), dict(shapes(back)))]
    if name.startswith("fuzznote") and marks(source) != marks(back):
        return name, "FAILED", ["the words of the declarations differ: %s and %s" % (dict(marks(source)), dict(marks(back)))]
    if left_name(name):
        # no compiler has to take the order of the author, and so the same source with the order written out is the judge
        written = folder / (name + "_written.c")
        written.write_text(C_LEFT[left_name(name)][1], encoding="utf-8", newline="\n")
        found = outputs(written, "c", folder) + outputs(target, other, folder)
        return (name, "passed", [str(found[0].count("\n") + 1)]) if len(set(found)) == 1 else (name, "FAILED", [one_[-90:] for one_ in found])
    stopped = steps(source, target, back, language, folder)
    if stopped is not None:
        return (name, "stopped", []) if stopped == "" else (name, "FAILED", [stopped])
    found = outputs(source, language, folder) + outputs(target, other, folder) + outputs(back, language, folder)
    if language == "c" and len(found) == 5 and found[0] == found[2] and found[0] != found[1] and found[:2] == found[3:]:
        # the source has another end with optimization than with none, and gcc has no trap in it
        return name, "compiler", ["gcc gives %r with -O0 and %r with -O2" % (found[0][-40:], found[1][-40:])]
    ends = {one_ for one_ in found if one_ != "timeout"}
    if any(one_.startswith("gcc:") or "error " in one_ for one_ in found) or len(ends) > 1:
        return name, "FAILED", [one_[-90:] for one_ in found]
    if "timeout" in found:
        return name, "slow", []
    return name, "passed", ["0" if found[0].endswith("aborted") else str(found[0].count("\n") + 1)]


def cmd_moves(a):
    """The programs of one set or of one fuzzer, each moved and run."""
    program = harness_lng.text_program()
    if program is None:
        return 2
    folder = TOP / "build" / "lng" / "moves" / a.command
    folder.mkdir(parents=True, exist_ok=True)
    (folder / "unbuffered.h").write_text(UNBUFFERED, encoding="utf-8", newline="\n")
    made = {"transcoder": transcoder, "delight": delight, "fuzz": lambda: fuzz(a.count, a.seed),
            "fuzzpy": lambda: fuzzpy(a.count, a.seed),
            "fuzzint": lambda: fuzzint(a.count, a.seed), "fuzzarray": lambda: fuzzarray(a.count, a.seed),
            "deep": lambda: deep(a.count, a.seed), "torture": torture, "stops": stops, "fuzznote": lambda: fuzznote(a.count, a.seed), "fuzzstep": lambda: fuzzstep(a.count, a.seed), "fuzzwrap": lambda: fuzzwrap(a.count, a.seed), "fuzzfile": lambda: fuzzfile(a.count, a.seed), "fuzzedge": lambda: fuzzedge(a.count, a.seed), "fuzzwide": lambda: fuzzwide(a.count, a.seed)}[a.command]()
    jobs = [(program, name, language, text, folder) for name, language, text in made]
    with concurrent.futures.ThreadPoolExecutor(max(2, (os.cpu_count() or 4) * 5 // 8)) as pool:
        results = list(pool.map(one, jobs))
    # a program of Python with no form in C has no target
    results = [(name, "FAILED", ["it has no form in the target, and it is no question"]) if name.startswith("stops_asked_") and kind != "asked"
               else (name, "FAILED", ["it has no value in C, and it does not stop"]) if name.startswith("stops_none_") and kind == "passed"
               else (name, "FAILED", said) if name.startswith("stops_") and kind == "asked" and not name.startswith("stops_asked_") else (name, kind, said)
               for name, kind, said in results]
    counts = collections.Counter(kind for _, kind, _ in results)
    compared = sum(int(said[0]) for _, kind, said in results if kind == "passed")
    for name, kind, said in results:
        if kind == "FAILED":
            print("  FAILED %s: %s" % (name, said))
        if kind == "compiler":
            print("  a bug of gcc in %s: %s" % (name, said[0]))
    asked = collections.Counter()
    for _, kind, said in results:
        if kind == "asked":
            asked.update({re.sub(r"^line \d+: \w+ has no symbol for ", "", line)[:70] for line in said})
    for line, count in asked.most_common(a.asked):
        print("  %4d asked %s" % (count, line))
    print("moves %s: %d checks, %d failed, %d passed, %d stopped at one step in each language, %d asked, %d slow, %d outputs compared" % (
        a.command, len(results) - counts["asked"] - counts["slow"] - counts["compiler"], counts["FAILED"], counts["passed"], counts["stopped"], counts["asked"],
        counts["slow"], compared))
    return 1 if counts["FAILED"] or not results else 0


def register(sub):
    """The moves group's commands added to harness.py's subparsers."""
    group = sub.add_parser("moves", help="adversarial programs taken to another language and back, and each one run")
    moves = group.add_subparsers(dest="command", required=True)
    for name, text in (("fuzz", "random programs of C"), ("fuzzpy", "random programs of Python"),
                       ("fuzzint", "random programs of C with signed words and functions"),
                       ("fuzzarray", "random programs of C with arrays"),
                       ("deep", "programs that pass the limits of Python"),
                       ("stops", "each step that C gives no value, and the last step beside it that has one"),
                       ("fuzzfile", "random programs of C whose functions share variables"),
                       ("fuzzwrap", "random programs of C in the flavor whose signed sums wrap"),
                       ("fuzzstep", "random programs of C whose expressions change variables"),
                       ("fuzznote", "random programs of C with comments and the words of declarations"),
                       ("fuzzedge", "random programs of C close to the steps with no value"),
                       ("fuzzwide", "random programs of C that mix words of 32 places and of 64"),
                       ("torture", "the execution tests of GCC"),
                       ("delight", "the Hacker's Delight functions of SyGuS"),
                       ("transcoder", "the functions of the TransCoder evaluation set")):
        p = moves.add_parser(name, help=text)
        p.add_argument("--asked", type=int, default=12, help="how many questions the command shows, the most frequent first")
        if name.startswith("fuzz") or name == "deep":
            p.add_argument("--count", type=int, default=100, help="how many programs")
            p.add_argument("--seed", type=int, default=1, help="the seed, which gives the same programs each time")
        p.set_defaults(fn=cmd_moves)
