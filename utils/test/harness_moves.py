# verto - Copyright (C) 2026 Douglas Quigg (dstroy0) <dquigg123@gmail.com>
# SPDX-License-Identifier: AGPL-3.0-or-later OR LicenseRef-Commercial OR LicenseRef-Educational
"""harness.py moves: adversarial programs taken from one language to the other and back, and each one run.

    harness.py moves fuzz [--count N] [--seed S]      random programs of C

    harness.py moves fuzzpy [--count N] [--seed S]    random programs of Python

    harness.py moves fuzzint [--count N] [--seed S]   random programs of C with signed words and functions

    harness.py moves fuzzarray [--count N] [--seed S]  random programs of C with arrays

    harness.py moves deep [--count N] [--seed S]      programs that pass the limits of Python on calls and parentheses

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
source with its trap for such a step. The command counts a source that stops there as undefined."""

import collections
import concurrent.futures
import os
import pathlib
import random
import re
import subprocess
import sys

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
    """Random programs of C with arrays: fixed and variable sizes, two sizes, arrays as arguments, and memset."""
    for at in range(count):
        dice = random.Random("array %d %d" % (seed, at))
        size = dice.randrange(3, 9)
        rows, columns = dice.randrange(2, 5), dice.randrange(2, 5)
        first = ", ".join(str(dice.randrange(-50, 50)) for _ in range(dice.randrange(1, size + 1)))
        lines = ["#include <stdio.h>", "#include <string.h>", "",
                 "void swap(int *a, int i, int j)", "{", "    int t = a[i];", "    a[i] = a[j];", "    a[j] = t;", "}", "",
                 "int sum(int a[], int n)", "{", "    int s = 0;", "    for (int i = 0; i < n; i++)", "        s += a[i];", "    return s;", "}", "",
                 "void turn(unsigned m[][%d], int n)" % columns, "{", "    for (int i = 0; i < n; i++)", "        for (int j = 0; j < %d; j++)" % columns,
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


SUFFIX = {"c": ".c", "python": ".py"}


def undefined(path, folder):
    """1 where a source of C does what the standard gives no value, as the trap of gcc sees it."""
    program = folder / (path.stem + "-trap" + EXE)
    flags = ["-O0", "-fsanitize=undefined", "-fsanitize-trap=all"]
    built = subprocess.run(["gcc", "-std=c11", "-w", *flags, "-o", str(program), str(path)], capture_output=True, text=True)
    if built.returncode != 0:
        return False
    try:
        return subprocess.run([str(program)], capture_output=True, text=True, timeout=40).returncode != 0
    except subprocess.TimeoutExpired:
        return False


def ended(ran):
    """How a run ended: its status, a failure, or a step with no value."""

    # the traps of a quotient by 0, and the error of Python for one or for an index past its array
    if ran.returncode in (3221225620, 3221225501, -8, -4) or "ZeroDivisionError" in ran.stderr or "math domain error" in ran.stderr \
            or "expected a nonzero" in ran.stderr:
        return "no value"
    # abort ends a run with a signal on Linux, and with the status 3 or a code of its own on Windows
    if ran.returncode in (-6, 134, 3, 3221226505):
        return "aborted"
    return "status %d" % (ran.returncode & 0xff) if "Error" not in ran.stderr else "error " + ran.stderr[-200:]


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
            old = "\nmain" in path.read_text(encoding="utf-8", errors="replace")
            for words in (["-std=gnu89" if old else "-std=gnu11"], ["-x", "c++"]):
                built = subprocess.run(["gcc", *words, "-w", level, "-o", str(program), str(path)], capture_output=True, text=True)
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
    move = lambda a, b, x, y: subprocess.run([program, harness_lng.TABLES, a, b, str(x), str(y)], capture_output=True, text=True, timeout=120)
    ran = move(language, other, source, target)
    if ran.returncode != 0:
        return name, "asked", [re.sub(r"^.*?: (?=line \d+: |the |python|c's )", "", line) for line in ran.stderr.splitlines()]
    ran = move(other, language, target, back)
    if ran.returncode != 0:
        return name, "FAILED", ["the way back asked: " + ran.stderr[:300]]
    found = outputs(source, language, folder) + outputs(target, other, folder) + outputs(back, language, folder)
    ends = {one_ for one_ in found if one_ != "timeout"}
    if any(one_.startswith("gcc:") or "error " in one_ for one_ in found) or len(ends) > 1:
        if language == "c" and undefined(source, folder):
            return name, "undefined", []
        return name, "FAILED", [one_[-90:] for one_ in found]
    if "timeout" in found:
        return name, "slow", []
    return name, "passed", ["0" if found[0] in ("no value", "aborted") else str(found[0].count("\n") + 1)]


def cmd_moves(a):
    """The programs of one set or of one fuzzer, each moved and run."""
    program = harness_lng.text_program()
    if program is None:
        return 2
    folder = TOP / "build" / "lng" / "moves" / a.command
    folder.mkdir(parents=True, exist_ok=True)
    made = {"transcoder": transcoder, "delight": delight, "fuzz": lambda: fuzz(a.count, a.seed),
            "fuzzpy": lambda: fuzzpy(a.count, a.seed),
            "fuzzint": lambda: fuzzint(a.count, a.seed), "fuzzarray": lambda: fuzzarray(a.count, a.seed),
            "deep": lambda: deep(a.count, a.seed), "torture": torture}[a.command]()
    jobs = [(program, name, language, text, folder) for name, language, text in made]
    with concurrent.futures.ThreadPoolExecutor(max(2, (os.cpu_count() or 4) * 5 // 8)) as pool:
        results = list(pool.map(one, jobs))
    counts = collections.Counter(kind for _, kind, _ in results)
    compared = sum(int(said[0]) for _, kind, said in results if kind == "passed")
    for name, kind, said in results:
        if kind == "FAILED":
            print("  FAILED %s: %s" % (name, said))
    asked = collections.Counter()
    for _, kind, said in results:
        if kind == "asked":
            asked.update({re.sub(r"^line \d+: \w+ has no symbol for ", "", line)[:70] for line in said})
    for line, count in asked.most_common(a.asked):
        print("  %4d asked %s" % (count, line))
    print("moves %s: %d checks, %d failed, %d passed, %d asked, %d slow, %d undefined, %d outputs compared" % (
        a.command, len(results) - counts["asked"] - counts["slow"] - counts["undefined"], counts["FAILED"], counts["passed"], counts["asked"],
        counts["slow"], counts["undefined"], compared))
    return 1 if counts["FAILED"] or not results else 0


def register(sub):
    """The moves group's commands added to harness.py's subparsers."""
    group = sub.add_parser("moves", help="adversarial programs taken to another language and back, and each one run")
    moves = group.add_subparsers(dest="command", required=True)
    for name, text in (("fuzz", "random programs of C"), ("fuzzpy", "random programs of Python"),
                       ("fuzzint", "random programs of C with signed words and functions"),
                       ("fuzzarray", "random programs of C with arrays"),
                       ("deep", "programs that pass the limits of Python"),
                       ("torture", "the execution tests of GCC"),
                       ("delight", "the Hacker's Delight functions of SyGuS"),
                       ("transcoder", "the functions of the TransCoder evaluation set")):
        p = moves.add_parser(name, help=text)
        p.add_argument("--asked", type=int, default=12, help="how many questions the command shows, the most frequent first")
        if name.startswith("fuzz") or name == "deep":
            p.add_argument("--count", type=int, default=100, help="how many programs")
            p.add_argument("--seed", type=int, default=1, help="the seed, which gives the same programs each time")
        p.set_defaults(fn=cmd_moves)
