# verto - Copyright (C) 2026 Douglas Quigg (dstroy0) <dquigg123@gmail.com>
# SPDX-License-Identifier: AGPL-3.0-or-later OR LicenseRef-Commercial OR LicenseRef-Educational
"""harness.py moves: adversarial programs taken from one language to the other and back, and each one run.

    harness.py moves fuzz [--count N] [--seed S]      random programs of C

    harness.py moves fuzzpy [--count N] [--seed S]    random programs of Python

    harness.py moves delight        the reference functions of the Hacker's Delight files of SyGuS

    harness.py moves transcoder     the functions of the TransCoder evaluation set whose parameters are all int

A program passes where five runs write the same. They are the source, its target and the source that comes back. gcc
builds each C program with -O0 and with -O2. A division by 0 stops all of them, and that is one answer too.

A program that asks does not fail. The command counts what each one asks. A person answers a question in the
canonical table or in the dirty table of the language.

The random programs hold edge values and long expressions with few parentheses. gcc and Python thus decide how the
marks hold. The two sets come from their repositories at the commits of SETS_AT, into build/sets.

The functions of TransCoder take int in their files. The command writes each one with uint32_t, and gcc runs the same
text. It takes a function where its only return is its last statement."""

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
    """Each f_gold whose parameters are ints and whose body ends in its one return, over the inputs of the set."""
    for path in sorted((fetched("transcoder") / SETS_AT["transcoder"][2]).glob("*.cpp")):
        text = path.read_text(encoding="utf-8")
        found = re.search(r"\b(?:int|unsigned int|bool)\s+f_gold\s*\(([^)]*)\)\s*\{(.*?)\n\}", text, re.S)
        if not found:
            continue
        parameters = [p.split() for p in found.group(1).split(",") if p.strip()]
        if not parameters or any(p[:-1] not in (["int"], ["unsigned", "int"]) for p in parameters):
            continue
        body = found.group(2)
        if len(re.findall(r"\breturn\b", body)) != 1 or not re.search(r"\breturn\b[^;]*;\s*$", body):
            continue
        given = [re.search(r"param%d\s*\{([^}]*)\}" % at, text) for at in range(len(parameters))]
        if not all(given):
            continue
        columns = [[int(v) for v in g.group(1).split(",")] for g in given]
        body = re.sub(r"\b(unsigned int|int)\b", "uint32_t", body)
        body = re.sub(r"\breturn\b([^;]*);\s*$", r'printf("%u\\n", (uint32_t)(\1));', body)
        body = body.replace("(uint32_t)", "(unsigned)")
        runs = []
        for values in list(zip(*columns))[:10]:
            if any(v < 0 for v in values):
                continue
            names = "".join("    uint32_t %s = %du;\n" % (p[-1].lstrip("&"), v) for p, v in zip(parameters, values))
            runs.append("    {\n" + names + body + "\n    }")
        if runs:
            yield path.stem, "c", FRAME % "\n".join(runs)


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


SUFFIX = {"c": ".c", "python": ".py"}


def outputs(path, language, folder):
    """What the program writes, under each optimization for C."""
    if language == "python":
        commands = [[sys.executable, "-I", str(path)]]
    else:
        commands = []
        for level in ("-O0", "-O2"):
            program = folder / (path.stem + level + EXE)
            built = subprocess.run(["gcc", "-std=c11", "-w", level, "-o", str(program), str(path)], capture_output=True, text=True)
            if built.returncode != 0:
                return ["gcc: " + built.stderr[:200]]
            commands.append([str(program)])
    found = []
    for command in commands:
        try:
            ran = subprocess.run(command, capture_output=True, text=True, timeout=40)
            stopped = ran.returncode in (3221225620, 3221225501, -8, -4) or "ZeroDivisionError" in ran.stderr
            found.append(ran.stdout if ran.returncode == 0 else "no value" if stopped else "exit %d %s" % (ran.returncode, ran.stderr[-200:]))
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
    ended = {one_ for one_ in found if one_ != "timeout"}
    if any(one_.startswith(("gcc:", "exit")) for one_ in found) or len(ended) > 1:
        return name, "FAILED", [one_[:80] for one_ in found]
    if "timeout" in found:
        return name, "slow", []
    return name, "passed", ["0" if found[0] == "no value" else str(found[0].count("\n"))]


def cmd_moves(a):
    """The programs of one set or of one fuzzer, each moved and run."""
    program = harness_lng.text_program()
    if program is None:
        return 2
    folder = TOP / "build" / "lng" / "moves" / a.command
    folder.mkdir(parents=True, exist_ok=True)
    made = {"transcoder": transcoder, "delight": delight, "fuzz": lambda: fuzz(a.count, a.seed),
            "fuzzpy": lambda: fuzzpy(a.count, a.seed)}[a.command]()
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
    print("moves %s: %d checks, %d failed, %d passed, %d asked, %d slow, %d outputs compared" % (
        a.command, len(results) - counts["asked"] - counts["slow"], counts["FAILED"], counts["passed"], counts["asked"],
        counts["slow"], compared))
    return 1 if counts["FAILED"] or not results else 0


def register(sub):
    """The moves group's commands added to harness.py's subparsers."""
    group = sub.add_parser("moves", help="adversarial programs taken to another language and back, and each one run")
    moves = group.add_subparsers(dest="command", required=True)
    for name, text in (("fuzz", "random programs of C"), ("fuzzpy", "random programs of Python"),
                       ("delight", "the Hacker's Delight functions of SyGuS"),
                       ("transcoder", "the functions of the TransCoder evaluation set")):
        p = moves.add_parser(name, help=text)
        p.add_argument("--asked", type=int, default=12, help="how many questions the command shows, the most frequent first")
        if name.startswith("fuzz"):
            p.add_argument("--count", type=int, default=100, help="how many programs")
            p.add_argument("--seed", type=int, default=1, help="the seed, which gives the same programs each time")
        p.set_defaults(fn=cmd_moves)
