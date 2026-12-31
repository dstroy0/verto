# verto - Copyright (C) 2026 Douglas Quigg (dstroy0) <dquigg123@gmail.com>
# SPDX-License-Identifier: AGPL-3.0-or-later OR LicenseRef-Commercial OR LicenseRef-Educational
"""harness.py same: the C program of the transpiler against its oracle, the Lean code that the proofs hold for.

    harness.py same tokens [--count N] [--seed S]        the comments and the tokens

    harness.py same expressions [--count N] [--seed S]   the expression that starts at each token

    harness.py same values [--count N] [--seed S]        the value of each expression of C with its types, or its question

The two programs read the same sources, and each must print the same bytes. A difference is a fault of the C program. The
sources are those of the examples and each kind of random program of harness_moves.py. Random texts break a reader of
tokens, and random values break a reader of expressions. Where build/sets has the public sets, they run too.

The types of a value need the names that it uses. Each run of `values` has a random table of names. It gives a type, a
rule and a shape to each name of the sources of the run."""

import concurrent.futures
import difflib
import itertools
import os
import pathlib
import random
import re
import subprocess
import sys

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))

from utils.tools import findroot, toolchain_where  # noqa: E402

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import harness_lng  # noqa: E402
import harness_moves  # noqa: E402

TOP = pathlib.Path(findroot.root())
OUT = TOP / "build" / "lng" / "same"
EXE = ".exe" if os.name == "nt" else ""
# how many sources one run of a program reads
RUN = 60
# the parts of a random text: the signs of both languages, whole and cut, and what stands beside them
PIECES = ["/*", "*/", "//", "#", '"' * 3, '"', "'", "\\", "\\\n", "\\\r\n", "\n", "\r\n", "\n\n", " ", "  ", "\t", "{", "}", "} ", "x", "_a1", "0", "12u", "0x1F", "9a",
          "\\n", "\\t", '\\"', "\\\\", "\\q", "<<=", ">>=", "<<", ">=", "->", "++", "--", "//=", "**", ":=", "...", "..", "==", "&&", "||", "/", "*", "%", "é", "→", "😀",
          "/* a */", "// b", "# c", '"' * 3 + " d " + '"' * 3, '"e\\n"', '"unclosed', "a = b;", "    ", "/*/", "*/ /*", "#include <stdio.h>", "@", "$", "`", "?"]


def programs():
    """The path of the C program and that of the oracle, or None where one of them does not build."""
    built = subprocess.run([toolchain_where.where("bash") or "bash", "src/lng/lng_move.sh"], cwd=TOP)
    oracle = subprocess.run(["lake", "build", "lng_oracle"], cwd=harness_lng.THEORY, stdout=subprocess.DEVNULL)
    if built.returncode != 0 or oracle.returncode != 0:
        print("same: %s did not build" % ("lng_move" if built.returncode != 0 else "lng_oracle"))
        return None
    return str(TOP / "build" / "lng" / ("lng_move" + EXE)), os.path.join(harness_lng.THEORY, ".lake", "build", "bin", "lng_oracle" + EXE)


def texts(count, seed):
    """Texts of the signs of both languages, each in the name of both. The two readers must agree on a text that no language
    has too. The first text has each mark of mark.tsv, and the others are random."""
    _, marks = harness_lng.tsv_rows(TOP / "src" / "lng" / "mark.tsv")
    for language in ("c", "python"):
        yield "texts_marks", language, "".join("a%sb %s\n" % (row["mark"], row["mark"]) for row in marks)
    for at in range(count):
        dice = random.Random("texts %d %d" % (seed, at))
        text = "".join(dice.choice(PIECES) for _ in range(dice.randrange(1, 90)))
        for language in ("c", "python"):
            yield "texts_%d_%d" % (seed, at), language, text


# the parts of the tables of texts that are forms of a value, and those that a call with its values follows
VALUES = ["fit", "count", "wait", "to_signed_word", "to_signed_wide", "ratio", "set_value", "before", "remainder", "length", "pick", "as_int", "size", "to_word", "to_wide"]
CALLED = {"count": 1, "ratio": 2, "remainder": 2}


def values(count, seed):
    """Random values of each language, one to a line. Each fills a form of the table of texts with other values. One in three
    then lacks a token, has one twice, or has another one in its place."""
    for language in ("c", "python"):
        _, rows = harness_lng.tsv_rows(TOP / "src" / "lng" / (language + "_text.tsv"))
        said = {row["part"]: row["text"] for row in rows}
        _, marks = harness_lng.tsv_rows(TOP / "src" / "lng" / "mark.tsv")
        between = [row["mark"] for row in marks if row[language]]
        before = said["prefix"].split(" ") + ([said["prefix_name"] + " "] if "prefix_name" in said else ["(int32_t)", "(unsigned long long)", "(int)"])
        for at in range(count):
            dice = random.Random("values %d %d" % (seed, at))

            def one(depth):
                pick = dice.random()
                if depth <= 0 or pick < 0.25:
                    return dice.choice(["x", "y", "z", "a[%s]" % ("0" if depth <= 0 else one(depth - 1)), "7", "0x1F", "4294967295u" if language == "c" else "4294967295", "f()", "0"])
                if pick < 0.50:
                    left, right = one(depth - 1), one(depth - 1)
                    return "%s %s %s" % (left, dice.choice(between), right) if dice.random() < 0.5 else "(%s) %s %s" % (left, dice.choice(between), right)
                if pick < 0.60:
                    return dice.choice(before) + one(depth - 1)
                if pick < 0.68:
                    return "f(%s)" % ", ".join(one(depth - 1) for _ in range(dice.randrange(4))) + (".add(%s)" % one(depth - 1) if language == "python" else "")
                if language == "python" and pick < 0.76:
                    # a value with a class around it, and one or two links of its chain
                    kind = dice.choice(["word", "signed_word", "wide", "signed_wide"])
                    link = lambda: dice.choice([".add(%s)" % one(depth - 1), ".r_sub(%s)" % one(0), ".neg()", ".%s()" % said["cast_" + kind]])
                    return "%s(%s)%s" % (said["class_" + kind], one(depth - 1), link() + dice.choice(["", link()]))
                name = dice.choice([part for part in VALUES if said.get(part)])
                gaps = {"left": "x" if name in ("before", "set_value", "length") else one(depth - 1), "right": "32" if name == "count" else "g(%s)" % one(depth - 1) if name == "wait" else one(depth - 1),
                        "test": one(depth - 1), "letter": dice.choice(["i", "q", "i", "q", "h"])}
                made = re.sub(r"\b(left|right|test|letter)\b", lambda found: gaps[found.group(1)], said[name])
                return made + ("(%s)" % ", ".join(one(depth - 1) for _ in range(CALLED[name])) if name in CALLED else "")

            lines = []
            for _ in range(12):
                line = one(dice.randrange(1, 4))
                if dice.random() < 0.34:
                    parts = re.findall(r'"[^"]*"|\w+|[^\w\s]+|\s+', line)
                    place = dice.randrange(len(parts))
                    parts[place] = dice.choice(["", parts[place] * 2, " %s " % dice.choice(parts), dice.choice([",", ")", "(", "x", "[", "."])])
                    line = "".join(parts)
                lines.append(line)
            yield "values_%d_%d" % (seed, at), language, "\n".join(lines) + "\n"


TYPES = ["word", "signed_word", "wide", "signed_wide"]
# the names of the random typed values. A digit counts the sizes of an array or the parameters of a function. The first
# parameter of each function with a g is an array
VARIABLES = ["v%d" % at for at in range(8)]
ARRAYS = {1: ["m1a", "m1b", "m1c"], 2: ["m2a", "m2b"]}
FUNCTIONS = {"f0a": 0, "f1a": 1, "f1b": 1, "f2a": 2, "f3a": 3, "g1a": 1, "g1b": 1, "g1c": 1, "g2a": 2}
# What three of them take in each table: the array m2a itself, that array with another last size, and one with fewer sizes
LIKE = {"g1a": lambda last: ["0", last], "g1b": lambda last: ["0", "7" + last], "g1c": lambda last: ["0"]}
NUMBERS = ["0", "1", "7", "2147483647", "2147483648", "4294967295", "4294967296", "9223372036854775807", "0x7fffffff", "0x80000000", "0xffffffff", "0x100000000", "0x8000000000000000",
           "0xffffffffffffffff", "1u", "3000000000u", "1ull", "1ll", "0xFFll", "18446744073709551615ull"]


def typed(count, seed):
    """Random values of C with a use for each name: a variable, an array with its indexes, and a function with its arguments. One
    name in twenty stands where another kind belongs, and each question thus comes up."""
    for at in range(count):
        dice = random.Random("typed %d %d" % (seed, at))

        def one(depth):
            pick = dice.random()
            if dice.random() < 0.05:
                return dice.choice([dice.choice(ARRAYS[1]), "v0[%s]" % one(0), "m1a[1][2]", "m2a[1]", "f1a()", "f0a(1)", "h9(2)", "m1a = 1", "++m1a", "m1a++", "m1a[1]++", "--m1a[0]",
                                    "v1[0]--", "(v1 + 1)++", "v9 = 2", "v9", "v9 += 1", "g1a(v1)", "g1a(m2a)", "g1a(v1 + 1)", "g2a(m2b, 1)", "1 = v1", "m1a[0] += 2", "sizeof(m1a)"])
            if depth <= 0 or pick < 0.12:
                return dice.choice([dice.choice(VARIABLES), dice.choice(NUMBERS), dice.choice(VARIABLES)])
            less = lambda: one(depth - 1 - dice.randrange(2))
            if pick < 0.14:
                return "(%s) %s %s" % (less(), dice.choice(["<<", ">>"]), dice.choice(["-1", "-3", "-5000000000", "(-2)", "5000000000"]))
            if pick < 0.17:
                return "%s(%s)" % (dice.choice(["g1a", "g1a", "g1b", "g1c"]), dice.choice(ARRAYS[1] + ARRAYS[2] * 2))
            if pick < 0.40:
                return "(%s) %s (%s)" % (less(), dice.choice(["+", "-", "*", "/", "%", "&", "|", "^", "<<", ">>"]), less())
            if pick < 0.50:
                return "(%s) %s (%s)" % (less(), dice.choice(["<", "<=", ">", ">=", "==", "!="]), less())
            if pick < 0.57:
                return "(%s) %s (%s)" % (less(), dice.choice(["&&", "||"]), less())
            if pick < 0.68:
                return "%s(%s)" % (dice.choice(["-", "- -", "~", "!", "!!", "- ~"]), less())
            if pick < 0.76:
                return "(%s)(%s)" % (dice.choice(["uint32_t", "int32_t", "uint64_t", "int64_t", "int", "unsigned", "long long"]), less())
            if pick < 0.80:
                return "(%s) ? (%s) : (%s)" % (less(), less(), less())
            if pick < 0.86:
                return "(%s %s (%s))" % (dice.choice(VARIABLES), dice.choice(["=", "=", "+=", "-=", "*=", "/=", "%=", "&=", "|=", "^=", "<<=", ">>="]), less())
            if pick < 0.90:
                return dice.choice(["++%s", "--%s", "%s++", "%s--"]) % dice.choice(VARIABLES)
            if pick < 0.94:
                name = dice.choice(ARRAYS[1])
                return dice.choice(["%s[%s]" % (dice.choice(ARRAYS[1]), less()), "%s[%s][%s]" % (dice.choice(ARRAYS[2]), less(), less()),
                                    "sizeof(%s) / sizeof(%s[%s])" % (name, dice.choice([name, name, name, "m1a"]), dice.choice(["0", "0", "v0"]))])
            name = dice.choice(sorted(FUNCTIONS))
            arguments = [less() for _ in range(FUNCTIONS[name])]
            if name[0] == "g":
                arguments[0] = dice.choice(ARRAYS[1] + ARRAYS[2])
            return "%s(%s)" % (name, ", ".join(arguments))

        # A line for each rule that chance alone seldom reaches. They are the length of an array, an array as an argument, and
        # the count of a shift below 0. A cast of another cast and one of a comparison come after them
        array, element = dice.choice(ARRAYS[1] + ARRAYS[2]), dice.choice(ARRAYS[1] + ARRAYS[2])
        kinds = lambda: dice.choice(["uint32_t", "int32_t", "uint64_t", "int64_t"])
        rare = ["sizeof(%s) / sizeof(%s[0])" % (array, element), "sizeof(%s) / sizeof(%s[0])" % (array, array), "g1a(m2a)", "g1b(m2a)", "g1c(m2a)", "g1a(%s)" % array,
                "%s %s -%d" % (dice.choice(VARIABLES), dice.choice(["<<", ">>"]), dice.randrange(1, 9)), "(%s)(%s)%s" % (kinds(), kinds(), dice.choice(VARIABLES)),
                "(%s)(%s)(%s %s %s)" % (kinds(), kinds(), dice.choice(VARIABLES), dice.choice(["<", "==", "!=", "&&"]), dice.choice(VARIABLES)),
                "!(%s %s %s)" % (dice.choice(VARIABLES), dice.choice(["<", "<=", ">", ">=", "==", "!="]), dice.choice(VARIABLES))]
        yield "typed_%d_%d" % (seed, at), "c", "".join("%s;\n" % line for line in [one(dice.randrange(1, 5)) for _ in range(12)] + rare)


def names(paths, place, seed):
    """The path of a random table of names for the sources at `paths`. A name before a parenthesis is a function with as many
    parameters as its first call has arguments. A name before a bracket is an array, and each other one is a variable. One
    name in ten has another shape than that."""
    dice = random.Random("names %d %d" % (seed, place))
    text = "\n".join(path.read_bytes().decode("utf-8") for path in paths)
    found = dict.fromkeys(re.findall(r"[A-Za-z_]\w*", text))
    calls = {name: said_.count(",") + 1 if said_.strip() else 0 for name, said_ in reversed(re.findall(r"([A-Za-z_]\w*)\(([^()]*)\)", text))}
    held = {name: indexes.count("[") for name, indexes in reversed(re.findall(r"([A-Za-z_]\w*)((?:\[[^\[\]]*\])+)", text))}
    sizes = lambda count: " ".join([dice.choice(["0", "4", "4"])] + [dice.choice(["3", "3", "3", "5"]) for _ in range(count - 1)])
    rows = ["name\tkind\ttype\tsizes\trule"]
    given = {name: dice.choice(TYPES) for name in found}
    # most arrays of the typed values have one type, so that a call can differ in the sizes alone
    common = dice.choice(TYPES)
    given.update({name: common for name in ARRAYS[1] + ARRAYS[2] if name in found and dice.random() < 0.6})
    shapes = {name: sizes(min(held.get(name, 1), 8)) for name in found}
    shapes["m2a"] = sizes(2)
    for name in found:
        shape = "function" if name in FUNCTIONS or (name in calls and name not in held) else "array" if name in held else "variable"
        if dice.random() < 0.1 and name != "m2a" and name not in LIKE:
            shape = dice.choice(["function", "array", "variable", "none"])
        rule = dice.choice(["", "", "", "", "", "", "", "constant", "foreign"])
        kind = given[name]
        if shape == "function":
            rows.append("%s\tfunction\t%s\t\t" % (name, dice.choice([kind, kind, kind, kind, ""])))
            for at in range(FUNCTIONS.get(name, calls.get(name, 0))):
                array = (name in FUNCTIONS and name[0] == "g" and at == 0) or dice.random() < 0.05
                # the type and the sizes that one of the arrays has, so that some calls give the array that the function takes
                like = dice.choice(ARRAYS[1] + ARRAYS[2] * 2) if array else ""
                past = [dice.choice(["3", "5"]) if dice.random() < 0.3 else size for size in shapes.get(like, "0").split(" ")[1:]]
                if name in LIKE:
                    rows.append("\tparameter\t%s\t%s\t" % (given.get("m2a", "word"), " ".join(LIKE[name](shapes["m2a"].split(" ")[-1]))))
                    continue
                rows.append("\tparameter\t%s\t%s\t" % (given.get(like, dice.choice(TYPES)), " ".join(["0"] + past) if array else ""))
        elif shape == "array":
            rows.append("%s\tname\t%s\t%s\t%s" % (name, kind, shapes[name], rule))
        elif shape == "variable":
            rows.append("%s\tname\t%s\t\t%s" % (name, dice.choice([kind] * 9 + [""]), rule))
    path = OUT / ("names_%d_%d.tsv" % (seed, place))
    path.write_bytes(("\n".join(rows) + "\n").encode("utf-8"))
    return path


def sources(count, seed):
    """Each source with its language: a list for each of them."""
    folder = OUT / "sources"
    folder.mkdir(parents=True, exist_ok=True)
    found = {"c": [], "python": []}
    for path in itertools.chain((TOP / "examples").rglob("*.c"), (TOP / "examples").rglob("*.py")):
        found[harness_lng.SUFFIXES[path.suffix]].append(path)
    moves = harness_moves
    made = [moves.fuzz(count, seed), moves.fuzzpy(count, seed), moves.fuzzint(count, seed), moves.fuzzarray(count, seed), moves.fuzznote(count, seed),
            moves.fuzzstep(count, seed), moves.fuzzfile(count, seed), moves.fuzzwide(count, seed), moves.fuzzedge(count, seed), moves.stops(), texts(count * 5, seed), values(count * 5, seed), typed(count * 5, seed)]
    sets = TOP / "build" / "sets"
    made += [run() for name, run in (("torture", moves.torture), ("transcoder", moves.transcoder), ("sygus", moves.delight)) if (sets / name).is_dir()]
    for name, language, text in itertools.chain(*made):
        path = folder / ("%s_%s%s" % (name, language, moves.SUFFIX[language]))
        path.write_bytes(text.encode("utf-8"))
        found[language].append(path)
    return found


def said(program, command, language, paths, *names_):
    """What a program prints for each of the sources, or its error where it does not end with 0."""
    ran = subprocess.run([program, command, harness_lng.TABLES, language, *map(str, names_), *map(str, paths)], capture_output=True)
    # Each other line has a tab in it. A line of `end` alone is thus the end of a source
    parts = re.split(rb"^end\n", ran.stdout.replace(b"\r\n", b"\n"), flags=re.M)[:-1]
    return parts + [b"exit %d %s" % (ran.returncode, ran.stderr[-200:])] * (len(paths) - len(parts))


def cmd_same(a):
    """Both programs over each source. 0 where each pair of answers is the same."""
    pair = programs()
    if pair is None:
        return 2
    jobs = [(language, paths[at:at + RUN]) for language, paths in sources(a.count, a.seed).items() for at in range(0, len(paths), RUN)]
    if a.command == "values":
        # the rules of these values are those of C, and each run has a table of names of its own
        jobs = [(language, paths, names(paths, at, a.seed)) for at, (language, paths) in enumerate(jobs) if language == "c"]
    with concurrent.futures.ThreadPoolExecutor(max(2, (os.cpu_count() or 4) // 2)) as pool:
        ends = list(pool.map(lambda job: [said(program, a.command, *job) for program in pair], jobs))
    differ = [(path, one, other) for (_, paths, *_), (ours, oracle) in zip(jobs, ends) for path, one, other in zip(paths, ours, oracle) if one != other]
    for path, one, other in differ[:a.shown]:
        print("  FAILED %s" % path.name)
        lines = difflib.unified_diff(other.decode("utf-8", "replace").split("\n"), one.decode("utf-8", "replace").split("\n"), "oracle", "lng_move", lineterm="", n=1)
        for line in itertools.islice(lines, 2, 10):
            print("    " + line[:200])
    total = sum(len(paths) for _, paths, *_ in jobs)
    print("same %s: %d sources, %d lines, %d differ" % (a.command, total, sum(part.count(b"\n") for _, oracle in ends for part in oracle), len(differ)))
    return 1 if differ or not total else 0


def register(sub):
    """The same group's commands added to harness.py's subparsers."""
    group = sub.add_parser("same", help="the C program of the transpiler against its oracle in Lean")
    same = group.add_subparsers(dest="command", required=True)
    for name, said_ in (("tokens", "the comments and the tokens of each source"), ("expressions", "the expression that starts at each token of each source"),
                        ("values", "the value of each expression of C with its types, or its question")):
        p = same.add_parser(name, help=said_)
        p.add_argument("--count", type=int, default=100, help="how many random programs of each kind")
        p.add_argument("--seed", type=int, default=1, help="the seed, which gives the same programs each time")
        p.add_argument("--shown", type=int, default=6, help="how many differences the command shows")
        p.set_defaults(fn=cmd_same)
