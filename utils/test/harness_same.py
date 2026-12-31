# verto - Copyright (C) 2026 Douglas Quigg (dstroy0) <dquigg123@gmail.com>
# SPDX-License-Identifier: AGPL-3.0-or-later OR LicenseRef-Commercial OR LicenseRef-Educational
"""harness.py same: the C program of the transpiler against its oracle, the Lean code that the proofs hold for.

    harness.py same tokens [--count N] [--seed S]     the comments and the tokens of each source

The two programs read the same sources, and each must print the same bytes. A difference is a fault of the C program. The
sources are those of the examples, each kind of random program of harness_moves.py, and random texts that break a reader of
tokens. Where build/sets has the public sets, they run too."""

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


def sources(count, seed):
    """Each source with its language: a list for each of them."""
    folder = OUT / "sources"
    folder.mkdir(parents=True, exist_ok=True)
    found = {"c": [], "python": []}
    for path in itertools.chain((TOP / "examples").rglob("*.c"), (TOP / "examples").rglob("*.py")):
        found[harness_lng.SUFFIXES[path.suffix]].append(path)
    moves = harness_moves
    made = [moves.fuzz(count, seed), moves.fuzzpy(count, seed), moves.fuzzint(count, seed), moves.fuzzarray(count, seed), moves.fuzznote(count, seed),
            moves.fuzzstep(count, seed), moves.fuzzfile(count, seed), moves.fuzzwide(count, seed), moves.fuzzedge(count, seed), moves.stops(), texts(count * 5, seed)]
    sets = TOP / "build" / "sets"
    made += [run() for name, run in (("torture", moves.torture), ("transcoder", moves.transcoder), ("sygus", moves.delight)) if (sets / name).is_dir()]
    for name, language, text in itertools.chain(*made):
        path = folder / ("%s_%s%s" % (name, language, moves.SUFFIX[language]))
        path.write_bytes(text.encode("utf-8"))
        found[language].append(path)
    return found


def said(program, command, language, paths):
    """What a program prints for each of the sources, or its error where it does not end with 0."""
    ran = subprocess.run([program, command, harness_lng.TABLES, language, *map(str, paths)], capture_output=True)
    # Each other line has a tab in it. A line of `end` alone is thus the end of a source
    parts = re.split(rb"^end\n", ran.stdout.replace(b"\r\n", b"\n"), flags=re.M)[:-1]
    return parts + [b"exit %d %s" % (ran.returncode, ran.stderr[-200:])] * (len(paths) - len(parts))


def cmd_same(a):
    """Both programs over each source. 0 where each pair of answers is the same."""
    pair = programs()
    if pair is None:
        return 2
    jobs = [(language, paths[at:at + RUN]) for language, paths in sources(a.count, a.seed).items() for at in range(0, len(paths), RUN)]
    with concurrent.futures.ThreadPoolExecutor(max(2, (os.cpu_count() or 4) // 2)) as pool:
        ends = list(pool.map(lambda job: [said(program, a.command, *job) for program in pair], jobs))
    differ = [(path, one, other) for (_, paths), (ours, oracle) in zip(jobs, ends) for path, one, other in zip(paths, ours, oracle) if one != other]
    for path, one, other in differ[:a.shown]:
        print("  FAILED %s" % path.name)
        lines = difflib.unified_diff(other.decode("utf-8", "replace").split("\n"), one.decode("utf-8", "replace").split("\n"), "oracle", "lng_move", lineterm="", n=1)
        for line in itertools.islice(lines, 2, 10):
            print("    " + line[:200])
    total = sum(len(paths) for _, paths in jobs)
    print("same %s: %d sources, %d lines, %d differ" % (a.command, total, sum(part.count(b"\n") for _, oracle in ends for part in oracle), len(differ)))
    return 1 if differ or not total else 0


def register(sub):
    """The same group's commands added to harness.py's subparsers."""
    group = sub.add_parser("same", help="the C program of the transpiler against its oracle in Lean")
    same = group.add_subparsers(dest="command", required=True)
    p = same.add_parser("tokens", help="the comments and the tokens of each source")
    p.add_argument("--count", type=int, default=100, help="how many random programs of each kind")
    p.add_argument("--seed", type=int, default=1, help="the seed, which gives the same programs each time")
    p.add_argument("--shown", type=int, default=6, help="how many differences the command shows")
    p.set_defaults(fn=cmd_same)
