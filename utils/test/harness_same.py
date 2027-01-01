# verto - Copyright (C) 2026 Douglas Quigg (dstroy0) <dquigg123@gmail.com>
# SPDX-License-Identifier: AGPL-3.0-or-later OR LicenseRef-Commercial OR LicenseRef-Educational
"""harness.py same: the C program of the transpiler against its oracle, the Lean code that the proofs hold for.

    harness.py same tokens [--count N] [--seed S]        the comments and the tokens

    harness.py same expressions [--count N] [--seed S]   the expression that starts at each token

    harness.py same values [--count N] [--seed S]        the value of each expression of C with its types, or its question

    harness.py same programs [--count N] [--seed S]      the program of each source of C, or its questions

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


NAMED = {"uint32_t": "%u", "int32_t": "%d", "uint64_t": "%llu", "int64_t": "%lld", "unsigned": "%u", "int": "%d", "unsigned int": "%u", "unsigned long long": "%llu", "long long": "%lld"}
WORDS = ["", "", "", "", "const ", "register ", "const register "]
NOTES = ["// a note", "/* a note */", "/* two\n   lines */", "//", "/**/"]


class Unit:
    """One random source of C with a use for each statement that the transpiler reads. In a source with faults, one name or shape
    in some twenty is wrong, and each question thus comes up. The other sources have a program."""

    def __init__(self, dice, clean):
        self.dice = dice
        self.clean = clean
        self.types = {}
        self.constants = set()
        self.scopes = [{}]
        self.functions = {}
        self.count = 0

    def rare(self, part):
        return self.dice.random() * part < 1.0

    def odd(self, part=20):
        """1 in `part` in a source with faults."""
        return self.rare(part) and not self.clean

    def fresh(self):
        self.count += 1
        if self.clean:
            return "x%d" % self.count
        if self.odd():
            return self.dice.choice(["x1", "_x", "print", "len", "INT_X", "ValueError", "sinf", "id", "x2"])
        return self.dice.choice(["x%d" % self.count, "x%d" % self.count, "x%d" % self.dice.randrange(1, 6)])

    def known(self, array=False, given=False):
        """A name in scope: a variable or an array. With `given`, a statement gives it a value."""
        found = [name for scope in self.scopes for name, (_, sizes) in scope.items() if bool(sizes) == array and not (given and self.clean and name in self.constants)]
        return self.dice.choice(found) if found and not self.odd() else self.dice.choice(["x1", "x2", "x9", "a1", "f1"])

    def shape(self, name):
        return next((scope[name] for scope in reversed(self.scopes) if name in scope), ("int", []))

    def element(self, given=False):
        name = self.known(array=True, given=given)
        sizes = self.shape(name)[1] or ["2"]
        return name + "".join("[%s]" % (self.value(0) if self.odd(4) else self.dice.choice(["0", "1", "1u"])) for _ in sizes[:len(sizes) - self.odd()])

    def value(self, depth):
        dice, less = self.dice, lambda: self.value(depth - 1)
        pick = dice.random()
        if depth <= 0 or pick < 0.3:
            return dice.choice([self.known(), self.known(), "%d" % dice.randrange(9), "%du" % dice.randrange(99), "7ull", "-3", "0"])
        if pick < 0.6:
            return "(%s %s %s)" % (less(), dice.choice(["+", "-", "*", "/", "%", "&", "|", "^", "<<", ">>", "<", "==", "&&", "||"]), less())
        if pick < 0.68:
            return dice.choice(["-", "~", "!"]) + "(%s)" % less()
        if pick < 0.76:
            return "(%s)%s" % (dice.choice(list(NAMED)), self.value(0))
        if pick < 0.86:
            return self.element()
        if pick < 0.90:
            name = self.known(given=True)
            return dice.choice(["(%s ? %s : %s)" % (less(), less(), less()), "%s++" % name, "--%s" % name, "(%s = %s)" % (name, less()), "(%s += %s)" % (name, less())])
        return self.call(depth - 1)

    def call(self, depth, value=True):
        if self.clean:
            # a function whose arrays are there, and one with an answer where something reads it
            arrays = {kind: name for scope in self.scopes for name, (kind, sizes) in scope.items() if len(sizes) == 1}
            found = [name for name, (answer, kinds) in sorted(self.types.items()) if (answer != "void" or not value) and all(not array or kind in arrays for kind, array in kinds)]
            if not found:
                return "(%s)" % self.value(0) if value else "%s = 5" % self.known(given=True)
            name = self.dice.choice(found)
            return "%s(%s)" % (name, ", ".join(arrays[kind] if array else self.value(depth) for kind, array in self.types[name][1]))
        name = self.dice.choice(sorted(self.functions)) if self.functions and not self.odd() else self.dice.choice(["f1", "f9"])
        parameters = self.functions.get(name, [0])
        arguments = [self.known(array=True) if sizes else self.value(depth) for sizes in parameters]
        return "%s(%s)" % (name, ", ".join(arguments[:len(arguments) - self.odd()]))

    def group(self, sizes):
        """First values in braces for the sizes, some of them left out, and some rows with no braces of their own."""
        dice = self.dice
        if len(sizes) == 1 or self.odd(5):
            return "{%s}" % ", ".join(dice.choice(["0", "0", "1", "2u", "-1", "3" if self.clean else self.value(0)]) for _ in range(dice.randrange(int(sizes[0]) + 1 + self.odd(8))))
        rows = [self.group(sizes[1:]) for _ in range(dice.randrange(int(sizes[0]) + 1 + self.odd(8)))]
        return "{%s%s}" % (", ".join(rows), dice.choice(["", "", ","]) if rows or self.odd(4) else "")

    def array(self, words):
        dice, name = self.dice, self.fresh()
        kind = dice.choice(list(NAMED))
        sizes = [str(dice.randrange(1, 4)) for _ in range(dice.choice([1, 1, 2, 3]))]
        first = " = " + self.group(sizes) if dice.random() < 0.6 or "const" in words else ""
        shown = list(sizes)
        if self.clean and self.rare(5) and first.strip(" ={},"):
            shown[0] = ""
        elif self.clean and self.rare(5) and "const" not in words:
            shown[0], first = "(int)%s + 1" % self.known(), dice.choice(["", " = {0}"])
        if "const" in words:
            self.constants.add(name)
        if self.odd(4):
            shown[0] = dice.choice(["", "", "0", "-1", "4ull", self.known(), self.known() + " + 1"])
        self.scopes[-1][name] = (kind, sizes)
        return "%s%s %s%s%s;" % (words, kind, name, "".join("[%s]" % size for size in shown), first)

    def declared(self):
        dice, words = self.dice, self.dice.choice(WORDS)
        if dice.random() < 0.3:
            return self.array(words)
        kind, parts = dice.choice(list(NAMED)), []
        for _ in range(dice.choice([1, 1, 1, 2, 3])):
            name = self.fresh()
            parts.append(name + (" = " + self.value(2) if dice.random() < 0.7 or "const" in words or self.clean else ""))
            self.scopes[-1][name] = (kind, [])
            if "const" in words:
                self.constants.add(name)
        return "%s%s %s;" % (words, kind, ", ".join(parts))

    def out(self):
        dice, name = self.dice, self.known()
        form = NAMED[self.shape(name)[0]] if not self.odd(6) else dice.choice(["%u", "%lld", "%i", "%x"])
        given = self.known(given=True)
        if self.clean:
            return dice.choice(['printf("%s\\n", %s);' % (form, name), 'printf("%s\\n", %s);' % (form, name), 'printf("%%d\\n", %s < 3);' % name, 'printf("%%i\\n", (int)%s + 1);' % name,
                                'printf("%%i\\n", (int)(%s += 2));' % given, 'printf("%%i\\n", %s ? -(int)%s : (int32_t)%s);' % (name, name, self.element()), 'printf("some\\ttext\\n");',
                                'puts("a line");', 'fputs("a \\"text\\"", stdout);', 'fprintf(stdout, "x");'])
        return dice.choice(['printf("%s\\n", %s);' % (form, name), 'printf("%s\\n", %s);' % (form, name), 'printf("%%d\\n", %s < 3);' % name, 'printf("%%i\\n", %s + 1);' % name,
                            'printf("%%i\\n", (%s += 2));' % name, 'printf("%%i\\n", %s ? -%s : f1(%s, 2)[0]);' % (name, name, name), 'printf("some\\ttext\\n");', 'printf("100%\\n");', 'puts("a line");',
                            'fputs("a \\"text\\"", stdout);', 'fputs("what??", stdout);', 'fprintf(stdout, "x");', 'printf("%d %d\\n", 1, 2);'])

    def simple(self):
        dice, pick = self.dice, self.dice.random()
        operators = ["+=", "-=", "*=", "/=", "%=", "&=", "|=", "^=", "<<=", ">>="]
        if pick < 0.30:
            return self.declared()
        name, other = self.known(given=True), self.known(given=True)
        if pick < 0.52:
            return dice.choice(["%s = %s;" % (name, self.value(2)), "%s %s %s;" % (name, dice.choice(operators), self.value(1)), "%s = %s = %s;" % (name, other, self.value(1)),
                                dice.choice(["%s++;", "%s--;", "++%s;", "--%s;"]) % name, "%s = %s = %s = %s;" % (name, self.element(given=True), other, self.value(0))])
        if pick < 0.66:
            item, second = self.element(given=True), self.element(given=True)
            return dice.choice(["%s = %s;" % (item, self.value(1)), "%s %s %s;" % (item, dice.choice(operators), self.value(1)), "%s++;" % item, "--%s;" % item, "%s = %s = 3;" % (item, second)])
        if pick < 0.82:
            return self.out()
        if pick < 0.90:
            return self.call(1, value=False) + ";"
        if self.clean:
            own = [name for scope in self.scopes for name, (_, sizes) in scope.items() if sizes and name[0] == "x" and name not in self.constants]
            return dice.choice([self.filled(own), "exit(%s);" % self.value(0), "abort();", ";"])
        name = self.known(array=True)
        return dice.choice(["memset(%s, %s, sizeof(%s));" % (name, dice.choice(["0", "255", "-1", "300", "x1"]), name if not self.odd() else "a1"), "exit(%s);" % self.value(0), "abort();", ";", "exit();",
                            "memset(%s, 0, 4);" % name, "%s;" % self.value(1), "goto end;"])

    def filled(self, own):
        """A fill of one of the arrays `own`, or an empty statement."""
        name = self.dice.choice(own) if own else ""
        return "memset(%s, %s, sizeof(%s));" % (name, self.dice.choice(["0", "255", "-1", "300"]), name) if own else ";"

    def block(self, depth, looping, answers):
        self.scopes.append({})
        lines = [line for _ in range(self.dice.choice([0, 1, 2, 3])) for line in self.statement(depth, looping, answers)]
        self.scopes.pop()
        return ["{"] + ["    " + line for line in lines] + ["}"]

    def body(self, depth, looping, answers):
        """A block, or one statement alone, which has a scope too."""
        if self.dice.random() < 0.75:
            return self.block(depth, looping, answers)
        self.scopes.append({})
        lines = ["    " + line for line in self.statement(0, looping, answers)]
        self.scopes.pop()
        return lines

    def statement(self, depth, looping, answers):
        dice, pick = self.dice, self.dice.random()
        before = [dice.choice(NOTES)] if self.rare(7) else []
        after = " " + dice.choice(NOTES) if self.rare(7) else ""
        if depth <= 0 or pick < 0.55:
            jumps = ["return%s;" % (" " + self.value(1) if answers or self.odd() else "")] + (["break;", "continue;"] if looping or self.odd() else [])
            return before + [(dice.choice(jumps) if self.rare(9) else self.simple()) + after]
        if pick < 0.68:
            lines = ["if (%s)%s" % (self.value(2), after)] + self.body(depth - 1, looping, answers)
            for _ in range(dice.choice([0, 0, 1, 2])):
                lines += ["else if (%s)" % self.value(1)] + self.body(depth - 1, looping, answers)
            return before + lines + (["else"] + self.body(depth - 1, looping, answers) if dice.random() < 0.4 else [])
        if pick < 0.76:
            return before + ["while (%s)" % dice.choice([self.value(2), "1", "0"])] + self.body(depth - 1, True, answers)
        if pick < 0.94:
            self.scopes.append({})
            name = self.fresh()
            kind = dice.choice(list(NAMED))
            first = dice.choice(["%s %s = 0" % (kind, name), "%s %s = 0, %sb = 1" % (kind, name, name), "%s = 1" % self.known(), "", "%s = 1, %s = 2" % (self.known(), self.known()), "%s %s" % (kind, name),
                                 "const %s %s = 1" % (kind, name), "register %s %s = 3" % (kind, name)] + ["%s %s = 0" % (kind, name)] * 6)
            self.scopes[-1][name] = (kind, [])
            if self.clean:
                first = dice.choice(["%s %s = 0" % (kind, name), "%s %s = 0, %sb = 1" % (kind, name, name), "register %s %s = 3" % (kind, name)])
            step = dice.choice(["%s++" % name, "%s++" % name, "%s += 2" % name, "", "%s++, %s--" % (name, self.known(given=True)), self.call(0, value=False)] + ["break"] * (not self.clean))
            lines = ["for (%s; %s; %s)%s" % (first, dice.choice(["%s < 3" % name, "%s < 3" % name, "", self.value(1), "1"]), step, after)] + self.body(depth - 1, True, answers)
            self.scopes.pop()
            return before + lines
        return before + self.block(depth - 1, looping, answers)

    def parameter(self, at):
        dice = self.dice
        name = "p%d" % at if not self.odd(30) else "p0"
        kind, words = dice.choice(list(NAMED)), dice.choice(["", "", "", "const ", "register "])
        if "const" in words:
            self.constants.add(name)
        else:
            self.constants.discard(name)
        if dice.random() < 0.65:
            self.scopes[-1][name] = (kind, [])
            return "%s%s %s" % (words, kind, name), 0
        self.scopes[-1][name] = (kind, ["3"])
        return "%s%s %s" % (words, kind, dice.choice(["*%s", "*const %s", "%s[]", "%s[3]", "%s[0]", "%s[x1]", "(*%s)[3]", "%s[][3]", "%s[2][3]", "%s[2][0]", "*%s[2]"][:4 if self.clean or not self.odd(3) else 11]) % name), 1

    def function(self, at):
        dice = self.dice
        name = "f%d" % at if not self.odd() else dice.choice(["f1", "sin", "main", "len", "strlenf"])
        self.scopes.append({})
        made = [self.parameter(one) for one in range(dice.randrange(4))]
        answer = dice.choice(["void"] + list(NAMED))
        words = dice.choice(["", "", "", "static ", "extern ", "static inline ", "extern inline "] + ["inline ", "const static "] * (not self.clean))
        shown = ", ".join(one for one, _ in made) or dice.choice(["void", ""])
        head = "%s%s %s(%s)" % (words, answer, name, shown)
        self.functions[name] = [sizes for _, sizes in made]
        lines = ([dice.choice(NOTES)] if self.rare(3) else []) + ([head + ";"] if self.rare(5) else [])
        inner = self.started() + [line for _ in range(dice.randrange(1, 5)) for line in self.statement(2, False, answer != "void")]
        kinds = {one: (kind, bool(sizes)) for one, (kind, sizes) in self.scopes[-1].items()}
        end = ["    return %s;" % self.value(1)] if answer != "void" and not self.odd(12) else []
        self.scopes.pop()
        self.types[name] = (answer, [kinds["p%d" % one] for one in range(len(made)) if "p%d" % one in kinds])
        return lines + ([head] if not self.odd(15) else [head + ";"]) + (["{"] + ["    " + line for line in inner] + end + ["}"] if not self.odd(15) else [])

    def started(self):
        """The first declarations of a function without faults: a variable and an array that the others can use."""
        if not self.clean:
            return []
        names = [self.fresh(), self.fresh()]
        kinds = [self.dice.choice(list(NAMED)) for _ in names]
        self.scopes[-1].update({names[0]: (kinds[0], []), names[1]: (kinds[1], ["3"])})
        return ["%s %s = 4;" % (kinds[0], names[0]), "%s %s[3] = {1, 2};" % (kinds[1], names[1])]

    def outside(self):
        dice, name = self.dice, self.fresh()
        kind, words = dice.choice(list(NAMED)), dice.choice(["", "", "static ", "const ", "static const ", "extern "])
        words = words.replace("extern ", "") if self.clean else words
        if "const" in words:
            self.constants.add(name)
        self.scopes[0][name] = (kind, [])
        made = dice.choice((["%s"] if "const" not in words else []) + ["%s = 3", "%s = -(2 + 1)"] + ["%s = x1", "%s, x7 = 2", "%s = 1, %s"] * (not self.clean)).replace("%s", name)
        if dice.random() < 0.35:
            sizes = [str(dice.randrange(1, 4)) for _ in range(dice.choice([1, 2]))]
            self.scopes[0][name] = (kind, sizes)
            made = name + "".join("[%s]" % size for size in sizes) + dice.choice([" = " + self.group(sizes)] + ([] if self.clean else ["", " = {x1}", " = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10}"]))
        return ["%s%s %s;%s" % (words, kind, made, " " + dice.choice(NOTES) if self.rare(6) else "")]

    def source(self):
        dice = self.dice
        lines = ([dice.choice(NOTES)] + dice.choice([[], [""]]) if self.rare(3) else []) + ["#include <stdio.h>", "#include <stdint.h>"] + (["#include <math.h>"] if self.rare(4) else [])
        lines += ["#define X 1"] if self.odd() else []
        for at in range(1, dice.randrange(2, 5)):
            lines += [""] + (self.outside() if dice.random() < 0.45 else self.function(at))
        for _ in range(1 + self.odd(25)):
            self.scopes.append({})
            inner = self.started() + [line for _ in range(dice.randrange(1, 7)) for line in self.statement(3, False, True)]
            self.scopes.pop()
            lines += ["", dice.choice(["int main(void)", "int main(void)", "int main()", "main()"]), "{"] + ["    " + line for line in inner] + dice.choice([["    return 0;"], [], ["    return 1;"]]) + ["}"]
        lines += [dice.choice(NOTES)] if self.rare(4) else []
        lines += self.outside() if self.odd(6) else []
        return "\n".join(lines) + "\n"


def units(count, seed):
    """Random whole sources of C. Each second one has no fault. One in four of the others then lacks a token, or has one twice."""
    for at in range(count):
        dice = random.Random("units %d %d" % (seed, at))
        clean = at % 2 == 0
        made = Unit(dice, clean).source()
        if dice.random() < 0.25 and not clean:
            parts = re.findall(r"\w+|\s+|[^\w\s]", made)
            place = dice.randrange(len(parts))
            parts[place] = dice.choice(["", parts[place] * 2, dice.choice(["{", "}", ";", "(", ")", ",", "int", "else"])])
            made = "".join(parts)
        yield "units_%d_%d" % (seed, at), "c", made


def exact():
    """The whole sources of the exact cases in lng_check_test.sh. Each one is the first word of a call of `ran`."""
    script = (TOP / "utils" / "test" / "src" / "lng" / "lng_check_test.sh").read_text(encoding="utf-8")
    signs = {"n": "\n", "t": "\t", "\\": "\\", "047": "'"}
    for at, found in enumerate(re.finditer(r"^ran '([^']*)' '", script, re.M)):
        yield "exact_%d" % at, "c", re.sub(r"\\(047|.)", lambda sign: signs[sign.group(1)], found.group(1))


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
            moves.fuzzstep(count, seed), moves.fuzzfile(count, seed), moves.fuzzwide(count, seed), moves.fuzzedge(count, seed), moves.stops(), texts(count * 5, seed), values(count * 5, seed), typed(count * 5, seed), units(count * 10, seed), exact()]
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
    if a.command == "programs":
        jobs = [(language, paths) for language, paths in jobs if language == "c"]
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
                        ("values", "the value of each expression of C with its types, or its question"),
                        ("programs", "the program of each source of C, or its questions")):
        p = same.add_parser(name, help=said_)
        p.add_argument("--count", type=int, default=100, help="how many random programs of each kind")
        p.add_argument("--seed", type=int, default=1, help="the seed, which gives the same programs each time")
        p.add_argument("--shown", type=int, default=6, help="how many differences the command shows")
        p.set_defaults(fn=cmd_same)
