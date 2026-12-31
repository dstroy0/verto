# verto - Copyright (C) 2026 Douglas Quigg (dstroy0) <dquigg123@gmail.com>
# SPDX-License-Identifier: AGPL-3.0-or-later OR LicenseRef-Commercial OR LicenseRef-Educational
# The copies of a text whose bytes are the text's own length, each one kept to the room of the place it goes to.
#
# A copy here is memor.cpy, and its bytes count the text with cellul.len under POOL_BYTES, the pool's whole size, or
# under PLATFORM_TEXT_TO_TERMINATOR. That count has no bound but the text's own end. Thus such a copy is sound only
# where the place holds the text. The length counts either in the copy's bytes or in a name that the function sets to it
# before. A function that returns such a count gives an open length too, here and in the deps.
#
# The check reads two forms of a call. One gives the entry the address of its record. The other is EMBED_CALL with the
# entry and the type of its record. A copy in a third form is an error, since the check cannot read it.
#
# clang's own reading of each file gives the type of the place and of the text. An array that goes into an array no
# smaller passes. A literal that its place holds passes too. Every other copy needs a row of bounds_read.tsv. The row
# says why a person who read the copy found it sound, or puts it among the copies that no one read yet. The unread rows
# may not pass the ceiling that the file states.
#
# Each row names the file, the function, the place and the text. A bounded row also holds a digest of the function's
# text up to the copy's end, its white space left out. A check that bounds a copy comes before it. Thus a change to that
# text asks for a new read, as a change to the names does.
#
# A reason rests on a buffer, a constant, a contract of a header or a check before the copy. Other repositories call the
# functions of this one, and a reason about the callers in this tree says nothing of them. Thus a reason can name a
# caller only where the function is static, and where it names no other file. A static function can get its arguments
# from a public one. Its reason then names the file of the caller, and the second condition refuses it.
#
# Each run first reads SAMPLE, a small text with each form. The run ends with 1 where the open copies that it finds
# there are not the ones that SAMPLE has.
#
# The run ends with 1 in seven more cases. A copy has a form that the check does not read. A copy has no row, or a
# bounded copy changed since its read. A row matches no copy, or the unread pass their ceiling. A reason rests on
# callers that it cannot know. Or clang reads a file with an error.
#
# --rows prints a row for each copy that has none, to fill in and add.
#
# The compile commands come from utils/maint/engine/clangd_database.py, which needs no build. clang's library comes from
# the libclang package where pip put it. Else it comes from the newest LLVM of the system.
import argparse
import ctypes
import glob
import hashlib
import json
import multiprocessing
import os
import re
import subprocess
import sys

ROOT = os.path.dirname(os.path.abspath(__file__))
while (ROOT != os.path.dirname(ROOT)) and not os.path.isfile(os.path.join(ROOT, "repotools.toml")):
    ROOT = os.path.dirname(ROOT)

TREES = ("includes", "src")
READ = os.path.join(ROOT, "utils", "maint", "source", "bounds_read.tsv")
DATABASE = os.path.join(ROOT, "build", "bounds", "compile_commands.json")
START = re.compile(r"memor\.cpy\(\s*&\(MemoriaCfg\)\s*\{|EMBED_CALL\(\s*memor\.cpy\s*,\s*MemoriaCfg\s*,")
COPY = re.compile(r"\bmemor\.cpy\s*[(,]")
FIELD = re.compile(r"\.(dst|src|bytes)\s*=\s*")
UNBOUNDED = re.compile(r"(?:cellul\.len\(\s*&\(CatenaFinitaCfg\)\s*\{|"
                       r"EMBED_CALL\(\s*cellul\.len\s*,\s*CatenaFinitaCfg\s*,)"
                       r"[^{};]*\.cap\s*=\s*(?:POOL_BYTES|PLATFORM_TEXT_TO_TERMINATOR)\b")
RETURN = re.compile(r"\breturn\b[^;]*;")
# the head of a function at the margin, with any count of parameters, each of them a pointer to a function or not
HEAD = re.compile(r"^[A-Za-z_][\w *]*?[ *](\w+)\((?:[^;{}()]|\([^()]*\))*\)\s*$", re.M)
CEILING = re.compile(r"^# unread ceiling: (\d+)$")
# Each function whose name starts with open_ copies by an open length. The copy of other_form has a form of its own.
SAMPLE = "\n".join((
    "embed_word sample_length(const char *text)",
    "{",
    "    return EMBED_CALL(cellul.len, CatenaFinitaCfg, .src = text, .cap = PLATFORM_TEXT_TO_TERMINATOR);",
    "}",
    "void open_entry(char *place, const char *text)",
    "{",
    "    memor.cpy(&(MemoriaCfg){",
    "        .dst = place, .src = text, .bytes = cellul.len(&(CatenaFinitaCfg){.src = text, .cap = POOL_BYTES})});",
    "}",
    "static char *open_name(const char *text, int (*order)(const void *, const void *))",
    "{",
    "    const embed_word length =",
    "        EMBED_CALL(cellul.len, CatenaFinitaCfg, .src = text, .cap = PLATFORM_TEXT_TO_TERMINATOR);",
    "    EMBED_CALL(memor.cpy, MemoriaCfg, .dst = &place[(at + 1u)], .src = text, .bytes = length + 1u);",
    "}",
    "void open_function(char *place, const char *text)",
    "{",
    "    EMBED_CALL(memor.cpy, MemoriaCfg, .dst = place, .src = text, .bytes = sample_length(text) + 1u);",
    "}",
    "void closed(char *place, const char *text)",
    "{",
    "    const embed_word length = EMBED_CALL(cellul.len, CatenaFinitaCfg, .src = text, .cap = NAME_BYTES);",
    "    EMBED_CALL(memor.cpy, MemoriaCfg, .dst = place, .src = text, .bytes = length);",
    "}",
    "void other_form(const MemoriaCfg *copy)",
    "{",
    "    memor.cpy(copy);",
    "}",
    ""))
CALLER = re.compile(r"\bcall(?:er|ers|s)\b", re.I)
SOURCE = re.compile(r"\b(\w+\.c)\b")


def squash(text):
    """a text with its runs of white space removed, for a compare that a reflow leaves alone"""
    return re.sub(r"\s+", "", text)


def balanced(text, at):
    """the text from `at`, just past the opening of a record, to the brace or the parenthesis that closes it"""
    depth = 1
    for end in range(at, len(text)):
        if text[end] in "{(":
            depth += 1
        elif text[end] in "})":
            depth -= 1
            if depth == 0:
                return text[at:end]
    return text[at:]


def fields(body):
    """the dst, src and bytes of a record, each at the record's own depth"""
    found = {}
    marks = []
    depth = 0
    for at, byte in enumerate(body):
        if byte in "({[":
            depth += 1
        elif byte in ")}]":
            depth -= 1
        elif (byte == ".") and (depth == 0):
            match = FIELD.match(body, at)
            if match:
                marks.append((match.group(1), match.end(), at))
    for index, (name, start, _) in enumerate(marks):
        stop = marks[index + 1][2] if index + 1 < len(marks) else len(body)
        found[name] = " ".join(body[start:stop].split()).rstrip(", ")
    return found


def function_of(text, offset):
    """the function whose head comes last before `offset`, where its body starts, and whether it is static"""
    name, start, static = "", 0, False
    for match in HEAD.finditer(text, 0, offset):
        # EMBED_INLINE is static inline
        name, start, static = match.group(1), match.end(), match.group(0).startswith(("static ", "EMBED_INLINE "))
    return name, start, static


def outside(copy, reason):
    """whether the reason of a copy rests on callers that the tree does not know"""
    others = set(SOURCE.findall(reason)) - {os.path.basename(copy["path"])}
    return bool(CALLER.search(reason)) and ((not copy["static"]) or bool(others))


def unbounded(open_length, bytes_text, body):
    """whether the bytes count a text under the pool's whole size, in the copy or through a name that the body sets"""
    if open_length.search(bytes_text):
        return True
    for name in set(re.findall(r"[A-Za-z_]\w*", bytes_text)):
        # a name set as a variable, not a field of a record that a call takes, `.name =` or `->name =`
        for match in re.finditer(r"(?<![\w.>])" + re.escape(name) + r"\s*=(?!=)", body):
            setting = body[match.end():body.find(";", match.end())]
            if open_length.search(setting):
                return True
    return False


def sources(trees):
    """the path under the root, with / on each system, and the text of each C source of the trees"""
    for tree in trees:
        for folder, folders, names in os.walk(os.path.join(ROOT, tree)):
            folders.sort()
            for name in sorted(names):
                if name.endswith((".c", ".h")):
                    path = os.path.relpath(os.path.join(folder, name), ROOT).replace(os.sep, "/")
                    yield path, open(os.path.join(ROOT, path), encoding="utf-8", errors="replace").read()


def returned(text):
    """the functions of a text that return an open length"""
    names = {function_of(text, match.start())[0] for match in RETURN.finditer(text) if UNBOUNDED.search(match.group(0))}
    return names - {""}


def open_pattern(names):
    """the pattern of an open length: a count to the end of a text, or a call of a function that returns such a count"""
    called = r"|\b(?:" + "|".join(sorted(names)) + r")\s*\(" if names else ""
    return re.compile(UNBOUNDED.pattern + called)


def open_lengths():
    """the pattern of an open length, with the functions of this repository and of its deps"""
    trees = list(TREES)
    for dep in sorted(glob.glob(os.path.join(ROOT, "deps", "*"))):
        trees += [os.path.join(dep, tree) for tree in TREES]
    names = set()
    for _, text in sources(trees):
        names |= returned(text)
    return open_pattern(names)


def candidates(texts, open_length):
    """each copy whose bytes count a text without bound: its file, line, function, place, text and order in it. Then the
    count of every copy, and the place of each one whose form the check does not read"""
    found, copies, unknown = [], 0, []
    for path, text in texts:
        spans = [match.span() for match in START.finditer(text)]
        for match in COPY.finditer(text):
            copies += 1
            if not any(start <= match.start() < end for start, end in spans):
                unknown.append("%s:%d" % (path, text.count("\n", 0, match.start()) + 1))
        seen = {}
        for match in START.finditer(text):
            copy = fields(balanced(text, match.end()))
            if not {"dst", "src", "bytes"} <= set(copy):
                continue
            function, start, static = function_of(text, match.start())
            if not unbounded(open_length, copy["bytes"], text[start:match.start()]):
                continue
            key = (function, squash(copy["dst"]), squash(copy["src"]))
            seen[key] = seen.get(key, 0) + 1
            # The function's text from its head to the copy's end, its white space left out. A read of the
            # copy rests on it, since a check that bounds the copy comes before it
            end = text.find(";", match.end())
            digest = hashlib.sha256(squash(text[start:end]).encode("utf-8")).hexdigest()[:16]
            found.append({"path": path, "line": text.count("\n", 0, match.start()) + 1, "function": function,
                          "dst": copy["dst"], "src": copy["src"], "order": seen[key], "digest": digest,
                          "static": static})
    return found, copies, unknown


def sample_read():
    """whether the check reads SAMPLE right: its open copies, the count of its copies, and its one unknown form"""
    found, copies, unknown = candidates([("sample", SAMPLE)], open_pattern(returned(SAMPLE)))
    names = [match.group(1) for match in HEAD.finditer(SAMPLE)]
    line = SAMPLE.count("\n", 0, SAMPLE.index("memor.cpy(copy)")) + 1
    return (([copy["function"] for copy in found] == [name for name in names if name.startswith("open_")])
            and (len(found) == 3) and (copies == 5) and (unknown == ["sample:%d" % line]))



def library():
    """clang's library, from pip's libclang package where it is there, else from the newest LLVM of the system"""
    import clang.cindex as cindex
    try:
        cindex.Index.create()
        return cindex
    except cindex.LibclangError:
        pass
    # Debian and Ubuntu put it under each LLVM's own folder, as libclang-N.so.1 or libclang.so.1
    found = sorted(set(glob.glob("/usr/lib/llvm-*/lib/libclang-*.so.1") +
                       glob.glob("/usr/lib/llvm-*/lib/libclang.so.1")),
                   key=lambda path: int(re.search(r"llvm-(\d+)", path).group(1)))
    if not found:
        raise SystemExit("bounds_check: no libclang: pip install libclang")
    cindex.Config.set_library_file(found[-1])
    return cindex


def database():
    """the compile commands of every source, written by clangd_database.py: each file's flags"""
    os.makedirs(os.path.dirname(DATABASE), exist_ok=True)
    words = [sys.executable, "-I", os.path.join(ROOT, "utils", "maint", "engine", "clangd_database.py"), "--out",
             DATABASE, "--no-toolchain"]
    for tree in TREES:
        words += ["--under", tree]
    subprocess.run(words, check=True, stdout=subprocess.DEVNULL)
    flags = {}
    for entry in json.load(open(DATABASE, encoding="utf-8")):
        words = entry.get("arguments") or entry["command"].split()
        path = os.path.normpath(os.path.join(entry["directory"], entry["file"]))
        name = os.path.relpath(path, ROOT).replace(os.sep, "/")
        flags[name] = [word for word in words[1:] if not word.endswith((".c", ".o")) and word not in ("-c", "-o")]
    return flags


def kind(cindex, cursor):
    """the type of an expression: an array's bytes, `literal N` for a string literal's, or `ptr`"""
    if cursor.kind == cindex.CursorKind.STRING_LITERAL:
        return "literal " + str(cursor.type.get_canonical().get_size())
    canonical = cursor.type.get_canonical()
    if canonical.kind == cindex.TypeKind.CONSTANTARRAY:
        return str(canonical.get_size())
    return "ptr"


def written_at(cindex, location):
    """the file and the offset where a person wrote a place, which for an argument of a macro is the argument itself"""
    entry = cindex.conf.lib.clang_getFileLocation
    entry.argtypes = [cindex.SourceLocation, ctypes.POINTER(cindex.c_object_p)] + [ctypes.POINTER(ctypes.c_uint)] * 3
    entry.restype = None
    file, line, column, offset = cindex.c_object_p(), ctypes.c_uint(), ctypes.c_uint(), ctypes.c_uint()
    entry(location, ctypes.byref(file), ctypes.byref(line), ctypes.byref(column), ctypes.byref(offset))
    return cindex.File(file).name if file else None, offset.value


def typed(job):
    """the types of each copy's place and text in one file, from clang's reading of it"""
    path, words, copies = job
    cindex = library()
    unit = cindex.Index.create().parse(os.path.join(ROOT, path), args=words + ["-ferror-limit=0"])
    # a file that clang reads with an error gives types that no one can rest on, as where clang lacks its headers
    for diagnostic in unit.diagnostics:
        if diagnostic.severity >= cindex.Diagnostic.Error:
            for copy in copies:
                copy["error"] = "%s:%d: %s" % (path, diagnostic.location.line, diagnostic.spelling)
            break
    # clang counts a place in bytes
    text = open(os.path.join(ROOT, path), "rb").read()
    lines = {copy["line"]: copy for copy in copies}
    done = set()
    for cursor in unit.cursor.walk_preorder():
        start = cursor.extent.start
        if (start.file is None) or (os.path.normpath(start.file.name) != os.path.normpath(os.path.join(ROOT, path))):
            continue
        copy = lines.get(start.line)
        if (copy is None) or (cursor.kind != cindex.CursorKind.CALL_EXPR) or (start.line in done):
            continue
        done.add(start.line)
        for inner in cursor.walk_preorder():
            if not inner.kind.is_expression():
                continue
            begin, end = written_at(cindex, inner.extent.start), written_at(cindex, inner.extent.end)
            if (begin[0] is None) or (begin[0] != end[0]):
                continue
            spelled = squash(text[begin[1]:end[1]].decode("utf-8", "replace"))
            for name in ("dst", "src"):
                if spelled == squash(copy[name]):
                    got = kind(cindex, inner)
                    # The outer match is the pointer that the array decays to, and the inner one keeps the array's
                    # type. A type that is no pointer wins
                    if (name + "_type" not in copy) or (got != "ptr"):
                        copy[name + "_type"] = got
    return copies


def fits(copy):
    """whether clang's types alone show that the place holds the text"""
    dst, src = copy.get("dst_type", "?"), copy.get("src_type", "?")
    if not dst.isdigit():
        return False
    if src.isdigit():
        return int(src) <= int(dst)
    return src.startswith("literal ") and int(src.split()[1]) <= int(dst)


def key(copy):
    """what a row of bounds_read.tsv names: the file, the function, the place, the text and its order among the same"""
    return (copy["path"], copy["function"], squash(copy["dst"]), squash(copy["src"]), str(copy["order"]))


def rows():
    """the rows of bounds_read.tsv by what each names, with each one's verdict, digest and reason, and the ceiling"""
    read, ceiling = {}, None
    for line in open(READ, encoding="utf-8"):
        line = line.rstrip("\n")
        stated = CEILING.match(line)
        if stated:
            ceiling = int(stated.group(1))
        if (not line) or line.startswith("#"):
            continue
        parts = line.split("\t")
        if len(parts) != 8 or parts[5] not in ("bounded", "unread"):
            raise SystemExit("bounds_check: a row of bounds_read.tsv is not path, function, dst, src, order, "
                             "bounded or unread, digest, reason: " + line[:120])
        read[(parts[0], parts[1], squash(parts[2]), squash(parts[3]), parts[4])] = (parts[5], parts[6], parts[7])
    if ceiling is None:
        raise SystemExit("bounds_check: bounds_read.tsv states no unread ceiling")
    return read, ceiling


def main():
    parser = argparse.ArgumentParser(description="each copy of a text by its own length held to its place's room")
    parser.add_argument("--rows", action="store_true", help="print a row for each copy that has none")
    parser.add_argument("--jobs", type=int, default=os.cpu_count() or 1, help="the files read at once")
    args = parser.parse_args()
    if not sample_read():
        print("bounds_check: the check reads its own small text wrong")
        return 1
    found, copies, unknown = candidates(sources(TREES), open_lengths())
    for place in unknown:
        print("bounds_check: a copy in a form that the check does not read: " + place)
    if unknown:
        return 1
    flags = database()
    by_file = {}
    for copy in found:
        by_file.setdefault(copy["path"], []).append(copy)
    jobs = [(path, flags.get(path, []), copies) for path, copies in sorted(by_file.items())]
    with multiprocessing.Pool(max(1, args.jobs)) as pool:
        typed_copies = [copy for copies in pool.map(typed, jobs) for copy in copies]
    errors = sorted({copy["error"] for copy in typed_copies if "error" in copy})
    for error in errors:
        print("bounds_check: clang read a file with an error: " + error)
    if errors:
        return 1
    read, ceiling = rows()
    unlisted, changed, resting, matched = [], [], [], set()
    for copy in typed_copies:
        if fits(copy):
            continue
        if key(copy) not in read:
            unlisted.append(copy)
            continue
        matched.add(key(copy))
        verdict, digest, reason = read[key(copy)]
        if (verdict == "bounded") and outside(copy, reason):
            resting.append(copy)
        # a bounded row rests on the text before the copy, and a change to that text asks for a new read
        if (verdict == "bounded") and (digest != copy["digest"]):
            changed.append(copy)
    stale = sorted(set(read) - matched)
    unread = sum(1 for verdict, _, _ in read.values() if verdict == "unread")
    bounded = sum(1 for row in matched if read[row][0] == "bounded")
    passing = sum(1 for copy in typed_copies if fits(copy))
    print("bounds_check: %d copies, %d by a text's own length, %d fit by their types, %d read and bounded, %d unread "
          "of a ceiling of %d" % (copies, len(typed_copies), passing, bounded, unread, ceiling))
    for copy in unlisted + changed:
        print("  %s: %s:%d %s, %s into %s (%s into %s)" % (
            "no row" if copy in unlisted else "changed since its read", copy["path"], copy["line"], copy["function"],
            copy["src"], copy["dst"], copy.get("src_type", "?"), copy.get("dst_type", "?")))
        if args.rows:
            print("\t".join([copy["path"], copy["function"], copy["dst"], copy["src"], str(copy["order"]),
                             "bounded", copy["digest"], "WHY"]))
    for copy in resting:
        print("  a reason that rests on callers: %s:%d %s, %s into %s" % (copy["path"], copy["line"], copy["function"],
                                                                         copy["src"], copy["dst"]))
    for row in stale:
        print("  stale row, no copy matches it: %s %s %s into %s" % (row[0], row[1], row[3], row[2]))
    if unread > ceiling:
        print("  the unread rows number %d, past their ceiling of %d" % (unread, ceiling))
    elif unread < ceiling:
        print("  the unread rows number %d: lower the ceiling to that" % unread)
    return 1 if (unlisted or changed or resting or stale or (unread > ceiling)) else 0


if __name__ == "__main__":
    sys.exit(main())
