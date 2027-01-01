#!/usr/bin/env bash
# verto - Copyright (C) 2026 Douglas Quigg (dstroy0) <dquigg123@gmail.com>
# SPDX-License-Identifier: AGPL-3.0-or-later OR LicenseRef-Commercial OR LicenseRef-Educational
# lng_check_test.sh: lng_check_test (lng_check_test.c) built into build/lng and run. It grades src/lng/lng.c and
# src/lng/lng_lift.c on tables whose defects and findings the test states by hand. Its exit is the test's.
#
# lng_lift.c runs the lift that LngLift.lean holds. Lake builds that module into Lng_LngLift.a, and leanc links the
# test with it and with the Lean runtime. cc compiles each C source first.
#
#     utils/test/src/lng/lng_check_test.sh
#
# The programs lng_check and lng_move build with the same objects. Each runs on the tables of the tree, and on copies of them
# with one fault each. lng_check_faults.c gives the faults of the system.
#
# With LNG_COVERAGE=1, the sources of src/lng get the counters of gcov. The test gets them too, since it runs the functions
# of the ladder header. The counts stay beside the objects, and lng_coverage.sh reads them.
set -u

HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
TOP="$(cd "$HERE/../../../.." && pwd)"
source "$TOP/utils/tools/toolchain_where.sh"
source "$TOP/includes/build_sources.sh"
OUT="$TOP/build/lng"
# The objects hold machine code and not LTO data. The linker of leanc cannot read the LTO data of gcc. It then finds no
# main in the objects and links the main of a Lean tool in its place
OBJECTS="$OUT/lng_check_test_objects"
COVERAGE="${LNG_COVERAGE:-}"
PROGRAM="$OUT/lng_check_test"
CHECKER="$OUT/lng_check_tested"
MOVER="$OUT/lng_move_tested"
if [ -n "$COVERAGE" ]; then
    OBJECTS="$OUT/lng_coverage_objects"
    PROGRAM="$OUT/lng_check_test_coverage"
    CHECKER="$OUT/lng_check_coverage"
    MOVER="$OUT/lng_move_coverage"
    # the counts of an earlier run do not add to this one
    rm -rf "$OBJECTS"
fi
LNG="$TOP/theory/lng"
mkdir -p "$OUT" "$OBJECTS"

LEAN_PREFIX="$(cd "$LNG" && lean --print-prefix)" || { echo "  build failed: no Lean toolchain for theory/lng"; exit 2; }
(cd "$LNG" && lake build LngLift:static > /dev/null) || { echo "  build failed: LngLift did not build"; exit 2; }
# Lake names the archive Lng_LngLift.a on Windows and libLng_LngLift.a on every other system
ARCHIVE="$LNG/.lake/build/lib/Lng_LngLift.a"
[ -f "$ARCHIVE" ] || ARCHIVE="$LNG/.lake/build/lib/libLng_LngLift.a"
[ -f "$ARCHIVE" ] || { echo "  build failed: Lake wrote no archive of LngLift"; exit 2; }

# EXACT_TYPES_PLATFORM_PROGRAM holds flags, sources and libraries in one list. Each flag goes to every compile, each
# source becomes an object, and each library goes to the link
flags=(-I "$LEAN_PREFIX/include")
sources=("$HERE/lng_check_test.c" "$HERE/lng_check_faults.c" "$TOP/src/lng/lng.c" "$TOP/src/lng/lng_lift.c" "$TOP/src/lng/lng_check.c" "$TOP/src/lng/lng_source.c" "$TOP/src/lng/lng_value.c" "$TOP/src/lng/lng_expression.c" "$TOP/src/lng/lng_move.c" "${FILE_DEFS_FORMATS[@]}")
libraries=()
program=("${EXACT_TYPES_PLATFORM_PROGRAM[@]}")
at=0
while [ "$at" -lt "${#program[@]}" ]; do
    item="${program[$at]}"
    case "$item" in
    -I) flags+=(-I "${program[$((at + 1))]}"); at=$((at + 1)) ;;
    -l*)
        # leanc links with the folders of Lean's toolchain alone. A library therefore goes by the path of its archive
        archive="$(cc -print-file-name="lib${item#-l}.a")"
        if [ -f "$archive" ]; then libraries+=("$archive"); else libraries+=("$item"); fi
        ;;
    -*) flags+=("$item") ;;
    *) sources+=("$item") ;;
    esac
    at=$((at + 1))
done

# The Lean runtime needs the C library, and a program of Linux has none. The start of the C library thus takes the place
# of that of the platform. Then lng_check_entry.c enters the program
entry=()
if [ "$(uname -s)" = Linux ]; then
    sources=("$TOP/utils/test/src/lng/lng_check_entry.c" "${sources[@]}")
    entry=(-Wl,--allow-multiple-definition)
fi
# the stack that lng_program.sh reserves for a program of Windows
case "$(uname -s)" in
MINGW* | MSYS* | CYGWIN*) entry=(-Wl,--stack,8388608) ;;
esac

if [ -n "$COVERAGE" ]; then
    flags+=(-DLNG_COVERAGE)
    libraries+=("$(cc -print-file-name=libgcov.a)")
fi
# the functions whose faults lng_check_faults.c gives
wraps=()
for name in kfile_lines_read kfile_lines_table platform_text_bytes platform_folder_listed initialize_Lng_LngLift platform_file_read platform_cell_taken platform_process_ended; do
    wraps+=("-Wl,--wrap=$name")
done

objects=()
checked=()
moving=()
place=0
# each processor has one compile at a time
LANES="$(getconf _NPROCESSORS_ONLN 2>/dev/null || echo 4)"
lanes=()
lane_ended() {
    wait "${lanes[0]}" || { echo "  build failed: a source did not compile"; exit 2; }
    lanes=("${lanes[@]:1}")
}
for source in "${sources[@]}"; do
    # the place in front of the name keeps two sources with one name apart
    object="$OBJECTS/${place}_$(basename "${source%.c}").o"
    built=(-O2)
    case "$COVERAGE$source" in
    1"$TOP"/src/lng/* | 1*/lng_check_test.c) built=(-O0 -g --coverage -fprofile-update=atomic -fprofile-abs-path) ;;
    esac
    cc -std=c11 "${PLATFORM_LINUX_WORDS[@]+"${PLATFORM_LINUX_WORDS[@]}"}" -Wall -Wextra "${flags[@]}" "${built[@]}" -c -o "$object" "$source" &
    lanes+=("$!")
    [ "${#lanes[@]}" -lt "$LANES" ] || lane_ended
    # each program has the entry of its own source
    case "$source" in
    */lng_check.c) checked+=("$object") ;;
    */lng_check_test.c) objects+=("$object") ;;
    */lng_move.c) moving+=("$object") ;;
    *) objects+=("$object"); checked+=("$object"); moving+=("$object") ;;
    esac
    place=$((place + 1))
done
while [ "${#lanes[@]}" -gt 0 ]; do lane_ended; done
linked() {
    local program="$1"
    shift
    "$LEAN_PREFIX/bin/leanc" -o "$program" "${wraps[@]}" "$@" "$ARCHIVE" \
        "${entry[@]+"${entry[@]}"}" "${libraries[@]+"${libraries[@]}"}" || { echo "  build failed: $(basename "$program") did not link"; exit 2; }
}
linked "$PROGRAM" "${objects[@]}"
linked "$CHECKER" "${checked[@]}"
linked "$MOVER" "${moving[@]}"
cd "$TOP" || exit 2
"$PROGRAM" || exit $?

failures=0
# A run of the command after the first three words. Its exit is the second word, and its output has the third. The first
# word is the fault of the system, or - for none
expected() {
    local fault="$1" code="$2" text="$3" said got
    shift 3
    [ "$fault" = - ] && fault=""
    said="$(LNG_FAULT="$fault" "$@" 2>&1)"
    got=$?
    if [ "$got" -ne "$code" ] || [[ "$said" != *"$text"* ]]; then
        echo "FAIL $*: exit $got and not $code, or no text: $text"
        tail -n 3 <(echo "$said")
        failures=$((failures + 1))
    fi
}
expected - 2 "the pool gave no cell" "$PROGRAM" pool
expected - 2 "a word passes LNG_WORD_BYTES" "$PROGRAM" word
expected - 2 "a text passes the bound of its record" "$PROGRAM" record
expected - 2 "the target of a file passes the room for it" "$PROGRAM" target
expected - 2 "passes LNG_FEW_MAX words" "$PROGRAM" few
expected - 2 "a walk seeks more than 8 suffixes" "$PROGRAM" suffixes
expected text 2 "the pool gave no cell for the notes" "$PROGRAM" text
expected walk 2 "finds more paths than the first" "$PROGRAM" walk
expected runtime 0 "" "$PROGRAM" runtime
expected - 0 "0 defects" "$CHECKER"
expected read 2 "src/lng/transpiler_lng.tsv could not be read" "$CHECKER"
expected proof 0 "c has no proof file, theory/lng/Lng/c_lng.lean" "$CHECKER"
expected lines 2 "the lines of src/lng/transpiler_lng.tsv could not be read" "$CHECKER"

# a copy of what the checker reads, for one fault of its own, as the folder of the run
TREES="$OUT/lng_check_trees"
rm -rf "$TREES"
tree() {
    local top="$TREES/$1"
    mkdir -p "$top/src/lng" "$top/utils" "$top/theory/workbooks/transpiler" "$top/theory/lng/Lng"
    cp "$TOP"/src/lng/*_lng.tsv "$top/src/lng/"
    cp "$TOP/theory/workbooks/transpiler/gnascor.md" "$top/theory/workbooks/transpiler/"
    cp "$TOP"/theory/lng/Lng/{c,python}_lng.lean "$top/theory/lng/Lng/"
    cd "$top" || exit 2
}
# the row of the word $2 in the table $1 with its column $3 as $4
cell() {
    awk -F '\t' -v OFS='\t' -v word="$2" -v column="$3" -v value="$4" \
        'NR == 1 { for (at = 1; at <= NF; at += 1) if ($at == column) place = at } NR > 1 && $1 == word { $place = value } { print }' \
        "src/lng/$1" > cell.tsv && mv cell.tsv "src/lng/$1"
}
tree anchor && cell transpiler_lng.tsv rem anchor remaindex
expected - 1 "rem has the anchor remaindex, which the ladder has no anchor for" "$CHECKER"
tree no_anchors && sed '1s/\tanchor\t/\tanchors\t/' "$TOP/src/lng/transpiler_lng.tsv" > src/lng/transpiler_lng.tsv
expected - 1 "takes the anchor copy, and no one transpiler word has it" "$CHECKER"
tree another_type && cell transpiler_lng.tsv copy type gluing
expected - 1 "gnascor lists copy as a doing word and the table does not" "$CHECKER"
tree of_a_target && cell transpiler_lng.tsv copy target qasm
expected - 1 "gnascor lists copy as a doing word and the table does not" "$CHECKER"
tree no_proofs && rm theory/lng/Lng/c_lng.lean
expected - 0 "c has no proof file, theory/lng/Lng/c_lng.lean" "$CHECKER"
tree no_name && cp src/lng/c_lng.tsv src/lng/_lng.tsv
expected - 0 "_lng has no proof file" "$CHECKER"
tree no_table && rm src/lng/gnascor_hol_lng.tsv
expected - 2 "src/lng/gnascor_hol_lng.tsv could not be read" "$CHECKER"
# The transpiler: each input with a line that its reader of tokens must print. MOVED holds the inputs. printf writes a line
# feed for \n, a tab for \t and a carriage return for \r
MOVED="$OUT/lng_move_inputs"
rm -rf "$MOVED"
mkdir -p "$MOVED"
cd "$TOP" || exit 2
told() {
    local command="$1" language="$2" input="$3" said
    said="$(printf '%b' "$4")"
    printf '%b' "$input" > "$MOVED/input"
    expected - 0 "$said" "$MOVER" "$command" src/lng "$language" "$MOVED/input"
}
moved() { told tokens "$@"; }
valued() { told expressions "$@"; }
moved c '' 'end'
moved c 'a_1 = 0x1F;' 'name\t1\ta_1\nmark\t1\t=\nnumber\t1\t0x1F\nmark\t1\t;\nend'
moved c 'x <<= 3 < y' 'mark\t1\t<<=\nnumber\t1\t3\nmark\t1\t<\nname\t1\ty'
moved c '#  include\t<stdio.h>\r\nb' 'line\t1\t#include<stdio.h>\nname\t2\tb'
moved c 'a // b\nc' 'comment\t1\t1\t1\t0\t0\t0\t b\nname\t1\ta\nname\t2\tc'
moved c '  /* a\n\tb\n*/ c' 'comment\t1\t3\t2\t1\t1\t0\t a\\n\\tb\\n\nname\t3\tc'
moved c 'x; /**/ } /* \\ */ // d' 'comment\t1\t1\t1\t0\t1\t0\t\ncomment\t1\t1\t3\t0\t1\t1\t \\\\ \ncomment\t1\t1\t4\t0\t0\t1\t d'
moved c 'a /* b' 'name\t1\ta\nmark\t1\t/\nmark\t1\t*\nname\t1\tb'
moved c '"a\\n\\t\\"\\\\ /* b */" c' 'text\t1\ta\\n\\t"\\\\ /* b */\nname\t1\tc'
moved c '"a\\q" "b\nc' 'mark\t1\t"\nname\t1\ta\nmark\t1\t\\\\\nname\t1\tq'
moved c '"a\\' 'mark\t1\t"\nname\t1\ta\nmark\t1\t\\\\'
moved c 'a\\\r\nb\\ c\nd' 'name\t1\tab\nmark\t1\t\\\\\nname\t1\tc\nname\t3\td'
moved c '\xe2\x86\x92 \xc3\xa9$' 'mark\t1\t\xe2\x86\x92\nmark\t1\t\xc3\xa9\nmark\t1\t$'
moved python '"""a \\""" b\n"""\nc # d' 'comment\t1\t2\t0\t1\t1\t0\ta \\\\""" b\\n\ncomment\t3\t3\t1\t0\t0\t0\t d\nname\t3\tc'
moved python '"""a""" # b' 'comment\t1\t1\t0\t1\t1\t0\ta\ncomment\t1\t1\t1\t0\t0\t0\t b\nend'
moved python '"""a"""  ' 'comment\t1\t1\t0\t1\t1\t0\ta\nend'
moved python '"""a""" b' 'text\t1\t\ntext\t1\ta\ntext\t1\t\nname\t1\tb'
moved python 'x = """a"""' 'name\t1\tx\nmark\t1\t=\ntext\t1\t\ntext\t1\ta'
moved python '"""a\\' 'text\t1\t\nmark\t1\t"\nname\t1\ta\nmark\t1\t\\\\'
moved python '"""a \\b' 'text\t1\t\nmark\t1\t"\nname\t1\ta\nmark\t1\t\\\\\nname\t1\tb'
moved python '"""a"""\n"\\"' 'comment\t1\t1\t0\t1\t1\t0\ta\nmark\t2\t"'

# The reader of expressions: each input with what it prints. Each line has the place of a token, that of the token after its
# expression, and the records of the expression
valued c 'a + b * 2u - (c)' 'expression\t0\t9\t n:a n:b d:2:1:2u b:* b:+ n:c b:-\nexpression\t2\t9\t n:b d:2:1:2u b:* n:c b:-\nexpression\t4\t9\t d:2:1:2u n:c b:-\nexpression\t5\t9\t n:c u:-\nexpression\t6\t9\t n:c\nexpression\t7\t8\t n:c\nend'
valued c 'x = y += 3' 'expression\t0\t5\t n:x n:y d:3:0:3 =:+= =:=\nexpression\t2\t5\t n:y d:3:0:3 =:+=\nexpression\t4\t5\t d:3:0:3\nend'
valued c 'a ? b : c ? 1 : 2' 'expression\t0\t9\t n:a n:b n:c d:1:0:1 d:2:0:2 p p\nexpression\t2\t3\t n:b\nexpression\t4\t9\t n:c d:1:0:1 d:2:0:2 p\nexpression\t6\t7\t d:1:0:1\nexpression\t8\t9\t d:2:0:2\nend'
valued c 'a ? b , c' 'expression\t2\t3\t n:b\nexpression\t4\t5\t n:c\nend'
valued c 'a ? b' 'expression\t2\t3\t n:b\nend'
valued c 'a ? b : ;' 'expression\t2\t3\t n:b\nend'
valued c 'a = ;' 'end'
valued c 'f(a, b,) + g()' 'expression\t0\t11\t n:a n:b c:f:2 c:g:0 b:+\nexpression\t2\t3\t n:a\nexpression\t4\t5\t n:b\nexpression\t8\t11\t c:g:0\nend'
valued c 'f(a b)' 'expression\t2\t3\t n:a\nexpression\t3\t4\t n:b\nend'
valued c 'f(a' 'expression\t2\t3\t n:a\nend'
valued c 'm[i][2] m[1' 'expression\t0\t7\t n:i d:2:0:2 i:m:2\nexpression\t2\t3\t n:i\nexpression\t5\t6\t d:2:0:2\nexpression\t9\t10\t d:1:0:1\nend'
valued c 'm[)' 'end'
valued c '(uint32_t)-x++' 'expression\t0\t6\t n:x s:0 u:- t:word\nexpression\t1\t2\t n:uint32_t\nexpression\t3\t6\t n:x s:0 u:-\nexpression\t4\t6\t n:x s:0\nend'
valued c '(int)y--' 'expression\t0\t5\t n:y s:1 t:signed_word\nexpression\t1\t2\t n:int\nexpression\t3\t5\t n:y s:1\nend'
valued c '(unsigned long long int)7' 'expression\t0\t7\t d:7:0:7 t:wide\nexpression\t1\t2\t n:unsigned\nexpression\t2\t3\t n:long\nexpression\t3\t4\t n:long\nexpression\t4\t5\t n:int\nexpression\t6\t7\t d:7:0:7\nend'
valued c '(uint32_t x)' 'expression\t1\t2\t n:uint32_t\nexpression\t2\t3\t n:x\nend'
valued c '(uint32_t);' 'expression\t1\t2\t n:uint32_t\nend'
valued c '(a;' 'expression\t1\t2\t n:a\nend'
valued c '()' 'end'
valued c '!a ~b ++c' 'expression\t0\t2\t n:a u:!\nexpression\t1\t2\t n:a\nexpression\t2\t5\t n:b s:0 u:~\nexpression\t3\t5\t n:b s:0\nexpression\t4\t6\t n:c u:++\nexpression\t5\t6\t n:c\nend'
valued c '- ;' 'end'
valued c '0x7fffffff 0x80000000 0xffffffff 0x100000000 0x8000000000000000' 'expression\t0\t1\t d:2147483647:0:0x7fffffff\nexpression\t1\t2\t d:2147483648:1:0x80000000\nexpression\t2\t3\t d:4294967295:1:0xffffffff\nexpression\t3\t4\t d:4294967296:0:0x100000000\nexpression\t4\t5\t d:9223372036854775808:1:0x8000000000000000\nend'
valued c '9223372036854775807 9223372036854775808 18446744073709551615ull 18446744073709551616ull' 'expression\t0\t1\t d:9223372036854775807:0:9223372036854775807\nexpression\t2\t3\t d:18446744073709551615:1:18446744073709551615ull\nend'
valued c '12ll 0xFFll 5U 5l 010 0 0x 0b1 12u3 0xG' 'expression\t0\t1\t d:12:0:12ll\nexpression\t1\t2\t d:255:0:0xFFll\nexpression\t2\t3\t d:5:1:5U\nexpression\t5\t6\t d:0:0:0\nend'
valued c 'a && b || c' 'expression\t0\t5\t n:a n:b b:&& n:c b:||\nexpression\t2\t5\t n:b n:c b:||\nexpression\t4\t5\t n:c\nend'
valued c 'a + ;' 'end'
valued c 'a + * b' 'expression\t3\t4\t n:b\nend'
valued c 'struct x not' 'expression\t1\t2\t n:x\nend'
valued c '"text" + 1' 'expression\t2\t3\t d:1:0:1\nend'
valued c 'yield if else' 'expression\t0\t1\t n:yield\nexpression\t1\t2\t n:if\nexpression\t2\t3\t n:else\nend'
valued python 'a + b & 3 or c and not d < e' 'expression\t0\t12\t n:a n:b b:+ d:3:1:3 b:& n:c n:d n:e b:< u:not b:and b:or\nexpression\t2\t12\t n:b d:3:1:3 b:& n:c n:d n:e b:< u:not b:and b:or\nexpression\t4\t12\t d:3:1:3 n:c n:d n:e b:< u:not b:and b:or\nexpression\t5\t6\t n:or\nexpression\t6\t12\t n:c n:d n:e b:< u:not b:and\nexpression\t7\t8\t n:and\nexpression\t8\t12\t n:d n:e b:< u:not\nexpression\t9\t12\t n:d n:e b:<\nexpression\t11\t12\t n:e\nend'
valued python 'a < b < c' 'expression\t2\t5\t n:b n:c b:<\nexpression\t4\t5\t n:c\nend'
valued python 'a < b == c' 'expression\t2\t5\t n:b n:c b:==\nexpression\t4\t5\t n:c\nend'
valued python 'a if b else c if d else e' 'expression\t0\t9\t n:a n:b n:c n:d n:e p p\nexpression\t1\t2\t n:if\nexpression\t2\t3\t n:b\nexpression\t3\t4\t n:else\nexpression\t4\t9\t n:c n:d n:e p\nexpression\t5\t6\t n:if\nexpression\t6\t7\t n:d\nexpression\t7\t8\t n:else\nexpression\t8\t9\t n:e\nend'
valued python 'a if b' 'expression\t1\t2\t n:if\nexpression\t2\t3\t n:b\nend'
valued python 'a if b else' 'expression\t1\t2\t n:if\nexpression\t2\t3\t n:b\nexpression\t3\t4\t n:else\nend'
valued python 'not' 'end'
valued python 'not ;' 'end'
valued python 'x._length_ + abs(y) - int(a < b) + abs(x, y)' 'expression\t0\t22\t n:x f:length:word:1:x n:y z b:+ n:a n:b b:< a b:- n:x n:y c:abs:2 b:+\nexpression\t2\t22\t n:_length_ n:y z b:+ n:a n:b b:< a b:- n:x n:y c:abs:2 b:+\nexpression\t4\t22\t n:y z n:a n:b b:< a b:- n:x n:y c:abs:2 b:+\nexpression\t5\t22\t n:y n:a n:b b:< a b:- n:x n:y c:abs:2 b:+\nexpression\t6\t7\t n:y\nexpression\t8\t22\t n:a n:b b:< a u:- n:x n:y c:abs:2 b:+\nexpression\t9\t22\t n:a n:b b:< a n:x n:y c:abs:2 b:+\nexpression\t10\t22\t n:a n:b b:< n:x n:y c:abs:2 b:+\nexpression\t11\t14\t n:a n:b b:<\nexpression\t13\t14\t n:b\nexpression\t16\t22\t n:x n:y c:abs:2\nexpression\t18\t19\t n:x\nexpression\t20\t21\t n:y\nend'
valued python 'U32(5).add(x).neg().mul(1, 2)' 'expression\t2\t3\t d:5:1:5\nexpression\t7\t8\t n:x\nexpression\t14\t20\t d:1:1:1 d:2:1:2 c:mul:2\nexpression\t16\t17\t d:1:1:1\nexpression\t18\t19\t d:2:1:2\nend'
valued python 'I64(5) U64()' 'expression\t0\t4\t d:5:1:5 k:signed_wide\nexpression\t1\t4\t d:5:1:5\nexpression\t2\t3\t d:5:1:5\nexpression\t4\t7\t c:U64:0\nend'
valued python '(x := 5)' 'expression\t0\t5\t n:x d:5:1:5 f:set_value:signed_word:2:(\nexpression\t1\t2\t n:x\nexpression\t3\t4\t d:5:1:5\nend'
valued python '(x := 5' 'expression\t1\t2\t n:x\nexpression\t3\t4\t d:5:1:5\nend'
valued python '(x := )' 'expression\t1\t2\t n:x\nend'
valued python '(x, x := x + 1)[0]' 'expression\t0\t12\t n:x n:x d:1:1:1 b:+ f:before:signed_word:2:(\nexpression\t1\t2\t n:x\nexpression\t3\t4\t n:x\nexpression\t5\t8\t n:x d:1:1:1 b:+\nexpression\t7\t8\t d:1:1:1\nexpression\t10\t11\t d:0:1:0\nend'
valued python '(x, y := x + 1)[0]' 'expression\t1\t2\t n:x\nexpression\t3\t4\t n:y\nexpression\t5\t8\t n:x d:1:1:1 b:+\nexpression\t7\t8\t d:1:1:1\nexpression\t10\t11\t d:0:1:0\nend'
valued python '(x, y)' 'expression\t1\t2\t n:x\nexpression\t3\t4\t n:y\nend'
valued python '(x, x := x + 1)[1]' 'expression\t1\t2\t n:x\nexpression\t3\t4\t n:x\nexpression\t5\t8\t n:x d:1:1:1 b:+\nexpression\t7\t8\t d:1:1:1\nexpression\t10\t11\t d:1:1:1\nend'
valued python 'struct.unpack("i", struct.pack("i", x))[0]' 'expression\t0\t18\t n:x f:fit:signed_word:1:struct\nexpression\t12\t13\t n:x\nexpression\t16\t17\t d:0:1:0\nend'
valued python 'struct.unpack("q", struct.pack("q", x))[0]' 'expression\t0\t18\t n:x f:fit:signed_wide:1:struct\nexpression\t12\t13\t n:x\nexpression\t16\t17\t d:0:1:0\nend'
valued python 'struct.unpack("h", x)' 'expression\t6\t7\t n:x\nend'
valued python 'struct' 'end'
valued python 'ctypes.c_int32(x).value ctypes.c_int64(x + 1).value' 'expression\t0\t8\t n:x f:to_signed_word:signed_word:1:ctypes\nexpression\t2\t6\t n:x c:c_int32:1\nexpression\t3\t6\t n:x\nexpression\t4\t5\t n:x\nexpression\t7\t8\t n:value\nexpression\t8\t18\t n:x d:1:1:1 b:+ f:to_signed_wide:signed_word:1:ctypes\nexpression\t10\t16\t n:x d:1:1:1 b:+ c:c_int64:1\nexpression\t11\t16\t n:x d:1:1:1 b:+\nexpression\t12\t15\t n:x d:1:1:1 b:+\nexpression\t14\t15\t d:1:1:1\nexpression\t17\t18\t n:value\nend'
valued python 'ctypes.c_uint8(x).value' 'expression\t2\t6\t n:x c:c_uint8:1\nexpression\t3\t6\t n:x\nexpression\t4\t5\t n:x\nexpression\t7\t8\t n:value\nend'
valued python 'ctypes.c_int32(x).other' 'expression\t2\t6\t n:x c:c_int32:1\nexpression\t3\t6\t n:x\nexpression\t4\t5\t n:x\nexpression\t7\t8\t n:other\nend'
valued python 'ctypes.memset(a)' 'expression\t2\t6\t n:a c:memset:1\nexpression\t3\t6\t n:a\nexpression\t4\t5\t n:a\nend'
valued python 'ctypes.x' 'expression\t0\t1\t n:ctypes\nexpression\t2\t3\t n:x\nend'
valued python 'range(32).index(x)' 'expression\t0\t9\t n:x f:count:signed_word:1:32\nexpression\t1\t9\t d:32:1:32 n:x l:index:2\nexpression\t2\t3\t d:32:1:32\nexpression\t5\t9\t n:x c:index:1\nexpression\t6\t9\t n:x\nexpression\t7\t8\t n:x\nend'
valued python 'range(32).index(x,)' 'expression\t1\t10\t d:32:1:32 n:x l:index:2\nexpression\t2\t3\t d:32:1:32\nexpression\t5\t10\t n:x c:index:1\nexpression\t7\t8\t n:x\nend'
valued python 'range(32).index(x, y)' 'expression\t2\t3\t d:32:1:32\nexpression\t5\t11\t n:x n:y c:index:2\nexpression\t7\t8\t n:x\nexpression\t9\t10\t n:y\nend'
valued python 'range(32).index' 'expression\t0\t4\t d:32:1:32 c:range:1\nexpression\t1\t4\t d:32:1:32\nexpression\t2\t3\t d:32:1:32\nexpression\t5\t6\t n:index\nend'
valued python 'range(n)' 'expression\t0\t4\t n:n c:range:1\nexpression\t1\t4\t n:n\nexpression\t2\t3\t n:n\nend'
valued python 'range(32).other(x)' 'expression\t0\t9\t d:32:1:32 c:range:1 n:x l:other:2\nexpression\t1\t9\t d:32:1:32 n:x l:other:2\nexpression\t2\t3\t d:32:1:32\nexpression\t5\t9\t n:x c:other:1\nexpression\t6\t9\t n:x\nexpression\t7\t8\t n:x\nend'
valued python 'range(32)' 'expression\t0\t4\t d:32:1:32 c:range:1\nexpression\t1\t4\t d:32:1:32\nexpression\t2\t3\t d:32:1:32\nend'
valued python 'yield f(x)' 'expression\t0\t5\t n:x c:f:1 f:wait:signed_word:1:yield\nexpression\t1\t5\t n:x c:f:1\nexpression\t2\t5\t n:x\nexpression\t3\t4\t n:x\nend'
valued python 'yield f(x' 'expression\t3\t4\t n:x\nend'
valued python 'yield x' 'expression\t0\t1\t n:yield\nexpression\t1\t2\t n:x\nend'
valued python 'yield' 'expression\t0\t1\t n:yield\nend'
valued python 'fractions.Fraction(a, b)' 'expression\t0\t8\t n:a n:b f:ratio:signed_word:2:fractions\nexpression\t2\t8\t n:a n:b c:Fraction:2\nexpression\t4\t5\t n:a\nexpression\t6\t7\t n:b\nend'
valued python 'fractions.Fraction(a' 'expression\t4\t5\t n:a\nend'
valued python 'fractions.Fraction' 'expression\t0\t1\t n:fractions\nexpression\t2\t3\t n:Fraction\nend'
valued python 'fractions.other(a)' 'expression\t0\t6\t n:fractions n:a l:other:2\nexpression\t2\t6\t n:a c:other:1\nexpression\t3\t6\t n:a\nexpression\t4\t5\t n:a\nend'
valued python '(lambda a, b: struct.pack("i", int(fractions.Fraction(a, b))) and a - b * int(fractions.Fraction(a, b)))(x, y)' 'expression\t0\t46\t n:x n:y f:remainder:signed_word:2:(\nexpression\t1\t2\t n:lambda\nexpression\t2\t3\t n:a\nexpression\t4\t5\t n:b\nexpression\t12\t23\t n:a n:b f:ratio:signed_word:2:fractions a\nexpression\t13\t23\t n:a n:b f:ratio:signed_word:2:fractions\nexpression\t14\t22\t n:a n:b f:ratio:signed_word:2:fractions\nexpression\t16\t22\t n:a n:b c:Fraction:2\nexpression\t18\t19\t n:a\nexpression\t20\t21\t n:b\nexpression\t24\t25\t n:and\nexpression\t25\t40\t n:a n:b n:a n:b f:ratio:signed_word:2:fractions a b:* b:-\nexpression\t26\t40\t n:b u:- n:a n:b f:ratio:signed_word:2:fractions a b:*\nexpression\t27\t40\t n:b n:a n:b f:ratio:signed_word:2:fractions a b:*\nexpression\t29\t40\t n:a n:b f:ratio:signed_word:2:fractions a\nexpression\t30\t40\t n:a n:b f:ratio:signed_word:2:fractions\nexpression\t31\t39\t n:a n:b f:ratio:signed_word:2:fractions\nexpression\t33\t39\t n:a n:b c:Fraction:2\nexpression\t35\t36\t n:a\nexpression\t37\t38\t n:b\nexpression\t42\t43\t n:x\nexpression\t44\t45\t n:y\nend'
valued python '(lambda a, b: struct.pack("q", int(fractions.Fraction(a, b))) and a - b * int(fractions.Fraction(a, b)))(x)' 'expression\t1\t2\t n:lambda\nexpression\t2\t3\t n:a\nexpression\t4\t5\t n:b\nexpression\t12\t23\t n:a n:b f:ratio:signed_word:2:fractions a\nexpression\t13\t23\t n:a n:b f:ratio:signed_word:2:fractions\nexpression\t14\t22\t n:a n:b f:ratio:signed_word:2:fractions\nexpression\t16\t22\t n:a n:b c:Fraction:2\nexpression\t18\t19\t n:a\nexpression\t20\t21\t n:b\nexpression\t24\t25\t n:and\nexpression\t25\t40\t n:a n:b n:a n:b f:ratio:signed_word:2:fractions a b:* b:-\nexpression\t26\t40\t n:b u:- n:a n:b f:ratio:signed_word:2:fractions a b:*\nexpression\t27\t40\t n:b n:a n:b f:ratio:signed_word:2:fractions a b:*\nexpression\t29\t40\t n:a n:b f:ratio:signed_word:2:fractions a\nexpression\t30\t40\t n:a n:b f:ratio:signed_word:2:fractions\nexpression\t31\t39\t n:a n:b f:ratio:signed_word:2:fractions\nexpression\t33\t39\t n:a n:b c:Fraction:2\nexpression\t35\t36\t n:a\nexpression\t37\t38\t n:b\nexpression\t41\t44\t n:x\nexpression\t42\t43\t n:x\nend'
valued python '(lambda a, b: struct.pack("i", int(fractions.Fraction(a, b))) and a - b * int(fractions.Fraction(a, b)))' 'expression\t1\t2\t n:lambda\nexpression\t2\t3\t n:a\nexpression\t4\t5\t n:b\nexpression\t12\t23\t n:a n:b f:ratio:signed_word:2:fractions a\nexpression\t13\t23\t n:a n:b f:ratio:signed_word:2:fractions\nexpression\t14\t22\t n:a n:b f:ratio:signed_word:2:fractions\nexpression\t16\t22\t n:a n:b c:Fraction:2\nexpression\t18\t19\t n:a\nexpression\t20\t21\t n:b\nexpression\t24\t25\t n:and\nexpression\t25\t40\t n:a n:b n:a n:b f:ratio:signed_word:2:fractions a b:* b:-\nexpression\t26\t40\t n:b u:- n:a n:b f:ratio:signed_word:2:fractions a b:*\nexpression\t27\t40\t n:b n:a n:b f:ratio:signed_word:2:fractions a b:*\nexpression\t29\t40\t n:a n:b f:ratio:signed_word:2:fractions a\nexpression\t30\t40\t n:a n:b f:ratio:signed_word:2:fractions\nexpression\t31\t39\t n:a n:b f:ratio:signed_word:2:fractions\nexpression\t33\t39\t n:a n:b c:Fraction:2\nexpression\t35\t36\t n:a\nexpression\t37\t38\t n:b\nend'
valued python '(lambda x)' 'expression\t1\t2\t n:lambda\nexpression\t2\t3\t n:x\nend'
valued python 'a[1](2)' 'expression\t0\t4\t d:1:1:1 i:a:1\nexpression\t2\t3\t d:1:1:1\nexpression\t4\t7\t d:2:1:2\nexpression\t5\t6\t d:2:1:2\nend'
valued python 'x.y' 'expression\t0\t1\t n:x\nexpression\t2\t3\t n:y\nend'
valued python 'x.y(' 'end'
valued python 'x.5' 'expression\t0\t1\t n:x\nexpression\t2\t3\t d:5:1:5\nend'
valued python '4294967295 0x10 18446744073709551615 18446744073709551616 5u' 'expression\t0\t1\t d:4294967295:1:4294967295\nexpression\t1\t2\t d:16:1:0x10\nexpression\t2\t3\t d:18446744073709551615:1:18446744073709551615\nend'
valued python '_length_ x._length_1 x.a' 'expression\t0\t1\t n:_length_\nexpression\t1\t2\t n:x\nexpression\t3\t4\t n:_length_1\nexpression\t4\t5\t n:x\nexpression\t6\t7\t n:a\nend'
valued c 'aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa + 1' 'expression\t0\t3\t n:aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa d:1:0:1 b:+\nexpression\t2\t3\t d:1:0:1\nend'
valued c '0not' 'end'
valued c '0X1F' 'expression\t0\t1\t d:31:0:0X1F\nend'
valued c '(unsigned long' 'expression\t1\t2\t n:unsigned\nexpression\t2\t3\t n:long\nend'
valued c '("int")x' 'expression\t3\t4\t n:x\nend'
valued c 'a ? ; : b' 'expression\t4\t5\t n:b\nend'
valued python '(x, yy := x)' 'expression\t1\t2\t n:x\nexpression\t3\t4\t n:yy\nexpression\t5\t6\t n:x\nend'
valued python 'ctypes.(x)' 'expression\t0\t1\t n:ctypes\nexpression\t2\t5\t n:x\nexpression\t3\t4\t n:x\nend'
valued python 'range(32).index((x))' 'expression\t0\t11\t n:x f:count:signed_word:1:32\nexpression\t1\t11\t d:32:1:32 n:x l:index:2\nexpression\t2\t3\t d:32:1:32\nexpression\t5\t11\t n:x c:index:1\nexpression\t6\t11\t n:x\nexpression\t7\t10\t n:x\nexpression\t8\t9\t n:x\nend'
valued python 'a < b and c' 'expression\t0\t5\t n:a n:b b:< n:c b:and\nexpression\t2\t5\t n:b n:c b:and\nexpression\t3\t4\t n:and\nexpression\t4\t5\t n:c\nend'
valued python 'a if ; else b' 'expression\t1\t2\t n:if\nexpression\t3\t4\t n:else\nexpression\t4\t5\t n:b\nend'
# parentheses in each other up to the bound of the reader, and one more
deep() { printf '(%.0s' $(seq "$1"); printf 'x'; printf ')%.0s' $(seq "$1"); }
deep 999 > "$MOVED/deep"
expected - 0 "expression	0	1999	 n:x" "$MOVER" expressions src/lng c "$MOVED/deep"
deep 1000 > "$MOVED/deep"
expected - 2 "an expression goes deeper than LNG_DEPTH_MAX" "$MOVER" expressions src/lng c "$MOVED/deep"
# The same bound with ten marks before each value, each of them tighter than the one before it. The test program reads
# the expression of the first token alone
deep_marks() {
    printf 'a||b&&c|d^e&f==g<h<<i+j*q(%.0s' $(seq "$1")
    printf 'x'
    printf ')%.0s' $(seq "$1")
}
deep_marks 999 > "$MOVED/deep"
expected - 0 "the first expression takes 22978 tokens" "$PROGRAM" first "$MOVED/deep"
deep_marks 1000 > "$MOVED/deep"
expected - 2 "an expression goes deeper than LNG_DEPTH_MAX" "$PROGRAM" first "$MOVED/deep"
expected - 2 "an expression has more records than tokens" "$PROGRAM" room

# The value of an expression. The names are a variable of each type, a constant, one of another function and one with no
# value. Three arrays and five functions come after them
printf '%b' 'name\tkind\ttype\tsizes\trule\nu\tname\tword\t\t\ni\tname\tsigned_word\t\t\nw\tname\twide\t\t\nl\tname\tsigned_wide\t\t\nk\tname\tword\t\tconstant\no\tname\tword\t\tforeign\nn\tname\t\t\t\na\tname\tsigned_word\t4\t\nab\tname\tword\t4 3\t\nr\tname\tword\t0\t\nf\tfunction\twide\t\t\n\tparameter\tword\t\t\n\tparameter\tsigned_wide\t\t\nz\tfunction\t\t\t\ne\tfunction\tword\t\t\nh\tfunction\tword\t\t\n\tparameter\tword\t0 3\t\ng\tfunction\tsigned_word\t\t\n\tparameter\tsigned_word\t0\t\n' > "$MOVED/names"
made() {
    local said
    said="$(printf '%b' "$2")"
    printf '%b' "$1" > "$MOVED/input"
    expected - 0 "$said" "$MOVER" values src/lng c "$MOVED/names" "$MOVED/input"
}
made 'i + u * 2' 'value\t0\t0\t v:signed_word:i t:word v:word:u d:word:2 b:mul:word b:add:word\nvalue\t0\t1\t v:signed_word:i t:word v:word:u d:word:2 b:mul:word b:add:word'
made 'i + 1' 'value\t0\t0\t v:signed_word:i d:signed_word:1 b:add:signed_word\nvalue\t0\t1\t v:signed_word:i t:word d:word:1 b:add:word t:signed_word'
made 'l - i' 'value\t0\t0\t v:signed_wide:l v:signed_word:i t:signed_wide b:sub:signed_wide\nvalue\t0\t1\t v:signed_wide:l t:wide v:signed_word:i t:signed_wide t:wide b:sub:wide t:signed_wide'
made 'w / l % 3u' 'value\t0\t0\t v:wide:w v:signed_wide:l t:wide b:div:wide d:wide:3 b:rem:wide\nvalue\t0\t1\t v:wide:w v:signed_wide:l t:wide b:div:wide d:wide:3 b:rem:wide'
made 'i & u | l ^ w' 'value\t0\t0\t v:signed_word:i t:word v:word:u b:bitand:word t:wide v:signed_wide:l t:wide v:wide:w b:bitxor:wide b:bitor:wide\nvalue\t0\t1\t v:signed_word:i t:word v:word:u b:bitand:word t:wide v:signed_wide:l t:wide v:wide:w b:bitxor:wide b:bitor:wide'
made 'i << 3 >> - 1' 'value\t0\t0\t v:signed_word:i d:word:3 b:shl:signed_word d:word:4294967295 b:shr:signed_word\nvalue\t0\t1\t v:signed_word:i d:word:3 b:shl:signed_word d:word:4294967295 b:shr:signed_word'
made 'l << 5000000000' 'value\t0\t0\t v:signed_wide:l d:wide:5000000000 b:shl:signed_wide\nvalue\t0\t1\t v:signed_wide:l d:wide:5000000000 b:shl:signed_wide'
made 'u << i' 'value\t0\t0\t v:word:u v:signed_word:i b:shl:word\nvalue\t0\t1\t v:word:u v:signed_word:i b:shl:word'
made 'i < u' 'value\t0\t0\t v:signed_word:i t:word v:word:u c:lt:word\nvalue\t0\t1\t v:signed_word:i t:word v:word:u c:lt:word'
made 'i <= 1 == 2' 'value\t0\t0\t v:signed_word:i d:signed_word:1 c:le:signed_word d:signed_word:2 c:eq:signed_word\nvalue\t0\t1\t v:signed_word:i d:signed_word:1 c:le:signed_word d:signed_word:2 c:eq:signed_word'
made 'l > i' 'value\t0\t0\t v:signed_wide:l v:signed_word:i t:signed_wide c:gt:signed_wide\nvalue\t0\t1\t v:signed_wide:l v:signed_word:i t:signed_wide c:gt:signed_wide'
made 'w >= u != 0' 'value\t0\t0\t v:wide:w v:word:u t:wide c:ge:wide d:signed_word:0 c:ne:signed_word\nvalue\t0\t1\t v:wide:w v:word:u t:wide c:ge:wide d:signed_word:0 c:ne:signed_word'
made 'i && u || 7' 'value\t0\t0\t v:signed_word:i d:signed_word:0 c:ne:signed_word v:word:u d:word:0 c:ne:word & d:word:7 d:word:0 c:ne:word |\nvalue\t0\t1\t v:signed_word:i d:signed_word:0 c:ne:signed_word v:word:u d:word:0 c:ne:word & d:word:7 d:word:0 c:ne:word |'
made '- 2147483648 && ! i' 'value\t0\t0\t d:signed_word:-2147483648 d:signed_word:0 c:ne:signed_word v:signed_word:i ! &\nvalue\t0\t1\t d:signed_word:-2147483648 d:signed_word:0 c:ne:signed_word v:signed_word:i ! &'
made '- 5 || - 5000000000' 'value\t0\t0\t d:signed_word:-5 d:signed_word:0 c:ne:signed_word d:signed_wide:-5000000000 d:signed_wide:0 c:ne:signed_wide |\nvalue\t0\t1\t d:signed_word:-5 d:signed_word:0 c:ne:signed_word d:signed_wide:-5000000000 d:signed_wide:0 c:ne:signed_wide |'
made '- 7' 'value\t0\t0\t d:signed_word:-7\nvalue\t0\t1\t d:signed_word:-7'
made '- -7' 'value\t0\t0\t d:signed_word:-7 u:neg:signed_word\nvalue\t0\t1\t d:signed_word:-7 u:neg:signed_word'
made '- 7u' 'value\t0\t0\t d:word:7 u:neg:word\nvalue\t0\t1\t d:word:7 u:neg:word'
made '- i' 'value\t0\t0\t v:signed_word:i u:neg:signed_word\nvalue\t0\t1\t v:signed_word:i t:word u:neg:word t:signed_word'
made '- u' 'value\t0\t0\t v:word:u u:neg:word\nvalue\t0\t1\t v:word:u u:neg:word'
made '~ i' 'value\t0\t0\t v:signed_word:i u:not:signed_word\nvalue\t0\t1\t v:signed_word:i u:not:signed_word'
made '~ (i < u)' 'value\t0\t0\t v:signed_word:i t:word v:word:u c:lt:word u:not:signed_word\nvalue\t0\t1\t v:signed_word:i t:word v:word:u c:lt:word u:not:signed_word'
made '- (i < 1)' 'value\t0\t0\t v:signed_word:i d:signed_word:1 c:lt:signed_word u:neg:signed_word\nvalue\t0\t1\t v:signed_word:i d:signed_word:1 c:lt:signed_word t:word u:neg:word t:signed_word'
made '! (i < u)' 'value\t0\t0\t v:signed_word:i t:word v:word:u c:ge:word\nvalue\t0\t1\t v:signed_word:i t:word v:word:u c:ge:word'
made '! ! (l >= i)' 'value\t0\t0\t v:signed_wide:l v:signed_word:i t:signed_wide c:ge:signed_wide\nvalue\t0\t1\t v:signed_wide:l v:signed_word:i t:signed_wide c:ge:signed_wide'
made '! (i == 1)' 'value\t0\t0\t v:signed_word:i d:signed_word:1 c:ne:signed_word\nvalue\t0\t1\t v:signed_word:i d:signed_word:1 c:ne:signed_word'
made '! (i != 1)' 'value\t0\t0\t v:signed_word:i d:signed_word:1 c:eq:signed_word\nvalue\t0\t1\t v:signed_word:i d:signed_word:1 c:eq:signed_word'
made '! (i > 1)' 'value\t0\t0\t v:signed_word:i d:signed_word:1 c:le:signed_word\nvalue\t0\t1\t v:signed_word:i d:signed_word:1 c:le:signed_word'
made '! (i <= 1)' 'value\t0\t0\t v:signed_word:i d:signed_word:1 c:gt:signed_word\nvalue\t0\t1\t v:signed_word:i d:signed_word:1 c:gt:signed_word'
made '! (i && u)' 'value\t0\t0\t v:signed_word:i d:signed_word:0 c:ne:signed_word v:word:u d:word:0 c:ne:word & !\nvalue\t0\t1\t v:signed_word:i d:signed_word:0 c:ne:signed_word v:word:u d:word:0 c:ne:word & !'
made '! ! i' 'value\t0\t0\t v:signed_word:i ! !\nvalue\t0\t1\t v:signed_word:i ! !'
made '! 0' 'value\t0\t0\t d:signed_word:0 !\nvalue\t0\t1\t d:signed_word:0 !'
made '(uint32_t) i' 'value\t0\t0\t v:signed_word:i t:word\nvalue\t0\t1\t v:signed_word:i t:word'
made '(int32_t) (uint32_t) i' 'value\t0\t0\t v:signed_word:i\nvalue\t0\t1\t v:signed_word:i'
made '(int32_t) (int64_t) i' 'value\t0\t0\t v:signed_word:i\nvalue\t0\t1\t v:signed_word:i'
made '(int64_t) (int32_t) l' 'value\t0\t0\t v:signed_wide:l t:signed_word t:signed_wide\nvalue\t0\t1\t v:signed_wide:l t:signed_word t:signed_wide'
made '(uint64_t) (i < u)' 'value\t0\t0\t v:signed_word:i t:word v:word:u c:lt:word t:wide\nvalue\t0\t1\t v:signed_word:i t:word v:word:u c:lt:word t:wide'
made '(uint32_t) (uint64_t) (i < u)' 'value\t0\t0\t v:signed_word:i t:word v:word:u c:lt:word t:word\nvalue\t0\t1\t v:signed_word:i t:word v:word:u c:lt:word t:word'
made '(int32_t) (uint64_t) (i < u)' 'value\t0\t0\t v:signed_word:i t:word v:word:u c:lt:word\nvalue\t0\t1\t v:signed_word:i t:word v:word:u c:lt:word'
made '(uint32_t) (- 1)' 'value\t0\t0\t d:word:4294967295\nvalue\t0\t1\t d:word:4294967295'
made '(int32_t) 4294967295' 'value\t0\t0\t d:signed_word:-1\nvalue\t0\t1\t d:signed_word:-1'
made '(int32_t) 0x7fffffff' 'value\t0\t0\t d:signed_word:2147483647\nvalue\t0\t1\t d:signed_word:2147483647'
made '(uint64_t) (- 1)' 'value\t0\t0\t d:wide:18446744073709551615\nvalue\t0\t1\t d:wide:18446744073709551615'
made 'i ? u : l' 'value\t0\t0\t v:signed_word:i d:signed_word:0 c:ne:signed_word v:word:u t:signed_wide v:signed_wide:l p:signed_wide\nvalue\t0\t1\t v:signed_word:i d:signed_word:0 c:ne:signed_word v:word:u t:signed_wide v:signed_wide:l p:signed_wide'
made 'i < 1 ? 1 : 2' 'value\t0\t0\t v:signed_word:i d:signed_word:1 c:lt:signed_word d:signed_word:1 d:signed_word:2 p:signed_word\nvalue\t0\t1\t v:signed_word:i d:signed_word:1 c:lt:signed_word d:signed_word:1 d:signed_word:2 p:signed_word'
made 'x + 1' 'value\t0\t0\t v:word:x d:word:1 b:add:word\nvalue\t0\t1\t v:word:x d:word:1 b:add:word'
made 'n' 'value\t0\t0\t v:word:n\nvalue\t0\t1\t v:word:n'
made 'a' 'question\t0\t0\ta, an array where a value belongs\nquestion\t0\t1\ta, an array where a value belongs'
made 'a [ i ]' 'value\t0\t0\t v:signed_word:i t:word i:signed_word:a:1\nvalue\t0\t1\t v:signed_word:i t:word i:signed_word:a:1'
made 'a [ i < 1 ]' 'value\t0\t0\t v:signed_word:i d:signed_word:1 c:lt:signed_word t:word i:signed_word:a:1\nvalue\t0\t1\t v:signed_word:i d:signed_word:1 c:lt:signed_word t:word i:signed_word:a:1'
made 'a [ l ]' 'question\t0\t0\tan index of a on 64 places\nquestion\t0\t1\tan index of a on 64 places'
made 'a [ 1 ] [ 2 ]' 'question\t0\t0\ta with 2 indexes\nquestion\t0\t1\ta with 2 indexes'
made 'ab [ i ] [ 2 ]' 'value\t0\t0\t v:signed_word:i t:word d:word:2 i:word:ab:2\nvalue\t0\t1\t v:signed_word:i t:word d:word:2 i:word:ab:2'
made 'ab [ 1 ]' 'question\t0\t0\tab with 1 indexes\nquestion\t0\t1\tab with 1 indexes'
made 'ab [ i ] [ w ]' 'question\t0\t0\tan index of ab on 64 places\nquestion\t0\t1\tan index of ab on 64 places'
made 'q [ 1 ]' 'question\t0\t0\tq, which is no array here\nquestion\t0\t1\tq, which is no array here'
made 'u [ 1 ]' 'question\t0\t0\tu, which is no array here\nquestion\t0\t1\tu, which is no array here'
made 'ab [ n1 ( ) ] [ 1 ]' 'question\t0\t0\tthe function n1\nquestion\t0\t1\tthe function n1'
made 'i ++' 'value\t0\t0\t s:add:signed_word:i\nquestion\t0\t1\tthe value of i before a step that can wrap'
made 'u --' 'value\t0\t0\t s:sub:word:u\nvalue\t0\t1\t s:sub:word:u'
made 'u ++' 'value\t0\t0\t s:add:word:u\nvalue\t0\t1\t s:add:word:u'
made 'k ++' 'question\t0\t0\ta second value of k, which is const\nquestion\t0\t1\ta second value of k, which is const'
made 'a ++' 'question\t0\t0\ta, an array where a value belongs\nquestion\t0\t1\ta, an array where a value belongs'
made '( i + 1 ) ++' 'question\t0\t0\t\nquestion\t0\t1\t'
made '++ i' 'value\t0\t0\t v:signed_word:i d:signed_word:1 b:add:signed_word =:signed_word:i\nvalue\t0\t1\t v:signed_word:i t:word d:word:1 b:add:word t:signed_word =:signed_word:i'
made '-- l' 'value\t0\t0\t v:signed_wide:l d:signed_wide:1 b:sub:signed_wide =:signed_wide:l\nvalue\t0\t1\t v:signed_wide:l t:wide d:wide:1 b:sub:wide t:signed_wide =:signed_wide:l'
made '++ w' 'value\t0\t0\t v:wide:w d:wide:1 b:add:wide =:wide:w\nvalue\t0\t1\t v:wide:w d:wide:1 b:add:wide =:wide:w'
made '++ o' 'question\t0\t0\to, which is another variable in a function of Python with no global\nquestion\t0\t1\to, which is another variable in a function of Python with no global'
made '++ a' 'question\t0\t0\ta, an array where a value belongs\nquestion\t0\t1\ta, an array where a value belongs'
made '++ n' 'question\t0\t0\tn, which has no value on a line before it\nquestion\t0\t1\tn, which has no value on a line before it'
made '++ x' 'question\t0\t0\tx, which has no value on a line before it\nquestion\t0\t1\tx, which has no value on a line before it'
made '-- ( u )' 'value\t0\t0\t v:word:u d:word:1 b:sub:word =:word:u\nvalue\t0\t1\t v:word:u d:word:1 b:sub:word =:word:u'
made '-- 7' 'question\t0\t0\t\nquestion\t0\t1\t'
made 'i = u' 'value\t0\t0\t v:word:u t:signed_word =:signed_word:i\nvalue\t0\t1\t v:word:u t:signed_word =:signed_word:i'
made 'u = i < 1' 'value\t0\t0\t v:signed_word:i d:signed_word:1 c:lt:signed_word t:word =:word:u\nvalue\t0\t1\t v:signed_word:i d:signed_word:1 c:lt:signed_word t:word =:word:u'
made 'l += i' 'value\t0\t0\t v:signed_wide:l v:signed_word:i t:signed_wide b:add:signed_wide =:signed_wide:l\nvalue\t0\t1\t v:signed_wide:l t:wide v:signed_word:i t:signed_wide t:wide b:add:wide t:signed_wide =:signed_wide:l'
made 'i -= w' 'value\t0\t0\t v:signed_word:i t:wide v:wide:w b:sub:wide t:signed_word =:signed_word:i\nvalue\t0\t1\t v:signed_word:i t:wide v:wide:w b:sub:wide t:signed_word =:signed_word:i'
made 'u <<= i' 'value\t0\t0\t v:word:u v:signed_word:i b:shl:word =:word:u\nvalue\t0\t1\t v:word:u v:signed_word:i b:shl:word =:word:u'
made 'w >>= 2' 'value\t0\t0\t v:wide:w d:word:2 b:shr:wide =:wide:w\nvalue\t0\t1\t v:wide:w d:word:2 b:shr:wide =:wide:w'
made 'i *= 3' 'value\t0\t0\t v:signed_word:i d:signed_word:3 b:mul:signed_word =:signed_word:i\nvalue\t0\t1\t v:signed_word:i t:word d:word:3 b:mul:word t:signed_word =:signed_word:i'
made 'k = 1' 'question\t0\t0\ta second value of k, which is const\nquestion\t0\t1\ta second value of k, which is const'
made 'o /= 2' 'question\t0\t0\to, which is another variable in a function of Python with no global\nquestion\t0\t1\to, which is another variable in a function of Python with no global'
made 'a = 1' 'question\t0\t0\ta, an array where a value belongs\nquestion\t0\t1\ta, an array where a value belongs'
made 'n = 1' 'question\t0\t0\tn, which has no value on a line before it\nquestion\t0\t1\tn, which has no value on a line before it'
made 'a [ 0 ] = 1' 'question\t0\t0\t\nquestion\t0\t1\t'
made 'u = q [ 1 ]' 'question\t0\t0\tq, which is no array here\nquestion\t0\t1\tq, which is no array here'
made 'f ( i , u )' 'value\t0\t0\t v:signed_word:i t:word v:word:u t:signed_wide f:wide:f:2\nvalue\t0\t1\t v:signed_word:i t:word v:word:u t:signed_wide f:wide:f:2'
made 'f ( 1 , - 1 )' 'value\t0\t0\t d:word:1 d:signed_wide:-1 f:wide:f:2\nvalue\t0\t1\t d:word:1 d:signed_wide:-1 f:wide:f:2'
made 'f ( i )' 'question\t0\t0\tf with 1 arguments\nquestion\t0\t1\tf with 1 arguments'
made 'f ( i , a )' 'question\t0\t0\ta, an array where a value belongs\nquestion\t0\t1\ta, an array where a value belongs'
made 'f ( )' 'question\t0\t0\tf with 0 arguments\nquestion\t0\t1\tf with 0 arguments'
made 'p ( 1 )' 'question\t0\t0\tthe function p\nquestion\t0\t1\tthe function p'
made 'z ( )' 'question\t0\t0\tthe answer of z, which gives none\nquestion\t0\t1\tthe answer of z, which gives none'
made 'z ( ) + a' 'question\t0\t0\tthe answer of z, which gives none\nquestion\t0\t1\tthe answer of z, which gives none'
made 'e ( ) + 1' 'value\t0\t0\t f:word:e:0 d:word:1 b:add:word\nvalue\t0\t1\t f:word:e:0 d:word:1 b:add:word'
made 'h ( ab )' 'value\t0\t0\t r:word:ab f:word:h:1\nvalue\t0\t1\t r:word:ab f:word:h:1'
made 'h ( a )' 'question\t0\t0\ta, an array of another type\nquestion\t0\t1\ta, an array of another type'
made 'h ( r )' 'question\t0\t0\tr, an array of another type\nquestion\t0\t1\tr, an array of another type'
made 'h ( u )' 'question\t0\t0\tu where an array belongs\nquestion\t0\t1\tu where an array belongs'
made 'h ( ab + 1 )' 'question\t0\t0\t\nquestion\t0\t1\t'
made 'g ( a )' 'value\t0\t0\t r:signed_word:a f:signed_word:g:1\nvalue\t0\t1\t r:signed_word:a f:signed_word:g:1'
made 'g ( r )' 'question\t0\t0\tr, an array of another type\nquestion\t0\t1\tr, an array of another type'
made 'g ( x )' 'question\t0\t0\tx where an array belongs\nquestion\t0\t1\tx where an array belongs'
made 'f ( e ( ) , e ( ) )' 'value\t0\t0\t f:word:e:0 f:word:e:0 t:signed_wide f:wide:f:2\nvalue\t0\t1\t f:word:e:0 f:word:e:0 t:signed_wide f:wide:f:2'
made 'sizeof ( a ) / sizeof ( a [ 0 ] )' 'value\t0\t0\t l:a\nvalue\t0\t1\t l:a'
made 'sizeof ( ab ) / sizeof ( ab [ i ] )' 'value\t0\t0\t l:ab\nvalue\t0\t1\t l:ab'
made 'sizeof ( r ) / sizeof ( r [ 0 ] )' 'question\t0\t0\t\nquestion\t0\t1\t'
made 'sizeof ( a ) / sizeof ( ab [ 0 ] )' 'question\t0\t0\t\nquestion\t0\t1\t'
made 'sizeof ( u ) / sizeof ( u [ 0 ] )' 'question\t0\t0\tu, which is no array here\nquestion\t0\t1\tu, which is no array here'
made 'sizeof ( ab ) / sizeof ( ab [ 0 ] [ 0 ] )' 'question\t0\t0\tthe function sizeof\nquestion\t0\t1\tthe function sizeof'
made 'sizeof ( a ) / sizeof ( a )' 'question\t0\t0\tthe function sizeof\nquestion\t0\t1\tthe function sizeof'
made 'sizeof ( a ) / u' 'question\t0\t0\tthe function sizeof\nquestion\t0\t1\tthe function sizeof'
made 'sizeof ( a , a ) / sizeof ( a [ 0 ] )' 'question\t0\t0\tthe function sizeof\nquestion\t0\t1\tthe function sizeof'
made 'e ( a ) / e ( a [ 0 ] )' 'question\t0\t0\te with 1 arguments\nquestion\t0\t1\te with 1 arguments'
made 'sizeof ( a ) * sizeof ( a [ 0 ] )' 'question\t0\t0\tthe function sizeof\nquestion\t0\t1\tthe function sizeof'
made 'sizeof ( 1 ) / sizeof ( a [ 0 ] )' 'question\t0\t0\tthe function sizeof\nquestion\t0\t1\tthe function sizeof'
made 'u / e ( )' 'value\t0\t0\t v:word:u f:word:e:0 b:div:word\nvalue\t0\t1\t v:word:u f:word:e:0 b:div:word'
made '7u || i' 'value\t0\t0\t d:word:7 d:word:0 c:ne:word v:signed_word:i d:signed_word:0 c:ne:signed_word |\nvalue\t0\t1\t d:word:7 d:word:0 c:ne:word v:signed_word:i d:signed_word:0 c:ne:signed_word |'
made '(i || u) && 1' 'value\t0\t0\t v:signed_word:i d:signed_word:0 c:ne:signed_word v:word:u d:word:0 c:ne:word | d:word:1 d:word:0 c:ne:word &\nvalue\t0\t1\t v:signed_word:i d:signed_word:0 c:ne:signed_word v:word:u d:word:0 c:ne:word | d:word:1 d:word:0 c:ne:word &'
made '!(i || u)' 'value\t0\t0\t v:signed_word:i d:signed_word:0 c:ne:signed_word v:word:u d:word:0 c:ne:word | !\nvalue\t0\t1\t v:signed_word:i d:signed_word:0 c:ne:signed_word v:word:u d:word:0 c:ne:word | !'
made '(uint64_t)(i || u)' 'value\t0\t0\t v:signed_word:i d:signed_word:0 c:ne:signed_word v:word:u d:word:0 c:ne:word | t:wide\nvalue\t0\t1\t v:signed_word:i d:signed_word:0 c:ne:signed_word v:word:u d:word:0 c:ne:word | t:wide'
# a table of names with one fault
named() {
    printf 'name\tkind\ttype\tsizes\trule\n%b\n' "$1" > "$MOVED/named"
    expected - 2 "$2" "$MOVER" values src/lng c "$MOVED/named" "$MOVED/input"
}
named 'a\tname\tword\t1 2 3 4 5 6 7 8 9\t' "an array has more than LNG_SIZES_MAX sizes"
named 'a\tname\tbyte\t\t' "the table of names has a type that is none"
named '\tparameter\tword\t\t' "a row that is no name, no function and no parameter of one"
named 'a\tnames\tword\t\t' "a row that is no name, no function and no parameter of one"
expected - 2 "the words are: tokens" "$MOVER" values src/lng c "$MOVED/names"
expected - 2 "the maker of values has the rules of C" "$MOVER" values src/lng python "$MOVED/names" "$MOVED/input"
expected - 2 "an expression makes more values than its cell holds" "$PROGRAM" values

printf 'abcd' > "$MOVED/input"
expected - 2 "the words are: tokens" "$MOVER"
expected - 2 "the words are: tokens" "$MOVER" moves src/lng c "$MOVED/input"
expected - 2 "a table does not read" "$MOVER" tokens "$MOVED" c "$MOVED/input"
expected read 2 "a table does not read" "$MOVER" tokens src/lng c "$MOVED/input"
expected lines 2 "a table does not read" "$MOVER" tokens src/lng c "$MOVED/input"
expected - 2 "the source does not open" "$MOVER" tokens src/lng c "$MOVED/no_input"
expected source 2 "the source does not read" "$MOVER" tokens src/lng c "$MOVED/input"
expected comments 2 "finds more comments than the first" "$MOVER" tokens src/lng c "$MOVED/input"
expected tokens 2 "finds more tokens than the first" "$MOVER" tokens src/lng c "$MOVED/input"
printf 'a\0b' > "$MOVED/zero"
expected - 2 "the source holds a byte of 0" "$MOVER" tokens src/lng c "$MOVED/zero"
# a copy of the tables with one fault, as the folder of the run
tables() { tree "$1" && cp "$TOP"/src/lng/*.tsv src/lng/; }
tables no_lines && : > src/lng/c_text.tsv
expected - 2 "a table does not read" "$MOVER" tokens src/lng c "$MOVED/input"
tables cells && printf 'one\n' >> src/lng/c_text.tsv
expected - 2 "has another count of cells than its head" "$MOVER" tokens src/lng c "$MOVED/input"
tables no_block && sed '/^block\t/d' "$TOP/src/lng/c_text.tsv" > src/lng/c_text.tsv
expected - 2 "a table lacks a cell that the transpiler reads" "$MOVER" tokens src/lng c "$MOVED/input"
tables no_close && cell c_lng.tsv '/* */' word '/*'
expected - 2 "a sign of a table is empty or passes LNG_SIGN_BYTES" "$MOVER" tokens src/lng c "$MOVED/input"
tables long_sign && cell c_lng.tsv '//' word '////////////////'
expected - 2 "a sign of a table is empty or passes LNG_SIGN_BYTES" "$MOVER" tokens src/lng c "$MOVED/input"
tables many_marks && for at in $(seq 64); do printf '=%s=\t\t\n' "$at" >> src/lng/mark.tsv; done
expected - 2 "more than LNG_MARKS_MAX marks" "$MOVER" tokens src/lng c "$MOVED/input"
tables many_words && for at in $(seq 128); do printf 'word%s\t1\t1\n' "$at" >> src/lng/mark.tsv; done
expected - 2 "more than LNG_ROLES_MAX words" "$MOVER" expressions src/lng c "$MOVED/input"
tables no_level && printf '<>\t0\t0\n' >> src/lng/mark.tsv
expected - 2 "the level of a mark is 0 or passes LNG_LEVELS_MAX" "$MOVER" expressions src/lng c "$MOVED/input"
tables high_level && printf '<>\t13\t13\n' >> src/lng/mark.tsv
expected - 2 "the level of a mark is 0 or passes LNG_LEVELS_MAX" "$MOVER" expressions src/lng c "$MOVED/input"
tables long_type && cell c_dirty.tsv 'signed long long int' defect 'a b c d e f g'
expected - 2 "the names of the types pass" "$MOVER" expressions src/lng c "$MOVED/input"
tables many_types && for at in $(seq 48); do awk -F '\t' -v OFS='\t' '$1 == "unsigned"' "$TOP/src/lng/c_dirty.tsv" >> src/lng/c_dirty.tsv; done
expected - 2 "the names of the types pass" "$MOVER" expressions src/lng c "$MOVED/input"
# what the marks mean, from tables with one fault
meant() { expected - 2 "$1" "$MOVER" values src/lng c "$MOVED/names" "$MOVED/input"; }
tables two_between && cell c_lng.tsv '=' word '+'
meant "a mark has two meanings in one place"
tables two_before && cell c_lng.tsv '~' word '!'
meant "a mark has two meanings in one place"
tables short_length && cell c_text.tsv length text 'left'
meant "the form of a length is no word with a value, a mark, and that word again"
tables no_word_length && cell c_text.tsv length text '(left) / sizeof(left[0])'
meant "the form of a length is no word with a value, a mark, and that word again"
tables no_mark_length && cell c_text.tsv length text 'sizeof(left) per sizeof(left[0])'
meant "the form of a length is no word with a value, a mark, and that word again"
# a mark that the reader takes, and that no row explains
tables no_meaning && cell c_text.tsv prefix text '- ~ ! ++ -- @' && printf '<>\t5\t5\n' >> src/lng/mark.tsv
printf '@i u<>i +i' > "$MOVED/input"
expected - 0 "$(printf 'question\t0\t0\t\nquestion\t0\t1\t')" "$MOVER" values src/lng c "$MOVED/names" "$MOVED/input"
expected - 0 "$(printf 'question\t2\t0\t\nquestion\t2\t1\t')" "$MOVER" values src/lng c "$MOVED/names" "$MOVED/input"
printf 'abcd' > "$MOVED/input"
echo "$failures failures of the programs"
[ "$failures" -eq 0 ]
