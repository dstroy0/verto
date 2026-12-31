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
sources=("$HERE/lng_check_test.c" "$HERE/lng_check_faults.c" "$TOP/src/lng/lng.c" "$TOP/src/lng/lng_lift.c" "$TOP/src/lng/lng_check.c" "$TOP/src/lng/lng_source.c" "$TOP/src/lng/lng_move.c" "${FILE_DEFS_FORMATS[@]}")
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
moved() {
    local language="$1" input="$2" said
    said="$(printf '%b' "$3")"
    printf '%b' "$input" > "$MOVED/input"
    expected - 0 "$said" "$MOVER" tokens src/lng "$language" "$MOVED/input"
}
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
expected - 2 "a table lacks a row that the transpiler reads" "$MOVER" tokens src/lng c "$MOVED/input"
tables no_close && cell c_lng.tsv '/* */' word '/*'
expected - 2 "a sign of a table is empty or passes LNG_SIGN_BYTES" "$MOVER" tokens src/lng c "$MOVED/input"
tables long_sign && cell c_lng.tsv '//' word '////////////////'
expected - 2 "a sign of a table is empty or passes LNG_SIGN_BYTES" "$MOVER" tokens src/lng c "$MOVED/input"
tables many_marks && for at in $(seq 64); do printf '=%s=\t\t\n' "$at" >> src/lng/mark.tsv; done
expected - 2 "more than LNG_MARKS_MAX marks" "$MOVER" tokens src/lng c "$MOVED/input"
echo "$failures failures of the programs"
[ "$failures" -eq 0 ]
