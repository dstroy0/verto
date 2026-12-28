#!/usr/bin/env bash
# verto - Copyright (C) 2026 Douglas Quigg (dstroy0) <dquigg123@gmail.com>
# SPDX-License-Identifier: AGPL-3.0-or-later OR LicenseRef-Commercial OR LicenseRef-Educational
# compile_alone.sh: every C source of verto compiled for this machine with nothing beside it but its deps. It exits
# with 1 where a source does not compile.
#
#     utils/test/compile_alone.sh
set -u
TOP="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
CC="${CC:-clang}"
source "$TOP/deps/export/includes/program/build_parts/library.sh"
case "$(uname -s)" in
    MINGW* | MSYS* | CYGWIN*) TARGET="--target=x86_64-pc-windows-msvc" ;;
    *) TARGET="" ;;
esac
# the sources, and the headers of each dep by their path under its includes
SOURCES=()
for folder in includes src ui; do
    [ -d "$TOP/$folder" ] || continue
    while IFS= read -r source; do
        # these take a kit that is not in the deps: the driver kit of Windows, Lean, and the loader of Linux
        case "$source" in
            */scaffolding/bar0_driver.c | */lng/lng_lift.c) continue ;;
            */tables/tables_intercept.c) [ "$(uname -s)" = Linux ] || continue ;;
            *) ;;
        esac
        SOURCES+=("$source")
    done < <(find "$TOP/$folder" -name '*.c' | sort)
done
FOLDERS=(-I includes -I src/cu -I deps/orior/src/cu -I .)
for dep in "$TOP"/deps/*/includes; do
    FOLDERS+=(-I "${dep#"$TOP/"}")
done
OUT="$TOP/build/compile_alone"
mkdir -p "$OUT"
rm -f "$OUT"/log.*
# each compiler writes a log of its own, and two of them do not mix their lines
LANES="$(getconf _NPROCESSORS_ONLN 2>/dev/null || echo 4)"
cd "$TOP" || exit 1
printf '%s\0' "${SOURCES[@]#"$TOP/"}" |
    xargs -0 -P "$LANES" -n 4 bash -c '"$@" > "$0/log.$$" 2>&1' "$OUT" "$CC" ${TARGET:+"$TARGET"} -std=c11 -fsyntax-only -Wall -Wextra "${FOLDERS[@]}" "${MMGR_LIBRARY_WORDS[@]}"
CODE=$?
cat "$OUT"/log.[0-9]* > "$OUT/log.txt"
grep -E 'error:' "$OUT/log.txt" | sort | uniq | head -40
echo "compile alone: ${#SOURCES[@]} sources, $(grep -c 'error:' "$OUT/log.txt") errors, $(grep -c 'warning:' "$OUT/log.txt") warnings"
[ "$CODE" -eq 0 ]
