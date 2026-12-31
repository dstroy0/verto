#!/usr/bin/env bash
# verto - Copyright (C) 2026 Douglas Quigg (dstroy0) <dquigg123@gmail.com>
# SPDX-License-Identifier: AGPL-3.0-or-later OR LicenseRef-Commercial OR LicenseRef-Educational
# lng_check.sh: builds lng_check (lng_check.c) into build/lng where its sources are newer, then runs it from the top of
# the tree. It checks the three language tables against each other. Its exit is lng_check's.
#
#     src/lng/lng_check.sh
set -u

HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
TOP="$(cd "$HERE/../.." && pwd)"
source "$TOP/utils/tools/toolchain_where.sh"
# a program of Windows links no C runtime (platform.sh of base)
PLATFORM_WINDOWS_BARE=1
source "$TOP/includes/build_sources.sh"
OUT="$TOP/build/lng"
mkdir -p "$OUT"
BINARY="$OUT/lng_check"
SOURCES=("$HERE/lng_check.c" "$HERE/lng.c" "${FILE_DEFS_FORMATS[@]}" "${EXACT_TYPES_PLATFORM_PROGRAM[@]}")
built="$BINARY"
[ -f "$built.exe" ] && built="$built.exe"
stale=0
[ -f "$built" ] || stale=1
for source in "${SOURCES[@]}" "$HERE/lng.h" "$HERE/lng_internal.h" "$TOP/includes/compute/transpiler/transpiler_ladder/transpiler_ladder_calls.h" \
    "$TOP/deps/base/includes/file_defs/kfile_lines/kfile_lines.h" "$TOP/deps/base/includes/file_defs/qry/writer/qry_member.h"; do
    [ "$source" -nt "$built" ] && stale=1
done
# lng_check_bare: the program of Windows with the entry and the string shim of the platform, and with no default library.
# Clang compiles and links it, since that entry is for its target. 0, or 1 where a source did not compile or link
lng_check_bare() {
    local clang
    clang="$(toolchain_where llvm clang)" || { echo "  build failed: a program with no C runtime needs clang"; return 1; }
    local target=(--target=x86_64-pc-windows-msvc)
    local flags=() libraries=() bare=() objects=() lanes=()
    local item object lane place=0
    for item in "${SOURCES[@]}" "${PLATFORM_WINDOWS_PROGRAM[@]}"; do
        case "$item" in
        *.c) bare+=("$item") ;;
        -l*) libraries+=("$item") ;;
        # each word that is no source and no library goes to every compile, the folder after an -I too
        *) flags+=("$item") ;;
        esac
    done
    rm -rf "$OUT/lng_check_bare"
    mkdir -p "$OUT/lng_check_bare"
    for item in "${bare[@]}"; do
        # the place in front of the name keeps two sources with one name apart
        object="$OUT/lng_check_bare/${place}_$(basename "$item" .c).obj"
        "$clang" "${target[@]}" -std=c11 -O2 -Wall -Wextra "${flags[@]}" -c -o "$object" "$item" &
        lanes+=("$!")
        objects+=("$object")
        place=$((place + 1))
        if [ "${#lanes[@]}" -ge 8 ]; then
            wait "${lanes[0]}" || return 1
            lanes=("${lanes[@]:1}")
        fi
    done
    for lane in "${lanes[@]}"; do wait "$lane" || return 1; done
    "$clang" "${target[@]}" -nostdlib -o "$BINARY.exe" "${objects[@]}" "${PLATFORM_WINDOWS_LINK[@]}" "${libraries[@]}"
}
if [ "$stale" -eq 1 ] && [ "${#PLATFORM_WINDOWS_PROGRAM[@]}" -gt 0 ]; then
    lng_check_bare || { echo "  build failed: lng_check did not compile"; exit 2; }
elif [ "$stale" -eq 1 ]; then
    cc "${FILE_DEFS_LTO_CC[@]}" "${PLATFORM_LINUX_WORDS[@]+"${PLATFORM_LINUX_WORDS[@]}"}" -std=c11 -O2 -Wall -Wextra -o "$BINARY" "${SOURCES[@]}" || { echo "  build failed: lng_check did not compile"; exit 2; }
fi
cd "$TOP" || exit 2
"$BINARY"
