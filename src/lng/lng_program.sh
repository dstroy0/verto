# shellcheck shell=bash
# verto - Copyright (C) 2026 Douglas Quigg (dstroy0) <dquigg123@gmail.com>
# SPDX-License-Identifier: AGPL-3.0-or-later OR LicenseRef-Commercial OR LicenseRef-Educational
# lng_program.sh, sourced by the build script of each program of src/lng. It gives the top of the tree as TOP, the folder
# of the products as OUT, and the build of a program.
#
#     source "$HERE/lng_program.sh"
#     lng_program_built lng_check lng_check.c lng.c
TOP="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
source "$TOP/utils/tools/toolchain_where.sh"
# a program of Windows links no C runtime (platform.sh of base)
PLATFORM_WINDOWS_BARE=1
source "$TOP/includes/build_sources.sh"
OUT="$TOP/build/lng"
mkdir -p "$OUT"

# lng_program_bare BINARY SOURCE...: a program of Windows with the entry and the string shim of the platform, and with no
# default library. Clang compiles and links it, since that entry is for its target. The reader of expressions calls itself
# up to a bound, and the 1 MB that Windows gives a stack is less than that takes. The program thus reserves 8 MB, as Linux
# and macOS do. 0, or 1 where a source did not compile or link
lng_program_bare() {
    local binary="$1"
    shift
    local clang
    clang="$(toolchain_where llvm clang)" || { echo "  build failed: a program with no C runtime needs clang"; return 1; }
    local target=(--target=x86_64-pc-windows-msvc)
    local flags=() libraries=() bare=() objects=() lanes=()
    local item object lane place=0
    for item in "$@" "${PLATFORM_WINDOWS_PROGRAM[@]}"; do
        case "$item" in
        *.c) bare+=("$item") ;;
        -l*) libraries+=("$item") ;;
        # each word that is no source and no library goes to every compile, the folder after an -I too
        *) flags+=("$item") ;;
        esac
    done
    rm -rf "${binary}_bare"
    mkdir -p "${binary}_bare"
    for item in "${bare[@]}"; do
        # the place in front of the name keeps two sources with one name apart
        object="${binary}_bare/${place}_$(basename "$item" .c).obj"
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
    "$clang" "${target[@]}" -nostdlib -Xlinker -STACK:8388608 -o "$binary.exe" "${objects[@]}" "${PLATFORM_WINDOWS_LINK[@]}" "${libraries[@]}"
}

# lng_program_built NAME SOURCE...: the program NAME in OUT, from the sources of src/lng. It builds where one of them, a header
# there or the header of the ladder is newer. LNG_BINARY holds its path. 0, or 1 where the build failed
lng_program_built() {
    local name="$1"
    shift
    LNG_BINARY="$OUT/$name"
    local sources=("${@/#/$TOP/src/lng/}" "${FILE_DEFS_FORMATS[@]}" "${EXACT_TYPES_PLATFORM_PROGRAM[@]}")
    local built="$LNG_BINARY"
    [ -f "$built.exe" ] && built="$built.exe"
    local stale=0
    [ -f "$built" ] || stale=1
    local source
    for source in "${sources[@]}" "$TOP"/src/lng/*.h "$TOP/includes/compute/transpiler/transpiler_ladder/transpiler_ladder_calls.h" \
        "$TOP/deps/base/includes/file_defs/kfile_lines/kfile_lines.h" "$TOP/deps/base/includes/file_defs/qry/writer/qry_member.h"; do
        [ "$source" -nt "$built" ] && stale=1
    done
    [ "$stale" -eq 1 ] || return 0
    if [ "${#PLATFORM_WINDOWS_PROGRAM[@]}" -gt 0 ]; then
        lng_program_bare "$LNG_BINARY" "${sources[@]}" || { echo "  build failed: $name did not compile"; return 1; }
    else
        cc "${FILE_DEFS_LTO_CC[@]}" "${PLATFORM_LINUX_WORDS[@]+"${PLATFORM_LINUX_WORDS[@]}"}" -std=c11 -O2 -Wall -Wextra -o "$LNG_BINARY" "${sources[@]}" ||
            { echo "  build failed: $name did not compile"; return 1; }
    fi
}
