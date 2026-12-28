#!/usr/bin/env bash
# verto - Copyright (C) 2026 Douglas Quigg (dstroy0) <dquigg123@gmail.com>
# SPDX-License-Identifier: AGPL-3.0-or-later OR LicenseRef-Commercial OR LicenseRef-Educational
# compile_cu_alone.sh: every CUDA source of verto compiled with nothing beside it but its deps. It exits with 1 where a
# source does not compile, and with 2 where the machine has no nvcc.
#
#     utils/test/compile_cu_alone.sh [architecture]
set -u
TOP="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
source "$TOP/utils/tools/toolchain_where.sh"
source "$TOP/deps/export/includes/program/build_parts/library.sh"
export NVCC_PROGRAM
NVCC_PROGRAM="$(toolchain_where cuda nvcc)" || exit 2
HOST_WORDS=(-Xcompiler -fPIC)
case "$(uname -s)" in
    MINGW* | MSYS* | CYGWIN*) HOST_WORDS=(-ccbin "$(toolchain_folder msvc cl)" -Xcompiler /Zc:preprocessor) || exit 2 ;;
    *) ;;
esac
cd "$TOP" || exit 1
WORDS=(-std=c++20 -rdc=true "-arch=${1:-sm_86}" "${HOST_WORDS[@]}" -I includes -I src/cu -I deps/orior/src/cu -I .)
for dep in deps/*/includes; do
    WORDS+=(-I "$dep")
done
WORDS+=(-I deps/export/includes/base/exact_types/integers -I deps/base/includes/base/exact_types/integers "${MMGR_LIBRARY_WORDS[@]}")
export OUT="build/compile_cu_alone"
rm -rf "$OUT"
mkdir -p "$OUT"

# one source into its object, with what nvcc prints beside it
compiled_alone() {
    local source="$1" name
    shift
    name="$OUT/$(printf '%s' "$source" | tr '/' '_')"
    "$NVCC_PROGRAM" "$@" -c "$source" -o "$name.o" > "$name.txt" 2>&1 || echo "  did not compile: $source"
}
export -f compiled_alone
# a compile of nvcc runs several programs, and so half the processors take one source each
LANES="$(($(getconf _NPROCESSORS_ONLN 2> /dev/null || echo 4) / 2))"
find src includes -name '*.cu' | sort > "$OUT/sources.lst"
xargs -P "$((LANES > 0 ? LANES : 1))" -I{} bash -c 'compiled_alone "$@"' _ {} "${WORDS[@]}" < "$OUT/sources.lst" | tee "$OUT/failed.lst"
grep -hE '(error|fatal)' "$OUT"/*.txt | sort | uniq -c | sort -rn | head -20
echo "compile CUDA alone: $(wc -l < "$OUT/sources.lst") sources, $(wc -l < "$OUT/failed.lst") not compiled"
[ ! -s "$OUT/failed.lst" ]
