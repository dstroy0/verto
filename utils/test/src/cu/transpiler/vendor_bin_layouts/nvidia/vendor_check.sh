#!/usr/bin/env bash
# verto - Copyright (C) 2026 Douglas Quigg (dstroy0) <dquigg123@gmail.com>
# SPDX-License-Identifier: AGPL-3.0-or-later OR LicenseRef-Commercial OR LicenseRef-Educational
# Builds the checks of the vendor's tables, the assembler, the container and the gate, and runs them. No check needs a
# device or a CUDA toolchain.
#
#   - `tables_funnel_check` and `tables_read_check` hold the vendor's tables off a capture of its disassembler.
#   - `constant_check` holds a read of the constant bank to the bank.
#   - `assemble_check` holds a text that the assembler puts into the learned forms.
#   - `container_check` holds the container of the carrier's launches.
#   - `gate_lists_check` holds the lists of the gate.
#   - `seeds_check` holds the memory operands that the seed program reads.
#
#     utils/test/src/cu/transpiler/vendor_bin_layouts/nvidia/vendor_check.sh
set -u

HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
TOP="$(cd "$HERE/../../../../../../.." && pwd)"
source "$TOP/utils/tools/toolchain_where.sh"
source "$TOP/includes/build_sources.sh"
OUT="$TOP/build/vendor_check"
LAYOUTS="$TOP/src/cu/transpiler/vendor_bin_layouts"
NVIDIA="$LAYOUTS/nvidia"
mkdir -p "$OUT"

WORDS=(cc -std=c11 "${FILE_DEFS_LTO_CC[@]}" "${PLATFORM_LINUX_WORDS[@]+"${PLATFORM_LINUX_WORDS[@]}"}" -O2 -Wall -Wextra
    "${EXACT_TYPES_FLAGS[@]}")
TABLES=("$NVIDIA"/tables/{nvidia_read,choices}.c)
FORMATS=("${FILE_DEFS_FORMATS[@]}" "${FILE_DEFS_LINEA[@]}" "${EXACT_TYPES_PLATFORM[@]}" "${EXACT_TYPES_CARCER[@]}")

# check_built NAME SOURCE...: the check NAME from its own source, the sources and what every check links
check_built()
{
    local name="$1"
    shift
    rm -f "$OUT/$name" "$OUT/$name.exe"
    shared_objects_built WORDS "$HERE/$name.c" "$@" "${FORMATS[@]}" || exit 1
    cc -std=c11 "${FILE_DEFS_LTO_CC[@]}" "${PLATFORM_LINUX_WORDS[@]+"${PLATFORM_LINUX_WORDS[@]}"}" -O2 -o "$OUT/$name" \
        "${SHARED_OBJECTS[@]}" "${EXACT_TYPES_LIBRARIES[@]}" > "$OUT/$name.log" 2>&1 ||
        { echo "  build failed: $name did not link"; tail -20 "$OUT/$name.log"; exit 1; }
}

check_built tables_funnel_check "$NVIDIA/tables/funnel.c"
check_built tables_read_check "${TABLES[@]}" "$NVIDIA/tables/seed.c"
check_built constant_check "$NVIDIA/cubin_safe/constant.c" "${TABLES[@]}" "$NVIDIA/tables/nvidia_print.c"
check_built assemble_check "$NVIDIA"/sass_machine/*.c "$NVIDIA"/sass_assemble/*.c "${TABLES[@]}"
check_built container_check "$NVIDIA/cubin_write.c" "$LAYOUTS"/container_{write,pattern,layout}.c
check_built gate_lists_check "$NVIDIA/cubin_safe/verdicts.c"
check_built seeds_check "$NVIDIA"/sass_listing_seeds/{memory_operands,qualifiers}.c

cd "$TOP" || exit 1
"$OUT/tables_funnel_check" || exit 1
"$OUT/tables_read_check" || exit 1
"$OUT/constant_check" || exit 1
"$OUT/assemble_check" "$TOP/deps/base/includes/file_defs/table/sm_86.khw" || exit 1
"$OUT/container_check" "$NVIDIA/elf64_nvidia.tsv" || exit 1
"$OUT/gate_lists_check" || exit 1
"$OUT/seeds_check" || exit 1
echo "  vendor check exit 0"
