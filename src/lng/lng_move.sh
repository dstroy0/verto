#!/usr/bin/env bash
# verto - Copyright (C) 2026 Douglas Quigg (dstroy0) <dquigg123@gmail.com>
# SPDX-License-Identifier: AGPL-3.0-or-later OR LicenseRef-Commercial OR LicenseRef-Educational
# lng_move.sh: builds lng_move (lng_move.c), the transpiler, into build/lng where its sources are newer. With words after
# it, it then runs the program with them, in the folder of the caller.
#
#     src/lng/lng_move.sh
#     src/lng/lng_move.sh tokens src/lng c examples/math/math.c
set -u

HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
source "$HERE/lng_program.sh"
lng_program_built lng_move lng_move.c lng_unit.c lng_statement.c lng_form.c lng_value.c lng_expression.c lng_source.c lng.c || exit 2
[ "$#" -eq 0 ] || "$LNG_BINARY" "$@"
