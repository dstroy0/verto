#!/usr/bin/env bash
# verto - Copyright (C) 2026 Douglas Quigg (dstroy0) <dquigg123@gmail.com>
# SPDX-License-Identifier: AGPL-3.0-or-later OR LicenseRef-Commercial OR LicenseRef-Educational
# lng_check.sh: builds lng_check (lng_check.c) into build/lng where its sources are newer, then runs it from the top of
# the tree. It checks the three language tables against each other. Its exit is lng_check's.
#
#     src/lng/lng_check.sh
set -u

HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
source "$HERE/lng_program.sh"
lng_program_built lng_check lng_check.c lng.c || exit 2
cd "$TOP" || exit 2
"$LNG_BINARY"
