#!/usr/bin/env bash
# verto - Copyright (C) 2026 Douglas Quigg (dstroy0) <dquigg123@gmail.com>
# SPDX-License-Identifier: AGPL-3.0-or-later OR LicenseRef-Commercial OR LicenseRef-Educational
# lng_coverage.sh: the lines and the branches of src/lng and of includes that the test of the language check runs. It runs
# lng_check_test.sh with the counters of gcov. gcovr then writes build/sonarqube/coverage.xml, which the sonar scan reads.
#
# Its exit is not 0 where the test fails, or where a line or a branch has no run. PYTHON names the Python that has gcovr.
#
#     utils/test/src/lng/lng_coverage.sh
set -u

HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
TOP="$(cd "$HERE/../../../.." && pwd)"
source "$TOP/utils/tools/toolchain_where.sh"
cd "$TOP" || exit 2
LNG_COVERAGE=1 bash "$HERE/lng_check_test.sh" || exit $?

# the gcov of the version of cc, which Debian and Ubuntu name with the major version after it
MAJOR="$(cc -dumpversion | cut -d. -f1)"
GCOV="$(command -v "gcov-$MAJOR" || true)"
[ -n "$GCOV" ] || GCOV="$(dirname "$(command -v cc)")/gcov"
mkdir -p build/sonarqube
"${PYTHON:-python}" -m gcovr --root . --gcov-executable "$GCOV" --filter 'src/' --filter 'includes/' --sonarqube build/sonarqube/coverage.xml \
    --txt build/sonarqube/coverage.txt --print-summary --fail-under-line 100 --fail-under-branch 100 build/lng/lng_coverage_objects
