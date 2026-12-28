# verto - Copyright (C) 2026 Douglas Quigg (dstroy0) <dquigg123@gmail.com>
# SPDX-License-Identifier: AGPL-3.0-or-later OR LicenseRef-Commercial OR LicenseRef-Educational
# build_sources.sh, sourced by a build script of verto. It takes the lists of base and of tessera from deps. It adds the
# k-formats and the include folders of verto to them. exact_types.sh of base tells what each list is for.
#
#     source includes/build_sources.sh
if [ -z "${VERTO_BUILD_TOP:-}" ]; then
    VERTO_BUILD_TOP="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
    # the objects go into the build folder of verto, and the cache of the objects follows its headers
    SHARED_OBJECTS_TOP="$VERTO_BUILD_TOP"
    FILE_DEFS_OWN=("$VERTO_BUILD_TOP/deps/base/includes/file_defs/kfile_lines/kfile_lines.c"
        "$VERTO_BUILD_TOP"/deps/base/includes/file_defs/{ksc/ksc,krf/krf}.c)
    FILE_DEFS_OWN_FOLDERS=(-I "$VERTO_BUILD_TOP/includes" -I "$VERTO_BUILD_TOP/src/cu" -I "$VERTO_BUILD_TOP/deps/orior/src/cu" -I "$VERTO_BUILD_TOP/deps/orior/includes" -I "$VERTO_BUILD_TOP"
        -I "$VERTO_BUILD_TOP/deps/tessera/includes")
    source "$VERTO_BUILD_TOP/deps/base/includes/base/exact_types/exact_types.sh"
    source "$VERTO_BUILD_TOP/deps/tessera/includes/compute/tessera/tessera_sources.sh"
    # the probe of a part: its fault rule, over the programs of the platform
    PLATFORM_PROBE=("$VERTO_BUILD_TOP"/includes/platform/{windows/windows_probe,posix/posix_probe}.c "${PLATFORM_PROGRAMS[@]}")
fi
