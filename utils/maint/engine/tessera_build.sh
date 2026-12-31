#!/usr/bin/env bash
# verto - Copyright (C) 2026 Douglas Quigg (dstroy0) <dquigg123@gmail.com>
# SPDX-License-Identifier: AGPL-3.0-or-later OR LicenseRef-Commercial OR LicenseRef-Educational

# A program that uses the device is a job on the device's tessera daemon (includes/compute/tessera). The program submits
# it through sims/cu/sim_job.cu. TESSERA_INCLUDES are the headers the program and sim_job.cu read.
#
# `tessera_build` compiles the client objects that the program links, and the seal that signs its job. It builds the
# daemon beside the program, which starts it when none answers. It reads TOP, OUT, HOST_FLAGS, GENCODE and INCLUDES.
#
# It takes the objects of exact_types_device_line, the line, the cellblock and the device hooks, which the daemon links.
# Each object compiles through shared_objects_built, one time for its words. It sets the arrays TESSERA_OBJECTS and
# TESSERA_SEAL, the object TESSERA_LEDGER and the array TESSERA_MEASURE. After it, `tessera_run_build` builds tessera_run
# beside the daemon.
#
# The seal reaches the tables of MMgr in each pass of nvcc. It compiles with -rdc=true, and the daemon and tessera_run
# link with the device link.
# The deps are those of the repository of this file. HELPER_TOP is its top, TESSERA_FOLDER the sources of tessera and
# TESSERA_BASE the includes of base
HELPER_TOP="$(cd "$(dirname "${BASH_SOURCE[0]}")/../../.." && pwd)"
TESSERA_FOLDER="$HELPER_TOP/deps/tessera/includes/compute/tessera"
TESSERA_BASE="$HELPER_TOP/deps/base/includes"
TESSERA_LONG_PATHS="$HELPER_TOP/deps/export/utils/test/support/long_paths.manifest"
TESSERA_INCLUDES=(-I "$TESSERA_FOLDER" -I "$TESSERA_BASE/codecs/obsignatio")
# the daemon and tessera_run are programs of the platform, as every program is. They link its process stage, its pool
# and system calls, and the carcer of the pool. TESSERA_PLATFORM holds the stage, the pool and the system calls, which
# tessera_build compiles. The carcer comes with the line of the caller
source "$HELPER_TOP/utils/tools/toolchain_where.sh"
# the shared objects go into the build folder of this repository, and the cache of them follows its headers
SHARED_OBJECTS_TOP="$HELPER_TOP"
FILE_DEFS_OWN_FOLDERS=(-I "$HELPER_TOP/includes")
source "$TESSERA_BASE/base/exact_types/exact_types.sh"
source "$TESSERA_FOLDER/tessera_sources.sh"

# the words that compile a C source of the daemon or of tessera_run, in the array that $1 names
tessera_words()
{
    local -n tessera_words_set="$1"
    case "$(uname -s)" in
        MINGW*|MSYS*|CYGWIN*)
            tessera_words_set=(nvcc "${PLATFORM_LINUX_NVCC_WORDS[@]+"${PLATFORM_LINUX_NVCC_WORDS[@]}"}" "${HOST_FLAGS[@]}" "${FILE_DEFS_LTO_NVCC[@]}" -Xcompiler "/std:c11 /O2" "${INCLUDES[@]}"
                               "${TESSERA_INCLUDES[@]}") ;;
        *)
            tessera_words_set=(cc -std=c11 "${FILE_DEFS_LTO_CC[@]}" -O2 -fPIC "${PLATFORM_LINUX_WORDS[@]+"${PLATFORM_LINUX_WORDS[@]}"}" "${INCLUDES[@]}" "${TESSERA_INCLUDES[@]}") ;;
    esac
}

# tessera_runtime_free PROGRAM: 0 where the program has no C runtime. The map of the linker names the library of each
# object in the program. The table of imports names no runtime that the link put inside the program, and thus the map is
# the check. A program of another system, and one whose caller keeps the C runtime, passes with no check
tessera_runtime_free()
{
    [[ "${#PLATFORM_WINDOWS_PROGRAM[@]}" -gt 0 ]] || return 0
    [ -s "$1.map" ] || { echo "  build failed: the linker wrote no map of $1"; return 1; }
    if grep -iE 'libcmt|libcpmt|libucrt|libvcruntime|msvcrt|msvcprt|vcruntime|ucrtbase|oldnames|api-ms-win-crt' "$1.map" | head -20 | grep .; then
        echo "  build failed: $1 has the objects above of a C runtime"
        return 1
    fi
    echo "  $(basename "$1") has no C runtime"
}

tessera_build()
{
    local linea_objects=("$@")
    local daemon_directory="$TESSERA_FOLDER"
    local includes=("${INCLUDES[@]}" "${TESSERA_INCLUDES[@]}")
    local daemon_objects=()
    local long_paths=()
    local daemon
    local daemon_libraries=()
    case "$(uname -s)" in
        MINGW*|MSYS*|CYGWIN*)
            long_paths=(-Xlinker /MANIFEST:EMBED -Xlinker "/MANIFESTINPUT:$(cygpath -m "$TESSERA_LONG_PATHS")")
            daemon="$OUT/tessera_daemon.exe"
            long_paths+=(-Xlinker "-MAP:$(cygpath -m "$daemon.map")")
            daemon_libraries=(-lpdh)
            ;;
        *)
            daemon="$OUT/tessera_daemon"
            ;;
    esac
    # the two clients, then the three that the clients and the daemon both link, then the daemon's own
    local words
    tessera_words words
    shared_objects_built words "$daemon_directory"/tessera_client_{socket,jobs}.c \
        "$daemon_directory"/tessera_{paths,frame,self,ledger,measure}.c \
        "$daemon_directory"/tessera_daemon_main.c || return 1
    TESSERA_OBJECTS=("${SHARED_OBJECTS[@]:0:5}")
    daemon_objects=("${SHARED_OBJECTS[@]:2}")
    # the ledger and the measure of the daemon, which a test of either links by itself. The measure takes its calls
    # into the system from the platform, which the daemon links too, with the calls of its endpoint
    TESSERA_LEDGER="${SHARED_OBJECTS[5]}"
    local measure="${SHARED_OBJECTS[6]}"
    shared_objects_built words "${PLATFORM_TESSERA_MEASURE[@]}" || return 1
    TESSERA_MEASURE=("$measure" "${SHARED_OBJECTS[@]}")
    daemon_objects+=("${SHARED_OBJECTS[@]}")
    shared_objects_built words "${PLATFORM_TESSERA_SERVE[@]}" || return 1
    daemon_objects+=("${SHARED_OBJECTS[@]}")
    # the daemon of Linux starts its helper of NVML through the programs of the platform
    shared_objects_built words "${PLATFORM_PROGRAMS[@]}" || return 1
    daemon_objects+=("${SHARED_OBJECTS[@]}")
    # the client starts the system's daemon through the programs of the platform, and joins it through its link, which
    # it links
    shared_objects_built words "${PLATFORM_PROGRAMS[@]}" "${PLATFORM_TESSERA_LINK[@]}" || return 1
    TESSERA_OBJECTS+=("${SHARED_OBJECTS[@]}")
    # the seal's device objects link with the line's, and so they take the caller's EXACT_TYPES_DEVICE_EXTRA too
    local seal_words=(nvcc "${PLATFORM_LINUX_NVCC_WORDS[@]+"${PLATFORM_LINUX_NVCC_WORDS[@]}"}" "${HOST_FLAGS[@]}" -std=c++20 -O2 -rdc=true "${EXACT_TYPES_DEVICE_EXTRA[@]+"${EXACT_TYPES_DEVICE_EXTRA[@]}"}" "${GENCODE[@]}" "${includes[@]}")
    exact_types_split_built seal_words "$TESSERA_BASE/codecs/obsignatio/obsignatio_hash.cu" "$TESSERA_FOLDER/obsignatio_seal.cu" || return 1
    TESSERA_SEAL=("${SHARED_OBJECTS[@]}")
    # the caller's objects stay as the caller compiled them
    local caller_objects=("${EXACT_TYPES_OBJECTS[@]+"${EXACT_TYPES_OBJECTS[@]}"}")
    exact_types_compile "${EXACT_TYPES_PLATFORM[@]}" || return 1
    TESSERA_PLATFORM=("${EXACT_TYPES_OBJECTS[@]}")
    EXACT_TYPES_OBJECTS=("${caller_objects[@]+"${caller_objects[@]}"}")
    rm -f "$daemon"
    EXACT_TYPES_PROGRAM_FLAGS=()
    exact_types_split_link "$daemon" "${long_paths[@]}" "${daemon_objects[@]}" "${linea_objects[@]}" "${TESSERA_PLATFORM[@]}" "${TESSERA_SEAL[@]}" "${daemon_libraries[@]}" "${EXACT_TYPES_LIBRARIES[@]}"
    [ -f "$daemon" ] || { echo "  build failed: the tessera daemon did not link"; return 1; }
    tessera_runtime_free "$daemon" || return 1
    # tessera_words gives the words of a C source, and the helper lies beside the daemon
    tessera_nvml_built "$OUT/tessera_nvml" "${words[@]}"
}

# tessera_run_build builds tessera_run, the host job's wrapper, beside the daemon tessera_build made, from the same
# client objects and seal. It takes the line's objects.
tessera_run_build()
{
    local linea_objects=("$@")
    local long_paths=()
    local run
    case "$(uname -s)" in
        MINGW*|MSYS*|CYGWIN*)
            long_paths=(-Xlinker /MANIFEST:EMBED -Xlinker "/MANIFESTINPUT:$(cygpath -m "$TESSERA_LONG_PATHS")")
            run="$OUT/tessera_run.exe"
            long_paths+=(-Xlinker "-MAP:$(cygpath -m "$run.map")")
            ;;
        *)
            run="$OUT/tessera_run"
            ;;
    esac
    rm -f "$run"
    local words
    tessera_words words
    shared_objects_built words "$TESSERA_FOLDER"/tessera_run_{common,child,main}.c \
        "${PLATFORM_TESSERA_RUN_OWN[@]}" || return 1
    EXACT_TYPES_PROGRAM_FLAGS=()
    exact_types_split_link "$run" "${long_paths[@]}" "${SHARED_OBJECTS[@]}" "${TESSERA_OBJECTS[@]}" "${linea_objects[@]}" "${TESSERA_PLATFORM[@]}" "${TESSERA_SEAL[@]}" "${EXACT_TYPES_LIBRARIES[@]}"
    [ -f "$run" ] || { echo "  build failed: tessera_run did not link"; return 1; }
    tessera_runtime_free "$run"
}
