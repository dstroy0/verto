// verto - Copyright (C) 2026 Douglas Quigg (dstroy0) <dquigg123@gmail.com>
// SPDX-License-Identifier: AGPL-3.0-or-later OR LicenseRef-Commercial OR LicenseRef-Educational
// engine_config_program.h: the block of a program that the record machine runs, with its commands and its states
#ifndef ENGINE_CONFIG_PROGRAM_H
#define ENGINE_CONFIG_PROGRAM_H

#include "engine_config_key.h"

// the signum of a program, EngineSignum
#include "file_defs/krep/krep_sections.h"

// the spacings a spaced pair takes, 2^j for every j below this: each one an unsigned int represents
#define ENGINE_SPACINGS 32u

#ifdef __cplusplus
extern "C"
{
#endif

    // A program resident on the device keeps a block: what it is, what the scheduler sends it, where it is and how it
    // left. The program runs on its own, and checks in to its block as it goes. It yields before its time to live runs
    // out, and leaves in the block all that a launch needs to resume it. The scheduler writes only the command.
    //
    // The program writes the rest while a launch refers to the block, and the checksum seals the block when none does.
    // Every word is 64 bits, a device address among them. The host and the device read one layout.
    typedef enum
    {
        ENGINE_PROGRAM_RUN = 0,
        ENGINE_PROGRAM_YIELD = 1,
        ENGINE_PROGRAM_STOP = 2
    } EngineProgramCommand;

    // where a program is: it runs, it yielded for a resume, it waits for its grant, or it is at one of its exits. The
    // exits of a question are true, false, malformed (it built no lattice) and answered (the answer table had it). The
    // exit of a sweep is complete, with its records written. The grant of a program that waits is more than the
    // scheduler has free, and it runs after the space frees
    typedef enum
    {
        ENGINE_PROGRAM_PLACED = 0,
        ENGINE_PROGRAM_RUNNING = 1,
        ENGINE_PROGRAM_YIELDED = 2,
        ENGINE_PROGRAM_DONE = 3,
        ENGINE_PROGRAM_TRUE = 4,
        ENGINE_PROGRAM_FALSE = 5,
        ENGINE_PROGRAM_MALFORMED = 6,
        ENGINE_PROGRAM_ANSWERED = 7,
        ENGINE_PROGRAM_STOPPED = 8,
        ENGINE_PROGRAM_FAULT = 9,
        ENGINE_PROGRAM_WAITING = 10
    } EngineProgramState;

// the blocks that one program reads from and that read from it, at max
#define ENGINE_PROGRAM_LINKS 4u

    typedef struct
    {
        // what it is: its signum, the run that the scheduler arranged it for, and the launch that runs it
        EngineSignum signature;
        unsigned long long generation;
        unsigned long long owner;
        // what the scheduler sends it (EngineProgramCommand), and the grant that limits it. The grant has registers
        // for each thread, threads for each launch, and the device bytes of the local frame across them. It also has
        // the shared memory that each thread block uses its registers in. The scheduler measures it exactly, from the
        // widths of the program
        unsigned long long command;
        unsigned long long grant_registers;
        unsigned long long grant_threads;
        unsigned long long grant_bytes;
        unsigned long long grant_shared;
        // where it is (EngineProgramState): the next lane that it runs (execaddr), and the step that it left in a lane.
        // That step is evacaddr, 0 where it leaves between lanes. Then the limbs of the register map, and the registers
        // that it saved there
        unsigned long long state;
        unsigned long long offset;
        unsigned long long step;
        unsigned long long span;
        unsigned long long saved;
        // its clock, in nanoseconds of the device timer. It has the time that a launch runs before it yields, and the
        // check-in that the scheduler limits it to. It has the start of this launch, the time across every launch of
        // the run, and the own time of this launch
        unsigned long long ttl;
        unsigned long long wdt;
        unsigned long long launch_time;
        unsigned long long runtime;
        unsigned long long exectime;
        // its progress: check-ins in order, the last one's time, the launches the run took, its lanes and the errored
        unsigned long long checkin;
        unsigned long long checkin_time;
        unsigned long long launches;
        unsigned long long lanes;
        unsigned long long error;
        // how it failed: the engine module and the site, as EngineError records them
        unsigned long long error_module;
        unsigned long long error_site;
        // its wires: the blocks that it reads, the blocks that read it, and the words that each link makes and uses.
        // Then its result, its length in words, and the block that launched it
        unsigned long long inputs[ENGINE_PROGRAM_LINKS];
        unsigned long long outputs[ENGINE_PROGRAM_LINKS];
        unsigned long long produced[ENGINE_PROGRAM_LINKS];
        unsigned long long consumed[ENGINE_PROGRAM_LINKS];
        unsigned long long result;
        unsigned long long result_words;
        unsigned long long parent;
        // CRC-64/XZ over every word above
        unsigned long long checksum;
    } EngineProgramBlock;

#ifdef __cplusplus
}
#endif

#endif
