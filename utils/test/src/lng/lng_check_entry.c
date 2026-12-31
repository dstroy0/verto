// verto - Copyright (C) 2026 Douglas Quigg (dstroy0) <dquigg123@gmail.com>
// SPDX-License-Identifier: AGPL-3.0-or-later OR LicenseRef-Commercial OR LicenseRef-Educational
// lng_check_entry.c: the entry of the test of the language check on Linux.
//
// The test links the runtime of Lean, which needs the start of the C library. That start runs first, and its _start
// takes the place of the platform's. This main reads what the platform's _start reads, and then enters the program as
// that _start does. It calls the platform alone.
//
// The pool of the platform starts a thread of its own. The platform lays the storage of that thread from the template
// of the image, which this entry reads from the headers of the program.
#include "platform/posix/linux/linux_runtime.h"

// the kinds of the entries of the vector of the kernel that this entry reads (linux/auxvec.h)
#define START_VECTOR_END 0uL
#define START_VECTOR_SEGMENTS 3uL
#define START_VECTOR_SEGMENT_COUNT 5uL
#define START_VECTOR_PAGE_BYTES 6uL
#define START_VECTOR_HARDWARE_CAPS 16uL
#define START_VECTOR_RANDOM 25uL
#define START_VECTOR_KERNEL_IMAGE 33uL

// the kinds of the headers of a program that this entry reads: the headers themselves, and the template of thread
// storage
#define START_SEGMENT_HEADERS 6u
#define START_SEGMENT_TEMPLATE 7u

// one header of a program of the image, as ELF64 lays it
typedef struct
{
    embed_u32 type;
    embed_u32 flags;
    embed_u64 offset;
    embed_u64 address;
    embed_u64 physical;
    embed_u64 file_bytes;
    embed_u64 memory_bytes;
    embed_u64 align;
} StartSegment;

// the header of the type `type` among those of `start`, or EMBED_NULL where the image has none
static const StartSegment *start_segment(const LinuxStart *start, embed_u32 type)
{
    // Explicit cast reads the headers that the kernel gave as the records that they are
    const StartSegment *const segments = (const StartSegment *)start->segments;
    for (unsigned long at = 0uL; at < start->segment_count; at += 1uL)
    {
        if (segments[at].type == type)
        {
            return &segments[at];
        }
    }
    return EMBED_NULL;
}

// The template of thread storage put into `start`, as the platform's entry reads it. The system can load this image at
// any address. The place of the headers less the address that they name is what each address of the image needs added
static void start_template_read(LinuxStart *start)
{
    const StartSegment *const headers = start_segment(start, START_SEGMENT_HEADERS);
    const StartSegment *const held = start_segment(start, START_SEGMENT_TEMPLATE);
    // the platform gives each storage 16 bytes of alignment at the fewest
    start->template_align = 16u;
    if (held == EMBED_NULL)
    {
        return;
    }
    // Explicit casts take the place of the headers as a number, and the sum as the address of the template
    const embed_u64 moved =
        (headers != EMBED_NULL) ? ((embed_u64)(embed_address)start->segments - headers->address) : 0u;
    start->template_bytes = (const void *)(embed_address)(held->address + moved);
    start->template_file = (embed_word)held->file_bytes;
    start->template_memory = (embed_word)held->memory_bytes;
    start->template_align = (held->align < 16u) ? 16u : (embed_word)held->align;
}

// the value of the kind `kind` in the vector of the kernel at `vector`, or 0 where the vector has none
static unsigned long start_vector_value(const unsigned long *vector, unsigned long kind)
{
    const unsigned long *entry = vector;
    while ((entry[0] != START_VECTOR_END) && (entry[0] != kind))
    {
        entry += 2;
    }
    return (entry[0] == kind) ? entry[1] : 0uL;
}

int main(int count, char **words, char **environment)
{
    LinuxStart start = {0};
    start.count = count;
    start.words = words;
    start.environment = environment;
    // the vector of the kernel follows the environment, as the platform's _start reads it
    char **after = environment;
    while (*after != EMBED_NULL)
    {
        after += 1;
    }
    start.vector = (const unsigned long *)(after + 1);
    // Explicit casts take the values of the kernel as the addresses that they are
    start.segments = (const void *)start_vector_value(start.vector, START_VECTOR_SEGMENTS);
    start.segment_count = start_vector_value(start.vector, START_VECTOR_SEGMENT_COUNT);
    start.page_bytes = start_vector_value(start.vector, START_VECTOR_PAGE_BYTES);
    start.hardware_caps = start_vector_value(start.vector, START_VECTOR_HARDWARE_CAPS);
    start.random = (const unsigned char *)start_vector_value(start.vector, START_VECTOR_RANDOM);
    start.vdso = (const void *)start_vector_value(start.vector, START_VECTOR_KERNEL_IMAGE);
    start_template_read(&start);
    linux_start_set(&start);
    return linux_program_run(count, words);
}
