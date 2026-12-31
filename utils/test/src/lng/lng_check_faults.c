// verto - Copyright (C) 2026 Douglas Quigg (dstroy0) <dquigg123@gmail.com>
// SPDX-License-Identifier: AGPL-3.0-or-later OR LicenseRef-Commercial OR LicenseRef-Educational
// lng_check_faults.c: the faults of the system that no input gives, for the test of the language check.
//
// The link gives --wrap for each function here. A call of the function then comes to its __wrap_ form in this file, and
// the __real_ form is the function itself. The variable LNG_FAULT names the one fault of a run:
//
// - In read, the pages of a file do not open.
// - In proof, the pages of a Lean file do not open.
// - In lines, the lines of a file do not read.
// - In text, the pool gives no cell for the text of the notes.
// - In walk, a folder has one more file at its second listing.
// - In runtime, the module of Lean does not start.
// - In source, a source does not read after the system gave its size.
// - In comments, the text of a source has one more comment at the second walk of its comments.
// - In tokens, the code of a source has one more token at the second walk of its tokens.
//
// With no LNG_FAULT, each call goes to the function itself. The programs of src/lng have no part of this file.
#include <lean/lean.h>

#include "cellularum_laboro/cellularum_laboro.h"
#include "embed_types.h"
#include "file_defs/kfile_lines/kfile_lines.h"
#include "memoria_operor/memoria_operor.h"
#include "platform/platform.h"

int __real_kfile_lines_read(KfileLines *file, const char *path);
int __wrap_kfile_lines_read(KfileLines *file, const char *path);
int __real_kfile_lines_table(KfileLines *file, KfileLineTable *table);
int __wrap_kfile_lines_table(KfileLines *file, KfileLineTable *table);
const char *__real_platform_text_bytes(PlatformText *text);
const char *__wrap_platform_text_bytes(PlatformText *text);
int __real_platform_folder_listed(const char *path, PlatformFolderEntry each, void *context);
int __wrap_platform_folder_listed(const char *path, PlatformFolderEntry each, void *context);
lean_object *__real_initialize_Lng_LngLift(embed_u8 builtin);
lean_object *__wrap_initialize_Lng_LngLift(embed_u8 builtin);
int __real_platform_file_read(const char *path, void *out, unsigned long long capacity, unsigned long long *bytes);
int __wrap_platform_file_read(const char *path, void *out, unsigned long long capacity, unsigned long long *bytes);
void *__real_platform_cell_taken(unsigned long long bytes, unsigned int place, int ephemeral);
void *__wrap_platform_cell_taken(unsigned long long bytes, unsigned int place, int ephemeral);
PLATFORM_NORETURN void __real_platform_process_ended(int code);
PLATFORM_NORETURN void __wrap_platform_process_ended(int code);

// 1 where LNG_FAULT names `fault`
static int fault_given(const char *fault)
{
    char given[PLATFORM_ENVIRONMENT_BYTES];
    return (platform_environment("LNG_FAULT", given, EMBED_SIZEOF(given)) != 0ULL) &&
           EMBED_CALL(cellul.eq, CatenaFinitaCfg, .src = given, .cap = EMBED_SIZEOF(given), .other = fault,
                      .ci = EMBED_FALSE);
}

int __wrap_kfile_lines_read(KfileLines *file, const char *path)
{
    const int stopped = fault_given("read") ||
                        (fault_given("proof") &&
                         EMBED_CALL(cellul.has, CatenaFinitaCfg, .src = path, .cap = PLATFORM_TEXT_TO_TERMINATOR,
                                    .other = ".lean", .other_cap = PLATFORM_TEXT_TO_TERMINATOR, .ci = EMBED_FALSE));
    return stopped ? 0 : __real_kfile_lines_read(file, path);
}

int __wrap_kfile_lines_table(KfileLines *file, KfileLineTable *table)
{
    return fault_given("lines") ? 0 : __real_kfile_lines_table(file, table);
}

const char *__wrap_platform_text_bytes(PlatformText *text)
{
    return fault_given("text") ? EMBED_NULL : __real_platform_text_bytes(text);
}

int __wrap_platform_folder_listed(const char *path, PlatformFolderEntry each, void *context)
{
    static unsigned int s_listings = 0u;
    const int listed = __real_platform_folder_listed(path, each, context);
    s_listings += 1u;
    if ((s_listings > 1u) && fault_given("walk"))
    {
        each(context, "one_more_lng.tsv", 0);
    }
    return listed;
}

// the persistent cells since the last read of a file: the text of a source, its code, its comments and its tokens
static void *s_kept[4];
static unsigned int s_kepts = 0u;

int __wrap_platform_file_read(const char *path, void *out, unsigned long long capacity, unsigned long long *bytes)
{
    s_kepts = 0u;
    return fault_given("source") ? 0 : __real_platform_file_read(path, out, capacity, bytes);
}

void *__wrap_platform_cell_taken(unsigned long long bytes, unsigned int place, int ephemeral)
{
    void *const cell = __real_platform_cell_taken(bytes, place, ephemeral);
    if ((ephemeral != PLATFORM_TIER_PERSISTENT) || (s_kepts >= 4u))
    {
        return cell;
    }
    s_kept[s_kepts] = cell;
    s_kepts += 1u;
    // the first walk is over, and the cell of what it counted is the last one that the program takes before the second
    const int comments = (s_kepts == 3u) && fault_given("comments");
    if (comments || ((s_kepts == 4u) && fault_given("tokens")))
    {
        EMBED_CALL(memor.cpy, MemoriaCfg, .dst = s_kept[comments ? 0u : 1u], .src = "//", .bytes = 2u);
    }
    return cell;
}

lean_object *__wrap_initialize_Lng_LngLift(embed_u8 builtin)
{
    return fault_given("runtime")
               ? lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("a fault of the test")))
               : __real_initialize_Lng_LngLift(builtin);
}

#if defined(LNG_COVERAGE)
void __gcov_dump(void);

#if defined(__linux__)
// The libgcov of GCC calls strtol by the name that glibc 2.38 gives it. The link of Lean has an older glibc, which does
// not have that name. For the numbers that libgcov reads, the two are the same
long __isoc23_strtol(const char *text, char **end, int base);
long __isoc23_strtol(const char *text, char **end, int base)
{
    // libgcov reads a count in base 10 from its own variables of the environment
    (void)base;
    const char *after = text;
    const long value = (long)EMBED_CALL(cellul.to_long, TransfiguroCfg, .src = text, .end = &after);
    if (end != EMBED_NULL)
    {
        // Explicit cast gives the caller its own text back, as strtol does
        *end = (char *)after;
    }
    return value;
}
#endif
#endif

// the counts of gcov go to their files first, as the platform ends the process with no exit of the C library
void __wrap_platform_process_ended(int code)
{
#if defined(LNG_COVERAGE)
    __gcov_dump();
#endif
    __real_platform_process_ended(code);
}
