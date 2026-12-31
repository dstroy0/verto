// verto - Copyright (C) 2026 Douglas Quigg (dstroy0) <dquigg123@gmail.com>
// SPDX-License-Identifier: AGPL-3.0-or-later OR LicenseRef-Commercial OR LicenseRef-Educational
// lng_internal.h: the bounds and the types of the check of lng, and the functions of lng.c that its callers share. The
// callers are the program, its test and a check in LStar
#ifndef LNG_INTERNAL_H
#define LNG_INTERNAL_H
#include "cellularum_laboro/cellularum_laboro.h"
#include "lng.h"
#include "memoria_operor/memoria_operor.h"
#include "platform/platform.h"
#include "verba_scribo/verba_scribo.h"

#if defined(_WIN32)
#include <windows.h>
#else
#include "platform/posix/posix_kernel.h"
#endif

// the widths a high order type is
#define LNG_HOL_BITS 4u
// the operators the high order language writes as C writes them, with no word of its own
#define LNG_HOL_AS_C 21u
// the bytes the notes of a check grow to at max
#define LNG_NOTES_MAX (1ULL << 26u)
// the bytes of the words of one group of synonyms, joined, their terminator among them
#define LNG_GROUP_BYTES 1024u

// A key and the row it comes from. They sort in the order of the keys, and then of the rows. A run of one key then
// holds its rows in their order
typedef struct
{
    LngWord key;
    unsigned int row;
} LngKeyed;

// A key and one member of its set. They sort in the order of the keys, and then of the members, none twice. A run
// of one key is then its set
typedef struct
{
    LngWord key;
    LngWord member;
} LngPair;
PLATFORM_NORETURN void lng_refused(const char *reason);
void *lng_taken(void *cell);
unsigned long long lng_words_settled(LngWord *words, unsigned long long count);
void lng_word_kept(VerbaLinea *line);
LngWord *lng_words_taken(unsigned long long count);
const unsigned int *lng_rows_of(const LngTable *table, const char *column, const char *value, unsigned int *count);
int lng_row_targeted(const LngTable *table, unsigned int row);
int lng_text_order(const char *left, const char *right, embed_word cap);
void lng_sorted(void *elements, unsigned long long count, embed_word size, int (*order)(const void *, const void *));
void lng_few_settled(LngFew *few);
unsigned long long lng_pairs_settled(LngPair *pairs, unsigned long long count);
unsigned long long lng_pairs_run(const LngPair *pairs, unsigned long long count, const char *key,
                                 unsigned long long *first);
int lng_one_of(const char *text, const char *const *texts, unsigned int count);
embed_word lng_length(const char *text);
int lng_same(const char *left, const char *right);
LngPair *lng_pairs_taken(unsigned long long count);
void lng_pair_set(LngPair *pair, const char *key, const char *member);

#endif
