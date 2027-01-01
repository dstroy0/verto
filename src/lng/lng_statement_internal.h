// verto - Copyright (C) 2026 Douglas Quigg (dstroy0) <dquigg123@gmail.com>
// SPDX-License-Identifier: AGPL-3.0-or-later OR LicenseRef-Commercial OR LicenseRef-Educational
// lng_statement_internal.h: the state of the reader of statements, which lng_statement.c and lng_unit.c share.
#ifndef LNG_STATEMENT_INTERNAL_H
#define LNG_STATEMENT_INTERNAL_H
#include "lng_statement.h"

// what name.tsv has of a name, as bits
#define LISTED_FAIR 1u    // It can be a variable in each language.
#define LISTED_GIVEN 2u   // Python gives it a value before a program starts.
#define LISTED_LIBRARY 4u // The library of C has it.
// the parts of the state that a scope saves, as bits
#define SCOPE_SEEN 1u
#define SCOPE_CONSTANT 2u
#define SCOPE_SURE 4u

// A list of statements: its first and its last record, or LNG_NO_NODE. `ends` is 1 where no path reaches its end.
// `stops` is 1 where it can end the loop that holds it. `cut` is 1 where nothing past a statement of it runs
typedef struct
{
    unsigned int first;
    unsigned int last;
    int ends;
    int stops;
    int cut;
} LngRun;
// a variable that a block declares first. The program declares it before that block
typedef struct
{
    LngSpan name;
    unsigned int type;
    LngMarks marks;
} LngLift;
// the reader of the statements of one source
typedef struct
{
    const LngForms *forms;
    LngProgram *program;
    LngSource stream; // The tokens as the reader takes them, with those of the mends.
    LngReader reader;
    LngMaker maker;
    unsigned char *listed;
    LngLift *lift;
    unsigned int lifts;
    unsigned int statements;
    unsigned int room;
    unsigned int at;    // The next token.
    unsigned int note;  // The next comment.
    unsigned int depth; // The blocks that are open.
    unsigned int visit;
    int inside;  // 1 in a function, and 0 in the main program and outside.
    int looping; // 1 in the body of a loop.
    int answers;
    unsigned int answer;
} LngRead;
// where a statement starts: what the cells hold before it
typedef struct
{
    unsigned int statements;
    unsigned int values;
    unsigned int questions;
} LngPoint;

// the line of the token `at`, or 1 past the last token
unsigned int read_place(const LngRead *read, unsigned int at);
// 1 where the token `at` is the mark `mark`
int read_mark_is(const LngRead *read, unsigned int at, const char *mark);
// 1 where the token `at` is the name `word`
int read_word_is(const LngRead *read, unsigned int at, const char *word);
// 1 where the token `at` is a name, with its bytes into `name`
int read_name(const LngRead *read, unsigned int at, LngSpan *name);
// 1 where the tokens from `at` are those of `form`
int read_form_is(const LngRead *read, unsigned int at, const LngSource *form);
// the place of the mark `mark` from `at` on that no bracket holds, or `end`
unsigned int read_piece(const LngRead *read, unsigned int at, unsigned int end, const char *mark);
// a question at the line `place`: `before`, the name `name` and `after`
void read_asks(LngRead *read, unsigned int place, const char *before, LngSpan name, const char *after);
// a question whose text the caller writes on the line that this gives. read_asked ends it
VerbaLinea *read_asking(LngRead *read, unsigned int place);
void read_asked(LngRead *read);
// a question with the first words of the tokens from `at` to `end`
void read_asks_words(LngRead *read, unsigned int place, unsigned int at, unsigned int end);
// The record of the name `name`. Each name of the source and of the forms has one
LngName *read_known(const LngRead *read, LngSpan name);
// 1 where name.tsv has the bit `listed` for the name `name`
int read_listed(const LngRead *read, LngSpan name, unsigned int listed);
// the state of each name in a cell of the temporary tier, and the parts `parts` of it given back. The cell then goes
unsigned char *scope_saved(const LngRead *read);
void scope_restored(LngRead *read, unsigned char *saved, unsigned int parts);
// what the cells hold here, and the statements and the values past `point` given back
LngPoint read_point(const LngRead *read);
void read_dropped(LngRead *read, LngPoint point);
// a list with no statement, a list of one new statement of the kind `kind`, and `more` after `run`
LngRun run_none(void);
LngRun run_new(LngRead *read, LngStatementKind kind, unsigned int type, LngSpan name, unsigned int value);
LngRun run_joined(const LngRead *read, LngRun run, LngRun more);
// the words `marks` before `run`, where there is one
LngRun run_marked(LngRead *read, const LngMarks *marks, LngRun run);
// the comments before the line `place`, and the one that ends the line of the last statement, as statements
LngRun notes_before(LngRead *read, unsigned int place);
LngRun notes_beside(LngRead *read);
// the bridge words from the token `at` on whose bits `allowed` has, with `at` past them
LngMarks marks_read(const LngRead *read, unsigned int *at, unsigned int allowed);
int marks_has(const LngMarks *marks, LngMark mark);
void marks_add(LngMarks *marks, unsigned int mark);
// 1 where the name of a type stands at the token `at`, with its type into `type` and `at` past it
int read_type(LngRead *read, unsigned int *at, unsigned int *type);
// 1 where an expression stands at the token `at`, with its last record into `node` and `at` past it
int read_expression(LngRead *read, unsigned int *at, unsigned int *node);
// The value of the record `node` in the type `type`, or 0 with its question
int value_as(LngRead *read, unsigned int place, unsigned int type, unsigned int node, unsigned int *value);
// 1 where the value `at` or a part of it has one of the kinds `kinds`, each as a bit
int value_holds(const LngRead *read, unsigned int at, unsigned int kinds);
// `name` made a variable of the function, with a value or with none. In a block, the program declares it before that
void name_given(LngRead *read, int nested, LngSpan name, unsigned int type, int value, const LngMarks *marks);
// The array `name` whose sizes start at the token `at`. 1 with its statements into `run` and `at` past it
int array_read(LngRead *read, const LngMarks *marks, unsigned int type, LngSpan name, unsigned int *at, LngRun *run);
// the statements up to the brace that closes the block
LngRun block_read(LngRead *read, int nested);
// The statement at the token `at` as a question, where it has none since `point`. The reader goes on after it
void statement_asked(LngRead *read, unsigned int at, LngPoint point);
#endif
