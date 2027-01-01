// verto - Copyright (C) 2026 Douglas Quigg (dstroy0) <dquigg123@gmail.com>
// SPDX-License-Identifier: AGPL-3.0-or-later OR LicenseRef-Commercial OR LicenseRef-Educational
// lng_statement.h: the program of a source of C, or each question that the source has.
//
// A program holds no word of a language. It is a list of fixed records in one cell. A record names the first records of
// its parts and the record after it. Its values lie in another cell.
//
// The reader knows each name of the source by one record: its type, and whether its scope is open. It also knows
// whether the name has a value for every input. A scope saves that state at its start and gives it back at its end.
//
// Where the tables do not hold a statement, the reader asks. It then goes on with the next statement. A person thus
// gets all questions of a source at once.
//
// The Lean code of LngText.lean is the oracle: `read`, `sourceC`, `statementC` and `declared` there are the same rules.
#ifndef LNG_STATEMENT_H
#define LNG_STATEMENT_H
#include "lng_form.h"
#include "platform/platform.h"
#ifdef __cplusplus
extern "C"
{
#endif
// how deep a block can stand in others at max
#define LNG_BLOCKS_MAX 4000u
// the bytes that the questions of a source grow to at max
#define LNG_QUESTIONS_MAX (1ULL << 26u)
    typedef enum
    {
        LNG_STATEMENT_SET = 0,
        LNG_STATEMENT_UPDATE, // An assignment with an operator, on a word.
        LNG_STATEMENT_OUT,
        LNG_STATEMENT_TEXT,
        LNG_STATEMENT_ACT, // A call whose answer nothing reads.
        LNG_STATEMENT_BRANCH,
        LNG_STATEMENT_LOOP,
        LNG_STATEMENT_FOR,
        LNG_STATEMENT_ANSWER,
        LNG_STATEMENT_LEAVE,
        LNG_STATEMENT_STOP,
        LNG_STATEMENT_NEXT,
        LNG_STATEMENT_DECLARE,
        LNG_STATEMENT_BIND,  // The first value of a variable that belongs to its block or loop.
        LNG_STATEMENT_MARKS, // The words of the declaration after it.
        LNG_STATEMENT_NOTE,
        LNG_STATEMENT_ARRAY,
        LNG_STATEMENT_STORE,
        LNG_STATEMENT_CLEAR,
        LNG_STATEMENT_QUIT,
        LNG_STATEMENT_ABORT
    } LngStatementKind;
    // the places of the parts of a statement: the two sides of a branch, or the parts of a loop
    typedef enum
    {
        LNG_PART_YES = 0,
        LNG_PART_NO = 1,
        LNG_PART_FIRST = 0,
        LNG_PART_STEP = 1,
        LNG_PART_BODY = 2,
        LNG_PART_COUNT = 3
    } LngPart;
    // A statement. `value` is the value, the test or the sizes of an array. `more` is the value of a store, or the
    // first of the first values of an array, which stand one after another
    typedef struct
    {
        LngStatementKind kind;
        unsigned int type;
        unsigned int op;
        LngSpan name; // The name, or the text to the output.
        unsigned int value;
        unsigned int more;
        unsigned int byte;
        int beside; // 1 where a comment stands at the end of the line before it.
        const LngComment *note;
        LngMarks marks;
        unsigned int part[LNG_PART_COUNT]; // The first statement of each part.
        unsigned int next;
    } LngStatement;
    // a function with its body: the comments before it and the first statement
    typedef struct
    {
        unsigned int function; // Its place among the functions of the names.
        unsigned int note;     // The place of its first comment, and the count of them.
        unsigned int notes;
        unsigned int body;
    } LngBody;
    // The program of a source. It has the comments at the top, the variables outside the functions, the functions and
    // the main program. Where `questions` is not 0, `asked` holds a line for each question and the program is not whole
    typedef struct
    {
        LngSource source;
        LngNames names;
        LngValue *value;
        LngStatement *statement;
        LngBody *body;
        unsigned int bodies;
        unsigned int top; // The count of the comments at the top.
        unsigned int statics;
        unsigned int main;
        PlatformText asked;
        unsigned int questions;
    } LngProgram;
    // the program of the source at `path`, or its questions, into `program`
    void lng_program_read(const char *path, const LngForms *forms, LngProgram *program);
    // the cells of `program` given back
    void lng_program_free(LngProgram *program);
#ifdef __cplusplus
}
#endif

#endif
