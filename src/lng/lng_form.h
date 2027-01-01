// verto - Copyright (C) 2026 Douglas Quigg (dstroy0) <dquigg123@gmail.com>
// SPDX-License-Identifier: AGPL-3.0-or-later OR LicenseRef-Commercial OR LicenseRef-Educational
// lng_form.h: the forms of the statements of a language, from its tables, and their read against a source.
//
// A form is a text with gaps. `left` is a name, `right` is an expression, and a text that starts with `text` takes a
// text of the source. A row of the dirty table has a defect and the form that takes its place. A mend writes the tokens
// of that form over those of the defect, and the reader then reads the statement again.
//
// The Lean code of LngText.lean is the oracle: `startsAs`, `filled`, `mended` and `Raw.shown` there are the same rules.
#ifndef LNG_FORM_H
#define LNG_FORM_H
#include "lng_value.h"
#ifdef __cplusplus
extern "C"
{
#endif
// the defects with a form, the heads of a main program and the lines of a source that the tables have at max
#define LNG_DEFECTS_MAX 64u
#define LNG_HEADS_MAX 16u
#define LNG_LINES_MAX 32u
    // a defect of the dirty table, and the form that takes its place. A text with a character of `refuses` is no defect
    typedef struct
    {
        LngSource from;
        LngSource to;
        const char *refuses;
    } LngDefect;
    // the bridge words of a declaration, in the order of their places in LngMarks
    typedef enum
    {
        LNG_MARK_CONSTANT = 0,
        LNG_MARK_TEMPORARY,
        LNG_MARK_FILE,
        LNG_MARK_GLOBAL,
        LNG_MARK_COPY,
        LNG_MARK_ADDRESS,
        LNG_MARK_COUNT
    } LngMark;
    // the words that start a statement or a head
    typedef enum
    {
        LNG_WORD_IF = 0,
        LNG_WORD_ELSE,
        LNG_WORD_WHILE,
        LNG_WORD_FOR,
        LNG_WORD_BREAK,
        LNG_WORD_CONTINUE,
        LNG_WORD_RETURN,
        LNG_WORD_QUIT,
        LNG_WORD_ABORT,
        LNG_WORD_CLEAR,
        LNG_WORD_NOTHING, // A list of no parameters, and the answer of a function with none.
        LNG_WORD_COUNT
    } LngWordRole;
    // the forms of a language. The process reads them once and keeps them
    typedef struct
    {
        LngGrammar grammar;
        LngMeanings meanings;
        LngTable names;                     // name.tsv: the names that a program cannot give.
        LngTable dirty;                     // The dirty table, whose cells the defects name.
        LngSource out;                      // A text to the output.
        LngSource show[LNG_TYPE_COUNT];     // A value of each type to the output.
        LngSource update[LNG_BINARY_COUNT]; // An assignment with each operator.
        LngSource cast[LNG_TYPE_COUNT];     // A cast to each type.
        LngSource fixed;                    // The words of an argument that stays the same array.
        LngSource end;                      // The last statement of the main program.
        LngDefect defect[LNG_DEFECTS_MAX];  // In the order of the table.
        unsigned int defects;
        LngSource head[LNG_HEADS_MAX]; // Each head of a main program.
        unsigned int heads;
        LngSource line[LNG_LINES_MAX]; // Each line that a source can start with.
        unsigned int lines;
        LngWord word[LNG_WORD_COUNT];
        LngWord mark[LNG_MARK_COUNT];
        LngWord main;     // The name of the main program.
        const char *name; // The name of the language, for its questions.
        int wraps;        // 1 where a signed sum wraps by the answer of the dirty table.
        int alone;        // 1 where an inline function alone is one for the other files too.
    } LngForms;
    // what a form holds at its gaps
    typedef struct
    {
        LngSpan left;
        int named;
        unsigned int right; // The last record of the expression.
        int valued;
        LngSpan text;
    } LngHeld;
    // the forms of the language `language` from the tables in the folder `folder`, into `forms`
    void lng_forms_read(const char *folder, const char *language, LngForms *forms);
    // 1 where the form `form` stands at the next token of `reader`, with its gaps into `held` and the reader past it
    int lng_form_starts(LngReader *reader, const LngSource *form, LngHeld *held);
    // The defect that starts at the token `at` of `stream`, as the form that takes its place. 1 with the first token of
    // that form into `at`, or 0 where no defect starts there. `reader` reads `stream`
    int lng_form_mended(const LngForms *forms, LngReader *reader, LngSource *stream, unsigned int *at);
    // the bridge word of the mark `mark` of a declaration
    const char *lng_mark_name(unsigned int mark);
    // 1 where the kind `kind` of name.tsv has the name `name`
    int lng_name_listed(const LngForms *forms, LngSpan name, const char *kind);
#ifdef __cplusplus
}
#endif

#endif
