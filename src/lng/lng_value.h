// verto - Copyright (C) 2026 Douglas Quigg (dstroy0) <dquigg123@gmail.com>
// SPDX-License-Identifier: AGPL-3.0-or-later OR LicenseRef-Commercial OR LicenseRef-Educational
// lng_value.h: the value of an expression of C, with the type of each of its parts, or the question that it asks.
//
// A value holds no word of a language. Each operator is a bridge word of the transpiler, and each type is one of
// LngType. C converts the two sides of an operator to one type (C11 6.3.1.8), and each such step is a record of its own
// here.
//
// The maker walks the records of an expression, whose parts stand before their whole. It calls itself nowhere. Each
// value is a fixed record in one cell, and a value stands after its parts.
//
// The Lean code of LngText.lean is the oracle: `exprC` there has the same rules.
#ifndef LNG_VALUE_H
#define LNG_VALUE_H
#include "lng_expression.h"
#ifdef __cplusplus
extern "C"
{
#endif
// the sizes of an array at max, and the marks of a value at max
#define LNG_SIZES_MAX 8u
#define LNG_MEANINGS_MAX 64u
// The values that one record of an expression makes at max. An assignment with an operator that wraps makes the most
#define LNG_VALUES_PER_NODE 10u
    // the operators on two values, each with its bridge word
    typedef enum
    {
        LNG_BINARY_ADD = 0,
        LNG_BINARY_SUB,
        LNG_BINARY_MUL,
        LNG_BINARY_DIV,
        LNG_BINARY_REM,
        LNG_BINARY_AND,
        LNG_BINARY_OR,
        LNG_BINARY_XOR,
        LNG_BINARY_LEFT,
        LNG_BINARY_RIGHT,
        LNG_BINARY_COUNT
    } LngBinary;
    // the operators on one value
    typedef enum
    {
        LNG_UNARY_NEGATIVE = 0,
        LNG_UNARY_NOT,
        LNG_UNARY_COUNT
    } LngUnary;
    // the comparisons
    typedef enum
    {
        LNG_COMPARE_LESS = 0,
        LNG_COMPARE_LESS_SAME,
        LNG_COMPARE_MORE,
        LNG_COMPARE_MORE_SAME,
        LNG_COMPARE_SAME,
        LNG_COMPARE_OTHER,
        LNG_COMPARE_COUNT
    } LngCompare;
    // what a mark does to its values
    typedef enum
    {
        LNG_MEANS_NOTHING = 0,
        LNG_MEANS_BINARY,
        LNG_MEANS_COMPARE,
        LNG_MEANS_BOTH,
        LNG_MEANS_EITHER,
        LNG_MEANS_SET,    // An assignment with no operator.
        LNG_MEANS_CHANGE, // An assignment with one.
        LNG_MEANS_UNARY,
        LNG_MEANS_UNLESS,
        LNG_MEANS_STEP // A step of 1 before a variable.
    } LngMeans;
    // a mark, with what it means between two values and what it means before one, each with its operator
    typedef struct
    {
        LngWord word;
        unsigned int between;
        unsigned int between_op;
        unsigned int before;
        unsigned int before_op;
    } LngMeaning;
    // what the maker of values knows of a language. The process reads it once and keeps it
    typedef struct
    {
        LngMeaning meaning[LNG_MEANINGS_MAX]; // In the order of their words.
        unsigned int meanings;
        LngWord size; // The word before each part of the length of an array.
        LngWord per;  // The mark between the two parts.
    } LngMeanings;
    // bytes of a source or of a table, which outlast each value
    typedef struct
    {
        const char *text;
        embed_word length;
    } LngSpan;
    typedef enum
    {
        LNG_NAME_VARIABLE = 0,
        LNG_NAME_ARRAY,
        LNG_NAME_PARAMETER // An array that is an argument. It does not know its first size, which is 0.
    } LngNameKind;
    // a name of a source: a variable or an array
    typedef struct
    {
        LngSpan name;
        LngNameKind kind;
        unsigned int type;
        int valued;   // 1 where a line before gave the variable a value.
        int constant; // 1 where its value does not change.
        int foreign;  // 1 where it belongs to another function.
        unsigned int sizes;
        unsigned long long size[LNG_SIZES_MAX];
    } LngName;
    // a parameter of a function. An array has one size at least, and the first is 0
    typedef struct
    {
        unsigned int type;
        unsigned int sizes;
        unsigned long long size[LNG_SIZES_MAX];
    } LngParameter;
    // a function: its name, the type of its answer, and the run of its parameters
    typedef struct
    {
        LngSpan name;
        int answers;
        unsigned int type;
        unsigned int first;
        unsigned int parameters;
    } LngFunction;
    // the names that an expression can use. The names and the functions each stand in the order of their bytes
    typedef struct
    {
        const LngName *name;
        unsigned int names;
        const LngFunction *function;
        unsigned int functions;
        const LngParameter *parameter;
    } LngNames;
    typedef enum
    {
        LNG_VALUE_VARIABLE = 0,
        LNG_VALUE_NUMBER,
        LNG_VALUE_BINARY,
        LNG_VALUE_UNARY,
        LNG_VALUE_CAST,
        LNG_VALUE_COMPARE,
        LNG_VALUE_UNLESS,
        LNG_VALUE_BOTH,
        LNG_VALUE_EITHER,
        LNG_VALUE_PICK,
        LNG_VALUE_CALL,
        LNG_VALUE_ELEMENT,
        LNG_VALUE_ARRAY, // An array as an argument.
        LNG_VALUE_LENGTH,
        LNG_VALUE_SET, // An assignment, which gives the value too.
        LNG_VALUE_STEP // A step of 1, which gives the value before it.
    } LngValueKind;
    // A value. `first` is its first part, `next` is the next part of the value `up`, and `parts` counts its parts
    typedef struct
    {
        LngValueKind kind;
        unsigned int type; // The type of the value, or that of the two sides of a comparison.
        unsigned int op;
        unsigned int first;
        unsigned int next;
        unsigned int up;
        unsigned int parts;
        LngSpan name;
        unsigned long long number; // The number in 64 places, with its sign in each place past its type.
    } LngValue;
    // the questions of a value, in the order of their texts
    typedef enum
    {
        LNG_ASKS_NOTHING = 0, // The tables do not hold the expression.
        LNG_ASKS_ARRAY_AS_VALUE,
        LNG_ASKS_NO_ARRAY,
        LNG_ASKS_CONSTANT,
        LNG_ASKS_FOREIGN,
        LNG_ASKS_NO_VALUE,
        LNG_ASKS_STEP_WRAPS,
        LNG_ASKS_FUNCTION,
        LNG_ASKS_ARGUMENTS,
        LNG_ASKS_INDEXES,
        LNG_ASKS_WIDE_INDEX,
        LNG_ASKS_ARRAY_TYPE,
        LNG_ASKS_VALUE_AS_ARRAY,
        LNG_ASKS_NO_ANSWER,
        LNG_ASKS_COUNT
    } LngAsks;
    // a question: what it asks, the name that it is about, and a count
    typedef struct
    {
        LngAsks asks;
        LngSpan name;
        unsigned int count;
    } LngQuestion;
    // the maker of values over the records of one expression, and the cell of the values that it wrote
    typedef struct
    {
        const LngMeanings *meanings;
        const LngNames *names;
        const LngSource *source;
        const LngNode *node;
        int wraps; // 1 where the author says that a signed sum wraps.
        LngValue *value;
        unsigned int room;
        unsigned int values;
        LngQuestion question;
    } LngMaker;
    // What the marks of the language `language` mean, from the tables in the folder `folder`, into `meanings`. The run
    // ends where the margin of a line makes the blocks, since the rules here are those of C
    void lng_meanings_read(const char *folder, const char *language, LngMeanings *meanings);
    // The value of the expression whose last record is `node`. 1 with its last value into `value`, or 0 with its first
    // question in `maker->question`
    int lng_value_made(LngMaker *maker, unsigned int node, unsigned int *value);
    // the question `question` put on `line`
    void lng_question_put(VerbaLinea *line, const LngQuestion *question);
    // the order of two records that each start with a LngSpan, by the bytes of their names
    int lng_span_order(const void *left, const void *right);
    // the bridge word of the operator `op` of a value of the kind `kind`, or "" where the kind has none
    const char *lng_value_op(LngValueKind kind, unsigned int op);
#ifdef __cplusplus
}
#endif

#endif
