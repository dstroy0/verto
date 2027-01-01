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
    // what a name can be beside a variable: no array, an array, or an array that is an argument
    typedef enum
    {
        LNG_ARRAY_NONE = 0,
        LNG_ARRAY_OWN,
        LNG_ARRAY_PARAMETER // It does not know its first size, which is 0.
    } LngArrayKind;
// the bridge words of a declaration at max
#define LNG_MARKS_WORDS 8u
    // the bridge words before a declaration, in the order of the source, each one as its place in the list of them
    typedef struct
    {
        unsigned char word[LNG_MARKS_WORDS];
        unsigned int count;
    } LngMarks;
    // A name of a source with what the reader knows of it at a place. It can be a variable and an array in two scopes,
    // and a function beside them
    typedef struct
    {
        LngSpan name;
        unsigned int type; // The type of the variable, where `valued` is 1.
        int valued;        // 1 where the function has a variable with this name.
        int seen;          // 1 where its scope is open.
        int sure;          // 1 where it has a value for every input.
        int constant;      // 1 where its value does not change.
        int foreign;       // 1 where it belongs to another function.
        int stale;         // 1 where C declares it again with no value.
        int bound;         // 1 where it belongs to one block alone.
        LngMarks marks;    // The words of its declaration.
        LngArrayKind array;
        unsigned int array_type;
        unsigned int sizes;
        unsigned long long size[LNG_SIZES_MAX]; // 0 where a size is no constant.
        unsigned int function;                  // The place of the function with this name, or LNG_NO_NODE.
        unsigned int visit;                     // The last walk over the names of a value that met it.
        int held;                               // 1 where a function before has a variable or an array with this name.
        int held_main;                          // The same of the main program.
        int defined;                            // 1 where a function with this name has its body.
    } LngName;
    // how the author writes an array that a function takes: as a pointer, with no first size, or with one
    typedef enum
    {
        LNG_SHAPE_POINTER = 0,
        LNG_SHAPE_BARE,
        LNG_SHAPE_SIZED
    } LngShape;
    // a parameter of a function. An array has one size at least, and the first is 0
    typedef struct
    {
        LngSpan name;
        unsigned int type;
        unsigned int sizes;
        unsigned long long size[LNG_SIZES_MAX];
        LngMarks marks;
        LngShape shape;
        unsigned long long sized; // The first size where the author writes one.
    } LngParameter;
    // a function: its name, the type of its answer, and the run of its parameters
    typedef struct
    {
        LngSpan name;
        int answers;
        unsigned int type;
        unsigned int first;
        unsigned int parameters;
        LngMarks marks;
    } LngFunction;
    // the names that an expression can use, in the order of their bytes, and the functions that they name
    typedef struct
    {
        LngName *name;
        unsigned int names;
        LngFunction *function;
        unsigned int functions;
        LngParameter *parameter;
        unsigned int parameters;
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
        LNG_VALUE_SET,  // An assignment, which gives the value too.
        LNG_VALUE_STEP, // A step of 1, which gives the value before it.
        LNG_VALUE_ZEROS // As many zeros as its number says, among the first values of an array.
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
        int alone; // 1 where nothing reads the value, and a call can thus have no answer.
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
    // the record of the name `name`, or EMBED_NULL
    LngName *lng_name_found(const LngNames *names, LngSpan name);
    // the value `at` in the type `type`
    unsigned int lng_value_cast(LngMaker *maker, unsigned int type, unsigned int at);
    // the operator `op` of C on two values, after the conversions of C11 6.3.1.8
    unsigned int lng_value_joined(LngMaker *maker, unsigned int op, unsigned int left, unsigned int right);
    // the value `at` as a condition. A value there is true where it is not 0
    unsigned int lng_value_tested(LngMaker *maker, unsigned int at);
    // the count of a shift, as a number of its own type where it is one
    void lng_value_counted(LngMaker *maker, unsigned int at);
    // one more number of the type `type`
    unsigned int lng_value_number(LngMaker *maker, unsigned int type, unsigned long long number);
    // the variable `name` of the type `type` as one more value
    unsigned int lng_value_variable(LngMaker *maker, unsigned int type, LngSpan name);
    // `count` zeros of the type `type`, as one more value
    unsigned int lng_value_zeros(LngMaker *maker, unsigned int type, unsigned long long count);
    // the value `at` with all its parts again, in records of its own
    unsigned int lng_value_copied(LngMaker *maker, unsigned int at);
    // the type of a value. A comparison holds the type of its two sides, and its own value is a signed word, 0 or 1
    unsigned int lng_value_type(const LngValue *value);
    // the type that C gives two values of an operator (C11 6.3.1.8)
    unsigned int lng_type_common(unsigned int left, unsigned int right);
    // the places of the type `type`, 32 or 64
    unsigned int lng_type_places(unsigned int type);
    // 1 where the number `value` is below 0
    int lng_number_below(const LngValue *value);
    // what the mark of `length` bytes at `text` means, or zeros where no row has it
    LngMeaning lng_mark_meaning(const LngMeanings *meanings, LngSpan mark);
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
