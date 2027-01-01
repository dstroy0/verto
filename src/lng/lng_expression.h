// verto - Copyright (C) 2026 Douglas Quigg (dstroy0) <dquigg123@gmail.com>
// SPDX-License-Identifier: AGPL-3.0-or-later OR LicenseRef-Commercial OR LicenseRef-Educational
// lng_expression.h: an expression of a language as the transpiler reads it, by its marks.
//
// The tables give each word of the language. <language>_text.tsv has the forms of the values, and a form names its
// gaps. The reader walks the tokens of a form beside those of the source. mark.tsv says how tight each mark holds its
// sides.
//
// An expression is a list of fixed records in one cell. Each record takes one token of the source at least, and so the
// count of the tokens is the bound of the cell. A record stands after the records of its parts.
//
// The Lean code of LngText.lean is the oracle: `expression`, `binary`, `operand` and `single` there are the same rules.
#ifndef LNG_EXPRESSION_H
#define LNG_EXPRESSION_H
#include "lng_source.h"
#ifdef __cplusplus
extern "C"
{
#endif
// the words that mean something to the reader of expressions, the forms of the values, and the names of the types at
// max
#define LNG_ROLES_MAX 128u
#define LNG_FORMS_MAX 16u
#define LNG_TYPES_MAX 48u
// the tightest level that a mark between two values can have. The loosest is 1
#define LNG_LEVELS_MAX 12u
// the tokens of the name of a type at max
#define LNG_TYPE_WORDS 6u
// How deep the reader can call itself at max. An expression in parentheses takes two calls, and one after a mark takes
// one
#define LNG_DEPTH_MAX 2000u
// the place of no record
#define LNG_NO_NODE 0xffffffffu
    // the types of the program, in the order of the parts that name them
    typedef enum
    {
        LNG_TYPE_WORD = 0,
        LNG_TYPE_SIGNED_WORD,
        LNG_TYPE_WIDE,
        LNG_TYPE_SIGNED_WIDE,
        LNG_TYPE_COUNT
    } LngType;
    // a word with what it means to the reader: its roles, its level as a mark between two values, and the type of a
    // role
    typedef struct
    {
        LngWord word;
        unsigned int roles;
        unsigned int level;
        unsigned int type;
    } LngRole;
    // a form of a value: the rule that reads it, its type, and its tokens
    typedef struct
    {
        unsigned int rule;
        unsigned int type;
        LngSource text;
    } LngForm;
    // the name of a type, as the tokens that a source gives it
    typedef struct
    {
        LngWord word[LNG_TYPE_WORDS];
        unsigned int words;
        unsigned int type;
    } LngTypeName;
    // what the reader of expressions knows of a language. The process reads it once and keeps it
    typedef struct
    {
        LngSigns signs;
        LngRole role[LNG_ROLES_MAX]; // In the order of their words.
        unsigned int roles;
        LngForm form[LNG_FORMS_MAX]; // In the order in which the reader tries them.
        unsigned int forms;
        LngSource pick;                       // The form of a choice of two values.
        LngTypeName type_name[LNG_TYPES_MAX]; // The longest first.
        unsigned int type_names;
        LngWord letter[LNG_TYPE_COUNT]; // What a form writes for a signed type.
        unsigned int compares;          // The level of a comparison where two in a row join, or 0.
    } LngGrammar;
    typedef enum
    {
        LNG_NODE_NAME = 0,
        LNG_NODE_NUMBER,
        LNG_NODE_BINARY,
        LNG_NODE_UNARY,
        LNG_NODE_ASSIGN, // An assignment whose value the source reads.
        LNG_NODE_STEP,   // A step of 1 that gives the value before it.
        LNG_NODE_PICK,
        LNG_NODE_CALL,
        LNG_NODE_ELEMENT,
        LNG_NODE_LINK, // A link of a chain: a dot, a name and at most one argument.
        LNG_NODE_CAST,
        LNG_NODE_CLASS, // A value with the class of a chain around it.
        LNG_NODE_SIZE,
        LNG_NODE_AS_INT,
        LNG_NODE_FORM // A form of the table, with the rule that reads it.
    } LngNodeKind;
    // A record of an expression. `first` is its first part, and `next` is the next part of the record that has this
    // one. `parts` counts its parts
    typedef struct
    {
        LngNodeKind kind;
        unsigned int token; // The token with its name, its mark or its number.
        unsigned int type;  // A type, that of a number of C among them. In a step, 0 adds 1 and 1 takes it away.
        unsigned int rule;
        unsigned int first;
        unsigned int next;
        unsigned int parts;
        int no_sign;              // 1 where C reads the number as one of a type with no sign.
        unsigned long long value; // The value of a number.
    } LngNode;
    // the reader over the tokens of a source: the next token, and the records that it wrote
    typedef struct
    {
        const LngGrammar *grammar;
        const LngSource *source;
        LngNode *node;
        unsigned int room;
        unsigned int nodes;
        unsigned int at;
        unsigned int depth;
    } LngReader;
    // the grammar of the language `language` from the tables in the folder `folder`, into `grammar`
    void lng_grammar_read(const char *folder, const char *language, LngGrammar *grammar);
    // The expression at the token `reader->at`. 1 with its last record into `node` and `reader->at` past its tokens, or
    // 0 where the tokens have no reading
    int lng_expression_read(LngReader *reader, unsigned int *node);
    // An operand with nothing after it: a name, a number, a call, a value under a mark, or an expression in
    // parentheses. 1 with its last record into `node`, or 0 where the tokens have no reading
    int lng_single_read(LngReader *reader, unsigned int *node);
    // 1 where the name of a type stands at the next token, with the type into `type` and the reader past it
    int lng_type_read(LngReader *reader, unsigned int *type);
    // the name of the form that the rule `rule` reads
    const char *lng_rule_name(unsigned int rule);
    // the end of the name of each part that the type `type` has
    const char *lng_type_name(unsigned int type);
#ifdef __cplusplus
}
#endif

#endif
