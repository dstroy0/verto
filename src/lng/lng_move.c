// verto - Copyright (C) 2026 Douglas Quigg (dstroy0) <dquigg123@gmail.com>
// SPDX-License-Identifier: AGPL-3.0-or-later OR LicenseRef-Commercial OR LicenseRef-Educational
// lng_move.c: the transpiler, a program that reads the tables. lng_move.sh builds it.
//
//     lng_move tokens <tables> <language> <source>...
//     lng_move expressions <tables> <language> <source>...
//     lng_move values <tables> <language> <names> <source>...
//     lng_move programs <tables> <language> <source>...
//
// <tables> is the folder of the tables.
//
// With `tokens` it prints each comment and each token of a source, one to a line, with its line and what it says. With
// `expressions` it prints the expression that starts at each token, with the token after it and its records.
//
// With `values` it prints the value of each such expression with its types, or its question. <names> is a table that a
// test writes. It has the variables, the arrays and the functions that an expression can use.
//
// With `programs` it prints the program of a source, one statement to a line, or each question that the source has.
//
// The oracle (theory/lng/LngOracleMain.lean) prints the same text for the same source. The exit is 0, or 2 where a
// table or a source does not read.
#include "lng_expression.h"
#include "lng_internal.h"
#include "lng_statement.h"

// the name of each kind of token, in the order of LngTokenKind
static const char *const s_kinds[5] = {"name", "number", "text", "mark", "line"};

// The `length` bytes at `text` put on `line` with a backslash before each backslash, and with \n and \t for a line feed
// and a tab. What it says thus stays on one line
static void move_shown(VerbaLinea *line, const char *text, embed_word length)
{
    for (embed_word at = 0u; at < length;)
    {
        const embed_word run =
            EMBED_CALL(cellul.span_not, CatenaFinitaCfg, .src = &text[at], .cap = length - at, .other = "\\\n\t");
        mmgr_line_put_n(line, &text[at], run);
        at += run;
        if (at < length)
        {
            mmgr_line_ch(line, '\\');
            mmgr_line_ch(line, (text[at] == '\n') ? 'n' : ((text[at] == '\t') ? 't' : '\\'));
            at += 1u;
        }
    }
}

// a tab and `number` put on `line`
static void move_number(VerbaLinea *line, unsigned int number)
{
    mmgr_line_ch(line, '\t');
    mmgr_line_decimal(line, number, 1u);
}

// each comment and each token of `source` printed
static void move_tokens_said(const LngSource *source)
{
    for (unsigned int at = 0u; at < source->comments; at += 1u)
    {
        const LngComment *const comment = &source->comment[at];
        VerbaLinea *const line = platform_line_out();
        mmgr_line_put(line, "comment");
        move_number(line, comment->line);
        move_number(line, comment->last);
        move_number(line, comment->margin);
        // each of the three is 0 or 1
        move_number(line, (unsigned int)comment->own);
        move_number(line, (unsigned int)comment->block);
        move_number(line, (unsigned int)comment->closing);
        mmgr_line_ch(line, '\t');
        move_shown(line, &source->text[comment->start], comment->length);
        mmgr_line_ch(line, '\n');
        platform_line_out_ended();
    }
    // the value of a token goes through a text of the temporary tier, which the call gives back
    PlatformText said;
    platform_text_begun(&said, (unsigned long long)source->code_bytes + 1ULL, platform_place_g_program_owner,
                        PLATFORM_TIER_TEMPORARY);
    for (unsigned int at = 0u; at < source->tokens; at += 1u)
    {
        const LngToken *const token = &source->token[at];
        platform_text_reset(&said);
        lng_token_put(&said.line, token);
        const char *const bytes = platform_text_bytes(&said);
        VerbaLinea *const line = platform_line_out();
        mmgr_line_put(line, s_kinds[token->kind]);
        move_number(line, token->line);
        mmgr_line_ch(line, '\t');
        // the text holds the bytes of one token, which an embed_word counts
        move_shown(line, bytes, (embed_word)platform_text_size(&said));
        mmgr_line_ch(line, '\n');
        platform_line_out_ended();
    }
    platform_text_ended(&said);
}

// the letter of each kind of record, in the order of LngNodeKind
static const char s_nodes[] = "ndbu=spciltkzaf";

// a colon and the text of the token `token` put on `line`
static void move_node_word(VerbaLinea *line, const LngSource *source, unsigned int token)
{
    mmgr_line_ch(line, ':');
    mmgr_line_put_n(line, source->token[token].text, source->token[token].length);
}

// a colon and `number` put on `line`
static void move_node_number(VerbaLinea *line, unsigned long long number)
{
    mmgr_line_ch(line, ':');
    mmgr_line_decimal(line, number, 1u);
}

// a space and the record `node` put on `line`: the letter of its kind, and what that kind has
static void move_node_said(VerbaLinea *line, const LngSource *source, const LngNode *node)
{
    mmgr_line_ch(line, ' ');
    mmgr_line_ch(line, s_nodes[node->kind]);
    switch (node->kind)
    {
    case LNG_NODE_NUMBER:
        move_node_number(line, node->value);
        // the mark is 0 or 1
        move_node_number(line, (unsigned long long)node->no_sign);
        move_node_word(line, source, node->token);
        break;
    case LNG_NODE_NAME:
    case LNG_NODE_BINARY:
    case LNG_NODE_UNARY:
    case LNG_NODE_ASSIGN:
        move_node_word(line, source, node->token);
        break;
    case LNG_NODE_STEP:
        move_node_number(line, node->type);
        break;
    case LNG_NODE_CALL:
    case LNG_NODE_ELEMENT:
    case LNG_NODE_LINK:
        move_node_word(line, source, node->token);
        move_node_number(line, node->parts);
        break;
    case LNG_NODE_CAST:
    case LNG_NODE_CLASS:
        mmgr_line_ch(line, ':');
        mmgr_line_put(line, lng_type_name(node->type));
        break;
    case LNG_NODE_FORM:
        mmgr_line_ch(line, ':');
        mmgr_line_put(line, lng_rule_name(node->rule));
        mmgr_line_ch(line, ':');
        mmgr_line_put(line, lng_type_name(node->type));
        move_node_number(line, node->parts);
        move_node_word(line, source, node->token);
        break;
    default:
        break;
    }
}

// a cell of the temporary tier with `size` bytes for each token of `source`, and for one more
static void *move_cell(const LngSource *source, embed_word size)
{
    return lng_taken(platform_cell_taken(((unsigned long long)source->tokens + 1ULL) * size,
                                         platform_place_g_program_owner, PLATFORM_TIER_TEMPORARY));
}

// the expression that starts at each token of `source` printed, where the tokens have a reading there
static void move_expressions_said(const LngGrammar *grammar, const LngSource *source)
{
    LngNode *const node = (LngNode *)move_cell(source, EMBED_SIZEOF(LngNode));
    for (unsigned int at = 0u; at < source->tokens; at += 1u)
    {
        LngReader reader = {.grammar = grammar, .source = source, .node = node, .room = source->tokens, .at = at};
        unsigned int last = 0u;
        if (!lng_expression_read(&reader, &last))
        {
            continue;
        }
        VerbaLinea *const line = platform_line_out();
        mmgr_line_put(line, "expression");
        move_number(line, at);
        move_number(line, reader.at);
        mmgr_line_ch(line, '\t');
        // each record stands after its parts, and so the cell holds the expression from its first value to its whole
        for (unsigned int made = 0u; made < reader.nodes; made += 1u)
        {
            move_node_said(line, source, &node[made]);
        }
        mmgr_line_ch(line, '\n');
        platform_line_out_ended();
    }
    platform_cell_released(node, platform_place_g_program_owner);
}

// ---- the names of a table ----

// the sizes of an array, from a cell with a number and then a space before each other one. The count of them
static unsigned int names_sizes_read(const char *text, unsigned long long *size)
{
    unsigned int sizes = 0u;
    const char *at = text;
    while (at[0] != '\0')
    {
        if (sizes >= LNG_SIZES_MAX)
        {
            lng_refused("an array has more than LNG_SIZES_MAX sizes");
        }
        size[sizes] = EMBED_CALL(cellul.to_ulong, TransfiguroCfg, .src = at);
        sizes += 1u;
        at = &at[EMBED_CALL(cellul.span_not, CatenaFinitaCfg, .src = at, .cap = PLATFORM_TEXT_TO_TERMINATOR,
                            .other = " ")];
        at = &at[EMBED_CALL(cellul.span, CatenaFinitaCfg, .src = at, .cap = PLATFORM_TEXT_TO_TERMINATOR, .other = " ")];
    }
    return sizes;
}

// the type whose bridge word is `word`, or LNG_TYPE_COUNT where it is empty
static unsigned int names_type(const char *word)
{
    unsigned int type = 0u;
    while ((type < LNG_TYPE_COUNT) && !lng_same(word, lng_type_name(type)))
    {
        type += 1u;
    }
    if ((type == LNG_TYPE_COUNT) && (word[0] != '\0'))
    {
        lng_refused("the table of names has a type that is none");
    }
    return type;
}

// the names of the test in their cells, each cell at the count of the rows
typedef struct
{
    LngTable table;
    LngNames names;
} MoveNames;

// a cell for `rows` records of `size` bytes, which lasts to the end of the run: the persistent tier
static void *names_cell(unsigned int rows, embed_word size)
{
    return lng_taken(platform_cell_taken(((unsigned long long)rows + 1ULL) * size, platform_place_g_program_owner,
                                         PLATFORM_TIER_PERSISTENT));
}

// The names of the table at `path` into `names`: a row for each variable, array, function and parameter. The rows of
// the parameters of a function stand right after its own. An array that is an argument has 0 as its first size
static void names_read(const char *path, MoveNames *names)
{
    *names = (MoveNames){0};
    lng_source_table(path, &names->table);
    const LngTable *const table = &names->table;
    LngNames *const held = &names->names;
    held->name = (LngName *)names_cell(table->rows, EMBED_SIZEOF(LngName));
    held->function = (LngFunction *)names_cell(table->rows, EMBED_SIZEOF(LngFunction));
    held->parameter = (LngParameter *)names_cell(table->rows, EMBED_SIZEOF(LngParameter));
    for (unsigned int row = 0u; row < table->rows; row += 1u)
    {
        const char *const text = lng_cell_or_none(table, row, "name");
        const char *const kind = lng_cell_or_none(table, row, "kind");
        const char *const rule = lng_cell_or_none(table, row, "rule");
        const char *const sizes = lng_cell_or_none(table, row, "sizes");
        const LngSpan name = {.text = text, .length = lng_length(text)};
        const unsigned int type = names_type(lng_cell_or_none(table, row, "type"));
        if (lng_same(kind, "function"))
        {
            held->function[held->functions] =
                (LngFunction){.name = name, .answers = type != LNG_TYPE_COUNT, .type = type, .first = held->parameters};
            held->name[held->names] = (LngName){.name = name, .function = held->functions};
            held->functions += 1u;
            held->names += 1u;
        }
        else if (lng_same(kind, "parameter") && (held->functions != 0u))
        {
            LngParameter *const made = &held->parameter[held->parameters];
            *made = (LngParameter){.type = type};
            made->sizes = names_sizes_read(sizes, made->size);
            held->parameters += 1u;
            held->function[held->functions - 1u].parameters += 1u;
        }
        else if (lng_same(kind, "name"))
        {
            LngName *const made = &held->name[held->names];
            *made = (LngName){.name = name,
                              .seen = 1,
                              .constant = lng_same(rule, "constant"),
                              .foreign = lng_same(rule, "foreign"),
                              .function = LNG_NO_NODE};
            made->sizes = names_sizes_read(sizes, made->size);
            if (made->sizes != 0u)
            {
                made->array = (made->size[0] == 0ULL) ? LNG_ARRAY_PARAMETER : LNG_ARRAY_OWN;
                made->array_type = type;
            }
            else
            {
                made->type = type;
                made->valued = type != LNG_TYPE_COUNT;
            }
            held->names += 1u;
        }
        else
        {
            lng_refused("the table of names has a row that is no name, no function and no parameter of one");
        }
    }
    lng_sorted(held->name, held->names, EMBED_SIZEOF(LngName), lng_span_order);
}

// ---- the values ----

// What a record of a value prints: the letter of its kind, and 1 for its type, its name and the count of its parts
typedef struct
{
    char letter;
    int typed;
    int named;
    int counted;
} MoveShape;
// in the order of LngValueKind
static const MoveShape s_shape[] = {
    {'v', 1, 1, 0}, {'d', 1, 0, 0}, {'b', 1, 0, 0}, {'u', 1, 0, 0}, {'t', 1, 0, 0}, {'c', 1, 0, 0},
    {'!', 0, 0, 0}, {'&', 0, 0, 0}, {'|', 0, 0, 0}, {'p', 1, 0, 0}, {'f', 1, 1, 1}, {'i', 1, 1, 1},
    {'r', 1, 1, 0}, {'l', 0, 1, 0}, {'=', 1, 1, 0}, {'s', 1, 1, 0}, {'d', 1, 0, 0},
};

// a space and the value `value` put on `line`
static void move_value_said(VerbaLinea *line, const LngValue *value)
{
    const MoveShape *const shape = &s_shape[value->kind];
    const char *const op = lng_value_op(value->kind, value->op);
    mmgr_line_ch(line, ' ');
    mmgr_line_ch(line, shape->letter);
    if (op[0] != '\0')
    {
        mmgr_line_ch(line, ':');
        mmgr_line_put(line, op);
    }
    if (shape->typed)
    {
        mmgr_line_ch(line, ':');
        mmgr_line_put(line, lng_type_name(value->type));
    }
    if (value->kind == LNG_VALUE_NUMBER)
    {
        // a number of a signed type has its sign in its upper place
        const int below = ((value->type == LNG_TYPE_SIGNED_WORD) || (value->type == LNG_TYPE_SIGNED_WIDE)) &&
                          ((value->number >> 63u) != 0ULL);
        mmgr_line_put(line, below ? ":-" : ":");
        mmgr_line_decimal(line, below ? (0ULL - value->number) : value->number, 1u);
    }
    if (shape->named)
    {
        mmgr_line_ch(line, ':');
        mmgr_line_put_n(line, value->name.text, value->name.length);
    }
    if (shape->counted)
    {
        move_node_number(line, value->parts);
    }
}

// the first value to print of those under `at`: the first part of the first part, down to one with none
static unsigned int move_value_first(const LngValue *value, unsigned int at)
{
    unsigned int first = at;
    while (value[first].first != LNG_NO_NODE)
    {
        first = value[first].first;
    }
    return first;
}

// the value `last` put on `line`, with each of its parts before it
static void move_values_said(VerbaLinea *line, const LngValue *value, unsigned int last)
{
    unsigned int at = move_value_first(value, last);
    while (at != last)
    {
        move_value_said(line, &value[at]);
        at = (value[at].next != LNG_NO_NODE) ? move_value_first(value, value[at].next) : value[at].up;
    }
    move_value_said(line, &value[last]);
}

// The value of the expression that starts at each token of `source`, where the tokens have a reading there. It has two
// lines. A signed sum has no value past its type in the first one, and it wraps in the second one
static void move_made_said(const LngGrammar *grammar, const LngMeanings *meanings, const LngNames *names,
                           const LngSource *source)
{
    LngNode *const node = (LngNode *)move_cell(source, EMBED_SIZEOF(LngNode));
    LngValue *const value = (LngValue *)move_cell(source, EMBED_SIZEOF(LngValue) * LNG_VALUES_PER_NODE);
    for (unsigned int at = 0u; at < source->tokens; at += 1u)
    {
        LngReader reader = {.grammar = grammar, .source = source, .node = node, .room = source->tokens, .at = at};
        unsigned int last = 0u;
        if (!lng_expression_read(&reader, &last))
        {
            continue;
        }
        for (int wraps = 0; wraps < 2; wraps += 1)
        {
            LngMaker maker = {.meanings = meanings,
                              .names = names,
                              .source = source,
                              .node = node,
                              .wraps = wraps,
                              .value = value,
                              .room = reader.nodes * LNG_VALUES_PER_NODE};
            unsigned int made = 0u;
            const int held = lng_value_made(&maker, last, &made);
            VerbaLinea *const line = platform_line_out();
            mmgr_line_put(line, held ? "value" : "question");
            move_number(line, at);
            // it is 0 or 1
            move_number(line, (unsigned int)wraps);
            mmgr_line_ch(line, '\t');
            if (held)
            {
                move_values_said(line, value, made);
            }
            else
            {
                lng_question_put(line, &maker.question);
            }
            mmgr_line_ch(line, '\n');
            platform_line_out_ended();
        }
    }
    platform_cell_released(value, platform_place_g_program_owner);
    platform_cell_released(node, platform_place_g_program_owner);
}

// ---- the programs ----

// What the line of a statement has: its name, and 1 for its operator, its type, its name, its value and the value after
// that
typedef struct
{
    const char *name;
    int operated;
    int typed;
    int named;
    int valued;
    int more;
} MoveLine;
// in the order of LngStatementKind
static const MoveLine s_line[] = {
    {"set", 0, 1, 1, 1, 0},     {"update", 1, 0, 1, 1, 0}, {"out", 0, 0, 0, 1, 0},   {"text", 0, 0, 0, 0, 0},
    {"act", 0, 0, 1, 1, 0},     {"branch", 0, 0, 0, 1, 0}, {"loop", 0, 0, 0, 1, 0},  {"for", 0, 0, 0, 1, 0},
    {"answer", 0, 0, 0, 1, 0},  {"leave", 0, 0, 0, 0, 0},  {"stop", 0, 0, 0, 0, 0},  {"next", 0, 0, 0, 0, 0},
    {"declare", 0, 1, 1, 0, 0}, {"bind", 0, 1, 1, 1, 0},   {"marks", 0, 0, 0, 0, 0}, {"note", 0, 0, 0, 0, 0},
    {"array", 0, 1, 1, 1, 1},   {"store", 0, 1, 1, 1, 1},  {"clear", 0, 1, 1, 0, 0}, {"quit", 0, 0, 0, 1, 0},
    {"abort", 0, 0, 0, 0, 0},
};

// a tab and the bytes of `name` put on `line`
static void move_span(VerbaLinea *line, LngSpan name)
{
    mmgr_line_ch(line, '\t');
    mmgr_line_put_n(line, name.text, name.length);
}

// a tab before each bridge word of `marks`, put on `line`
static void move_marks(VerbaLinea *line, const LngMarks *marks)
{
    for (unsigned int at = 0u; at < marks->count; at += 1u)
    {
        mmgr_line_ch(line, '\t');
        mmgr_line_put(line, lng_mark_name(marks->word[at]));
    }
}

// a tab, and the value `from` with each one after it, put on `line`
static void move_list(VerbaLinea *line, const LngValue *value, unsigned int from)
{
    mmgr_line_ch(line, '\t');
    for (unsigned int at = from; at != LNG_NO_NODE; at = value[at].next)
    {
        if (value[at].kind != LNG_VALUE_ZEROS)
        {
            move_values_said(line, value, at);
            continue;
        }
        // a run of zeros prints each of them
        for (unsigned long long one = 0ULL; one < value[at].number; one += 1ULL)
        {
            mmgr_line_put(line, " d:");
            mmgr_line_put(line, lng_type_name(value[at].type));
            mmgr_line_put(line, ":0");
        }
    }
}

// whether the comment `note` has a sign at each end, and its text, put on `line`
static void move_note(VerbaLinea *line, const LngSource *source, const LngComment *note)
{
    // it is 0 or 1
    move_number(line, (unsigned int)note->block);
    mmgr_line_ch(line, '\t');
    move_shown(line, &source->text[note->start], note->length);
}

// the text of an output put on `line`, as it reads
static void move_text(VerbaLinea *line, LngSpan text)
{
    const LngToken token = {.kind = LNG_TOKEN_TEXT, .text = text.text, .length = text.length};
    PlatformText said;
    platform_text_begun(&said, (unsigned long long)text.length + 1ULL, platform_place_g_program_owner,
                        PLATFORM_TIER_TEMPORARY);
    lng_token_put(&said.line, &token);
    const char *const bytes = platform_text_bytes(&said);
    mmgr_line_ch(line, '\t');
    // the text holds the bytes of one token, which an embed_word counts
    move_shown(line, bytes, (embed_word)platform_text_size(&said));
    platform_text_ended(&said);
}

// the statement `one` printed at the depth `depth`, with no part of it
static void move_statement_said(const LngProgram *program, const LngStatement *one, unsigned int depth)
{
    const MoveLine *const shape = &s_line[one->kind];
    VerbaLinea *const line = platform_line_out();
    mmgr_line_decimal(line, depth, 1u);
    mmgr_line_ch(line, '\t');
    mmgr_line_put(line, shape->name);
    if (shape->operated)
    {
        mmgr_line_ch(line, '\t');
        mmgr_line_put(line, lng_value_op(LNG_VALUE_BINARY, one->op));
    }
    if (shape->typed)
    {
        mmgr_line_ch(line, '\t');
        mmgr_line_put(line, lng_type_name(one->type));
    }
    if (shape->named)
    {
        move_span(line, one->name);
    }
    if (one->kind == LNG_STATEMENT_ACT)
    {
        // nothing reads the answer of the call, and its arguments are the values of the statement
        move_list(line, program->value, program->value[one->value].first);
    }
    else if (shape->valued)
    {
        move_list(line, program->value, one->value);
    }
    if (shape->more)
    {
        move_list(line, program->value, one->more);
    }
    if (one->kind == LNG_STATEMENT_TEXT)
    {
        move_text(line, one->name);
    }
    if (one->kind == LNG_STATEMENT_CLEAR)
    {
        move_number(line, one->byte);
    }
    if (one->kind == LNG_STATEMENT_NOTE)
    {
        // it is 0 or 1
        move_number(line, (unsigned int)one->beside);
        move_note(line, &program->source, one->note);
    }
    move_marks(line, &one->marks);
    mmgr_line_ch(line, '\n');
    platform_line_out_ended();
}

// the statements from `first` on printed at the depth `depth`, each with its parts one deeper
static void move_statements_said(const LngProgram *program, unsigned int first, unsigned int depth)
{
    static const char *const s_branch[LNG_PART_COUNT] = {"yes", "no", EMBED_NULL};
    static const char *const s_for[LNG_PART_COUNT] = {"first", "step", "body"};
    static const char *const s_loop[LNG_PART_COUNT] = {EMBED_NULL, EMBED_NULL, "body"};
    for (unsigned int at = first; at != LNG_NO_NODE; at = program->statement[at].next)
    {
        const LngStatement *const one = &program->statement[at];
        const int branch = one->kind == LNG_STATEMENT_BRANCH;
        const int loop = one->kind == LNG_STATEMENT_LOOP;
        const char *const *const part = branch ? s_branch : (loop ? s_loop : s_for);
        move_statement_said(program, one, depth);
        for (unsigned int side = 0u; (branch || loop || (one->kind == LNG_STATEMENT_FOR)) && (side < LNG_PART_COUNT);
             side += 1u)
        {
            if (part[side] == EMBED_NULL)
            {
                continue;
            }
            VerbaLinea *const line = platform_line_out();
            mmgr_line_decimal(line, depth, 1u);
            mmgr_line_ch(line, '\t');
            mmgr_line_put(line, part[side]);
            mmgr_line_ch(line, '\n');
            platform_line_out_ended();
            move_statements_said(program, one->part[side], depth + 1u);
        }
    }
}

// the comments from `first` on, `count` of them, each printed on a line
static void move_remarks_said(const LngProgram *program, unsigned int first, unsigned int count)
{
    for (unsigned int at = first; at < (first + count); at += 1u)
    {
        VerbaLinea *const line = platform_line_out();
        mmgr_line_put(line, "remark");
        move_note(line, &program->source, &program->source.comment[at]);
        mmgr_line_ch(line, '\n');
        platform_line_out_ended();
    }
}

// the parameter `one` printed: its type, its name, its shape, its sizes after the first one, and its words
static void move_parameter_said(const LngParameter *one)
{
    static const char *const s_shapes[3] = {"pointer", "bare", "sized "};
    VerbaLinea *const line = platform_line_out();
    mmgr_line_put(line, "parameter\t");
    mmgr_line_put(line, lng_type_name(one->type));
    move_span(line, one->name);
    mmgr_line_ch(line, '\t');
    mmgr_line_put(line, (one->sizes == 0u) ? "value" : s_shapes[one->shape]);
    if ((one->sizes != 0u) && (one->shape == LNG_SHAPE_SIZED))
    {
        mmgr_line_decimal(line, one->sized, 1u);
    }
    mmgr_line_ch(line, '\t');
    for (unsigned int at = 1u; at < one->sizes; at += 1u)
    {
        mmgr_line_put(line, (at == 1u) ? "" : " ");
        mmgr_line_decimal(line, one->size[at], 1u);
    }
    move_marks(line, &one->marks);
    mmgr_line_ch(line, '\n');
    platform_line_out_ended();
}

// the function `body` printed: its head, the comments before it, its parameters and its statements
static void move_function_said(const LngProgram *program, const LngBody *body)
{
    const LngFunction *const function = &program->names.function[body->function];
    VerbaLinea *const line = platform_line_out();
    mmgr_line_put(line, "function\t");
    mmgr_line_put(line, function->answers ? lng_type_name(function->type) : "none");
    move_span(line, function->name);
    move_marks(line, &function->marks);
    mmgr_line_ch(line, '\n');
    platform_line_out_ended();
    move_remarks_said(program, body->note, body->notes);
    for (unsigned int at = 0u; at < function->parameters; at += 1u)
    {
        move_parameter_said(&program->names.parameter[function->first + at]);
    }
    move_statements_said(program, body->body, 1u);
}

// a line of its own printed
static void move_word_said(const char *word)
{
    VerbaLinea *const line = platform_line_out();
    mmgr_line_put(line, word);
    mmgr_line_ch(line, '\n');
    platform_line_out_ended();
}

// each question of the program printed on a line
static void move_questions_said(LngProgram *program)
{
    const char *at = platform_text_bytes(&program->asked);
    for (unsigned int one = 0u; one < program->questions; one += 1u)
    {
        const embed_word length =
            EMBED_CALL(cellul.span_not, CatenaFinitaCfg, .src = at, .cap = PLATFORM_TEXT_TO_TERMINATOR, .other = "\n");
        VerbaLinea *const line = platform_line_out();
        mmgr_line_put(line, "question\t");
        move_shown(line, at, length);
        mmgr_line_ch(line, '\n');
        platform_line_out_ended();
        at = &at[length + 1u];
    }
}

// the program of the source at `path` printed, or its questions
static void move_program_said(const LngForms *forms, const char *path)
{
    static LngProgram s_program;
    lng_program_read(path, forms, &s_program);
    if (s_program.questions != 0u)
    {
        move_questions_said(&s_program);
    }
    else
    {
        move_remarks_said(&s_program, 0u, s_program.top);
        move_word_said("statics");
        move_statements_said(&s_program, s_program.statics, 1u);
        for (unsigned int at = 0u; at < s_program.bodies; at += 1u)
        {
            move_function_said(&s_program, &s_program.body[at]);
        }
        move_word_said("main");
        move_statements_said(&s_program, s_program.main, 1u);
    }
    lng_program_free(&s_program);
}

// the commands of the program
typedef enum
{
    MOVE_TOKENS = 0,
    MOVE_EXPRESSIONS,
    MOVE_VALUES,
    MOVE_PROGRAMS,
    MOVE_COMMANDS
} MoveCommand;
static const char *const s_commands[MOVE_COMMANDS] = {"tokens", "expressions", "values", "programs"};

int program_main(int argc, char **argv)
{
    unsigned int command = 0u;
    while ((command < MOVE_COMMANDS) && ((argc < 5) || !lng_same(argv[1], s_commands[command])))
    {
        command += 1u;
    }
    // the values take a table of names before the sources
    const int first = (command == MOVE_VALUES) ? 5 : 4;
    if ((command == MOVE_COMMANDS) || (argc <= first))
    {
        lng_refused("the words are: tokens, expressions or programs <folder of the tables> <language> <source>..., or "
                    "values <folder of the tables> <language> <names> <source>...");
    }
    static LngForms s_forms;
    static LngGrammar s_grammar;
    static LngMeanings s_meanings;
    static MoveNames s_names;
    if (command == MOVE_PROGRAMS)
    {
        lng_forms_read(argv[2], argv[3], &s_forms);
    }
    else if (command == MOVE_TOKENS)
    {
        lng_signs_read(argv[2], argv[3], &s_grammar.signs);
    }
    else
    {
        lng_grammar_read(argv[2], argv[3], &s_grammar);
    }
    if (command == MOVE_VALUES)
    {
        lng_meanings_read(argv[2], argv[3], &s_meanings);
        names_read(argv[4], &s_names);
    }
    for (int word = first; word < argc; word += 1)
    {
        LngSource source;
        if (command == MOVE_PROGRAMS)
        {
            move_program_said(&s_forms, argv[word]);
        }
        else
        {
            lng_source_read(argv[word], &s_grammar.signs, &source);
            if (command == MOVE_VALUES)
            {
                move_made_said(&s_grammar, &s_meanings, &s_names.names, &source);
            }
            else if (command == MOVE_EXPRESSIONS)
            {
                move_expressions_said(&s_grammar, &source);
            }
            else
            {
                move_tokens_said(&source);
            }
            lng_source_free(&source);
        }
        VerbaLinea *const line = platform_line_out();
        mmgr_line_put(line, "end\n");
        platform_line_out_ended();
    }
    return 0;
}
