// verto - Copyright (C) 2026 Douglas Quigg (dstroy0) <dquigg123@gmail.com>
// SPDX-License-Identifier: AGPL-3.0-or-later OR LicenseRef-Commercial OR LicenseRef-Educational
// lng_move.c: the transpiler, a program that reads the tables. lng_move.sh builds it.
//
//     lng_move tokens <folder of the tables> <language> <source>...
//     lng_move expressions <folder of the tables> <language> <source>...
//
// With `tokens` it prints each comment and each token of a source, one to a line, with its line and what it says. With
// `expressions` it prints the expression that starts at each token, with the token after it and its records. The oracle
// (theory/lng/LngOracleMain.lean) prints the same text for the same source. The exit is 0, or 2 where a table or a
// source does not read.
#include "lng_expression.h"
#include "lng_internal.h"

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
        lng_token_put(&said.line, source, token);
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
    mmgr_line_put_n(line, &source->code[source->token[token].start], source->token[token].length);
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

// the expression that starts at each token of `source` printed, where the tokens have a reading there
static void move_expressions_said(const LngGrammar *grammar, const LngSource *source)
{
    LngNode *const node =
        (LngNode *)lng_taken(platform_cell_taken(((unsigned long long)source->tokens + 1ULL) * EMBED_SIZEOF(LngNode),
                                                 platform_place_g_program_owner, PLATFORM_TIER_TEMPORARY));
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

int program_main(int argc, char **argv)
{
    const int expressions = (argc > 1) && lng_same(argv[1], "expressions");
    if ((argc < 5) || (!expressions && !lng_same(argv[1], "tokens")))
    {
        lng_refused("the words are: tokens or expressions <folder of the tables> <language> <source>...");
    }
    static LngGrammar s_grammar;
    if (expressions)
    {
        lng_grammar_read(argv[2], argv[3], &s_grammar);
    }
    else
    {
        lng_signs_read(argv[2], argv[3], &s_grammar.signs);
    }
    for (int word = 4; word < argc; word += 1)
    {
        LngSource source;
        lng_source_read(argv[word], &s_grammar.signs, &source);
        if (expressions)
        {
            move_expressions_said(&s_grammar, &source);
        }
        else
        {
            move_tokens_said(&source);
        }
        lng_source_free(&source);
        VerbaLinea *const line = platform_line_out();
        mmgr_line_put(line, "end\n");
        platform_line_out_ended();
    }
    return 0;
}
