// verto - Copyright (C) 2026 Douglas Quigg (dstroy0) <dquigg123@gmail.com>
// SPDX-License-Identifier: AGPL-3.0-or-later OR LicenseRef-Commercial OR LicenseRef-Educational
// lng_move.c: the transpiler, a program that reads the tables. lng_move.sh builds it.
//
//     lng_move tokens <folder of the tables> <language> <source>...
//
// It prints each comment and each token of a source, one to a line, with its line and what it says. The oracle
// (theory/lng/LngOracleMain.lean) prints the same text for the same source. The exit is 0, or 2 where a table or a
// source does not read.
#include "lng_internal.h"
#include "lng_source.h"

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

int program_main(int argc, char **argv)
{
    if ((argc < 5) || !lng_same(argv[1], "tokens"))
    {
        lng_refused("the words are: tokens <folder of the tables> <language> <source>...");
    }
    static LngSigns s_signs;
    lng_signs_read(argv[2], argv[3], &s_signs);
    for (int word = 4; word < argc; word += 1)
    {
        LngSource source;
        lng_source_read(argv[word], &s_signs, &source);
        move_tokens_said(&source);
        lng_source_free(&source);
        VerbaLinea *const line = platform_line_out();
        mmgr_line_put(line, "end\n");
        platform_line_out_ended();
    }
    return 0;
}
