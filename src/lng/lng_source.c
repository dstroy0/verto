// verto - Copyright (C) 2026 Douglas Quigg (dstroy0) <dquigg123@gmail.com>
// SPDX-License-Identifier: AGPL-3.0-or-later OR LicenseRef-Commercial OR LicenseRef-Educational
// lng_source.c: the code, the tokens and the comments of a source (lng_source.h)
#include "lng_source.h"
#include "file_defs/kfile_lines/kfile_lines.h"
#include "lng_internal.h"

// the characters of a name and of a number
static const char s_name[] = "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789_";
static const char s_digits[] = "0123456789";
// the characters that stand for themselves between two quotes: those from the space to `~`, but `"` and the backslash
static const char s_plain[] =
    " !#$%&'()*+,-./0123456789:;<=>?@ABCDEFGHIJKLMNOPQRSTUVWXYZ[]^_`abcdefghijklmnopqrstuvwxyz{|}~";

// ---- the tables ----

void lng_source_table(const char *path, LngTable *table)
{
    static KfileLines s_file;
    KfileLineTable lines = {0};
    if (!kfile_lines_read(&s_file, path) || (s_file.lines == 0u) || !kfile_lines_table(&s_file, &lines))
    {
        lng_refused("a table does not read");
    }
    LngNotes defects = {0};
    lng_table_read(lines.line, lines.lines, table, &defects);
    kfile_line_table_free(&lines);
    kfile_lines_free(&s_file);
    if (defects.count != 0ULL)
    {
        lng_refused("a row of a table has another count of cells than its head");
    }
}

// the path of the table `<language><name>` in `folder` read into `table`
void lng_source_table_named(const char *folder, const char *language, const char *name, LngTable *table)
{
    LngPath path;
    VerbaLinea line = mmgr_line_over(path.text, EMBED_SIZEOF(path.text));
    mmgr_line_put(&line, folder);
    mmgr_line_put(&line, "/");
    mmgr_line_put(&line, language);
    mmgr_line_put(&line, name);
    lng_word_kept(&line);
    lng_source_table(path.text, table);
}

const char *lng_source_cell_or_none(const LngTable *table, const char *key, const char *value, const char *column)
{
    unsigned int count = 0u;
    const unsigned int *const rows = lng_rows_of(table, key, value, &count);
    return (count != 0u) ? lng_cell_or_none(table, rows[0], column) : "";
}

const char *lng_source_cell(const LngTable *table, const char *key, const char *value, const char *column)
{
    const char *const cell = lng_source_cell_or_none(table, key, value, column);
    if (cell[0] == '\0')
    {
        lng_refused("a table lacks a cell that the transpiler reads");
    }
    return cell;
}

// `length` bytes at `from` as the sign `to`, terminated
static void sign_set(char *to, const char *from, embed_word length)
{
    if ((length == 0u) || (length >= LNG_SIGN_BYTES))
    {
        lng_refused("a sign of a table is empty or passes LNG_SIGN_BYTES");
    }
    EMBED_CALL(memor.cpy, MemoriaCfg, .dst = to, .src = from, .bytes = length);
    to[length] = '\0';
}

void lng_signs_read(const char *folder, const char *language, LngSigns *signs)
{
    *signs = (LngSigns){0};
    LngTable table = {0};
    lng_source_table_named(folder, language, "_text.tsv", &table);
    signs->block = lng_same(lng_source_cell(&table, "part", "block", "text"), "1");
    lng_table_free(&table);

    lng_source_table_named(folder, language, "_lng.tsv", &table);
    const char *const line = lng_source_cell(&table, "transpiler", "step_note", "word");
    sign_set(signs->line, line, lng_length(line));
    // the two signs of the other comment stand in one cell with a space between them
    const char *const both = lng_source_cell(&table, "transpiler", "program_note", "word");
    const embed_word first =
        EMBED_CALL(cellul.span_not, CatenaFinitaCfg, .src = both, .cap = PLATFORM_TEXT_TO_TERMINATOR, .other = " ");
    sign_set(signs->open, both, first);
    const char *const last = (both[first] == '\0') ? &both[first] : &both[first + 1u];
    sign_set(signs->close, last, lng_length(last));
    lng_table_free(&table);

    lng_source_table_named(folder, "", "mark.tsv", &table);
    for (unsigned int row = 0u; row < table.rows; row += 1u)
    {
        const char *const mark = lng_cell_or_none(&table, row, "mark");
        const embed_word length = lng_length(mark);
        // a mark that a language writes as a name is a name for the reader of tokens
        const int named = EMBED_CALL(cellul.span, CatenaFinitaCfg, .src = mark, .cap = PLATFORM_TEXT_TO_TERMINATOR,
                                     .other = s_name) != 0u;
        if ((length < 2u) || named)
        {
            continue;
        }
        if (signs->marks >= LNG_MARKS_MAX)
        {
            lng_refused("mark.tsv has more than LNG_MARKS_MAX marks");
        }
        sign_set(signs->mark[signs->marks], mark, length);
        signs->marks += 1u;
    }
    lng_table_free(&table);

    // the walk of the comments stops at the first character of each sign, at a quote, a space, a brace and a line end
    const char stops[8] = {'\n', ' ', '\t', '"', '}', signs->open[0], signs->line[0], '\0'};
    sign_set(signs->stops, stops, lng_length(stops));
}

// ---- the walks ----

// 1 where the text at `at` starts with the sign `sign`
static int source_starts(const char *at, const char *sign)
{
    return EMBED_CALL(cellul.starts, CatenaFinitaCfg, .src = at, .cap = PLATFORM_TEXT_TO_TERMINATOR, .other = sign,
                      .ci = EMBED_FALSE);
}

// the bytes at `at` before the next line feed, or before the end
static embed_word source_line_length(const char *at)
{
    return EMBED_CALL(cellul.span_not, CatenaFinitaCfg, .src = at, .cap = PLATFORM_TEXT_TO_TERMINATOR, .other = "\n");
}

// the bytes at `at` that are spaces and tabs
static embed_word source_spaces(const char *at)
{
    return EMBED_CALL(cellul.span, CatenaFinitaCfg, .src = at, .cap = PLATFORM_TEXT_TO_TERMINATOR, .other = " \t");
}

// the line feeds of the `length` bytes at `at`, counted by the jumps between them
static unsigned int source_feeds(const char *at, embed_word length)
{
    unsigned int feeds = 0u;
    embed_word passed = 0u;
    while (passed < length)
    {
        const char *const feed =
            (const char *)EMBED_CALL(memor.chr, MemoriaCfg, .src = &at[passed], .bytes = length - passed, .val = '\n');
        if (feed == EMBED_NULL)
        {
            return feeds;
        }
        feeds += 1u;
        // the feed lies inside the bytes, at or above `passed`
        passed = (embed_word)(feed - at) + 1u;
    }
    return feeds;
}

// The bytes from `at`, which stands right past a quote, up to the quote that closes the text. 1 with their count into
// `length`, or 0 where a character has no reading in both languages. A text ends on its own line
static int source_quoted(const char *at, embed_word *length)
{
    embed_word passed = 0u;
    for (;;)
    {
        passed += EMBED_CALL(cellul.span, CatenaFinitaCfg, .src = &at[passed], .cap = PLATFORM_TEXT_TO_TERMINATOR,
                             .other = s_plain);
        if (at[passed] == '"')
        {
            *length = passed;
            return 1;
        }
        // a backslash takes one of the four characters that both languages write in the same way
        if ((at[passed] != '\\') || (at[passed + 1u] == '\0') ||
            (EMBED_CALL(cellul.chr, CatenaFinitaCfg, .src = "nt\"\\", .cap = PLATFORM_TEXT_TO_TERMINATOR,
                        .byte = (embed_u8)at[passed + 1u]) == EMBED_NULL))
        {
            return 0;
        }
        passed += 2u;
    }
}

// The bytes from `at`, which stands past the first sign of a comment, up to its last sign. 1 with their count into
// `length`, or 0 where the last sign does not come. With `escapes`, a backslash takes the character after it with it
static int source_closed(const char *at, const char *close, int escapes, embed_word *length)
{
    const char *from = at;
    for (;;)
    {
        const char *const found =
            EMBED_CALL(cellul.find, CatenaFinitaCfg, .src = from, .cap = PLATFORM_TEXT_TO_TERMINATOR, .other = close,
                       .other_cap = PLATFORM_TEXT_TO_TERMINATOR, .ci = EMBED_FALSE);
        const char *const escape = escapes ? EMBED_CALL(cellul.chr, CatenaFinitaCfg, .src = from,
                                                        .cap = PLATFORM_TEXT_TO_TERMINATOR, .byte = '\\')
                                           : EMBED_NULL;
        if ((escape != EMBED_NULL) && ((found == EMBED_NULL) || (escape < found)))
        {
            if (escape[1] == '\0')
            {
                return 0;
            }
            from = escape + 2;
            continue;
        }
        // the sign lies inside the text, at or above `at`
        *length = (found != EMBED_NULL) ? (embed_word)(found - at) : 0u;
        return found != EMBED_NULL;
    }
}

// what the walk of the comments knows at a place: its line, its margin, and what stands before it on the line
typedef struct
{
    unsigned int line;
    unsigned int margin;
    int own;
    int closing;
} SourceState;

// `length` bytes at `from` put after the `written` bytes of `code`, where `code` is not EMBED_NULL. The new count
static embed_word source_put(char *code, embed_word written, const char *from, embed_word length)
{
    if (code != EMBED_NULL)
    {
        EMBED_CALL(memor.cpy, MemoriaCfg, .dst = &code[written], .src = from, .bytes = length);
    }
    return written + length;
}

// The comment at `at` of `source`, where one starts there, into `comment`. The answer is the bytes that it takes with
// its signs, or 0 where none starts
static embed_word source_comment(const LngSource *source, embed_word at, const LngSigns *signs,
                                 const SourceState *state, LngComment *comment)
{
    const char *const here = &source->text[at];
    *comment = (LngComment){.line = state->line,
                            .last = state->line,
                            .margin = state->margin,
                            .own = state->own,
                            .closing = state->closing};
    const embed_word open = lng_length(signs->open);
    const embed_word close = lng_length(signs->close);
    embed_word length = 0u;
    // where the margin makes the blocks, the comment is a statement: it starts its line, and nothing but another
    // comment follows it there
    if ((!signs->block || state->own) && source_starts(here, signs->open) &&
        source_closed(&here[open], signs->close, signs->block, &length))
    {
        const char *const after = &here[open + length + close];
        const char *const next = &after[source_spaces(after)];
        if (!signs->block || (next[0] == '\0') || (next[0] == '\n') || source_starts(next, signs->line))
        {
            comment->block = 1;
            comment->start = at + open;
            comment->length = length;
            comment->last = state->line + source_feeds(&here[open], length);
            return open + length + close;
        }
    }
    if (source_starts(here, signs->line))
    {
        const embed_word sign = lng_length(signs->line);
        comment->start = at + sign;
        comment->length = source_line_length(&here[sign]);
        return sign + comment->length;
    }
    return 0u;
}

// The code of `source` into `code`, and each comment into `comment`, each where it is not EMBED_NULL. The answer is the
// bytes of the code, with the count of the comments into `comments`. `room` is the comments that `comment` holds
static embed_word source_parted(const LngSource *source, const LngSigns *signs, char *code, LngComment *comment,
                                unsigned int room, unsigned int *comments)
{
    static const char s_space[] = " ";
    static const char s_feed[] = "\n";
    SourceState state = {.line = 1u, .own = 1};
    embed_word written = 0u;
    *comments = 0u;
    for (embed_word at = 0u; at < source->text_bytes;)
    {
        const char *const here = &source->text[at];
        const embed_word run = EMBED_CALL(cellul.span_not, CatenaFinitaCfg, .src = here,
                                          .cap = PLATFORM_TEXT_TO_TERMINATOR, .other = signs->stops);
        if (run != 0u)
        {
            written = source_put(code, written, here, run);
            state.own = 0;
            state.closing = 0;
            at += run;
            continue;
        }
        if (here[0] == '\n')
        {
            written = source_put(code, written, here, 1u);
            state = (SourceState){.line = state.line + 1u, .own = 1};
            at += 1u;
            continue;
        }
        LngComment found;
        const embed_word taken = source_comment(source, at, signs, &state, &found);
        if (taken != 0u)
        {
            if (comment != EMBED_NULL)
            {
                if (*comments >= room)
                {
                    lng_refused("the second walk of a source finds more comments than the first");
                }
                comment[*comments] = found;
            }
            *comments += 1u;
            // a comment with a sign at each end leaves one space, and each of its line feeds
            if (found.block)
            {
                written = source_put(code, written, s_space, 1u);
                for (unsigned int feed = found.line; feed < found.last; feed += 1u)
                {
                    written = source_put(code, written, s_feed, 1u);
                }
            }
            state.line = found.last;
            state.own = found.block && state.own && !signs->block;
            state.closing = found.block && state.closing;
            at += taken;
            continue;
        }
        embed_word length = 1u;
        if (here[0] == '"')
        {
            embed_word quoted = 0u;
            length = source_quoted(&here[1], &quoted) ? (quoted + 2u) : 1u;
        }
        const embed_word spaces = source_spaces(here);
        length = (spaces != 0u) ? spaces : length;
        written = source_put(code, written, here, length);
        // the margin counts each space before the comment, those past the code of the line too
        state.margin += (unsigned int)spaces;
        state.own = state.own && (spaces != 0u);
        state.closing = (spaces != 0u) ? state.closing : (here[0] == '}');
        at += length;
    }
    return written;
}

// The tokens of the code of `source` into `token` where it is not EMBED_NULL, `room` of them at max. Their count
static unsigned int source_tokens(const LngSource *source, const LngSigns *signs, LngToken *token, unsigned int room)
{
    unsigned int count = 0u;
    unsigned int line = 1u;
    for (embed_word at = 0u; at < source->code_bytes;)
    {
        const char *const here = &source->code[at];
        if (here[0] == '\n')
        {
            line += 1u;
            at += 1u;
            continue;
        }
        const embed_word spaces = source_spaces(here);
        if (spaces != 0u)
        {
            at += spaces;
            continue;
        }
        LngToken found = {.kind = LNG_TOKEN_MARK, .line = line, .text = &source->code[at], .length = 1u};
        embed_word taken = 1u;
        embed_word quoted = 0u;
        const embed_word named =
            EMBED_CALL(cellul.span, CatenaFinitaCfg, .src = here, .cap = PLATFORM_TEXT_TO_TERMINATOR, .other = s_name);
        if (here[0] == '#')
        {
            found.kind = LNG_TOKEN_LINE;
            found.length = source_line_length(here);
            taken = found.length;
        }
        else if ((here[0] == '"') && source_quoted(&here[1], &quoted))
        {
            found = (LngToken){.kind = LNG_TOKEN_TEXT, .line = line, .text = &source->code[at + 1u], .length = quoted};
            taken = quoted + 2u;
        }
        else if (named != 0u)
        {
            const embed_word digits =
                EMBED_CALL(cellul.span, CatenaFinitaCfg, .src = here, .cap = 1u, .other = s_digits);
            found.kind = (digits != 0u) ? LNG_TOKEN_NUMBER : LNG_TOKEN_NAME;
            found.length = named;
            taken = named;
        }
        else
        {
            for (unsigned int mark = 0u; (mark < signs->marks) && (found.length == 1u); mark += 1u)
            {
                found.length = source_starts(here, signs->mark[mark]) ? lng_length(signs->mark[mark]) : 1u;
            }
            // a character past the 128 of ASCII is more bytes, each after the first one with the high bits 10
            while ((found.length == 1u || (((unsigned char)here[0] & 0x80u) != 0u)) &&
                   (((unsigned char)here[found.length] & 0xc0u) == 0x80u))
            {
                found.length += 1u;
            }
            taken = found.length;
        }
        if (token != EMBED_NULL)
        {
            if (count >= room)
            {
                lng_refused("the second walk of a source finds more tokens than the first");
            }
            token[count] = found;
        }
        count += 1u;
        at += taken;
    }
    return count;
}

// ---- the read ----

// The `bytes` bytes of `raw` into `text` as the reader takes them, with no carriage return. A source of C has each
// line that ends in a backslash joined to the next one (C11 5.1.1.2). The next line that
// ends takes the line feeds that go. The answer is the bytes of the text, which are those of `raw` at max
static embed_word source_joined(const char *raw, embed_word bytes, int joins, char *text)
{
    embed_word written = 0u;
    unsigned int owed = 0u;
    for (embed_word at = 0u; at < bytes;)
    {
        const embed_word run = EMBED_CALL(cellul.span_not, CatenaFinitaCfg, .src = &raw[at],
                                          .cap = PLATFORM_TEXT_TO_TERMINATOR, .other = joins ? "\r\\\n" : "\r");
        written = source_put(text, written, &raw[at], run);
        at += run;
        if (raw[at] == '\0')
        {
            return written;
        }
        if (raw[at] == '\r')
        {
            at += 1u;
            continue;
        }
        // the carriage returns between a backslash and a line feed are no part of the text
        embed_word past = at + 1u;
        past += EMBED_CALL(cellul.span, CatenaFinitaCfg, .src = &raw[past], .cap = PLATFORM_TEXT_TO_TERMINATOR,
                           .other = "\r");
        if ((raw[at] == '\\') && (raw[past] == '\n'))
        {
            owed += 1u;
            at = past + 1u;
            continue;
        }
        written = source_put(text, written, &raw[at], 1u);
        for (; (raw[at] == '\n') && (owed != 0u); owed -= 1u)
        {
            written = source_put(text, written, "\n", 1u);
        }
        at += 1u;
    }
    return written;
}

// `bytes` bytes of the persistent tier. The process reads a source once and keeps it past every call but its caller's
static void *source_kept(unsigned long long bytes)
{
    return lng_taken(platform_cell_taken(bytes, platform_place_g_program_owner, PLATFORM_TIER_PERSISTENT));
}

// the tokens of the code of `source`, counted, then in one cell at that count
static void source_tokens_kept(LngSource *source, const LngSigns *signs)
{
    source->tokens = source_tokens(source, signs, EMBED_NULL, 0u);
    source->token = (LngToken *)source_kept(((unsigned long long)source->tokens + 1ULL) * EMBED_SIZEOF(LngToken));
    (void)source_tokens(source, signs, source->token, source->tokens);
}

void lng_source_read(const char *path, const LngSigns *signs, LngSource *source)
{
    *source = (LngSource){0};
    unsigned long long size = 0ULL;
    if (!platform_file_size(path, &size))
    {
        lng_refused("the source does not open");
    }
    char *const raw =
        (char *)lng_taken(platform_cell_taken(size + 1ULL, platform_place_g_program_owner, PLATFORM_TIER_TEMPORARY));
    unsigned long long read = 0ULL;
    if (!platform_file_read(path, raw, size, &read))
    {
        lng_refused("the source does not read");
    }
    raw[read] = '\0';
    // the pool counts its bytes in an embed_word, and so the bytes of a cell fit one
    if (lng_length(raw) != (embed_word)read)
    {
        lng_refused("the source holds a byte of 0");
    }
    source->text = (char *)source_kept(read + 1ULL);
    source->text_bytes = source_joined(raw, (embed_word)read, !signs->block, source->text);
    source->text[source->text_bytes] = '\0';
    platform_cell_released(raw, platform_place_g_program_owner);

    source->code_bytes = source_parted(source, signs, EMBED_NULL, EMBED_NULL, 0u, &source->comments);
    source->code = (char *)source_kept((unsigned long long)source->code_bytes + 1ULL);
    source->comment =
        (LngComment *)source_kept(((unsigned long long)source->comments + 1ULL) * EMBED_SIZEOF(LngComment));
    const unsigned int comments = source->comments;
    (void)source_parted(source, signs, source->code, source->comment, comments, &source->comments);
    source->code[source->code_bytes] = '\0';
    source_tokens_kept(source, signs);
}

void lng_text_read(const char *text, const LngSigns *signs, LngSource *source)
{
    const embed_word bytes = lng_length(text);
    *source = (LngSource){.code_bytes = bytes};
    source->code = (char *)source_kept((unsigned long long)bytes + 1ULL);
    EMBED_CALL(memor.cpy, MemoriaCfg, .dst = source->code, .src = text, .bytes = bytes + 1u);
    source_tokens_kept(source, signs);
}

void lng_source_free(LngSource *source)
{
    platform_cell_released(source->text, platform_place_g_program_owner);
    platform_cell_released(source->code, platform_place_g_program_owner);
    platform_cell_released(source->comment, platform_place_g_program_owner);
    platform_cell_released(source->token, platform_place_g_program_owner);
    *source = (LngSource){0};
}

int lng_bytes_are(const char *bytes, embed_word length, const char *word)
{
    return (lng_length(word) == length) &&
           (EMBED_CALL(memor.cmp, MemoriaCfg, .src = bytes, .other = word, .bytes = length) == 0);
}

void lng_token_put(VerbaLinea *line, const LngToken *token)
{
    const char *const text = token->text;
    // each other token has neither character in it, and goes as it stands
    const char *const cuts = (token->kind == LNG_TOKEN_TEXT) ? "\\" : ((token->kind == LNG_TOKEN_LINE) ? " \t" : "\n");
    for (embed_word at = 0u; at < token->length;)
    {
        const embed_word run =
            EMBED_CALL(cellul.span_not, CatenaFinitaCfg, .src = &text[at], .cap = token->length - at, .other = cuts);
        mmgr_line_put_n(line, &text[at], run);
        at += run;
        if (at >= token->length)
        {
            return;
        }
        if (token->kind == LNG_TOKEN_TEXT)
        {
            const char escaped = text[at + 1u];
            mmgr_line_ch(line, (escaped == 'n') ? '\n' : ((escaped == 't') ? '\t' : escaped));
            at += 1u;
        }
        at += 1u;
    }
}
