// verto - Copyright (C) 2026 Douglas Quigg (dstroy0) <dquigg123@gmail.com>
// SPDX-License-Identifier: AGPL-3.0-or-later OR LicenseRef-Commercial OR LicenseRef-Educational
// lng_form.c: the forms of the statements (lng_form.h)
#include "lng_form.h"
#include "lng_internal.h"

// the part of the table of texts whose first token is each word, in the order of LngWordRole
static const char *const s_word_part[LNG_WORD_COUNT] = {"if",     "else", "while", "for",   "end_loop",     "next_turn",
                                                        "answer", "quit", "abort", "clear", "no_parameters"};
// the bridge word of each mark of a declaration, in the order of LngMark
static const char *const s_mark[LNG_MARK_COUNT] = {"declare_constant", "declare_temporary", "file_unit",
                                                   "global_unit",      "unit_copy",         "address_constant"};

const char *lng_mark_name(unsigned int mark)
{
    return s_mark[mark];
}

// ---- the read of the tables ----

// the tokens of the part `part` of a table of texts, with the end `type` of its name where it has one
static void form_part_read(const LngTable *texts, const LngSigns *signs, const char *part, const char *type,
                           LngSource *form)
{
    LngWord name;
    VerbaLinea line = mmgr_line_over(name.text, EMBED_SIZEOF(name.text));
    mmgr_line_put(&line, part);
    mmgr_line_put(&line, type);
    lng_word_kept(&line);
    lng_text_read(lng_source_cell(texts, "part", name.text, "text"), signs, form);
}

// The form of an assignment with an operator, from the probe of its row. The probe reads the answer after it, and the
// form ends before that
static void form_update_read(const LngTable *chart, const LngSigns *signs, unsigned int op, LngSource *form)
{
    LngWord bridge;
    VerbaLinea line = mmgr_line_over(bridge.text, EMBED_SIZEOF(bridge.text));
    mmgr_line_put(&line, lng_value_op(LNG_VALUE_BINARY, op));
    mmgr_line_put(&line, "_assign");
    lng_word_kept(&line);
    lng_text_read(lng_source_cell(chart, "transpiler", bridge.text, "probe"), signs, form);
    unsigned int at = 0u;
    while ((at < form->tokens) && !((form->token[at].kind == LNG_TOKEN_NAME) &&
                                    lng_bytes_are(form->token[at].text, form->token[at].length, "answer")))
    {
        at += 1u;
    }
    form->tokens = at;
}

// 1 where the symbol `symbol` of the dirty table is the word of a type
static int form_symbol_types(const LngTable *chart, const char *symbol)
{
    for (unsigned int type = 0u; type < LNG_TYPE_COUNT; type += 1u)
    {
        if (lng_same(lng_source_cell(chart, "transpiler", lng_type_name(type), "word"), symbol))
        {
            return 1;
        }
    }
    return 0;
}

// one more head of a main program, or one more line that a source can start with
static void form_head_add(LngForms *forms, const char *text)
{
    const int line = text[0] == '#';
    if ((line ? forms->lines : forms->heads) >= (line ? LNG_LINES_MAX : LNG_HEADS_MAX))
    {
        lng_refused("the tables pass LNG_HEADS_MAX or LNG_LINES_MAX");
    }
    lng_text_read(text, &forms->grammar.signs, line ? &forms->line[forms->lines] : &forms->head[forms->heads]);
    forms->lines += line ? 1u : 0u;
    forms->heads += line ? 0u : 1u;
}

// each row of the dirty table: a defect with a form, a head of a main program, a line, or an answer of the author
static void form_dirty_read(LngForms *forms, const LngTable *chart)
{
    const LngTable *const dirty = &forms->dirty;
    for (unsigned int row = 0u; row < dirty->rows; row += 1u)
    {
        const char *const defect = lng_cell_or_none(dirty, row, "defect");
        const char *const symbol = lng_cell_or_none(dirty, row, "symbol");
        const char *const form = lng_cell_or_none(dirty, row, "form");
        const char *const step = lng_cell_or_none(dirty, row, "step");
        const char *const answer = lng_cell_or_none(dirty, row, "answer");
        if ((defect[0] == '#') || lng_same(symbol, forms->main.text))
        {
            form_head_add(forms, defect);
        }
        if ((form[0] != '\0') && !form_symbol_types(chart, symbol))
        {
            if (forms->defects >= LNG_DEFECTS_MAX)
            {
                lng_refused("the dirty table has more than LNG_DEFECTS_MAX defects with a form");
            }
            LngDefect *const made = &forms->defect[forms->defects];
            made->refuses = lng_cell_or_none(dirty, row, "refuses");
            lng_text_read(defect, &forms->grammar.signs, &made->from);
            lng_text_read(form, &forms->grammar.signs, &made->to);
            forms->defects += 1u;
        }
        // the first row of a step holds its answer, and each row of one step has the same one
        forms->wraps = forms->wraps || (lng_same(step, "signed_past") && lng_same(answer, "wrap"));
        forms->alone = forms->alone || (lng_same(step, "inline_alone") && lng_same(answer, "extern"));
    }
}

void lng_forms_read(const char *folder, const char *language, LngForms *forms)
{
    *forms = (LngForms){.name = language};
    lng_grammar_read(folder, language, &forms->grammar);
    lng_meanings_read(folder, language, &forms->meanings);
    const LngSigns *const signs = &forms->grammar.signs;
    LngTable texts = {0};
    LngTable chart = {0};
    lng_source_table_named(folder, language, "_text.tsv", &texts);
    lng_source_table_named(folder, language, "_lng.tsv", &chart);
    lng_source_table_named(folder, language, "_dirty.tsv", &forms->dirty);
    lng_source_table_named(folder, "", "name.tsv", &forms->names);
    lng_text_read(lng_source_cell(&chart, "transpiler", "out", "probe"), signs, &forms->out);
    lng_text_read(lng_source_cell(&chart, "transpiler", s_mark[LNG_MARK_ADDRESS], "word"), signs, &forms->fixed);
    form_part_read(&texts, signs, "end_main", "", &forms->end);
    for (unsigned int type = 0u; type < LNG_TYPE_COUNT; type += 1u)
    {
        form_part_read(&texts, signs, "show_", lng_type_name(type), &forms->show[type]);
        form_part_read(&texts, signs, "to_", lng_type_name(type), &forms->cast[type]);
    }
    for (unsigned int op = 0u; op < LNG_BINARY_COUNT; op += 1u)
    {
        form_update_read(&chart, signs, op, &forms->update[op]);
    }
    for (unsigned int role = 0u; role < LNG_WORD_COUNT; role += 1u)
    {
        LngSource form;
        form_part_read(&texts, signs, s_word_part[role], "", &form);
        lng_word_set(&forms->word[role], form.token[0].text, form.token[0].length);
        lng_source_free(&form);
    }
    for (unsigned int mark = 0u; mark < LNG_MARK_COUNT; mark += 1u)
    {
        const char *const word = lng_source_cell(&chart, "transpiler", s_mark[mark], "word");
        lng_word_set(&forms->mark[mark], word, lng_length(word));
    }
    const char *const program = lng_source_cell(&chart, "transpiler", "program", "word");
    lng_word_set(&forms->main, program, lng_length(program));
    form_head_add(forms, lng_source_cell(&texts, "part", "head", "text"));
    form_head_add(forms, lng_source_cell(&texts, "part", "header_out", "text"));
    form_head_add(forms, lng_source_cell(&texts, "part", "header_types", "text"));
    form_dirty_read(forms, &chart);
    lng_table_free(&chart);
    lng_table_free(&texts);
}

int lng_name_listed(const LngForms *forms, LngSpan name, const char *kind)
{
    LngWord word;
    if (name.length >= EMBED_SIZEOF(word.text))
    {
        return 0;
    }
    lng_word_set(&word, name.text, name.length);
    unsigned int count = 0u;
    const unsigned int *const rows = lng_rows_of(&forms->names, "name", word.text, &count);
    for (unsigned int at = 0u; at < count; at += 1u)
    {
        if (lng_same(lng_cell_or_none(&forms->names, rows[at], "kind"), kind))
        {
            return 1;
        }
    }
    return 0;
}

// ---- a form against a source ----

// 1 where the token `token` is the name `word`
static int form_names(const LngToken *token, const char *word)
{
    return (token->kind == LNG_TOKEN_NAME) && lng_bytes_are(token->text, token->length, word);
}

// 1 where two tokens are the same
static int form_tokens_same(const LngToken *left, const LngToken *right)
{
    return (left->kind == right->kind) && (left->length == right->length) &&
           (EMBED_CALL(memor.cmp, MemoriaCfg, .src = left->text, .other = right->text, .bytes = left->length) == 0);
}

int lng_form_starts(LngReader *reader, const LngSource *form, LngHeld *held)
{
    *held = (LngHeld){0};
    for (unsigned int at = 0u; at < form->tokens; at += 1u)
    {
        const LngToken *const wanted = &form->token[at];
        if (form_names(wanted, "right"))
        {
            if (!lng_expression_read(reader, &held->right))
            {
                return 0;
            }
            held->valued = 1;
            continue;
        }
        if (reader->at >= reader->source->tokens)
        {
            return 0;
        }
        const LngToken *const own = &reader->source->token[reader->at];
        const LngSpan span = {.text = own->text, .length = own->length};
        reader->at += 1u;
        if (form_names(wanted, "left") && (own->kind == LNG_TOKEN_NAME))
        {
            if (held->named && (lng_span_order(&held->left, &span) != 0))
            {
                return 0;
            }
            held->left = span;
            held->named = 1;
        }
        else if ((wanted->kind == LNG_TOKEN_TEXT) && lng_bytes_are(wanted->text, wanted->length, "text") &&
                 (own->kind == LNG_TOKEN_TEXT))
        {
            held->text = span;
        }
        else if (!form_tokens_same(wanted, own))
        {
            return 0;
        }
    }
    return 1;
}

// ---- the tokens of an expression, as a person writes it ----

// where the tokens of a form go. A pass with no cell counts them alone
typedef struct
{
    LngToken *token;
    unsigned int tokens;
    unsigned int line;
} LngShown;

// one more token
static void shown_put(LngShown *shown, LngTokenKind kind, const char *text, embed_word length)
{
    if (shown->token != EMBED_NULL)
    {
        shown->token[shown->tokens] = (LngToken){.kind = kind, .line = shown->line, .text = text, .length = length};
    }
    shown->tokens += 1u;
}

// one more mark of one character
static void shown_mark(LngShown *shown, const char *mark)
{
    shown_put(shown, LNG_TOKEN_MARK, mark, 1u);
}

// the token `token` again
static void shown_token(LngShown *shown, const LngToken *token)
{
    shown_put(shown, token->kind, token->text, token->length);
}

// what stands before the parts of the record `node`
static void shown_before(LngShown *shown, const LngForms *forms, const LngReader *reader, const LngNode *node)
{
    const LngSource *const cast = &forms->cast[node->type];
    switch (node->kind)
    {
    case LNG_NODE_CAST:
        // the form of a cast is the name of its type in parentheses, and then its value
        for (unsigned int at = 0u; (at < cast->tokens) && !form_names(&cast->token[at], "left"); at += 1u)
        {
            shown_token(shown, &cast->token[at]);
        }
        break;
    case LNG_NODE_ASSIGN:
        shown_mark(shown, "(");
        break;
    case LNG_NODE_CALL:
    case LNG_NODE_ELEMENT:
        shown_token(shown, &reader->source->token[node->token]);
        shown_mark(shown, (node->kind == LNG_NODE_CALL) ? "(" : "[");
        break;
    case LNG_NODE_NAME:
    case LNG_NODE_NUMBER:
    case LNG_NODE_UNARY:
        shown_token(shown, &reader->source->token[node->token]);
        break;
    default:
        break;
    }
}

// what stands between the part at the place `place` of the record `node` and the part before it
static void shown_between(LngShown *shown, const LngReader *reader, const LngNode *node, unsigned int place)
{
    if (node->kind == LNG_NODE_CALL)
    {
        shown_mark(shown, ",");
    }
    else if (node->kind == LNG_NODE_ELEMENT)
    {
        shown_mark(shown, "]");
        shown_mark(shown, "[");
    }
    else if (node->kind == LNG_NODE_PICK)
    {
        // the form of a choice is a value, a mark, a value, a mark and a value
        shown_token(shown, &reader->grammar->pick.token[(2u * place) - 1u]);
    }
    else
    {
        shown_token(shown, &reader->source->token[node->token]);
    }
}

// what stands after the parts of the record `node`
static void shown_after(LngShown *shown, const LngReader *reader, const LngNode *node)
{
    if ((node->kind == LNG_NODE_CALL) || (node->kind == LNG_NODE_ASSIGN))
    {
        shown_mark(shown, ")");
    }
    else if (node->kind == LNG_NODE_ELEMENT)
    {
        shown_mark(shown, "]");
    }
    else if (node->kind == LNG_NODE_STEP)
    {
        shown_token(shown, &reader->source->token[node->token]);
    }
}

// 1 where the record `part` of the record `node` stands in parentheses
static int shown_wrapped(const LngNode *node, const LngNode *part)
{
    const int side = (node->kind == LNG_NODE_BINARY) || (node->kind == LNG_NODE_UNARY) ||
                     (node->kind == LNG_NODE_CAST) || (node->kind == LNG_NODE_PICK);
    const int whole = (part->kind == LNG_NODE_BINARY) || (part->kind == LNG_NODE_UNARY) ||
                      (part->kind == LNG_NODE_CAST) || (part->kind == LNG_NODE_PICK);
    return side && whole;
}

// a record whose parts the walk is in: the next part, its place, and 1 where a parenthesis waits after the record
typedef struct
{
    unsigned int node;
    unsigned int part;
    unsigned int place;
    int wrapped;
} LngFrame;

// The tokens of the expression whose last record is `node`. A sum of many values is as deep as it is long. The walk
// thus holds the open records in one cell of the temporary tier
static void shown_expression(LngShown *shown, const LngForms *forms, const LngReader *reader, unsigned int node)
{
    LngFrame *const frame =
        (LngFrame *)lng_taken(platform_cell_taken(((unsigned long long)node + 1ULL) * EMBED_SIZEOF(LngFrame),
                                                  platform_place_g_program_owner, PLATFORM_TIER_TEMPORARY));
    unsigned int depth = 1u;
    frame[0] = (LngFrame){.node = node, .part = reader->node[node].first};
    shown_before(shown, forms, reader, &reader->node[node]);
    while (depth != 0u)
    {
        LngFrame *const top = &frame[depth - 1u];
        const LngNode *const one = &reader->node[top->node];
        if (top->part == LNG_NO_NODE)
        {
            shown_after(shown, reader, one);
            if (top->wrapped)
            {
                shown_mark(shown, ")");
            }
            depth -= 1u;
            continue;
        }
        const unsigned int part = top->part;
        const int wrapped = shown_wrapped(one, &reader->node[part]);
        if (top->place != 0u)
        {
            shown_between(shown, reader, one, top->place);
        }
        if (wrapped)
        {
            shown_mark(shown, "(");
        }
        top->part = reader->node[part].next;
        top->place += 1u;
        // the record of the whole expression has no next one here, since it is no part
        frame[depth] = (LngFrame){.node = part, .part = reader->node[part].first, .wrapped = wrapped};
        depth += 1u;
        shown_before(shown, forms, reader, &reader->node[part]);
    }
    platform_cell_released(frame, platform_place_g_program_owner);
}

// ---- a mend ----

// 1 where the text `text`, as it reads, has a character of `refuses`
static int mend_refused(LngSpan text, const char *refuses)
{
    const LngToken token = {.kind = LNG_TOKEN_TEXT, .text = text.text, .length = text.length};
    PlatformText said;
    platform_text_begun(&said, (unsigned long long)text.length + 1ULL, platform_place_g_program_owner,
                        PLATFORM_TIER_TEMPORARY);
    lng_token_put(&said.line, &token);
    const char *const bytes = platform_text_bytes(&said);
    // the text holds the bytes of one token, which an embed_word counts
    const embed_word length = (embed_word)platform_text_size(&said);
    const embed_word run = EMBED_CALL(cellul.span_not, CatenaFinitaCfg, .src = bytes, .cap = length, .other = refuses);
    platform_text_ended(&said);
    return run < length;
}

// The text of the source with what the form has after its gap. The source lasts as long as the program that names it,
// and so does this text: the persistent tier
static LngSpan mend_text(LngSpan text, const LngToken *form)
{
    const embed_word gap = 4u; // the bytes of `text`
    if (form->length == gap)
    {
        return text;
    }
    const embed_word more = form->length - gap;
    char *const joined = (char *)lng_taken(platform_cell_taken(
        (unsigned long long)text.length + more + 1ULL, platform_place_g_program_owner, PLATFORM_TIER_PERSISTENT));
    EMBED_CALL(memor.cpy, MemoriaCfg, .dst = joined, .src = text.text, .bytes = text.length);
    EMBED_CALL(memor.cpy, MemoriaCfg, .dst = &joined[text.length], .src = &form->text[gap], .bytes = more);
    joined[text.length + more] = '\0';
    return (LngSpan){.text = joined, .length = text.length + more};
}

// the tokens of the form `form` with its gaps filled from `held`
static void mend_tokens(LngShown *shown, const LngForms *forms, const LngReader *reader, const LngSource *form,
                        const LngHeld *held)
{
    for (unsigned int at = 0u; at < form->tokens; at += 1u)
    {
        const LngToken *const token = &form->token[at];
        if (held->named && form_names(token, "left"))
        {
            shown_put(shown, LNG_TOKEN_NAME, held->left.text, held->left.length);
        }
        else if (held->valued && form_names(token, "right"))
        {
            // an expression that takes the place of a gap keeps its parentheses
            shown_mark(shown, "(");
            shown_expression(shown, forms, reader, held->right);
            shown_mark(shown, ")");
        }
        else if ((token->kind == LNG_TOKEN_TEXT) && (token->length >= 4u) && lng_bytes_are(token->text, 4u, "text"))
        {
            // the pass that counts needs no text
            const LngSpan text = (shown->token != EMBED_NULL) ? mend_text(held->text, token) : held->text;
            shown_put(shown, LNG_TOKEN_TEXT, text.text, text.length);
        }
        else
        {
            shown_token(shown, token);
        }
    }
}

int lng_form_mended(const LngForms *forms, LngReader *reader, LngSource *stream, unsigned int *at)
{
    for (unsigned int row = 0u; row < forms->defects; row += 1u)
    {
        const LngDefect *const defect = &forms->defect[row];
        LngHeld held;
        reader->nodes = 0u;
        reader->at = *at;
        if (!lng_form_starts(reader, &defect->from, &held) || mend_refused(held.text, defect->refuses))
        {
            continue;
        }
        const unsigned int after = reader->at;
        LngShown shown = {.line = stream->token[*at].line};
        mend_tokens(&shown, forms, reader, &defect->to, &held);
        const unsigned int count = shown.tokens;
        if (count > after)
        {
            lng_refused("the stream of the tokens has no room for a form");
        }
        // The new tokens stand right before the token after the defect. Their places hold tokens that the reader took,
        // and the form can copy some of those. The new ones thus go through a cell of the temporary tier
        shown.token =
            (LngToken *)lng_taken(platform_cell_taken((unsigned long long)count * EMBED_SIZEOF(LngToken),
                                                      platform_place_g_program_owner, PLATFORM_TIER_TEMPORARY));
        shown.tokens = 0u;
        mend_tokens(&shown, forms, reader, &defect->to, &held);
        EMBED_CALL(memor.cpy, MemoriaCfg, .dst = &stream->token[after - count], .src = shown.token,
                   .bytes = (embed_word)count * EMBED_SIZEOF(LngToken));
        platform_cell_released(shown.token, platform_place_g_program_owner);
        *at = after - count;
        return 1;
    }
    return 0;
}
