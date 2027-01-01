// verto - Copyright (C) 2026 Douglas Quigg (dstroy0) <dquigg123@gmail.com>
// SPDX-License-Identifier: AGPL-3.0-or-later OR LicenseRef-Commercial OR LicenseRef-Educational
// lng_statement.c: the reader of the statements of C (lng_statement.h)
#include "lng_internal.h"
#include "lng_statement_internal.h"

static const LngSpan s_no_name = {"", 0u};
static const LngMarks s_no_marks = {{0}, 0u};
// how many forms can take the place of one statement, one after another
#define MENDS_MAX 6u
// the tokens of a statement that its question shows at max
#define WORDS_SHOWN 24u

// ---- the tokens ----

unsigned int read_place(const LngRead *read, unsigned int at)
{
    return (at < read->stream.tokens) ? read->stream.token[at].line : 1u;
}

// 1 where the token `at` has the kind `kind` and the bytes of `word`
static int read_token_is(const LngRead *read, unsigned int at, LngTokenKind kind, const char *word)
{
    const LngToken *const token = &read->stream.token[at];
    return (at < read->stream.tokens) && (token->kind == kind) && lng_bytes_are(token->text, token->length, word);
}

int read_mark_is(const LngRead *read, unsigned int at, const char *mark)
{
    return read_token_is(read, at, LNG_TOKEN_MARK, mark);
}

int read_word_is(const LngRead *read, unsigned int at, const char *word)
{
    return read_token_is(read, at, LNG_TOKEN_NAME, word);
}

int read_name(const LngRead *read, unsigned int at, LngSpan *name)
{
    if ((at >= read->stream.tokens) || (read->stream.token[at].kind != LNG_TOKEN_NAME))
    {
        return 0;
    }
    *name = (LngSpan){.text = read->stream.token[at].text, .length = read->stream.token[at].length};
    return 1;
}

int read_form_is(const LngRead *read, unsigned int at, const LngSource *form)
{
    for (unsigned int one = 0u; one < form->tokens; one += 1u)
    {
        const LngToken *const wanted = &form->token[one];
        const LngToken *const own = &read->stream.token[at + one];
        if (((at + one) >= read->stream.tokens) || (own->kind != wanted->kind) || (own->length != wanted->length) ||
            (EMBED_CALL(memor.cmp, MemoriaCfg, .src = own->text, .other = wanted->text, .bytes = own->length) != 0))
        {
            return 0;
        }
    }
    return 1;
}

// 1 where the token `at` opens a bracket, and -1 where it closes one
static int read_bracket(const LngRead *read, unsigned int at)
{
    if (read_mark_is(read, at, "(") || read_mark_is(read, at, "[") || read_mark_is(read, at, "{"))
    {
        return 1;
    }
    return (read_mark_is(read, at, ")") || read_mark_is(read, at, "]") || read_mark_is(read, at, "}")) ? -1 : 0;
}

unsigned int read_piece(const LngRead *read, unsigned int at, unsigned int end, const char *mark)
{
    unsigned int depth = 0u;
    for (unsigned int one = at; one < end; one += 1u)
    {
        const int bracket = read_bracket(read, one);
        if ((depth == 0u) && read_mark_is(read, one, mark))
        {
            return one;
        }
        depth += (bracket > 0) ? 1u : 0u;
        depth -= ((bracket < 0) && (depth != 0u)) ? 1u : 0u;
    }
    return end;
}

int read_type(LngRead *read, unsigned int *at, unsigned int *type)
{
    read->reader.at = *at;
    const int found = lng_type_read(&read->reader, type);
    *at = read->reader.at;
    return found;
}

int read_expression(LngRead *read, unsigned int *at, unsigned int *node)
{
    read->reader.at = *at;
    read->reader.nodes = 0u;
    read->reader.depth = 0u;
    if (!lng_expression_read(&read->reader, node))
    {
        return 0;
    }
    *at = read->reader.at;
    return 1;
}

// the end of the statement that starts at the token `at`. A block in it ends it, and an `else` goes on
static unsigned int read_statement_end(const LngRead *read, unsigned int at)
{
    unsigned int depth = 0u;
    unsigned int one = at;
    for (; one < read->stream.tokens; one += 1u)
    {
        const int closes = read_mark_is(read, one, "}");
        if ((depth == 0u) && closes)
        {
            return one;
        }
        if ((depth == 0u) && read_mark_is(read, one, ";"))
        {
            return one + 1u;
        }
        if ((depth == 1u) && closes)
        {
            if (!read_word_is(read, one + 1u, read->forms->word[LNG_WORD_ELSE].text))
            {
                return one + 1u;
            }
            one += 1u;
            depth = 0u;
            continue;
        }
        const int opens = read_mark_is(read, one, "{") || read_mark_is(read, one, "(");
        depth += opens ? 1u : 0u;
        depth -= ((closes || read_mark_is(read, one, ")")) && (depth != 0u)) ? 1u : 0u;
    }
    return one;
}

// ---- the questions ----

VerbaLinea *read_asking(LngRead *read, unsigned int place)
{
    VerbaLinea *const line = &read->program->asked.line;
    mmgr_line_put(line, "line ");
    mmgr_line_decimal(line, place, 1u);
    mmgr_line_put(line, ": ");
    mmgr_line_put(line, read->forms->name);
    mmgr_line_put(line, " has no symbol for ");
    return line;
}

void read_asked(LngRead *read)
{
    mmgr_line_put(&read->program->asked.line, "\n");
    read->program->questions += 1u;
}

void read_asks(LngRead *read, unsigned int place, const char *before, LngSpan name, const char *after)
{
    VerbaLinea *const line = read_asking(read, place);
    mmgr_line_put(line, before);
    mmgr_line_put_n(line, name.text, name.length);
    mmgr_line_put(line, after);
    read_asked(read);
}

void read_asks_words(LngRead *read, unsigned int place, unsigned int at, unsigned int end)
{
    VerbaLinea *const line = read_asking(read, place);
    for (unsigned int one = at; one < end; one += 1u)
    {
        const LngToken *const token = &read->stream.token[one];
        mmgr_line_put(line, (one != at) ? " " : "");
        // a text shows with its quotes and its escapes, as the source has it
        const char *const quote = (token->kind == LNG_TOKEN_TEXT) ? "\"" : "";
        mmgr_line_put(line, quote);
        if (token->kind == LNG_TOKEN_LINE)
        {
            lng_token_put(line, token);
        }
        else
        {
            mmgr_line_put_n(line, token->text, token->length);
        }
        mmgr_line_put(line, quote);
    }
    read_asked(read);
}

// ---- the names ----

LngName *read_known(const LngRead *read, LngSpan name)
{
    // the table has each name of the source and of the forms, and so the search finds it
    return lng_name_found(&read->program->names, name);
}

int read_listed(const LngRead *read, LngSpan name, unsigned int listed)
{
    const LngName *const known = lng_name_found(&read->program->names, name);
    return (known != EMBED_NULL) && ((read->listed[known - read->program->names.name] & listed) != 0u);
}

unsigned char *scope_saved(const LngRead *read)
{
    const LngNames *const names = &read->program->names;
    unsigned char *const saved = (unsigned char *)lng_taken(platform_cell_taken(
        (unsigned long long)names->names + 1ULL, platform_place_g_program_owner, PLATFORM_TIER_TEMPORARY));
    for (unsigned int at = 0u; at < names->names; at += 1u)
    {
        const LngName *const one = &names->name[at];
        // three bits fit a byte
        saved[at] = (unsigned char)((one->seen ? SCOPE_SEEN : 0u) | (one->constant ? SCOPE_CONSTANT : 0u) |
                                    (one->sure ? SCOPE_SURE : 0u));
    }
    return saved;
}

void scope_restored(LngRead *read, unsigned char *saved, unsigned int parts)
{
    LngNames *const names = &read->program->names;
    for (unsigned int at = 0u; at < names->names; at += 1u)
    {
        LngName *const one = &names->name[at];
        one->seen = ((parts & SCOPE_SEEN) != 0u) ? ((saved[at] & SCOPE_SEEN) != 0u) : one->seen;
        one->constant = ((parts & SCOPE_CONSTANT) != 0u) ? ((saved[at] & SCOPE_CONSTANT) != 0u) : one->constant;
        one->sure = ((parts & SCOPE_SURE) != 0u) ? ((saved[at] & SCOPE_SURE) != 0u) : one->sure;
    }
    platform_cell_released(saved, platform_place_g_program_owner);
}

// 1 where the statement at `place` can read the name `name`, and else its question. A walk asks once for each name
static int name_open(LngRead *read, unsigned int place, LngSpan name)
{
    LngName *const known = read_known(read, name);
    if (known->visit == read->visit)
    {
        return 1;
    }
    known->visit = read->visit;
    if (!known->seen)
    {
        read_asks(read, place, "", name, ", which no declaration in scope gives");
        return 0;
    }
    if (!known->sure && (known->stale || (!read->inside && read_listed(read, name, LISTED_GIVEN))))
    {
        read_asks(read, place, "", name, ", which has no value on each path to here");
        return 0;
    }
    return 1;
}

// 1 where the name can take a value, and else its question: C gives a `const` one value alone
static int name_takes(LngRead *read, unsigned int place, LngSpan name)
{
    if (read_known(read, name)->constant)
    {
        read_asks(read, place, "a second value of ", name, ", which is const");
        return 0;
    }
    return 1;
}

// 1 where the name is one of a variable in each language, and else its question
static int name_fair(LngRead *read, unsigned int place, LngSpan name)
{
    if (!read_listed(read, name, LISTED_FAIR))
    {
        read_asks(read, place, "", name, ", which is no name of a variable in each language");
        return 0;
    }
    return 1;
}

void name_given(LngRead *read, int nested, LngSpan name, unsigned int type, int value, const LngMarks *marks)
{
    LngName *const known = read_known(read, name);
    // a variable of a loop or of a block is a new one after the end of its scope
    const int old = known->valued && (!known->bound || known->seen);
    if (nested && !old)
    {
        read->lift[read->lifts] = (LngLift){.name = name, .type = type, .marks = *marks};
        read->lifts += 1u;
    }
    if (!old)
    {
        known->valued = 1;
        known->type = type;
        known->marks = *marks;
        known->bound = 0;
        known->constant = 0;
    }
    known->sure = value;
    known->seen = 1;
}

// ---- the lists of statements ----

LngPoint read_point(const LngRead *read)
{
    return (LngPoint){
        .statements = read->statements, .values = read->maker.values, .questions = read->program->questions};
}

void read_dropped(LngRead *read, LngPoint point)
{
    read->statements = point.statements;
    read->maker.values = point.values;
}

LngRun run_none(void)
{
    return (LngRun){.first = LNG_NO_NODE, .last = LNG_NO_NODE};
}

LngRun run_new(LngRead *read, LngStatementKind kind, unsigned int type, LngSpan name, unsigned int value)
{
    if (read->statements >= read->room)
    {
        lng_refused("a source has more statements than its cell holds");
    }
    const unsigned int made = read->statements;
    read->program->statement[made] = (LngStatement){.kind = kind,
                                                    .type = type,
                                                    .name = name,
                                                    .value = value,
                                                    .more = LNG_NO_NODE,
                                                    .part = {LNG_NO_NODE, LNG_NO_NODE, LNG_NO_NODE},
                                                    .next = LNG_NO_NODE};
    read->statements += 1u;
    const int over = (kind == LNG_STATEMENT_ANSWER) || (kind == LNG_STATEMENT_LEAVE) || (kind == LNG_STATEMENT_NEXT) ||
                     (kind == LNG_STATEMENT_QUIT) || (kind == LNG_STATEMENT_ABORT);
    const int stop = kind == LNG_STATEMENT_STOP;
    return (LngRun){.first = made, .last = made, .ends = over || stop, .stops = stop, .cut = over};
}

LngRun run_joined(const LngRead *read, LngRun run, LngRun more)
{
    if (run.first == LNG_NO_NODE)
    {
        return more;
    }
    if (more.first == LNG_NO_NODE)
    {
        return run;
    }
    read->program->statement[run.last].next = more.first;
    return (LngRun){.first = run.first,
                    .last = more.last,
                    .ends = run.ends || more.ends,
                    .stops = run.stops || (!run.cut && more.stops),
                    .cut = run.cut || more.cut};
}

LngRun run_marked(LngRead *read, const LngMarks *marks, LngRun run)
{
    if (marks->count == 0u)
    {
        return run;
    }
    const LngRun words = run_new(read, LNG_STATEMENT_MARKS, 0u, s_no_name, LNG_NO_NODE);
    read->program->statement[words.first].marks = *marks;
    return run_joined(read, words, run);
}

// ---- the comments ----

// the comment `note` as a statement
static LngRun note_run(LngRead *read, unsigned int note)
{
    const LngRun made = run_new(read, LNG_STATEMENT_NOTE, 0u, s_no_name, LNG_NO_NODE);
    LngStatement *const one = &read->program->statement[made.first];
    one->note = &read->program->source.comment[note];
    one->beside = !one->note->own;
    return made;
}

LngRun notes_before(LngRead *read, unsigned int place)
{
    LngRun run = run_none();
    const LngSource *const source = &read->program->source;
    while ((read->note < source->comments) &&
           ((source->comment[read->note].line < place) ||
            ((source->comment[read->note].line == place) && source->comment[read->note].own)))
    {
        run = run_joined(read, run, note_run(read, read->note));
        read->note += 1u;
    }
    return run;
}

LngRun notes_beside(LngRead *read)
{
    LngRun run = run_none();
    const LngSource *const source = &read->program->source;
    const int last = read->at >= read->stream.tokens;
    while ((read->note < source->comments) && !source->comment[read->note].own &&
           (last || (source->comment[read->note].line < read_place(read, read->at))))
    {
        run = run_joined(read, run, note_run(read, read->note));
        read->note += 1u;
    }
    return run;
}

// ---- the words of a declaration ----

int marks_has(const LngMarks *marks, LngMark mark)
{
    for (unsigned int at = 0u; at < marks->count; at += 1u)
    {
        if (marks->word[at] == (unsigned char)mark)
        {
            return 1;
        }
    }
    return 0;
}

void marks_add(LngMarks *marks, unsigned int mark)
{
    if (marks->count >= LNG_MARKS_WORDS)
    {
        lng_refused("a declaration has more than LNG_MARKS_WORDS words before its type");
    }
    // a mark is below LNG_MARK_COUNT, which a byte holds
    marks->word[marks->count] = (unsigned char)mark;
    marks->count += 1u;
}

LngMarks marks_read(const LngRead *read, unsigned int *at, unsigned int allowed)
{
    LngMarks marks = s_no_marks;
    for (;;)
    {
        unsigned int mark = 0u;
        while ((mark < LNG_MARK_COUNT) &&
               !(((allowed & (1u << mark)) != 0u) && read_word_is(read, *at, read->forms->mark[mark].text)))
        {
            mark += 1u;
        }
        if (mark == LNG_MARK_COUNT)
        {
            return marks;
        }
        marks_add(&marks, mark);
        *at += 1u;
    }
}

// ---- the values ----

// the value after `at` in the walk that takes each value before its parts, or LNG_NO_NODE past the last of `root`
static unsigned int value_walked(const LngRead *read, unsigned int root, unsigned int at)
{
    const LngValue *const value = read->maker.value;
    if (value[at].first != LNG_NO_NODE)
    {
        return value[at].first;
    }
    unsigned int one = at;
    while ((one != root) && (value[one].next == LNG_NO_NODE))
    {
        one = value[one].up;
    }
    return (one == root) ? LNG_NO_NODE : value[one].next;
}

int value_holds(const LngRead *read, unsigned int at, unsigned int kinds)
{
    for (unsigned int one = at; one != LNG_NO_NODE; one = value_walked(read, at, one))
    {
        if (((1u << (unsigned int)read->maker.value[one].kind) & kinds) != 0u)
        {
            return 1;
        }
    }
    return 0;
}

// 1 where the value holds a call or changes a variable, so that it cannot run twice
static int value_calls(const LngRead *read, unsigned int at)
{
    return value_holds(read, at, (1u << LNG_VALUE_CALL) | (1u << LNG_VALUE_SET) | (1u << LNG_VALUE_STEP));
}

// 1 where the statement at `place` can read each variable of the value `at`, and else a question for each other one
static int value_open(LngRead *read, unsigned int place, unsigned int at)
{
    int whole = 1;
    read->visit += 1u;
    for (unsigned int one = at; one != LNG_NO_NODE; one = value_walked(read, at, one))
    {
        const LngValue *const value = &read->maker.value[one];
        if ((value->kind == LNG_VALUE_VARIABLE) || (value->kind == LNG_VALUE_SET) || (value->kind == LNG_VALUE_STEP))
        {
            whole = name_open(read, place, value->name) && whole;
        }
    }
    return whole;
}

// The value of the record `node`, or 0 with its questions
static int value_of(LngRead *read, unsigned int place, unsigned int node, unsigned int *value)
{
    const unsigned int before = read->maker.values;
    if (!lng_value_made(&read->maker, node, value))
    {
        read->maker.values = before;
        if (read->maker.question.asks != LNG_ASKS_NOTHING)
        {
            lng_question_put(read_asking(read, place), &read->maker.question);
            read_asked(read);
        }
        return 0;
    }
    return value_open(read, place, *value);
}

int value_as(LngRead *read, unsigned int place, unsigned int type, unsigned int node, unsigned int *value)
{
    if (!value_of(read, place, node, value))
    {
        return 0;
    }
    *value = lng_value_cast(&read->maker, type, *value);
    return 1;
}

// the test of a branch or of a loop
static int value_test(LngRead *read, unsigned int place, unsigned int node, unsigned int *value)
{
    if (!value_of(read, place, node, value))
    {
        return 0;
    }
    *value = lng_value_tested(&read->maker, *value);
    return 1;
}

// ---- the statements that both languages have ----

// how a try of one form of a statement ends: it is another statement, it has no program, or its program is there
typedef enum
{
    TRY_OTHER = 0,
    TRY_NONE,
    TRY_MADE
} LngTry;

// The statement that an operator with `=` is. C takes the operator on the common type of the two values, and gives the
// variable the low places of its answer
static LngRun statement_updated(LngRead *read, unsigned int op, unsigned int type, LngSpan name, unsigned int value)
{
    LngMaker *const maker = &read->maker;
    const int shifts = (op == LNG_BINARY_LEFT) || (op == LNG_BINARY_RIGHT);
    if ((type == LNG_TYPE_WORD) &&
        (shifts || (lng_type_common(type, lng_value_type(&maker->value[value])) == LNG_TYPE_WORD)))
    {
        if (shifts)
        {
            lng_value_counted(maker, value);
        }
        const unsigned int right = shifts ? value : lng_value_cast(maker, LNG_TYPE_WORD, value);
        const LngRun made = run_new(read, LNG_STATEMENT_UPDATE, type, name, right);
        read->program->statement[made.first].op = op;
        return made;
    }
    const unsigned int joined = lng_value_joined(maker, op, lng_value_variable(maker, type, name), value);
    return run_new(read, LNG_STATEMENT_SET, type, name, lng_value_cast(maker, type, joined));
}

// 1 where the form `form` stands at the token `at`, with its gaps into `held` and `after` past it
static int shared_starts(LngRead *read, const LngSource *form, unsigned int at, LngHeld *held, unsigned int *after)
{
    read->reader.at = at;
    read->reader.nodes = 0u;
    read->reader.depth = 0u;
    const int starts = lng_form_starts(&read->reader, form, held);
    *after = read->reader.at;
    return starts;
}

// a text to the output, where the form of one stands at the token `at`
static LngTry shared_text(LngRead *read, unsigned int *at, LngRun *run)
{
    LngHeld held;
    unsigned int after = 0u;
    if (!shared_starts(read, &read->forms->out, *at, &held, &after))
    {
        return TRY_OTHER;
    }
    const char *const found = EMBED_CALL(cellul.find, CatenaFinitaCfg, .src = held.text.text, .cap = held.text.length,
                                         .other = "\?\?", .other_cap = PLATFORM_TEXT_TO_TERMINATOR, .ci = EMBED_FALSE);
    if (found != EMBED_NULL)
    {
        read_asks(read, read_place(read, *at), "a text with \?\?, which C can read as one character", s_no_name, "");
        return TRY_NONE;
    }
    *run = run_new(read, LNG_STATEMENT_TEXT, 0u, held.text, LNG_NO_NODE);
    *at = after;
    return TRY_MADE;
}

// a value of the type `type` to the output, where the form of one stands at the token `at`
static LngTry shared_shown(LngRead *read, unsigned int type, unsigned int *at, LngRun *run)
{
    LngHeld held;
    unsigned int after = 0u;
    unsigned int value = 0u;
    const unsigned int place = read_place(read, *at);
    if (!shared_starts(read, &read->forms->show[type], *at, &held, &after))
    {
        return TRY_OTHER;
    }
    if (!value_of(read, place, held.right, &value))
    {
        return TRY_NONE;
    }
    // C gives no value to an output whose form has other places (C11 7.21.6.1 p9)
    const unsigned int places = lng_type_places(lng_value_type(&read->maker.value[value]));
    if (places != lng_type_places(type))
    {
        VerbaLinea *const line = read_asking(read, place);
        mmgr_line_put(line, "a value of ");
        mmgr_line_decimal(line, places, 1u);
        mmgr_line_put(line, " places where the text has a form for ");
        mmgr_line_decimal(line, lng_type_places(type), 1u);
        read_asked(read);
        return TRY_NONE;
    }
    *run = run_new(read, LNG_STATEMENT_OUT, type, s_no_name, lng_value_cast(&read->maker, type, value));
    *at = after;
    return TRY_MADE;
}

// an assignment with the operator `op`, where the form of one stands at the token `at`
static LngTry shared_updated(LngRead *read, unsigned int op, unsigned int *at, LngRun *run)
{
    LngHeld held;
    unsigned int after = 0u;
    unsigned int value = 0u;
    const unsigned int place = read_place(read, *at);
    if (!shared_starts(read, &read->forms->update[op], *at, &held, &after))
    {
        return TRY_OTHER;
    }
    read->visit += 1u;
    if (!name_open(read, place, held.left) || !name_takes(read, place, held.left))
    {
        return TRY_NONE;
    }
    const LngName *const known = read_known(read, held.left);
    const unsigned int type = known->valued ? known->type : (unsigned int)LNG_TYPE_WORD;
    if (!value_of(read, place, held.right, &value))
    {
        return TRY_NONE;
    }
    *run = statement_updated(read, op, type, held.left, value);
    *at = after;
    return TRY_MADE;
}

// a statement with no block in it whose form both languages have
static LngTry statement_shared(LngRead *read, unsigned int *at, LngRun *run)
{
    LngTry end = shared_text(read, at, run);
    for (unsigned int type = 0u; (end == TRY_OTHER) && (type < LNG_TYPE_COUNT); type += 1u)
    {
        end = shared_shown(read, type, at, run);
    }
    for (unsigned int op = 0u; (end == TRY_OTHER) && (op < LNG_BINARY_COUNT); op += 1u)
    {
        end = shared_updated(read, op, at, run);
    }
    return end;
}

// ---- the declarations of arrays ----

// a list of values, one after another
typedef struct
{
    unsigned int first;
    unsigned int last;
    unsigned int kept; // The last value of the list that is not 0.
} LngList;

// the value `value` after the others of `list`
static void list_add(const LngRead *read, LngList *list, unsigned int value)
{
    LngValue *const cell = read->maker.value;
    cell[value].next = LNG_NO_NODE;
    if (list->last == LNG_NO_NODE)
    {
        list->first = value;
    }
    else
    {
        cell[list->last].next = value;
    }
    list->last = value;
}

// the sizes of an array past the first one, and the places that a row of each has in it
typedef struct
{
    unsigned int rows;
    unsigned long long places[LNG_SIZES_MAX + 1u]; // `places[at]` is the product of the sizes from `at` on.
} LngRows;

// the product of two counts, or the top of its type where it passes that. No size of an array is 0
static unsigned long long count_product(unsigned long long left, unsigned long long right)
{
    return (right > (0xffffffffffffffffULL / left)) ? 0xffffffffffffffffULL : (left * right);
}

// one first value of the array at the token `at`, into `list` where there is one
static int first_value(LngRead *read, unsigned int place, unsigned int type, unsigned int *at, LngList *list)
{
    unsigned int node = 0u;
    unsigned int value = 0u;
    if (!read_expression(read, at, &node))
    {
        return 0;
    }
    if (list == EMBED_NULL)
    {
        return 1;
    }
    if (!value_as(read, place, type, node, &value))
    {
        return 0;
    }
    list_add(read, list, value);
    const LngValue *const made = &read->maker.value[value];
    list->kept = ((made->kind == LNG_VALUE_NUMBER) && (made->number == 0ULL)) ? list->kept : value;
    return 1;
}

// The first values of an array from the token `at`, which stands past a brace. A group fills a whole row of its sizes.
// 1 with `at` past the last brace and the count of the places into `count`. With `list`, each value goes there
static int first_values(LngRead *read, unsigned int place, unsigned int type, const LngRows *rows, unsigned int *at,
                        unsigned long long *count, LngList *list)
{
    unsigned long long made[LNG_SIZES_MAX + 1u] = {0ULL};
    unsigned int level = 0u;
    int item = 1;
    for (;;)
    {
        if (item && read_mark_is(read, *at, "{"))
        {
            if ((level >= rows->rows) || ((made[level] % rows->places[level]) != 0ULL))
            {
                return 0;
            }
            level += 1u;
            made[level] = 0ULL;
            *at += 1u;
        }
        else if (read_mark_is(read, *at, "}"))
        {
            *at += 1u;
            if (level == 0u)
            {
                *count = made[0];
                return 1;
            }
            const unsigned long long row = rows->places[level - 1u];
            const unsigned long long inner = made[level];
            if (inner > row)
            {
                return 0;
            }
            if ((list != EMBED_NULL) && (inner < row))
            {
                list_add(read, list, lng_value_zeros(&read->maker, type, row - inner));
            }
            level -= 1u;
            made[level] += row;
            item = 0;
        }
        else if (item)
        {
            if (!first_value(read, place, type, at, list))
            {
                return 0;
            }
            made[level] += 1ULL;
            item = 0;
        }
        else if (read_mark_is(read, *at, ","))
        {
            *at += 1u;
            item = 1;
        }
        else
        {
            return 0;
        }
    }
}

// The sizes from the token `at` on, each in brackets, with `at` past them. 0 where one has no reading. With `list`,
// each one goes there as a signed word. No array has a constant size below 1, and none has one on 64 places
static int array_sizes(LngRead *read, unsigned int place, LngSpan name, unsigned int *at, LngList *list)
{
    while (read_mark_is(read, *at, "["))
    {
        unsigned int node = 0u;
        unsigned int value = 0u;
        *at += 1u;
        if (!read_expression(read, at, &node) || !read_mark_is(read, *at, "]"))
        {
            return 0;
        }
        *at += 1u;
        if (list == EMBED_NULL)
        {
            continue;
        }
        if (!value_of(read, place, node, &value))
        {
            return 0;
        }
        LngMaker *const maker = &read->maker;
        const unsigned int places = lng_type_places(lng_value_type(&maker->value[value]));
        const unsigned int size = (places == 64u) ? value : lng_value_cast(maker, LNG_TYPE_SIGNED_WORD, value);
        const LngValue *const made = &maker->value[size];
        if ((places == 64u) || ((made->kind == LNG_VALUE_NUMBER) && (lng_number_below(made) || (made->number == 0ULL))))
        {
            read_asks(read, place, "", name, ", an array with a size below 1 or on 64 places");
            return 0;
        }
        list_add(read, list, size);
    }
    return 1;
}

// the sizes of the list `sizes` from its value `from` on, as rows. 0 where one is no constant
static int array_rows(const LngRead *read, unsigned int from, LngRows *rows)
{
    const LngValue *const value = read->maker.value;
    unsigned long long size[LNG_SIZES_MAX];
    rows->rows = 0u;
    for (unsigned int at = from; at != LNG_NO_NODE; at = value[at].next)
    {
        if (value[at].kind != LNG_VALUE_NUMBER)
        {
            return 0;
        }
        if (rows->rows >= LNG_SIZES_MAX)
        {
            lng_refused("an array has more than LNG_SIZES_MAX sizes");
        }
        size[rows->rows] = value[at].number;
        rows->rows += 1u;
    }
    rows->places[rows->rows] = 1ULL;
    for (unsigned int at = rows->rows; at != 0u; at -= 1u)
    {
        rows->places[at - 1u] = count_product(size[at - 1u], rows->places[at]);
    }
    return 1;
}

// the array `name` in the state of the reader, with each constant size of `sizes`
static void array_known(LngRead *read, LngSpan name, unsigned int type, int constant, unsigned int sizes)
{
    LngName *const known = read_known(read, name);
    known->seen = 1;
    known->constant = constant;
    known->array = LNG_ARRAY_OWN;
    known->array_type = type;
    known->sizes = 0u;
    for (unsigned int at = sizes; at != LNG_NO_NODE; at = read->maker.value[at].next)
    {
        if (known->sizes >= LNG_SIZES_MAX)
        {
            lng_refused("an array has more than LNG_SIZES_MAX sizes");
        }
        const LngValue *const size = &read->maker.value[at];
        known->size[known->sizes] = (size->kind == LNG_VALUE_NUMBER) ? size->number : 0ULL;
        known->sizes += 1u;
    }
}

// what the first values of an array make: their list, and 1 where a statement after the array gives it zeros
typedef struct
{
    unsigned int first;
    int zeros;
} LngFirst;

// The first values of the array `name` from the token `at`, which stands past their first brace. `sizes` gets a first
// size where the author gives none. 1 with `at` past them
static int array_filled(LngRead *read, unsigned int place, LngSpan name, unsigned int type, int open, unsigned int *at,
                        LngList *sizes, LngFirst *made)
{
    LngMaker *const maker = &read->maker;
    LngRows rows;
    LngList list = {.first = LNG_NO_NODE, .last = LNG_NO_NODE, .kept = LNG_NO_NODE};
    unsigned long long count = 0ULL;
    unsigned int from = *at;
    const unsigned int past = (sizes->first != LNG_NO_NODE) ? maker->value[sizes->first].next : LNG_NO_NODE;
    if (!array_rows(read, open ? sizes->first : past, &rows) ||
        !first_values(read, place, type, &rows, at, &count, EMBED_NULL) ||
        !first_values(read, place, type, &rows, &from, &count, &list) || (open && (count == 0ULL)))
    {
        return 0;
    }
    const unsigned long long row = rows.places[0];
    const unsigned long long needed = (count / row) + (((count % row) != 0ULL) ? 1ULL : 0ULL);
    if (open)
    {
        const unsigned int size = lng_value_number(maker, LNG_TYPE_SIGNED_WORD, needed);
        maker->value[size].next = sizes->first;
        sizes->last = (sizes->first == LNG_NO_NODE) ? size : sizes->last;
        sizes->first = size;
    }
    const LngValue *const head = &maker->value[sizes->first];
    const int fixed = head->kind == LNG_VALUE_NUMBER;
    if (fixed && (head->number < needed))
    {
        read_asks(read, place, "more first values than ", name, " has places");
        return 0;
    }
    // C++ gives zeros to a new array whose size is no constant, and C does it with a statement after it
    if (!fixed && (list.kept != LNG_NO_NODE))
    {
        return 0;
    }
    made->zeros = !fixed;
    made->first = LNG_NO_NODE;
    if (fixed)
    {
        // the zeros at the end go, since the others are 0, and one value stays
        made->first = (list.kept != LNG_NO_NODE) ? list.first : lng_value_number(maker, type, 0ULL);
        maker->value[(list.kept != LNG_NO_NODE) ? list.kept : made->first].next = LNG_NO_NODE;
    }
    return 1;
}

int array_read(LngRead *read, const LngMarks *marks, unsigned int type, LngSpan name, unsigned int *at, LngRun *run)
{
    const unsigned int place = read_place(read, *at);
    const LngName *const known = read_known(read, name);
    if (!name_fair(read, place, name))
    {
        return 0;
    }
    if (known->valued || ((known->array != LNG_ARRAY_NONE) && (known->array_type != type)))
    {
        read_asks(read, place, "a second ", name, " of another type");
        return 0;
    }
    const int open = read_mark_is(read, *at + 1u, "]");
    LngList sizes = {.first = LNG_NO_NODE, .last = LNG_NO_NODE, .kept = LNG_NO_NODE};
    unsigned int from = *at + (open ? 2u : 0u);
    unsigned int after = from;
    // each size must have a reading before the program asks about one
    if (!array_sizes(read, place, name, &after, EMBED_NULL) || !array_sizes(read, place, name, &from, &sizes))
    {
        return 0;
    }
    LngFirst first = {.first = LNG_NO_NODE};
    if (read_mark_is(read, after, "=") && read_mark_is(read, after + 1u, "{"))
    {
        after += 2u;
        if (!array_filled(read, place, name, type, open, &after, &sizes, &first))
        {
            return 0;
        }
    }
    const int constant = marks_has(marks, LNG_MARK_CONSTANT);
    if ((sizes.first == LNG_NO_NODE) || (constant && (first.first == LNG_NO_NODE)))
    {
        return 0;
    }
    array_known(read, name, type, constant, sizes.first);
    LngRun made = run_new(read, LNG_STATEMENT_ARRAY, type, name, sizes.first);
    read->program->statement[made.first].more = first.first;
    if (first.zeros)
    {
        made = run_joined(read, made, run_new(read, LNG_STATEMENT_CLEAR, type, name, LNG_NO_NODE));
    }
    *run = run_marked(read, marks, made);
    *at = after;
    return 1;
}

// ---- the declarations of variables ----

// a variable that belongs to a loop, to a block or to its own const, with its first value
static void name_bound(LngRead *read, LngSpan name, unsigned int type, int constant)
{
    LngName *const known = read_known(read, name);
    if (!known->valued)
    {
        known->bound = 1;
        known->valued = 1;
        known->type = type;
    }
    known->sure = 1;
    known->seen = 1;
    known->constant = constant;
}

// A variable that belongs to a loop or to a block, with its first value. 0 with its question
static int statement_owned(LngRead *read, unsigned int place, LngSpan name, unsigned int type, unsigned int value,
                           LngRun *run)
{
    const LngName *const known = read_known(read, name);
    if (!name_fair(read, place, name))
    {
        return 0;
    }
    if (known->seen)
    {
        read_asks(read, place, "a second ", name, " where the first is in scope");
        return 0;
    }
    if ((known->valued && (known->type != type)) || (known->array != LNG_ARRAY_NONE))
    {
        read_asks(read, place, "a second ", name, " of another type");
        return 0;
    }
    name_bound(read, name, type, 0);
    *run = run_new(read, LNG_STATEMENT_BIND, type, name, value);
    return 1;
}

// the declarator `name` with a value at the token `at`, which stands past its `=`
static int declared_valued(LngRead *read, int nested, const LngMarks *marks, unsigned int type, LngSpan name,
                           unsigned int place, unsigned int *at, LngRun *run)
{
    const LngName *const known = read_known(read, name);
    const int old = known->valued && !known->bound;
    unsigned int node = 0u;
    unsigned int value = 0u;
    if (!read_expression(read, at, &node) || !value_as(read, place, type, node, &value))
    {
        return 0;
    }
    if (marks_has(marks, LNG_MARK_CONSTANT))
    {
        // a const belongs to its own block, as in C
        if (!read_listed(read, name, LISTED_FAIR))
        {
            read_asks(read, place, "", name, ", which is no name of a new const here");
            return 0;
        }
        name_bound(read, name, type, 1);
        *run = run_marked(read, marks, run_new(read, LNG_STATEMENT_BIND, type, name, value));
        return 1;
    }
    if (nested && !old)
    {
        // in a block, it belongs to the block, where no other block declares one with no value
        if (!statement_owned(read, place, name, type, value, run))
        {
            return 0;
        }
        *run = run_marked(read, marks, *run);
        return 1;
    }
    if (!name_fair(read, place, name))
    {
        return 0;
    }
    name_given(read, nested, name, type, 1, marks);
    const LngRun first = run_new(read, LNG_STATEMENT_SET, type, name, value);
    *run = first;
    if ((marks->count != 0u) && !nested && !old)
    {
        *run = run_marked(read, marks,
                          run_joined(read, run_new(read, LNG_STATEMENT_DECLARE, type, name, LNG_NO_NODE), first));
    }
    return 1;
}

// the declarator `name` with no value
static int declared_bare(LngRead *read, int nested, const LngMarks *marks, unsigned int type, LngSpan name,
                         unsigned int place, LngRun *run)
{
    LngName *const known = read_known(read, name);
    const int old = known->valued && !known->bound;
    if (!name_fair(read, place, name) || marks_has(marks, LNG_MARK_CONSTANT))
    {
        return 0;
    }
    name_given(read, nested, name, type, 0, marks);
    // a second turn, or a second block, starts with no value too
    known->stale = known->stale || old || read->looping;
    *run = (old || nested) ? run_none()
                           : run_marked(read, marks, run_new(read, LNG_STATEMENT_DECLARE, type, name, LNG_NO_NODE));
    return 1;
}

// The declarators after a type, up to the semicolon. 1 with their statements into `run` and `at` past them
static int statement_declared(LngRead *read, int nested, const LngMarks *marks, unsigned int type, unsigned int *at,
                              LngRun *run)
{
    *run = run_none();
    for (;;)
    {
        const unsigned int place = read_place(read, *at);
        LngSpan name;
        LngRun one = run_none();
        if (!read_name(read, *at, &name))
        {
            return 0;
        }
        const LngName *const known = read_known(read, name);
        const int bracket = read_mark_is(read, *at + 1u, "[");
        *at += 1u;
        if (known->seen)
        {
            read_asks(read, place, "a second ", name, " where the first is in scope");
            return 0;
        }
        if ((known->valued && (known->type != type)) || ((known->array != LNG_ARRAY_NONE) && !bracket))
        {
            read_asks(read, place, "a second ", name, " of another type");
            return 0;
        }
        // one word alone can stand here beside that of a const, and so the counts say whether the words are the same
        if (known->valued && !known->bound && !marks_has(marks, LNG_MARK_CONSTANT) &&
            (known->marks.count != marks->count))
        {
            read_asks(read, place, "a second ", name, " with other words before its type");
            return 0;
        }
        int read_whole = 0;
        if (bracket)
        {
            read_whole = array_read(read, marks, type, name, at, &one);
        }
        else if (read_mark_is(read, *at, "="))
        {
            *at += 1u;
            read_whole = declared_valued(read, nested, marks, type, name, place, at, &one);
        }
        else if (read_mark_is(read, *at, ";") || read_mark_is(read, *at, ","))
        {
            read_whole = declared_bare(read, nested, marks, type, name, place, &one);
        }
        if (!read_whole)
        {
            return 0;
        }
        *run = run_joined(read, *run, one);
        *at += 1u;
        if (read_mark_is(read, *at - 1u, ";"))
        {
            return 1;
        }
        if (!read_mark_is(read, *at - 1u, ","))
        {
            return 0;
        }
    }
}

// ---- the assignments ----

// The place that a statement gives a value, from the record `node`: a variable or an element. 0 with its question
static int target_read(LngRead *read, unsigned int place, unsigned int node, unsigned int *target)
{
    const LngNode *const one = &read->reader.node[node];
    if ((one->kind != LNG_NODE_NAME) && (one->kind != LNG_NODE_ELEMENT))
    {
        return 0;
    }
    const LngToken *const token = &read->stream.token[one->token];
    const LngSpan name = {.text = token->text, .length = token->length};
    if (one->kind == LNG_NODE_ELEMENT)
    {
        return name_takes(read, place, name) && value_of(read, place, node, target);
    }
    const LngName *const known = read_known(read, name);
    if (!known->seen)
    {
        read_asks(read, place, "", name, ", which no declaration in scope gives");
        return 0;
    }
    if ((known->array != LNG_ARRAY_NONE) || !name_takes(read, place, name))
    {
        return 0;
    }
    *target = lng_value_variable(&read->maker, known->type, name);
    return 1;
}

// The statement that gives the place `target` the value `value`. 0 with its question
static int target_given(LngRead *read, int nested, unsigned int place, unsigned int target, unsigned int value,
                        LngRun *run)
{
    LngMaker *const maker = &read->maker;
    const LngValue to = maker->value[target];
    const unsigned int given = lng_value_cast(maker, to.type, value);
    if (to.kind == LNG_VALUE_ELEMENT)
    {
        *run = run_new(read, LNG_STATEMENT_STORE, to.type, to.name, to.first);
        read->program->statement[run->first].more = given;
        return 1;
    }
    if (!name_fair(read, place, to.name))
    {
        return 0;
    }
    name_given(read, nested, to.name, to.type, 1, &s_no_marks);
    *run = run_new(read, LNG_STATEMENT_SET, to.type, to.name, given);
    return 1;
}

// The place of the record `node` with the operator `op` on it and on `value`. The token `at` must end the statement
static int target_changed(LngRead *read, int nested, unsigned int place, unsigned int op, unsigned int node,
                          unsigned int value, unsigned int *at, LngRun *run)
{
    unsigned int target = 0u;
    if (!read_mark_is(read, *at, ";") || !target_read(read, place, node, &target))
    {
        return 0;
    }
    const LngValue to = read->maker.value[target];
    read->visit += 1u;
    // the index of the element runs twice here
    if (((to.kind == LNG_VALUE_VARIABLE) && !name_open(read, place, to.name)) || value_calls(read, target))
    {
        return 0;
    }
    *at += 1u;
    if ((to.kind == LNG_VALUE_VARIABLE) && (to.type == LNG_TYPE_WORD))
    {
        *run = statement_updated(read, op, to.type, to.name, value);
        return 1;
    }
    const unsigned int again = lng_value_copied(&read->maker, target);
    return target_given(read, nested, place, target, lng_value_joined(&read->maker, op, again, value), run);
}

// an operand alone at the token `at`, with its last record into `node`
static int target_single(LngRead *read, unsigned int *at, unsigned int *node)
{
    read->reader.at = *at;
    read->reader.nodes = 0u;
    read->reader.depth = 0u;
    const int single = lng_single_read(&read->reader, node);
    *at = read->reader.at;
    return single;
}

// The assignment of one value to each place in a row, from the token `start`. `at` stands past the first `=`. C gives
// the last place its value first
static int statement_assigned(LngRead *read, int nested, unsigned int place, unsigned int start, unsigned int *at,
                              LngRun *run)
{
    LngMaker *const maker = &read->maker;
    unsigned int targets = 1u;
    unsigned int node = 0u;
    unsigned int value = 0u;
    for (unsigned int next = *at; target_single(read, &next, &node) && read_mark_is(read, next, "=");)
    {
        next += 1u;
        *at = next;
        targets += 1u;
    }
    if (!read_expression(read, at, &node) || !read_mark_is(read, *at, ";"))
    {
        return 0;
    }
    *at += 1u;
    if (!value_of(read, place, node, &value))
    {
        return 0;
    }
    const int number = maker->value[value].kind == LNG_VALUE_NUMBER;
    *run = run_none();
    for (unsigned int left = targets; left != 0u; left -= 1u)
    {
        // the place `left` of the row, which each pass finds again from the start
        unsigned int from = start;
        unsigned int target = 0u;
        LngRun one;
        for (unsigned int passed = 1u; passed < left; passed += 1u)
        {
            (void)target_single(read, &from, &node);
            from += 1u;
        }
        (void)target_single(read, &from, &node);
        if (!target_read(read, place, node, &target) || ((targets > 1u) && value_calls(read, target)))
        {
            return 0;
        }
        // the value of an assignment is the value of its place after it
        const unsigned int type = maker->value[target].type;
        const unsigned int again =
            (left > 1u) ? lng_value_copied(maker, number ? value : target) : (unsigned int)LNG_NO_NODE;
        if (!target_given(read, nested, place, target, value, &one))
        {
            return 0;
        }
        *run = run_joined(read, *run, one);
        value = (number && (left > 1u)) ? lng_value_cast(maker, type, again) : again;
    }
    return 1;
}

// An assignment of C to one place or to more, one that holds an operator, and a step of 1
static LngTry statement_assigning(LngRead *read, int nested, unsigned int *at, LngRun *run)
{
    const LngPoint point = read_point(read);
    const unsigned int place = read_place(read, *at);
    const unsigned int start = *at;
    unsigned int after = *at;
    unsigned int node = 0u;
    LngMeaning first = {0};
    if ((after < read->stream.tokens) && (read->stream.token[after].kind == LNG_TOKEN_MARK))
    {
        first = lng_mark_meaning(&read->forms->meanings, (LngSpan){.text = read->stream.token[after].text,
                                                                   .length = read->stream.token[after].length});
        if (first.before != LNG_MEANS_STEP)
        {
            return TRY_OTHER;
        }
        after += 1u;
    }
    if (!target_single(read, &after, &node) || (after >= read->stream.tokens))
    {
        return TRY_OTHER;
    }
    int made = 0;
    if (first.before == LNG_MEANS_STEP)
    {
        const unsigned int one = lng_value_number(&read->maker, LNG_TYPE_SIGNED_WORD, 1ULL);
        made = target_changed(read, nested, place, first.before_op, node, one, &after, run);
    }
    else if (read_mark_is(read, after, "="))
    {
        after += 1u;
        made = statement_assigned(read, nested, place, start, &after, run);
    }
    else if (read->stream.token[after].kind == LNG_TOKEN_MARK)
    {
        const LngMeaning meaning =
            lng_mark_meaning(&read->forms->meanings, (LngSpan){.text = read->stream.token[after].text,
                                                               .length = read->stream.token[after].length});
        unsigned int value = 0u;
        after += 1u;
        if (meaning.before == LNG_MEANS_STEP)
        {
            const unsigned int one = lng_value_number(&read->maker, LNG_TYPE_SIGNED_WORD, 1ULL);
            made = target_changed(read, nested, place, meaning.before_op, node, one, &after, run);
        }
        else if (meaning.between == LNG_MEANS_CHANGE)
        {
            unsigned int right = 0u;
            unsigned int from = start;
            if (read_expression(read, &after, &right) && value_of(read, place, right, &value))
            {
                // the value took the records of the place, and a second read gives the same ones
                (void)target_single(read, &from, &node);
                made = target_changed(read, nested, place, meaning.between_op, node, value, &after, run);
            }
        }
    }
    if (!made)
    {
        read_dropped(read, point);
        return TRY_OTHER;
    }
    *at = after;
    return TRY_MADE;
}

// ---- the jumps and the calls ----

// 1 where the record `node` is a call of the word `role` with `parts` parts
static int call_is(const LngRead *read, unsigned int node, LngWordRole role, unsigned int parts)
{
    const LngNode *const one = &read->reader.node[node];
    const LngToken *const token = &read->stream.token[one->token];
    return (one->kind == LNG_NODE_CALL) && (one->parts == parts) &&
           lng_bytes_are(token->text, token->length, read->forms->word[role].text);
}

// The byte that a fill of an array gives each byte of it, from the record `node`: a number, or one with a minus
static int call_byte(const LngRead *read, unsigned int node, unsigned int *byte)
{
    const LngNode *const one = &read->reader.node[node];
    const LngToken *const mark = &read->stream.token[one->token];
    const LngMeaning meaning =
        lng_mark_meaning(&read->forms->meanings, (LngSpan){.text = mark->text, .length = mark->length});
    const int minus = (one->kind == LNG_NODE_UNARY) && (meaning.before == LNG_MEANS_UNARY) &&
                      (meaning.before_op == LNG_UNARY_NEGATIVE) &&
                      (read->reader.node[one->first].kind == LNG_NODE_NUMBER);
    if (!minus && (one->kind != LNG_NODE_NUMBER))
    {
        return 0;
    }
    // the low 8 places of the number, which an unsigned int holds
    const unsigned int low = (unsigned int)(read->reader.node[minus ? one->first : node].value & 0xffULL);
    *byte = minus ? ((256u - low) & 0xffu) : low;
    return 1;
}

// The fill of an array from the call `node` of the word for one, which has three parts. A parameter does not carry the
// size of its array. TRY_OTHER where the call has another form
static LngTry call_clears(LngRead *read, unsigned int node, LngRun *run)
{
    const LngNode *const cell = read->reader.node;
    const unsigned int array = cell[node].first;
    const unsigned int value = cell[array].next;
    if (cell[array].kind != LNG_NODE_NAME)
    {
        return TRY_OTHER;
    }
    const LngNode *const size = &cell[cell[value].next];
    const LngToken *const token = &read->stream.token[size->token];
    if ((size->kind != LNG_NODE_CALL) || (size->parts != 1u) || (cell[size->first].kind != LNG_NODE_NAME) ||
        !lng_bytes_are(token->text, token->length, read->forms->meanings.size.text))
    {
        return TRY_OTHER;
    }
    const LngToken *const own = &read->stream.token[cell[array].token];
    const LngToken *const other = &read->stream.token[cell[size->first].token];
    const LngSpan name = {.text = own->text, .length = own->length};
    const LngSpan again = {.text = other->text, .length = other->length};
    const LngName *const known = read_known(read, name);
    unsigned int byte = 0u;
    if ((lng_span_order(&name, &again) != 0) || known->constant || (known->array != LNG_ARRAY_OWN) || !known->seen ||
        !call_byte(read, value, &byte))
    {
        return TRY_NONE;
    }
    *run = run_new(read, LNG_STATEMENT_CLEAR, known->array_type, name, LNG_NO_NODE);
    read->program->statement[run->first].byte = byte;
    return TRY_MADE;
}

// The expression at the token `at` as a statement: the end of the run, a fill of an array, or a call whose answer
// nothing reads
static int statement_called(LngRead *read, unsigned int *at, LngRun *run)
{
    const unsigned int place = read_place(read, *at);
    unsigned int node = 0u;
    unsigned int value = 0u;
    if (!read_expression(read, at, &node) || !read_mark_is(read, *at, ";"))
    {
        return 0;
    }
    *at += 1u;
    if (call_is(read, node, LNG_WORD_QUIT, 1u))
    {
        if (!value_as(read, place, LNG_TYPE_SIGNED_WORD, read->reader.node[node].first, &value))
        {
            return 0;
        }
        *run = run_new(read, LNG_STATEMENT_QUIT, 0u, s_no_name, value);
        return 1;
    }
    if (call_is(read, node, LNG_WORD_ABORT, 0u))
    {
        *run = run_new(read, LNG_STATEMENT_ABORT, 0u, s_no_name, LNG_NO_NODE);
        return 1;
    }
    if (call_is(read, node, LNG_WORD_CLEAR, 3u))
    {
        const LngTry clears = call_clears(read, node, run);
        if (clears != TRY_OTHER)
        {
            return clears == TRY_MADE;
        }
    }
    if (read->reader.node[node].kind != LNG_NODE_CALL)
    {
        return 0;
    }
    read->maker.alone = 1;
    const int made = value_of(read, place, node, &value);
    read->maker.alone = 0;
    if (made)
    {
        *run = run_new(read, LNG_STATEMENT_ACT, 0u, read->maker.value[value].name, value);
    }
    return made;
}

// the end of a function with its answer or with none, or the end of the main program. `at` stands past the word
static int statement_answered(LngRead *read, unsigned int place, unsigned int *at, LngRun *run)
{
    unsigned int node = 0u;
    unsigned int value = 0u;
    if (read_mark_is(read, *at, ";"))
    {
        *at += 1u;
        *run = run_new(read, LNG_STATEMENT_LEAVE, 0u, s_no_name, LNG_NO_NODE);
        return read->inside && !read->answers;
    }
    if ((read->inside && !read->answers) || !read_expression(read, at, &node) || !read_mark_is(read, *at, ";"))
    {
        return 0;
    }
    *at += 1u;
    // the main program of C ends the run with its answer
    const unsigned int type = read->inside ? read->answer : (unsigned int)LNG_TYPE_SIGNED_WORD;
    if (!value_as(read, place, type, node, &value))
    {
        return 0;
    }
    *run = run_new(read, read->inside ? LNG_STATEMENT_ANSWER : LNG_STATEMENT_QUIT, 0u, s_no_name, value);
    return 1;
}

// the end of a loop, of a turn, of a function or of the run, or a call
static int statement_jumps(LngRead *read, unsigned int *at, LngRun *run)
{
    const LngWord *const word = read->forms->word;
    const unsigned int place = read_place(read, *at);
    const int stop = read_word_is(read, *at, word[LNG_WORD_BREAK].text);
    if (stop || read_word_is(read, *at, word[LNG_WORD_CONTINUE].text))
    {
        if (!read->looping || !read_mark_is(read, *at + 1u, ";"))
        {
            return 0;
        }
        *at += 2u;
        *run = run_new(read, stop ? LNG_STATEMENT_STOP : LNG_STATEMENT_NEXT, 0u, s_no_name, LNG_NO_NODE);
        return 1;
    }
    if (read_word_is(read, *at, word[LNG_WORD_RETURN].text))
    {
        *at += 1u;
        return statement_answered(read, place, at, run);
    }
    return statement_called(read, at, run);
}

// ---- the statements ----

// A statement of C with no block in it. 1 with its statements into `run` and `at` past it
static int statement_simple(LngRead *read, int nested, unsigned int *at, LngRun *run)
{
    const LngPoint point = read_point(read);
    const LngTry form = statement_shared(read, at, run);
    if (form == TRY_MADE)
    {
        return 1;
    }
    read_dropped(read, point);
    if (read->program->questions != point.questions)
    {
        return 0;
    }
    unsigned int typed = *at;
    unsigned int type = 0u;
    const LngMarks marks = marks_read(read, &typed, (1u << LNG_MARK_CONSTANT) | (1u << LNG_MARK_TEMPORARY));
    if (read_type(read, &typed, &type))
    {
        *at = typed;
        return statement_declared(read, nested, &marks, type, at, run);
    }
    if (statement_assigning(read, nested, at, run) == TRY_MADE)
    {
        return 1;
    }
    return (read->program->questions == point.questions) && statement_jumps(read, at, run);
}

void statement_asked(LngRead *read, unsigned int at, LngPoint point)
{
    const unsigned int end = read_statement_end(read, at);
    read_dropped(read, point);
    // a statement that asked for a part of itself asks no more
    if (read->program->questions == point.questions)
    {
        read_asks_words(read, read_place(read, at), at, ((end - at) > WORDS_SHOWN) ? (at + WORDS_SHOWN) : end);
    }
    read->at = (end == at) ? (at + 1u) : end;
    read->at = (read->at > read->stream.tokens) ? read->stream.tokens : read->at;
    // the names that the statement declares cause no question of their own
    const unsigned int tokens = read->stream.tokens;
    read->stream.tokens = end;
    for (unsigned int one = at; one < end; one += 1u)
    {
        unsigned int after = one;
        unsigned int type = 0u;
        LngSpan name;
        if (read_type(read, &after, &type) && read_name(read, after, &name))
        {
            LngName *const known = read_known(read, name);
            known->sure = 1;
            known->seen = 1;
            known->type = known->valued ? known->type : type;
            known->valued = 1;
        }
    }
    read->stream.tokens = tokens;
}

// `run` with a declaration before it of each variable that its blocks declare first
static LngRun run_raised(LngRead *read, int nested, LngRun run)
{
    if (nested || (read->lifts == 0u))
    {
        return run;
    }
    LngRun before = run_none();
    for (unsigned int at = 0u; at < read->lifts; at += 1u)
    {
        const LngLift *const lift = &read->lift[at];
        const LngRun one = run_new(read, LNG_STATEMENT_DECLARE, lift->type, lift->name, LNG_NO_NODE);
        before = run_joined(read, before, run_marked(read, &lift->marks, one));
    }
    read->lifts = 0u;
    return run_joined(read, before, run);
}

static LngRun statement_read(LngRead *read, int nested, unsigned int mends);

// one block more, or the run ended where they pass their bound
static void read_deeper(LngRead *read)
{
    read->depth += 1u;
    if (read->depth > LNG_BLOCKS_MAX)
    {
        lng_refused("a block goes deeper than LNG_BLOCKS_MAX");
    }
}

// a statement with the comment before it and the one that ends its line. A block takes no comment after it
static LngRun statement_noted(LngRead *read, int nested, int block)
{
    const unsigned int start = read->at;
    const int brace = read_mark_is(read, start, "{");
    const LngRun before = notes_before(read, (start < read->stream.tokens) ? read_place(read, start) : 0u);
    LngRun made;
    if (block && brace)
    {
        // a block alone, whose variables end with it
        unsigned char *const saved = scope_saved(read);
        read->at += 1u;
        read_deeper(read);
        const LngRun inner = block_read(read, 1);
        read->depth -= 1u;
        scope_restored(read, saved, SCOPE_SEEN | SCOPE_CONSTANT);
        made = run_new(read, LNG_STATEMENT_BRANCH, 0u, s_no_name, LNG_NO_NODE);
        read->program->statement[made.first].part[LNG_PART_YES] = inner.first;
        made.ends = inner.ends;
        made.stops = inner.stops;
        made = run_raised(read, nested, made);
    }
    else
    {
        made = statement_read(read, nested, 0u);
    }
    if (brace)
    {
        return run_joined(read, before, made);
    }
    const LngRun after = notes_beside(read);
    if ((made.first == LNG_NO_NODE) && (after.first != LNG_NO_NODE))
    {
        read->program->statement[after.first].beside = 0;
    }
    return run_joined(read, before, run_joined(read, made, after));
}

// a statement in a scope of its own, as the part of a branch or of a loop
static LngRun statement_scoped(LngRead *read)
{
    unsigned char *const saved = scope_saved(read);
    const LngRun made = statement_noted(read, 1, 0);
    scope_restored(read, saved, SCOPE_SEEN | SCOPE_CONSTANT);
    return made;
}

// the body of a loop. A variable that only the body gives a value has none after it
static LngRun statement_looped(LngRead *read)
{
    unsigned char *const saved = scope_saved(read);
    const int before = read->looping;
    read->looping = 1;
    const LngRun made = statement_scoped(read);
    read->looping = before;
    scope_restored(read, saved, SCOPE_SURE);
    return made;
}

// 1 where the test `test` is a number that is not 0 against 0, or no test. A loop with it ends by a statement alone
static int test_endless(const LngRead *read, unsigned int test)
{
    if (test == LNG_NO_NODE)
    {
        return 1;
    }
    const LngValue *const value = &read->maker.value[test];
    if ((value->kind != LNG_VALUE_COMPARE) || (value->op != LNG_COMPARE_OTHER))
    {
        return 0;
    }
    const LngValue *const left = &read->maker.value[value->first];
    const LngValue *const right = &read->maker.value[left->next];
    return (left->kind == LNG_VALUE_NUMBER) && (left->number != 0ULL) && (right->kind == LNG_VALUE_NUMBER) &&
           (right->number == 0ULL);
}

// The two blocks of a branch, which stand at the next token. A variable has a value after it where each block that
// reaches its end gives one
static LngRun statement_branched(LngRead *read, unsigned int test)
{
    unsigned char *const before = scope_saved(read);
    const LngRun yes = statement_scoped(read);
    unsigned char *const sure = scope_saved(read);
    LngNames *const names = &read->program->names;
    LngRun no = run_none();
    scope_restored(read, before, SCOPE_SURE);
    if (read_word_is(read, read->at, read->forms->word[LNG_WORD_ELSE].text))
    {
        read->at += 1u;
        no = statement_scoped(read);
    }
    for (unsigned int at = 0u; at < names->names; at += 1u)
    {
        const int given = (sure[at] & SCOPE_SURE) != 0u;
        LngName *const one = &names->name[at];
        one->sure = yes.ends ? one->sure : (no.ends ? given : (one->sure && given));
    }
    platform_cell_released(sure, platform_place_g_program_owner);
    LngRun made = run_new(read, LNG_STATEMENT_BRANCH, 0u, s_no_name, test);
    read->program->statement[made.first].part[LNG_PART_YES] = yes.first;
    read->program->statement[made.first].part[LNG_PART_NO] = no.first;
    made.ends = yes.ends && no.ends;
    made.stops = yes.stops || no.stops;
    return made;
}

// The statements of a part of a `for` from the token `at` to `end`, with a comma between each two. 1 with them into
// `run`
static int for_simples(LngRead *read, unsigned int at, unsigned int end, LngRun *run)
{
    *run = run_none();
    if (at == end)
    {
        return 1;
    }
    for (unsigned int from = at;; from += 1u)
    {
        const unsigned int stop = read_piece(read, from, end, ",");
        // a semicolon stands after each statement, for the time of its read. No other one is there, and so it ends it
        const LngToken saved = read->stream.token[stop];
        const unsigned int tokens = read->stream.tokens;
        unsigned int after = from;
        LngRun one = run_none();
        read->stream.token[stop] =
            (LngToken){.kind = LNG_TOKEN_MARK, .line = read_place(read, from), .text = ";", .length = 1u};
        read->stream.tokens = stop + 1u;
        const int made = statement_simple(read, 1, &after, &one);
        read->stream.token[stop] = saved;
        read->stream.tokens = tokens;
        if (!made)
        {
            return 0;
        }
        *run = run_joined(read, *run, one);
        if (stop == end)
        {
            return 1;
        }
        from = stop;
    }
}

// 1 where an expression stands at the token `at` and ends at `end`, with its last record into `node`
static int for_whole(LngRead *read, unsigned int at, unsigned int end, unsigned int *node)
{
    const unsigned int tokens = read->stream.tokens;
    unsigned int after = at;
    read->stream.tokens = end;
    const int whole = read_expression(read, &after, node) && (after == end);
    read->stream.tokens = tokens;
    return whole;
}

// the first part of a `for`, from the token `at` to `end`. The variables that it declares belong to the loop
static int for_head(LngRead *read, unsigned int at, unsigned int end, LngRun *run)
{
    unsigned int from = at;
    unsigned int type = 0u;
    const LngMarks marks = marks_read(read, &from, (1u << LNG_MARK_CONSTANT) | (1u << LNG_MARK_TEMPORARY));
    if (!read_type(read, &from, &type))
    {
        return for_simples(read, at, end, run);
    }
    if (marks_has(&marks, LNG_MARK_CONSTANT))
    {
        return 0;
    }
    LngRun whole = run_none();
    for (;; from += 1u)
    {
        const unsigned int stop = read_piece(read, from, end, ",");
        LngSpan name;
        LngRun one;
        unsigned int node = 0u;
        unsigned int value = 0u;
        if ((stop < (from + 2u)) || !read_name(read, from, &name) || !read_mark_is(read, from + 1u, "=") ||
            !for_whole(read, from + 2u, stop, &node) || !value_as(read, read_place(read, from), type, node, &value) ||
            !statement_owned(read, read_place(read, from), name, type, value, &one))
        {
            return 0;
        }
        whole = run_joined(read, whole, one);
        if (stop == end)
        {
            *run = run_marked(read, &marks, whole);
            return 1;
        }
        from = stop;
    }
}

// the place of the parenthesis that closes the header of a `for`, whose tokens start at `at`
static unsigned int for_closed(const LngRead *read, unsigned int at)
{
    unsigned int depth = 0u;
    for (unsigned int one = at; one < read->stream.tokens; one += 1u)
    {
        const int closes = read_mark_is(read, one, ")");
        if (closes && (depth == 0u))
        {
            return one;
        }
        depth += read_mark_is(read, one, "(") ? 1u : 0u;
        depth -= closes ? 1u : 0u;
    }
    return read->stream.tokens;
}

// The loop with a header of three parts, whose tokens start at `at`. 0 with no statement read past the header
static int statement_for(LngRead *read, unsigned int at, LngRun *run)
{
    const unsigned int place = read_place(read, read->at);
    const unsigned int end = for_closed(read, at);
    const unsigned int test = read_piece(read, at, end, ";");
    const unsigned int step = (test < end) ? read_piece(read, test + 1u, end, ";") : end;
    unsigned char *const saved = scope_saved(read);
    LngRun first = run_none();
    LngRun last = run_none();
    unsigned int node = 0u;
    unsigned int value = LNG_NO_NODE;
    const int parts =
        (step < end) && (read_piece(read, step + 1u, end, ";") == end) && for_head(read, at, test, &first) &&
        (((test + 1u) == step) || (for_whole(read, test + 1u, step, &node) && value_test(read, place, node, &value))) &&
        for_simples(read, step + 1u, end, &last);
    if (parts)
    {
        read->at = (end < read->stream.tokens) ? (end + 1u) : end;
        const LngRun body = statement_looped(read);
        *run = run_new(read, LNG_STATEMENT_FOR, 0u, s_no_name, value);
        LngStatement *const made = &read->program->statement[run->first];
        made->part[LNG_PART_FIRST] = first.first;
        made->part[LNG_PART_STEP] = last.first;
        made->part[LNG_PART_BODY] = body.first;
        run->ends = test_endless(read, value) && !body.stops;
    }
    scope_restored(read, saved, SCOPE_SEEN | SCOPE_CONSTANT);
    return parts;
}

// The test in parentheses of an `if` or of a `while`, whose tokens start at `at`. 1 with its value and `at` past it
static int statement_tested(LngRead *read, unsigned int *at, unsigned int *test)
{
    const unsigned int place = read_place(read, read->at);
    unsigned int node = 0u;
    if (!read_expression(read, at, &node) || !read_mark_is(read, *at, ")"))
    {
        return 0;
    }
    *at += 1u;
    return value_test(read, place, node, test);
}

// 1 where the statement at the next token takes the form of a defect, which then stands at the next token
static int statement_mended(LngRead *read, LngPoint point)
{
    read_dropped(read, point);
    read->reader.depth = 0u;
    return lng_form_mended(read->forms, &read->reader, &read->stream, &read->at);
}

// a statement with no block in it, or its question
static LngRun statement_plain(LngRead *read, int nested, unsigned int mends)
{
    const LngPoint point = read_point(read);
    LngSpan name;
    LngRun made = run_none();
    // a function that the source does not have can be another name of one of the library
    const int called = read_name(read, read->at, &name) && read_mark_is(read, read->at + 1u, "(") &&
                       (read_known(read, name)->function == LNG_NO_NODE);
    if (called && (mends < MENDS_MAX) && statement_mended(read, point))
    {
        return statement_read(read, nested, mends + 1u);
    }
    unsigned int after = read->at;
    if (statement_simple(read, nested, &after, &made))
    {
        read->at = after;
        return made;
    }
    if ((read->program->questions == point.questions) && (mends < MENDS_MAX) && statement_mended(read, point))
    {
        return statement_read(read, nested, mends + 1u);
    }
    statement_asked(read, read->at, point);
    return run_none();
}

// A statement of C at the next token, after `mends` forms in its place
static LngRun statement_read(LngRead *read, int nested, unsigned int mends)
{
    const LngPoint point = read_point(read);
    const LngWord *const word = read->forms->word;
    const unsigned int start = read->at;
    unsigned int at = start + 2u;
    unsigned int test = LNG_NO_NODE;
    LngRun made = run_none();
    if (read_mark_is(read, start, ";"))
    {
        read->at += 1u;
        return made;
    }
    read_deeper(read);
    const int called = read_mark_is(read, start + 1u, "(");
    if (read_mark_is(read, start, "{"))
    {
        unsigned char *const saved = scope_saved(read);
        read->at += 1u;
        made = block_read(read, 1);
        scope_restored(read, saved, SCOPE_SEEN | SCOPE_CONSTANT);
        made = run_raised(read, nested, made);
    }
    else if (called && read_word_is(read, start, word[LNG_WORD_IF].text))
    {
        if (statement_tested(read, &at, &test))
        {
            read->at = at;
            made = run_raised(read, nested, statement_branched(read, test));
        }
        else
        {
            statement_asked(read, start, point);
        }
    }
    else if (called && read_word_is(read, start, word[LNG_WORD_WHILE].text))
    {
        if (statement_tested(read, &at, &test))
        {
            read->at = at;
            const LngRun body = statement_looped(read);
            made = run_new(read, LNG_STATEMENT_LOOP, 0u, s_no_name, test);
            read->program->statement[made.first].part[LNG_PART_BODY] = body.first;
            made.ends = test_endless(read, test) && !body.stops;
            made = run_raised(read, nested, made);
        }
        else
        {
            statement_asked(read, start, point);
        }
    }
    else if (called && read_word_is(read, start, word[LNG_WORD_FOR].text))
    {
        if (statement_for(read, at, &made))
        {
            made = run_raised(read, nested, made);
        }
        else
        {
            made = run_none();
            statement_asked(read, start, point);
        }
    }
    else
    {
        made = statement_plain(read, nested, mends);
    }
    read->depth -= 1u;
    return made;
}

LngRun block_read(LngRead *read, int nested)
{
    LngRun run = run_none();
    for (;;)
    {
        const unsigned int at = read->at;
        if (at >= read->stream.tokens)
        {
            read_asks(read, 1u, "a block that does not close", s_no_name, "");
            return run;
        }
        // the last statement of the main program
        if (!nested && !read->inside && read_form_is(read, at, &read->forms->end) &&
            read_mark_is(read, at + read->forms->end.tokens, "}"))
        {
            read->at += read->forms->end.tokens;
            continue;
        }
        if (read_mark_is(read, at, "}"))
        {
            const LngSource *const source = &read->program->source;
            const unsigned int place = read_place(read, at);
            while ((read->note < source->comments) &&
                   ((source->comment[read->note].line < place) ||
                    ((source->comment[read->note].line == place) && !source->comment[read->note].closing)))
            {
                run = run_joined(read, run, note_run(read, read->note));
                read->note += 1u;
            }
            read->at += 1u;
            return run;
        }
        run = run_joined(read, run, statement_noted(read, nested, 1));
    }
}
