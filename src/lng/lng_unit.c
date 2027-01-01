// verto - Copyright (C) 2026 Douglas Quigg (dstroy0) <dquigg123@gmail.com>
// SPDX-License-Identifier: AGPL-3.0-or-later OR LicenseRef-Commercial OR LicenseRef-Educational
// lng_unit.c: the reader of a whole source of C: its variables outside the functions, its functions and its main
// program (lng_statement.h)
#include "lng_internal.h"
#include "lng_statement_internal.h"

static const LngSpan s_no_name = {"", 0u};
static const LngMarks s_no_marks = {{0}, 0u};
// the statements that one token or one comment makes at max, and those that a source makes beside them
#define UNIT_STATEMENTS 4u
#define UNIT_SPARE 64u

// ---- the cells of a source ----

// a cell of `count` records of `size` bytes, and one record more. The program of a source lasts past each call but its
// caller's: the persistent tier
static void *unit_cell(unsigned long long count, embed_word size)
{
    return lng_taken(
        platform_cell_taken((count + 1ULL) * size, platform_place_g_program_owner, PLATFORM_TIER_PERSISTENT));
}

// each name among the tokens of `source` after the `names` records of `name`. Their count. A pass with no cell counts
static unsigned int unit_names(const LngSource *source, LngName *name, unsigned int names)
{
    unsigned int count = names;
    for (unsigned int at = 0u; at < source->tokens; at += 1u)
    {
        const LngToken *const token = &source->token[at];
        if (token->kind != LNG_TOKEN_NAME)
        {
            continue;
        }
        if (name != EMBED_NULL)
        {
            name[count] = (LngName){.name = {.text = token->text, .length = token->length}, .function = LNG_NO_NODE};
        }
        count += 1u;
    }
    return count;
}

// each name of the source and of the forms that a mend can write. Their count
static unsigned int unit_names_all(const LngForms *forms, const LngSource *source, LngName *name)
{
    unsigned int count = unit_names(source, name, 0u);
    for (unsigned int at = 0u; at < forms->defects; at += 1u)
    {
        count = unit_names(&forms->defect[at].to, name, count);
    }
    for (unsigned int type = 0u; type < LNG_TYPE_COUNT; type += 1u)
    {
        count = unit_names(&forms->cast[type], name, count);
    }
    return count;
}

// 1 where the library of C has the name. A function of its mathematics has a form for each of two other types, with one
// letter after its name
static int unit_library(const LngForms *forms, LngSpan name)
{
    const LngSpan less = {.text = name.text, .length = name.length - 1u};
    const char last = name.text[less.length];
    return lng_name_listed(forms, name, "library") ||
           (((last == 'f') || (last == 'l')) && lng_name_listed(forms, less, "mathematics"));
}

// 1 where the name ends as the name of an exception of Python does
static int unit_exception(LngSpan name)
{
    static const char *const s_ends[3] = {"Error", "Exception", "Warning"};
    for (unsigned int at = 0u; at < 3u; at += 1u)
    {
        const embed_word length = lng_length(s_ends[at]);
        if ((name.length >= length) && lng_bytes_are(&name.text[name.length - length], length, s_ends[at]))
        {
            return 1;
        }
    }
    return 0;
}

// 1 where the name starts as the headers of C start theirs
static int unit_headed(const LngForms *forms, LngSpan name)
{
    for (unsigned int row = 0u; row < forms->names.rows; row += 1u)
    {
        const char *const start = lng_cell_or_none(&forms->names, row, "name");
        const embed_word length = lng_length(start);
        if ((name.length >= length) && lng_same(lng_cell_or_none(&forms->names, row, "kind"), "start") &&
            lng_bytes_are(name.text, length, start))
        {
            return 1;
        }
    }
    return 0;
}

// what name.tsv has of the name, as bits. A name of a variable starts with a letter in each language
static unsigned char unit_listed(const LngForms *forms, LngSpan name)
{
    static const char s_letters[] = "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ";
    const int letter = EMBED_CALL(cellul.chr, CatenaFinitaCfg, .src = s_letters, .cap = PLATFORM_TEXT_TO_TERMINATOR,
                                  .byte = (embed_u8)name.text[0]) != EMBED_NULL;
    const int fair = letter && !lng_name_listed(forms, name, "reserved") && !unit_headed(forms, name);
    const int given = lng_name_listed(forms, name, "given") || unit_exception(name);
    // three bits fit a byte
    return (unsigned char)((fair ? LISTED_FAIR : 0u) | (given ? LISTED_GIVEN : 0u) |
                           (unit_library(forms, name) ? LISTED_LIBRARY : 0u));
}

// the record of each name, once each, in the order of their bytes
static void unit_names_kept(LngRead *read)
{
    LngNames *const names = &read->program->names;
    const unsigned int all = unit_names_all(read->forms, &read->program->source, EMBED_NULL);
    names->name = (LngName *)unit_cell(all, EMBED_SIZEOF(LngName));
    (void)unit_names_all(read->forms, &read->program->source, names->name);
    lng_sorted(names->name, all, EMBED_SIZEOF(LngName), lng_span_order);
    names->names = 0u;
    for (unsigned int at = 0u; at < all; at += 1u)
    {
        if ((names->names == 0u) || (lng_span_order(&names->name[names->names - 1u], &names->name[at]) != 0))
        {
            names->name[names->names] = names->name[at];
            names->names += 1u;
        }
    }
    read->listed = (unsigned char *)unit_cell(names->names, 1u);
    for (unsigned int at = 0u; at < names->names; at += 1u)
    {
        read->listed[at] = unit_listed(read->forms, names->name[at].name);
    }
}

// the cells of the program and of its reader, each at the count that the source gives it
static void unit_begun(LngRead *read)
{
    LngProgram *const program = read->program;
    const LngSource *const source = &program->source;
    const unsigned long long tokens = source->tokens;
    unit_names_kept(read);
    // A form can have more tokens than its defect. The first places of the stream are the room for that, and one place
    // past its end is that of a semicolon
    const unsigned int spare = (4u * source->tokens) + UNIT_SPARE;
    read->stream.token = (LngToken *)unit_cell(tokens + spare, EMBED_SIZEOF(LngToken));
    read->stream.tokens = spare;
    read->at = spare;
    read->reader = (LngReader){.grammar = &read->forms->grammar, .source = &read->stream};
    read->reader.room = source->tokens + spare;
    read->reader.node = (LngNode *)unit_cell(read->reader.room, EMBED_SIZEOF(LngNode));
    read->maker = (LngMaker){.meanings = &read->forms->meanings,
                             .names = &program->names,
                             .source = &read->stream,
                             .node = read->reader.node,
                             .wraps = read->forms->wraps};
    read->maker.room = (2u * LNG_VALUES_PER_NODE * source->tokens) + UNIT_SPARE;
    read->maker.value = (LngValue *)unit_cell(read->maker.room, EMBED_SIZEOF(LngValue));
    read->room = (UNIT_STATEMENTS * (source->tokens + source->comments)) + UNIT_SPARE;
    program->statement = (LngStatement *)unit_cell(read->room, EMBED_SIZEOF(LngStatement));
    program->value = read->maker.value;
    program->body = (LngBody *)unit_cell(tokens, EMBED_SIZEOF(LngBody));
    program->names.function = (LngFunction *)unit_cell(tokens, EMBED_SIZEOF(LngFunction));
    program->names.parameter = (LngParameter *)unit_cell(tokens, EMBED_SIZEOF(LngParameter));
    read->lift = (LngLift *)unit_cell(tokens + spare, EMBED_SIZEOF(LngLift));
    // the questions grow across the read and last past each call that writes one: the movable tier
    platform_text_begun(&program->asked, LNG_QUESTIONS_MAX, platform_place_g_program_owner, PLATFORM_TIER_MOVABLE);
}

void lng_program_free(LngProgram *program)
{
    platform_text_ended(&program->asked);
    platform_cell_released(program->names.parameter, platform_place_g_program_owner);
    platform_cell_released(program->names.function, platform_place_g_program_owner);
    platform_cell_released(program->names.name, platform_place_g_program_owner);
    platform_cell_released(program->body, platform_place_g_program_owner);
    platform_cell_released(program->statement, platform_place_g_program_owner);
    platform_cell_released(program->value, platform_place_g_program_owner);
    lng_source_free(&program->source);
    *program = (LngProgram){0};
}

// ---- the state of the names ----

// the record of each name in a cell of the temporary tier
static LngName *unit_state_saved(const LngRead *read)
{
    const LngNames *const names = &read->program->names;
    const embed_word bytes = (embed_word)names->names * EMBED_SIZEOF(LngName);
    LngName *const saved = (LngName *)lng_taken(
        platform_cell_taken((unsigned long long)bytes + 1ULL, platform_place_g_program_owner, PLATFORM_TIER_TEMPORARY));
    EMBED_CALL(memor.cpy, MemoriaCfg, .dst = saved, .src = names->name, .bytes = bytes);
    return saved;
}

// The state of the names as `saved` has it, whose cell then goes. The functions stay, and so does what an earlier
// function or the main program holds
static void unit_state_restored(LngRead *read, LngName *saved)
{
    LngNames *const names = &read->program->names;
    for (unsigned int at = 0u; at < names->names; at += 1u)
    {
        LngName *const one = &names->name[at];
        const LngName now = *one;
        *one = saved[at];
        one->function = now.function;
        one->visit = now.visit;
        one->held = now.held;
        one->held_main = now.held_main;
        one->defined = now.defined;
    }
    platform_cell_released(saved, platform_place_g_program_owner);
}

// the state that belongs to one function alone, empty
static void unit_state_begun(LngRead *read)
{
    LngNames *const names = &read->program->names;
    for (unsigned int at = 0u; at < names->names; at += 1u)
    {
        names->name[at].stale = 0;
        names->name[at].bound = 0;
        names->name[at].marks = s_no_marks;
    }
    read->lifts = 0u;
}

// Each name that a statement from `from` on makes a variable or an array, as one that the main program or a function
// holds
static void unit_names_held(LngRead *read, unsigned int from, int main)
{
    for (unsigned int at = from; at < read->statements; at += 1u)
    {
        const LngStatement *const one = &read->program->statement[at];
        if ((one->kind == LNG_STATEMENT_SET) || (one->kind == LNG_STATEMENT_DECLARE) ||
            (one->kind == LNG_STATEMENT_BIND) || (one->kind == LNG_STATEMENT_ARRAY))
        {
            LngName *const known = read_known(read, one->name);
            known->held = known->held || !main;
            known->held_main = known->held_main || main;
        }
    }
}

// ---- the functions ----

// the function `function` as the one that a call of its name reaches. Its place among the functions
static unsigned int unit_entered(LngRead *read, const LngFunction *function)
{
    LngNames *const names = &read->program->names;
    const unsigned int made = names->functions;
    names->function[made] = *function;
    names->functions += 1u;
    read_known(read, function->name)->function = made;
    return made;
}

// The sizes of a parameter from the token `at` on. 0 where one has no reading, or where one past the first is no
// constant. Where `open` is 1, the first size is not there. `runs` is 1 where the first size runs an expression
static int parameter_sizes(LngRead *read, unsigned int *at, int open, LngParameter *parameter, int *runs)
{
    unsigned int sizes = open ? 1u : 0u;
    while (read_mark_is(read, *at, "["))
    {
        unsigned int node = 0u;
        *at += 1u;
        if (!read_expression(read, at, &node) || !read_mark_is(read, *at, "]"))
        {
            return 0;
        }
        *at += 1u;
        const LngNode *const size = &read->reader.node[node];
        const int number = size->kind == LNG_NODE_NUMBER;
        if (sizes >= LNG_SIZES_MAX)
        {
            lng_refused("an array has more than LNG_SIZES_MAX sizes");
        }
        if ((sizes != 0u) && (!number || (size->value == 0ULL)))
        {
            return 0;
        }
        if (sizes == 0u)
        {
            *runs = !number;
            parameter->shape = number ? LNG_SHAPE_SIZED : LNG_SHAPE_POINTER;
            parameter->sized = size->value;
        }
        parameter->size[sizes] = (sizes == 0u) ? 0ULL : size->value;
        sizes += 1u;
    }
    parameter->sizes = sizes;
    return 1;
}

// One parameter at the token `at`. A declaration can leave out a name. 1 with it into `parameter` and `at` past it
static int parameter_read(LngRead *read, unsigned int *at, LngParameter *parameter)
{
    const LngSource *const fixed = &read->forms->fixed;
    int runs = 0;
    int open = 0;
    int star = 0;
    *parameter = (LngParameter){.name = s_no_name};
    parameter->marks = marks_read(read, at, (1u << LNG_MARK_CONSTANT) | (1u << LNG_MARK_TEMPORARY));
    if (!read_type(read, at, &parameter->type))
    {
        return 0;
    }
    if (read_mark_is(read, *at, "(") && read_mark_is(read, *at + 1u, "*") &&
        read_name(read, *at + 2u, &parameter->name) && read_mark_is(read, *at + 3u, ")"))
    {
        *at += 4u;
        open = 1;
    }
    else
    {
        parameter->name = s_no_name;
        if (read_form_is(read, *at, fixed))
        {
            star = 1;
            marks_add(&parameter->marks, LNG_MARK_ADDRESS);
            *at += fixed->tokens;
        }
        else if (read_mark_is(read, *at, "*"))
        {
            star = 1;
            *at += 1u;
        }
        *at += read_name(read, *at, &parameter->name) ? 1u : 0u;
        if (read_mark_is(read, *at, "[") && read_mark_is(read, *at + 1u, "]"))
        {
            parameter->shape = LNG_SHAPE_BARE;
            *at += 2u;
            open = 1;
        }
    }
    // C gives the first size to no one, but it runs its expression at each call (C11 6.9.1 paragraph 10)
    if (!parameter_sizes(read, at, open, parameter, &runs) || runs ||
        ((parameter->shape == LNG_SHAPE_SIZED) && (parameter->sized == 0ULL)) || (star && (parameter->sizes != 0u)))
    {
        return 0;
    }
    parameter->sizes = star ? 1u : parameter->sizes;
    return 1;
}

// The parameters of a function up to the parenthesis that closes them. 1 with them into `function` and `at` past it
static int parameters_read(LngRead *read, unsigned int *at, LngFunction *function)
{
    LngNames *const names = &read->program->names;
    function->first = names->parameters;
    function->parameters = 0u;
    for (;;)
    {
        const unsigned int nothing = read_word_is(read, *at, read->forms->word[LNG_WORD_NOTHING].text) ? 1u : 0u;
        if (read_mark_is(read, *at + nothing, ")"))
        {
            *at += nothing + 1u;
            break;
        }
        if (!parameter_read(read, at, &names->parameter[function->first + function->parameters]))
        {
            return 0;
        }
        function->parameters += 1u;
        *at += 1u;
        if (read_mark_is(read, *at - 1u, ")"))
        {
            break;
        }
        if (!read_mark_is(read, *at - 1u, ","))
        {
            return 0;
        }
    }
    names->parameters += function->parameters;
    return 1;
}

// the questions of the names of the parameters
static void parameters_asked(LngRead *read, unsigned int place, const LngFunction *function)
{
    const LngParameter *const parameter = &read->program->names.parameter[function->first];
    int twice = 0;
    for (unsigned int at = 0u; at < function->parameters; at += 1u)
    {
        if (!read_listed(read, parameter[at].name, LISTED_FAIR))
        {
            read_asks(read, place, "", parameter[at].name, ", which is no name of a variable in each language");
        }
        for (unsigned int other = 0u; other < at; other += 1u)
        {
            twice = twice || (lng_span_order(&parameter[at].name, &parameter[other].name) == 0);
        }
    }
    if (twice)
    {
        read_asks(read, place, "two parameters of ", function->name, " with one name");
    }
    for (unsigned int at = 0u; at < function->parameters; at += 1u)
    {
        const LngName *const known = lng_name_found(&read->program->names, parameter[at].name);
        if ((known != EMBED_NULL) && known->seen)
        {
            read_asks(read, place, "a second ", parameter[at].name, " where the first is in scope");
        }
    }
}

// each parameter as a name in scope. A lookup finds the first of two with one name
static void parameters_known(LngRead *read, const LngFunction *function)
{
    for (unsigned int at = function->parameters; at != 0u; at -= 1u)
    {
        const LngParameter *const one = &read->program->names.parameter[function->first + at - 1u];
        LngName *const known = lng_name_found(&read->program->names, one->name);
        if (known == EMBED_NULL)
        {
            continue;
        }
        known->seen = 1;
        known->constant = known->constant || marks_has(&one->marks, LNG_MARK_CONSTANT);
        if (one->sizes == 0u)
        {
            known->valued = 1;
            known->type = one->type;
            known->sure = 1;
            continue;
        }
        known->array = LNG_ARRAY_PARAMETER;
        known->array_type = one->type;
        known->sizes = one->sizes;
        EMBED_CALL(memor.cpy, MemoriaCfg, .dst = known->size, .src = one->size, .bytes = EMBED_SIZEOF(one->size));
    }
}

// The list from the statement `first` on with a comment at the end of a line only where its statement has a line. A
// simple statement has one, and so does the head of a block. `line` is 1 where one is there
static void unit_settled(LngProgram *program, unsigned int first, int line)
{
    int lined = line;
    for (unsigned int at = first; at != LNG_NO_NODE; at = program->statement[at].next)
    {
        LngStatement *const one = &program->statement[at];
        const int blocks = (one->kind == LNG_STATEMENT_BRANCH) || (one->kind == LNG_STATEMENT_LOOP) ||
                           (one->kind == LNG_STATEMENT_FOR);
        if (one->kind == LNG_STATEMENT_BRANCH)
        {
            unit_settled(program, one->part[LNG_PART_YES], 1);
            unit_settled(program, one->part[LNG_PART_NO], 1);
        }
        else if (blocks)
        {
            unit_settled(program, one->part[LNG_PART_BODY], 1);
        }
        if (one->kind == LNG_STATEMENT_MARKS)
        {
            continue;
        }
        one->beside = one->beside && lined;
        lined = !blocks && (one->kind != LNG_STATEMENT_NOTE);
    }
}

// The body of the function `function` at the next token, read with its parameters alone in scope beside the variables
// outside the functions
static LngRun function_body(LngRead *read, unsigned int place, const LngFunction *function)
{
    const unsigned int from = read->statements;
    parameters_asked(read, place, function);
    LngName *const saved = unit_state_saved(read);
    unit_state_begun(read);
    parameters_known(read, function);
    read->inside = 1;
    read->looping = 0;
    read->answers = function->answers;
    read->answer = function->type;
    const unsigned int questions = read->program->questions;
    const LngRun body = block_read(read, 0);
    const LngRun run = run_joined(read, body, notes_beside(read));
    if (function->answers && !run.ends && (read->program->questions == questions))
    {
        read_asks(read, place, "a path of ", function->name, " that gives no answer");
    }
    read->inside = 0;
    read->answers = 0;
    unit_state_restored(read, saved);
    unit_state_begun(read);
    unit_names_held(read, from, 0);
    for (unsigned int at = 0u; at < function->parameters; at += 1u)
    {
        LngName *const known =
            lng_name_found(&read->program->names, read->program->names.parameter[function->first + at].name);
        if (known != EMBED_NULL)
        {
            known->held = 1;
        }
    }
    unit_settled(read->program, run.first, 1);
    return run;
}

// 1 where the name is that of a statement of the library: the end of the run, or a fill of an array
static int unit_library_word(const LngRead *read, LngSpan name)
{
    const LngWord *const word = read->forms->word;
    return lng_bytes_are(name.text, name.length, word[LNG_WORD_QUIT].text) ||
           lng_bytes_are(name.text, name.length, word[LNG_WORD_ABORT].text) ||
           lng_bytes_are(name.text, name.length, word[LNG_WORD_CLEAR].text);
}

// the function whose body starts at the token `at`, past its brace
static void function_read(LngRead *read, unsigned int place, unsigned int at, LngFunction *function)
{
    LngProgram *const program = read->program;
    if (!read_listed(read, function->name, LISTED_FAIR) || read_listed(read, function->name, LISTED_LIBRARY))
    {
        read_asks(read, place, "", function->name, ", which is no name of a function in each language");
    }
    if (read_known(read, function->name)->defined)
    {
        read_asks(read, place, "a second function ", function->name, "");
    }
    // C does not say which definition a call of an inline function uses where the file has no other one
    const int alone = marks_has(&function->marks, LNG_MARK_COPY) && !marks_has(&function->marks, LNG_MARK_FILE) &&
                      !marks_has(&function->marks, LNG_MARK_GLOBAL);
    if (alone && !read->forms->alone)
    {
        read_asks(read, place, "", function->name, ", an inline function with no definition for the other files");
    }
    if (alone)
    {
        LngMarks marks = s_no_marks;
        marks_add(&marks, LNG_MARK_GLOBAL);
        for (unsigned int mark = 0u; mark < function->marks.count; mark += 1u)
        {
            marks_add(&marks, function->marks.word[mark]);
        }
        function->marks = marks;
    }
    const unsigned int made = unit_entered(read, function);
    read_known(read, function->name)->defined = 1;
    const unsigned int note = read->note;
    while ((read->note < program->source.comments) && (program->source.comment[read->note].line < place))
    {
        read->note += 1u;
    }
    const unsigned int notes = read->note - note;
    read->at = at;
    const LngRun body = function_body(read, place, function);
    program->body[program->bodies] = (LngBody){.function = made, .note = note, .notes = notes, .body = body.first};
    program->bodies += 1u;
}

// ---- the variables outside the functions ----

// 1 where the value needs no run, as C asks of a first value outside a function (C11 6.7.9 paragraph 4)
static int unit_fixed(const LngRead *read, unsigned int value)
{
    const unsigned int runs = (1u << LNG_VALUE_VARIABLE) | (1u << LNG_VALUE_STEP) | (1u << LNG_VALUE_SET) |
                              (1u << LNG_VALUE_CALL) | (1u << LNG_VALUE_ELEMENT) | (1u << LNG_VALUE_ARRAY) |
                              (1u << LNG_VALUE_LENGTH);
    for (unsigned int at = value; at != LNG_NO_NODE; at = read->maker.value[at].next)
    {
        if (value_holds(read, at, runs))
        {
            return 0;
        }
    }
    return 1;
}

// `run` after the other variables outside the functions
static void unit_filed(LngRead *read, LngRun *statics, LngRun run)
{
    *statics = run_joined(read, *statics, run);
}

// The array `name` outside the functions, whose sizes start at the token `at`. It has zeros where C gives it no values,
// and no size and no value needs a run. 1 where it ends at `end`
static int file_array(LngRead *read, const LngMarks *marks, unsigned int type, LngSpan name, unsigned int at,
                      unsigned int end, LngRun *statics)
{
    const unsigned int tokens = read->stream.tokens;
    unsigned int after = at;
    LngRun run;
    read->stream.tokens = end;
    const int whole = array_read(read, marks, type, name, &after, &run) && (after == end);
    read->stream.tokens = tokens;
    if (!whole)
    {
        return 0;
    }
    LngStatement *const statement = read->program->statement;
    const unsigned int array =
        (statement[run.first].kind == LNG_STATEMENT_MARKS) ? statement[run.first].next : run.first;
    if (statement[array].more == LNG_NO_NODE)
    {
        statement[array].more = lng_value_number(&read->maker, type, 0ULL);
    }
    if (!unit_fixed(read, statement[array].value) || !unit_fixed(read, statement[array].more))
    {
        return 0;
    }
    // the statement that gives zeros to a new array has no work here
    statement[array].next = LNG_NO_NODE;
    run.last = array;
    unit_filed(read, statics, run);
    return 1;
}

// the variable `name` outside the functions with the value `value`
static void file_variable(LngRead *read, const LngMarks *marks, unsigned int type, LngSpan name, unsigned int value,
                          LngRun *statics)
{
    name_given(read, 0, name, type, 1, &s_no_marks);
    unit_filed(read, statics, run_marked(read, marks, run_new(read, LNG_STATEMENT_BIND, type, name, value)));
}

// one declarator outside the functions, from the token `at` to `end`. 0 where it has no program
static int file_declarator(LngRead *read, const LngMarks *marks, unsigned int type, unsigned int at, unsigned int end,
                           LngRun *statics)
{
    const unsigned int place = read_place(read, at);
    LngSpan name;
    if ((at >= end) || !read_name(read, at, &name))
    {
        return 0;
    }
    LngName *const known = read_known(read, name);
    // a function before it that has a variable with its name would take this one in its place
    if (known->held || known->held_main)
    {
        read_asks(read, place, "a second ", name, " where another one has its name");
        return 0;
    }
    if (!read_listed(read, name, LISTED_FAIR))
    {
        read_asks(read, place, "", name, ", which is no name of a variable in each language");
        return 0;
    }
    const int bare = (at + 1u) == end;
    if (known->seen)
    {
        // a declaration again of the same variable changes nothing
        if (bare && known->valued && (known->type == type))
        {
            return 1;
        }
        read_asks(read, place, "a second ", name, " where the first is in scope");
        return 0;
    }
    const int global = marks_has(marks, LNG_MARK_GLOBAL);
    unsigned int node = 0u;
    unsigned int value = 0u;
    if (bare || read_mark_is(read, at + 1u, "["))
    {
        if (global || (!bare && !file_array(read, marks, type, name, at + 1u, end, statics)))
        {
            return 0;
        }
        if (bare)
        {
            file_variable(read, marks, type, name, lng_value_number(&read->maker, type, 0ULL), statics);
        }
    }
    else
    {
        const unsigned int tokens = read->stream.tokens;
        unsigned int after = at + 2u;
        read->stream.tokens = end;
        const int whole = read_mark_is(read, at + 1u, "=") && read_expression(read, &after, &node) && (after == end);
        read->stream.tokens = tokens;
        if (!whole || !value_as(read, place, type, node, &value))
        {
            return 0;
        }
        if (!unit_fixed(read, value))
        {
            read_asks(read, place, "a first value of ", name, " that a run would have to find");
            return 0;
        }
        file_variable(read, marks, type, name, value, statics);
    }
    known->constant = known->constant || marks_has(marks, LNG_MARK_CONSTANT);
    return 1;
}

// The variables outside the functions whose declarators start at the token `at`, past their type. 1 with the reader
// past their semicolon. 0 with the state as it was, where the reader asked nothing about them
static int file_variables(LngRead *read, const LngMarks *marks, unsigned int type, unsigned int place, unsigned int at,
                          LngRun *statics)
{
    const LngPoint point = read_point(read);
    const unsigned int note = read->note;
    const LngRun before = *statics;
    unsigned int end = at;
    while ((end < read->stream.tokens) && !read_mark_is(read, end, ";"))
    {
        end += 1u;
    }
    if (end == read->stream.tokens)
    {
        return 0;
    }
    LngName *const saved = unit_state_saved(read);
    unit_filed(read, statics, notes_before(read, place));
    int whole = 1;
    for (unsigned int from = at; whole; from += 1u)
    {
        const unsigned int stop = read_piece(read, from, end, ",");
        whole = file_declarator(read, marks, type, from, stop, statics);
        from = stop;
        if (stop == end)
        {
            break;
        }
    }
    if (whole)
    {
        platform_cell_released(saved, platform_place_g_program_owner);
        read->at = end + 1u;
        unit_filed(read, statics, notes_beside(read));
        return 1;
    }
    if (read->program->questions != point.questions)
    {
        platform_cell_released(saved, platform_place_g_program_owner);
        return 0;
    }
    unit_state_restored(read, saved);
    read->note = note;
    read_dropped(read, point);
    *statics = before;
    if (before.last != LNG_NO_NODE)
    {
        read->program->statement[before.last].next = LNG_NO_NODE;
    }
    return 0;
}

// ---- the source ----

// 1 where the head of the main program stands at the next token, with the reader past its brace
static int unit_head(LngRead *read)
{
    for (unsigned int at = 0u; at < read->forms->heads; at += 1u)
    {
        const LngSource *const head = &read->forms->head[at];
        if (read_form_is(read, read->at, head) && read_mark_is(read, read->at + head->tokens, "{"))
        {
            read->at += head->tokens + 1u;
            return 1;
        }
    }
    return 0;
}

// the main program, whose head started at the line `place`
static LngRun unit_main(LngRead *read, unsigned int place, int second)
{
    const unsigned int from = read->statements;
    unit_state_begun(read);
    LngName *const saved = unit_state_saved(read);
    const LngRun before = notes_before(read, place);
    LngRun run = run_joined(read, before, block_read(read, 0));
    run = run_joined(read, run, notes_beside(read));
    // what follows the main program does not have its variables
    unit_state_restored(read, saved);
    unit_state_begun(read);
    if (second)
    {
        read_asks(read, place, "a second main", s_no_name, "");
        for (unsigned int at = 0u; at < read->program->names.names; at += 1u)
        {
            read->program->names.name[at].held_main = 0;
        }
    }
    unit_names_held(read, from, 1);
    return run;
}

// 1 where a declaration or a definition of a function starts at the next token, with the reader past it. `at` stands
// past the type of its answer, and `function` has its words and that type
static int unit_function(LngRead *read, unsigned int place, unsigned int at, LngFunction *function)
{
    unsigned int after = at + 2u;
    const unsigned int parameters = read->program->names.parameters;
    if (!read_name(read, at, &function->name) || !read_mark_is(read, at + 1u, "(") ||
        !parameters_read(read, &after, function))
    {
        return 0;
    }
    const int declares = read_mark_is(read, after, ";");
    if (lng_bytes_are(function->name.text, function->name.length, read->forms->main.text) ||
        (!declares && !read_mark_is(read, after, "{")))
    {
        read->program->names.parameters = parameters;
        return 0;
    }
    // the words of an earlier declaration hold for the function too
    const unsigned int known = read_known(read, function->name)->function;
    LngMarks marks = (known != LNG_NO_NODE) ? read->program->names.function[known].marks : s_no_marks;
    for (unsigned int mark = 0u; mark < function->marks.count; mark += 1u)
    {
        if (!marks_has(&marks, (LngMark)function->marks.word[mark]))
        {
            marks_add(&marks, function->marks.word[mark]);
        }
    }
    function->marks = marks;
    if (!declares)
    {
        function_read(read, place, after + 1u, function);
        return 1;
    }
    // a declaration of a function of the library changes nothing
    if (!unit_library_word(read, function->name))
    {
        (void)unit_entered(read, function);
    }
    read->at = after + 1u;
    return 1;
}

// the parts of a source from the next token on: its functions, its variables outside them, and its main program
static void unit_parts(LngRead *read)
{
    LngRun statics = run_none();
    LngRun main = run_none();
    int mains = 0;
    while (read->at < read->stream.tokens)
    {
        const unsigned int start = read->at;
        const unsigned int place = read_place(read, start);
        if (read_mark_is(read, start, ";"))
        {
            read->at += 1u;
            continue;
        }
        if (unit_head(read))
        {
            main = unit_main(read, place, mains);
            mains = 1;
            continue;
        }
        const LngPoint point = read_point(read);
        unsigned int at = start;
        const LngMarks marks = marks_read(read, &at,
                                          (1u << LNG_MARK_FILE) | (1u << LNG_MARK_GLOBAL) | (1u << LNG_MARK_COPY) |
                                              (1u << LNG_MARK_CONSTANT));
        LngFunction function = {.marks = marks};
        function.answers = !read_word_is(read, at, read->forms->word[LNG_WORD_NOTHING].text);
        if (!function.answers)
        {
            at += 1u;
        }
        else if (!read_type(read, &at, &function.type))
        {
            statement_asked(read, start, point);
            continue;
        }
        if (unit_function(read, place, at, &function) ||
            (function.answers && file_variables(read, &marks, function.type, place, at, &statics)))
        {
            continue;
        }
        const LngPoint past = {
            .statements = read->statements, .values = read->maker.values, .questions = point.questions};
        statement_asked(read, start, past);
    }
    LngRun last = run_none();
    while (read->note < read->program->source.comments)
    {
        last = run_joined(read, last, notes_before(read, read->program->source.comment[read->note].line + 1u));
    }
    if (mains)
    {
        main = run_joined(read, main, last);
    }
    else if (read->program->questions == 0u)
    {
        read_asks(read, 1u, "a source with no main", s_no_name, "");
    }
    read->program->main = main.first;
    read->program->statics = statics.first;
    unit_settled(read->program, main.first, 0);
    unit_settled(read->program, statics.first, 0);
}

// 1 where a source can start with the line `line`. The spaces in it say nothing
static int unit_line_known(const LngRead *read, const LngToken *line)
{
    PlatformText own;
    PlatformText known;
    int found = 0;
    platform_text_begun(&own, (unsigned long long)line->length + 1ULL, platform_place_g_program_owner,
                        PLATFORM_TIER_TEMPORARY);
    lng_token_put(&own.line, line);
    for (unsigned int at = 0u; !found && (at < read->forms->lines); at += 1u)
    {
        const LngToken *const token = &read->forms->line[at].token[0];
        platform_text_begun(&known, (unsigned long long)token->length + 1ULL, platform_place_g_program_owner,
                            PLATFORM_TIER_TEMPORARY);
        lng_token_put(&known.line, token);
        found = lng_same(platform_text_bytes(&own), platform_text_bytes(&known));
        platform_text_ended(&known);
    }
    platform_text_ended(&own);
    return found;
}

// The lines that start with `#` out of the stream. Each one that no table has is a question
static void unit_lines(LngRead *read)
{
    const LngSource *const source = &read->program->source;
    for (unsigned int at = 0u; at < source->tokens; at += 1u)
    {
        const LngToken *const token = &source->token[at];
        if (token->kind != LNG_TOKEN_LINE)
        {
            read->stream.token[read->stream.tokens] = *token;
            read->stream.tokens += 1u;
            continue;
        }
        // the line stands at the end of the stream while the reader looks at it
        const unsigned int tokens = read->stream.tokens;
        read->stream.token[tokens] = *token;
        read->stream.tokens += 1u;
        if (!unit_line_known(read, token))
        {
            read_asks_words(read, token->line, tokens, tokens + 1u);
        }
        read->stream.tokens = tokens;
    }
}

// The count of the comments at the top of the source. Where a line of `#` starts the code, each comment before it is at
// the top. Else a blank line ends the top
static unsigned int unit_top(const LngSource *source)
{
    const LngComment *const comment = source->comment;
    const int code = source->tokens != 0u;
    const unsigned int line = code ? source->token[0].line : 0u;
    unsigned int front = 0u;
    while ((front < source->comments) && (!code || (comment[front].line < line)))
    {
        front += 1u;
    }
    if (code && (source->token[0].kind == LNG_TOKEN_LINE))
    {
        return front;
    }
    for (unsigned int at = 0u; at < front; at += 1u)
    {
        const int last = (at + 1u) == front;
        if (last ? (code && ((comment[at].last + 1u) < line)) : ((comment[at].last + 1u) < comment[at + 1u].line))
        {
            return at + 1u;
        }
    }
    return 0u;
}

void lng_program_read(const char *path, const LngForms *forms, LngProgram *program)
{
    *program = (LngProgram){.statics = LNG_NO_NODE, .main = LNG_NO_NODE};
    lng_source_read(path, &forms->grammar.signs, &program->source);
    LngRead read = {.forms = forms, .program = program};
    unit_begun(&read);
    unit_lines(&read);
    program->top = unit_top(&program->source);
    read.note = program->top;
    unit_parts(&read);
    platform_cell_released(read.lift, platform_place_g_program_owner);
    platform_cell_released(read.listed, platform_place_g_program_owner);
    platform_cell_released(read.reader.node, platform_place_g_program_owner);
    platform_cell_released(read.stream.token, platform_place_g_program_owner);
}
