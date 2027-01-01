// verto - Copyright (C) 2026 Douglas Quigg (dstroy0) <dquigg123@gmail.com>
// SPDX-License-Identifier: AGPL-3.0-or-later OR LicenseRef-Commercial OR LicenseRef-Educational
// lng_value.c: the maker of the values of C (lng_value.h)
#include "lng_value.h"
#include "lng_internal.h"

static const char *const s_binary[LNG_BINARY_COUNT] = {"add",    "sub",   "mul",    "div", "rem",
                                                       "bitand", "bitor", "bitxor", "shl", "shr"};
static const char *const s_unary[LNG_UNARY_COUNT] = {"neg", "not"};
static const char *const s_compare[LNG_COMPARE_COUNT] = {"lt", "le", "gt", "ge", "eq", "ne"};
// the comparison that holds where the one at its place does not
static const LngCompare s_opposite[LNG_COMPARE_COUNT] = {LNG_COMPARE_MORE_SAME, LNG_COMPARE_MORE,
                                                         LNG_COMPARE_LESS_SAME, LNG_COMPARE_LESS,
                                                         LNG_COMPARE_OTHER,     LNG_COMPARE_SAME};

// What a type is: its places, and 1 where it has a sign. `plain` is the type with as many places and no sign. `rank` is
// its order among the types that C converts to (C11 6.3.1.8)
typedef struct
{
    unsigned int places;
    int sign;
    unsigned int plain;
    unsigned int rank;
} LngTypeFacts;
static const LngTypeFacts s_type[LNG_TYPE_COUNT] = {
    {32u, 0, LNG_TYPE_WORD, 1u},
    {32u, 1, LNG_TYPE_WORD, 0u},
    {64u, 0, LNG_TYPE_WIDE, 3u},
    {64u, 1, LNG_TYPE_WIDE, 2u},
};

// The text of each question before the name and after it. Where a count follows, the third text ends the question
static const char *const s_asks[LNG_ASKS_COUNT][3] = {
    {"", "", ""},
    {"", ", an array where a value belongs", ""},
    {"", ", which is no array here", ""},
    {"a second value of ", ", which is const", ""},
    {"", ", which is another variable in a function of Python with no global", ""},
    {"", ", which has no value on a line before it", ""},
    {"the value of ", " before a step that can wrap", ""},
    {"the function ", "", ""},
    {"", " with ", " arguments"},
    {"", " with ", " indexes"},
    {"an index of ", " on 64 places", ""},
    {"", ", an array of another type", ""},
    {"", " where an array belongs", ""},
    {"the answer of ", ", which gives none", ""},
};

void lng_question_put(VerbaLinea *line, const LngQuestion *question)
{
    const char *const *const text = s_asks[question->asks];
    mmgr_line_put(line, text[0]);
    mmgr_line_put_n(line, question->name.text, question->name.length);
    mmgr_line_put(line, text[1]);
    if (text[2][0] != '\0')
    {
        mmgr_line_decimal(line, question->count, 1u);
        mmgr_line_put(line, text[2]);
    }
}

const char *lng_value_op(LngValueKind kind, unsigned int op)
{
    if ((kind == LNG_VALUE_BINARY) || (kind == LNG_VALUE_STEP))
    {
        return s_binary[op];
    }
    if (kind == LNG_VALUE_UNARY)
    {
        return s_unary[op];
    }
    return (kind == LNG_VALUE_COMPARE) ? s_compare[op] : "";
}

// ---- the order of names ----

// the order of `left_length` bytes at `left` against `right_length` bytes at `right`
static int bytes_order(const char *left, embed_word left_length, const char *right, embed_word right_length)
{
    const embed_word shorter = (left_length < right_length) ? left_length : right_length;
    const embed_iword differs = EMBED_CALL(memor.cmp, MemoriaCfg, .src = left, .other = right, .bytes = shorter);
    if (differs != 0)
    {
        return (differs < 0) ? -1 : 1;
    }
    return (left_length > right_length) - (left_length < right_length);
}

int lng_span_order(const void *left, const void *right)
{
    const LngSpan *const one = (const LngSpan *)left;
    const LngSpan *const other = (const LngSpan *)right;
    return bytes_order(one->text, one->length, other->text, other->length);
}

// the order of the bytes `key` against the word of a mark, for a search
static int meaning_key_order(const void *key, const void *element)
{
    const LngSpan *const span = (const LngSpan *)key;
    const char *const word = ((const LngMeaning *)element)->word.text;
    return bytes_order(span->text, span->length, word, lng_length(word));
}

// the order of two meanings by their words, for a sort
static int meaning_order(const void *left, const void *right)
{
    return lng_text_order(((const LngMeaning *)left)->word.text, ((const LngMeaning *)right)->word.text,
                          PLATFORM_TEXT_TO_TERMINATOR);
}

// ---- what the marks mean ----

// each operator on two values has two marks, and six marks have no operator
_Static_assert(((2u * LNG_BINARY_COUNT) + LNG_COMPARE_COUNT + LNG_UNARY_COUNT + 6u) <= LNG_MEANINGS_MAX,
               "LNG_MEANINGS_MAX holds each mark with a meaning");

// One more mark before the sort: the terminated `word`, with what it means and its operator `op`. It stands before one
// value where `before` is 1, and between two values where it is 0
static void meaning_add(LngMeanings *meanings, const char *word, int before, LngMeans means, unsigned int op)
{
    LngMeaning *const made = &meanings->meaning[meanings->meanings];
    *made = before ? (LngMeaning){.before = (unsigned int)means, .before_op = op}
                   : (LngMeaning){.between = (unsigned int)means, .between_op = op};
    lng_word_set(&made->word, word, lng_length(word));
    meanings->meanings += 1u;
}

// the marks in their order, and each mark once with both its meanings
static void meanings_settled(LngMeanings *meanings)
{
    lng_sorted(meanings->meaning, meanings->meanings, EMBED_SIZEOF(LngMeaning), meaning_order);
    unsigned int retained = 0u;
    for (unsigned int at = 0u; at < meanings->meanings; at += 1u)
    {
        const LngMeaning one = meanings->meaning[at];
        if ((retained != 0u) && lng_same(meanings->meaning[retained - 1u].word.text, one.word.text))
        {
            LngMeaning *const same = &meanings->meaning[retained - 1u];
            // a mark that does nothing in a place has 0 there, and a product is not 0 where both marks do something
            if (((same->between * one.between) + (same->before * one.before)) != 0u)
            {
                lng_refused("a mark has two meanings in one place");
            }
            same->between += one.between;
            same->between_op += one.between_op;
            same->before += one.before;
            same->before_op += one.before_op;
            continue;
        }
        meanings->meaning[retained] = one;
        retained += 1u;
    }
    meanings->meanings = retained;
}

// the word of the row of `chart` that bridges to `bridge`
static const char *meaning_word(const LngTable *chart, const char *bridge)
{
    return lng_source_cell(chart, "transpiler", bridge, "word");
}

// The words of the length of an array, from its form. The form is a word with its value in parentheses, a mark, and the
// same word with an element
static void meaning_length_read(const LngTable *texts, const LngSigns *signs, LngMeanings *meanings)
{
    LngSource form;
    lng_text_read(lng_source_cell(texts, "part", "length", "text"), signs, &form);
    if ((form.tokens < 6u) || (form.token[0].kind != LNG_TOKEN_NAME) || (form.token[4].kind != LNG_TOKEN_MARK))
    {
        lng_refused("the form of a length is no word with a value, a mark, and that word again");
    }
    lng_word_set(&meanings->size, form.token[0].text, form.token[0].length);
    lng_word_set(&meanings->per, form.token[4].text, form.token[4].length);
    lng_source_free(&form);
}

void lng_meanings_read(const char *folder, const char *language, LngMeanings *meanings)
{
    *meanings = (LngMeanings){0};
    LngSigns signs;
    lng_signs_read(folder, language, &signs);
    if (signs.block)
    {
        lng_refused("the maker of values has the rules of C, and the margin makes the blocks of this language");
    }
    LngTable chart = {0};
    lng_source_table_named(folder, language, "_lng.tsv", &chart);
    for (unsigned int op = 0u; op < LNG_BINARY_COUNT; op += 1u)
    {
        meaning_add(meanings, meaning_word(&chart, s_binary[op]), 0, LNG_MEANS_BINARY, op);
        LngWord bridge;
        VerbaLinea line = mmgr_line_over(bridge.text, EMBED_SIZEOF(bridge.text));
        mmgr_line_put(&line, s_binary[op]);
        mmgr_line_put(&line, "_assign");
        lng_word_kept(&line);
        meaning_add(meanings, meaning_word(&chart, bridge.text), 0, LNG_MEANS_CHANGE, op);
    }
    for (unsigned int op = 0u; op < LNG_COMPARE_COUNT; op += 1u)
    {
        meaning_add(meanings, meaning_word(&chart, s_compare[op]), 0, LNG_MEANS_COMPARE, op);
    }
    for (unsigned int op = 0u; op < LNG_UNARY_COUNT; op += 1u)
    {
        meaning_add(meanings, meaning_word(&chart, s_unary[op]), 1, LNG_MEANS_UNARY, op);
    }
    meaning_add(meanings, meaning_word(&chart, "set"), 0, LNG_MEANS_SET, 0u);
    meaning_add(meanings, meaning_word(&chart, "unless"), 1, LNG_MEANS_UNLESS, 0u);
    lng_table_free(&chart);

    LngTable texts = {0};
    lng_source_table_named(folder, language, "_text.tsv", &texts);
    meaning_add(meanings, lng_source_cell(&texts, "part", "both", "text"), 0, LNG_MEANS_BOTH, 0u);
    meaning_add(meanings, lng_source_cell(&texts, "part", "either", "text"), 0, LNG_MEANS_EITHER, 0u);
    meaning_add(meanings, lng_source_cell(&texts, "part", "step_add", "text"), 1, LNG_MEANS_STEP, LNG_BINARY_ADD);
    meaning_add(meanings, lng_source_cell(&texts, "part", "step_sub", "text"), 1, LNG_MEANS_STEP, LNG_BINARY_SUB);
    meaning_length_read(&texts, &signs, meanings);
    lng_table_free(&texts);
    meanings_settled(meanings);
}

// ---- the records of values ----

// one more value of the kind `kind` and the type `type`, with its place
static unsigned int value_new(LngMaker *maker, LngValueKind kind, unsigned int type)
{
    if (maker->values >= maker->room)
    {
        lng_refused("an expression makes more values than its cell holds");
    }
    const unsigned int made = maker->values;
    maker->value[made] =
        (LngValue){.kind = kind, .type = type, .first = LNG_NO_NODE, .next = LNG_NO_NODE, .up = LNG_NO_NODE};
    maker->values += 1u;
    return made;
}

// one more value with the operator `op` over the parts `left` and `right`. `right` is LNG_NO_NODE where it has one part
static unsigned int value_over(LngMaker *maker, LngValueKind kind, unsigned int type, unsigned int op,
                               unsigned int left, unsigned int right)
{
    const unsigned int made = value_new(maker, kind, type);
    LngValue *const over = &maker->value[made];
    over->op = op;
    over->first = left;
    over->parts = 1u;
    maker->value[left].up = made;
    maker->value[left].next = right;
    if (right != LNG_NO_NODE)
    {
        over->parts = 2u;
        maker->value[right].up = made;
        maker->value[right].next = LNG_NO_NODE;
    }
    return made;
}

// one more value with the name `name`
static unsigned int value_named(LngMaker *maker, LngValueKind kind, unsigned int type, LngSpan name)
{
    const unsigned int made = value_new(maker, kind, type);
    maker->value[made].name = name;
    return made;
}

unsigned int lng_value_number(LngMaker *maker, unsigned int type, unsigned long long number)
{
    const unsigned int made = value_new(maker, LNG_VALUE_NUMBER, type);
    maker->value[made].number = number;
    return made;
}

unsigned int lng_value_variable(LngMaker *maker, unsigned int type, LngSpan name)
{
    return value_named(maker, LNG_VALUE_VARIABLE, type, name);
}

unsigned int lng_value_zeros(LngMaker *maker, unsigned int type, unsigned long long count)
{
    const unsigned int made = value_new(maker, LNG_VALUE_ZEROS, type);
    maker->value[made].number = count;
    return made;
}

// one more record with what the value `at` has beside its parts, under the value `up`
static unsigned int value_again(LngMaker *maker, unsigned int at, unsigned int up)
{
    const LngValue one = maker->value[at];
    const unsigned int made = value_new(maker, one.kind, one.type);
    LngValue *const again = &maker->value[made];
    again->op = one.op;
    again->parts = one.parts;
    again->name = one.name;
    again->number = one.number;
    again->up = up;
    return made;
}

unsigned int lng_value_copied(LngMaker *maker, unsigned int at)
{
    const unsigned int root = value_again(maker, at, LNG_NO_NODE);
    unsigned int from = at;
    unsigned int to = root;
    for (;;)
    {
        // each part goes under its value, and the walk goes up where a value has no next one
        if (maker->value[from].first != LNG_NO_NODE)
        {
            from = maker->value[from].first;
            const unsigned int part = value_again(maker, from, to);
            maker->value[to].first = part;
            to = part;
            continue;
        }
        while ((from != at) && (maker->value[from].next == LNG_NO_NODE))
        {
            from = maker->value[from].up;
            to = maker->value[to].up;
        }
        if (from == at)
        {
            return root;
        }
        from = maker->value[from].next;
        const unsigned int part = value_again(maker, from, maker->value[to].up);
        maker->value[to].next = part;
        to = part;
    }
}

// ---- types ----

unsigned int lng_type_places(unsigned int type)
{
    return s_type[type].places;
}

// 1 where the value is 0 or 1 by what it is
static int value_condition(const LngValue *value)
{
    return (value->kind == LNG_VALUE_COMPARE) || (value->kind == LNG_VALUE_UNLESS) || (value->kind == LNG_VALUE_BOTH) ||
           (value->kind == LNG_VALUE_EITHER);
}

unsigned int lng_value_type(const LngValue *value)
{
    return (value->kind == LNG_VALUE_COMPARE) ? (unsigned int)LNG_TYPE_SIGNED_WORD : value->type;
}

// `number` as the type `type` holds it: its low places, with the sign in each place past them
static unsigned long long number_wrapped(unsigned int type, unsigned long long number)
{
    if (s_type[type].places == 64u)
    {
        return number;
    }
    const unsigned long long low = number & 0xffffffffULL;
    // the upper place of the 32 moves to each place past it, and the difference wraps to 64 places by its type
    return s_type[type].sign ? ((low ^ 0x80000000ULL) - 0x80000000ULL) : low;
}

int lng_number_below(const LngValue *value)
{
    return s_type[value->type].sign && ((value->number >> 63u) != 0ULL);
}

// The type of a number with nothing around it. A number below 0 has a sign, and each other one has none. Each has 32
// places where they hold it
static unsigned int number_natural(const LngValue *value)
{
    if (lng_number_below(value))
    {
        return (value->number >= 0xffffffff80000000ULL) ? LNG_TYPE_SIGNED_WORD : LNG_TYPE_SIGNED_WIDE;
    }
    return (value->number <= 0xffffffffULL) ? LNG_TYPE_WORD : LNG_TYPE_WIDE;
}

// The type that C gives two values of an operator (C11 6.3.1.8). The type with more places comes first. Where the
// places are the same, the type with no sign comes first
unsigned int lng_type_common(unsigned int left, unsigned int right)
{
    return (s_type[right].rank <= s_type[left].rank) ? left : right;
}

// The value `at` in the type `type`. A number takes its new type in its own record. A value that goes to a type of as
// many places or more, and back, is itself. A comparison is 0 or 1 in each type, and so only its last cast stays
unsigned int lng_value_cast(LngMaker *maker, unsigned int type, unsigned int at)
{
    LngValue *const value = &maker->value[at];
    if (lng_value_type(value) == type)
    {
        return at;
    }
    if (value->kind == LNG_VALUE_NUMBER)
    {
        value->number = number_wrapped(type, value->number);
        value->type = type;
        return at;
    }
    if (value->kind == LNG_VALUE_CAST)
    {
        const unsigned int inner = value->first;
        const int condition = value_condition(&maker->value[inner]);
        if ((lng_value_type(&maker->value[inner]) == type) &&
            (condition || (s_type[type].places <= s_type[value->type].places)))
        {
            return inner;
        }
        if (condition)
        {
            return value_over(maker, LNG_VALUE_CAST, type, 0u, inner, LNG_NO_NODE);
        }
    }
    return value_over(maker, LNG_VALUE_CAST, type, 0u, at, LNG_NO_NODE);
}

// ---- operators ----

unsigned int lng_value_tested(LngMaker *maker, unsigned int at)
{
    LngValue *const value = &maker->value[at];
    if (value_condition(value))
    {
        return at;
    }
    if (value->kind == LNG_VALUE_NUMBER)
    {
        value->type = number_natural(value);
    }
    const unsigned int type = value->type;
    const unsigned int zero = lng_value_number(maker, type, 0ULL);
    return value_over(maker, LNG_VALUE_COMPARE, type, LNG_COMPARE_OTHER, at, zero);
}

// 1 where the value `at` is a comparison, and then with its opposite in its place
static int value_turned(LngMaker *maker, unsigned int at)
{
    LngValue *const value = &maker->value[at];
    if (value->kind != LNG_VALUE_COMPARE)
    {
        return 0;
    }
    value->op = (unsigned int)s_opposite[value->op];
    return 1;
}

// the operator `op` on two values of the type `type`, whose answer can wrap where the author says so
static unsigned int value_binary(LngMaker *maker, unsigned int op, unsigned int type, unsigned int left,
                                 unsigned int right)
{
    const int wraps = maker->wraps && s_type[type].sign &&
                      ((op == LNG_BINARY_ADD) || (op == LNG_BINARY_SUB) || (op == LNG_BINARY_MUL));
    if (!wraps)
    {
        return value_over(maker, LNG_VALUE_BINARY, type, op, left, right);
    }
    // the low places of the operator on two values with no sign
    const unsigned int plain = s_type[type].plain;
    const unsigned int one = lng_value_cast(maker, plain, left);
    const unsigned int other = lng_value_cast(maker, plain, right);
    const unsigned int made = value_over(maker, LNG_VALUE_BINARY, plain, op, one, other);
    return value_over(maker, LNG_VALUE_CAST, type, 0u, made, LNG_NO_NODE);
}

// The count of a shift that is below 0 is a word past the places of each type, and neither has a value
void lng_value_counted(LngMaker *maker, unsigned int at)
{
    LngValue *const count = &maker->value[at];
    if (count->kind == LNG_VALUE_NUMBER)
    {
        const unsigned int type = lng_number_below(count) ? LNG_TYPE_WORD : number_natural(count);
        count->number = number_wrapped(type, count->number);
        count->type = type;
    }
}

// a shift has the type of its left side, and each other operator has the common type of its two sides
unsigned int lng_value_joined(LngMaker *maker, unsigned int op, unsigned int left, unsigned int right)
{
    const unsigned int left_type = lng_value_type(&maker->value[left]);
    if ((op == LNG_BINARY_LEFT) || (op == LNG_BINARY_RIGHT))
    {
        lng_value_counted(maker, right);
        return value_over(maker, LNG_VALUE_BINARY, left_type, op, left, right);
    }
    const unsigned int type = lng_type_common(left_type, lng_value_type(&maker->value[right]));
    const unsigned int one = lng_value_cast(maker, type, left);
    const unsigned int other = lng_value_cast(maker, type, right);
    return value_binary(maker, op, type, one, other);
}

// the comparison `op` of two values in their common type
static unsigned int value_compared(LngMaker *maker, unsigned int op, unsigned int left, unsigned int right)
{
    const unsigned int type =
        lng_type_common(lng_value_type(&maker->value[left]), lng_value_type(&maker->value[right]));
    const unsigned int one = lng_value_cast(maker, type, left);
    const unsigned int other = lng_value_cast(maker, type, right);
    return value_over(maker, LNG_VALUE_COMPARE, type, op, one, other);
}

// The operator `op` on one value. A minus before a number of the source is a part of the number
static unsigned int value_unary(LngMaker *maker, unsigned int op, unsigned int at)
{
    LngValue *const value = &maker->value[at];
    const unsigned int type = lng_value_type(value);
    const int negative = op == LNG_UNARY_NEGATIVE;
    if (negative && (value->kind == LNG_VALUE_NUMBER))
    {
        if (s_type[type].sign && !lng_number_below(value))
        {
            value->number = 0ULL - value->number;
            return at;
        }
        return value_over(maker, LNG_VALUE_UNARY, type, op, at, LNG_NO_NODE);
    }
    if (negative && maker->wraps && s_type[type].sign)
    {
        const unsigned int plain = s_type[type].plain;
        const unsigned int one = lng_value_cast(maker, plain, at);
        const unsigned int made = value_over(maker, LNG_VALUE_UNARY, plain, op, one, LNG_NO_NODE);
        return value_over(maker, LNG_VALUE_CAST, type, 0u, made, LNG_NO_NODE);
    }
    return value_over(maker, LNG_VALUE_UNARY, type, op, at, LNG_NO_NODE);
}

// the value `at` given to the variable `name` of the type `type`, as a value
static unsigned int value_set(LngMaker *maker, unsigned int type, LngSpan name, unsigned int at)
{
    const unsigned int given = lng_value_cast(maker, type, at);
    const unsigned int made = value_over(maker, LNG_VALUE_SET, type, 0u, given, LNG_NO_NODE);
    maker->value[made].name = name;
    return made;
}

// ---- the walk ----

// What the walk holds of a record of the expression. `up` is the record that has it, and `place` is its place among the
// parts there. `function` is that of a call, and `made` is its value
typedef struct
{
    unsigned int up;
    unsigned int place;
    unsigned int function;
    unsigned int made;
} LngStep;

// how a record ends its turn: it has a question, its parts come first, or its value is there
typedef enum
{
    TURN_ASKS = 0,
    TURN_PARTS,
    TURN_MADE
} LngTurn;

// the question `asks` about `name`, with a count
static LngTurn maker_asks(LngMaker *maker, LngAsks asks, LngSpan name, unsigned int count)
{
    maker->question = (LngQuestion){.asks = asks, .name = name, .count = count};
    return TURN_ASKS;
}

// the end of an expression that the tables do not hold
static LngTurn maker_unheld(LngMaker *maker)
{
    return maker_asks(maker, LNG_ASKS_NOTHING, (LngSpan){.text = "", .length = 0u}, 0u);
}

// the bytes of the token of the record `node`
static LngSpan node_span(const LngMaker *maker, const LngNode *node)
{
    const LngToken *const token = &maker->source->token[node->token];
    return (LngSpan){.text = token->text, .length = token->length};
}

LngName *lng_name_found(const LngNames *names, LngSpan name)
{
    return (LngName *)platform_sorted_found(&name, names->name, names->names, EMBED_SIZEOF(LngName), lng_span_order);
}

// what the names have for the array `name` where it is in scope, or EMBED_NULL
static const LngName *array_found(const LngMaker *maker, LngSpan name)
{
    const LngName *const known = lng_name_found(maker->names, name);
    return ((known != EMBED_NULL) && (known->array != LNG_ARRAY_NONE) && known->seen) ? known : EMBED_NULL;
}

LngMeaning lng_mark_meaning(const LngMeanings *meanings, LngSpan mark)
{
    const LngMeaning *const known = (const LngMeaning *)platform_sorted_found(
        &mark, meanings->meaning, meanings->meanings, EMBED_SIZEOF(LngMeaning), meaning_key_order);
    return (known != EMBED_NULL) ? *known : (LngMeaning){0};
}

// what the mark of the record `node` means, or zeros where no row has it
static LngMeaning node_meaning(const LngMaker *maker, const LngNode *node)
{
    return lng_mark_meaning(maker->meanings, node_span(maker, node));
}

// the type of the variable `name`, which an expression changes, into `type`. TURN_MADE, or its question
static LngTurn name_changes(LngMaker *maker, LngSpan name, unsigned int *type)
{
    const LngName *const known = lng_name_found(maker->names, name);
    if ((known != EMBED_NULL) && known->constant)
    {
        return maker_asks(maker, LNG_ASKS_CONSTANT, name, 0u);
    }
    if ((known != EMBED_NULL) && known->foreign)
    {
        return maker_asks(maker, LNG_ASKS_FOREIGN, name, 0u);
    }
    if (array_found(maker, name) != EMBED_NULL)
    {
        return maker_asks(maker, LNG_ASKS_ARRAY_AS_VALUE, name, 0u);
    }
    if ((known == EMBED_NULL) || !known->valued)
    {
        return maker_asks(maker, LNG_ASKS_NO_VALUE, name, 0u);
    }
    *type = known->type;
    return TURN_MADE;
}

// 1 where the record `node` is the word of a length with one part of the kind `kind`
static int length_side(const LngMaker *maker, const LngNode *node, LngNodeKind kind)
{
    const LngSpan word = node_span(maker, node);
    const char *const size = maker->meanings->size.text;
    return (node->kind == LNG_NODE_CALL) && (node->parts == 1u) && (maker->node[node->first].kind == kind) &&
           (bytes_order(word.text, word.length, size, lng_length(size)) == 0);
}

// 1 where the record `node` is the length of an array: its size through the size of one of its elements
static int length_is(const LngMaker *maker, const LngNode *node)
{
    const LngSpan mark = node_span(maker, node);
    const char *const per = maker->meanings->per.text;
    const LngNode *const whole = &maker->node[node->first];
    const LngNode *const element = &maker->node[whole->next];
    return (bytes_order(mark.text, mark.length, per, lng_length(per)) == 0) &&
           length_side(maker, whole, LNG_NODE_NAME) && length_side(maker, element, LNG_NODE_ELEMENT) &&
           (maker->node[element->first].parts == 1u);
}

// the length of an array at the record `node`. The size of an argument is that of a pointer, and so it has no length
static LngTurn length_made(LngMaker *maker, const LngNode *node, unsigned int *made)
{
    const LngNode *const whole = &maker->node[node->first];
    const LngSpan name = node_span(maker, &maker->node[whole->first]);
    const LngSpan other = node_span(maker, &maker->node[maker->node[whole->next].first]);
    const LngName *const held = array_found(maker, name);
    if (held == EMBED_NULL)
    {
        return maker_asks(maker, LNG_ASKS_NO_ARRAY, name, 0u);
    }
    if ((lng_span_order(&name, &other) != 0) || (held->array == LNG_ARRAY_PARAMETER))
    {
        return maker_unheld(maker);
    }
    *made = value_named(maker, LNG_VALUE_LENGTH, LNG_TYPE_WORD, name);
    return TURN_MADE;
}

// The record `node` as the array of the parameter `wanted`. It must be the name of an array with the same type, and
// with the same sizes past the first
static LngTurn argument_array(LngMaker *maker, const LngNode *node, const LngParameter *wanted, unsigned int *made)
{
    if (node->kind != LNG_NODE_NAME)
    {
        return maker_unheld(maker);
    }
    const LngSpan name = node_span(maker, node);
    const LngName *const held = array_found(maker, name);
    if (held == EMBED_NULL)
    {
        return maker_asks(maker, LNG_ASKS_VALUE_AS_ARRAY, name, 0u);
    }
    int same = (held->array_type == wanted->type) && (held->sizes == wanted->sizes);
    for (unsigned int at = 1u; same && (at < held->sizes); at += 1u)
    {
        same = held->size[at] == wanted->size[at];
    }
    if (!same)
    {
        return maker_asks(maker, LNG_ASKS_ARRAY_TYPE, name, 0u);
    }
    *made = value_named(maker, LNG_VALUE_ARRAY, held->array_type, name);
    return TURN_MADE;
}

// the turn of a name: its value, or the variable of the assignment that has it on its left
static LngTurn name_made(LngMaker *maker, const LngNode *node, unsigned int *made)
{
    const LngSpan name = node_span(maker, node);
    const LngName *const known = lng_name_found(maker->names, name);
    if (array_found(maker, name) != EMBED_NULL)
    {
        return maker_asks(maker, LNG_ASKS_ARRAY_AS_VALUE, name, 0u);
    }
    // a name with no value on a line before it has the type word here
    const unsigned int type = ((known != EMBED_NULL) && known->valued) ? known->type : LNG_TYPE_WORD;
    *made = value_named(maker, LNG_VALUE_VARIABLE, type, name);
    return TURN_MADE;
}

// the turn of a step of 1 after a variable, which gives the value before the step
static LngTurn step_after(LngMaker *maker, const LngNode *node, unsigned int *made)
{
    const LngNode *const variable = &maker->node[node->first];
    if (variable->kind != LNG_NODE_NAME)
    {
        return maker_unheld(maker);
    }
    const LngSpan name = node_span(maker, variable);
    unsigned int type = 0u;
    if (name_changes(maker, name, &type) == TURN_ASKS)
    {
        return TURN_ASKS;
    }
    if (maker->wraps && s_type[type].sign)
    {
        return maker_asks(maker, LNG_ASKS_STEP_WRAPS, name, 0u);
    }
    *made = value_named(maker, LNG_VALUE_STEP, type, name);
    // the reader gives a step its operator as a type: 0 adds, and 1 takes away
    maker->value[*made].op = (node->type == 0u) ? LNG_BINARY_ADD : LNG_BINARY_SUB;
    return TURN_MADE;
}

// the turn of a step of 1 before a variable, which gives the value after the step
static LngTurn step_before(LngMaker *maker, const LngNode *node, unsigned int op, unsigned int *made)
{
    const LngNode *const variable = &maker->node[node->first];
    if (variable->kind != LNG_NODE_NAME)
    {
        return maker_unheld(maker);
    }
    const LngSpan name = node_span(maker, variable);
    unsigned int type = 0u;
    if (name_changes(maker, name, &type) == TURN_ASKS)
    {
        return TURN_ASKS;
    }
    const unsigned int before = value_named(maker, LNG_VALUE_VARIABLE, type, name);
    const unsigned int one = lng_value_number(maker, LNG_TYPE_SIGNED_WORD, 1ULL);
    *made = value_set(maker, type, name, lng_value_joined(maker, op, before, one));
    return TURN_MADE;
}

// the turn of a call before its arguments: its function is there, with as many parameters
static LngTurn call_begun(LngMaker *maker, const LngNode *node, LngStep *step)
{
    const LngSpan name = node_span(maker, node);
    const LngName *const word = lng_name_found(maker->names, name);
    if ((word == EMBED_NULL) || (word->function == LNG_NO_NODE))
    {
        return maker_asks(maker, LNG_ASKS_FUNCTION, name, 0u);
    }
    const LngFunction *const known = &maker->names->function[word->function];
    if (known->parameters != node->parts)
    {
        return maker_asks(maker, LNG_ASKS_ARGUMENTS, name, node->parts);
    }
    step->function = word->function;
    return TURN_PARTS;
}

// the parameter that the record `node` is the argument of, or EMBED_NULL
static const LngParameter *step_parameter(const LngMaker *maker, const LngStep *step, unsigned int node)
{
    const unsigned int up = step[node].up;
    if ((up == LNG_NO_NODE) || (maker->node[up].kind != LNG_NODE_CALL))
    {
        return EMBED_NULL;
    }
    return &maker->names->parameter[maker->names->function[step[up].function].first + step[node].place];
}

// The turn of the record `node` before its parts. Each question that does not wait for a part comes here
static LngTurn node_begun(LngMaker *maker, LngStep *step, unsigned int node)
{
    const LngNode *const one = &maker->node[node];
    unsigned int *const made = &step[node].made;
    const LngParameter *const wanted = step_parameter(maker, step, node);
    if ((wanted != EMBED_NULL) && (wanted->sizes != 0u))
    {
        return argument_array(maker, one, wanted, made);
    }
    switch (one->kind)
    {
    case LNG_NODE_NAME:
        return name_made(maker, one, made);
    case LNG_NODE_NUMBER:
        *made = lng_value_number(maker, one->type, one->value);
        return TURN_MADE;
    case LNG_NODE_STEP:
        return step_after(maker, one, made);
    case LNG_NODE_ELEMENT: {
        const LngSpan name = node_span(maker, one);
        return (array_found(maker, name) != EMBED_NULL) ? TURN_PARTS : maker_asks(maker, LNG_ASKS_NO_ARRAY, name, 0u);
    }
    case LNG_NODE_UNARY: {
        const LngMeaning meaning = node_meaning(maker, one);
        return (meaning.before == LNG_MEANS_STEP) ? step_before(maker, one, meaning.before_op, made) : TURN_PARTS;
    }
    case LNG_NODE_BINARY:
        return length_is(maker, one) ? length_made(maker, one, made) : TURN_PARTS;
    case LNG_NODE_ASSIGN: {
        const LngNode *const variable = &maker->node[one->first];
        unsigned int type = 0u;
        if (variable->kind != LNG_NODE_NAME)
        {
            return maker_unheld(maker);
        }
        return (name_changes(maker, node_span(maker, variable), &type) == TURN_ASKS) ? TURN_ASKS : TURN_PARTS;
    }
    case LNG_NODE_CALL:
        return call_begun(maker, one, &step[node]);
    default:
        return TURN_PARTS;
    }
}

// The element of the array of the record `node` at its indexes, one for each size. No index has a sign. One of C that
// is below 0 thus lies past its size, where C gives no value
static LngTurn element_ended(LngMaker *maker, const LngStep *step, const LngNode *node, unsigned int made)
{
    const LngSpan name = node_span(maker, node);
    const LngName *const held = array_found(maker, name);
    if (held->sizes != node->parts)
    {
        return maker_asks(maker, LNG_ASKS_INDEXES, name, node->parts);
    }
    for (unsigned int at = node->first; at != LNG_NO_NODE; at = maker->node[at].next)
    {
        if (s_type[lng_value_type(&maker->value[step[at].made])].places == 64u)
        {
            return maker_asks(maker, LNG_ASKS_WIDE_INDEX, name, 0u);
        }
    }
    maker->value[made].type = held->array_type;
    return TURN_MADE;
}

// The parts of the record `node` as the parts of the value `made`, each in the type of its place. An index is a word,
// and an argument has the type of its parameter
static void parts_linked(LngMaker *maker, const LngStep *step, unsigned int node, unsigned int made)
{
    unsigned int last = LNG_NO_NODE;
    for (unsigned int at = maker->node[node].first; at != LNG_NO_NODE; at = maker->node[at].next)
    {
        const LngParameter *const wanted = step_parameter(maker, step, at);
        const unsigned int type = (wanted != EMBED_NULL) ? wanted->type : LNG_TYPE_WORD;
        const unsigned int part = lng_value_cast(maker, type, step[at].made);
        maker->value[part].up = made;
        maker->value[part].next = LNG_NO_NODE;
        if (last == LNG_NO_NODE)
        {
            maker->value[made].first = part;
        }
        else
        {
            maker->value[last].next = part;
        }
        last = part;
        maker->value[made].parts += 1u;
    }
}

// the turn of an element or of a call after its parts
static LngTurn list_ended(LngMaker *maker, LngStep *step, unsigned int node)
{
    const LngNode *const one = &maker->node[node];
    const LngSpan name = node_span(maker, one);
    const int call = one->kind == LNG_NODE_CALL;
    const unsigned int made = value_named(maker, call ? LNG_VALUE_CALL : LNG_VALUE_ELEMENT, LNG_TYPE_WORD, name);
    if (!call && (element_ended(maker, step, one, made) == TURN_ASKS))
    {
        return TURN_ASKS;
    }
    if (call)
    {
        const LngFunction *const known = &maker->names->function[step[node].function];
        // a statement can call a function with no answer, since nothing reads the value there
        if (!known->answers && !(maker->alone && (step[node].up == LNG_NO_NODE)))
        {
            return maker_asks(maker, LNG_ASKS_NO_ANSWER, name, 0u);
        }
        maker->value[made].type = known->type;
    }
    parts_linked(maker, step, node, made);
    step[node].made = made;
    return TURN_MADE;
}

// the turn of a mark between two values after both of them
static LngTurn between_ended(LngMaker *maker, const LngNode *node, unsigned int left, unsigned int right,
                             unsigned int *made)
{
    const LngMeaning meaning = node_meaning(maker, node);
    const LngValue *const variable = &maker->value[left];
    switch (meaning.between)
    {
    case LNG_MEANS_BINARY:
        *made = lng_value_joined(maker, meaning.between_op, left, right);
        return TURN_MADE;
    case LNG_MEANS_COMPARE:
        *made = value_compared(maker, meaning.between_op, left, right);
        return TURN_MADE;
    case LNG_MEANS_BOTH:
    case LNG_MEANS_EITHER: {
        const LngValueKind kind = (meaning.between == LNG_MEANS_BOTH) ? LNG_VALUE_BOTH : LNG_VALUE_EITHER;
        const unsigned int one = lng_value_tested(maker, left);
        const unsigned int other = lng_value_tested(maker, right);
        *made = value_over(maker, kind, LNG_TYPE_SIGNED_WORD, 0u, one, other);
        return TURN_MADE;
    }
    case LNG_MEANS_SET:
        *made = value_set(maker, variable->type, variable->name, right);
        return TURN_MADE;
    case LNG_MEANS_CHANGE:
        *made =
            value_set(maker, variable->type, variable->name, lng_value_joined(maker, meaning.between_op, left, right));
        return TURN_MADE;
    default:
        return maker_unheld(maker);
    }
}

// the turn of a mark before a value after that value
static LngTurn before_ended(LngMaker *maker, const LngNode *node, unsigned int at, unsigned int *made)
{
    const LngMeaning meaning = node_meaning(maker, node);
    if (meaning.before == LNG_MEANS_UNARY)
    {
        *made = value_unary(maker, meaning.before_op, at);
        return TURN_MADE;
    }
    if (meaning.before == LNG_MEANS_UNLESS)
    {
        *made = value_turned(maker, at)
                    ? at
                    : value_over(maker, LNG_VALUE_UNLESS, LNG_TYPE_SIGNED_WORD, 0u, at, LNG_NO_NODE);
        return TURN_MADE;
    }
    return maker_unheld(maker);
}

// the turn of a choice after its test and its two values, which take their common type
static unsigned int pick_ended(LngMaker *maker, unsigned int test, unsigned int yes, unsigned int no)
{
    const unsigned int tested = lng_value_tested(maker, test);
    const unsigned int type = lng_type_common(lng_value_type(&maker->value[yes]), lng_value_type(&maker->value[no]));
    const unsigned int one = lng_value_cast(maker, type, yes);
    const unsigned int other = lng_value_cast(maker, type, no);
    const unsigned int made = value_over(maker, LNG_VALUE_PICK, type, 0u, tested, one);
    maker->value[one].next = other;
    maker->value[other].up = made;
    maker->value[other].next = LNG_NO_NODE;
    maker->value[made].parts = 3u;
    return made;
}

// the turn of the record `node` after its parts
static LngTurn node_ended(LngMaker *maker, LngStep *step, unsigned int node)
{
    const LngNode *const one = &maker->node[node];
    unsigned int *const made = &step[node].made;
    if ((one->kind == LNG_NODE_CALL) || (one->kind == LNG_NODE_ELEMENT))
    {
        return list_ended(maker, step, node);
    }
    const unsigned int first = step[one->first].made;
    if (one->kind == LNG_NODE_CAST)
    {
        *made = lng_value_cast(maker, one->type, first);
        return TURN_MADE;
    }
    if (one->kind == LNG_NODE_UNARY)
    {
        return before_ended(maker, one, first, made);
    }
    const unsigned int second = maker->node[one->first].next;
    if (one->kind == LNG_NODE_PICK)
    {
        *made = pick_ended(maker, first, step[second].made, step[maker->node[second].next].made);
        return TURN_MADE;
    }
    return between_ended(maker, one, first, step[second].made, made);
}

// the record that has each record of the expression up to `node`, and the place of each one there
static void steps_linked(const LngNode *node, LngStep *step, unsigned int last)
{
    for (unsigned int at = 0u; at <= last; at += 1u)
    {
        step[at].up = LNG_NO_NODE;
    }
    for (unsigned int at = 0u; at <= last; at += 1u)
    {
        unsigned int place = 0u;
        for (unsigned int part = node[at].first; part != LNG_NO_NODE; part = node[part].next)
        {
            step[part].up = at;
            step[part].place = place;
            place += 1u;
        }
    }
}

// Each record from `node` down takes its turn before its parts, and each one with parts takes another turn after them.
// The first question ends the walk
static LngTurn steps_walked(LngMaker *maker, LngStep *step, unsigned int node)
{
    unsigned int at = node;
    LngTurn turn = node_begun(maker, step, at);
    while (turn != TURN_ASKS)
    {
        if ((turn == TURN_PARTS) && (maker->node[at].first != LNG_NO_NODE))
        {
            at = maker->node[at].first;
            turn = node_begun(maker, step, at);
        }
        else if (turn == TURN_PARTS)
        {
            // a call with no argument
            turn = node_ended(maker, step, at);
        }
        else if (at == node)
        {
            return TURN_MADE;
        }
        else if (maker->node[at].next != LNG_NO_NODE)
        {
            at = maker->node[at].next;
            turn = node_begun(maker, step, at);
        }
        else
        {
            at = step[at].up;
            turn = node_ended(maker, step, at);
        }
    }
    return TURN_ASKS;
}

int lng_value_made(LngMaker *maker, unsigned int node, unsigned int *value)
{
    // the records of the parts stand before the last one, and so its place bounds their count
    LngStep *const step =
        (LngStep *)lng_taken(platform_cell_taken(((unsigned long long)node + 1ULL) * EMBED_SIZEOF(LngStep),
                                                 platform_place_g_program_owner, PLATFORM_TIER_TEMPORARY));
    steps_linked(maker->node, step, node);
    const LngTurn turn = steps_walked(maker, step, node);
    *value = step[node].made;
    platform_cell_released(step, platform_place_g_program_owner);
    return turn == TURN_MADE;
}
