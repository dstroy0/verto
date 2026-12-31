// verto - Copyright (C) 2026 Douglas Quigg (dstroy0) <dquigg123@gmail.com>
// SPDX-License-Identifier: AGPL-3.0-or-later OR LicenseRef-Commercial OR LicenseRef-Educational
// lng_expression.c: the reader of expressions (lng_expression.h)
#include "lng_expression.h"
#include "lng_internal.h"

// what a word can mean to the reader. One word can have more than one role
#define ROLE_LEVEL (1u << 0u)       // A mark or a word between two values.
#define ROLE_PREFIX (1u << 1u)      // A mark before one value.
#define ROLE_PREFIX_NAME (1u << 2u) // A word before one value, which takes a whole comparison.
#define ROLE_ASSIGN (1u << 3u)      // An assignment.
#define ROLE_STEP (1u << 4u)        // A step of 1 after a value.
#define ROLE_SUFFIX (1u << 5u)      // The end of a number, which says its type.
#define ROLE_CLASS (1u << 6u)       // The class of a chain.
#define ROLE_SIZE (1u << 7u)        // The call that gives a value with no sign.
#define ROLE_AS_INT (1u << 8u)      // The call that gives a comparison as a number.
#define ROLE_NO_VALUE (1u << 9u)    // A name that starts no value.

static const char *const s_types[LNG_TYPE_COUNT] = {"word", "signed_word", "wide", "signed_wide"};

const char *lng_type_name(unsigned int type)
{
    return s_types[type];
}

// ---- the grammar ----

// one word of the reader before the sort. `word` gets the role, and the words of `text` stand with a space between them
static void grammar_role_add(LngGrammar *grammar, const char *word, embed_word length, unsigned int role,
                             unsigned int level, unsigned int type)
{
    if (grammar->roles >= LNG_ROLES_MAX)
    {
        lng_refused("the tables have more than LNG_ROLES_MAX words for the reader of expressions");
    }
    LngRole *const made = &grammar->role[grammar->roles];
    *made = (LngRole){.roles = role, .level = level, .type = type};
    lng_word_set(&made->word, word, length);
    grammar->roles += 1u;
}

// each word of `text` with the role `role`. A text that the table does not have is empty, and it has no word
static void grammar_roles_add(LngGrammar *grammar, const char *text, unsigned int role, unsigned int type)
{
    const char *at = text;
    while (at[0] != '\0')
    {
        const embed_word length =
            EMBED_CALL(cellul.span_not, CatenaFinitaCfg, .src = at, .cap = PLATFORM_TEXT_TO_TERMINATOR, .other = " ");
        grammar_role_add(grammar, at, length, role, 0u, type);
        at = &at[length];
        at = &at[EMBED_CALL(cellul.span, CatenaFinitaCfg, .src = at, .cap = PLATFORM_TEXT_TO_TERMINATOR, .other = " ")];
    }
}

// the order of two words of the reader, for a sort
static int grammar_role_order(const void *left, const void *right)
{
    return lng_text_order(((const LngRole *)left)->word.text, ((const LngRole *)right)->word.text,
                          PLATFORM_TEXT_TO_TERMINATOR);
}

// the order of the terminated text `key` against a word of the reader, for a search
static int grammar_role_key_order(const void *key, const void *element)
{
    return lng_text_order((const char *)key, ((const LngRole *)element)->word.text, PLATFORM_TEXT_TO_TERMINATOR);
}

// the words of `grammar` in their order, and each word once with all its roles
static void grammar_roles_settled(LngGrammar *grammar)
{
    lng_sorted(grammar->role, grammar->roles, EMBED_SIZEOF(LngRole), grammar_role_order);
    unsigned int retained = 0u;
    for (unsigned int at = 0u; at < grammar->roles; at += 1u)
    {
        const LngRole role = grammar->role[at];
        if ((retained != 0u) && lng_same(grammar->role[retained - 1u].word.text, role.word.text))
        {
            LngRole *const same = &grammar->role[retained - 1u];
            same->roles |= role.roles;
            same->level += role.level;
            same->type += role.type;
            continue;
        }
        grammar->role[retained] = role;
        retained += 1u;
    }
    grammar->roles = retained;
}

// the order of two names of types: the one with more tokens first
static int grammar_type_order(const void *left, const void *right)
{
    const unsigned int left_words = ((const LngTypeName *)left)->words;
    const unsigned int right_words = ((const LngTypeName *)right)->words;
    return (left_words < right_words) - (left_words > right_words);
}

// the name `text` of the type `type`, as its tokens
static void grammar_type_add(LngGrammar *grammar, const char *text, unsigned int type)
{
    LngSource tokens;
    lng_text_read(text, &grammar->signs, &tokens);
    if ((grammar->type_names >= LNG_TYPES_MAX) || (tokens.tokens > LNG_TYPE_WORDS))
    {
        lng_refused("the names of the types pass LNG_TYPES_MAX or LNG_TYPE_WORDS");
    }
    LngTypeName *const name = &grammar->type_name[grammar->type_names];
    *name = (LngTypeName){.words = tokens.tokens, .type = type};
    for (unsigned int at = 0u; at < tokens.tokens; at += 1u)
    {
        lng_word_set(&name->word[at], &tokens.code[tokens.token[at].start], tokens.token[at].length);
    }
    grammar->type_names += 1u;
    lng_source_free(&tokens);
}

// each name of each type: the word of its row, and each defect that stands for that word alone
static void grammar_types_read(const char *folder, const char *language, LngGrammar *grammar)
{
    LngTable chart = {0};
    LngTable dirty = {0};
    lng_source_table_named(folder, language, "_lng.tsv", &chart);
    lng_source_table_named(folder, language, "_dirty.tsv", &dirty);
    for (unsigned int type = 0u; type < LNG_TYPE_COUNT; type += 1u)
    {
        const char *const word = lng_source_cell(&chart, "transpiler", s_types[type], "word");
        grammar_type_add(grammar, word, type);
        unsigned int count = 0u;
        const unsigned int *const rows = lng_rows_of(&dirty, "symbol", word, &count);
        for (unsigned int at = 0u; at < count; at += 1u)
        {
            if (lng_same(lng_cell_or_none(&dirty, rows[at], "form"), word))
            {
                grammar_type_add(grammar, lng_cell_or_none(&dirty, rows[at], "defect"), type);
            }
        }
    }
    lng_sorted(grammar->type_name, grammar->type_names, EMBED_SIZEOF(LngTypeName), grammar_type_order);
    lng_table_free(&dirty);
    lng_table_free(&chart);
}

// ---- the forms ----

// what a gap of a form takes: a name, a number, a whole expression, or a call
typedef enum
{
    GAP_NAME = 0,
    GAP_NUMBER,
    GAP_VALUE,
    GAP_CALL
} LngGap;

// what stands in parentheses after a form: nothing, or this count of values. ARGUMENTS_ANY is any count
#define ARGUMENTS_NONE 0u
#define ARGUMENTS_ANY 3u

// A rule for one form. `sure` counts the tokens after which the source can hold nothing else. A source that differs
// past them has no reading. `other` is the place of a token there that can be another name, or 0
typedef struct
{
    const char *part;
    int typed; // 1 where each signed type has its own form.
    LngGap left;
    LngGap right;
    unsigned int sure;
    unsigned int other;
    unsigned int arguments;
} LngRule;

#define RULES 9u
static const LngRule s_rule[RULES] = {
    {"fit", 1, GAP_VALUE, GAP_VALUE, 1u, 0u, ARGUMENTS_NONE},
    {"count", 0, GAP_VALUE, GAP_NUMBER, 7u, 0u, 1u},
    {"wait", 0, GAP_VALUE, GAP_CALL, 1u, 0u, ARGUMENTS_NONE},
    {"to_signed_word", 0, GAP_VALUE, GAP_VALUE, 4u, 2u, ARGUMENTS_NONE},
    {"to_signed_wide", 0, GAP_VALUE, GAP_VALUE, 4u, 2u, ARGUMENTS_NONE},
    {"ratio", 0, GAP_VALUE, GAP_VALUE, 4u, 0u, ARGUMENTS_ANY},
    {"set_value", 0, GAP_NAME, GAP_VALUE, 3u, 0u, ARGUMENTS_NONE},
    {"before", 0, GAP_NAME, GAP_VALUE, 5u, 3u, ARGUMENTS_NONE},
    {"remainder", 1, GAP_VALUE, GAP_VALUE, 2u, 0u, 2u},
};
// the rule of the length of an array, which starts with a gap. The reader tries it after each word with a role
#define RULE_LENGTH RULES
static const LngRule s_length = {"length", 0, GAP_NAME, GAP_VALUE, 3u, 0u, ARGUMENTS_NONE};

// each rule has one form, the two with a type have two, and the length has one
_Static_assert((RULES + 3u) <= LNG_FORMS_MAX, "LNG_FORMS_MAX holds a form for each rule and each type");

static const LngRule *form_rule(unsigned int rule)
{
    return (rule == RULE_LENGTH) ? &s_length : &s_rule[rule];
}

const char *lng_rule_name(unsigned int rule)
{
    return form_rule(rule)->part;
}

// the form of the rule `rule` for the type `type`, from the table of texts
static void grammar_form_add(LngGrammar *grammar, const LngTable *texts, unsigned int rule, unsigned int type)
{
    LngForm *const form = &grammar->form[grammar->forms];
    *form = (LngForm){.rule = rule, .type = type};
    lng_text_read(lng_source_cell(texts, "part", form_rule(rule)->part, "text"), &grammar->signs, &form->text);
    grammar->forms += 1u;
}

// the text of the part `part` with the name of the type `type` at its end, or "" where the language has no such part
static const char *grammar_typed_part(const LngTable *texts, const char *part, unsigned int type)
{
    LngWord name;
    VerbaLinea line = mmgr_line_over(name.text, EMBED_SIZEOF(name.text));
    mmgr_line_put(&line, part);
    mmgr_line_put(&line, s_types[type]);
    lng_word_kept(&line);
    return lng_source_cell_or_none(texts, "part", name.text, "text");
}

void lng_grammar_read(const char *folder, const char *language, LngGrammar *grammar)
{
    *grammar = (LngGrammar){0};
    lng_signs_read(folder, language, &grammar->signs);
    LngTable texts = {0};
    lng_source_table_named(folder, language, "_text.tsv", &texts);
    lng_text_read(lng_source_cell(&texts, "part", "pick", "text"), &grammar->signs, &grammar->pick);

    // each word that the reader asks for
    grammar_roles_add(grammar, lng_source_cell(&texts, "part", "prefix", "text"), ROLE_PREFIX, 0u);
    grammar_roles_add(grammar, lng_source_cell_or_none(&texts, "part", "prefix_name", "text"), ROLE_PREFIX_NAME, 0u);
    grammar_roles_add(grammar, lng_source_cell_or_none(&texts, "part", "assign", "text"), ROLE_ASSIGN, 0u);
    grammar_roles_add(grammar, lng_source_cell_or_none(&texts, "part", "no_value", "text"), ROLE_NO_VALUE, 0u);
    grammar_roles_add(grammar, lng_source_cell_or_none(&texts, "part", "step_add", "text"), ROLE_STEP, 0u);
    grammar_roles_add(grammar, lng_source_cell_or_none(&texts, "part", "step_sub", "text"), ROLE_STEP, 1u);
    for (unsigned int type = 0u; type < LNG_TYPE_COUNT; type += 1u)
    {
        grammar_roles_add(grammar, grammar_typed_part(&texts, "suffixes_", type), ROLE_SUFFIX, type);
        grammar_roles_add(grammar, grammar_typed_part(&texts, "class_", type), ROLE_CLASS, type);
        const char *const letter = grammar_typed_part(&texts, "letter_", type);
        lng_word_set(&grammar->letter[type], letter, lng_length(letter));
    }
    if (grammar->signs.block)
    {
        // The two calls of one value have a role by the name that each form starts with
        static const char *const s_calls[2] = {"size", "as_int"};
        for (unsigned int call = 0u; call < 2u; call += 1u)
        {
            const char *const form = lng_source_cell(&texts, "part", s_calls[call], "text");
            const embed_word name = EMBED_CALL(cellul.span_not, CatenaFinitaCfg, .src = form,
                                               .cap = PLATFORM_TEXT_TO_TERMINATOR, .other = "(");
            grammar_role_add(grammar, form, name, (call == 0u) ? ROLE_SIZE : ROLE_AS_INT, 0u, 0u);
        }
        const char *const compares = lng_source_cell(&texts, "part", "compares", "text");
        // the level of a mark is a small number, which an unsigned int holds
        grammar->compares = (unsigned int)EMBED_CALL(cellul.to_ulong, TransfiguroCfg, .src = compares);
        for (unsigned int rule = 0u; rule < RULES; rule += 1u)
        {
            grammar_form_add(grammar, &texts, rule, LNG_TYPE_SIGNED_WORD);
            if (s_rule[rule].typed)
            {
                grammar_form_add(grammar, &texts, rule, LNG_TYPE_SIGNED_WIDE);
            }
        }
        grammar_form_add(grammar, &texts, RULE_LENGTH, LNG_TYPE_WORD);
    }
    lng_table_free(&texts);

    LngTable marks = {0};
    lng_source_table_named(folder, "", "mark.tsv", &marks);
    for (unsigned int row = 0u; row < marks.rows; row += 1u)
    {
        const char *const level = lng_cell_or_none(&marks, row, language);
        if (level[0] != '\0')
        {
            const char *const mark = lng_cell_or_none(&marks, row, "mark");
            // the level of a mark is a small number, which an unsigned int holds
            const unsigned int tight = (unsigned int)EMBED_CALL(cellul.to_ulong, TransfiguroCfg, .src = level);
            if ((tight == 0u) || (tight > LNG_LEVELS_MAX))
            {
                lng_refused("the level of a mark is 0 or passes LNG_LEVELS_MAX");
            }
            grammar_role_add(grammar, mark, lng_length(mark), ROLE_LEVEL, tight, 0u);
        }
    }
    lng_table_free(&marks);
    grammar_roles_settled(grammar);
    grammar_types_read(folder, language, grammar);
}

// ---- the tokens under the reader ----

// the token `ahead` places after the next one, or EMBED_NULL past the last
static const LngToken *reader_token(const LngReader *reader, unsigned int ahead)
{
    // no count of tokens comes near the top of an unsigned int, since the pool holds a record for each
    const unsigned int at = reader->at + ahead;
    return (at < reader->source->tokens) ? &reader->source->token[at] : EMBED_NULL;
}

// 1 where the `length` bytes at `bytes` are the terminated word `word`
static int reader_bytes_are(const char *bytes, embed_word length, const char *word)
{
    return (lng_length(word) == length) &&
           (EMBED_CALL(memor.cmp, MemoriaCfg, .src = bytes, .other = word, .bytes = length) == 0);
}

// 1 where the token `ahead` places after the next one is the mark `mark`
static int reader_mark_is(const LngReader *reader, unsigned int ahead, const char *mark)
{
    const LngToken *const token = reader_token(reader, ahead);
    return (token != EMBED_NULL) && (token->kind == LNG_TOKEN_MARK) &&
           reader_bytes_are(&reader->source->code[token->start], token->length, mark);
}

// 1 where the token `ahead` places after the next one has the kind `kind`
static int reader_kind_is(const LngReader *reader, unsigned int ahead, LngTokenKind kind)
{
    const LngToken *const token = reader_token(reader, ahead);
    return (token != EMBED_NULL) && (token->kind == kind);
}

// what the `length` bytes at `bytes` mean to the reader, or EMBED_NULL. A word that passes its bound has no role
static const LngRole *grammar_role(const LngGrammar *grammar, const char *bytes, embed_word length)
{
    LngWord word;
    if (length >= EMBED_SIZEOF(word.text))
    {
        return EMBED_NULL;
    }
    lng_word_set(&word, bytes, length);
    return (const LngRole *)platform_sorted_found(word.text, grammar->role, grammar->roles, EMBED_SIZEOF(LngRole),
                                                  grammar_role_key_order);
}

// What the next token means to the reader where it has one of the roles `roles`, or EMBED_NULL. A name, a mark and no
// other token has a role
static const LngRole *reader_role(const LngReader *reader, unsigned int roles)
{
    const LngToken *const token = reader_token(reader, 0u);
    if ((token == EMBED_NULL) || ((token->kind != LNG_TOKEN_NAME) && (token->kind != LNG_TOKEN_MARK)))
    {
        return EMBED_NULL;
    }
    const LngRole *const role = grammar_role(reader->grammar, &reader->source->code[token->start], token->length);
    return ((role != EMBED_NULL) && ((role->roles & roles) != 0u)) ? role : EMBED_NULL;
}

// one more record of the kind `kind` for the token `token`, with its place
static unsigned int reader_node(LngReader *reader, LngNodeKind kind, unsigned int token)
{
    if (reader->nodes >= reader->room)
    {
        lng_refused("an expression has more records than tokens");
    }
    const unsigned int made = reader->nodes;
    reader->node[made] = (LngNode){.kind = kind, .token = token, .first = LNG_NO_NODE, .next = LNG_NO_NODE};
    reader->nodes += 1u;
    return made;
}

// one more record over the part `first`, whose next parts are its own `next` records
static unsigned int reader_node_over(LngReader *reader, LngNodeKind kind, unsigned int token, unsigned int first,
                                     unsigned int parts)
{
    const unsigned int made = reader_node(reader, kind, token);
    reader->node[made].first = first;
    reader->node[made].parts = parts;
    return made;
}

// one call of the reader in itself, or the run ended where they pass their bound
static void reader_deeper(LngReader *reader)
{
    reader->depth += 1u;
    if (reader->depth > LNG_DEPTH_MAX)
    {
        lng_refused("an expression goes deeper than LNG_DEPTH_MAX");
    }
}

static int reader_operand(LngReader *reader, unsigned int *node);
static int reader_binary(LngReader *reader, unsigned int level, unsigned int *node);

// ---- numbers ----

// the value of the digit `digit` of a number of base 16, or 16 where it is none
static unsigned int number_digit(char digit)
{
    static const char s_digits[] = "0123456789abcdefABCDEF";
    const char *const found = EMBED_CALL(cellul.chr, CatenaFinitaCfg, .src = s_digits,
                                         .cap = PLATFORM_TEXT_TO_TERMINATOR, .byte = (embed_u8)digit);
    if (found == EMBED_NULL)
    {
        return 16u;
    }
    // the place is below 22, and the last six are the digits past 9 in their other form
    const unsigned int place = (unsigned int)(found - s_digits);
    return (place < 16u) ? place : (place - 6u);
}

// The number at the token `token` as a record. A number that starts with 0 and has more digits has no reading. One that
// no type holds has none too (C11 6.4.4.1)
static int reader_number(LngReader *reader, unsigned int token, unsigned int *node)
{
    const LngToken *const number = &reader->source->token[token];
    const char *const text = &reader->source->code[number->start];
    embed_word length = number->length;
    int no_sign = reader->grammar->signs.block;
    int wide = 0;
    // the longest suffix that the table has: three characters, two or one
    for (embed_word last = 3u; !reader->grammar->signs.block && (last != 0u); last -= 1u)
    {
        const LngRole *const suffix =
            (length > last) ? grammar_role(reader->grammar, &text[length - last], last) : EMBED_NULL;
        if ((suffix != EMBED_NULL) && ((suffix->roles & ROLE_SUFFIX) != 0u))
        {
            length -= last;
            no_sign = (suffix->type == LNG_TYPE_WORD) || (suffix->type == LNG_TYPE_WIDE);
            wide = suffix->type != LNG_TYPE_WORD;
            break;
        }
    }
    const int hex = (length > 1u) && (text[0] == '0') && ((text[1] == 'x') || (text[1] == 'X'));
    const unsigned int base = hex ? 16u : 10u;
    embed_word at = hex ? 2u : 0u;
    if ((at == length) || (!hex && (text[0] == '0') && (length > 1u)))
    {
        return 0;
    }
    unsigned long long value = 0ULL;
    for (; at < length; at += 1u)
    {
        const unsigned int digit = number_digit(text[at]);
        if ((digit >= base) || (value > ((0xffffffffffffffffULL - digit) / base)))
        {
            return 0;
        }
        value = (value * base) + digit;
    }
    // with no suffix, a number of base 16 has the first type that holds it, and that type can have no sign
    no_sign = no_sign || (hex && !wide && (value >= 0x80000000ULL) && (value < 0x100000000ULL)) ||
              (hex && (value >= 0x8000000000000000ULL));
    if (!no_sign && (value >= 0x8000000000000000ULL))
    {
        return 0;
    }
    *node = reader_node(reader, LNG_NODE_NUMBER, token);
    reader->node[*node].value = value;
    reader->node[*node].no_sign = no_sign;
    // the first type that holds the number, or the one with 64 places that its suffix names (C11 6.4.4.1)
    const int past = wide || (value > (no_sign ? 0xffffffffULL : 0x7fffffffULL));
    const unsigned int types[2][2] = {{LNG_TYPE_SIGNED_WORD, LNG_TYPE_SIGNED_WIDE}, {LNG_TYPE_WORD, LNG_TYPE_WIDE}};
    reader->node[*node].type = types[no_sign][past];
    return 1;
}

// ---- lists ----

// The values from the next token up to the mark `close`, with a comma between each two, and past that mark. The first
// one goes into `first`, and their count into `parts`
static int reader_arguments(LngReader *reader, unsigned int *first, unsigned int *parts)
{
    *first = LNG_NO_NODE;
    *parts = 0u;
    unsigned int last = LNG_NO_NODE;
    while (!reader_mark_is(reader, 0u, ")"))
    {
        unsigned int value = 0u;
        if (!lng_expression_read(reader, &value))
        {
            return 0;
        }
        if (last == LNG_NO_NODE)
        {
            *first = value;
        }
        else
        {
            reader->node[last].next = value;
        }
        last = value;
        *parts += 1u;
        if (reader_mark_is(reader, 0u, ","))
        {
            reader->at += 1u;
        }
        else if (!reader_mark_is(reader, 0u, ")"))
        {
            return 0;
        }
    }
    reader->at += 1u;
    return 1;
}

// the element at the name of the next token, with each of its indexes
static int reader_element(LngReader *reader, unsigned int *node)
{
    const unsigned int name = reader->at;
    unsigned int first = LNG_NO_NODE;
    unsigned int last = LNG_NO_NODE;
    unsigned int parts = 0u;
    reader->at += 1u;
    while (reader_mark_is(reader, 0u, "["))
    {
        unsigned int value = 0u;
        reader->at += 1u;
        if (!lng_expression_read(reader, &value) || !reader_mark_is(reader, 0u, "]"))
        {
            return 0;
        }
        reader->at += 1u;
        if (last == LNG_NO_NODE)
        {
            first = value;
        }
        else
        {
            reader->node[last].next = value;
        }
        last = value;
        parts += 1u;
    }
    *node = reader_node_over(reader, LNG_NODE_ELEMENT, name, first, parts);
    return 1;
}

// The call at the name of the next token, which a parenthesis follows. In a language with classes, a call with one
// value can be one of the words with a role
static int reader_call(LngReader *reader, unsigned int *node)
{
    const unsigned int name = reader->at;
    const LngRole *const role = reader_role(reader, ROLE_SIZE | ROLE_AS_INT | ROLE_CLASS);
    unsigned int first = LNG_NO_NODE;
    unsigned int parts = 0u;
    reader->at += 2u;
    if (!reader_arguments(reader, &first, &parts))
    {
        return 0;
    }
    LngNodeKind kind = LNG_NODE_CALL;
    if ((role != EMBED_NULL) && (parts == 1u))
    {
        kind = ((role->roles & ROLE_SIZE) != 0u) ? LNG_NODE_SIZE : LNG_NODE_CLASS;
        kind = ((role->roles & ROLE_AS_INT) != 0u) ? LNG_NODE_AS_INT : kind;
    }
    *node = reader_node_over(reader, kind, name, first, parts);
    reader->node[*node].type = (role != EMBED_NULL) ? role->type : 0u;
    return 1;
}

// ---- the read of a form ----

// how a form reads at a place: it is not there, the source has no reading, or the form is there
typedef enum
{
    FORM_OTHER = 0,
    FORM_NONE,
    FORM_READ
} LngFormEnd;

// what the walk over a form holds: the values of its gaps
typedef struct
{
    unsigned int left;
    unsigned int right;
    unsigned int name; // The token of the name in a gap for a name.
    unsigned int number;
} LngGaps;

// 1 where the next token of the reader is the token `token` of `form`. A text of a form is the letter of its type
static int form_token_is(const LngReader *reader, const LngForm *form, const LngToken *token)
{
    const LngToken *const own = reader_token(reader, 0u);
    if ((own == EMBED_NULL) || (own->kind != token->kind))
    {
        return 0;
    }
    const char *const text = &reader->source->code[own->start];
    const char *const wanted = &form->text.code[token->start];
    if (token->kind == LNG_TOKEN_TEXT)
    {
        return reader_bytes_are(text, own->length, reader->grammar->letter[form->type].text);
    }
    return (own->length == token->length) &&
           (EMBED_CALL(memor.cmp, MemoriaCfg, .src = text, .other = wanted, .bytes = token->length) == 0);
}

// The gap `gap` read at the next token into `value`. FORM_OTHER where the token cannot start it
static LngFormEnd form_gap_read(LngReader *reader, LngGap gap, LngGaps *gaps, unsigned int *value)
{
    if (gap == GAP_VALUE)
    {
        return lng_expression_read(reader, value) ? FORM_READ : FORM_NONE;
    }
    if (gap == GAP_CALL)
    {
        if (!reader_kind_is(reader, 0u, LNG_TOKEN_NAME) || !reader_mark_is(reader, 1u, "("))
        {
            return FORM_OTHER;
        }
        const unsigned int name = reader->at;
        unsigned int first = LNG_NO_NODE;
        unsigned int parts = 0u;
        reader->at += 2u;
        if (!reader_arguments(reader, &first, &parts))
        {
            return FORM_NONE;
        }
        *value = reader_node_over(reader, LNG_NODE_CALL, name, first, parts);
        return FORM_READ;
    }
    if (!reader_kind_is(reader, 0u, (gap == GAP_NAME) ? LNG_TOKEN_NAME : LNG_TOKEN_NUMBER))
    {
        return FORM_OTHER;
    }
    if (gap == GAP_NAME)
    {
        gaps->name = reader->at;
        *value = reader_node(reader, LNG_NODE_NAME, reader->at);
    }
    else
    {
        gaps->number = reader->at;
    }
    reader->at += 1u;
    return FORM_READ;
}

// 1 where the next token has the text of the token at the place `other`
static int form_name_again(const LngReader *reader, unsigned int other)
{
    const LngToken *const token = reader_token(reader, 0u);
    const LngToken *const before = &reader->source->token[other];
    return (token->length == before->length) &&
           (EMBED_CALL(memor.cmp, MemoriaCfg, .src = &reader->source->code[token->start],
                       .other = &reader->source->code[before->start], .bytes = token->length) == 0);
}

// The form `form` read at the next token, with its values into `gaps`. The reader stands past the form where it is
// there
static LngFormEnd form_walk(LngReader *reader, const LngForm *form, LngGaps *gaps)
{
    const LngRule *const rule = form_rule(form->rule);
    int differs = 0;
    for (unsigned int at = 0u; at < form->text.tokens; at += 1u)
    {
        const LngToken *const token = &form->text.token[at];
        const char *const word = &form->text.code[token->start];
        const int left = (token->kind == LNG_TOKEN_NAME) && reader_bytes_are(word, token->length, "left");
        const int right = (token->kind == LNG_TOKEN_NAME) && reader_bytes_are(word, token->length, "right");
        const int other = (rule->other != 0u) && (at == rule->other);
        LngFormEnd end = FORM_READ;
        if (differs && (at >= rule->sure))
        {
            return FORM_NONE;
        }
        if (left && (gaps->name != LNG_NO_NODE))
        {
            // the name of a gap that the form has twice
            end = reader_kind_is(reader, 0u, LNG_TOKEN_NAME) ? FORM_READ : FORM_OTHER;
            differs = (end == FORM_READ) && !form_name_again(reader, gaps->name);
            reader->at += 1u;
        }
        else if (left || right)
        {
            end = form_gap_read(reader, left ? rule->left : rule->right, gaps, left ? &gaps->left : &gaps->right);
        }
        else if (!form_token_is(reader, form, token))
        {
            differs = other && reader_kind_is(reader, 0u, LNG_TOKEN_NAME);
            end = differs ? FORM_READ : ((at >= rule->sure) ? FORM_NONE : FORM_OTHER);
            reader->at += 1u;
        }
        else
        {
            reader->at += 1u;
        }
        if (end != FORM_READ)
        {
            return end;
        }
    }
    return FORM_READ;
}

// 1 where a comma stands before the parenthesis that the reader is past
static int form_comma_before(const LngReader *reader)
{
    const LngToken *const token = &reader->source->token[reader->at - 2u];
    return (token->kind == LNG_TOKEN_MARK) && reader_bytes_are(&reader->source->code[token->start], token->length, ",");
}

// The form `form` at the next token as a record in `node`, with the values in the parentheses after it. Where the form
// is not there, the reader stands where it was
static LngFormEnd reader_form(LngReader *reader, const LngForm *form, unsigned int *node)
{
    const LngRule *const rule = form_rule(form->rule);
    const unsigned int start = reader->at;
    const unsigned int nodes = reader->nodes;
    LngGaps gaps = {.left = LNG_NO_NODE, .right = LNG_NO_NODE, .name = LNG_NO_NODE, .number = 0u};
    unsigned int first = LNG_NO_NODE;
    unsigned int parts = 0u;
    LngFormEnd end = form_walk(reader, form, &gaps);
    if ((end == FORM_READ) && (rule->arguments != ARGUMENTS_NONE))
    {
        if (!reader_mark_is(reader, 0u, "("))
        {
            end = (form->text.tokens >= rule->sure) ? FORM_NONE : FORM_OTHER;
        }
        else
        {
            reader->at += 1u;
            // a list of values can end with a comma, and the one value of a count cannot
            const int comma_ends = rule->arguments != 1u;
            end = (reader_arguments(reader, &first, &parts) &&
                   ((rule->arguments == ARGUMENTS_ANY) || (parts == rule->arguments)) &&
                   (comma_ends || !form_comma_before(reader)))
                      ? FORM_READ
                      : FORM_NONE;
        }
    }
    if (end != FORM_READ)
    {
        reader->at = start;
        reader->nodes = nodes;
        return end;
    }
    if (rule->arguments == ARGUMENTS_NONE)
    {
        first = (gaps.left != LNG_NO_NODE) ? gaps.left : gaps.right;
        parts = 1u;
        if ((gaps.left != LNG_NO_NODE) && (gaps.right != LNG_NO_NODE))
        {
            reader->node[gaps.left].next = gaps.right;
            parts = 2u;
        }
    }
    *node = reader_node_over(reader, LNG_NODE_FORM, (gaps.number != 0u) ? gaps.number : start, first, parts);
    reader->node[*node].rule = form->rule;
    reader->node[*node].type = form->type;
    return FORM_READ;
}

// ---- operands ----

// 1 where the name of a type stands at the next token, with the type into `type` and the reader past it
static int reader_type(LngReader *reader, unsigned int *type)
{
    for (unsigned int name = 0u; name < reader->grammar->type_names; name += 1u)
    {
        const LngTypeName *const known = &reader->grammar->type_name[name];
        unsigned int same = 0u;
        while (same < known->words)
        {
            const LngToken *const token = reader_token(reader, same);
            if ((token == EMBED_NULL) || (token->kind == LNG_TOKEN_TEXT) ||
                !reader_bytes_are(&reader->source->code[token->start], token->length, known->word[same].text))
            {
                break;
            }
            same += 1u;
        }
        if (same == known->words)
        {
            reader->at += same;
            *type = known->type;
            return 1;
        }
    }
    return 0;
}

// what starts with a parenthesis: a cast, or an expression in parentheses
static int reader_group(LngReader *reader, unsigned int *node)
{
    const unsigned int start = reader->at;
    unsigned int type = 0u;
    reader->at += 1u;
    const int cast = !reader->grammar->signs.block && reader_type(reader, &type);
    if (cast && reader_mark_is(reader, 0u, ")"))
    {
        unsigned int value = 0u;
        reader->at += 1u;
        if (!reader_operand(reader, &value))
        {
            return 0;
        }
        *node = reader_node_over(reader, LNG_NODE_CAST, start, value, 1u);
        reader->node[*node].type = type;
        return 1;
    }
    if (cast || !lng_expression_read(reader, node) || !reader_mark_is(reader, 0u, ")"))
    {
        return 0;
    }
    reader->at += 1u;
    return 1;
}

// the value after a mark or a word at the next token, as a record
static int reader_prefix(LngReader *reader, int named, unsigned int *node)
{
    const unsigned int mark = reader->at;
    unsigned int value = 0u;
    reader->at += 1u;
    if (!(named ? reader_binary(reader, reader->grammar->compares, &value) : reader_operand(reader, &value)))
    {
        return 0;
    }
    *node = reader_node_over(reader, LNG_NODE_UNARY, mark, value, 1u);
    return 1;
}

// a value that starts with a name which no form has
static int reader_named(LngReader *reader, unsigned int *node)
{
    if (reader_role(reader, ROLE_NO_VALUE) != EMBED_NULL)
    {
        return 0;
    }
    if (reader_mark_is(reader, 1u, "("))
    {
        return reader_call(reader, node);
    }
    *node = reader_node(reader, LNG_NODE_NAME, reader->at);
    reader->at += 1u;
    return 1;
}

// an operand with nothing after it: a name, a number, a call, a value under a mark, or an expression in parentheses
static int reader_single(LngReader *reader, unsigned int *node)
{
    LngFormEnd end = FORM_OTHER;
    // The form of a length is the last one. An element and a word before a value come before it
    const unsigned int forms = reader->grammar->forms;
    for (unsigned int form = 0u; (end != FORM_READ) && ((form + 1u) < forms); form += 1u)
    {
        const LngFormEnd next = reader_form(reader, &reader->grammar->form[form], node);
        // one form of two types can be there where the other has no reading
        end = (next == FORM_OTHER) ? end : next;
    }
    if (end != FORM_OTHER)
    {
        return end == FORM_READ;
    }
    const int name = reader_kind_is(reader, 0u, LNG_TOKEN_NAME);
    if (name && reader_mark_is(reader, 1u, "["))
    {
        return reader_element(reader, node);
    }
    if (reader_role(reader, ROLE_PREFIX_NAME) != EMBED_NULL)
    {
        return reader_prefix(reader, 1, node);
    }
    if ((forms != 0u) && (reader_form(reader, &reader->grammar->form[forms - 1u], node) == FORM_READ))
    {
        return 1;
    }
    if (name)
    {
        return reader_named(reader, node);
    }
    if (reader_kind_is(reader, 0u, LNG_TOKEN_NUMBER))
    {
        const unsigned int token = reader->at;
        reader->at += 1u;
        return reader_number(reader, token, node);
    }
    if (reader_mark_is(reader, 0u, "("))
    {
        return reader_group(reader, node);
    }
    return (reader_role(reader, ROLE_PREFIX) != EMBED_NULL) && reader_prefix(reader, 0, node);
}

// the links of a chain after the value `node`: a dot, a name and at most one value in parentheses
static int reader_links(LngReader *reader, unsigned int *node)
{
    while (reader_mark_is(reader, 0u, ".") && reader_kind_is(reader, 1u, LNG_TOKEN_NAME) &&
           reader_mark_is(reader, 2u, "("))
    {
        const unsigned int name = reader->at + 1u;
        unsigned int argument = LNG_NO_NODE;
        unsigned int parts = 0u;
        reader->at += 3u;
        if (!reader_arguments(reader, &argument, &parts) || (parts > 1u))
        {
            return 0;
        }
        reader->node[*node].next = argument;
        *node = reader_node_over(reader, LNG_NODE_LINK, name, *node, parts + 1u);
    }
    return 1;
}

// an operand with what follows it: the links of a chain, or a step of 1 that gives the value before it
static int reader_operand(LngReader *reader, unsigned int *node)
{
    reader_deeper(reader);
    int read = reader_single(reader, node);
    if (read && reader->grammar->signs.block)
    {
        read = reader_links(reader, node);
    }
    const LngRole *const step = read ? reader_role(reader, ROLE_STEP) : EMBED_NULL;
    if (step != EMBED_NULL)
    {
        *node = reader_node_over(reader, LNG_NODE_STEP, reader->at, *node, 1u);
        reader->node[*node].type = step->type;
        reader->at += 1u;
    }
    reader->depth -= 1u;
    return read;
}

// ---- expressions ----

// a mark between two values whose right side the reader is still in: its token, its level and its left side
typedef struct
{
    unsigned int token;
    unsigned int level;
    unsigned int left;
} LngOpen;

// The expression whose marks hold at `level` or tighter. In a language with a level of comparisons, two in a row have
// no reading here, since such a language joins them.
//
// Each open mark holds tighter than the one before it. A mark that holds no tighter than the last one closes it. The
// open marks thus stand in one table, with one place for each level at max
static int reader_binary(LngReader *reader, unsigned int level, unsigned int *node)
{
    LngOpen open[LNG_LEVELS_MAX];
    unsigned int opened = 0u;
    for (;;)
    {
        if (!reader_operand(reader, node))
        {
            return 0;
        }
        const LngRole *const mark = reader_role(reader, ROLE_LEVEL);
        const unsigned int next = (mark != EMBED_NULL) ? mark->level : 0u;
        while ((opened != 0u) && (next <= open[opened - 1u].level))
        {
            const LngOpen last = open[opened - 1u];
            if ((last.level == next) && (next == reader->grammar->compares))
            {
                return 0;
            }
            reader->node[last.left].next = *node;
            *node = reader_node_over(reader, LNG_NODE_BINARY, last.token, last.left, 2u);
            opened -= 1u;
        }
        // no level is 0, and so this is also where no mark follows
        if (next < level)
        {
            return 1;
        }
        open[opened] = (LngOpen){.token = reader->at, .level = next, .left = *node};
        opened += 1u;
        reader->at += 1u;
    }
}

// 1 where the next token is the token `at` of the form of a choice
static int reader_pick_is(const LngReader *reader, unsigned int at)
{
    const LngForm pick = {.text = reader->grammar->pick};
    return form_token_is(reader, &pick, &pick.text.token[at]);
}

// the expression at the next token, with a choice or an assignment after its first value
static int reader_whole(LngReader *reader, unsigned int *node)
{
    if (!reader_binary(reader, 1u, node))
    {
        return 0;
    }
    const unsigned int first = *node;
    const unsigned int token = reader->at;
    // the form of a choice is a value, a word, a value, a word and a value
    if (reader_pick_is(reader, 1u))
    {
        unsigned int second = 0u;
        unsigned int third = 0u;
        reader->at += 1u;
        // where the margin makes the blocks, the test stands in the middle, and no choice stands in it
        const int middle =
            reader->grammar->signs.block ? reader_binary(reader, 1u, &second) : lng_expression_read(reader, &second);
        if (!middle || !reader_pick_is(reader, 3u))
        {
            return 0;
        }
        reader->at += 1u;
        if (!lng_expression_read(reader, &third))
        {
            return 0;
        }
        reader->node[first].next = second;
        reader->node[second].next = third;
        *node = reader_node_over(reader, LNG_NODE_PICK, token, first, 3u);
        return 1;
    }
    if (reader_role(reader, ROLE_ASSIGN) != EMBED_NULL)
    {
        unsigned int value = 0u;
        reader->at += 1u;
        if (!lng_expression_read(reader, &value))
        {
            return 0;
        }
        reader->node[first].next = value;
        *node = reader_node_over(reader, LNG_NODE_ASSIGN, token, first, 2u);
    }
    return 1;
}

int lng_expression_read(LngReader *reader, unsigned int *node)
{
    reader_deeper(reader);
    const int read = reader_whole(reader, node);
    reader->depth -= 1u;
    return read;
}
