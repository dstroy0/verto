// verto - Copyright (C) 2026 Douglas Quigg (dstroy0) <dquigg123@gmail.com>
// SPDX-License-Identifier: AGPL-3.0-or-later OR LicenseRef-Commercial OR LicenseRef-Educational
// lng_check_test.c: the test of src/lng/lng.c on tables whose defects and findings come from a read by hand.
//
//     utils/test/src/lng/lng_check_test.sh
//
// Each expectation below comes from a read of its input, and not from a run of the tool. Each check has a clean input
// it must pass and a broken one it must catch. A check that catches nothing looks the same as a check that cannot
// catch.
#include "../../../../src/lng/lng_expression.h"
#include "../../../../src/lng/lng_internal.h"
#include "../../../../src/lng/lng_statement_internal.h"
#include "../../../../src/lng/lng_value.h"
#include "compute/transpiler/transpiler_ladder/transpiler_ladder_calls.h"
#include "platform/platform.h"

#include "cellularum_laboro/cellularum_laboro.h"
#include "memoria_operor/memoria_operor.h"

static unsigned int s_failures;

// the operator columns of the test's tables, in their order
static const char *const s_operators[6] = {"<", ">=", "+", "&", "&&", "-"};

// the lines of a table the test writes, each a record of a fixed bound, and the count of them
#define TEST_LINES 16u
#define TEST_LINE_BYTES 512u
static char s_line_bytes[TEST_LINES][TEST_LINE_BYTES];
static const char *s_line[TEST_LINES];
static unsigned int s_lines;
static VerbaLinea s_open;

// the texts a check reads back, each a record of a fixed bound
#define TEST_GOT 32u
static char s_got_bytes[TEST_GOT][TEST_LINE_BYTES];
static const char *s_got[TEST_GOT];

// the line of the next line of the table
static VerbaLinea *line_begun(void)
{
    if (s_lines >= TEST_LINES)
    {
        platform_process_ended(2);
    }
    s_open = mmgr_line_over(s_line_bytes[s_lines], TEST_LINE_BYTES);
    return &s_open;
}

// the line that line_begun began, ended and counted
static void line_ended(void)
{
    (void)mmgr_line_finish(&s_open);
    s_line[s_lines] = s_line_bytes[s_lines];
    s_lines += 1u;
}

// `text` as the next line of the table
static void line_add(const char *text)
{
    mmgr_line_put(line_begun(), text);
    line_ended();
}

// the `got_count` texts at `got` checked against the `count` texts at `wanted`, a failure printed under `label`
static void expect_texts(const char *label, const char *const *got, unsigned long long got_count,
                         const char *const *wanted, unsigned int count)
{
    int same = (got_count == count);
    for (unsigned int at = 0u; same && (at < count); at += 1u)
    {
        same = (EMBED_CALL(cellul.eq, CatenaFinitaCfg, .src = got[at], .cap = PLATFORM_TEXT_TO_TERMINATOR,
                           .other = wanted[at], .ci = EMBED_FALSE));
    }
    if (same)
    {
        return;
    }
    s_failures += 1u;
    VerbaLinea *const output_line = platform_line_out();
    mmgr_line_put(output_line, "FAIL ");
    mmgr_line_put(output_line, label);
    mmgr_line_put(output_line, ": got");
    for (unsigned long long at = 0ULL; at < got_count; at += 1ULL)
    {
        mmgr_line_put(output_line, " [");
        mmgr_line_put(output_line, got[at]);
        mmgr_line_put(output_line, "]");
    }
    mmgr_line_put(output_line, ", wanted");
    for (unsigned int at = 0u; at < count; at += 1u)
    {
        mmgr_line_put(output_line, " [");
        mmgr_line_put(output_line, wanted[at]);
        mmgr_line_put(output_line, "]");
    }
    mmgr_line_ch(output_line, '\n');
    platform_line_out_ended();
}

// the notes of `got` checked against the `count` texts at `wanted`, a failure printed under `label` where they differ
static void expect(const char *label, LngNotes *got, const char *const *wanted, unsigned int count)
{
    unsigned long long size = 0ULL;
    const char *const bytes = lng_notes_bytes(got, &size);
    unsigned int read = 0u;
    for (embed_word at = 0u; at < (embed_word)size;)
    {
        const char *const end = (const char *)EMBED_CALL(memor.chr, MemoriaCfg, .src = &bytes[at],
                                                         .bytes = (embed_word)size - at, .val = '\n');
        // each note ends at a line feed inside the text, at or above `at`
        const embed_word length = (end != EMBED_NULL) ? (embed_word)(end - &bytes[at]) : ((embed_word)size - at);
        if ((read >= TEST_GOT) || (length >= TEST_LINE_BYTES))
        {
            platform_process_ended(2);
        }
        EMBED_CALL(memor.cpy, MemoriaCfg, .dst = s_got_bytes[read], .src = &bytes[at], .bytes = length);
        s_got_bytes[read][length] = '\0';
        s_got[read] = s_got_bytes[read];
        read += 1u;
        at += length + 1u;
    }
    expect_texts(label, s_got, read, wanted, count);
}

// the `got_count` words at `got` checked against the `count` texts at `wanted`, a failure printed under `label`
static void expect_words(const char *label, const LngWord *got, unsigned long long got_count, const char *const *wanted,
                         unsigned int count)
{
    if (got_count > TEST_GOT)
    {
        platform_process_ended(2);
    }
    for (unsigned long long at = 0ULL; at < got_count; at += 1ULL)
    {
        s_got[at] = got[at].text;
    }
    expect_texts(label, s_got, got_count, wanted, count);
}

// `got` checked against `wanted`, a failure printed under `label` where they differ
static void expect_count(const char *label, unsigned int got, unsigned int wanted)
{
    if (got != wanted)
    {
        s_failures += 1u;
        {
            VerbaLinea *const output_line = platform_line_out();
            mmgr_line_put(output_line, "FAIL ");
            mmgr_line_put(output_line, label);
            mmgr_line_put(output_line, ": got ");
            mmgr_line_decimal(output_line, got, 1u);
            mmgr_line_put(output_line, ", wanted ");
            mmgr_line_decimal(output_line, wanted, 1u);
            mmgr_line_ch(output_line, '\n');
            platform_line_out_ended();
        }
    }
}

// the six operator cells of a row, each "1" where `operators`, `count` of them, names its column, put on `line`
static void operator_cells(VerbaLinea *line, const char *const *operators, unsigned int count)
{
    for (unsigned int at = 0u; at < 6u; at += 1u)
    {
        int marked = 0;
        for (unsigned int one = 0u; one < count; one += 1u)
        {
            marked =
                marked || (EMBED_CALL(cellul.eq, CatenaFinitaCfg, .src = s_operators[at],
                                      .cap = PLATFORM_TEXT_TO_TERMINATOR, .other = operators[one], .ci = EMBED_FALSE));
        }
        mmgr_line_put(line, (at == 0u) ? "" : "\t");
        mmgr_line_put(line, marked ? "1" : "");
    }
}

// a row of the transpiler's test table, its operator cells 1 for each of `operators`, `count` of them, apart by tabs
static void blank(const char *word, const char *type, const char *bits, const char *sign, const char *c_type,
                  const char *complement, const char *const *operators, unsigned int count)
{
    VerbaLinea *const line = line_begun();
    mmgr_line_put(line, word);
    mmgr_line_put(line, "\t");
    mmgr_line_put(line, type);
    mmgr_line_put(line, "\t\t\t\t\t\t");
    mmgr_line_put(line, bits);
    mmgr_line_put(line, "\t");
    mmgr_line_put(line, sign);
    mmgr_line_put(line, "\t");
    mmgr_line_put(line, c_type);
    mmgr_line_put(line, "\t");
    mmgr_line_put(line, complement);
    mmgr_line_put(line, "\t");
    operator_cells(line, operators, count);
    line_ended();
}

// the head of the transpiler's test table as the first line
static void head(void)
{
    line_add("word\ttype\tnames\tselected_by_process\tselected_by_step\tselected_by_branch\t"
             "selected_by_fulltrace\tbits\tsigned\tc_type\tcomplement\t<\t>=\t+\t&\t&&\t-");
}

// the lines read as a table into `table`, the defects of its form put into `defects`, and the lines let go
static void table_of(LngTable *table, LngNotes *defects)
{
    lng_table_free(table);
    lng_table_read(s_line, s_lines, table, defects);
    s_lines = 0u;
}

// the clean table: put after a head
static void clean(void)
{
    static const char *const s_below[1] = {"<"};
    static const char *const s_geq[1] = {">="};
    static const char *const s_add[1] = {"+"};
    static const char *const s_and[1] = {"&"};
    head();
    blank("below", "doing", "", "", "", "geq", s_below, 1u);
    blank("geq", "doing", "", "", "", "below", s_geq, 1u);
    blank("add", "doing", "", "", "", "", s_add, 1u);
    blank("and", "doing", "", "", "", "", s_and, 1u);
    blank("word", "thing", "32", "0", "unsigned int", "", EMBED_NULL, 0u);
}

// the head of a transpiler test table with a target column as the first line
static void target_head(void)
{
    line_add("word\ttype\tnames\ttarget\tselected_by_process\tselected_by_step\tselected_by_branch\t"
             "selected_by_fulltrace\tbits\tsigned\tc_type\tcomplement\t<\t>=\t+\t&\t&&\t-");
}

// a row of a transpiler test table with a target column, its operator cells 1 for each of `operators`, `count` of
// them
static void target_row(const char *word, const char *type, const char *target, const char *bits, const char *sign,
                       const char *const *operators, unsigned int count)
{
    VerbaLinea *const line = line_begun();
    mmgr_line_put(line, word);
    mmgr_line_put(line, "\t");
    mmgr_line_put(line, type);
    mmgr_line_put(line, "\t\t");
    mmgr_line_put(line, target);
    mmgr_line_put(line, "\t\t\t\t\t");
    mmgr_line_put(line, bits);
    mmgr_line_put(line, "\t");
    mmgr_line_put(line, sign);
    mmgr_line_put(line, "\t\t\t");
    operator_cells(line, operators, count);
    line_ended();
}

// the head of a language's test table as the first line
static void language_head(void)
{
    line_add("word\ttype\tnames\tprobe\texpected\twitness\tselected_by_process\tselected_by_step\t"
             "selected_by_branch\tselected_by_fulltrace\tbits\tsigned\ttranspiler\t<\t>=\t+\t&\t&&\t-");
}

// A row of a language's test table, its operator cells 1 for each of `operators`, `count` of them. A type's probe
// prints `expected`, and a type with no expected output has no probe. A relation's probe is a template, and its
// expected outputs are the ladder's
static void language_row(const char *word, const char *type, const char *expected, const char *witness,
                         const char *bits, const char *sign, const char *bridge, const char *const *operators,
                         unsigned int count)
{
    const int typed = (EMBED_CALL(cellul.eq, CatenaFinitaCfg, .src = type, .cap = PLATFORM_TEXT_TO_TERMINATOR,
                                  .other = "type", .ci = EMBED_FALSE));
    const char *const probe = typed ? ((expected[0] != '\0') ? "probe" : "") : "answer = left + right;";
    VerbaLinea *const line = line_begun();
    mmgr_line_put(line, word);
    mmgr_line_put(line, "\t");
    mmgr_line_put(line, type);
    mmgr_line_put(line, "\t\t");
    mmgr_line_put(line, probe);
    mmgr_line_put(line, "\t");
    mmgr_line_put(line, typed ? expected : "");
    mmgr_line_put(line, "\t");
    mmgr_line_put(line, witness);
    mmgr_line_put(line, "\t\t\t\t\t");
    mmgr_line_put(line, bits);
    mmgr_line_put(line, "\t");
    mmgr_line_put(line, sign);
    mmgr_line_put(line, "\t");
    mmgr_line_put(line, bridge);
    mmgr_line_put(line, "\t");
    operator_cells(line, operators, count);
    line_ended();
}

// the bridge of the tests into `table`: add for + and sub for -, each with its ladder anchor, mul with none, and
// word, a thing of 32 bits
static void bridge_of(LngTable *table, LngNotes *defects)
{
    line_add("word\ttype\tnames\ttarget\tanchor\tselected_by_process\tselected_by_step\tselected_by_branch\t"
             "selected_by_fulltrace\tbits\tsigned\tc_type\tcomplement\t<\t>=\t+\t&\t&&\t-");
    line_add("add\tdoing\t\t\tadd\t\t\t\t\t\t\t\t\t\t\t1\t\t\t");
    line_add("sub\tdoing\t\t\ttake\t\t\t\t\t\t\t\t\t\t\t\t\t\t1");
    line_add("mul\tdoing\t\t\t\t\t\t\t\t\t\t\t\t\t\t\t\t\t");
    line_add("word\tthing\t\t\t\t\t\t\t\t32\t0\t\t\t\t\t\t\t\t");
    table_of(table, defects);
}

// a row of a high order test table, its cells apart by tabs
static void hol_row(const char *word, const char *type, const char *bits, const char *sign, const char *crossed,
                    const char *below, const char *plus)
{
    VerbaLinea *const line = line_begun();
    mmgr_line_put(line, word);
    mmgr_line_put(line, "\t");
    mmgr_line_put(line, type);
    mmgr_line_put(line, "\t\t\t\t\t\t");
    mmgr_line_put(line, bits);
    mmgr_line_put(line, "\t");
    mmgr_line_put(line, sign);
    mmgr_line_put(line, "\t");
    mmgr_line_put(line, crossed);
    mmgr_line_put(line, "\t");
    mmgr_line_put(line, below);
    mmgr_line_put(line, "\t");
    mmgr_line_put(line, plus);
    line_ended();
}

// the head of a high order test table as the first line
static void hol_head(void)
{
    line_add("word\ttype\tnames\tselected_by_process\tselected_by_step\tselected_by_branch\t"
             "selected_by_fulltrace\tbits\tsigned\ttranspiler\t<\t+");
}

// the head of a matrix test table as the first line, with the arrow column where `arrowed`
static void asm_head(int arrowed)
{
    VerbaLinea *const line = line_begun();
    mmgr_line_put(line,
                  "mnemonic\ttable\tpast\tpresent\tpast left\tpast right\tpresent left\tpresent right\tleft\tright");
    mmgr_line_put(line, arrowed ? "\tarrow" : "");
    line_ended();
}

// a row of a matrix test table, its `count` cells apart by tabs
static void asm_row(const char *const *cells, unsigned int count)
{
    VerbaLinea *const line = line_begun();
    for (unsigned int at = 0u; at < count; at += 1u)
    {
        mmgr_line_put(line, (at == 0u) ? "" : "\t");
        mmgr_line_put(line, cells[at]);
    }
    line_ended();
}

// the reads of a table with empty lines, of a table with none, and of a name that a table does not have
static void reads_checked(void)
{
    LngNotes defects = {0};
    LngTable table = {0};
    line_add("");
    line_add("word\ttype");
    line_add("");
    line_add("a\tthing");
    table_of(&table, &defects);
    expect("a table with empty lines", &defects, EMBED_NULL, 0u);
    expect_count("a table with empty lines", table.rows, 1u);
    unsigned int count = 7u;
    const unsigned int *const rows = lng_rows_of(&table, "nothing", "a", &count);
    expect_count("the rows of a column that the head does not name", (rows == EMBED_NULL) && (count == 0u), 1u);
    LngFew operators;
    lng_operators_of(&table, 0u, &operators);
    expect_count("a table with no operator columns", operators.count, 0u);
    line_add("");
    table_of(&table, &defects);
    expect_count("a table of empty lines alone", table.rows, 0u);
    expect_count("a word of an empty set", (unsigned int)lng_words_has(EMBED_NULL, 0ULL, "a"), 0u);
    LngFew words = {0};
    lng_words_of("a__b", &words);
    static const char *const s_parts[2] = {"a", "b"};
    expect_words("a name with an empty part", words.word, words.count, s_parts, 2u);
    lng_table_free(&table);
}

// the complements of a word with two rows and of a word with two operators, and an operator cell that is not 1
static void complements_checked(void)
{
    static const char *const s_below[1] = {"<"};
    static const char *const s_geq[1] = {">="};
    static const char *const s_two[2] = {"+", "<"};
    LngNotes defects = {0};
    LngTable table = {0};
    head();
    blank("below", "doing", "", "", "", "geq", s_below, 1u);
    blank("below", "gluing", "", "", "", "geq", s_below, 1u);
    blank("geq", "doing", "", "", "", "below", s_geq, 1u);
    table_of(&table, &defects);
    lng_table_check(&table, LNG_TRANSPILER, &defects);
    expect("a complement of a word with two rows", &defects, EMBED_NULL, 0u);
    head();
    blank("below", "doing", "", "", "", "geq", s_two, 2u);
    blank("geq", "doing", "", "", "", "below", s_geq, 1u);
    line_add("odd\tdoing\t\t\t\t\t\t\t\t\t\t2\t\t\t\t\t");
    table_of(&table, &defects);
    lng_table_check(&table, LNG_TRANSPILER, &defects);
    static const char *const s_wanted[3] = {
        "odd has 2 under <, where an operator cell has 1 or nothing",
        "below complements geq, and >= does not negate + <",
        "geq complements below, and + < does not negate >=",
    };
    expect("an operator with no complement, and a cell that is not 1", &defects, s_wanted, 3u);
    lng_notes_ended(&defects);
    lng_table_free(&table);
}

// the words that the word map `text` lists checked against `things`, `doings` and `gluings`, at most one of each
static void word_map_expected(const char *label, const char *text, const char *thing, const char *doing,
                              const char *gluing)
{
    LngWords got[3] = {{EMBED_NULL, 0ULL}, {EMBED_NULL, 0ULL}, {EMBED_NULL, 0ULL}};
    const char *const wanted[3] = {thing, doing, gluing};
    lng_gnascor_lists(text, &got[0], &got[1], &got[2]);
    for (unsigned int type = 0u; type < 3u; type += 1u)
    {
        expect_words(label, got[type].word, got[type].count, &wanted[type], (wanted[type] != EMBED_NULL) ? 1u : 0u);
        lng_words_ended(&got[type]);
    }
}

// a word map with each shape of a line and of a name, and the word maps that lack a heading
static void word_maps_checked(void)
{
    word_map_expected("a word map",
                      "**Thing words.**\n| type | words |\n| --- | --- |\n|---|---|\n"
                      "| a | `one`, `Two`, `three |\n| broken\n"
                      "**Doing words.** `add`, `s b`\n**Gluing words.** `from`. `past`.\n",
                      "one", "add", "from");
    word_map_expected("names with no end", "**Thing words.**\n**Doing words.** `add\n**Gluing words.** `from` `",
                      EMBED_NULL, EMBED_NULL, "from");
    word_map_expected("no heading", "", EMBED_NULL, EMBED_NULL, EMBED_NULL);
    word_map_expected("one heading", "**Thing words.**", EMBED_NULL, EMBED_NULL, EMBED_NULL);
    word_map_expected("two headings", "**Thing words.** **Doing words.** `add`", EMBED_NULL, EMBED_NULL, EMBED_NULL);
    word_map_expected("headings in another order",
                      "**Thing words.**\n**Gluing words.** `from`.\n**Doing words.** `add`", EMBED_NULL, EMBED_NULL,
                      "from");
}

// a cross with another width, and an operator with two core ops
static void crosses_checked(void)
{
    static const char *const s_add[1] = {"+"};
    LngNotes defects = {0};
    LngNotes findings = {0};
    LngTable table = {0};
    LngTable hol = {0};
    head();
    blank("word", "thing", "32", "0", "unsigned int", "", EMBED_NULL, 0u);
    blank("add", "doing", "", "", "", "", s_add, 1u);
    table_of(&table, &defects);
    hol_head();
    hol_row("u16_t", "type", "16", "0", "word", "", "");
    hol_row("add", "core op", "", "", "", "", "1");
    hol_row("plus", "core op", "", "", "add", "", "1");
    table_of(&hol, &defects);
    lng_hol_check(&table, &hol, &defects, &findings);
    static const char *const s_width[1] = {"u16_t is 16 bits signed 0 and crosses to word, which is 32 bits signed 0"};
    static const char *const s_gap[1] = {"the transpiler's word is 32 bits signed 0, and no high order type is"};
    expect("a cross with another width", &defects, s_width, 1u);
    expect("a cross with another width", &findings, s_gap, 1u);
    lng_notes_ended(&defects);
    lng_notes_ended(&findings);

    // an operator goes through the word that its core op names, and a word of a target alone is no word for it
    LngTable words = {0};
    const char *word = EMBED_NULL;
    hol_head();
    hol_row("plus", "core op", "", "", "add", "", "1");
    table_of(&hol, &defects);
    line_add("word\ttype\ttarget\tanchor");
    line_add("add\tdoing\tqasm\tother");
    line_add("add\tdoing\t\tadd");
    table_of(&words, &defects);
    const char *const crossed[1] = {lng_g_anchor(&hol, &words, "+", &word)};
    expect_texts("a core op that names its word", crossed, 1u, &(const char *const){"add"}, 1u);
    line_add("word\ttype\ttarget\tanchor");
    line_add("add\tdoing\tqasm\tother");
    table_of(&words, &defects);
    expect_count("a word of a target alone", lng_g_anchor(&hol, &words, "+", &word) == EMBED_NULL, 1u);
    lng_table_free(&words);
    lng_table_free(&hol);
    lng_table_free(&table);
}

// a transition with a bit on one side alone, an arrow left out, a state with two transitions, and the anchors that
// give no word
static void transitions_checked(void)
{
    static const char s_matrix[] = "the state-transition matrix";
    static const char *const s_rows[7][11] = {
        {"half", s_matrix, "lead", "busy", "1", "0", "-", "-", "=", "-", "*>"},
        {"pass", s_matrix, "lead", "rite", "1", "0", "0", "1", "0", "1", ""},
        {"wait", s_matrix, "busy", "wait", "-", "-", "-", "-", "-", "-", "*>"},
        {"wait", s_matrix, "dual", "wait", "1", "1", "-", "-", "-", "-", "*>"},
        {"tilt", s_matrix, "dual", "lead", "1", "1", "1", "0", "=", "0", "->"},
        {"cold", s_matrix, "lead", "void", "1", "0", "0", "0", "0", "=", "->"},
        {"none", s_matrix, "void", "void", "0", "0", "0", "0", "", "=", "->"},
    };
    LngNotes defects = {0};
    LngNotes findings = {0};
    LngTable matrix = {0};
    LngTable words = {0};
    asm_head(1);
    for (unsigned int row = 0u; row < 7u; row += 1u)
    {
        asm_row(s_rows[row], 11u);
    }
    table_of(&matrix, &defects);
    lng_asm_check(&matrix, &defects, &findings);
    static const char *const s_arrow[1] = {
        "lead to rite in the state-transition matrix is written no arrow and its bits give x>"};
    static const char *const s_state[1] = {"wait is a state and also the mnemonic of busy to wait in the "
                                           "state-transition matrix, dual to wait in the state-transition matrix"};
    expect("an arrow left out", &defects, s_arrow, 1u);
    expect("a state with two transitions", &findings, s_state, 1u);
    lng_notes_ended(&defects);
    lng_notes_ended(&findings);

    // a word of a target gives no anchor, and two words with one anchor give none
    const char *left = EMBED_NULL;
    const char *right = EMBED_NULL;
    line_add("word\ttype\ttarget\tanchor");
    line_add("set\tdoing\t\tcopy");
    line_add("x\tdoing\tqasm\tinvert");
    line_add("not\tdoing\t\tinvert");
    table_of(&words, &defects);
    expect_count("an anchor beside a word of a target", (unsigned int)lng_asm_form(&words, &matrix, 4u, &left, &right),
                 1u);
    line_add("word\ttype\ttarget\tanchor");
    line_add("set\tdoing\t\tcopy");
    line_add("not\tdoing\t\tinvert");
    line_add("flip\tdoing\t\tinvert");
    table_of(&words, &defects);
    for (unsigned int row = 0u; row < 7u; row += 1u)
    {
        expect_count("a transition with no form", (unsigned int)lng_asm_form(&words, &matrix, row, &left, &right), 0u);
    }
    lng_table_free(&words);
    lng_table_free(&matrix);
}

// the target of a path with separators of both kinds, and of a name alone
static void targets_checked(void)
{
    char target[16];
    const char *got[1] = {target};
    static const char *const s_name[1] = {"c"};
    static const char *const s_alone[1] = {"README"};
    lng_target_of("a/b\\c.tsv", target, EMBED_SIZEOF(target));
    expect_texts("a back slash last", got, 1u, s_name, 1u);
    lng_target_of("a\\b/c.tsv", target, EMBED_SIZEOF(target));
    expect_texts("a slash last", got, 1u, s_name, 1u);
    lng_target_of("README", target, EMBED_SIZEOF(target));
    expect_texts("a name alone", got, 1u, s_alone, 1u);
}

// the probes and the expected outputs that do not go together, a type with another sign, and a row with no bridge
static void probes_checked(void)
{
    static const char *const s_add[1] = {"+"};
    LngNotes defects = {0};
    LngNotes findings = {0};
    LngTable bridge = {0};
    LngTable table = {0};
    bridge_of(&bridge, &defects);
    language_head();
    line_add("int\ttype\t\tprobe\t\tcc\t\t\t\t\t32\t0\tword\t\t\t\t\t\t");
    line_add("+\tcore op\t\t\t5\tcc\t\t\t\t\t\t\tadd\t\t\t1\t\t\t");
    table_of(&table, &defects);
    lng_target_check(&bridge, EMBED_NULL, &table, "c", &defects, &findings);
    static const char *const s_apart[3] = {
        "c's int has a probe and no expected output",
        "c's + has an expected output, and the ladder's cases give a relation's outputs",
        "c's + bridges to add, which gsm reads as add, and has no probe",
    };
    expect("probes and outputs apart", &defects, s_apart, 3u);
    lng_notes_ended(&defects);
    language_head();
    line_add("long\ttype\t\t\t32 1\tcc\t\t\t\t\t32\t1\tword\t\t\t\t\t\t");
    table_of(&table, &defects);
    lng_target_check(&bridge, EMBED_NULL, &table, "c", &defects, &findings);
    static const char *const s_sign[2] = {
        "c's long has an expected output and no probe",
        "c's long is 32 bits signed 1 and bridges to word, which is 32 bits signed 0",
    };
    expect("a type with another sign", &defects, s_sign, 2u);
    expect("a type with another sign", &findings, EMBED_NULL, 0u);
    lng_notes_ended(&defects);

    language_head();
    language_row("+", "core op", "", "cc", "", "", "add", s_add, 1u);
    language_row("+=", "core op", "", "cc", "", "", "", EMBED_NULL, 0u);
    table_of(&table, &defects);
    const LngTable *const tables[1] = {&table};
    static const char *const s_names[1] = {"c"};
    lng_targets_holes(tables, s_names, 1u, &defects, &findings);
    static const char *const s_lean[3] = {
        "theorem add : True := trivial",
        "theorem a\xc2\xb2"
        "b : True := trivial",
        "theorem \xc2\xab"
        "c\xc2\xbb",
    };
    LngWords theorems = {EMBED_NULL, 0ULL};
    lng_theorem_names(s_lean, 3u, &theorems);
    static const char *const s_theorems[3] = {"add",
                                              "a\xc2\xb2"
                                              "b",
                                              "c"};
    expect_words("a name with a character of two bytes", theorems.word, theorems.count, s_theorems, 3u);
    lng_target_proofs(&table, "c", "Lng/c_lng.lean", &theorems, &findings);
    expect("a row with no bridge", &defects, EMBED_NULL, 0u);
    expect("a row with no bridge", &findings, EMBED_NULL, 0u);
    lng_words_ended(&theorems);
    lng_table_free(&table);
    lng_table_free(&bridge);
}

// the answer of the ladder for `anchor` on two words read signed, checked against `wanted`
static void signed_expected(LadderAnchor anchor, unsigned int left, unsigned int right, unsigned int wanted)
{
    const unsigned int words[2] = {left, right};
    expect_count("a signed answer of the ladder", ladder_signed_answer((unsigned int)anchor, words), wanted);
}

// each case of the ladder against what its functions answer, the questions with no answer, and the signed answers that
// a read by hand gives
static void ladder_checked(void)
{
    for (unsigned int at = 0u; at < (unsigned int)LADDER_CASE_COUNT; at += 1u)
    {
        const LadderQuestion *const question = &s_ladder_cases[at];
        unsigned int answered = 0u;
        const int given = ladder_answer(question->anchor, question->word, question->words, &answered);
        // only the system answers a measure
        const int measured = s_ladder_measured[question->anchor];
        expect_count("a case of the ladder has an answer", (unsigned int)given, (measured != 0) ? 0u : 1u);
        expect_count("a case of the ladder", answered, (measured != 0) ? 0u : question->expected);
        expect_count("the words of a case", question->words, s_ladder_words[question->anchor]);
    }
    static const LadderAnchor s_truths[7] = {LADDER_SAME,     LADDER_LESS,  LADDER_AT_MAX, LADDER_MORE,
                                             LADDER_AT_LEAST, LADDER_APART, LADDER_ZERO};
    for (unsigned int anchor = 0u; anchor < (unsigned int)LADDER_ANCHOR_COUNT; anchor += 1u)
    {
        unsigned int truth = 0u;
        for (unsigned int one = 0u; one < 7u; one += 1u)
        {
            truth += ((unsigned int)s_truths[one] == anchor) ? 1u : 0u;
        }
        expect_count("an anchor whose answer is a truth", (unsigned int)ladder_predicate(anchor), truth);
    }
    static const unsigned int s_over_zero[2] = {5u, 0u};
    static const unsigned int s_whole_turn[2] = {9u, 32u};
    unsigned int answered = 0u;
    expect_count("a quotient over 0", (unsigned int)ladder_answer(LADDER_QUOTIENT, s_over_zero, 2u, &answered), 0u);
    expect_count("a remainder over 0", (unsigned int)ladder_answer(LADDER_REMAINDER, s_over_zero, 2u, &answered), 0u);
    expect_count("a question of no words", (unsigned int)ladder_answer(LADDER_COPY, s_over_zero, 0u, &answered), 0u);
    expect_count("a shift up by 32", (unsigned int)ladder_answer(LADDER_UP, s_whole_turn, 2u, &answered), 1u);
    expect_count("a shift up by 32", answered, 9u);
    expect_count("a shift down by 32", (unsigned int)ladder_answer(LADDER_DOWN, s_whole_turn, 2u, &answered), 1u);
    expect_count("a shift down by 32", answered, 9u);

    signed_expected(LADDER_LESS, 0xffffffffu, 0u, 0xffffffffu);
    signed_expected(LADDER_LESS, 1u, 0u, 0u);
    signed_expected(LADDER_AT_MAX, 0u, 0u, 0xffffffffu);
    signed_expected(LADDER_AT_MAX, 1u, 0xffffffffu, 0u);
    signed_expected(LADDER_MORE, 1u, 0xffffffffu, 0xffffffffu);
    signed_expected(LADDER_MORE, 0u, 0u, 0u);
    signed_expected(LADDER_AT_LEAST, 0u, 0u, 0xffffffffu);
    signed_expected(LADDER_AT_LEAST, 0xffffffffu, 0u, 0u);
    // -7 over 2 is -3 with a remainder of -1, and the lowest word over -1 wraps
    signed_expected(LADDER_QUOTIENT, 0xfffffff9u, 2u, 0xfffffffdu);
    signed_expected(LADDER_REMAINDER, 0xfffffff9u, 2u, 0xffffffffu);
    signed_expected(LADDER_QUOTIENT, 0x80000000u, 2u, 0xc0000000u);
    signed_expected(LADDER_QUOTIENT, 0x80000000u, 0xffffffffu, 0x80000000u);
    signed_expected(LADDER_REMAINDER, 0x80000000u, 0xffffffffu, 0u);
    signed_expected(LADDER_QUOTIENT, 5u, 0u, 0u);
    signed_expected(LADDER_DOWN, 0x80000000u, 4u, 0xf8000000u);
    signed_expected(LADDER_DOWN, 0x40000000u, 4u, 0x04000000u);
    signed_expected(LADDER_DOWN, 9u, 32u, 9u);
    signed_expected(LADDER_ADD, 1u, 2u, 3u);
    signed_expected(LADDER_PLACES, 1u, 1u, 0u);
}

// The refusal `name`, which ends the run with 2. A run that comes back from it ends with 3. The shell of the test reads
// the exit and the reason
static int refusal_run(const char *name)
{
    static const char *const s_suffixes[9] = {"a", "b", "c", "d", "e", "f", "g", "h", "i"};
    static const char *const s_tables[1] = {"_lng.tsv"};
    static const char *const s_folders[1] = {"src"};
    LngNotes notes = {0};
    LngPaths found[9];
    if (lng_same(name, "pool"))
    {
        (void)lng_taken(EMBED_NULL);
    }
    if (lng_same(name, "word"))
    {
        LngWord word;
        lng_word_set(&word, s_line_bytes[0], LNG_WORD_BYTES);
    }
    if (lng_same(name, "record"))
    {
        char small[4];
        VerbaLinea line = mmgr_line_over(small, EMBED_SIZEOF(small));
        mmgr_line_put(&line, "a long text");
        lng_word_kept(&line);
    }
    if (lng_same(name, "target"))
    {
        char small[4];
        lng_target_of("openqasm2_0.tsv", small, EMBED_SIZEOF(small));
    }
    if (lng_same(name, "few"))
    {
        LngFew few = {0};
        for (unsigned int at = 0u; at <= LNG_FEW_MAX; at += 1u)
        {
            lng_few_add(&few, "a", 1u);
        }
    }
    if (lng_same(name, "room"))
    {
        // a reader with no room for a record, over a source with one token
        static LngGrammar s_grammar;
        LngSource source;
        unsigned int node = 0u;
        lng_grammar_read("src/lng", "c", &s_grammar);
        lng_text_read("x", &s_grammar.signs, &source);
        LngReader reader = {.grammar = &s_grammar, .source = &source};
        (void)lng_expression_read(&reader, &node);
    }
    if (lng_same(name, "values"))
    {
        // a maker with no room for a value, over the same source
        static LngGrammar s_grammar;
        static LngMeanings s_meanings;
        LngSource source;
        LngNode node[1];
        const LngNames names = {0};
        unsigned int at = 0u;
        lng_grammar_read("src/lng", "c", &s_grammar);
        lng_meanings_read("src/lng", "c", &s_meanings);
        lng_text_read("x", &s_grammar.signs, &source);
        LngReader reader = {.grammar = &s_grammar, .source = &source, .node = node, .room = 1u};
        (void)lng_expression_read(&reader, &at);
        LngMaker maker = {.meanings = &s_meanings, .names = &names, .source = &source, .node = node};
        (void)lng_value_made(&maker, at, &at);
    }
    if (lng_same(name, "mend"))
    {
        // a defect at the first token of a stream, and a form with more tokens than it
        static LngForms s_forms;
        LngSource source;
        LngNode node[8];
        unsigned int at = 0u;
        lng_forms_read("src/lng", "c", &s_forms);
        lng_text_read("puts(\"a\");", &s_forms.grammar.signs, &source);
        LngReader reader = {.grammar = &s_forms.grammar, .source = &source, .node = node, .room = 8u};
        (void)lng_form_mended(&s_forms, &reader, &source, &at);
    }
    if (lng_same(name, "statements"))
    {
        // a reader with no room for a statement
        static LngProgram s_program;
        LngRead read = {.program = &s_program};
        (void)run_new(&read, LNG_STATEMENT_STOP, 0u, (LngSpan){"", 0u}, LNG_NO_NODE);
    }
    if (lng_same(name, "suffixes"))
    {
        lng_files_ending(s_folders, 1u, s_suffixes, 9u, found);
    }
    if (lng_same(name, "text"))
    {
        unsigned long long size = 0ULL;
        mmgr_line_put(lng_note_line(&notes), "a note");
        lng_note_ended(&notes);
        (void)lng_notes_bytes(&notes, &size);
    }
    if (lng_same(name, "walk"))
    {
        lng_files_ending(s_folders, 1u, s_tables, 1u, found);
    }
    if (lng_same(name, "runtime"))
    {
        // the runtime does not start, and the second lift asks for no second start
        LngTable none = {0};
        static const char *const s_stopped[2] = {
            "the Lean runtime did not start, and no lift goes through add",
            "the Lean runtime did not start, and no lift goes through sub",
        };
        const char *const one = lng_lift(&none, &none, "c", &none, "py", "add", &notes);
        const char *const other = lng_lift(&none, &none, "c", &none, "py", "sub", &notes);
        expect("a lift with no runtime", &notes, s_stopped, 2u);
        expect_count("a lift with no runtime", (one == EMBED_NULL) && (other == EMBED_NULL), 1u);
        lng_notes_ended(&notes);
        return (s_failures != 0u) ? 1 : 0;
    }
    return 3;
}

// The expression at the first token of the source at `path`, with the count of its tokens printed
static int first_run(const char *path)
{
    static LngGrammar s_grammar;
    LngSource source;
    unsigned int node = 0u;
    lng_grammar_read("src/lng", "c", &s_grammar);
    lng_source_read(path, &s_grammar.signs, &source);
    LngNode *const made = (LngNode *)lng_taken(platform_cell_taken(
        source.tokens * EMBED_SIZEOF(LngNode), platform_place_g_program_owner, PLATFORM_TIER_TEMPORARY));
    LngReader reader = {.grammar = &s_grammar, .source = &source, .node = made, .room = source.tokens};
    const int read = lng_expression_read(&reader, &node);
    platform_cell_released(made, platform_place_g_program_owner);
    VerbaLinea *const line = platform_line_out();
    mmgr_line_put(line, "the first expression takes ");
    mmgr_line_decimal(line, read ? reader.at : 0u, 1u);
    mmgr_line_put(line, " tokens\n");
    platform_line_out_ended();
    return 0;
}

int program_main(int argc, char **argv)
{
    if (argc > 2)
    {
        return first_run(argv[2]);
    }
    if (argc > 1)
    {
        return refusal_run(argv[1]);
    }
    LngNotes defects = {0};
    LngNotes findings = {0};
    LngTable table = {0};

    clean();
    table_of(&table, &defects);
    expect_count("a clean table reads whole", table.rows, 5u);
    expect("a clean table reads whole", &defects, EMBED_NULL, 0u);
    lng_table_check(&table, LNG_TRANSPILER, &defects);
    expect("a clean table has no defect", &defects, EMBED_NULL, 0u);
    lng_table_findings(&table, &findings);
    expect("a clean table has no finding", &findings, EMBED_NULL, 0u);

    clean();
    line_add("short\tthing");
    table_of(&table, &defects);
    static const char *const s_short[1] = {"line 7 has 2 cells where the head has 17"};
    expect("a short row is a defect", &defects, s_short, 1u);
    lng_notes_ended(&defects);

    {
        static const char *const s_below[1] = {"<"};
        static const char *const s_geq[1] = {">="};
        static const char *const s_add[1] = {"+"};
        head();
        blank("below", "doing", "", "", "", "geq", s_below, 1u);
        blank("geq", "doing", "", "", "", "add", s_geq, 1u);
        blank("add", "doing", "", "", "", "", s_add, 1u);
        blank("add", "doing", "", "", "", "", s_add, 1u);
        blank("word", "noun", "", "", "", "", EMBED_NULL, 0u);
        table_of(&table, &defects);
        lng_table_check(&table, LNG_TRANSPILER, &defects);
        static const char *const s_wanted[4] = {
            "add doing is listed twice",
            "word has the type noun, which no table names",
            "below complements geq, which does not complement it back",
            "geq complements add, which does not complement it back",
        };
        expect("each defect of a broken table", &defects, s_wanted, 4u);
        lng_notes_ended(&defects);
    }

    {
        static const char *const s_below[1] = {"<"};
        static const char *const s_plus[1] = {"+"};
        head();
        blank("below", "doing", "", "", "", "geq", s_below, 1u);
        blank("geq", "doing", "", "", "", "below", s_plus, 1u);
        table_of(&table, &defects);
        lng_table_check(&table, LNG_TRANSPILER, &defects);
        static const char *const s_wanted[2] = {
            "below complements geq, and + does not negate <",
            "geq complements below, and < does not negate +",
        };
        expect("a complement that does not negate", &defects, s_wanted, 2u);
        lng_notes_ended(&defects);
    }

    {
        static const char *const s_minus[1] = {"-"};
        static const char *const s_and[1] = {"&"};
        static const char *const s_both[1] = {"&&"};
        head();
        blank("subtract", "doing", "", "", "", "", s_minus, 1u);
        blank("borrow", "doing", "", "", "", "", s_minus, 1u);
        blank("and", "doing", "", "", "", "", s_and, 1u);
        blank("and", "gluing", "", "", "", "", s_both, 1u);
        table_of(&table, &defects);
        lng_table_findings(&table, &findings);
        static const char *const s_wanted[2] = {
            "subtract, borrow are doing words that all mean -",
            "and is doing meaning & and gluing meaning &&",
        };
        expect("synonyms and a homonym", &findings, s_wanted, 2u);
        lng_notes_ended(&findings);
    }

    {
        LngFew words;
        words.count = 0u;
        lng_words_of("test_signed_word_below_and", &words);
        static const char *const s_compound[5] = {"test", "signed", "word", "below", "and"};
        expect_words("words of a compound", words.word, words.count, s_compound, 5u);
        words.count = 0u;
        lng_words_of("probe_sm_86", &words);
        static const char *const s_numbered[2] = {"probe", "sm"};
        expect_words("words skip numbers", words.word, words.count, s_numbered, 2u);
    }

    LngTable hol = {0};
    {
        static const char *const s_add[1] = {"+"};
        head();
        blank("word", "thing", "32", "0", "unsigned int", "", EMBED_NULL, 0u);
        blank("add", "doing", "", "", "", "", s_add, 1u);
        table_of(&table, &defects);
        hol_head();
        hol_row("u32_t", "type", "32", "0", "word", "", "");
        hol_row("plus", "plain", "", "", "add", "", "1");
        table_of(&hol, &defects);
        lng_hol_check(&table, &hol, &defects, &findings);
        expect("a cross that agrees", &defects, EMBED_NULL, 0u);
        expect("a cross that agrees", &findings, EMBED_NULL, 0u);

        hol_head();
        hol_row("i32_t", "type", "32", "1", "word", "", "");
        hol_row("u16_t", "type", "16", "0", "halfword", "", "");
        table_of(&hol, &defects);
        lng_hol_check(&table, &hol, &defects, &findings);
        static const char *const s_crossed[2] = {
            "i32_t is 32 bits signed 1 and crosses to word, which is 32 bits signed 0",
            "u16_t crosses to halfword, which the transpiler has no word for",
        };
        static const char *const s_gaps[2] = {
            "the transpiler's word is 32 bits signed 0, and no high order type is",
            "the high order language has no word for +, which the transpiler means by add",
        };
        expect("a cross that disagrees and a gap", &defects, s_crossed, 2u);
        expect("a cross that disagrees and a gap", &findings, s_gaps, 2u);
        lng_notes_ended(&defects);
        lng_notes_ended(&findings);
    }

    {
        static const char *const s_add[1] = {"+"};
        static const char *const s_below[1] = {"<"};
        hol_head();
        hol_row("add", "core op", "", "", "", "", "1");
        hol_row("lt", "core op", "", "", "", "1", "");
        hol_row("u32_t", "type", "32", "0", "word", "", "");
        table_of(&hol, &defects);
        head();
        blank("word", "thing", "32", "0", "unsigned int", "", EMBED_NULL, 0u);
        blank("add", "doing", "", "", "", "", s_add, 1u);
        blank("below", "doing", "", "", "", "", s_below, 1u);
        table_of(&table, &defects);
        lng_hol_check(&table, &hol, &defects, &findings);
        static const char *const s_wanted[1] = {"the transpiler names < below where the core op is lt"};
        expect("a doing word named apart from its core op", &defects, EMBED_NULL, 0u);
        expect("a doing word named apart from its core op", &findings, s_wanted, 1u);
        lng_notes_ended(&findings);
    }

    static const char s_matrix[] = "the state-transition matrix";
    LngTable matrix = {0};
    {
        static const char *const s_core[10] = {"core", s_matrix, "lead", "lead", "1", "0", "1", "0", "=", "="};
        static const char *const s_rite[10] = {"core", s_matrix, "rite", "rite", "0", "1", "0", "1", "=", "="};
        asm_head(0);
        asm_row(s_core, 10u);
        asm_row(s_rite, 10u);
        table_of(&matrix, &defects);
        lng_asm_check(&matrix, &defects, &findings);
        expect("a matrix with nothing to find", &defects, EMBED_NULL, 0u);
        expect("a matrix with nothing to find", &findings, EMBED_NULL, 0u);
    }

    {
        static const char *const s_rows[6][10] = {
            {"core", s_matrix, "lead", "lead", "1", "0", "1", "0", "=", "="},
            {"surv", s_matrix, "rite", "rite", "0", "1", "0", "1", "=", "="},
            {"drop", s_matrix, "dual", "lead", "1", "1", "1", "0", "=", "0"},
            {"drop", s_matrix, "dual", "void", "1", "1", "0", "0", "0", "0"},
            {"halt", s_matrix, "dual", "void", "1", "1", "0", "0", "0", "0"},
            {"wait", s_matrix, "busy", "wait", "-", "-", "-", "-", "-", "-"},
        };
        asm_head(0);
        for (unsigned int row = 0u; row < 6u; row += 1u)
        {
            asm_row(s_rows[row], 10u);
        }
        table_of(&matrix, &defects);
        lng_asm_check(&matrix, &defects, &findings);
        static const char *const s_wanted_defects[1] = {
            "the state-transition matrix names dual to void both drop and halt"};
        static const char *const s_wanted_findings[3] = {
            "wait is a state and also the mnemonic of busy to wait in the state-transition matrix",
            "drop does left 0 right 0, left = right 0 to the pair",
            "the state-transition matrix names lead to lead core and its mirror rite to rite surv",
        };
        expect("each thing a matrix gets wrong", &defects, s_wanted_defects, 1u);
        expect("each thing a matrix gets wrong", &findings, s_wanted_findings, 3u);
        lng_notes_ended(&defects);
        lng_notes_ended(&findings);
    }

    {
        static const char *const s_rows[4][11] = {
            {"pass", s_matrix, "lead", "rite", "1", "0", "0", "1", "0", "1", "x>"},
            {"drop", s_matrix, "lead", "void", "1", "0", "0", "0", "0", "=", "->"},
            {"sync", s_matrix, "busy", "dual", "-", "-", "1", "1", "-", "-", "*>"},
            {"core", "the branch pair", "lead", "void", "1", "0", "0", "0", "-", "-", ""},
        };
        asm_head(1);
        for (unsigned int row = 0u; row < 4u; row += 1u)
        {
            asm_row(s_rows[row], 11u);
        }
        table_of(&matrix, &defects);
        lng_asm_check(&matrix, &defects, &findings);
        expect("each arrow its bits give", &defects, EMBED_NULL, 0u);
        expect("each arrow its bits give", &findings, EMBED_NULL, 0u);

        // the transpiler forms: a side that keeps its bit is copy, and one that reaches the other bit is invert
        LngTable words = {0};
        line_add("word\ttype\ttarget\tanchor");
        line_add("set\tdoing\t\tcopy");
        line_add("not\tdoing\t\tinvert");
        table_of(&words, &defects);
        const char *left = EMBED_NULL;
        const char *right = EMBED_NULL;
        static char s_formed[4][64];
        const char *formed_texts[4];
        for (unsigned int row = 0u; row < 4u; row += 1u)
        {
            const int formed = lng_asm_form(&words, &matrix, row, &left, &right);
            VerbaLinea formed_line = mmgr_line_over(s_formed[row], EMBED_SIZEOF(s_formed[row]));
            mmgr_line_put(&formed_line, s_rows[row][0]);
            mmgr_line_put(&formed_line, " ");
            mmgr_line_put(&formed_line, formed ? left : "-");
            mmgr_line_put(&formed_line, " ");
            mmgr_line_put(&formed_line, formed ? right : "-");
            (void)mmgr_line_finish(&formed_line);
            formed_texts[row] = s_formed[row];
        }
        static const char *const s_forms[4] = {"pass not not", "drop not set", "sync - -", "core - -"};
        expect_texts("each transition's transpiler form", formed_texts, 4u, s_forms, 4u);
        const unsigned int formed = lng_asm_forms(&words, &matrix, &defects, &findings);
        static const char *const s_holes[2] = {
            "core has no transpiler form: no transition of it gives each side a bit",
            "sync has no transpiler form: no transition of it gives each side a bit",
        };
        expect_count("the mnemonics with a transpiler form", formed, 2u);
        expect("the mnemonics with a transpiler form", &defects, EMBED_NULL, 0u);
        expect("the mnemonics with no transpiler form", &findings, s_holes, 2u);
        lng_notes_ended(&findings);

        // with no word for invert, each side that reaches the other bit is a defect
        line_add("word\ttype\ttarget\tanchor");
        line_add("set\tdoing\t\tcopy");
        table_of(&words, &defects);
        lng_asm_forms(&words, &matrix, &defects, &findings);
        static const char *const s_unanchored[3] = {
            "lead to rite in the state-transition matrix takes the anchor invert, and no one transpiler word has it",
            "lead to rite in the state-transition matrix takes the anchor invert, and no one transpiler word has it",
            "lead to void in the state-transition matrix takes the anchor invert, and no one transpiler word has it",
        };
        expect("a side anchor no transpiler word has", &defects, s_unanchored, 3u);
        lng_notes_ended(&defects);
        lng_notes_ended(&findings);
        lng_table_free(&words);

        // the .g operators: + through its core op add to the anchor add, and < through lt, whose transpiler word has
        // no anchor
        LngTable hol_words = {0};
        hol_head();
        hol_row("u32_t", "type", "32", "0", "word", "", "");
        hol_row("add", "core op", "", "", "", "", "1");
        hol_row("lt", "core op", "", "", "", "1", "");
        table_of(&hol_words, &defects);
        line_add("word\ttype\ttarget\tanchor");
        line_add("add\tdoing\t\tadd");
        line_add("lt\tdoing\t\t");
        table_of(&words, &defects);
        const char *word = EMBED_NULL;
        static char s_read[2][64];
        const char *read_texts[2];
        const char *const plus = lng_g_anchor(&hol_words, &words, "+", &word);
        VerbaLinea plus_line = mmgr_line_over(s_read[0], EMBED_SIZEOF(s_read[0]));
        mmgr_line_put(&plus_line, (word != EMBED_NULL) ? word : "-");
        mmgr_line_put(&plus_line, " ");
        mmgr_line_put(&plus_line, (plus != EMBED_NULL) ? plus : "-");
        (void)mmgr_line_finish(&plus_line);
        const char *const below = lng_g_anchor(&hol_words, &words, "<", &word);
        VerbaLinea below_line = mmgr_line_over(s_read[1], EMBED_SIZEOF(s_read[1]));
        mmgr_line_put(&below_line, (word != EMBED_NULL) ? word : "-");
        mmgr_line_put(&below_line, " ");
        mmgr_line_put(&below_line, (below != EMBED_NULL) ? below : "-");
        (void)mmgr_line_finish(&below_line);
        read_texts[0] = s_read[0];
        read_texts[1] = s_read[1];
        static const char *const s_read_wanted[2] = {"add add", "lt -"};
        expect_texts("a .g operator compiled to its anchor", read_texts, 2u, s_read_wanted, 2u);
        const unsigned int compiled = lng_g_bindings(&hol_words, &words, &findings);
        static const char *const s_unbound[1] = {"the .g operator < reads lt, which has no gsm cases"};
        expect_count("the .g operators with gsm", compiled, 1u);
        expect("a .g operator with no gsm", &findings, s_unbound, 1u);
        lng_notes_ended(&defects);
        lng_notes_ended(&findings);
        lng_table_free(&words);
        lng_table_free(&hol_words);
    }

    {
        static const char *const s_rows[3][11] = {
            {"pass", s_matrix, "lead", "rite", "1", "0", "0", "1", "0", "1", "->"},
            {"drop", s_matrix, "lead", "void", "1", "0", "0", "0", "0", "=", "x>"},
            {"core", "the branch pair", "lead", "void", "1", "0", "0", "0", "-", "-", "*>"},
        };
        asm_head(1);
        for (unsigned int row = 0u; row < 3u; row += 1u)
        {
            asm_row(s_rows[row], 11u);
        }
        table_of(&matrix, &defects);
        lng_asm_check(&matrix, &defects, &findings);
        static const char *const s_wanted[3] = {
            "lead to rite in the state-transition matrix is written -> and its bits give x>",
            "lead to void in the state-transition matrix is written x> and its bits give ->",
            "lead to void in the branch pair is written *> and its bits give none",
        };
        expect("arrows their bits do not give", &defects, s_wanted, 3u);
        lng_notes_ended(&defects);
        lng_notes_ended(&findings);
    }

    {
        // the target of a file is its name without its folders and its extension
        char target[16];
        const char *got[1] = {target};
        lng_target_of("src/table/openqasm2_0.tsv", target, EMBED_SIZEOF(target));
        static const char *const s_qasm[1] = {"openqasm2_0"};
        expect_texts("the target of a path", got, 1u, s_qasm, 1u);
        lng_target_of("table\\sm_86.tsv", target, EMBED_SIZEOF(target));
        static const char *const s_part[1] = {"sm_86"};
        expect_texts("the target of a path with back slashes", got, 1u, s_part, 1u);
        lng_target_of("ope.tsv", target, 4u);
        static const char *const s_whole[1] = {"ope"};
        expect_texts("the target that fills its room", got, 1u, s_whole, 1u);
    }

    {
        // a target's word and the transpiler's word of the same letters are two words
        static const char *const s_add[1] = {"+"};
        target_head();
        target_row("t", "thing", "", "", "", EMBED_NULL, 0u);
        target_row("t", "doing", "qasm", "", "", EMBED_NULL, 0u);
        target_row("add", "doing", "", "", "", s_add, 1u);
        target_row("add", "doing", "qasm", "", "", EMBED_NULL, 0u);
        table_of(&table, &defects);
        lng_table_check(&table, LNG_TRANSPILER, &defects);
        expect("a word in two targets is no defect", &defects, EMBED_NULL, 0u);
        lng_table_findings(&table, &findings);
        expect("a word in two targets has one meaning in each", &findings, EMBED_NULL, 0u);
        lng_notes_ended(&findings);

        target_head();
        target_row("add", "doing", "", "", "", s_add, 1u);
        target_row("add", "doing", "qasm", "", "", EMBED_NULL, 0u);
        target_row("add", "doing", "qasm", "", "", EMBED_NULL, 0u);
        table_of(&table, &defects);
        lng_table_check(&table, LNG_TRANSPILER, &defects);
        static const char *const s_twice[1] = {"add doing of qasm is listed twice"};
        expect("a row listed twice in one target", &defects, s_twice, 1u);
        lng_notes_ended(&defects);
    }

    {
        // the cross reads the transpiler's own things, and no target's thing
        static const char *const s_add[1] = {"+"};
        target_head();
        target_row("word", "thing", "", "32", "0", EMBED_NULL, 0u);
        target_row("add", "doing", "", "", "", s_add, 1u);
        target_row("pi", "thing", "qasm", "", "", EMBED_NULL, 0u);
        table_of(&table, &defects);
        hol_head();
        hol_row("u32_t", "type", "32", "0", "word", "", "");
        hol_row("plus", "plain", "", "", "add", "", "1");
        hol_row("angle", "type", "64", "1", "pi", "", "");
        table_of(&hol, &defects);
        lng_hol_check(&table, &hol, &defects, &findings);
        static const char *const s_crossed[1] = {"angle crosses to pi, which the transpiler has no word for"};
        expect("a cross into a target's thing", &defects, s_crossed, 1u);
        expect("a cross into a target's thing", &findings, EMBED_NULL, 0u);
        lng_notes_ended(&defects);
        lng_notes_ended(&findings);
    }

    {
        // a language's table whose rows each bridge to a transpiler word, every row witnessed
        static const char *const s_add[1] = {"+"};
        LngTable bridge = {0};
        bridge_of(&bridge, &defects);
        language_head();
        language_row("+", "core op", "", "cc", "", "", "add", s_add, 1u);
        language_row("uint32_t", "type", "32 0", "cc", "32", "0", "word", EMBED_NULL, 0u);
        table_of(&table, &defects);
        lng_target_check(&bridge, EMBED_NULL, &table, "c", &defects, &findings);
        expect("a clean language table", &defects, EMBED_NULL, 0u);
        expect("a clean language table", &findings, EMBED_NULL, 0u);
        lng_table_free(&bridge);
    }

    {
        // each defect of a language's table, and a row with no witness
        static const char *const s_add[1] = {"+"};
        static const char *const s_minus[1] = {"-"};
        LngTable bridge = {0};
        bridge_of(&bridge, &defects);
        language_head();
        language_row("+", "verb", "", "cc", "", "", "add", s_add, 1u);
        language_row("*", "core op", "", "cc", "", "", "mul", EMBED_NULL, 0u);
        language_row("-", "core op", "", "", "", "", "add", s_minus, 1u);
        language_row("uint16_t", "type", "16 0", "", "16", "0", "word", EMBED_NULL, 0u);
        language_row("+=", "core op", "", "", "", "", "", EMBED_NULL, 0u);
        table_of(&table, &defects);
        lng_target_check(&bridge, EMBED_NULL, &table, "c", &defects, &findings);
        static const char *const s_defects[5] = {
            "c's + has the type verb, which no table names",
            "c bridges to add twice",
            "c's - marks -, and its bridge add does not",
            "c's uint16_t is 16 bits signed 0 and bridges to word, which is 32 bits signed 0",
            "c's += bridges to no transpiler word, and no lift takes it to gsm",
        };
        static const char *const s_holes[3] = {
            "c's * bridges to mul, which has no gsm cases, and no lift goes through it",
            "c's - for add has no witness, and no lift goes through it",
            "c's uint16_t for word has no witness, and no lift goes through it",
        };
        expect("each defect of a language table", &defects, s_defects, 5u);
        expect("each hole of a language table", &findings, s_holes, 3u);
        lng_notes_ended(&defects);
        lng_notes_ended(&findings);
        lng_table_free(&bridge);
    }

    {
        // each defect of a compound, and a compound as a bridge word
        LngTable bridge = {0};
        LngTable compounds = {0};
        bridge_of(&bridge, &defects);
        hol_head();
        hol_row("add_word", "thing", "", "", "", "", "");
        hol_row("add_wide", "thing", "", "", "", "", "");
        hol_row("add", "thing", "", "", "", "", "");
        hol_row("word_add", "thing", "", "", "", "", "");
        hol_row("word_add", "thing", "", "", "", "", "");
        table_of(&compounds, &defects);
        lng_compounds_check(&bridge, &compounds, &defects);
        static const char *const s_compounds[4] = {
            "the compound add_wide has the part wide, which the transpiler has no word for",
            "the compound add is a word of the transpiler too",
            "the compound add has one part",
            "the compound word_add has two rows",
        };
        expect("each defect of a compound", &defects, s_compounds, 4u);
        lng_notes_ended(&defects);
        language_head();
        language_row("//", "plain", "", "cc", "", "", "add_word", EMBED_NULL, 0u);
        language_row("#", "plain", "", "cc", "", "", "add_byte", EMBED_NULL, 0u);
        table_of(&table, &defects);
        lng_target_check(&bridge, &compounds, &table, "c", &defects, &findings);
        static const char *const s_unknown[1] = {"c's # bridges to add_byte, which the transpiler has no word for"};
        expect("a compound as a bridge word", &defects, s_unknown, 1u);
        expect("a compound as a bridge word", &findings, EMBED_NULL, 0u);
        lng_notes_ended(&defects);
        lng_table_free(&compounds);
        lng_table_free(&bridge);
    }

    {
        // the holes between two languages, and a lift through the bridge
        static const char *const s_add[1] = {"+"};
        static const char *const s_minus[1] = {"-"};
        LngTable bridge = {0};
        LngTable c = {0};
        LngTable py = {0};
        bridge_of(&bridge, &defects);
        language_head();
        language_row("+", "core op", "", "cc", "", "", "add", s_add, 1u);
        language_row("-", "core op", "", "cc", "", "", "sub", s_minus, 1u);
        language_row("*", "core op", "", "", "", "", "mul", EMBED_NULL, 0u);
        language_row("uint32_t", "type", "32 0", "cc", "32", "0", "word", EMBED_NULL, 0u);
        table_of(&c, &defects);
        language_head();
        language_row("+", "core op", "", "python", "", "", "add", s_add, 1u);
        language_row("uint32_t", "type", "32 1", "python", "32", "0", "word", EMBED_NULL, 0u);
        table_of(&py, &defects);
        const LngTable *const s_tables[2] = {&c, &py};
        static const char *const s_names[2] = {"c", "py"};
        lng_targets_holes(s_tables, s_names, 2u, &defects, &findings);
        static const char *const s_disagree[1] = {"c expects 32 0 for word, and py expects 32 1"};
        static const char *const s_missing[2] = {"py has no row for mul, which c bridges to",
                                                 "py has no row for sub, which c bridges to"};
        expect("two languages that disagree", &defects, s_disagree, 1u);
        expect("a bridge word one language lacks", &findings, s_missing, 2u);
        lng_notes_ended(&defects);
        lng_notes_ended(&findings);

        LngNotes refusals = {0};
        const char *const lifted = lng_lift(&bridge, &c, "c", &py, "py", "add", &refusals);
        const char *const got[1] = {(lifted != EMBED_NULL) ? lifted : "(refused)"};
        static const char *const s_lifted[1] = {"+"};
        expect_texts("a lift of add from c to py", got, 1u, s_lifted, 1u);
        expect("a lift of add from c to py", &refusals, EMBED_NULL, 0u);
        static const char *const s_refused[4] = {
            "py has no row for sub",
            "mul has no gsm cases, and no lift goes through it",
            "the transpiler has no word div, and no lift goes through it",
            "the transpiler has no word ad, and no lift goes through it",
        };
        const char *const no_row = lng_lift(&bridge, &c, "c", &py, "py", "sub", &refusals);
        const char *const no_gsm = lng_lift(&bridge, &c, "c", &py, "py", "mul", &refusals);
        const char *const no_word = lng_lift(&bridge, &c, "c", &py, "py", "div", &refusals);
        // a typo of add halts the lift, as every word outside the tables does
        const char *const typo = lng_lift(&bridge, &c, "c", &py, "py", "ad", &refusals);
        expect("each lift that refuses", &refusals, s_refused, 4u);
        expect_count(
            "each lift that refuses",
            (no_row == EMBED_NULL) && (no_gsm == EMBED_NULL) && (no_word == EMBED_NULL) && (typo == EMBED_NULL), 1u);
        lng_notes_ended(&refusals);

        language_head();
        language_row("+", "core op", "", "", "", "", "add", s_add, 1u);
        table_of(&py, &defects);
        const char *const unwitnessed = lng_lift(&bridge, &c, "c", &py, "py", "add", &refusals);
        static const char *const s_hole[1] = {"py's + for add has no witness"};
        expect("a lift into a hole", &refusals, s_hole, 1u);
        expect_count("a lift into a hole", unwitnessed == EMBED_NULL, 1u);
        lng_notes_ended(&refusals);

        // the proofs: the theorem names of a Lean file, one in guillemets, and a def that is no theorem
        static const char *const s_lean[4] = {
            "theorem add (a b : Word) : True := trivial",
            "theorem \xc2\xab"
            "not"
            "\xc2\xbb (a : Word) : True := trivial",
            "def sub := 0",
            "  theorem inner : True := trivial",
        };
        LngWords theorems = {EMBED_NULL, 0ULL};
        lng_theorem_names(s_lean, 4u, &theorems);
        static const char *const s_named[2] = {"add", "not"};
        expect_words("the theorems of a Lean file", theorems.word, theorems.count, s_named, 2u);
        // a witnessed relation with a theorem, one with none, a type and a hole: only the second is a finding
        language_head();
        language_row("+", "core op", "", "python", "", "", "add", s_add, 1u);
        language_row("-", "core op", "", "python", "", "", "sub", EMBED_NULL, 0u);
        language_row("uint32_t", "type", "32 0", "python", "32", "0", "word", EMBED_NULL, 0u);
        language_row("*", "core op", "", "", "", "", "mul", EMBED_NULL, 0u);
        table_of(&py, &defects);
        lng_target_proofs(&py, "py", "Lng/py_lng.lean", &theorems, &findings);
        static const char *const s_unproven[1] = {"py's - for sub has no proof in Lng/py_lng.lean"};
        expect("a witnessed relation with no theorem", &findings, s_unproven, 1u);
        lng_notes_ended(&findings);
        lng_target_proofs(&py, "py", "Lng/py_lng.lean", EMBED_NULL, &findings);
        static const char *const s_no_file[1] = {"py has no proof file, Lng/py_lng.lean"};
        expect("a target with no Lean file", &findings, s_no_file, 1u);
        lng_notes_ended(&findings);
        lng_words_ended(&theorems);
        lng_notes_ended(&defects);
        lng_table_free(&py);
        lng_table_free(&c);
        lng_table_free(&bridge);
    }

    lng_table_free(&matrix);
    lng_table_free(&hol);
    lng_table_free(&table);
    reads_checked();
    complements_checked();
    word_maps_checked();
    crosses_checked();
    transitions_checked();
    targets_checked();
    probes_checked();
    ladder_checked();
    {
        VerbaLinea *const output_line = platform_line_out();
        mmgr_line_decimal(output_line, s_failures, 1u);
        mmgr_line_put(output_line, " failures");
        mmgr_line_ch(output_line, '\n');
        platform_line_out_ended();
    }
    return (s_failures != 0u) ? 1 : 0;
}
