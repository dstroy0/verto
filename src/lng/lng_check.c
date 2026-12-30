// verto - Copyright (C) 2026 Douglas Quigg (dstroy0) <dquigg123@gmail.com>
// SPDX-License-Identifier: AGPL-3.0-or-later OR LicenseRef-Commercial OR LicenseRef-Educational
// lng_check.c: the check of the three language tables against each other (lng.h). lng_check.sh
// runs it from the top of the tree.
//
//     src/lng/lng_check.sh
//
// The check prints each defect, and the run exits 1 where it finds one. A finding does not fail the run. The run exits
// 2 where it cannot read a table or gnascor, or where a text passes the bound of its record
#include "base/error_frame/error_note.h"
#include "file_defs/qry/writer/qry_member.h"
#include "lng_internal.h"

#define LNG_GNASCOR "theory/workbooks/transpiler/gnascor.md"
#define LNG_LADDER "includes/compute/transpiler/transpiler_ladder/transpiler_ladder_calls.h"

static KfileLines s_file;

// the file at `path` read into s_file, or the run ended where it contains no line
static void lng_check_read(const char *path)
{
    if (!kfile_lines_read(&s_file, path) || (s_file.lines == 0u))
    {
        {
            EngineNote engine_note;
            engine_note_begun(&engine_note);
            mmgr_line_put(&engine_note.line, "lng_check: ");
            mmgr_line_put(&engine_note.line, path);
            mmgr_line_put(&engine_note.line, " could not be read");
            mmgr_line_ch(&engine_note.line, '\n');
            engine_note_written(&engine_note);
        }
        platform_process_ended(2);
    }
}

// every line of `file`, read from `path`, copied into `lines` (kfile_lines_table), or the run ended where a line does
// not read. The caller frees `lines` before its function returns
static void lng_check_lines(KfileLines *file, const char *path, KfileLineTable *lines)
{
    if (!kfile_lines_table(file, lines))
    {
        {
            EngineNote engine_note;
            engine_note_begun(&engine_note);
            mmgr_line_put(&engine_note.line, "lng_check: the lines of ");
            mmgr_line_put(&engine_note.line, path);
            mmgr_line_put(&engine_note.line, " could not be read");
            mmgr_line_ch(&engine_note.line, '\n');
            engine_note_written(&engine_note);
        }
        platform_process_ended(2);
    }
}

// the table at `path` read into `table`, the defects of its form put into `defects`
static void lng_check_table(const char *path, LngTable *table, LngNotes *defects)
{
    lng_check_read(path);
    KfileLineTable lines = {0};
    lng_check_lines(&s_file, path, &lines);
    lng_table_read(lines.line, lines.lines, table, defects);
    kfile_line_table_free(&lines);
}

// The anchors of the ladder in s_file, the text of each `anchor_(NAME, "text"`, into `anchors` where it is not
// EMBED_NULL. The answer is their count
static unsigned long long lng_ladder_anchors(LngWord *anchors)
{
    unsigned long long count = 0ULL;
    KfileLinesWalk walk = {0};
    for (unsigned int line = 0u; line < s_file.lines; line += 1u)
    {
        const char *const text_line = kfile_lines_line(&s_file, &walk, line);
        const char *const opened =
            (text_line == EMBED_NULL)
                ? EMBED_NULL
                : EMBED_CALL(cellul.find, CatenaFinitaCfg, .src = text_line, .cap = PLATFORM_TEXT_TO_TERMINATOR,
                             .other = "anchor_(", .other_cap = PLATFORM_TEXT_TO_TERMINATOR, .ci = EMBED_FALSE);
        const char *const quote = (opened != EMBED_NULL) ? EMBED_CALL(cellul.chr, CatenaFinitaCfg, .src = opened,
                                                                      .cap = PLATFORM_TEXT_TO_TERMINATOR, .byte = '"')
                                                         : EMBED_NULL;
        const char *const closed = (quote != EMBED_NULL) ? EMBED_CALL(cellul.chr, CatenaFinitaCfg, .src = quote + 1,
                                                                      .cap = PLATFORM_TEXT_TO_TERMINATOR, .byte = '"')
                                                         : EMBED_NULL;
        if (closed != EMBED_NULL)
        {
            if (anchors != EMBED_NULL)
            {
                // the close lies after the open quote of the same line
                lng_word_set(&anchors[count], quote + 1, (embed_word)(closed - quote - 1));
            }
            count += 1ULL;
        }
    }
    kfile_lines_walk_end(&walk);
    return count;
}

// the notes of `notes`, each on its own line of the output stream after `mark`
static void lng_notes_said(LngNotes *notes, const char *mark)
{
    unsigned long long size = 0ULL;
    const char *const bytes = lng_notes_bytes(notes, &size);
    // the notes are at most LNG_NOTES_MAX bytes, which an embed_word counts
    embed_word at = 0u;
    while (at < (embed_word)size)
    {
        const char *const end = (const char *)EMBED_CALL(memor.chr, MemoriaCfg, .src = &bytes[at],
                                                         .bytes = (embed_word)size - at, .val = '\n');
        // each note ends at a line feed inside the text, at or above `at`
        const embed_word length = (end != EMBED_NULL) ? (embed_word)(end - &bytes[at]) : ((embed_word)size - at);
        VerbaLinea *const output_line = platform_line_out();
        mmgr_line_put(output_line, mark);
        mmgr_line_put_n(output_line, &bytes[at], length);
        mmgr_line_ch(output_line, '\n');
        platform_line_out_ended();
        at += length + 1u;
    }
}

int program_main(int argc, char **argv)
{
    (void)argc;
    (void)argv;
    LngNotes defects = {0};
    LngNotes findings = {0};
    LngTable table = {0};
    LngTable compounds = {0};
    LngTable hol = {0};
    LngTable asm_table = {0};
    lng_check_table("src/lng/transpiler_lng.tsv", &table, &defects);
    lng_table_check(&table, LNG_TRANSPILER, &defects);
    // each anchor a row names is an anchor of the ladder, the text of an `anchor_(NAME, "text"` of
    // transpiler_ladder_calls.h
    lng_check_read(LNG_LADDER);
    LngWords ladder_anchors = {EMBED_NULL, 0ULL};
    ladder_anchors.word = lng_words_taken(lng_ladder_anchors(EMBED_NULL));
    ladder_anchors.count = lng_words_settled(ladder_anchors.word, lng_ladder_anchors(ladder_anchors.word));
    for (unsigned int row = 0u; row < table.rows; row += 1u)
    {
        const char *const anchor = lng_cell(&table, row, "anchor");
        if ((anchor != EMBED_NULL) && (anchor[0] != '\0') &&
            !lng_words_has(ladder_anchors.word, ladder_anchors.count, anchor))
        {
            VerbaLinea *const note = lng_note_line(&defects);
            mmgr_line_put(note, lng_cell(&table, row, "word"));
            mmgr_line_put(note, " has the anchor ");
            mmgr_line_put(note, anchor);
            mmgr_line_put(note, ", which the ladder has no anchor for");
            lng_note_ended(&defects);
        }
    }
    lng_words_ended(&ladder_anchors);
    lng_table_findings(&table, &findings);
    lng_check_table("src/lng/compound_lng.tsv", &compounds, &defects);
    lng_compounds_check(&table, &compounds, &defects);
    lng_check_table("src/lng/gnascor_hol_lng.tsv", &hol, &defects);
    lng_table_check(&hol, LNG_HIGH_ORDER, &defects);
    lng_table_findings(&hol, &findings);
    lng_check_table("src/lng/gnascor_asm_lng.tsv", &asm_table, &defects);

    static const char *const s_folders[2] = {"src", "utils"};
    static const char *const s_suffixes[1] = {"_lng.tsv"};
    LngPaths found[1];
    lng_files_ending(s_folders, 2u, s_suffixes, 1u, found);

    // gnascor's word map, read whole
    lng_check_read(LNG_GNASCOR);
    static char s_text_bytes[QRY_WRITER_RING_BYTES / 2ULL];
    embed_word joined = 0u;
    KfileLinesWalk walk = {0};
    for (unsigned int line = 0u; line < s_file.lines; line += 1u)
    {
        const char *const text_line = kfile_lines_line(&s_file, &walk, line);
        joined = verba_textus.put(&(VerbaTextusCfg){.out = s_text_bytes,
                                                    .cap = EMBED_SIZEOF(s_text_bytes),
                                                    .at = joined,
                                                    .text = (text_line != EMBED_NULL) ? text_line : ""});
        joined = verba_littera.ch(
            &(VerbaLitteraCfg){.out = s_text_bytes, .cap = EMBED_SIZEOF(s_text_bytes), .at = joined, .ch = '\n'});
    }
    kfile_lines_walk_end(&walk);
    (void)verba_finis.finish(&(VerbaFinisCfg){.out = s_text_bytes, .cap = EMBED_SIZEOF(s_text_bytes), .at = joined});
    LngWords listed[3] = {{EMBED_NULL, 0ULL}, {EMBED_NULL, 0ULL}, {EMBED_NULL, 0ULL}};
    static const char *const s_listed_type[3] = {"doing", "gluing", "thing"};
    lng_gnascor_lists(s_text_bytes, &listed[2], &listed[0], &listed[1]);
    LngWords listed_words = {EMBED_NULL, 0ULL};
    listed_words.word = lng_words_taken(listed[0].count + listed[1].count + listed[2].count);
    for (unsigned int type = 0u; type < 3u; type += 1u)
    {
        for (unsigned long long at = 0ULL; at < listed[type].count; at += 1ULL)
        {
            listed_words.word[listed_words.count] = listed[type].word[at];
            listed_words.count += 1ULL;
        }
    }
    listed_words.count = lng_words_settled(listed_words.word, listed_words.count);
    for (unsigned long long at = 0ULL; at < listed_words.count; at += 1ULL)
    {
        const char *const listed_word = listed_words.word[at].text;
        unsigned int count = 0u;
        const unsigned int *const rows = lng_rows_of(&table, "word", listed_word, &count);
        for (unsigned int type = 0u; type < 3u; type += 1u)
        {
            if (!lng_words_has(listed[type].word, listed[type].count, listed_word))
            {
                continue;
            }
            int answered = 0;
            for (unsigned int one = 0u; (one < count) && !answered; one += 1u)
            {
                // gnascor lists the transpiler's words, and no target's row answers for one
                answered =
                    !lng_row_targeted(&table, rows[one]) &&
                    (EMBED_CALL(cellul.eq, CatenaFinitaCfg, .src = lng_cell_or_none(&table, rows[one], "type"),
                                .cap = PLATFORM_TEXT_TO_TERMINATOR, .other = s_listed_type[type], .ci = EMBED_FALSE));
            }
            if (!answered)
            {
                VerbaLinea *const note = lng_note_line(&defects);
                mmgr_line_put(note, "gnascor lists ");
                mmgr_line_put(note, listed_word);
                mmgr_line_put(note, " as a ");
                mmgr_line_put(note, s_listed_type[type]);
                mmgr_line_put(note, " word and the table does not");
                lng_note_ended(&defects);
            }
        }
    }

    // Each target table: a file of the walk that ends in _lng.tsv and has a witness column. The process reads each
    // once and keeps it to the end of the run, past every call but this one: the persistent tier
    const LngPaths tables = found[0];
    LngTable *const targets =
        (LngTable *)lng_taken(platform_cell_cleared((embed_word)tables.count + 1u, EMBED_SIZEOF(LngTable),
                                                    platform_place_g_program_owner, PLATFORM_TIER_PERSISTENT));
    const LngTable **const checked =
        (const LngTable **)lng_taken(platform_cell_cleared((embed_word)tables.count + 1u, EMBED_SIZEOF(LngTable *),
                                                           platform_place_g_program_owner, PLATFORM_TIER_PERSISTENT));
    LngWord *const target_names = lng_words_taken(tables.count);
    const char **const target_texts =
        (const char **)lng_taken(platform_cell_cleared((embed_word)tables.count + 1u, EMBED_SIZEOF(const char *),
                                                       platform_place_g_program_owner, PLATFORM_TIER_TEMPORARY));
    unsigned int target_count = 0u;
    for (unsigned long long at = 0ULL; at < tables.count; at += 1ULL)
    {
        const char *const path = tables.path[at].text;
        LngTable *const read = &targets[target_count];
        lng_check_table(path, read, &defects);
        int witnessed = 0;
        for (unsigned int column = 0u; column < read->columns; column += 1u)
        {
            witnessed =
                witnessed || (EMBED_CALL(cellul.eq, CatenaFinitaCfg, .src = read->cell[column],
                                         .cap = PLATFORM_TEXT_TO_TERMINATOR, .other = "witness", .ci = EMBED_FALSE));
        }
        if (!witnessed)
        {
            lng_table_free(read);
            continue;
        }
        char name[256];
        lng_target_of(path, name, EMBED_SIZEOF(name));
        const embed_word length =
            EMBED_CALL(cellul.len, CatenaFinitaCfg, .src = name, .cap = PLATFORM_TEXT_TO_TERMINATOR);
        name[(length > 4u) ? (length - 4u) : length] = '\0';
        lng_word_set(&target_names[target_count], name,
                     EMBED_CALL(cellul.len, CatenaFinitaCfg, .src = name, .cap = PLATFORM_TEXT_TO_TERMINATOR));
        target_texts[target_count] = target_names[target_count].text;
        lng_target_check(&table, &compounds, read, name, &defects, &findings);
        // each witnessed relation of the table has a theorem of its bridge word in its Lean file
        LngPath proof_path;
        VerbaLinea proof_line = mmgr_line_over(proof_path.text, EMBED_SIZEOF(proof_path.text));
        mmgr_line_put(&proof_line, "theory/lng/Lng/");
        mmgr_line_put(&proof_line, name);
        mmgr_line_put(&proof_line, "_lng.lean");
        lng_word_kept(&proof_line);
        LngWords theorems = {EMBED_NULL, 0ULL};
        static KfileLines s_proof;
        const int proven = kfile_lines_read(&s_proof, proof_path.text);
        if (proven)
        {
            KfileLineTable lines = {0};
            lng_check_lines(&s_proof, proof_path.text, &lines);
            lng_theorem_names(lines.line, lines.lines, &theorems);
            kfile_line_table_free(&lines);
        }
        lng_target_proofs(read, name, proof_path.text, proven ? &theorems : EMBED_NULL, &findings);
        lng_words_ended(&theorems);
        kfile_lines_free(&s_proof);
        checked[target_count] = read;
        target_count += 1u;
    }
    lng_targets_holes(checked, target_texts, target_count, &defects, &findings);

    lng_hol_check(&table, &hol, &defects, &findings);
    lng_asm_check(&asm_table, &defects, &findings);
    // each mnemonic's transpiler form, from the anchor of what its transitions do to each side
    const unsigned int formed = lng_asm_forms(&table, &asm_table, &defects, &findings);
    // each .g operator's gsm, through its core op, the transpiler word it crosses to and that word's anchor
    const unsigned int bound = lng_g_bindings(&hol, &table, &findings);

    lng_notes_said(&defects, "defect: ");
    lng_notes_said(&findings, "finding: ");
    {
        VerbaLinea *const output_line = platform_line_out();
        mmgr_line_decimal(output_line, defects.count, 1u);
        mmgr_line_put(output_line, " defects, ");
        mmgr_line_decimal(output_line, findings.count, 1u);
        mmgr_line_put(output_line, " findings, ");
        mmgr_line_decimal(output_line, table.rows, 1u);
        mmgr_line_put(output_line, " words, ");
        mmgr_line_decimal(output_line, compounds.rows, 1u);
        mmgr_line_put(output_line, " compounds, ");
        mmgr_line_decimal(output_line, hol.rows, 1u);
        mmgr_line_put(output_line, " high order words, ");
        mmgr_line_decimal(output_line, asm_table.rows, 1u);
        mmgr_line_put(output_line, " transitions, ");
        mmgr_line_decimal(output_line, formed, 1u);
        mmgr_line_put(output_line, " mnemonics with a transpiler form, ");
        mmgr_line_decimal(output_line, bound, 1u);
        mmgr_line_put(output_line, " .g operators with gsm");
        mmgr_line_ch(output_line, '\n');
        platform_line_out_ended();
    }
    const int failed = (defects.count != 0ULL);
    lng_words_ended(&listed_words);
    for (unsigned int type = 0u; type < 3u; type += 1u)
    {
        lng_words_ended(&listed[type]);
    }
    lng_paths_ended(&found[0]);
    for (unsigned int at = 0u; at < target_count; at += 1u)
    {
        lng_table_free(&targets[at]);
    }
    platform_cell_released((void *)target_texts, platform_place_g_program_owner);
    platform_cell_released(target_names, platform_place_g_program_owner);
    platform_cell_released(targets, platform_place_g_program_owner);
    platform_cell_released((void *)checked, platform_place_g_program_owner);
    lng_table_free(&asm_table);
    lng_table_free(&hol);
    lng_table_free(&compounds);
    lng_table_free(&table);
    lng_notes_ended(&findings);
    lng_notes_ended(&defects);
    kfile_lines_free(&s_file);
    return failed ? 1 : 0;
}
