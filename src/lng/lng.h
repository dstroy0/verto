// verto - Copyright (C) 2026 Douglas Quigg (dstroy0) <dquigg123@gmail.com>
// SPDX-License-Identifier: AGPL-3.0-or-later OR LicenseRef-Commercial OR LicenseRef-Educational
// lng.h: the check of the three language tables against each other (lng_check.c). The check reads a table whole as a
// tsv, its head and its rows. The check reads every file as the run stores it, each line without its end
// (kfile_lines.h).
//
// A row of the transpiler's table with a `target` gives a word of the language of that target, as a gate of
// openqasm2_0. That word is a word only for the files of that target. A row
// with an empty `target` gives a word of the transpiler for every file.
//
// The tables are the oracle. A table that contradicts itself is a defect. A complement that does not point back
// contradicts the table. So does a cross into the transpiler that disagrees on width or sign, or one transition with
// two mnemonics in one matrix.
//
// A finding is a cell for a reader to look at. Two words of one type for the same operators are a finding, and so is
// one word of two types. An operator with no word of the high order language is a
// finding. One mnemonic over transitions that do different things to the pair is a finding.
//
// Each word is a record of a fixed bound, with its text inline. A set holds words in the order of their bytes,
// none twice. The call that fills a set counts its words first, takes one cell at that count, fills it, and
// sorts it once. A text that passes its bound ends the run with its reason
#ifndef LNG_H
#define LNG_H
#include "embed_types.h"
#include "file_defs/kfile_lines/kfile_lines.h"
#include "platform/platform.h"
#ifdef __cplusplus
extern "C"
{
#endif
// the bytes of a word, its terminator among them: a cell, an operator, a token, a key of two or three cells
#define LNG_WORD_BYTES 128u
    // a word, terminated
    typedef struct
    {
        char text[LNG_WORD_BYTES];
    } LngWord;
// the words of one row, one name or one line at max
#define LNG_FEW_MAX 96u
    // the words of one row, one name or one line, in order, or in the order of their bytes where the call settles them
    typedef struct
    {
        LngWord word[LNG_FEW_MAX];
        unsigned int count;
    } LngFew;
    // A set: `count` words in the order of their bytes, none twice. The call takes its one cell of the temporary tier
    // at its count. lng_words_ended gives the cell back
    typedef struct
    {
        LngWord *word;
        unsigned long long count;
    } LngWords;
    // The notes of a check, a defect or a finding a line, in the order written. Each line ends at a line feed. Their
    // text grows across the run and lasts past each call that writes it: the movable tier. lng_notes_ended gives it
    // back
    typedef struct
    {
        PlatformText text;
        unsigned long long count;
        int begun;
    } LngNotes;
    // A tsv: its head and each row's cells, as many as the head's. `text` holds every cell, terminated, the head first.
    // `cell` holds the cells of the head and then of each row. `heads` holds the head's columns in the order of their
    // names, and then of their places. `order` holds the rows of each column in the order of their cells, and then of
    // their places. A table that the process reads once and keeps lasts past every call but the caller's: the
    // persistent tier.
    //
    // A table starts as zeros, and lng_table_free gives its cells back
    typedef struct
    {
        char *text;
        const char **cell;
        unsigned int *heads;
        unsigned int *order;
        unsigned int columns;
        unsigned int rows;
    } LngTable;
    // a path of a file, terminated
    typedef struct
    {
        char text[PLATFORM_PATH_BYTES];
    } LngPath;
    // A set of paths in the order of their bytes, in one cell of the persistent tier that the walk takes at its count.
    // The process keeps the paths of the tree until the run ends. lng_paths_ended gives the cell back
    typedef struct
    {
        LngPath *path;
        unsigned long long count;
    } LngPaths;
    // The two languages whose tables lng_table_check reads. Each one has the types of its own that a row can have
    typedef enum
    {
        LNG_TRANSPILER = 0,
        LNG_HIGH_ORDER
    } LngLanguage;
    // `length` bytes at `from` as the whole of `to`, terminated. The run ends where they do not fit
    void lng_word_set(LngWord *to, const char *from, embed_word length);
    // `length` bytes at `text` put after the words of `few`. The run ends where `few` holds LNG_FEW_MAX words
    void lng_few_add(LngFew *few, const char *text, embed_word length);
    // 1 where the `count` words at `words`, in the order of their bytes, hold `text`
    int lng_words_has(const LngWord *words, unsigned long long count, const char *text);
    // the `count` words at `words` put on `line`, `between` between each two
    void lng_words_put(VerbaLinea *line, const LngWord *words, unsigned long long count, const char *between);
    // the cell of `words` given back, and `words` empty
    void lng_words_ended(LngWords *words);
    // the line of the next note of `notes`, its text begun on the first note
    VerbaLinea *lng_note_line(LngNotes *notes);
    // the note that lng_note_line began, ended and counted
    void lng_note_ended(LngNotes *notes);
    // The bytes of every note, terminated, each note ended by a line feed, with their count into `size` [BORROWS]. The
    // text holds them until its next read or its end
    const char *lng_notes_bytes(LngNotes *notes, unsigned long long *size);
    // the text of `notes` given back, and `notes` empty
    void lng_notes_ended(LngNotes *notes);
    // the cell of `paths` given back, and `paths` empty
    void lng_paths_ended(LngPaths *paths);
    // the cell of the row `row` of `table` under `column`, or "" where the head names no such column
    const char *lng_cell_or_none(const LngTable *table, unsigned int row, const char *column);
    // The head and the rows of a tsv into `table`, from `lines` of its lines at `line`, every empty line left out.
    // Each defect of its form goes into `defects`: a row whose count of cells is not the head's
    void lng_table_read(const char *const *line, unsigned int lines, LngTable *table, LngNotes *defects);
    // every cell `table` holds given back, and the table zeros again
    void lng_table_free(LngTable *table);
    // the cell of the row `row` under the last column of the head named `column`, or EMBED_NULL where the head names
    // none
    const char *lng_cell(const LngTable *table, unsigned int row, const char *column);
    // The operator columns the row `row` marks, into `operators`, in the order of their names
    void lng_operators_of(const LngTable *table, unsigned int row, LngFew *operators);
    // The words that make up an identifier, put after the words of `words`
    void lng_words_of(const char *name, LngFew *words);
    // Defects of one table alone, put into `defects`. A defect is a cell outside the values of its column, or two rows
    // with one word, type and target. A complement that does not point back or does not negate is a defect too.
    // `language` is the language of the table, which gives the types that a row can have
    void lng_table_check(const LngTable *table, LngLanguage language, LngNotes *defects);
    // Findings of one table alone, put into `findings`. Two words of one type that mark the same operators, width,
    // sign and C type are a finding. One word of two types in one target is a finding too
    void lng_table_findings(const LngTable *table, LngNotes *findings);
    // The words gnascor's word map, `text`, lists, by the type it lists them under, into the sets `thing`, `doing` and
    // `gluing`
    void lng_gnascor_lists(const char *text, LngWords *thing, LngWords *doing, LngWords *gluing);
    // Defects of the cross, put into `defects`. A high order type is a defect where the transpiler has no row for its
    // word, or where the row disagrees on width or sign. A register class of the transpiler is a defect where its
    // width is a power of two and no high order type has that width. The findings, put into `findings`, are the
    // operators of the transpiler with no high order word. The cross reads the rows with an empty `target` only
    void lng_hol_check(const LngTable *transpiler, const LngTable *hol, LngNotes *defects, LngNotes *findings);
    // The arrow the bits of a transition give. It is *> where a side has no pair bit, the unknown or a superstate. It
    // is x> where both sides change, a cross, and -> where they do not cross, a straight line. A branch pair is no
    // transition and has no arrow
    const char *lng_arrow_of(const LngTable *table, unsigned int row);
    // Defects, put into `defects`: one transition with two mnemonics in one table, and an arrow its bits do not give.
    // Findings, put into `findings`: one transition with two mnemonics in two tables, and one mnemonic over
    // transitions that do different things to the pair. The mirror of a transition has lead and rite in each other's
    // places. A transition with another name for its mirror in the same table is a finding. A mnemonic that is also
    // the name of a state is a finding
    void lng_asm_check(const LngTable *table, LngNotes *defects, LngNotes *findings);
    // The ladder anchor of what a transition does to one side, `operation`. It is copy where the side keeps its bit
    // (`=`), and invert where the side reaches the other bit (`0` or `1`). EMBED_NULL where the side holds no pair bit
    // (`-`)
    const char *lng_side_anchor(const char *operation);
    // The transpiler form of the transition at `row` of the gsm table `table`: the transpiler word of each side's
    // anchor, into `left` and `right`. The result is 1, or 0 where a side holds no pair bit. It is 0 too where no
    // word of `transpiler`, or more than one, has the anchor
    int lng_asm_form(const LngTable *transpiler, const LngTable *table, unsigned int row, const char **left,
                     const char **right);
    // The transpiler forms of the gsm table `table`, and the count of its mnemonics with a form. A side anchor that
    // no one transpiler word has goes into `defects`. A mnemonic with no transition that gives each side a bit has
    // no form, and that hole goes into `findings`
    unsigned int lng_asm_forms(const LngTable *transpiler, const LngTable *table, LngNotes *defects,
                               LngNotes *findings);
    // The ladder anchor that the .g operator `symbol` compiles to, and so its gsm: the cases of that anchor. The core
    // op of the high order table `hol` that marks the operator goes into `word`. That word crosses to the transpiler
    // word that its `transpiler` cell names, or else to the transpiler word of its own name. The result is the anchor
    // of that transpiler word. It is EMBED_NULL where no core op marks the operator, and then `word` is EMBED_NULL too.
    // It is EMBED_NULL where the transpiler word has no anchor
    const char *lng_g_anchor(const LngTable *hol, const LngTable *transpiler, const char *symbol, const char **word);
    // The .g operators of `hol` that compile to gsm, and their count. Each operator that a row marks and that has no
    // gsm cases goes into `findings`
    unsigned int lng_g_bindings(const LngTable *hol, const LngTable *transpiler, LngNotes *findings);
    // Every file under `folders`, `searched` of them, that ends in one of `suffixes`, `count` of them. Each folder is a
    // path from the folder the run is in. Each path found starts at that folder and goes into the set of `found` at the
    // place of its suffix. The walk counts the paths over the trees, takes each set's cell at its count, and walks the
    // trees again to fill them
    void lng_files_ending(const char *const *folders, unsigned int searched, const char *const *suffixes,
                          unsigned int count, LngPaths *found);
    // The target of the file at `path`: its name without its folders and its extension, into `target`. The target of
    // src/lng/python_lng.tsv is `python_lng`. `capacity` bytes include its end, and the run ends where the target
    // passes them
    void lng_target_of(const char *path, char *target, embed_word capacity);
    // A target table, src/lng/<target>_lng.tsv, gives the symbols of one language. Each row names the transpiler word
    // its symbol bridges to. The `anchor` column of the transpiler table gives the bridge word's ladder anchor. The
    // anchor takes a relation to gsm, and its cases in transpiler_ladder_calls.h are the relation's gsm.
    //
    // A relation's probe is a template that the witness run puts on each of those cases. A type's probe prints its
    // expected output. The witness cell names the run that gave every answer (harness.py lng witness). A row with no
    // witness is a hole, and so is a relation whose bridge word has no anchor. No lift goes through a hole.
    //
    // A bridge word is a word of `transpiler` or a compound of `compounds`, which is EMBED_NULL where a caller has
    // none. A compound has no anchor, and it needs no probe here.
    //
    // Defects of the target table `target`, named `name`, against `transpiler`, put into `defects`. A type outside the
    // types of .g is a defect, and so is a type's probe with no expected output. A relation with an expected output is
    // a defect, and so is an anchored relation with no probe. A bridge word the transpiler has no word for is a
    // defect, and so are two rows with one bridge word.
    //
    // A type that disagrees with its bridge on width or sign is a defect. A relation the row marks and its bridge does
    // not is a defect. Each hole goes into `findings`
    void lng_target_check(const LngTable *transpiler, const LngTable *compounds, const LngTable *target,
                          const char *name, LngNotes *defects, LngNotes *findings);
    // Defects of the compounds of `compounds`, put into `defects`. Each part of a compound, between two `_`, is a word
    // of `transpiler`. A compound with one part is a defect, and so are two rows with one compound. A compound that is
    // also a word of `transpiler` is a defect too
    void lng_compounds_check(const LngTable *transpiler, const LngTable *compounds, LngNotes *defects);
    // The holes between the target tables `targets`, `count` of them, with their names in `names`. A finding goes into
    // `findings` for each bridge word one table gives and another does not. Two tables whose expected outputs for one
    // bridge word are not the same are a defect in `defects`
    void lng_targets_holes(const LngTable *const *targets, const char *const *names, unsigned int count,
                           LngNotes *defects, LngNotes *findings);
    // The lift of one bridge word, `bridge`, from the table `from`, named `from_name`, to the table `to`, named
    // `to_name`. The result is the word of `to` for it. The lift refuses with EMBED_NULL where the transpiler has no
    // word `bridge`. It refuses where `bridge` is no thing and has no ladder anchor, and so no gsm cases. It refuses
    // too where a side has no witnessed row for it. Each refusal names the row and goes into `refusals`
    //
    // The code of the lift is LngLift.lean in theory/lng, compiled to C, and lng_lift.c passes it the columns of the
    // tables. A program that calls lng_lift links Lng_LngLift.a and the Lean runtime
    const char *lng_lift(const LngTable *transpiler, const LngTable *from, const char *from_name, const LngTable *to,
                         const char *to_name, const char *bridge, LngNotes *refusals);
    // The name of each theorem a Lean file states, `lines` of its lines at `line`, into the set `names`. A theorem
    // starts a line with `theorem `, and a name in guillemets, as «not», goes in without them
    void lng_theorem_names(const char *const *line, unsigned int lines, LngWords *names);
    // The proofs of the target table `target`, named `name`, against the theorems of its Lean file at `path`. Each
    // witnessed relation row needs a theorem with the name of its bridge word, and a finding goes into `findings`
    // for each row with none. Where `theorems` is EMBED_NULL, the target has no Lean file, and that is one finding
    void lng_target_proofs(const LngTable *target, const char *name, const char *path, const LngWords *theorems,
                           LngNotes *findings);
#ifdef __cplusplus
}
#endif
#endif
