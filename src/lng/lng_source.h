// verto - Copyright (C) 2026 Douglas Quigg (dstroy0) <dquigg123@gmail.com>
// SPDX-License-Identifier: AGPL-3.0-or-later OR LicenseRef-Commercial OR LicenseRef-Educational
// lng_source.h: a source of a language as the transpiler reads it: its code, its tokens and its comments.
//
// The tables give each sign of a language. A mark of more than one character is a row of mark.tsv. The signs of the
// comments are rows of <language>_lng.tsv, and <language>_text.tsv says whether the margin of a line makes the blocks.
//
// The process reads a source once into one cell and keeps it to the end of the run. A token and a comment are records
// that name their place in that cell. Each count comes first, then one cell at that count, and then the fill. A fill
// that finds more than the count ends the run with its reason.
//
// The Lean code of LngText.lean is the oracle: `parted`, `spliced` and `tokensFrom` there are the same rules.
#ifndef LNG_SOURCE_H
#define LNG_SOURCE_H
#include "embed_types.h"
#include "lng.h"
#ifdef __cplusplus
extern "C"
{
#endif
// the marks of more than one character that mark.tsv has at max, and the bytes of a sign with its terminator
#define LNG_MARKS_MAX 64u
#define LNG_SIGN_BYTES 16u
    // the signs that the reader of tokens needs of a language, from its tables
    typedef struct
    {
        int block;                                // 1 where the margin of a line makes the blocks.
        char line[LNG_SIGN_BYTES];                // The sign of a comment up to the end of its line.
        char open[LNG_SIGN_BYTES];                // The first sign of a comment with a sign at each end.
        char close[LNG_SIGN_BYTES];               // The last sign of that comment.
        char mark[LNG_MARKS_MAX][LNG_SIGN_BYTES]; // The marks of more than one character, the longest first.
        unsigned int marks;                       // Their count.
        char stops[LNG_SIGN_BYTES];               // The characters at which the walk of the comments stops.
    } LngSigns;
    typedef enum
    {
        LNG_TOKEN_NAME = 0,
        LNG_TOKEN_NUMBER,
        LNG_TOKEN_TEXT, // A text between two quotes. Its place is that of what stands between them.
        LNG_TOKEN_MARK,
        LNG_TOKEN_LINE // A line that starts with `#`. Its spaces are no part of what it says.
    } LngTokenKind;
    // a token: its kind, its line from 1, and its bytes, which lie in the code of a source or in the text of a form
    typedef struct
    {
        LngTokenKind kind;
        unsigned int line;
        const char *text;
        embed_word length;
    } LngToken;
    // A comment: its first and its last line, its margin and its place in the text of the source
    typedef struct
    {
        unsigned int line;
        unsigned int last;
        unsigned int margin;
        int own;     // 1 where no code stands before it on its line.
        int block;   // 1 where it has a sign at each end.
        int closing; // 1 where a brace that closes a block stands right before it.
        embed_word start;
        embed_word length;
    } LngComment;
    // A source. `text` holds the source with its lines joined as C joins them. `code` holds it with one space in the
    // place of each comment, and each line keeps its number there
    typedef struct
    {
        char *text;
        embed_word text_bytes;
        char *code;
        embed_word code_bytes;
        LngToken *token;
        unsigned int tokens;
        LngComment *comment;
        unsigned int comments;
    } LngSource;
    // The table of the file at `path` into `table`. The run ends where the file has no line, or where a row has another
    // count of cells than the head
    void lng_source_table(const char *path, LngTable *table);
    // the table `<language><name>` in the folder `folder`, into `table` (lng_source_table)
    void lng_source_table_named(const char *folder, const char *language, const char *name, LngTable *table);
    // The cell under `column` of the first row of `table` whose cell under `key` is `value`. The run ends where the
    // table has no such cell, or an empty one
    const char *lng_source_cell(const LngTable *table, const char *key, const char *value, const char *column);
    // the same cell, or "" where the table does not have it
    const char *lng_source_cell_or_none(const LngTable *table, const char *key, const char *value, const char *column);
    // the signs of the language `language` from the tables in the folder `folder`, into `signs`
    void lng_signs_read(const char *folder, const char *language, LngSigns *signs);
    // The source at `path` read through `signs` into `source`. The run ends where the file does not read, or where it
    // holds a byte of 0
    void lng_source_read(const char *path, const LngSigns *signs, LngSource *source);
    // The tokens of the terminated text `text` into `source`, as those of a form of a table. The text has no comment
    void lng_text_read(const char *text, const LngSigns *signs, LngSource *source);
    // 1 where the `length` bytes at `bytes` are the terminated word `word`
    int lng_bytes_are(const char *bytes, embed_word length, const char *word);
    // the cells of `source` given back, and the source zeros again
    void lng_source_free(LngSource *source);
    // The value of the token `token` put on `line`. A text has each of its escapes read, and a line has no
    // space. Each other one goes as it stands
    void lng_token_put(VerbaLinea *line, const LngToken *token);
#ifdef __cplusplus
}
#endif

#endif
