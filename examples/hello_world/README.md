# Hello world, from C to Python to C

```sh
python utils/test/harness.py lng round examples/hello_world/hello.c python
```

| file | what it is |
|---|---|
| [hello.c](hello.c) | the source, which a person wrote |
| [hello.py](hello.py) | the Python that the transpiler writes from `hello.c` |
| [hello_back.c](hello_back.c) | the C that the transpiler writes from `hello.py` |

The command runs the three programs and compares their outputs. It then does the trip again from `hello_back.c`, and
that trip must change nothing.

## The two tables

Each language has a canonical table and a dirty table in [src/lng](../../src/lng).

- **Canonical:** [c_lng.tsv](../../src/lng/c_lng.tsv) and [python_lng.tsv](../../src/lng/python_lng.tsv). The
  transpiler writes only canonical forms.
- **Dirty:** [c_dirty.tsv](../../src/lng/c_dirty.tsv) and [python_dirty.tsv](../../src/lng/python_dirty.tsv). Each row
  gives a known defect and the canonical symbol that it stands for.

`hello.c` calls `printf`, which is a row of the dirty table of C. It stands for the canonical symbol `stdout`. Thus
`hello_back.c` calls `fputs`, the canonical form. The two programs do the same, and their texts differ.

## The trip

1. The reader takes each statement to a canonical symbol. A statement in neither table is a hole. The transpiler then
   gives each hole with its line, and writes nothing.
2. The lift takes each symbol through its bridge word to the other language. The bridge words here are `program` and
   `out`. [LngLift.lean](../../theory/lng/LngLift.lean) holds the lift, and its proofs are in
   [lift_code.lean](../../theory/lng/Lng/lift_code.lean).
3. The writer writes the canonical form of each symbol.

## What it reads

The reader takes a program that writes texts to its output. It halts on each other statement,
as a variable, a loop or a comment. Lean proves that the reader gives back each text that the writer writes (`read_write` in
[LngText.lean](../../theory/lng/LngText.lean)). It proves the three laws of the dirty tables in
[dirty.lean](../../theory/lng/Lng/dirty.lean). No proof covers the whole trip. The command above tests it.

**Author:** dstroy0 (Douglas Quigg) <dquigg123@gmail.com>
