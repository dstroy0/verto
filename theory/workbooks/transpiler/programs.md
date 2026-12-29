# Whole programs

**Purpose:** How a whole program goes from one language to another with its intent, and what proves it.

**Scope:** the program between C and Python, in `theory/lng`. The tables are in `src/lng`, and the tests are in `utils/test/harness_moves.py`.

**Status:** Runs in both directions between C and Python. Lean closes each proof below.

## The rule

A translation keeps the intent of its source. No target says a thing that its source does not say.

- **No value stays no value.** Where the source gives a step no value, the target gives it none. The run stops there.
- **No difference is a note.** Where the two languages part, the transpiler carries the difference whole, or it asks.
- **A question goes to a person.** The answer goes in the canonical table or in the dirty table of the language.

## The steps with no value

C gives no value to each step in this table. The plain form of Python gives most of them one, and so Python takes a form that stops.

| step in C | C11 | form of Python that stops |
|---|---|---|
| a signed sum, difference, product or negation that does not fit | 6.5 p5 | `struct.unpack("i", struct.pack("i", a + b))[0]` |
| a signed quotient that does not fit | 6.5.5 p6 | the same form on `int(a / b)` |
| the remainder of that quotient | 6.5.5 p6 | a `lambda` that packs the quotient first |
| a quotient or a remainder by 0 | 6.5.5 p5 | the plain form, which stops by itself |
| a count of a shift that is not from 0 to 31 | 6.5.7 p3 | `range(32).index(n)` |
| a signed shift up of a word below 0, or one that does not fit | 6.5.7 p4 | `range(2147483648).index(a)`, and then the form of a sum |
| a read of a variable with no value yet | 6.3.2.1 p2 | a note with no value, `x: ctypes.c_int32` |
| a read of an element with no value yet | 6.7.9 p10 | elements that are objects, `(ctypes.py_object * n)()` |
| an index past its own size, in each row | 6.5.6 p8 | `a[i & 0xffffffff]`, with a row for each row of C |
| a size of an array below 1 | 6.7.6.2 p5 | `(n or None)` as the size |

The C of the way back has the plain form of C in each row. The step has no value there again.

A sum of words with no sign wraps in C, and it wraps in Python. A cast to `int` of such a sum is another program than a signed sum, and the two stay apart.

## The program between the languages

A source reads as a program with no text of any language in it. These parts carry the steps above:

| part | what it holds |
|---|---|
| `declare` | a variable with no value |
| `array` | a type, a size for each row in each other, and the first values. With no first values, no element has a value |
| `at_`, `store` | one index for each size of the array |
| `bin`, `un` | an operator with its type. A signed one has no value where its result does not fit |
| `clear` | one value in each byte of an array |

## What Lean proves

| theorem | file | what it says |
|---|---|---|
| `translated_outputs` | `Lng/moves.lean` | the source and the target read as one program, and it ends the same way in C and in Python |
| `one_to_one`, `back`, `same_source` | `Lng/moves.lean` | the way back gives the canonical source, and two sources with one target read as one program |
| `same_outputs` | `Lng/meaning.lean` | a program has no value in C exactly where it has none in Python |
| `signed_c` | `Lng/meaning.lean` | where C gives a signed operator a value, that value is the relation of its anchor |
| `exact_fit`, `count_range` | `Lng/meaning.lean` | the check of a signed result, and the check of a count, stop in both languages at the same words |

The proofs trust the model of each language in Lean, and they trust the reader. The runs below test both.

## What the runs check

| command | what it checks |
|---|---|
| `lng witness` | each form of the tables gives the value of its anchor, and each pair of words with no value stops it |
| `moves stops` | each step of the table above, and beside it the last step that has a value |
| `moves fuzzedge` | random programs close to those steps |
| `moves fuzz`, `fuzzpy`, `fuzzint`, `fuzzarray`, `deep` | random programs whose steps have values |
| `moves torture`, `transcoder`, `delight` | sources from outside the project, as they are |

A trap of gcc says where C has no value. For a read of a place with no value, gcc has no trap. There two runs with other values in such places are the witness, or the warning of gcc is. Python must stop at that step, with the outputs before it the same. A target that gives a value there is a failure.

## Where Python parts from C

- **Calls that wait.** Python bounds them at about 1000, and it bounds the parentheses in each other at 200. A chain of calls breaks neither rule. The writer gives one only where the plain form breaks a rule.
- **The order of two calls.** C does not give it, and Python does. The transpiler asks where one of the calls does more than give its answer.
- **A name that Python gives a value.** A read of an unset `sum` in the main program finds the function `sum`, and does not stop. The transpiler asks there.
- **A second turn.** C takes the value of a variable away where a block declares it again, and Python keeps it. The transpiler asks where a path reads it first.

- **A stop of Python.** A program written in Python that stops on an error has an end in Python. C has none there, and it goes on. The transpiler asks at each step that can stop.
- **A program that came from C.** Its first line in Python says that each stop is a step that C gives no value. The way back then takes the plain forms of C.

## Open

1. **A stop that Python gives.** No form of C stops as Python does, and so each such stop is a question. A form of C with a check of its own answers it.

2. **Comments and some words do not cross.** The reader drops comments, and it drops `const`, `register`, `inline`, `static` and `extern` before a type. No output depends on them.

3. **Types of another width.** `char`, `short`, `long`, structures, other pointers and variables outside a function are questions.
