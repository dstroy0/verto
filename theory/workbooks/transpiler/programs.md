# Whole programs

**Purpose:** How a whole program goes from one language to another with its intent, and what proves it.

**Scope:** the program between C and Python, in `theory/lng`. The tables are in `src/lng`, and the tests are in `utils/test/harness_moves.py`.

**Status:** Runs in both directions between C and Python. Lean closes each proof below.

## The rule

A translation keeps the intent of its source. No target says a thing that its source does not say.

- **No value stays no value.** Where the source gives a step no value, the target gives it none. The run stops there.
- **No difference is a note.** Where the two languages part, the transpiler carries the difference whole, or it asks.
- **A question goes to a person.** The answer goes in the canonical table or in the dirty table of the language.

## The dirty tables

The transpiler maps the intent of a codebase to the canonical language, and a dirty table is where that map lives.

| table | what it holds |
|---|---|
| `c_lng.tsv` | canonical C |
| `c_dirty.tsv` | what C itself writes in more than one way, and each step that C leaves open |
| `flavors/c_<name>_dirty.tsv` | the flavor of one author or one institution, over the table of C |

- **Each step that C leaves open has a row**, with its symbol, its paragraph of C11, its answer, and a program that comes to it. The answer `stop` ends the run in each language, and `ask` is a question. With no row for a step, the transpiler does not run.
- **Each author and each institution has a flavor.** `__builtin_abort` is of GNU, and C has no such name. A row of a flavor takes the place of a row of its language.
- **An option of a compiler is a flavor too.** `-fgnu89-inline` answers which definition a call of an inline function uses.
- **The answer `wrap`** is of `-fwrapv`. There `a + b` is `ctypes.c_int32(a + b).value` in Python, and it comes back as `a + b`. A quotient and a shift past their types still stop, since the option does not name them.
- **The answer `left`** is of a codebase whose author means the order from left to right. `x + f()` then crosses as it stands, with that order in Python. Without the answer it is a question.
- **A flavor is there on the other side too.** The tables `c_gnu` and `python_gnu` have rows with one key. The program keeps the key of each statement in the form of an author, and the writer takes the form of the other table. `__builtin_abort();` is `typing.Annotated[None, "__builtin_abort"]; os.abort()` in Python, and it comes back as itself. An `abort();` beside it stays `abort();`.
- **A row with no key** has one canonical form for more than one way to write it, and the way back gives that form. The transpiler does not run where the two tables have different keys, a key twice or a form twice. The theorem `flavor_bijective` needs no more than that.
- **The tests take their cases from the rows**, and no other list has them.

## The steps with no value

C gives no value to each step in this table. The plain form of Python gives most of them one, and so Python takes a form that stops.

| step in C | C11 | form of Python that stops |
|---|---|---|
| a signed sum, difference, product or negation that does not fit | 6.5 p5 | `struct.unpack("i", struct.pack("i", a + b))[0]` |
| a signed quotient that does not fit | 6.5.5 p6 | the same form on `int(fractions.Fraction(a, b))` |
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

## The operators on 64 places

The tables `c_wide.tsv` and `python_wide.tsv` have the operators on a `u64_t`, and `c_signed_wide.tsv` and `python_signed_wide.tsv` those on an `i64_t`. The witness runs each form on the edges of a word. It holds each answer to the relation, and it holds each step with no value to a stop.

No form does arithmetic that rounds. Python has whole numbers of any size, but `a / b` is a float, and a float holds each whole number only up to 2^53. A signed quotient thus goes through a fraction, which has no error at any size:

| operator on two `i64_t` | form of Python |
|---|---|
| `a / b` | `struct.unpack("q", struct.pack("q", int(fractions.Fraction(a, b))))[0]` |
| `a % b` | `a - b * int(fractions.Fraction(a, b))`, after the same check of the quotient |

`math.fmod(a, b)` gives 0 for the remainder of 9007199254740993 over 2, and the answer is 1. The witness refuses it. The forms on two `i32_t` are the same, with `"i"` for `"q"`.

## Four types in one program

A program holds `uint32_t`, `int32_t`, `uint64_t` and `int64_t`. An int of Python has no width of its own, and the program keeps the type of each value.

- **C takes two values to one type** before an operator (C11 6.3.1.8). It is the type with more places, and the one with no sign where the places are the same. The program has each of these casts, and Python shows it: `a & 0xffffffffffffffff`, or `ctypes.c_int64(a).value`.
- **An operator with `=` works in the common type.** In `x /= y`, with `x` of 32 places and `y` of 64, C divides on 64 places and then keeps the low 32. The program is thus `x = (uint32_t)((uint64_t)x / y)`.
- **A number of C has a type.** With no suffix it is the first type that holds it, and `u`, `ll` and `ull` give the others. A suffix of one `l` has other places on each system, and it is a question.
- **An output has the form of its places.** `%u` and `%d` take 32, and `%llu` and `%lld` take 64. A value of other places there has no value in C, and it is a question.
- **An index or a size of 64 places** is a question. Its low 32 places can be another element.

Two texts of Python have two readings, and there a number has its type with it:

| C | Python |
|---|---|
| `(uint32_t)w` | `w & 0xffffffff` |
| `w & 0xffffffffull` | `w & (4294967295 & 0xffffffffffffffff)` |
| `(uint64_t)~5` | `(~5) & 0xffffffffffffffff` |
| `~5ull` | `(~(5 & 0xffffffffffffffff)) & 0xffffffffffffffff` |

## What the author wrote for a reader

Some parts of a source change no output, and they hold what its author wanted to say. Each of them crosses. The map is a set of rows in the two canonical tables, and the witness runs the probe of each one.

| bridge word | C | Python |
|---|---|---|
| `step_note` | `//` | `#` |
| `program_note` | `/* */` | `""" """` |
| `declare_constant` | `const` | `"const"` in `typing.Annotated[ctypes.c_int32, "const"]` |
| `address_constant` | `*const` | `"*const"` in the same note |
| `declare_temporary` | `register` | `"register"` in the same note |
| `file_unit`, `global_unit` | `static`, `extern` | the same note on the answer of the function |
| `unit_copy` | `inline` | the same note on the answer of the function |

- **Nothing in a comment changes.** C reads the inside of `/* */` only to find its end (C11 6.4.9), and so does the reader. A comment stands for one space, between any two tokens.
- **A comment keeps its place.** It stays on its own line, or at the end of its line. One in the middle of a statement goes to the end of that line, since Python allows none there.
- **At the end of a line** Python has only `#`. A comment with a sign at each end stands whole behind it, as `# """ small """`.
- **After a brace that closes a block**, a comment goes with what follows the brace.
- **A variable with a first value stays in its own block.** A second value of a `const` is a question.
- **A block alone**, `{ }` in C, is `if True:` in Python.

## The two loops

A `for` of C is not a `while` with more parts, and it is not the `for` of Python. Each of the three keeps its own rules.

| what the loop does | `for` of C | `while` | `for` of Python over a range |
|---|---|---|---|
| its variable | belongs to the loop | belongs to the block around it | stays after the loop |
| `continue` | runs the step, and then the test | runs the test | takes the next value |
| the end | the test runs in each turn | the test runs in each turn | read once |
| a new value of the variable in the body | the next turn reads it | the next turn reads it | lost |
| the variable after the last turn | one step past the last value | what the body left | the last value |

The bridge word is `loop_next`. The program holds it as `for_`, with its start, its test, its step and its body.

- **From C, with the same turns as a range:** `for i in range(a, b):`. The step adds 1, the test is `i < b`, the body changes neither `i` nor `b`, and `i` belongs to the loop. None of the differences above can then show.
- **From C, in each other case:** a `while` with two notes, `typing.Annotated[None, "for"]` before its start and `typing.Annotated[None, "step"]` before its step. The step also stands before each `continue`.
- **From Python:** `for i in range(a, b):` is the loop of C with the same turns. The transpiler asks where a difference would show.
- **A name inside itself:** C allows a loop variable with the name of another one in scope. Python has one scope in a function, and so it is a question.

## Values that change a variable

An expression of C can change a variable and give a value too. The value tells `x++` from `++x`.

| C | what `x` holds after it, from 5 | its own value | Python | bridge word |
|---|---|---|---|---|
| `x++` | 6 | 5 | `(x, x := x + 1)[0]` | `value_read_set` |
| `++x` | 6 | 6 | `(x := x + 1)` | `value_set_read` |
| `(x += 3)` | 8 | 8 | `(x := x + 3)` | `value_set_read` |
| `(x = 9)` | 9 | 9 | `(x := 9)` | `value_set_read` |

The sums in Python have the checks of the table of steps with no value.

- **On a line of its own**, nothing reads the value, and the four forms with 1 do the same.
- **C fixes no order** of the two sides of an operator, or of two arguments. `y = x++ + x` and `x = x++` thus have no value (C11 6.5 p2). Python gives them one, and so each is a question.
- **`x++` finds its variable once**, and `x = x + 1` finds it twice. The two part where finding it does something, as in `a[f()]++`, which is a question.
- **An array argument keeps its form.** `int *a` is `ctypes.POINTER(ctypes.c_int32)`, `int a[]` is `ctypes.Array[ctypes.c_int32]`, and `int a[3]` is `ctypes.c_int32 * 3`. C reads the three in the same way (C11 6.7.6.3 p7).
- **The length of an array**, `sizeof(a) / sizeof(a[0])`, is `a._length_` in Python, and not a number. The bridge word is `words_size`.

## Variables outside the functions

Each function has a variable of the file, and a change of it lasts after the call. The bridge word is `declare_file`.

| C | Python |
|---|---|
| `int x = 5;` before the functions | `x: ctypes.c_int32 = 5` before the functions |
| `int x;`, which starts at 0 | `x: ctypes.c_int32 = 0` |
| a function that changes `x` | `global x` at its start |
| a file with variables and no function | the note `typing.Annotated[None, "file"]` after them |

- **The first value needs no run** of the program, as C asks (C11 6.7.9 p4).
- **C fixes no order** of a read of `x` and a call that changes `x`. `x + f()` and `x += f()` are then questions, and so is `x++ + g()` where a call stands beside a change.
- **A name inside itself:** a variable of a function with the name of one of the file is a question.
- **A function of Python with no `global`** that gives `x` a value has another `x`, and it is a question.

## The program between the languages

A source reads as a program with no text of any language in it. These parts carry the steps above:

| part | what it holds |
|---|---|
| `declare` | a variable with no value |
| `array` | a type, a size for each row in each other, and the first values. With no first values, no element has a value |
| `at_`, `store` | one index for each size of the array |
| `bin`, `un` | an operator with its type. A signed one has no value where its result does not fit |
| `clear` | one value in each byte of an array |
| `for_` | a loop with its start, its test, its step and its body |
| `statics` | the variables outside the functions, each with its first value |
| `assign`, `post` | an expression that changes a variable, with the value after or the one before |
| `note` | a comment, whether it has a sign at each end, and whether it ends the line before it |
| `marks` | the bridge words of the declaration after it |
| `bind` | a variable of its own block or loop, with its first value |

## What Lean proves

| theorem | file | what it says |
|---|---|---|
| `translated_outputs` | `Lng/moves.lean` | the source and the target read as one program, and it ends the same way in C and in Python |
| `one_to_one`, `back`, `same_source` | `Lng/moves.lean` | the way back gives the canonical source, and two sources with one target read as one program |
| `same_outputs` | `Lng/meaning.lean` | a program has no value in C exactly where it has none in Python |
| `flavor_bijective` | `Lng/moves.lean` | the forms of an author in the two languages are one to one, for each translation that gives a target |
| `carry_back`, `carry_injective`, `carry_surjective` | `Lng/flavor.lean` | a form comes back as itself, two forms never become one, and each form there comes from one here |
| `relation_c` | `Lng/meaning.lean` | where C gives an operator a value, that value is the relation of its anchor, on 32 places and on 64, with a sign and with none |
| `plain_moves`, `signed_moves`, `shift_moves` | `Lng/meaning.lean` | each operator has the same value in both languages, or it has none in both, on 32 places and on 64 |
| `cast_moves` | `Lng/meaning.lean` | a value goes from each of the four types to each other one in the same way in both languages |

The proofs trust the model of each language in Lean, and they trust the reader. The runs below test both.

## What the runs check

| command | what it checks |
|---|---|
| `lng witness` | each form of the tables gives the value of its anchor, and each pair of words with no value stops it |
| `moves stops` | each step of the table above, and beside it the last step that has a value |
| `moves fuzzedge` | random programs close to those steps |
| `moves fuzz`, `fuzzpy`, `fuzzint`, `fuzzarray`, `deep` | random programs whose steps have values |
| `moves fuzzwrap` | random programs in the flavor whose signed sums wrap |
| `moves fuzzwide` | random programs whose expressions mix the four types |
| `moves fuzzfile` | random programs whose functions share variables |
| `moves fuzzstep` | random programs whose expressions change variables |
| `moves fuzznote` | random programs with comments in each kind of place, and with the words of a declaration |
| `moves torture`, `transcoder`, `delight` | sources from outside the project, as they are |

A trap of gcc says where C has no value. For a sum on 64 places that goes to 32, gcc has no trap, and the trap of clang is the witness. For a read of a place with no value, gcc has no trap. There two runs with other values in such places are the witness, or the warning of gcc is. Python must stop at that step, with the outputs before it the same. A target that gives a value there is a failure.

Each comment must be in the target and in the C of the way back, character for character. The tokenizer of Python reads those of Python.

## Where Python parts from C

- **Calls that wait.** Python bounds them at about 1000, and it bounds the parentheses in each other at 200. A chain of calls breaks neither rule. The writer gives one only where the plain form breaks a rule.
- **The order of two calls.** C does not give it, and Python does. The transpiler asks where one of the calls does more than give its answer.
- **A name that Python gives a value.** A read of an unset `sum` in the main program finds the function `sum`, and does not stop. The transpiler asks there.
- **A second turn.** C takes the value of a variable away where a block declares it again, and Python keeps it. The transpiler asks where a path reads it first.

- **A stop of Python.** A program written in Python that stops on an error has an end in Python. C has none there, and it goes on. The transpiler asks at each step that can stop.
- **A program that came from C.** Its first line in Python says that each stop is a step that C gives no value. The way back then takes the plain forms of C.

## The C program

The transpiler must be a program of C that reads the tables. The Lean code is its oracle, and the proofs hold for that code.

- **The tables hold the language.** Each mark is a cell of a TSV, with how tight it holds. So are each word that no name can be, the form of each statement and the text of each class. The C code has the steps alone, and it has no word of C or of Python in it.
- **The oracle decides.** For each program of each set, the C program must give the target of the Lean code, byte for byte, or the same questions. A difference is a fault of the C program.
- **The memory comes from the pool of the platform.** A pass counts, the program takes one cell at that count, and a second pass fills it. A pass that finds more than the count is a refusal with a reason. A cell of one call goes back before the call returns. The target is a text on the movable tier.
- **A record has a fixed bound**, with its text in it. A program is one cell of such records. Each part names its first child and its next one by their places.

Each choice copies code that is there:

| choice | the file that it copies |
|---|---|
| the pool opens with the program, and a table goes into one cell at its count | `src/lng/lng.c`, `lng_table_read` |
| a count, a cell at that count, a fill, and a refusal past it | arto, `includes/compute/entry/entry_listing.c`, `entry_listing` |
| a source goes into one cell at the size of its file | base, `qry_member_files.c`, `qry_member_file_blob_at` |
| the tokens and the comments: a count, one cell of fixed records, a fill, and a refusal past it | arto, `entry_listing.c`, `entry_listing` |
| the values: one cell at the most that the records of an expression make, and a refusal past it | arto, `entry_listing.c`, `entry_listing` |
| what each mark means, and the names of a source: sorted tables of fixed records, then a search by halves | `src/lng/lng.c`, `lng_words_settled` and `lng_words_has` |
| the program: one cell of fixed records, each with the place of its first part and of the next one | arto, `entry_listing.c`, `entry_listing` |
| the state of the names in a scope: a cell of the temporary tier, which goes back at the end of the scope | tabvla, `src/cli/code/symbols.c` |
| the questions: a text that grows, on the movable tier | `src/lng/lng.c`, `lng_note_line` |
| the words of the reader: one sorted table of fixed records with a count, then a search by halves | `src/lng/lng.c`, `lng_words_settled` and `lng_words_has` |
| the search of a sorted table by halves | arto, `ui/arto/arto.c`, `platform_sorted_found` |
| a temporary cell that goes back before the call returns | tabvla, `src/cli/code/symbols.c` |
| a text of one call, and a text that grows | LStar, `identity_internal.h`, `identity_text_begun` and `identity_movable_begun` |
| records in a fixed table with a count, and the target as a movable text | LStar, `monolith_emit.cpp` |

| step | what it gives | what the oracle compares |
|---|---|---|
| 1 | the tables, with the words of the Lean code in them | each target of the Lean code, before and after |
| 2 | the tokens and the comments of a source | the list of tokens |
| 3 | the expressions | the program of each expression |
| 4a | the types of the values of C | the value of each expression, and each question |
| 4b | the statements and the functions of C | the program of each source, and each question |
| 4c | the values, the statements and the functions of Python | the same as for C |
| 5 | the writer of each language | each target |
| 6 | the program for a person, in the place of the Lean one | all sets, on each system |

`c_text.tsv` and `python_text.tsv` have the form of each statement, of each head and of each value. A form has names for its gaps, as `left`, `right`, `type` and `test`. The writer of the Lean code fills these forms. A wrong form thus shows in its target. The reader of the Lean code names the same words in its patterns. The C program takes them from the forms.

The Lean program stays in use until step 6 has no difference. The comparison is a suite of its own, and it runs in CI on each system.

`src/lng/lng_move.c` is the C program, and `lng_source.c` is its reader of tokens and comments. `theory/lng/LngOracleMain.lean` prints the same list from the Lean code. `harness.py same tokens` runs both over each source and compares the bytes.

`lng_expression.c` is the reader of expressions. Each record of an expression takes one token at least. The count of the tokens is thus the bound of its cell, and the records of the parts stand before the record of the whole. A value of Python with more than one token, as `ctypes.c_int32(left).value`, is a form of the table. The reader walks the tokens of the form beside those of the source. `harness.py same expressions` starts an expression at each token of each source.

The reader calls itself for a value in another one, and `LNG_DEPTH_MAX` is the bound of that. The marks between values need no such call. Each open mark holds tighter than the one before it, and so the open marks stand in one table with a place for each level. A program of Windows reserves a stack of 8 MB, as Linux and macOS do.

`lng_value.c` gives each expression of C its types. C converts the two sides of an operator to one type (C11 6.3.1.8), and each such step is a record of its own. Each record of an expression stands after its parts, and so the maker walks the records and calls itself nowhere. C can have no value there, or the tables can lack the expression. The maker then gives the question of the Lean code, with the same words. The order counts here, since a person reads the first question in the order of the source.

`harness.py same values` compares the value of each expression, once for an author whose signed sums wrap and once for one whose sums do not. The types need the names of a source, and the statements will give them. Until then, a random table gives a type, a rule and a shape to each name. The random values use each name as what it is, and one in twenty as something else. Each question thus comes up.

`lng_statement.c` reads the statements, and `lng_unit.c` reads the functions, the variables outside them and the main program. One record holds what the reader knows of a name. That is its type, whether its scope is open, and whether it has a value for every input. A scope saves that state at its start and gives it back at its end. After a branch, a name has a value where each side that reaches its end gives one.

`lng_form.c` holds the forms of the statements. A row of the dirty table has a defect and the form that takes its place. The program writes the tokens of that form over those of the defect, and then it reads the statement again.

A statement that the tables do not hold is a question, and the reader goes on after it. A person thus gets all questions of a source at once. `LNG_BLOCKS_MAX` is the bound of the blocks in each other.

`harness.py same programs` compares the program of each source of C, or its questions. Half of its random sources have no fault, and the others have some. The exact cases of `lng_check_test.sh` run there too.

## Open

1. **An assignment with no order.** The answer `left` gives an order to the two sides of an operator. `a[i] = i++` and `x = x++` stay questions in that flavor.

2. **A stop that Python gives.** No form of C stops as Python does, and so each such stop is a question. A form of C with a check of its own answers it.

3. **The layout of a source does not cross.** The writer gives each program its own blank lines and margins. On a line of its own, `x++` comes back as `x = x + 1`, which does the same there.

4. **A step of an element as a value.** `y = a[i]++` is a question, since the forms of Python take a variable alone. So is the first size of an argument that runs an expression, as in `int a[i++]`.

5. **The other types.** `char`, `short`, structures and other pointers are questions. So is `long`, whose places are not the same on each system.

6. **The flags of the compiler belong in the dirty table of C, all of them.** A project says with its flags what its source alone does not say. From one system to another, only the places of a type and its sign can differ. The value itself does not.

   The name `uint32_t` says its places, and the names `long` and `wchar_t` do not. For such a name the author must give the flags and the target. The build files of a project often have them. Where they do not, the transpiler must ask, and it must not guess.

   | what a flag or a target answers | example |
   |---|---|
   | the places of a type | `long` has 32 on Windows and 64 on Linux, and `-m32` gives it 32 |
   | the sign of a type | `char` under `-funsigned-char` |
   | the places and the sign of `wchar_t` | gcc gives it 16 with no sign on Windows, and 32 with a sign on Linux for x86. `-fshort-wchar` gives it 16 with no sign there |
   | the values of a text | `-fwide-exec-charset` and `-finput-charset` |
   | the bytes of a structure | `-fpack-struct`, and the order of the bytes of the target |
   | a step with no value | `-fwrapv`, which is there now |

   An int of Python has no width. On the way back, the flags of the target thus give the places of each type. The Python must keep the name of the type for that. Where a value does not fit the type of the target, the transpiler must ask.

   A codebase can also have an idiom of its own over such a type, as with text in UTF-16 whose pairs it reads by hand. That is the flavor of its author. The dirty table has `-fwrapv` and `-fgnu89-inline` alone now, each a flavor that a person names.
