# Math, from C to Python to C

```sh
python utils/test/harness.py lng round examples/math/math.c python
```

| file | what it is |
|---|---|
| [math.c](math.c) | the source, which a person wrote |
| [math.py](math.py) | the Python that the transpiler writes from `math.c` |
| [math_back.c](math_back.c) | the C that the transpiler writes from `math.py` |

The source has sums and products that leave the word, and the greatest common divisor of Euclid. It also has a power
by squares and the xorshift generator of Marsaglia.

## What Lean proves

The theorems are in [moves.lean](../../theory/lng/Lng/moves.lean) and [meaning.lean](../../theory/lng/Lng/meaning.lean).
They hold for each translation that gives a target.

- **`translated_outputs`:** the source and the target read as one program. That program writes the same outputs in C and
  in Python, for each count of steps. Where the source has no value, the target has none.
- **`one_to_one` and `back`:** the way back gives the canonical source of that program. The way there again gives the
  same target.
- **`same_source`:** two sources with one target read as one program.

The transpiler reads its own target back before it gives it. Where the two programs differ, it gives no target.

## What the proofs trust

- The model of C and of Python in Lean. It follows C11 and the Python reference.
- The reader. A theorem compares two readings, and none compares a reading with a compiler.
- The probes of the tables. The witness run holds each one to the cases of the ladder, and a signed one to edge values.

Random programs test these three with gcc and Python:

```sh
python utils/test/harness.py moves fuzz --count 300
python utils/test/harness.py moves fuzzpy --count 200
python utils/test/harness.py moves fuzzint --count 200
python utils/test/harness.py moves fuzzarray --count 200
python utils/test/harness.py moves fuzzedge --count 150
python utils/test/harness.py moves fuzznote --count 200
python utils/test/harness.py moves fuzzstep --count 200
python utils/test/harness.py moves fuzzfile --count 200
python utils/test/harness.py moves fuzzwrap --count 200
python utils/test/harness.py moves stops
```

## What the reader takes

- variables of `uint32_t` and `int`, with the operators, the comparisons, `&&`, `||` and `? :`
- `if`, `else`, `while`, `break` and `continue`, the `for` of C, and the `for` of Python over a range
- functions, with calls of a function by itself
- variables outside the functions, which each function can read and change
- arrays, `memset`, `exit` and `abort`
- assignments and steps as values, such as `y = x++`
- outputs of a word or of a text
- comments, and `const`, `register`, `static`, `inline` and `extern`

It asks about each other statement, with its line. It also asks where the two languages part:

- a shift of Python whose count can pass 31 with no check of it, since C gives it no value
- a step that can stop Python, such as an index past its array, since C does not stop there
- a sum of Python with no mask, since it leaves the word
- a variable that a second turn of a loop can read with no value, since Python keeps the last one
- an expression that changes a variable and reads it with no order, such as `x++ + x`
- two calls in one expression where one of them does more than give its answer

A person answers a question in the canonical table or in the dirty table.

**Author:** dstroy0 (Douglas Quigg) <dquigg123@gmail.com>
