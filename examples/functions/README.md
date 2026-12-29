# Functions and signed words, from C to Python to C

```sh
python utils/test/harness.py lng round examples/functions/functions.c python
```

| file | what it is |
|---|---|
| [functions.c](functions.c) | the source, which a person wrote |
| [functions.py](functions.py) | the Python that the transpiler writes from `functions.c` |
| [functions_back.c](functions_back.c) | the C that the transpiler writes from `functions.py` |

## Signed words

C gives no value to a signed sum that leaves its type, and an int of Python never leaves one. The signed relations of
Atlas wrap. The tables of the signed operators, [c_signed.tsv](../../src/lng/c_signed.tsv) and
[python_signed.tsv](../../src/lng/python_signed.tsv), thus hold forms that wrap in each language.

The sum `a + b` of two `int` values in C stands for that form. The two agree at each point where C gives a value. The
same holds for a shift whose count can pass 31: C takes the count modulo 32 here, as the ladder does.

Each form holds each of its operands once. A form that holds one twice runs a call in it twice, and the transpiler
refuses it.

## Functions

A function of Python takes its types from the words of the table. `ctypes.c_int32` is a signed word, and a parameter
with no note is a word with no sign.

C does not give the order of two calls in one expression, and Python does. The transpiler asks where one of the two
does more than give its answer.

A function that can call itself runs as a chain in Python. The example in [arrays](../arrays) says why.

## What it does not carry

The two languages end a quotient by 0 in different ways. The proofs say that it has no value in either.

**Author:** dstroy0 (Douglas Quigg) <dquigg123@gmail.com>
