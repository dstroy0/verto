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

C gives no value to a signed sum that does not fit, and an int of Python has no end. The Python here thus stops where the
sum does not fit. The forms are in the tables of the signed operators, [c_signed.tsv](../../src/lng/c_signed.tsv) and
[python_signed.tsv](../../src/lng/python_signed.tsv).

A shift whose count can pass 31 stops there too. The [workbook](../../theory/workbooks/transpiler/programs.md) lists
each step that has no value, with the form that stops.

Each form holds each of its operands once. A form that holds one twice runs a call in it twice, and the transpiler
refuses it.

## Functions

A function of Python takes its types from the words of the table. `ctypes.c_int32` is a signed word, and a parameter
with no note is a word with no sign.

C does not give the order of two calls in one expression, and Python does. The transpiler asks where one of the two
does more than give its answer.

A function that can call itself runs as a chain in Python. The example in [arrays](../arrays) says why.

**Author:** dstroy0 (Douglas Quigg) <dquigg123@gmail.com>
