# Arrays, from C to Python to C

```sh
python utils/test/harness.py lng round examples/arrays/arrays.c python
```

| file | what it is |
|---|---|
| [arrays.c](arrays.c) | the source, which a person wrote |
| [arrays.py](arrays.py) | the Python that the transpiler writes from `arrays.c` |
| [arrays_back.c](arrays_back.c) | the C that the transpiler writes from `arrays.py` |

## Arrays

- Each array in Python is one of `ctypes`. It has one type and one size, as in C. A function takes the array itself,
  and not a copy.
- C gives no value to an index past its array. Python stops there, and it counts an index below 0 from the end. An index
  thus has no sign here, and one below 0 lies past the array.
- A C array with two sizes has two sizes in Python too. An index past its row stops there.
- A C array with no first values has none in Python. Its elements are then objects, and a read of one with no value stops.

## Chains

Python counts each call that waits for another, and it stops at about 1000. It also reads at most 200 parentheses in each
other. A chain breaks neither rule, since each of its calls ends before the next one starts.

The transpiler writes a chain only where the plain form breaks one of the two rules:

- **A function that can call itself.** It hands back the call that it waits for, with `yield`. The loop `chain` runs
  each one. The function `depth` in the example is one.
- **An expression too deep for Python.** Each operator is a function on the value before it, as in `a.add(b).div(c)`.

These programs pass the limits of Python, and each one must move:

```sh
python utils/test/harness.py moves deep
```

**Author:** dstroy0 (Douglas Quigg) <dquigg123@gmail.com>
