"""C11 gives some steps no value, and this program stops at each of them."""

import ctypes
import os
import struct
import sys


def chain(call):
    waiting, answer = [call], None
    while waiting:
        try:
            waiting.append(waiting[-1].send(answer))
            answer = None
        except StopIteration as end:
            waiting.pop()
            answer = end.value
    return answer


def sort(a: ctypes.POINTER(ctypes.c_int32), n: ctypes.c_int32):
    i: ctypes.c_int32
    j: ctypes.c_int32
    t: ctypes.c_int32
    i = 0
    while i < n:
        j = 0
        while struct.unpack("i", struct.pack("i", j + 1))[0] < struct.unpack("i", struct.pack("i", n - i))[0]:
            if a[j & 0xffffffff] > a[struct.unpack("i", struct.pack("i", j + 1))[0] & 0xffffffff]:
                t = a[j & 0xffffffff]
                a[j & 0xffffffff] = a[struct.unpack("i", struct.pack("i", j + 1))[0] & 0xffffffff]
                a[struct.unpack("i", struct.pack("i", j + 1))[0] & 0xffffffff] = t
            j = struct.unpack("i", struct.pack("i", j + 1))[0]
        i = struct.unpack("i", struct.pack("i", i + 1))[0]


def primes_to(n: ctypes.c_int32) -> ctypes.c_int32:
    out = (ctypes.c_int32 * (struct.unpack("i", struct.pack("i", n + 1))[0] or None))()
    count: ctypes.c_int32 = 0
    i: ctypes.c_int32
    j: ctypes.c_int32
    i = 2
    while i <= n:
        if out[i & 0xffffffff] != 0:
            i = struct.unpack("i", struct.pack("i", i + 1))[0]
            continue
        count = struct.unpack("i", struct.pack("i", count + 1))[0]
        j = struct.unpack("i", struct.pack("i", i * i))[0]
        while j <= n:
            out[j & 0xffffffff] = 1
            j = struct.unpack("i", struct.pack("i", j + i))[0]
        i = struct.unpack("i", struct.pack("i", i + 1))[0]
    return count


# a call that waits for 5000 others, which Python runs as a chain
def depth(n):
    return 0 if (n == 0) else (((yield depth((n - 1) & 0xffffffff)) + 1) & 0xffffffff)


a = (ctypes.c_int32 * 8)(5, -3, 9, 0, -7, 2)
sort(a, 8)
i: ctypes.c_int32
i = 0
while i < 8:
    print(a[i & 0xffffffff])
    i = struct.unpack("i", struct.pack("i", i + 1))[0]
print(primes_to(1000))
left = (ctypes.c_int32 * 3 * 2)((1, 2, 3), (4, 5, 6))
product: ctypes.Array[ctypes.c_int32] = (ctypes.py_object * 2 * 2)()
j: ctypes.c_int32
k: ctypes.c_int32
i = 0
while i < 2:
    j = 0
    while j < 2:
        product[i & 0xffffffff][j & 0xffffffff] = 0
        k = 0
        while k < 3:
            product[i & 0xffffffff][j & 0xffffffff] = struct.unpack("i", struct.pack("i", product[i & 0xffffffff][j & 0xffffffff] + struct.unpack("i", struct.pack("i", left[i & 0xffffffff][k & 0xffffffff] * left[j & 0xffffffff][k & 0xffffffff]))[0]))[0]
            k = struct.unpack("i", struct.pack("i", k + 1))[0]
        print(product[i & 0xffffffff][j & 0xffffffff])
        j = struct.unpack("i", struct.pack("i", j + 1))[0]
    i = struct.unpack("i", struct.pack("i", i + 1))[0]
if product[0][1] != product[1][0]:
    os.abort()
print(chain(depth(5000)))
sys.exit(0)
