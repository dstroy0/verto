import ctypes
import os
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
    i: ctypes.c_int32 = 0
    j: ctypes.c_int32 = 0
    t: ctypes.c_int32 = 0
    i = 0
    while i < n:
        j = 0
        while ctypes.c_int32(j + 1).value < ctypes.c_int32(n - i).value:
            if a[j & 0xffffffff] > a[ctypes.c_int32(j + 1).value & 0xffffffff]:
                t = a[j & 0xffffffff]
                a[j & 0xffffffff] = a[ctypes.c_int32(j + 1).value & 0xffffffff]
                a[ctypes.c_int32(j + 1).value & 0xffffffff] = t
            j = ctypes.c_int32(j + 1).value
        i = ctypes.c_int32(i + 1).value


def primes_to(n: ctypes.c_int32) -> ctypes.c_int32:
    out = (ctypes.c_int32 * (ctypes.c_int32(n + 1).value & 0xffffffff))()
    count: ctypes.c_int32 = 0
    i: ctypes.c_int32 = 0
    j: ctypes.c_int32 = 0
    i = 2
    while i <= n:
        if out[i & 0xffffffff] != 0:
            i = ctypes.c_int32(i + 1).value
            continue
        count = ctypes.c_int32(count + 1).value
        j = ctypes.c_int32(i * i).value
        while j <= n:
            out[j & 0xffffffff] = 1
            j = ctypes.c_int32(j + i).value
        i = ctypes.c_int32(i + 1).value
    return count


def depth(n):
    return 0 if (n == 0) else (((yield depth((n - 1) & 0xffffffff)) + 1) & 0xffffffff)


a = (ctypes.c_int32 * 8)(5, -3, 9, 0, -7, 2)
sort(a, 8)
i: ctypes.c_int32 = 0
i = 0
while i < 8:
    print(a[i & 0xffffffff])
    i = ctypes.c_int32(i + 1).value
print(primes_to(1000))
left = (ctypes.c_int32 * 6)(1, 2, 3, 4, 5, 6)
product = (ctypes.c_int32 * 4)()
j: ctypes.c_int32 = 0
k: ctypes.c_int32 = 0
i = 0
while i < 2:
    j = 0
    while j < 2:
        product[((((i & 0xffffffff) * 2) & 0xffffffff) + (j & 0xffffffff)) & 0xffffffff] = 0
        k = 0
        while k < 3:
            product[((((i & 0xffffffff) * 2) & 0xffffffff) + (j & 0xffffffff)) & 0xffffffff] = ctypes.c_int32(product[((((i & 0xffffffff) * 2) & 0xffffffff) + (j & 0xffffffff)) & 0xffffffff] + ctypes.c_int32(left[((((i & 0xffffffff) * 3) & 0xffffffff) + (k & 0xffffffff)) & 0xffffffff] * left[((((j & 0xffffffff) * 3) & 0xffffffff) + (k & 0xffffffff)) & 0xffffffff]).value).value
            k = ctypes.c_int32(k + 1).value
        print(product[((((i & 0xffffffff) * 2) & 0xffffffff) + (j & 0xffffffff)) & 0xffffffff])
        j = ctypes.c_int32(j + 1).value
    i = ctypes.c_int32(i + 1).value
if product[(((0 * 2) & 0xffffffff) + 1) & 0xffffffff] != product[(((1 * 2) & 0xffffffff) + 0) & 0xffffffff]:
    os.abort()
print(chain(depth(5000)))
sys.exit(0)
