"""C11 gives some steps no value, and this program stops at each of them."""

import ctypes
import fractions
import struct
import typing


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


# the greatest common divisor, by a call of the function itself
def gcd(a: ctypes.c_int32, b: ctypes.c_int32) -> ctypes.c_int32:
    return a if (b == 0) else (yield gcd(b, (lambda a, b: struct.pack("i", int(fractions.Fraction(a, b))) and a - b * int(fractions.Fraction(a, b)))(a, b)))


def is_prime(n: ctypes.c_int32) -> ctypes.c_int32:
    if n < 2:
        return 0
    typing.Annotated[None, "for"]
    d: ctypes.c_int32 = 2
    while struct.unpack("i", struct.pack("i", d * d))[0] <= n:
        if (lambda a, b: struct.pack("i", int(fractions.Fraction(a, b))) and a - b * int(fractions.Fraction(a, b)))(n, d) == 0:
            return 0
        typing.Annotated[None, "step"]
        d = struct.unpack("i", struct.pack("i", d + 1))[0]
    return 1


# the turns that a number takes to reach 1
def collatz(n):
    turns = 0
    while n != 1:
        n = ((((3 * n) & 0xffffffff) + 1) & 0xffffffff) if ((n % 2) != 0) else (n // 2)
        turns += 1; turns &= 0xffffffff
    return turns


def divide(a: ctypes.c_int32, b: ctypes.c_int32):
    if b == 0:
        print("no quotient\n", end="")
        return
    print(struct.unpack("i", struct.pack("i", int(fractions.Fraction(a, b))))[0])
    print((lambda a, b: struct.pack("i", int(fractions.Fraction(a, b))) and a - b * int(fractions.Fraction(a, b)))(a, b))


# C cuts a quotient toward 0, and Python takes it down
divide(7, 2)
divide(-7, 2)
divide(7, -2)
divide(-7, -2)
divide(7, 0)
print(chain(gcd(1071, -462)))
primes: ctypes.c_int32 = 0
n: ctypes.c_int32
for n in range(-5, 100):
    if (n > 50) and (not (n & 1)):
        continue
    primes = struct.unpack("i", struct.pack("i", primes + is_prime(n)))[0]
print(primes)
print(collatz(27))
# a shift down keeps the sign, and a comparison with an unsigned word has none
low: ctypes.c_int32 = -17
print(low >> 2)
print(int((low & 0xffffffff) < 1))
