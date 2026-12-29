import ctypes
import math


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


def gcd(a: ctypes.c_int32, b: ctypes.c_int32) -> ctypes.c_int32:
    return a if (b == 0) else (yield gcd(b, int(math.fmod(a, b))))


def is_prime(n: ctypes.c_int32) -> ctypes.c_int32:
    if n < 2:
        return 0
    d: ctypes.c_int32 = 0
    d = 2
    while ctypes.c_int32(d * d).value <= n:
        if int(math.fmod(n, d)) == 0:
            return 0
        d = ctypes.c_int32(d + 1).value
    return 1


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
    print(ctypes.c_int32(int(a / b)).value)
    print(int(math.fmod(a, b)))


divide(7, 2)
divide(-7, 2)
divide(7, -2)
divide(-7, -2)
divide(7, 0)
print(chain(gcd(1071, -462)))
primes: ctypes.c_int32 = 0
n: ctypes.c_int32 = 0
n = -5
while n < 100:
    if (n > 50) and (not (n & 1)):
        n = ctypes.c_int32(n + 1).value
        continue
    primes = ctypes.c_int32(primes + is_prime(n)).value
    n = ctypes.c_int32(n + 1).value
print(primes)
print(collatz(27))
low: ctypes.c_int32 = -17
print(low >> 2)
print(int((low & 0xffffffff) < 1))
