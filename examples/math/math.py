"""C11 gives some steps no value, and this program stops at each of them."""

import ctypes

# the sum and the product leave the word, and each comes back modulo 2^32
a = 4294967280
b = 123456789
print((a + b) & 0xffffffff)
print((((a * b) & 0xffffffff) + 7) & 0xffffffff)
print((b - a) & 0xffffffff)
print((-b) & 0xffffffff)
# the quotient and the remainder of Euclid, down to the greatest common divisor
x = 3528
y = 3780
r: ctypes.c_uint32
while y != 0:
    r = x % y
    x = y
    y = r
print("the greatest common divisor of 3528 and 3780:\n", end="")
print(x)
# 3^200 modulo 1000003, by squares
base = 3
power = 200
result = 1
while power != 0:
    if (power & 1) != 0:
        result = ((result * base) & 0xffffffff) % 1000003
    base = ((base * base) & 0xffffffff) % 1000003
    power >>= 1
print(result)
# the xorshift of Marsaglia, and the ones in each of its words
state = 2463534242
ones = 0
i: ctypes.c_uint32
bits: ctypes.c_uint32
i = 0
while i < 5:
    state ^= (state << 13) & 0xffffffff
    state ^= state >> 17
    state ^= (state << 5) & 0xffffffff
    print(state)
    bits = state
    while bits != 0:
        ones += 1; ones &= 0xffffffff
        bits &= (bits - 1) & 0xffffffff
    i += 1; i &= 0xffffffff
print(ones)
