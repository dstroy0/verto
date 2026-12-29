#include <stdint.h>
#include <stdio.h>

int main(void)
{
    // the sum and the product leave the word, and each comes back modulo 2^32
    uint32_t a = 0xfffffff0u, b = 123456789u;
    printf("%u\n", a + b);
    printf("%u\n", a * b + 7u);
    printf("%u\n", b - a);
    printf("%u\n", -b);

    // the quotient and the remainder of Euclid, down to the greatest common divisor
    uint32_t x = 3528u, y = 3780u;
    while (y != 0u)
    {
        uint32_t r = x % y;
        x = y;
        y = r;
    }
    puts("the greatest common divisor of 3528 and 3780:");
    printf("%u\n", x);

    // 3^200 modulo 1000003, by squares
    uint32_t base = 3u, power = 200u, result = 1u;
    while (power)
    {
        if (power & 1u)
            result = result * base % 1000003u;
        base = base * base % 1000003u;
        power >>= 1;
    }
    printf("%u\n", result);

    // the xorshift of Marsaglia, and the ones in each of its words
    uint32_t state = 2463534242u, ones = 0u;
    for (uint32_t i = 0u; i < 5u; i++)
    {
        state ^= state << 13;
        state ^= state >> 17;
        state ^= state << 5;
        printf("%u\n", state);
        for (uint32_t bits = state; bits; bits &= bits - 1u)
            ones++;
    }
    printf("%u\n", ones);
    return 0;
}
