#include <stdint.h>
#include <stdio.h>

int main(void)
{
    uint32_t a = 4294967280u;
    uint32_t b = 123456789u;
    printf("%u\n", a + b);
    printf("%u\n", (a * b) + 7u);
    printf("%u\n", b - a);
    printf("%u\n", -b);
    uint32_t x = 3528u;
    uint32_t y = 3780u;
    uint32_t r = 0u;
    while (y != 0u)
    {
        r = x % y;
        x = y;
        y = r;
    }
    fputs("the greatest common divisor of 3528 and 3780:\n", stdout);
    printf("%u\n", x);
    uint32_t base = 3u;
    uint32_t power = 200u;
    uint32_t result = 1u;
    while (power != 0u)
    {
        if ((power & 1u) != 0u)
        {
            result = (result * base) % 1000003u;
        }
        base = (base * base) % 1000003u;
        power >>= 1u;
    }
    printf("%u\n", result);
    uint32_t state = 2463534242u;
    uint32_t ones = 0u;
    uint32_t i = 0u;
    uint32_t bits = 0u;
    i = 0u;
    while (i < 5u)
    {
        state ^= state << 13u;
        state ^= state >> 17u;
        state ^= state << 5u;
        printf("%u\n", state);
        bits = state;
        while (bits != 0u)
        {
            ones += 1u;
            bits &= bits - 1u;
        }
        i += 1u;
    }
    printf("%u\n", ones);
    return 0;
}
