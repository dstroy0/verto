#include <stdint.h>
#include <stdio.h>

int32_t gcd(int32_t a, int32_t b)
{
    return (b == 0) ? a : gcd(b, (int32_t)(((int64_t)a) % b));
}

int32_t is_prime(int32_t n)
{
    if (n < 2)
    {
        return 0;
    }
    int32_t d = 0;
    d = 2;
    while (((int32_t)(((uint32_t)d) * ((uint32_t)d))) <= n)
    {
        if (((int32_t)(((int64_t)n) % d)) == 0)
        {
            return 0;
        }
        d = (int32_t)(((uint32_t)d) + ((uint32_t)1));
    }
    return 1;
}

uint32_t collatz(uint32_t n)
{
    uint32_t turns = 0u;
    while (n != 1u)
    {
        n = ((n % 2u) != 0u) ? ((3u * n) + 1u) : (n / 2u);
        turns += 1u;
    }
    return turns;
}

void divide(int32_t a, int32_t b)
{
    if (b == 0)
    {
        fputs("no quotient\n", stdout);
        return;
    }
    printf("%d\n", (int32_t)(((int64_t)a) / b));
    printf("%d\n", (int32_t)(((int64_t)a) % b));
}

int main(void)
{
    divide(7, 2);
    divide(-7, 2);
    divide(7, -2);
    divide(-7, -2);
    divide(7, 0);
    printf("%d\n", gcd(1071, -462));
    int32_t primes = 0;
    int32_t n = 0;
    n = -5;
    while (n < 100)
    {
        if ((n > 50) && (!(n & 1)))
        {
            n = (int32_t)(((uint32_t)n) + ((uint32_t)1));
            continue;
        }
        primes = (int32_t)(((uint32_t)primes) + ((uint32_t)is_prime(n)));
        n = (int32_t)(((uint32_t)n) + ((uint32_t)1));
    }
    printf("%d\n", primes);
    printf("%u\n", collatz(27u));
    int32_t low = -17;
    printf("%d\n", low >> 2u);
    printf("%d\n", ((uint32_t)low) < 1u);
    return 0;
}
