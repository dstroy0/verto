#include <stdint.h>
#include <stdio.h>

// the greatest common divisor, by a call of the function itself
int32_t gcd(int32_t a, int32_t b)
{
    return (b == 0) ? a : gcd(b, a % b);
}

int32_t is_prime(int32_t n)
{
    if (n < 2)
    {
        return 0;
    }
    int32_t d;
    d = 2;
    while ((d * d) <= n)
    {
        if ((n % d) == 0)
        {
            return 0;
        }
        d = d + 1;
    }
    return 1;
}

// the turns that a number takes to reach 1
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
    printf("%d\n", a / b);
    printf("%d\n", a % b);
}

int main(void)
{
    // C cuts a quotient toward 0, and Python takes it down
    divide(7, 2);
    divide(-7, 2);
    divide(7, -2);
    divide(-7, -2);
    divide(7, 0);
    printf("%d\n", gcd(1071, -462));
    int32_t primes = 0;
    int32_t n;
    n = -5;
    while (n < 100)
    {
        if ((n > 50) && (!(n & 1)))
        {
            n = n + 1;
            continue;
        }
        primes = primes + is_prime(n);
        n = n + 1;
    }
    printf("%d\n", primes);
    printf("%u\n", collatz(27u));
    // a shift down keeps the sign, and a comparison with an unsigned word has none
    int32_t low = -17;
    printf("%d\n", low >> 2u);
    printf("%d\n", ((uint32_t)low) < 1u);
    return 0;
}
