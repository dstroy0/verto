#include <stdio.h>

// the greatest common divisor, by a call of the function itself
int gcd(int a, int b)
{
    return b == 0 ? a : gcd(b, a % b);
}

int is_prime(int n)
{
    if (n < 2)
        return 0;
    for (int d = 2; d * d <= n; d++)
    {
        if (n % d == 0)
            return 0;
    }
    return 1;
}

// the turns that a number takes to reach 1
unsigned collatz(unsigned n)
{
    unsigned turns = 0;
    while (n != 1)
    {
        n = n % 2 ? 3 * n + 1 : n / 2;
        turns++;
    }
    return turns;
}

void divide(int a, int b)
{
    if (b == 0)
    {
        puts("no quotient");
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
    int primes = 0;
    for (int n = -5; n < 100; n++)
    {
        if (n > 50 && !(n & 1))
            continue;
        primes += is_prime(n);
    }
    printf("%d\n", primes);
    printf("%u\n", collatz(27));
    // a shift down keeps the sign, and a comparison with an unsigned word has none
    int low = -17;
    printf("%d\n", low >> 2);
    printf("%d\n", low < 1u);
    return 0;
}
