#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

void sort(int32_t *a, int32_t n)
{
    for (int32_t i = 0; i < n; i = i + 1)
    {
        for (int32_t j = 0; (j + 1) < (n - i); j = j + 1)
        {
            if (a[j] > a[j + 1])
            {
                int32_t t = a[j];
                a[j] = a[j + 1];
                a[j + 1] = t;
            }
        }
    }
}

int32_t primes_to(int32_t n)
{
    int32_t out[n + 1];
    memset(out, 0, sizeof(out));
    int32_t count = 0;
    for (int32_t i = 2; i <= n; i = i + 1)
    {
        if (out[i] != 0)
        {
            continue;
        }
        count = count + 1;
        for (int32_t j = i * i; j <= n; j = j + i)
        {
            out[j] = 1;
        }
    }
    return count;
}

// a call that waits for 5000 others, which Python runs as a chain
uint32_t depth(uint32_t n)
{
    return (n == 0u) ? 0u : (depth(n - 1u) + 1u);
}

int main(void)
{
    int32_t a[8] = {5, -3, 9, 0, -7, 2};
    sort(a, 8);
    for (int32_t i = 0; i < 8; i = i + 1)
    {
        printf("%d\n", a[i]);
    }
    printf("%d\n", primes_to(1000));
    int32_t left[2][3] = {{1, 2, 3}, {4, 5, 6}};
    int32_t product[2][2];
    for (int32_t i = 0; i < 2; i = i + 1)
    {
        for (int32_t j = 0; j < 2; j = j + 1)
        {
            product[i][j] = 0;
            for (int32_t k = 0; k < 3; k = k + 1)
            {
                product[i][j] = product[i][j] + (left[i][k] * left[j][k]);
            }
            printf("%d\n", product[i][j]);
        }
    }
    if (product[0][1] != product[1][0])
    {
        abort();
    }
    printf("%u\n", depth(5000u));
    exit(0);
    return 0;
}
