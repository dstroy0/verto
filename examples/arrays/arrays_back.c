#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

void sort(int32_t *a, int32_t n)
{
    int32_t i;
    int32_t j;
    int32_t t;
    i = 0;
    while (i < n)
    {
        j = 0;
        while ((j + 1) < (n - i))
        {
            if (a[j] > a[j + 1])
            {
                t = a[j];
                a[j] = a[j + 1];
                a[j + 1] = t;
            }
            j = j + 1;
        }
        i = i + 1;
    }
}

int32_t primes_to(int32_t n)
{
    int32_t out[n + 1];
    memset(out, 0, sizeof(out));
    int32_t count = 0;
    int32_t i;
    int32_t j;
    i = 2;
    while (i <= n)
    {
        if (out[i] != 0)
        {
            i = i + 1;
            continue;
        }
        count = count + 1;
        j = i * i;
        while (j <= n)
        {
            out[j] = 1;
            j = j + i;
        }
        i = i + 1;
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
    int32_t i;
    i = 0;
    while (i < 8)
    {
        printf("%d\n", a[i]);
        i = i + 1;
    }
    printf("%d\n", primes_to(1000));
    int32_t left[2][3] = {{1, 2, 3}, {4, 5, 6}};
    int32_t product[2][2];
    int32_t j;
    int32_t k;
    i = 0;
    while (i < 2)
    {
        j = 0;
        while (j < 2)
        {
            product[i][j] = 0;
            k = 0;
            while (k < 3)
            {
                product[i][j] = product[i][j] + (left[i][k] * left[j][k]);
                k = k + 1;
            }
            printf("%d\n", product[i][j]);
            j = j + 1;
        }
        i = i + 1;
    }
    if (product[0][1] != product[1][0])
    {
        abort();
    }
    printf("%u\n", depth(5000u));
    exit(0);
    return 0;
}
