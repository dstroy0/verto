#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

void sort(int32_t *a, int32_t n)
{
    int32_t i = 0;
    int32_t j = 0;
    int32_t t = 0;
    i = 0;
    while (i < n)
    {
        j = 0;
        while (((int32_t)(((uint32_t)j) + ((uint32_t)1))) < ((int32_t)(((uint32_t)n) - ((uint32_t)i))))
        {
            if (a[j] > a[(int32_t)(((uint32_t)j) + ((uint32_t)1))])
            {
                t = a[j];
                a[j] = a[(int32_t)(((uint32_t)j) + ((uint32_t)1))];
                a[(int32_t)(((uint32_t)j) + ((uint32_t)1))] = t;
            }
            j = (int32_t)(((uint32_t)j) + ((uint32_t)1));
        }
        i = (int32_t)(((uint32_t)i) + ((uint32_t)1));
    }
}

int32_t primes_to(int32_t n)
{
    int32_t out[(int32_t)(((uint32_t)n) + ((uint32_t)1))];
    memset(out, 0, sizeof(out));
    int32_t count = 0;
    int32_t i = 0;
    int32_t j = 0;
    i = 2;
    while (i <= n)
    {
        if (out[i] != 0)
        {
            i = (int32_t)(((uint32_t)i) + ((uint32_t)1));
            continue;
        }
        count = (int32_t)(((uint32_t)count) + ((uint32_t)1));
        j = (int32_t)(((uint32_t)i) * ((uint32_t)i));
        while (j <= n)
        {
            out[j] = 1;
            j = (int32_t)(((uint32_t)j) + ((uint32_t)i));
        }
        i = (int32_t)(((uint32_t)i) + ((uint32_t)1));
    }
    return count;
}

uint32_t depth(uint32_t n)
{
    return (n == 0u) ? 0u : (depth(n - 1u) + 1u);
}

int main(void)
{
    int32_t a[8] = {5, -3, 9, 0, -7, 2};
    sort(a, 8);
    int32_t i = 0;
    i = 0;
    while (i < 8)
    {
        printf("%d\n", a[i]);
        i = (int32_t)(((uint32_t)i) + ((uint32_t)1));
    }
    printf("%d\n", primes_to(1000));
    int32_t left[6] = {1, 2, 3, 4, 5, 6};
    int32_t product[4] = {0};
    int32_t j = 0;
    int32_t k = 0;
    i = 0;
    while (i < 2)
    {
        j = 0;
        while (j < 2)
        {
            product[(((uint32_t)i) * 2u) + ((uint32_t)j)] = 0;
            k = 0;
            while (k < 3)
            {
                product[(((uint32_t)i) * 2u) + ((uint32_t)j)] = (int32_t)(((uint32_t)product[(((uint32_t)i) * 2u) + ((uint32_t)j)]) + ((uint32_t)((int32_t)(((uint32_t)left[(((uint32_t)i) * 3u) + ((uint32_t)k)]) * ((uint32_t)left[(((uint32_t)j) * 3u) + ((uint32_t)k)])))));
                k = (int32_t)(((uint32_t)k) + ((uint32_t)1));
            }
            printf("%d\n", product[(((uint32_t)i) * 2u) + ((uint32_t)j)]);
            j = (int32_t)(((uint32_t)j) + ((uint32_t)1));
        }
        i = (int32_t)(((uint32_t)i) + ((uint32_t)1));
    }
    if (product[(0u * 2u) + 1u] != product[(1u * 2u) + 0u])
    {
        abort();
    }
    printf("%u\n", depth(5000u));
    exit(0);
    return 0;
}
