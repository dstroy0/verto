#include <stdio.h>
#include <stdlib.h>
#include <string.h>

void sort(int *a, int n)
{
    for (int i = 0; i < n; i++)
        for (int j = 0; j + 1 < n - i; j++)
            if (a[j] > a[j + 1])
            {
                int t = a[j];
                a[j] = a[j + 1];
                a[j + 1] = t;
            }
}

int primes_to(int n)
{
    int out[n + 1];
    memset(out, 0, sizeof(out));
    int count = 0;
    for (int i = 2; i <= n; i++)
    {
        if (out[i])
            continue;
        count++;
        for (int j = i * i; j <= n; j += i)
            out[j] = 1;
    }
    return count;
}

// a call that waits for 5000 others, which Python runs as a chain
unsigned depth(unsigned n)
{
    return n == 0 ? 0 : depth(n - 1) + 1;
}

int main(void)
{
    int a[8] = {5, -3, 9, 0, -7, 2};
    sort(a, 8);
    for (int i = 0; i < 8; i++)
        printf("%d\n", a[i]);
    printf("%d\n", primes_to(1000));
    int left[2][3] = {{1, 2, 3}, {4, 5, 6}};
    int product[2][2];
    for (int i = 0; i < 2; i++)
        for (int j = 0; j < 2; j++)
        {
            product[i][j] = 0;
            for (int k = 0; k < 3; k++)
                product[i][j] += left[i][k] * left[j][k];
            printf("%d\n", product[i][j]);
        }
    if (product[0][1] != product[1][0])
        abort();
    printf("%u\n", depth(5000));
    exit(0);
}
