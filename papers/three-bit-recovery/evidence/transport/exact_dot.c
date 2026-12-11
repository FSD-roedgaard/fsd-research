/* Exact residue matrix product. Each row of bt is a column of b.
   Residues are < 2048. Every partial sum of <= 512 products fits uint32_t. */
#include <stddef.h>
#include <stdint.h>

void residue_product(const uint16_t *a, const uint16_t *bt, uint16_t *c,
                     size_t m, size_t k, size_t n, unsigned p) {
    for (size_t i = 0; i < m; ++i) {
        const uint16_t *left = a + i*k;
        for (size_t j = 0; j < n; ++j) {
            const uint16_t *right = bt + j*k;
            uint64_t total = 0;
            for (size_t start = 0; start < k; start += 512) {
                const size_t end = start + 512 < k ? start + 512 : k;
                uint32_t partial = 0;
                for (size_t t = start; t < end; ++t)
                    partial += (uint32_t)left[t] * right[t];
                total += partial;
            }
            c[i*n+j] = (uint16_t)(total % p);
        }
    }
}
