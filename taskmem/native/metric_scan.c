#include <float.h>
#include <fenv.h>
#include <math.h>
#include <stdint.h>
#include <stddef.h>
#include <string.h>

/* Return 0 when the caller must scan all rows. */
int taskmem_metric_filter_v1(const unsigned char *data, uint64_t bytes,
                             const double *query, uint32_t dim, double cutoff,
                             uint64_t *out, uint64_t capacity, uint64_t *written) {
    const uint16_t endian = 1;
    volatile double min_normal = DBL_MIN;
    if (!data || !query || !out || !written || dim == 0 || dim > 4096 ||
        sizeof(double) != 8 || DBL_MANT_DIG != 53 || DBL_MAX_EXP != 1024 ||
        FLT_RADIX != 2 || FLT_EVAL_METHOD != 0 || *(const unsigned char *)&endian != 1 ||
        fegetround() != FE_TONEAREST || min_normal * 0.5 == 0.0 ||
        !isfinite(cutoff) || cutoff < 0.0) return 0;
    uint64_t stride = (uint64_t)dim * 8;
    if (bytes > SIZE_MAX || bytes % stride != 0 || bytes / stride > capacity) return 0;
    for (uint32_t j = 0; j < dim; ++j) if (!isfinite(query[j])) return 0;

    double square = cutoff * cutoff;
    if (!isfinite(square) || (cutoff != 0.0 && square < DBL_MIN)) return 0;
    /* Inflate the rounded squared cutoff for a subtraction and product per
       coordinate, dim nonnegative additions, and rounding of the reference
       norm. The additive slack also retains subnormal squared differences. */
    double margin = 1.0 + 16.0 * ((double)dim + 4.0) * DBL_EPSILON;
    double threshold = square * margin + ((double)dim + 4.0) * DBL_MIN;
    if (!isfinite(threshold)) return 0;
    threshold = nextafter(threshold, INFINITY);
    if (!isfinite(threshold)) return 0;

    uint64_t used = 0, count = bytes / stride;
    for (uint64_t i = 0; i < count; ++i) {
        double sum = 0.0;
        for (uint32_t j = 0; j < dim; ++j) {
            double value;
            memcpy(&value, data + (size_t)(i * stride + (uint64_t)j * 8), 8);
            double diff = value - query[j];
            double term = diff * diff;
            sum += term;
        }
        if (!isfinite(sum) || sum <= threshold) out[used++] = i;
    }
    *written = used;
    return 1;
}
