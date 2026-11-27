/* Inputs for the harness: seeded random bit patterns, plus a modest
 * structured list (the full structured suite is M3's job, docs/TESTING.md).
 *
 * Harness code, not the implementation: no Lean twin. */
#ifndef USCALE_HARNESS_INPUTS_H
#define USCALE_HARNESS_INPUTS_H

#include <stddef.h>
#include <stdint.h>

/* splitmix64: advances *state and returns the next 64 random bits. */
uint64_t rng_next(uint64_t *state);

/* A uniform integer in [lo, hi]. */
int rng_range(uint64_t *state, int lo, int hi);

double bits_to_double(uint64_t bits);
uint64_t double_to_bits(double x);

/* The structured inputs, each value also negated. Returns a malloc'd array
 * and sets *n, or returns NULL if out of memory. */
double *structured_inputs(size_t *n);

#endif
