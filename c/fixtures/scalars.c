/*
 * Copyright (c) 2026 Lean FRO, LLC.
 * Released under the Apache License 2.0; see LICENSE and NOTICE.
 *
 * The milestone 1 fixtures' C, run (scripts/c-fixtures.sh): links with
 * csrc/src/fnv1a.c and csrc/src/siphash13.c, the files include_c froze,
 * each compiled alone by the host C compiler against the pinned
 * toolchain's lean.h, and prints the result of each function on the edge
 * inputs and on pseudo-random ones (splitmix64), one line per call:
 *
 *   fnv1a W H
 *   siphash13 K0 K1 M H
 *
 * in hexadecimal. `scalarcheck` compares each H with the Lean definition.
 */
#include <stdio.h>
#include <inttypes.h>
#include <stdint.h>

/* The fixtures, compiled as their own translation units. */
uint64_t lffi_fnv1a_word(uint64_t w);
uint64_t lffi_siphash13(uint64_t k0, uint64_t k1, uint64_t m);

static uint64_t lffi_splitmix64(uint64_t *s) {
  uint64_t z = (*s += 0x9e3779b97f4a7c15ULL);
  z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
  z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
  return z ^ (z >> 31);
}

static void fnv(uint64_t w) {
  printf("fnv1a %" PRIx64 " %" PRIx64 "\n", w, lffi_fnv1a_word(w));
}

static void sip(uint64_t k0, uint64_t k1, uint64_t m) {
  printf("siphash13 %" PRIx64 " %" PRIx64 " %" PRIx64 " %" PRIx64 "\n", k0, k1, m,
         lffi_siphash13(k0, k1, m));
}

int main(void) {
  static const uint64_t edges[] = {0, 1, 0xff, 0x100, 0x7fffffffffffffffULL,
                                   0x8000000000000000ULL, 0xffffffffffffffffULL,
                                   0x0706050403020100ULL, 0x6161616161616161ULL};
  const int n = (int)(sizeof edges / sizeof edges[0]);
  for (int i = 0; i < n; i++) fnv(edges[i]);
  for (int i = 0; i < n; i++)
    for (int j = 0; j < n; j++) sip(edges[i], edges[j], edges[(i + j) % n]);
  uint64_t s = 0x6c66666932303236ULL;
  for (int i = 0; i < 1000; i++) {
    uint64_t a = lffi_splitmix64(&s), b = lffi_splitmix64(&s), c = lffi_splitmix64(&s);
    fnv(a);
    sip(a, b, c);
  }
  return 0;
}
