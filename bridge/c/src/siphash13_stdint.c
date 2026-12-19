/*
 * Copyright (c) 2026 Lean FRO, LLC.
 * Released under the Apache License 2.0; see LICENSE and NOTICE.
 *
 * SipHash-1-3 of one 64-bit message word `m` under the 128-bit key
 * (k0, k1), as `LeanFFIC.Fixtures.SipHash.siphash13` (PLAN.md,
 * milestone 1): one compression round per block, the final block carrying
 * the message length (8) in its top byte, three finalization rounds.
 *
 * The bridge's lean.h-free copy of c/csrc/src/siphash13.c: the same
 * function, with <stdint.h> for <lean/lean.h>, whose unit is too heavy to
 * prove against (bridge/README.md).
 */
#include <stdint.h>

static uint64_t lffi_rotl(uint64_t x, int b) { return (x << b) | (x >> (64 - b)); }

#define LFFI_SIPROUND                                                     \
  do {                                                                    \
    v0 += v1; v1 = lffi_rotl(v1, 13); v1 ^= v0; v0 = lffi_rotl(v0, 32);   \
    v2 += v3; v3 = lffi_rotl(v3, 16); v3 ^= v2;                           \
    v0 += v3; v3 = lffi_rotl(v3, 21); v3 ^= v0;                           \
    v2 += v1; v1 = lffi_rotl(v1, 17); v1 ^= v2; v2 = lffi_rotl(v2, 32);   \
  } while (0)

uint64_t lffi_siphash13(uint64_t k0, uint64_t k1, uint64_t m) {
  uint64_t v0 = k0 ^ 0x736f6d6570736575ULL;
  uint64_t v1 = k1 ^ 0x646f72616e646f6dULL;
  uint64_t v2 = k0 ^ 0x6c7967656e657261ULL;
  uint64_t v3 = k1 ^ 0x7465646279746573ULL;
  uint64_t b = (uint64_t)8 << 56;
  v3 ^= m; LFFI_SIPROUND; v0 ^= m;
  v3 ^= b; LFFI_SIPROUND; v0 ^= b;
  v2 ^= 0xff;
  LFFI_SIPROUND; LFFI_SIPROUND; LFFI_SIPROUND;
  return v0 ^ v1 ^ v2 ^ v3;
}
