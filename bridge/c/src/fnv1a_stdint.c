/*
 * Copyright (c) 2026 Lean FRO, LLC.
 * Released under the Apache License 2.0; see LICENSE and NOTICE.
 *
 * FNV-1a (64-bit) of the eight bytes of `w`, least significant first, as
 * `LeanFFIC.Fixtures.Fnv1a.fnv1aWord` (PLAN.md, milestone 1).
 *
 * The bridge's lean.h-free copy of c/csrc/src/fnv1a.c (copied verbatim as
 * src/fnv1a.c): the same function, with <stdint.h> for <lean/lean.h>,
 * whose unit is too heavy to prove against (bridge/README.md).
 */
#include <stdint.h>

uint64_t lffi_fnv1a_word(uint64_t w) {
  uint64_t h = 0xcbf29ce484222325ULL;
  for (int i = 0; i < 8; i++) {
    h ^= (w >> (8 * i)) & 0xff;
    h *= 0x100000001b3ULL;
  }
  return h;
}
