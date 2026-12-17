/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanFFIC.Fixtures.Fnv1a
import LeanFFIC.Fixtures.SipHash

/-!
# Test vectors of the Lean definitions

Published vectors check the algorithms; `scripts/c-fixtures.sh` then checks
the C against these definitions on many more inputs.
-/

namespace LeanFFICTests.Vectors

open LeanFFIC.Fixtures

/-! FNV-1a (64-bit): the offset basis is the hash of the empty string; the
hashes of "a" and "foobar" are the published FNV-1a 64-bit test values. -/

#guard Fnv1a.fnv1a [] == 0xcbf29ce484222325
#guard Fnv1a.fnv1a "a".toUTF8.toList == 0xaf63dc4c8601ec8c
#guard Fnv1a.fnv1a "foobar".toUTF8.toList == 0x85944171f73967e8

/-- The word whose eight bytes, least significant first, are `bs`. -/
def ofBytes (bs : List UInt8) : UInt64 :=
  bs.foldr (init := 0) fun b w => (w <<< 8) ||| b.toUInt64

-- A word's hash is the hash of its bytes, least significant first.
#guard Fnv1a.wordBytes (ofBytes "abcdefgh".toUTF8.toList) == "abcdefgh".toUTF8.toList
#guard Fnv1a.fnv1aWord (ofBytes "abcdefgh".toUTF8.toList) == Fnv1a.fnv1a "abcdefgh".toUTF8.toList
#guard Fnv1a.fnv1aWord 0 == Fnv1a.fnv1a (List.replicate 8 0)

/-! SipHash: the reference SipHash-2-4 vector for the key `00 01 ... 0f` and
the message `00 01 ... 07` (Aumasson and Bernstein's `vectors.h`, the
8-byte entry) checks the algorithm; the SipHash-1-3 values are those of
Rust's `std::hash::DefaultHasher` (SipHash-1-3 under the zero key) on a
`u64`, as asm_extern's SipHash example records them. -/

#guard SipHash.sipHash 2 4 0x0706050403020100 0x0f0e0d0c0b0a0908 0x0706050403020100 ==
  0x93f5f5799a932462
#guard SipHash.siphash13 0 0 0 == 0xbd60acb658c79e45
#guard SipHash.siphash13 0 0 0x0706050403020100 == 0xead411e67ebe2eea
#guard SipHash.siphash13 0 0 0xffffffffffffffff == 0x2f205be2fec8e38d
#guard SipHash.siphash13 0x0706050403020100 0x0f0e0d0c0b0a0908 0x0706050403020100 ==
  0x369095118d299a8e

end LeanFFICTests.Vectors
