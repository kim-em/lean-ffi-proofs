/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanCFrontendEmbed

/-!
# FNV-1a on a word

The milestone 1 fixture (PLAN.md, *Milestones*, 1): FNV-1a (64-bit) of
the eight bytes of a `UInt64`, least significant first, in Lean
(`fnv1aWord`) and in C (`csrc/src/fnv1a.c`, frozen in `unit` by
`include_c` against the header lock `csrc/lean.json`).
-/

namespace LeanFFIC.Fixtures.Fnv1a

/-- The FNV-1a 64-bit offset basis. -/
def offsetBasis : UInt64 := 0xcbf29ce484222325

/-- The FNV-1a 64-bit prime, `2^40 + 2^8 + 0xb3`. -/
def prime : UInt64 := 0x100000001b3

/-- One FNV-1a step: xor in the byte, then multiply by the prime. -/
def step (h : UInt64) (b : UInt8) : UInt64 := (h ^^^ b.toUInt64) * prime

/-- FNV-1a (64-bit) of a byte string. -/
def fnv1a (bs : List UInt8) : UInt64 := bs.foldl step offsetBasis

/-- The eight bytes of a word, least significant first. -/
def wordBytes (w : UInt64) : List UInt8 :=
  (List.range 8).map fun i => (w >>> (8 * i.toUInt64)).toUInt8

/-- FNV-1a of the eight bytes of `w`, least significant first: what
`lffi_fnv1a_word` computes. -/
def fnv1aWord (w : UInt64) : UInt64 := fnv1a (wordBytes w)

/-- The C symbol of the fixture. -/
def symbol : String := "lffi_fnv1a_word"

/-- `csrc/src/fnv1a.c`, frozen (`include_c`): its AST, with `lean.h` and
the headers it includes, and the record of the pinned environment. -/
noncomputable def unit : LeanCFrontend.Embed.Included :=
  include_c "fnv1a.c" using "../../csrc/lean.json"

end LeanFFIC.Fixtures.Fnv1a
