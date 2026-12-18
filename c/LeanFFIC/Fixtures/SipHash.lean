/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanCFrontendEmbed

/-!
# SipHash-1-3 on a word

The milestone 1 fixture (PLAN.md, *Milestones*, 1): SipHash-1-3 of one
64-bit message word, read little-endian, under a 128-bit key `(k0, k1)`, in
Lean (`siphash13`) and in C (`csrc/src/siphash13.c`, frozen in `unit` by
`include_c` against the header lock `csrc/lean.json`).

SipHash-`c`-`d` (Aumasson and Bernstein, 2012) initializes four state
words from the key, xors each 8-byte block of the message into the state
around `c` SipRounds, then a final block carrying the message length in its
top byte, then runs `d` more rounds and xors the four words together.
-/

namespace LeanFFIC.Fixtures.SipHash

/-- Rotate left by `n` bits, for `0 < n < 64`. -/
def rotl (x n : UInt64) : UInt64 := (x <<< n) ||| (x >>> (64 - n))

/-- The state: four 64-bit words. -/
structure State where
  v0 : UInt64
  v1 : UInt64
  v2 : UInt64
  v3 : UInt64
  deriving BEq, Repr

/-- One SipRound. -/
def sipRound (s : State) : State :=
  let v0 := s.v0 + s.v1
  let v1 := rotl s.v1 13 ^^^ v0
  let v0 := rotl v0 32
  let v2 := s.v2 + s.v3
  let v3 := rotl s.v3 16 ^^^ v2
  let v0 := v0 + v3
  let v3 := rotl v3 21 ^^^ v0
  let v2 := v2 + v1
  let v1 := rotl v1 17 ^^^ v2
  let v2 := rotl v2 32
  ⟨v0, v1, v2, v3⟩

/-- `n` SipRounds. -/
def sipRounds : Nat → State → State
  | 0, s => s
  | n + 1, s => sipRounds n (sipRound s)

/-- SipHash-`c`-`d` of the 8-byte message `m` (little-endian) under the
key `(k0, k1)`. -/
def sipHash (c d : Nat) (k0 k1 m : UInt64) : UInt64 :=
  let s : State := ⟨k0 ^^^ 0x736f6d6570736575, k1 ^^^ 0x646f72616e646f6d,
    k0 ^^^ 0x6c7967656e657261, k1 ^^^ 0x7465646279746573⟩
  let compress (s : State) (b : UInt64) : State :=
    let s := sipRounds c { s with v3 := s.v3 ^^^ b }
    { s with v0 := s.v0 ^^^ b }
  let s := compress s m
  let s := compress s ((8 : UInt64) <<< 56)
  let s := sipRounds d { s with v2 := s.v2 ^^^ 0xff }
  s.v0 ^^^ s.v1 ^^^ s.v2 ^^^ s.v3

/-- SipHash-1-3: what `lffi_siphash13` computes. -/
def siphash13 (k0 k1 m : UInt64) : UInt64 := sipHash 1 3 k0 k1 m

/-- The C symbol of the fixture. -/
def symbol : String := "lffi_siphash13"

/-- `csrc/src/siphash13.c`, frozen (`include_c`): its AST, with `lean.h`
and the headers it includes, and the record of the pinned environment. -/
noncomputable def unit : LeanCFrontend.Embed.Included :=
  include_c "siphash13.c" using "../../csrc/lean.json"

end LeanFFIC.Fixtures.SipHash
