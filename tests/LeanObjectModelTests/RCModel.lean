/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel

/-!
# The count primitives agree with Lean's own RC model

`RCModel` copies, verbatim apart from `abbrev` → `def` where it does not
matter, the count functions of Lean's `tests/verif/Verif/runtime/RC.lean`
(leanprover/lean4 at 98f26184b4, identical to v4.38.0-rc1's, whose
`lean.h` RC code it models). The `#guard`s check that `LeanObjectModel.incRefN` and
`LeanObjectModel.decRef` agree with them on every count near a threshold and
every increment near a chunk boundary.
-/

namespace RCModel

abbrev LEAN_RC_STICKY : Int32 := Int32.minValue + 0x10000000
abbrev LEAN_RC_STICKY_DROP : Int32 := Int32.minValue + 0x20000000
abbrev LEAN_RC_INC_MAX : USize := 0x10000
abbrev LEAN_RC_STUCK_ST : Int32 := Int32.minValue + LEAN_RC_INC_MAX.toUInt32.toInt32
abbrev isSt (rc : Int32) : Bool := rc > 0

def incRefHugeMt (rc : Int32) (n : USize) : Int32 := Id.run do
  let mut rc := rc
  let mut n := n
  while n > 0 && rc.toUInt32 > LEAN_RC_STICKY.toUInt32 do
    let chunk := min n LEAN_RC_INC_MAX
    rc := rc - chunk.toUInt32.toInt32
    n := n - chunk
  return rc

abbrev incRefHugeN (rc : Int32) (n : USize) : Int32 :=
  if isSt rc then
    if n > (Int32.maxValue - rc).toUInt32.toUSize then LEAN_RC_STUCK_ST
    else rc + n.toUInt32.toInt32
  else incRefHugeMt rc n

abbrev incRefN (rc : Int32) (n : USize) : Int32 := Id.run do
  if n > LEAN_RC_INC_MAX then return incRefHugeN rc n
  let mut rc := rc
  if isSt rc then
    rc := rc + n.toUInt32.toInt32
  else if rc.toUInt32 > LEAN_RC_STICKY.toUInt32 then
    rc := rc - n.toUInt32.toInt32
  return rc

abbrev decRefCold (rc : Int32) : Option Int32 := Id.run do
  let mut rc := rc
  if rc != 1 then
    if rc.toUInt32 ≤ LEAN_RC_STICKY_DROP.toUInt32 then return some rc
    let old := rc
    rc := rc + 1
    if old != -1 then return some rc
  return none

abbrev decRef (rc : Int32) : Option Int32 :=
  if rc > 1 then some (rc - 1)
  else if rc != 0 then decRefCold rc
  else some rc

end RCModel

namespace RCModelTest

/-- Counts at and next to every threshold. -/
def counts : List Int32 :=
  let base : List Int := [0, 1, 2, 3, -1, -2, 2 ^ 31 - 1, 2 ^ 31 - 2, -2 ^ 31,
    -2 ^ 31 + 0x10000000, -2 ^ 31 + 0x20000000, -2 ^ 31 + 0x10000, 2 ^ 31 - 0x10000, 100, -100]
  (base.flatMap fun c => [c - 1, c, c + 1]).map Int32.ofInt

/-- Increments at and next to the chunk size, and a few large ones. -/
def incs : List Nat :=
  [0, 1, 2, 0xffff, 0x10000, 0x10001, 0x20000, 0x7fffffff, 0x80000000, 0xffffffff, 0x123456]

def incAgrees (rc : Int32) (n : Nat) : Bool :=
  LeanObjectModel.incRefN rc.toInt n == (RCModel.incRefN rc (USize.ofNat n)).toInt

def decAgrees (rc : Int32) : Bool :=
  LeanObjectModel.decRef rc.toInt == (RCModel.decRef rc).map Int32.toInt

#guard counts.all fun rc => incs.all fun n => incAgrees rc n
#guard counts.all decAgrees

def coldAgrees (rc : Int32) : Bool :=
  rc == 1 || LeanObjectModel.decRefCold rc.toInt == (RCModel.decRefCold rc).map Int32.toInt

#guard counts.all coldAgrees

end RCModelTest
