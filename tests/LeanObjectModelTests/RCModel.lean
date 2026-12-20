/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel

/-!
# The count primitives agree with Lean's own RC model

`RCModel` copies, verbatim apart from `abbrev` → `def` where it does not
matter and without the docstrings and proofs, the count functions,
the classification of counts, `refCount`, the runs (`Op`, `run`,
`runIdeal`, `tracks`) and `lean_mark_mt`'s count (`isUnshared`,
`markMtRc`) of Lean's `tests/verif/Verif/runtime/RC.lean`
(leanprover/lean4 at 98f26184b4, identical to v4.38.0-rc1's, whose
`lean.h` RC code it models). The `#guard`s check that `LeanObjectModel.incRefN` and
`LeanObjectModel.decRef` agree with them on every count near a threshold and
every increment near a chunk boundary, and `LeanObjectModel.markMtRc` with
its `markMtRc` on the unshared counts `lean_mark_mt` marks.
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

/-! The model's states and runs: its classification of counts, its
reference count, and its sequences of adjustments against the count that
cannot overflow (`tests/RCAgree.lean` runs them). -/

abbrev isMt (rc : Int32) : Bool := rc < 0
abbrev isPersistent (rc : Int32) : Bool := rc == 0
abbrev isStuck (rc : Int32) : Bool := rc ≤ LEAN_RC_STICKY
abbrev isStuckSt (rc : Int32) : Bool := rc ≤ LEAN_RC_STUCK_ST
abbrev isUnstuckMt (rc : Int32) : Bool := isMt rc && !isStuck rc
abbrev refCount (rc : Int32) : Int64 := if isSt rc then rc.toInt64 else -rc.toInt64
abbrev refCountNat (rc : Int32) : Nat := (refCount rc).toNatClampNeg
abbrev isDropStopped (rc : Int32) : Bool := rc ≤ LEAN_RC_STICKY_DROP
abbrev isNeverFreed (rc : Int32) : Bool := isPersistent rc || isDropStopped rc

inductive Op where
  | inc (n : USize)
  | dec
  deriving DecidableEq

abbrev Op.apply : Op → Int32 → Option Int32
  | .inc n, rc => some (incRefN rc n)
  | .dec, rc => decRef rc

abbrev Op.applyIdeal : Op → Nat → Option Nat
  | .inc n, k => some (k + n.toNat)
  | .dec, k => if k == 1 then none else some (k - 1)

def run : Option Int32 → List Op → Option Int32
  | s, [] => s
  | s, op :: ops => run (s.bind op.apply) ops

def runIdeal : Option Nat → List Op → Option Nat
  | t, [] => t
  | t, op :: ops => runIdeal (t.bind op.applyIdeal) ops

abbrev tracks : Option Int32 → Option Nat → Bool
  | none, t => t.isNone
  | some rc, none => isNeverFreed rc
  | some rc, some k => isNeverFreed rc || refCountNat rc == k

abbrev isUnshared (rc : Int32) : Bool := rc > 0 || rc ≤ LEAN_RC_STUCK_ST

abbrev markMtRc (rc : Int32) : Int32 :=
  if isUnshared rc then
    if rc < 0 || -rc ≤ LEAN_RC_STICKY_DROP then LEAN_RC_STICKY else -rc
  else rc

end RCModel

namespace RCModelTest

/-- Counts at and next to every threshold. -/
def counts : List Int32 :=
  let base : List Int := [0, 1, 2, 3, -1, -2, 2 ^ 31 - 1, 2 ^ 31 - 2, -2 ^ 31,
    -2 ^ 31 + 0x10000000, -2 ^ 31 + 0x20000000, -2 ^ 31 + 0x10000, 2 ^ 31 - 0x10000, 100, -100]
  (base.flatMap fun c => [c - 1, c, c + 1]).map Int32.ofInt

/-- Increments at and next to the chunk size, and a few large ones. -/
def incs : List Nat :=
  [0, 1, 2, 0xffff, 0x10000, 0x10001, 0x20000, 0x7fffffff, 0x80000000, 0xffffffff, 0x123456,
   0x100000000, 0x100000001]

def incAgrees (rc : Int32) (n : Nat) : Bool :=
  LeanObjectModel.incRefN rc.toInt n == (RCModel.incRefN rc (USize.ofNat n)).toInt

def decAgrees (rc : Int32) : Bool :=
  LeanObjectModel.decRef rc.toInt == (RCModel.decRef rc).map Int32.toInt

#guard counts.all fun rc => incs.all fun n => incAgrees rc n
#guard counts.all decAgrees

def coldAgrees (rc : Int32) : Bool :=
  rc == 1 || LeanObjectModel.decRefCold rc.toInt == (RCModel.decRefCold rc).map Int32.toInt

#guard counts.all coldAgrees

/-- `lean_mark_mt`'s count (`LeanObjectModel.markMtRc`, on the unshared
counts it marks) and its test (`LeanObjectModel.isUnshared`). -/
def markAgrees (rc : Int32) : Bool :=
  LeanObjectModel.isUnshared rc.toInt == RCModel.isUnshared rc &&
    (!RCModel.isUnshared rc || LeanObjectModel.markMtRc rc.toInt == (RCModel.markMtRc rc).toInt)

#guard counts.all markAgrees
#guard (counts ++ [Int32.ofInt (-(-2 ^ 31 + 0x20000000)), Int32.ofInt (-(-2 ^ 31 + 0x20000000) - 1)]).all
  markAgrees

end RCModelTest

namespace RCModelTest

/-- `rcKind` classifies a count as Lean's model does: single-threaded,
persistent, the drop band, frozen and the overflowed single-threaded
range are `isSt`, `isPersistent`, `isDropStopped` short of `isStuck`,
`isStuck` short of `isStuckSt`, and `isStuckSt`; a tracked count
(`RcKind.logical`) is one short of `isNeverFreed`, and it is the model's
`refCountNat`. -/
def kindAgrees (rc : Int32) : Bool :=
  let k := LeanObjectModel.rcKind rc.toInt
  let n := RCModel.refCountNat rc
  (k == .st n) == RCModel.isSt rc &&
  (k == .persistent) == RCModel.isPersistent rc &&
  (k == .mt n) == (RCModel.isMt rc && !RCModel.isDropStopped rc) &&
  (k == .mtStickyDrop) == (RCModel.isDropStopped rc && !RCModel.isStuck rc) &&
  (k == .mtFrozen) == (RCModel.isStuck rc && !RCModel.isStuckSt rc) &&
  (k == .stuckSt) == RCModel.isStuckSt rc &&
  k.logical == (if RCModel.isNeverFreed rc then none else some n)

#guard counts.all kindAgrees

end RCModelTest
