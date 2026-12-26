/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.Encodes

/-!
# The reference-counting discipline

Counts, references and the three relations a call's RC behaviour is
stated with (PLAN.md, *RC discipline*):
- `RCSound H ext`: every single-threaded object's count is at least its
  in-heap references plus the references `ext` the caller holds;
- `RCBalanced H H' consumed produced`: each surviving logical count
  changes by the change in in-heap references, minus `consumed`, plus
  `produced`; an object is freed only at zero and only if nothing that
  survives refers to it; a new object's count is its references;
- `FrameOK H H' reach`: objects outside `reach` are unchanged or freed.

Counts are stated on an object's *logical* count (`RcKind`), not on the
signed `m_rc` field: single-threaded `rc`, multi-threaded `-rc`. The
persistent and the sticky counts carry no logical count and are never
freed. Nothing here reads Lean's IR: the ownership list is a parameter.
-/

@[expose] public section

namespace LeanObjectModel

/-! ## Counts -/

/-- What an `m_rc` value means (lean.h:154-179, 660-708). -/
inductive RcKind where
  /-- single-threaded, `rc = n > 0` -/
  | st (n : Nat)
  /-- `rc = 0`: compacted, image-resident or marked persistent -/
  | persistent
  /-- multi-threaded and live, `rc = -n` above `LEAN_RC_STICKY_DROP` -/
  | mt (n : Nat)
  /-- multi-threaded in `(LEAN_RC_STICKY, LEAN_RC_STICKY_DROP]`: increments
  still apply, drops are skipped -/
  | mtStickyDrop
  /-- multi-threaded in `(LEAN_RC_STUCK_ST, LEAN_RC_STICKY]`: frozen -/
  | mtFrozen
  /-- an overflowed single-threaded count, at or below `LEAN_RC_STUCK_ST` -/
  | stuckSt
  deriving DecidableEq, Repr

/-- The kind of an `m_rc` value. -/
def rcKind (rc : Int) : RcKind :=
  if 0 < rc then .st rc.toNat
  else if rc = 0 then .persistent
  else if Layout.rcStickyDrop < rc then .mt (-rc).toNat
  else if Layout.rcSticky < rc then .mtStickyDrop
  else if Layout.rcStuckSt < rc then .mtFrozen
  else .stuckSt

/-- The logical count, where the runtime tracks one. -/
def RcKind.logical : RcKind → Option Nat
  | .st n => some n
  | .mt n => some n
  | _ => none

/-! ## The count primitives

`lean.h`'s count updates on a 32-bit `m_rc`, as functions on its value,
sans concurrent semantics. They transcribe Lean's own model,
`tests/verif/Verif/runtime/RC.lean` (`incRefN`, `incRefHugeN`,
`incRefHugeMt`, `decRef`, `decRefCold`), on `Int`; the tests check that
they agree with it, and the RC fixtures with the runtime. -/

/-- A signed 32-bit wrap: `(int)((unsigned)x)`. -/
def wrap32 (x : Int) : Int := (x + 2 ^ 31) % 2 ^ 32 - 2 ^ 31

/-- Live and thread-shared, above `LEAN_RC_STICKY` (`lean_is_unstuck_mt`). -/
def isUnstuckMt (rc : Int) : Bool := rc < 0 && decide (Layout.rcSticky < rc)

/-- The thread-shared arm of `lean_inc_ref_huge_n`: subtract in chunks of
at most `LEAN_RC_INC_MAX` while the count is unstuck. -/
def incRefHugeMt (rc : Int) (n : Nat) : Int :=
  if n > 0 ∧ isUnstuckMt rc then
    let chunk := min n Layout.rcIncMax
    incRefHugeMt (wrap32 (rc - chunk)) (n - chunk)
  else rc
termination_by n
decreasing_by simp [Layout.rcIncMax] at *; omega

/-- `lean_inc_ref_huge_n`: a single-threaded count that would pass
`INT_MAX` sticks at `LEAN_RC_STUCK_ST`. -/
def incRefHugeN (rc : Int) (n : Nat) : Int :=
  if 0 < rc then
    if (n : Int) > Layout.intMax - rc then Layout.rcStuckSt else rc + n
  else incRefHugeMt rc n

/-- `lean_inc_ref_n(o, n)` (lean.h:722-740). -/
def incRefN (rc : Int) (n : Nat) : Int :=
  if n > Layout.rcIncMax then incRefHugeN rc n
  else if 0 < rc then wrap32 (rc + n)
  else if isUnstuckMt rc then wrap32 (rc - n)
  else rc

/-- `lean_dec_ref_cold`'s count, or `none` when it frees the object. -/
def decRefCold (rc : Int) : Option Int :=
  if rc ≠ 1 then
    -- `lean_is_never_freed`: unsigned `rc ≤ LEAN_RC_STICKY_DROP`, which
    -- holds for every nonnegative count and the stuck negative ones
    if 0 ≤ rc ∨ rc ≤ Layout.rcStickyDrop then some rc
    else if rc ≠ -1 then some (rc + 1)
    else none
  else none

/-- `lean_dec_ref(o)` (lean.h:749-755): the count it leaves, or `none`
when it frees the object. -/
def decRef (rc : Int) : Option Int :=
  if 1 < rc then some (rc - 1)
  else if rc ≠ 0 then decRefCold rc
  else some rc

/-- `k` successive drops (`lean_dec_ref`, and the deletion loop's `dec`,
which has the same arms): the count they leave, or `none` once one of
them frees the object. A freed object is not dropped again. -/
def decN (rc : Int) : Nat → Option Int
  | 0 => some rc
  | k + 1 => (decN rc k).bind decRef

/-- `m` successive `lean_inc_ref` calls (`lean_copy_expand_array`'s
`lean_inc` of each element). Not `incRefN rc m`, which wraps once rather
than saturating step by step. -/
def incIter (rc : Int) : Nat → Int
  | 0 => rc
  | m + 1 => incRefN (incIter rc m) 1

theorem incRefN_st {rc : Int} {n : Nat} (h0 : 0 < rc) (hn : n ≤ Layout.rcIncMax)
    (hm : rc + n ≤ Layout.intMax) : incRefN rc n = rc + n := by
  have hn' : ¬ n > Layout.rcIncMax := by omega
  simp only [Layout.intMax] at hm
  simp only [incRefN, hn', h0, ite_false, ite_true, wrap32]
  omega

theorem incRefN_persistent (n : Nat) (hn : n ≤ Layout.rcIncMax) : incRefN 0 n = 0 := by
  simp [incRefN, isUnstuckMt, Layout.rcIncMax] at *; omega

theorem decRef_st {rc : Int} (h : 1 < rc) : decRef rc = some (rc - 1) := by
  simp [decRef, h]

theorem decRef_one : decRef 1 = none := by decide

theorem rcKind_st {rc : Int} (h : 0 < rc) : rcKind rc = .st rc.toNat := by
  simp [rcKind, h]

theorem rcKind_mt_one : rcKind (-1) = .mt 1 := by decide

/-! ## References -/

/-- `S` covers the heap: no duplicates, and every object's address. -/
def Support (H : LeanHeap) (S : List Nat) : Prop :=
  S.Nodup ∧ ∀ a, (H a).isSome → a ∈ S

/-- The number of references to `a` from the objects of `H` at the
addresses `S`. -/
def edgesFrom (H : LeanHeap) (S : List Nat) (a : Nat) : Nat :=
  (S.map fun b => ((H b).map fun o => o.2.refs.count a).getD 0).sum

theorem edgesFrom_cons (H : LeanHeap) (b : Nat) (S : List Nat) (a : Nat) :
    edgesFrom H (b :: S) a = ((H b).map fun o => o.2.refs.count a).getD 0 + edgesFrom H S a := by
  simp [edgesFrom]

/-- Removing from `S` an address with no object does not change the count. -/
theorem edgesFrom_erase_none {H : LeanHeap} {S : List Nat} {b a : Nat} (hb : H b = none) :
    edgesFrom H (S.erase b) a = edgesFrom H S a := by
  induction S with
  | nil => rfl
  | cons c S ih =>
    by_cases hc : c = b
    · subst hc; simp [List.erase_cons_head, edgesFrom_cons, hb]
    · rw [List.erase_cons_tail (by simpa using hc), edgesFrom_cons, edgesFrom_cons, ih]

/-- The count of references does not depend on which support is used. -/
theorem edgesFrom_support {H : LeanHeap} {S T : List Nat} (hS : Support H S) (hT : Support H T)
    (a : Nat) : edgesFrom H S a = edgesFrom H T a := by
  induction S generalizing T H with
  | nil =>
    -- every address of `T` holds no object
    have hnone : ∀ b ∈ T, H b = none := fun b _ => by
      cases h : H b with
      | none => rfl
      | some _ => exact absurd (hS.2 b (by simp [h])) (by simp)
    clear hT
    induction T with
    | nil => rfl
    | cons c T ih =>
      rw [edgesFrom_cons, hnone c (by simp), ← ih (fun b hb => hnone b (by simp [hb]))]
      simp [edgesFrom]
  | cons b S ih =>
    have hnd := hS.1
    rw [List.nodup_cons] at hnd
    cases hb : H b with
    | none =>
      have hS' : Support H S := ⟨hnd.2, fun c hc => by
        rcases List.mem_cons.mp (hS.2 c hc) with rfl | h
        · rw [hb] at hc; cases hc
        · exact h⟩
      rw [edgesFrom_cons, hb, ih hS' hT]; simp
    | some o =>
      have hbT : b ∈ T := hT.2 b (by simp [hb])
      -- remove `b` from `T`, and compare the rest with `S` on `H` without `b`
      let H₀ : LeanHeap := fun c => if c = b then none else H c
      have hT0 : Support H₀ (T.erase b) := ⟨hT.1.erase b, fun c hc => by
        simp only [H₀] at hc
        split at hc
        · cases hc
        · exact (List.mem_erase_of_ne (by assumption)).mpr (hT.2 c hc)⟩
      have hS0 : Support H₀ S := ⟨hnd.2, fun c hc => by
        simp only [H₀] at hc
        split at hc
        · cases hc
        · rcases List.mem_cons.mp (hS.2 c hc) with h | h
          · contradiction
          · exact h⟩
      have key : ∀ (U : List Nat), b ∉ U → edgesFrom H₀ U a = edgesFrom H U a := by
        intro U hU
        induction U with
        | nil => rfl
        | cons c U ihU =>
          have hcb : c ≠ b := fun h => hU (by simp [h])
          rw [edgesFrom_cons, edgesFrom_cons, ihU (fun h => hU (by simp [h]))]
          simp [H₀, hcb]
      have hperm : edgesFrom H T a = ((H b).map fun o => o.2.refs.count a).getD 0 +
          edgesFrom H (T.erase b) a := by
        have := List.perm_cons_erase hbT
        unfold edgesFrom
        rw [(this.map _).sum_nat]; simp
      rw [edgesFrom_cons, hperm, ← key S hnd.1, ← key (T.erase b) (hT.1.not_mem_erase),
        ih (T := T.erase b) hS0 hT0]

/-- The borrowed object arguments are objects of the heap. A borrowed
argument adds no count: the caller keeps it alive through a reference it
already counts, and may pass one object to several borrowed parameters
on one reference. The counted references a caller holds are `ext` in
`RCSound`, which the ownership list does not determine. -/
def BorrowedLive (H : LeanHeap) (own : List Own) (args : List AbiVal) : Prop :=
  ∀ p ∈ own.zip args, p.1 = .borrowed → ∀ a, p.2 = .obj a → IsScalar a ∨ H.Live a

/-- The references an argument list consumes: the `owned` object
arguments. -/
def ownedRefs (own : List Own) (args : List AbiVal) (a : Nat) : Nat :=
  ((own.zip args).filter fun p => p.1 == .owned && p.2 == .obj a).length

/-- The object `a` is passed to a `borrowed` parameter of the call. -/
def BorrowedArg (own : List Own) (args : List AbiVal) (a : Nat) : Prop :=
  (Own.borrowed, AbiVal.obj a) ∈ own.zip args

instance (own : List Own) (args : List AbiVal) (a : Nat) : Decidable (BorrowedArg own args a) :=
  inferInstanceAs (Decidable (_ ∈ _))

/-- Each object passed borrowed is counted by a reference the call does
not consume: at entry, its single-threaded count exceeds the references
the call consumes (`ownedRefs`). The extra reference may be a variable
of the caller that stays live, a field of an object the caller keeps (a
derived borrow), or a reference of a frame further up (a borrowed
parameter of the caller); the count counts each. So the caller's only
reference to an object is never passed both owned and borrowed in one
call. Only such mixed calls are constrained: an object passed borrowed
and not owned has `ownedRefs = 0`, below any live count.

It is a fact about the entry heap only. It does not say the borrowed
object stays live through the call: the extra reference may be a field
of an object the call consumes (a borrowed `c` referred to only by an
owned `p`'s field), which the callee may drop. Nor does it survive the
callee's own steps: exclusivity must be checked against the entry heap
for `Uniq.not_borrowed` to apply.

This is a premise about the compiler (Lean's `ExplicitRC` pass), not a
consequence of `BorrowedLive`, which admits such a call: docs/TRUST.md
gives the evidence. Objects whose count is not a tracked single-threaded
one (persistent, multi-threaded, saturated) are not constrained. -/
def BorrowKept (H : LeanHeap) (own : List Own) (args : List AbiVal) : Prop :=
  ∀ a, BorrowedArg own args a → ∀ o n, H a = some o → rcKind o.1.rc = .st n →
    ownedRefs own args a < n

/-- The reference a result produces: one, to an owned object result. -/
def resultRef (own : Own) (r : Option AbiVal) (a : Nat) : Nat :=
  if own = .owned ∧ r = some (.obj a) then 1 else 0

/-! ## The three relations -/

/-- Every single-threaded object's count is at least its references in
the heap plus the references `ext` held outside it. Multi-threaded
counts are milestone 4's (the shared-count invariant). -/
def RCSound (H : LeanHeap) (ext : Nat → Nat) : Prop :=
  ∃ S, Support H S ∧ ∀ a o n, H a = some o → rcKind o.1.rc = .st n →
    edgesFrom H S a + ext a ≤ n

/-- `RCSound` extended to multi-threaded objects (PLAN.md, `lean_dec_ref_cold`
contract, *pre*): every object with a tracked count, single-threaded or
multi-threaded above the drop band, counts at least its references in
the heap and those `ext` held outside it. For a multi-threaded object
this is the shared-count invariant at a sequential entry with no
transfer in flight on it: the other threads' references only add to the
count. It assumes no transfer in flight on the objects a call reaches;
the global invariant with its ledger of transfers in flight
(`GlobalCount`, `GlobalInv.lean`) gives it when nothing is being deleted
and no entry lowers a tracked count (`GlobalCount.rcSoundMT`). -/
def RCSoundMT (H : LeanHeap) (ext : Nat → Nat) : Prop :=
  ∃ S, Support H S ∧ ∀ a o n, H a = some o → (rcKind o.1.rc).logical = some n →
    edgesFrom H S a + ext a ≤ n

/-- How a count may move by the signed change `d` in its references, as
the runtime adjusts it: exactly, for tracked counts; never, for
persistent and frozen counts. A tracked count may saturate at any step,
a single-threaded one into the stuck range and a multi-threaded one into
the sticky band: an increment past `INT_MAX` saturates even when a later
drop makes the net change zero. Saturated counts are never freed, so
saturation can leak but never frees early. -/
def CountStep (k k' : RcKind) (d : Int) : Prop :=
  match k, k' with
  | .st n, .st n' => (n' : Int) = n + d
  | .st _, .stuckSt => True
  | .mt n, .mt n' => (n' : Int) = n + d
  | .mt _, .mtStickyDrop | .mt _, .mtFrozen => True
  | .persistent, .persistent => True
  | .mtStickyDrop, .mtStickyDrop | .mtStickyDrop, .mtFrozen => True
  | .mtFrozen, .mtFrozen => True
  | .stuckSt, .stuckSt => True
  | _, _ => False

/-- The objects a call may free: those whose consumed references reach
them, directly or through objects it frees. -/
inductive DeletionClosure (H : LeanHeap) (consumed : Nat → Nat) : Nat → Prop
  | root {a} : 0 < consumed a → DeletionClosure H consumed a
  | child {a b o} : DeletionClosure H consumed b → H b = some o → a ∈ o.2.refs →
      DeletionClosure H consumed a

/-- The RC effect of a call from `H` to `H'` that consumes the
references `consumed` and produces `produced`:
- a surviving object's count moves by the change in its references in
  the heap, minus what was consumed, plus what was produced
  (`CountStep`); its other header fields are unchanged;
- a freed object had a tracked count equal to its references in `H` plus
  the consumed ones, and nothing that survives refers to it, nor is it
  produced;
- a new object is single-threaded, with its references as its count. -/
def RCBalanced (H H' : LeanHeap) (consumed produced : Nat → Nat) : Prop :=
  ∃ S S', Support H S ∧ Support H' S' ∧
    (∀ a o o', H a = some o → H' a = some o' →
      o'.1.tag = o.1.tag ∧ o'.1.other = o.1.other ∧
      CountStep (rcKind o.1.rc) (rcKind o'.1.rc)
        ((edgesFrom H' S' a : Int) - edgesFrom H S a - consumed a + produced a)) ∧
    (∀ a o, H a = some o → H' a = none → DeletionClosure H consumed a ∧
      (rcKind o.1.rc).logical = some (edgesFrom H S a + consumed a) ∧
      edgesFrom H' S' a = 0 ∧ produced a = 0) ∧
    (∀ a o', H a = none → H' a = some o' →
      rcKind o'.1.rc = .st (edgesFrom H' S' a + produced a) ∧ consumed a = 0)

/-- The objects reachable from `roots` in `H`. -/
inductive Reachable (H : LeanHeap) (roots : Nat → Prop) : Nat → Prop
  | root {a} : roots a → Reachable H roots a
  | edge {a b o} : Reachable H roots a → H a = some o → b ∈ o.2.refs → Reachable H roots b

/-- Objects outside `reach` are unchanged, or freed (`RCBalanced` says
when freeing is allowed). -/
def FrameOK (H H' : LeanHeap) (reach : Nat → Prop) : Prop :=
  ∀ a, ¬ reach a → H' a = H a ∨ H' a = none

/-! ## Basic facts -/

/-- A call that changes nothing is balanced, when it consumes and
produces nothing. -/
theorem rcBalanced_refl {H : LeanHeap} {S : List Nat} (hS : Support H S)
    (hH : ∀ a o, H a = some o → ∃ k, rcKind o.1.rc = k ∧ CountStep k k 0) :
    RCBalanced H H (fun _ => 0) (fun _ => 0) := by
  refine ⟨S, S, hS, hS, fun a o o' h h' => ?_, fun a o h h' => ?_, fun a o' h h' => ?_⟩
  · rw [h] at h'; cases h'
    obtain ⟨k, hk, hstep⟩ := hH a o h
    refine ⟨rfl, rfl, ?_⟩
    rw [hk]; simpa using hstep
  · rw [h] at h'; cases h'
  · rw [h] at h'; cases h'

theorem countStep_self (k : RcKind) (h : k ≠ .persistent → k ≠ .mtStickyDrop → k ≠ .mtFrozen →
    k ≠ .stuckSt → True) : CountStep k k 0 := by
  cases k <;> simp [CountStep]

theorem frameOK_refl (H : LeanHeap) (reach : Nat → Prop) : FrameOK H H reach :=
  fun _ _ => .inl rfl

end LeanObjectModel
