/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.Interference
public import LeanObjectModel.ResultFacts

/-!
# The concurrent global invariant (milestone 5)

PLAN.md, milestone 5 and the *Lean's runtime* row of the trust table:
the global number of references to an object is not its count at every
step, since a runtime operation can publish an edge before counting it,
or release a reference before its decrement commits. So the invariant
carries a signed ledger of transfers in flight, and objects being
deleted have a state of their own, deletion in progress.

- `InFlight`: one entry of the ledger. Its `weight` is `-1` when the
  count is behind the references (an edge written before its
  increment, `incPending`; an edge still in an object being freed whose
  child has already received its drop, or a pointer copied out of an
  object to be freed without a count, `stale`; an increment skipped at a
  frozen count, `skippedInc`), and `+1` when it is ahead (a released
  reference whose decrement is pending, `decPending`; a drop skipped at
  a sticky count, `skippedDrop`; a reference held by an object outside
  the model, `ghost`).
- `rawCount`: the count the invariant reads: a single-threaded count,
  and every multi-threaded one above the stuck range, its sticky bands
  included, so that a drop that passed its check before other threads'
  increments moved the count into a band, and commits after, needs no
  case of its own (`Interference.lean`'s `CountsFollow`).
- `GlobalCount H held L D`: every object outside `D` with a raw count
  has as its count its references from the heap, plus the references
  `held` by every thread, plus its ledger entries in `L`; the objects of
  `D` are being deleted: still allocated, their headers not read as
  counts (the deletion worklist overwrites them), with no reference
  left once the ledger is applied. `GlobalInv V` adds that the view
  keeps their allocator blocks: the deletion keeps the right to free
  them.

Its special case with an empty ledger and nothing being deleted is
`RCSoundMT` (`GlobalCount.rcSoundMT_nil`), and with only nonnegative
entries on tracked counts too (`GlobalCount.rcSoundMT`). Preservation
is proved at the granularity PLAN.md describes: each atomic RC step of
the runtime (an increment, a drop's check and its commit, the write or
removal of an edge, a drop of the deletion loop, a free) and the
sequential contracts as whole steps (`GlobalInv.incRefN`,
`GlobalInv.decRefLive`, `GlobalInv.decRef`).

The invariant does not tie an entry to the operation of a particular
thread: with entries chosen freely, every heap in which no thread holds
a reference to an address without an object satisfies it. Its content
is which entries the runtime's state has (the operations other threads
have begun and not finished, and the lasting corrections), part of the
trusted premise, and how each step changes them, which the step lemmas
state.

The definitions do not depend on the memory model: they are predicates
on states of the interleaving the interference argument
(`Interference.lean`) is stated over, with the count primitives as
`RC.lean` transcribes them, which the relaxed-atomic RC proposal
(`docs/upstream/relaxed-rc.md`) leaves value for value. That the
separately built runtime starts in, and keeps, this invariant is the
trusted runtime premise (PLAN.md's trust table), not proved here.
-/

@[expose] public section

namespace LeanObjectModel

/-! ## The ledger -/

/-- A transfer in flight, or a lasting correction, on the count of an
object (PLAN.md, milestone 5). -/
inductive InFlight where
  /-- A reference to `a` that its count does not include yet: an edge
  written before its increment (`lean_copy_expand_array` writes a child
  into its fresh result, then increments it). Weight `-1`. -/
  | incPending (a : Nat)
  /-- A reference to `a` released whose decrement has not committed: a
  drop that passed its check (`lean_dec_ref_cold` reads the count, then
  adds 1 atomically), or an edge removed before its drop. Weight `+1`. -/
  | decPending (a : Nat)
  /-- An edge to `a` still in the object at `src`, which the count of
  `a` no longer includes: `src` is being deleted and `a` has received
  its drop (`lean_del_core` drops the children before freeing the
  parent), or the edge was copied into another object without a count
  and `src` is to be freed (`lean_copy_expand_array`'s exclusive path).
  It goes when `src` is freed. Weight `-1`. -/
  | stale (src a : Nat)
  /-- A drop of a reference to `a` that wrote nothing, at a sticky or
  frozen count: the count still includes the reference. Weight `+1`. -/
  | skippedDrop (a : Nat)
  /-- An increment of `a` that wrote nothing, at a frozen count: the
  count does not include the reference. Weight `-1`. -/
  | skippedInc (a : Nat)
  /-- A reference to `a` held outside the modelled heap and threads (an
  `external` object retaining a shared `ByteArray`). Weight `+1`. -/
  | ghost (a : Nat)
  deriving DecidableEq, Repr

/-- The object whose count an entry corrects. -/
def InFlight.target : InFlight → Nat
  | .incPending a | .decPending a | .stale _ a | .skippedDrop a | .skippedInc a | .ghost a => a

/-- The sign of an entry's correction: the count minus the references. -/
def InFlight.weight : InFlight → Int
  | .incPending _ | .stale _ _ | .skippedInc _ => -1
  | .decPending _ | .skippedDrop _ | .ghost _ => 1

/-- The object whose edge a `stale` entry discounts. -/
def InFlight.src : InFlight → Option Nat
  | .stale src _ => some src
  | _ => none

/-- The ledger's net correction to the count of `a`. -/
def ledgerAt (L : List InFlight) (a : Nat) : Int :=
  (L.map fun x => if x.target = a then x.weight else 0).sum

/-- The count the global invariant reads from `m_rc`: a single-threaded
`rc > 0` as `rc`, and a multi-threaded `rc` above `LEAN_RC_STUCK_ST`,
the sticky-drop and frozen bands included, as `-rc`. Persistent counts
and overflowed single-threaded ones (`LEAN_RC_STUCK_ST` and below) are
never written by the RC primitives, never freed, and not read. -/
def rawCount (rc : Int) : Option Nat :=
  if 0 < rc then some rc.toNat
  else if rc < 0 ∧ Layout.rcStuckSt < rc then some (-rc).toNat
  else none

/-! ## The invariant -/

/-- The global count invariant of a heap `H` in which the threads
together hold `held a` counted references to `a` (every frame's, as
`ext` in `RCSoundMT`), with the ledger `L` and the objects `D` being
deleted (PLAN.md, milestone 5):
- every object outside `D` with a raw count (`rawCount`) has as count
  its references from the heap, plus `held`, plus its entries in `L`,
  at every step;
- the objects of `D` are distinct and allocated, and with the ledger
  applied nothing refers to them: their headers are not read (the
  worklist overwrites a queued object's count and size bits);
- no thread holds a reference to an address without an object;
- every entry is about an object of the heap, and the `stale` entries
  from `src` to `a` are at most the edges from `src` to `a`. -/
def GlobalCount (H : LeanHeap) (held : Nat → Nat) (L : List InFlight) (D : List Nat) : Prop :=
  ∃ S, Support H S ∧
    (∀ a o n, H a = some o → a ∉ D → rawCount o.1.rc = some n →
      (n : Int) = edgesFrom H S a + held a + ledgerAt L a) ∧
    D.Nodup ∧
    (∀ a ∈ D, (H a).isSome ∧ (edgesFrom H S a : Int) + held a + ledgerAt L a = 0) ∧
    (∀ a, H a = none → held a = 0) ∧
    (∀ x ∈ L, (H x.target).isSome) ∧
    (∀ src a, L.count (.stale src a) ≤ ((H src).map fun o => o.2.refs.count a).getD 0)

/-- `GlobalCount` on a view, which keeps an allocator block for each
object being deleted: the deletion in progress keeps the right to free
it. -/
def GlobalInv (V : AllocView) (held : Nat → Nat) (L : List InFlight) (D : List Nat) : Prop :=
  GlobalCount V.heap held L D ∧ ∀ a ∈ D, ∃ n, (a, n) ∈ V.blocks

/-! ## The ledger's arithmetic -/

theorem ledgerAt_nil (a : Nat) : ledgerAt [] a = 0 := rfl

theorem ledgerAt_cons (x : InFlight) (L : List InFlight) (a : Nat) :
    ledgerAt (x :: L) a = (if x.target = a then x.weight else 0) + ledgerAt L a := by
  simp [ledgerAt]

theorem ledgerAt_append (L L' : List InFlight) (a : Nat) :
    ledgerAt (L ++ L') a = ledgerAt L a + ledgerAt L' a := by
  simp [ledgerAt]

theorem ledgerAt_replicate (k : Nat) (x : InFlight) (a : Nat) :
    ledgerAt (List.replicate k x) a = k * (if x.target = a then x.weight else 0) := by
  induction k with
  | zero => simp [ledgerAt]
  | succ k ih =>
    rw [List.replicate_succ, ledgerAt_cons, ih]; push_cast; rw [Int.add_mul, Int.one_mul]; omega

theorem ledgerAt_erase {L : List InFlight} {x : InFlight} (hx : x ∈ L) (a : Nat) :
    ledgerAt (L.erase x) a + (if x.target = a then x.weight else 0) = ledgerAt L a := by
  induction L with
  | nil => cases hx
  | cons y L ih =>
    by_cases hy : y = x
    · subst hy; rw [List.erase_cons_head, ledgerAt_cons]; omega
    · rw [List.erase_cons_tail (by simpa using hy), ledgerAt_cons, ledgerAt_cons]
      have := ih ((List.mem_cons.mp hx).resolve_left fun e => hy e.symm); omega

/-- Entries about other objects do not move the ledger of `a`. -/
theorem ledgerAt_of_target_ne {L : List InFlight} {a : Nat} (h : ∀ x ∈ L, x.target ≠ a) :
    ledgerAt L a = 0 := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    rw [ledgerAt_cons, ih fun y hy => h y (by simp [hy])]
    simp only [show ¬ x.target = a from h x (by simp), ite_false]; rfl

/-- Removing the `stale` entries from `p` raises each ledger by their
number. -/
theorem ledgerAt_filter_src (L : List InFlight) (p a : Nat) :
    ledgerAt (L.filter fun x => x.src ≠ some p) a = ledgerAt L a + L.count (.stale p a) := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    rw [List.filter_cons, List.count_cons]
    by_cases hx : x.src = some p
    · have : ∃ b, x = .stale p b := by cases x <;> simp_all [InFlight.src]
      obtain ⟨b, rfl⟩ := this
      simp only [hx, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false, ih,
        ledgerAt_cons, InFlight.target, InFlight.weight]
      by_cases hb : b = a
      · subst hb; simp; omega
      · simp [hb]
    · have hne : x ≠ .stale p a := fun e => hx (by subst e; rfl)
      simp only [hx, ne_eq, not_false_eq_true, decide_true, ite_true, ledgerAt_cons, ih,
        beq_iff_eq, hne, ite_false]
      omega

/-! ## The raw count -/

theorem rawCount_of_logical {rc : Int} {n : Nat} (h : (rcKind rc).logical = some n) :
    rawCount rc = some n := by
  rcases rcKind_logical_iff.mp h with ⟨h0, hn⟩ | ⟨h0, h1, hn⟩
  · simp only [rawCount, h0, ite_true, Option.some.injEq]; omega
  · have h0' : ¬ 0 < rc := by omega
    have h2 : Layout.rcStuckSt < rc := by
      simp only [Layout.rcStickyDrop, Layout.rcStuckSt, Layout.intMin, Layout.rcIncMax] at *
      omega
    simp only [rawCount, h0', ite_false, h0, h2, and_self, ite_true, Option.some.injEq]; omega

theorem rawCount_some {rc : Int} {n : Nat} (h : rawCount rc = some n) :
    (0 < rc ∧ (n : Int) = rc) ∨ (rc < 0 ∧ Layout.rcStuckSt < rc ∧ (n : Int) = -rc) := by
  unfold rawCount at h
  split at h
  · cases h; left; omega
  · split at h
    · cases h; right; omega
    · cases h

theorem rawCount_none {rc : Int} (h : rawCount rc = none) :
    rc = 0 ∨ rc ≤ Layout.rcStuckSt := by
  unfold rawCount at h
  split at h
  · cases h
  · split at h
    · cases h
    · omega

theorem rawCount_pos {rc : Int} (h : 0 < rc) : rawCount rc = some rc.toNat := by
  simp [rawCount, h]

theorem rawCount_neg {rc : Int} (h0 : rc < 0) (h1 : Layout.rcStuckSt < rc) :
    rawCount rc = some (-rc).toNat := by
  have : ¬ 0 < rc := by omega
  simp [rawCount, this, h0, h1]

/-- `lean_inc_ref_huge_n`'s thread-shared loop subtracts at most `n`. -/
theorem incRefHugeMt_ge {rc : Int} {n : Nat} (hu : isUnstuckMt rc = true) :
    rc - n ≤ incRefHugeMt rc n := by
  induction n using Nat.strongRecOn generalizing rc with
  | _ n ih =>
    have hu' := hu
    simp only [isUnstuckMt, Bool.and_eq_true, decide_eq_true_eq] at hu'
    rw [incRefHugeMt]
    split
    · next hc =>
      have hw : wrap32 (rc - (min n Layout.rcIncMax : Nat)) = rc - (min n Layout.rcIncMax : Nat) := by
        simp only [wrap32, Layout.rcSticky, Layout.intMin, Layout.rcIncMax] at hu' ⊢; omega
      simp only [hw]
      by_cases hu2 : isUnstuckMt (rc - (min n Layout.rcIncMax : Nat)) = true
      · have := ih (n - min n Layout.rcIncMax) (by simp only [Layout.rcIncMax]; omega) hu2
        simp only [Layout.rcIncMax] at *; omega
      · rw [incRefHugeMt_of_not hu2]; simp only [Layout.rcIncMax]; omega
    · omega

/-- An increment by `n` moves a raw count up by at most `n` (exactly
`n` for a single-threaded one), and never gives an unread count a raw
one. -/
theorem rawCount_incRefN {rc : Int} (hr : RcRange rc) (n : Nat) :
    (rawCount rc = none → rawCount (incRefN rc n) = none) ∧
    ∀ m m', rawCount rc = some m → rawCount (incRefN rc n) = some m' → m ≤ m' ∧ m' ≤ m + n := by
  simp only [RcRange, Layout.intMin, Layout.intMax] at hr
  have hS : Layout.rcStuckSt = -2 ^ 31 + 0x10000 := rfl
  have hT : Layout.rcSticky = -2 ^ 31 + 0x10000000 := rfl
  have hI : Layout.rcIncMax = 0x10000 := rfl
  -- the value of the increment, by cases
  have key : (0 < rc ∧ (incRefN rc n = rc + n ∨ incRefN rc n ≤ Layout.rcStuckSt)) ∨
      (rc < 0 ∧ Layout.rcSticky < rc ∧ rc - n ≤ incRefN rc n ∧ incRefN rc n ≤ rc ∧
        Layout.rcStuckSt < incRefN rc n) ∨
      (¬ (0 < rc) ∧ ¬ (rc < 0 ∧ Layout.rcSticky < rc) ∧ incRefN rc n = rc) := by
    unfold incRefN
    split
    · unfold incRefHugeN
      split
      · next h0 =>
        left; refine ⟨h0, ?_⟩
        split
        · right; exact Int.le_refl _
        · left; rfl
      · next h0 =>
        by_cases hu : isUnstuckMt rc = true
        · have hb := incRefHugeMt_bound (n := n) hu
          have hg := incRefHugeMt_ge (n := n) hu
          simp only [isUnstuckMt, Bool.and_eq_true, decide_eq_true_eq] at hu
          right; left
          refine ⟨hu.1, hu.2, hg, hb.2.1, ?_⟩
          have := hb.1; rw [hS]; rw [hT, hI] at this; omega
        · rw [incRefHugeMt_of_not hu]
          simp only [isUnstuckMt, Bool.and_eq_true, decide_eq_true_eq, not_and] at hu
          right; right; exact ⟨h0, fun h => hu h.1 h.2, rfl⟩
    · next hn =>
      rw [hI] at hn
      split
      · next h0 =>
        left; refine ⟨h0, ?_⟩
        by_cases hm : rc + n ≤ 2 ^ 31 - 1
        · left; simp only [wrap32]; omega
        · right; rw [hS]; simp only [wrap32]; omega
      · next h0 =>
        split
        · next hu =>
          simp only [isUnstuckMt, Bool.and_eq_true, decide_eq_true_eq] at hu
          have : wrap32 (rc - n) = rc - n := by
            simp only [wrap32]; rw [hT] at hu; omega
          right; left
          refine ⟨hu.1, hu.2, by omega, by omega, ?_⟩
          rw [this, hS]; rw [hT] at hu; omega
        · next hu =>
          simp only [isUnstuckMt, Bool.and_eq_true, decide_eq_true_eq, not_and] at hu
          right; right; exact ⟨h0, fun h => hu h.1 h.2, rfl⟩
  refine ⟨fun hn => ?_, fun m m' h h' => ?_⟩
  · rcases key with ⟨h0, -⟩ | ⟨h0, h1, -⟩ | ⟨-, -, e⟩
    · rcases rawCount_none hn with h | h
      · omega
      · rw [hS] at h; omega
    · rcases rawCount_none hn with h | h
      · omega
      · rw [hS] at h; rw [hT] at h1; omega
    · rw [e]; exact hn
  · obtain ⟨r', hr'⟩ : ∃ r', incRefN rc n = r' := ⟨_, rfl⟩
    rw [hr'] at h' key
    rcases rawCount_some h with ⟨h0, hm⟩ | ⟨h0, h1, hm⟩ <;>
      rcases rawCount_some h' with ⟨h0', hm'⟩ | ⟨h0', h1', hm'⟩ <;>
      rcases key with ⟨k0, k1 | k1⟩ | ⟨k0, k1, k2, k3, k4⟩ | ⟨k0, k1, k2⟩
    all_goals (try simp only [Layout.rcStuckSt, Layout.rcSticky, Layout.intMin,
      Layout.rcIncMax] at *)
    all_goals omega

/-- What `lean_inc_ref_n(o, n)` skips: the references added that the raw
count does not take (only at a frozen count, or when the chunked huge
increment reaches `LEAN_RC_STICKY`). -/
def incSkipped (rc : Int) (n : Nat) : Nat :=
  match rawCount rc, rawCount (incRefN rc n) with
  | some m, some m' => m + n - m'
  | _, _ => 0

/-! ## The special cases -/

/-- The invariant holds whatever support is used. -/
theorem GlobalCount.count_eq {H : LeanHeap} {held : Nat → Nat} {L : List InFlight} {D : List Nat}
    (h : GlobalCount H held L D) {T : List Nat} (hT : Support H T) {a : Nat} {o : Obj} {n : Nat}
    (ho : H a = some o) (haD : a ∉ D) (hn : rawCount o.1.rc = some n) :
    (n : Int) = edgesFrom H T a + held a + ledgerAt L a := by
  obtain ⟨S, hS, hc, -⟩ := h
  rw [← edgesFrom_support hS hT]; exact hc a o n ho haD hn

/-- With nothing being deleted and no entry lowering a tracked count's
ledger below zero (no transfer in flight that the count is behind), the
global invariant gives `RCSoundMT`: the count is at least the
references in the heap and those held. -/
theorem GlobalCount.rcSoundMT {H : LeanHeap} {ext : Nat → Nat} {L : List InFlight}
    (h : GlobalCount H ext L [])
    (hL : ∀ a o n, H a = some o → (rcKind o.1.rc).logical = some n → 0 ≤ ledgerAt L a) :
    RCSoundMT H ext := by
  obtain ⟨S, hS, hc, -⟩ := h
  refine ⟨S, hS, fun a o n ho hn => ?_⟩
  have := hc a o n ho (by simp) (rawCount_of_logical hn)
  have := hL a o n ho hn
  omega

/-- `RCSoundMT` is the global invariant's special case with an empty
ledger and nothing being deleted. -/
theorem GlobalCount.rcSoundMT_nil {H : LeanHeap} {ext : Nat → Nat} (h : GlobalCount H ext [] []) :
    RCSoundMT H ext :=
  h.rcSoundMT fun _ _ _ _ _ => Int.le_refl _

/-- The single-threaded case: `RCSound`. -/
theorem GlobalCount.rcSound_nil {H : LeanHeap} {ext : Nat → Nat} (h : GlobalCount H ext [] []) :
    RCSound H ext :=
  h.rcSoundMT_nil.toRCSound

/-- A count that no entry lowers covers the references the threads
hold: a call's own references (`own ≤ held`) stay counted, as
`RelyCount` requires of the other threads' steps. -/
theorem GlobalCount.held_le {H : LeanHeap} {held : Nat → Nat} {L : List InFlight} {D : List Nat}
    (h : GlobalCount H held L D) {a : Nat} {o : Obj} {n : Nat} (ho : H a = some o) (haD : a ∉ D)
    (hn : rawCount o.1.rc = some n) (hL : 0 ≤ ledgerAt L a) : held a ≤ n := by
  obtain ⟨S, -, hc, -⟩ := h
  have := hc a o n ho haD hn
  omega

/-! ## Heaps that keep every object's references -/

theorem LeanHeap.setRc_refs (H : LeanHeap) (a : Nat) (r : Int) (c : Nat) :
    ((H.setRc a r c).map fun o => o.2.refs) = ((H c).map fun o => o.2.refs) := by
  simp only [LeanHeap.setRc]; split
  · subst c; cases H a <;> rfl
  · rfl

theorem Support.setRc {H : LeanHeap} {S : List Nat} (h : Support H S) (a : Nat) (r : Int) :
    Support (H.setRc a r) S :=
  ⟨h.1, fun c hc => h.2 c (setRc_live.mp hc)⟩

theorem edgesFrom_setRc (H : LeanHeap) (a : Nat) (r : Int) (S : List Nat) (c : Nat) :
    edgesFrom (H.setRc a r) S c = edgesFrom H S c :=
  edgesFrom_congr (fun b _ => LeanHeap.setRc_refs H a r b) c

theorem refsCount_setRc (H : LeanHeap) (a : Nat) (r : Int) (src c : Nat) :
    (((H.setRc a r) src).map fun o => o.2.refs.count c).getD 0 =
      ((H src).map fun o => o.2.refs.count c).getD 0 := by
  have := LeanHeap.setRc_refs H a r src
  cases h1 : H.setRc a r src <;> cases h2 : H src <;> simp_all

theorem LeanHeap.setRc_self {H : LeanHeap} {a : Nat} {o : Obj} (ho : H a = some o) :
    H.setRc a o.1.rc = H := by
  funext c; simp only [LeanHeap.setRc]; split
  · subst c; rw [ho]; rfl
  · rfl

/-! ## Steps that write counts or the ledger -/

section Steps

variable {H : LeanHeap} {held held' : Nat → Nat} {L L' : List InFlight} {D : List Nat}

theorem GlobalCount.targets (h : GlobalCount H held L D) : ∀ x ∈ L, (H x.target).isSome := by
  obtain ⟨_, _, _, _, _, _, ht, _⟩ := h; exact ht

theorem GlobalCount.held_none (h : GlobalCount H held L D) : ∀ a, H a = none → held a = 0 := by
  obtain ⟨_, _, _, _, _, hz, _, _⟩ := h; exact hz

theorem GlobalCount.stale_le (h : GlobalCount H held L D) (src a : Nat) :
    L.count (.stale src a) ≤ ((H src).map fun o => o.2.refs.count a).getD 0 := by
  obtain ⟨_, _, _, _, _, _, _, hst⟩ := h; exact hst src a

theorem GlobalCount.deleting_live (h : GlobalCount H held L D) {a : Nat} (ha : a ∈ D) :
    ∃ o, H a = some o := by
  obtain ⟨_, _, _, _, hD, _, _, _⟩ := h
  have := (hD a ha).1
  cases hH : H a with
  | none => rw [hH] at this; cases this
  | some o => exact ⟨o, rfl⟩

/-- A step that changes only the ledger and what the threads hold, by
amounts that cancel on every object. -/
theorem GlobalCount.ledger (h : GlobalCount H held L D)
    (hbal : ∀ c, (held' c : Int) + ledgerAt L' c = held c + ledgerAt L c)
    (hz : ∀ c, H c = none → held' c = 0) (htgt : ∀ x ∈ L', (H x.target).isSome)
    (hstale : ∀ src c, L'.count (.stale src c) ≤ ((H src).map fun o => o.2.refs.count c).getD 0) :
    GlobalCount H held' L' D := by
  obtain ⟨S, hS, hc, hnd, hD, -, -, -⟩ := h
  refine ⟨S, hS, fun a o n ho haD hn => ?_, hnd, fun a ha => ?_, hz, htgt, hstale⟩
  · have := hc a o n ho haD hn; have := hbal a; omega
  · obtain ⟨hl, he⟩ := hD a ha; have := hbal a; exact ⟨hl, by omega⟩

/-- A step that writes the count of the object at `a` (`m_rc`, nothing
else), with what the threads hold and the ledger changing only at `a`,
by as much as the raw count moves. -/
theorem GlobalCount.setRc (h : GlobalCount H held L D) {a : Nat} {o : Obj} (ho : H a = some o)
    (r : Int) (hoff : ∀ c, c ≠ a → held' c = held c ∧ ledgerAt L' c = ledgerAt L c)
    (hon : a ∉ D → ∀ m', rawCount r = some m' → ∃ m, rawCount o.1.rc = some m ∧
      (m' : Int) - held' a - ledgerAt L' a = m - held a - ledgerAt L a)
    (hdel : a ∈ D → (held' a : Int) + ledgerAt L' a = held a + ledgerAt L a)
    (htgt : ∀ x ∈ L', (H x.target).isSome)
    (hstale : ∀ src c, L'.count (.stale src c) ≤ L.count (.stale src c)) :
    GlobalCount (H.setRc a r) held' L' D := by
  obtain ⟨S, hS, hc, hnd, hD, hz, -, hst⟩ := h
  refine ⟨S, hS.setRc a r, fun c o' n hc' hcD hn => ?_, hnd, fun c hcD => ?_, fun c hcn => ?_,
    fun x hx => setRc_live.mpr (htgt x hx), fun src c => ?_⟩
  · rw [edgesFrom_setRc]
    by_cases hca : c = a
    · subst hca
      simp only [LeanHeap.setRc, ite_true, ho, Option.map_some, Option.some.injEq] at hc'
      subst hc'
      obtain ⟨m, hm, he⟩ := hon hcD n hn
      have := hc c o m ho hcD hm
      omega
    · simp only [LeanHeap.setRc, hca, ite_false] at hc'
      have := hc c o' n hc' hcD hn
      obtain ⟨h1, h2⟩ := hoff c hca
      rw [h1, h2]; exact this
  · obtain ⟨hl, he⟩ := hD c hcD
    refine ⟨setRc_live.mpr hl, ?_⟩
    rw [edgesFrom_setRc]
    by_cases hca : c = a
    · subst hca; have := hdel hcD; omega
    · obtain ⟨h1, h2⟩ := hoff c hca; rw [h1, h2]; exact he
  · have hca : c ≠ a := fun e => by
      subst e; simp [LeanHeap.setRc, ho] at hcn
    simp only [LeanHeap.setRc, hca, ite_false] at hcn
    rw [(hoff c hca).1]; exact hz c hcn
  · rw [refsCount_setRc]; exact Nat.le_trans (hstale src c) (hst src c)

/-- `lean_inc_ref_n(o, n)` on an object not being deleted, by threads
acquiring `n` references: the count moves by the modelled primitive,
and the increments it skips (at a frozen count) are ledger entries. -/
theorem GlobalCount.inc (h : GlobalCount H held L D) {a : Nat} {o : Obj} (ho : H a = some o)
    (haD : a ∉ D) (hr : RcRange o.1.rc) (n : Nat) :
    GlobalCount (H.setRc a (incRefN o.1.rc n)) (fun c => held c + if c = a then n else 0)
      (L ++ List.replicate (incSkipped o.1.rc n) (.skippedInc a)) D := by
  have ht := h.targets
  refine h.setRc ho _ (fun c hca => ⟨by simp [hca], ?_⟩) (fun _ m' hm' => ?_)
    (fun h => absurd h haD) (fun x hx => ?_) (fun src c => ?_)
  · rw [ledgerAt_append, ledgerAt_replicate]; simp [InFlight.target, Ne.symm hca]
  · obtain ⟨hnone, hsome⟩ := rawCount_incRefN hr n
    cases hm : rawCount o.1.rc with
    | none => rw [hnone hm] at hm'; cases hm'
    | some m =>
      refine ⟨m, rfl, ?_⟩
      obtain ⟨h1, h2⟩ := hsome m m' hm hm'
      have hk : incSkipped o.1.rc n = m + n - m' := by simp [incSkipped, hm, hm']
      rw [ledgerAt_append, ledgerAt_replicate, hk]
      simp only [InFlight.target, InFlight.weight, ite_true]
      push_cast; omega
  · rcases List.mem_append.mp hx with hx | hx
    · exact ht x hx
    · rw [List.eq_of_mem_replicate hx]; simp [InFlight.target, ho]
  · rw [List.count_append, List.count_replicate]; simp

/-- The increment of an edge written before its increment: the
`incPending` entry goes, and the count moves by the modelled
`lean_inc_ref` (a skip at a frozen count stays as an entry). -/
theorem GlobalCount.commitInc (h : GlobalCount H held L D) {a : Nat} {o : Obj} (ho : H a = some o)
    (haD : a ∉ D) (hr : RcRange o.1.rc) (hx : InFlight.incPending a ∈ L) :
    GlobalCount (H.setRc a (incRefN o.1.rc 1)) held
      (L.erase (.incPending a) ++ List.replicate (incSkipped o.1.rc 1) (.skippedInc a)) D := by
  have ht := h.targets
  have hle := ledgerAt_erase hx
  refine h.setRc ho _ (fun c hca => ⟨rfl, ?_⟩) (fun _ m' hm' => ?_)
    (fun h => absurd h haD) (fun y hy => ?_) (fun src c => ?_)
  · rw [ledgerAt_append, ledgerAt_replicate, ← hle c]
    simp [InFlight.target, Ne.symm hca]
  · obtain ⟨hnone, hsome⟩ := rawCount_incRefN hr 1
    cases hm : rawCount o.1.rc with
    | none => rw [hnone hm] at hm'; cases hm'
    | some m =>
      refine ⟨m, rfl, ?_⟩
      obtain ⟨h1, h2⟩ := hsome m m' hm hm'
      have hk : incSkipped o.1.rc 1 = m + 1 - m' := by simp [incSkipped, hm, hm']
      rw [ledgerAt_append, ledgerAt_replicate, hk, ← hle a]
      simp only [InFlight.target, InFlight.weight, ite_true]
      push_cast; omega
  · rcases List.mem_append.mp hy with hy | hy
    · exact ht y (List.erase_subset hy)
    · rw [List.eq_of_mem_replicate hy]; simp [InFlight.target, ho]
  · rw [List.count_append, List.count_replicate]
    simp only [reduceCtorEq, beq_iff_eq, ite_false, Nat.add_zero]
    exact List.erase_sublist.count_le _

/-- A thread gives up one of its references to `a` before the count
says so: a drop that passed its check, its decrement pending
(`decPending`), or one skipped at a sticky count (`skippedDrop`). -/
theorem GlobalCount.release (h : GlobalCount H held L D) {a : Nat} (ha : 1 ≤ held a)
    (x : InFlight) (hxt : x.target = a) (hxw : x.weight = 1) :
    GlobalCount H (fun c => held c - if c = a then 1 else 0) (x :: L) D := by
  have hz := h.held_none
  have ht := h.targets
  have hst := h.stale_le
  have hlive : (H a).isSome := by
    cases hH : H a with
    | none => have := hz a hH; omega
    | some _ => rfl
  refine h.ledger (fun c => ?_) (fun c hc => ?_) (fun y hy => ?_) (fun src c => ?_)
  · rw [ledgerAt_cons]
    by_cases hca : c = a
    · subst hca; simp only [ite_true, hxt, hxw]; omega
    · simp [hca, hxt, Ne.symm hca]
  · have := hz c hc; omega
  · rcases List.mem_cons.mp hy with rfl | hy
    · rw [hxt]; exact hlive
    · exact ht y hy
  · have hne : x ≠ .stale src c := fun e => by subst e; simp [InFlight.weight] at hxw
    rw [List.count_cons]; simp only [beq_iff_eq, hne, ite_false, Nat.add_zero]; exact hst src c

/-- A pending decrement commits on an object not being deleted, leaving
it alive: the `decPending` entry goes and the raw count drops by one
(`lean_dec_ref_cold`'s atomic add to a multi-threaded count, or the
owning thread's store to a single-threaded one, `rawCount_dec_st`,
`rawCount_dec_mt`). -/
theorem GlobalCount.commitDec (h : GlobalCount H held L D) {a : Nat} {o : Obj} (ho : H a = some o)
    (haD : a ∉ D) (hx : InFlight.decPending a ∈ L) {r : Int} {m : Nat}
    (hm : rawCount o.1.rc = some (m + 1)) (hr : rawCount r = some m) :
    GlobalCount (H.setRc a r) held (L.erase (.decPending a)) D := by
  have ht := h.targets
  have hle := ledgerAt_erase hx
  refine h.setRc ho _ (fun c hca => ⟨rfl, ?_⟩) (fun _ m' hm' => ?_)
    (fun h => absurd h haD) (fun y hy => ht y (List.erase_subset hy))
    (fun src c => List.erase_sublist.count_le _)
  · have := hle c; simp [InFlight.target, Ne.symm hca] at this; omega
  · rw [hr] at hm'; cases hm'
    refine ⟨m + 1, hm, ?_⟩
    have := hle a; simp only [InFlight.target, InFlight.weight, ite_true] at this
    push_cast; omega

theorem rawCount_dec_st {rc : Int} {m : Nat} (h : rawCount rc = some (m + 1)) (h0 : 0 < rc)
    (hm : 1 ≤ m) : rawCount (rc - 1) = some m := by
  simp only [rawCount_pos h0, Option.some.injEq] at h
  rw [rawCount_pos (by omega)]; congr 1; omega

theorem rawCount_dec_mt {rc : Int} {m : Nat} (h : rawCount rc = some (m + 1)) (h0 : rc < 0)
    (hm : 1 ≤ m) : rawCount (rc + 1) = some m := by
  rcases rawCount_some h with ⟨h1, -⟩ | ⟨-, h1, h2⟩
  · omega
  · rw [rawCount_neg (by omega) (by omega)]; congr 1; omega

/-- A pending decrement commits on an object whose raw count is 1: its
last reference is gone, and it is being deleted from now on. Whatever
the count is then (an atomic add from `-1` writes 0; a single-threaded
1 is not written), it is no longer read. -/
theorem GlobalCount.commitDec_final (h : GlobalCount H held L D) {a : Nat} {o : Obj}
    (ho : H a = some o) (haD : a ∉ D) (hx : InFlight.decPending a ∈ L)
    (hm : rawCount o.1.rc = some 1) (r : Int) :
    GlobalCount (H.setRc a r) held (L.erase (.decPending a)) (a :: D) := by
  obtain ⟨S, hS, hc, hnd, hD, hz, ht, hst⟩ := h
  have hle := ledgerAt_erase hx
  have hoff : ∀ c, c ≠ a → ledgerAt (L.erase (.decPending a)) c = ledgerAt L c := fun c hca => by
    have := hle c; simp [InFlight.target, Ne.symm hca] at this; omega
  refine ⟨S, hS.setRc a r, fun c o' n hc' hcD hn => ?_, List.nodup_cons.mpr ⟨haD, hnd⟩,
    fun c hcD => ?_, fun c hcn => ?_, fun y hy => setRc_live.mpr (ht y (List.erase_subset hy)),
    fun src c => ?_⟩
  · have hca : c ≠ a := fun e => hcD (by simp [e])
    simp only [LeanHeap.setRc, hca, ite_false] at hc'
    rw [edgesFrom_setRc, hoff c hca]
    exact hc c o' n hc' (fun h => hcD (List.mem_cons_of_mem _ h)) hn
  · rw [edgesFrom_setRc]
    rcases List.mem_cons.mp hcD with rfl | hcD
    · refine ⟨setRc_live.mpr (by simp [LeanHeap.Live, ho]), ?_⟩
      have := hc c o 1 ho haD hm
      have := hle c; simp only [InFlight.target, InFlight.weight, ite_true] at this
      omega
    · have hca : c ≠ a := fun e => haD (e ▸ hcD)
      obtain ⟨hl, he⟩ := hD c hcD
      exact ⟨setRc_live.mpr hl, by rw [hoff c hca]; exact he⟩
  · have hca : c ≠ a := fun e => by subst e; simp [LeanHeap.setRc, ho] at hcn
    simp only [LeanHeap.setRc, hca, ite_false] at hcn
    exact hz c hcn
  · rw [refsCount_setRc]; exact Nat.le_trans (List.erase_sublist.count_le _) (hst src c)

/-- A write to the header of an object being deleted (the worklist
links queued objects through their count and size bits) keeps the
invariant: their headers are not read. -/
theorem GlobalCount.setRc_deleting (h : GlobalCount H held L D) {a : Nat} (haD : a ∈ D) (r : Int) :
    GlobalCount (H.setRc a r) held L D := by
  obtain ⟨o, ho⟩ := h.deleting_live haD
  exact h.setRc ho r (fun _ _ => ⟨rfl, rfl⟩) (fun h => absurd haD h) (fun _ => rfl)
    h.targets (fun _ _ => Nat.le_refl _)

/-- The reference of an edge that stays in its object is dropped: the
edge from `p` to `c` becomes `stale`, and the drop is pending
(`decPending`) or skipped at a sticky count (`skippedDrop`). This is
`lean_del_core`'s drop of each child of an object being deleted, before
the object is freed. -/
theorem GlobalCount.releaseEdge (h : GlobalCount H held L D) {p c : Nat} {op : Obj}
    (hp : H p = some op) (hc : (H c).isSome) (hlt : L.count (.stale p c) < op.2.refs.count c)
    (x : InFlight) (hxt : x.target = c) (hxw : x.weight = 1) :
    GlobalCount H held (x :: .stale p c :: L) D := by
  have hz := h.held_none
  have ht := h.targets
  have hst := h.stale_le
  refine h.ledger (fun d => ?_) hz (fun y hy => ?_) (fun src d => ?_)
  · rw [ledgerAt_cons, ledgerAt_cons, hxt, hxw]
    simp only [InFlight.target, InFlight.weight]
    by_cases hcd : c = d <;> simp [hcd] <;> omega
  · rcases List.mem_cons.mp hy with rfl | hy
    · rw [hxt]; exact hc
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact hc
      · exact ht y hy
  · have hne : x ≠ .stale src d := fun e => by subst e; simp [InFlight.weight] at hxw
    rw [List.count_cons, List.count_cons]
    simp only [beq_iff_eq, hne, ite_false, Nat.add_zero, InFlight.stale.injEq]
    by_cases he : p = src ∧ c = d
    · obtain ⟨rfl, rfl⟩ := he; simp only [and_self, ite_true, hp, Option.map_some,
        Option.getD_some]; omega
    · simp only [show ¬ (p = src ∧ c = d) from he, ite_false, Nat.add_zero]; exact hst src d

end Steps

/-! ## Steps that write references -/

theorem Support.set {H : LeanHeap} {S : List Nat} (h : Support H S) {p : Nat} (hp : p ∈ S) (o : Obj) :
    Support (H.set p o) S :=
  ⟨h.1, fun c hc => by
    by_cases hcp : c = p
    · exact hcp ▸ hp
    · simp only [LeanHeap.set, hcp, ite_false] at hc; exact h.2 c hc⟩

/-- Replacing the object at `p` changes the references by the
difference of its old and new references. -/
theorem edgesFrom_set {H : LeanHeap} {S : List Nat} (hS : Support H S) {p : Nat} {op : Obj}
    (hp : H p = some op) (o : Obj) (c : Nat) :
    edgesFrom (H.set p o) S c + op.2.refs.count c = edgesFrom H S c + o.2.refs.count c := by
  have hpS : p ∈ S := hS.2 p (by simp [hp])
  have hperm := List.perm_cons_erase hpS
  have hnot : p ∉ S.erase p := hS.1.not_mem_erase
  have hrest : edgesFrom (H.set p o) (S.erase p) c = edgesFrom H (S.erase p) c :=
    edgesFrom_congr (fun b hb => by
      simp [LeanHeap.set, show b ≠ p from fun e => hnot (e ▸ hb)]) c
  rw [edgesFrom_perm hperm (H := H.set p o), edgesFrom_perm hperm (H := H), edgesFrom_cons,
    edgesFrom_cons, hrest]
  simp only [LeanHeap.set, ite_true, hp, Option.map_some, Option.getD_some]
  omega

theorem LeanHeap.set_live {H : LeanHeap} {p c : Nat} {o : Obj} (h : (H c).isSome) :
    ((H.set p o) c).isSome := by
  simp only [LeanHeap.set]; split <;> simp_all

section Writes

variable {H : LeanHeap} {held held' : Nat → Nat} {L L' : List InFlight} {D : List Nat}

/-- A step that rewrites the body of the object at `p` (its header
kept), with what the threads hold and the ledger making up, on every
object, for the references it adds or removes. -/
theorem GlobalCount.setBody (h : GlobalCount H held L D) {p : Nat} {op : Obj} (hp : H p = some op)
    (b : ObjBody)
    (hbal : ∀ c, (b.refs.count c : Int) - op.2.refs.count c + held' c + ledgerAt L' c =
      held c + ledgerAt L c)
    (hz : ∀ c, H c = none → held' c = 0) (htgt : ∀ x ∈ L', (H x.target).isSome)
    (hstale : ∀ src c, L'.count (.stale src c) ≤
      (((H.set p (op.1, b)) src).map fun o => o.2.refs.count c).getD 0) :
    GlobalCount (H.set p (op.1, b)) held' L' D := by
  obtain ⟨S, hS, hc, hnd, hD, -, -, -⟩ := h
  have hpS : p ∈ S := hS.2 p (by simp [hp])
  have he : ∀ c, edgesFrom (H.set p (op.1, b)) S c + op.2.refs.count c =
      edgesFrom H S c + b.refs.count c := edgesFrom_set hS hp (op.1, b)
  refine ⟨S, hS.set hpS _, fun c o' n hc' hcD hn => ?_, hnd, fun c hcD => ?_, fun c hcn => ?_,
    fun x hx => LeanHeap.set_live (htgt x hx), hstale⟩
  · have hold : ∃ o, H c = some o ∧ o.1.rc = o'.1.rc := by
      by_cases hcp : c = p
      · subst hcp; simp only [LeanHeap.set, ite_true, Option.some.injEq] at hc'
        exact ⟨op, hp, by rw [← hc']⟩
      · simp only [LeanHeap.set, hcp, ite_false] at hc'; exact ⟨o', hc', rfl⟩
    obtain ⟨o, ho, hrc⟩ := hold
    have := hc c o n ho hcD (by rw [hrc]; exact hn)
    have := he c; have := hbal c
    omega
  · obtain ⟨hl, hl'⟩ := hD c hcD
    have := he c; have := hbal c
    exact ⟨LeanHeap.set_live hl, by omega⟩
  · have hcp : c ≠ p := fun e => by subst e; simp [LeanHeap.set] at hcn
    simp only [LeanHeap.set, hcp, ite_false] at hcn
    exact hz c hcn

/-- The new references at `p` are at least the old ones. -/
theorem refsCount_set_ge {H : LeanHeap} {p : Nat} {op : Obj} (hp : H p = some op) {b : ObjBody}
    (hb : ∀ c, op.2.refs.count c ≤ b.refs.count c) (src c : Nat) :
    ((H src).map fun o => o.2.refs.count c).getD 0 ≤
      (((H.set p (op.1, b)) src).map fun o => o.2.refs.count c).getD 0 := by
  by_cases hs : src = p
  · subst hs; simp [LeanHeap.set, hp, hb c]
  · simp [LeanHeap.set, hs]

/-- An edge to `a` is written into the object at `p` before its
increment (`lean_copy_expand_array` filling its fresh result): an
`incPending` entry records it. -/
theorem GlobalCount.publish (h : GlobalCount H held L D) {p a : Nat} {op : Obj}
    (hp : H p = some op) (ha : (H a).isSome) (b : ObjBody)
    (hb : ∀ c, b.refs.count c = op.2.refs.count c + if c = a then 1 else 0) :
    GlobalCount (H.set p (op.1, b)) held (.incPending a :: L) D := by
  refine h.setBody hp b (fun c => ?_) h.held_none (fun x hx => ?_) (fun src c => ?_)
  · rw [hb c, ledgerAt_cons]; simp only [InFlight.target, InFlight.weight]
    by_cases hca : c = a
    · subst hca; simp; omega
    · simp [hca, Ne.symm hca]
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact ha
    · exact h.targets x hx
  · rw [List.count_cons]
    simp only [beq_iff_eq, reduceCtorEq, ite_false, Nat.add_zero]
    exact Nat.le_trans (h.stale_le src c) (refsCount_set_ge hp (fun c => by rw [hb c]; omega) src c)

/-- A reference a thread holds to `a` is stored into the object at `p`
(`lean_ctor_set` of an owned argument): it moves from the thread to the
heap. -/
theorem GlobalCount.moveIn (h : GlobalCount H held L D) {p a : Nat} {op : Obj}
    (hp : H p = some op) (hheld : 1 ≤ held a) (b : ObjBody)
    (hb : ∀ c, b.refs.count c = op.2.refs.count c + if c = a then 1 else 0) :
    GlobalCount (H.set p (op.1, b)) (fun c => held c - if c = a then 1 else 0) L D := by
  refine h.setBody hp b (fun c => ?_) (fun c hc => ?_) h.targets (fun src c => ?_)
  · rw [hb c]
    by_cases hca : c = a
    · subst hca; simp; omega
    · simp [hca]
  · have := h.held_none c hc; omega
  · exact Nat.le_trans (h.stale_le src c) (refsCount_set_ge hp (fun c => by rw [hb c]; omega) src c)

/-- An edge to `a` is removed from the object at `p` before its drop
(an overwritten field whose old value is then dropped): a `decPending`
entry records it. The removed edge is not one already `stale`. -/
theorem GlobalCount.unlink (h : GlobalCount H held L D) {p a : Nat} {op : Obj}
    (hp : H p = some op) (ha : (H a).isSome) (b : ObjBody)
    (hb : ∀ c, b.refs.count c + (if c = a then 1 else 0) = op.2.refs.count c)
    (hns : L.count (.stale p a) < op.2.refs.count a) :
    GlobalCount (H.set p (op.1, b)) held (.decPending a :: L) D := by
  refine h.setBody hp b (fun c => ?_) h.held_none (fun x hx => ?_) (fun src c => ?_)
  · have := hb c; rw [ledgerAt_cons]; simp only [InFlight.target, InFlight.weight]
    by_cases hca : c = a
    · subst hca; simp at this ⊢; omega
    · simp [hca, Ne.symm hca] at this ⊢; omega
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact ha
    · exact h.targets x hx
  · rw [List.count_cons]
    simp only [beq_iff_eq, reduceCtorEq, ite_false, Nat.add_zero]
    by_cases hs : src = p
    · subst hs
      have hle := h.stale_le src c
      simp only [hp, Option.map_some, Option.getD_some] at hle
      simp only [LeanHeap.set, ite_true, Option.map_some, Option.getD_some]
      have := hb c
      by_cases hca : c = a
      · subst hca; simp at this; omega
      · simp [hca] at this; omega
    · simp only [LeanHeap.set, hs, ite_false]; exact h.stale_le src c

/-- A pointer to `a` is copied from the object at `src` into the object
at `p` without a count, `src` to be freed (`lean_copy_expand_array`'s
exclusive path moves the elements, then frees the old array): the edge
left in `src` becomes `stale`. -/
theorem GlobalCount.copyStale (h : GlobalCount H held L D) {p src a : Nat} {op os : Obj}
    (hp : H p = some op) (hsp : src ≠ p) (hs : H src = some os) (ha : (H a).isSome)
    (hlt : L.count (.stale src a) < os.2.refs.count a) (b : ObjBody)
    (hb : ∀ c, b.refs.count c = op.2.refs.count c + if c = a then 1 else 0) :
    GlobalCount (H.set p (op.1, b)) held (.stale src a :: L) D := by
  refine h.setBody hp b (fun c => ?_) h.held_none (fun x hx => ?_) (fun s c => ?_)
  · rw [hb c, ledgerAt_cons]; simp only [InFlight.target, InFlight.weight]
    by_cases hca : c = a
    · subst hca; simp; omega
    · simp [hca, Ne.symm hca]
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact ha
    · exact h.targets x hx
  · rw [List.count_cons]
    simp only [beq_iff_eq, InFlight.stale.injEq]
    by_cases he : src = s ∧ a = c
    · obtain ⟨rfl, rfl⟩ := he
      simp only [and_self, ite_true, LeanHeap.set, hsp, ite_false, hs, Option.map_some,
        Option.getD_some]
      omega
    · simp only [he, ite_false, Nat.add_zero]
      exact Nat.le_trans (h.stale_le s c) (refsCount_set_ge hp (fun c => by rw [hb c]; omega) s c)

/-- A fresh object without references, at a raw count of 1, whose one
reference the allocating thread holds (`lean_alloc_ctor`, published;
its fields are then stored by `moveIn` or `publish`). -/
theorem GlobalCount.alloc (h : GlobalCount H held L D) {p : Nat} (hp : H p = none) (o : Obj)
    (hrefs : o.2.refs = []) (hrc : rawCount o.1.rc = some 1) (hno : NoRefsTo H p) :
    GlobalCount (H.set p o) (fun c => held c + if c = p then 1 else 0) L D := by
  obtain ⟨S, hS, hc, hnd, hD, hz, ht, hst⟩ := h
  have hpD : p ∉ D := fun hm => by have := (hD p hm).1; rw [hp] at this; cases this
  have hlp : ledgerAt L p = 0 := ledgerAt_of_target_ne fun x hx e => by
    have := ht x hx; rw [e, hp] at this; cases this
  have hnot : p ∉ S.erase p := hS.1.not_mem_erase
  have hS' : Support (H.set p o) (p :: S.erase p) := by
    refine ⟨List.nodup_cons.mpr ⟨hnot, hS.1.erase p⟩, fun c hc' => ?_⟩
    by_cases hcp : c = p
    · simp [hcp]
    · simp only [LeanHeap.set, hcp, ite_false] at hc'
      exact List.mem_cons_of_mem _ ((List.mem_erase_of_ne hcp).mpr (hS.2 c hc'))
  have he : ∀ c, edgesFrom (H.set p o) (p :: S.erase p) c = edgesFrom H S c := fun c => by
    rw [edgesFrom_cons]
    simp only [LeanHeap.set, ite_true, Option.map_some, Option.getD_some, hrefs, List.count_nil,
      Nat.zero_add]
    rw [← edgesFrom_erase_none (S := S) hp]
    exact edgesFrom_congr (fun b hb => by
      simp [LeanHeap.set, show b ≠ p from fun e => hnot (e ▸ hb)]) c
  refine ⟨p :: S.erase p, hS', fun c o' n hc' hcD hn => ?_, hnd, fun c hcD => ?_,
    fun c hcn => ?_, fun x hx => LeanHeap.set_live (ht x hx), fun src c => ?_⟩
  · rw [he c]
    by_cases hcp : c = p
    · subst hcp
      simp only [LeanHeap.set, ite_true, Option.some.injEq] at hc'
      subst hc'; rw [hrc] at hn; cases hn
      show ((1 : Nat) : Int) = (edgesFrom H S c : Int) + ((held c + if c = c then 1 else 0 : Nat) : Int) +
        ledgerAt L c
      rw [hno.edges, hz c hp, hlp]; simp
    · simp only [LeanHeap.set, hcp, ite_false] at hc'
      simp only [hcp, ite_false, Nat.add_zero]; exact hc c o' n hc' hcD hn
  · have hcp : c ≠ p := fun e => hpD (e ▸ hcD)
    obtain ⟨hl, hl'⟩ := hD c hcD
    rw [he c]; simp only [hcp, ite_false, Nat.add_zero]
    exact ⟨LeanHeap.set_live hl, hl'⟩
  · have hcp : c ≠ p := fun e => by subst e; simp [LeanHeap.set] at hcn
    simp only [LeanHeap.set, hcp, ite_false] at hcn
    simp only [hcp, ite_false, Nat.add_zero]; exact hz c hcn
  · by_cases hs : src = p
    · subst hs
      have := hst src c
      simp only [hp, Option.map_none, Option.getD_none] at this
      omega
    · simp only [LeanHeap.set, hs, ite_false]; exact hst src c

/-- An object being deleted is freed once nothing refers to it, no
entry is about it, and the drops of all its edges are done (each is a
`stale` entry, which goes with it). -/
theorem GlobalCount.free (h : GlobalCount H held L D) {p : Nat} (hpD : p ∈ D) {op : Obj}
    (hp : H p = some op) (htgt : ∀ x ∈ L, x.target ≠ p)
    (hst : ∀ c, L.count (.stale p c) = op.2.refs.count c) :
    GlobalCount (H.erase p) held (L.filter fun x => x.src ≠ some p) (D.erase p) := by
  obtain ⟨S, hS, hc, hnd, hD, hz, ht, hstl⟩ := h
  have hpS : p ∈ S := hS.2 p (by simp [hp])
  have hnot : p ∉ S.erase p := hS.1.not_mem_erase
  have hS' : Support (H.erase p) (S.erase p) :=
    ⟨hS.1.erase p, fun c hc' => by
      by_cases hcp : c = p
      · subst hcp; simp [LeanHeap.erase] at hc'
      · simp only [LeanHeap.erase, hcp, ite_false] at hc'
        exact (List.mem_erase_of_ne hcp).mpr (hS.2 c hc')⟩
  have he : ∀ c, (edgesFrom (H.erase p) (S.erase p) c : Int) + op.2.refs.count c =
      edgesFrom H S c := fun c => by
    have hrest : edgesFrom (H.erase p) (S.erase p) c = edgesFrom H (S.erase p) c :=
      edgesFrom_congr (fun b hb => by
        simp [LeanHeap.erase, show b ≠ p from fun e => hnot (e ▸ hb)]) c
    rw [hrest, edgesFrom_perm (List.perm_cons_erase hpS) (H := H), edgesFrom_cons, hp]
    simp only [Option.map_some, Option.getD_some]; omega
  have hl : ∀ c, ledgerAt (L.filter fun x => x.src ≠ some p) c = ledgerAt L c + op.2.refs.count c :=
    fun c => by rw [ledgerAt_filter_src, hst c]
  have hlp : ledgerAt L p = 0 := ledgerAt_of_target_ne htgt
  have hheld : held p = 0 := by
    have := (hD p hpD).2; have := he p; omega
  have hmem : ∀ c, c ∈ D.erase p ↔ c ≠ p ∧ c ∈ D := fun c => hnd.mem_erase_iff
  refine ⟨S.erase p, hS', fun c o' n hc' hcD hn => ?_, hnd.erase p, fun c hcD => ?_,
    fun c hcn => ?_, fun x hx => ?_, fun src c => ?_⟩
  · have hcp : c ≠ p := fun e => by subst e; simp [LeanHeap.erase] at hc'
    simp only [LeanHeap.erase, hcp, ite_false] at hc'
    have := hc c o' n hc' (fun hm => hcD ((hmem c).mpr ⟨hcp, hm⟩)) hn
    have := he c; rw [hl c]; omega
  · obtain ⟨hcp, hcD⟩ := (hmem c).mp hcD
    obtain ⟨hl', he'⟩ := hD c hcD
    refine ⟨by simp only [LeanHeap.erase, hcp, ite_false]; exact hl', ?_⟩
    have := he c; rw [hl c]; omega
  · by_cases hcp : c = p
    · subst hcp; exact hheld
    · simp only [LeanHeap.erase, hcp, ite_false] at hcn; exact hz c hcn
  · have hx' := (List.mem_filter.mp hx).1
    simp only [LeanHeap.erase, htgt x hx', ite_false]; exact ht x hx'
  · by_cases hs : src = p
    · subst hs
      rw [List.count_eq_zero_of_not_mem fun hm => by simp [InFlight.src] at hm]
      exact Nat.zero_le _
    · rw [List.count_filter (by simp [InFlight.src, hs])]
      simp only [LeanHeap.erase, hs, ite_false]; exact hstl src c

end Writes

/-! ## Drops as whole steps -/

/-- `k` successive drops move a raw count down by `k` from a tracked
count, and leave a sticky, frozen, persistent or stuck one unchanged. -/
theorem rawCount_decN {rc rc' : Int} {k : Nat} (h : decN rc k = some rc') {m' : Nat}
    (hm' : rawCount rc' = some m') :
    ∃ m, rawCount rc = some m ∧
      (((rcKind rc).logical = none ∧ rc' = rc ∧ m' = m) ∨
       ((rcKind rc).logical.isSome ∧ (m' : Int) = m - k)) := by
  by_cases h0 : 0 < rc
  · rw [decN_st h0] at h; split at h
    · cases h
      rw [rawCount_pos (by omega)] at hm'
      refine ⟨rc.toNat, rawCount_pos h0, .inr ⟨by simp [rcKind_st h0, RcKind.logical], ?_⟩⟩
      simp only [Option.some.injEq] at hm'; omega
    · cases h
  · by_cases hm : rc < 0 ∧ Layout.rcStickyDrop < rc
    · have h1 : Layout.rcStuckSt < rc := by
        simp only [Layout.rcStickyDrop, Layout.rcStuckSt, Layout.intMin, Layout.rcIncMax] at *; omega
      rw [decN_mt hm.1 hm.2] at h; split at h
      · cases h
        rw [rawCount_neg (by omega) (by omega)] at hm'
        refine ⟨(-rc).toNat, rawCount_neg hm.1 h1, .inr ⟨?_, ?_⟩⟩
        · rw [(rcKind_mt_iff (n := (-rc).toNat)).mpr ⟨hm.1, hm.2, by omega⟩]; rfl
        · simp only [Option.some.injEq] at hm'; omega
      · cases h
    · rw [decN_never (by omega)] at h; cases h
      refine ⟨m', hm', .inl ⟨?_, rfl, rfl⟩⟩
      cases hl : (rcKind rc).logical with
      | none => rfl
      | some n => rcases rcKind_logical_iff.mp hl with ⟨h2, -⟩ | ⟨h2, h3, -⟩ <;> omega

/-- The ledger of entries each about its own address, collected over a
list without duplicates. -/
theorem ledgerAt_flatMap {S : List Nat} (hS : S.Nodup) {f : Nat → List InFlight}
    (hf : ∀ d, ∀ x ∈ f d, x.target = d) (c : Nat) :
    ledgerAt (S.flatMap f) c = if c ∈ S then ledgerAt (f c) c else 0 := by
  induction S with
  | nil => rfl
  | cons d S ih =>
    rw [List.flatMap_cons, ledgerAt_append, ih (List.nodup_cons.mp hS).2]
    by_cases hdc : d = c
    · subst hdc; simp [(List.nodup_cons.mp hS).1]
    · have : ledgerAt (f d) c = 0 := ledgerAt_of_target_ne fun x hx e => hdc (by rw [← hf d x hx, e])
      rw [this]; simp [Ne.symm hdc]

section Drops

variable {H : LeanHeap} {held : Nat → Nat} {L : List InFlight} {D : List Nat}

/-- A deletion (`lean_dec_ref_cold`'s loop, the `Deletion` contract) as
one step, when no entry is about a freed object and nothing being
deleted is reached: the dropped reference is gone, the freed objects
go, and each drop the loop skips at a sticky or frozen survivor's count
is a `skippedDrop` entry. -/
theorem GlobalCount.deletion (h : GlobalCount H held L D) {a : Nat} {F : List Nat} {H' : LeanHeap}
    (hD : Deletion H a F H')
    (hLF : ∀ x ∈ L, x.target ∉ F ∧ ∀ c ∈ F, x.src ≠ some c)
    (hDF : ∀ c ∈ D, c ∉ F ∧ edgesFrom H F c = 0) :
    ∃ L₂, (∀ x ∈ L₂, ∃ c, x = .skippedDrop c ∧ c ∉ F) ∧
      GlobalCount H' (fun c => held c - single a c) (L ++ L₂) D := by
  obtain ⟨S, hS, hc, hnd, hDc, hz, ht, hst⟩ := h
  have haF := hD.root_mem
  -- the survivors of the support
  let R := S.filter fun b => (H b).isSome && !decide (b ∈ F)
  have hRlive : ∀ c ∈ R, (H c).isSome ∧ c ∉ F := fun c hc => by
    simp only [R, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not] at hc
    exact hc.2
  have hperm : (S.filter fun b => (H b).isSome).Perm (R ++ F) := by
    refine (List.perm_ext_iff_of_nodup (hS.1.filter _) ?_).mpr fun x => ?_
    · refine List.nodup_append.mpr ⟨hS.1.filter _, hD.nodup, fun x hx y hy hxy => ?_⟩
      subst hxy; exact (hRlive x hx).2 hy
    · simp only [List.mem_filter, List.mem_append, R, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not]
      have hFl : x ∈ F → (H x).isSome := fun hf => by
        obtain ⟨o, ho⟩ := hD.mem_live hf; simp [ho]
      constructor
      · rintro ⟨hx, hl⟩; by_cases hf : x ∈ F
        · exact .inr hf
        · exact .inl ⟨hx, hl, hf⟩
      · rintro (⟨hx, hl, -⟩ | hf)
        · exact ⟨hx, hl⟩
        · exact ⟨hS.2 x (hFl hf), hFl hf⟩
  have hE : ∀ c, edgesFrom H S c = edgesFrom H R c + edgesFrom H F c := fun c => by
    rw [← edgesFrom_filter_live, edgesFrom_perm hperm, edgesFrom_append]
  have hR' : Support H' R := by
    refine ⟨hS.1.filter _, fun c hc' => ?_⟩
    have hcF : c ∉ F := fun hf => by rw [hD.freed c hf] at hc'; cases hc'
    have hcl : (H c).isSome := by
      cases hH : H c with
      | none => rw [hD.absent c hH] at hc'; cases hc'
      | some _ => rfl
    simp only [R, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    exact ⟨hS.2 c hcl, hcl, hcF⟩
  have hER : ∀ c, edgesFrom H' R c = edgesFrom H R c := fun c =>
    edgesFrom_congr (fun b hb => by
      obtain ⟨hl, hbF⟩ := hRlive b hb
      cases hH : H b with
      | none => rw [hH] at hl; cases hl
      | some ob =>
        obtain ⟨rc', -, h'⟩ := hD.survivors b ob hH hbF
        rw [h']; rfl) c |>.symm
  -- the skipped drops
  let f : Nat → List InFlight := fun c => match H c with
    | some oc => if c ∉ F ∧ (rawCount oc.1.rc).isSome ∧ (rcKind oc.1.rc).logical = none then
        List.replicate (edgesFrom H F c) (.skippedDrop c) else []
    | none => []
  have hf : ∀ d, ∀ x ∈ f d, x = .skippedDrop d ∧ d ∉ F ∧ (H d).isSome := fun d x hx => by
    simp only [f] at hx
    split at hx
    · next oc hoc =>
      split at hx
      · next hcond => exact ⟨List.eq_of_mem_replicate hx, hcond.1, by simp [hoc]⟩
      · cases hx
    · cases hx
  have hL2 : ∀ c oc, H c = some oc → ledgerAt (S.flatMap f) c =
      if c ∉ F ∧ (rawCount oc.1.rc).isSome ∧ (rcKind oc.1.rc).logical = none then
        (edgesFrom H F c : Int) else 0 := fun c oc hoc => by
    rw [ledgerAt_flatMap hS.1 (fun d x hx => by rw [(hf d x hx).1]; rfl)]
    simp only [hS.2 c (by simp [hoc]), ite_true, f, hoc]
    split
    · rw [ledgerAt_replicate]; simp [InFlight.target, InFlight.weight]
    · rfl
  have hLF0 : ∀ c ∈ F, ledgerAt L c = 0 := fun c hcF =>
    ledgerAt_of_target_ne fun x hx e => (hLF x hx).1 (e ▸ hcF)
  have hsa : ∀ c, c ∉ F → held c - single a c = held c := fun c hcF => by
    simp [single_ne fun (e : c = a) => hcF (by rw [e]; exact haF)]
  refine ⟨S.flatMap f, fun x hx => ?_, R, hR', fun c o' n hc' hcD hn => ?_, hnd,
    fun c hcD => ?_, fun c hcn => ?_, fun x hx => ?_, fun src c => ?_⟩
  · obtain ⟨d, -, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨rfl, hdF, -⟩ := hf d x hx
    exact ⟨d, rfl, hdF⟩
  · -- a survivor
    have hcF : c ∉ F := fun hf => by rw [hD.freed c hf] at hc'; cases hc'
    obtain ⟨oc, hoc⟩ : ∃ oc, H c = some oc := by
      cases hH : H c with
      | none => rw [hD.absent c hH] at hc'; cases hc'
      | some oc => exact ⟨oc, rfl⟩
    obtain ⟨rc', hdec, h'⟩ := hD.survivors c oc hoc hcF
    rw [hc'] at h'; cases h'
    obtain ⟨m, hm, hcase⟩ := rawCount_decN hdec hn
    have hold := hc c oc m hoc hcD hm
    dsimp only
    rw [hER, ledgerAt_append, hL2 c oc hoc, hsa c hcF]
    have := hE c
    rcases hcase with ⟨hl, -, hmm⟩ | ⟨hl, hmm⟩
    · split
      · omega
      · next hn => exact absurd ⟨hcF, by simp [hm], hl⟩ hn
    · split
      · next hy => rw [hy.2.2] at hl; cases hl
      · omega
  · -- an object being deleted elsewhere
    obtain ⟨hcF, hk⟩ := hDF c hcD
    obtain ⟨hl, he⟩ := hDc c hcD
    obtain ⟨oc, hoc⟩ : ∃ oc, H c = some oc := by
      cases hH : H c with
      | none => rw [hH] at hl; cases hl
      | some oc => exact ⟨oc, rfl⟩
    obtain ⟨rc', -, h'⟩ := hD.survivors c oc hoc hcF
    refine ⟨by simp [h'], ?_⟩
    dsimp only
    rw [hER, ledgerAt_append, hL2 c oc hoc, hsa c hcF]
    have := hE c
    split <;> push_cast <;> omega
  · -- no reference to an object that is gone
    by_cases hcF : c ∈ F
    · obtain ⟨o, n, ho, hn, hle⟩ := hD.count_le hcF
      have hcD : c ∉ D := fun hm => (hDF c hm).1 hcF
      have h1 := hc c o n ho hcD (rawCount_of_logical hn)
      have h2 := hE c
      rw [hLF0 c hcF] at h1
      dsimp only
      omega
    · cases hH : H c with
      | none => dsimp only; rw [hz c hH]; exact Nat.zero_sub _
      | some oc =>
        obtain ⟨rc', -, h'⟩ := hD.survivors c oc hH hcF
        rw [h'] at hcn; cases hcn
  · -- every entry is about a surviving object
    have hsurv : ∀ c, c ∉ F → (H c).isSome → (H' c).isSome := fun c hcF hl => by
      cases hH : H c with
      | none => rw [hH] at hl; cases hl
      | some oc =>
        obtain ⟨rc', -, h'⟩ := hD.survivors c oc hH hcF
        simp [h']
    rcases List.mem_append.mp hx with hx | hx
    · exact hsurv _ (hLF x hx).1 (ht x hx)
    · obtain ⟨d, -, hx⟩ := List.mem_flatMap.mp hx
      obtain ⟨rfl, hdF, hdl⟩ := hf d x hx
      exact hsurv d hdF hdl
  · -- the stale entries are those of `L`, none from a freed object
    have hcount : (S.flatMap f).count (.stale src c) = 0 :=
      List.count_eq_zero_of_not_mem fun hm => by
        obtain ⟨d, -, hx⟩ := List.mem_flatMap.mp hm
        cases (hf d _ hx).1
    rw [List.count_append, hcount, Nat.add_zero]
    by_cases hsF : src ∈ F
    · rw [List.count_eq_zero_of_not_mem fun hm => (hLF _ hm).2 src hsF rfl]
      exact Nat.zero_le _
    · cases hH : H src with
      | none =>
        have := hst src c; rw [hH] at this; simp at this; rw [this]; exact Nat.zero_le _
      | some os =>
        obtain ⟨rc', -, h'⟩ := hD.survivors src os hH hsF
        have := hst src c; rw [hH] at this; rw [h']; exact this

/-- A drop (`lean_dec_ref`) that leaves its object alive, as one step:
the dropped reference is gone, and a drop skipped at a sticky or frozen
count is a `skippedDrop` entry. -/
theorem GlobalCount.dropLive (h : GlobalCount H held L D) {a : Nat} {o : Obj} (ho : H a = some o)
    (haD : a ∉ D) (ha : 1 ≤ held a) {rc' : Int} (hdec : decRef o.1.rc = some rc') :
    ∃ L₂, (∀ x ∈ L₂, x = .skippedDrop a) ∧
      GlobalCount (H.setRc a rc') (fun c => held c - single a c) (L ++ L₂) D := by
  have hd1 : decN o.1.rc 1 = some rc' := by rw [decN_one]; exact hdec
  let L₂ : List InFlight := if (rawCount o.1.rc).isSome ∧ rc' = o.1.rc then [.skippedDrop a] else []
  have hL₂ : ∀ x ∈ L₂, x = .skippedDrop a := fun x hx => by
    simp only [L₂] at hx; split at hx
    · simpa using hx
    · cases hx
  refine ⟨L₂, hL₂, h.setRc ho rc' (fun c hca => ⟨?_, ?_⟩) (fun _ m' hm' => ?_)
    (fun h => absurd h haD) (fun x hx => ?_) (fun src c => ?_)⟩
  · simp [single_ne hca]
  · rw [ledgerAt_append, ledgerAt_of_target_ne (L := L₂) fun x hx e => hca (by
      rw [← e, hL₂ x hx]; rfl)]; omega
  · obtain ⟨m, hm, hcase⟩ := rawCount_decN hd1 hm'
    refine ⟨m, hm, ?_⟩
    have hsa : ((held a - single a a : Nat) : Int) = held a - 1 := by
      simp only [single, ite_true]; omega
    rw [hsa, ledgerAt_append]
    rcases hcase with ⟨-, hr, hmm⟩ | ⟨-, hmm⟩
    · have : L₂ = [.skippedDrop a] := by simp [L₂, hm, hr]
      rw [this]; simp [ledgerAt, InFlight.target, InFlight.weight]; omega
    · have : L₂ = [] := by
        simp only [L₂]; split
        · next hy => rw [hy.2, hm] at hm'; simp at hm'; omega
        · rfl
      rw [this, ledgerAt_nil]; omega
  · rcases List.mem_append.mp hx with hx | hx
    · exact h.targets x hx
    · rw [hL₂ x hx]; simp [InFlight.target, ho]
  · rw [List.count_append, List.count_eq_zero_of_not_mem (l := L₂) (fun hm => by
      have := hL₂ _ hm; cases this), Nat.add_zero]
    exact Nat.le_refl _

end Drops

/-! ## The sequential contracts as steps -/

section Contracts

variable {held : Nat → Nat} {L : List InFlight} {D : List Nat} {V V' : AllocView}
  {rd rd' : ByteReader}

/-- `lean_inc_ref_n` (`IncRefN`) on an object not being deleted, by a
thread acquiring `n` references; its skipped increments are
`skippedInc` entries. -/
theorem GlobalInv.incRefN (hV : V.WF rd) (h : GlobalInv V held L D) {a n : Nat} (haD : a ∉ D)
    (hi : IncRefN a n V rd (.ok (V', rd'))) :
    ∃ k, GlobalInv V' (fun c => held c + if c = a then n else 0)
      (L ++ List.replicate k (.skippedInc a)) D := by
  obtain ⟨o, ho, rfl, -, -⟩ := hi
  exact ⟨_, h.1.inc ho haD (Obj.rcRange (hV.1.objAt ho).2.1) n, h.2⟩

/-- `lean_inc` (`Inc`) of an object pointer not being deleted. -/
theorem GlobalInv.inc (hV : V.WF rd) (h : GlobalInv V held L D) {w : Nat} (hw : ¬ IsScalar w)
    (hwD : w ∉ D) (hi : Inc w V rd (.ok (V', rd'))) :
    ∃ k, GlobalInv V' (fun c => held c + if c = w then 1 else 0)
      (L ++ List.replicate k (.skippedInc w)) D := by
  simp only [Inc, hw, ite_false] at hi
  exact h.incRefN hV hwD hi

/-- `lean_dec_ref` of a live object whose count does not reach zero
(`DecRefLive`), by a thread holding the dropped reference. -/
theorem GlobalInv.decRefLive (h : GlobalInv V held L D) {a : Nat} (haD : a ∉ D) (ha : 1 ≤ held a)
    (hd : DecRefLive a V rd (.ok (V', rd'))) :
    ∃ L₂, (∀ x ∈ L₂, x = .skippedDrop a) ∧
      GlobalInv V' (fun c => held c - single a c) (L ++ L₂) D := by
  obtain ⟨o, rc', ho, hdec, o₀, h₀, rfl, -, -⟩ := hd
  rw [ho] at h₀; cases h₀
  obtain ⟨L₂, hL₂, hG⟩ := h.1.dropLive ho haD ha hdec
  exact ⟨L₂, hL₂, hG, h.2⟩

/-- `lean_dec_ref` (`DecRef`, the drop contract, its deletion included),
by a thread holding the dropped reference, when no ledger entry is
about an object of the root's reach with a tracked count (one the
deletion could free) and nothing being deleted is in that reach: the
dropped reference is gone, and every drop skipped at a sticky or frozen
count is a `skippedDrop` entry. -/
theorem GlobalInv.decRef (hV : V.WF rd) (h : GlobalInv V held L D) {a : Nat} (ha : 1 ≤ held a)
    (hL : ∀ x ∈ L, ∀ c, Reachable V.heap (· = a) c →
      (∃ oc, V.heap c = some oc ∧ (rcKind oc.1.rc).logical.isSome) →
      x.target ≠ c ∧ x.src ≠ some c)
    (hDr : ∀ c ∈ D, ¬ Reachable V.heap (· = a) c)
    (hd : DecRef a V rd (.ok (V', rd'))) :
    ∃ L₂, (∀ x ∈ L₂, ∃ c, x = .skippedDrop c) ∧
      GlobalInv V' (fun c => held c - single a c) (L ++ L₂) D := by
  have haD : a ∉ D := fun hm => hDr a hm (.root rfl)
  obtain ⟨o, ho, hm⟩ := hd
  split at hm
  · next rc' hdec =>
    obtain ⟨L₂, hL₂, hG⟩ := h.1.dropLive ho haD ha hdec
    refine ⟨L₂, fun x hx => ⟨a, hL₂ x hx⟩, ?_⟩
    split at hm
    · next he =>
      obtain ⟨rfl, rfl⟩ := hm
      rw [he, LeanHeap.setRc_self ho] at hG
      exact ⟨hG, h.2⟩
    · obtain ⟨o₀, h₀, rfl, -, -⟩ := hm
      rw [ho] at h₀; cases h₀
      exact ⟨hG, h.2⟩
  · obtain ⟨F, H', hDel, rfl, -⟩ := hm
    have hLF : ∀ x ∈ L, x.target ∉ F ∧ ∀ c ∈ F, x.src ≠ some c := fun x hx => by
      have key : ∀ c ∈ F, x.target ≠ c ∧ x.src ≠ some c := fun c hc => by
        obtain ⟨oc, n, hoc, hn, -⟩ := hDel.count_le hc
        exact hL x hx c (hDel.reachable hc) ⟨oc, hoc, by simp [hn]⟩
      exact ⟨fun hm => (key _ hm).1 rfl, fun c hc => (key c hc).2⟩
    have hDF : ∀ c ∈ D, c ∉ F ∧ edgesFrom V.heap F c = 0 := fun c hc => by
      refine ⟨fun hm => hDr c hc (hDel.reachable hm), ?_⟩
      rcases Nat.eq_zero_or_pos (edgesFrom V.heap F c) with h0 | h0
      · exact h0
      · obtain ⟨b, hb, ob, hob, hr⟩ := edgesFrom_pos h0
        exact absurd (Reachable.edge (hDel.reachable hb) hob hr) (hDr c hc)
    obtain ⟨L₂, hL₂, hG⟩ := h.1.deletion hDel hLF hDF
    refine ⟨L₂, fun x hx => (hL₂ x hx).imp fun _ h => h.1, hG, fun c hc => ?_⟩
    obtain ⟨n, hn⟩ := h.2 c hc
    exact ⟨n, List.mem_filter.mpr ⟨hn, by simp [(hDF c hc).1]⟩⟩

/-- `lean_dec_ref_cold` called directly (`DecRefCold`), in its domain
(the root single-threaded at 1, or negative). -/
theorem GlobalInv.decRefCold (hV : V.WF rd) (h : GlobalInv V held L D) {a : Nat} (ha : 1 ≤ held a)
    (hL : ∀ x ∈ L, ∀ c, Reachable V.heap (· = a) c →
      (∃ oc, V.heap c = some oc ∧ (rcKind oc.1.rc).logical.isSome) →
      x.target ≠ c ∧ x.src ≠ some c)
    (hDr : ∀ c ∈ D, ¬ Reachable V.heap (· = a) c)
    (hroot : ∀ o, V.heap a = some o → o.1.rc = 1 ∨ o.1.rc < 0)
    (hd : DecRefCold a V rd (.ok (V', rd'))) :
    ∃ L₂, (∀ x ∈ L₂, ∃ c, x = .skippedDrop c) ∧
      GlobalInv V' (fun c => held c - single a c) (L ++ L₂) D :=
  h.decRef hV ha hL hDr (DecRefCold.toDecRef hroot hd)

end Contracts

end LeanObjectModel
