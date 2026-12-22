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
  count is behind the references (a reference acquired, or an edge
  written, before its increment, `incPending`; such an edge's pending
  increment attributed to it, `edgeInc`; an edge still in its object whose ownership
  is elsewhere with no count written (its drop pending or done, or the
  pointer copied or moved without a count), `stale`; an increment skipped at a
  frozen count, `skippedInc`), and `+1` when it is ahead (a released
  reference whose decrement is pending, `decPending`; a drop skipped at
  a sticky count, `skippedDrop`; a reference held by an object outside
  the model, `ghost`).
- `rawCount`: the count the invariant reads: a single-threaded count,
  and every multi-threaded one above the stuck range, its sticky bands
  included, so that a drop that passed its check before other threads'
  increments moved the count into a band, and commits after, needs no
  case of its own (`Interference.lean`'s `CountsFollow`).
- `Unreferenced H held L a`: nothing refers to `a` but edges whose
  drops are done: no thread holds it, every entry about it is `stale`,
  and each object's edges to it are exactly its `stale` entries to it.
- `GlobalCount H held L D`: every object outside `D` with a raw count
  has as its count its references from the heap, plus the references
  `held` by every thread, plus its ledger entries in `L`; the objects of
  `D` are being deleted: still allocated, their headers not read as
  counts (the deletion worklist overwrites them), and unreferenced, as
  is every address without an object (a `stale` edge may outlive the
  object it pointed to, freed by another thread's deletion, and goes
  with its own object). `GlobalInv V` adds that the view keeps the
  allocation records of `D` (which operation may free them, and with
  what size, remain the deletion's premises).

The heap is the abstract one (`LeanHeap`): during an operation, an
object's body lists the references written so far (a fresh array's
initialized slots), not the bytes `m_size` covers: an array slot
enters the view when it is written and leaves it when the logical size
shrinks past it (`lean_array_pop` drops the last element and leaves the
pointer's bytes in place), so the invariant is
about the abstract count view, not preservation of the byte-level
`AllocView.WF` mid-operation.

Three premises bound the claim. The ownership discipline: the runtime
makes a final decrement only when no thread holds the object and every
other entry about it is `stale` (`GlobalCount.commitDec_final`'s
hypotheses, which `GlobalCount` alone does not imply). The headroom bound: every commit of the
increments and drops pending on a multi-threaded count leaves it
strictly above `LEAN_RC_STUCK_ST` (below it the count would no longer
be read, and a pending drop could make it readable again), and, while
the count is frozen or a skipped increment has left a reference
uncounted, every commit of a drop leaves it at or below
`LEAN_RC_STICKY_DROP` (above it, a reference a skipped increment
acquired would be uncounted on a tracked count, and its final drop could free a
held object); `Headroom.lean` states it over the ledger, per state
(`Headroom`), and derives these hypotheses from it. A guarantee over the
whole history (a count that once froze never thaws) needs more than that
per-state bound, an observation premise on the checks
(`Headroom.lean`), and is not claimed. And `Interference.lean`'s `Footprint` follows physical slots,
`stale` ones included: combining it with this invariant needs protected
reachability through owning edges only, not done here.

With an empty ledger and nothing being deleted it implies `RCSoundMT`
(`GlobalCount.rcSoundMT_nil`, and `RCSound`, `GlobalCount.rcSound_nil`),
as it does with only nonnegative entries on tracked counts
(`GlobalCount.rcSoundMT`); it is stronger, its counts exact and its
sticky bands read. Preservation is proved at the granularity PLAN.md
describes: of `GlobalCount` by each atomic RC step of the runtime, an increment's check
(`GlobalCount.acquire`) and its atomic add (`GlobalCount.commitInc`)
separately, a drop's check (`GlobalCount.release`), its commit
(`GlobalCount.commitDec`, `GlobalCount.commitDec_final`) or its skip
(`GlobalCount.skipDrop`; `GlobalCount.skipInc` for an increment's), the edge writes modelled here (`publish`,
`moveIn`, `unlink`, `unlinkStale`, `copyStale`; others, such as the
in-place swap of `lean_array_uswap`, whose middle state has one value in
two slots and needs a `stale` entry for the extra one, are instances of
`GlobalCount.setBody'` not stated separately), a drop of
the deletion loop (`GlobalCount.releaseEdge`), a free
(`GlobalCount.free`), an allocation; and the sequential contracts as
whole steps (`GlobalInv.incRefN`, `GlobalInv.decRefLive`,
`GlobalInv.decRef`); the marking helpers are steps too, the call taken
as one step under a quiescence premise (`GlobalInv.markMt`,
`GlobalInv.markPersistent`, `MarkQuiet`, `Mark.lean`), its count
resets included: `lean_mark_mt` writes `LEAN_RC_STICKY` (read as
`0x70000000`) over a single-threaded count of `-LEAN_RC_STICKY_DROP` or
more and over an overflowed one, and its step adds the lasting
correction (one `reset` entry per reset object, `markResetLedger`)
that makes up the difference to the object's references; without them
the invariant breaks exactly when that difference is not zero
(`GlobalCount.markMt_iff`). On a view, `GlobalInv` also needs the
allocation record of an object entering deletion
(`GlobalInv.commitDec_final`).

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
`RC.lean` transcribes them, which the `m_rc` premise
(`docs/TRUST.md`: `lean.h`'s plain `m_rc` accesses behave as relaxed
atomics) leaves value for value. That the
separately built runtime starts in, and keeps, this invariant is the
trusted runtime premise (PLAN.md's trust table), not proved here.
-/

@[expose] public section

namespace LeanObjectModel

/-! ## The ledger -/

/-- A transfer in flight, or a lasting correction, on the count of an
object (PLAN.md, milestone 5). -/
inductive InFlight where
  /-- A reference to `a` that its count does not include yet, its
  increment not yet made: a reference acquired whose increment has passed its
  check and not made its atomic add, or an edge written before its
  increment (`lean_copy_expand_array` writes a child into its fresh
  result, then increments it) that the ledger does not attribute to its
  edge (`edgeInc` does). The check, when it finds a frozen count, turns
  it into `skippedInc`. Weight `-1`. -/
  | incPending (a : Nat)
  /-- An edge to `a` in the object at `src` written before its
  increment, the increment pending: `lean_copy_expand_array` filling its
  fresh result from a shared source, `lean_mk_array` filling its slots
  after the first, before their increments. The pending increment of an
  `incPending a` entry, attributed to the edge it is for
  (`GlobalCount.attributeEdge`); it goes when the increment commits, and
  becomes a `skippedInc` if the check finds a frozen count. Not a
  `stale` entry (`src` is `none` for it): `a` is allocated and not being
  deleted, and the edge will own its reference. Weight `-1`. -/
  | edgeInc (src a : Nat)
  /-- A reference to `a` released whose decrement has not committed: a
  drop that passed its check (`lean_dec_ref_cold` reads the count, then
  adds 1 atomically), or an edge removed before its drop. Weight `+1`. -/
  | decPending (a : Nat)
  /-- An edge to `a` still in the object at `src` whose ownership is
  elsewhere, with no count written for it: given up, its drop begun
  (paired with a `decPending` until the decrement commits, or a
  `skippedDrop` if it wrote nothing) or done (`lean_del_core` drops the
  children before freeing the parent; `lean_ctor_release` drops a
  child, then clears the slot); copied into another object without a
  count, `src` to be freed (`lean_copy_expand_array`'s exclusive path);
  or moved in place, within `src` or to another live object, before the
  slot is overwritten (the middle state of `lean_array_uswap`, one value
  in two slots). It goes with the edge, when the slot is overwritten or
  `src` is freed, and may outlive `a`. Weight `-1`. -/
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
  /-- `lean_mark_mt`'s reset of `a`'s count to `LEAN_RC_STICKY`
  (`Mark.lean`, `markResetLedger`), which acquired and released no
  reference: `d`, nonzero, is the frozen count less its references, a
  lasting correction (positive: the count overstates them, as after
  skipped drops; negative: it undercounts them, as after skipped
  increments). Weight `d`. -/
  | reset (a : Nat) (d : Int)
  deriving DecidableEq, Repr

/-- The object whose count an entry corrects. -/
def InFlight.target : InFlight → Nat
  | .incPending a | .edgeInc _ a | .decPending a | .stale _ a | .skippedDrop a | .skippedInc a
  | .ghost a | .reset a _ => a

/-- The sign of an entry's correction: the count minus the references. -/
def InFlight.weight : InFlight → Int
  | .incPending _ | .edgeInc _ _ | .stale _ _ | .skippedInc _ => -1
  | .decPending _ | .skippedDrop _ | .ghost _ => 1
  | .reset _ d => d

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

/-- Nothing refers to `a` but edges whose drops are done: no thread
holds a reference to it, every ledger entry about it is `stale`, and
each object's edges to it are exactly its `stale` entries to it. This
is the state of an object being deleted, and of an address without an
object: a `stale` edge may outlive the object it pointed to (another
thread can free it), and goes with its own object. -/
def Unreferenced (H : LeanHeap) (held : Nat → Nat) (L : List InFlight) (a : Nat) : Prop :=
  held a = 0 ∧ (∀ x ∈ L, x.target = a → x.src.isSome) ∧
    ∀ c oc, H c = some oc → oc.2.refs.count a = L.count (.stale c a)

/-- The global count invariant of a heap `H` in which the threads
together own `held a` references to `a` (every frame's, as `ext` in
`RCSoundMT`): logical ownership, acquisitions pending or skipped
included (their entries make up the count), borrowed aliases, which own
nothing, excluded; with the ledger `L` and the objects `D` being
deleted (PLAN.md, milestone 5):
- every object outside `D` with a raw count (`rawCount`) has as count
  its references from the heap, plus `held`, plus its entries in `L`,
  at every step;
- the objects of `D` are distinct and allocated, and their headers are
  not read (the worklist overwrites a queued object's count and size
  bits);
- the objects of `D`, and the addresses without an object, are
  `Unreferenced`: nothing refers to them but `stale` edges, and no
  thread holds them;
- the `stale` entries from `src` to `a` are at most the edges from
  `src` to `a`. -/
def GlobalCount (H : LeanHeap) (held : Nat → Nat) (L : List InFlight) (D : List Nat) : Prop :=
  ∃ S, Support H S ∧
    (∀ a o n, H a = some o → a ∉ D → rawCount o.1.rc = some n →
      (n : Int) = edgesFrom H S a + held a + ledgerAt L a) ∧
    D.Nodup ∧ (∀ a ∈ D, (H a).isSome) ∧
    (∀ a, a ∈ D ∨ H a = none → Unreferenced H held L a) ∧
    (∀ src a, L.count (.stale src a) ≤ ((H src).map fun o => o.2.refs.count a).getD 0)

/-- `GlobalCount` on a view, which keeps the allocation record of each
object being deleted (some block at its address). Which operation may
free it, and the size a sized free needs, remain the deletion's
premises, not stated here. -/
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


/-! ## Accessors -/

section Accessors

variable {H : LeanHeap} {held : Nat → Nat} {L : List InFlight} {D : List Nat}

theorem GlobalCount.stale_le (h : GlobalCount H held L D) (src a : Nat) :
    L.count (.stale src a) ≤ ((H src).map fun o => o.2.refs.count a).getD 0 := by
  obtain ⟨_, _, _, _, _, _, hst⟩ := h; exact hst src a

theorem GlobalCount.unref (h : GlobalCount H held L D) {a : Nat} (ha : a ∈ D ∨ H a = none) :
    Unreferenced H held L a := by
  obtain ⟨_, _, _, _, _, hU, _⟩ := h; exact hU a ha

theorem GlobalCount.deleting_live (h : GlobalCount H held L D) {a : Nat} (ha : a ∈ D) :
    ∃ o, H a = some o := by
  obtain ⟨_, _, _, _, hD, _, _⟩ := h
  have := hD a ha
  cases hH : H a with
  | none => rw [hH] at this; cases this
  | some o => exact ⟨o, rfl⟩

/-- No thread holds a reference to an object being deleted. -/
theorem GlobalCount.held_deleting (h : GlobalCount H held L D) {a : Nat} (ha : a ∈ D) :
    held a = 0 :=
  (h.unref (.inl ha)).1

/-- No thread holds a reference to an address without an object. -/
theorem GlobalCount.held_none (h : GlobalCount H held L D) {a : Nat} (ha : H a = none) :
    held a = 0 :=
  (h.unref (.inr ha)).1

/-- An entry other than a `stale` one is about an allocated object not
being deleted. -/
theorem GlobalCount.target_live (h : GlobalCount H held L D) {x : InFlight} (hx : x ∈ L)
    (hs : x.src = none) : x.target ∉ D ∧ ∃ o, H x.target = some o := by
  have key : ¬ (x.target ∈ D ∨ H x.target = none) := fun hm => by
    have := (h.unref hm).2.1 x hx rfl; rw [hs] at this; cases this
  refine ⟨fun hm => key (.inl hm), ?_⟩
  cases hH : H x.target with
  | none => exact absurd (.inr hH) key
  | some o => exact ⟨o, rfl⟩

/-- A thread's reference is to an allocated object not being deleted. -/
theorem GlobalCount.held_live (h : GlobalCount H held L D) {a : Nat} (ha : 1 ≤ held a) :
    a ∉ D ∧ ∃ o, H a = some o := by
  refine ⟨fun hm => by have := h.held_deleting hm; omega, ?_⟩
  cases hH : H a with
  | none => have := h.held_none hH; omega
  | some o => exact ⟨o, rfl⟩

end Accessors

/-! ## What it implies -/

/-- The invariant holds whatever support is used. -/
theorem GlobalCount.count_eq {H : LeanHeap} {held : Nat → Nat} {L : List InFlight} {D : List Nat}
    (h : GlobalCount H held L D) {T : List Nat} (hT : Support H T) {a : Nat} {o : Obj} {n : Nat}
    (ho : H a = some o) (haD : a ∉ D) (hn : rawCount o.1.rc = some n) :
    (n : Int) = edgesFrom H T a + held a + ledgerAt L a := by
  obtain ⟨S, hS, hc, -⟩ := h
  rw [← edgesFrom_support hS hT]; exact hc a o n ho haD hn

/-- With nothing being deleted and no entry lowering a tracked count's
ledger below zero (no transfer in flight that the count is behind), the
global invariant implies `RCSoundMT`: the count is at least the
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

/-- With an empty ledger and nothing being deleted, the global invariant
implies `RCSoundMT` (it is stronger: the counts are exact, sticky bands
included). -/
theorem GlobalCount.rcSoundMT_nil {H : LeanHeap} {ext : Nat → Nat} (h : GlobalCount H ext [] []) :
    RCSoundMT H ext :=
  h.rcSoundMT fun _ _ _ _ _ => Int.le_refl _

/-- The single-threaded consequence: `RCSound`. -/
theorem GlobalCount.rcSound_nil {H : LeanHeap} {ext : Nat → Nat} (h : GlobalCount H ext [] []) :
    RCSound H ext :=
  h.rcSoundMT_nil.toRCSound

/-- A count that no entry lowers covers the references the threads
hold. This is a bound at one object under a nonnegative ledger there,
not `RelyCount`'s: an `acquire` makes a reference held before its
increment (or with none, when skipped at a frozen count), so the
threads' held references can exceed the count, and combining this
invariant with `Rely` needs a per-call count that excludes pending and
skipped acquisitions, or a ledger-aware rely. -/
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

theorem LeanHeap.setRc_none {H : LeanHeap} {a c : Nat} {r : Int} :
    H.setRc a r c = none ↔ H c = none := by
  have := (setRc_live (H := H) (a := a) (c := c) (r := r))
  simp only [LeanHeap.Live] at this
  cases h1 : H.setRc a r c <;> cases h2 : H c <;> simp_all

/-! ## Sums over a support -/

theorem sum_map_le {S : List Nat} {f g : Nat → Nat} (h : ∀ b ∈ S, f b ≤ g b) :
    (S.map f).sum ≤ (S.map g).sum := by
  induction S with
  | nil => exact Nat.le_refl _
  | cons b S ih =>
    simp only [List.map_cons, List.sum_cons]
    have := h b (by simp); have := ih fun c hc => h c (by simp [hc]); omega

/-- Termwise at most, and at least in sum: termwise equal. -/
theorem eq_of_sum_map_le {S : List Nat} {f g : Nat → Nat} (h : ∀ b ∈ S, f b ≤ g b)
    (hs : (S.map g).sum ≤ (S.map f).sum) : ∀ b ∈ S, f b = g b := by
  induction S with
  | nil => intro b hb; cases hb
  | cons b S ih =>
    simp only [List.map_cons, List.sum_cons] at hs
    have h1 := h b (by simp)
    have h2 := sum_map_le (S := S) fun c hc => h c (by simp [hc])
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · omega
    · exact ih (fun d hd => h d (by simp [hd])) (by omega) c hc

theorem sum_map_add_single {S : List Nat} (hS : S.Nodup) {c : Nat} (hc : c ∈ S) (f : Nat → Nat) :
    (S.map fun b => f b + if b = c then 1 else 0).sum = (S.map f).sum + 1 := by
  induction S with
  | nil => cases hc
  | cons b S ih =>
    obtain ⟨hb, hS⟩ := List.nodup_cons.mp hS
    simp only [List.map_cons, List.sum_cons]
    by_cases hbc : b = c
    · subst hbc
      have : (S.map fun d => f d + if d = b then 1 else 0) = S.map f :=
        List.map_congr_left fun d hd => by simp [show d ≠ b from fun e => hb (e ▸ hd)]
      rw [this]; simp only [ite_true]; omega
    · rw [ih hS ((List.mem_cons.mp hc).resolve_left (Ne.symm hbc))]
      simp only [hbc, ite_false]; omega

theorem sum_map_zero (S : List Nat) : (S.map fun _ => (0 : Nat)).sum = 0 := by
  induction S with
  | nil => rfl
  | cons b S ih => simp [ih]

/-! ## Unreferenced objects -/

theorem InFlight.eq_stale {x : InFlight} {a : Nat} (ht : x.target = a) (hs : x.src.isSome) :
    ∃ c, x = .stale c a := by
  cases x with
  | stale c b => exact ⟨c, by simp only [InFlight.target] at ht; rw [ht]⟩
  | _ => simp [InFlight.src] at hs

/-- A ledger whose entries about `a` are all `stale`, from objects of a
list without duplicates, lowers `a`'s count by their number. -/
theorem ledgerAt_stale {S : List Nat} (hS : S.Nodup) {L : List InFlight} {a : Nat}
    (hL : ∀ x ∈ L, x.target = a → ∃ c ∈ S, x = .stale c a) :
    ledgerAt L a + (((S.map fun c => L.count (.stale c a)).sum : Nat) : Int) = 0 := by
  induction L with
  | nil => simp only [List.count_nil, sum_map_zero, ledgerAt_nil]; rfl
  | cons x L ih =>
    have ih := ih fun y hy => hL y (by simp [hy])
    rw [ledgerAt_cons]
    by_cases hx : x.target = a
    · obtain ⟨c, hc, rfl⟩ := hL x (by simp) hx
      have : (S.map fun d => (InFlight.stale c a :: L).count (.stale d a)) =
          S.map fun d => L.count (.stale d a) + if d = c then 1 else 0 :=
        List.map_congr_left fun d _ => by
          rw [List.count_cons]
          by_cases hdc : d = c
          · subst hdc; simp
          · simp [hdc, Ne.symm hdc]
      rw [this, sum_map_add_single hS hc]
      simp only [InFlight.target, InFlight.weight, ite_true]; push_cast; omega
    · have : (S.map fun d => (x :: L).count (.stale d a)) = S.map fun d => L.count (.stale d a) :=
        List.map_congr_left fun d _ => by
          rw [List.count_cons]
          have : x ≠ .stale d a := fun e => hx (by subst e; rfl)
          simp [this]
      rw [this]; simp only [hx, ite_false]; omega

section Unreferenced

variable {H H' : LeanHeap} {held held' : Nat → Nat} {L L' : List InFlight} {a : Nat}

/-- The edges to an unreferenced object, read as a count of its `stale`
entries, `0` at an address without an object. -/
theorem Unreferenced.refs (hU : Unreferenced H held L a)
    (hst : ∀ src, L.count (.stale src a) ≤ ((H src).map fun o => o.2.refs.count a).getD 0)
    (c : Nat) : ((H c).map fun o => o.2.refs.count a).getD 0 = L.count (.stale c a) := by
  cases hc : H c with
  | none => have := hst c; rw [hc] at this; simp only [Option.map_none, Option.getD_none] at this ⊢; omega
  | some oc => simp [hU.2.2 c oc hc]

/-- The objects of `stale` entries have the edges they discount. -/
theorem stale_mem_support {S : List Nat} (hS : Support H S)
    (hst : ∀ src, L.count (.stale src a) ≤ ((H src).map fun o => o.2.refs.count a).getD 0)
    {c : Nat} (hx : InFlight.stale c a ∈ L) : c ∈ S := by
  have h1 := List.count_pos_iff.mpr hx
  have h2 := hst c
  apply hS.2 c
  cases hc : H c with
  | none => rw [hc] at h2; simp only [Option.map_none, Option.getD_none] at h2; omega
  | some _ => rfl

/-- Nothing refers to an unreferenced object, once the ledger is
applied. -/
theorem Unreferenced.balance {S : List Nat} (hS : Support H S)
    (hst : ∀ src, L.count (.stale src a) ≤ ((H src).map fun o => o.2.refs.count a).getD 0)
    (hU : Unreferenced H held L a) : (edgesFrom H S a : Int) + held a + ledgerAt L a = 0 := by
  have hL : ∀ x ∈ L, x.target = a → ∃ c ∈ S, x = .stale c a := fun x hx hxa => by
    obtain ⟨c, rfl⟩ := InFlight.eq_stale hxa (hU.2.1 x hx hxa)
    exact ⟨c, stale_mem_support hS hst hx, rfl⟩
  have hl := ledgerAt_stale hS.1 hL
  have he : edgesFrom H S a = (S.map fun c => L.count (.stale c a)).sum := by
    unfold edgesFrom; congr 1; exact List.map_congr_left fun c _ => hU.refs hst c
  rw [he, hU.1]; omega

/-- An object no thread holds, with only `stale` entries, whose count
has reached zero once the ledger is applied, is unreferenced: each
`stale` entry discounts an edge, so there is no other. -/
theorem unreferenced_of_balance {S : List Nat} (hS : Support H S)
    (hst : ∀ src, L.count (.stale src a) ≤ ((H src).map fun o => o.2.refs.count a).getD 0)
    (h0 : held a = 0) (hs : ∀ x ∈ L, x.target = a → x.src.isSome)
    (hb : (edgesFrom H S a : Int) + ledgerAt L a ≤ 0) : Unreferenced H held L a := by
  refine ⟨h0, hs, fun c oc hc => ?_⟩
  have hL : ∀ x ∈ L, x.target = a → ∃ c ∈ S, x = .stale c a := fun x hx hxa => by
    obtain ⟨c, rfl⟩ := InFlight.eq_stale hxa (hs x hx hxa)
    exact ⟨c, stale_mem_support hS hst hx, rfl⟩
  have hl := ledgerAt_stale hS.1 hL
  have heq := eq_of_sum_map_le (S := S) (f := fun c => L.count (.stale c a))
    (g := fun b => ((H b).map fun o => o.2.refs.count a).getD 0) (fun b _ => hst b)
    (by unfold edgesFrom at hb; omega)
  have := heq c (hS.2 c (by simp [hc]))
  simp only [hc, Option.map_some, Option.getD_some] at this
  exact this.symm

/-- An unreferenced object stays so across a step that keeps what the
threads hold of it, adds only `stale` entries about it, and changes its
edges from each object as much as its `stale` entries from it. -/
theorem Unreferenced.step (hU : Unreferenced H held L a)
    (hst : ∀ src, L.count (.stale src a) ≤ ((H src).map fun o => o.2.refs.count a).getD 0)
    (hh : held' a = held a) (hs : ∀ x ∈ L', x.target = a → x ∈ L ∨ x.src.isSome)
    (hr : ∀ c, ((H' c).map fun o => o.2.refs.count a).getD 0 + L.count (.stale c a) =
      ((H c).map fun o => o.2.refs.count a).getD 0 + L'.count (.stale c a)) :
    Unreferenced H' held' L' a := by
  refine ⟨hh ▸ hU.1, fun x hx hxa => (hs x hx hxa).elim (fun h => hU.2.1 x h hxa) id,
    fun c oc hc => ?_⟩
  have h1 := hr c
  have h2 := hU.refs hst c
  rw [hc] at h1
  simp only [Option.map_some, Option.getD_some] at h1
  omega

/-- The case of `Unreferenced.step` with the heap unchanged. -/
theorem Unreferenced.of_ledger (hU : Unreferenced H held L a) (hh : held' a = held a)
    (hs : ∀ x ∈ L', x.target = a → x ∈ L ∨ x.src.isSome)
    (hr : ∀ src, L'.count (.stale src a) = L.count (.stale src a)) :
    Unreferenced H held' L' a :=
  ⟨hh ▸ hU.1, fun x hx hxa => (hs x hx hxa).elim (fun h => hU.2.1 x h hxa) id,
    fun c oc hc => (hU.2.2 c oc hc).trans (hr c).symm⟩

theorem Unreferenced.setRc (hU : Unreferenced H held L a) (b : Nat) (r : Int) :
    Unreferenced (H.setRc b r) held L a := by
  refine ⟨hU.1, hU.2.1, fun c oc' hc' => ?_⟩
  have := LeanHeap.setRc_refs H b r c
  rw [hc'] at this
  cases hH : H c with
  | none => rw [hH] at this; cases this
  | some oc =>
    rw [hH] at this; simp only [Option.map_some, Option.some.injEq] at this
    rw [this]; exact hU.2.2 c oc hH

/-- Entries about other objects do not change whether `a` is
unreferenced. -/
theorem Unreferenced.append_ne (hU : Unreferenced H held L a) {L₂ : List InFlight}
    (h₂ : ∀ x ∈ L₂, x.target ≠ a) (hh : held' a = held a) :
    Unreferenced H held' (L ++ L₂) a :=
  hU.of_ledger hh (fun x hx hxa => by
      rcases List.mem_append.mp hx with hx | hx
      · exact .inl hx
      · exact absurd hxa (h₂ x hx))
    (fun src => by
      rw [List.count_append, List.count_eq_zero_of_not_mem fun hm => h₂ _ hm rfl]; rfl)

theorem Unreferenced.cons_ne (hU : Unreferenced H held L a) {x : InFlight} (hx : x.target ≠ a)
    (hh : held' a = held a) : Unreferenced H held' (x :: L) a :=
  hU.of_ledger hh (fun y hy hya => by
      rcases List.mem_cons.mp hy with rfl | hy
      · exact absurd hya hx
      · exact .inl hy)
    (fun src => by
      rw [List.count_cons]
      have : x ≠ .stale src a := fun e => hx (by subst e; rfl)
      simp [this])

end Unreferenced

theorem ledgerAt_perm {L L' : List InFlight} (h : L.Perm L') (a : Nat) :
    ledgerAt L a = ledgerAt L' a := by
  induction h with
  | nil => rfl
  | cons x _ ih => rw [ledgerAt_cons, ledgerAt_cons, ih]
  | swap x y L => rw [ledgerAt_cons, ledgerAt_cons, ledgerAt_cons, ledgerAt_cons]; omega
  | trans _ _ ih1 ih2 => rw [ih1, ih2]

/-! ## Steps that write counts or the ledger -/

section Steps

variable {H : LeanHeap} {held held' : Nat → Nat} {L L' : List InFlight} {D : List Nat}
  {x : InFlight} {a k : Nat}

/-- A step that changes only the ledger and what the threads hold, by
amounts that cancel on every object, and keeps the objects being
deleted, and the addresses without one, unreferenced. -/
theorem GlobalCount.ledger (h : GlobalCount H held L D)
    (hbal : ∀ c, (held' c : Int) + ledgerAt L' c = held c + ledgerAt L c)
    (hU : ∀ c, c ∈ D ∨ H c = none → Unreferenced H held L c → Unreferenced H held' L' c)
    (hstale : ∀ src c, L'.count (.stale src c) ≤ ((H src).map fun o => o.2.refs.count c).getD 0) :
    GlobalCount H held' L' D := by
  obtain ⟨S, hS, hc, hnd, hDl, hU0, -⟩ := h
  refine ⟨S, hS, fun a o n ho haD hn => ?_, hnd, hDl, fun c hc => hU c hc (hU0 c hc), hstale⟩
  have := hc a o n ho haD hn; have := hbal a; omega

/-- The ledger is a multiset: its order does not matter. -/
theorem GlobalCount.perm (h : GlobalCount H held L D) (hp : L.Perm L') : GlobalCount H held L' D :=
  h.ledger (fun c => by rw [ledgerAt_perm hp]) (fun _ _ hU => hU.of_ledger rfl
      (fun x hx _ => .inl (hp.mem_iff.mpr hx)) (fun src => (hp.count_eq _).symm))
    (fun src c => by rw [← hp.count_eq]; exact h.stale_le src c)

/-- An entry is replaced by another about the same object, of the same
weight, neither `stale`. A balance lemma, not a runtime step by itself:
the runtime's skips, with the check's observation, are
`GlobalCount.skipInc` and `GlobalCount.skipDrop`. -/
theorem GlobalCount.swapEntry (h : GlobalCount H held (x :: L) D) {y : InFlight}
    (ht : y.target = x.target) (hw : y.weight = x.weight) (hxs : x.src = none) (hys : y.src = none) :
    GlobalCount H held (y :: L) D := by
  have hxD := h.target_live (List.mem_cons_self) hxs
  refine h.ledger (fun c => by rw [ledgerAt_cons, ledgerAt_cons, ht, hw]) (fun c hc hU => ?_)
    (fun src c => ?_)
  · have hcx : x.target ≠ c := fun e => by
      have := hU.2.1 x List.mem_cons_self e; rw [hxs] at this; cases this
    refine hU.of_ledger rfl (fun z hz hzc => ?_) (fun src => ?_)
    · rcases List.mem_cons.mp hz with rfl | hz
      · exact absurd (ht ▸ hzc) hcx
      · exact .inl (List.mem_cons_of_mem _ hz)
    · rw [List.count_cons, List.count_cons]
      have h1 : y ≠ .stale src c := fun e => by subst e; cases hys
      have h2 : x ≠ .stale src c := fun e => by subst e; cases hxs
      simp [h1, h2]
  · have := h.stale_le src c
    rw [List.count_cons] at this ⊢
    have h1 : y ≠ .stale src c := fun e => by subst e; cases hys
    have h2 : x ≠ .stale src c := fun e => by subst e; cases hxs
    simp only [beq_iff_eq, h1, h2, ite_false, Nat.add_zero] at this ⊢
    exact this

/-- An increment's check finds a frozen count (at or below
`LEAN_RC_STICKY`) and writes nothing: its pending entry becomes a
skipped one. -/
theorem GlobalCount.skipInc (h : GlobalCount H held (.incPending a :: L) D) {o : Obj}
    (_ho : H a = some o) (_hfz : o.1.rc ≤ Layout.rcSticky) :
    GlobalCount H held (.skippedInc a :: L) D :=
  h.swapEntry rfl rfl rfl rfl

/-- A drop's check finds a count `lean_is_never_freed` reports (at or
below `LEAN_RC_STICKY_DROP`, a multi-threaded pending drop's only such
case) and writes nothing: its pending entry becomes a skipped one. -/
theorem GlobalCount.skipDrop (h : GlobalCount H held (.decPending a :: L) D) {o : Obj}
    (_ho : H a = some o) (_hst : o.1.rc ≤ Layout.rcStickyDrop) :
    GlobalCount H held (.skippedDrop a :: L) D :=
  h.swapEntry rfl rfl rfl rfl

/-- A step that writes the count of the object at `a` (`m_rc`, nothing
else), with what the threads hold and the ledger changing only at `a`,
by as much as the raw count moves. -/
theorem GlobalCount.setRc (h : GlobalCount H held L D) {a : Nat} {o : Obj} (ho : H a = some o)
    (r : Int) (hoff : ∀ c, c ≠ a → held' c = held c ∧ ledgerAt L' c = ledgerAt L c)
    (hon : a ∉ D → ∀ m', rawCount r = some m' → ∃ m, rawCount o.1.rc = some m ∧
      (m' : Int) - held' a - ledgerAt L' a = m - held a - ledgerAt L a)
    (hU : ∀ c, c ∈ D ∨ H c = none → Unreferenced H held L c → Unreferenced H held' L' c)
    (hstale : ∀ src c, L'.count (.stale src c) ≤ L.count (.stale src c)) :
    GlobalCount (H.setRc a r) held' L' D := by
  obtain ⟨S, hS, hc, hnd, hDl, hU0, hst⟩ := h
  refine ⟨S, hS.setRc a r, fun c o' n hc' hcD hn => ?_, hnd,
    fun c hcD => setRc_live.mpr (hDl c hcD), fun c hcn => ?_, fun src c => ?_⟩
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
  · have hcn' : c ∈ D ∨ H c = none := hcn.imp id LeanHeap.setRc_none.mp
    exact (hU c hcn' (hU0 c hcn')).setRc a r
  · rw [refsCount_setRc]; exact Nat.le_trans (hstale src c) (hst src c)

/-- A thread acquires `k` references to `a`, an allocated object not
being deleted, before its count says so: an increment that passed its
check, its atomic add pending (`incPending`; `lean_inc_ref_n` checks the
count, then adds atomically, and other threads' steps come between), or
one whose check found a frozen count and wrote nothing (`skippedInc`). -/
theorem GlobalCount.acquire (h : GlobalCount H held L D) (haD : a ∉ D)
    (ha : (H a).isSome) (k : Nat) (x : InFlight) (hxt : x.target = a) (hxw : x.weight = -1)
    (hxs : x.src = none) :
    GlobalCount H (fun c => held c + if c = a then k else 0) (L ++ List.replicate k x) D := by
  refine h.ledger (fun c => ?_) (fun c hc hU => ?_) (fun src c => ?_)
  · rw [ledgerAt_append, ledgerAt_replicate, hxt]
    by_cases hca : c = a
    · subst hca; simp only [ite_true, hxw]; push_cast; omega
    · simp [hca, Ne.symm hca]
  · have hca : c ≠ a := fun e => by
      subst e; rcases hc with hc | hc
      · exact haD hc
      · rw [hc] at ha; cases ha
    exact hU.append_ne (fun y hy => by rw [List.eq_of_mem_replicate hy, hxt]; exact Ne.symm hca)
      (by simp [hca])
  · rw [List.count_append, List.count_eq_zero_of_not_mem (l := List.replicate k x) fun hm => by
      rw [← List.eq_of_mem_replicate hm] at hxs; simp [InFlight.src] at hxs, Nat.add_zero]
    exact h.stale_le src c

/-- `k` pending increments of `a` commit (one atomic add, which writes
whatever the count is then: a check passed before other threads moved
the count into the frozen band still writes), moving the raw count up by
`k`. The write `r` is the caller's to establish (for a multi-threaded
count, `GlobalCount.commitInc_mt` fixes it to the runtime's `fetch_sub`). -/
theorem GlobalCount.commitInc (h : GlobalCount H held (L ++ List.replicate k (.incPending a)) D)
    {o : Obj} (ho : H a = some o) {r : Int} {m : Nat} (hm : rawCount o.1.rc = some m)
    (hr : ∀ m', rawCount r = some m' → m' = m + k) :
    GlobalCount (H.setRc a r) held L D := by
  have hne : ∀ c, c ≠ a → ledgerAt (L ++ List.replicate k (.incPending a)) c = ledgerAt L c :=
    fun c hca => by rw [ledgerAt_append, ledgerAt_replicate]; simp [InFlight.target, Ne.symm hca]
  refine h.setRc ho r (fun c hca => ⟨rfl, (hne c hca).symm⟩) (fun _ m' hm' => ?_)
    (fun c hc hU => ?_) (fun src c => ?_)
  · obtain rfl := hr _ hm'
    refine ⟨m, hm, ?_⟩
    rw [ledgerAt_append, ledgerAt_replicate]
    simp only [InFlight.target, InFlight.weight, ite_true]; push_cast; omega
  · refine hU.of_ledger rfl (fun x hx _ => .inl (List.mem_append_left _ hx)) (fun src => ?_)
    rw [List.count_append, List.count_eq_zero_of_not_mem (l := List.replicate k _) fun hm => by
      have := List.eq_of_mem_replicate hm; simp at this, Nat.add_zero]
  · rw [List.count_append]; exact Nat.le_add_right _ _

/-- `k` pending increments of `a` whose count is not read (persistent,
or overflowed single-threaded: `lean_inc` writes nothing) settle without
a write. -/
theorem GlobalCount.settleUnread (h : GlobalCount H held (L ++ List.replicate k (.incPending a)) D)
    {o : Obj} (ho : H a = some o) (hn : rawCount o.1.rc = none) :
    GlobalCount H held L D := by
  have hne : ∀ c, c ≠ a → ledgerAt (L ++ List.replicate k (.incPending a)) c = ledgerAt L c :=
    fun c hca => by rw [ledgerAt_append, ledgerAt_replicate]; simp [InFlight.target, Ne.symm hca]
  have h' := h.setRc ho o.1.rc (fun c hca => ⟨rfl, (hne c hca).symm⟩)
    (fun _ m' hm' => by rw [hn] at hm'; cases hm')
    (fun c _ hU => hU.of_ledger rfl (fun x hx _ => .inl (List.mem_append_left _ hx)) (fun src => by
      rw [List.count_append, List.count_eq_zero_of_not_mem (l := List.replicate k _) fun hm => by
        have := List.eq_of_mem_replicate hm; simp at this, Nat.add_zero]))
    (fun src c => by rw [List.count_append]; exact Nat.le_add_right _ _)
  rwa [LeanHeap.setRc_self ho] at h'

/-- The ledger erasure under `GlobalCount.dropUnread` and
`GlobalCount.settleUnread`: any entry but a `stale` one, about an object
whose count is not read, can go with `GlobalCount` kept. Not a runtime
step itself: erasing an entry that records a real owner (a `ghost`)
keeps the invariant but not the ledger's meaning. -/
theorem GlobalCount.eraseUnread (h : GlobalCount H held (x :: L) D) {o : Obj}
    (ho : H x.target = some o) (hn : rawCount o.1.rc = none) (hxs : x.src = none) :
    GlobalCount H held L D := by
  have h' := h.setRc ho o.1.rc (fun c hca => ⟨rfl, by
      rw [ledgerAt_cons]; simp [show x.target ≠ c from fun e => hca e.symm]⟩)
    (fun _ m' hm' => by rw [hn] at hm'; cases hm')
    (fun c _ hU => hU.of_ledger rfl (fun y hy _ => .inl (List.mem_cons_of_mem _ hy)) (fun src => by
      rw [List.count_cons]
      have : x ≠ .stale src c := fun e => by subst e; cases hxs
      simp [this]))
    (fun src c => by rw [List.count_cons]; exact Nat.le_add_right _ _)
  rwa [LeanHeap.setRc_self ho] at h'

/-- A pending or skipped drop of `a` whose count is not read
(persistent, or overflowed single-threaded: the drop writes nothing)
settles without a write. With `releaseEdge`, this is `lean_del_core`'s
drop of a persistent child. -/
theorem GlobalCount.dropUnread (h : GlobalCount H held (x :: L) D)
    (hx : x = .decPending a ∨ x = .skippedDrop a) {o : Obj}
    (ho : H a = some o) (hn : rawCount o.1.rc = none) : GlobalCount H held L D := by
  rcases hx with rfl | rfl
  · exact h.eraseUnread ho hn rfl
  · exact h.eraseUnread ho hn rfl

/-- `commitInc` at the value the runtime writes to a multi-threaded
count: `lean_inc_ref_n`'s `fetch_sub` of `k`, kept strictly above
`LEAN_RC_STUCK_ST` by the headroom bound, for one chunk (at most
`LEAN_RC_INC_MAX`: a larger increment is several chunks, each checked). -/
theorem GlobalCount.commitInc_mt (h : GlobalCount H held (L ++ List.replicate k (.incPending a)) D)
    {o : Obj} (ho : H a = some o) (hrc : o.1.rc < 0) (hk : Layout.rcStuckSt < o.1.rc - k)
    (_hchunk : k ≤ Layout.rcIncMax) :
    GlobalCount (H.setRc a (o.1.rc - k)) held L D :=
  h.commitInc ho (m := (-o.1.rc).toNat) (rawCount_neg hrc (by omega)) fun m' hm' => by
    rw [rawCount_neg (by omega) hk] at hm'
    simp only [Option.some.injEq] at hm'; omega

/-- `lean_inc_ref_n(o, n)` as one step (the owning thread's store to a
single-threaded count, or a multi-threaded increment whose checks
observe the count its adds apply to, as in a sequential execution; no
other thread's step during the call is not enough under the
`m_rc` premise's relaxed accesses, where a check may read a stale count. The huge
path checks again
between chunks; under interference each chunk that passes its check is a
`commitInc` of entries already recorded (by `acquire`, or `publish` for
`lean_mk_array`'s slots), and a check finding a frozen count turns the
rest into `skippedInc`), by threads acquiring `n`
references: the count moves by the modelled primitive, and the
increments it skips (at a frozen count) are ledger entries. -/
theorem GlobalCount.inc (h : GlobalCount H held L D) {a : Nat} {o : Obj} (ho : H a = some o)
    (haD : a ∉ D) (hr : RcRange o.1.rc) (n : Nat) :
    GlobalCount (H.setRc a (incRefN o.1.rc n)) (fun c => held c + if c = a then n else 0)
      (L ++ List.replicate (incSkipped o.1.rc n) (.skippedInc a)) D := by
  refine h.setRc ho _ (fun c hca => ⟨by simp [hca], ?_⟩) (fun _ m' hm' => ?_)
    (fun c hc hU => ?_) (fun src c => ?_)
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
  · have hca : c ≠ a := fun e => by
      subst e; rcases hc with hc | hc
      · exact haD hc
      · rw [hc] at ho; cases ho
    exact hU.append_ne (fun y hy => by
      rw [List.eq_of_mem_replicate hy]; exact Ne.symm hca) (by simp [hca])
  · rw [List.count_append, List.count_replicate]; simp

/-- A thread gives up one of its references to `a` before the count
says so: a drop that passed its check, its decrement pending
(`decPending`), or one skipped at a sticky count (`skippedDrop`). -/
theorem GlobalCount.release (h : GlobalCount H held L D) {a : Nat} (ha : 1 ≤ held a)
    (x : InFlight) (hx : x = .decPending a ∨ x = .skippedDrop a) :
    GlobalCount H (fun c => held c - if c = a then 1 else 0) (x :: L) D := by
  have hxt : x.target = a := by rcases hx with rfl | rfl <;> rfl
  have hxw : x.weight = 1 := by rcases hx with rfl | rfl <;> rfl
  have hxs : x.src = none := by rcases hx with rfl | rfl <;> rfl
  refine h.ledger (fun c => ?_) (fun c _ hU => ?_) (fun src c => ?_)
  · rw [ledgerAt_cons]
    by_cases hca : c = a
    · subst hca; simp only [ite_true, hxt, hxw]; omega
    · simp [hca, hxt, Ne.symm hca]
  · have hca : c ≠ a := fun e => by subst e; have := hU.1; omega
    exact hU.cons_ne (by rw [hxt]; exact Ne.symm hca) (by simp [hca])
  · have hne : x ≠ .stale src c := fun e => by subst e; cases hxs
    rw [List.count_cons]; simp only [beq_iff_eq, hne, ite_false, Nat.add_zero]
    exact h.stale_le src c

/-- A pending decrement commits on an object not being deleted, leaving
it alive: the `decPending` entry goes and the raw count drops by one
(`lean_dec_ref_cold`'s atomic add to a multi-threaded count, or the
owning thread's store to a single-threaded one). The written count `r`
is the caller's to establish; `GlobalCount.commitDec_mt` and
`GlobalCount.commitDec_st` fix it to the runtime's. -/
theorem GlobalCount.commitDec (h : GlobalCount H held (.decPending a :: L) D) {o : Obj}
    (ho : H a = some o) {r : Int} {m : Nat}
    (hm : rawCount o.1.rc = some (m + 1)) (hr : rawCount r = some m) :
    GlobalCount (H.setRc a r) held L D := by
  refine h.setRc ho _ (fun c hca => ⟨rfl, ?_⟩) (fun _ m' hm' => ?_)
    (fun c _ hU => ?_) (fun src c => ?_)
  · rw [ledgerAt_cons]; simp [InFlight.target, Ne.symm hca]
  · rw [hr] at hm'; cases hm'
    refine ⟨m + 1, hm, ?_⟩
    rw [ledgerAt_cons]; simp only [InFlight.target, InFlight.weight, ite_true]
    push_cast; omega
  · refine hU.of_ledger rfl (fun x hx _ => .inl (List.mem_cons_of_mem _ hx)) (fun src => ?_)
    rw [List.count_cons]; simp
  · rw [List.count_cons]; exact Nat.le_add_right _ _

theorem rawCount_dec_st {rc : Int} {m : Nat} (h : rawCount rc = some (m + 1)) (h0 : 0 < rc)
    (hm : 1 ≤ m) : rawCount (rc - 1) = some m := by
  simp only [rawCount_pos h0, Option.some.injEq] at h
  rw [rawCount_pos (by omega)]; congr 1; omega

theorem rawCount_dec_mt {rc : Int} {m : Nat} (h : rawCount rc = some (m + 1)) (h0 : rc < 0)
    (hm : 1 ≤ m) : rawCount (rc + 1) = some m := by
  rcases rawCount_some h with ⟨h1, -⟩ | ⟨-, h1, h2⟩
  · omega
  · rw [rawCount_neg (by omega) (by omega)]; congr 1; omega

/-- `commitDec` at the value the runtime writes: the atomic add of 1 to
a multi-threaded count (`lean_dec_ref_cold`), which keeps its sign. -/
theorem GlobalCount.commitDec_mt (h : GlobalCount H held (.decPending a :: L) D) {o : Obj}
    (ho : H a = some o) (hrc : o.1.rc < -1) (hst : Layout.rcStuckSt < o.1.rc) :
    GlobalCount (H.setRc a (o.1.rc + 1)) held L D :=
  h.commitDec ho (m := (-o.1.rc).toNat - 1)
    (by rw [rawCount_neg (by omega) hst]; congr 1; omega)
    (by rw [rawCount_neg (by omega) (by omega)]; congr 1; omega)

/-- `commitDec` at the value the owning thread writes to a
single-threaded count above 1 (`lean_dec_ref`'s `m_rc--`). -/
theorem GlobalCount.commitDec_st (h : GlobalCount H held (.decPending a :: L) D) {o : Obj}
    (ho : H a = some o) (hrc : 1 < o.1.rc) :
    GlobalCount (H.setRc a (o.1.rc - 1)) held L D :=
  h.commitDec ho (m := o.1.rc.toNat - 1)
    (by rw [rawCount_pos (by omega)]; congr 1; omega)
    (by rw [rawCount_pos (by omega)]; congr 1; omega)

/-- A pending decrement commits on an object whose raw count is 1, when
no thread holds it and every other entry about it is `stale`. These
conditions do not follow from `GlobalCount` (at `rc = -1`, one held
reference with an `incPending` and a `decPending` entry also balances);
that the runtime makes a final decrement only when they hold is the
ownership discipline, part of the trusted premise: its last
reference is gone, and it is being deleted from now on. Whatever the
count is then (an atomic add from `-1` writes 0; a single-threaded 1 is
not written), it is no longer read. -/
theorem GlobalCount.commitDec_final (h : GlobalCount H held (.decPending a :: L) D) {o : Obj}
    (ho : H a = some o) (hm : rawCount o.1.rc = some 1) (h0 : held a = 0)
    (hs : ∀ x ∈ L, x.target = a → x.src.isSome) (r : Int) :
    GlobalCount (H.setRc a r) held L (a :: D) := by
  have haD := (h.target_live (x := .decPending a) List.mem_cons_self rfl).1
  have hst' : ∀ src c, L.count (.stale src c) ≤
      ((H src).map fun o => o.2.refs.count c).getD 0 := fun src c => by
    have := h.stale_le src c; rw [List.count_cons] at this; omega
  obtain ⟨S, hS, hc, hnd, hDl, hU0, -⟩ := h
  have hoff : ∀ c, c ≠ a → ledgerAt (.decPending a :: L) c = ledgerAt L c := fun c hca => by
    rw [ledgerAt_cons]; simp [InFlight.target, Ne.symm hca]
  refine ⟨S, hS.setRc a r, fun c o' n hc' hcD hn => ?_, List.nodup_cons.mpr ⟨haD, hnd⟩,
    fun c hcD => ?_, fun c hcn => ?_, fun src c => ?_⟩
  · have hca : c ≠ a := fun e => hcD (by simp [e])
    simp only [LeanHeap.setRc, hca, ite_false] at hc'
    rw [edgesFrom_setRc, ← hoff c hca]
    exact hc c o' n hc' (fun h => hcD (List.mem_cons_of_mem _ h)) hn
  · rcases List.mem_cons.mp hcD with rfl | hcD
    · exact setRc_live.mpr (by simp [LeanHeap.Live, ho])
    · exact setRc_live.mpr (hDl c hcD)
  · have hcn' : c = a ∨ c ∈ D ∨ H c = none := by
      rcases hcn with hcD | hcn
      · rcases List.mem_cons.mp hcD with rfl | hcD
        · exact .inl rfl
        · exact .inr (.inl hcD)
      · exact .inr (.inr (LeanHeap.setRc_none.mp hcn))
    refine Unreferenced.setRc ?_ a r
    rcases hcn' with rfl | hcn'
    · refine unreferenced_of_balance hS (fun src => hst' src c) h0 hs ?_
      have := hc c o 1 ho haD hm
      rw [ledgerAt_cons] at this; simp only [InFlight.target, InFlight.weight, ite_true] at this
      omega
    · have hca : c ≠ a := fun e => by
        subst e; rcases hcn' with hcn' | hcn'
        · exact haD hcn'
        · rw [hcn'] at ho; cases ho
      exact (hU0 c hcn').of_ledger rfl (fun x hx _ => .inl (List.mem_cons_of_mem _ hx))
        (fun src => by rw [List.count_cons]; simp)
  · rw [refsCount_setRc]; exact hst' src c

/-- A write to the header of an object being deleted (the worklist
links queued objects through their count and size bits) keeps the
invariant: their headers are not read. -/
theorem GlobalCount.setRc_deleting (h : GlobalCount H held L D) {a : Nat} (haD : a ∈ D) (r : Int) :
    GlobalCount (H.setRc a r) held L D := by
  obtain ⟨o, ho⟩ := h.deleting_live haD
  exact h.setRc ho r (fun _ _ => ⟨rfl, rfl⟩) (fun h => absurd haD h) (fun _ _ hU => hU)
    (fun _ _ => Nat.le_refl _)

/-- The reference of an edge that stays in its object is dropped: the
edge from `p` to `c` becomes `stale`, and the drop is pending
(`decPending`) or skipped at a sticky count (`skippedDrop`). This is
`lean_del_core`'s drop of each child of an object being deleted, before
the object is freed. -/
theorem GlobalCount.releaseEdge (h : GlobalCount H held L D) {p c : Nat} {op : Obj}
    (hp : H p = some op) (hlt : L.count (.stale p c) < op.2.refs.count c)
    (x : InFlight) (hx : x = .decPending c ∨ x = .skippedDrop c) :
    GlobalCount H held (x :: .stale p c :: L) D := by
  have hxt : x.target = c := by rcases hx with rfl | rfl <;> rfl
  have hxw : x.weight = 1 := by rcases hx with rfl | rfl <;> rfl
  have hxs : x.src = none := by rcases hx with rfl | rfl <;> rfl
  have hst := h.stale_le
  refine h.ledger (fun d => ?_) (fun d _ hU => ?_) (fun src d => ?_)
  · rw [ledgerAt_cons, ledgerAt_cons, hxt, hxw]
    simp only [InFlight.target, InFlight.weight]
    by_cases hcd : c = d <;> simp [hcd] <;> omega
  · have hcd : c ≠ d := fun e => by
      subst e; have := hU.2.2 p op hp; omega
    exact (hU.cons_ne (x := .stale p c) hcd rfl).cons_ne (by rw [hxt]; exact hcd) rfl
  · have hne : x ≠ .stale src d := fun e => by subst e; cases hxs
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

/-- **A store into the object at `p`** that changes its header only
off the count (`hd.rc = op.1.rc`) and its body to `b`, with the
ledger's balance (`hbal`), the unreferenced objects' edges (`hU`) and
the `stale` bound kept (`GlobalCount.setBody'` keeps the header). -/
theorem GlobalCount.setObj (h : GlobalCount H held L D) {p : Nat} {op : Obj}
    (hp : H p = some op) (hd : ObjHdr) (hrc : hd.rc = op.1.rc) (b : ObjBody)
    (hbal : ∀ c, (b.refs.count c : Int) - op.2.refs.count c + held' c + ledgerAt L' c =
      held c + ledgerAt L c)
    (hU : ∀ c, c ∈ D ∨ H c = none → Unreferenced H held L c →
      b.refs.count c + L.count (.stale p c) = op.2.refs.count c + L'.count (.stale p c) ∧
      held' c = held c ∧ (∀ x ∈ L', x.target = c → x ∈ L ∨ x.src.isSome) ∧
      ∀ src, src ≠ p → L'.count (.stale src c) = L.count (.stale src c))
    (hstale : ∀ src c, L'.count (.stale src c) ≤
      (((H.set p (hd, b)) src).map fun o => o.2.refs.count c).getD 0) :
    GlobalCount (H.set p (hd, b)) held' L' D := by
  have hst := h.stale_le
  obtain ⟨S, hS, hc, hnd, hDl, hU0, -⟩ := h
  have hpS : p ∈ S := hS.2 p (by simp [hp])
  have he : ∀ c, edgesFrom (H.set p (hd, b)) S c + op.2.refs.count c =
      edgesFrom H S c + b.refs.count c := edgesFrom_set hS hp (hd, b)
  refine ⟨S, hS.set hpS _, fun c o' n hc' hcD hn => ?_, hnd, fun c hcD => LeanHeap.set_live (hDl c hcD),
    fun c hcn => ?_, hstale⟩
  · have hold : ∃ o, H c = some o ∧ o.1.rc = o'.1.rc := by
      by_cases hcp : c = p
      · subst hcp; simp only [LeanHeap.set, ite_true, Option.some.injEq] at hc'
        exact ⟨op, hp, by rw [← hc', hrc]⟩
      · simp only [LeanHeap.set, hcp, ite_false] at hc'; exact ⟨o', hc', rfl⟩
    obtain ⟨o, ho, hrc⟩ := hold
    have := hc c o n ho hcD (by rw [hrc]; exact hn)
    have := he c; have := hbal c
    omega
  · have hcn' : c ∈ D ∨ H c = none := hcn.imp id fun hn => by
      have hcp : c ≠ p := fun e => by subst e; simp [LeanHeap.set] at hn
      simpa [LeanHeap.set, hcp] using hn
    have hU1 := hU0 c hcn'
    obtain ⟨hb, hh, hs, hr⟩ := hU c hcn' hU1
    refine hU1.step (fun src => hst src c) hh hs fun c' => ?_
    by_cases hcp : c' = p
    · subst hcp; simp only [LeanHeap.set, ite_true, hp, Option.map_some, Option.getD_some]; omega
    · rw [hr c' hcp]; simp [LeanHeap.set, hcp]

/-- A step that rewrites the body of the object at `p` (its header
kept), with what the threads hold and the ledger making up, on every
object, for the references it adds or removes; at the objects being
deleted and the addresses without one, only edges from `p` with their
`stale` entries change. -/
theorem GlobalCount.setBody' (h : GlobalCount H held L D) {p : Nat} {op : Obj}
    (hp : H p = some op) (b : ObjBody)
    (hbal : ∀ c, (b.refs.count c : Int) - op.2.refs.count c + held' c + ledgerAt L' c =
      held c + ledgerAt L c)
    (hU : ∀ c, c ∈ D ∨ H c = none → Unreferenced H held L c →
      b.refs.count c + L.count (.stale p c) = op.2.refs.count c + L'.count (.stale p c) ∧
      held' c = held c ∧ (∀ x ∈ L', x.target = c → x ∈ L ∨ x.src.isSome) ∧
      ∀ src, src ≠ p → L'.count (.stale src c) = L.count (.stale src c))
    (hstale : ∀ src c, L'.count (.stale src c) ≤
      (((H.set p (op.1, b)) src).map fun o => o.2.refs.count c).getD 0) :
    GlobalCount (H.set p (op.1, b)) held' L' D :=
  h.setObj hp op.1 rfl b hbal hU hstale

/-- The case of `GlobalCount.setBody'` that changes nothing about the
objects being deleted and the addresses without one. -/
theorem GlobalCount.setBody (h : GlobalCount H held L D) {p : Nat} {op : Obj} (hp : H p = some op)
    (b : ObjBody)
    (hbal : ∀ c, (b.refs.count c : Int) - op.2.refs.count c + held' c + ledgerAt L' c =
      held c + ledgerAt L c)
    (hU : ∀ c, c ∈ D ∨ H c = none → Unreferenced H held L c →
      b.refs.count c = op.2.refs.count c ∧ held' c = held c ∧
      (∀ x ∈ L', x.target = c → x ∈ L ∨ x.src.isSome) ∧
      ∀ src, L'.count (.stale src c) = L.count (.stale src c))
    (hstale : ∀ src c, L'.count (.stale src c) ≤
      (((H.set p (op.1, b)) src).map fun o => o.2.refs.count c).getD 0) :
    GlobalCount (H.set p (op.1, b)) held' L' D :=
  h.setBody' hp b hbal (fun c hc hU1 => by
    obtain ⟨hb, hh, hs, hr⟩ := hU c hc hU1
    exact ⟨by rw [hb, hr p], hh, hs, fun src _ => hr src⟩) hstale

/-- The new references at `p` are at least the old ones. -/
theorem refsCount_set_ge {H : LeanHeap} {p : Nat} {op : Obj} (hp : H p = some op) {b : ObjBody}
    (hb : ∀ c, op.2.refs.count c ≤ b.refs.count c) (src c : Nat) :
    ((H src).map fun o => o.2.refs.count c).getD 0 ≤
      (((H.set p (op.1, b)) src).map fun o => o.2.refs.count c).getD 0 := by
  by_cases hs : src = p
  · subst hs; simp [LeanHeap.set, hp, hb c]
  · simp [LeanHeap.set, hs]

/-- An edge to `a`, an allocated object not being deleted, is written
into the object at `p` before its increment (`lean_copy_expand_array`
filling its fresh result from a shared source; `lean_mk_array` filling
its slots after the first, which takes the owned argument (`moveIn`),
before its `lean_inc_ref_n(v, n - 1)`): an `incPending` entry records
it, its increment not yet checked. An increment of an unread count
(persistent, or overflowed single-threaded) writes nothing and settles
it too (`GlobalCount.settleUnread`). The check settles it: passed,
by the atomic add (`GlobalCount.commitInc`); finding a frozen count, as a
`skippedInc` (`GlobalCount.skipInc`). -/
theorem GlobalCount.publish (h : GlobalCount H held L D) {p a : Nat} {op : Obj}
    (hp : H p = some op) (haD : a ∉ D) (ha : (H a).isSome) (b : ObjBody)
    (hb : ∀ c, b.refs.count c = op.2.refs.count c + if c = a then 1 else 0) :
    GlobalCount (H.set p (op.1, b)) held (.incPending a :: L) D := by
  refine h.setBody hp b (fun c => ?_) (fun c hc hU => ?_) (fun src c => ?_)
  · rw [hb c, ledgerAt_cons]; simp only [InFlight.target, InFlight.weight]
    by_cases hca : c = a
    · subst hca; simp; omega
    · simp [hca, Ne.symm hca]
  · have hca : c ≠ a := fun e => by
      subst e; rcases hc with hc | hc
      · exact haD hc
      · rw [hc] at ha; cases ha
    refine ⟨by simp [hb c, hca], rfl, fun x hx hxc => ?_, fun src => by rw [List.count_cons]; simp⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact absurd hxc (Ne.symm hca)
    · exact .inl hx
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
  refine h.setBody hp b (fun c => ?_) (fun c _ hU => ?_) (fun src c => ?_)
  · rw [hb c]
    by_cases hca : c = a
    · subst hca; simp; omega
    · simp [hca]
  · have hca : c ≠ a := fun e => by subst e; have := hU.1; omega
    exact ⟨by simp [hb c, hca], by simp [hca], fun x hx _ => .inl hx, fun _ => rfl⟩
  · exact Nat.le_trans (h.stale_le src c) (refsCount_set_ge hp (fun c => by rw [hb c]; omega) src c)

/-- An edge to `a` is removed from the object at `p` before its drop
(an overwritten field whose old value is then dropped): a `decPending`
entry records it. The removed edge is not one already `stale`. -/
theorem GlobalCount.unlink (h : GlobalCount H held L D) {p a : Nat} {op : Obj}
    (hp : H p = some op) (b : ObjBody)
    (hb : ∀ c, b.refs.count c + (if c = a then 1 else 0) = op.2.refs.count c)
    (hns : L.count (.stale p a) < op.2.refs.count a) :
    GlobalCount (H.set p (op.1, b)) held (.decPending a :: L) D := by
  refine h.setBody hp b (fun c => ?_) (fun c _ hU => ?_) (fun src c => ?_)
  · have := hb c; rw [ledgerAt_cons]; simp only [InFlight.target, InFlight.weight]
    by_cases hca : c = a
    · subst hca; simp at this ⊢; omega
    · simp [hca, Ne.symm hca] at this ⊢; omega
  · have hca : c ≠ a := fun e => by subst e; have := hU.2.2 p op hp; omega
    have := hb c; simp only [hca, ite_false, Nat.add_zero] at this
    refine ⟨this, rfl, fun x hx hxc => ?_, fun src => by rw [List.count_cons]; simp⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact absurd hxc (Ne.symm hca)
    · exact .inl hx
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

/-- A slot holding an edge to `a` whose drop is done (`stale`) is
cleared: the edge and its entry go together, with no second drop.
`lean_ctor_release` drops a child before clearing its slot, so the child
may already be freed. -/
theorem GlobalCount.unlinkStale {p a : Nat} (h : GlobalCount H held (.stale p a :: L) D) {op : Obj}
    (hp : H p = some op) (b : ObjBody)
    (hb : ∀ c, b.refs.count c + (if c = a then 1 else 0) = op.2.refs.count c) :
    GlobalCount (H.set p (op.1, b)) held L D := by
  have hst := h.stale_le
  refine h.setBody' hp b (fun c => ?_) (fun c _ _ => ?_) (fun src c => ?_)
  · have := hb c; rw [ledgerAt_cons]; simp only [InFlight.target, InFlight.weight]
    by_cases hca : a = c
    · subst hca; simp at this ⊢; omega
    · simp [hca, Ne.symm hca] at this ⊢; omega
  · refine ⟨?_, rfl, fun x hx _ => .inl (List.mem_cons_of_mem _ hx), fun src hsp => ?_⟩
    · have := hb c; rw [List.count_cons]
      by_cases hca : c = a
      · subst hca; simp at this ⊢; omega
      · simp [hca, Ne.symm hca] at this ⊢; omega
    · rw [List.count_cons]; simp [Ne.symm hsp]
  · have k := hst src c
    rw [List.count_cons] at k
    by_cases hs : src = p
    · subst hs
      simp only [hp, Option.map_some, Option.getD_some] at k
      simp only [LeanHeap.set, ite_true, Option.map_some, Option.getD_some]
      have := hb c
      by_cases hca : c = a
      · subst hca; simp at this k; omega
      · simp [hca, Ne.symm hca] at this k; omega
    · simp only [LeanHeap.set, hs, ite_false]
      simp [Ne.symm hs] at k; exact k

/-- A pointer to `a` is copied from the object at `src` into the object
at `p` without a count, `src` to be freed (`lean_copy_expand_array`'s
exclusive path moves the elements, then frees the old array): the edge
left in `src` becomes `stale`. -/
theorem GlobalCount.copyStale (h : GlobalCount H held L D) {p src a : Nat} {op os : Obj}
    (hp : H p = some op) (hsp : src ≠ p) (hs : H src = some os)
    (hlt : L.count (.stale src a) < os.2.refs.count a) (b : ObjBody)
    (hb : ∀ c, b.refs.count c = op.2.refs.count c + if c = a then 1 else 0) :
    GlobalCount (H.set p (op.1, b)) held (.stale src a :: L) D := by
  refine h.setBody hp b (fun c => ?_) (fun c _ hU => ?_) (fun s c => ?_)
  · rw [hb c, ledgerAt_cons]; simp only [InFlight.target, InFlight.weight]
    by_cases hca : c = a
    · subst hca; simp; omega
    · simp [hca, Ne.symm hca]
  · have hca : c ≠ a := fun e => by subst e; have := hU.2.2 src os hs; omega
    refine ⟨by simp [hb c, hca], rfl, fun x hx hxc => ?_, fun s => ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact absurd hxc (by simp [InFlight.target, Ne.symm hca])
      · exact .inl hx
    · rw [List.count_cons]; simp [Ne.symm hca]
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
its fields are then stored by `moveIn` or `publish`). The address may
be one a `stale` edge still points to (its old object freed by another
thread's deletion): such an edge is discounted by its entry. -/
theorem GlobalCount.alloc (h : GlobalCount H held L D) {p : Nat} (hp : H p = none) (o : Obj)
    (hrefs : o.2.refs = []) (hrc : rawCount o.1.rc = some 1) :
    GlobalCount (H.set p o) (fun c => held c + if c = p then 1 else 0) L D := by
  have hst := h.stale_le
  have hUp := h.unref (.inr hp)
  obtain ⟨S, hS, hc, hnd, hDl, hU0, -⟩ := h
  have hpD : p ∉ D := fun hm => by have := hDl p hm; rw [hp] at this; cases this
  have hbal := hUp.balance hS (fun src => hst src p)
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
  refine ⟨p :: S.erase p, hS', fun c o' n hc' hcD hn => ?_, hnd, fun c hcD => LeanHeap.set_live (hDl c hcD),
    fun c hcn => ?_, fun src c => ?_⟩
  · rw [he c]
    by_cases hcp : c = p
    · subst hcp
      simp only [LeanHeap.set, ite_true, Option.some.injEq] at hc'
      subst hc'; rw [hrc] at hn; cases hn
      simp only [ite_true]; push_cast; omega
    · simp only [LeanHeap.set, hcp, ite_false] at hc'
      simp only [hcp, ite_false, Nat.add_zero]; exact hc c o' n hc' hcD hn
  · have hcp : c ≠ p := fun e => by
      subst e; rcases hcn with hcD | hcn
      · exact hpD hcD
      · simp [LeanHeap.set] at hcn
    have hcn' : c ∈ D ∨ H c = none := hcn.imp id fun hn => by simpa [LeanHeap.set, hcp] using hn
    refine (hU0 c hcn').step (fun src => hst src c) (by simp [hcp]) (fun x hx _ => .inl hx)
      fun c' => ?_
    by_cases hc'p : c' = p
    · subst hc'p
      have := hst c' c; rw [hp] at this
      simp only [Option.map_none, Option.getD_none, Nat.le_zero] at this
      simp [LeanHeap.set, hrefs, hp, this]
    · simp [LeanHeap.set, hc'p]
  · by_cases hs : src = p
    · subst hs
      have := hst src c
      simp only [hp, Option.map_none, Option.getD_none] at this
      omega
    · simp only [LeanHeap.set, hs, ite_false]; exact hst src c

/-- A raw block a thread has filled becomes the object `o` at a raw count
of 1 (an allocation adopted once initialized): the thread gains the
reference to it and moves one of its references into each of `o`'s
slots. -/
theorem GlobalCount.adopt (h : GlobalCount H held L D) {p : Nat} (hp : H p = none) (o : Obj)
    (hrc : rawCount o.1.rc = some 1) (hle : ∀ q, o.2.refs.count q ≤ held q) :
    GlobalCount (H.set p o) (fun q => held q - o.2.refs.count q + single p q) L D := by
  have hnil : (ObjBody.ctor [] []).refs = [] := rfl
  have h₁ := h.alloc hp (o.1, .ctor [] []) rfl hrc
  have hp₁ : (H.set p (o.1, .ctor [] [])) p = some (o.1, .ctor [] []) := by simp [LeanHeap.set]
  have hst := h₁.stale_le
  have h₂ := h₁.setBody hp₁ o.2 (held' := fun q => held q - o.2.refs.count q + single p q) (L' := L)
    (fun c => ?_) (fun c _ hU => ?_) (fun src c => ?_)
  · have e : (H.set p (o.1, .ctor [] [])).set p ((o.1, ObjBody.ctor [] []).1, o.2) = H.set p o :=
      funext fun c => by simp only [LeanHeap.set]; split <;> rfl
    rw [e] at h₂; exact h₂
  · have := hle c
    simp only [single, hnil, List.count_nil]
    split <;> omega
  · have h0 := hU.1
    have := hle c
    simp only [single] at h0 ⊢
    split at h0
    · omega
    · refine ⟨by simp only [hnil, List.count_nil]; omega, by simp; omega,
        fun _ hx _ => .inl hx, fun _ => trivial⟩
  · by_cases hs : src = p
    · subst hs
      have := hst src c
      simp only [LeanHeap.set, ite_true, Option.map_some, Option.getD_some, hnil,
        List.count_nil, Nat.le_zero] at this
      omega
    · have := hst src c
      simpa only [LeanHeap.set, hs, ite_false] using this

/-- An object being deleted is freed once the drops of all its edges are
done (each is a `stale` entry, which goes with it). That the deletion
loop has finished each drop (`lean_del_core`'s `dec` returns before the
parent is freed) is a runtime ordering premise: `hst` says only that the
parent no longer owns the edges, and a drop still pending stays as its
`decPending` entry. `stale` entries
about it may stay: edges to it from objects whose own deletion is in
progress, which go with those objects. -/
theorem GlobalCount.free (h : GlobalCount H held L D) {p : Nat} (hpD : p ∈ D) {op : Obj}
    (hp : H p = some op) (hst : ∀ c, L.count (.stale p c) = op.2.refs.count c) :
    GlobalCount (H.erase p) held (L.filter fun x => x.src ≠ some p) (D.erase p) := by
  have hstl := h.stale_le
  obtain ⟨S, hS, hc, hnd, hDl, hU0, -⟩ := h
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
  have hmem : ∀ c, c ∈ D.erase p ↔ c ≠ p ∧ c ∈ D := fun c => hnd.mem_erase_iff
  have hcount : ∀ c' c, c' ≠ p → (L.filter fun x => x.src ≠ some p).count (.stale c' c) =
      L.count (.stale c' c) := fun c' c hc'p =>
    List.count_filter (by simp [InFlight.src, hc'p])
  have hcount0 : ∀ c, (L.filter fun x => x.src ≠ some p).count (.stale p c) = 0 := fun c =>
    List.count_eq_zero_of_not_mem fun hm => by simp [InFlight.src] at hm
  refine ⟨S.erase p, hS', fun c o' n hc' hcD hn => ?_, hnd.erase p, fun c hcD => ?_,
    fun c hcn => ?_, fun src c => ?_⟩
  · have hcp : c ≠ p := fun e => by subst e; simp [LeanHeap.erase] at hc'
    simp only [LeanHeap.erase, hcp, ite_false] at hc'
    have := hc c o' n hc' (fun hm => hcD ((hmem c).mpr ⟨hcp, hm⟩)) hn
    have := he c; rw [hl c]; omega
  · obtain ⟨hcp, hcD⟩ := (hmem c).mp hcD
    simp only [LeanHeap.erase, hcp, ite_false]; exact hDl c hcD
  · -- the freed object, and every other unreferenced one, stay unreferenced
    have hcn' : c ∈ D ∨ H c = none := by
      rcases hcn with hcD | hcn
      · exact .inl ((hmem c).mp hcD).2
      · by_cases hcp : c = p
        · exact .inl (hcp ▸ hpD)
        · simp only [LeanHeap.erase, hcp, ite_false] at hcn; exact .inr hcn
    refine (hU0 c hcn').step (fun src => hstl src c) rfl
      (fun x hx _ => .inl (List.mem_filter.mp hx).1) fun c' => ?_
    by_cases hc'p : c' = p
    · subst hc'p; rw [hcount0, hst c]; simp [LeanHeap.erase, hp]
    · rw [hcount c' c hc'p]; simp [LeanHeap.erase, hc'p]
  · by_cases hs : src = p
    · subst hs; rw [hcount0]; exact Nat.zero_le _
    · rw [hcount src c hs]
      simp only [LeanHeap.erase, hs, ite_false]; exact hstl src c

/-- `lean_dealloc` of an object at raw count 1 whose one reference the
freeing thread holds and whose edges are all `stale` (the exclusive
source of `lean_copy_expand_array`, after `copyStale` of each element):
the reference is consumed and the object freed in one step, with its
`stale` entries. It is `release`, `commitDec_final` and `free` composed. -/
theorem GlobalCount.freeDirect (h : GlobalCount H held L D) {p : Nat} {op : Obj}
    (hp : H p = some op) (hrc : op.1.rc = 1) (hheld : held p = 1)
    (hs : ∀ x ∈ L, x.target = p → x.src.isSome)
    (hst : ∀ c, L.count (.stale p c) = op.2.refs.count c) :
    GlobalCount (H.erase p) (fun c => held c - if c = p then 1 else 0)
      (L.filter fun x => x.src ≠ some p) D := by
  have hm : rawCount op.1.rc = some 1 := by rw [hrc]; decide
  have h₁ := h.release (a := p) (by omega) (.decPending p) (.inl rfl)
  have h₂ := h₁.commitDec_final hp hm (by simp [hheld]) hs op.1.rc
  rw [LeanHeap.setRc_self hp] at h₂
  have h₃ := h₂.free (p := p) List.mem_cons_self hp hst
  have e : (p :: D).erase p = D := by simp
  rwa [e] at h₃

/-- A write to the whole header of an object being deleted, its body
kept (the worklist's `set_next` overwrites `m_rc` and `m_cs_sz`). -/
theorem GlobalCount.setHdr_deleting (h : GlobalCount H held L D) {a : Nat} (haD : a ∈ D)
    {o : Obj} (ho : H a = some o) (hdr : ObjHdr) :
    GlobalCount (H.set a (hdr, o.2)) held L D := by
  have hst := h.stale_le
  obtain ⟨S, hS, hc, hnd, hDl, hU0, -⟩ := h
  have hrefs : ∀ c, ((H.set a (hdr, o.2)) c).map (fun o => o.2.refs) = (H c).map fun o => o.2.refs :=
    fun c => by
      by_cases hca : c = a
      · subst hca; simp [LeanHeap.set, ho]
      · simp [LeanHeap.set, hca]
  have hcount : ∀ c d, (((H.set a (hdr, o.2)) c).map fun o => o.2.refs.count d).getD 0 =
      ((H c).map fun o => o.2.refs.count d).getD 0 := fun c d => by
    by_cases hca : c = a
    · subst hca; simp [LeanHeap.set, ho]
    · simp [LeanHeap.set, hca]
  refine ⟨S, hS.set (hS.2 a (by simp [ho])) _, fun c o' n hc' hcD hn => ?_, hnd,
    fun c hcD => LeanHeap.set_live (hDl c hcD), fun c hcn => ?_, fun src c => ?_⟩
  · have hca : c ≠ a := fun e => hcD (e ▸ haD)
    simp only [LeanHeap.set, hca, ite_false] at hc'
    rw [edgesFrom_congr (fun b _ => hrefs b)]; exact hc c o' n hc' hcD hn
  · have hcn' : c ∈ D ∨ H c = none := hcn.imp id fun hn => by
      have hcp : c ≠ a := fun e => by subst e; simp [LeanHeap.set] at hn
      simpa [LeanHeap.set, hcp] using hn
    exact (hU0 c hcn').step (fun src => hst src c) rfl (fun x hx _ => .inl hx)
      fun c' => by rw [hcount]
  · rw [hcount]; exact hst src c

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
one step, by a thread holding the dropped reference, when no entry is
about a freed object but `stale` edges from survivors, and none
discounts an edge of a freed object: the dropped reference is gone, the freed objects go, and each drop the loop skips at a sticky
or frozen survivor's count is a `skippedDrop` entry. Nothing being
deleted elsewhere is freed. -/
theorem GlobalCount.deletion (h : GlobalCount H held L D) {a : Nat} {F : List Nat} {H' : LeanHeap}
    (hD : Deletion H a F H') (hheld : 1 ≤ held a)
    (hLF : ∀ x ∈ L, (x.target ∈ F → x.src.isSome) ∧ ∀ c ∈ F, x.src ≠ some c) :
    (∀ c ∈ D, c ∉ F) ∧ ∃ L₂, (∀ x ∈ L₂, ∃ c oc, x = .skippedDrop c ∧ c ∉ F ∧ H c = some oc ∧
        (rawCount oc.1.rc).isSome ∧ (rcKind oc.1.rc).logical = none) ∧
      (∀ c oc, H c = some oc → ledgerAt L₂ c =
        if c ∉ F ∧ (rawCount oc.1.rc).isSome ∧ (rcKind oc.1.rc).logical = none then
          (edgesFrom H F c : Int) else 0) ∧
      GlobalCount H' (fun c => held c - single a c) (L ++ L₂) D := by
  obtain ⟨S, hS, hc, hnd, hDc, hU0, hst⟩ := h
  have haF := hD.root_mem
  -- a freed object has no edge to an unreferenced one
  have hUF : ∀ c, Unreferenced H held L c → edgesFrom H F c = 0 := fun c hU => by
    rcases Nat.eq_zero_or_pos (edgesFrom H F c) with h0 | h0
    · exact h0
    · obtain ⟨b, hb, ob, hob, hr⟩ := edgesFrom_pos h0
      have h1 := List.count_pos_iff.mpr hr
      rw [hU.2.2 b ob hob] at h1
      exact absurd rfl ((hLF _ (List.count_pos_iff.mp h1)).2 b hb)
  -- so an unreferenced object is not freed
  have hUnF : ∀ c, Unreferenced H held L c → c ∉ F := fun c hU hcF => by
    obtain ⟨o, n, ho, hn, hle⟩ := hD.count_le hcF
    have hpos : 0 < n := by rcases rcKind_logical_iff.mp hn with h | h <;> omega
    have hca : c ≠ a := fun e => by have := hU.1; subst e; omega
    rw [hUF c hU, single_ne hca] at hle; omega
  have hDF : ∀ c ∈ D, c ∉ F := fun c hcD => hUnF c (hU0 c (.inl hcD))
  refine ⟨hDF, ?_⟩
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
  -- an object of `H'` is a survivor, with its references
  have hsurv : ∀ c oc', H' c = some oc' → c ∉ F ∧ ∃ oc, H c = some oc ∧ oc'.2 = oc.2 := by
    intro c oc' hc'
    have hcF : c ∉ F := fun hf => by rw [hD.freed c hf] at hc'; cases hc'
    cases hH : H c with
    | none => rw [hD.absent c hH] at hc'; cases hc'
    | some oc =>
      obtain ⟨rc', -, h'⟩ := hD.survivors c oc hH hcF
      rw [hc'] at h'; cases h'
      exact ⟨hcF, oc, rfl, rfl⟩
  -- the skipped drops
  let f : Nat → List InFlight := fun c => match H c with
    | some oc => if c ∉ F ∧ (rawCount oc.1.rc).isSome ∧ (rcKind oc.1.rc).logical = none then
        List.replicate (edgesFrom H F c) (.skippedDrop c) else []
    | none => []
  have hf : ∀ d, ∀ x ∈ f d, x = .skippedDrop d ∧ d ∉ F ∧ 0 < edgesFrom H F d := fun d x hx => by
    simp only [f] at hx
    split at hx
    · split at hx
      · next hcond =>
        refine ⟨List.eq_of_mem_replicate hx, hcond.1, ?_⟩
        rcases Nat.eq_zero_or_pos (edgesFrom H F d) with h0 | h0
        · rw [h0] at hx; cases hx
        · exact h0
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
  have hfo : ∀ d, ∀ x ∈ f d, ∃ oc, H d = some oc ∧ d ∉ F ∧ (rawCount oc.1.rc).isSome ∧
      (rcKind oc.1.rc).logical = none := fun d x hx => by
    simp only [f] at hx
    split at hx
    · next oc hoc =>
      split at hx
      · next hcond => exact ⟨oc, hoc, hcond⟩
      · cases hx
    · cases hx
  have hL2t : ∀ x ∈ S.flatMap f, ∃ d, x = .skippedDrop d ∧ d ∉ F ∧ 0 < edgesFrom H F d :=
    fun x hx => by
      obtain ⟨d, -, hx⟩ := List.mem_flatMap.mp hx
      exact ⟨d, hf d x hx⟩
  have hL2s : ∀ src c, (S.flatMap f).count (.stale src c) = 0 := fun src c =>
    List.count_eq_zero_of_not_mem fun hm => by
      obtain ⟨d, h1, -⟩ := hL2t _ hm; cases h1
  have hsa : ∀ c, c ∉ F → held c - single a c = held c := fun c hcF => by
    simp [single_ne fun (e : c = a) => hcF (by rw [e]; exact haF)]
  refine ⟨S.flatMap f, fun x hx => ?_, hL2, R, hR', fun c o' n hc' hcD hn => ?_, hnd,
    fun c hcD => ?_, fun c hcn => ?_, fun src c => ?_⟩
  · obtain ⟨d, -, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨oc, hoc, hdF, h1, h2⟩ := hfo d x hx
    exact ⟨d, oc, (hf d x hx).1, hdF, hoc, h1, h2⟩
  · -- a survivor
    obtain ⟨hcF, oc, hoc, -⟩ := hsurv c o' hc'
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
  · -- an object being deleted elsewhere is still allocated
    have hcF := hDF c hcD
    have hl := hDc c hcD
    cases hH : H c with
    | none => rw [hH] at hl; cases hl
    | some oc =>
      obtain ⟨rc', -, h'⟩ := hD.survivors c oc hH hcF
      simp [h']
  · -- the unreferenced objects of `H'`
    -- the third clause, from the survivors' references in `H`
    have key : ∀ (hheld0 : held c - single a c = 0) (hnot : ∀ x ∈ L, x.target = c → x.src.isSome)
        (hFc : c ∉ F → edgesFrom H F c = 0)
        (hrefs : ∀ c' oc, H c' = some oc → c' ∉ F → oc.2.refs.count c = L.count (.stale c' c)),
        Unreferenced H' (fun c => held c - single a c) (L ++ S.flatMap f) c := by
      intro hheld0 hnot hFc hrefs
      refine ⟨hheld0, fun x hx hxc => ?_, fun c' oc' hc' => ?_⟩
      · rcases List.mem_append.mp hx with hx | hx
        · exact hnot x hx hxc
        · obtain ⟨d, rfl, hdF, hd⟩ := hL2t x hx
          simp only [InFlight.target] at hxc; subst hxc
          rw [hFc hdF] at hd; cases hd
      · obtain ⟨hc'F, oc, hoc, he⟩ := hsurv c' oc' hc'
        rw [List.count_append, hL2s, Nat.add_zero, he]
        exact hrefs c' oc hoc hc'F
    by_cases hcD : c ∈ D ∨ H c = none
    · -- unreferenced before: not freed, and nothing about it changes
      have hU := hU0 c hcD
      have hcF := hUnF c hU
      refine key (by rw [hsa c hcF]; exact hU.1) hU.2.1 (fun _ => hUF c hU)
        (fun c' oc hoc _ => hU.2.2 c' oc hoc)
    · -- a freed object
      have hcF : c ∈ F := by
        rcases hcn with hcn | hcn
        · exact absurd (.inl hcn) hcD
        · refine Classical.byContradiction fun hcF => ?_
          cases hH : H c with
          | none => exact hcD (.inr hH)
          | some oc =>
            obtain ⟨rc', -, h'⟩ := hD.survivors c oc hH hcF
            rw [h'] at hcn; cases hcn
      obtain ⟨o, n, ho, hn, hle⟩ := hD.count_le hcF
      have hcD' : c ∉ D := fun hm => hDF c hm hcF
      have h1 := hc c o n ho hcD' (rawCount_of_logical hn)
      have h2 := hE c
      -- its entries are `stale` edges from survivors
      have hRs : ∀ x ∈ L, x.target = c → ∃ c' ∈ R, x = .stale c' c := fun x hx hxc => by
        obtain ⟨c', rfl⟩ := InFlight.eq_stale hxc ((hLF x hx).1 (hxc ▸ hcF))
        refine ⟨c', ?_, rfl⟩
        have hc'F : c' ∉ F := fun hm => (hLF _ hx).2 c' hm rfl
        have k1 := List.count_pos_iff.mpr hx
        have k2 := hst c' c
        cases hH : H c' with
        | none => rw [hH] at k2; simp only [Option.map_none, Option.getD_none] at k2; omega
        | some oc' =>
          simp only [R, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
            decide_eq_false_iff_not]
          exact ⟨hS.2 c' (by simp [hH]), by simp [hH], hc'F⟩
      have hl : ledgerAt L c + (((R.map fun b => L.count (.stale b c)).sum : Nat) : Int) = 0 :=
        ledgerAt_stale (hS.1.filter _) hRs
      have hle' : ∀ b ∈ R, L.count (.stale b c) ≤ ((H b).map fun o => o.2.refs.count c).getD 0 :=
        fun b _ => hst b c
      have hsum := sum_map_le hle'
      have hER' : edgesFrom H R c =
          (R.map fun b => ((H b).map fun o => o.2.refs.count c).getD 0).sum := rfl
      have hsa1 : single a c ≤ 1 := by simp only [single]; split <;> omega
      have hca : c = a → 1 ≤ held c := fun e => e ▸ hheld
      have hR0 : (edgesFrom H R c : Int) - ((R.map fun b => L.count (.stale b c)).sum : Nat) +
          held c ≤ single a c := by omega
      have hfin : held c - single a c = 0 ∧
          edgesFrom H R c = (R.map fun b => L.count (.stale b c)).sum := by
        by_cases e : c = a
        · subst e; simp only [single_self] at hR0 ⊢; omega
        · rw [single_ne e] at hR0 ⊢; omega
      refine key hfin.1 (fun x hx hxc => (hLF x hx).1 (hxc ▸ hcF)) (fun h => absurd hcF h)
        (fun c' oc hoc hc'F => ?_)
      have hc'R : c' ∈ R := by
        simp only [R, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
          decide_eq_false_iff_not]
        exact ⟨hS.2 c' (by simp [hoc]), by simp [hoc], hc'F⟩
      have := eq_of_sum_map_le hle' (by rw [← hER', hfin.2]; exact Nat.le_refl _) c' hc'R
      simp only [hoc, Option.map_some, Option.getD_some] at this
      exact this.symm
  · -- the stale entries are those of `L`, none from a freed object
    rw [List.count_append, hL2s, Nat.add_zero]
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
    (ha : 1 ≤ held a) {rc' : Int} (hdec : decRef o.1.rc = some rc') :
    ∃ L₂, L₂ = (if (rawCount o.1.rc).isSome ∧ rc' = o.1.rc then [.skippedDrop a] else []) ∧
      (∀ x ∈ L₂, x = .skippedDrop a) ∧
      GlobalCount (H.setRc a rc') (fun c => held c - single a c) (L ++ L₂) D := by
  have haD := (h.held_live ha).1
  have hd1 : decN o.1.rc 1 = some rc' := by rw [decN_one]; exact hdec
  let L₂ : List InFlight := if (rawCount o.1.rc).isSome ∧ rc' = o.1.rc then [.skippedDrop a] else []
  have hL₂ : ∀ x ∈ L₂, x = .skippedDrop a := fun x hx => by
    simp only [L₂] at hx; split at hx
    · simpa using hx
    · cases hx
  refine ⟨L₂, rfl, hL₂, h.setRc ho rc' (fun c hca => ⟨?_, ?_⟩) (fun _ m' hm' => ?_)
    (fun c _ hU => ?_) (fun src c => ?_)⟩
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
  · have hca : c ≠ a := fun e => by subst e; have := hU.1; omega
    exact hU.append_ne (fun x hx => by rw [hL₂ x hx]; exact Ne.symm hca) (by simp [single_ne hca])
  · rw [List.count_append, List.count_eq_zero_of_not_mem (l := L₂) (fun hm => by
      have := hL₂ _ hm; cases this), Nat.add_zero]
    exact Nat.le_refl _

/-! ## A deletion's steps, one at a time -/

/-- An owning edge from `p` to `c` hands its reference to the thread
holding `p` (a deletion's node, whose references are the deleting
thread's to drop): the edge becomes `stale`, and the thread holds one
more reference to `c`. -/
theorem GlobalCount.handEdge (h : GlobalCount H held L D) {p c : Nat} {op : Obj}
    (hp : H p = some op) (hlt : L.count (.stale p c) < op.2.refs.count c) :
    GlobalCount H (fun d => held d + single c d) (L ++ [.stale p c]) D := by
  have hst := h.stale_le
  refine h.ledger (fun d => ?_) (fun d _ hU => ?_) (fun src d => ?_)
  · rw [ledgerAt_append, ledgerAt_cons, ledgerAt_nil]
    by_cases hcd : d = c
    · subst hcd; simp [InFlight.target, InFlight.weight]; omega
    · simp [InFlight.target, single_ne hcd, Ne.symm hcd]
  · have hcd : d ≠ c := fun e => by
      subst e; have := hU.2.2 p op hp; omega
    exact hU.append_ne (fun x hx => by
      simp only [List.mem_singleton] at hx; subst hx; exact fun e => hcd e.symm)
      (by simp [single_ne hcd])
  · rw [List.count_append, List.count_singleton]
    by_cases he : p = src ∧ c = d
    · obtain ⟨rfl, rfl⟩ := he
      simp only [beq_self_eq_true, ite_true, hp, Option.map_some, Option.getD_some]; omega
    · have hne : (InFlight.stale p c == InFlight.stale src d) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq, InFlight.stale.injEq]; exact he
      rw [hne]; simp only [Bool.false_eq_true, ite_false, Nat.add_zero]; exact hst src d

/-- A thread's drop of the last reference to `a`, every other entry
about it `stale`, at a raw count of 1: `a` is being deleted from now on,
its count unread (`release` and `commitDec_final`). -/
theorem GlobalCount.startDeletion (h : GlobalCount H held L D) {a : Nat} {o : Obj}
    (ho : H a = some o) (hm : rawCount o.1.rc = some 1) (h1 : held a = 1)
    (hs : ∀ x ∈ L, x.target = a → x.src.isSome) :
    GlobalCount H (fun c => held c - single a c) L (a :: D) := by
  have h' := (h.release (a := a) (by omega) _ (.inl rfl)).commitDec_final ho hm
    (by simp [h1]) hs o.1.rc
  rwa [LeanHeap.setRc_self ho] at h'

/-- The deletion loop's drop of its node `p`'s edge to `c` that leaves
`c` alive (`DecRefLive`'s count): the edge becomes `stale`, a skip a
`skippedDrop` entry. -/
theorem GlobalCount.dropEdgeLive (h : GlobalCount H held L D) {p c : Nat} {op oc : Obj}
    (hp : H p = some op) (hlt : L.count (.stale p c) < op.2.refs.count c) (hc : H c = some oc)
    {rc' : Int} (hdec : decRef oc.1.rc = some rc') :
    GlobalCount (H.setRc c rc') held (L ++ .stale p c ::
      (if (rawCount oc.1.rc).isSome ∧ rc' = oc.1.rc then [.skippedDrop c] else [])) D := by
  obtain ⟨L₂, rfl, -, hG⟩ := (h.handEdge hp hlt).dropLive hc (by simp) hdec
  have e : (fun d => held d + single c d - single c d) = held := funext fun d => by omega
  rw [e, List.append_assoc] at hG
  exact hG

/-- The deletion loop's drop of its node `p`'s edge to `c` that
exhausts `c` (its raw count 1, no thread holding it, every other entry
about it `stale`): the edge becomes `stale`, and `c` is being deleted. -/
theorem GlobalCount.dropEdgeFinal (h : GlobalCount H held L D) {p c : Nat} {op oc : Obj}
    (hp : H p = some op) (hlt : L.count (.stale p c) < op.2.refs.count c) (hc : H c = some oc)
    (hm : rawCount oc.1.rc = some 1) (h0 : held c = 0)
    (hs : ∀ x ∈ L, x.target = c → x.src.isSome) :
    GlobalCount H held (L ++ [.stale p c]) (c :: D) := by
  have h' := (h.handEdge hp hlt).startDeletion hc hm (by simp [h0])
    (fun x hx hxt => by
      rcases List.mem_append.mp hx with hx | hx
      · exact hs x hx hxt
      · simp only [List.mem_singleton] at hx; subst hx; rfl)
  have e : (fun d => held d + single c d - single c d) = held := funext fun d => by omega
  rwa [e] at h'

end Drops

/-! ## The sequential contracts as steps -/

section Contracts

variable {held : Nat → Nat} {L : List InFlight} {D : List Nat} {V V' : AllocView}
  {rd rd' : ByteReader}

/-- `lean_inc_ref_n` (`IncRefN`) on an object not being deleted, with
the sequential check outcomes `IncRefN` describes (`GlobalCount.inc`), by a thread
acquiring `n` references; its skipped increments are `skippedInc`
entries. Only the target's count is required in range: the other
headers may be the deletion worklist's. -/
theorem GlobalInv.incRefN (h : GlobalInv V held L D) {a n : Nat} (haD : a ∉ D)
    (hr : ∀ o, V.heap a = some o → RcRange o.1.rc)
    (hi : IncRefN a n V rd (.ok (V', rd'))) :
    ∃ o, V.heap a = some o ∧ GlobalInv V' (fun c => held c + if c = a then n else 0)
      (L ++ List.replicate (incSkipped o.1.rc n) (.skippedInc a)) D := by
  obtain ⟨o, ho, rfl, -, -⟩ := hi
  exact ⟨o, ho, h.1.inc ho haD (hr o ho) n, h.2⟩

/-- `lean_inc` (`Inc`) of an object pointer not being deleted. -/
theorem GlobalInv.inc (h : GlobalInv V held L D) {w : Nat} (hw : ¬ IsScalar w)
    (hwD : w ∉ D) (hr : ∀ o, V.heap w = some o → RcRange o.1.rc)
    (hi : Inc w V rd (.ok (V', rd'))) :
    ∃ o, V.heap w = some o ∧ GlobalInv V' (fun c => held c + if c = w then 1 else 0)
      (L ++ List.replicate (incSkipped o.1.rc 1) (.skippedInc w)) D := by
  simp only [Inc, hw, ite_false] at hi
  exact h.incRefN hwD hr hi

/-- `GlobalCount.commitDec_final` on a view: the object entering
deletion must have its allocation record. -/
theorem GlobalInv.commitDec_final {a : Nat} (h : GlobalInv V held (.decPending a :: L) D)
    {o : Obj} (ho : V.heap a = some o) (hm : rawCount o.1.rc = some 1) (h0 : held a = 0)
    (hs : ∀ x ∈ L, x.target = a → x.src.isSome) (r : Int) (hb : ∃ n, (a, n) ∈ V.blocks) :
    GlobalInv { V with heap := V.heap.setRc a r } held L (a :: D) :=
  ⟨h.1.commitDec_final ho hm h0 hs r, fun c hc => by
    rcases List.mem_cons.mp hc with rfl | hc
    · exact hb
    · exact h.2 c hc⟩

/-- `lean_dec_ref` of a live object whose count does not reach zero
(`DecRefLive`), by a thread holding the dropped reference. -/
theorem GlobalInv.decRefLive (h : GlobalInv V held L D) {a : Nat} (ha : 1 ≤ held a)
    (hd : DecRefLive a V rd (.ok (V', rd'))) :
    ∃ o rc', V.heap a = some o ∧ decRef o.1.rc = some rc' ∧
      GlobalInv V' (fun c => held c - single a c)
        (L ++ if (rawCount o.1.rc).isSome ∧ rc' = o.1.rc then [.skippedDrop a] else []) D := by
  obtain ⟨o, rc', ho, hdec, o₀, h₀, rfl, -, -⟩ := hd
  rw [ho] at h₀; cases h₀
  obtain ⟨L₂, rfl, -, hG⟩ := h.1.dropLive ho ha hdec
  exact ⟨o, rc', ho, hdec, hG, h.2⟩

/-- `lean_dec_ref` (`DecRef`, the drop contract, its deletion included),
by a thread holding the dropped reference, when every ledger entry about
an object the deletion frees is a `stale` edge from a survivor, and none
discounts an edge of a freed object: the dropped
reference is gone, and every drop skipped at a sticky or frozen count is
a `skippedDrop` entry. -/
theorem GlobalInv.decRef (h : GlobalInv V held L D) {a : Nat} (ha : 1 ≤ held a)
    (hL : ∀ F H', Deletion V.heap a F H' → ∀ x ∈ L,
      (x.target ∈ F → x.src.isSome) ∧ ∀ c ∈ F, x.src ≠ some c)
    (hd : DecRef a V rd (.ok (V', rd'))) :
    ∃ L₂, (∀ x ∈ L₂, ∃ c oc, x = .skippedDrop c ∧ V.heap c = some oc ∧
        (rawCount oc.1.rc).isSome) ∧
      GlobalInv V' (fun c => held c - single a c) (L ++ L₂) D := by
  obtain ⟨o, ho, hm⟩ := hd
  split at hm
  · next rc' hdec =>
    obtain ⟨L₂, hL₂e, hL₂, hG⟩ := h.1.dropLive ho ha hdec
    refine ⟨L₂, fun x hx => ⟨a, o, hL₂ x hx, ho, ?_⟩, ?_⟩
    · subst hL₂e; split at hx
      · next hy => exact hy.1
      · cases hx
    split at hm
    · next he =>
      obtain ⟨rfl, rfl⟩ := hm
      rw [he, LeanHeap.setRc_self ho] at hG
      exact ⟨hG, h.2⟩
    · obtain ⟨o₀, h₀, rfl, -, -⟩ := hm
      rw [ho] at h₀; cases h₀
      exact ⟨hG, h.2⟩
  · obtain ⟨F, H', hDel, rfl, -⟩ := hm
    obtain ⟨hDF, L₂, hL₂, -, hG⟩ := h.1.deletion hDel ha (hL F H' hDel)
    refine ⟨L₂, fun x hx => ?_, hG, fun c hc => ?_⟩
    · obtain ⟨c, oc, h1, -, h2, h3, -⟩ := hL₂ x hx
      exact ⟨c, oc, h1, h2, h3⟩
    obtain ⟨n, hn⟩ := h.2 c hc
    exact ⟨n, List.mem_filter.mpr ⟨hn, by simp [hDF c hc]⟩⟩

/-- `lean_dec_ref_cold` called directly (`DecRefCold`), in its domain
(the root single-threaded at 1, or negative). -/
theorem GlobalInv.decRefCold (h : GlobalInv V held L D) {a : Nat} (ha : 1 ≤ held a)
    (hL : ∀ F H', Deletion V.heap a F H' → ∀ x ∈ L,
      (x.target ∈ F → x.src.isSome) ∧ ∀ c ∈ F, x.src ≠ some c)
    (hroot : ∀ o, V.heap a = some o → o.1.rc = 1 ∨ o.1.rc < 0)
    (hd : DecRefCold a V rd (.ok (V', rd'))) :
    ∃ L₂, (∀ x ∈ L₂, ∃ c oc, x = .skippedDrop c ∧ V.heap c = some oc ∧
        (rawCount oc.1.rc).isSome) ∧
      GlobalInv V' (fun c => held c - single a c) (L ++ L₂) D :=
  h.decRef ha hL (DecRefCold.toDecRef hroot hd)

end Contracts

end LeanObjectModel
