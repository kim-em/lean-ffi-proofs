/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.ArrayGlobal
public import LeanObjectModel.Mark
public import LeanObjectModel.RelyRC
public import LeanObjectModel.RelySkips

/-!
# The runtime's RC primitives as interference, and calls among them (milestone 5)

`Interference.lean` states what a call may assume of other threads
(`Rely`), `GlobalInv.lean` the invariant the runtime keeps, and
`RelyRC.lean` the atomic commits of other threads' counts as `Rely`
steps. This file links `Rely` to the runtime's own contracts through an
ownership discipline, and uses it with the global invariant in theorems
about a call.

**The runtime's steps.** Each modelled RC primitive, as a whole step
(its sequential contract, in its domain over the global invariant), is a
`Prim`: `lean_inc_ref_n`, the drops (`DecRefLive`, `DecRef` with its
deletion, `DecRefCold`), the frees (`FreeObject`, `MiFree` of an
object), the three copies and the three `ensure_exclusive` functions;
the marking helpers are `EnvMark`; another thread's writes of a shared
object's slots (an `IO.Ref`'s, a thunk's, a task's) are
`EnvStep.write`.
- Each keeps the global invariant: `Prim.envPrim` gives, from a state of
  the invariant, the state after it with the ledger the step lemma
  proves exists (`GlobalInv.incRefN`, `DropPreGlobal.decRef`,
  `FreeObjectPreGlobal.freeObject`, the copies' `.copy`, ...), the
  thread's consumed references gone and its produced ones added
  (`EnvPrim`); `EnvMark.inv` for the markings
  (`GlobalInv.markMt`, in its full domain, sticky resets included, its
  ledger after it the one before with the resets' corrections,
  `markResetLedger`, exact up to order, `EnvMark.ledger_perm`;
  `GlobalInv.markPersistent`).
- Its heap move is an `RCMove` (`Prim.rcMove`): survivors keep
  everything but their counts, a multi-threaded count stays
  multi-threaded and is never raised from `LEAN_RC_STICKY_DROP` or below
  (`MtMove`), a persistent one is untouched, and only a copy's fresh
  result appears. Its ledger is a `LedgerStep` (`Prim.ledger`, from the
  ledger's shape alone): skips appended, or a freed object's `stale`
  entries gone; no transfer begins or ends. A marking's is one too
  (`EnvMark.ledger`), with corrections of the objects it marks alone.

**The ownership discipline.** `Discipline Q hf s` (trusted) is an
invariant of a call's run, relative to the caller's protected objects
`Q` and the caller's other references `hf`: the global invariant; the
references partitioned by thread, and on the objects of `Q` the caller
holds the call's and the caller's committed, every pending increment
another thread's; every object of `Q` allocated and off the deletion
worklist; skipped increments of `Q`, and corrections that undercount
it (`lean_mark_mt`'s resets), only at untracked counts; every
multi-threaded object of `Q` retained by the caller's references through
owning edges (`Retained`, `OwnedReach`: edges that are not all `stale`;
the roots and the objects on the way need not be in `Q`); and every
single-threaded object of `Q` beyond the other threads' reach
(`Accessible`: from what they hold, or from a persistent object); and
every `stale` entry's source, over the whole heap, being deleted, or
in a private region of other threads' single-threaded objects
(`PrivateRegion`, closed under owning-edge parents), in the middle of
an operation on it (`staleSource`: so no `stale` source is reached
through what the call holds, or a persistent object off the deletion
list). Each modelled step keeps it, given the steps' rules
(`OwnStep.discipline`, `OtherStep.discipline`, through
`Discipline.step`), and is then a `Rely` step on `Q`:
- nothing in `Q` is freed: what the caller retains survives
  (`Retained.step`): a root keeps the caller's reference, a parent its
  body and its owning edge (the ledger only appends skips, or drops the
  `stale` entries of an object freed), so the global invariant's clause
  that an address without an object is `Unreferenced` rules its child's
  free out;
- a multi-threaded count raised by a drop still covers the caller's
  references: it is tracked (`MtMove`), so no increment of it is
  skipped and no correction undercounts it, and the global count equation, with the committed
  references and `staleTo_le`, bounds it below by `mine + hf`;
- a single-threaded object of `Q` is unchanged: the call's own steps
  are asked not to change one, and another thread's step changes only
  what it can reach, which excludes it;
- a `stale` source keeps its status: no step adds a `stale` entry (a
  `LedgerStep` appends skips and corrections, or drops a freed object's
  entries), the deletion list is kept, the call's own steps change and acquire only what
  the call reaches, which excludes a private region, and another
  thread's steps leave alone the objects from which a source is reached
  through owning edges, unless they free the source; those objects are
  the source's region after the step, the count equation at each
  leaving room for no new owning edge into it
  (`GlobalCount.owners_step`).
No step relation asks anything of the state after it about `Q`'s
protection. The rules are the ownership discipline's, about the step
itself: another thread consumes none of the call's or the caller's
references, nor a pending one of an object of `Q` the caller holds
(`OtherStep`), changes and acquires only what it can reach, stores
only references to what it can reach (a persistent object included),
and leaves a `stale` source outside the deletion list alone unless it
frees it (its count kept, no reference to it consumed or produced: its
holder is in the middle of an operation on it, whose remaining steps do
not progress during the call in this model, its free aside); a marking marks
nothing in `Q` (its quiescence); a slot write writes no object of `Q`
and none the caller retains (`EnvStep.write`); the call's own steps consume only its
references, change no single-threaded object of `Q`, and change or
acquire only what the call reaches (`CallAccessible`). That every
primitive records skipped increments only at untracked counts
(`SkipsUntracked`) is not a rule but a theorem (`Prim.skipsUntracked`),
derived from the exact skip ledgers `Prim` carries (`RelySkips.lean`):
`lean_inc_ref_n` skips only when it leaves the count at
`LEAN_RC_STICKY_DROP` or below, and the array copy's skipped increments
leave the element there, which the final drop does not raise.

Excluded, as `Rely` excludes them (`Interference.lean`): another
thread's writes of the slots of an object of `Q`, or of one the caller
retains (`Retained`: reached from the caller's references through owning
edges), such as an `IO.Ref` shared with the caller whose contents the
caller protects; a call that shares such an object with other threads is
outside this. Every other slot write by another thread, to an object it
reaches, by its kind's lifecycle (`SlotWrite`: a ref's slot, a thunk's
claim and value) and publishing only shared objects into shared ones, is
an `EnvStep.write`, whose global invariant is derived. Also excluded:
runs with a pending task. Its null `m_value` is not represented (a
task's slot is a mandatory edge, so a state of the global invariant has
no pending task), and its completion (`resolve_core`), by a worker that
reaches it through the scheduler's queue without a reference, is no
step here; were it one, it would need, as a slot write does, the task
outside `Q` and not retained by the caller, but would replace the access
rule by the scheduler's.

What stays assumed: `EnvStep.assumed`, other threads' writes that are
not RC primitives to objects they hold exclusively (a constructor's
fields set, an in-place update after `ensure_exclusive`), and their
allocation and initialisation of their own objects, trusted to keep the
global invariant and to change the holdings by that thread's own
references (that it leaves `Q` alone follows from the discipline); the
discipline at the call's entry; that every step another thread takes is
an `EnvStep` obeying `OtherStep`'s rules (the trusted coverage claim of
`RelyRC.lean` and the trust table's interference row: that compiled
code obeys them is milestone 10's); and the quiescence of a marking.
The other threads are pooled, not indexed: an `OtherStep` may act for
several at once. That over-approximates them, which a rely condition
may: each one thread's step, from what it holds and reaches, is an
`OtherStep` (`Accessible.of_thread`, `GlobalExclusive.accessible`), and
the discipline separates only the call and its caller from the rest.

**Calls among other threads.** A call's run (`GRun`) interleaves its own
steps (`OwnStep`) with other threads' (`OtherStep`). `GRun.call`: from a
state of the discipline, the discipline (and so the global invariant)
holds at the end; the call's references at the end are those at entry
plus what its own steps produced less what they consumed
(`s'.mine q + c q = s.mine q + p q`), whatever the other threads
acquired and released, and still among the threads' with the caller's;
and on the caller's protected objects the whole run is a `Rely` step,
the relaxed frame condition. `GRun.valueAt`: a value whose footprint the
caller protects is read at the end, by a safely published reader
(`SafelyPublished`), as it was at entry. That reader is the reading
thread's, supplied with its publication premise: the run's own bytes
(`GState.rd`) are those the primitives' contracts are stated on, and are
not claimed to be what the reading thread sees. `GRun.once`,
`GRun.primCall`, `GRun.dropCall` and `GRun.copySarrayCall`: a
single-primitive call, with other threads' steps before and after its
primitive.

**What the call's primitives reach.** `OwnStep`'s access clause is
derived for every primitive (`Prim.reach`, `Prim.callAccessible`),
proved in the state the step starts from, after any interference: what
a primitive changes, and what it produces references to, was absent or
is reached through owning edges from what it consumes (a drop's freed
objects and the children it decrements, through the freed objects'
edges, owning by `DropLedgerOK`; a free's produced references, its
object's owning edges; a copy's fresh result; the array copy's
increments, through its source's edges, owning since its domain has no
ledger entry from the source, `CopyArrayPreGlobal`). Only
`lean_inc_ref_n`, which consumes nothing, needs a premise: that the
call reaches its operand. `OwnPrimStep` is an own step with that
premise alone (`OwnPrimStep.ownStep`, `GRun.callPrim`); `GRun.dropCall`
and `GRun.copySarrayCall` have no access premise, `GRun.primCall` only
the increment's.

A call that changes a single-threaded object of `Q`, such as an
increment or an in-place update of one, has no `OwnStep` for it; for
those the sequential call rules (`CallRules.lean`) apply, with no other
thread reaching such an object. The own steps' domains are hypotheses at
the state where each step runs: that the other threads' steps keep a
later step's domain (its bytes, `DropLedgerOK`, `StaleOnly`) is not
derived. The accounting here is of the references held: the call's
logical changes on objects it writes (`CallBalanced` with a nonempty
write set, `CountsFollow`) are not restated. Primitives are whole steps:
their atomic steps interleaved with the call's are `RelyRC.lean`'s
(`RCEnvStep`).

The boundary with `lean-verified-c-compiler`'s milestone 10. Everything
here is a statement about the interleaving of abstract states, under the
`m_rc` premise (docs/TRUST.md; `lean.h`'s plain `m_rc` accesses behave
as relaxed atomics) and the safe-publication premise
(`SafelyPublished`, which covers footprint spans, not `m_rc`: the
counts a call reads rest on the `m_rc` premise, and the global count
equation bounds them). That a compiled call's execution on the C memory
model refines such a run, its steps obeying the rules, and so the
concurrent per-invocation statement and its image guarantee, is
milestone 10's and kim-em/lean-c-ffi-proofs's, and is not claimed.
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile}

/-! ## Count moves -/

/-- A count move that keeps a multi-threaded count multi-threaded:
negative after, either unchanged or above `LEAN_RC_STUCK_ST` (so read by
the global invariant), and never raised from `LEAN_RC_STICKY_DROP` or
below (a drop there writes nothing: `lean_dec_ref_cold`'s
`lean_is_never_freed` test; an increment only lowers it). -/
def MtMove (rc rc' : Int) : Prop :=
  rc < 0 → rc' < 0 ∧ (rc' = rc ∨ Layout.rcStuckSt < rc') ∧ (rc ≤ Layout.rcStickyDrop → rc' ≤ rc)

theorem MtMove.refl (rc : Int) : MtMove rc rc := fun h => ⟨h, .inl rfl, fun _ => Int.le_refl _⟩

theorem MtMove.trans {a b c : Int} (h₁ : MtMove a b) (h₂ : MtMove b c) : MtMove a c := by
  intro h
  obtain ⟨hb, e₁, s₁⟩ := h₁ h
  obtain ⟨hc, e₂, s₂⟩ := h₂ hb
  refine ⟨hc, ?_, fun hs => ?_⟩
  · rcases e₂ with rfl | e₂
    · exact e₁
    · exact .inr e₂
  · have := s₁ hs; have := s₂ (by omega); omega

/-- An increment keeps a multi-threaded count multi-threaded, and does
not raise it. -/
theorem mtMove_incRefN (rc : Int) (n : Nat) : MtMove rc (incRefN rc n) := by
  intro h0
  have hp : ¬ 0 < rc := by omega
  by_cases hu : isUnstuckMt rc = true
  · have hu' := hu
    simp only [isUnstuckMt, Bool.and_eq_true, decide_eq_true_eq] at hu'
    unfold incRefN
    split
    · simp only [incRefHugeN, hp, ite_false]
      have := incRefHugeMt_bound (n := n) hu
      refine ⟨by omega, .inr ?_, fun _ => this.2.1⟩
      simp only [Layout.rcStuckSt, Layout.rcSticky, Layout.intMin, Layout.rcIncMax] at this ⊢
      omega
    · next hn =>
      have hn' : n ≤ 65536 := by simp only [Layout.rcIncMax] at hn; omega
      have hw : wrap32 (rc - n) = rc - n := by
        simp only [wrap32, Layout.rcSticky, Layout.intMin] at hu' ⊢; omega
      rw [hw]
      refine ⟨by omega, .inr ?_, fun _ => by omega⟩
      simp only [Layout.rcStuckSt, Layout.rcSticky, Layout.intMin, Layout.rcIncMax] at hu' ⊢
      omega
  · have e : incRefN rc n = rc := by
      unfold incRefN
      split
      · simp [incRefHugeN, hp, incRefHugeMt_of_not hu]
      · simp_all
    rw [e]; exact MtMove.refl _ h0

/-- `lean_dec_ref_cold`'s count keeps a multi-threaded count
multi-threaded, and writes nothing at `LEAN_RC_STICKY_DROP` or below. -/
theorem mtMove_decRefCold {rc rc' : Int} (h : decRefCold rc = some rc') : MtMove rc rc' := by
  intro h0
  unfold decRefCold at h
  split at h
  · split at h
    · cases h; exact ⟨h0, .inl rfl, fun _ => Int.le_refl _⟩
    · next hs =>
      split at h
      · cases h
        refine ⟨by omega, .inr ?_, fun hs' => absurd (Or.inr hs') hs⟩
        simp only [Layout.rcStuckSt, Layout.rcStickyDrop, Layout.intMin, Layout.rcIncMax] at hs ⊢
        omega
      · cases h
  · cases h

/-- `lean_dec_ref`'s count keeps a multi-threaded count multi-threaded. -/
theorem mtMove_decRef {rc rc' : Int} (h : decRef rc = some rc') : MtMove rc rc' := by
  intro h0
  unfold decRef at h
  split at h
  · omega
  · split at h
    · exact mtMove_decRefCold h h0
    · cases h; exact MtMove.refl _ h0

theorem mtMove_decN {rc rc' : Int} {k : Nat} (h : decN rc k = some rc') : MtMove rc rc' := by
  induction k generalizing rc' with
  | zero => cases h; exact MtMove.refl _
  | succ k ih =>
    simp only [decN] at h
    cases hk : decN rc k with
    | none => rw [hk] at h; cases h
    | some r => rw [hk] at h; exact (ih hk).trans (mtMove_decRef h)

theorem mtMove_incIter (rc : Int) (k : Nat) : MtMove rc (incIter rc k) := by
  induction k with
  | zero => exact MtMove.refl _
  | succ k ih => exact ih.trans (mtMove_incRefN _ 1)

theorem incIter_zero (k : Nat) : incIter 0 k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [incIter, ih, incRefN_zero]

theorem decRef_zero_eq {rc' : Int} (h : decRef 0 = some rc') : rc' = 0 := by
  rw [decRef_zero] at h; cases h; rfl

theorem decRefCold_zero_eq {rc' : Int} (h : decRefCold 0 = some rc') : rc' = 0 := by
  rw [decRefCold_zero] at h; cases h; rfl

/-! ## Heap moves -/

/-- The heap moves of the runtime's RC primitives (`lean.h`'s and
`object.cpp`'s count, drop, free and copy operations): every surviving
object keeps everything but its count, and a multi-threaded count stays
multi-threaded (`MtMove`); a persistent object (count 0) is untouched;
and an address without an object gets one only if it is `fresh` (a
copy's result). Objects may be freed. -/
def RCMove (H H' : LeanHeap) (fresh : Nat → Prop) : Prop :=
  (∀ c, H c = none → ¬ fresh c → H' c = none) ∧
  (∀ c o, H c = some o → o.1.rc = 0 → H' c = H c) ∧
  ∀ c o o', H c = some o → H' c = some o' →
    o' = ({ o.1 with rc := o'.1.rc }, o.2) ∧ MtMove o.1.rc o'.1.rc

theorem Obj.with_rc_self (o : Obj) : ({ o.1 with rc := o.1.rc }, o.2) = o := rfl

theorem RCMove.refl (H : LeanHeap) (fresh : Nat → Prop) : RCMove H H fresh :=
  ⟨fun _ h _ => h, fun _ _ _ _ => rfl, fun _ o o' h h' => by
    rw [h] at h'; cases h'; exact ⟨rfl, MtMove.refl _⟩⟩

theorem RCMove.trans {H₁ H₂ H₃ : LeanHeap} {f : Nat → Prop} (h₁ : RCMove H₁ H₂ f)
    (h₂ : RCMove H₂ H₃ fun _ => False) : RCMove H₁ H₃ f := by
  obtain ⟨a₁, p₁, s₁⟩ := h₁
  obtain ⟨a₂, p₂, s₂⟩ := h₂
  refine ⟨fun c hc hf => a₂ c (a₁ c hc hf) id, fun c o hc h0 => ?_, fun c o o'' hc hc'' => ?_⟩
  · have e := p₁ c o hc h0
    rw [p₂ c o (e.trans hc) h0, e]
  · cases hm : H₂ c with
    | none => rw [a₂ c hm id] at hc''; cases hc''
    | some o' =>
      obtain ⟨e₁, m₁⟩ := s₁ c o o' hc hm
      obtain ⟨e₂, m₂⟩ := s₂ c o' o'' hm hc''
      refine ⟨?_, m₁.trans m₂⟩
      rw [e₂, e₁]

theorem RCMove.mono {H H' : LeanHeap} {f g : Nat → Prop} (h : RCMove H H' f) (hfg : ∀ c, f c → g c) :
    RCMove H H' g :=
  ⟨fun c hc hg => h.1 c hc fun hf => hg (hfg c hf), h.2.1, h.2.2⟩

/-- A count write that keeps a multi-threaded count multi-threaded and a
persistent one at 0. -/
theorem RCMove.setRc {H : LeanHeap} {a : Nat} {o : Obj} {r : Int} (ho : H a = some o)
    (hm : MtMove o.1.rc r) (h0 : o.1.rc = 0 → r = 0) : RCMove H (H.setRc a r) fun _ => False := by
  refine ⟨fun c hc _ => ?_, fun c oc hc hc0 => ?_, fun c oc oc' hc hc' => ?_⟩
  · by_cases e : c = a
    · subst e; rw [ho] at hc; cases hc
    · simp [LeanHeap.setRc, e, hc]
  · by_cases e : c = a
    · subst e; rw [ho] at hc; cases hc
      simp only [LeanHeap.setRc, ite_true, ho, Option.map_some, h0 hc0]
      rw [← hc0]
    · simp [LeanHeap.setRc, e]
  · by_cases e : c = a
    · subst e; rw [ho] at hc; cases hc
      simp only [LeanHeap.setRc, ite_true, ho, Option.map_some, Option.some.injEq] at hc'
      subst hc'; exact ⟨rfl, hm⟩
    · simp only [LeanHeap.setRc, e, ite_false] at hc'; rw [hc] at hc'; cases hc'
      exact ⟨rfl, MtMove.refl _⟩

/-- A fresh object at an address without one. -/
theorem RCMove.set_fresh {H : LeanHeap} {r : Nat} (hr : H r = none) (o : Obj) :
    RCMove H (H.set r o) (· = r) := by
  refine ⟨fun c hc hf => ?_, fun c oc hc _ => ?_, fun c oc oc' hc hc' => ?_⟩
  · simp [LeanHeap.set, Ne.symm (Ne.symm hf), hc]
  · have : c ≠ r := fun e => by subst e; rw [hr] at hc; cases hc
    simp [LeanHeap.set, this]
  · have : c ≠ r := fun e => by subst e; rw [hr] at hc; cases hc
    simp only [LeanHeap.set, this, ite_false] at hc'; rw [hc] at hc'; cases hc'
    exact ⟨rfl, MtMove.refl _⟩

/-- The free of a non-persistent object. -/
theorem RCMove.erase {H : LeanHeap} {p : Nat} (hp : ∀ o, H p = some o → o.1.rc ≠ 0) :
    RCMove H (H.erase p) fun _ => False := by
  refine ⟨fun c hc _ => ?_, fun c oc hc hc0 => ?_, fun c oc oc' hc hc' => ?_⟩
  · simp [LeanHeap.erase, hc]
  · have : c ≠ p := fun e => by subst e; exact hp oc hc hc0
    simp [LeanHeap.erase, this]
  · by_cases e : c = p
    · simp [LeanHeap.erase, e] at hc'
    · simp only [LeanHeap.erase, e, ite_false] at hc'; rw [hc] at hc'; cases hc'
      exact ⟨rfl, MtMove.refl _⟩

/-- A deletion: the survivors' counts are `decN`'s, and no persistent
object is freed. -/
theorem Deletion.rcMove {H H' : LeanHeap} {a : Nat} {F : List Nat} (hD : Deletion H a F H') :
    RCMove H H' fun _ => False := by
  refine ⟨fun c hc _ => hD.absent c hc, fun c oc hc hc0 => ?_, fun c oc oc' hc hc' => ?_⟩
  · have hcF : c ∉ F := fun hm => hD.not_persistent hm hc hc0
    obtain ⟨rc', hk, e⟩ := hD.survivors c oc hc hcF
    rw [hc0, decN_zero] at hk; cases hk
    rw [e, hc, ← hc0]
  · have hcF : c ∉ F := fun hm => by rw [hD.freed c hm] at hc'; cases hc'
    obtain ⟨rc', hk, e⟩ := hD.survivors c oc hc hcF
    rw [hc'] at e; cases e
    exact ⟨rfl, mtMove_decN hk⟩

/-- A drop (`lean_dec_ref`, `lean_dec_ref_cold`) whose count primitive
keeps a multi-threaded count multi-threaded and a persistent one at 0. -/
theorem DropBy.rcMove {f : Int → Option Int} {a : Nat} {V V' : AllocView} {rd rd' : ByteReader}
    (hf : ∀ rc rc', f rc = some rc' → MtMove rc rc' ∧ (rc = 0 → rc' = 0))
    (h : DropBy f a V rd (.ok (V', rd'))) : RCMove V.heap V'.heap fun _ => False := by
  obtain ⟨o, ho, hm⟩ := h
  split at hm
  · next rc' hrc =>
    split at hm
    · obtain ⟨rfl, -⟩ := hm; exact RCMove.refl _ _
    · obtain ⟨o₀, h₀, rfl, -, -⟩ := hm
      rw [ho] at h₀; cases h₀
      exact RCMove.setRc ho (hf _ _ hrc).1 (hf _ _ hrc).2
  · obtain ⟨F, H', hD, rfl, -⟩ := hm
    exact hD.rcMove

theorem DecRef.rcMove {a : Nat} {V V' : AllocView} {rd rd' : ByteReader}
    (h : DecRef a V rd (.ok (V', rd'))) : RCMove V.heap V'.heap fun _ => False :=
  DropBy.rcMove (fun _ _ hr => ⟨mtMove_decRef hr, fun h0 => by subst h0; exact decRef_zero_eq hr⟩) h

theorem DecRefCold.rcMove {a : Nat} {V V' : AllocView} {rd rd' : ByteReader}
    (h : DecRefCold a V rd (.ok (V', rd'))) : RCMove V.heap V'.heap fun _ => False :=
  DropBy.rcMove (fun _ _ hr => ⟨mtMove_decRefCold hr, fun h0 => by
    subst h0; exact decRefCold_zero_eq hr⟩) h

theorem IncRefN.rcMove {a n : Nat} {V V' : AllocView} {rd rd' : ByteReader}
    (h : IncRefN a n V rd (.ok (V', rd'))) : RCMove V.heap V'.heap fun _ => False := by
  obtain ⟨o, ho, rfl, -, -⟩ := h
  exact RCMove.setRc ho (mtMove_incRefN _ _) fun h0 => by rw [h0]; exact incRefN_zero n

theorem DecRefLive.rcMove {a : Nat} {V V' : AllocView} {rd rd' : ByteReader}
    (h : DecRefLive a V rd (.ok (V', rd'))) : RCMove V.heap V'.heap fun _ => False := by
  obtain ⟨o, rc', ho, hdec, o₀, h₀, rfl, -, -⟩ := h
  rw [ho] at h₀; cases h₀
  exact RCMove.setRc ho (mtMove_decRef hdec) fun h0 => by rw [h0] at hdec; exact decRef_zero_eq hdec

/-- The increments of a shared copy's elements (`IncEach`). -/
theorem IncEach.rcMove {ws : List Nat} {V V' : AllocView} {rd rd' : ByteReader}
    (h : IncEach ws V rd V' rd') : RCMove V.heap V'.heap fun _ => False := by
  obtain ⟨rfl, -, -⟩ := h
  refine ⟨fun c hc _ => by simp [hc], fun c oc hc hc0 => ?_, fun c oc oc' hc hc' => ?_⟩
  · simp only [hc, Option.map_some, hc0, incIter_zero]; rw [← hc0]
  · simp only [hc, Option.map_some, Option.some.injEq] at hc'
    subst hc'; exact ⟨rfl, mtMove_incIter _ _⟩

theorem FreeObject.rcMove {p : Nat} {V V' : AllocView} {rd rd' : ByteReader}
    (hp : ∀ o, V.heap p = some o → o.1.rc ≠ 0)
    (h : FreeObject p V rd (.ok (V', rd'))) : RCMove V.heap V'.heap fun _ => False := by
  obtain ⟨o, n, -, -, rfl, -⟩ := h
  exact RCMove.erase hp

theorem FreeRightGlobal.not_persistent {V : AllocView} {held own : Nat → Nat} {L : List InFlight}
    {D : List Nat} {p : Nat} (h : FreeRightGlobal A V held own L D p) :
    ∀ o, V.heap p = some o → o.1.rc ≠ 0 := by
  obtain ⟨-, -, -, -, -, o, ho, hrc⟩ := h
  intro o' ho'; rw [ho] at ho'; cases ho'; rw [hrc]; decide

theorem MiFree.rcMove {p : Nat} {sz : Option Nat} {V V' : AllocView} {rd rd' : ByteReader}
    {held own : Nat → Nat} {L : List InFlight} {D : List Nat}
    (hpre : MiFreePreGlobal A V held own L D p sz)
    (h : MiFree p V rd (.ok (V', rd'))) : RCMove V.heap V'.heap fun _ => False := by
  rcases h with ⟨n, hn, -⟩ | h
  · exact absurd rfl (hpre.2.2 _ hn)
  · exact h.rcMove hpre.1.not_persistent

theorem CopySarray.rcMove {E : RuntimeEnv A} {a cap r : Nat} {V V' : AllocView} {rd rd' : ByteReader}
    (hext : ∀ c o, V.heap c = some o → 8 ≤ o.extent) (h : CopySarray E a cap V rd (.ok (r, V', rd'))) :
    RCMove V.heap V'.heap (· = r) := by
  obtain ⟨_, _, _, _, hf, _, _, _, hd⟩ := h
  exact (RCMove.set_fresh (hf.heap_none hext) _).trans hd.rcMove

theorem CopyString.rcMove {E : RuntimeEnv A} {a cap r : Nat} {V V' : AllocView} {rd rd' : ByteReader}
    (hext : ∀ c o, V.heap c = some o → 8 ≤ o.extent) (h : CopyString E a cap V rd (.ok (r, V', rd'))) :
    RCMove V.heap V'.heap (· = r) := by
  obtain ⟨_, _, _, _, _, hf, _, _, _, hd⟩ := h
  exact (RCMove.set_fresh (hf.heap_none hext) _).trans hd.rcMove

theorem CopyExpandArray.rcMove {E : RuntimeEnv A} {a r : Nat} {expand : Bool} {V V' : AllocView}
    {rd rd' : ByteReader} (hext : ∀ c o, V.heap c = some o → 8 ≤ o.extent)
    (h : CopyExpandArray E a expand V rd (.ok (r, V', rd'))) : RCMove V.heap V'.heap (· = r) := by
  obtain ⟨hdr, cap, elems, ha, hf, rd₁, -, -, hrest⟩ := h
  have hr := hf.heap_none hext
  have har : a ≠ r := fun e => by rw [e, hr] at ha; cases ha
  have h₁ := RCMove.set_fresh hr (copyArrayObj hdr (expandCap cap expand) elems)
  split at hrest
  · next h1 =>
    obtain ⟨rfl, -⟩ := hrest
    refine h₁.trans (RCMove.erase fun o ho => ?_)
    simp only [LeanHeap.set, har, ite_false, ha, Option.some.injEq] at ho
    subst ho; simp only [h1]; decide
  · obtain ⟨V₂, rd₂, hinc, hdec⟩ := hrest
    exact (h₁.trans hinc.rcMove).trans hdec.rcMove

theorem SarrayEnsureExclusive.rcMove {E : RuntimeEnv A} {a r : Nat} {V V' : AllocView}
    {rd rd' : ByteReader} (hext : ∀ c o, V.heap c = some o → 8 ≤ o.extent)
    (h : SarrayEnsureExclusive E a V rd (.ok (r, V', rd'))) : RCMove V.heap V'.heap (· = r) := by
  obtain ⟨o, ho, hm⟩ := h
  split at hm
  · cases hm; exact RCMove.refl _ _
  · exact CopySarray.rcMove hext hm

theorem StringEnsureExclusive.rcMove {E : RuntimeEnv A} {a r : Nat} {V V' : AllocView}
    {rd rd' : ByteReader} (hext : ∀ c o, V.heap c = some o → 8 ≤ o.extent)
    (h : StringEnsureExclusive E a V rd (.ok (r, V', rd'))) : RCMove V.heap V'.heap (· = r) := by
  obtain ⟨o, ho, hm⟩ := h
  split at hm
  · cases hm; exact RCMove.refl _ _
  · exact CopyString.rcMove hext hm

theorem ArrayEnsureExclusive.rcMove {E : RuntimeEnv A} {a r : Nat} {V V' : AllocView}
    {rd rd' : ByteReader} (hext : ∀ c o, V.heap c = some o → 8 ≤ o.extent)
    (h : ArrayEnsureExclusive E a V rd (.ok (r, V', rd'))) : RCMove V.heap V'.heap (· = r) := by
  obtain ⟨o, ho, hm⟩ := h
  split at hm
  · cases hm; exact RCMove.refl _ _
  · exact CopyExpandArray.rcMove hext hm

/-! ## The primitives as steps of the global state -/

/-- A state of the interleaving with the global invariant's RC state:
the view and bytes, the references all threads own (`held`), the ledger
of transfers in flight and the objects being deleted. The RC state is
ghost state: what the runtime's threads have begun and not finished. -/
structure GState where
  V : AllocView
  rd : ByteReader
  held : Nat → Nat
  L : List InFlight
  D : List Nat

/-- The global invariant at a state. -/
def GState.Inv (s : GState) : Prop := GlobalInv s.V s.held s.L s.D

/-- One modelled runtime RC primitive, as a whole step (the sequential
contract, uninterrupted), from the state `s` in its domain over the
global invariant, to the view `V'`, bytes `rd'` and ledger `L'`; it
consumes the references `c` and produces `p` of the thread taking it:
- `lean_inc_ref_n` (`IncRefN`, `lean_inc` of an object), producing `n`,
  its skipped increments `skippedInc` entries;
- `lean_dec_ref` of a count that does not reach zero (`DecRefLive`), its
  skip a `skippedDrop` entry, `lean_dec_ref` with its deletion (`DecRef`,
  in `DropPreGlobal`), and `lean_dec_ref_cold` called directly
  (`DecRefCold`), consuming one, the drops skipped at sticky or frozen
  counts `skippedDrop` entries;
- `lean_free_object` and `mi_free` of an object (`FreeObject`,
  `MiFree`, in `FreeObjectPreGlobal`, `MiFreePreGlobal`), consuming the
  object's reference and handing its edges that are not `stale` to the
  thread, the object's `stale` entries gone;
- the copies `lean_copy_sarray_nonlinear`, `lean_copy_string_nonlinear`,
  `lean_copy_expand_array_nonlinear` and the three `ensure_exclusive`
  functions, consuming the argument and producing the result, the drops
  (and, for the array, the increments) they skip recorded as
  `skippedDrop` (and `skippedInc`) entries.
The count-only primitives read their argument's count from its `m_rc`
word, which, where they write it, is apart from everything else
(`CountWordAt`, `IncCountApart`); the others' domains carry this.
The ledger after the step is exactly the one the runtime leaves: the
drops', copies' and `ensure_exclusive`'s skips are their `RelySkips.lean`
specifications (`DropSkips`, `FreshDropSkips`, `CopyArraySkips`,
`EnsureSkips`), each a function of the transition up to order, and the
step lemmas give them (`Prim.envPrim`). `lean_mark_mt` and `lean_mark_persistent` are
`EnvMark`'s. -/
inductive Prim (A : AddrProfile) : (Nat → Nat) → (Nat → Nat) → GState → AllocView → ByteReader → List InFlight → Prop
  | incRefN {s : GState} {a n : Nat} {o : Obj} {V' : AllocView} {rd' : ByteReader} :
      a ∉ s.D → s.V.heap a = some o → RcRange o.1.rc → CountWordAt A s.V s.rd a →
      IncCountApart s.V a → n < 2 ^ 64 → IncRefN a n s.V s.rd (.ok (V', rd')) →
      Prim A (fun _ => 0) (fun q => if q = a then n else 0) s V' rd'
        (s.L ++ List.replicate (incSkipped o.1.rc n) (.skippedInc a))
  | decRefLive {s : GState} {a : Nat} {o : Obj} {rc' : Int} {V' : AllocView} {rd' : ByteReader} :
      1 ≤ s.held a → s.V.heap a = some o → decRef o.1.rc = some rc' → CountWordAt A s.V s.rd a →
      DecRefLive a s.V s.rd (.ok (V', rd')) →
      Prim A (single a) (fun _ => 0) s V' rd'
        (s.L ++ if (rawCount o.1.rc).isSome ∧ rc' = o.1.rc then [.skippedDrop a] else [])
  | decRef {s : GState} {own : Nat → Nat} {a : Nat} {V' : AllocView} {rd' : ByteReader}
      {L₂ : List InFlight} :
      DropPreGlobal A s.held own s.L s.D a s.V s.rd → DecRef a s.V s.rd (.ok (V', rd')) →
      (∀ x ∈ L₂, ∃ c oc, x = .skippedDrop c ∧ s.V.heap c = some oc ∧ (rawCount oc.1.rc).isSome) →
      DropSkips s.V.heap V'.heap a L₂ →
      Prim A (single a) (fun _ => 0) s V' rd' (s.L ++ L₂)
  | decRefCold {s : GState} {own : Nat → Nat} {a : Nat} {V' : AllocView} {rd' : ByteReader}
      {L₂ : List InFlight} :
      DropPreGlobal A s.held own s.L s.D a s.V s.rd →
      (∀ o, s.V.heap a = some o → o.1.rc = 1 ∨ o.1.rc < 0) →
      DecRefCold a s.V s.rd (.ok (V', rd')) →
      (∀ x ∈ L₂, ∃ c oc, x = .skippedDrop c ∧ s.V.heap c = some oc ∧ (rawCount oc.1.rc).isSome) →
      DropSkips s.V.heap V'.heap a L₂ →
      Prim A (single a) (fun _ => 0) s V' rd' (s.L ++ L₂)
  | freeObject {s : GState} {own : Nat → Nat} {p : Nat} {op : Obj} {V' : AllocView}
      {rd' : ByteReader} :
      FreeObjectPreGlobal A s.V s.held own s.L s.D p s.rd → s.V.heap p = some op →
      FreeObject p s.V s.rd (.ok (V', rd')) →
      Prim A (single p) (fun q => op.2.refs.count q - s.L.count (.stale p q)) s V' rd'
        (s.L.filter fun x => x.src ≠ some p)
  | miFree {s : GState} {own : Nat → Nat} {p : Nat} {sz : Option Nat} {op : Obj} {V' : AllocView}
      {rd' : ByteReader} :
      MiFreePreGlobal A s.V s.held own s.L s.D p sz → s.V.heap p = some op →
      MiFree p s.V s.rd (.ok (V', rd')) →
      Prim A (single p) (fun q => op.2.refs.count q - s.L.count (.stale p q)) s V' rd'
        (s.L.filter fun x => x.src ≠ some p)
  | copySarray {s : GState} {own : Nat → Nat} {E : RuntimeEnv A} {a cap r : Nat} {V' : AllocView}
      {rd' : ByteReader} {L₂ : List InFlight} :
      CopySarrayPreGlobal A s.held own s.L s.D a cap s.V s.rd →
      (∀ c o, s.V.heap c = some o → 8 ≤ o.extent) →
      CopySarray E a cap s.V s.rd (.ok (r, V', rd')) → (∀ x ∈ L₂, ∃ c, x = .skippedDrop c) →
      FreshDropSkips s.V.heap V'.heap a r L₂ →
      Prim A (single a) (single r) s V' rd' (s.L ++ L₂)
  | copyString {s : GState} {own : Nat → Nat} {E : RuntimeEnv A} {a cap r : Nat} {V' : AllocView}
      {rd' : ByteReader} {L₂ : List InFlight} :
      CopyStringPreGlobal A s.held own s.L s.D a cap s.V s.rd →
      (∀ c o, s.V.heap c = some o → 8 ≤ o.extent) →
      CopyString E a cap s.V s.rd (.ok (r, V', rd')) → (∀ x ∈ L₂, ∃ c, x = .skippedDrop c) →
      FreshDropSkips s.V.heap V'.heap a r L₂ →
      Prim A (single a) (single r) s V' rd' (s.L ++ L₂)
  | copyArray {s : GState} {own : Nat → Nat} {E : RuntimeEnv A} {a r : Nat} {expand : Bool}
      {V' : AllocView} {rd' : ByteReader} {L₂ : List InFlight} :
      CopyArrayPreGlobal A s.held own s.L s.D a expand s.V s.rd →
      (∀ c o, s.V.heap c = some o → 8 ≤ o.extent) → (∀ c o, s.V.heap c = some o → RcRange o.1.rc) →
      CopyExpandArray E a expand s.V s.rd (.ok (r, V', rd')) →
      (∀ x ∈ L₂, ∃ c, x = .skippedInc c ∨ x = .skippedDrop c) →
      (∀ o, s.V.heap a = some o → o.1.rc = 1 → L₂ = []) →
      CopyArraySkips s.V.heap V'.heap a r L₂ →
      Prim A (single a) (single r) s V' rd' (s.L ++ L₂)
  | sarrayEnsure {s : GState} {own : Nat → Nat} {E : RuntimeEnv A} {a r : Nat} {V' : AllocView}
      {rd' : ByteReader} {L₂ : List InFlight} :
      SarrayEnsureExclusivePreGlobal A s.held own s.L s.D a s.V s.rd →
      (∀ c o, s.V.heap c = some o → 8 ≤ o.extent) →
      SarrayEnsureExclusive E a s.V s.rd (.ok (r, V', rd')) → (∀ x ∈ L₂, ∃ c, x = .skippedDrop c) →
      (∀ o, s.V.heap a = some o → o.1.rc = 1 → L₂ = []) →
      EnsureSkips s.V.heap V'.heap a r L₂ →
      Prim A (single a) (single r) s V' rd' (s.L ++ L₂)
  | stringEnsure {s : GState} {own : Nat → Nat} {E : RuntimeEnv A} {a r : Nat} {V' : AllocView}
      {rd' : ByteReader} {L₂ : List InFlight} :
      StringEnsureExclusivePreGlobal A s.held own s.L s.D a s.V s.rd →
      (∀ c o, s.V.heap c = some o → 8 ≤ o.extent) →
      StringEnsureExclusive E a s.V s.rd (.ok (r, V', rd')) → (∀ x ∈ L₂, ∃ c, x = .skippedDrop c) →
      (∀ o, s.V.heap a = some o → o.1.rc = 1 → L₂ = []) →
      EnsureSkips s.V.heap V'.heap a r L₂ →
      Prim A (single a) (single r) s V' rd' (s.L ++ L₂)
  | arrayEnsure {s : GState} {own : Nat → Nat} {E : RuntimeEnv A} {a r : Nat} {V' : AllocView}
      {rd' : ByteReader} {L₂ : List InFlight} :
      ArrayEnsureExclusivePreGlobal A s.held own s.L s.D a s.V s.rd →
      (∀ c o, s.V.heap c = some o → 8 ≤ o.extent) → (∀ c o, s.V.heap c = some o → RcRange o.1.rc) →
      ArrayEnsureExclusive E a s.V s.rd (.ok (r, V', rd')) →
      (∀ x ∈ L₂, ∃ c, x = .skippedInc c ∨ x = .skippedDrop c) →
      (∀ o, s.V.heap a = some o → o.1.rc = 1 → L₂ = []) →
      CopyArraySkips s.V.heap V'.heap a r L₂ →
      Prim A (single a) (single r) s V' rd' (s.L ++ L₂)

/-- Each primitive's heap move is an `RCMove`. -/
theorem Prim.rcMove {c p : Nat → Nat} {s : GState} {V' : AllocView} {rd' : ByteReader}
    {L' : List InFlight} (h : Prim A c p s V' rd' L') : ∃ fresh, RCMove s.V.heap V'.heap fresh := by
  cases h with
  | incRefN _ _ _ _ _ _ hi => exact ⟨_, hi.rcMove⟩
  | decRefLive _ _ _ _ hd => exact ⟨_, hd.rcMove⟩
  | decRef _ hd _ _ => exact ⟨_, hd.rcMove⟩
  | decRefCold _ _ hd _ _ => exact ⟨_, hd.rcMove⟩
  | freeObject hp _ hf => exact ⟨_, hf.rcMove hp.1.not_persistent⟩
  | miFree hp _ hf => exact ⟨_, hf.rcMove hp⟩
  | copySarray _ hext hc _ _ => exact ⟨_, hc.rcMove hext⟩
  | copyString _ hext hc _ _ => exact ⟨_, hc.rcMove hext⟩
  | copyArray _ hext _ hc _ _ _ => exact ⟨_, hc.rcMove hext⟩
  | sarrayEnsure _ hext he _ _ _ => exact ⟨_, he.rcMove hext⟩
  | stringEnsure _ hext he _ _ _ => exact ⟨_, he.rcMove hext⟩
  | arrayEnsure _ hext _ he _ _ _ => exact ⟨_, he.rcMove hext⟩

/-! ## No primitive makes an object persistent -/

/-- An object persistent (count 0) after a step was there, and
persistent, before it: the RC primitives never write a count of 0 (only
`lean_mark_persistent` does), and a copy's fresh result is
single-threaded. -/
def NoNewPersistent (H H' : LeanHeap) : Prop :=
  ∀ c o', H' c = some o' → o'.1.rc = 0 → ∃ o, H c = some o ∧ o.1.rc = 0

theorem NoNewPersistent.refl (H : LeanHeap) : NoNewPersistent H H := fun _ o' h h0 => ⟨o', h, h0⟩

theorem NoNewPersistent.trans {H₁ H₂ H₃ : LeanHeap} (h₁ : NoNewPersistent H₁ H₂)
    (h₂ : NoNewPersistent H₂ H₃) : NoNewPersistent H₁ H₃ := fun c o h h0 =>
  let ⟨_, h₂', e₂⟩ := h₂ c o h h0; h₁ c _ h₂' e₂

theorem NoNewPersistent.setRc {H : LeanHeap} {a : Nat} {o : Obj} {r : Int} (ho : H a = some o)
    (h0 : r = 0 → o.1.rc = 0) : NoNewPersistent H (H.setRc a r) := by
  intro c o' hc h0'
  by_cases e : c = a
  · subst e
    simp only [LeanHeap.setRc, ite_true, ho, Option.map_some, Option.some.injEq] at hc
    subst hc; exact ⟨o, ho, h0 h0'⟩
  · simp only [LeanHeap.setRc, e, ite_false] at hc; exact ⟨o', hc, h0'⟩

theorem NoNewPersistent.set_fresh {H : LeanHeap} {r : Nat} (o : Obj) (h : o.1.rc ≠ 0) :
    NoNewPersistent H (H.set r o) := by
  intro c o' hc h0
  by_cases e : c = r
  · subst e; simp only [LeanHeap.set, ite_true, Option.some.injEq] at hc; subst hc; exact absurd h0 h
  · simp only [LeanHeap.set, e, ite_false] at hc; exact ⟨o', hc, h0⟩

theorem NoNewPersistent.erase {H : LeanHeap} (p : Nat) : NoNewPersistent H (H.erase p) := by
  intro c o' hc h0
  by_cases e : c = p
  · simp [LeanHeap.erase, e] at hc
  · simp only [LeanHeap.erase, e, ite_false] at hc; exact ⟨o', hc, h0⟩

theorem decRef_eq_zero {rc : Int} (h : decRef rc = some 0) : rc = 0 := by
  unfold decRef decRefCold at h
  repeat' split at h
  all_goals first | (simp only [Option.some.injEq] at h; omega) | cases h

theorem decRefCold_eq_zero {rc : Int} (h : decRefCold rc = some 0) : rc = 0 := by
  unfold decRefCold at h
  repeat' split at h
  all_goals first | (simp only [Option.some.injEq] at h; omega) | cases h

theorem decN_eq_zero {rc : Int} {k : Nat} (h : decN rc k = some 0) : rc = 0 := by
  have key : ∀ r : Int, decN rc k = some r → r = 0 → rc = 0 := by
    clear h
    induction k with
    | zero => intro r h e; simp only [decN, Option.some.injEq] at h; omega
    | succ k ih =>
      intro r h e
      simp only [decN] at h
      cases hk : decN rc k with
      | none => rw [hk] at h; cases h
      | some r' =>
        rw [hk] at h
        exact ih r' hk (decRef_eq_zero (by subst e; exact h))
  exact key 0 h rfl

/-- `lean_inc_ref_n` never writes a count of 0 over a nonzero one in
range. -/
theorem incRefN_ne_zero {rc : Int} (n : Nat) (hr : RcRange rc) (h : rc ≠ 0) : incRefN rc n ≠ 0 := by
  unfold incRefN
  split
  · unfold incRefHugeN
    split
    · split
      · simp [Layout.rcStuckSt, Layout.intMin, Layout.rcIncMax]
      · omega
    · by_cases hu : isUnstuckMt rc = true
      · have := incRefHugeMt_bound (n := n) hu
        simp only [isUnstuckMt, Bool.and_eq_true, decide_eq_true_eq] at hu; omega
      · rw [incRefHugeMt_of_not hu]; exact h
  · next hn =>
    split
    · simp only [RcRange, Layout.intMin, Layout.intMax] at hr
      simp only [Layout.rcIncMax] at hn
      simp only [wrap32]; omega
    · split
      · next hu =>
        simp only [isUnstuckMt, Bool.and_eq_true, decide_eq_true_eq] at hu
        simp only [Layout.rcSticky, Layout.intMin] at hu
        simp only [Layout.rcIncMax] at hn
        simp only [wrap32]; omega
      · exact h

/-- A single increment keeps a count in range. -/
theorem incRefN_one_range {rc : Int} (hr : RcRange rc) : RcRange (incRefN rc 1) := by
  unfold incRefN
  split
  · next hn => simp [Layout.rcIncMax] at hn
  · split
    · simp only [RcRange, wrap32, Layout.intMin, Layout.intMax]; omega
    · split
      · simp only [RcRange, wrap32, Layout.intMin, Layout.intMax]; omega
      · exact hr

theorem incIter_ne_zero {rc : Int} (k : Nat) (hr : RcRange rc) (h : rc ≠ 0) :
    RcRange (incIter rc k) ∧ incIter rc k ≠ 0 := by
  induction k with
  | zero => exact ⟨hr, h⟩
  | succ k ih => exact ⟨incRefN_one_range ih.1, incRefN_ne_zero 1 ih.1 ih.2⟩

theorem Deletion.noNewPersistent {H H' : LeanHeap} {a : Nat} {F : List Nat}
    (hD : Deletion H a F H') : NoNewPersistent H H' := by
  intro c o' hc' h0
  cases hc : H c with
  | none => rw [hD.absent c hc] at hc'; cases hc'
  | some oc =>
    have hcF : c ∉ F := fun hm => by rw [hD.freed c hm] at hc'; cases hc'
    obtain ⟨rc', hk, e⟩ := hD.survivors c oc hc hcF
    rw [hc'] at e; cases e
    exact ⟨oc, rfl, decN_eq_zero (by rw [← show rc' = 0 from h0]; exact hk)⟩

theorem DropBy.noNewPersistent {f : Int → Option Int} {a : Nat} {V V' : AllocView}
    {rd rd' : ByteReader} (hf : ∀ rc, f rc = some 0 → rc = 0)
    (h : DropBy f a V rd (.ok (V', rd'))) : NoNewPersistent V.heap V'.heap := by
  obtain ⟨o, ho, hm⟩ := h
  split at hm
  · next rc' hrc =>
    split at hm
    · obtain ⟨rfl, -⟩ := hm; exact .refl _
    · obtain ⟨o₀, h₀, rfl, -, -⟩ := hm
      rw [ho] at h₀; cases h₀
      exact .setRc ho fun e => hf _ (by rw [← e]; exact hrc)
  · obtain ⟨F, H', hD, rfl, -⟩ := hm
    exact hD.noNewPersistent

theorem IncEach.noNewPersistent {ws : List Nat} {V V' : AllocView} {rd rd' : ByteReader}
    (hrange : ∀ c o, V.heap c = some o → RcRange o.1.rc)
    (h : IncEach ws V rd V' rd') : NoNewPersistent V.heap V'.heap := by
  obtain ⟨rfl, -, -⟩ := h
  intro c o' hc h0
  cases ho : V.heap c with
  | none => simp [ho] at hc
  | some o =>
    simp only [ho, Option.map_some, Option.some.injEq] at hc
    subst hc
    refine ⟨o, rfl, Classical.byContradiction fun hne => ?_⟩
    exact (incIter_ne_zero _ (hrange c o ho) hne).2 h0

theorem CopyExpandArray.noNewPersistent {E : RuntimeEnv A} {a r : Nat} {expand : Bool}
    {V V' : AllocView} {rd rd' : ByteReader} (hext : ∀ c o, V.heap c = some o → 8 ≤ o.extent)
    (hrange : ∀ c o, V.heap c = some o → RcRange o.1.rc)
    (h : CopyExpandArray E a expand V rd (.ok (r, V', rd'))) : NoNewPersistent V.heap V'.heap := by
  obtain ⟨hdr, cap, elems, ha, hf, rd₁, -, -, hrest⟩ := h
  have hr := hf.heap_none hext
  have h₁ : NoNewPersistent V.heap (V.heap.set r (copyArrayObj hdr (expandCap cap expand) elems)) :=
    .set_fresh _ (by simp [copyArrayObj])
  split at hrest
  · obtain ⟨rfl, -⟩ := hrest
    exact h₁.trans (.erase _)
  · obtain ⟨V₂, rd₂, hinc, hdec⟩ := hrest
    refine (h₁.trans (hinc.noNewPersistent fun c o hc => ?_)).trans
      (DropBy.noNewPersistent (fun _ h => decRef_eq_zero h) hdec)
    have hc' : V.heap.set r (copyArrayObj hdr (expandCap cap expand) elems) c = some o := hc
    by_cases e : c = r
    · subst e; simp only [LeanHeap.set, ite_true, Option.some.injEq] at hc'; subst hc'
      simp [RcRange, copyArrayObj, Layout.intMin, Layout.intMax]
    · simp only [LeanHeap.set, e, ite_false] at hc'; exact hrange c o hc'

/-- No primitive makes an object persistent. -/
theorem Prim.noNewPersistent {c p : Nat → Nat} {s : GState} {V' : AllocView} {rd' : ByteReader}
    {L' : List InFlight} (h : Prim A c p s V' rd' L') : NoNewPersistent s.V.heap V'.heap := by
  have hdr := fun {a : Nat} {V V' : AllocView} {rd rd' : ByteReader}
      (hd : DecRef a V rd (.ok (V', rd'))) =>
    DropBy.noNewPersistent (fun _ h => decRef_eq_zero h) hd
  cases h with
  | @incRefN _ a n o _ _ _ ho hr _ _ _ hi =>
    obtain ⟨o₁, ho₁, rfl, -, -⟩ := hi
    rw [ho] at ho₁; cases ho₁
    exact .setRc ho fun e => Classical.byContradiction fun hne => incRefN_ne_zero n hr hne e
  | decRefLive _ _ _ _ hd =>
    obtain ⟨o, rc', ho, hdec, o₀, h₀, rfl, -, -⟩ := hd
    rw [ho] at h₀; cases h₀
    exact .setRc ho fun e => decRef_eq_zero (by rw [← e]; exact hdec)
  | decRef _ hd _ _ => exact hdr hd
  | decRefCold _ _ hd _ _ => exact DropBy.noNewPersistent (fun _ h => decRefCold_eq_zero h) hd
  | freeObject _ _ hf => obtain ⟨o, n, -, -, rfl, -⟩ := hf; exact .erase _
  | miFree hp _ hf =>
    rcases hf with ⟨n, hn, -⟩ | hf
    · exact absurd rfl (hp.2.2 _ hn)
    · obtain ⟨o, n, -, -, rfl, -⟩ := hf; exact .erase _
  | copySarray _ hext hc _ _ =>
    obtain ⟨_, _, _, _, hf, _, _, _, hd⟩ := hc
    exact (NoNewPersistent.set_fresh _ (by simp [copySarrayObj])).trans (hdr hd)
  | copyString _ hext hc _ _ =>
    obtain ⟨_, _, _, _, _, hf, _, _, _, hd⟩ := hc
    exact (NoNewPersistent.set_fresh _ (by simp [copyStringObj])).trans (hdr hd)
  | copyArray _ hext hrange hc _ _ _ => exact hc.noNewPersistent hext hrange
  | sarrayEnsure _ hext he _ _ _ =>
    obtain ⟨o, ho, hm⟩ := he
    split at hm
    · cases hm; exact .refl _
    · obtain ⟨_, _, _, _, hf, _, _, _, hd⟩ := hm
      exact (NoNewPersistent.set_fresh _ (by simp [copySarrayObj])).trans (hdr hd)
  | stringEnsure _ hext he _ _ _ =>
    obtain ⟨o, ho, hm⟩ := he
    split at hm
    · cases hm; exact .refl _
    · obtain ⟨_, _, _, _, _, hf, _, _, _, hd⟩ := hm
      exact (NoNewPersistent.set_fresh _ (by simp [copyStringObj])).trans (hdr hd)
  | arrayEnsure _ hext hrange he _ _ _ =>
    obtain ⟨o, ho, hm⟩ := he
    split at hm
    · cases hm; exact .refl _
    · exact hm.noNewPersistent hext hrange

/-- Each primitive consumes only references the threads hold. -/
theorem Prim.consumed_le {c p : Nat → Nat} {s : GState} {V' : AllocView} {rd' : ByteReader}
    {L' : List InFlight} (h : Prim A c p s V' rd' L') (q : Nat) : c q ≤ s.held q := by
  have hs : ∀ {a : Nat} {own : Nat → Nat}, (∀ q, own q ≤ s.held q) → 1 ≤ own a →
      single a q ≤ s.held q := fun {a} {own} ho ha => by
    by_cases e : q = a
    · subst e; simp only [single_self]; exact Nat.le_trans ha (ho _)
    · simp [single_ne e]
  cases h with
  | incRefN => exact Nat.zero_le _
  | @decRefLive _ a _ _ _ _ ha _ _ _ _ =>
    by_cases e : q = a
    · subst e; simpa using ha
    · simp [single_ne e]
  | decRef hp _ _ _ => exact hs hp.2.1 hp.2.2.1
  | decRefCold hp _ _ _ _ => exact hs hp.2.1 hp.2.2.1
  | freeObject hp _ _ => exact hs hp.1.2.1 hp.1.2.2.1
  | miFree hp _ _ => exact hs hp.1.2.1 hp.1.2.2.1
  | copySarray hp _ _ _ _ => exact hs hp.2.2.1 hp.2.2.2.1
  | copyString hp _ _ _ _ => exact hs hp.2.2.1 hp.2.2.2.1
  | copyArray hp _ _ _ _ _ _ => exact hs hp.2.1 hp.2.2.1
  | sarrayEnsure hp _ _ _ _ _ => exact hs hp.2.1 hp.2.2.1
  | stringEnsure hp _ _ _ _ _ => exact hs hp.2.1 hp.2.2.1
  | arrayEnsure hp _ _ _ _ _ _ => exact hs hp.2.1 hp.2.2.1

/-- Another thread's primitive as a step of the global state: the
primitive in its domain with the ledger it leaves, the thread's consumed
references gone from `held` and its produced ones added, nothing new
being deleted, and the global invariant after it (`Prim.envPrim`: for
every primitive in its domain from a state of the invariant there is
such a ledger). -/
def EnvPrim (A : AddrProfile) (c p : Nat → Nat) (s s' : GState) : Prop :=
  Prim A c p s s'.V s'.rd s'.L ∧ s'.held = (fun q => s.held q + p q - c q) ∧ s'.D = s.D ∧ s'.Inv

theorem EnvPrim.inv {c p : Nat → Nat} {s s' : GState} (h : EnvPrim A c p s s') : s'.Inv := h.2.2.2

/-- Every primitive in its domain, from a state of the global invariant,
is an `EnvPrim` step, for a ledger after it of the primitive's form: the
global invariant's step lemmas (`GlobalInv.incRefN`, `GlobalInv.decRefLive`,
`DropPreGlobal.decRef`, `DropPreGlobal.decRefCold`,
`FreeObjectPreGlobal.freeObject`, `MiFreePreGlobal.miFree`, the copies'
`.copy` and the `ensure_exclusive` functions' `.facts`). For the
increment, the live drop and the frees the ledger is determined by the
primitive; for the others the step lemma chooses which skips it records,
of the kinds `Prim` allows. -/
theorem Prim.envPrim {c p : Nat → Nat} {s : GState} {V' : AllocView} {rd' : ByteReader}
    {L' : List InFlight} (h : Prim A c p s V' rd' L') (hinv : s.Inv) :
    ∃ L'', EnvPrim A c p s ⟨V', rd', fun q => s.held q + p q - c q, L'', s.D⟩ := by
  cases h with
  | @incRefN _ a n o _ _ haD ho hr hcw hia hn hi =>
    obtain ⟨o', ho', hG⟩ := hinv.incRefN haD (fun o₁ h₁ => by rw [ho] at h₁; cases h₁; exact hr) hi
    rw [ho] at ho'; cases ho'
    exact ⟨_, .incRefN haD ho hr hcw hia hn hi, rfl, rfl, by simpa [GState.Inv] using hG⟩
  | @decRefLive _ a o rc' _ _ ha ho hdec hcw hd =>
    obtain ⟨o', rc'', ho', hdec', hG⟩ := hinv.decRefLive ha hd
    rw [ho] at ho'; cases ho'
    rw [hdec] at hdec'; cases hdec'
    exact ⟨_, .decRefLive ha ho hdec hcw hd, rfl, rfl, by simpa [GState.Inv] using hG⟩
  | decRef hp hd _ _ =>
    obtain ⟨L₂, hS, hL₂, hG, -⟩ := hp.decRef_skips hd
    exact ⟨_, .decRef hp hd hL₂ hS, rfl, rfl, by simpa [GState.Inv] using hG⟩
  | decRefCold hp hroot hd _ _ =>
    obtain ⟨L₂, hS, hL₂, hG, -⟩ := hp.decRefCold_skips hroot hd
    exact ⟨_, .decRefCold hp hroot hd hL₂ hS, rfl, rfl, by simpa [GState.Inv] using hG⟩
  | freeObject hp hop hf =>
    obtain ⟨op', hop', -, -, hG⟩ := hp.freeObject hf
    rw [hop] at hop'; cases hop'
    exact ⟨_, .freeObject hp hop hf, rfl, rfl, hG⟩
  | miFree hp hop hf =>
    obtain ⟨op', hop', -, hG⟩ := hp.miFree hf
    rw [hop] at hop'; cases hop'
    exact ⟨_, .miFree hp hop hf, rfl, rfl, hG⟩
  | copySarray hp hext hc _ _ =>
    obtain ⟨-, -, -, -, -, -, L₂, hS, hL₂, hG, -⟩ := hp.copy_skips hext hc
    exact ⟨_, .copySarray hp hext hc hL₂ hS, rfl, rfl, hG⟩
  | copyString hp hext hc _ _ =>
    obtain ⟨-, -, -, -, -, -, -, L₂, hS, hL₂, hG, -⟩ := hp.copy_skips hext hc
    exact ⟨_, .copyString hp hext hc hL₂ hS, rfl, rfl, hG⟩
  | copyArray hp hext hrange hc _ _ _ =>
    obtain ⟨hdr, cap₀, els₀, ho, -, -, L₂, hS, hL₂, h1, hG, -⟩ := hp.copy_skips hext hrange hc
    exact ⟨_, .copyArray hp hext hrange hc hL₂
      (fun o ho' e => by rw [ho] at ho'; cases ho'; exact h1 e) hS, rfl, rfl, hG⟩
  | sarrayEnsure hp hext he _ _ _ =>
    obtain ⟨L₂, hS, hL₂, hG, -, -, hdr, cap₀, els₀, ho, h1, -⟩ := hp.facts_skips hext he
    exact ⟨_, .sarrayEnsure hp hext he hL₂
      (fun o ho' e => by rw [ho] at ho'; cases ho'; exact (h1 e).2.2.2) hS, rfl, rfl, hG⟩
  | stringEnsure hp hext he _ _ _ =>
    obtain ⟨L₂, hS, hL₂, hG, -, -, hdr, cap₀, len₀, els₀, ho, h1, -⟩ := hp.facts_skips hext he
    exact ⟨_, .stringEnsure hp hext he hL₂
      (fun o ho' e => by rw [ho] at ho'; cases ho'; exact (h1 e).2.2.2) hS, rfl, rfl, hG⟩
  | arrayEnsure hp hext hrange he _ _ _ =>
    obtain ⟨L₂, hS, hL₂, hG, -, -, hdr, cap₀, els₀, ho, h1, -⟩ := hp.facts_skips hext hrange he
    exact ⟨_, .arrayEnsure hp hext hrange he hL₂
      (fun o ho' e => by rw [ho] at ho'; cases ho'; exact (h1 e).2.2.2) hS, rfl, rfl, hG⟩

/-! ## The marking helpers -/

/-- `lean_mark_mt` or `lean_mark_persistent` as one step that returns,
under the quiescence premise (`Mark.lean`), from a consistent view, in
the contracts' domains (`MarkPre`: the argument a tagged scalar or an
object, no external object marked; any graph size, the worklist growing
past its inline slots) and in those `GlobalInv.markMt` and
`GlobalInv.markPersistent` take, marking the objects `M`, with the
ledger `L'` after it. `lean_mark_mt`'s domain is the full one, its
sticky resets included: the ledger after it is the one before with the
resets' corrections (`markResetLedger`, over a support `S` of the heap;
a function of the transition up to order, `EnvMark.ledger_perm`).
`lean_mark_persistent` keeps the ledger. A marking whose worklist growth
fails aborts the process (the uncaught premise, `MarkResult.uncaught`),
and is no step. -/
inductive EnvMark (A : AddrProfile) (M : List Nat) (s : GState) (V' : AllocView) (rd' : ByteReader) :
    List InFlight → Prop
  | markMt {w : Nat} {S : List Nat} : s.V.WF A s.rd → MarkPre isUnshared w s.V →
      (∀ M, MarkSet isUnshared s.V.heap w M → MarkQuiet s.V.heap s.D w M) → Support s.V.heap S →
      MarkSet isUnshared s.V.heap w M → MarkMt w s.V s.rd (.ok (V', rd')) →
      EnvMark A M s V' rd' (s.L ++ markResetLedger s.V.heap S s.held s.L M)
  | markPersistent {w : Nat} : s.V.WF A s.rd → MarkPre hasRc w s.V →
      (∀ M, MarkSet hasRc s.V.heap w M → MarkQuiet s.V.heap s.D w M ∧
        ∀ c ∈ M, .incPending c ∉ s.L ∧ .decPending c ∉ s.L) →
      MarkSet hasRc s.V.heap w M → MarkPersistent w s.V s.rd (.ok (V', rd')) →
      EnvMark A M s V' rd' s.L

/-- The heap a marking leaves: the marked counts rewritten. -/
theorem EnvMark.heap {M : List Nat} {s : GState} {V' : AllocView} {rd' : ByteReader}
    {L' : List InFlight} (h : EnvMark A M s V' rd' L') :
    V'.heap = s.V.heap.markRc M markMtRc ∨ V'.heap = s.V.heap.markRc M fun _ => 0 := by
  cases h with
  | markMt _ _ _ _ hM hm =>
    obtain ⟨M', hM', rfl, -⟩ := hm.ok
    refine .inl (funext fun c => ?_)
    simp only [LeanHeap.markRc, (hM.mem_iff hM' c).symm]
  | markPersistent _ _ _ hM hm =>
    obtain ⟨M', hM', rfl, -⟩ := hm.ok
    refine .inr (funext fun c => ?_)
    simp only [LeanHeap.markRc, (hM.mem_iff hM' c).symm]

/-- A marking keeps the global invariant, nothing held changed, with its
ledger (`GlobalInv.markMt`, `GlobalInv.markPersistent`; the corrections
over the marked list `M`, a permutation of the one `GlobalInv.markMt`
names, `MarkSet.perm`). -/
theorem EnvMark.inv {M : List Nat} {s : GState} {V' : AllocView} {rd' : ByteReader}
    {L' : List InFlight} (h : EnvMark A M s V' rd' L') (hinv : s.Inv) : GlobalInv V' s.held L' s.D := by
  cases h with
  | markMt hV _ hq hS hM hm =>
    obtain ⟨M₀, hM₀, hG, -⟩ := hinv.markMt hV hq hS hm
    exact ⟨hG.1.perm (List.Perm.append_left _ ((hM₀.perm hM).filterMap _)), hG.2⟩
  | markPersistent hV _ hq _ hm => exact (hinv.markPersistent hV hq hm).1

/-- A marking changes only the objects it marks. -/
theorem EnvMark.heap_eq {M : List Nat} {s : GState} {V' : AllocView} {rd' : ByteReader}
    {L' : List InFlight} (h : EnvMark A M s V' rd' L') {c : Nat} (hc : c ∉ M) :
    V'.heap c = s.V.heap c := by
  rcases h.heap with e | e <;> rw [e] <;> exact LeanHeap.markRc_of_not_mem hc

/-- A marking keeps the bodies of what it marks: only counts change. -/
theorem EnvMark.body {M : List Nat} {s : GState} {V' : AllocView} {rd' : ByteReader}
    {L' : List InFlight} (h : EnvMark A M s V' rd' L') {c : Nat} {o o' : Obj}
    (ho : s.V.heap c = some o) (ho' : V'.heap c = some o') : o'.2 = o.2 := by
  rcases h.heap with e | e <;> rw [e] at ho' <;>
    obtain ⟨o₀, h0, hb, -⟩ := LeanHeap.markRc_some ho' <;> rw [ho] at h0 <;> cases h0 <;> exact hb

/-- `lean_mark_mt` changes every count it marks: an unshared count
becomes `LEAN_RC_STICKY` or its negation, neither of which is it. -/
theorem markMtRc_ne {rc : Int} (h : isUnshared rc = true) : markMtRc rc ≠ rc ∧ markMtRc rc ≠ 0 := by
  simp only [isUnshared, Bool.or_eq_true, decide_eq_true_eq] at h
  unfold markMtRc
  by_cases hc : rc < 0 ∨ -rc ≤ Layout.rcStickyDrop
  · simp only [hc, ↓reduceIte]
    simp only [Layout.rcSticky, Layout.rcStickyDrop, Layout.rcStuckSt, Layout.intMin,
      Layout.rcIncMax] at h hc ⊢
    omega
  · simp only [hc, ↓reduceIte]
    simp only [Layout.rcStickyDrop, Layout.rcStuckSt, Layout.intMin, Layout.rcIncMax] at h hc ⊢
    omega

/-- `lean_mark_persistent` changes every count it marks (to 0, from a
nonzero one). -/
theorem markPersistentRc_ne {rc : Int} (h : hasRc rc = true) : (0 : Int) ≠ rc := by
  simp only [hasRc, bne_iff_ne, ne_eq] at h; omega

/-- The objects a marking marks are exactly those whose entry it
changes. -/
theorem EnvMark.mem_iff {M : List Nat} {s : GState} {V' : AllocView} {rd' : ByteReader}
    {L' : List InFlight} (h : EnvMark A M s V' rd' L') (c : Nat) :
    c ∈ M ↔ V'.heap c ≠ s.V.heap c := by
  refine ⟨fun hc => ?_, fun hne => Classical.byContradiction fun hc => hne (h.heap_eq hc)⟩
  cases h with
  | markMt _ _ _ _ hM hm =>
    obtain ⟨o, ho, hu⟩ := hM.live hc
    obtain ⟨M', hM', rfl, -⟩ := hm.ok
    dsimp only
    rw [LeanHeap.markRc_of_mem ((hM.mem_iff hM' c).mp hc) ho, ho]
    intro e
    have := congrArg (fun x => x.map (·.1.rc)) e
    simp at this
    exact (markMtRc_ne hu).1 this
  | markPersistent _ _ _ hM hm =>
    obtain ⟨o, ho, hu⟩ := hM.live hc
    obtain ⟨M', hM', rfl, -⟩ := hm.ok
    dsimp only
    rw [LeanHeap.markRc_of_mem ((hM.mem_iff hM' c).mp hc) ho, ho]
    intro e
    have := congrArg (fun x => x.map (·.1.rc)) e
    simp at this
    exact markPersistentRc_ne hu this

/-- **The reset ledger is exact**: any two markings of the same
transition (from `s`, to the heap `V'.heap`), whatever their arguments,
supports and marked lists, leave ledgers that are permutations of each
other. The marked set is the set of changed entries (`EnvMark.mem_iff`),
so the marked lists are permutations (both duplicate-free); a reset's
correction (`resetGap`) counts the edges over a support, the same over
every support (`edgesFrom_support`); and a `lean_mark_persistent` and a
`lean_mark_mt` of the same transition mark nothing (one writes 0, the
other never), so the corrections are empty. -/
theorem EnvMark.ledger_perm {M M' : List Nat} {s : GState} {V' V'' : AllocView}
    {rd' rd'' : ByteReader} {L₁ L₂ : List InFlight} (h : EnvMark A M s V' rd' L₁)
    (h' : EnvMark A M' s V'' rd'' L₂) (hV : V''.heap = V'.heap) : L₁.Perm L₂ := by
  have hmem : ∀ c, c ∈ M ↔ c ∈ M' := fun c => by rw [h.mem_iff, h'.mem_iff, hV]
  have hnd : ∀ {M L' V' rd'}, EnvMark A M s V' rd' L' → M.Nodup := fun h => by
    cases h with
    | markMt _ _ _ _ hM _ => exact hM.nodup
    | markPersistent _ _ _ hM _ => exact hM.nodup
  have hp : M.Perm M' := (List.perm_ext_iff_of_nodup (hnd h) (hnd h')).mpr hmem
  -- a `lean_mark_mt` and a `lean_mark_persistent` of the same transition mark nothing
  have hcross : ∀ {M M' V' V'' rd' rd'' S w w'}, MarkSet isUnshared s.V.heap w M →
      MarkMt w s.V s.rd (.ok (V', rd')) → MarkSet hasRc s.V.heap w' M' →
      MarkPersistent w' s.V s.rd (.ok (V'', rd'')) → V''.heap = V'.heap →
      markResetLedger s.V.heap S s.held s.L M = [] := by
    intro M M' V' V'' rd' rd'' S w w' hM hm hM' hm' hV
    refine markResetLedger_eq_nil fun c hc o ho => ?_
    exfalso
    obtain ⟨o₀, ho₀, hu⟩ := hM.live hc
    rw [ho] at ho₀; cases ho₀
    obtain ⟨M₁, hM₁, e₁, -⟩ := hm.ok
    obtain ⟨M₂, hM₂, e₂, -⟩ := hm'.ok
    have h1 : V'.heap c = some ({ o.1 with rc := markMtRc o.1.rc }, o.2) := by
      rw [e₁]
      exact LeanHeap.markRc_of_mem ((hM.mem_iff hM₁ c).mp hc) ho
    rw [← hV, e₂] at h1
    dsimp only at h1
    by_cases hc₂ : c ∈ M₂
    · rw [LeanHeap.markRc_of_mem hc₂ ho] at h1
      have := congrArg (fun x => x.map (·.1.rc)) h1
      simp at this
      exact (markMtRc_ne hu).2 this.symm
    · rw [LeanHeap.markRc_of_not_mem hc₂, ho] at h1
      have := congrArg (fun x => x.map (·.1.rc)) h1
      simp at this
      exact (markMtRc_ne hu).1 this.symm
  cases h with
  | @markMt w S _ _ _ hS hM hm =>
    cases h' with
    | @markMt w' S' _ _ _ hS' hM' hm' =>
      refine List.Perm.append_left _ ?_
      have e : markResetLedger s.V.heap S s.held s.L M' = markResetLedger s.V.heap S' s.held s.L M' := by
        unfold markResetLedger resetGap
        simp only [edgesFrom_support hS hS']
      rw [← e]
      exact hp.filterMap _
    | markPersistent _ _ _ hM' hm' =>
      rw [hcross hM hm hM' hm' hV, List.append_nil]
  | markPersistent _ _ _ hM hm =>
    cases h' with
    | markPersistent => exact .refl _
    | markMt _ _ _ _ hM' hm' =>
      rw [hcross hM' hm' hM hm hV.symm, List.append_nil]

/-- A step that leaves the objects of `Q` as they are is a `Rely` step. -/
theorem Rely.of_eq {Q : Nat → Prop} {hc : Nat → Nat} {H H' : LeanHeap}
    (he : ∀ a, Q a → H' a = H a) : Rely Q hc H H' := by
  intro a ha
  have e := he a ha
  refine ⟨by unfold SameShape; rw [e], fun o o' ho ho' => ?_⟩
  rw [e, ho] at ho'; cases ho'; exact ⟨rfl, RelyCount.refl _ _⟩

/-! ## The ledgers the steps leave -/

/-- How a step of the modelled runtime changes the ledger: it appends
skips (`skippedDrop`, `skippedInc`) and corrections of `lean_mark_mt`'s
resets of objects of `R` (`reset`), or it frees the object at `q` and
the `stale` entries of its slots go with it (`s.L.filter`). In either
case no transfer begins or ends: the pending entries and the ghosts
are those before it, the `stale` entries of an object still allocated
after it are those it had, and the corrections of objects outside `R`
are those before it. -/
def LedgerStep (R : Nat → Prop) (L L' : List InFlight) (H' : LeanHeap) : Prop :=
  (∃ L₂, L' = L ++ L₂ ∧ ∀ x ∈ L₂, (∃ a, x = .skippedDrop a) ∨ (∃ a, x = .skippedInc a) ∨
      ∃ a d, x = .reset a d ∧ R a) ∨
    ∃ q, L' = L.filter (fun x => x.src ≠ some q) ∧ H' q = none

variable {R : Nat → Prop}

theorem LedgerStep.refl (L : List InFlight) (H' : LeanHeap) : LedgerStep R L L H' :=
  .inl ⟨[], by simp, by simp⟩

theorem LedgerStep.incPending {L L' : List InFlight} {H' : LeanHeap} (h : LedgerStep R L L' H')
    (a : Nat) : L'.count (.incPending a) = L.count (.incPending a) := by
  rcases h with ⟨L₂, rfl, h₂⟩ | ⟨q, rfl, -⟩
  · have h0 : L₂.count (.incPending a) = 0 := List.count_eq_zero_of_not_mem fun hm => by
      rcases h₂ _ hm with ⟨b, hb⟩ | ⟨b, hb⟩ | ⟨b, d, hb, -⟩ <;> cases hb
    rw [List.count_append, h0, Nat.add_zero]
  · exact List.count_filter (by simp [InFlight.src])

theorem LedgerStep.stale {L L' : List InFlight} {H' : LeanHeap} (h : LedgerStep R L L' H')
    {y : Nat} (hy : (H' y).isSome) (z : Nat) : L'.count (.stale y z) = L.count (.stale y z) := by
  rcases h with ⟨L₂, rfl, h₂⟩ | ⟨q, rfl, hq⟩
  · have h0 : L₂.count (.stale y z) = 0 := List.count_eq_zero_of_not_mem fun hm => by
      rcases h₂ _ hm with ⟨b, hb⟩ | ⟨b, hb⟩ | ⟨b, d, hb, -⟩ <;> cases hb
    rw [List.count_append, h0, Nat.add_zero]
  · have : y ≠ q := fun e => by subst e; rw [hq] at hy; cases hy
    exact List.count_filter (by simp [InFlight.src, this])

/-- A correction after a `LedgerStep` of an object outside `R` was there
before it. -/
theorem LedgerStep.reset {L L' : List InFlight} {H' : LeanHeap} (h : LedgerStep R L L' H')
    {a : Nat} (ha : ¬ R a) {d : Int} (hx : .reset a d ∈ L') : .reset a d ∈ L := by
  rcases h with ⟨L₂, rfl, h₂⟩ | ⟨q, rfl, -⟩
  · rcases List.mem_append.mp hx with hx | hx
    · exact hx
    · rcases h₂ _ hx with ⟨b, hb⟩ | ⟨b, hb⟩ | ⟨b, d', hb, hR⟩
      · cases hb
      · cases hb
      · cases hb; exact absurd hR ha
  · exact (List.mem_filter.mp hx).1

/-- Each primitive's ledger is a `LedgerStep` (by its shape alone): it
adds no correction. -/
theorem Prim.ledger {c p : Nat → Nat} {s : GState} {V' : AllocView} {rd' : ByteReader}
    {L' : List InFlight} (h : Prim A c p s V' rd' L') : LedgerStep R s.L L' V'.heap := by
  cases h with
  | incRefN => exact .inl ⟨_, rfl, fun x hx => .inr (.inl ⟨_, (List.mem_replicate.mp hx).2⟩)⟩
  | decRefLive =>
    refine .inl ⟨_, rfl, fun x hx => ?_⟩
    split at hx
    · exact .inl ⟨_, List.mem_singleton.mp hx⟩
    · cases hx
  | decRef _ _ hL => exact .inl ⟨_, rfl, fun x hx => let ⟨c, _, e, _⟩ := hL x hx; .inl ⟨c, e⟩⟩
  | decRefCold _ _ _ hL => exact .inl ⟨_, rfl, fun x hx => let ⟨c, _, e, _⟩ := hL x hx; .inl ⟨c, e⟩⟩
  | freeObject _ _ hf =>
    obtain ⟨o, n, -, -, rfl, -⟩ := hf
    exact .inr ⟨_, rfl, by simp [AllocView.freeObj, LeanHeap.erase]⟩
  | miFree hp _ hf =>
    rcases hf with ⟨n, hn, -⟩ | hf
    · exact absurd rfl (hp.2.2 _ hn)
    · obtain ⟨o, n, -, -, rfl, -⟩ := hf
      exact .inr ⟨_, rfl, by simp [AllocView.freeObj, LeanHeap.erase]⟩
  | copySarray _ _ _ hL => exact .inl ⟨_, rfl, fun x hx => let ⟨c, e⟩ := hL x hx; .inl ⟨c, e⟩⟩
  | copyString _ _ _ hL => exact .inl ⟨_, rfl, fun x hx => let ⟨c, e⟩ := hL x hx; .inl ⟨c, e⟩⟩
  | copyArray _ _ _ _ hL _ =>
    exact .inl ⟨_, rfl, fun x hx =>
      (hL x hx).elim fun c e => e.elim (fun e => .inr (.inl ⟨c, e⟩)) fun e => .inl ⟨c, e⟩⟩
  | sarrayEnsure _ _ _ hL _ => exact .inl ⟨_, rfl, fun x hx => let ⟨c, e⟩ := hL x hx; .inl ⟨c, e⟩⟩
  | stringEnsure _ _ _ hL _ => exact .inl ⟨_, rfl, fun x hx => let ⟨c, e⟩ := hL x hx; .inl ⟨c, e⟩⟩
  | arrayEnsure _ _ _ _ hL _ =>
    exact .inl ⟨_, rfl, fun x hx =>
      (hL x hx).elim fun c e => e.elim (fun e => .inr (.inl ⟨c, e⟩)) fun e => .inl ⟨c, e⟩⟩

/-- A step records a skipped increment only of an object it leaves at
an untracked count, at `LEAN_RC_STICKY_DROP` or below:
`lean_inc_ref_n` skips only at a frozen count, or when its chunked
increment reaches `LEAN_RC_STICKY` (`incSkipped`), and the array copy's
increments are `lean_inc_ref`s. Every primitive step has it, from its
exact skip ledger (`Prim.skipsUntracked`). -/
def SkipsUntracked (L L' : List InFlight) (H' : LeanHeap) : Prop :=
  ∀ a o, L.count (.skippedInc a) < L'.count (.skippedInc a) → H' a = some o →
    o.1.rc ≤ Layout.rcStickyDrop

theorem SkipsUntracked.refl (L : List InFlight) (H' : LeanHeap) : SkipsUntracked L L H' :=
  fun _ _ h _ => absurd h (Nat.lt_irrefl _)

/-- Skips of drops alone record no skipped increment. -/
theorem SkipsUntracked.of_drops {L L₂ : List InFlight} {H' : LeanHeap}
    (h : ∀ x ∈ L₂, ∃ c, x = .skippedDrop c) : SkipsUntracked L (L ++ L₂) H' := by
  intro a o hlt _
  have h0 : L₂.count (.skippedInc a) = 0 := List.count_eq_zero_of_not_mem fun hm => by
    obtain ⟨c, hc⟩ := h _ hm; cases hc
  rw [List.count_append, h0, Nat.add_zero] at hlt
  exact absurd hlt (Nat.lt_irrefl _)

/-- A skipped increment of `lean_inc_ref_n` leaves the count untracked,
at `LEAN_RC_STICKY_DROP` or below: it skips only at a frozen count,
which it leaves, or when its chunked increment reaches `LEAN_RC_STICKY`. -/
theorem incRefN_le_stickyDrop {rc : Int} {n : Nat} (hr : RcRange rc) (h : 0 < incSkipped rc n) :
    incRefN rc n ≤ Layout.rcStickyDrop := by
  unfold incSkipped at h
  split at h
  · next m m' h1 h2 =>
    have k1 := rawCount_some h1
    have k2 := rawCount_some h2
    simp only [RcRange] at hr
    have frozen : ¬ 0 < rc → ¬ isUnstuckMt rc = true → rc ≤ Layout.rcStickyDrop := fun h0 hu => by
      have hs : rc ≤ Layout.rcSticky := Int.not_lt.mp fun hlt => hu (by
        simp only [isUnstuckMt, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨by omega, hlt⟩)
      simp only [Layout.rcSticky, Layout.rcStickyDrop] at hs ⊢; omega
    revert k2
    unfold incRefN
    by_cases hn : n > Layout.rcIncMax
    · simp only [hn, ite_true, incRefHugeN]
      by_cases h0 : 0 < rc
      · simp only [h0, ite_true]
        split
        · intro k2
          simp only [Layout.rcStuckSt, Layout.intMin, Layout.rcIncMax] at k2; omega
        · intro k2; omega
      · simp only [h0, ite_false]
        by_cases hu : isUnstuckMt rc = true
        · have hb := incRefHugeMt_bound (n := n) hu
          intro k2
          simp only [Layout.rcStuckSt, Layout.rcSticky, Layout.rcStickyDrop, Layout.intMin,
            Layout.rcIncMax] at hb k1 k2 ⊢
          omega
        · rw [incRefHugeMt_of_not hu]; intro _
          exact frozen h0 hu
    · simp only [hn, ite_false]
      by_cases h0 : 0 < rc
      · simp only [h0, ite_true]
        intro k2
        simp only [wrap32, Layout.rcStuckSt, Layout.intMin, Layout.intMax,
          Layout.rcIncMax] at hn hr k1 k2 ⊢
        omega
      · simp only [h0, ite_false]
        by_cases hu : isUnstuckMt rc = true
        · simp only [hu, ite_true]
          intro k2
          simp only [isUnstuckMt, Bool.and_eq_true, decide_eq_true_eq] at hu
          simp only [wrap32, Layout.rcStuckSt, Layout.rcSticky, Layout.intMin,
            Layout.rcIncMax] at hn hu k1 k2 ⊢
          omega
        · simp only [hu]; intro _
          exact frozen h0 hu
  · omega

/-- Successive `lean_inc` calls that skip leave the count untracked, at
`LEAN_RC_STICKY_DROP` or below: the skipping one does, and the later ones
do not raise it (`MtMove`). -/
theorem incIter_le_stickyDrop {rc : Int} (hr : RcRange rc) {k : Nat} (h : 0 < incEachSkipped rc k) :
    incIter rc k ≤ Layout.rcStickyDrop := by
  induction k with
  | zero => simp [incEachSkipped] at h
  | succ k ih =>
    simp only [incEachSkipped] at h
    show incRefN (incIter rc k) 1 ≤ _
    by_cases h' : 0 < incEachSkipped rc k
    · have hle := ih h'
      have := ((mtMove_incRefN (incIter rc k) 1)
        (by simp only [Layout.rcStickyDrop, Layout.intMin] at hle; omega)).2.2 hle
      omega
    · exact incRefN_le_stickyDrop (incIter_countStep hr k).2 (by omega)

/-- The array copy's skipped increments are of counts it leaves
untracked: a positive `IncEachSkips` count leaves the element at
`LEAN_RC_STICKY_DROP` or below after its increments, and the final drop
(an `RCMove`) does not raise it from there, or frees the element. -/
theorem CopyArraySkips.skipsUntracked {held own : Nat → Nat} {L : List InFlight} {D : List Nat}
    {E : RuntimeEnv A} {a r : Nat} {expand : Bool} {V V' : AllocView} {rd rd' : ByteReader}
    {L₂ : List InFlight} (hp : CopyArrayPreGlobal A held own L D a expand V rd)
    (hext : ∀ c o, V.heap c = some o → 8 ≤ o.extent)
    (hrange : ∀ c o, V.heap c = some o → RcRange o.1.rc)
    (hc : CopyExpandArray E a expand V rd (.ok (r, V', rd')))
    (hS : CopyArraySkips V.heap V'.heap a r L₂) : SkipsUntracked L (L ++ L₂) V'.heap := by
  obtain ⟨hdr, cap, elems, ha₀, -, -, -, -, -, -, -, -, hr₀, -⟩ := hp.copy_skips hext hrange hc
  intro b ob hlt hb
  rw [List.count_append] at hlt
  obtain ⟨oa, ha, h1, h2⟩ := hS
  rw [ha₀] at ha; cases ha
  by_cases e1 : hdr.rc = 1
  · rw [h1 e1] at hlt; simp at hlt
  obtain ⟨o, ho, L₃, L₄, hI, hS₄, hperm⟩ := h2 e1
  rw [hr₀] at ho; cases ho
  have hc₃ : L₂.count (.skippedInc b) = L₃.count (.skippedInc b) := by
    rw [hperm.count_eq, List.count_append,
      List.count_eq_zero_of_not_mem (l := L₄) (fun hm => by obtain ⟨c, e⟩ := hS₄.mem hm; cases e),
      Nat.add_zero]
  rw [hI.2 b] at hc₃
  cases hb₀ : (V.heap.set r (copyArrayObj hdr (expandCap cap expand) elems)) b with
  | none => rw [hb₀] at hc₃; simp only [Option.map_none, Option.getD_none] at hc₃; omega
  | some ob₀ =>
    rw [hb₀] at hc₃
    simp only [Option.map_some, Option.getD_some] at hc₃
    have hrange₀ : RcRange ob₀.1.rc := by
      by_cases ebr : b = r
      · subst ebr
        simp only [LeanHeap.set, ite_true, Option.some.injEq] at hb₀
        subst hb₀
        show RcRange 1
        simp only [RcRange, Layout.intMin, Layout.intMax]; omega
      · simp only [LeanHeap.set, ebr, ite_false] at hb₀
        exact hrange _ _ hb₀
    have hle := incIter_le_stickyDrop hrange₀
      (k := (copyArrayObj hdr (expandCap cap expand) elems).2.refs.count b) (by omega)
    obtain ⟨hdr', cap', elems', ha', -, rd₁, -, -, hrest⟩ := hc
    rw [ha₀] at ha'; cases ha'
    simp only [e1, ↓reduceIte] at hrest
    obtain ⟨V₂, rd₂, hinc, hdec⟩ := hrest
    obtain ⟨k, hk⟩ : ∃ k, k = (copyArrayObj hdr (expandCap cap expand) elems).2.refs.count b :=
      ⟨_, rfl⟩
    rw [← hk] at hle
    have hV₂ : V₂.heap b = some ({ ob₀.1 with rc := incIter ob₀.1.rc k }, ob₀.2) := by
      rw [hinc.1]
      simp only [AllocView.addObj, hb₀, Option.map_some, hk]; rfl
    obtain ⟨-, hmv⟩ := hdec.rcMove.2.2 b _ ob hV₂ hb
    have := (hmv (by simp only [Layout.rcStickyDrop, Layout.intMin] at hle ⊢; omega)).2.2 hle
    exact Int.le_trans this hle

/-- **Every primitive records skipped increments only at untracked
counts**, from the exact skip ledgers `Prim` carries: the drops', the
scalar copies' and their `ensure_exclusive`'s skips are all of drops; a
free filters the ledger; `lean_inc_ref_n` skips only when it leaves the
count at `LEAN_RC_STICKY_DROP` or below (`incRefN_le_stickyDrop`); and
the array copy's skipped increments are `IncEachSkips`'s, of elements
the increments leave there and the final drop does not raise
(`CopyArraySkips.skipsUntracked`). -/
theorem Prim.skipsUntracked {c p : Nat → Nat} {s : GState} {V' : AllocView} {rd' : ByteReader}
    {L' : List InFlight} (h : Prim A c p s V' rd' L') : SkipsUntracked s.L L' V'.heap := by
  cases h with
  | @incRefN _ a n o _ _ _ ho hr _ _ _ hi =>
    intro b ob hlt hb
    rw [List.count_append, List.count_replicate] at hlt
    split at hlt
    · next e =>
      have e : a = b := by simpa using e
      subst e
      obtain ⟨o', ho', rfl, -, -⟩ := hi
      rw [ho] at ho'; cases ho'
      simp only [LeanHeap.setRc, ite_true, ho, Option.map_some, Option.some.injEq] at hb
      subst hb
      exact incRefN_le_stickyDrop hr (by omega)
    · omega
  | decRefLive =>
    refine SkipsUntracked.of_drops fun x hx => ?_
    split at hx
    · exact ⟨_, List.mem_singleton.mp hx⟩
    · cases hx
  | decRef _ _ hL => exact SkipsUntracked.of_drops fun x hx => let ⟨c, _, e, _⟩ := hL x hx; ⟨c, e⟩
  | decRefCold _ _ _ hL =>
    exact SkipsUntracked.of_drops fun x hx => let ⟨c, _, e, _⟩ := hL x hx; ⟨c, e⟩
  | freeObject =>
    intro b _ hlt _
    exact absurd hlt (Nat.not_lt.mpr (List.filter_sublist.count_le _))
  | miFree =>
    intro b _ hlt _
    exact absurd hlt (Nat.not_lt.mpr (List.filter_sublist.count_le _))
  | copySarray _ _ _ hL => exact SkipsUntracked.of_drops hL
  | copyString _ _ _ hL => exact SkipsUntracked.of_drops hL
  | sarrayEnsure _ _ _ hL => exact SkipsUntracked.of_drops hL
  | stringEnsure _ _ _ hL => exact SkipsUntracked.of_drops hL
  | copyArray hp hext hrange hc _ _ hS => exact CopyArraySkips.skipsUntracked hp hext hrange hc hS
  | arrayEnsure hp hext hrange he _ _ hS =>
    obtain ⟨hG, hown, ha, hdr, cap, elems, ho, hx, hcp⟩ := hp
    obtain ⟨o, ho', hm⟩ := he
    rw [ho] at ho'; cases ho'
    split at hm
    · next hrc =>
      obtain ⟨oa, ha', h1, -⟩ := hS
      rw [ho] at ha'; cases ha'
      rw [h1 hrc, List.append_nil]; exact .refl _ _
    · next hrc => exact CopyArraySkips.skipsUntracked (hcp hrc) hext hrange hm hS

/-! ## Reachability through owning edges -/

/-- Reachability through owning edges: from `roots`, along an edge
`y → x` of an object `y` that is not all `stale` (`y` holds more slots
to `x` than the ledger's `stale` entries from `y` to `x`), to targets
satisfying `P`. A `stale` slot's ownership is elsewhere (its drop begun
or done, or its value moved), so it is not followed: a thread reaches
an object only through the references it holds and the owning edges of
what it reaches. Under the global invariant every target of an owning
edge is allocated (`OwnedReach.isSome`), since every edge to an address
without an object is `stale`. -/
inductive OwnedReach (H : LeanHeap) (L : List InFlight) (P roots : Nat → Prop) : Nat → Prop
  | root {a : Nat} : roots a → OwnedReach H L P roots a
  | edge {y x : Nat} {o : Obj} : OwnedReach H L P roots y → H y = some o →
      L.count (.stale y x) < o.2.refs.count x → P x → OwnedReach H L P roots x

/-- Under the global invariant, what owning edges reach from allocated
roots is allocated. -/
theorem OwnedReach.isSome {H : LeanHeap} {held : Nat → Nat} {L : List InFlight} {D : List Nat}
    {P roots : Nat → Prop} (hG : GlobalCount H held L D) (hr : ∀ r, roots r → (H r).isSome)
    {x : Nat} (h : OwnedReach H L P roots x) : (H x).isSome := by
  induction h with
  | root h => exact hr _ h
  | @edge y x o _ ho hlt _ _ =>
    cases hx : H x with
    | none => have := (hG.unref (.inr hx)).2.2 y o ho; omega
    | some _ => rfl

/-! ## Other threads' steps -/

/-- What the caller's references retain: by owning edges (`OwnedReach`),
through any objects, from an address of which the caller holds a
reference (`1 ≤ hf r`). -/
abbrev Retained (hf : Nat → Nat) (g : GState) : Nat → Prop :=
  OwnedReach g.V.heap g.L (fun _ => True) fun r => 1 ≤ hf r

/-- The slot writes of shared objects that are not RC primitives, by
the lifecycle each kind's slots follow in the runtime; the kind and size
are kept, and the header with them (the write is `(o.1, b')`):
- `ref`: a ref's `m_value` replaced by any word (`lean_st_ref_set`,
  `lean_st_ref_swap`, `lean_st_ref_take`'s null, and `lean_st_ref_get`'s
  exchange of it with null and back, io.cpp:1500-1603);
- `thunkClaim`: an unforced thunk's `m_closure` taken (`m_closure`'s
  exchange with null in `lean_thunk_get_core`), its `m_value` null;
- `thunkValue`: the claimed thunk's `m_value` set, once, to its result.
A null slot is the word 0, which `ObjBody.refs` skips for refs and
thunks. Tasks have no slot write: a pending task's `m_value` is null,
and a task's slot is a mandatory one (`ObjBody.refs` counts a 0 there as
an edge to address 0), so under `GlobalInv` every task of the heap is
completed, and its result is never rewritten; `resolve_core`, a pending
task's completion, is no step of this model (`EnvStep`'s docstring).
External objects have no slots. -/
inductive SlotWrite : ObjBody → ObjBody → Prop
  | ref {size v v' : Nat} : SlotWrite (.sealed .ref size [v]) (.sealed .ref size [v'])
  | thunkClaim {size cl : Nat} : cl ≠ 0 →
      SlotWrite (.sealed .thunk size [0, cl]) (.sealed .thunk size [0, 0])
  | thunkValue {size r : Nat} : r ≠ 0 →
      SlotWrite (.sealed .thunk size [0, 0]) (.sealed .thunk size [r, 0])


/-- A marking's ledger is a `LedgerStep` adding corrections of marked
objects alone, and it records no skipped increment. -/
theorem EnvMark.ledger {M : List Nat} {s : GState} {V' : AllocView} {rd' : ByteReader}
    {L' : List InFlight} (h : EnvMark A M s V' rd' L') :
    LedgerStep (· ∈ M) s.L L' V'.heap ∧ SkipsUntracked s.L L' V'.heap := by
  cases h with
  | @markMt w S _ _ _ _ _ _ =>
    refine ⟨.inl ⟨_, rfl, fun x hx => ?_⟩, fun a o hlt _ => ?_⟩
    · obtain ⟨c, hc, -, -, rfl⟩ := markResetLedger_mem hx
      exact .inr (.inr ⟨c, _, rfl, hc⟩)
    · have h0 : (markResetLedger s.V.heap S s.held s.L M).count (.skippedInc a) = 0 :=
        List.count_eq_zero_of_not_mem fun hm => by
          obtain ⟨c, -, -, -, e⟩ := markResetLedger_mem hm; cases e
      rw [List.count_append, h0, Nat.add_zero] at hlt
      omega
  | markPersistent => exact ⟨.refl _ _, .refl _ _⟩


/-- A step another thread takes, relative to the call's protected
objects `Q`, consuming the thread's references `c` and producing `p`:
- a modelled RC primitive (`EnvPrim`; its skipped increments are of
  untracked counts, `Prim.skipsUntracked`);
- a marking (`EnvMark`) whose marked objects are outside `Q` (the
  quiescence premise: no other thread reaches the marked graph, and the
  caller reaches `Q`);
- an assumed step (trusted, docs/TRUST.md): a write by another thread to
  objects it holds exclusively that is not an RC primitive (a
  constructor's fields being set, an in-place update after
  `ensure_exclusive`), or an allocation and initialisation of its own
  objects: every object it changes was absent or held by that thread
  alone (`GlobalExclusive` for its references `own`, among the
  threads'); an object it allocates, and each block or pending block it
  records, is apart from every object, pending block and block before
  it (`AllocView.Apart`), and it frees nothing (a free is a `Prim`). It
  keeps the count of every object that stays (a count changes only by
  an RC primitive), every allocation record (`blocks`), and every
  pending block, unless it became an allocation record. It
  keeps the global invariant, the ledger and the deletion list (it is
  not an RC adjustment), and changes the threads' holdings by its own
  consumed and produced references. These are the steps of the
  interference premise this file does not derive; that the bytes it
  writes are those objects' own is not stated (the heap-level `Rely`
  reads no bytes);
- a slot write (`SlotWrite`, by each kind's lifecycle) by another thread
  to an object it may share, not being deleted (an `IO.Ref`'s set, swap,
  take or get, a thunk's forcing), its header kept, of an object outside
  `Q` that the caller does not retain (`Retained hf`: the caller's
  retained objects keep their bodies). The transfers are per slot: every
  reference the old slots held is the thread's produced reference (`p`),
  every one the new slots hold is consumed (`c`, held), so a swap of a
  slot's value for the same value consumes the writer's reference and
  returns the slot's. No slot written is `stale`. A reference stored
  into a shared object (count 0 or below) is to a shared one, marked
  before (`lean_st_ref_swap` and `lean_st_ref_set` call `lean_mark_mt`
  first, io.cpp:1576-1603, a `mark` step). The ledger and the deletion
  list are kept, and the global invariant follows (`EnvStep.inv`, by
  `GlobalCount.setBody`); its bytes are not stated.
Not a step: the completion of a pending task (`resolve_core`), by the
scheduler's worker, which reaches the task through its queue without a
reference (`lean_task_spawn`'s `keep_alive = false`). A pending task's
null `m_value` is not represented (`SlotWrite`), so a state of the
global invariant has none, and runs with a pending task are outside
this.
None of them is asked anything of the state after it about `Q`: that
they leave `Q` as `Rely` allows follows from the ownership discipline
(`Discipline`) and the rules of `OtherStep`. -/
inductive EnvStep (A : AddrProfile) (Q : Nat → Prop) (hf : Nat → Nat) :
    (Nat → Nat) → (Nat → Nat) → GState → GState → Prop
  | prim {c p : Nat → Nat} {s s' : GState} : EnvPrim A c p s s' → EnvStep A Q hf c p s s'
  | mark {M : List Nat} {s s' : GState} : EnvMark A M s s'.V s'.rd s'.L → s'.held = s.held →
      s'.D = s.D → (∀ x ∈ M, ¬ Q x) → EnvStep A Q hf (fun _ => 0) (fun _ => 0) s s'
  | assumed {c p own : Nat → Nat} {s s' : GState} : (∀ q, own q ≤ s.held q) →
      (∀ x, s'.V.heap x ≠ s.V.heap x → s.V.heap x = none ∨ GlobalExclusive s.V.heap s.held own s.L x) →
      s'.held = (fun q => s.held q + p q - c q) → (∀ q, c q ≤ s.held q) → (s.Inv → s'.Inv) →
      s'.L = s.L → s'.D = s.D →
      (∀ x o', s.V.heap x = none → s'.V.heap x = some o' → s.V.Apart x o'.extent) →
      (∀ x o, s.V.heap x = some o → ∃ o', s'.V.heap x = some o') →
      (∀ b ∈ s'.V.blocks, b ∉ s.V.blocks → s.V.Apart b.1 b.2) →
      (∀ b ∈ s'.V.pending, b ∉ s.V.pending → s.V.Apart b.1 b.2) →
      (∀ x o o', s.V.heap x = some o → s'.V.heap x = some o' → o'.1.rc = o.1.rc) →
      (∀ b ∈ s.V.blocks, b ∈ s'.V.blocks) →
      (∀ b ∈ s.V.pending, b ∈ s'.V.pending ∨ b ∈ s'.V.blocks) →
      EnvStep A Q hf c p s s'
  | write {c p : Nat → Nat} {s s' : GState} {x : Nat} {o : Obj} {b : ObjBody} :
      s.V.heap x = some o → SlotWrite o.2 b → x ∉ s.D → ¬ Q x → ¬ Retained hf s x →
      s'.V = { s.V with heap := s.V.heap.set x (o.1, b) } →
      (∀ y, c y = b.refs.count y) → (∀ y, p y = o.2.refs.count y) →
      (∀ y, c y ≤ s.held y) → s'.held = (fun y => s.held y + p y - c y) →
      (∀ y, s.L.count (.stale x y) = 0) → s'.L = s.L → s'.D = s.D →
      (o.1.rc ≤ 0 → ∀ y, 0 < c y → ∃ oy, s.V.heap y = some oy ∧ oy.1.rc ≤ 0) →
      EnvStep A Q hf c p s s'

theorem EnvStep.inv {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : GState} (h : EnvStep A Q hf c p s s')
    (hinv : s.Inv) : s'.Inv := by
  cases h with
  | prim h => exact h.inv
  | mark hm h1 h3 _ =>
    have := hm.inv hinv
    unfold GState.Inv; rw [h1, h3]; exact this
  | assumed _ _ _ _ hi _ _ _ _ _ _ _ _ _ => exact hi hinv
  | @write _ _ _ _ x o b hx _ _ _ _ hV hc hp hle hheld hst hL hD _ =>
    obtain ⟨hG, hblk⟩ := hinv
    unfold GState.Inv; rw [hV, hheld, hL, hD]
    refine ⟨hG.setBody hx b (fun y => ?_) (fun y hy hU => ?_) (fun src y => ?_), hblk⟩
    · have := hc y; have := hp y; have := hle y
      omega
    · have h1 := hU.2.2 x o hx
      have := hU.1; have := hst y; have := hc y; have := hp y; have := hle y
      refine ⟨by omega, by omega, fun _ hx _ => .inl hx, fun _ => rfl⟩
    · by_cases hs : src = x
      · subst hs; rw [hst y]; exact Nat.zero_le _
      · simp only [LeanHeap.set, hs, ite_false]; exact hG.stale_le src y

theorem EnvStep.held {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : GState}
    (h : EnvStep A Q hf c p s s') : ∀ q, s'.held q = s.held q + p q - c q := by
  cases h with
  | prim h => intro q; rw [h.2.1]
  | mark _ h1 _ _ => intro q; rw [h1]; rfl
  | assumed _ _ h1 _ _ _ _ _ _ _ _ _ _ _ => intro q; rw [h1]
  | write _ _ _ _ _ _ _ _ _ h1 _ _ _ _ => intro q; rw [h1]

theorem EnvStep.consumed_le {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : GState}
    (h : EnvStep A Q hf c p s s') : ∀ q, c q ≤ s.held q := by
  cases h with
  | prim h => exact h.1.consumed_le
  | mark => intro q; exact Nat.zero_le _
  | assumed _ _ _ h _ _ _ _ _ _ _ _ _ _ => exact h
  | write _ _ _ _ _ _ _ _ h _ _ _ _ _ => exact h

theorem EnvStep.deleting {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : GState}
    (h : EnvStep A Q hf c p s s') : s'.D = s.D := by
  cases h with
  | prim h => exact h.2.2.1
  | mark _ _ h _ => exact h
  | assumed _ _ _ _ _ _ h _ _ _ _ _ _ _ => exact h
  | write _ _ _ _ _ _ _ _ _ _ _ _ h _ => exact h

/-- Another thread's step's ledger: a `LedgerStep` adding corrections
of objects outside `Q` alone (a marking's, of what it marks), recording
skipped increments only at untracked counts. -/
theorem EnvStep.ledger {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : GState}
    (h : EnvStep A Q hf c p s s') : ∃ R : Nat → Prop, (∀ a, R a → ¬ Q a) ∧
      LedgerStep R s.L s'.L s'.V.heap ∧ SkipsUntracked s.L s'.L s'.V.heap := by
  cases h with
  | prim h => exact ⟨fun _ => False, fun _ h => h.elim, h.1.ledger, h.1.skipsUntracked⟩
  | mark hm _ _ hQ => exact ⟨(· ∈ _), hQ, hm.ledger⟩
  | assumed _ _ _ _ _ h _ _ _ _ _ _ _ _ =>
    rw [h]; exact ⟨fun _ => False, fun _ h => h.elim, .refl _ _, .refl _ _⟩
  | write _ _ _ _ _ _ _ _ _ _ _ h _ _ =>
    rw [h]; exact ⟨fun _ => False, fun _ h => h.elim, .refl _ _, .refl _ _⟩

/-- A marking changes the count of every object it marks. -/
theorem EnvMark.rc_ne {M : List Nat} {s : GState} {V' : AllocView} {rd' : ByteReader}
    {L' : List InFlight} (h : EnvMark A M s V' rd' L') {c : Nat} (hc : c ∈ M) {o o' : Obj}
    (ho : s.V.heap c = some o) (ho' : V'.heap c = some o') : o'.1.rc ≠ o.1.rc := by
  cases h with
  | markMt _ _ _ _ hM hm =>
    obtain ⟨o₀, ho₀, hu⟩ := hM.live hc
    rw [ho] at ho₀; cases ho₀
    obtain ⟨M', hM', rfl, -⟩ := hm.ok
    dsimp only at ho'
    rw [LeanHeap.markRc_of_mem ((hM.mem_iff hM' c).mp hc) ho] at ho'
    cases ho'
    exact (markMtRc_ne hu).1
  | markPersistent _ _ _ hM hm =>
    obtain ⟨o₀, ho₀, hu⟩ := hM.live hc
    rw [ho] at ho₀; cases ho₀
    obtain ⟨M', hM', rfl, -⟩ := hm.ok
    dsimp only at ho'
    rw [LeanHeap.markRc_of_mem ((hM.mem_iff hM' c).mp hc) ho] at ho'
    cases ho'
    exact markPersistentRc_ne hu

/-- `EnvStep.ledger`, with the objects whose corrections it adds: each
has its count changed by the step (a marking's marked objects). -/
theorem EnvStep.ledger_rc {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : GState}
    (h : EnvStep A Q hf c p s s') : ∃ R : Nat → Prop, (∀ a, R a → ¬ Q a) ∧
      (∀ a o o', R a → s.V.heap a = some o → s'.V.heap a = some o' → o'.1.rc ≠ o.1.rc) ∧
      LedgerStep R s.L s'.L s'.V.heap ∧ SkipsUntracked s.L s'.L s'.V.heap := by
  cases h with
  | prim h =>
    exact ⟨fun _ => False, fun _ h => h.elim, fun _ _ _ h => h.elim, h.1.ledger, h.1.skipsUntracked⟩
  | mark hm _ _ hQ => exact ⟨(· ∈ _), hQ, fun _ _ _ ha ho ho' => hm.rc_ne ha ho ho', hm.ledger⟩
  | assumed _ _ _ _ _ h _ _ _ _ _ _ _ _ =>
    rw [h]; exact ⟨fun _ => False, fun _ h => h.elim, fun _ _ _ h => h.elim, .refl _ _, .refl _ _⟩
  | write _ _ _ _ _ _ _ _ _ _ _ h _ _ =>
    rw [h]; exact ⟨fun _ => False, fun _ h => h.elim, fun _ _ _ h => h.elim, .refl _ _, .refl _ _⟩

/-! ## Exclusive objects across a step -/

/-- Splitting a ledger by a predicate splits its net correction. -/
theorem ledgerAt_filter_add (L : List InFlight) (P : InFlight → Bool) (a : Nat) :
    ledgerAt L a = ledgerAt (L.filter P) a + ledgerAt (L.filter fun x => !P x) a := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    rw [List.filter_cons, List.filter_cons]
    cases hP : P x <;> simp only [Bool.not_false, Bool.not_true, ite_true, ite_false,
      Bool.false_eq_true, ledgerAt_cons, ih] <;> omega

/-- Entries about `a` each of nonnegative weight correct its count by a
nonnegative amount. -/
theorem ledgerAt_nonneg {L : List InFlight} {a : Nat}
    (h : ∀ x ∈ L, x.target = a → 0 ≤ x.weight) : 0 ≤ ledgerAt L a := by
  induction L with
  | nil => simp [ledgerAt_nil]
  | cons x L ih =>
    have := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    rw [ledgerAt_cons]
    by_cases ht : x.target = a
    · have := h x List.mem_cons_self ht; simp only [ht, ite_true]; omega
    · simp only [ht, ite_false]; omega

/-- Filtering out only entries about other objects keeps the net
correction of `a`. -/
theorem ledgerAt_filter_of {L : List InFlight} {Q : InFlight → Bool} {a : Nat}
    (h : ∀ x ∈ L, x.target = a → Q x = true) : ledgerAt (L.filter Q) a = ledgerAt L a := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    have ih := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    rw [List.filter_cons]
    by_cases ht : x.target = a
    · rw [h x List.mem_cons_self ht]; simp only [ite_true, ledgerAt_cons, ih]
    · cases Q x <;> simp only [ledgerAt_cons, ih, ht, ite_false, Bool.false_eq_true, ite_true] <;>
        omega

/-- The entries about `z` that are not `stale`. -/
def notStaleTo (z : Nat) (x : InFlight) : Bool := !(decide (x.target = z) && x.src.isSome)

/-- The owning edges from `w` to `z`: its slots to `z` less its `stale`
entries to `z`. -/
def ownTo (H : LeanHeap) (L : List InFlight) (z w : Nat) : Nat :=
  ((H w).map fun o => o.2.refs.count z).getD 0 - L.count (.stale w z)

theorem sum_map_add' (T : List Nat) (f g : Nat → Nat) :
    (T.map fun w => f w + g w).sum = (T.map f).sum + (T.map g).sum := by
  induction T with
  | nil => rfl
  | cons b T ih => simp only [List.map_cons, List.sum_cons, ih]; omega

/-- Two supports, of the heaps before and after a step, merge into one
covering both. -/
theorem Support.union {H H' : LeanHeap} {S S' : List Nat} (hS : Support H S)
    (hS' : Support H' S') :
    Support H (S ++ S'.filter fun b => b ∉ S) ∧ Support H' (S ++ S'.filter fun b => b ∉ S) := by
  have hnd : (S ++ S'.filter fun b => b ∉ S).Nodup := by
    refine List.nodup_append.mpr ⟨hS.1, hS'.1.filter _, fun a ha b hb e => ?_⟩
    subst e; simp only [List.mem_filter, decide_eq_true_eq] at hb; exact hb.2 ha
  refine ⟨⟨hnd, fun a ha => List.mem_append_left _ (hS.2 a ha)⟩, ⟨hnd, fun a ha => ?_⟩⟩
  by_cases h : a ∈ S
  · exact List.mem_append_left _ h
  · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hS'.2 a ha, by simpa using h⟩)

/-- **A single-threaded count is its owning edges, its held references
and its entries that are not `stale`**: the count equation, each
`stale` entry discounting the edge it is about. -/
theorem GlobalCount.rc_eq_owners {H : LeanHeap} {held : Nat → Nat} {L : List InFlight}
    {D : List Nat} (h : GlobalCount H held L D) {T : List Nat} (hT : Support H T) {z : Nat}
    {o : Obj} (ho : H z = some o) (hrc : 0 < o.1.rc) (hzD : z ∉ D) :
    o.1.rc = (((T.map (ownTo H L z)).sum : Nat) : Int) + held z +
      ledgerAt (L.filter (notStaleTo z)) z := by
  have hst := h.stale_le
  obtain ⟨S, hS, hc, -⟩ := h
  have hcount := hc z o o.1.rc.toNat ho hzD (by simp [rawCount, hrc])
  have he : edgesFrom H S z = edgesFrom H T z := edgesFrom_support hS hT z
  have hsplit := ledgerAt_filter_add L (notStaleTo z) z
  have hgood : ∀ x ∈ L.filter (fun x => !notStaleTo z x), x.target = z →
      ∃ c ∈ T, x = .stale c z := fun x hx hxz => by
    obtain ⟨hx, hp⟩ := List.mem_filter.mp hx
    have hs : x.src.isSome := by
      simp only [notStaleTo, hxz, decide_true, Bool.true_and, Bool.not_not] at hp; exact hp
    obtain ⟨c, rfl⟩ := InFlight.eq_stale hxz hs
    exact ⟨c, stale_mem_support hT (fun src => hst src z) hx, rfl⟩
  have hl := ledgerAt_stale hT.1 hgood
  have hcnt : ∀ c, (L.filter fun x => !notStaleTo z x).count (.stale c z) = L.count (.stale c z) :=
    fun c => List.count_filter (by simp [notStaleTo, InFlight.target, InFlight.src])
  simp only [hcnt] at hl
  have hedge : edgesFrom H T z =
      (T.map (ownTo H L z)).sum + (T.map fun c => L.count (.stale c z)).sum := by
    rw [← sum_map_add' T (ownTo H L z)]
    unfold edgesFrom
    congr 1
    refine List.map_congr_left fun w _ => ?_
    have := hst w z
    simp only [ownTo]
    omega
  have e : ((o.1.rc.toNat : Nat) : Int) = o.1.rc := Int.toNat_of_nonneg (by omega)
  omega

/-- A `LedgerStep` adds, about an object at a tracked single-threaded
count after it and not among its corrected objects, only entries of
nonnegative weight that are not `stale`: skipped drops (a skipped
increment is at an untracked count). -/
theorem LedgerStep.notStale_le {R : Nat → Prop} {L L' : List InFlight} {H' : LeanHeap}
    (hL : LedgerStep R L L' H') (hskip : SkipsUntracked L L' H') {z : Nat} {o : Obj}
    (ho : H' z = some o) (hrc : 0 < o.1.rc) (hR : ¬ R z) :
    ledgerAt (L.filter (notStaleTo z)) z ≤ ledgerAt (L'.filter (notStaleTo z)) z := by
  rcases hL with ⟨L₂, rfl, h₂⟩ | ⟨q, rfl, -⟩
  · rw [List.filter_append, ledgerAt_append]
    have : 0 ≤ ledgerAt (L₂.filter (notStaleTo z)) z := ledgerAt_nonneg fun x hx hxz => by
      rcases h₂ x (List.mem_filter.mp hx).1 with ⟨b, rfl⟩ | ⟨b, rfl⟩ | ⟨b, d, rfl, hb⟩
      · exact show (0 : Int) ≤ 1 by decide
      · simp only [InFlight.target] at hxz; subst hxz
        have hlt : L.count (.skippedInc b) < (L ++ L₂).count (.skippedInc b) := by
          rw [List.count_append]
          have := List.count_pos_iff.mpr (List.mem_filter.mp hx).1
          omega
        have := hskip b o hlt ho
        simp only [Layout.rcStickyDrop, Layout.intMin] at this; omega
      · simp only [InFlight.target] at hxz; subst hxz; exact absurd hb hR
    omega
  · rw [List.filter_filter]
    have e : (L.filter fun x => notStaleTo z x && decide (x.src ≠ some q)) =
        (L.filter (notStaleTo z)).filter fun x => decide (x.src ≠ some q) := by
      rw [List.filter_filter]; congr 1; funext x; exact Bool.and_comm _ _
    rw [e, ledgerAt_filter_of (L := L.filter (notStaleTo z)) (Q := fun x => decide (x.src ≠ some q))
      fun x hx hxz => ?_]
    · exact Int.le_refl _
    · have hp := (List.mem_filter.mp hx).2
      simp only [notStaleTo, hxz, decide_true, Bool.true_and, Bool.not_eq_true',
        Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hp
      simp [hp]

/-- **No new owner**: across a step between states of the global
invariant that keeps a single-threaded object `z` off the deletion
lists, and the threads' references to it, whose ledger is a
`LedgerStep` adding no correction of `z` and recording skipped
increments only at untracked counts, and that keeps every object of a
set `Z` holding each owning edge to `z` before it, every owning edge to
`z` after it is from `Z`: the count equation at `z` leaves room for no
other (`GlobalCount.rc_eq_owners`, `LedgerStep.notStale_le`). -/
theorem GlobalCount.owners_step {H H' : LeanHeap} {held held' : Nat → Nat}
    {L L' : List InFlight} {D D' : List Nat} {R : Nat → Prop} (hG : GlobalCount H held L D)
    (hG' : GlobalCount H' held' L' D') (hL : LedgerStep R L L' H') (hskip : SkipsUntracked L L' H')
    {Z : Nat → Prop} {z : Nat} {o : Obj} (ho : H z = some o) (hrc : 0 < o.1.rc) (hzD : z ∉ D)
    (hzD' : z ∉ D') (hz : H' z = H z) (hh : held' z = held z) (hR : ¬ R z)
    (hkeep : ∀ w, Z w → H' w = H w)
    (hpar : ∀ w ow, H w = some ow → L.count (.stale w z) < ow.2.refs.count z → Z w)
    {w : Nat} {ow : Obj} (hw : H' w = some ow) (hlt : L'.count (.stale w z) < ow.2.refs.count z) :
    Z w := by
  refine Classical.byContradiction fun hZ => ?_
  obtain ⟨S, hS, -⟩ := id hG
  obtain ⟨S', hS', -⟩ := id hG'
  obtain ⟨hT, hT'⟩ := Support.union hS hS'
  have ho' : H' z = some o := by rw [hz, ho]
  have e1 := hG.rc_eq_owners hT ho hrc hzD
  have e2 := hG'.rc_eq_owners hT' ho' hrc hzD'
  have hN := hL.notStale_le hskip ho' hrc hR
  have hf0 : ∀ v, ¬ Z v → ownTo H L z v = 0 := fun v hv => by
    simp only [ownTo]
    cases hv' : H v with
    | none => simp
    | some ov =>
      simp only [Option.map_some, Option.getD_some]
      refine Classical.byContradiction fun hne => hv (hpar v ov hv' (by omega))
  have hfg : ∀ v, Z v → ownTo H' L' z v = ownTo H L z v := fun v hv => by
    simp only [ownTo, hkeep v hv]
    cases hv' : H v with
    | none => simp
    | some ov =>
      rw [hL.stale (show (H' v).isSome by rw [hkeep v hv, hv']; rfl) z]
  have hle := sum_map_le (S := S ++ S'.filter fun b => b ∉ S) (f := fun v => ownTo H L z v + if v = w then 1 else 0)
    (g := ownTo H' L' z) fun v _ => by
      by_cases hv : Z v
      · have : v ≠ w := fun e => hZ (e ▸ hv)
        simp only [this, ite_false, hfg v hv]; omega
      · rw [hf0 v hv]
        by_cases e : v = w
        · subst e; simp only [ite_true, ownTo, hw, Option.map_some, Option.getD_some]; omega
        · simp only [e, ite_false]; omega
  rw [sum_map_add_single hT.1 (hT'.2 w (by rw [hw]; rfl))] at hle
  omega

/-! ## Calls among other threads -/

/-- A state of a call's run: the global state and the call's own
references among the threads' (`mine`). -/
structure RunState where
  g : GState
  mine : Nat → Nat

/-- What the other threads can reach, for a call holding `s.mine` and
its caller `hf`: by owning edges (`OwnedReach`) from an address of
which the threads hold more references than the call and its caller
(`mine r + hf r < held r`: one another thread holds, or borrows from
what it holds), or from a persistent object (count 0: every thread
reaches the persistent objects, through the globals that hold them). -/
abbrev Accessible (hf : Nat → Nat) (s : RunState) : Nat → Prop :=
  OwnedReach s.g.V.heap s.g.L (fun _ => True) fun r =>
    s.mine r + hf r < s.g.held r ∨ ∃ o, s.g.V.heap r = some o ∧ o.1.rc = 0

/-- What the call can reach: by owning edges (`OwnedReach`) from an
address of which the call or its caller holds a reference
(`0 < mine r + hf r`: the caller's borrowed arguments included), or from
a persistent object. -/
abbrev CallAccessible (hf : Nat → Nat) (s : RunState) : Nat → Prop :=
  OwnedReach s.g.V.heap s.g.L (fun _ => True) fun r =>
    0 < s.mine r + hf r ∨ ∃ o, s.g.V.heap r = some o ∧ o.1.rc = 0

/-- An unreferenced object (no thread holds it, beyond `held'`, and each
edge to it is `stale`) that is not persistent is beyond the call's reach,
when the call and its caller hold none of it beyond `held'`. -/
theorem CallAccessible.not_of_unreferenced {hf held' : Nat → Nat} {s : RunState} {y : Nat}
    (hU : Unreferenced s.g.V.heap held' s.g.L y) (hroot : s.mine y + hf y ≤ held' y)
    (hnp : ∀ o, s.g.V.heap y = some o → o.1.rc ≠ 0) : ¬ CallAccessible hf s y := by
  intro h
  cases h with
  | root hr =>
    rcases hr with hr | ⟨o, ho, h0⟩
    · have := hU.1; omega
    · exact hnp o ho h0
  | edge _ hy hlt _ => rw [hU.2.2 _ _ hy] at hlt; exact Nat.lt_irrefl _ hlt

/-- **Where `stale` edges live, beyond the call's reach.** An object
being deleted that is not persistent, or one another thread holds
exclusively (`GlobalExclusive` for references `own` beside the call's
and its caller's), is not `CallAccessible`, under the global invariant
and the references partitioned by thread. (The discipline's
`staleSource` admits more single-threaded sources than the exclusive
ones, at any count, in a private region:
`PrivateRegion.not_callAccessible`.) -/
theorem CallAccessible.not_of_staleSource {hf : Nat → Nat} {s : RunState} (hinv : s.g.Inv)
    (hge : ∀ q, s.mine q + hf q ≤ s.g.held q) {y : Nat}
    (h : (y ∈ s.g.D ∧ ∀ o, s.g.V.heap y = some o → o.1.rc ≠ 0) ∨
      ∃ own : Nat → Nat, (∀ q, s.mine q + hf q + own q ≤ s.g.held q) ∧
        GlobalExclusive s.g.V.heap s.g.held own s.g.L y) :
    ¬ CallAccessible hf s y := by
  rcases h with ⟨hy, hnp⟩ | ⟨own, hown, ⟨oy, hoy, hrc⟩, h1, -, hU⟩
  · exact CallAccessible.not_of_unreferenced (hinv.1.unref (.inl hy)) (hge y) hnp
  · refine CallAccessible.not_of_unreferenced hU ?_ fun o ho => by
      rw [hoy] at ho; cases ho; omega
    have := hown y; simp only [single_self]; omega

/-- **A private region** of other threads' single-threaded objects, for a
call holding `s.mine` whose caller holds `hf`: each object of `P` is
allocated, single-threaded (`0 < rc`) and not being deleted, neither
the call nor its caller holds a reference to it, and every object with
an owning edge into `P` is in `P` (closed under owning-edge parents).
It need not be the whole of a thread's heap: any closed set of such
objects is one. -/
def PrivateRegion (hf : Nat → Nat) (s : RunState) (P : Nat → Prop) : Prop :=
  (∀ z, P z → z ∉ s.g.D ∧ ∃ oz, s.g.V.heap z = some oz ∧ 0 < oz.1.rc) ∧
    (∀ z, P z → s.mine z + hf z = 0) ∧
    ∀ z w ow, P z → s.g.V.heap w = some ow → s.g.L.count (.stale w z) < ow.2.refs.count z → P w

/-- **A private region is beyond the call's reach**: none of its objects
is a root of `CallAccessible` (the call and its caller hold none, and
none is persistent), and an owning edge into it is from it. -/
theorem PrivateRegion.not_callAccessible {hf : Nat → Nat} {s : RunState} {P : Nat → Prop}
    (h : PrivateRegion hf s P) {x : Nat} (hx : P x) : ¬ CallAccessible hf s x := by
  intro hca
  induction hca with
  | root hr =>
    rcases hr with hr | ⟨o, ho, h0⟩
    · have := h.2.1 _ hx; omega
    · obtain ⟨-, oz, hoz, hpos⟩ := h.1 _ hx; rw [ho] at hoz; cases hoz; omega
  | edge _ hy hlt _ ih => exact ih (h.2.2 _ _ _ hx hy hlt)

/-- An object from which a member of a private region is reached through
owning edges is in it. -/
theorem PrivateRegion.mem_of_reach {hf : Nat → Nat} {s : RunState} {P : Nat → Prop}
    (h : PrivateRegion hf s P) {w y : Nat} (hy : P y)
    (hw : OwnedReach s.g.V.heap s.g.L (fun _ => True) (· = w) y) : P w := by
  induction hw with
  | root hr => exact hr ▸ hy
  | edge _ ho hlt _ ih => exact ih (h.2.2 _ _ _ hy ho hlt)

/-- Owning reach from `z`, after an owning path from `w` to `z`, is reach
from `w`. -/
theorem OwnedReach.prepend {H : LeanHeap} {L : List InFlight} {P : Nat → Prop} {w z x : Nat}
    (hw : OwnedReach H L P (· = w) z) (hz : OwnedReach H L P (· = z) x) :
    OwnedReach H L P (· = w) x := by
  induction hz with
  | root hr => exact hr ▸ hw
  | edge _ ho hlt hP ih => exact .edge ih ho hlt hP

/-- **The ownership discipline**, relative to a call holding `s.mine`
whose caller's other references `hf` protect the objects `Q` (trusted:
docs/TRUST.md). The runtime's state is in it at the call's entry; that
each modelled step keeps it is proved (`OwnStep.discipline`,
`OtherStep.discipline`), from the steps' rules.
- `inv`: the global invariant (`GlobalInv`).
- `held_ge`: the references are partitioned by thread: the threads'
  references to `q` include the call's and the caller's.
- `committed`: on an object of `Q` the caller holds, the call's and the
  caller's references are committed: the threads' references to it
  cover theirs and every pending increment of it (`incPending`), which
  is another thread's (an acquisition whose atomic add has not run, the
  acquiring thread's). A pending increment of an edge written before
  its increment (a paused array copy's) is the copying thread's, but is
  not among the references held, so an object of `Q` the caller holds
  with such an increment pending is outside the discipline; any other
  object, of `Q` or not, may have one.
- `present`: every address of `Q` holds an object.
- `notDeleting`: no object of `Q` is on the deletion worklist.
- `skipped`: a skipped increment of an object of `Q` is at an untracked
  count (`LEAN_RC_STICKY_DROP` or below), which no step raises
  (`MtMove`); so on a tracked count of `Q` no acquisition is skipped.
- `undercount`: a correction of an object of `Q` whose count
  undercounts its references (a `reset` entry of a negative weight,
  left by `lean_mark_mt`'s reset of it) is at an untracked count, which
  no step raises: a frozen count, as `lean_mark_mt` leaves it. No step
  adds a correction of `Q` (a marking marks nothing in `Q`).
- `retained`: every multi-threaded object of `Q` is reached from the
  caller's references through owning edges (`Retained`; roots and
  parents need not be in `Q`). Nothing such an object hangs from is
  freed (a root keeps the caller's reference; a parent keeps its body
  and its owning edge), so, by the global invariant's clause that what
  has no object is `Unreferenced`, no step frees it.
- `owned`: a single-threaded object of `Q` is the call's thread's
  alone: the other threads cannot reach it (`Accessible`). A handoff to
  another thread is a marking (`lean_mark_mt`), which needs quiescence
  and does not mark `Q`.
- `staleSource`: the source of every `stale` entry (an object with an
  edge whose ownership is elsewhere, over any object, of `Q` or not) is
  being deleted (whatever its header, which the worklist overwrites:
  a node's `m_rc` may be zeroed, as may a multi-threaded root's by its
  final decrement), or is in a private region (`PrivateRegion`): a set
  of single-threaded objects (`0 < rc`) off the deletion list, none of
  which the call or its caller holds a reference to (`mine + hf` zero),
  closed under owning-edge parents (an object with an owning edge into
  the region is in it). The region is beyond the call's reach
  (`PrivateRegion.not_callAccessible`): no root of the call's is in it,
  and an owning edge into it is from it. The source may be at any
  count, and its references, and the region's owning edges, are other
  threads' (a structure holding an `IO.Ref` field, a ref reached
  through a child). In the runtime a single-threaded object's owning
  parents are single-threaded objects of the same thread, so the
  objects from which the source is reached form such a region whenever
  the call and its caller hold none of them. The runtime writes a
  `stale` edge only in the middle of an operation on its source: by the
  thread that deletes it (`lean_del_core`, the source on the worklist),
  or by the one thread holding it, at any count, between a slot's drop
  and its store (`lean_ctor_release`, `lean_array_uset`,
  `lean_array_uswap`'s middle state, `lean_st_ref_put`'s
  single-threaded path, which drops the old value before it stores the
  new one, `lean_copy_expand_array`'s exclusive path between the copy
  and the source's free), and by the compiled code's reset/reuse, whose
  reset cell keeps the dropped fields as `stale` slots until it is
  reused or freed, across calls. A caller holding such a cell (or a
  reference to a source mid-operation) is in the discipline with that
  reference counted outside `hf` (`hf c = 0`, the reference among the
  other threads' `held` beside the call's): `hf` is the caller's
  references the call may read through, and the caller does not read
  through a cell with `stale` slots during the call. A source with an
  owning ancestor the call or its caller holds is outside this (the
  tests' `not_discipline_parent`). So what the call rules read, from
  the call's and the caller's references and the persistent objects off
  the deletion list, is what the call reaches through owning edges,
  none of it a `stale` source
  (`CallState.Reads.callAccessible_of_discipline`). No step adds a
  `stale` entry (`LedgerStep`; a free removes its object's), and a
  source keeps its status: the deletion list is kept, the call's own
  steps change and acquire only what it reaches, which excludes the
  region, and another thread's steps leave a source outside the
  deletion list, and the objects from which it is reached through
  owning edges, alone unless they free the source (`OtherStep`). Those
  objects are its region after the step (`Discipline.staleSource_step`).
  While a call runs, the holders' remaining steps on their sources and
  regions (the store completing a slot, a reuse) and the deletions
  already running do not progress in this model, beyond a source's
  free; they come with allocation, free and slot completion as
  modelled steps (follow-up 4).
Persistent objects of `Q` need nothing: no step changes them. -/
structure Discipline (Q : Nat → Prop) (hf : Nat → Nat) (s : RunState) : Prop where
  inv : s.g.Inv
  held_ge : ∀ q, s.mine q + hf q ≤ s.g.held q
  committed : ∀ q, Q q → 0 < hf q → s.mine q + hf q + s.g.L.count (.incPending q) ≤ s.g.held q
  present : ∀ a, Q a → (s.g.V.heap a).isSome
  notDeleting : ∀ a, Q a → a ∉ s.g.D
  skipped : ∀ a o, Q a → s.g.V.heap a = some o → 0 < s.g.L.count (.skippedInc a) →
    o.1.rc ≤ Layout.rcStickyDrop
  undercount : ∀ a o d, Q a → s.g.V.heap a = some o → .reset a d ∈ s.g.L → d < 0 →
    o.1.rc ≤ Layout.rcStickyDrop
  retained : ∀ a o, Q a → s.g.V.heap a = some o → o.1.rc < 0 → Retained hf s.g a
  owned : ∀ a o, Q a → s.g.V.heap a = some o → 0 < o.1.rc → ¬ Accessible hf s a
  staleSource : ∀ y x, 0 < s.g.L.count (.stale y x) →
    y ∈ s.g.D ∨ ∃ P, P y ∧ PrivateRegion hf s P

/-- A step of the call itself: a modelled primitive in its domain
(`EnvPrim`, legal under its sequential contract over the global
invariant; its skipped increments are of untracked counts,
`Prim.skipsUntracked`), which changes no single-threaded object of the
caller's protected objects `Q` (a call that increments one, or updates
one in place, is outside this; the sequential call rules,
`CallRules.lean`, cover it), consumes only the call's references, and
changes or acquires only objects absent before it or the call reaches
(`CallAccessible`, from the call's and the caller's references), the
call's references updated by what it consumed and produced. -/
def OwnStep (A : AddrProfile) (Q : Nat → Prop) (hf c p : Nat → Nat) (s s' : RunState) : Prop :=
  EnvPrim A c p s.g s'.g ∧
    (∀ x o, Q x → s.g.V.heap x = some o → 0 < o.1.rc → s'.g.V.heap x = s.g.V.heap x) ∧
    (∀ q, c q ≤ s.mine q) ∧ (s'.mine = fun q => s.mine q + p q - c q) ∧
    ∀ x, (s'.g.V.heap x ≠ s.g.V.heap x ∨ 0 < p x) → s.g.V.heap x = none ∨ CallAccessible hf s x

/-- A step of another thread (`EnvStep`), with the ownership
discipline's rules for it:
- it consumes none of the call's references, nor the caller's `hf`: its
  consumed ones are among the other threads'; and, on an object of `Q`
  the caller holds, none whose increment is pending (a thread does not
  release a reference before its acquisition commits);
- it changes only objects it has access to: each object it changes, or
  acquires a reference to, was absent before it or is reachable by
  owning edges from an address the other threads hold a reference to,
  or from a persistent object (`Accessible`);
- it stores only references it has access to: each reference an object
  it writes gains (more slots to `y` than the object had) is to an
  object that was absent before it or is `Accessible` (a persistent
  one, reached through the globals, included);
- a single-threaded object it changes is not one the call or its
  caller holds;
- a slot write (`EnvStep.write`, relative to the caller's `hf`) writes
  no object of `Q` and none the caller retains;
- it leaves a `stale` source outside the deletion list alone, unless it
  frees it, and with it each object from which the source is reached
  through owning edges (its owning ancestors): each is kept, body and
  count, and the step consumes and produces no reference to one. Such
  a source is in the middle of an operation of the one thread that holds
  it, at whatever count, and its owning ancestors are that thread's
  single-threaded objects (the discipline's `staleSource`, a private
  region): `lean_ctor_release`, `lean_array_uset`,
  `lean_array_uswap`, `lean_st_ref_put`'s single-threaded path,
  `lean_copy_expand_array`'s exclusive path, or a reset cell awaiting
  its reuse. The rule says that while the call runs, that thread's
  remaining steps on the source (the store completing the slot, the
  reuse, a use of its other references to it) do not progress, nor
  do the deletions already running; the source's free (`lean_free_object`,
  a `Prim`, its `stale` entries going with it) is the one such step
  modelled. The rest come with allocation, free and slot completion as
  modelled steps (follow-up 4). No other thread reaches the source or
  its ancestors (single-threaded objects are one thread's), so no other
  thread increments, releases, marks, publishes, writes or links them,
  or stores a reference to one. The rules above do not exclude this:
  the threads are pooled, and the region is `Accessible` through its
  holder's references.
So another thread cannot adjust, acquire, write or link to an object
reached only through the call's or the caller's references. The other
threads are pooled: one step may act for several of them (its consumed
references, and an assumed step's exclusive ones, are among all the
other threads'). That only over-approximates them: each step of one
thread, from what it holds and reaches (`Accessible.of_thread`,
`GlobalExclusive.accessible`), is such a step. -/
def OtherStep (A : AddrProfile) (Q : Nat → Prop) (hf c p : Nat → Nat) (s s' : RunState) : Prop :=
  EnvStep A Q hf c p s.g s'.g ∧
    (∀ q, c q + s.mine q + hf q ≤ s.g.held q) ∧
    (∀ q, Q q → 0 < hf q → c q + s.mine q + hf q + s.g.L.count (.incPending q) ≤ s.g.held q) ∧
    s'.mine = s.mine ∧
    (∀ x, (s'.g.V.heap x ≠ s.g.V.heap x ∨ 0 < p x) → s.g.V.heap x = none ∨ Accessible hf s x) ∧
    (∀ x o' y, s'.g.V.heap x = some o' →
      ((s.g.V.heap x).map fun o => o.2.refs.count y).getD 0 < o'.2.refs.count y →
      s.g.V.heap y = none ∨ Accessible hf s y) ∧
    (∀ x o, s.g.V.heap x = some o → 0 < o.1.rc → s'.g.V.heap x ≠ s.g.V.heap x →
      s.mine x + hf x = 0) ∧
    ∀ y x, 0 < s.g.L.count (.stale y x) → y ∉ s.g.D → (s'.g.V.heap y).isSome →
      ∀ w, OwnedReach s.g.V.heap s.g.L (fun _ => True) (· = w) y →
        s'.g.V.heap w = s.g.V.heap w ∧ c w = 0 ∧ p w = 0

/-- **One thread's reach is the other threads' pooled reach.** What an
owning-edge path reaches from the references `own` of one other thread
(beside the call's and the caller's, `mine r + hf r + own r ≤ held r`),
or from a persistent object, is `Accessible`. -/
theorem Accessible.of_thread {hf own : Nat → Nat} {s : RunState}
    (hown : ∀ r, s.mine r + hf r + own r ≤ s.g.held r) {x : Nat}
    (h : OwnedReach s.g.V.heap s.g.L (fun _ => True)
      (fun r => 1 ≤ own r ∨ ∃ o, s.g.V.heap r = some o ∧ o.1.rc = 0) x) :
    Accessible hf s x := by
  induction h with
  | @root r hr =>
    rcases hr with hr | hr
    · exact .root (.inl (by have := hown r; omega))
    · exact .root (.inr hr)
  | edge _ ho hlt hP ih => exact .edge ih ho hlt hP

/-- An object one other thread holds exclusively (`GlobalExclusive`, for
its references `own`, beside the call's and the caller's), which an
assumed step may change, is `Accessible`. -/
theorem GlobalExclusive.accessible {hf own : Nat → Nat} {s : RunState}
    (hown : ∀ r, s.mine r + hf r + own r ≤ s.g.held r) {x : Nat}
    (h : GlobalExclusive s.g.V.heap s.g.held own s.g.L x) : Accessible hf s x :=
  .root (.inl (by have := hown x; have := h.2.1; omega))

/-- With no correction of `a` of a negative weight, the corrections
leave `a`'s count short of nothing. -/
theorem resetDown_eq_zero {L : List InFlight} {a : Nat} (h : ∀ d, .reset a d ∈ L → 0 ≤ d) :
    resetDown L a = 0 := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    have ih := ih fun d hd => h d (List.mem_cons_of_mem _ hd)
    unfold resetDown at ih ⊢
    rw [List.map_cons, List.sum_cons, ih, Nat.add_zero]
    cases x with
    | reset b d =>
      simp only
      split
      · next e => subst e; have := h d List.mem_cons_self; omega
      · rfl
    | _ => rfl

section DisciplineSteps

variable {Q : Nat → Prop} {hf : Nat → Nat}

/-- What the caller retains survives a step that keeps the caller's
references and the bodies of what it retains, and the `stale` entries
of what stays allocated: it is not being deleted before, still
allocated after, and still retained. -/
theorem Retained.step {g g' : GState}
    (hG : GlobalCount g.V.heap g.held g.L g.D) (hG' : GlobalCount g'.V.heap g'.held g'.L g'.D)
    (hroot : ∀ r, 1 ≤ hf r → 1 ≤ g.held r ∧ 1 ≤ g'.held r)
    (hbody : ∀ a o o', Retained hf g a → g.V.heap a = some o → g'.V.heap a = some o' → o'.2 = o.2)
    (hstale : ∀ y z, (g'.V.heap y).isSome → g'.L.count (.stale y z) = g.L.count (.stale y z))
    {x : Nat} (h : Retained hf g x) :
    x ∉ g.D ∧ (∃ o', g'.V.heap x = some o') ∧ Retained hf g' x := by
  induction h with
  | root hr =>
    obtain ⟨h1, h2⟩ := hroot _ hr
    exact ⟨(hG.held_live h1).1, (hG'.held_live h2).2, .root hr⟩
  | @edge y x o hy ho hlt hq ih =>
    obtain ⟨-, ⟨o', ho'⟩, hy'⟩ := ih
    have hb := hbody y o o' hy ho ho'
    have hs := hstale y x (by rw [ho']; rfl)
    refine ⟨fun hxD => ?_, ?_, .edge hy' ho' (by rw [hs, hb]; exact hlt) hq⟩
    · have := (hG.unref (.inl hxD)).2.2 y o ho; omega
    · cases hx : g'.V.heap x with
      | none =>
        have := (hG'.unref (.inr hx)).2.2 y o' ho'
        rw [hs, hb] at this; omega
      | some ox => exact ⟨ox, rfl⟩

/-- What the caller retains is allocated, under the global invariant. -/
theorem Retained.isSome {g : GState} (hG : GlobalCount g.V.heap g.held g.L g.D)
    (hge : ∀ r, hf r ≤ g.held r) {x : Nat} (h : Retained hf g x) : (g.V.heap x).isSome :=
  OwnedReach.isSome hG (fun r hr => by
    obtain ⟨_, h⟩ := (hG.held_live (a := r) (by have := hge r; omega)).2
    rw [h]; rfl) h

/-- An object an assumed step may change (`GlobalExclusive`) and the
other threads reach (`Accessible`) is not one the caller retains: it has
no owning edge into it, and the caller holds no reference to it (the
one reference to it is the other threads'). -/
theorem GlobalExclusive.not_retained {s : RunState} {own : Nat → Nat} {x : Nat}
    (hx : GlobalExclusive s.g.V.heap s.g.held own s.g.L x) (ha : Accessible hf s x) :
    ¬ Retained hf s.g x := by
  obtain ⟨⟨o, ho, hrc⟩, -, h1, -, -, hu⟩ := hx
  intro hr
  cases hr with
  | root hr =>
    cases ha with
    | root ha =>
      rcases ha with ha | ⟨o', ho', h0⟩
      · omega
      · rw [ho] at ho'; cases ho'; omega
    | edge _ hy hlt _ => have := hu _ _ hy; omega
  | edge _ hy hlt _ => have := hu _ _ hy; omega

/-- **The `stale` sources keep their status** across a step from a
state of the discipline, into a state of the global invariant, that
keeps the deletion list, whose ledger is a `LedgerStep` (it adds no
`stale` entry) recording skipped increments only at untracked counts,
and that, for a source off the deletion list it leaves allocated, keeps
every object from which the source is reached through owning edges,
and the threads' references to it, adds no correction of it, and
leaves the call and its caller holding none. The source's region after
the step is those objects: each is in its region before
(`PrivateRegion.mem_of_reach`), and every owning edge to one after the
step is from one (`GlobalCount.owners_step`). -/
theorem Discipline.staleSource_step {s s' : RunState} {R : Nat → Prop} (hd : Discipline Q hf s)
    (hinv' : s'.g.Inv) (hD : s'.g.D = s.g.D)
    (hL : LedgerStep R s.g.L s'.g.L s'.g.V.heap) (hskip : SkipsUntracked s.g.L s'.g.L s'.g.V.heap)
    (hex : ∀ y x, 0 < s.g.L.count (.stale y x) → y ∉ s.g.D → (s'.g.V.heap y).isSome →
      ∀ w, OwnedReach s.g.V.heap s.g.L (fun _ => True) (· = w) y →
        s'.g.V.heap w = s.g.V.heap w ∧ s'.g.held w = s.g.held w ∧ s'.mine w + hf w = 0 ∧ ¬ R w) :
    ∀ y x, 0 < s'.g.L.count (.stale y x) → y ∈ s'.g.D ∨ ∃ P, P y ∧ PrivateRegion hf s' P := by
  intro y x hpos'
  have hy : (s'.g.V.heap y).isSome := by
    have := hinv'.1.stale_le y x
    cases e : s'.g.V.heap y with
    | none => rw [e] at this; simp only [Option.map_none, Option.getD_none] at this; omega
    | some _ => rfl
  have hpos : 0 < s.g.L.count (.stale y x) := by rw [← hL.stale hy x]; exact hpos'
  by_cases hyD : y ∈ s.g.D
  · exact .inl (hD ▸ hyD)
  rcases hd.staleSource y x hpos with hyD' | ⟨P, hPy, hP⟩
  · exact absurd hyD' hyD
  have hk := hex y x hpos hyD hy
  have hZP : ∀ w, OwnedReach s.g.V.heap s.g.L (fun _ => True) (· = w) y → P w :=
    fun w hw => hP.mem_of_reach hPy hw
  refine .inr ⟨fun w => OwnedReach s.g.V.heap s.g.L (fun _ => True) (· = w) y, .root rfl,
    fun z hz => ?_, fun z hz => (hk z hz).2.2.1, fun z w ow hz hw hlt => ?_⟩
  · obtain ⟨hzD, oz, hoz, hrc⟩ := hP.1 z (hZP z hz)
    exact ⟨by rw [hD]; exact hzD, oz, by rw [(hk z hz).1, hoz], hrc⟩
  · obtain ⟨hzD, oz, hoz, hrc⟩ := hP.1 z (hZP z hz)
    exact hd.inv.1.owners_step hinv'.1 hL hskip hoz hrc hzD (by rw [hD]; exact hzD) (hk z hz).1
      (hk z hz).2.1 (hk z hz).2.2.2 (fun v hv => (hk v hv).1)
      (fun v ov hv hlt => OwnedReach.prepend (.edge (.root rfl) hv hlt trivial) hz) hw hlt

/-- The common core of the step theorems: a step from a state of the
discipline that keeps the global invariant, the deletion list, the
partition and the committed references, the objects of `Q` up to
`MtMove`s of their counts (unchanged when not multi-threaded), the
bodies of what the caller retains, the `stale` entries of what stays
allocated, and records skipped increments only at untracked counts, is a `Rely` step on `Q` into a state of the discipline, given
that the other threads cannot reach a single-threaded object of `Q`
after it, and that its `stale` sources are as the discipline asks
(`Discipline.staleSource_step`). -/
theorem Discipline.step {s s' : RunState} (hd : Discipline Q hf s) (hinv' : s'.g.Inv)
    (hD : s'.g.D = s.g.D)
    (hge : ∀ q, s'.mine q + hf q ≤ s'.g.held q)
    (hcom : ∀ q, Q q → 0 < hf q → s'.mine q + hf q + s'.g.L.count (.incPending q) ≤ s'.g.held q)
    (hmove : ∀ a o o', Q a → s.g.V.heap a = some o → s'.g.V.heap a = some o' →
      o' = ({ o.1 with rc := o'.1.rc }, o.2) ∧ MtMove o.1.rc o'.1.rc)
    (hkeep : ∀ a o, Q a → s.g.V.heap a = some o → 0 ≤ o.1.rc → s'.g.V.heap a = s.g.V.heap a)
    (hbody : ∀ a o o', Retained hf s.g a → s.g.V.heap a = some o → s'.g.V.heap a = some o' →
      o'.2 = o.2)
    (hstale : ∀ y z, (s'.g.V.heap y).isSome → s'.g.L.count (.stale y z) = s.g.L.count (.stale y z))
    (hskip : SkipsUntracked s.g.L s'.g.L s'.g.V.heap)
    (hreset : ∀ a d, Q a → .reset a d ∈ s'.g.L → .reset a d ∈ s.g.L)
    (howned : ∀ a o, Q a → s'.g.V.heap a = some o → 0 < o.1.rc → ¬ Accessible hf s' a)
    (hsrc : ∀ y x, 0 < s'.g.L.count (.stale y x) → y ∈ s'.g.D ∨ ∃ P, P y ∧ PrivateRegion hf s' P) :
    Rely Q hf s.g.V.heap s'.g.V.heap ∧ Discipline Q hf s' := by
  have hG := hd.inv.1
  have hG' := hinv'.1
  have hsurv : ∀ {x}, Retained hf s.g x →
      x ∉ s.g.D ∧ (∃ o', s'.g.V.heap x = some o') ∧ Retained hf s'.g x :=
    fun h => Retained.step hG hG'
      (fun r hr => ⟨by have := hd.held_ge r; omega, by have := hge r; omega⟩) hbody hstale h
  have hobj : ∀ a, Q a → ∃ o, s.g.V.heap a = some o := fun a hq => by
    have := hd.present a hq
    cases ho : s.g.V.heap a with
    | none => rw [ho] at this; cases this
    | some o => exact ⟨o, rfl⟩
  have hskipped : ∀ a o', Q a → s'.g.V.heap a = some o' → 0 < s'.g.L.count (.skippedInc a) →
      o'.1.rc ≤ Layout.rcStickyDrop := by
    intro a o' hq ho' hpos
    obtain ⟨o, ho⟩ := hobj a hq
    by_cases h0 : 0 < s.g.L.count (.skippedInc a)
    · have hle := hd.skipped a o hq ho h0
      have := ((hmove a o o' hq ho ho').2 (by simp only [Layout.rcStickyDrop, Layout.intMin] at hle; omega)).2.2 hle
      omega
    · exact hskip a o' (by omega) ho'
  have hunder : ∀ a o' d, Q a → s'.g.V.heap a = some o' → .reset a d ∈ s'.g.L → d < 0 →
      o'.1.rc ≤ Layout.rcStickyDrop := by
    intro a o' d hq ho' hx hd0
    obtain ⟨o, ho⟩ := hobj a hq
    have hle := hd.undercount a o d hq ho (hreset a d hq hx) hd0
    have := ((hmove a o o' hq ho ho').2 (by simp only [Layout.rcStickyDrop, Layout.intMin] at hle; omega)).2.2 hle
    omega
  refine ⟨fun a hq => ?_, ⟨hinv', hge, hcom, fun a hq => ?_, fun a hq => by rw [hD]; exact hd.notDeleting a hq,
    hskipped, hunder, fun a o' hq ho' hneg => ?_, howned, hsrc⟩⟩
  · obtain ⟨o, ho⟩ := hobj a hq
    by_cases hneg : o.1.rc < 0
    · obtain ⟨haD, ⟨o', ho'⟩, -⟩ := hsurv (hd.retained a o hq ho hneg)
      obtain ⟨e, hmv⟩ := hmove a o o' hq ho ho'
      refine ⟨by unfold SameShape; rw [ho, ho', e]; rfl, fun o₁ o₁' h₁ h₁' => ?_⟩
      rw [ho] at h₁; cases h₁; rw [ho'] at h₁'; cases h₁'
      refine ⟨by rw [e], ?_⟩
      obtain ⟨hneg', hor, hsd⟩ := hmv hneg
      unfold RelyCount
      simp only [hneg, ite_true]
      refine ⟨hneg', fun hle => ?_⟩
      by_cases hup : o'.1.rc ≤ o.1.rc
      · omega
      rcases hor with e' | hst
      · omega
      have hn := rawCount_neg hneg' hst
      have hG'' := hG'
      obtain ⟨S, hS, -⟩ := hG''
      have hc := hG'.count_eq hS ho' (by rw [hD]; exact haD) hn
      have hl := ledgerAt_eq_counts s'.g.L a
      have hst' := hG'.staleTo_le hS a
      have hsk : s'.g.L.count (.skippedInc a) = 0 := by
        rcases Nat.eq_zero_or_pos (s'.g.L.count (.skippedInc a)) with h0 | h0
        · exact h0
        · have := hskipped a o' hq ho' h0
          have := hsd
          omega
      have hrd : resetDown s'.g.L a = 0 := resetDown_eq_zero fun d hx =>
        Classical.byContradiction fun hneg => by
          have := hunder a o' d hq ho' hx (by omega)
          have := hsd
          omega
      rcases Nat.eq_zero_or_pos (hf a) with hf0 | hf0
      · omega
      have := hcom a hq hf0
      unfold acquiring at hl
      omega
    · have e := hkeep a o hq ho (by omega)
      refine ⟨by unfold SameShape; rw [e], fun o₁ o₁' h₁ h₁' => ?_⟩
      rw [e, h₁] at h₁'; cases h₁'; exact ⟨rfl, RelyCount.refl _ _⟩
  · obtain ⟨o, ho⟩ := hobj a hq
    by_cases hneg : o.1.rc < 0
    · obtain ⟨-, ⟨o', ho'⟩, -⟩ := hsurv (hd.retained a o hq ho hneg)
      rw [ho']; rfl
    · rw [hkeep a o hq ho (by omega), ho]; rfl
  · obtain ⟨o, ho⟩ := hobj a hq
    by_cases h0 : o.1.rc < 0
    · exact (hsurv (hd.retained a o hq ho h0)).2.2
    · rw [hkeep a o hq ho (by omega), ho] at ho'; cases ho'; omega

/-- A single-threaded object of `Q` after a step that moves the objects
of `Q` only as `Discipline.step` asks was single-threaded before it,
and is unchanged. -/
theorem Discipline.st_back {s s' : RunState} (hd : Discipline Q hf s)
    (hmove : ∀ a o o', Q a → s.g.V.heap a = some o → s'.g.V.heap a = some o' →
      o' = ({ o.1 with rc := o'.1.rc }, o.2) ∧ MtMove o.1.rc o'.1.rc)
    (hkeep : ∀ a o, Q a → s.g.V.heap a = some o → 0 ≤ o.1.rc → s'.g.V.heap a = s.g.V.heap a)
    {a : Nat} {o' : Obj} (hq : Q a) (ho' : s'.g.V.heap a = some o') (hpos : 0 < o'.1.rc) :
    s.g.V.heap a = some o' := by
  have := hd.present a hq
  cases ho : s.g.V.heap a with
  | none => rw [ho] at this; cases this
  | some o =>
    by_cases hneg : o.1.rc < 0
    · have := ((hmove a o o' hq ho ho').2 hneg).1; omega
    · rw [hkeep a o hq ho (by omega), ho] at ho'; exact ho'.symm ▸ rfl

/-- **The call's own steps keep the discipline.** An `OwnStep` from a
state of the discipline is a `Rely` step on the caller's protected
objects, into a state of the discipline (so of the global invariant). -/
theorem OwnStep.discipline {c p : Nat → Nat} {s s' : RunState} (h : OwnStep A Q hf c p s s')
    (hd : Discipline Q hf s) :
    Rely Q hf s.g.V.heap s'.g.V.heap ∧ Discipline Q hf s' ∧ s'.g.Inv := by
  obtain ⟨hp, hst, hcm, hm, hca⟩ := h
  obtain ⟨fresh, hmv⟩ := hp.1.rcMove
  have hL := hp.1.ledger (R := fun _ => False)
  have hmove : ∀ a o o', Q a → s.g.V.heap a = some o → s'.g.V.heap a = some o' →
      o' = ({ o.1 with rc := o'.1.rc }, o.2) ∧ MtMove o.1.rc o'.1.rc :=
    fun a o o' _ ho ho' => hmv.2.2 a o o' ho ho'
  have hkeep : ∀ a o, Q a → s.g.V.heap a = some o → 0 ≤ o.1.rc → s'.g.V.heap a = s.g.V.heap a := by
    intro a o hq ho h0
    rcases Int.lt_or_eq_of_le h0 with hpos | h0
    · exact hst a o hq ho hpos
    · exact hmv.2.1 a o ho h0.symm
  have hheld := hp.2.1
  have hge : ∀ q, s'.mine q + hf q ≤ s'.g.held q := fun q => by
    rw [hm, hheld]; have := hd.held_ge q; have := hcm q; simp only; omega
  have hcom : ∀ q, Q q → 0 < hf q →
      s'.mine q + hf q + s'.g.L.count (.incPending q) ≤ s'.g.held q := fun q hq hq' => by
    rw [hm, hheld, hL.incPending]
    have := hd.committed q hq hq'; have := hcm q; simp only; omega
  have hacc : ∀ {z}, Accessible hf s' z → Accessible hf s z := by
    intro z hz
    induction hz with
    | @root r hr =>
      refine .root ?_
      rcases hr with hr | ⟨o', ho', h0⟩
      · rw [hm, hheld] at hr
        dsimp only at hr
        have := hd.held_ge r; have := hcm r; exact .inl (by omega)
      · exact .inr (Prim.noNewPersistent hp.1 r o' ho' h0)
    | @edge y z o' _ ho' hlt _ ih =>
      have hy := OwnedReach.isSome hd.inv.1 (fun r hr => by
        rcases hr with hr | ⟨o, ho, -⟩
        · obtain ⟨_, h⟩ := (hd.inv.1.held_live (a := r) (by omega)).2
          rw [h]; rfl
        · rw [ho]; rfl) ih
      cases ho : s.g.V.heap y with
      | none => rw [ho] at hy; cases hy
      | some o =>
        have e := (hmv.2.2 y o o' ho ho').1
        rw [e] at hlt
        refine .edge ih ho ?_ trivial
        rw [← hL.stale (by rw [ho']; rfl)]; exact hlt
  -- a `stale` source off the deletion list, and its region, are beyond the call's reach: unchanged
  have hsrc := hd.staleSource_step hp.inv hp.2.2.1 hL hp.1.skipsUntracked
    fun y x hx hyD _ w hw => by
      rcases hd.staleSource y x hx with hyD' | ⟨P, hPy, hP⟩
      · exact absurd hyD' hyD
      have hPw := hP.mem_of_reach hPy hw
      have hnca := hP.not_callAccessible hPw
      obtain ⟨-, ow, how, -⟩ := hP.1 w hPw
      have hm0 := hP.2.1 w hPw
      have e : s'.g.V.heap w = s.g.V.heap w := Classical.byContradiction fun hne => by
        rcases hca w (.inl hne) with h0 | h0
        · rw [how] at h0; cases h0
        · exact hnca h0
      have hp0 : p w = 0 := Classical.byContradiction fun hne => by
        rcases hca w (.inr (by omega)) with h0 | h0
        · rw [how] at h0; cases h0
        · exact hnca h0
      have := hcm w
      refine ⟨e, ?_, ?_, fun h => h⟩
      · rw [hheld]; simp only; omega
      · rw [hm]; simp only; omega
  obtain ⟨hr, hd'⟩ := hd.step (hsrc := hsrc) hp.inv hp.2.2.1 hge hcom hmove hkeep
    (fun a o o' _ ho ho' => by rw [(hmv.2.2 a o o' ho ho').1]) (fun y z hy => hL.stale hy z)
    hp.1.skipsUntracked (fun a d _ hx => hL.reset (fun h => h) hx) fun a o' hq ho' hpos hz =>
      hd.owned a o' hq (hd.st_back hmove hkeep hq ho' hpos) hpos (hacc hz)
  exact ⟨hr, hd', hp.inv⟩

/-- **Other threads' steps keep the discipline.** An `OtherStep` from a
state of the discipline is a `Rely` step on the caller's protected
objects, into a state of the discipline (so of the global invariant):
the count bound and the liveness that `Rely` asks follow from the
step's rules, not from a premise about the state after it. -/
theorem OtherStep.discipline {c p : Nat → Nat} {s s' : RunState} (h : OtherStep A Q hf c p s s')
    (hd : Discipline Q hf s) :
    Rely Q hf s.g.V.heap s'.g.V.heap ∧ Discipline Q hf s' ∧ s'.g.Inv := by
  obtain ⟨he, hcm, hcmQ, hm, hch, hstore, -, hsrc⟩ := h
  obtain ⟨R, hRQ, hRrc, hL, hskip⟩ := he.ledger_rc
  have hinv' := he.inv hd.inv
  -- the other threads cannot reach a single-threaded object of `Q`, so do not change it
  have hst : ∀ a o, Q a → s.g.V.heap a = some o → 0 < o.1.rc → s'.g.V.heap a = s.g.V.heap a := by
    intro a o hq ho hpos
    refine Classical.byContradiction fun hne => ?_
    rcases hch a (.inl hne) with h0 | hacc
    · rw [ho] at h0; cases h0
    · exact hd.owned a o hq ho hpos hacc
  have hmk : ∀ {H' : LeanHeap}, (∀ a, Q a → H' a = s.g.V.heap a) →
      (∀ a o o', Q a → s.g.V.heap a = some o → H' a = some o' →
        o' = ({ o.1 with rc := o'.1.rc }, o.2) ∧ MtMove o.1.rc o'.1.rc) := by
    intro H' hu a o o' hq ho ho'
    rw [hu a hq, ho] at ho'; cases ho'; exact ⟨rfl, MtMove.refl _⟩
  obtain ⟨hmove, hkeep, hbody⟩ : (∀ a o o', Q a → s.g.V.heap a = some o → s'.g.V.heap a = some o' →
        o' = ({ o.1 with rc := o'.1.rc }, o.2) ∧ MtMove o.1.rc o'.1.rc) ∧
      (∀ a o, Q a → s.g.V.heap a = some o → 0 ≤ o.1.rc → s'.g.V.heap a = s.g.V.heap a) ∧
      (∀ a o o', Retained hf s.g a → s.g.V.heap a = some o → s'.g.V.heap a = some o' →
        o'.2 = o.2) := by
    cases he with
    | prim hp =>
      obtain ⟨fresh, hmv⟩ := hp.1.rcMove
      refine ⟨fun a o o' _ ho ho' => hmv.2.2 a o o' ho ho', fun a o hq ho h0 => ?_,
        fun a o o' _ ho ho' => by rw [(hmv.2.2 a o o' ho ho').1]⟩
      rcases Int.lt_or_eq_of_le h0 with hpos | h0
      · exact hst a o hq ho hpos
      · exact hmv.2.1 a o ho h0.symm
    | mark hm' _ _ hQ =>
      have hu : ∀ a, Q a → s'.g.V.heap a = s.g.V.heap a := fun a hq => hm'.heap_eq fun hM => hQ a hM hq
      exact ⟨hmk hu, fun a _ hq _ _ => hu a hq, fun a o o' _ ho ho' => hm'.body ho ho'⟩
    | assumed _ hx _ _ _ _ _ _ _ _ _ _ _ _ =>
      have hu : ∀ a, Q a → s'.g.V.heap a = s.g.V.heap a := fun a hq => by
        refine Classical.byContradiction fun hne => ?_
        rcases hx a hne with h0 | ⟨⟨o, ho, hrc⟩, -⟩
        · have := hd.present a hq; rw [h0] at this; cases this
        · exact hne (hst a o hq ho (by omega))
      refine ⟨hmk hu, fun a _ hq _ _ => hu a hq, fun a o o' hr ho ho' => ?_⟩
      by_cases e : s'.g.V.heap a = s.g.V.heap a
      · rw [e, ho] at ho'; cases ho'; rfl
      rcases hx a e with h0 | hx'
      · rw [ho] at h0; cases h0
      rcases hch a (.inl e) with h0 | hacc
      · rw [ho] at h0; cases h0
      · exact absurd hr (hx'.not_retained hacc)
    | @write _ _ _ _ x _ _ _ _ _ hQx hRx hV _ _ _ _ _ _ _ _ =>
      have hu : ∀ a, a ≠ x → s'.g.V.heap a = s.g.V.heap a := fun a hne => by
        rw [hV]; exact ite_eq_right_iff.mpr fun h => absurd h hne
      have hq : ∀ a, Q a → s'.g.V.heap a = s.g.V.heap a := fun a hq => hu a fun e => hQx (e ▸ hq)
      refine ⟨hmk hq, fun a _ hq' _ _ => hq a hq', fun a o o' hr ho ho' => ?_⟩
      rw [hu a fun e => hRx (e ▸ hr), ho] at ho'; cases ho'; rfl
  have hheld := he.held
  have hge : ∀ q, s'.mine q + hf q ≤ s'.g.held q := fun q => by
    rw [hm, hheld]; have := hcm q; omega
  have hcom : ∀ q, Q q → 0 < hf q →
      s'.mine q + hf q + s'.g.L.count (.incPending q) ≤ s'.g.held q := fun q hq hq' => by
    rw [hm, hheld, hL.incPending]; have := hcmQ q hq hq'; omega
  -- what the other threads reach after the step they reached before, or is new
  have hacc : ∀ {z}, Accessible hf s' z → s.g.V.heap z = none ∨ Accessible hf s z := by
    intro z hz
    induction hz with
    | @root r hr =>
      rcases hr with hr | ⟨o', ho', h0⟩
      · rw [hm, hheld] at hr
        by_cases h' : s.mine r + hf r < s.g.held r
        · exact .inr (.root (.inl h'))
        · exact hch r (.inr (by omega))
      · by_cases e : s'.g.V.heap r = s.g.V.heap r
        · rw [e] at ho'; exact .inr (.root (.inr ⟨o', ho', h0⟩))
        · exact hch r (.inl e)
    | @edge y z o' _ ho' hlt _ ih =>
      by_cases hg : ((s.g.V.heap y).map fun o => o.2.refs.count z).getD 0 < o'.2.refs.count z
      · exact hstore y o' z ho' hg
      cases ho : s.g.V.heap y with
      | none =>
        rw [ho] at hg; simp only [Option.map_none, Option.getD_none, Nat.not_lt] at hg; omega
      | some o =>
        rw [ho] at hg ih
        simp only [Option.map_some, Option.getD_some, Nat.not_lt] at hg
        rcases ih with h0 | ih
        · cases h0
        refine .inr (.edge ih ho ?_ trivial)
        rw [← hL.stale (by rw [ho']; rfl)]; exact Nat.lt_of_lt_of_le hlt hg
  -- a `stale` source off the deletion list, and its region, are left alone, or the source freed
  have hsrc' := hd.staleSource_step hinv' he.deleting hL hskip
    fun y x hx hyD hy w hw => by
      rcases hd.staleSource y x hx with hyD' | ⟨P, hPy, hP⟩
      · exact absurd hyD' hyD
      have hm0 := hP.2.1 w (hP.mem_of_reach hPy hw)
      obtain ⟨e, hc0, hp0⟩ := hsrc y x hx hyD hy w hw
      refine ⟨e, ?_, ?_, fun hR => ?_⟩
      · rw [hheld w, hc0, hp0]; omega
      · rw [hm]; exact hm0
      · obtain ⟨-, ow, how, -⟩ := hP.1 w (hP.mem_of_reach hPy hw)
        exact hRrc w ow ow hR how (by rw [e, how]) rfl
  obtain ⟨hr, hd'⟩ := hd.step (hsrc := hsrc') hinv' he.deleting hge hcom hmove hkeep hbody
    (fun y z hy => hL.stale hy z) hskip (fun a d hq hx => hL.reset (fun hR => hRQ a hR hq) hx)
    fun a o' hq ho' hpos hz => by
      have ho := hd.st_back hmove hkeep hq ho' hpos
      rcases hacc hz with h0 | hz
      · rw [ho] at h0; cases h0
      · exact hd.owned a o' hq ho hpos hz
  exact ⟨hr, hd', hinv'⟩

end DisciplineSteps

/-- A run of a call's own steps and other threads' steps, in any order,
accumulating the references the call's own steps consume and produce. -/
inductive GRun (own env : (Nat → Nat) → (Nat → Nat) → RunState → RunState → Prop) :
    (Nat → Nat) → (Nat → Nat) → RunState → RunState → Prop
  | done (s : RunState) : GRun own env (fun _ => 0) (fun _ => 0) s s
  | own {c p c' p' : Nat → Nat} {s s₁ s₂ : RunState} : own c p s s₁ → GRun own env c' p' s₁ s₂ →
      GRun own env (fun q => c q + c' q) (fun q => p q + p' q) s s₂
  | env {c p c' p' : Nat → Nat} {s s₁ s₂ : RunState} : env c p s s₁ → GRun own env c' p' s₁ s₂ →
      GRun own env c' p' s s₂

theorem GRun.append {own env : (Nat → Nat) → (Nat → Nat) → RunState → RunState → Prop}
    {c p c' p' : Nat → Nat} {s s₁ s₂ : RunState} (h₁ : GRun own env c p s s₁)
    (h₂ : GRun own env c' p' s₁ s₂) :
    GRun own env (fun q => c q + c' q) (fun q => p q + p' q) s s₂ := by
  induction h₁ with
  | done => simpa using h₂
  | own hs _ ih =>
    have := GRun.own hs (ih h₂)
    simp only [Nat.add_assoc] at this ⊢; exact this
  | env hs _ ih => exact .env hs (ih h₂)

/-- **A call among other threads.** For a run of a call whose own steps
are modelled primitives legal under their contracts over the global
invariant (`OwnStep`), interleaved with other threads' steps
(`OtherStep`), from a state of the ownership discipline (`Discipline`,
which includes the global invariant):
- the discipline, and so the global invariant, holds at the end;
- the call's references at the end are those at the start plus what its
  own steps produced, less what they consumed, whatever the other
  threads acquire and release in between (`s'.mine q + c q = s.mine q +
  p q`), and they are still among the threads' with the caller's;
- the relaxed frame condition: on the caller's protected objects `Q`,
  the run is a `Rely` step (shapes kept, nothing freed or allocated, a
  count moving only as `RelyCount` allows), derived from the steps'
  rules and the discipline, not asked of each step. -/
theorem GRun.call {Q : Nat → Prop} {hf : Nat → Nat} {c p : Nat → Nat} {s s' : RunState}
    (h : GRun (OwnStep A Q hf) (OtherStep A Q hf) c p s s') (hd : Discipline Q hf s) :
    Discipline Q hf s' ∧ s'.g.Inv ∧ (∀ q, s'.mine q + hf q ≤ s'.g.held q) ∧
      (∀ q, s'.mine q + c q = s.mine q + p q) ∧ Rely Q hf s.g.V.heap s'.g.V.heap := by
  induction h with
  | done s =>
    exact ⟨hd, hd.inv, hd.held_ge, fun _ => rfl, Rely.refl _ _⟩
  | @own c p c' p' s s₁ s₂ hs _ ih =>
    obtain ⟨hr, hd₁, -⟩ := hs.discipline hd
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih hd₁
    obtain ⟨-, -, hcm, hm, -⟩ := hs
    refine ⟨h1, h2, h3, fun q => ?_, hr.trans h5⟩
    have := h4 q; have := hcm q; rw [hm] at *; simp only at *; omega
  | @env c p c' p' s s₁ s₂ hs _ ih =>
    obtain ⟨hr, hd₁, -⟩ := hs.discipline hd
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih hd₁
    exact ⟨h1, h2, h3, fun q => by rw [h4 q, hs.2.2.2.1], hr.trans h5⟩

/-- **Reading a protected object among other threads.** A value whose
footprint the caller protects (`Q`) at the start of the call's run,
from a state of the discipline, holds at the end, and is read there by
a reader that is safely published (`SafelyPublished`, the premise of
`Interleaved.valueAt_rc`); the reader `rd` is the reading thread's,
given with that premise, not derived from the run's bytes `s'.g.rd`; an
object multi-threaded at the start with the caller's references counted
stays multi-threaded, not exclusive, with at least those references. -/
theorem GRun.valueAt {Q : Nat → Prop} {hf : Nat → Nat} {c p : Nat → Nat} {s s' : RunState}
    {α : Type} [LeanRepr α] [LeanRepr.Local α] {x : α} {w : Nat} {rd : ByteReader}
    (h : GRun (OwnStep A Q hf) (OtherStep A Q hf) c p s s') (hd : Discipline Q hf s)
    (hQ : ∀ a, Footprint s.g.V.heap w a → Q a)
    (hx : LeanRepr.boxed s.g.V.heap x w) (hpub : SafelyPublished A s'.g.V.heap w rd) :
    ValueAt A rd w x ∧ LeanRepr.boxed s'.g.V.heap x w ∧
      (¬ IsScalar w → ∀ o o', s.g.V.heap w = some o → s'.g.V.heap w = some o' → o.1.rc < 0 →
        (hf w : Int) ≤ -o.1.rc → o'.1.rc < 0 ∧ o'.1.rc ≠ 1 ∧ (hf w : Int) ≤ -o'.1.rc) := by
  have hr := (h.call hd).2.2.2.2.mono hQ
  have hb := LeanRepr.boxed_rely hr hx
  refine ⟨⟨s'.g.V.heap.footOf w, hpub,
    LeanRepr.Local.frame (fun _ ha => LeanHeap.footOf_sameShape ha) hb⟩, hb,
    fun hw o o' ho ho' hmt hle => ?_⟩
  have hc' := ((hr w (Reachable.root ⟨rfl, hw⟩)).2 o o' ho ho').2
  unfold RelyCount at hc'; simp only [hmt, ite_true] at hc'
  exact ⟨hc'.1, by omega, hc'.2 hle⟩

/-! ## What a primitive touches: owning reach from its operands

Each primitive changes, and produces references to, only what is absent
before it or reached through owning edges from its operands: what it
consumes, and, for the one primitive that consumes nothing
(`lean_inc_ref_n`), what it produces (`Prim.reach`). A drop reaches the
objects its deletion frees and the children it decrements through the
freed objects' edges, which are owning (`DropLedgerOK`: no entry
discounts an edge of an object the drop can exhaust); a free produces
its object's owning edges; a copy's result is fresh, and the array
copy's increments are of its source's edges, which are owning (its
domain, `CopyArrayPreGlobal`, has no entry from the source). -/

section Reach

/-- Owning reach from roots each reached from other roots is reach from
those. -/
theorem OwnedReach.trans_roots {H : LeanHeap} {L : List InFlight} {P roots roots' : Nat → Prop}
    (hr : ∀ r, roots r → OwnedReach H L P roots' r) {x : Nat} (h : OwnedReach H L P roots x) :
    OwnedReach H L P roots' x := by
  induction h with
  | root h => exact hr _ h
  | edge _ ho hlt hP ih => exact .edge ih ho hlt hP

/-- Owning reach depends only on the objects' references (and the
ledger), not on their counts. -/
theorem OwnedReach.of_refs {H H' : LeanHeap} {L : List InFlight} {P roots : Nat → Prop}
    (hH : ∀ y o, H y = some o → ∃ o', H' y = some o' ∧ o'.2.refs = o.2.refs) {x : Nat}
    (h : OwnedReach H L P roots x) : OwnedReach H' L P roots x := by
  induction h with
  | root h => exact .root h
  | edge _ ho hlt hP ih =>
    obtain ⟨o', ho', he⟩ := hH _ _ ho
    exact .edge ih ho' (by rw [he]; exact hlt) hP

/-- What the drop of `a` can exhaust is reached from `a` through owning
edges: the edges of objects it can exhaust are not `stale`
(`DropLedgerOK`). -/
theorem DropExhausts.ownedReach {H : LeanHeap} {L : List InFlight} {a c : Nat}
    (hL : DropLedgerOK L H a) (h : DropExhausts H a c) :
    OwnedReach H L (fun _ => True) (· = a) c := by
  induction h with
  | @mk c o n R _ hn _ hR hle ih =>
    by_cases e : c = a
    · exact .root e
    · simp only [e, ite_false, Nat.add_zero] at hle
      have hpos : 0 < n := by rcases rcKind_logical_iff.mp hn with h | h <;> omega
      obtain ⟨b, hb, ob, hob, hr⟩ := edgesFrom_pos (show 0 < edgesFrom H R c by omega)
      have h0 : L.count (.stale b c) = 0 :=
        List.count_eq_zero_of_not_mem fun hm => (hL _ hm b (hR b hb)).2 rfl
      exact .edge (ih b hb) hob (by rw [h0]; exact List.count_pos_iff.mpr hr) trivial

/-- What the drop of `a` touches is reached from `a` through owning
edges. -/
theorem DropTouches.ownedReach {H : LeanHeap} {L : List InFlight} {a c : Nat}
    (hL : DropLedgerOK L H a) (h : DropTouches H a c) :
    OwnedReach H L (fun _ => True) (· = a) c := by
  rcases h with e | ⟨b, ob, hb, hob, hm⟩
  · exact .root e
  · have h0 : L.count (.stale b c) = 0 :=
      List.count_eq_zero_of_not_mem fun hx => (hL _ hx b hb).2 rfl
    exact .edge (hb.ownedReach hL) hob (by rw [h0]; exact List.count_pos_iff.mpr hm) trivial

/-- A drop changes only what it touches: the root's count, the objects
its deletion frees, and the survivors one of them refers to. -/
theorem DropBy.touches {f : Int → Option Int} {a : Nat} {V V' : AllocView} {rd rd' : ByteReader}
    (h : DropBy f a V rd (.ok (V', rd'))) {x : Nat} (hx : V'.heap x ≠ V.heap x) :
    DropTouches V.heap a x := by
  obtain ⟨o, ho, hm⟩ := h
  split at hm
  · next rc' _ =>
    split at hm
    · obtain ⟨rfl, -⟩ := hm; exact absurd rfl hx
    · obtain ⟨o₀, -, rfl, -, -⟩ := hm
      by_cases e : x = a
      · exact .inl e
      · exact absurd (by simp [LeanHeap.setRc, e]) hx
  · obtain ⟨F, H', hD, rfl, -⟩ := hm
    change H' x ≠ V.heap x at hx
    by_cases hxF : x ∈ F
    · exact (hD.dropExhausts hxF).touches
    cases ex : V.heap x with
    | none => rw [ex, hD.absent x ex] at hx; exact absurd rfl hx
    | some ox =>
      obtain ⟨rc', hk, h'⟩ := hD.survivors x ox ex hxF
      rcases Nat.eq_zero_or_pos (edgesFrom V.heap F x) with h0 | h0
      · rw [h0] at hk; cases hk
        rw [h', ex] at hx; exact absurd rfl hx
      · obtain ⟨b, hb, ob, hob, hr⟩ := edgesFrom_pos h0
        exact .inr ⟨b, ob, hD.dropExhausts hb, hob, hr⟩

/-- `lean_inc_ref_n` by zero leaves a count in range. -/
theorem incRefN_zero_right {rc : Int} (hr : RcRange rc) : incRefN rc 0 = rc := by
  obtain ⟨h1, h2⟩ := hr
  simp only [Layout.intMin, Layout.intMax] at h1 h2
  unfold incRefN
  have hw : wrap32 rc = rc := by
    unfold wrap32
    rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
  simp only [show ¬ (0 : Nat) > Layout.rcIncMax by simp [Layout.rcIncMax], ite_false,
    Int.natCast_zero, Int.add_zero, Int.sub_zero, hw]
  split <;> (try split) <;> rfl

/-- A fresh object at count 1 then the drop of `a` (the scalar-array and
string copies): what changes is the fresh object, or touched by the
drop, which is reached from `a` through owning edges. -/
theorem DropPreGlobal.freshDrop_reach {held own : Nat → Nat} {L : List InFlight} {D : List Nat}
    {a r : Nat} {o : Obj} {V V' : AllocView} {rd rd₁ rd' : ByteReader}
    (hp : DropPreGlobal A held own L D a V rd) (hrn : V.heap r = none) (hrc : o.1.rc = 1)
    (hd : DecRef a (V.addObj r o) rd₁ (.ok (V', rd'))) {x : Nat} (hx : V'.heap x ≠ V.heap x) :
    x = r ∨ OwnedReach V.heap L (fun _ => True) (· = a) x := by
  by_cases exr : x = r
  · exact .inl exr
  have har : a ≠ r := fun e => by
    obtain ⟨-, oa, hoa⟩ := hp.live; rw [e, hrn] at hoa; cases hoa
  have hex := hp.2.2.2.2.1.avoids hrn
  have hx' : V'.heap x ≠ (V.addObj r o).heap x := by
    simpa [AllocView.addObj, LeanHeap.set, exr] using hx
  have ht := dropTouches_set_fresh hrc har hex (hd.touches hx')
  exact .inr (ht.ownedReach hp.2.2.2.1)

/-- `lean_copy_sarray_nonlinear` in its domain: its result is fresh, and
what changes is the result or reached from the source through owning
edges. -/
theorem CopySarrayPreGlobal.reach {held own : Nat → Nat} {L : List InFlight} {D : List Nat}
    {a cap r : Nat} {E : RuntimeEnv A} {V V' : AllocView} {rd rd' : ByteReader}
    (hp : CopySarrayPreGlobal A held own L D a cap V rd)
    (hext : ∀ c o, V.heap c = some o → 8 ≤ o.extent)
    (hc : CopySarray E a cap V rd (.ok (r, V', rd'))) :
    V.heap r = none ∧ ∀ x, V'.heap x ≠ V.heap x →
      x = r ∨ OwnedReach V.heap L (fun _ => True) (· = a) x := by
  obtain ⟨hdr, cap0, data, -, hf, rd₁, -, -, hd⟩ := hc
  have hrn := hf.heap_none hext
  exact ⟨hrn, fun _ hx => hp.2.freshDrop_reach hrn rfl hd hx⟩

/-- `lean_copy_string_nonlinear`, likewise. -/
theorem CopyStringPreGlobal.reach {held own : Nat → Nat} {L : List InFlight} {D : List Nat}
    {a cap r : Nat} {E : RuntimeEnv A} {V V' : AllocView} {rd rd' : ByteReader}
    (hp : CopyStringPreGlobal A held own L D a cap V rd)
    (hext : ∀ c o, V.heap c = some o → 8 ≤ o.extent)
    (hc : CopyString E a cap V rd (.ok (r, V', rd'))) :
    V.heap r = none ∧ ∀ x, V'.heap x ≠ V.heap x →
      x = r ∨ OwnedReach V.heap L (fun _ => True) (· = a) x := by
  obtain ⟨hdr, cap0, len, data, -, hf, rd₁, -, -, hd⟩ := hc
  have hrn := hf.heap_none hext
  exact ⟨hrn, fun _ hx => hp.2.freshDrop_reach hrn rfl hd hx⟩

/-- `lean_copy_expand_array_nonlinear` in its domain: its result is
fresh, and what changes is the result, the source, an element
(incremented through the source's edges, which are owning: the domain
has no entry from the source), or what the final drop touches. -/
theorem CopyArrayPreGlobal.reach {held own : Nat → Nat} {L : List InFlight} {D : List Nat}
    {a r : Nat} {expand : Bool} {E : RuntimeEnv A} {V V' : AllocView} {rd rd' : ByteReader}
    (h : CopyArrayPreGlobal A held own L D a expand V rd)
    (hext : ∀ c o, V.heap c = some o → 8 ≤ o.extent)
    (hrange : ∀ c o, V.heap c = some o → RcRange o.1.rc)
    (hc : CopyExpandArray E a expand V rd (.ok (r, V', rd'))) :
    V.heap r = none ∧ ∀ x, V'.heap x ≠ V.heap x →
      x = r ∨ OwnedReach V.heap L (fun _ => True) (· = a) x := by
  have h' := h
  obtain ⟨-, -, -, hdr, cap, elems, ha₀, -, -, hns, -, hsh⟩ := h
  obtain ⟨hdr', cap', elems', ha, hf, rd₁, hw, -, hrest⟩ := hc
  rw [ha₀] at ha; cases ha
  generalize hodef : copyArrayObj hdr (expandCap cap expand) elems = o at hf hw hrest
  have hrefs : o.2.refs = (ObjBody.array cap elems).refs := by subst hodef; rfl
  have hrc : o.1.rc = 1 := by subst hodef; rfl
  have hrn : V.heap r = none := hf.heap_none hext
  refine ⟨hrn, fun x hx => ?_⟩
  by_cases exr : x = r
  · exact .inl exr
  refine .inr ?_
  have har : a ≠ r := fun e => by rw [e, hrn] at ha₀; cases ha₀
  split at hrest
  · obtain ⟨rfl, -⟩ := hrest
    by_cases exa : x = a
    · exact .root exa
    · exact absurd (by simp [AllocView.freeObj, AllocView.addObj, LeanHeap.erase, LeanHeap.set,
        exa, exr]) hx
  · next hone =>
    obtain ⟨V₂, rd₂, hinc, hdec⟩ := hrest
    rw [← hrefs] at hinc
    obtain ⟨hex, hnr⟩ := h'.shared_fresh ha₀ hone hrn
    have hLok := (hsh hone).2.2.2.2.1
    obtain ⟨-, -, hH₂, -⟩ := CopyArrayPreGlobal.afterInc h' hext hrange ha₀ hone hf hw hrefs hrc hinc
    rw [hrefs] at hH₂
    have hH₂' : V₂.heap = (V.heap.incEach (ObjBody.array cap elems).refs).set r o := by
      rw [hH₂]; funext d
      by_cases hdr : d = r
      · subst hdr
        simp [LeanHeap.incEach, LeanHeap.set, List.count_eq_zero_of_not_mem hnr, incIter]
      · simp [LeanHeap.incEach, LeanHeap.set, hdr]
    have hV₂x : V₂.heap x = V.heap.incEach (ObjBody.array cap elems).refs x := by
      rw [hH₂']; simp [LeanHeap.set, exr]
    by_cases hi : V.heap.incEach (ObjBody.array cap elems).refs x = V.heap x
    · -- the final drop changed it
      have hx' : V'.heap x ≠ V₂.heap x := by rw [hV₂x, hi]; exact hx
      have ht := hdec.touches hx'
      rw [hH₂'] at ht
      have ht' := dropTouches_set_fresh hrc har hex ht
      exact (ht'.ownedReach hLok).of_refs fun y oy hy => by
        obtain ⟨o₀, ho₀, rfl⟩ := LeanHeap.incEach_some hy
        exact ⟨o₀, ho₀, rfl⟩
    · -- an increment of an element, through the source's edge
      have hpos : 0 < (ObjBody.array cap elems).refs.count x := by
        rcases Nat.eq_zero_or_pos ((ObjBody.array cap elems).refs.count x) with h0 | h0
        · exact absurd (by simp only [LeanHeap.incEach, h0, incIter]; cases V.heap x <;> rfl) hi
        · exact h0
      have h0 : L.count (.stale a x) = 0 :=
        List.count_eq_zero_of_not_mem fun hm => hns _ hm rfl
      exact .edge (.root rfl) ha₀ (by rw [h0]; exact hpos) trivial

/-- A copy's facts at its step: a fresh result `r`, the changes the
result or reached from the source, as `Prim.reach` needs them. -/
theorem Prim.reach_copy {c p : Nat → Nat} {s : GState} {a r : Nat} {V' : AllocView}
    (hc : c = single a) (hp : p = single r)
    (hrn : s.V.heap r = none)
    (hch : ∀ x, V'.heap x ≠ s.V.heap x → x = r ∨ OwnedReach s.V.heap s.L (fun _ => True) (· = a) x)
    {x : Nat} (hx : V'.heap x ≠ s.V.heap x ∨ 0 < p x) :
    s.V.heap x = none ∨
      OwnedReach s.V.heap s.L (fun _ => True) (fun r => 0 < c r ∨ (∀ q, c q = 0) ∧ 0 < p r) x := by
  subst hc hp
  rcases hx with hx | hx
  · rcases hch x hx with rfl | hx
    · exact .inl hrn
    · exact .inr (hx.trans_roots fun _ e => .root (.inl (by subst e; simp)))
  · have : x = r := Classical.byContradiction fun e => by simp [single_ne e] at hx
    subst this; exact .inl hrn

/-- **What a primitive touches.** Every object a primitive changes, and
every object it produces a reference to, was absent before it or is
reached through owning edges from its operands: the references it
consumes, and, for a primitive consuming none (`lean_inc_ref_n`), those
it produces. -/
theorem Prim.reach {c p : Nat → Nat} {s : GState} {V' : AllocView} {rd' : ByteReader}
    {L' : List InFlight} (h : Prim A c p s V' rd' L') {x : Nat}
    (hx : V'.heap x ≠ s.V.heap x ∨ 0 < p x) :
    s.V.heap x = none ∨
      OwnedReach s.V.heap s.L (fun _ => True) (fun r => 0 < c r ∨ (∀ q, c q = 0) ∧ 0 < p r) x := by
  -- the exclusive path of `ensure_exclusive`: nothing changes, `a` returned
  have same : ∀ {a : Nat}, c = single a → p = single a → V' = s.V →
      s.V.heap x = none ∨
        OwnedReach s.V.heap s.L (fun _ => True) (fun r => 0 < c r ∨ (∀ q, c q = 0) ∧ 0 < p r) x :=
    fun {a} hc hp hV => by
      subst hc hp hV
      rcases hx with hx | hx
      · exact absurd rfl hx
      · have : x = a := Classical.byContradiction fun e => by simp [single_ne e] at hx
        subst this; exact .inr (.root (.inl (by simp)))
  cases h with
  | @incRefN _ a n o _ _ _ ho hr _ _ _ hi =>
    obtain ⟨o₀, h₀, rfl, -, -⟩ := hi
    rw [ho] at h₀; cases h₀
    have hxa : x = a := by
      rcases hx with hx | hx
      · by_cases e : x = a
        · exact e
        · exact absurd (by simp [LeanHeap.setRc, e]) hx
      · by_cases e : x = a
        · exact e
        · simp [e] at hx
    subst hxa
    refine .inr (.root (.inr ⟨fun _ => rfl, ?_⟩))
    simp only [ite_true]
    rcases hx with hx | hx
    · rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0
        exact absurd (by simp [LeanHeap.setRc, ho, incRefN_zero_right hr]) hx
      · exact h0
    · simpa using hx
  | @decRefLive _ a o rc' _ _ _ _ _ _ hd =>
    obtain ⟨o₁, rc₁, -, -, o₀, -, rfl, -, -⟩ := hd
    rcases hx with hx | hx
    · by_cases e : x = a
      · subst e; exact .inr (.root (.inl (by simp)))
      · exact absurd (by simp [LeanHeap.setRc, e]) hx
    · simp at hx
  | @decRef _ _ a _ _ _ hp hd _ _ =>
    rcases hx with hx | hx
    · exact .inr (((hd.touches hx).ownedReach hp.2.2.2.1).trans_roots
        fun _ e => .root (.inl (by subst e; simp)))
    · simp at hx
  | @decRefCold _ _ a _ _ _ hp _ hd _ _ =>
    rcases hx with hx | hx
    · exact .inr (((hd.touches hx).ownedReach hp.2.2.2.1).trans_roots
        fun _ e => .root (.inl (by subst e; simp)))
    · simp at hx
  | @freeObject _ _ q op _ _ _ hop hf =>
    obtain ⟨o, n, -, -, rfl, -⟩ := hf
    refine .inr ?_
    rcases hx with hx | hx
    · by_cases e : x = q
      · subst e; exact .root (.inl (by simp))
      · exact absurd (by simp [AllocView.freeObj, LeanHeap.erase, e]) hx
    · dsimp only at hx; exact .edge (.root (.inl (by simp))) hop (by omega) trivial
  | @miFree _ _ q _ op _ _ hp hop hf =>
    rcases hf with ⟨n, hn, -⟩ | hf
    · exact absurd rfl (hp.2.2 _ hn)
    obtain ⟨o, n, -, -, rfl, -⟩ := hf
    refine .inr ?_
    rcases hx with hx | hx
    · by_cases e : x = q
      · subst e; exact .root (.inl (by simp))
      · exact absurd (by simp [AllocView.freeObj, LeanHeap.erase, e]) hx
    · dsimp only at hx; exact .edge (.root (.inl (by simp))) hop (by omega) trivial
  | copySarray hp hext hc _ _ =>
    obtain ⟨hrn, hch⟩ := hp.reach hext hc
    exact Prim.reach_copy rfl rfl hrn hch hx
  | copyString hp hext hc _ _ =>
    obtain ⟨hrn, hch⟩ := hp.reach hext hc
    exact Prim.reach_copy rfl rfl hrn hch hx
  | copyArray hp hext hrange hc _ _ _ =>
    obtain ⟨hrn, hch⟩ := hp.reach hext hrange hc
    exact Prim.reach_copy rfl rfl hrn hch hx
  | @sarrayEnsure _ _ _ a r _ _ _ hp hext he _ _ _ =>
    obtain ⟨-, -, -, hdr, cap, data, ha, -, hcp⟩ := hp
    obtain ⟨o, ho, hm⟩ := he
    rw [ha] at ho; cases ho
    split at hm
    · next hone => cases hm; exact same rfl rfl rfl
    · next hone =>
      obtain ⟨hrn, hch⟩ := (hcp hone).reach hext hm
      exact Prim.reach_copy rfl rfl hrn hch hx
  | @stringEnsure _ _ _ a r _ _ _ hp hext he _ _ _ =>
    obtain ⟨-, -, -, hdr, cap, len, data, ha, -, hcp⟩ := hp
    obtain ⟨o, ho, hm⟩ := he
    rw [ha] at ho; cases ho
    split at hm
    · next hone => cases hm; exact same rfl rfl rfl
    · next hone =>
      obtain ⟨hrn, hch⟩ := (hcp hone).reach hext hm
      exact Prim.reach_copy rfl rfl hrn hch hx
  | @arrayEnsure _ _ _ a r _ _ _ hp hext hrange he _ _ _ =>
    obtain ⟨-, -, -, hdr, cap, elems, ha, -, hcp⟩ := hp
    obtain ⟨o, ho, hm⟩ := he
    rw [ha] at ho; cases ho
    split at hm
    · next hone => cases hm; exact same rfl rfl rfl
    · next hone =>
      obtain ⟨hrn, hch⟩ := (hcp hone).reach hext hrange hm
      exact Prim.reach_copy rfl rfl hrn hch hx

end Reach

/-- **The access clause, derived.** A primitive of the call's, consuming
only the call's references, changes and acquires only objects absent
before it or the call reaches (`CallAccessible`), given only the access
of a primitive consuming nothing (`lean_inc_ref_n`) to what it
produces: its operand, which the call reaches. The others' operands are
references they consume, the call's (`Prim.reach`). -/
theorem Prim.callAccessible {hf c p : Nat → Nat} {s : RunState} {V' : AllocView}
    {rd' : ByteReader} {L' : List InFlight} (h : Prim A c p s.g V' rd' L')
    (hc : ∀ q, c q ≤ s.mine q) (hret : (∀ q, c q = 0) → ∀ x, 0 < p x → CallAccessible hf s x)
    {x : Nat} (hx : V'.heap x ≠ s.g.V.heap x ∨ 0 < p x) :
    s.g.V.heap x = none ∨ CallAccessible hf s x := by
  rcases h.reach hx with h0 | hr
  · exact .inl h0
  · refine .inr (hr.trans_roots fun r hr => ?_)
    rcases hr with hr | ⟨h0, hp⟩
    · exact .root (.inl (by have := hc r; omega))
    · exact hret h0 r hp

/-- A step of the call that is a modelled primitive, with the operand
premise in place of `OwnStep`'s access clause: an `EnvPrim` changing no
single-threaded object of `Q`, consuming only the call's references, the
call's references updated by what it consumed and produced, and, if it
consumes nothing (`lean_inc_ref_n`), producing references only to what
the call reaches (`CallAccessible`). Every such step is an `OwnStep`
(`OwnPrimStep.ownStep`): the access clause follows (`Prim.callAccessible`). -/
def OwnPrimStep (A : AddrProfile) (Q : Nat → Prop) (hf c p : Nat → Nat) (s s' : RunState) : Prop :=
  EnvPrim A c p s.g s'.g ∧
    (∀ x o, Q x → s.g.V.heap x = some o → 0 < o.1.rc → s'.g.V.heap x = s.g.V.heap x) ∧
    (∀ q, c q ≤ s.mine q) ∧ (s'.mine = fun q => s.mine q + p q - c q) ∧
    ((∀ q, c q = 0) → ∀ x, 0 < p x → CallAccessible hf s x)

theorem OwnPrimStep.ownStep {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : OwnPrimStep A Q hf c p s s') : OwnStep A Q hf c p s s' :=
  let ⟨hp, hst, hc, hm, hret⟩ := h
  ⟨hp, hst, hc, hm, fun _ hx => hp.1.callAccessible hc hret hx⟩

/-- A run whose own steps are `OwnPrimStep`s is a run of `OwnStep`s. -/
theorem GRun.ofPrim {Q : Nat → Prop} {hf : Nat → Nat}
    {env : (Nat → Nat) → (Nat → Nat) → RunState → RunState → Prop} {c p : Nat → Nat}
    {s s' : RunState} (h : GRun (OwnPrimStep A Q hf) env c p s s') :
    GRun (OwnStep A Q hf) env c p s s' := by
  induction h with
  | done s => exact .done s
  | own hs _ ih => exact .own hs.ownStep ih
  | env hs _ ih => exact .env hs ih

/-- **A call of primitives among other threads, with only its operand
premises.** `GRun.call` for a run whose own steps are `OwnPrimStep`s:
of the access clause only an increment's operand, that the call
reaches it, is asked; every other primitive's access follows from what
it consumes. -/
theorem GRun.callPrim {Q : Nat → Prop} {hf : Nat → Nat} {c p : Nat → Nat} {s s' : RunState}
    (h : GRun (OwnPrimStep A Q hf) (OtherStep A Q hf) c p s s') (hd : Discipline Q hf s) :
    Discipline Q hf s' ∧ s'.g.Inv ∧ (∀ q, s'.mine q + hf q ≤ s'.g.held q) ∧
      (∀ q, s'.mine q + c q = s.mine q + p q) ∧ Rely Q hf s.g.V.heap s'.g.V.heap :=
  h.ofPrim.call hd

/-- The call's own primitive, in its domain from a state of the global
invariant, is an `OwnStep` to the state with the ledger the primitive's
step lemma gives, when it consumes only the call's references and
changes no single-threaded object of `Q`; of its access only a
primitive consuming nothing (`lean_inc_ref_n`) needs a premise, that
what it produces (its operand) is reached by the call (`CallAccessible`,
from `0 < mine a + hf a` say). -/
theorem Prim.ownStep {Q : Nat → Prop} {hf c p : Nat → Nat} {s : RunState} {V' : AllocView}
    {rd' : ByteReader} {L₀ : List InFlight} (h : Prim A c p s.g V' rd' L₀) (hinv : s.g.Inv)
    (hc : ∀ q, c q ≤ s.mine q)
    (hst : ∀ x o, Q x → s.g.V.heap x = some o → 0 < o.1.rc → V'.heap x = s.g.V.heap x)
    (hret : (∀ q, c q = 0) → ∀ x, 0 < p x → CallAccessible hf s x) :
    ∃ L', OwnStep A Q hf c p s
      ⟨⟨V', rd', fun q => s.g.held q + p q - c q, L', s.g.D⟩, fun q => s.mine q + p q - c q⟩ := by
  obtain ⟨L', hp⟩ := h.envPrim hinv
  exact ⟨L', OwnPrimStep.ownStep ⟨hp, hst, hc, rfl, hret⟩⟩

/-- A single-primitive call among other threads (the drop, a copy, an
increment, a free, `ensure_exclusive`): other threads' steps, the call's
primitive in its domain, then other threads' steps again. The facts of
`GRun.call` hold, with the call's references at the end its references
at entry less what the primitive consumed plus what it produced. -/
theorem GRun.once {Q : Nat → Prop} {hf c p : Nat → Nat} {s₀ s₁ s₂ s₃ : RunState}
    (hpre : GRun (OwnStep A Q hf) (OtherStep A Q hf) (fun _ => 0) (fun _ => 0) s₀ s₁)
    (hown : OwnStep A Q hf c p s₁ s₂)
    (hpost : GRun (OwnStep A Q hf) (OtherStep A Q hf) (fun _ => 0) (fun _ => 0) s₂ s₃)
    (hd : Discipline Q hf s₀) :
    Discipline Q hf s₃ ∧ s₃.g.Inv ∧ (∀ q, s₃.mine q + hf q ≤ s₃.g.held q) ∧
      (∀ q, s₃.mine q + c q = s₀.mine q + p q) ∧ Rely Q hf s₀.g.V.heap s₃.g.V.heap := by
  have hrun := hpre.append (.own hown hpost)
  simp only [Nat.zero_add, Nat.add_zero] at hrun
  exact hrun.call hd

/-- A single-primitive call, built from its primitive: other threads'
steps from entry to the primitive, the primitive in its domain there,
consuming only the call's references, changing no single-threaded
object of `Q`, an increment's operand reached by the call (the only
access premise: `Prim.callAccessible`), and other threads' steps after
it. For the ledger the primitive's step lemma gives (`Prim.envPrim`),
the facts of `GRun.call` hold at every later state. -/
theorem GRun.primCall {Q : Nat → Prop} {hf c p : Nat → Nat} {s₀ s₁ : RunState} {V' : AllocView}
    {rd' : ByteReader} {L₀ : List InFlight}
    (hpre : GRun (OwnStep A Q hf) (OtherStep A Q hf) (fun _ => 0) (fun _ => 0) s₀ s₁)
    (hprim : Prim A c p s₁.g V' rd' L₀) (hc : ∀ q, c q ≤ s₁.mine q)
    (hst : ∀ x o, Q x → s₁.g.V.heap x = some o → 0 < o.1.rc → V'.heap x = s₁.g.V.heap x)
    (hret : (∀ q, c q = 0) → ∀ x, 0 < p x → CallAccessible hf s₁ x)
    (hd : Discipline Q hf s₀) :
    ∃ L', let s₂ : RunState :=
        ⟨⟨V', rd', fun q => s₁.g.held q + p q - c q, L', s₁.g.D⟩, fun q => s₁.mine q + p q - c q⟩
      ∀ s₃, GRun (OwnStep A Q hf) (OtherStep A Q hf) (fun _ => 0) (fun _ => 0) s₂ s₃ →
      Discipline Q hf s₃ ∧ s₃.g.Inv ∧ (∀ q, s₃.mine q + hf q ≤ s₃.g.held q) ∧
        (∀ q, s₃.mine q + c q = s₀.mine q + p q) ∧ Rely Q hf s₀.g.V.heap s₃.g.V.heap := by
  have hinv₁ := (hpre.call hd).2.1
  obtain ⟨L', hown⟩ := hprim.ownStep (Q := Q) hinv₁ hc hst hret
  exact ⟨L', fun s₃ hpost => GRun.once hpre hown hpost hd⟩

/-- The drop (`lean_dec_ref`, its deletion included) as a call among
other threads: the call's reference to `a` consumed, with the ledger
`DropPreGlobal.decRef` gives (its skips are of drops), when the drop
changes no single-threaded object of `Q`. No access premise: what the
drop changes is reached from the consumed reference through owning
edges (`Prim.callAccessible`). -/
theorem GRun.dropCall {Q : Nat → Prop} {hf own : Nat → Nat} {s₀ s₁ : RunState} {a : Nat}
    {V' : AllocView} {rd' : ByteReader}
    (hpre : GRun (OwnStep A Q hf) (OtherStep A Q hf) (fun _ => 0) (fun _ => 0) s₀ s₁)
    (hdom : DropPreGlobal A s₁.g.held own s₁.g.L s₁.g.D a s₁.g.V s₁.g.rd)
    (hd : DecRef a s₁.g.V s₁.g.rd (.ok (V', rd'))) (ha : 1 ≤ s₁.mine a)
    (hst : ∀ x o, Q x → s₁.g.V.heap x = some o → 0 < o.1.rc → V'.heap x = s₁.g.V.heap x)
    (hdis : Discipline Q hf s₀) :
    ∃ L', let s₂ : RunState := ⟨⟨V', rd', fun q => s₁.g.held q + 0 - single a q, L', s₁.g.D⟩,
        fun q => s₁.mine q + 0 - single a q⟩
      ∀ s₃, GRun (OwnStep A Q hf) (OtherStep A Q hf) (fun _ => 0) (fun _ => 0) s₂ s₃ →
      Discipline Q hf s₃ ∧ (∀ q, s₃.mine q + hf q ≤ s₃.g.held q) ∧
        (∀ q, s₃.mine q + single a q = s₀.mine q) ∧ Rely Q hf s₀.g.V.heap s₃.g.V.heap := by
  have hc : ∀ q, single a q ≤ s₁.mine q := fun q => by
    by_cases e : q = a
    · subst e; simpa using ha
    · simp [single_ne e]
  obtain ⟨L₂, hS, hL₂, hG, -⟩ := hdom.decRef_skips hd
  have hown : OwnStep A Q hf (single a) (fun _ => 0) s₁
      ⟨⟨V', rd', fun q => s₁.g.held q + 0 - single a q, s₁.g.L ++ L₂, s₁.g.D⟩,
        fun q => s₁.mine q + 0 - single a q⟩ :=
    OwnPrimStep.ownStep ⟨⟨.decRef hdom hd hL₂ hS, rfl, rfl, by simpa [GState.Inv] using hG⟩, hst,
      hc, rfl, fun h0 => absurd (h0 a) (by simp)⟩
  exact ⟨_, fun s₃ hpost => let k := GRun.once hpre hown hpost hdis
    ⟨k.1, k.2.2.1, fun q => k.2.2.2.1 q, k.2.2.2.2⟩⟩

/-- A copy (`lean_copy_sarray_nonlinear`; the string copy and the
`ensure_exclusive` functions of scalar arrays and strings are the same
with their `Prim` constructors) as a call among other threads: the
call's reference to `a` consumed and the result's produced, with the
ledger `CopySarrayPreGlobal.copy` gives (its skips are of drops), when
the copy changes no single-threaded object of `Q`. No access premise:
the result is fresh, and the drop's changes are reached from the
consumed source (`Prim.callAccessible`). -/
theorem GRun.copySarrayCall {Q : Nat → Prop} {hf own : Nat → Nat} {s₀ s₁ : RunState}
    {E : RuntimeEnv A} {a cap r : Nat} {V' : AllocView} {rd' : ByteReader}
    (hpre : GRun (OwnStep A Q hf) (OtherStep A Q hf) (fun _ => 0) (fun _ => 0) s₀ s₁)
    (hdom : CopySarrayPreGlobal A s₁.g.held own s₁.g.L s₁.g.D a cap s₁.g.V s₁.g.rd)
    (hext : ∀ c o, s₁.g.V.heap c = some o → 8 ≤ o.extent)
    (hcopy : CopySarray E a cap s₁.g.V s₁.g.rd (.ok (r, V', rd'))) (ha : 1 ≤ s₁.mine a)
    (hst : ∀ x o, Q x → s₁.g.V.heap x = some o → 0 < o.1.rc → V'.heap x = s₁.g.V.heap x)
    (hdis : Discipline Q hf s₀) :
    ∃ L', let s₂ : RunState :=
        ⟨⟨V', rd', fun q => s₁.g.held q + single r q - single a q, L', s₁.g.D⟩,
          fun q => s₁.mine q + single r q - single a q⟩
      ∀ s₃, GRun (OwnStep A Q hf) (OtherStep A Q hf) (fun _ => 0) (fun _ => 0) s₂ s₃ →
      Discipline Q hf s₃ ∧ (∀ q, s₃.mine q + hf q ≤ s₃.g.held q) ∧
        (∀ q, s₃.mine q + single a q = s₀.mine q + single r q) ∧
        Rely Q hf s₀.g.V.heap s₃.g.V.heap := by
  have hc : ∀ q, single a q ≤ s₁.mine q := fun q => by
    by_cases e : q = a
    · subst e; simpa using ha
    · simp [single_ne e]
  obtain ⟨-, -, -, -, -, -, L₂, hS, hL₂, hG, -⟩ := hdom.copy_skips hext hcopy
  have hown : OwnStep A Q hf (single a) (single r) s₁
      ⟨⟨V', rd', fun q => s₁.g.held q + single r q - single a q, s₁.g.L ++ L₂, s₁.g.D⟩,
        fun q => s₁.mine q + single r q - single a q⟩ :=
    OwnPrimStep.ownStep ⟨⟨.copySarray hdom hext hcopy hL₂ hS, rfl, rfl, hG⟩, hst, hc, rfl,
      fun h0 => absurd (h0 a) (by simp)⟩
  exact ⟨_, fun s₃ hpost => let k := GRun.once hpre hown hpost hdis
    ⟨k.1, k.2.2.1, k.2.2.2.1, k.2.2.2.2⟩⟩

end LeanObjectModel
