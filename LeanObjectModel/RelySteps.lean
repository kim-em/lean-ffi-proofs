/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.CallRules
public import LeanObjectModel.ClosureGlobal
public import LeanObjectModel.ArrayGlobal
public import LeanObjectModel.Laid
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
references partitioned by thread, and on every object the call's and
the caller's committed, beside the references the markings and the
operations in flight park, every pending increment another thread's,
each with a lender (`GState.PendingWF`); every object of `Q` allocated and off the deletion
worklist; skipped increments, and corrections that undercount
(`lean_mark_mt`'s resets), of any allocated object, protected or not,
only at counts with no logical value (`ledgerWF`: frozen, stuck,
sticky-drop, or persistent, count 0, where a quiescent
`lean_mark_persistent` may leave an inherited one); every
multi-threaded object of `Q` retained by the caller's references through
owning edges (`Retained`, `OwnedReach`: edges that are not all `stale`;
the roots and the objects on the way need not be in `Q`); and every
unshared object of `Q` (single-threaded, or overflowed from a
single-threaded count) beyond the other threads' reach
(`Accessible`: from what they hold, or from a persistent object off the
deletion list) and the deletions' (`DelAccess`: from the deletion
list); the deletions in progress in shape (`GState.DelShape`); and
every `stale` entry's source, over the whole heap, being deleted, or
not `Visible` (not reached through owning edges from the call's or the
caller's references, nor from a shared object, multi-threaded or
persistent, off the deletion list), in the middle of an operation on
it by the other thread holding it (`staleSource`: so no `stale` source
is reached through what the call holds, or a persistent object off the
deletion list). Each modelled step keeps it, given the steps' rules
(`OwnStep.discipline`, `OtherStep.discipline`, through
`Discipline.step`), and is then a `Rely` step on `Q`:
- nothing in `Q` is freed: what the caller retains survives
  (`Retained.step`): a root keeps the caller's reference, a parent its
  body and its owning edge (the ledger only appends skips, drops the
  `stale` entries of an object freed, or changes those of a source the
  caller does not retain), so the global invariant's clause
  that an address without an object is `Unreferenced` rules its child's
  free out;
- a multi-threaded count raised by a drop still covers the caller's
  references: it is tracked (`MtMove`), so no increment of it is
  skipped and no correction undercounts it, and the global count equation, with the committed
  references and `staleTo_le`, bounds it below by `mine + hf`;
- a single-threaded object of `Q` is unchanged: the call's own steps
  are asked not to change one, and another thread's step changes only
  what it can reach, which excludes it;
- a `stale` source keeps its status: a deletion step adds a `stale`
  entry only from an object being deleted (`LedgerStepD`; a
  `LedgerStep` appends skips and corrections, or drops a freed object's
  entries), a holder's slot operation changes them only on a source the
  other threads reach and the call does not see (`EnvStep.slot`,
  `OtherStep.staleRule`), an object leaves the deletion list only when freed
  (`DelStep.D_back`), and no step makes an old object visible that was
  not (`OwnStepM.visible_back`,
  `OtherStep.visible_back`): no primitive shares an object
  (`Prim.noNewShared`), a copy's fresh result holds only its source's
  references (`Prim.fresh_refs`), the call's new references are to what
  it reached or to its fresh results, a marking shares only objects with
  no `stale` slot whose children it marks or are shared already
  (`EnvStep.shares`), an assumed step's fresh objects are unshared, or
  shared and holding only shared references off the deletion list (a
  compacted region's), and an object gains an owning edge only by a slot write, into a shared
  object to a shared one, or into a visible unshared one to a visible
  one.
No step relation asks anything of the state after it about `Q`'s
protection but one: another thread's exchange of a retained ref's slot
(`EnvStep.write` through `RefSwapOK`) asks, as a premise, that each
level of the retention policy (the call's `(Q, hf)` and each suspended
caller's) keep its multi-threaded objects retained through stable slots
in the state after the write (`RetPolicy.Keeps`), so such a write that
would cut the last stable path to one of them is not a step of the
environment (`RefSwapRetained.OnlyPath.not_ok`); `Rely` is still
derived, not assumed. The rules are the ownership discipline's, about the step
itself: another thread consumes none of the call's or the caller's
references, nor a pending one of an object of `Q` the caller holds
(`OtherStep`), changes and acquires only what it can reach, stores
only references to what it can reach (a persistent object included),
and links into an unshared object the call may see only what the call
may see (such an object is the call's thread's; the holders of `stale`
sources are beyond the call's sight, and their slot operations on them,
`EnvStep.slot`, change `stale` entries only of sources the other
threads reach and the call does not see); a
deletion's steps (`DelStep`) change what hangs from the deletion list,
and they alone change what hangs only from it; a
marking marks nothing in `Q` (its quiescence) and no `stale` source; a
slot write writes no object of `Q` and none the caller retains but a
shared thunk's slots (its claim or publication, `lean_thunk_get_core`'s
race), and stores into a shared object only shared ones
(`EnvStep.write`); an
assumed step's fresh objects are unshared, or shared with only shared
references off the deletion list; the call's own steps consume only its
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
rule by the scheduler's. Another thread's `lean_mark_mt` is one whole
step (`EnvMark`) or split into the iterations of its loop
(`MarkSplit`, `EnvStep.walk`), a marking in progress recorded in
`GState.marks` and paused at any iteration, a parent's `m_rc` written
-1 and a child not yet visited (`object.cpp` 689-702). What it marks is
reserved and private to it (`Discipline.reserved`, `reservedPrivate`):
none of it visible to the call, reached through a reference another
thread uses, or published, so `OtherStep`'s rule on unshared visible
objects holds at every pause. That a split run's outcome is
`MarkResults`' is proved for a run of the marking's own steps
(`MarkSplit.realize_ret`, `MarkSplit.realize_failed`,
`MarkSplitRun.lean`), not for one interleaved with other steps. The
call's own steps include no marking.

What stays assumed: `EnvStep.assumed`, other threads' writes that are
not RC primitives to objects they hold exclusively (a constructor's
fields set, an in-place update after `ensure_exclusive`), and their
allocation and initialisation of their own objects, trusted to keep the
global invariant and to change the holdings by that thread's own
references (that it leaves `Q` alone follows from the discipline), and
to keep the bytes' layout of what other references see (`GState.Sees`,
`AllocView.LaidOff`: the objects' encodings, not every byte); the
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
not claimed to be what the reading thread sees. `RelyPublish.lean`
derives the premise's structural part in the run's own bytes
(`GRun.valueAt_run`), leaving its visibility part (`ReaderAgrees`). `GRun.once`,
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

/-- `markMtRc` makes every count shared: a shared one stays shared, and an
unshared one is marked (`isUnshared_markMtRc`). -/
theorem isUnshared_markMtRc_false (rc : Int) : isUnshared (markMtRc rc) = false := by
  cases hu : isUnshared rc
  · have h1 : Layout.rcStuckSt < Layout.rcSticky := by decide
    have h3 : Layout.rcSticky < 0 := by decide
    unfold markMtRc
    simp only [isUnshared, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hu ⊢
    split <;> omega
  · exact isUnshared_markMtRc hu

/-- An RC primitive's heap move keeps a surviving shared object shared: a
persistent one is untouched, a multi-threaded count stays multi-threaded
(`MtMove`). -/
theorem RCMove.shared_fwd {H H' : LeanHeap} {f : Nat → Prop} (h : RCMove H H' f) {x : Nat}
    {o o' : Obj} (ho : H x = some o) (ho' : H' x = some o') (hu : isUnshared o.1.rc = false) :
    isUnshared o'.1.rc = false := by
  by_cases h0 : o.1.rc = 0
  · rw [h.2.1 x o ho h0, ho] at ho'; cases ho'; exact hu
  · have hneg : o.1.rc < 0 := by
      simp only [isUnshared, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hu; omega
    obtain ⟨hn, hor, -⟩ := (h.2.2 x o o' ho ho').2 hneg
    simp only [isUnshared, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hu ⊢
    rcases hor with e | e
    · rw [e]; exact hu
    · constructor <;> omega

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

/-- One thread's deletion in progress: `lean_dec_ref_cold`'s loop
(object.cpp:469-484) over `lean_del_core` (433-444) and
`lean_del_core_other` (386-431). `active` is the object `lean_del_core`
is on, with the number of its references (`delRefs`, in the order the
loop drops them) dropped so far, or none between a free and the next
`pop_back`; `todo` is the worklist, its head (the last pushed) first. -/
structure DelRun where
  active : Option (Nat × Nat)
  todo : List Nat
  deriving DecidableEq, Repr

/-- The objects a deletion in progress holds: the active one and the
worklist's. -/
def DelRun.nodes (r : DelRun) : List Nat := (r.active.map (·.1)).toList ++ r.todo

/-- One thread's `lean_mark_mt` in progress (trusted: docs/TRUST.md),
split into the iterations of its loop (object.cpp:681-745): the root
`root` the thread holds (the argument it marks before publishing it), the
objects the walk marks, reserved when it starts (`res`, the `MarkSet` of
`isUnshared` from the root, `MarkSplit.start`), and the walk's state but
its heap, which is the interleaving's (`Marking.walk`): the worklist
`todo`, its capacity `cap`, the growth requests `reqs` made so far, and
the objects marked so far, in order (`done`). `failed`: a growth request
failed (`std::bad_alloc` left the walk, `MarkSplit.fail`, the caught
failure of `MarkResult.failed`); the record stays, its objects reserved
and marked, so they stay unpublished, its worklist freed (`todo` empty,
`cap` 0) and its requests those made up to the failing one. `parked`: the marking thread's
references, set aside while it marks (`MarkSplit.start`): still the
threads' (`GState.held`), but neither the call's nor the other threads'
to use (`GState.markHeld`, `OtherAccessible`), so that what the thread
reaches only through them, its reservation, is private to it; a failed
record keeps them, as the thread that caught the failure still holds
them. -/
structure Marking where
  root : Nat
  res : List Nat
  todo : List Nat
  cap : Nat
  reqs : List Nat
  done : List Nat
  failed : Bool := false
  parked : Nat → Nat := fun _ => 0
  byCall : Bool := false

/-- The walk of a marking in progress over the heap `H`. -/
def Marking.walk (r : Marking) (H : LeanHeap) : MarkWalk := ⟨H, r.todo, r.cap, r.reqs, r.done⟩

/-- **What keeps the target of an in-flight increment alive** until the
increment lands: the reference, or the slot, the incrementing thread
borrowed it through, kept by that thread (ghost state, as a marking's
parked references are):
- `parked q`: a reference to `q`, the target itself, that the thread
  holds and parks for the increment (`lean_inc` of an object it owns,
  copying its reference);
- `slot chain`: a slot to the target of the last object of `chain`,
  read by the thread through owning edges from the first, whose
  reference it parks (`lean_ctor_get` of a field of an object it holds,
  then `lean_inc`; a field of a field through a longer chain);
- `persistent chain`: the same from a persistent first object (a global,
  or a thunk's or a borrowed persistent object's, which no count change
  frees), no reference parked.
Which of the last object's slots to the target is the thread's is not
recorded: the lender is an owning edge (`GState.OwnsEdge`), more slots
than the entries discounting them. -/
inductive Lender where
  | parked (q : Nat)
  | slot (chain : List Nat)
  | persistent (chain : List Nat)
  deriving DecidableEq, Repr

/-- The references a lender parks: the reference `parked` names, a
slot's chain's first object's. -/
def Lender.parkedAt : Lender → Nat → Nat
  | .parked q, x => if x = q then 1 else 0
  | .slot (r :: _), x => if x = r then 1 else 0
  | .slot [], _ => 0
  | .persistent _, _ => 0

/-- The objects a lender's slot hangs from: its chain's. -/
def Lender.nodes : Lender → List Nat
  | .parked _ => []
  | .slot chain => chain
  | .persistent chain => chain

/-- **What an edge writer copies or fills** (`EdgeWriter.op`): `copy src`,
`lean_copy_expand_array`'s non-exclusive path, copying the shared array
`src` slot by slot (`*dest = *it; lean_inc(*it);`, object.cpp), then
dropping `src` (`lean_dec(a)`); `fill v`, `lean_mk_array`, storing the
word `v` into every slot, then one `lean_inc_n(v, sz - 1)` (the first
slot takes the owned argument's reference). -/
inductive EdgeOp where
  | copy (src : Nat)
  | fill (v : Nat)
  deriving DecidableEq, Repr

/-- **An edge writer paused part way** (ghost state, a `PendingOp.writer`):
another thread inside `lean_copy_expand_array` (non-exclusive) or
`lean_mk_array`, writing the slots of its fresh array `dst` (`m_size`
already `size`, its first `cursor` slots stored: the ghost body is
`.array cap xs`, `xs` the stored prefix) before their increments. `out`
names the slots, by physical index, whose increments are outstanding:
each is one `edgeInc dst a` entry, `a` the slot's word, so two slots
holding the same pointer are two entries and two keys
(`PendingEdgesWF.ledger`: the entries are the projection of the keys).
The writer parks its reference to `dst`, a copy's to `src`, and a
fill's to a pointer `v` until its first slot takes it
(`EdgeWriter.parked`): those are no other step's to spend
(`OtherStep.notPending`). Its steps are `PendStep`'s. -/
structure EdgeWriter where
  dst : Nat
  op : EdgeOp
  size : Nat
  cursor : Nat
  out : List Nat
  deriving DecidableEq, Repr

/-- The references an edge writer parks: its destination's, a copy's
source's, and a fill's pointer argument's before the first slot takes
it. -/
def EdgeWriter.parked (w : EdgeWriter) (q : Nat) : Nat :=
  (if q = w.dst then 1 else 0) + match w.op with
    | .copy src => if q = src then 1 else 0
    | .fill v => if q = v ∧ w.cursor = 0 ∧ ¬ IsScalar v then 1 else 0

/-- The objects an edge writer reads its slots from and keeps alive as
the lender of its outstanding increments: a copy's source (each
outstanding slot's target is the source's slot of the same index). A
fill's lender is its destination's first slot, the destination itself
framed separately (`OtherStep.writerFrame`). -/
def EdgeWriter.nodes (w : EdgeWriter) : List Nat :=
  match w.op with
  | .copy src => [src]
  | .fill _ => []

/-- **An operation in flight on another thread** (ghost state):
- `acquire a n l`, a held-reference acquisition of `n` references
  to a multi-threaded `a` whose atomic add has not run (`n` `incPending a`
  entries, `PendingWF.ledger`: `lean_inc_ref_n`'s inline batch, at most
  `LEAN_RC_INC_MAX`, `PendingOp.OK`, or `n = 1`, `lean_inc`'s), with its
  one lender `l`. A larger request on a multi-threaded object is a loop of
  such adds, each checking the count again (`lean_inc_ref_huge_n`): a
  record is the chunk in flight, not the rest of the request; on a
  single-threaded one it is one store, no pending state. Another thread
  begins and commits an acquisition within the run by its own steps
  (`PendStep.begin`, `PendStep.commit`, `EnvStep.pending`); one begun and
  committed together is one primitive step (`Prim.incRefN`). The call's
  own steps add or remove none (`OtherStep.pend_eq`, the own steps'
  `pend`);
- `writer w`, an edge writer (`EdgeWriter`): increments for slots
  already written (`lean_mk_array`'s fill, a copy's) are not acquisitions
  but `edgeInc` entries, attributed to their slots by the writer's record
  (`PendingEdgesWF`). A writer starts, advances and finishes within the
  run by its own steps (`PendStep`, `EnvStep.pending`);
- `refGet x w incd lender`, an open get window: `lean_st_ref_get` on a
  multi-threaded ref `x` at a nonzero count (`ref_maybe_mt`,
  io.cpp:1527-1555) has exchanged its `m_value` slot, which held `w`,
  with null, and, once `incd`, incremented `w`; it writes `w` back next
  (`exchange(val)`), and returns the increment's reference. While the
  slot is null every other ref primitive on `x` spins (`get` and `take`
  loop on null, `swap`'s compare-exchange waits for a non-null word, `put`
  follows only a `take`), so no other step writes the slot
  (`EnvStep.write`'s and `PendStep.getOpen`'s premises that no window is
  open on the ref they write). The getter's receiver `x` is lent as an
  acquisition's object is (`Lender`: a reference the getter parks, or a
  chain of owning slots from an object it holds, a borrowed receiver);
  the window parks the lender's reference, the slot's reference to `w`
  and, once `incd`, the increment's (`PendingOp.parked`); its steps are
  `PendStep.getOpen`, `getInc` and `getClose`. Retention reads the window
  as the slot it empties (`GState.logHeap`). On a single-threaded ref
  at a positive count `lean_st_ref_get` takes no window: it reads the
  slot and increments the word, an `EnvPrim` increment of an object the
  getter reaches. A persistent ref (count 0) and one at a stuck count
  (`rcStuckSt` or below) take the exchange path too, windows this record
  does not model (`PendingOp.OK` asks a nonzero shared count): a
  persistent ref's, PREF; a stuck ref's, unshared, STREF (docs/TRUST.md). -/
inductive PendingOp where
  | acquire (a n : Nat) (lender : Lender)
  | writer (w : EdgeWriter)
  | refGet (x w : Nat) (incd : Bool) (lender : Lender)
  deriving DecidableEq, Repr

/-- The references an operation in flight parks. -/
def PendingOp.parked : PendingOp → Nat → Nat
  | .acquire _ _ l => l.parkedAt
  | .writer w => w.parked
  | .refGet _ w incd l => fun q =>
    l.parkedAt q + if q = w ∧ ¬ IsScalar w then (if incd then 2 else 1) else 0

/-- The acquisitions of `x` an operation in flight makes. -/
def PendingOp.acquires : PendingOp → Nat → Nat
  | .acquire a n _, x => if x = a then n else 0
  | .writer _, _ => 0
  | .refGet _ _ _ _, _ => 0

/-- The objects an operation in flight's lender hangs from (`GState.PendKept`
keeps them): an acquisition's lender's, an edge writer's source
(`EdgeWriter.nodes`). An edge writer's destination is framed by
`OtherStep.writerFrame` instead; a get window's, its receiver's lender's
(`Lender.nodes`: a borrowed receiver's chain of owning slots, empty for a
parked receiver). The window's ref's own slot is not lent but held null
by the window: no other step writes it (`EnvStep.write`'s and
`PendStep.getOpen`'s no-window premises), and `GState.PendKept` keeps the
ref itself (`PendingOp.keptAt`). -/
def PendingOp.nodes : PendingOp → List Nat
  | .acquire _ _ l => l.nodes
  | .writer w => w.nodes
  | .refGet _ _ _ l => l.nodes

/-- The edge writer an operation in flight is, if it is one. -/
def PendingOp.writer? : PendingOp → Option EdgeWriter
  | .acquire _ _ _ => none
  | .writer w => some w
  | .refGet _ _ _ _ => none

/-- The word an open get window on `x` saved (`PendingOp.refGet`), if
it is one. -/
def PendingOp.getWord? (x : Nat) : PendingOp → Option Nat
  | .refGet x' w _ _ => if x' = x then some w else none
  | _ => none

/-- A state of the interleaving with the global invariant's RC state:
the view and bytes, the references all threads own (`held`), the ledger
of transfers in flight, the objects being deleted (`D`, which the global
invariant reads) and the deletions in progress that hold them (`dels`,
one per deleting thread; `Discipline.deletions` ties the two), and the
storage tokens of the other threads' pending blocks (`raw`: blocks
`mi_malloc` handed out, which the thread may write, adopt as an object
or free; `resv`: blocks a zero-size `mi_malloc` reserved, which it may
only free). The tokens are the other threads' pooled, as their
references are (`Accessible.of_thread`): any of them may use one, an
over-approximation, except for the call's and its caller's, which
the run state names (`RunState.mineTok`, `hfTok`) and the other threads'
steps do not change (`OtherStep.tokens`). Every pending block has a token
(`GState.TokensOK`). Along a run from a state of the discipline whose
bytes lay out the view, with well-formed tokens (a premise: the
discipline makes each of the caller's a token, not a pending block), a
caller's token's bytes are kept
(`GRun.pendingBytes`, `RelyPublish.lean`): the call's allocator steps
write only its own tokens' blocks or new ones, an assumed step no
pending byte, and the other steps objects, freed objects and fresh
blocks, which in laid-out bytes are apart from it. The RC
state and the tokens are ghost state: what the runtime's threads have
begun and not finished. -/
structure GState where
  V : AllocView
  rd : ByteReader
  held : Nat → Nat
  L : List InFlight
  D : List Nat
  dels : List DelRun := []
  raw : List (Nat × Nat) := []
  resv : List (Nat × Nat) := []
  marks : List Marking := []
  pend : List PendingOp := []

/-- The word an open get window on `x` saved (`PendingOp.refGet`): the
first window's on `x` (`GState.PendingWF.getOne`: at most one). -/
def GState.getWin (g : GState) (x : Nat) : Option Nat := g.pend.findSome? (PendingOp.getWord? x)

/-- The word an open get window saved is a window's in flight. -/
theorem GState.getWin_mem {g : GState} {y w : Nat} (h : g.getWin y = some w) :
    ∃ b l, .refGet y w b l ∈ g.pend := by
  obtain ⟨op, hop, e⟩ := List.exists_of_findSome?_eq_some h
  cases op with
  | refGet x' w' b l =>
    simp only [PendingOp.getWord?] at e
    split at e
    · next hx => cases e; subst hx; exact ⟨b, l, hop⟩
    · cases e
  | acquire => simp [PendingOp.getWord?] at e
  | writer => simp [PendingOp.getWord?] at e

/-- A ref's null slot refilled with `w`; every other body as it is. -/
def ObjBody.refill (w : Nat) : ObjBody → ObjBody
  | .sealed .ref size [0] => .sealed .ref size [w]
  | b => b

/-- **The heap retention reads** (trusted: docs/TRUST.md): the heap with
each open get window's ref holding the word the window saved
(`GState.getWin`, `ObjBody.refill`). A get empties the slot only while
it holds the slot's reference, parked, and writes the same word back
(`PendStep.getOpen`, `getClose`), so what a frame retains through the
ref it retains through the window; the window's parked reference keeps
the word's object alive meanwhile. Access, layout and bytes read the
heap itself. -/
def GState.logHeap (g : GState) : LeanHeap := fun y =>
  match g.getWin y with
  | some w => (g.V.heap y).map fun o => (o.1, o.2.refill w)
  | none => g.V.heap y

/-- The objects marked so far by a marking in progress, or by one whose
worklist growth failed (`Marking.done`): shared by count, not yet
published. -/
def GState.Marked (g : GState) (x : Nat) : Prop := ∃ r ∈ g.marks, x ∈ r.done

/-- The objects reserved by a marking in progress or failed
(`Marking.res`). -/
def GState.Reserved (g : GState) (x : Nat) : Prop := ∃ r ∈ g.marks, x ∈ r.res

/-- The references a record parks that are another thread's, not the
call's (`Marking.byCall`): the call's own parked references stay its
references (`RunState.mine`). A failed record's are another thread's,
the one that caught the failure: the call does not catch its own
(`OwnStepM.walk` has no failure; `lean_mark_mt`'s callers here let
`std::bad_alloc` propagate). -/
def Marking.foreign (r : Marking) (q : Nat) : Nat := if r.byCall && !r.failed then 0 else r.parked q

theorem Marking.foreign_le (r : Marking) (q : Nat) : r.foreign q ≤ r.parked q := by
  unfold Marking.foreign; split <;> omega

/-- A failed record's parked references are another thread's. -/
theorem Marking.foreign_failed {r : Marking} (h : r.failed = true) (q : Nat) :
    r.foreign q = r.parked q := by simp [Marking.foreign, h]

/-- The objects the call's own marking reserves (`Marking.byCall`). -/
def GState.CallReserved (g : GState) (x : Nat) : Prop := ∃ r ∈ g.marks, r.byCall = true ∧ x ∈ r.res


theorem GState.callReserved_congr {g g' : GState}
    (h : g'.marks.filter (·.byCall) = g.marks.filter (·.byCall)) (x : Nat) :
    g'.CallReserved x ↔ g.CallReserved x := by
  have key : ∀ {g g' : GState}, g'.marks.filter (·.byCall) = g.marks.filter (·.byCall) →
      g'.CallReserved x → g.CallReserved x := fun {g g'} h ⟨r, hr, hb, hx⟩ => by
    have : r ∈ g'.marks.filter (·.byCall) := List.mem_filter.mpr ⟨hr, hb⟩
    rw [h] at this
    exact ⟨r, (List.mem_filter.mp this).1, hb, hx⟩
  exact ⟨key h, key h.symm⟩

theorem GState.CallReserved.reserved {g : GState} {x : Nat} (h : g.CallReserved x) : g.Reserved x :=
  let ⟨r, hr, _, hx⟩ := h; ⟨r, hr, hx⟩


/-- The references the markings in progress or failed park
(`Marking.parked`), summed over them. -/
def GState.markHeld (g : GState) (q : Nat) : Nat := (g.marks.map fun r => r.foreign q).sum

/-- The references the markings park, the call's own marking's included
(`Marking.byCall`): what no thread uses while they mark. -/
def GState.allParked (g : GState) (q : Nat) : Nat := (g.marks.map fun r => r.parked q).sum

/-- The references the call's own marking parks (`Marking.byCall`): still
the call's (`RunState.mine`), set aside from its other uses while it marks. -/
def GState.callParked (g : GState) (q : Nat) : Nat :=
  (g.marks.map fun r => if r.byCall && !r.failed then r.parked q else 0).sum

/-- All the parked references: the other threads' and the call's. -/
theorem GState.allParked_eq (g : GState) (q : Nat) :
    g.allParked q = g.markHeld q + g.callParked q := by
  unfold GState.allParked GState.markHeld GState.callParked
  induction g.marks with
  | nil => rfl
  | cons r t ih =>
    simp only [List.map_cons, List.sum_cons, ih, Marking.foreign]
    split <;> omega

/-- The call is not marking: no record of the call's own marking
(`Marking.byCall`) is in progress, so its thread, not inside
`lean_mark_mt`, may take its other steps (`OwnStep`). -/
def GState.CallIdle (g : GState) : Prop := ∀ r ∈ g.marks, r.byCall = false

/-- With no marking in progress the call is idle. -/
theorem GState.callIdle_nil {g : GState} (h : g.marks = []) : g.CallIdle := by
  intro r hr; rw [h] at hr; cases hr


theorem GState.CallIdle.not_callReserved {g : GState} (h : g.CallIdle) (x : Nat) :
    ¬ g.CallReserved x :=
  fun ⟨r, hr, hb, _⟩ => by rw [h r hr] at hb; cases hb

/-- With no record of the call's own the call is idle. -/
theorem GState.callIdle_of_filter {g : GState} (h : g.marks.filter (·.byCall) = []) :
    g.CallIdle := fun r hr => by
  cases e : r.byCall
  · rfl
  · exact absurd (List.mem_filter.mpr ⟨hr, e⟩) (by rw [h]; exact List.not_mem_nil)

/-- With no record of the call's own, the call parks nothing. -/
theorem GState.callParked_of_idle {g : GState} (h : g.CallIdle) (q : Nat) : g.callParked q = 0 := by
  unfold GState.callParked
  have key : ∀ l : List Marking, (∀ r ∈ l, r.byCall = false) →
      (l.map fun r => if r.byCall && !r.failed then r.parked q else 0).sum = 0 := by
    intro l hl
    induction l with
    | nil => rfl
    | cons r t ih =>
      simp only [List.map_cons, List.sum_cons, hl r List.mem_cons_self, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      exact ih fun r' hr' => hl r' (List.mem_cons_of_mem _ hr')
  exact key _ h

/-- An idle call parks nothing: the discipline's `callParked` at an idle state. -/
theorem GState.CallIdle.callParked_le {g : GState} (h : g.CallIdle) (m : Nat → Nat) (q : Nat) :
    g.callParked q ≤ m q := by
  rw [GState.callParked_of_idle h]; exact Nat.zero_le _

/-- An idle call has no record of its own: the discipline's `callMark` at an idle state. -/
theorem GState.CallIdle.callMark {g : GState} (h : g.CallIdle) {P : Marking → Prop} :
    ∀ r ∈ g.marks, r.byCall = true → P r := fun r hr hb => by rw [h r hr] at hb; cases hb

/-- An idle call has no record of its own: the discipline's `callOne` at an idle state. -/
theorem GState.CallIdle.callOne {g : GState} (h : g.CallIdle) :
    (g.marks.filter (·.byCall)).length ≤ 1 := by
  rw [List.filter_eq_nil_iff.mpr fun r hr => by simp [h r hr]]; exact Nat.zero_le _

/-- With the call's records in progress, the other threads' parked references are
those their records park. -/
theorem GState.markHeld_eq_filter {g : GState} (h : ∀ r ∈ g.marks, r.byCall = true → r.failed = false)
    (q : Nat) : g.markHeld q = ((g.marks.filter fun r => !r.byCall).map fun r => r.parked q).sum := by
  unfold GState.markHeld
  have key : ∀ l : List Marking, (∀ r ∈ l, r.byCall = true → r.failed = false) →
      (l.map fun r => r.foreign q).sum = ((l.filter fun r => !r.byCall).map fun r => r.parked q).sum := by
    intro l hl
    induction l with
    | nil => rfl
    | cons r t ih =>
      have ih := ih fun r' hr' => hl r' (List.mem_cons_of_mem _ hr')
      cases hb : r.byCall
      · have h1 : r.foreign q = r.parked q := by simp [Marking.foreign, hb]
        simp only [List.map_cons, List.sum_cons, List.filter_cons, hb, Bool.not_false, ↓reduceIte,
          h1, ih]
      · have h0 : r.foreign q = 0 := by simp [Marking.foreign, hb, hl r List.mem_cons_self hb]
        simp only [List.map_cons, List.sum_cons, List.filter_cons, hb, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte, h0, ih, Nat.zero_add]
  exact key _ h

/-- The call's parked references, by its records. -/
theorem GState.callParked_eq_filter (g : GState) (q : Nat) :
    g.callParked q = ((g.marks.filter (·.byCall)).map fun r => if !r.failed then r.parked q else 0).sum := by
  unfold GState.callParked
  have key : ∀ l : List Marking, (l.map fun r => if r.byCall && !r.failed then r.parked q else 0).sum =
      ((l.filter (·.byCall)).map fun r => if !r.failed then r.parked q else 0).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons r t ih =>
      cases hb : r.byCall
      · simp only [List.map_cons, List.sum_cons, List.filter_cons, hb, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte, ih, Nat.zero_add]
      · simp only [List.map_cons, List.sum_cons, List.filter_cons, hb, Bool.true_and, ↓reduceIte, ih]
  exact key _

/-- A step keeping the call's records keeps what the call parks. -/
theorem GState.callParked_congr {g g' : GState} (h : g'.marks.filter (·.byCall) = g.marks.filter (·.byCall))
    (q : Nat) : g'.callParked q = g.callParked q := by
  rw [GState.callParked_eq_filter, GState.callParked_eq_filter, h]

/-- At most one record of the call's, parking only the call's references: the call
parks at most its references. -/
theorem GState.callParked_le_of_one {g : GState} {m : Nat → Nat}
    (h1 : (g.marks.filter (·.byCall)).length ≤ 1)
    (hp : ∀ r ∈ g.marks, r.byCall = true → ∀ q, r.parked q ≤ m q) (q : Nat) : g.callParked q ≤ m q := by
  rw [GState.callParked_eq_filter]
  have hp' : ∀ r ∈ g.marks.filter (·.byCall), ∀ q, r.parked q ≤ m q := fun r hr =>
    hp r (List.mem_filter.mp hr).1 (by simpa using (List.mem_filter.mp hr).2)
  generalize g.marks.filter (·.byCall) = l at h1 hp'
  match l, h1, hp' with
  | [], _, _ => exact Nat.zero_le _
  | [r], _, hp' =>
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    split
    · exact hp' r List.mem_cons_self q
    · exact Nat.zero_le _

/-- The references the operations in flight park (`PendingOp.parked`),
summed over them. -/
def GState.pendHeld (g : GState) (q : Nat) : Nat := (g.pend.map fun op => op.parked q).sum

theorem List.sum_map_erase {α : Type} [DecidableEq α] {l : List α} {w : α} {F : α → Nat}
    (hw : w ∈ l) : ((l.erase w).map F).sum + F w = (l.map F).sum := by
  induction l with
  | nil => cases hw
  | cons y t ih =>
    by_cases e : y = w
    · subst e; simp; omega
    · rw [List.erase_cons_tail (by simpa using e)]
      have := ih ((List.mem_cons.mp hw).resolve_left (Ne.symm e))
      simp only [List.map_cons, List.sum_cons]; omega

/-- The references an open get window parks to its word (`PendingOp.parked`'s
word part): the slot's, once the window opens, and the increment's, once
`incd`. -/
def PendingOp.winParked : PendingOp → Nat → Nat
  | .refGet _ w incd _ => fun q => if q = w ∧ ¬ IsScalar w then (if incd then 2 else 1) else 0
  | _ => fun _ => 0

/-- The references the open get windows park to their words, summed
(`PendingOp.winParked`): those a get's own steps produce and park at once
(`OtherStep.notPending`). -/
def GState.winHeld (g : GState) (q : Nat) : Nat := (g.pend.map fun op => op.winParked q).sum

/-- The references set aside from the other threads' use (trusted:
docs/TRUST.md): the markings' parked ones (`markHeld`, a marking thread
paused inside `lean_mark_mt`; the call's own records in progress are not
among them, `Marking.foreign`: the call's parked references are in
`mine` and `hf`) and the operations in flight's (`pendHeld`, a lender's
reference, which its paused operation retains: it keeps the lender, and
the object it lends from, alive until the operation commits, and is not
spent by it). A paused thread's counted references back no other
thread's access: a pointer lent across threads without an increment is
a C/FFI pattern outside the claim (docs/TRUST.md, `OtherAccessible`). -/
def GState.parkedHeld (g : GState) (q : Nat) : Nat := g.markHeld q + g.pendHeld q

/-- A step keeping the markings' and the operations' parked references
keeps what is parked. -/
theorem GState.parkedHeld_of {g g' : GState} (hm : ∀ q, g'.markHeld q = g.markHeld q)
    (hp : g'.pend = g.pend) (q : Nat) : g'.parkedHeld q = g.parkedHeld q := by
  simp only [GState.parkedHeld, GState.pendHeld, hm, hp]

/-- A step keeping the operations in flight keeps what they park. -/
theorem GState.pendHeld_of_eq {g g' : GState} (h : g'.pend = g.pend) (q : Nat) :
    g'.pendHeld q = g.pendHeld q := by
  simp only [GState.pendHeld, h]

/-- The acquisitions of `a` in flight (`PendingOp.acquires`), summed. -/
def GState.pendAcq (g : GState) (a : Nat) : Nat := (g.pend.map fun op => op.acquires a).sum

/-- With no operation in flight nothing is parked for one. -/
theorem GState.pendHeld_nil {g : GState} (h : g.pend = []) (q : Nat) : g.pendHeld q = 0 := by
  simp [GState.pendHeld, h]

/-- With no operation in flight no acquisition is. -/
theorem GState.pendAcq_nil {g : GState} (h : g.pend = []) (a : Nat) : g.pendAcq a = 0 := by
  simp [GState.pendAcq, h]

/-- The edge writers in flight (`PendingOp.writer`). -/
def GState.writers (g : GState) : List EdgeWriter := g.pend.filterMap PendingOp.writer?

/-- The elements of an array body (`[]` for any other). -/
def ObjBody.elems : ObjBody → List Nat
  | .array _ xs => xs
  | _ => []

/-- The word an edge writer's destination holds at slot `k` in `g` (`0`
if it has none). -/
def GState.slotWord (g : GState) (r k : Nat) : Nat :=
  (((g.V.heap r).map fun o => o.2.elems).getD []).getD k 0

/-- No object gains an edge to `x` from `g` to `g'`: each object of `g'`
has at most the edges to `x` it had in `g` (none if it was absent). -/
def GState.NoGain (g g' : GState) (x : Nat) : Prop :=
  ∀ y o', g'.V.heap y = some o' → o'.2.refs.count x ≤ ((g.V.heap y).map fun o => o.2.refs.count x).getD 0

/-- With no edge to `x` before, and none gained, there is none after. -/
theorem GState.NoGain.unref {g g' : GState} {x : Nat} (h : g.NoGain g' x)
    (hu : ∀ y o, g.V.heap y = some o → o.2.refs.count x = 0) :
    ∀ y o', g'.V.heap y = some o' → o'.2.refs.count x = 0 := fun y o' hy => by
  have := h y o' hy
  cases e : g.V.heap y with
  | none => rw [e] at this; simpa using this
  | some o => rw [e] at this; simp only [Option.map_some, Option.getD_some, hu y o e] at this; omega

/-- A step keeping every body, as a map of the bodies, gains no edge. -/
theorem GState.NoGain.of_snd {g g' : GState} {x : Nat}
    (h : ∀ y, (g'.V.heap y).map Prod.snd = (g.V.heap y).map Prod.snd) : g.NoGain g' x :=
  fun y o' hy => by
    have e := h y
    rw [hy] at e
    cases e' : g.V.heap y with
    | none => rw [e'] at e; cases e
    | some o => rw [e'] at e; simp only [Option.map_some, Option.some.injEq] at e; simp [e]

/-- A step keeping every body gains no edge. -/
theorem GState.NoGain.of_body {g g' : GState} {x : Nat}
    (h : ∀ y o', g'.V.heap y = some o' → ∃ o, g.V.heap y = some o ∧ o'.2 = o.2) : g.NoGain g' x :=
  fun y o' hy => by obtain ⟨o, ho, hb⟩ := h y o' hy; rw [ho, hb]; simp

/-- **The pending increments the edge writers' records name**: one
`edgeInc dst a` per outstanding slot `k` of each writer, `a` the word its
destination holds at `k` (the projection of the keyed obligations
`(writer, slot, target)` onto the ledger's entries). -/
def GState.writerEntries (g : GState) : List InFlight :=
  g.writers.flatMap fun w => w.out.map fun k => .edgeInc w.dst (g.slotWord w.dst k)

/-- With no operation in flight there is no edge writer. -/
theorem GState.writers_nil {g : GState} (h : g.pend = []) : g.writers = [] := by
  simp [GState.writers, h]

theorem PendingOp.writers_cons (op : PendingOp) (l : List PendingOp) :
    (op :: l).filterMap PendingOp.writer? = (op.writer?.toList ++ l.filterMap PendingOp.writer?) := by
  cases op <;> simp [List.filterMap, PendingOp.writer?]

/-- Replacing a writer's record replaces it among the writers. -/
theorem PendingOp.writers_map (w w' : EdgeWriter) (l : List PendingOp) :
    (l.map fun op => if op = .writer w then .writer w' else op).filterMap PendingOp.writer? =
      (l.filterMap PendingOp.writer?).map fun x => if x = w then w' else x := by
  induction l with
  | nil => rfl
  | cons op l ih =>
    simp only [List.map_cons, PendingOp.writers_cons, ih, List.map_append]
    congr 1
    cases op with
    | acquire => simp [PendingOp.writer?]
    | writer x => by_cases e : x = w <;> simp [PendingOp.writer?, e]
    | refGet => simp [PendingOp.writer?]

/-- Erasing an acquisition's record keeps the writers. -/
theorem PendingOp.writers_erase_acquire (a n : Nat) (ld : Lender) (l : List PendingOp) :
    (l.erase (.acquire a n ld)).filterMap PendingOp.writer? = l.filterMap PendingOp.writer? := by
  induction l with
  | nil => rfl
  | cons op l ih =>
    by_cases e : op = .acquire a n ld
    · subst e; simp [PendingOp.writers_cons, PendingOp.writer?]
    · rw [List.erase_cons_tail (by simpa using e), PendingOp.writers_cons,
        PendingOp.writers_cons, ih]

/-- Erasing a writer's record erases it among the writers. -/
theorem PendingOp.writers_erase_writer (w : EdgeWriter) (l : List PendingOp) :
    (l.erase (.writer w)).filterMap PendingOp.writer? = (l.filterMap PendingOp.writer?).erase w := by
  induction l with
  | nil => rfl
  | cons op l ih =>
    by_cases e : op = .writer w
    · subst e; simp [PendingOp.writer?]
    · rw [List.erase_cons_tail (by simpa using e), PendingOp.writers_cons,
        PendingOp.writers_cons, ih]
      cases op with
      | acquire => simp [PendingOp.writer?]
      | refGet => simp [PendingOp.writer?]
      | writer x =>
        have : x ≠ w := fun h => e (h ▸ rfl)
        simp only [PendingOp.writer?, Option.toList_some, List.cons_append, List.nil_append]
        rw [List.erase_cons_tail (by simpa using this)]


/-- Erasing a get window's record keeps the writers. -/
theorem PendingOp.writers_erase_refGet (x w : Nat) (b : Bool) (ld : Lender) (l : List PendingOp) :
    (l.erase (.refGet x w b ld)).filterMap PendingOp.writer? = l.filterMap PendingOp.writer? := by
  induction l with
  | nil => rfl
  | cons op l ih =>
    by_cases e : op = .refGet x w b ld
    · subst e; simp [PendingOp.writers_cons, PendingOp.writer?]
    · rw [List.erase_cons_tail (by simpa using e), PendingOp.writers_cons,
        PendingOp.writers_cons, ih]

/-- Advancing a get window's record keeps the writers. -/
theorem PendingOp.writers_map_refGet (x w : Nat) (ld : Lender) (l : List PendingOp) :
    (l.map fun op => if op = .refGet x w false ld then .refGet x w true ld else op).filterMap
      PendingOp.writer? = l.filterMap PendingOp.writer? := by
  induction l with
  | nil => rfl
  | cons op l ih =>
    simp only [List.map_cons, PendingOp.writers_cons, ih]
    congr 1
    by_cases e : op = .refGet x w false ld
    · subst e; simp [PendingOp.writer?]
    · simp [e]
/-- An owning edge from `y` to `x`: `y` holds more slots to `x` than its
`stale` entries and attributed pending increments (`edgeInc`) to `x`
discount. -/
def GState.OwnsEdge (g : GState) (y x : Nat) : Prop :=
  ∃ o, g.V.heap y = some o ∧ g.L.count (.stale y x) + g.L.count (.edgeInc y x) < o.2.refs.count x

/-- **A chain of owning edges to `a`, in `g`**: nonempty, off the
deletion list, each next object by an owning edge from the one before,
and `a` by an owning edge from the last. -/
def GState.ChainTo (g : GState) (chain : List Nat) (a : Nat) : Prop :=
  chain ≠ [] ∧ (∀ y ∈ chain, y ∉ g.D) ∧
    (∀ k y x, chain[k]? = some y → chain[k+1]? = some x → g.OwnsEdge y x) ∧
    ∃ src, chain.getLast? = some src ∧ g.OwnsEdge src a

/-- **A lender of an acquisition of `a`, in `g`**: a parked reference to
`a` itself; or a chain of owning edges to `a` (`GState.ChainTo`) from a
parked root, or from a persistent one. -/
def Lender.OK (g : GState) (a : Nat) : Lender → Prop
  | .parked q => q = a
  | .slot chain => g.ChainTo chain a
  | .persistent chain => g.ChainTo chain a ∧
      ∃ r o, chain.head? = some r ∧ g.V.heap r = some o ∧ o.1.rc = 0

/-- **No acquisition borrows through `y`'s closure slot**: `y` is no
thunk not yet forced (`m_closure` not null), whose one slot with an
edge is its closure (a null `m_value` is no edge). The runtime reads a
thunk's `m_closure` only in `lean_thunk_get_core`'s exchange
(object.cpp:556), which takes the slot's reference, borrowing nothing,
and in the traversals of marking (`lean_mark_mt`, `lean_mark_persistent`)
and deletion (`lean_del_core`), which acquire nothing through it;
compiled code reaches a thunk only through `lean_thunk_get` and
`lean_thunk_get_own`, which read `m_value`. So no acquisition in flight
has a lender chain through an unforced thunk. (One that did would race
the exchange's winner, which consumes the closure's reference and may
free it before the borrowed increment lands.) -/
def GState.NoClosureLender (g : GState) (y : Nat) : Prop :=
  ∀ o size v cl, g.V.heap y = some o → o.2 = .sealed .thunk size [v, cl] → cl = 0

/-- A step keeping `y`'s body keeps it no closure lender. -/
theorem GState.NoClosureLender.of_snd {g g' : GState} {y : Nat} (h : g.NoClosureLender y)
    (hb : (g'.V.heap y).map Prod.snd = (g.V.heap y).map Prod.snd) : g'.NoClosureLender y :=
  fun o' size v cl ho' hb' => by
    rw [ho'] at hb
    cases e : g.V.heap y with
    | none => rw [e] at hb; cases hb
    | some o =>
      rw [e] at hb; simp only [Option.map_some, Option.some.injEq] at hb
      exact h o size v cl e (hb.symm.trans hb')

/-- The number of open get windows on `x` (`PendingOp.getWord?`). -/
def GState.winCount (g : GState) (x : Nat) : Nat :=
  g.pend.countP fun op => (op.getWord? x).isSome

/-- An operation in flight is one atomic add's (at most `LEAN_RC_INC_MAX`
references, `lean_inc_ref_n`'s inline bound), its lender is one
(`Lender.OK`), and none of its lender's objects lends through a
closure slot (`GState.NoClosureLender`); an edge writer's source is an
array off the deletion list (its slots the lenders of its outstanding
increments, `EdgeWriter.WF.lend`); a get window's ref is a ref off the
deletion list whose slot is null, shared, its saved word not null and
shared (as `lean_st_ref_get` reads it from a multi-threaded ref: at the
opening, from the shared closure, `GState.SharedClosed.ref_word`, the
window then carrying it while the slot is null), and the window is the
ref's only one (`GState.winCount`). -/
def PendingOp.OK (g : GState) : PendingOp → Prop
  | .acquire a n l => n ≤ Layout.rcIncMax ∧ l.OK g a ∧ ∀ y ∈ l.nodes, g.NoClosureLender y
  | .writer w => ∀ y ∈ w.nodes, y ∉ g.D ∧ ∃ h cap ys, g.V.heap y = some (h, .array cap ys)
  | .refGet x w _ l => w ≠ 0 ∧ x ∉ g.D ∧
      (∃ h size, g.V.heap x = some (h, .sealed .ref size [0]) ∧ isUnshared h.rc = false ∧ h.rc ≠ 0) ∧
      g.winCount x ≤ 1 ∧
      (¬ IsScalar w → ∃ ow, g.V.heap w = some ow ∧ isUnshared ow.1.rc = false) ∧
      l.OK g x ∧ (∀ y ∈ l.nodes, g.NoClosureLender y) ∧ x ∉ l.nodes

/-- With no marking in progress nothing is parked. -/
theorem GState.markHeld_nil {g : GState} (h : g.marks = []) (q : Nat) : g.markHeld q = 0 := by
  simp [GState.markHeld, h]

/-- With no operation in flight no get window is open. -/
theorem GState.noWindow_of_nil {g : GState} (h : g.pend = []) (x : Nat) :
    ∀ w b l, PendingOp.refGet x w b l ∉ g.pend := by
  intro _ _ _ hm; rw [h] at hm; cases hm

/-- With no operation in flight no get window is open on a protected ref. -/
theorem GState.winNotQ_of_nil {g : GState} {Q : Nat → Prop} (h : g.pend = []) :
    ∀ x w b l, PendingOp.refGet x w b l ∈ g.pend → ¬ Q x :=
  fun x w b l hm => absurd hm (GState.noWindow_of_nil h x w b l)

/-- With no marking in progress nothing is reserved. -/
theorem GState.not_reserved_nil {g : GState} (h : g.marks = []) (x : Nat) : ¬ g.Reserved x := by
  rintro ⟨r, hr, -⟩; rw [h] at hr; cases hr

/-- With no marking in progress nothing is marked. -/
theorem GState.not_marked_nil {g : GState} (h : g.marks = []) (x : Nat) : ¬ g.Marked x := by
  rintro ⟨r, hr, -⟩; rw [h] at hr; cases hr

/-- A step keeping the markings keeps what they marked. -/
theorem GState.marked_of_eq {s s' : GState} (h : s'.marks = s.marks) {x : Nat} (hx : s.Marked x) :
    s'.Marked x := by
  unfold GState.Marked; rw [h]; exact hx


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

/-- Owning reach from roots each reached from other roots is reach from
those. -/
theorem OwnedReach.trans_roots {H : LeanHeap} {L : List InFlight} {P roots roots' : Nat → Prop}
    (hr : ∀ r, roots r → OwnedReach H L P roots' r) {x : Nat} (h : OwnedReach H L P roots x) :
    OwnedReach H L P roots' x := by
  induction h with
  | root h => exact hr _ h
  | edge _ ho hlt hP ih => exact .edge ih ho hlt hP

/-- What owning edges reach from some roots they reach from one of them. -/
theorem OwnedReach.exists_root {H : LeanHeap} {L : List InFlight} {P roots : Nat → Prop} {x : Nat}
    (h : OwnedReach H L P roots x) : ∃ r, roots r ∧ OwnedReach H L P (· = r) x := by
  induction h with
  | @root r hr => exact ⟨r, hr, .root rfl⟩
  | edge _ ho hlt hP ih =>
    obtain ⟨r, hr, h'⟩ := ih
    exact ⟨r, hr, .edge h' ho hlt hP⟩

/-- Owning reach from either of two sets of roots is reach from one of
them. -/
theorem OwnedReach.or_roots {H : LeanHeap} {L : List InFlight} {P R₁ R₂ : Nat → Prop} {x : Nat}
    (h : OwnedReach H L P (fun r => R₁ r ∨ R₂ r) x) :
    OwnedReach H L P R₁ x ∨ OwnedReach H L P R₂ x := by
  induction h with
  | root hr => exact hr.imp .root .root
  | edge _ ho hlt hP ih => exact ih.imp (fun h => .edge h ho hlt hP) (fun h => .edge h ho hlt hP)

/-- **What a step changing one object's edges alone reaches**: with the
roots no more and every owning edge from an object but `d` one before,
what is reached after was reached before, or `d` was. -/
theorem OwnedReach.back_or {H H' : LeanHeap} {L L' : List InFlight} {P roots roots' : Nat → Prop}
    (d : Nat) (hr : ∀ x, roots' x → roots x)
    (he : ∀ y x o', y ≠ d → H' y = some o' → L'.count (.stale y x) < o'.2.refs.count x →
      ∃ o, H y = some o ∧ L.count (.stale y x) < o.2.refs.count x)
    {x : Nat} (h : OwnedReach H' L' P roots' x) :
    OwnedReach H L P roots x ∨ OwnedReach H L P roots d := by
  induction h with
  | root h => exact .inl (.root (hr _ h))
  | @edge y x o' _ ho' hlt hP ih =>
    rcases ih with hy | hd
    · by_cases e : y = d
      · subst e; exact .inr hy
      · obtain ⟨o, ho, hlt'⟩ := he y x o' e ho' hlt
        exact .inl (.edge hy ho hlt' hP)
    · exact .inr hd

/-- With no edge into `x` and `x` no root, nothing reaches `x`. -/
theorem OwnedReach.not_of_unreferenced {H : LeanHeap} {L : List InFlight} {P roots : Nat → Prop}
    {x : Nat} (hr : ¬ roots x) (hin : ∀ y o, H y = some o → o.2.refs.count x = 0) :
    ¬ OwnedReach H L P roots x := by
  intro h
  cases h with
  | root h => exact hr h
  | edge _ ho hlt _ => rw [hin _ _ ho] at hlt; omega

/-- The same with no owning edge to `x`: each slot naming it a `stale` one. -/
theorem OwnedReach.not_of_unowned {H : LeanHeap} {L : List InFlight} {P roots : Nat → Prop}
    {x : Nat} (hr : ¬ roots x) (hin : ∀ y o, H y = some o → o.2.refs.count x = L.count (.stale y x)) :
    ¬ OwnedReach H L P roots x := by
  intro h
  cases h with
  | root h => exact hr h
  | edge _ ho hlt _ => rw [hin _ _ ho] at hlt; omega

/-- What the threads reach through references they have not parked: by
owning edges from an address of which the threads hold more references
than the markings park, the call's own included (`allParked r < held r`),
or from a persistent object off the deletion list. A marking's
reservation is private: none of it is reached so (`MarkSplit.start`,
`Discipline.reservedPrivate`). -/
abbrev GState.UnparkedReach (g : GState) : Nat → Prop :=
  OwnedReach g.V.heap g.L (fun _ => True) fun r =>
    g.allParked r < g.held r ∨ (∃ o, g.V.heap r = some o ∧ o.1.rc = 0) ∧ r ∉ g.D

/-- The global invariant at a state. -/
def GState.Inv (s : GState) : Prop := GlobalInv s.V s.held s.L s.D

/-- The storage tokens are well formed: each names a pending block, no
block has two (a block is a thread's raw one or its reservation, not
both, and has one owner), every pending block has one (the call's and
its caller's are tokens too, which `RunState.mineTok` and `hfTok` name),
and a reservation is a `mi_malloc(0)` block, of mimalloc's smallest
size. -/
def GState.TokensOK (s : GState) : Prop :=
  (s.raw ++ s.resv).Nodup ∧ (∀ b ∈ s.raw ++ s.resv, b ∈ s.V.pending) ∧
    (∀ b ∈ s.resv, b.2 = miMallocExtent 0) ∧ ∀ b ∈ s.V.pending, b ∈ s.raw ++ s.resv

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
  | scratch {s : GState} {rd' : ByteReader} :
      (∀ x, rd' x ≠ s.rd x → s.V.Apart x 1 ∧ x < A.top) →
      Prim A (fun _ => 0) (fun _ => 0) s s.V rd' s.L

/-- Each primitive's heap move is an `RCMove`. -/
theorem Prim.rcMove {c p : Nat → Nat} {s : GState} {V' : AllocView} {rd' : ByteReader}
    {L' : List InFlight} (h : Prim A c p s V' rd' L') : ∃ fresh, RCMove s.V.heap V'.heap fresh := by
  cases h with
  | scratch => exact ⟨fun _ => False, RCMove.refl _ _⟩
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
  | scratch => exact NoNewPersistent.refl _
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

/-- A primitive gives no object it keeps a new reference: a surviving
object keeps its body (`RCMove`). -/
theorem Prim.no_gain {c p : Nat → Nat} {s : GState} {V' : AllocView} {rd' : ByteReader}
    {L' : List InFlight} (h : Prim A c p s V' rd' L') {x : Nat} {o o' : Obj}
    (ho : s.V.heap x = some o) (ho' : V'.heap x = some o') (y : Nat) :
    o'.2.refs.count y = o.2.refs.count y := by
  obtain ⟨_, hmv⟩ := h.rcMove
  rw [(hmv.2.2 x o o' ho ho').1]

/-! ## No primitive shares an object

An object is shared when its count is multi-threaded or persistent
(`isUnshared` false: object.cpp's `is_unshared`, Mark.lean); a stuck
single-threaded count (`LEAN_RC_STUCK_ST` or below) is unshared. The RC
primitives never share an object: a single-threaded count stays
positive, or overflows to the stuck band (`lean_inc_ref_n`'s wrap, by at
most `LEAN_RC_INC_MAX`, or `lean_inc_ref_huge_n`'s stick), a stuck one
is never changed, and a copy's fresh result is at count 1. Only a
marking shares an object (`EnvMark`). -/

theorem isUnshared_iff (rc : Int) : isUnshared rc = true ↔ 0 < rc ∨ rc ≤ Layout.rcStuckSt := by
  simp [isUnshared]

theorem isUnshared_decRefCold {rc rc' : Int} (h : decRefCold rc = some rc')
    (hu : isUnshared rc = true) : isUnshared rc' = true := by
  rw [isUnshared_iff] at hu ⊢
  have e1 : Layout.rcStuckSt = -2147483648 + 65536 := by decide
  have e2 : Layout.rcStickyDrop = -2147483648 + 536870912 := by decide
  rw [e1] at hu ⊢
  unfold decRefCold at h
  by_cases h1 : rc ≠ 1
  · simp only [h1, ite_true, ne_eq, not_false_eq_true] at h
    by_cases h2 : 0 ≤ rc ∨ rc ≤ Layout.rcStickyDrop
    · simp only [h2, ite_true, Option.some.injEq] at h; omega
    · simp only [h2, ite_false] at h
      rw [e2] at h2; omega
  · simp only [h1, ite_false] at h
    simp only [ne_eq, Decidable.not_not] at h1
    subst h1; cases h

theorem isUnshared_decRef {rc rc' : Int} (h : decRef rc = some rc') (hu : isUnshared rc = true) :
    isUnshared rc' = true := by
  unfold decRef at h
  split at h
  · rw [isUnshared_iff] at hu ⊢; simp only [Option.some.injEq] at h; omega
  · split at h
    · exact isUnshared_decRefCold h hu
    · simp only [Option.some.injEq] at h; exact h ▸ hu

theorem isUnshared_decN {rc rc' : Int} {k : Nat} (h : decN rc k = some rc')
    (hu : isUnshared rc = true) : isUnshared rc' = true := by
  induction k generalizing rc' with
  | zero => simp only [decN, Option.some.injEq] at h; exact h ▸ hu
  | succ k ih =>
    simp only [decN] at h
    cases hk : decN rc k with
    | none => rw [hk] at h; cases h
    | some r => rw [hk] at h; exact isUnshared_decRef h (ih hk)

theorem isUnshared_incRefN {rc : Int} (n : Nat) (hr : RcRange rc) (hu : isUnshared rc = true) :
    isUnshared (incRefN rc n) = true := by
  rw [isUnshared_iff] at hu
  have e1 : Layout.rcStuckSt = -2147483648 + 65536 := by decide
  have e2 : Layout.rcSticky = -2147483648 + 268435456 := by decide
  have e3 : Layout.rcIncMax = 65536 := rfl
  simp only [RcRange, Layout.intMin, Layout.intMax] at hr
  rw [e1] at hu
  have hnu : ¬ 0 < rc → ¬ isUnstuckMt rc = true := fun h0 => by
    simp only [isUnstuckMt, Bool.and_eq_true, decide_eq_true_eq, e2]; omega
  unfold incRefN
  by_cases hn : n > Layout.rcIncMax
  · simp only [hn, ite_true]
    unfold incRefHugeN
    by_cases h0 : 0 < rc
    · simp only [h0, ite_true]
      by_cases hb : (n : Int) > Layout.intMax - rc
      · simp only [hb, ite_true]; exact (isUnshared_iff _).mpr (.inr (Int.le_refl _))
      · simp only [hb, ite_false]; rw [isUnshared_iff]; omega
    · simp only [h0, ite_false]
      rw [incRefHugeMt_of_not (hnu h0), isUnshared_iff, e1]; exact hu
  · simp only [hn, ite_false]
    rw [e3] at hn
    by_cases h0 : 0 < rc
    · simp only [h0, ite_true]
      rw [isUnshared_iff, e1]
      simp only [wrap32]; omega
    · simp only [h0, ite_false, hnu h0]
      rw [isUnshared_iff, e1]; exact hu

theorem isUnshared_incIter {rc : Int} (k : Nat) (hr : RcRange rc) (hu : isUnshared rc = true) :
    isUnshared (incIter rc k) = true := by
  have key : RcRange (incIter rc k) ∧ isUnshared (incIter rc k) = true := by
    induction k with
    | zero => exact ⟨hr, hu⟩
    | succ k ih => exact ⟨incRefN_one_range ih.1, isUnshared_incRefN 1 ih.1 ih.2⟩
  exact key.2

/-- An object shared after a step was there, and shared, before it. -/
def NoNewShared (H H' : LeanHeap) : Prop :=
  ∀ c o', H' c = some o' → isUnshared o'.1.rc = false →
    ∃ o, H c = some o ∧ isUnshared o.1.rc = false

theorem NoNewShared.refl (H : LeanHeap) : NoNewShared H H := fun _ o' h h0 => ⟨o', h, h0⟩

theorem NoNewShared.trans {H₁ H₂ H₃ : LeanHeap} (h₁ : NoNewShared H₁ H₂)
    (h₂ : NoNewShared H₂ H₃) : NoNewShared H₁ H₃ := fun c o h h0 =>
  let ⟨_, h₂', e₂⟩ := h₂ c o h h0; h₁ c _ h₂' e₂

theorem NoNewShared.setRc {H : LeanHeap} {a : Nat} {o : Obj} {r : Int} (ho : H a = some o)
    (h : isUnshared o.1.rc = true → isUnshared r = true) : NoNewShared H (H.setRc a r) := by
  intro c o' hc h0'
  by_cases e : c = a
  · subst e
    simp only [LeanHeap.setRc, ite_true, ho, Option.map_some, Option.some.injEq] at hc
    subst hc
    exact ⟨o, ho, Bool.eq_false_iff.mpr fun hu => by
      have := h hu; simp only at h0'; rw [this] at h0'; cases h0'⟩
  · simp only [LeanHeap.setRc, e, ite_false] at hc; exact ⟨o', hc, h0'⟩

theorem NoNewShared.set_fresh {H : LeanHeap} {r : Nat} (o : Obj) (h : isUnshared o.1.rc = true) :
    NoNewShared H (H.set r o) := by
  intro c o' hc h0
  by_cases e : c = r
  · subst e; simp only [LeanHeap.set, ite_true, Option.some.injEq] at hc; subst hc
    rw [h] at h0; cases h0
  · simp only [LeanHeap.set, e, ite_false] at hc; exact ⟨o', hc, h0⟩

theorem NoNewShared.erase {H : LeanHeap} (p : Nat) : NoNewShared H (H.erase p) := by
  intro c o' hc h0
  by_cases e : c = p
  · simp [LeanHeap.erase, e] at hc
  · simp only [LeanHeap.erase, e, ite_false] at hc; exact ⟨o', hc, h0⟩

theorem Deletion.noNewShared {H H' : LeanHeap} {a : Nat} {F : List Nat}
    (hD : Deletion H a F H') : NoNewShared H H' := by
  intro c o' hc' h0
  cases hc : H c with
  | none => rw [hD.absent c hc] at hc'; cases hc'
  | some oc =>
    have hcF : c ∉ F := fun hm => by rw [hD.freed c hm] at hc'; cases hc'
    obtain ⟨rc', hk, e⟩ := hD.survivors c oc hc hcF
    rw [hc'] at e; cases e
    exact ⟨oc, rfl, Bool.eq_false_iff.mpr fun hu => by
      have := isUnshared_decN hk hu; simp only at h0; rw [this] at h0; cases h0⟩

theorem DropBy.noNewShared {f : Int → Option Int} {a : Nat} {V V' : AllocView}
    {rd rd' : ByteReader} (hf : ∀ rc rc', f rc = some rc' → isUnshared rc = true → isUnshared rc' = true)
    (h : DropBy f a V rd (.ok (V', rd'))) : NoNewShared V.heap V'.heap := by
  obtain ⟨o, ho, hm⟩ := h
  split at hm
  · next rc' hrc =>
    split at hm
    · obtain ⟨rfl, -⟩ := hm; exact .refl _
    · obtain ⟨o₀, h₀, rfl, -, -⟩ := hm
      rw [ho] at h₀; cases h₀
      exact .setRc ho (hf _ _ hrc)
  · obtain ⟨F, H', hD, rfl, -⟩ := hm
    exact hD.noNewShared

theorem IncEach.noNewShared {ws : List Nat} {V V' : AllocView} {rd rd' : ByteReader}
    (hrange : ∀ c o, V.heap c = some o → RcRange o.1.rc)
    (h : IncEach ws V rd V' rd') : NoNewShared V.heap V'.heap := by
  obtain ⟨rfl, -, -⟩ := h
  intro c o' hc h0
  cases ho : V.heap c with
  | none => simp [ho] at hc
  | some o =>
    simp only [ho, Option.map_some, Option.some.injEq] at hc
    subst hc
    exact ⟨o, rfl, Bool.eq_false_iff.mpr fun hu => by
      have := isUnshared_incIter (ws.count c) (hrange c o ho) hu
      simp only at h0; rw [this] at h0; cases h0⟩

theorem CopyExpandArray.noNewShared {E : RuntimeEnv A} {a r : Nat} {expand : Bool}
    {V V' : AllocView} {rd rd' : ByteReader}
    (hrange : ∀ c o, V.heap c = some o → RcRange o.1.rc)
    (h : CopyExpandArray E a expand V rd (.ok (r, V', rd'))) : NoNewShared V.heap V'.heap := by
  obtain ⟨hdr, cap, elems, ha, hf, rd₁, -, -, hrest⟩ := h
  have h₁ : NoNewShared V.heap (V.heap.set r (copyArrayObj hdr (expandCap cap expand) elems)) :=
    .set_fresh _ (by simp [copyArrayObj, isUnshared])
  split at hrest
  · obtain ⟨rfl, -⟩ := hrest
    exact h₁.trans (.erase _)
  · obtain ⟨V₂, rd₂, hinc, hdec⟩ := hrest
    refine (h₁.trans (hinc.noNewShared fun c o hc => ?_)).trans
      (DropBy.noNewShared (fun _ _ h => isUnshared_decRef h) hdec)
    have hc' : V.heap.set r (copyArrayObj hdr (expandCap cap expand) elems) c = some o := hc
    by_cases e : c = r
    · subst e; simp only [LeanHeap.set, ite_true, Option.some.injEq] at hc'; subst hc'
      simp [RcRange, copyArrayObj, Layout.intMin, Layout.intMax]
    · simp only [LeanHeap.set, e, ite_false] at hc'; exact hrange c o hc'

/-- **No primitive shares an object**: an object multi-threaded or
persistent after a primitive was there, and so, before it. -/
theorem Prim.noNewShared {c p : Nat → Nat} {s : GState} {V' : AllocView} {rd' : ByteReader}
    {L' : List InFlight} (h : Prim A c p s V' rd' L') : NoNewShared s.V.heap V'.heap := by
  have hdr := fun {a : Nat} {V V' : AllocView} {rd rd' : ByteReader}
      (hd : DecRef a V rd (.ok (V', rd'))) =>
    DropBy.noNewShared (fun _ _ h => isUnshared_decRef h) hd
  cases h with
  | scratch => exact NoNewShared.refl _
  | @incRefN _ a n o _ _ _ ho hr _ _ _ hi =>
    obtain ⟨o₁, ho₁, rfl, -, -⟩ := hi
    rw [ho] at ho₁; cases ho₁
    exact .setRc ho (isUnshared_incRefN n hr)
  | decRefLive _ _ _ _ hd =>
    obtain ⟨o, rc', ho, hdec, o₀, h₀, rfl, -, -⟩ := hd
    rw [ho] at h₀; cases h₀
    exact .setRc ho (isUnshared_decRef hdec)
  | decRef _ hd _ _ => exact hdr hd
  | decRefCold _ _ hd _ _ => exact DropBy.noNewShared (fun _ _ h => isUnshared_decRefCold h) hd
  | freeObject _ _ hf => obtain ⟨o, n, -, -, rfl, -⟩ := hf; exact .erase _
  | miFree hp _ hf =>
    rcases hf with ⟨n, hn, -⟩ | hf
    · exact absurd rfl (hp.2.2 _ hn)
    · obtain ⟨o, n, -, -, rfl, -⟩ := hf; exact .erase _
  | copySarray _ _ hc _ _ =>
    obtain ⟨_, _, _, _, hf, _, _, _, hd⟩ := hc
    exact (NoNewShared.set_fresh _ (by simp [copySarrayObj, isUnshared])).trans (hdr hd)
  | copyString _ _ hc _ _ =>
    obtain ⟨_, _, _, _, _, hf, _, _, _, hd⟩ := hc
    exact (NoNewShared.set_fresh _ (by simp [copyStringObj, isUnshared])).trans (hdr hd)
  | copyArray _ _ hrange hc _ _ _ => exact hc.noNewShared hrange
  | sarrayEnsure _ _ he _ _ _ =>
    obtain ⟨o, ho, hm⟩ := he
    split at hm
    · cases hm; exact .refl _
    · obtain ⟨_, _, _, _, hf, _, _, _, hd⟩ := hm
      exact (NoNewShared.set_fresh _ (by simp [copySarrayObj, isUnshared])).trans (hdr hd)
  | stringEnsure _ _ he _ _ _ =>
    obtain ⟨o, ho, hm⟩ := he
    split at hm
    · cases hm; exact .refl _
    · obtain ⟨_, _, _, _, _, hf, _, _, _, hd⟩ := hm
      exact (NoNewShared.set_fresh _ (by simp [copyStringObj, isUnshared])).trans (hdr hd)
  | arrayEnsure _ _ hrange he _ _ _ =>
    obtain ⟨o, ho, hm⟩ := he
    split at hm
    · cases hm; exact .refl _
    · exact hm.noNewShared hrange

/-! ## A primitive's fresh objects -/

/-- A heap move with no fresh address gives no object to an address
without one. -/
theorem RCMove.no_fresh {H H' : LeanHeap} (h : RCMove H H' fun _ => False) {x : Nat} {o' : Obj}
    (hx : H x = none) (hx' : H' x = some o') : False := by
  rw [h.1 x hx id] at hx'; cases hx'

/-- After a fresh object `o` at `r` and a heap move with no fresh
address, an object at an address that had none is `o`'s body. -/
theorem RCMove.fresh_body {H H' : LeanHeap} {r : Nat} {o : Obj}
    (h : RCMove (H.set r o) H' fun _ => False) {x : Nat} {o' : Obj}
    (hx : H x = none) (hx' : H' x = some o') : o'.2 = o.2 := by
  by_cases e : x = r
  · subst e
    rw [(h.2.2 x o o' (by simp [LeanHeap.set]) hx').1]
  · exact (h.no_fresh (by simp [LeanHeap.set, e, hx]) hx').elim

/-- `lean_copy_expand_array`'s fresh object holds its source's
references. -/
theorem CopyExpandArray.fresh_refs {E : RuntimeEnv A} {a r : Nat} {expand : Bool}
    {V V' : AllocView} {rd rd' : ByteReader} (hext : ∀ c o, V.heap c = some o → 8 ≤ o.extent)
    (h : CopyExpandArray E a expand V rd (.ok (r, V', rd'))) {x : Nat} {o' : Obj}
    (hx : V.heap x = none) (hx' : V'.heap x = some o') :
    ∃ oa, V.heap a = some oa ∧ o'.2.refs = oa.2.refs := by
  obtain ⟨hdr, cap, elems, ha, hf, rd₁, -, -, hrest⟩ := h
  have hr := hf.heap_none hext
  have har : a ≠ r := fun e => by rw [e, hr] at ha; cases ha
  have hm : RCMove (V.heap.set r (copyArrayObj hdr (expandCap cap expand) elems)) V'.heap
      fun _ => False := by
    split at hrest
    · next h1 =>
      obtain ⟨rfl, -⟩ := hrest
      refine RCMove.erase fun o ho => ?_
      simp only [LeanHeap.set, har, ite_false, ha, Option.some.injEq] at ho
      subst ho; simp only [h1]; decide
    · obtain ⟨V₂, rd₂, hinc, hdec⟩ := hrest
      exact hinc.rcMove.trans hdec.rcMove
  exact ⟨_, ha, by rw [hm.fresh_body hx hx']; rfl⟩

/-- **A primitive's fresh objects hold only its operands' references**:
an object at an address that had none before the primitive (a copy's
result) holds references only to what an object it consumes a
reference to holds (the array copy's elements; a scalar-array or string
copy holds none). -/
theorem Prim.fresh_refs {c p : Nat → Nat} {s : GState} {V' : AllocView} {rd' : ByteReader}
    {L' : List InFlight} (h : Prim A c p s V' rd' L') {x : Nat} {o' : Obj}
    (hx : s.V.heap x = none) (hx' : V'.heap x = some o') {z : Nat}
    (hz : 0 < o'.2.refs.count z) :
    ∃ a oa, 0 < c a ∧ s.V.heap a = some oa ∧ 0 < oa.2.refs.count z := by
  cases h with
  | scratch => rw [hx] at hx'; cases hx'
  | incRefN _ _ _ _ _ _ hi => exact (hi.rcMove.no_fresh hx hx').elim
  | decRefLive _ _ _ _ hd => exact (hd.rcMove.no_fresh hx hx').elim
  | decRef _ hd _ _ => exact (hd.rcMove.no_fresh hx hx').elim
  | decRefCold _ _ hd _ _ => exact (hd.rcMove.no_fresh hx hx').elim
  | freeObject hp _ hf => exact ((hf.rcMove hp.1.not_persistent).no_fresh hx hx').elim
  | miFree hp _ hf => exact ((hf.rcMove hp).no_fresh hx hx').elim
  | copySarray _ _ hc _ _ =>
    obtain ⟨_, _, _, _, _, _, _, _, hd⟩ := hc
    rw [hd.rcMove.fresh_body hx hx'] at hz
    simp [copySarrayObj, ObjBody.refs, ObjBody.fields] at hz
  | copyString _ _ hc _ _ =>
    obtain ⟨_, _, _, _, _, _, _, _, _, hd⟩ := hc
    rw [hd.rcMove.fresh_body hx hx'] at hz
    simp [copyStringObj, ObjBody.refs, ObjBody.fields] at hz
  | copyArray _ hext _ hc _ _ _ =>
    obtain ⟨oa, ha, e⟩ := hc.fresh_refs hext hx hx'
    exact ⟨_, oa, by simp, ha, by rw [← e]; exact hz⟩
  | sarrayEnsure _ _ he _ _ _ =>
    obtain ⟨o, ho, hm⟩ := he
    split at hm
    · cases hm; rw [hx] at hx'; cases hx'
    · obtain ⟨_, _, _, _, _, _, _, _, hd⟩ := hm
      rw [hd.rcMove.fresh_body hx hx'] at hz
      simp [copySarrayObj, ObjBody.refs, ObjBody.fields] at hz
  | stringEnsure _ _ he _ _ _ =>
    obtain ⟨o, ho, hm⟩ := he
    split at hm
    · cases hm; rw [hx] at hx'; cases hx'
    · obtain ⟨_, _, _, _, _, _, _, _, _, hd⟩ := hm
      rw [hd.rcMove.fresh_body hx hx'] at hz
      simp [copyStringObj, ObjBody.refs, ObjBody.fields] at hz
  | arrayEnsure _ hext _ he _ _ _ =>
    obtain ⟨o, ho, hm⟩ := he
    split at hm
    · cases hm; rw [hx] at hx'; cases hx'
    · obtain ⟨oa, ha, e⟩ := hm.fresh_refs hext hx hx'
      exact ⟨_, oa, by simp, ha, by rw [← e]; exact hz⟩

/-- Each primitive consumes only references the threads hold. -/
theorem Prim.consumed_le {c p : Nat → Nat} {s : GState} {V' : AllocView} {rd' : ByteReader}
    {L' : List InFlight} (h : Prim A c p s V' rd' L') (q : Nat) : c q ≤ s.held q := by
  have hs : ∀ {a : Nat} {own : Nat → Nat}, (∀ q, own q ≤ s.held q) → 1 ≤ own a →
      single a q ≤ s.held q := fun {a} {own} ho ha => by
    by_cases e : q = a
    · subst e; simp only [single_self]; exact Nat.le_trans ha (ho _)
    · simp [single_ne e]
  cases h with
  | scratch => exact Nat.zero_le _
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
being deleted, the global invariant after it (`Prim.envPrim`: for
every primitive in its domain from a state of the invariant there is
such a ledger), and the deletions in progress kept (a primitive's own
deletion, `DecRef`'s, is whole), and so the storage tokens (no primitive
allocates raw storage or frees a pending block). -/
def EnvPrim (A : AddrProfile) (c p : Nat → Nat) (s s' : GState) : Prop :=
  Prim A c p s s'.V s'.rd s'.L ∧ s'.held = (fun q => s.held q + p q - c q) ∧ s'.D = s.D ∧ s'.Inv ∧
    s'.dels = s.dels ∧ s'.raw = s.raw ∧ s'.resv = s.resv ∧ s'.marks = s.marks ∧ s'.pend = s.pend

theorem EnvPrim.inv {c p : Nat → Nat} {s s' : GState} (h : EnvPrim A c p s s') : s'.Inv := h.2.2.2.1

theorem EnvPrim.dels {c p : Nat → Nat} {s s' : GState} (h : EnvPrim A c p s s') :
    s'.dels = s.dels := h.2.2.2.2.1

theorem EnvPrim.store {c p : Nat → Nat} {s s' : GState} (h : EnvPrim A c p s s') :
    s'.raw = s.raw ∧ s'.resv = s.resv := ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩

theorem EnvPrim.marks {c p : Nat → Nat} {s s' : GState} (h : EnvPrim A c p s s') :
    s'.marks = s.marks := h.2.2.2.2.2.2.2.1

theorem EnvPrim.pend {c p : Nat → Nat} {s s' : GState} (h : EnvPrim A c p s s') :
    s'.pend = s.pend := h.2.2.2.2.2.2.2.2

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
    ∃ L'', EnvPrim A c p s ⟨V', rd', fun q => s.held q + p q - c q, L'', s.D, s.dels, s.raw, s.resv, s.marks, s.pend⟩ := by
  cases h with
  | scratch hw => exact ⟨_, .scratch hw, rfl, rfl, by simpa [GState.Inv] using hinv, rfl, rfl, rfl, rfl, rfl⟩
  | @incRefN _ a n o _ _ haD ho hr hcw hia hn hi =>
    obtain ⟨o', ho', hG⟩ := hinv.incRefN haD (fun o₁ h₁ => by rw [ho] at h₁; cases h₁; exact hr) hi
    rw [ho] at ho'; cases ho'
    exact ⟨_, .incRefN haD ho hr hcw hia hn hi, rfl, rfl, by simpa [GState.Inv] using hG, rfl, rfl, rfl, rfl, rfl⟩
  | @decRefLive _ a o rc' _ _ ha ho hdec hcw hd =>
    obtain ⟨o', rc'', ho', hdec', hG⟩ := hinv.decRefLive ha hd
    rw [ho] at ho'; cases ho'
    rw [hdec] at hdec'; cases hdec'
    exact ⟨_, .decRefLive ha ho hdec hcw hd, rfl, rfl, by simpa [GState.Inv] using hG, rfl, rfl, rfl, rfl, rfl⟩
  | decRef hp hd _ _ =>
    obtain ⟨L₂, hS, hL₂, hG, -⟩ := hp.decRef_skips hd
    exact ⟨_, .decRef hp hd hL₂ hS, rfl, rfl, by simpa [GState.Inv] using hG, rfl, rfl, rfl, rfl, rfl⟩
  | decRefCold hp hroot hd _ _ =>
    obtain ⟨L₂, hS, hL₂, hG, -⟩ := hp.decRefCold_skips hroot hd
    exact ⟨_, .decRefCold hp hroot hd hL₂ hS, rfl, rfl, by simpa [GState.Inv] using hG, rfl, rfl, rfl, rfl, rfl⟩
  | freeObject hp hop hf =>
    obtain ⟨op', hop', -, -, hG⟩ := hp.freeObject hf
    rw [hop] at hop'; cases hop'
    exact ⟨_, .freeObject hp hop hf, rfl, rfl, hG, rfl, rfl, rfl, rfl, rfl⟩
  | miFree hp hop hf =>
    obtain ⟨op', hop', -, hG⟩ := hp.miFree hf
    rw [hop] at hop'; cases hop'
    exact ⟨_, .miFree hp hop hf, rfl, rfl, hG, rfl, rfl, rfl, rfl, rfl⟩
  | copySarray hp hext hc _ _ =>
    obtain ⟨-, -, -, -, -, -, L₂, hS, hL₂, hG, -⟩ := hp.copy_skips hext hc
    exact ⟨_, .copySarray hp hext hc hL₂ hS, rfl, rfl, hG, rfl, rfl, rfl, rfl, rfl⟩
  | copyString hp hext hc _ _ =>
    obtain ⟨-, -, -, -, -, -, -, L₂, hS, hL₂, hG, -⟩ := hp.copy_skips hext hc
    exact ⟨_, .copyString hp hext hc hL₂ hS, rfl, rfl, hG, rfl, rfl, rfl, rfl, rfl⟩
  | copyArray hp hext hrange hc _ _ _ =>
    obtain ⟨hdr, cap₀, els₀, ho, -, -, L₂, hS, hL₂, h1, hG, -⟩ := hp.copy_skips hext hrange hc
    exact ⟨_, .copyArray hp hext hrange hc hL₂
      (fun o ho' e => by rw [ho] at ho'; cases ho'; exact h1 e) hS, rfl, rfl, hG, rfl, rfl, rfl, rfl, rfl⟩
  | sarrayEnsure hp hext he _ _ _ =>
    obtain ⟨L₂, hS, hL₂, hG, -, -, hdr, cap₀, els₀, ho, h1, -⟩ := hp.facts_skips hext he
    exact ⟨_, .sarrayEnsure hp hext he hL₂
      (fun o ho' e => by rw [ho] at ho'; cases ho'; exact (h1 e).2.2.2) hS, rfl, rfl, hG, rfl, rfl, rfl, rfl, rfl⟩
  | stringEnsure hp hext he _ _ _ =>
    obtain ⟨L₂, hS, hL₂, hG, -, -, hdr, cap₀, len₀, els₀, ho, h1, -⟩ := hp.facts_skips hext he
    exact ⟨_, .stringEnsure hp hext he hL₂
      (fun o ho' e => by rw [ho] at ho'; cases ho'; exact (h1 e).2.2.2) hS, rfl, rfl, hG, rfl, rfl, rfl, rfl, rfl⟩
  | arrayEnsure hp hext hrange he _ _ _ =>
    obtain ⟨L₂, hS, hL₂, hG, -, -, hdr, cap₀, els₀, ho, h1, -⟩ := hp.facts_skips hext hrange he
    exact ⟨_, .arrayEnsure hp hext hrange he hL₂
      (fun o ho' e => by rw [ho] at ho'; cases ho'; exact (h1 e).2.2.2) hS, rfl, rfl, hG, rfl, rfl, rfl, rfl, rfl⟩

/-! ## The marking helpers -/

/-- The objects a marking from `w` that marks `M` reads (trusted,
docs/TRUST.md): the root, each marked object, and each object a marked
one refers to. The walk reads the count of the root and of every child
it pops (`lean_mark_mt`'s `is_unshared` test, `lean_mark_persistent`'s
`lean_has_rc`), including those it then skips, already shared or
persistent, and the header and fields of each object it marks. -/
def MarkTested (H : LeanHeap) (w : Nat) (M : List Nat) (a : Nat) : Prop :=
  a = w ∨ a ∈ M ∨ ∃ m ∈ M, ∃ o, H m = some o ∧ a ∈ o.2.refs

/-- `lean_mark_mt` or `lean_mark_persistent` as one step that returns,
under the quiescence premise (`Mark.lean`), from bytes that lay out the
view with every object it reads encoded (`AllocView.LaidOff` with the
exceptions outside `MarkTested`: the walk reads the counts of the root
and of each child it pops, skipped ones included, and each marked
object's header and fields, so their bytes must be the objects' and not
only their ghost state; the rest of the heap need not be encoded, so a
marking may run while another thread's private object is midway through
an update; in a run, the run's layout supplies all but the marked
objects, `RunState.Laid.markTested`), in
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
  | markMt {w : Nat} {S : List Nat} : s.V.LaidOff A (¬ MarkTested s.V.heap w M ·) s.rd →
      MarkPre isUnshared w s.V →
      (∀ M, MarkSet isUnshared s.V.heap w M → MarkQuiet s.V.heap s.D w M) → Support s.V.heap S →
      MarkSet isUnshared s.V.heap w M → MarkMt w s.V s.rd (.ok (V', rd')) →
      EnvMark A M s V' rd' (s.L ++ markResetLedger s.V.heap S s.held s.L M)
  | markPersistent {w : Nat} : s.V.LaidOff A (¬ MarkTested s.V.heap w M ·) s.rd →
      MarkPre hasRc w s.V →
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

/-- A count a marking rewrites changes: `markMtRc` moves an unshared
count (a positive one to a negative one, a stuck one, at or below
`LEAN_RC_STUCK_ST`, up to `LEAN_RC_STICKY`), and persistence clears a
nonzero one. -/
theorem markMtRc_ne_self {rc : Int} (hu : isUnshared rc = true) : markMtRc rc ≠ rc := by
  unfold markMtRc
  simp only [isUnshared, Bool.or_eq_true, decide_eq_true_eq] at hu
  have h1 : Layout.rcStuckSt < Layout.rcSticky := by decide
  have h2 : Layout.rcStuckSt < 0 := by decide
  have h3 : Layout.rcSticky < 0 := by decide
  split <;> omega

/-- A marking changes each object it marks: its count is rewritten
(`markMtRc_ne_self`, or a nonzero count cleared). -/
theorem EnvMark.changes {M : List Nat} {s : GState} {V' : AllocView} {rd' : ByteReader}
    {L' : List InFlight} (h : EnvMark A M s V' rd' L') {m : Nat} (hm : m ∈ M) :
    V'.heap m ≠ s.V.heap m := by
  cases h with
  | markMt _ _ _ _ hM hmt =>
    obtain ⟨o, ho, hu⟩ := (hM.sound m hm).live
    obtain ⟨M', hM', rfl, -⟩ := hmt.ok
    simp only [LeanHeap.markRc, (hM.mem_iff hM' m).symm, hm, ite_true, ho, Option.map_some]
    intro e
    have := congrArg (fun o : Option Obj => o.map fun o => o.1.rc) e
    simp only [Option.map_some, Option.some.injEq] at this
    exact markMtRc_ne_self hu this
  | markPersistent _ _ _ hM hmt =>
    obtain ⟨o, ho, hu⟩ := (hM.sound m hm).live
    obtain ⟨M', hM', rfl, -⟩ := hmt.ok
    simp only [LeanHeap.markRc, (hM.mem_iff hM' m).symm, hm, ite_true, ho, Option.map_some]
    intro e
    have := congrArg (fun o : Option Obj => o.map fun o => o.1.rc) e
    simp only [Option.map_some, Option.some.injEq] at this
    simp only [hasRc, bne_iff_ne, ne_eq] at hu
    exact hu this.symm

/-- A marking keeps the global invariant, nothing held changed, with its
ledger (`GlobalInv.markMt`, `GlobalInv.markPersistent`; the corrections
over the marked list `M`, a permutation of the one `GlobalInv.markMt`
names, `MarkSet.perm`). -/
theorem EnvMark.inv {M : List Nat} {s : GState} {V' : AllocView} {rd' : ByteReader}
    {L' : List InFlight} (h : EnvMark A M s V' rd' L') (hinv : s.Inv) : GlobalInv V' s.held L' s.D := by
  cases h with
  | markMt _ _ hq hS hM hm =>
    obtain ⟨M₀, hM₀, hG, -⟩ := hinv.markMtInv hq hS hm
    exact ⟨hG.1.perm (List.Perm.append_left _ ((hM₀.perm hM).filterMap _)), hG.2⟩
  | markPersistent _ _ hq _ hm => exact (hinv.markPersistentInv hq hm).1

/-- Every object a marking marks is encoded before it (its domain). -/
theorem EnvMark.marked_objAt {M : List Nat} {s : GState} {V' : AllocView} {rd' : ByteReader}
    {L' : List InFlight} (h : EnvMark A M s V' rd' L') :
    ∀ m ∈ M, ∀ o, s.V.heap m = some o → ObjAt A s.rd m o := by
  cases h with
  | markMt hV => exact fun m hm o ho => hV.1.objAt ho fun h => h (.inr (.inl hm))
  | markPersistent hV => exact fun m hm o ho => hV.1.objAt ho fun h => h (.inr (.inl hm))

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

/-- **`lean_mark_mt` split into the iterations of its loop** (trusted:
docs/TRUST.md), a marking in progress recorded in `GState.marks`
(`Marking`), so that other threads' steps interleave with it:
- `start`: a thread starts marking `w`, a single-threaded or stuck
  (`isUnshared`) object it holds a reference to, and parks its
  references (`Marking.parked`, `w`'s among them: `0 < parked w`),
  after the entry guard, which reads `w`'s count (object.cpp:687): its
  count word reads as its count (`CountWordAt`). The thread holds a
  reference to `w` itself: a marking of a borrowed root, reached only
  through another of its references (`lean_mark_mt` of a field of an
  object it holds), is outside this rule, a narrower domain than
  `MarkPre`'s. The
  objects the walk marks (`MarkSet`) are reserved: none of `Q`, none on
  the deletion list, none reserved by another marking, and private: none
  reached through a reference not parked (`GState.UnparkedReach`, after
  the parking) nor from the deletion list (that they are not `Visible` is
  `OtherStep`'s rule on reservations). The runtime's thread may hold
  several references into what it marks (`w` and another parent of a
  child, or the child itself); the walk checks none of them, which is why
  all of the thread's are parked. The record is the call's own
  (`Marking.byCall`, `OwnStepM.walk`) or another thread's
  (`OtherStep.callMarks`). A scalar or shared argument returns at
  once (object.cpp:687), no step;
- `step`: one iteration, `MarkStep` from the walk's state over the
  current heap: the popped word, when not a tagged scalar, is an object
  off the deletion list whose count word reads as its count
  (`CountWordAt`: `is_unshared` reads `m_rc`); an object it marks is
  reserved, encoded (`ObjAt`: the walk reads its header and fields), and
  has no `stale` slot. The count is written exactly (`MarkWrites`: its
  `m_rc` bytes alone), and the reset's correction, when it resets one
  (`markResetLedger` of the one object), is added in the same step, so
  the global invariant holds at every pause;
- `fail`: an iteration whose pushes make a growth request, the walk's
  `k`-th, that fails (`std::bad_alloc`, before the push): its count
  write stands, as in `MarkFails`, and the record is kept as failed
  (`Marking.failed`), its objects reserved and marked, its worklist freed
  as the exception unwinds (`todo` empty, `cap` 0) and its requests those
  made up to the failing one (`reqs`, the `k`-th last); a caller catching the exception sees
  `MarkResult.failed`'s state (an uncaught one aborts the process);
- `finish`: the worklist is empty and every object the record reserves
  is marked (`res ⊆ done`: the walk marks all it reserves at its start,
  so a record whose worklist lacks an object it has yet to mark cannot
  finish); the record goes, and its marked objects are published as shared, each encoded, with no `stale` slot,
  its references marked by the walk or to shared objects off the
  deletion list and no marking (what the walk skipped as shared); the
  parked references return to use, and reach no other marking's
  reservation or marks.
Every other step keeps `GState.marks`; only a marking's own steps change
an object it reserves (`OtherStep.reserved`). -/
inductive MarkSplit (A : AddrProfile) (Q : Nat → Prop) : GState → GState → Prop
  | start {s s' : GState} {w : Nat} {o : Obj} {M : List Nat} {parked : Nat → Nat} {byCall : Bool} :
      s.V.heap w = some o → isUnshared o.1.rc = true → 0 < parked w →
      MarkSet isUnshared s.V.heap w M → MarkPre isUnshared w s.V →
      (∀ x ∈ M, ¬ Q x ∧ x ∉ s.D ∧ ¬ s.Reserved x ∧ ¬ s'.UnparkedReach x ∧
        ¬ OwnedReach s.V.heap s.L (fun _ => True) (· ∈ s.D) x) →
      s'.V = s.V → s'.rd = s.rd → s'.held = s.held → s'.L = s.L → s'.D = s.D →
      s'.dels = s.dels → s'.raw = s.raw → s'.resv = s.resv →
      s'.marks = s.marks ++ [⟨w, M, [w], markWorklistInline, [], [], false, parked, byCall⟩] →
      CountWordAt A s.V s.rd w →
      s'.pend = s.pend → MarkSplit A Q s s'
  | step {s s' : GState} {i : Nat} {r : Marking} {t : MarkWalk} {x : Nat} {rest S : List Nat} :
      s.marks[i]? = some r → r.failed = false → r.todo = x :: rest →
      MarkStep isUnshared markMtRc (r.walk s.V.heap) t →
      (¬ IsScalar x → x ∉ s.D ∧ CountWordAt A s.V s.rd x) →
      (∀ y ∈ t.done.drop r.done.length, y ∈ r.res ∧ ¬ Q y ∧ ∀ o, s.V.heap y = some o →
        ObjAt A s.rd y o ∧ ∀ z, s.L.count (.stale y z) = 0) →
      Support s.V.heap S → MarkWrites (t.done.drop r.done.length) markMtRc s.V s.rd s'.V s'.rd →
      s'.held = s.held →
      s'.L = s.L ++ markResetLedger s.V.heap S s.held s.L (t.done.drop r.done.length) →
      s'.D = s.D → s'.dels = s.dels → s'.raw = s.raw → s'.resv = s.resv →
      s'.marks = s.marks.set i ({ r with todo := t.todo, cap := t.cap, reqs := t.reqs, done := t.done }) →
      s'.pend = s.pend → MarkSplit A Q s s'
  | fail {s s' : GState} {i : Nat} {r : Marking} {t : MarkWalk} {x : Nat} {rest S : List Nat}
      {k : Nat} :
      s.marks[i]? = some r → r.failed = false → r.todo = x :: rest →
      MarkStep isUnshared markMtRc (r.walk s.V.heap) t → r.reqs.length < k ∧ k ≤ t.reqs.length →
      (¬ IsScalar x → x ∉ s.D ∧ CountWordAt A s.V s.rd x) →
      (∀ y ∈ t.done.drop r.done.length, y ∈ r.res ∧ ¬ Q y ∧ ∀ o, s.V.heap y = some o →
        ObjAt A s.rd y o ∧ ∀ z, s.L.count (.stale y z) = 0) →
      Support s.V.heap S → MarkWrites (t.done.drop r.done.length) markMtRc s.V s.rd s'.V s'.rd →
      s'.held = s.held →
      s'.L = s.L ++ markResetLedger s.V.heap S s.held s.L (t.done.drop r.done.length) →
      s'.D = s.D → s'.dels = s.dels → s'.raw = s.raw → s'.resv = s.resv →
      s'.marks = s.marks.set i
        ({ r with todo := [], cap := 0, reqs := t.reqs.take k, done := t.done, failed := true }) →
      s'.pend = s.pend → MarkSplit A Q s s'
  | finish {s s' : GState} {i : Nat} {r : Marking} :
      s.marks[i]? = some r → r.failed = false → r.todo = [] →
      (∀ m ∈ r.done, ∃ o, s.V.heap m = some o ∧ ObjAt A s.rd m o ∧
        (∀ z, s.L.count (.stale m z) = 0) ∧ ∀ b ∈ o.2.refs, b ∈ r.done ∨
          ((∃ ob, s.V.heap b = some ob ∧ isUnshared ob.1.rc = false) ∧ b ∉ s.D ∧ ¬ s.Marked b)) →
      s'.V = s.V → s'.rd = s.rd → s'.held = s.held → s'.L = s.L → s'.D = s.D →
      s'.dels = s.dels → s'.raw = s.raw → s'.resv = s.resv → s'.marks = s.marks.eraseIdx i →
      (∀ x, (s'.Reserved x ∨ s'.Marked x) →
        ¬ OwnedReach s.V.heap s.L (fun _ => True) (fun q => 0 < r.parked q) x) →
      (∀ x ∈ r.res, x ∈ r.done) →
      s'.pend = s.pend → MarkSplit A Q s s'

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

theorem LedgerStep.edgeInc {L L' : List InFlight} {H' : LeanHeap} (h : LedgerStep R L L' H')
    (r a : Nat) : L'.count (.edgeInc r a) = L.count (.edgeInc r a) := by
  rcases h with ⟨L₂, rfl, h₂⟩ | ⟨q, rfl, -⟩
  · have h0 : L₂.count (.edgeInc r a) = 0 := List.count_eq_zero_of_not_mem fun hm => by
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

/-- A `LedgerStep`, or a deletion's drop of its node's edge: skipped
drops and one new `stale` entry from a source in `S` (the objects being
deleted) appended. -/
def LedgerStepD (R S : Nat → Prop) (L L' : List InFlight) (H' : LeanHeap) : Prop :=
  LedgerStep R L L' H' ∨ ∃ L₂ y z, S y ∧ L' = L ++ L₂ ++ [.stale y z] ∧
    ∀ x ∈ L₂, ∃ a, x = .skippedDrop a

theorem LedgerStepD.incPending {S : Nat → Prop} {L L' : List InFlight} {H' : LeanHeap}
    (h : LedgerStepD R S L L' H') (a : Nat) :
    L'.count (.incPending a) = L.count (.incPending a) := by
  rcases h with h | ⟨L₂, y, z, -, rfl, h₂⟩
  · exact h.incPending a
  · have h0 : L₂.count (.incPending a) = 0 := List.count_eq_zero_of_not_mem fun hm => by
      obtain ⟨b, hb⟩ := h₂ _ hm; cases hb
    simp [List.count_append, h0]

theorem LedgerStepD.edgeInc {S : Nat → Prop} {L L' : List InFlight} {H' : LeanHeap}
    (h : LedgerStepD R S L L' H') (r a : Nat) :
    L'.count (.edgeInc r a) = L.count (.edgeInc r a) := by
  rcases h with h | ⟨L₂, y, z, -, rfl, h₂⟩
  · exact h.edgeInc r a
  · have h0 : L₂.count (.edgeInc r a) = 0 := List.count_eq_zero_of_not_mem fun hm => by
      obtain ⟨b, hb⟩ := h₂ _ hm; cases hb
    simp [List.count_append, h0]

theorem LedgerStepD.stale {S : Nat → Prop} {L L' : List InFlight} {H' : LeanHeap}
    (h : LedgerStepD R S L L' H') {y : Nat} (hy : (H' y).isSome) (hyS : ¬ S y) (z : Nat) :
    L'.count (.stale y z) = L.count (.stale y z) := by
  rcases h with h | ⟨L₂, y', z', hS, rfl, h₂⟩
  · exact h.stale hy z
  · have h0 : L₂.count (.stale y z) = 0 := List.count_eq_zero_of_not_mem fun hm => by
      obtain ⟨b, hb⟩ := h₂ _ hm; cases hb
    have hne : y' ≠ y := fun e => hyS (e ▸ hS)
    simp [List.count_append, h0, hne]

/-- A deletion's `stale` entries only grow. -/
theorem LedgerStepD.stale_le {S : Nat → Prop} {L L' : List InFlight} {H' : LeanHeap}
    (h : LedgerStepD R S L L' H') {y : Nat} (hy : (H' y).isSome) (z : Nat) :
    L.count (.stale y z) ≤ L'.count (.stale y z) := by
  rcases h with h | ⟨L₂, y', z', -, rfl, -⟩
  · exact Nat.le_of_eq (h.stale hy z).symm
  · simp [List.count_append]

theorem LedgerStepD.reset {S : Nat → Prop} {L L' : List InFlight} {H' : LeanHeap}
    (h : LedgerStepD R S L L' H') {a : Nat} (ha : ¬ R a) {d : Int} (hx : .reset a d ∈ L') :
    .reset a d ∈ L := by
  rcases h with h | ⟨L₂, y, z, -, rfl, h₂⟩
  · exact h.reset ha hx
  · simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with (hx | hx) | hx
    · exact hx
    · obtain ⟨b, hb⟩ := h₂ _ hx; cases hb
    · cases hx

/-- Each primitive's ledger is a `LedgerStep` (by its shape alone): it
adds no correction. -/
theorem Prim.ledger {c p : Nat → Nat} {s : GState} {V' : AllocView} {rd' : ByteReader}
    {L' : List InFlight} (h : Prim A c p s V' rd' L') : LedgerStep R s.L L' V'.heap := by
  cases h with
  | scratch => exact LedgerStep.refl _ _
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

/-- **A step adds no undercounting correction of an object it leaves at a
tracked count, outside `R`**: each source-less entry about `a` of negative
weight after a `LedgerStep` (with its skips untracked) was there before it.
The entries it appends are skips (a skipped increment only of an object at
an untracked count) and corrections of objects of `R`. -/
theorem LedgerStep.negSrcless_back {L L' : List InFlight} {H' : LeanHeap}
    (h : LedgerStep R L L' H') (hsk : SkipsUntracked L L' H') {a : Nat} (ha : ¬ R a)
    {o : Obj} (ho : H' a = some o) (hrc : Layout.rcStickyDrop < o.1.rc) :
    ∀ x ∈ L', x.target = a → x.src = none → x.weight < 0 → x ∈ L := by
  intro x hx hxa _ hxw
  rcases h with ⟨L₂, rfl, h₂⟩ | ⟨q, rfl, -⟩
  · rcases List.mem_append.mp hx with hx | hx
    · exact hx
    · refine Classical.byContradiction fun hn => ?_
      rcases h₂ _ hx with ⟨b, rfl⟩ | ⟨b, rfl⟩ | ⟨b, d, rfl, hR⟩
      · simp [InFlight.weight] at hxw
      · cases hxa
        have hlt : L.count (.skippedInc b) < (L ++ L₂).count (.skippedInc b) := by
          rw [List.count_append, List.count_eq_zero_of_not_mem hn, Nat.zero_add]
          exact List.count_pos_iff.mpr hx
        exact absurd (hsk b o hlt ho) (Int.not_le.mpr hrc)
      · cases hxa; exact ha hR
  · exact (List.mem_filter.mp hx).1

/-- The same after a `LedgerStepD`: a deletion's drop of its node's edge
adds a `stale` entry, which has a source. -/
theorem LedgerStepD.negSrcless_back {S : Nat → Prop} {L L' : List InFlight} {H' : LeanHeap}
    (h : LedgerStepD R S L L' H') (hsk : SkipsUntracked L L' H') {a : Nat} (ha : ¬ R a)
    {o : Obj} (ho : H' a = some o) (hrc : Layout.rcStickyDrop < o.1.rc) :
    ∀ x ∈ L', x.target = a → x.src = none → x.weight < 0 → x ∈ L := by
  rcases h with h | ⟨L₂, y, z, -, rfl, h₂⟩
  · exact h.negSrcless_back hsk ha ho hrc
  · intro x hx _ hxs hxw
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with (hx | hx) | rfl
    · exact hx
    · obtain ⟨b, rfl⟩ := h₂ _ hx; simp [InFlight.weight] at hxw
    · cases hxs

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
  | scratch => exact SkipsUntracked.refl _ _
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

/-! ## Edge writers' steps -/

/-- A fill's first store takes the pointer argument's reference
(`lean_mk_array`: `v` is owned, and the first slot is its reference). -/
def EdgeWriter.movesIn (w : EdgeWriter) (a : Nat) : Bool :=
  match w.op with
  | .fill _ => w.cursor == 0 && !(decide (IsScalar a))
  | .copy _ => false

/-- A store of the word `a` owes an increment: `a` is a pointer, not the
fill's first, moved one. -/
def EdgeWriter.owes (w : EdgeWriter) (a : Nat) : Bool :=
  !(decide (IsScalar a)) && !(w.movesIn a)

/-- A writer's record after a store of `a` at its cursor. -/
def EdgeWriter.stored (w : EdgeWriter) (a : Nat) : EdgeWriter :=
  { w with cursor := w.cursor + 1, out := if w.owes a then w.out ++ [w.cursor] else w.out }

/-- **A step of an operation in flight** (`PendingOp`; trusted:
docs/TRUST.md), another thread's, consuming `c` of its references and
producing `p`: an acquisition's check and its atomic add, apart, and an
edge writer's steps. Each step names one record and changes it alone.

An acquisition, `lean_inc_ref_n(o, n)`'s multi-threaded path for
`n ≤ LEAN_RC_INC_MAX` (lean.h:722-739; also each chunk of
`lean_inc_ref_huge_n`'s loop, object.cpp:459-464, which checks the count
again before each chunk):
- `begin`: the check `lean_is_unstuck_mt(o)` reads the count of `a`, off
  the deletion list, and finds it multi-threaded and above
  `LEAN_RC_STICKY`; the thread, reading `a` from its lender `l`
  (`Lender.OK`, through no unforced thunk's closure slot,
  `GState.NoClosureLender`: compiled code reads a thunk only through its
  value), acquires `n` references not yet counted: `n`
  `incPending a` entries, and the record `.acquire a n l`. Nothing is
  written. A pending record arises only when the check found a tracked
  multi-threaded count: a check that finds the count stuck writes nothing
  and has no pending window, nor does an increment of a persistent object
  (count 0, untracked) or of a single-threaded one (one store): each is
  `Prim.incRefN`'s whole step at that count, a stuck count's references
  `skippedInc` entries (`incSkipped`). So the skip is decided at the
  check, and `commit` is tracked-only;
- `commit`: the `atomic_fetch_sub` of `n` from the count of `a`, whatever
  it is then (a count frozen since the check still moves): `RcUpdate` to
  `rc - n`, multi-threaded and strictly above `LEAN_RC_STUCK_ST` (the
  headroom premise, `Headroom.lean`, at this commit:
  `GlobalCount.commitInc_mt`'s hypothesis), its count word its own
  storage, apart from everything else (`AllocView.CountApart`: the add
  writes it unconditionally, a frozen count's included), the record's `n`
  entries gone with it.

An edge writer (`EdgeWriter`), another thread inside
`lean_copy_expand_array`'s non-exclusive path or `lean_mk_array`
(object.cpp). Each is a whole runtime step under the coarse RC contract,
as `Prim`'s are (RelySteps.lean's opening: primitives are whole steps,
their atomic interleavings `RelyRC.lean`'s): a copy resolves each slot by
its own step, its `lean_inc(*it)`; a fill its slots after the first by
one, `lean_inc_n(v, sz - 1)`, `Prim.incRefN`'s call:
- `start`: the thread, holding its fresh array `dst` (`lean_alloc_array`:
  allocated, encoded with no elements but its size word, whatever that
  holds, single-threaded at count 1, held by the thread's one reference,
  no increment, decrement or undercounting correction of it in flight
  (each ledger entry about it, but a `stale` one, of nonnegative weight),
  no marking's, no other writer's), sets `m_size` to `size` and begins.
  This is a ghost start after `lean_alloc_array`'s initialization: its
  header and `m_capacity` are already encoded, and the allocation's own
  write of `m_size` (which `lean.h` makes before `m_capacity`) is taken
  here, the word written again with the value it gets, a stutter. Its record parks `dst`, a copy's shared
  (not exclusive) source of `size` elements, and a fill's pointer
  argument (`EdgeWriter.parked`). Nothing else changes;
- `store`: the store of the next slot's word `a` (a copy's source's slot
  of the same index, its previous increment resolved, or the fill's
  argument): one word of the destination's storage written, within its
  capacity (the size the writer fills at most its capacity, as at its
  start), the ghost body's prefix extended. A pointer, but the fill's first slot, owes its
  increment: an `edgeInc dst a` entry, and the slot joins the outstanding
  ones (`EdgeWriter.stored`); the fill's first slot takes the argument's
  reference (`c`). A scalar owes nothing. The word an increment is owed on
  has a lender: an owning edge (`GState.OwnsEdge`) from the destination
  (the fill's first slot, whose reference it took) or the copy's source
  (its slot the word is read from), which the writer parks, so no other
  thread's drop frees the word before the increment (`EdgeWriter.WF.lend`);
- `resolve`: the increment of the outstanding slots, all to one target
  `a` (a copy's one slot; a fill's slots, once all are stored:
  `lean_inc_n(v, sz - 1)`), as one `lean_inc_ref_n` of the count it finds
  (`IncRefN`, as `Prim.incRefN`; a chunked huge increment is one step
  too): their `edgeInc` entries go, and the references the count does not
  take are `skippedInc` entries (`incSkipped`);
- `getOpen`, `getInc`, `getClose`: a `lean_st_ref_get` on a shared ref
  `x` whose slot holds `w` (`ref_maybe_mt`'s branch, io.cpp:1531-1546),
  multi-threaded at a nonzero count (a persistent ref's window is not
  modelled, PREF; a ref at a stuck count is unshared, its get its owner's;
  a single-threaded ref's get, a read and an increment, is an `EnvPrim`
  increment): `getOpen` is the `exchange(nullptr)`, the slot null, its
  reference to `w` the thread's (`p`), parked with the getter's lender's
  reference to `x` (a reference it parks, or a chain of owning slots
  from one it holds, `Lender`) by the window it opens
  (`PendingOp.refGet`; no other window on `x`, no lender's slot on `x`),
  asking nothing of `w` (that it is shared follows from the discipline's
  shared closure, `PendStep.pendWF`'s premise);
  `getInc` is `inc(val)`, as one `lean_inc_ref` of the count it finds
  (`IncRefN`, as `resolve`), its reference (`p`) parked too; `getClose`
  is `exchange(val)`, the slot holding `w` again, the slot's reference
  back in it (`c`) and the window gone, the increment's reference the
  thread's. A scalar word has no reference and no count;
- `finish`: with every slot stored and resolved, the destination encoded,
  the record goes: the thread holds `dst` and a copy's source as before,
  no longer parked (the copy's `lean_dec(a)` is the thread's next
  primitive step).
The writer named is the one in flight (`.writer w ∈ s.pend`); its record
alone changes.

Sound over-approximations of interference, each admitting more runs than
the runtime makes and excluding none: a copy's `start` and `store` read
the source's size, exclusivity and slot words from the ghost heap, not its
bytes (`ArraySourceAt`'s check is the whole-copy contract's); `start`
bounds the size by the capacity alone, not fixing a fill's capacity to its
size nor a copy's capacity and linearity mark to `expandCap`'s and
`copyArrayObj`'s; a writer's record at a run's entry need not have a
stored prefix agreeing with its source (`PendingEdgesWF` checks the
outstanding slots' entries, not the prefix); and an acquisition's record
at a run's entry need not be one `begin` makes or `commit` resumes
(`PendingOp.OK` admits records no step of this relation reaches), nor a
copy's record one with a single outstanding slot (the runtime increments
each slot before it writes the next, `resolve` batching several at one
target): `PendingEdgesWF` checks the ledger's consistency with the
records, not a record's runtime phase or provenance. Each only widens what
other threads may do around the call.

Not over-approximations but the coarse RC contract's, as for `Prim`'s whole
steps: a writer's `resolve` is one `IncRefN`, its check and its adds one
step, so two copies' checks of one element at `LEAN_RC_STICKY + 1` both
passing before either adds (leaving `LEAN_RC_STICKY - 1`), and a huge fill's
`lean_inc_ref_huge_n` chunks interleaved with other steps, are runs this
relation does not have; and `begin` checks the count the state holds, not
an earlier one a relaxed load may still return. Those interleavings are the
atomic model's (`RelyRC.lean`). -/
inductive PendStep (A : AddrProfile) : (Nat → Nat) → (Nat → Nat) → GState → GState → Prop
  | start {s s' : GState} {w : EdgeWriter} {h : ObjHdr} {cap : Nat} :
      w.cursor = 0 → w.out = [] → s.V.heap w.dst = some (h, .array cap []) →
      (∃ rd₀, WritesOnly rd₀ s.rd (w.dst + Layout.offSize) 8 ∧ ObjAt A rd₀ w.dst (h, .array cap [])) →
      h.rc = 1 → w.size ≤ cap → w.dst ∉ s.D →
      ¬ s.Reserved w.dst → s.held w.dst = 1 → (∀ z, s.L.count (.stale w.dst z) = 0) →
      (∀ x ∈ s.L, x.target = w.dst → x.src.isSome ∨ 0 ≤ x.weight) →
      (∀ w' ∈ s.writers, w'.dst ≠ w.dst) →
      (∀ src, w.op = .copy src → src ≠ w.dst ∧ src ∉ s.D ∧ (∀ z, s.L.count (.stale src z) = 0) ∧
        ∃ hs caps ys, s.V.heap src = some (hs, .array caps ys) ∧ ys.length = w.size ∧ hs.rc ≠ 1) →
      (∀ v, w.op = .fill v → ¬ IsScalar v → v ≠ w.dst ∧ v ∉ s.D ∧ (s.V.heap v).isSome) →
      s'.V = s.V → s'.held = s.held → s'.L = s.L → s'.D = s.D → s'.dels = s.dels →
      s'.raw = s.raw → s'.resv = s.resv → s'.marks = s.marks → s'.pend = .writer w :: s.pend →
      WritesOnly s.rd s'.rd (w.dst + Layout.offSize) 8 → WordAt s'.rd (w.dst + Layout.offSize) w.size →
      PendStep A (fun _ => 0) (fun _ => 0) s s'
  | store {s s' : GState} {w : EdgeWriter} {h : ObjHdr} {cap : Nat} {xs : List Nat} {a : Nat} :
      .writer w ∈ s.pend → w.cursor < w.size → s.V.heap w.dst = some (h, .array cap xs) →
      xs.length = w.cursor →
      (∀ src, w.op = .copy src → w.out = [] ∧
        ∃ hs caps ys, s.V.heap src = some (hs, .array caps ys) ∧ ys[w.cursor]? = some a) →
      (∀ v, w.op = .fill v → a = v) →
      (¬ IsScalar a → a ∉ s.D ∧ (s.V.heap a).isSome) → (w.movesIn a → 1 ≤ s.held a) →
      s'.V = { s.V with heap := s.V.heap.set w.dst (h, .array cap (xs ++ [a])) } →
      s'.held = (fun q => s.held q - if w.movesIn a && q == a then 1 else 0) →
      s'.L = (if w.owes a then s.L ++ [.edgeInc w.dst a] else s.L) → s'.D = s.D →
      s'.dels = s.dels → s'.raw = s.raw → s'.resv = s.resv → s'.marks = s.marks →
      s'.pend = s.pend.map (fun op => if op = .writer w then .writer (w.stored a) else op) →
      WritesOnly s.rd s'.rd (w.dst + Layout.arrayDataOff + 8 * w.cursor) 8 →
      WordAt s'.rd (w.dst + Layout.arrayDataOff + 8 * w.cursor) a → w.dst ∉ s.D → h.rc = 1 →
      w.size ≤ cap → (w.owes a → ∃ y, (y = w.dst ∨ w.op = .copy y) ∧ s.OwnsEdge y a) →
      PendStep A (fun q => if w.movesIn a && q == a then 1 else 0) (fun _ => 0) s s'
  | resolve {s s' : GState} {w : EdgeWriter} {a : Nat} {o : Obj} {L₀ : List InFlight} :
      .writer w ∈ s.pend → w.out ≠ [] → (∀ k ∈ w.out, s.slotWord w.dst k = a) →
      (∀ v, w.op = .fill v → w.cursor = w.size) →
      a ∉ s.D → s.V.heap a = some o → RcRange o.1.rc → CountWordAt A s.V s.rd a →
      IncCountApart s.V a → w.out.length < 2 ^ 64 →
      IncRefN a w.out.length s.V s.rd (.ok (s'.V, s'.rd)) →
      s.L.Perm (L₀ ++ List.replicate w.out.length (.edgeInc w.dst a)) →
      s'.L = L₀ ++ List.replicate (incSkipped o.1.rc w.out.length) (.skippedInc a) →
      s'.held = s.held → s'.D = s.D → s'.dels = s.dels → s'.raw = s.raw → s'.resv = s.resv →
      s'.marks = s.marks →
      s'.pend = s.pend.map (fun op => if op = .writer w then .writer { w with out := [] } else op) →
      PendStep A (fun _ => 0) (fun _ => 0) s s'
  | finish {s s' : GState} {w : EdgeWriter} {o : Obj} :
      .writer w ∈ s.pend → w.cursor = w.size → w.out = [] → s.V.heap w.dst = some o →
      ObjAt A s.rd w.dst o → s'.V = s.V → s'.rd = s.rd → s'.held = s.held → s'.L = s.L →
      s'.D = s.D → s'.dels = s.dels → s'.raw = s.raw → s'.resv = s.resv → s'.marks = s.marks →
      s'.pend = s.pend.erase (.writer w) →
      PendStep A (fun _ => 0) (fun _ => 0) s s'
  | begin {s s' : GState} {a n : Nat} {l : Lender} {o : Obj} :
      1 ≤ n → n ≤ Layout.rcIncMax → l.OK s a → a ∉ s.D → s.V.heap a = some o →
      CountWordAt A s.V s.rd a → isUnstuckMt o.1.rc = true →
      s'.V = s.V → s'.rd = s.rd → s'.held = (fun q => s.held q + if q = a then n else 0) →
      s'.L = s.L ++ List.replicate n (.incPending a) → s'.D = s.D → s'.dels = s.dels →
      s'.raw = s.raw → s'.resv = s.resv → s'.marks = s.marks →
      s'.pend = .acquire a n l :: s.pend → (∀ y ∈ l.nodes, s.NoClosureLender y) →
      PendStep A (fun _ => 0) (fun q => if q = a then n else 0) s s'
  | commit {s s' : GState} {a n : Nat} {l : Lender} {o : Obj} {L₀ : List InFlight} :
      .acquire a n l ∈ s.pend → a ∉ s.D → s.V.heap a = some o → o.1.rc < 0 →
      Layout.rcStuckSt < o.1.rc - n → CountWordAt A s.V s.rd a → s.V.CountApart a →
      RcUpdate (fun rc => rc - n) a s.V s.rd s'.V s'.rd →
      s.L.Perm (L₀ ++ List.replicate n (.incPending a)) → s'.L = L₀ →
      s'.held = s.held → s'.D = s.D → s'.dels = s.dels → s'.raw = s.raw → s'.resv = s.resv →
      s'.marks = s.marks → s'.pend = s.pend.erase (.acquire a n l) →
      PendStep A (fun _ => 0) (fun _ => 0) s s'
  | getOpen {s s' : GState} {x w : Nat} {h : ObjHdr} {size : Nat} {l : Lender} :
      s.V.heap x = some (h, .sealed .ref size [w]) → w ≠ 0 → isUnshared h.rc = false →
      x ∉ s.D → (l.OK s x ∧ (∀ y ∈ l.nodes, s.NoClosureLender y) ∧ x ∉ l.nodes) →
      (∀ op ∈ s.pend, op.getWord? x = none) →
      (∀ op ∈ s.pend, x ∉ op.nodes) → (∀ z, s.L.count (.stale x z) = 0) →
      s'.V = { s.V with heap := s.V.heap.set x (h, .sealed .ref size [0]) } →
      s'.held = (fun q => s.held q + if q = w ∧ ¬ IsScalar w then 1 else 0) →
      s'.L = s.L → s'.D = s.D → s'.dels = s.dels → s'.raw = s.raw → s'.resv = s.resv →
      s'.marks = s.marks → s'.pend = .refGet x w false l :: s.pend →
      WritesOnly s.rd s'.rd x (Obj.extent (h, .sealed .ref size [w])) →
      (ObjAt A s.rd x (h, .sealed .ref size [w]) → ObjAt A s'.rd x (h, .sealed .ref size [0])) →
      h.rc ≠ 0 →
      PendStep A (fun _ => 0) (fun q => if q = w ∧ ¬ IsScalar w then 1 else 0) s s'
  | getInc {s s' : GState} {x w : Nat} {l : Lender} :
      .refGet x w false l ∈ s.pend →
      (IsScalar w → s'.V = s.V ∧ s'.rd = s.rd ∧ s'.L = s.L) →
      (¬ IsScalar w → ∃ o, w ∉ s.D ∧ s.V.heap w = some o ∧ RcRange o.1.rc ∧
        CountWordAt A s.V s.rd w ∧ IncCountApart s.V w ∧ IncRefN w 1 s.V s.rd (.ok (s'.V, s'.rd)) ∧
        s'.L = s.L ++ List.replicate (incSkipped o.1.rc 1) (.skippedInc w)) →
      s'.held = (fun q => s.held q + if q = w ∧ ¬ IsScalar w then 1 else 0) →
      s'.D = s.D → s'.dels = s.dels → s'.raw = s.raw → s'.resv = s.resv → s'.marks = s.marks →
      s'.pend = s.pend.map (fun op => if op = .refGet x w false l then .refGet x w true l else op) →
      PendStep A (fun _ => 0) (fun q => if q = w ∧ ¬ IsScalar w then 1 else 0) s s'
  | getClose {s s' : GState} {x w : Nat} {h : ObjHdr} {size : Nat} {l : Lender} :
      .refGet x w true l ∈ s.pend → s.V.heap x = some (h, .sealed .ref size [0]) → x ∉ s.D → w ≠ 0 →
      (¬ IsScalar w → w ∉ s.D ∧ (s.V.heap w).isSome ∧ 1 ≤ s.held w) →
      s'.V = { s.V with heap := s.V.heap.set x (h, .sealed .ref size [w]) } →
      s'.held = (fun q => s.held q - if q = w ∧ ¬ IsScalar w then 1 else 0) →
      s'.L = s.L → s'.D = s.D → s'.dels = s.dels → s'.raw = s.raw → s'.resv = s.resv →
      s'.marks = s.marks → s'.pend = s.pend.erase (.refGet x w true l) →
      WritesOnly s.rd s'.rd x (Obj.extent (h, .sealed .ref size [0])) →
      (ObjAt A s.rd x (h, .sealed .ref size [0]) → ObjAt A s'.rd x (h, .sealed .ref size [w])) →
      isUnshared h.rc = false →
      (¬ IsScalar w → ∃ ow, s.V.heap w = some ow ∧ isUnshared ow.1.rc = false ∧ ¬ s.Marked w) →
      h.rc ≠ 0 →
      PendStep A (fun q => if q = w ∧ ¬ IsScalar w then 1 else 0) (fun _ => 0) s s'

/-! ### What an edge writer's step changes -/

theorem array_refs_append (cap : Nat) (xs : List Nat) (a : Nat) (c : Nat) :
    (ObjBody.array cap (xs ++ [a])).refs.count c =
      (ObjBody.array cap xs).refs.count c + if ¬ IsScalar a ∧ c = a then 1 else 0 := by
  simp only [ObjBody.refs, ObjBody.fields, List.filter_append, List.count_append]
  by_cases hs : IsScalar a
  · simp [hs]
  · by_cases e : c = a
    · subst e; simp [hs]
    · simp [hs, e, Ne.symm e]

theorem EdgeWriter.owes_iff (w : EdgeWriter) (a : Nat) :
    w.owes a = true ↔ ¬ IsScalar a ∧ w.movesIn a = false := by
  simp [EdgeWriter.owes]

theorem EdgeWriter.movesIn_scalar {w : EdgeWriter} {a : Nat} (h : w.movesIn a = true) :
    ¬ IsScalar a := by
  unfold EdgeWriter.movesIn at h; split at h
  · simp at h; exact h.2
  · cases h

/-- A ref's slot holding `w ≠ 0` is one edge to `w`, if a pointer. -/
theorem ObjBody.ref_refs_count {size w : Nat} (hw : w ≠ 0) (y : Nat) :
    (ObjBody.sealed .ref size [w]).refs.count y = if y = w ∧ ¬ IsScalar w then 1 else 0 := by
  by_cases hs : IsScalar w
  · simp [ObjBody.refs, hs]
  · by_cases e : y = w
    · subst e; simp [ObjBody.refs, hs, hw]
    · simp [ObjBody.refs, hs, hw, e, Ne.symm e]

/-- A ref's null slot is no edge. -/
theorem ObjBody.ref_null_refs_count (size y : Nat) : (ObjBody.sealed .ref size [0]).refs.count y = 0 := by
  simp [ObjBody.refs]

namespace PendStep

variable {c p : Nat → Nat} {s s' : GState}

theorem kept (h : PendStep A c p s s') :
    s'.D = s.D ∧ s'.dels = s.dels ∧ s'.raw = s.raw ∧ s'.resv = s.resv ∧ s'.marks = s.marks := by
  cases h <;> exact ⟨‹_›, ‹_›, ‹_›, ‹_›, ‹_›⟩

theorem held_eq (h : PendStep A c p s s') : s'.held = fun q => s.held q + p q - c q := by
  cases h with
  | start _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hh => rw [hh]; funext q; simp
  | store _ _ _ _ _ _ _ _ _ hh => rw [hh]; funext q; simp
  | resolve _ _ _ _ _ _ _ _ _ _ _ _ _ hh => rw [hh]; funext q; simp
  | finish _ _ _ _ _ _ _ hh => rw [hh]; funext q; simp
  | begin _ _ _ _ _ _ _ _ _ hh => rw [hh]; funext q; simp
  | commit _ _ _ _ _ _ _ _ _ _ hh => rw [hh]; funext q; simp
  | getOpen _ _ _ _ _ _ _ _ _ hh => rw [hh]; funext q; simp
  | getInc _ _ _ hh => rw [hh]; funext q; simp
  | getClose _ _ _ _ _ _ hh => rw [hh]; funext q; simp

/-- The ghost blocks and pending blocks are kept. -/
theorem blocks (h : PendStep A c p s s') : s'.V.blocks = s.V.blocks ∧ s'.V.pending = s.V.pending := by
  cases h with
  | start _ _ _ _ _ _ _ _ _ _ _ _ _ _ hV => rw [hV]; exact ⟨rfl, rfl⟩
  | store _ _ _ _ _ _ _ _ hV => rw [hV]; exact ⟨rfl, rfl⟩
  | resolve _ _ _ _ _ _ _ _ _ _ hi => obtain ⟨_, _, hV, -⟩ := hi; rw [hV]; exact ⟨rfl, rfl⟩
  | finish _ _ _ _ _ hV => rw [hV]; exact ⟨rfl, rfl⟩
  | begin _ _ _ _ _ _ _ hV => rw [hV]; exact ⟨rfl, rfl⟩
  | commit _ _ _ _ _ _ _ hi => obtain ⟨_, _, hV, -⟩ := hi; rw [hV]; exact ⟨rfl, rfl⟩
  | getOpen _ _ _ _ _ _ _ _ hV => rw [hV]; exact ⟨rfl, rfl⟩
  | @getInc _ _ _ w _ _ hsc hpt =>
    by_cases hs : IsScalar w
    · rw [(hsc hs).1]; exact ⟨rfl, rfl⟩
    · obtain ⟨_, -, -, -, -, -, hi, -⟩ := hpt hs
      obtain ⟨_, _, hV, -⟩ := hi; rw [hV]; exact ⟨rfl, rfl⟩
  | getClose _ _ _ _ _ hV => rw [hV]; exact ⟨rfl, rfl⟩

/-- `lean_inc_ref_n` on the target, for the outstanding slots' entries: the
count moves up by them, their entries go, and the references the count does
not take are skipped (`GlobalCount.inc`'s, for entries already counted out). -/
theorem _root_.LeanObjectModel.GlobalCount.resolveEdges {H : LeanHeap} {held : Nat → Nat}
    {L₀ : List InFlight} {D : List Nat} {d a n : Nat}
    (h : GlobalCount H held (L₀ ++ List.replicate n (.edgeInc d a)) D) {o : Obj}
    (ho : H a = some o) (haD : a ∉ D) (hr : RcRange o.1.rc) :
    GlobalCount (H.setRc a (incRefN o.1.rc n)) held
      (L₀ ++ List.replicate (incSkipped o.1.rc n) (.skippedInc a)) D := by
  refine h.setRc ho _ (fun c hca => ⟨rfl, ?_⟩) (fun _ m' hm' => ?_) (fun c hc hU => ?_) (fun src c => ?_)
  · rw [ledgerAt_append, ledgerAt_replicate, ledgerAt_append, ledgerAt_replicate]
    simp [InFlight.target, Ne.symm hca]
  · obtain ⟨hnone, hsome⟩ := rawCount_incRefN hr n
    cases hm : rawCount o.1.rc with
    | none => rw [hnone hm] at hm'; cases hm'
    | some m =>
      refine ⟨m, rfl, ?_⟩
      obtain ⟨h1, h2⟩ := hsome m m' hm hm'
      have hk : incSkipped o.1.rc n = m + n - m' := by simp [incSkipped, hm, hm']
      rw [ledgerAt_append, ledgerAt_replicate, hk, ledgerAt_append, ledgerAt_replicate]
      simp only [InFlight.target, InFlight.weight, ite_true]
      push_cast; omega
  · have hca : c ≠ a := fun e => by
      subst e; rcases hc with hc | hc
      · exact haD hc
      · rw [hc] at ho; cases ho
    refine hU.of_ledger rfl (fun x hx hxc => ?_) (fun src => ?_)
    · rcases List.mem_append.mp hx with hx | hx
      · exact .inl (List.mem_append_left _ hx)
      · rw [List.eq_of_mem_replicate hx] at hxc; exact absurd hxc.symm hca
    · rw [List.count_append, List.count_append, List.count_replicate, List.count_replicate]; simp
  · rw [List.count_append, List.count_append, List.count_replicate, List.count_replicate]; simp

/-- **An edge writer's step keeps the global invariant**: a start changes no
count; a store is a publication before the increment (`GlobalCount.publish`, the
pending increment attributed to its slot's edge, `edgeInc`), the fill's first
store a move of the argument's reference (`GlobalCount.moveIn`), a scalar's
store no reference; a resolution the increment of the slots' target for their
entries (`GlobalCount.resolveEdges`); a finish nothing. -/
theorem inv (h : PendStep A c p s s') (hinv : s.Inv) : s'.Inv := by
  cases h with
  | start _ _ _ _ _ _ _ _ _ _ _ _ _ _ hV hh hL hD =>
    unfold GState.Inv; rw [hV, hh, hL, hD]; exact hinv
  | @store _ _ w hd cap xs a _ _ hx _ _ _ hlive hmv hV hh hL hD =>
    obtain ⟨hG, hblk⟩ := hinv
    unfold GState.Inv; rw [hV, hh, hL, hD]
    refine ⟨?_, hblk⟩
    show GlobalCount (s.V.heap.set w.dst (hd, .array cap (xs ++ [a]))) _ _ s.D
    by_cases hsc : IsScalar a
    · have hmv0 : w.movesIn a = false := by
        cases e : w.movesIn a
        · rfl
        · exact absurd hsc (EdgeWriter.movesIn_scalar e)
      have how : w.owes a = false := by simp [EdgeWriter.owes, hsc]
      have hrefs : ∀ c, (ObjBody.array cap (xs ++ [a])).refs.count c =
          (ObjBody.array cap xs).refs.count c := fun c => by rw [array_refs_append]; simp [hsc]
      have e1 : (fun q => s.held q - if (w.movesIn a && q == a) = true then 1 else 0) = s.held := by
        funext q; simp [hmv0]
      rw [e1, how]; simp only [Bool.false_eq_true, ite_false]
      refine hG.setBody hx _ (fun c => by dsimp only; rw [hrefs c]; omega)
        (fun c _ _ => ⟨hrefs c, rfl, fun x hx _ => .inl hx, fun _ => rfl⟩)
        (fun src c => Nat.le_trans (hG.stale_le src c)
          (refsCount_set_ge hx (fun c => Nat.le_of_eq (hrefs c).symm) src c))
    · obtain ⟨haD, ha⟩ := hlive hsc
      have hb : ∀ c, (ObjBody.array cap (xs ++ [a])).refs.count c =
          (ObjBody.array cap xs).refs.count c + if c = a then 1 else 0 := fun c => by
        rw [array_refs_append]; simp [hsc]
      by_cases hm : w.movesIn a = true
      · have how : w.owes a = false := by simp [EdgeWriter.owes, hm]
        have e1 : (fun q => s.held q - if (w.movesIn a && q == a) = true then 1 else 0) =
            fun q => s.held q - if q = a then 1 else 0 := by
          funext q; simp [hm]
        rw [e1, how]; simp only [Bool.false_eq_true, ite_false]
        exact hG.moveIn hx (hmv hm) _ hb
      · have hm : w.movesIn a = false := by simpa using hm
        have how : w.owes a = true := by simp [EdgeWriter.owes, hsc, hm]
        have e1 : (fun q => s.held q - if (w.movesIn a && q == a) = true then 1 else 0) = s.held := by
          funext q; simp [hm]
        rw [e1, how]; simp only [ite_true]
        have h1 := hG.publish hx haD ha (.array cap (xs ++ [a])) hb
        have h2 : GlobalCount _ s.held (.edgeInc w.dst a :: s.L) s.D := h1.swapEntry rfl rfl rfl rfl
        exact h2.perm (List.perm_append_singleton _ _).symm
  | @resolve _ _ w a o L₀ _ _ _ _ haD ho hr _ _ _ hi hperm hL hh hD =>
    obtain ⟨hG, hblk⟩ := hinv
    obtain ⟨o', ho', hV', -, -⟩ := hi
    rw [ho] at ho'; cases ho'
    unfold GState.Inv; rw [hV', hh, hL, hD]
    exact ⟨(hG.perm hperm).resolveEdges ho haD hr, hblk⟩
  | finish _ _ _ _ _ hV _ hh hL hD =>
    unfold GState.Inv; rw [hV, hh, hL, hD]; exact hinv
  | @begin _ _ a n _ o _ _ _ haD ho _ _ hV _ hh hL hD =>
    obtain ⟨hG, hblk⟩ := hinv
    unfold GState.Inv; rw [hV, hh, hL, hD]
    exact ⟨hG.acquire haD (by rw [ho]; rfl) n (.incPending a) rfl rfl rfl, hblk⟩
  | @commit _ _ a n _ o L₀ _ _ ho hrc hk _ _ hi hperm hL hh hD =>
    obtain ⟨hG, hblk⟩ := hinv
    obtain ⟨o', ho', hV', -, -⟩ := hi
    rw [ho] at ho'; cases ho'
    unfold GState.Inv; rw [hV', hh, hL, hD]
    refine ⟨(hG.perm hperm).commitInc ho (m := (-o.1.rc).toNat) (rawCount_neg hrc (by omega))
      fun m' hm' => ?_, hblk⟩
    rw [rawCount_neg (by omega) hk] at hm'
    simp only [Option.some.injEq] at hm'; omega
  | @getOpen _ _ x w hd size _ hx hw _ _ _ _ _ hst hV hh hL hD =>
    obtain ⟨hG, hblk⟩ := hinv
    unfold GState.Inv; rw [hV, hh, hL, hD]
    refine ⟨hG.setBody hx _ (fun y => ?_) (fun y _ hU => ?_) (fun src y => ?_), hblk⟩
    · rw [ObjBody.ref_null_refs_count, ObjBody.ref_refs_count hw]; split <;> push_cast <;> omega
    · have h1 := hU.2.2 x _ hx
      rw [ObjBody.ref_refs_count hw, hst y] at h1
      rw [ObjBody.ref_null_refs_count, ObjBody.ref_refs_count hw]
      refine ⟨by split at h1 <;> simp_all, by split at h1 <;> simp_all, fun _ hx _ => .inl hx,
        fun _ => rfl⟩
    · by_cases hs : src = x
      · subst hs; rw [hst y]; exact Nat.zero_le _
      · simp only [LeanHeap.set, hs, ite_false]; exact hG.stale_le src y
  | @getInc _ _ x w _ _ hsc hpt hh _ _ _ _ _ _ =>
    by_cases hs : IsScalar w
    · obtain ⟨hV, -, hL⟩ := hsc hs
      unfold GState.Inv; rw [hV, hh, hL]
      have e : (fun q => s.held q + if q = w ∧ ¬ IsScalar w then 1 else 0) = s.held := by
        funext q; simp [hs]
      rw [e, ‹s'.D = s.D›]; exact hinv
    · obtain ⟨o, hwD, ho, hr, -, -, hi, hL⟩ := hpt hs
      obtain ⟨hG, hblk⟩ := hinv
      obtain ⟨o', ho', hV', -, -⟩ := hi
      rw [ho] at ho'; cases ho'
      unfold GState.Inv; rw [hV', hh, hL, ‹s'.D = s.D›]
      have e : (fun q => s.held q + if q = w ∧ ¬ IsScalar w then 1 else 0) =
          fun q => s.held q + if q = w then 1 else 0 := by funext q; simp [hs]
      rw [e]; exact ⟨hG.inc ho hwD hr 1, hblk⟩
  | @getClose _ _ x w hd size _ _ hx _ hw hlive hV hh hL hD =>
    obtain ⟨hG, hblk⟩ := hinv
    unfold GState.Inv; rw [hV, hh, hL, hD]
    refine ⟨hG.setBody hx _ (fun y => ?_) (fun y hy hU => ?_) (fun src y => ?_), hblk⟩
    · rw [ObjBody.ref_null_refs_count, ObjBody.ref_refs_count hw]
      split
      · next e => obtain ⟨rfl, hs⟩ := e; have := (hlive hs).2.2; push_cast; omega
      · push_cast; omega
    · rw [ObjBody.ref_null_refs_count, ObjBody.ref_refs_count hw]
      split
      · next e =>
        obtain ⟨rfl, hs⟩ := e
        obtain ⟨hwD, hwl, -⟩ := hlive hs
        rcases hy with hy | hy
        · exact absurd hy hwD
        · rw [hy] at hwl; cases hwl
      · exact ⟨rfl, by simp, fun _ hx _ => .inl hx, fun _ => rfl⟩
    · by_cases hs : src = x
      · subst hs
        have := hG.stale_le src y
        rw [hx] at this; simp only [Option.map_some, Option.getD_some, ObjBody.ref_null_refs_count] at this
        omega
      · simp only [LeanHeap.set, hs, ite_false]; exact hG.stale_le src y

theorem _root_.List.map_eq_self_of {α : Type} {f : α → α} :
    ∀ {l : List α}, l.map f = l → ∀ x ∈ l, f x = x
  | [], _, _, h => by cases h
  | y :: l, h, x, hx => by
    simp only [List.map_cons, List.cons.injEq] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact List.map_eq_self_of h.2 x hx

/-- **A writer's step changes the operations in flight**: its record is new,
advanced, resolved or gone. -/
theorem pend_ne (h : PendStep A c p s s') : s'.pend ≠ s.pend := by
  cases h with
  | start _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp =>
    rw [hp]; intro e; have := congrArg List.length e; simp at this
  | @store _ _ w _ _ _ a hm _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp =>
    rw [hp]; intro e
    have := List.map_eq_self_of e _ hm
    simp only [ite_true, PendingOp.writer.injEq] at this
    have := congrArg EdgeWriter.cursor this; simp [EdgeWriter.stored] at this
  | @resolve _ _ w _ _ _ hm hne _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp =>
    rw [hp]; intro e
    have := List.map_eq_self_of e _ hm
    simp only [ite_true, PendingOp.writer.injEq] at this
    exact hne (congrArg EdgeWriter.out this).symm
  | finish hm _ _ _ _ _ _ _ _ _ _ _ _ _ hp =>
    rw [hp]; intro e; have := congrArg List.length e
    rw [List.length_erase_of_mem hm] at this
    have : 0 < s.pend.length := List.length_pos_of_mem hm
    omega
  | begin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp =>
    rw [hp]; intro e; have := congrArg List.length e; simp at this
  | commit hm _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp =>
    rw [hp]; intro e; have := congrArg List.length e
    rw [List.length_erase_of_mem hm] at this
    have : 0 < s.pend.length := List.length_pos_of_mem hm
    omega
  | getOpen _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp =>
    rw [hp]; intro e; have := congrArg List.length e; simp at this
  | @getInc _ _ x w _ hm _ _ _ _ _ _ _ _ hp =>
    rw [hp]; intro e
    have := List.map_eq_self_of e _ hm
    simp at this
  | getClose hm _ _ _ _ _ _ _ _ _ _ _ _ hp =>
    rw [hp]; intro e; have := congrArg List.length e
    rw [List.length_erase_of_mem hm] at this
    have : 0 < s.pend.length := List.length_pos_of_mem hm
    omega

/-- A writer's step changes no body of an object being deleted: it stores into
its destination, off the deletion list, and its increment moves a count. -/
theorem body_D (h : PendStep A c p s s') {a : Nat} (ha : a ∈ s.D) {o o' : Obj}
    (ho : s.V.heap a = some o) (ho' : s'.V.heap a = some o') : o'.2 = o.2 := by
  cases h with
  | start _ _ _ _ _ _ _ _ _ _ _ _ _ _ hV => rw [hV, ho] at ho'; cases ho'; rfl
  | @store _ _ w _ _ _ _ _ _ _ _ _ _ _ _ hV _ _ _ _ _ _ _ _ _ _ hnD =>
    have : a ≠ w.dst := fun e => hnD (e ▸ ha)
    rw [hV] at ho'; simp only [LeanHeap.set, this, ite_false] at ho'; rw [ho] at ho'; cases ho'; rfl
  | resolve _ _ _ _ _ _ _ _ _ _ hi =>
    obtain ⟨_, _, hV, -⟩ := hi; rw [hV] at ho'; simp only [LeanHeap.setRc] at ho'
    split at ho'
    · next e => subst e; rw [ho] at ho'; simp at ho'; subst ho'; rfl
    · rw [ho] at ho'; cases ho'; rfl
  | finish _ _ _ _ _ hV => rw [hV, ho] at ho'; cases ho'; rfl
  | begin _ _ _ _ _ _ _ hV => rw [hV, ho] at ho'; cases ho'; rfl
  | commit _ _ _ _ _ _ _ hi =>
    obtain ⟨_, _, hV, -⟩ := hi; rw [hV] at ho'; simp only [LeanHeap.setRc] at ho'
    split at ho'
    · next e => subst e; rw [ho] at ho'; simp at ho'; subst ho'; rfl
    · rw [ho] at ho'; cases ho'; rfl
  | @getOpen _ _ x _ _ _ _ _ _ _ hxD _ _ _ _ hV =>
    have : a ≠ x := fun e => hxD (e ▸ ha)
    rw [hV] at ho'; simp only [LeanHeap.set, this, ite_false] at ho'; rw [ho] at ho'; cases ho'; rfl
  | @getInc _ _ _ w _ _ hsc hpt =>
    by_cases hs : IsScalar w
    · rw [(hsc hs).1, ho] at ho'; cases ho'; rfl
    · obtain ⟨_, -, -, -, -, -, hi, -⟩ := hpt hs
      obtain ⟨_, _, hV, -⟩ := hi; rw [hV] at ho'; simp only [LeanHeap.setRc] at ho'
      split at ho'
      · next e => subst e; rw [ho] at ho'; simp at ho'; subst ho'; rfl
      · rw [ho] at ho'; cases ho'; rfl
  | @getClose _ _ x _ _ _ _ _ _ hxD _ _ hV =>
    have : a ≠ x := fun e => hxD (e ▸ ha)
    rw [hV] at ho'; simp only [LeanHeap.set, this, ite_false] at ho'; rw [ho] at ho'; cases ho'; rfl

/-- **What a writer's step does to the heap**: an object is kept, or it is the
destination, single-threaded, its stored prefix extended by a word, or it is the
target of the resolved increments, its count `incRefN`'s. -/
theorem heap_cases (h : PendStep A c p s s') (x : Nat) :
    s'.V.heap x = s.V.heap x ∨
      (∃ hd cap xs a, s.V.heap x = some (hd, .array cap xs) ∧
        s'.V.heap x = some (hd, .array cap (xs ++ [a])) ∧ hd.rc = 1) ∨
      (∃ o r, s.V.heap x = some o ∧ s'.V.heap x = some ({ o.1 with rc := r }, o.2) ∧
        (isUnshared o.1.rc = true → isUnshared r = true)) ∨
      ∃ hd size v v', s.V.heap x = some (hd, .sealed .ref size [v]) ∧
        s'.V.heap x = some (hd, .sealed .ref size [v']) ∧ isUnshared hd.rc = false ∧
        (v' = 0 ∨ v = 0 ∧ v' ≠ 0 ∧ (¬ IsScalar v' → 0 < c v' ∧
          ∃ ow, s.V.heap v' = some ow ∧ isUnshared ow.1.rc = false ∧ ¬ s.Marked v')) := by
  cases h with
  | start _ _ _ _ _ _ _ _ _ _ _ _ _ _ hV => exact .inl (by rw [hV])
  | @store _ _ w hd cap xs a _ _ hx _ _ _ _ _ hV _ _ _ _ _ _ _ _ _ _ _ hrc =>
    by_cases e : x = w.dst
    · subst e
      exact .inr (.inl ⟨hd, cap, xs, a, hx, by rw [hV]; simp [LeanHeap.set], hrc⟩)
    · exact .inl (by rw [hV]; simp [LeanHeap.set, e])
  | @resolve _ _ w a o _ _ _ _ _ _ ho hr _ _ _ hi =>
    obtain ⟨o₁, ho₁, hV, -⟩ := hi
    rw [ho] at ho₁; cases ho₁
    by_cases e : x = a
    · subst e
      exact .inr (.inr (.inl ⟨o, _, ho, by rw [hV]; simp [LeanHeap.setRc, ho],
        isUnshared_incRefN w.out.length hr⟩))
    · exact .inl (by rw [hV]; simp [LeanHeap.setRc, e])
  | finish _ _ _ _ _ hV => exact .inl (by rw [hV])
  | begin _ _ _ _ _ _ _ hV => exact .inl (by rw [hV])
  | @commit _ _ a n _ o _ _ _ ho hrc hk _ _ hi =>
    obtain ⟨o₁, ho₁, hV, -⟩ := hi
    rw [ho] at ho₁; cases ho₁
    by_cases e : x = a
    · subst e
      refine .inr (.inr (.inl ⟨o, o.1.rc - n, ho, by rw [hV]; simp [LeanHeap.setRc, ho], fun hu => ?_⟩))
      simp [isUnshared] at hu; omega
    · exact .inl (by rw [hV]; simp [LeanHeap.setRc, e])
  | @getOpen _ _ y w hd size _ hx _ hsh _ _ _ _ _ hV =>
    by_cases e : x = y
    · subst e
      exact .inr (.inr (.inr ⟨hd, size, w, 0, hx, by rw [hV]; simp [LeanHeap.set], hsh, .inl rfl⟩))
    · exact .inl (by rw [hV]; simp [LeanHeap.set, e])
  | @getInc _ _ _ w _ _ hsc hpt =>
    by_cases hs : IsScalar w
    · exact .inl (by rw [(hsc hs).1])
    · obtain ⟨o, -, ho, hr, -, -, hi, -⟩ := hpt hs
      obtain ⟨o₁, ho₁, hV, -⟩ := hi
      rw [ho] at ho₁; cases ho₁
      by_cases e : x = w
      · subst e
        exact .inr (.inr (.inl ⟨o, _, ho, by rw [hV]; simp [LeanHeap.setRc, ho],
          isUnshared_incRefN 1 hr⟩))
      · exact .inl (by rw [hV]; simp [LeanHeap.setRc, e])
  | @getClose _ _ y w hd size _ hm hx _ hw _ hV _ _ _ _ _ _ _ _ _ _ hsh hshw =>
    by_cases e : x = y
    · subst e
      exact .inr (.inr (.inr ⟨hd, size, 0, w, hx, by rw [hV]; simp [LeanHeap.set], hsh,
        .inr ⟨rfl, hw, fun hs => ⟨by simp [hs], hshw hs⟩⟩⟩))
    · exact .inl (by rw [hV]; simp [LeanHeap.set, e])

/-- **A window's opening**: a step whose records gain a window on `x` in
front of the others is `getOpen`'s, which nulls the slot holding the word
`w`, not null, of a shared ref `x` off the deletion list with no `stale`
entry. -/
theorem open_heap (h : PendStep A c p s s') {x w : Nat} {l : Lender}
    (hpd : s'.pend = .refGet x w false l :: s.pend) :
    ∃ hd size, s.V.heap x = some (hd, .sealed .ref size [w]) ∧
      s'.V.heap x = some (hd, .sealed .ref size [0]) ∧ w ≠ 0 ∧ isUnshared hd.rc = false ∧
      x ∉ s.D ∧ ∀ z, s.L.count (.stale x z) = 0 := by
  have hlen : s'.pend.length = s.pend.length + 1 := by rw [hpd]; rfl
  cases h with
  | start _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp => rw [hp] at hpd; simp at hpd
  | store _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp => rw [hp, List.length_map] at hlen; omega
  | resolve _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp => rw [hp, List.length_map] at hlen; omega
  | finish _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp =>
    rw [hp] at hlen; exact absurd hlen (Nat.ne_of_lt (Nat.lt_succ_of_le List.length_erase_le))
  | begin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp => rw [hp] at hpd; simp at hpd
  | commit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp =>
    rw [hp] at hlen; exact absurd hlen (Nat.ne_of_lt (Nat.lt_succ_of_le List.length_erase_le))
  | @getOpen _ _ x' w' hd size l' hx hw0 hsh hxD _ _ _ hst hV _ _ _ _ _ _ _ hp =>
    rw [hp] at hpd; simp at hpd
    obtain ⟨rfl, rfl, rfl⟩ := hpd
    exact ⟨hd, size, hx, by rw [hV]; simp [LeanHeap.set], hw0, hsh, hxD, hst⟩
  | getInc _ _ _ _ _ _ _ _ _ hp => rw [hp, List.length_map] at hlen; omega
  | getClose _ _ _ _ _ _ _ _ _ _ _ _ _ hp =>
    rw [hp] at hlen; exact absurd hlen (Nat.ne_of_lt (Nat.lt_succ_of_le List.length_erase_le))

/-- **What a step of an operation in flight does to the heap**: a count
update (`RCMove`), or a writer's store into its destination, a
single-threaded array in flight. -/
theorem rcMove_or (h : PendStep A c p s s') :
    RCMove s.V.heap s'.V.heap (fun _ => False) ∨
      (∃ w hd cap xs, .writer w ∈ s.pend ∧ s.V.heap w.dst = some (hd, .array cap xs) ∧ hd.rc = 1 ∧
        ∀ y, y ≠ w.dst → s'.V.heap y = s.V.heap y) ∨
      ∃ x hd size v v', s.V.heap x = some (hd, .sealed .ref size [v]) ∧
        s'.V.heap x = some (hd, .sealed .ref size [v']) ∧ isUnshared hd.rc = false ∧
        (∀ y, y ≠ x → s'.V.heap y = s.V.heap y) ∧
        ∃ w b l, s'.pend.count (.refGet x w b l) ≠ s.pend.count (.refGet x w b l) := by
  have hsame : ∀ {V : AllocView}, s'.V = V → s.V = V → RCMove s.V.heap s'.V.heap (fun _ => False) :=
    fun h1 h2 => by rw [h1, ← h2]; exact RCMove.refl _ _
  cases h with
  | start _ _ _ _ _ _ _ _ _ _ _ _ _ _ hV => exact .inl (hsame hV rfl)
  | @store _ _ w hd cap xs a hmem _ hx _ _ _ _ _ hV _ _ _ _ _ _ _ _ _ _ _ hrc =>
    exact .inr (.inl ⟨w, hd, cap, xs, hmem, hx, hrc, fun y hy => by
      rw [hV]; exact ite_eq_right_iff.mpr fun h => absurd h hy⟩)
  | resolve _ _ _ _ _ _ _ _ _ _ hi => exact .inl hi.rcMove
  | finish _ _ _ _ _ hV => exact .inl (hsame hV rfl)
  | begin _ _ _ _ _ _ _ hV => exact .inl (hsame hV rfl)
  | @commit _ _ a n _ o _ _ _ ho hrc hk _ _ hi =>
    obtain ⟨o₁, ho₁, hV, -, -⟩ := hi
    rw [ho] at ho₁; cases ho₁
    rw [hV]
    exact .inl (RCMove.setRc (r := o.1.rc - n) ho
      (fun _ => ⟨by omega, .inr (by omega), fun _ => by omega⟩) fun h0 => by omega)
  | @getOpen _ _ x w hd size l hx _ hsh _ _ _ _ _ hV _ _ _ _ _ _ _ hpd =>
    exact .inr (.inr ⟨x, hd, size, w, 0, hx, by rw [hV]; simp [LeanHeap.set], hsh, fun y hy => by
      rw [hV]; exact ite_eq_right_iff.mpr fun h => absurd h hy, w, false, l, by rw [hpd]; simp⟩)
  | @getInc _ _ _ w _ _ hsc hpt =>
    by_cases hs : IsScalar w
    · exact .inl (hsame (hsc hs).1 rfl)
    · obtain ⟨_, -, -, -, -, -, hi, -⟩ := hpt hs
      exact .inl hi.rcMove
  | @getClose _ _ x w hd size l hmem hx _ _ _ hV _ _ _ _ _ _ _ hpd _ _ hsh =>
    exact .inr (.inr ⟨x, hd, size, 0, w, hx, by rw [hV]; simp [LeanHeap.set], hsh, fun y hy => by
      rw [hV]; exact ite_eq_right_iff.mpr fun h => absurd h hy, w, true, l, by
        rw [hpd, List.count_erase_self]; have := List.count_pos_iff.2 hmem; omega⟩)

theorem consumed_le (h : PendStep A c p s s') : ∀ q, c q ≤ s.held q := by
  cases h with
  | store _ _ _ _ _ _ _ hmv =>
    intro q; dsimp only; split
    · next e => simp at e; obtain ⟨e1, rfl⟩ := e; exact hmv e1
    · exact Nat.zero_le _
  | getClose _ _ _ _ hlive =>
    intro q; dsimp only; split
    · next e => obtain ⟨rfl, hs⟩ := e; exact (hlive hs).2.2
    · exact Nat.zero_le _
  | _ => intro q; exact Nat.zero_le _

/-- An edge writer's or an acquisition's step keeps the storage tokens. -/
theorem lists (h : PendStep A c p s s') : s'.raw = s.raw ∧ s'.resv = s.resv := by
  cases h <;> exact ⟨by assumption, by assumption⟩

/-- An operation in flight's step frees nothing. -/
theorem isSome_fwd (h : PendStep A c p s s') {x : Nat} {o : Obj} (ho : s.V.heap x = some o) :
    ∃ o', s'.V.heap x = some o' := by
  rcases h.heap_cases x with e | ⟨_, _, _, _, h₁, h₂, -⟩ | ⟨_, _, h₁, h₂, -⟩ | ⟨_, _, _, _, h₁, h₂, -⟩
  · exact ⟨o, by rw [e, ho]⟩
  all_goals exact ⟨_, h₂⟩

/-- An operation in flight's step keeps a shared object shared: it moves
counts as the RC primitives do (`RCMove`), or stores into a writer's
destination, single-threaded, or changes a ref's slot alone. -/
theorem shared_fwd (h : PendStep A c p s s') {x : Nat} {o o' : Obj} (ho : s.V.heap x = some o)
    (ho' : s'.V.heap x = some o') (hu : isUnshared o.1.rc = false) : isUnshared o'.1.rc = false := by
  rcases h.rcMove_or with hmv | ⟨w, hd, cap, xs, -, hdst, hrc1, hne⟩ |
      ⟨y, hd, size, v, v', hy, hy', -, hne, -⟩
  · exact hmv.shared_fwd ho ho' hu
  · by_cases e : x = w.dst
    · subst e; rw [hdst] at ho; cases ho; simp [isUnshared, hrc1] at hu
    · rw [hne x e, ho] at ho'; cases ho'; exact hu
  · by_cases e : x = y
    · subst e; rw [hy] at ho; cases ho; rw [hy'] at ho'; cases ho'; exact hu
    · rw [hne x e, ho] at ho'; cases ho'; exact hu

/-- An operation in flight's step keeps a multi-threaded count multi-threaded
(`MtMove`; a writer's destination is at count 1, a window's ref keeps its
header). -/
theorem neg_fwd (h : PendStep A c p s s') {x : Nat} {o o' : Obj} (ho : s.V.heap x = some o)
    (ho' : s'.V.heap x = some o') (hn : o.1.rc < 0) : o'.1.rc < 0 := by
  rcases h.rcMove_or with hmv | ⟨w, hd, cap, xs, -, hdst, hrc1, hne⟩ |
      ⟨y, hd, size, v, v', hy, hy', -, hne, -⟩
  · obtain ⟨-, -, hm⟩ := hmv
    exact ((hm x o o' ho ho').2 hn).1
  · by_cases e : x = w.dst
    · subst e; rw [hdst] at ho; cases ho; simp [hrc1] at hn
    · rw [hne x e, ho] at ho'; cases ho'; exact hn
  · by_cases e : x = y
    · subst e; rw [hy] at ho; cases ho; rw [hy'] at ho'; cases ho'; exact hn
    · rw [hne x e, ho] at ho'; cases ho'; exact hn

/-- **Only a get's opening or increment parks new word references**
(`GState.winHeld`), and it consumes nothing and leaves the pending
increments. -/
theorem winHeld_up (h : PendStep A c p s s') {q : Nat} (hq : s.winHeld q < s'.winHeld q) :
    c q = 0 ∧ s'.L.count (.incPending q) = s.L.count (.incPending q) := by
  have hcons : ∀ {op : PendingOp}, s'.pend = op :: s.pend → s'.winHeld q = op.winParked q + s.winHeld q :=
    fun e => by unfold GState.winHeld; rw [e]; simp
  have herase : ∀ {op : PendingOp}, op ∈ s.pend → s'.pend = s.pend.erase op → s'.winHeld q ≤ s.winHeld q :=
    fun hm e => by
      unfold GState.winHeld; rw [e]
      have := List.sum_map_erase (F := fun op => PendingOp.winParked op q) hm
      omega
  have hmapw : ∀ {w w' : EdgeWriter}, s'.pend = s.pend.map (fun op => if op = .writer w then .writer w' else op) →
      s'.winHeld q = s.winHeld q := fun e => by
    unfold GState.winHeld; rw [e, List.map_map]; congr 1
    refine List.map_congr_left fun op _ => ?_
    simp only [Function.comp]; split
    · next e' => rw [e']; rfl
    · rfl
  cases h with
  | start _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hpd =>
    rw [hcons hpd] at hq; simp [PendingOp.winParked] at hq
  | store _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hpd => rw [hmapw hpd] at hq; omega
  | resolve _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hpd => rw [hmapw hpd] at hq; omega
  | finish hmem _ _ _ _ _ _ _ _ _ _ _ _ _ hpd => have := herase hmem hpd; omega
  | begin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hpd _ =>
    rw [hcons hpd] at hq; simp [PendingOp.winParked] at hq
  | commit hmem _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hpd => have := herase hmem hpd; omega
  | getOpen _ _ _ _ _ _ _ _ _ _ hL => exact ⟨rfl, by rw [hL]⟩
  | @getInc _ _ _ w _ _ hsc hpt _ _ _ _ _ _ _ =>
    refine ⟨rfl, ?_⟩
    by_cases hs : IsScalar w
    · rw [(hsc hs).2.2]
    · obtain ⟨_, -, -, -, -, -, -, hL⟩ := hpt hs
      rw [hL, List.count_append, List.count_replicate]; simp
  | getClose hmem _ _ _ _ _ _ _ _ _ _ _ _ hpd => have := herase hmem hpd; omega

end PendStep

/-! ## Other threads' steps -/

/-- What the caller's references retain: by owning edges (`OwnedReach`),
through any objects, from an address of which the caller holds a
reference (`1 ≤ hf r`). -/
abbrev Retained (hf : Nat → Nat) (g : GState) : Nat → Prop :=
  OwnedReach g.V.heap g.L (fun _ => True) fun r => 1 ≤ hf r

/-- A body's stable slots: a thunk's `m_closure` slot nulled, every
other slot as it is. A shared thunk's closure slot is the one slot
another thread may take out of an object the caller holds
(`SlotWrite.thunkClaim`, `lean_thunk_get_core`'s exchange of
`m_closure` with null, by whichever thread forces it); its value slot,
once set, is never written again (`SlotWrite.thunkValue` writes it only
from null). So the edges of a body's stable slots are the edges no step
takes out of an object the caller holds, but a shared ref's swap, of a
ref the caller does not retain or under `RefSwapOK`, which keeps what
each level of the retention policy retains (`EnvStep.write`), and a single-threaded
update's, under its own rule (`UpdateStep.keepQ`). -/
def ObjBody.stable : ObjBody → ObjBody
  | .sealed .thunk size [v, _] => .sealed .thunk size [v, 0]
  | b => b

/-- The heap with each body's stable slots alone (`ObjBody.stable`). -/
def LeanHeap.stable (H : LeanHeap) : LeanHeap := fun x => (H x).map fun o => (o.1, o.2.stable)

/-- **What the caller's references retain through stable slots**: by
owning edges (`OwnedReach`) of the bodies' stable slots
(`LeanHeap.stable`: no thunk's closure slot), from an address of which
the caller holds a reference (`1 ≤ hf r`). It is within what the caller
retains (`StableReach.retained`), and is what the discipline asks of a
protected multi-threaded object (`Discipline.retained`): another
thread may claim a shared thunk the caller holds (`EnvStep.write`), so
an object the caller retains only through an unforced thunk's closure
may lose that path at any step. The thunk's value, once published, is
kept, so a path through it is stable. It reads the heap retention reads
(`GState.logHeap`): an open get window's ref keeps its saved word, which
the window's parked reference keeps alive. -/
abbrev StableReach (hf : Nat → Nat) (g : GState) : Nat → Prop :=
  OwnedReach g.logHeap.stable g.L (fun _ => True) fun r => 1 ≤ hf r

/-- A body's stable slots are among its slots. -/
theorem ObjBody.stable_count_le (b : ObjBody) (z : Nat) : b.stable.refs.count z ≤ b.refs.count z := by
  unfold ObjBody.stable
  split
  · rename_i size v w
    simp only [ObjBody.refs, List.filter_cons, List.filter_nil]
    by_cases hv : (!decide (IsScalar v) && v != 0) = true <;>
      by_cases hw : (!decide (IsScalar w) && w != 0) = true <;> simp [hv, hw, List.count_cons]
  · exact Nat.le_refl _

/-- A body that is not a thunk's is its own stable slots. -/
theorem ObjBody.stable_eq {b : ObjBody} (h : ∀ size w, b ≠ .sealed .thunk size w) : b.stable = b := by
  unfold ObjBody.stable
  split
  · exact absurd rfl (h _ _)
  · rfl

theorem LeanHeap.stable_eq_some {H : LeanHeap} {x : Nat} {o : Obj} (h : H x = some o) :
    H.stable x = some (o.1, o.2.stable) := by
  simp [LeanHeap.stable, h]

theorem LeanHeap.stable_some {H : LeanHeap} {x : Nat} {o' : Obj} (h : H.stable x = some o') :
    ∃ o, H x = some o ∧ o' = (o.1, o.2.stable) := by
  simp only [LeanHeap.stable] at h
  cases e : H x with
  | none => rw [e] at h; cases h
  | some o => rw [e] at h; cases h; exact ⟨o, rfl, rfl⟩

/-- Owning reach through stable slots is owning reach. -/
theorem OwnedReach.of_stable {H : LeanHeap} {L : List InFlight} {P roots : Nat → Prop} {x : Nat}
    (h : OwnedReach H.stable L P roots x) : OwnedReach H L P roots x := by
  induction h with
  | root h => exact .root h
  | edge _ ho hlt hP ih =>
    obtain ⟨o, ho', rfl⟩ := LeanHeap.stable_some ho
    exact .edge ih ho' (Nat.lt_of_lt_of_le hlt (ObjBody.stable_count_le _ _)) hP

/-- **What the caller's references retain, reading open get windows as
the slots they empty** (trusted: docs/TRUST.md): by owning edges of the
heap retention reads (`GState.logHeap`), from an address of which the
caller holds a reference. The guard of another thread's slot write
(`EnvStep.write`, `EnvStep.slot`): a ref reached only through an open
window is retained, as its path survives the window. -/
abbrev LRetained (hf : Nat → Nat) (g : GState) : Nat → Prop :=
  OwnedReach g.logHeap g.L (fun _ => True) fun r => 1 ≤ hf r

/-- A refilled body has at least the edges it had. -/
theorem ObjBody.refill_count_ge (w : Nat) (b : ObjBody) (z : Nat) :
    b.refs.count z ≤ (b.refill w).refs.count z := by
  unfold ObjBody.refill
  split
  · simp [ObjBody.refs]
  · exact Nat.le_refl _

/-- The heap retention reads has the heap's objects, with at least their edges. -/
theorem GState.logHeap_some {g : GState} {x : Nat} {o : Obj} (h : g.V.heap x = some o) :
    ∃ o', g.logHeap x = some o' ∧ o'.1 = o.1 ∧ ∀ z, o.2.refs.count z ≤ o'.2.refs.count z := by
  unfold GState.logHeap
  split
  · next w _ => exact ⟨(o.1, o.2.refill w), by rw [h]; rfl, rfl, ObjBody.refill_count_ge _ _⟩
  · exact ⟨o, h, rfl, fun _ => Nat.le_refl _⟩

/-- A refilled body has at most one edge more, to the word refilled. -/
theorem ObjBody.refill_count_le (w : Nat) (b : ObjBody) (z : Nat) :
    (b.refill w).refs.count z ≤ b.refs.count z + if z = w ∧ ¬ IsScalar w then 1 else 0 := by
  unfold ObjBody.refill
  split
  · by_cases hw0 : w = 0
    · subst hw0; simp
    · rw [ObjBody.ref_refs_count hw0, ObjBody.ref_null_refs_count]; omega
  · omega

/-- The heap retention reads has the heap's objects, with at most an open
window's word as an edge more. -/
theorem GState.logHeap_count_le {g : GState} {x : Nat} {o' : Obj} (h : g.logHeap x = some o') :
    ∃ o, g.V.heap x = some o ∧ o'.1 = o.1 ∧ ∀ z, o'.2.refs.count z ≤
      o.2.refs.count z + if g.getWin x = some z ∧ ¬ IsScalar z then 1 else 0 := by
  unfold GState.logHeap at h
  split at h
  · next w hw =>
    cases e : g.V.heap x with
    | none => rw [e] at h; cases h
    | some o =>
      rw [e] at h; cases h
      refine ⟨o, rfl, rfl, fun z => ?_⟩
      have := ObjBody.refill_count_le w o.2 z
      rw [hw]
      by_cases hz : z = w ∧ ¬ IsScalar w
      · obtain ⟨rfl, hs⟩ := hz; simp only [hs] at this ⊢; simpa using this
      · simp only [hz, ite_false, Nat.add_zero] at this
        exact Nat.le_trans this (Nat.le_add_right _ _)
  · exact ⟨o', h, rfl, fun z => Nat.le_add_right _ _⟩

/-- An object of the heap retention reads is the heap's, refilled or not. -/
theorem GState.logHeap_some_inv {g : GState} {x : Nat} {o' : Obj} (h : g.logHeap x = some o') :
    ∃ o, g.V.heap x = some o ∧ o'.1 = o.1 := by
  unfold GState.logHeap at h
  split at h
  · cases e : g.V.heap x with
    | none => rw [e] at h; cases h
    | some o => rw [e] at h; cases h; exact ⟨o, rfl, rfl⟩
  · exact ⟨o', h, rfl⟩

/-- A step keeping an object's body and its ref's open window keeps the
body the heap retention reads. -/
theorem GState.logHeap_body_of_win {g g' : GState} {a : Nat} (hw : g'.getWin a = g.getWin a)
    (hb : ∀ o o', g.V.heap a = some o → g'.V.heap a = some o' → o'.2 = o.2) {o o' : Obj}
    (ho : g.logHeap a = some o) (ho' : g'.logHeap a = some o') : o'.2 = o.2 := by
  obtain ⟨q, hq, -⟩ := GState.logHeap_some_inv ho
  obtain ⟨q', hq', -⟩ := GState.logHeap_some_inv ho'
  have e := hb q q' hq hq'
  unfold GState.logHeap at ho ho'
  rw [hw] at ho'
  split at ho
  · next w hw' =>
    rw [hw'] at ho'; simp only at ho'
    rw [hq] at ho; rw [hq'] at ho'
    simp only [Option.map_some, Option.some.injEq] at ho ho'
    rw [← ho, ← ho']; simp only [e]
  · next hw' =>
    rw [hw'] at ho'; simp only at ho'
    rw [hq] at ho; rw [hq'] at ho'; cases ho; cases ho'; exact e

/-- A step keeping the operations in flight and an object's body keeps
the body the heap retention reads. -/
theorem GState.logHeap_body {g g' : GState} (hp : g'.pend = g.pend) {a : Nat}
    (hb : ∀ o o', g.V.heap a = some o → g'.V.heap a = some o' → o'.2 = o.2) {o o' : Obj}
    (ho : g.logHeap a = some o) (ho' : g'.logHeap a = some o') : o'.2 = o.2 :=
  GState.logHeap_body_of_win (by unfold GState.getWin; rw [hp]) hb ho ho'

/-- With no get window open, the heap retention reads is the heap. -/
theorem GState.logHeap_of_noWin {g : GState} (h : ∀ y, g.getWin y = none) : g.logHeap = g.V.heap :=
  funext fun y => by unfold GState.logHeap; rw [h y]

/-- With no operation in flight, the heap retention reads is the heap. -/
theorem GState.logHeap_nil {g : GState} (h : g.pend = []) : g.logHeap = g.V.heap :=
  GState.logHeap_of_noWin fun y => by unfold GState.getWin; rw [h]; rfl

/-- An object whose body is no null ref is the heap retention reads' as it is. -/
theorem GState.logHeap_of_body {g : GState} {a : Nat} {o : Obj} (ho : g.V.heap a = some o)
    (hb : ∀ size, o.2 ≠ .sealed .ref size [0]) : g.logHeap a = some o := by
  have hr : ∀ w, o.2.refill w = o.2 := fun w => by
    unfold ObjBody.refill; split
    · next size e => exact absurd e (hb size)
    · rfl
  unfold GState.logHeap
  split
  · rw [ho]; simp only [Option.map_some, hr]
  · exact ho

/-- What the caller retains it retains reading the windows as their slots. -/
theorem Retained.lretained {hf : Nat → Nat} {g : GState} {x : Nat} (h : Retained hf g x) :
    LRetained hf g x := by
  induction h with
  | root h => exact .root h
  | edge _ ho hlt hP ih =>
    obtain ⟨o', ho', -, hge⟩ := GState.logHeap_some ho
    exact .edge ih ho' (Nat.lt_of_lt_of_le hlt (hge _)) hP

/-- Refilling a window's slot keeps the body's stable edges: a ref has no
closure slot. -/
theorem ObjBody.stable_refill_count_ge (w : Nat) (b : ObjBody) (z : Nat) :
    b.stable.refs.count z ≤ (b.refill w).stable.refs.count z := by
  unfold ObjBody.refill
  split
  · simp [ObjBody.stable, ObjBody.refs]
  · exact Nat.le_refl _

/-- Owning reach through the heap's stable slots is owning reach through
the stable slots of the heap retention reads. -/
theorem OwnedReach.stable_logHeap {g : GState} {L : List InFlight} {P roots : Nat → Prop}
    {x : Nat} (h : OwnedReach g.V.heap.stable L P roots x) :
    OwnedReach g.logHeap.stable L P roots x := by
  induction h with
  | root h => exact .root h
  | edge _ ho hlt hP ih =>
    obtain ⟨o, hoV, rfl⟩ := LeanHeap.stable_some ho
    obtain ⟨o', ho', -, -⟩ := GState.logHeap_some hoV
    refine .edge ih (LeanHeap.stable_eq_some ho') (Nat.lt_of_lt_of_le hlt ?_) hP
    unfold GState.logHeap at ho'
    split at ho'
    · next w _ => rw [hoV] at ho'; cases ho'; exact ObjBody.stable_refill_count_ge w _ _
    · rw [hoV] at ho'; cases ho'; exact Nat.le_refl _

/-- `UpdateStep.keepQ` looks the protected objects up in the heap and
follows reach through the stable slots of the heap retention reads
(`GState.logHeap`: an open get window's ref holding its saved word).
Looking them up in the heap retention reads instead is the same rule:
the two have the same objects and headers, the windows changing only a
ref's slot (`GState.logHeap_some`, `GState.logHeap_some_inv`). -/
theorem GState.keepQ_lookup_logHeap {g : GState} {Q : Nat → Prop} {o o' : Obj} :
    (∀ u, 0 < o.2.stable.refs.count u → o'.2.stable.refs.count u = 0 →
      ∀ a oa, Q a → g.V.heap a = some oa → oa.1.rc < 0 →
      ¬ OwnedReach g.logHeap.stable g.L (fun _ => True) (· = u) a) ↔
    (∀ u, 0 < o.2.stable.refs.count u → o'.2.stable.refs.count u = 0 →
      ∀ a oa, Q a → g.logHeap a = some oa → oa.1.rc < 0 →
      ¬ OwnedReach g.logHeap.stable g.L (fun _ => True) (· = u) a) := by
  constructor
  · intro h u h1 h2 a oa hq ho hn
    obtain ⟨o₀, ho₀, he⟩ := GState.logHeap_some_inv ho
    exact h u h1 h2 a o₀ hq ho₀ (by rw [← he]; exact hn)
  · intro h u h1 h2 a oa hq ho hn
    obtain ⟨o₁, ho₁, he, -⟩ := GState.logHeap_some ho
    exact h u h1 h2 a o₁ hq ho₁ (by rw [he]; exact hn)

/-- `UpdateStep.keepQ`'s rule, reach read through the stable slots of the
heap retention reads, implies the rule read in the heap alone: reach
through the heap's stable slots is reach through those of the heap
retention reads (`OwnedReach.stable_logHeap`), so the rule read in the
heap retention reads admits no update the rule read in the heap alone
rejects. The converse need not hold while a
window is open: the heap's ref then holds no edge to the word the window
saved, which retention still reads (`StableReach`). -/
theorem GState.keepQ_phys {g : GState} {Q : Nat → Prop} {o o' : Obj}
    (h : ∀ u, 0 < o.2.stable.refs.count u → o'.2.stable.refs.count u = 0 →
      ∀ a oa, Q a → g.V.heap a = some oa → oa.1.rc < 0 →
      ¬ OwnedReach g.logHeap.stable g.L (fun _ => True) (· = u) a) :
    ∀ u, 0 < o.2.stable.refs.count u → o'.2.stable.refs.count u = 0 →
      ∀ a oa, Q a → g.V.heap a = some oa → oa.1.rc < 0 →
      ¬ OwnedReach g.V.heap.stable g.L (fun _ => True) (· = u) a :=
  fun u h1 h2 a oa hq ho hn hr => h u h1 h2 a oa hq ho hn hr.stable_logHeap

/-- With no get window open, what the caller retains reading the windows
as their slots it retains. -/
theorem LRetained.retained_of_noWin {hf : Nat → Nat} {g : GState} (hw : ∀ y, g.getWin y = none)
    {x : Nat} (h : LRetained hf g x) : Retained hf g x := by
  unfold LRetained at h; rw [GState.logHeap_of_noWin hw] at h; exact h

/-- With no operation in flight, what the caller retains reading the
windows as their slots it retains. -/
theorem LRetained.retained_of_nil {hf : Nat → Nat} {g : GState} {x : Nat}
    (h : LRetained hf g x) (hp : g.pend = []) : Retained hf g x := by
  unfold LRetained at h; rw [GState.logHeap_nil hp] at h; exact h

/-- With no operation in flight, what the caller retains through stable
slots it reaches by the heap's stable slots. -/
theorem StableReach.phys_of_nil {hf : Nat → Nat} {g : GState} {x : Nat}
    (h : StableReach hf g x) (hp : g.pend = []) :
    OwnedReach g.V.heap.stable g.L (fun _ => True) (fun r => 1 ≤ hf r) x := by
  unfold StableReach at h; rw [GState.logHeap_nil hp] at h; exact h

/-- What the caller retains through stable slots it retains, reading the
windows as their slots. -/
theorem StableReach.retained {hf : Nat → Nat} {g : GState} {x : Nat} (h : StableReach hf g x) :
    LRetained hf g x :=
  OwnedReach.of_stable h


/-- What a holder of the references `R` may come to see in `g`: by
owning edges (`OwnedReach`) from an address of which `R` holds a
reference, or from a shared object off the deletion list that no split
marking has marked and not yet published (`GState.Marked`; a persistent
one, which no marking writes, either way). `Visible hf s` is `s.g.Sees`
of the call's and its caller's references (`fun r => s.mine r + hf r`). -/
abbrev GState.Sees (g : GState) (R : Nat → Nat) : Nat → Prop :=
  OwnedReach g.V.heap g.L (fun _ => True) fun r =>
    0 < R r ∨ (∃ o, g.V.heap r = some o ∧ isUnshared o.1.rc = false ∧
      (o.1.rc = 0 ∨ ¬ g.Marked r)) ∧ r ∉ g.D

/-- The slot writes of shared objects that are not RC primitives, by
the lifecycle each kind's slots follow in the runtime; the kind and size
are kept, and the header with them (the write is `(o.1, b')`):
- `ref`: a ref's `m_value` replaced by any word (`lean_st_ref_swap`,
  which `Ref.set` is, the old value discarded; `lean_st_ref_take`'s
  null; `lean_st_ref_put`'s exchange into a slot a take left null,
  io.cpp:1500-1603; `lean_st_ref_get`'s exchanges with null and back have
  this shape too, but are a window's steps, `PendStep.getOpen` and
  `getClose`, not `EnvStep.write`);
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

/-- A shared thunk's slot write loses no stable slot: the claim nulls the
closure slot, which is not stable, and the publication fills the value
slot. -/
theorem SlotWrite.stable_le {b b' : ObjBody} (h : SlotWrite b b') (hth : ∃ size w, b = .sealed .thunk size w)
    (z : Nat) : b.stable.refs.count z ≤ b'.stable.refs.count z := by
  obtain ⟨size, w, rfl⟩ := hth
  cases h with
  | thunkClaim _ => exact Nat.le_refl _
  | thunkValue _ => simp [ObjBody.stable, ObjBody.refs]

/-- A slot write keeping the body is a ref's: a thunk's writes change a
slot from null or to null. -/
theorem SlotWrite.same {b : ObjBody} (h : SlotWrite b b) : ∃ size v, b = .sealed .ref size [v] := by
  cases h with
  | ref => exact ⟨_, _, rfl⟩
  | thunkClaim h => exact absurd rfl h
  | thunkValue h => exact absurd rfl h

/-- **The retention policy of a nested run**: the protected objects and
frame of each suspended caller (`(Q_i, hf_i)`, innermost first), whose
`Discipline.retained` holds again when the callee returns. Another
thread's exchange of a ref the callee retains (`RefSwapOK`) must keep,
for each level, what that level's frame retains of its multi-threaded
protected objects; so a callee's other-thread step is its caller's
(`EnvStep.frame_mono`, `OtherStep.resume`: the callee's policy is its
caller's level on the caller's). Empty for a call nested in none. -/
abbrev RetPolicy : Type := List ((Nat → Prop) × (Nat → Nat))

variable {Ψ : RetPolicy}

/-- **Each level's retention kept from `g` to `g'`**: of each level
`(P, R)` of `Ψ`, each multi-threaded object of `P` that `R` retains
through stable slots (`StableReach`) in `g` is retained so in `g'`. -/
def RetPolicy.Keeps (Ψ : RetPolicy) (g g' : GState) : Prop :=
  ∀ P R, (P, R) ∈ Ψ → ∀ a oa, P a → g.V.heap a = some oa → oa.1.rc < 0 →
    StableReach R g a → StableReach R g' a

/-- **A policy below another**: each of its levels is one of the other's
frames with fewer protected objects. -/
def RetPolicy.Below (Ψ Ψ' : RetPolicy) : Prop :=
  ∀ P R, (P, R) ∈ Ψ → ∃ P', (P', R) ∈ Ψ' ∧ ∀ a, P a → P' a

/-- A policy is below itself. -/
theorem RetPolicy.Below.refl (Ψ : RetPolicy) : Ψ.Below Ψ := fun P _ h => ⟨P, h, fun _ h => h⟩

/-- Kept for a policy, kept for any policy below it. -/
theorem RetPolicy.Keeps.mono {Ψ Ψ' : RetPolicy} {g g' : GState} (hs : Ψ.Below Ψ')
    (h : Ψ'.Keeps g g') : Ψ.Keeps g g' := fun P R hm a oa hP => by
  obtain ⟨P', hm', hPP⟩ := hs P R hm
  exact h P' R hm' a oa (hPP a hP)

/-- **A shared ref's slot exchange the caller can live with**
(`lean_st_ref_swap` on the atomic path, which `Ref.set` is, and the
other `SlotWrite.ref`s), stated over the state `g` before it, the ref
`x` at `o`, its new body `b`, the references `c` the slot takes in, and
the caller's protected set `Q` and frame `hf`, and the policy `Ψ` of
the suspended callers' levels:
- `x` is a ref at a multi-threaded, sticky or persistent count
  (`isUnshared` false; a stuck single-threaded ref, which `ref_maybe_mt`
  also sends down the atomic path, is not covered);
- what the stored references reach is shared and no split marking's
  unpublished mark (the published-value rule `EnvStep.write` asks of a
  thunk's);
- what each level retains is kept (`RetPolicy.Keeps`): of the caller's
  level `(Q, hf)` and of each suspended caller's in `Ψ`, every
  multi-threaded protected object its frame retains through stable
  slots (`StableReach`, `Discipline.retained`) is retained so after the
  exchange. Another path, or a direct reference, may retain it: the
  exchange may take out any word. Each level is asked, not the
  innermost alone: a callee's frame holds its caller's references, so a
  path it keeps may be one its caller's frame loses, and the callee's
  other threads are its caller's (`EnvStep.frame_mono`);
- the lender-slot frame: unless the word is kept, no acquisition in
  flight borrows through `x`'s slot (`x` is on no operation's lender
  chain, `PendingOp.nodes`). This is distinct from
  `Discipline.pendPublic`, which keeps the markings off what an
  operation exposes. Of another thread's step it follows from
  `OtherStep.pendFrame` too; the call's own exchange needs it.
`EnvStep.write` asks it of another thread's exchange of a ref the
caller retains (its third case; a ref the caller does not retain takes
the first, `¬ Retained`, without it). The call's own exchange
(`OwnStepM.refx`) asks the same at its marking's check and policy. -/
def RefSwapOK (Ψ : RetPolicy) (Q : Nat → Prop) (hf c : Nat → Nat) (g : GState) (x : Nat) (o : Obj)
    (b : ObjBody) : Prop :=
  (∃ size w, o.2 = .sealed .ref size w) ∧ isUnshared o.1.rc = false ∧
    (∀ y z, 0 < c y → OwnedReach g.V.heap g.L (fun _ => True) (· = y) z →
      ∃ oz, g.V.heap z = some oz ∧ isUnshared oz.1.rc = false ∧ ¬ g.Marked z) ∧
    RetPolicy.Keeps ((Q, hf) :: Ψ) g { g with V := { g.V with heap := g.V.heap.set x (o.1, b) } } ∧
    (b ≠ o.2 → ∀ op ∈ g.pend, x ∉ op.nodes)

/-- A ref's exchange the callee can live with is one its caller can: the
caller's level and policy are among the callee's. -/
theorem RefSwapOK.mono {Ψ Ψ' : RetPolicy} {Q Q' : Nat → Prop} {hf hf' c : Nat → Nat} {g : GState}
    {x : Nat} {o : Obj} {b : ObjBody} (hs : RetPolicy.Below ((Q, hf) :: Ψ) ((Q', hf') :: Ψ'))
    (h : RefSwapOK Ψ' Q' hf' c g x o b) : RefSwapOK Ψ Q hf c g x o b :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1.mono hs, h.2.2.2.2⟩

/-- An encoded ref's every byte is pinned by its encoding: a write of
its own storage after which it is still encoded, with the same body,
changes no byte. So `EnvStep.write`'s byte premise rules out nothing
for an object encoded before it; it rules out a same-word write's byte
change at an object the reader does not encode. -/
theorem ObjAt.bytes_eq_of_ref {A : AddrProfile} {rd rd' : ByteReader} {x size v : Nat} {o : Obj}
    (ho : o.2 = .sealed .ref size [v]) (h : ObjAt A rd x o) (h' : ObjAt A rd' x o)
    (hw : WritesOnly rd rd' x o.extent) : rd' = rd := by
  obtain ⟨hd, b⟩ := o
  simp only at ho; subst ho
  obtain ⟨-, hwf, hh, hb⟩ := h
  obtain ⟨-, -, hh', hb'⟩ := h'
  have hsz : size = 16 := hwf.2.2.2.2.2.2.2.2.1
  subst hsz
  funext y
  by_cases hy : y < x ∨ x + 16 ≤ y
  · exact hw y hy
  by_cases h8 : y < x + 8
  · have e : y = x + (y - x) := by omega
    have hl : y - x < (hdrBytes hd).length := by rw [hdrBytes_length]; omega
    rw [e, hh (y - x) hl, hh' (y - x) hl]
  · have e : y = x + 8 + (y - x - 8) := by omega
    have hl : y - x - 8 < (wordBytes [v]).length := by simp; omega
    rw [e, hb (y - x - 8) hl, hb' (y - x - 8) hl]

/-- Whether a word in a slot of `b` is a reference, as `ObjBody.refs`
counts it: not a tagged scalar, and, in a thunk's or a ref's optional
slot, not null. -/
def ObjBody.refWord (b : ObjBody) (w : Nat) : Bool :=
  match b with
  | .sealed .thunk _ _ | .sealed .ref _ _ => !decide (IsScalar w) && w != 0
  | _ => !decide (IsScalar w)

/-- The stores of a slot that complete another thread's operation on a
`stale` source (`SlotAct`), the kind and size kept and the header with
them: the word `u` in one slot replaced by `v`, a constructor's object
field (`lean_ctor_release`'s `lean_box(0)`, reuse's `lean_ctor_set`), an
array's element (`lean_array_uset`, `lean_array_uswap`), or a ref's
`m_value` (`lean_st_ref_put`'s single-threaded path); and, as in-place
updates only (`UpdateAct.store`: no slot operation on a `stale` source
writes a thunk, `Obj.SlotGuard`), a thunk's two writes in
`lean_thunk_get_core`'s single-threaded forcing, by the lifecycle
`SlotWrite` gives a shared thunk's: `thunkClaim`, an unforced thunk's
`m_closure` exchanged with null, its `m_value` null; `thunkValue`, the
claimed thunk's `m_value` set to the closure's result, which is not
null. -/
inductive SlotStore : ObjBody → Nat → Nat → ObjBody → Prop
  | ctor {objs : List Nat} {sc : List UInt8} {i u v : Nat} : objs[i]? = some u →
      SlotStore (.ctor objs sc) u v (.ctor (objs.set i v) sc)
  | array {cap : Nat} {elems : List Nat} {i u v : Nat} : elems[i]? = some u →
      SlotStore (.array cap elems) u v (.array cap (elems.set i v))
  | ref {size u v : Nat} : SlotStore (.sealed .ref size [u]) u v (.sealed .ref size [v])
  | thunkClaim {size cl : Nat} : cl ≠ 0 →
      SlotStore (.sealed .thunk size [0, cl]) cl 0 (.sealed .thunk size [0, 0])
  | thunkValue {size r : Nat} : r ≠ 0 →
      SlotStore (.sealed .thunk size [0, 0]) 0 r (.sealed .thunk size [r, 0])

/-- **The count guard of another thread's slot operations on `o`**
(trusted: docs/TRUST.md): what the runtime asks before it writes a slot
in place. A constructor cell is exclusive (`lean_is_exclusive`, count 1:
the compiler emits `lean_ctor_release` and a reset cell's drops and
reuse only after a successful reset; a direct call of
`lean_ctor_release` on a shared constructor, which the helper does not
check, is outside the model), as is an array (`lean_array_uset` and
`lean_array_uswap` after `lean_ensure_exclusive_array`); a ref is
single-threaded at a positive count (`lean_st_ref_put`'s path when
`ref_maybe_mt` fails: a negative or persistent count takes the atomic
path, which is `EnvStep.write`). No other kind of object has a slot
operation here. -/
def Obj.SlotGuard (o : Obj) : Prop :=
  match o.2 with
  | .ctor _ _ => o.1.rc = 1
  | .array _ _ => o.1.rc = 1
  | .sealed .ref _ _ => 0 < o.1.rc
  | _ => False

/-- A slot operation's object is unshared. -/
theorem Obj.SlotGuard.unshared {o : Obj} (h : o.SlotGuard) : isUnshared o.1.rc = true := by
  unfold Obj.SlotGuard at h
  split at h
  · simp [isUnshared, h]
  · simp [isUnshared, h]
  · simp [isUnshared, h]
  · exact h.elim

/-- **A step of another thread's operation on a `stale` source** `y`,
from object `o` and ledger `L` to object `o'` and ledger `L'`,
consuming `c` and producing `p` of the thread's references (trusted:
docs/TRUST.md). The runtime writes a `stale` edge only between a
slot's drop and its store, or a copy and its overwrite, and keeps one
in a reset cell until its reuse:
- `giveUp`: an owning edge to `z` is given up, its slot left in place:
  its reference goes to the thread, which drops it (`lean_ctor_release`
  and `lean_array_uset` call `lean_dec` on the slot's word,
  `lean_st_ref_put`'s single-threaded path on the old value, and the
  compiled reset drops the fields of the cell it keeps), and the edge
  stays as a `stale` entry;
- `store`: the word `u` of a slot is overwritten by `v`, `u`'s edge, if
  a reference, being one given up (its `stale` entry goes with it,
  `GlobalCount.unlinkStale`), and `v`, if a reference, one the thread
  holds (consumed, `GlobalCount.moveIn`): `lean_ctor_release`'s
  `lean_box(0)`, `lean_array_uset`'s and `lean_st_ref_put`'s store,
  reuse's `lean_ctor_set` into a reset cell, and the second store of
  `lean_array_uswap`;
- `copy`: on an array, the first store of `lean_array_uswap` (`it[i] = it[j]`): the
  word `u` of a slot, an owning edge if a reference, goes to the thread
  (the saved `v1`), and the word `w` of another slot is copied over it
  without a count, a `stale` entry for the extra edge until the second
  store overwrites it;
- `layout`: reuse's other writes into a reset constructor cell, its
  object fields kept: `lean_ctor_set_tag` (a reuse at another
  constructor of the same shape) and the stores of its scalar fields
  (`lean_ctor_set_uint8` and the rest), which change the header's tag,
  to a constructor's (`lean_ctor_set_tag` takes a `uint8_t` at most
  `LeanMaxCtorTag`), and the scalar bytes, and no reference.
The actions are not tied to one another, an over-approximation of the
runtime's sequences: a swap's second store may complete at any slot
holding the copied word, and a store over a given-up edge need not
follow that edge's own give-up. Their byte frame is the object's whole
storage (`EnvStep.slot`), not the one word stored: an action may also
change bytes the object's encoding does not fix, such as an array's
unused capacity. -/
inductive SlotAct (y : Nat) (o : Obj) (L : List InFlight) :
    Obj → List InFlight → (Nat → Nat) → (Nat → Nat) → Prop
  | giveUp {z : Nat} : L.count (.stale y z) < o.2.refs.count z →
      SlotAct y o L o (.stale y z :: L) (fun _ => 0) (single z)
  | store {u v : Nat} {b' : ObjBody} : SlotStore o.2 u v b' → (o.2.refWord u → .stale y u ∈ L) →
      SlotAct y o L (o.1, b') (if o.2.refWord u then L.erase (.stale y u) else L)
        (if o.2.refWord v then single v else fun _ => 0) (fun _ => 0)
  | copy {u w cap : Nat} {elems : List Nat} {b' : ObjBody} : o.2 = .array cap elems →
      SlotStore o.2 u w b' → w ∈ o.2.fields →
      (o.2.refWord u → L.count (.stale y u) < o.2.refs.count u) →
      SlotAct y o L (o.1, b') (if o.2.refWord w then .stale y w :: L else L) (fun _ => 0)
        (if o.2.refWord u then single u else fun _ => 0)
  | layout {objs : List Nat} {sc sc' : List UInt8} {tag : Nat} : o.2 = .ctor objs sc →
      tag ≤ Layout.maxCtorTag → sc'.length = sc.length →
      SlotAct y o L ({ o.1 with tag := tag }, .ctor objs sc') L (fun _ => 0) (fun _ => 0)

/-- A body's references are its fields that are `refWord`s. -/
theorem ObjBody.refs_eq_filter (b : ObjBody) : b.refs = b.fields.filter b.refWord := by
  cases b with
  | sealed k _ _ => cases k <;> rfl
  | _ => rfl

theorem filter_set_count (f : Nat → Bool) :
    ∀ (l : List Nat) (i u v z : Nat), l[i]? = some u →
      ((l.set i v).filter f).count z + (if f u ∧ u = z then 1 else 0) =
        (l.filter f).count z + (if f v ∧ v = z then 1 else 0)
  | [], _, _, _, _, h => by simp at h
  | a :: t, 0, u, v, z, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h
    simp only [List.set_cons_zero, List.filter_cons]
    by_cases hv : f v <;> by_cases ha : f a <;> simp [hv, ha, List.count_cons] <;> split <;> omega
  | a :: t, i + 1, u, v, z, h => by
    simp only [List.getElem?_cons_succ] at h
    have ih := filter_set_count f t i u v z h
    simp only [List.set_cons_succ, List.filter_cons]
    by_cases ha : f a
    · simp only [ha, ite_true, List.count_cons]; omega
    · simp only [ha]; exact ih

/-- A store changes the references by its two words. -/
theorem SlotStore.refs_count {b b' : ObjBody} {u v : Nat} (h : SlotStore b u v b') (z : Nat) :
    b'.refs.count z + (if b.refWord u ∧ u = z then 1 else 0) =
      b.refs.count z + (if b.refWord v ∧ v = z then 1 else 0) := by
  rw [ObjBody.refs_eq_filter, ObjBody.refs_eq_filter b]
  cases h with
  | ctor hi => exact filter_set_count _ _ _ _ _ _ hi
  | array hi => exact filter_set_count _ _ _ _ _ _ hi
  | ref => exact filter_set_count _ [_] 0 _ _ _ rfl
  | thunkClaim => exact filter_set_count _ [0, _] 1 _ _ _ rfl
  | thunkValue => exact filter_set_count _ [0, 0] 0 _ _ _ rfl

/-- A store keeps the word test. -/
theorem SlotStore.refWord {b b' : ObjBody} {u v : Nat} (h : SlotStore b u v b') :
    b'.refWord = b.refWord := by
  cases h <;> rfl

/-- A store keeps the extent. -/
theorem SlotStore.extent {h : ObjHdr} {b b' : ObjBody} {u v : Nat} (hs : SlotStore b u v b') :
    Obj.extent (h, b') = Obj.extent (h, b) := by
  cases hs <;> simp [Obj.extent]

/-- A store's old word is a field. -/
theorem SlotStore.mem_fields {b b' : ObjBody} {u v : Nat} (h : SlotStore b u v b') : u ∈ b.fields := by
  cases h with
  | ctor hi => exact List.mem_of_getElem? hi
  | array hi => exact List.mem_of_getElem? hi
  | ref => exact List.mem_singleton_self _
  | thunkClaim => simp [ObjBody.fields]
  | thunkValue => simp [ObjBody.fields]

section SlotActs

variable {y : Nat} {o o' : Obj} {L L' : List InFlight} {c p : Nat → Nat}

theorem count_stale_cons (y z a : Nat) (L : List InFlight) :
    (InFlight.stale y z :: L).count (.stale y a) = L.count (.stale y a) + if z = a then 1 else 0 := by
  rw [List.count_cons]; by_cases h : z = a <;> simp [h]

theorem count_stale_erase (y u a : Nat) (L : List InFlight) :
    (L.erase (.stale y u)).count (.stale y a) + (if u = a ∧ .stale y u ∈ L then 1 else 0) =
      L.count (.stale y a) := by
  rw [List.count_erase]
  by_cases h : u = a
  · subst h
    by_cases hm : InFlight.stale y u ∈ L
    · have := List.count_pos_iff.mpr hm; simp [hm] <;> omega
    · simp [hm, List.count_eq_zero_of_not_mem hm]
  · simp [h]

/-- A slot action changes only `stale` entries from its source. -/
theorem SlotAct.count_other (h : SlotAct y o L o' L' c p) {x : InFlight}
    (hx : ∀ z, x ≠ .stale y z) : L'.count x = L.count x := by
  cases h with
  | giveUp => rw [List.count_cons]; simp [Ne.symm (hx _)]
  | store _ _ =>
    split
    · rw [List.count_erase]; simp [Ne.symm (hx _)]
    · rfl
  | copy _ _ _ =>
    split
    · rw [List.count_cons]; simp [Ne.symm (hx _)]
    · rfl
  | layout => rfl

/-- What a slot action's ledger has was there, or is a `stale` entry. -/
theorem SlotAct.mem (h : SlotAct y o L o' L' c p) {x : InFlight} (hx : x ∈ L') :
    x ∈ L ∨ x.src.isSome := by
  cases h with
  | giveUp =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact .inr rfl
    · exact .inl hx
  | store _ _ =>
    split at hx
    · exact .inl (List.mem_of_mem_erase hx)
    · exact .inl hx
  | copy _ _ _ =>
    split at hx
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact .inr rfl
      · exact .inl hx
    · exact .inl hx
  | layout => exact .inl hx

/-- A slot action moves the ledger of `a` only by its `stale` entries
from the source. -/
theorem SlotAct.ledgerAt (h : SlotAct y o L o' L' c p) (a : Nat) :
    ledgerAt L' a + L'.count (.stale y a) = ledgerAt L a + L.count (.stale y a) := by
  cases h with
  | @giveUp z _ =>
    rw [ledgerAt_cons, count_stale_cons]
    simp only [InFlight.target, InFlight.weight]
    by_cases hz : z = a <;> simp [hz]; omega
  | @store u v _ _ hm =>
    split
    · next hu =>
      have hm := hm hu
      have e1 := ledgerAt_erase hm a
      have e2 := count_stale_erase y u a L
      simp only [InFlight.target, InFlight.weight] at e1
      by_cases hua : u = a
      · subst hua; simp only [ite_true, hm, and_self] at e1 e2; omega
      · simp only [hua, ite_false, false_and] at e1 e2; omega
    · rfl
  | @copy u w _ _ _ _ _ _ _ =>
    split
    · rw [ledgerAt_cons, count_stale_cons]
      simp only [InFlight.target, InFlight.weight]
      by_cases hw : w = a <;> simp [hw]; omega
    · rfl
  | layout => rfl

/-- A store's and a copy's ledger and consumption, by indicators. -/
theorem slotInd_single (b : ObjBody) (v z : Nat) :
    (if b.refWord v then single v else fun _ => 0) z = if b.refWord v = true ∧ v = z then 1 else 0 := by
  by_cases hv : b.refWord v = true
  · simp only [hv, ite_true, true_and, single]; by_cases e : v = z
    · subst e; simp
    · simp [e, Ne.symm e]
  · simp [hv]

theorem slotInd_erase {b : ObjBody} {y u : Nat} {L : List InFlight}
    (hm : b.refWord u → .stale y u ∈ L) (z : Nat) :
    (if b.refWord u then L.erase (.stale y u) else L).count (.stale y z) +
      (if b.refWord u = true ∧ u = z then 1 else 0) = L.count (.stale y z) := by
  by_cases hu : b.refWord u = true
  · have e2 := count_stale_erase y u z L
    simp only [hm hu, and_true] at e2
    simp only [hu, ite_true, true_and]; exact e2
  · simp [hu]

theorem slotInd_cons (b : ObjBody) (y w : Nat) (L : List InFlight) (z : Nat) :
    (if b.refWord w then .stale y w :: L else L).count (.stale y z) =
      L.count (.stale y z) + if b.refWord w = true ∧ w = z then 1 else 0 := by
  by_cases hw : b.refWord w = true
  · simp only [hw, ite_true, true_and, count_stale_cons]
  · simp [hw]

/-- **A slot action's balance**: on every object `z`, the references to
it in the source's body, the thread's and the `stale` entries from the
source move together. -/
theorem SlotAct.balance (h : SlotAct y o L o' L' c p) (z : Nat) :
    o'.2.refs.count z + p z + L.count (.stale y z) =
      o.2.refs.count z + c z + L'.count (.stale y z) := by
  cases h with
  | @giveUp z₀ _ =>
    rw [count_stale_cons]; simp only [single]
    by_cases hz : z = z₀
    · subst hz; simp; omega
    · simp [hz, Ne.symm hz]
  | @store u v _ hs hm =>
    have hr := hs.refs_count z
    have hL := slotInd_erase hm z
    simp only [slotInd_single]; omega
  | @copy u w _ _ _ _ hs _ _ =>
    have hr := hs.refs_count z
    have hL := slotInd_cons o.2 y w L z
    simp only [slotInd_single]; omega
  | layout he _ _ => simp only [he, ObjBody.refs, ObjBody.fields] <;> omega

/-- A slot action keeps the `stale` bound of its source. -/
theorem SlotAct.stale_le (h : SlotAct y o L o' L' c p)
    (hle : ∀ z, L.count (.stale y z) ≤ o.2.refs.count z) (z : Nat) :
    L'.count (.stale y z) ≤ o'.2.refs.count z := by
  have := hle z
  cases h with
  | @giveUp z₀ hlt =>
    rw [count_stale_cons]; by_cases hz : z₀ = z
    · subst hz; simp <;> omega
    · simp [hz] <;> omega
  | @store u v _ hs hm =>
    have hr := hs.refs_count z
    have hL := slotInd_erase hm z
    dsimp only; omega
  | @copy u w _ _ _ _ hs _ hlt =>
    have hr := hs.refs_count z
    have hL := slotInd_cons o.2 y w L z
    have hd : (if o.2.refWord u = true ∧ u = z then 1 else 0) = 0 ∨
        L.count (.stale y z) < o.2.refs.count z := by
      by_cases hu : o.2.refWord u = true ∧ u = z
      · obtain ⟨hu, rfl⟩ := hu; exact .inr (hlt hu)
      · exact .inl (by simp [hu])
    have h0 := hle z
    have h1 : (if o.2.refWord u = true ∧ u = z then 1 else 0) ≤ 1 := by split <;> omega
    dsimp only; omega
  | layout he _ _ => simp only [he, ObjBody.refs, ObjBody.fields] at this ⊢; exact this

/-- A reference a slot action produces is an owning edge given up. -/
theorem SlotAct.produced (h : SlotAct y o L o' L' c p) {z : Nat} (hp : 0 < p z) :
    L.count (.stale y z) < o.2.refs.count z := by
  cases h with
  | @giveUp z₀ hlt =>
    simp only [single] at hp
    by_cases e : z = z₀
    · subst e; exact hlt
    · simp [e] at hp
  | store => simp at hp
  | @copy u _ _ _ _ _ _ _ hlt =>
    rw [slotInd_single] at hp
    by_cases hu : o.2.refWord u = true ∧ u = z
    · obtain ⟨hu, rfl⟩ := hu; exact hlt hu
    · simp [hu] at hp
  | layout => simp at hp

/-- A slot action keeps the count. -/
theorem SlotAct.rc (h : SlotAct y o L o' L' c p) : o'.1.rc = o.1.rc := by
  cases h <;> rfl

/-- A slot action keeps the extent. -/
theorem SlotAct.extent (h : SlotAct y o L o' L' c p) : o'.extent = o.extent := by
  cases h with
  | giveUp => rfl
  | store hs => exact hs.extent
  | copy _ hs => exact hs.extent
  | layout he _ hl => obtain ⟨h₀, b₀⟩ := o; simp only at he; subst he; simp [Obj.extent, hl]

/-- **A slot action keeps the global count**, the thread's references
moved by what it consumes and produces. -/
theorem SlotAct.globalCount {H : LeanHeap} {held : Nat → Nat} {D : List Nat}
    (hG : GlobalCount H held L D) (hy : H y = some o) (h : SlotAct y o L o' L' c p)
    (hc : ∀ q, c q ≤ held q) :
    GlobalCount (H.set y o') (fun q => held q + p q - c q) L' D := by
  have hst := hG.stale_le
  have hle : ∀ z, L.count (.stale y z) ≤ o.2.refs.count z := fun z => by
    have := hst y z; rw [hy] at this; exact this
  have ho' : o' = (o'.1, o'.2) := rfl
  rw [ho']
  refine hG.setObj hy o'.1 h.rc o'.2 (fun z => ?_) (fun z _ hU => ?_) (fun src z => ?_)
  · have hb := h.balance z; have hl := h.ledgerAt z; have := hc z
    push_cast [Nat.sub_add_cancel (Nat.le_add_right_of_le this), this]
    omega
  · have hz0 : held z = 0 := hU.1
    have hcz : c z = 0 := by have := hc z; omega
    have hpz : p z = 0 := by
      refine Nat.eq_zero_of_not_pos fun hp => ?_
      have := h.produced hp; have := hU.2.2 y o hy; omega
    have hb := h.balance z
    refine ⟨by omega, by simp [hz0, hcz, hpz], fun x hx _ => h.mem hx, fun src hs => ?_⟩
    exact h.count_other fun w e => by cases e; exact hs rfl
  · by_cases hs : src = y
    · subst hs; simp only [LeanHeap.set, ite_true, Option.map_some, Option.getD_some]
      exact h.stale_le hle z
    · rw [h.count_other fun w e => by cases e; exact hs rfl]
      simp only [LeanHeap.set, hs, ite_false]; exact hst src z

end SlotActs

/-! ## In-place updates -/

/-- **The count guard of an in-place update of `o`** (trusted:
docs/TRUST.md): what the compiled code and the runtime ask before they
update an object in place, the update a whole step. A constructor, an
array, a scalar array or a string is exclusive (count 1: the compiled
code's `lean_is_exclusive` before a reuse or a `lean_ctor_set` into a
reset cell, `lean_ensure_exclusive_array` before `lean_array_uset` or
`lean_array_fset`, the `lean_is_exclusive` tests of
`lean_byte_array_uset` and `lean_string_push`); a ref is
single-threaded at a positive count (`lean_st_ref_swap`'s path, which
`Ref.set` is, when `ref_maybe_mt` fails: a negative or persistent count
takes the atomic path, `EnvStep.write`); a thunk is unshared
(`lean_thunk_get_core`'s single-threaded forcing, which `is_unshared`
decides: a positive count, or one overflowed from a single-threaded
count, at or below `LEAN_RC_STUCK_ST`, whose exchange is atomic but has
one thread; a shared thunk's writes, at a multi-threaded, sticky or
persistent count, are `EnvStep.write`'s, `SlotWrite`). No other kind of
object is updated in place here. -/
def Obj.UpdateGuard (o : Obj) : Prop :=
  match o.2 with
  | .ctor _ _ | .array _ _ | .sarray _ _ | .string _ _ _ => o.1.rc = 1
  | .sealed .ref _ _ => 0 < o.1.rc
  | .sealed .thunk _ _ => isUnshared o.1.rc = true
  | _ => False

/-- An updated object is unshared. -/
theorem Obj.UpdateGuard.unshared {o : Obj} (h : o.UpdateGuard) : isUnshared o.1.rc = true := by
  unfold Obj.UpdateGuard at h
  split at h <;> first | exact h.elim | exact h | simp [isUnshared, h]

/-- An updated object is not persistent. -/
theorem Obj.UpdateGuard.ne_zero {o : Obj} (h : o.UpdateGuard) : o.1.rc ≠ 0 := by
  intro h0
  have := h.unshared
  rw [h0] at this
  exact absurd this (by decide)

/-- **An in-place update** of the object `o` into `o'`, consuming `c`
and producing `p` of the updating thread's references (trusted:
docs/TRUST.md), each as a whole step (an update whose old word is
dropped before the store, `lean_ctor_release`'s pattern, is the store
followed by the drop of the word it produced):
- `store`: the word `u` of a slot replaced by `v` (`SlotStore`: a
  constructor's object field, `lean_ctor_set` into an exclusive cell; an
  array's element, `lean_array_uset`, `lean_array_fset`; a ref's
  `m_value`, `lean_st_ref_swap`'s single-threaded path, which `Ref.set`
  is, its old value then dropped, and also `lean_st_ref_take`'s and
  `lean_st_ref_put`'s single-threaded exchanges, so an old or new word
  of null is admitted, where the swap alone would panic: an
  over-approximation; a single-threaded thunk's `m_closure` exchanged
  with null and then its `m_value` set, `lean_thunk_get_core`'s two
  writes, `SlotStore.thunkClaim` and `SlotStore.thunkValue`), `u`'s
  reference, if one, going to the thread, `v`'s, if one, from it; the
  kind, the size and the header kept;
- `layout`: a constructor retagged, to a constructor's tag
  (`lean_ctor_set_tag`, a reuse at another constructor of the same
  shape), its scalar fields rewritten (`lean_ctor_set_uint8` and the
  rest), its object fields kept;
- `sarray`: a scalar array's elements rewritten within its capacity,
  whole elements of its element size, the capacity counted in elements
  (`lean_byte_array_uset`, `lean_float_array_uset`, an in-place
  `push`), its header kept;
- `push`: an object array's element appended within its capacity
  (`lean_array_push`'s in-place path, object.cpp: an exclusive array
  with `m_size < m_capacity` stores the new element at `m_size` and
  increments it), the element's reference, if one, from the thread;
- `string`: a string's bytes and length rewritten within its capacity,
  with room for the terminating NUL `m_size` counts, its length in
  characters at most its bytes (`lean_string_push`,
  `lean_string_utf8_set` in place), its header kept; a string whose
  bytes are valid UTF-8 with its length their characters' count
  (`Utf8Length`, as every string Lean makes) stays so: the runtime's
  in-place updates write whole characters (`lean_string_push` encodes
  the `Char` it is given, a Unicode scalar value for Lean's
  `String.push`; the C helper called from C with a `uint32_t` that is
  not one may write bytes that are not UTF-8, a surrogate's, outside
  the model, or, its casts and masks wrapping an out-of-range code
  point, valid ones), and `lean_string_append`'s
  in-place path (an exclusive left operand with room) copies its right
  operand's bytes and adds its cached length, which agree
  (`Utf8Length`) for every `String` value (the type's invariant). A
  string made unchecked against that invariant (by
  `lean_mk_string_unchecked` or `lean_mk_string_from_bytes_unchecked`,
  from bytes that are not UTF-8 or with a length that is not their
  characters' count) may not: only the storage bounds its own update,
  and appending it to a valid string in place is no update
  (`UpdateAct.stringAppend_iff`); it is no `String` value's object
  (`IsString.not_of_not_utf8Length`), so code whose runtime values
  represent their types (`IsString` for a `String`, which an extern
  returning `String` is trusted to meet), whose `String.append` and
  `String.push` take `String` values, never passes it
  (`StringUpdate.lean`: their in-place effects on `String` values'
  objects are updates, `UpdateAct.stringAppend_of_isString`,
  `IsString.stringPush`);
- `rewrite`: the whole object rewritten in place by compiled code
  holding it exclusively (`CallStep.write`'s change, `InPlace`: a
  constructor to one with the same object-field count and scalar area,
  a tag change included, as reset/reuse does; an array, a scalar array
  or a string to one of its kind, `m_other` kept or its linearity mark
  set, `MarkKept`), several slots at once, its count and extent kept:
  the references it gains come from the thread (consumed), those it
  loses go to it (produced), counted with multiplicity; the new object
  well-formed (`Obj.WF`, as its encoding has it), and a string valid as
  UTF-8 with its length its characters' count (`Utf8Length`) staying
  so, as the `string` arm keeps it.
None changes the object's count or extent; but for a `rewrite`, none
changes a reference beyond the one slot a `store` or a `push` writes. -/
inductive UpdateAct (o : Obj) : Obj → (Nat → Nat) → (Nat → Nat) → Prop
  | push {cap : Nat} {elems : List Nat} {v : Nat} : o.2 = .array cap elems →
      elems.length < cap →
      UpdateAct o (o.1, .array cap (elems ++ [v])) (if o.2.refWord v then single v else fun _ => 0)
        (fun _ => 0)
  | store {u v : Nat} {b' : ObjBody} : SlotStore o.2 u v b' →
      UpdateAct o (o.1, b') (if o.2.refWord v then single v else fun _ => 0)
        (if o.2.refWord u then single u else fun _ => 0)
  | layout {objs : List Nat} {sc sc' : List UInt8} {tag : Nat} : o.2 = .ctor objs sc →
      tag ≤ Layout.maxCtorTag → sc'.length = sc.length →
      UpdateAct o ({ o.1 with tag := tag }, .ctor objs sc') (fun _ => 0) (fun _ => 0)
  | sarray {cap : Nat} {data data' : List UInt8} : o.2 = .sarray cap data →
      data'.length % o.1.elemSize = 0 → data'.length ≤ o.1.elemSize * cap →
      UpdateAct o (o.1, .sarray cap data') (fun _ => 0) (fun _ => 0)
  | string {cap len len' : Nat} {data data' : List UInt8} : o.2 = .string cap len data →
      data'.length + 1 ≤ cap → len' ≤ data'.length → (Utf8Length data len → Utf8Length data' len') →
      UpdateAct o (o.1, .string cap len' data') (fun _ => 0) (fun _ => 0)
  | rewrite {o' : Obj} : InPlace o o' → o'.1.rc = o.1.rc → o'.extent = o.extent → o'.WF →
      (∀ cap len data cap' len' data', o.2 = .string cap len data → o'.2 = .string cap' len' data' →
        Utf8Length data len → Utf8Length data' len') →
      UpdateAct o o' (fun q => o'.2.refs.count q - o.2.refs.count q)
        (fun q => o.2.refs.count q - o'.2.refs.count q)

/-- **An in-place update as a step of the state** (trusted:
docs/TRUST.md), relative to the protected objects `Q` of the call
observing it: the object at `y`, off the deletion list, under the
update's count guard, with no `stale` slot (an update is whole, its
slots owning), updated by an `UpdateAct` consuming `c` and producing `p`
of the updating thread's references (among those the threads hold),
its own reference to the object beyond them (`recv`: a push or store of
the object into itself spends a second reference, as
`lean_array_push`'s two owned arguments, aliased, put the count at 2,
outside the in-place path);
nothing else of the view, the ledger, the deletions, the tokens or
the markings changes (an update is no marking's step, `EnvStep.marks_or`);
its bytes change only in the object's own storage, an object
encoded before it is encoded after it, a constructor zero-padded before
it is zero-padded after it (the runtime's stores and retags leave the
padding alone; `CallStep.publish` asks it of a published object). A
byte of the object's storage no encoding pins (an array's or a string's
unused capacity, say) may change while the object stays as it is: the
step frames the bytes to the object's extent (`writes`) and keeps its
encoding (`objAt`), not every byte of the extent (as for an assumed
step, `EnvStep.assumed`; `EnvStep.slot`'s and `EnvStep.write`'s byte
premises are their own). Its rule
for `Q`: it updates no object of `Q`, and a target whose last stable
slot it empties (`ObjBody.stable`: a slot other than a thunk's closure
slot; the object had a stable edge to it and has none after) reaches no
multi-threaded object of `Q` through owning edges of stable slots
(`LeanHeap.stable`), reading open get windows as their slots
(`GState.logHeap`), so what the caller retains of `Q` through stable
slots (`StableReach`, `Discipline.retained`) stays retained
(`StableReach.update`; a swap storing another reference to the same
object loses no edge and is not constrained). A thunk's claim of its
closure (`SlotStore.thunkClaim`) empties no stable slot, so the rule
asks nothing of it: the discipline never counts on a closure slot,
which another thread may claim of a shared thunk at any step. The rule
is implied by the same rule over every slot and owning edge
(`UpdateAct.keepQ_of_refs`). It looks the protected objects up in the
heap and follows reach through the stable slots of the heap retention
reads; looking them up there too is the same rule
(`GState.keepQ_lookup_logHeap`), and it implies the rule read in the
heap alone (`GState.keepQ_phys`). The updated object `o` is the heap's:
an update's target is unshared, so no get window is open on it
(`GState.PendingWF.getWin_none`) and the heap retention reads holds the
same body there. That rule is frame-independent, so it
holds of a frame's every enclosing frame (`OwnStepM.resume`); it is
stronger than what retention needs: an update emptying the object's
last stable slot on a path to a multi-threaded object of `Q` is outside
it even when another path, or a reference of the caller, retains that
object (a frame-dependent form is queued as KEEPS). Who may update `y` is the actor's rule
(`OwnStepM.update`, `OtherStep`). `OtherStep`'s access rules are keyed to
what a step changes of each object, its heap entry or a byte of its
storage (`GState.Changed`), so a byte-only update (the object kept, a
byte of its unused capacity written) by another thread is ruled out
when the call or the caller holds `y` unshared, as is an assumed step
changing the same bytes (`RelyAccess.lean`'s `SlotBytes`). -/
structure UpdateStep (A : AddrProfile) (Q : Nat → Prop) (c p : Nat → Nat) (s s' : GState)
    (y : Nat) (o o' : Obj) : Prop where
  obj : s.V.heap y = some o
  act : UpdateAct o o' c p
  guard : o.UpdateGuard
  notQ : ¬ Q y
  notD : y ∉ s.D
  noStale : ∀ z, s.L.count (.stale y z) = 0
  keepQ : ∀ u, 0 < o.2.stable.refs.count u → o'.2.stable.refs.count u = 0 →
    ∀ a oa, Q a → s.V.heap a = some oa → oa.1.rc < 0 →
    ¬ OwnedReach s.logHeap.stable s.L (fun _ => True) (· = u) a
  consumed_le : ∀ q, c q ≤ s.held q
  recv : c y < s.held y
  view : s'.V = { s.V with heap := s.V.heap.set y o' }
  held : s'.held = fun q => s.held q + p q - c q
  ledger : s'.L = s.L
  D : s'.D = s.D
  dels : s'.dels = s.dels
  raw : s'.raw = s.raw
  resv : s'.resv = s.resv
  marks : s'.marks = s.marks
  pend : s'.pend = s.pend
  writes : WritesOnly s.rd s'.rd y o.extent
  objAt : ObjAt A s.rd y o → ObjAt A s'.rd y o'
  padded : ZeroPadded s.rd y o → ZeroPadded s'.rd y o'

/-- **Which shared slot writes the call's own steps make** (trusted:
docs/TRUST.md): a thunk's (`lean_thunk_get_core`'s claim or
publication), or a ref's exchange of a non-null word for a non-null word
(`lean_st_ref_swap`'s atomic path, `OwnStepM.refx`'s `nonnull`), not a
take's or a put's null. -/
def SlotWriteKind (b b' : ObjBody) : Prop :=
  (∃ size w, b = .sealed .thunk size w) ∨
    ∃ size v v', b = .sealed .ref size [v] ∧ b' = .sealed .ref size [v'] ∧ v ≠ 0 ∧ v' ≠ 0

/-- **One step of an object the caller lets the call update in place**
(trusted: docs/TRUST.md; `GRun.callMut`), the caller holding `held`
references to it: it keeps its body, its tag, `m_other` and `m_cs_sz`,
and its count is single-threaded before and either single-threaded
after, at least the caller's references before and after (the call's
to move, as it moves its own references: the caller lent it, and keeps
its own), or overflowed to a stuck single-threaded count (at or below
`LEAN_RC_STUCK_ST`: `lean_inc_ref_n` on a single-threaded count past
`INT_MAX`), never made persistent or multi-threaded; or it moves as
`RelyCount` allows (a stuck count is then unchanged: increments and
drops leave it, and no step of an in-place run moves it again;
`lean_mark_mt` can rewrite it to `LEAN_RC_STICKY` when its thread
shares the object, a marking, not such a step, and an owned argument
so published is outside `TRun.loan`'s own steps); or it is updated in
place under the runtime's guard (`Obj.UpdateGuard`, `UpdateAct`, its
count kept), at a count of at least the caller's references, or at a
stuck single-threaded one (a thunk overflowed at or below
`LEAN_RC_STUCK_ST`, which the runtime still writes in place,
`is_unshared`); or, a shared thunk's or ref's (a count not
`isUnshared`), a slot written as `lean_thunk_get_core` writes it, its
closure claimed or its value published, or as `lean_st_ref_swap`
exchanges it (`SlotWrite`; `SlotWriteKind`: a ref's words not null), its header kept (a caller lends a thunk to
be forced, `OwnStepM.thunk`, or a shared ref to be set,
`OwnStepM.refx`). From an unshared start no step is a slot write
(`InPlaceRun.unshared`). The floor
is kept from an entry that meets it: an unchanged count passes as
`RelyCount`'s, so the bound at entry is the client's (`GRun.callMut`
derives it at every state, `Discipline.held_le_of_pos`). -/
def InPlaceStep (held : Nat) (o o' : Obj) : Prop :=
  (o'.2 = o.2 ∧ o'.1.tag = o.1.tag ∧ o'.1.other = o.1.other ∧ o'.1.csSz = o.1.csSz ∧
    ((0 < o.1.rc ∧ (held : Int) ≤ o.1.rc ∧
        ((0 < o'.1.rc ∧ (held : Int) ≤ o'.1.rc) ∨ o'.1.rc ≤ Layout.rcStuckSt)) ∨
      RelyCount held o.1.rc o'.1.rc)) ∨
    o.UpdateGuard ∧ ((0 < o.1.rc ∧ (held : Int) ≤ o.1.rc) ∨ o.1.rc ≤ Layout.rcStuckSt) ∧
      (∃ c p, UpdateAct o o' c p) ∨
    o' = (o.1, o'.2) ∧ SlotWrite o.2 o'.2 ∧ SlotWriteKind o.2 o'.2 ∧ isUnshared o.1.rc = false

/-- **The steps of an object the caller lets the call update in place**
(trusted: docs/TRUST.md; `GRun.callMut`), along a run: `InPlaceStep`s,
one after another. -/
inductive InPlaceRun (held : Nat) : Obj → Obj → Prop
  | refl (o : Obj) : InPlaceRun held o o
  | step {o o₁ o₂ : Obj} : InPlaceStep held o o₁ → InPlaceRun held o₁ o₂ → InPlaceRun held o o₂

theorem InPlaceStep.refl (held : Nat) (o : Obj) : InPlaceStep held o o :=
  .inl ⟨rfl, rfl, rfl, rfl, .inr (RelyCount.refl _ _)⟩

/-- In-place runs one after the other are one. -/
theorem InPlaceRun.trans {held : Nat} {o o₁ o₂ : Obj} (h₁ : InPlaceRun held o o₁)
    (h₂ : InPlaceRun held o₁ o₂) : InPlaceRun held o o₂ := by
  induction h₁ with
  | refl => exact h₂
  | step hs _ ih => exact .step hs (ih h₂)

section Updates

variable {o o' : Obj} {c p : Nat → Nat}

/-- An update keeps the count. -/
theorem UpdateAct.rc (h : UpdateAct o o' c p) : o'.1.rc = o.1.rc := by
  cases h with
  | rewrite _ hrc _ _ _ => exact hrc
  | _ => rfl

/-- An update keeps `m_cs_sz` (a rewrite may set an array's, a scalar
array's or a string's linearity mark in `m_other`, `MarkKept`). -/
theorem UpdateAct.csSz (h : UpdateAct o o' c p) : o'.1.csSz = o.1.csSz := by
  cases h with
  | rewrite hi _ _ _ _ => exact hi.1
  | _ => rfl

/-- An update keeps the extent. -/
theorem UpdateAct.extent (h : UpdateAct o o' c p) : o'.extent = o.extent := by
  obtain ⟨h₀, b₀⟩ := o
  cases h with
  | push he => simp only at he; subst he; rfl
  | store hs => exact hs.extent
  | layout he _ hl => simp only at he; subst he; simp [Obj.extent, hl]
  | sarray he _ => simp only at he; subst he; rfl
  | string he _ => simp only at he; subst he; rfl
  | rewrite _ _ he _ _ => exact he

/-- An update moves the object's references by what it consumes and
produces. -/
theorem UpdateAct.balance (h : UpdateAct o o' c p) (z : Nat) :
    o'.2.refs.count z + p z = o.2.refs.count z + c z := by
  obtain ⟨h₀, b₀⟩ := o
  cases h with
  | @push cap elems v he =>
    simp only at he; subst he
    rw [slotInd_single]
    simp only [ObjBody.refs, ObjBody.fields, ObjBody.refWord, List.filter_append,
      List.count_append, List.filter_cons, List.filter_nil]
    by_cases hv : IsScalar v
    · simp [hv]
    · by_cases e : v = z
      · subst e; simp [hv]
      · simp [hv, e]
  | store hs => rw [slotInd_single, slotInd_single]; exact hs.refs_count z
  | layout he => simp only at he; subst he; rfl
  | sarray he => simp only at he; subst he; rfl
  | string he => simp only at he; subst he; rfl
  | rewrite => simp only; omega

/-- What an update produces is a reference of the object before it. -/
theorem UpdateAct.produced (h : UpdateAct o o' c p) {z : Nat} (hp : 0 < p z) :
    0 < o.2.refs.count z := by
  cases h with
  | @store u _ _ hs =>
    rw [slotInd_single] at hp
    by_cases hu : o.2.refWord u = true ∧ u = z
    · obtain ⟨hu, rfl⟩ := hu
      rw [ObjBody.refs_eq_filter]
      exact List.count_pos_iff.mpr (List.mem_filter.mpr ⟨hs.mem_fields, hu⟩)
    · simp [hu] at hp
  | rewrite => simp only at hp; omega
  | _ => simp at hp

/-- **An update keeps the global count**, the thread's references moved
by what it consumes and produces, from an object with no `stale` slot. -/
theorem UpdateAct.globalCount {H : LeanHeap} {held : Nat → Nat} {L : List InFlight} {D : List Nat}
    {y : Nat} (hG : GlobalCount H held L D) (hy : H y = some o) (h : UpdateAct o o' c p)
    (hst : ∀ z, L.count (.stale y z) = 0) (hc : ∀ q, c q ≤ held q) :
    GlobalCount (H.set y o') (fun q => held q + p q - c q) L D := by
  have ho' : o' = (o'.1, o'.2) := rfl
  rw [ho']
  refine hG.setObj hy o'.1 h.rc o'.2 (fun z => ?_) (fun z _ hU => ?_) (fun src z => ?_)
  · have hb := h.balance z; have := hc z
    push_cast [Nat.sub_add_cancel (Nat.le_add_right_of_le this), this]
    omega
  · have hz0 : held z = 0 := hU.1
    have hcz : c z = 0 := by have := hc z; omega
    have hpz : p z = 0 := by
      refine Nat.eq_zero_of_not_pos fun hp => ?_
      have := h.produced hp; have := hU.2.2 y o hy; rw [hst z] at this; omega
    have hb := h.balance z
    exact ⟨by omega, by simp [hz0, hcz, hpz], fun x hx _ => .inl hx, fun _ _ => rfl⟩
  · by_cases hs : src = y
    · subst hs; rw [hst z]; exact Nat.zero_le _
    · simp only [LeanHeap.set, hs, ite_false]; exact hG.stale_le src z

theorem UpdateStep.heap {Q : Nat → Prop} {s s' : GState} {y : Nat}
    (h : UpdateStep A Q c p s s' y o o') : s'.V.heap = s.V.heap.set y o' := by
  rw [h.view]

theorem UpdateStep.heap_y {Q : Nat → Prop} {s s' : GState} {y : Nat}
    (h : UpdateStep A Q c p s s' y o o') : s'.V.heap y = some o' := by
  rw [h.heap]; simp [LeanHeap.set]

/-- An update relative to more protected objects is one relative to fewer. -/
theorem UpdateStep.mono {Q Q' : Nat → Prop} {s s' : GState} {y : Nat} (hQ : ∀ x, Q x → Q' x)
    (h : UpdateStep A Q' c p s s' y o o') : UpdateStep A Q c p s s' y o o' :=
  { h with notQ := fun hq => h.notQ (hQ y hq),
           keepQ := fun u hu hz a oa hq => h.keepQ u hu hz a oa (hQ a hq) }

theorem UpdateStep.heap_ne {Q : Nat → Prop} {s s' : GState} {y x : Nat}
    (h : UpdateStep A Q c p s s' y o o') (hx : x ≠ y) : s'.V.heap x = s.V.heap x := by
  rw [h.heap]; simp [LeanHeap.set, hx]

/-- An update keeps the global invariant. -/
theorem UpdateStep.inv {Q : Nat → Prop} {s s' : GState} {y : Nat}
    (h : UpdateStep A Q c p s s' y o o') (hinv : s.Inv) : s'.Inv := by
  obtain ⟨hG, hblk⟩ := hinv
  unfold GState.Inv
  rw [h.view, h.held, h.ledger, h.D]
  exact ⟨h.act.globalCount hG h.obj h.noStale h.consumed_le, hblk⟩

end Updates


/-- The corrections a marking's resets add are of objects it marks at a
count it resets (`markMtResets`). -/
theorem markResetLedger_ledgerStep {H H' : LeanHeap} {S : List Nat} {held : Nat → Nat}
    {L : List InFlight} {M : List Nat} :
    LedgerStep (fun c => c ∈ M ∧ (H c).any (markMtResets ·.1.rc) = true) L
      (L ++ markResetLedger H S held L M) H' := by
  refine .inl ⟨_, rfl, fun x hx => ?_⟩
  obtain ⟨c, hc, hr, -, rfl⟩ := markResetLedger_mem hx
  exact .inr (.inr ⟨c, _, rfl, hc, hr⟩)

/-- A marking's ledger, its corrections those of objects it resets. -/
theorem EnvMark.ledgerReset {M : List Nat} {s : GState} {V' : AllocView} {rd' : ByteReader}
    {L' : List InFlight} (h : EnvMark A M s V' rd' L') :
    LedgerStep (fun c => c ∈ M ∧ (s.V.heap c).any (markMtResets ·.1.rc) = true) s.L L' V'.heap := by
  cases h with
  | markMt => exact markResetLedger_ledgerStep
  | markPersistent => exact .refl _ _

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

/-! ## Split markings: what a step writes -/

/-- An iteration marks nothing or the object it pops. -/
theorem MarkStep.marked {P : Int → Bool} {f : Int → Int} {s t : MarkWalk} (h : MarkStep P f s t) :
    t.done.drop s.done.length = [] ∨ ∃ x rest o, s.todo = x :: rest ∧ ¬ IsScalar x ∧
      s.heap x = some o ∧ P o.1.rc = true ∧ t.done.drop s.done.length = [x] := by
  cases h with
  | skip => left; simp
  | @mark x rest o he hx ho hp =>
    right; refine ⟨x, rest, o, he, hx, ho, hp, ?_⟩
    rw [(MarkWalk.foldl_push _ _).2.1]; simp

/-- What a split marking's step writes, `MarkSplit.writes`'s conclusion. -/
def MarkSplit.Writes (A : AddrProfile) (Q : Nat → Prop) (s s' : GState) (N : List Nat) : Prop :=
  N.Nodup ∧ (∀ y ∈ N, ¬ Q y ∧ y ∉ s.D ∧ s.Reserved y ∧
    (∃ o, s.V.heap y = some o ∧ isUnshared o.1.rc = true ∧ ObjAt A s.rd y o) ∧
    ∀ z, s.L.count (.stale y z) = 0) ∧
  MarkWrites N markMtRc s.V s.rd s'.V s'.rd ∧
  ∃ S, (N ≠ [] → Support s.V.heap S) ∧ s'.L = s.L ++ markResetLedger s.V.heap S s.held s.L N

theorem MarkSplit.Writes.nil {Q : Nat → Prop} {s s' : GState} (hV : s'.V = s.V)
    (hrd : s'.rd = s.rd) (hL : s'.L = s.L) : MarkSplit.Writes A Q s s' [] := by
  refine ⟨.nil, fun _ h => (by cases h), ⟨?_, fun x _ => (by rw [hrd]), fun _ h => (by cases h)⟩,
    [], fun h => absurd rfl h, by rw [hL]; simp [markResetLedger]⟩
  rw [hV, LeanHeap.markRc_nil]

/-- An iteration's writes. -/
theorem MarkSplit.Writes.iter {Q : Nat → Prop} {s s' : GState} {r : Marking} {t : MarkWalk}
    {x : Nat} {rest S : List Nat} (hr : r ∈ s.marks) (he : r.todo = x :: rest)
    (hst : MarkStep isUnshared markMtRc (r.walk s.V.heap) t)
    (hx : ¬ IsScalar x → x ∉ s.D ∧ CountWordAt A s.V s.rd x)
    (hy : ∀ y ∈ t.done.drop r.done.length, y ∈ r.res ∧ ¬ Q y ∧ ∀ o, s.V.heap y = some o →
      ObjAt A s.rd y o ∧ ∀ z, s.L.count (.stale y z) = 0)
    (hS : Support s.V.heap S) (hW : MarkWrites (t.done.drop r.done.length) markMtRc s.V s.rd s'.V s'.rd)
    (hL : s'.L = s.L ++ markResetLedger s.V.heap S s.held s.L (t.done.drop r.done.length)) :
    MarkSplit.Writes A Q s s' (t.done.drop r.done.length) := by
  have hm : t.done.drop r.done.length = [] ∨ ∃ x' rest' o, r.todo = x' :: rest' ∧ ¬ IsScalar x' ∧
      s.V.heap x' = some o ∧ isUnshared o.1.rc = true ∧ t.done.drop r.done.length = [x'] :=
    hst.marked
  refine ⟨?_, ?_, hW, S, fun _ => hS, hL⟩
  · rcases hm with h0 | ⟨_, _, _, _, _, _, _, hN⟩
    · rw [h0]; exact .nil
    · rw [hN]; simp
  · intro y hyN
    obtain ⟨hres, hQ, hob⟩ := hy y hyN
    rcases hm with h0 | ⟨x', rest', o, he', hsc, ho, hp, hN⟩
    · rw [h0] at hyN; cases hyN
    · rw [hN, List.mem_singleton] at hyN; subst hyN
      have e : r.todo = y :: rest' := he'
      rw [he] at e; cases e
      obtain ⟨hob1, hob2⟩ := hob o ho
      exact ⟨hQ, (hx hsc).1, ⟨r, hr, hres⟩, ⟨o, ho, hp, hob1⟩, hob2⟩

/-- A split marking's step for more protected objects is one for fewer:
`Q` only bounds what it reserves and marks. -/
theorem MarkSplit.mono {Q Q' : Nat → Prop} (hQ : ∀ x, Q x → Q' x) {s s' : GState}
    (h : MarkSplit A Q' s s') : MarkSplit A Q s s' := by
  cases h with
  | start h1 h2 h3 h4 h5 h6 =>
    apply MarkSplit.start h1 h2 h3 h4 h5
      (fun x hx => ⟨fun hq => (h6 x hx).1 (hQ x hq), (h6 x hx).2⟩) <;> assumption
  | step h1 h2 h3 h4 h5 h6 =>
    apply MarkSplit.step h1 h2 h3 h4 h5
      (fun y hy => ⟨(h6 y hy).1, fun hq => (h6 y hy).2.1 (hQ y hq), (h6 y hy).2.2⟩) <;> assumption
  | fail h1 h2 h3 h4 h5 h6 h7 =>
    apply MarkSplit.fail h1 h2 h3 h4 h5 h6
      (fun y hy => ⟨(h7 y hy).1, fun hq => (h7 y hy).2.1 (hQ y hq), (h7 y hy).2.2⟩) <;> assumption
  | finish h1 h2 h3 h4 => apply MarkSplit.finish h1 h2 h3 h4 <;> assumption

/-- **What a split marking's step writes**: the counts of a list `N` of
objects, none or the one an iteration marks, each reserved, off `Q` and
the deletion list, unshared and encoded, with no `stale` slot (a
`MarkWrites` of `markMtRc`); the ledger gains their resets' corrections. -/
theorem MarkSplit.writes {Q : Nat → Prop} {s s' : GState} (h : MarkSplit A Q s s') :
    ∃ N, MarkSplit.Writes A Q s s' N := by
  cases h with
  | start _ _ _ _ _ _ hV hrd _ hL => exact ⟨[], .nil hV hrd hL⟩
  | finish _ _ _ _ hV hrd _ hL => exact ⟨[], .nil hV hrd hL⟩
  | step hi _ he hst hx hy hS hW _ hL => exact ⟨_, .iter (List.mem_of_getElem? hi) he hst hx hy hS hW hL⟩
  | fail hi _ he hst _ hx hy hS hW _ hL => exact ⟨_, .iter (List.mem_of_getElem? hi) he hst hx hy hS hW hL⟩

/-- A split marking's step adds no pending increment: its ledger gains
resets only (`markResetLedger`). -/
theorem MarkSplit.incPending_eq {Q : Nat → Prop} {s s' : GState} (h : MarkSplit A Q s s') (a : Nat) :
    s'.L.count (.incPending a) = s.L.count (.incPending a) := by
  obtain ⟨N, -, -, -, S, -, hL⟩ := h.writes
  rw [hL, List.count_append]
  suffices (markResetLedger s.V.heap S s.held s.L N).count (.incPending a) = 0 by omega
  refine List.count_eq_zero.mpr fun hm => ?_
  obtain ⟨c, -, hc⟩ := List.mem_filterMap.mp hm
  split at hc <;> simp at hc

theorem MarkSplit.held {Q : Nat → Prop} {s s' : GState} (h : MarkSplit A Q s s') : s'.held = s.held := by
  cases h with
  | start _ _ _ _ _ _ _ _ h => exact h
  | finish _ _ _ _ _ _ h => exact h
  | step _ _ _ _ _ _ _ _ h => exact h
  | fail _ _ _ _ _ _ _ _ _ h => exact h

theorem MarkSplit.kept {Q : Nat → Prop} {s s' : GState} (h : MarkSplit A Q s s') :
    s'.D = s.D ∧ s'.dels = s.dels ∧ s'.raw = s.raw ∧ s'.resv = s.resv := by
  cases h with
  | start _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 => exact ⟨h1, h2, h3, h4⟩
  | finish _ _ _ _ _ _ _ _ h1 h2 h3 h4 => exact ⟨h1, h2, h3, h4⟩
  | step _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 => exact ⟨h1, h2, h3, h4⟩
  | fail _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 => exact ⟨h1, h2, h3, h4⟩

/-- A split marking's step keeps the global invariant: an iteration's
count write with its reset's correction, as `GlobalInv.markMtInv` for
the one object. -/
theorem MarkSplit.Writes.inv {Q : Nat → Prop} {s s' : GState} {N : List Nat}
    (h : MarkSplit.Writes A Q s s' N) (hheld : s'.held = s.held) (hD : s'.D = s.D) (hinv : s.Inv) :
    s'.Inv := by
  obtain ⟨hnd, hN, ⟨hV, -, -⟩, S, hS', hL⟩ := h
  unfold GState.Inv; rw [hV, hheld, hD, hL]
  by_cases hN0 : N = []
  · subst hN0; rw [LeanHeap.markRc_nil]
    simp only [markResetLedger, List.filterMap_nil, List.append_nil]; exact hinv
  have hS := hS' hN0
  refine ⟨hinv.1.markRc_ledger hS (fun x hx => ?_) fun c hc hcD o n ho hn => ?_, hinv.2⟩
  · obtain ⟨htM, hsrc⟩ := markResetLedger_target hx
    obtain ⟨-, hD', -, ⟨o, ho, -⟩, -⟩ := hN _ htM
    exact ⟨htM, hD', by simp [LeanHeap.Live, ho], hsrc⟩
  · obtain ⟨-, -, -, ⟨o₀, h₀, hu, -⟩, -⟩ := hN c hc
    rw [ho] at h₀; cases h₀
    rw [ledgerAt_markResetLedger hnd]
    cases hres : markMtResets o.1.rc
    · obtain ⟨h1, h2⟩ := markMtRc_not_resets hu hres
      rw [(markMtRc_logical h1 h2).2.2.2] at hn
      simp only [ho, Option.any_some, hres, Bool.false_eq_true, and_false, ite_false]
      rw [hinv.1.count_eq hS ho hcD hn]; omega
    · rw [markMtRc_of_resets hres, rawCount_rcSticky] at hn
      cases hn
      simp only [ho, Option.any_some, hres, hc, and_self, ite_true, resetGap]
      omega

theorem MarkSplit.inv {Q : Nat → Prop} {s s' : GState} (h : MarkSplit A Q s s') (hinv : s.Inv) :
    s'.Inv :=
  let ⟨_, hw⟩ := h.writes
  hw.inv h.held h.kept.1 hinv

/-- A split marking's step's ledger, its corrections those of objects it
resets. -/
theorem MarkSplit.Writes.ledgerReset {Q : Nat → Prop} {s s' : GState} {N : List Nat}
    (h : MarkSplit.Writes A Q s s' N) :
    LedgerStep (fun c => c ∈ N ∧ (s.V.heap c).any (markMtResets ·.1.rc) = true) s.L s'.L
      s'.V.heap := by
  obtain ⟨-, -, -, S, -, hL⟩ := h
  rw [hL]; exact markResetLedger_ledgerStep

/-- A split marking's ledger is a `LedgerStep` adding corrections of the
objects it marks alone, and it records no skipped increment. -/
theorem MarkSplit.Writes.ledger {Q : Nat → Prop} {s s' : GState} {N : List Nat}
    (h : MarkSplit.Writes A Q s s' N) :
    LedgerStep (· ∈ N) s.L s'.L s'.V.heap ∧ SkipsUntracked s.L s'.L s'.V.heap := by
  obtain ⟨-, -, -, S, -, hL⟩ := h
  rw [hL]
  refine ⟨.inl ⟨_, rfl, fun x hx => ?_⟩, fun a o hlt _ => ?_⟩
  · obtain ⟨c, hc, -, -, rfl⟩ := markResetLedger_mem hx
    exact .inr (.inr ⟨c, _, rfl, hc⟩)
  · have h0 : (markResetLedger s.V.heap S s.held s.L N).count (.skippedInc a) = 0 :=
      List.count_eq_zero_of_not_mem fun hm => by
        obtain ⟨c, -, -, -, e⟩ := markResetLedger_mem hm; cases e
    rw [List.count_append, h0, Nat.add_zero] at hlt
    omega

/-- The objects an iteration has marked only grow. -/
theorem MarkStep.done_prefix {P : Int → Bool} {f : Int → Int} {s t : MarkWalk} (h : MarkStep P f s t) :
    s.done <+: t.done := by
  cases h with
  | skip => exact List.prefix_refl _
  | mark he hx ho hp =>
    rename_i x rest o
    rw [(MarkWalk.foldl_push _ _).2.1]; exact List.prefix_append _ _

/-- A record replaced by one that has marked at least as much keeps
what the markings marked. -/
theorem Marking.mem_done_set {l : List Marking} {i : Nat} {r r' : Marking} (hi : l[i]? = some r)
    (hd : ∀ x ∈ r.done, x ∈ r'.done) {x : Nat} (hx : ∃ q ∈ l, x ∈ q.done) :
    ∃ q ∈ l.set i r', x ∈ q.done := by
  obtain ⟨q, hq, hxq⟩ := hx
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hq
  by_cases e : j = i
  · subst e; rw [hi] at hj; cases hj
    have hlt : j < l.length := (List.getElem?_eq_some_iff.mp hi).1
    exact ⟨r', List.mem_of_getElem? (by rw [List.getElem?_set_self hlt]), hd x hxq⟩
  · exact ⟨q, List.mem_iff_getElem?.mpr ⟨j, by rw [List.getElem?_set_ne (Ne.symm e)]; exact hj⟩, hxq⟩

/-- The replacing record is a marking after the replacement. -/
theorem Marking.mem_set_self {l : List Marking} {i : Nat} {r r' : Marking} (hi : l[i]? = some r) :
    r' ∈ l.set i r' := by
  have hlt : i < l.length := (List.getElem?_eq_some_iff.mp hi).1
  exact List.mem_of_getElem? (by rw [List.getElem?_set_self hlt])

/-- A marking dropped from the list takes with it only its own marks. -/
theorem Marking.mem_done_eraseIdx {l : List Marking} {i : Nat} {r : Marking} (hi : l[i]? = some r)
    {x : Nat} (hx : ∃ q ∈ l, x ∈ q.done) : (∃ q ∈ l.eraseIdx i, x ∈ q.done) ∨ x ∈ r.done := by
  obtain ⟨q, hq, hxq⟩ := hx
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hq
  by_cases e : j = i
  · subst e; rw [hi] at hj; cases hj; exact .inr hxq
  · exact .inl ⟨q, List.mem_eraseIdx_iff_getElem?.mpr ⟨j, e, hj⟩, hxq⟩

/-- What a split marking's step marks: a step that publishes nothing
(a start, an iteration, a failure) keeps what the markings marked and
marks what it writes; a finish drops a marking whose worklist is empty,
writing nothing. -/
theorem MarkSplit.marked {Q : Nat → Prop} {s s' : GState} (h : MarkSplit A Q s s') :
    (∃ N, MarkSplit.Writes A Q s s' N ∧ (∀ x ∈ N, s'.Marked x) ∧ ∀ x, s.Marked x → s'.Marked x) ∨
    ∃ i r, s.marks[i]? = some r ∧ r.failed = false ∧ r.todo = [] ∧
      (∀ m ∈ r.done, ∃ o, s.V.heap m = some o ∧ ObjAt A s.rd m o ∧
        (∀ z, s.L.count (.stale m z) = 0) ∧ ∀ b ∈ o.2.refs, b ∈ r.done ∨
          ((∃ ob, s.V.heap b = some ob ∧ isUnshared ob.1.rc = false) ∧ b ∉ s.D ∧ ¬ s.Marked b)) ∧
      s'.V = s.V ∧ s'.rd = s.rd ∧ s'.L = s.L ∧ s'.marks = s.marks.eraseIdx i := by
  cases h with
  | @start w _ M _ _ _ _ _ _ _ _ hV hrd _ hL _ _ _ _ hmk =>
    refine .inl ⟨[], .nil hV hrd hL, fun _ h => (by cases h), fun x hx => ?_⟩
    obtain ⟨q, hq, hxq⟩ := hx
    exact ⟨q, by rw [hmk]; exact List.mem_append_left _ hq, hxq⟩
  | @finish i r hi hfl htd hfin hV hrd _ hL _ _ _ _ hmk =>
    exact .inr ⟨i, r, hi, hfl, htd, hfin, hV, hrd, hL, hmk⟩
  | @step i r t x rest S hi _ he hst hx hy hS hW _ hL _ _ _ _ hmk =>
    refine .inl ⟨_, .iter (List.mem_of_getElem? hi) he hst hx hy hS hW hL,
      fun y hyN => ⟨_, by rw [hmk]; exact Marking.mem_set_self hi, ?_⟩, fun y hy' => ?_⟩
    · exact List.mem_of_mem_drop hyN
    · unfold GState.Marked; rw [hmk]
      exact Marking.mem_done_set hi (fun z hz => hst.done_prefix.subset hz) hy'
  | @fail i r t x rest S _ hi _ he hst _ hx hy hS hW _ hL _ _ _ _ hmk =>
    refine .inl ⟨_, .iter (List.mem_of_getElem? hi) he hst hx hy hS hW hL,
      fun y hyN => ⟨_, by rw [hmk]; exact Marking.mem_set_self hi, ?_⟩, fun y hy' => ?_⟩
    · exact List.mem_of_mem_drop hyN
    · unfold GState.Marked; rw [hmk]
      exact Marking.mem_done_set hi (fun z hz => hst.done_prefix.subset hz) hy'

/-- What a record replaced by one extending its walk marks was marked
before or is among the walk's new marks. -/
theorem Marking.done_set_fwd {l : List Marking} {i : Nat} {r : Marking} {d : List Nat}
    {r' : Marking} (hi : l[i]? = some r) (hp : r.done <+: d) (hd : r'.done = d)
    {q : Marking} (hq : q ∈ l.set i r') {y : Nat} (hy : y ∈ q.done) :
    (∃ q ∈ l, y ∈ q.done) ∨ y ∈ d.drop r.done.length := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hq
  by_cases e : j = i
  · subst e
    have hlt : j < l.length := (List.getElem?_eq_some_iff.mp hi).1
    rw [List.getElem?_set_self hlt] at hj; cases hj
    rw [hd] at hy
    obtain ⟨u, rfl⟩ := hp
    rcases List.mem_append.mp hy with h | h
    · exact .inl ⟨r, List.mem_of_getElem? hi, h⟩
    · exact .inr (by simpa using h)
  · rw [List.getElem?_set_ne (Ne.symm e)] at hj
    exact .inl ⟨q, List.mem_of_getElem? hj, hy⟩

/-- `lean_mark_mt` never writes a persistent count. -/
theorem markMtRc_ne_zero {rc : Int} (hu : isUnshared rc = true) : markMtRc rc ≠ 0 := by
  unfold markMtRc
  split
  · decide
  · next h =>
    simp only [isUnshared, Bool.or_eq_true, decide_eq_true_eq] at hu
    have : ¬ rc < 0 := fun h' => h (.inl h')
    have : Layout.rcStuckSt < 0 := by decide
    omega

/-- What a split marking's step marks was marked before it or is what it
writes. -/
theorem MarkSplit.marked_fwd {Q : Nat → Prop} {s s' : GState} (h : MarkSplit A Q s s') :
    ∃ N, MarkSplit.Writes A Q s s' N ∧ ∀ x, s'.Marked x → s.Marked x ∨ x ∈ N := by
  cases h with
  | @start w _ M _ _ _ _ _ _ _ _ hV hrd _ hL _ _ _ _ hmk =>
    refine ⟨[], .nil hV hrd hL, fun x ⟨q, hq, hxq⟩ => .inl ⟨q, ?_, hxq⟩⟩
    rw [hmk] at hq
    rcases List.mem_append.mp hq with hq | hq
    · exact hq
    · rw [List.mem_singleton] at hq; subst hq; cases hxq
  | @finish i r hi hfl htd _ hV hrd _ hL _ _ _ _ hmk =>
    refine ⟨[], .nil hV hrd hL, fun x ⟨q, hq, hxq⟩ => .inl ⟨q, ?_, hxq⟩⟩
    rw [hmk] at hq; exact List.mem_of_mem_eraseIdx hq
  | @step i r t x rest S hi _ he hst hx hy hS hW _ hL _ _ _ _ hmk =>
    refine ⟨_, .iter (List.mem_of_getElem? hi) he hst hx hy hS hW hL, fun y ⟨q, hq, hyq⟩ => ?_⟩
    rw [hmk] at hq
    exact Marking.done_set_fwd hi hst.done_prefix rfl hq hyq
  | @fail i r t x rest S _ hi _ he hst _ hx hy hS hW _ hL _ _ _ _ hmk =>
    refine ⟨_, .iter (List.mem_of_getElem? hi) he hst hx hy hS hW hL, fun y ⟨q, hq, hyq⟩ => ?_⟩
    rw [hmk] at hq
    exact Marking.done_set_fwd hi hst.done_prefix rfl hq hyq

/-- A split marking's step writes counts alone. -/
theorem MarkSplit.Writes.body {Q : Nat → Prop} {s s' : GState} {N : List Nat}
    (h : MarkSplit.Writes A Q s s' N) {a : Nat} {o o' : Obj} (ho : s.V.heap a = some o)
    (ho' : s'.V.heap a = some o') : o'.2 = o.2 := by
  rw [h.2.2.1.1] at ho'
  obtain ⟨o₀, h₀, hb, -⟩ := LeanHeap.markRc_some ho'
  rw [ho] at h₀; cases h₀; exact hb

/-- A split marking's step changes the objects it marks alone. -/
theorem MarkSplit.Writes.heap_eq {Q : Nat → Prop} {s s' : GState} {N : List Nat}
    (h : MarkSplit.Writes A Q s s' N) {a : Nat} (ha : a ∉ N) : s'.V.heap a = s.V.heap a := by
  rw [h.2.2.1.1]; exact LeanHeap.markRc_of_not_mem ha

/-- A split marking's step leaves the objects of the set it checks as
they are: what it writes it marks, and what it marks is outside that
set (`MarkSplit.Writes`). So a walk is a `Rely` step on its own set by its
own premises, whatever the discipline says of reservations. -/
theorem MarkSplit.heap_eq_of {Q : Nat → Prop} {s s' : GState} (h : MarkSplit A Q s s') {a : Nat}
    (ha : Q a) : s'.V.heap a = s.V.heap a := by
  obtain ⟨N, hW⟩ := h.writes
  exact hW.heap_eq fun hN => (hW.2.1 a hN).1 ha



/-- **What a split marking's step leaves marked is shared by count**: an
object it marks now gets `markMtRc` of an unshared count, which is shared
(`isUnshared_markMtRc`); one marked before is shared, so not among those it
marks now, and kept. -/
theorem MarkSplit.markedShared {Q : Nat → Prop} {s s' : GState} (h : MarkSplit A Q s s')
    (hm : ∀ x, s.Marked x → ∃ o, s.V.heap x = some o ∧ isUnshared o.1.rc = false) :
    ∀ x, s'.Marked x → ∃ o, s'.V.heap x = some o ∧ isUnshared o.1.rc = false := by
  obtain ⟨N, hW, hb⟩ := h.marked_fwd
  intro x hx
  rcases hb x hx with hx | hx
  · obtain ⟨o, ho, hu⟩ := hm x hx
    have hxN : x ∉ N := fun hN => by
      obtain ⟨o', ho', hu', -⟩ := (hW.2.1 x hN).2.2.2.1
      rw [ho] at ho'; cases ho'; rw [hu] at hu'; cases hu'
    rw [hW.heap_eq hxN]; exact ⟨o, ho, hu⟩
  · obtain ⟨o, ho, hu, -⟩ := (hW.2.1 x hx).2.2.2.1
    exact ⟨_, by rw [hW.2.2.1.1]; exact LeanHeap.markRc_of_mem hx ho, isUnshared_markMtRc hu⟩

/-- An owning edge is to an allocated object off the deletion list. -/
theorem GlobalCount.owning_live {H : LeanHeap} {held : Nat → Nat} {L : List InFlight} {D : List Nat}
    (hG : GlobalCount H held L D) {y x : Nat} {o : Obj} (ho : H y = some o)
    (hlt : L.count (.stale y x) < o.2.refs.count x) : (H x).isSome ∧ x ∉ D := by
  refine ⟨?_, fun hxD => ?_⟩
  · cases hx : H x with
    | none => have := (hG.unref (.inr hx)).2.2 y o ho; omega
    | some _ => rfl
  · have := (hG.unref (.inl hxD)).2.2 y o ho; omega

/-! ## Deletions in progress -/

/-- Replacing a list's `i`-th element `r` by `x` replaces `f r` by `f x`
in its `flatMap`, up to order. -/
theorem flatMap_set_perm {α : Type} (f : α → List Nat) : ∀ (l : List α) (i : Nat) {r : α},
    l[i]? = some r → ∀ x, ((l.set i x).flatMap f ++ f r).Perm (l.flatMap f ++ f x)
  | [], _, _, h, _ => by simp at h
  | _ :: t, 0, _, e, x => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at e; subst e
    rw [List.perm_iff_count]; intro a
    simp only [List.set_cons_zero, List.flatMap_cons, List.count_append]; omega
  | _ :: t, i + 1, _, e, x => by
    simp only [List.getElem?_cons_succ] at e
    simp only [List.set_cons_succ, List.flatMap_cons, List.append_assoc]
    exact (flatMap_set_perm f t i e x).append_left _

/-- Erasing a list's `i`-th element `r` erases `f r` from its `flatMap`,
up to order. -/
theorem flatMap_eraseIdx_perm {α : Type} (f : α → List Nat) : ∀ (l : List α) (i : Nat) {r : α},
    l[i]? = some r → ((l.eraseIdx i).flatMap f ++ f r).Perm (l.flatMap f)
  | [], _, _, h => by simp at h
  | _ :: t, 0, _, e => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at e; subst e
    simp only [List.eraseIdx_cons_zero, List.flatMap_cons]; exact List.perm_append_comm
  | _ :: t, i + 1, _, e => by
    simp only [List.getElem?_cons_succ] at e
    simp only [List.eraseIdx_cons_succ, List.flatMap_cons, List.append_assoc]
    exact (flatMap_eraseIdx_perm f t i e).append_left _

/-- Each image in a duplicate-free `flatMap` is duplicate-free. -/
theorem flatMap_nodup_mem {α : Type} (f : α → List Nat) : ∀ (l : List α) {r : α},
    (l.flatMap f).Nodup → r ∈ l → (f r).Nodup
  | [], _, _, h => by simp at h
  | _ :: t, _, hn, hm => by
    rw [List.flatMap_cons, List.nodup_append] at hn
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hn.1
    · exact flatMap_nodup_mem f t hn.2.1 hm

/-- The images of two indices in a duplicate-free `flatMap` are disjoint. -/
theorem flatMap_nodup_disj {α : Type} (f : α → List Nat) : ∀ (l : List α) {i j : Nat} {r r' : α},
    (l.flatMap f).Nodup → l[i]? = some r → l[j]? = some r' → i ≠ j → ∀ x ∈ f r, x ∉ f r'
  | [], _, _, _, _, _, h, _, _, _, _ => by simp at h
  | _ :: t, 0, 0, _, _, _, _, _, hij, _, _ => absurd rfl hij
  | _ :: t, 0, j + 1, _, r', hn, e, e', _, x, hx => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at e; subst e
    simp only [List.getElem?_cons_succ] at e'
    rw [List.flatMap_cons, List.nodup_append] at hn
    exact fun hx' => hn.2.2 x hx x (List.mem_flatMap.mpr ⟨r', List.mem_of_getElem? e', hx'⟩) rfl
  | _ :: t, i + 1, 0, r, _, hn, e, e', _, x, hx => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at e'; subst e'
    simp only [List.getElem?_cons_succ] at e
    rw [List.flatMap_cons, List.nodup_append] at hn
    exact fun hx' => hn.2.2 x hx' x (List.mem_flatMap.mpr ⟨r, List.mem_of_getElem? e, hx⟩) rfl
  | _ :: t, i + 1, j + 1, _, _, hn, e, e', hij, x, hx => by
    simp only [List.getElem?_cons_succ] at e e'
    rw [List.flatMap_cons, List.nodup_append] at hn
    exact flatMap_nodup_disj f t hn.2.1 e e' (by omega) x hx

/-- A member of a list with its `i`-th element replaced by `x` is `x` or
another index's element. -/
theorem mem_set_cases {α : Type} {l : List α} {i : Nat} {x r : α} (h : r ∈ l.set i x) :
    r = x ∨ ∃ j, j ≠ i ∧ l[j]? = some r := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp h
  rw [List.getElem?_set] at hj
  by_cases e : i = j
  · simp only [e, ite_true] at hj; split at hj
    · exact .inl (Option.some.inj hj).symm
    · cases hj
  · simp only [e, ite_false] at hj; exact .inr ⟨j, Ne.symm e, hj⟩


/-- What is reserved after a split marking's step was reserved before
it, or is reserved by the marking it starts: allocated, none of `Q`, off
the deletion list, the heap unchanged. -/
theorem MarkSplit.reserved_back {Q : Nat → Prop} {s s' : GState} (h : MarkSplit A Q s s') {x : Nat}
    (hx : s'.Reserved x) :
    s.Reserved x ∨ ((s.V.heap x).isSome ∧ ¬ Q x ∧ x ∉ s.D ∧ s'.V = s.V) := by
  obtain ⟨q, hq, hxq⟩ := hx
  cases h with
  | @start w _ M _ _ _ _ _ hM _ hres hV _ _ _ _ _ _ _ hmk =>
    rw [hmk] at hq
    rcases List.mem_append.mp hq with hq | hq
    · exact .inl ⟨q, hq, hxq⟩
    · rw [List.mem_singleton] at hq; subst hq
      obtain ⟨o, ho, -⟩ := (hM.sound x hxq).live
      exact .inr ⟨by rw [ho]; rfl, (hres x hxq).1, (hres x hxq).2.1, hV⟩
  | step hi _ _ _ _ _ _ _ _ _ _ _ _ _ hmk =>
    rw [hmk] at hq
    rcases mem_set_cases hq with rfl | ⟨j, -, hj⟩
    · exact .inl ⟨_, List.mem_of_getElem? hi, hxq⟩
    · exact .inl ⟨q, List.mem_of_getElem? hj, hxq⟩
  | fail hi _ _ _ _ _ _ _ _ _ _ _ _ _ _ hmk =>
    rw [hmk] at hq
    rcases mem_set_cases hq with rfl | ⟨j, -, hj⟩
    · exact .inl ⟨_, List.mem_of_getElem? hi, hxq⟩
    · exact .inl ⟨q, List.mem_of_getElem? hj, hxq⟩
  | finish _ _ _ _ _ _ _ _ _ _ _ _ hmk =>
    rw [hmk] at hq
    exact .inl ⟨q, List.mem_of_mem_eraseIdx hq, hxq⟩

/-- A split marking's step keeps what is allocated allocated: it rewrites
counts, or nothing. -/
theorem MarkSplit.isSome {Q : Nat → Prop} {s s' : GState} (h : MarkSplit A Q s s') {x : Nat}
    (hx : (s.V.heap x).isSome) : (s'.V.heap x).isSome := by
  obtain ⟨N, hW⟩ := h.writes
  cases ho : s.V.heap x with
  | none => rw [ho] at hx; cases hx
  | some o => simp only [hW.2.2.1.1, LeanHeap.markRc]; split <;> simp [ho]

/-- A split marking's step keeps the reservations disjoint, each without
duplicates: the marking it starts reserves what no other does, and its
other steps keep or drop a marking's reservation. -/
theorem MarkSplit.disjoint {Q : Nat → Prop} {s s' : GState} (h : MarkSplit A Q s s')
    (hn : (s.marks.flatMap Marking.res).Nodup) : (s'.marks.flatMap Marking.res).Nodup := by
  have hset : ∀ {i : Nat} {r r' : Marking}, s.marks[i]? = some r → r'.res = r.res →
      ((s.marks.set i r').flatMap Marking.res).Nodup := fun {i r r'} hi e => by
    have hp := flatMap_set_perm Marking.res s.marks i hi r'
    rw [List.nodup_iff_count] at hn ⊢
    intro a
    have := hp.count_eq a
    rw [List.count_append, List.count_append, e] at this
    have := hn a; omega
  cases h with
  | @start w _ M _ _ _ _ _ hM _ hres _ _ _ _ _ _ _ _ hmk =>
    rw [hmk, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.nodup_append]
    refine ⟨hn, hM.nodup, fun a ha b hb e => ?_⟩
    subst e
    obtain ⟨q, hq, haq⟩ := List.mem_flatMap.mp ha
    exact (hres a hb).2.2.1 ⟨q, hq, haq⟩
  | step hi _ _ _ _ _ _ _ _ _ _ _ _ _ hmk => rw [hmk]; exact hset hi rfl
  | fail hi _ _ _ _ _ _ _ _ _ _ _ _ _ _ hmk => rw [hmk]; exact hset hi rfl
  | finish hi _ _ _ _ _ _ _ _ _ _ _ hmk =>
    rw [hmk]
    exact ((flatMap_eraseIdx_perm Marking.res s.marks _ hi).nodup_iff.mpr hn).sublist
      (List.sublist_append_left _ _)

/-- A split marking's step keeps each marking's marked objects among
those it reserves: what an iteration marks it reserves (`MarkSplit.step`). -/
theorem MarkSplit.marked_res {Q : Nat → Prop} {s s' : GState} (h : MarkSplit A Q s s')
    (hm : ∀ r ∈ s.marks, r.failed = false → ∀ x ∈ r.done, x ∈ r.res) :
    ∀ r ∈ s'.marks, r.failed = false → ∀ x ∈ r.done, x ∈ r.res := by
  have hset : ∀ {i : Nat} {r : Marking} {t : MarkWalk}, s.marks[i]? = some r → r.failed = false →
      MarkStep isUnshared markMtRc (r.walk s.V.heap) t →
      (∀ y ∈ t.done.drop r.done.length, y ∈ r.res) → ∀ {r' : Marking}, r'.res = r.res →
      r'.done = t.done → ∀ q ∈ s.marks.set i r', q.failed = false → ∀ x ∈ q.done, x ∈ q.res :=
    fun {i r t} hi hfl hst hN {r'} hres hdone q hq hqf x hx => by
      rcases mem_set_cases hq with rfl | ⟨j, -, hj⟩
      · rw [hres]
        obtain ⟨u, hu⟩ := hst.done_prefix
        rw [hdone, ← hu] at hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hm r (List.mem_of_getElem? hi) hfl x hx
        · refine hN x ?_
          change x ∈ t.done.drop (r.walk s.V.heap).done.length
          rw [← hu, List.drop_left]; exact hx
      · exact hm q (List.mem_of_getElem? hj) hqf x hx
  cases h with
  | start _ _ _ _ _ _ _ _ _ _ _ _ _ _ hmk =>
    intro q hq hqf x hx
    rw [hmk] at hq
    rcases List.mem_append.mp hq with hq | hq
    · exact hm q hq hqf x hx
    · rw [List.mem_singleton] at hq; subst hq; cases hx
  | step hi hfl _ hst _ hN _ _ _ _ _ _ _ _ hmk =>
    rw [hmk]; exact hset hi hfl hst (fun y hy => (hN y hy).1) rfl rfl
  | fail hi _ _ _ _ _ _ _ _ _ _ _ _ _ _ hmk =>
    intro q hq hqf x hx
    rw [hmk] at hq
    rcases mem_set_cases hq with rfl | ⟨j, -, hj⟩
    · cases hqf
    · exact hm q (List.mem_of_getElem? hj) hqf x hx
  | finish _ _ _ _ _ _ _ _ _ _ _ _ hmk =>
    intro q hq hqf x hx
    rw [hmk] at hq
    exact hm q (List.mem_of_mem_eraseIdx hq) hqf x hx

/-- What a duplicate-free family of reservations reserves in its `i`-th
marking no other marking reserves. -/
theorem Marking.not_reserved_eraseIdx {l : List Marking} {i : Nat} {r : Marking}
    (hn : (l.flatMap Marking.res).Nodup) (hi : l[i]? = some r) {x : Nat} (hx : x ∈ r.res) :
    ¬ ∃ q ∈ l.eraseIdx i, x ∈ q.res := by
  rintro ⟨q, hq, hxq⟩
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hq
  rw [List.getElem?_eraseIdx] at hj
  split at hj
  · exact flatMap_nodup_disj Marking.res l hn hi hj (by omega) x hx hxq
  · exact flatMap_nodup_disj Marking.res l hn hi hj (by omega) x hx hxq

/-- The kinds the deletion loop frees without running other code: all
but tasks (`deactivate_task`, the task manager's), promises and
external objects (their class's finalizer), which are no step here. -/
def DelKind (b : ObjBody) : Prop :=
  ∀ size fs, b ≠ .sealed .task size fs ∧ b ≠ .sealed .external size fs

/-- Where a body's slots start: a constructor's object fields, an
array's elements, a closure's fixed arguments, an opaque object's
slots. -/
def slotBase (a : Nat) : ObjBody → Nat
  | .ctor .. => a + Layout.ctorObjsOff
  | .array .. => a + Layout.arrayDataOff
  | .closure .. => a + Layout.closureObjsOff
  | _ => a + 8

/-- The slots of a body the deletion loop drops, as (address, word), in
the order it drops them (`delRefs`): the fields that are references
(`ObjBody.refs`'s filter: not a boxed scalar, and for a thunk's and a
ref's optional slots not null), a thunk's `m_closure` before its
`m_value`. -/
def delSlots (a : Nat) (b : ObjBody) : List (Nat × Nat) :=
  let pick (keep : Nat → Bool) : List (Nat × Nat) :=
    (b.fields.zipIdx.filter fun q => keep q.1).map fun q => (slotBase a b + 8 * q.2, q.1)
  match b with
  | .sealed .thunk .. => (pick fun w => !decide (IsScalar w) && w != 0).reverse
  | .sealed .ref .. => pick fun w => !decide (IsScalar w) && w != 0
  | _ => pick fun w => !decide (IsScalar w)

/-- What `lean_del_core` reads of an object when it starts on it
(object.cpp:433-444, 386-410): its tag (`lean_ptr_tag`, the header's top
byte), and the loop's bound: a constructor's `m_other`
(`lean_ctor_num_objs`), an array's `m_size`, a closure's
`m_num_fixed`. -/
def DelHead (rd : ByteReader) (a : Nat) : Obj → Prop
  | (h, .ctor ..) => BytesAt rd (a + Layout.offOther) [UInt8.ofNat h.other, UInt8.ofNat h.tag]
  | (h, .array _ elems) =>
    BytesAt rd (a + Layout.offTag) [UInt8.ofNat h.tag] ∧ WordAt rd (a + Layout.offSize) elems.length
  | (h, .closure _ _ fixed) =>
    BytesAt rd (a + Layout.offTag) [UInt8.ofNat h.tag] ∧
      BytesAt rd (a + Layout.offNumFixed) (leBytes 2 fixed.length)
  | (h, _) => BytesAt rd (a + Layout.offTag) [UInt8.ofNat h.tag]

/-- What the free at the end of `lean_del_core` reads (the byte sizes of
lean.h's `lean_array_byte_size`, `lean_sarray_byte_size`,
`lean_string_byte_size`, `lean_closure_byte_size`; a constructor's,
thunk's or ref's `lean_free_small_object` reads nothing): an array's,
a string's `m_capacity`, a scalar array's element size (`m_other`) and
`m_capacity`, a closure's `m_num_fixed`. -/
def DelSizeAt (rd : ByteReader) (a : Nat) : Obj → Prop
  | (_, .array cap _) => WordAt rd (a + Layout.offCapacity) cap
  | (h, .sarray cap _) =>
    BytesAt rd (a + Layout.offOther) [UInt8.ofNat h.other] ∧ WordAt rd (a + Layout.offCapacity) cap
  | (_, .string cap _ _) => WordAt rd (a + Layout.offCapacity) cap
  | (_, .closure _ _ fixed) => BytesAt rd (a + Layout.offNumFixed) (leBytes 2 fixed.length)
  | _ => True

/-- What the deletion loop reads of the object it is deleting, `k` of
its references dropped, to drop the next: the object well formed with
its ghost body (`Obj.WF`: the tag selects the kind, and a constructor's
`m_other` is its number of object fields, so the loop's dispatch and
bound are the ghost body's); at the first, what `lean_del_core` reads
on starting (`DelHead`); and the next slot's word (`delSlots`). The
count and `m_cs_sz` words are not read (the worklist has overwritten
them), nor a slot already dropped. The slots the loop skips (boxed
scalars, null optional slots) are not asked: they change nothing, and
their bytes agreeing with the ghost body is the byte frame deferred
with the atomic model. -/
def DelScanRead (rd : ByteReader) (a : Nat) (o : Obj) (k : Nat) : Prop :=
  o.WF ∧ (k = 0 → DelHead rd a o) ∧ ∀ x w, (delSlots a o.2)[k]? = some (x, w) → WordAt rd x w

/-- What the deletion loop reads of the object it is deleting to free
it, `k` of its references dropped (all of them): the object well
formed; at the first (an object with no references), what
`lean_del_core` reads on starting (`DelHead`); and the size the free
reads (`DelSizeAt`). -/
def DelFreeRead (rd : ByteReader) (a : Nat) (o : Obj) (k : Nat) : Prop :=
  o.WF ∧ (k = 0 → DelHead rd a o) ∧ DelSizeAt rd a o

/-- The link `get_next` decodes from a queued object (object.cpp:287-296:
it loads the header word and clears its top two bytes): the low six
bytes, the next object of the worklist or null. -/
def LinkAt (rd : ByteReader) (a n : Nat) : Prop := BytesAt rd a (leBytes 6 n)

theorem BytesAt.writesBelow {rd rd' : ByteReader} {p a n : Nat} {bs : List UInt8}
    (h : BytesAt rd p bs) (hw : WritesOnly rd rd' a n) (hp : a + n ≤ p) : BytesAt rd' p bs :=
  fun i hi => by rw [hw _ (.inr (by omega))]; exact h i hi

theorem BytesAt.prefix {rd : ByteReader} {a : Nat} {bs cs : List UInt8} (h : BytesAt rd a (bs ++ cs)) :
    BytesAt rd a bs := fun i hi => by
  have := h i (by simp; omega)
  rw [this, List.getElem_append_left hi]

theorem BytesAt.drop1 {rd : ByteReader} {a : Nat} {b : UInt8} {bs : List UInt8}
    (h : BytesAt rd a (b :: bs)) : BytesAt rd (a + 1) bs := fun i hi => by
  have := h (i + 1) (by simp; omega)
  rw [show a + 1 + i = a + (i + 1) by omega, this]; rfl

/-- The header's top two bytes, `m_other` and the tag, of an encoded header. -/
theorem ObjAt.topBytes {rd : ByteReader} {a : Nat} {o : Obj} (h : ObjAt A rd a o) :
    BytesAt rd (a + Layout.offOther) [UInt8.ofNat o.1.other, UInt8.ofNat o.1.tag] := by
  intro i hi
  have hi' : i < 2 := by simpa using hi
  obtain ⟨hlen, -, -, hO, hT⟩ := hdrBytes_offsets o.1
  have := h.2.2.1 (6 + i) (by rw [hlen]; simp only [Layout.hdrSize]; omega)
  simp only [Layout.offOther]
  rw [← Nat.add_assoc] at this
  rw [this]
  match i, hi' with
  | 0, _ =>
    simp only [Layout.offOther, List.getElem?_eq_some_iff] at hO
    obtain ⟨_, e⟩ := hO; simp [e]
  | 1, _ =>
    simp only [Layout.offTag, List.getElem?_eq_some_iff] at hT
    obtain ⟨_, e⟩ := hT; simp [e]

theorem ObjAt.tagByte {rd : ByteReader} {a : Nat} {o : Obj} (h : ObjAt A rd a o) :
    BytesAt rd (a + Layout.offTag) [UInt8.ofNat o.1.tag] := by
  have := h.topBytes.drop1
  simpa [Layout.offOther, Layout.offTag] using this

/-- An encoded object holds what `lean_del_core` reads on starting. -/
theorem ObjAt.delHead {rd : ByteReader} {a : Nat} {o : Obj} (h : ObjAt A rd a o) :
    DelHead rd a o := by
  have ht := h.tagByte
  have hb := h.2.2.2
  obtain ⟨hd, b⟩ := o
  cases b with
  | ctor => exact h.topBytes
  | array => exact ⟨ht, hb.1⟩
  | closure => exact ⟨ht, hb.2.2.1⟩
  | sarray => exact ht
  | string => exact ht
  | sealed => exact ht

/-- An encoded object holds the size its free reads. -/
theorem ObjAt.delSize {rd : ByteReader} {a : Nat} {o : Obj} (h : ObjAt A rd a o) :
    DelSizeAt rd a o := by
  have hb := h.2.2.2
  obtain ⟨hd, b⟩ := o
  cases b with
  | ctor => trivial
  | array => exact hb.2.1
  | sarray => exact ⟨BytesAt.prefix (bs := [_]) h.topBytes, hb.2.1⟩
  | string => exact hb.2.1
  | closure => exact hb.2.2.1
  | sealed => trivial

/-- A slot the deletion loop drops is one of the body's fields. -/
theorem delSlots_mem {a : Nat} {b : ObjBody} {x w : Nat} (h : (x, w) ∈ delSlots a b) :
    ∃ i, b.fields[i]? = some w ∧ x = slotBase a b + 8 * i := by
  have key : ∀ (keep : Nat × Nat → Bool), (x, w) ∈ (b.fields.zipIdx.filter keep).map
      (fun q => (slotBase a b + 8 * q.2, q.1)) →
      ∃ i, b.fields[i]? = some w ∧ x = slotBase a b + 8 * i := fun keep hm => by
    obtain ⟨⟨w', i⟩, hq, he⟩ := List.mem_map.mp hm
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨i, List.mem_zipIdx_iff_getElem?.mp (List.mem_filter.mp hq).1, rfl⟩
  unfold delSlots at h
  split at h <;> (dsimp only at h; first | exact key _ (List.mem_reverse.mp h) | exact key _ h)

/-- An encoded body holds the words of the slots the deletion loop drops. -/
theorem BodyAt.delSlot {rd : ByteReader} {a : Nat} {o : Obj} (h : BodyAt rd a o) {x w : Nat}
    (hm : (x, w) ∈ delSlots a o.2) : WordAt rd x w := by
  obtain ⟨i, hi, rfl⟩ := delSlots_mem hm
  obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hi
  have hws : WordsAt rd (slotBase a o.2) o.2.fields := by
    obtain ⟨hd, b⟩ := o
    cases b with
    | ctor => exact h.1
    | array => exact h.2.2
    | closure => exact h.2.2.2
    | sarray => simp [ObjBody.fields] at hlt
    | string => simp [ObjBody.fields] at hlt
    | sealed k _ _ => cases k <;> first | exact h | exact h.1 | exact h.elim
  exact hws.get hlt

/-- An encoded object is what the deletion loop reads of it, to drop
its next reference. -/
theorem ObjAt.delScanRead {rd : ByteReader} {a : Nat} {o : Obj} (h : ObjAt A rd a o) (k : Nat) :
    DelScanRead rd a o k :=
  ⟨h.2.1, fun _ => h.delHead, fun _ _ hk => h.2.2.2.delSlot (List.mem_of_getElem? hk)⟩

/-- An encoded object is what the deletion loop reads of it, to free it. -/
theorem ObjAt.delFreeRead {rd : ByteReader} {a : Nat} {o : Obj} (h : ObjAt A rd a o) (k : Nat) :
    DelFreeRead rd a o k :=
  ⟨h.2.1, fun _ => h.delHead, h.delSize⟩

/-- The worklist's link write (`set_next`: it rewrites the header word
keeping its top two bytes, so with a packable link only the low six
bytes change) keeps what the free reads. -/
theorem DelFreeRead.link {rd rd' : ByteReader} {a : Nat} {o : Obj} {k : Nat}
    (h : DelFreeRead rd a o k) (hw : WritesOnly rd rd' a 6) : DelFreeRead rd' a o k := by
  refine ⟨h.1, fun hk => ?_, ?_⟩
  · have hh := h.2.1 hk
    obtain ⟨hd, b⟩ := o
    cases b with
    | ctor => exact BytesAt.writesBelow hh hw (by simp only [Layout.offOther]; omega)
    | array =>
      exact ⟨hh.1.writesBelow hw (by simp only [Layout.offTag]; omega),
        hh.2.writesBelow hw (by simp only [Layout.offSize]; omega)⟩
    | closure =>
      exact ⟨hh.1.writesBelow hw (by simp only [Layout.offTag]; omega),
        hh.2.writesBelow hw (by simp only [Layout.offNumFixed]; omega)⟩
    | sarray => exact BytesAt.writesBelow hh hw (by simp only [Layout.offTag]; omega)
    | string => exact BytesAt.writesBelow hh hw (by simp only [Layout.offTag]; omega)
    | sealed => exact BytesAt.writesBelow hh hw (by simp only [Layout.offTag]; omega)
  · have hs := h.2.2
    obtain ⟨hd, b⟩ := o
    cases b with
    | ctor => trivial
    | array => exact BytesAt.writesBelow hs hw (by simp only [Layout.offCapacity]; omega)
    | sarray =>
      exact ⟨hs.1.writesBelow hw (by simp only [Layout.offOther]; omega),
        hs.2.writesBelow hw (by simp only [Layout.offCapacity]; omega)⟩
    | string => exact BytesAt.writesBelow hs hw (by simp only [Layout.offCapacity]; omega)
    | closure => exact BytesAt.writesBelow hs hw (by simp only [Layout.offNumFixed]; omega)
    | sealed => trivial

/-- One step of another thread's deletion in progress (the loop of
`lean_dec_ref_cold`, object.cpp:469-484, over `lean_del_core`), the
thread's `i`-th deletion `s.dels[i]` where one is running, consuming
`c` of the thread's references. Each is a whole runtime step under the
coarse RC contract (the sticky check and the count update of a drop are
one step; the atomic interleaving of a multi-threaded drop's check and
its add is `RelyRC.lean`'s, not this):
- `start`: the thread's drop of its last reference to `a` (the only one
  any thread holds, every other ledger entry about it a `stale` edge, a
  raw count of 1: a single-threaded 1, which the cold path does not
  write, or a multi-threaded `-1`, which its atomic add takes to 0):
  `a` joins the objects being deleted, with a new deletion whose
  active object is `a`, none of its references dropped. `a` has no
  `stale` slot: the loop drops every slot of what it deletes, so a slot
  whose ownership is elsewhere is not in a graph being deleted. The
  count's word is the only one written;
- `scanLive`, `scanFinal`: the drop (`dec`, object.cpp:340-353) of the
  active object's next reference `w` (`delRefs`, in the loop's order),
  whose edge becomes `stale` (it stays in the object until it is
  freed). The loop reads, on starting on the object, its tag and
  bound, then each slot's word (`DelScanRead`), and `w`'s count. A drop that leaves `w` alive is
  `lean_dec_ref`'s (`DecRefLive`: only the count word written; at a
  sticky or frozen count nothing, a `skippedDrop` entry). A drop that
  exhausts `w` (a single-threaded 1, not written, or a multi-threaded
  `-1`, written 0; `decRef` none), its last reference, with no other
  held and every other entry about it `stale`, pushes `w` on the
  worklist (`push_back`: `set_next` rewrites its header word with the
  old head or null in the low six bytes, `LinkAt`, keeping the top two,
  its tag and `m_other`, which it reads, so they are readable; the old
  head must fit, `Packable`; the new
  head, `w`, is the loop's own pointer, and is not stored), and `w`
  joins the objects being deleted; it has no `stale` slot either;
- `free`: once the active object's references are all dropped, its
  free (`lean_free_small_object` or `lean_dealloc` by kind, object.cpp
  269-284: `FreeObject`, the block allocated with the size the free
  derives from the body, `AllocBacked`; it reads the size,
  `DelFreeRead`), its `stale` entries going with it; no object is
  active until the next pop;
- `pop`: `pop_back` (object.cpp:334-338) of the worklist's head, read
  through its link (`get_next` loads the whole header word, its top two
  bytes readable, and clears them), as the active object, none of its
  references dropped;
- `finish`: the loop returns on an empty worklist, and the deletion ends.
Nothing else changes: the ghost header of an object being deleted is
not read (`GlobalCount`), so only its bytes record the writes. -/
inductive DelStep (A : AddrProfile) : (Nat → Nat) → GState → GState → Prop
  | start {s s' : GState} {a : Nat} {o : Obj} :
      s.V.heap a = some o → a ∉ s.D → DelKind o.2 → rawCount o.1.rc = some 1 → s.held a = 1 →
      (∀ x ∈ s.L, x.target = a → x.src.isSome) → (∀ x, s.L.count (.stale a x) = 0) →
      CountWordAt A s.V s.rd a → AllocBacked s.V a o → s'.V = s.V → WritesOnly s.rd s'.rd a 4 →
      (o.1.rc ≠ 1 → BytesAt s'.rd a (rcBytes 0)) → (o.1.rc = 1 → s'.rd = s.rd) →
      s'.held = (fun q => s.held q - single a q) → s'.L = s.L → s'.D = a :: s.D →
      s'.dels = ⟨some (a, 0), []⟩ :: s.dels → DelStep A (single a) s s'
  | scanLive {s s' : GState} {i a k w : Nat} {r : DelRun} {o ow : Obj} {rc' : Int} :
      s.dels[i]? = some r → r.active = some (a, k) → s.V.heap a = some o →
      (delRefs o.2)[k]? = some w → DelScanRead s.rd a o k → s.V.heap w = some ow →
      CountWordAt A s.V s.rd w → decRef ow.1.rc = some rc' →
      RcUpdate (fun _ => rc') w s.V s.rd s'.V s'.rd → s'.held = s.held → s'.D = s.D →
      s'.L = s.L ++ (if (rawCount ow.1.rc).isSome ∧ rc' = ow.1.rc then [.skippedDrop w] else []) ++
        [.stale a w] →
      s'.dels = s.dels.set i ⟨some (a, k + 1), r.todo⟩ → DelStep A (fun _ => 0) s s'
  | scanFinal {s s' : GState} {i a k w : Nat} {r : DelRun} {o ow : Obj} :
      s.dels[i]? = some r → r.active = some (a, k) → s.V.heap a = some o →
      (delRefs o.2)[k]? = some w → DelScanRead s.rd a o k → s.V.heap w = some ow →
      CountWordAt A s.V s.rd w → decRef ow.1.rc = none → s.held w = 0 →
      (∀ x ∈ s.L, x.target = w → x.src.isSome) → (∀ x, s.L.count (.stale w x) = 0) →
      DelKind ow.2 → AllocBacked s.V w ow → Packable (r.todo.head?.getD 0) → s'.V = s.V →
      WritesOnly s.rd s'.rd w 6 →
      LinkAt s'.rd w (r.todo.head?.getD 0) → s'.held = s.held → s'.D = w :: s.D →
      s'.L = s.L ++ [.stale a w] → s'.dels = s.dels.set i ⟨some (a, k + 1), w :: r.todo⟩ →
      (∀ j < 2, (s.rd (w + Layout.offOther + j)).isSome) → DelStep A (fun _ => 0) s s'
  | free {s s' : GState} {i a k : Nat} {r : DelRun} {o : Obj} :
      s.dels[i]? = some r → r.active = some (a, k) → s.V.heap a = some o →
      k = (delRefs o.2).length → DelFreeRead s.rd a o k → AllocBacked s.V a o →
      FreeObject a s.V s.rd (.ok (s'.V, s'.rd)) → s'.held = s.held → s'.D = s.D.erase a →
      s'.L = s.L.filter (fun x => x.src ≠ some a) → s'.dels = s.dels.set i ⟨none, r.todo⟩ →
      DelStep A (fun _ => 0) s s'
  | pop {s s' : GState} {i t : Nat} {r : DelRun} {rest : List Nat} :
      s.dels[i]? = some r → r.active = none → r.todo = t :: rest →
      LinkAt s.rd t (rest.head?.getD 0) → s'.V = s.V → s'.rd = s.rd → s'.held = s.held →
      s'.L = s.L → s'.D = s.D → s'.dels = s.dels.set i ⟨some (t, 0), rest⟩ →
      (∀ j < 2, (s.rd (t + Layout.offOther + j)).isSome) → DelStep A (fun _ => 0) s s'
  | finish {s s' : GState} {i : Nat} :
      s.dels[i]? = some ⟨none, []⟩ → s'.V = s.V → s'.rd = s.rd → s'.held = s.held →
      s'.L = s.L → s'.D = s.D → s'.dels = s.dels.eraseIdx i → DelStep A (fun _ => 0) s s'


/-- The deletion loop drops each reference of a body once: its order
(`delRefs`) has the body's references. -/
theorem delRefs_count (b : ObjBody) (x : Nat) : (delRefs b).count x = b.refs.count x := by
  unfold delRefs; split <;> simp

/-- A drop frees its object (`decRef` none) at a single-threaded 1 or
a multi-threaded `-1`. -/
theorem decRef_eq_none {rc : Int} (h : decRef rc = none) : rc = 1 ∨ rc = -1 := by
  unfold decRef decRefCold at h
  by_cases h1 : 1 < rc
  · simp [h1] at h
  by_cases h0 : rc = 0
  · simp [h0] at h
  by_cases e1 : rc = 1
  · exact .inl e1
  by_cases hs : 0 ≤ rc ∨ rc ≤ Layout.rcStickyDrop
  · simp [h1, h0, e1, hs] at h
  by_cases e2 : rc = -1
  · exact .inr e2
  · simp [h1, h0, e1, hs, e2] at h

theorem count_take_succ {l : List Nat} {k w : Nat} (h : l[k]? = some w) (x : Nat) :
    (l.take (k + 1)).count x = (l.take k).count x + if w = x then 1 else 0 := by
  rw [List.take_add_one, h, List.count_append]
  simp [List.count_singleton]

theorem count_take_lt {l : List Nat} {k w : Nat} (h : l[k]? = some w) :
    (l.take k).count w < l.count w := by
  have := (List.take_sublist (k + 1) l).count_le w
  rw [count_take_succ h] at this
  simp at this; omega

/-- **The shape of the deletions in progress** (part of the ownership
discipline, `Discipline.deletions`): the objects being deleted are
exactly the deletions' nodes, each once; an active object is allocated
and its `stale` entries are exactly the references the loop has dropped
(the first `k` of `delRefs`); a queued object has none (the loop drops
every slot of what it deletes); every node is of a kind the loop frees
(`DelKind`); and every queued object below the head, whose
address is in a link, fits one (`Packable`: `get_next` keeps 48 bits,
object.cpp:287-296; the head is the loop's own pointer). -/
structure GState.DelShape (s : GState) : Prop where
  perm : s.D.Perm (s.dels.flatMap DelRun.nodes)
  active : ∀ r ∈ s.dels, ∀ a k, r.active = some (a, k) → ∃ o, s.V.heap a = some o ∧
    k ≤ (delRefs o.2).length ∧ ∀ x, s.L.count (.stale a x) = ((delRefs o.2).take k).count x
  queued : ∀ r ∈ s.dels, ∀ t ∈ r.todo, ∀ x, s.L.count (.stale t x) = 0
  kind : ∀ a ∈ s.D, ∀ o, s.V.heap a = some o → DelKind o.2
  packed : ∀ r ∈ s.dels, ∀ t ∈ r.todo.tail, Packable t

/-- No deletion in progress, nothing being deleted. -/
theorem GState.DelShape.empty {s : GState} (hD : s.D = []) (hd : s.dels = []) : s.DelShape where
  perm := by rw [hD, hd]; rfl
  active r h := by rw [hd] at h; cases h
  queued r h := by rw [hd] at h; cases h
  kind a h := by rw [hD] at h; cases h
  packed r h := by rw [hd] at h; cases h

/-- The active object's next reference is still owned by it. -/
theorem GState.DelShape.owning {s : GState} (hsh : s.DelShape) {i a k w : Nat} {r : DelRun}
    {o : Obj} (hr : s.dels[i]? = some r) (ha : r.active = some (a, k)) (ho : s.V.heap a = some o)
    (hw : (delRefs o.2)[k]? = some w) : s.L.count (.stale a w) < o.2.refs.count w := by
  obtain ⟨o', ho', -, hst⟩ := hsh.active r (List.mem_of_getElem? hr) a k ha
  rw [ho] at ho'; cases ho'
  rw [hst, ← delRefs_count]; exact count_take_lt hw

theorem AllocBacked.block {V : AllocView} {c : Nat} {o : Obj} (h : AllocBacked V c o) :
    ∃ n, (c, n) ∈ V.blocks := by
  unfold AllocBacked at h; split at h
  · exact h
  · exact h
  · exact h
  · exact ⟨_, h⟩

/-- **A deletion step keeps the global invariant**, from a state of the
deletions' shape. -/
theorem DelStep.inv {c : Nat → Nat} {s s' : GState} (h : DelStep A c s s') (hinv : s.Inv)
    (hsh : s.DelShape) : s'.Inv := by
  show GlobalInv s'.V s'.held s'.L s'.D
  cases h with
  | @start _ _ a o ho _ _ hm h1 hs _ _ hab hV _ _ _ hheld hL hD _ =>
    rw [hV, hheld, hL, hD]
    refine ⟨hinv.1.startDeletion ho hm h1 hs, fun c hc => ?_⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact hab.block
    · exact hinv.2 c hc
  | @scanLive _ _ i a k w r o ow rc' hr ha ho hw _ hwo _ hdec hup hheld hD hL _ =>
    obtain ⟨ow', hwo', hV', -, -⟩ := hup
    rw [hwo] at hwo'; cases hwo'
    rw [hV', hheld, hD, hL]
    refine ⟨(hinv.1.dropEdgeLive ho (hsh.owning hr ha ho hw) hwo hdec).perm ?_, hinv.2⟩
    rw [List.append_assoc]
    exact (List.perm_append_comm (l₁ := [_])).append_left _
  | @scanFinal _ _ i a k w r o ow hr ha ho hw _ hwo _ hdec h0 hs _ _ hab _ hV _ _ hheld hD hL _ =>
    have hm : rawCount ow.1.rc = some 1 := by
      rcases decRef_eq_none hdec with e | e <;> rw [e] <;> decide
    rw [hV, hheld, hD, hL]
    refine ⟨hinv.1.dropEdgeFinal ho (hsh.owning hr ha ho hw) hwo hm h0 hs, fun c hc => ?_⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact hab.block
    · exact hinv.2 c hc
  | @free _ _ i a k r o hr ha ho hk _ _ hf hheld hD hL _ =>
    obtain ⟨o', n, ho', -, hV', -⟩ := hf
    rw [hV', hheld, hD, hL]
    obtain ⟨o₁, ho₁, -, hst⟩ := hsh.active r (List.mem_of_getElem? hr) a k ha
    rw [ho] at ho₁; cases ho₁
    have haD : a ∈ s.D := hsh.perm.mem_iff.mpr (List.mem_flatMap.mpr
      ⟨r, List.mem_of_getElem? hr, by simp [DelRun.nodes, ha]⟩)
    refine ⟨hinv.1.free haD ho fun x => ?_, fun c hc => ?_⟩
    · rw [hst, hk, List.take_length, delRefs_count]
    · obtain ⟨-, -, -, hnd, -⟩ := hinv.1
      have hca : c ≠ a := fun e => by
        subst e; exact (List.Nodup.not_mem_erase hnd) hc
      obtain ⟨m, hm⟩ := hinv.2 c (List.mem_of_mem_erase hc)
      exact ⟨m, List.mem_filter.mpr ⟨hm, by simp [hca]⟩⟩
  | pop _ _ _ _ hV hrd hheld hL hD _ =>
    rw [hV, hheld, hL, hD]; exact hinv
  | finish _ hV hrd hheld hL hD _ =>
    rw [hV, hheld, hL, hD]; exact hinv

theorem DelStep.held {c : Nat → Nat} {s s' : GState} (h : DelStep A c s s') :
    ∀ q, s'.held q = s.held q - c q := by
  cases h with
  | start _ _ _ _ _ _ _ _ _ _ _ _ _ hheld => intro q; rw [hheld]
  | scanLive _ _ _ _ _ _ _ _ _ hheld => intro q; rw [hheld]; rfl
  | scanFinal _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hheld => intro q; rw [hheld]; rfl
  | free _ _ _ _ _ _ _ hheld => intro q; rw [hheld]; rfl
  | pop _ _ _ _ _ _ hheld => intro q; rw [hheld]; rfl
  | finish _ _ _ hheld => intro q; rw [hheld]; rfl

theorem DelStep.consumed_le {c : Nat → Nat} {s s' : GState} (h : DelStep A c s s') :
    ∀ q, c q ≤ s.held q := by
  cases h with
  | @start _ _ a _ _ _ _ _ h1 =>
    intro q; by_cases e : q = a
    · subst e; simp [h1]
    · simp [single_ne e]
  | _ => intro q; exact Nat.zero_le _

/-- A deletion's active object is being deleted. -/
theorem GState.DelShape.active_mem {s : GState} (hsh : s.DelShape) {i a k : Nat} {r : DelRun}
    (hr : s.dels[i]? = some r) (ha : r.active = some (a, k)) : a ∈ s.D :=
  hsh.perm.mem_iff.mpr (List.mem_flatMap.mpr
    ⟨r, List.mem_of_getElem? hr, by simp [DelRun.nodes, ha]⟩)

/-- A deletion step's ledger: a `LedgerStepD` whose new `stale` entry
is from an object being deleted, recording no skipped increment. -/
theorem DelStep.ledger {c : Nat → Nat} {s s' : GState} (h : DelStep A c s s') (hsh : s.DelShape) :
    LedgerStepD (fun _ => False) (· ∈ s.D) s.L s'.L s'.V.heap ∧
      SkipsUntracked s.L s'.L s'.V.heap := by
  cases h with
  | start _ _ _ _ _ _ _ _ _ _ _ _ _ _ hL => rw [hL]; exact ⟨.inl (.refl _ _), .refl _ _⟩
  | @scanLive _ _ i a k w r o ow rc' hr ha _ _ _ _ _ _ _ _ _ hL =>
    rw [hL]
    refine ⟨.inr ⟨_, a, w, hsh.active_mem hr ha, rfl, fun x hx => ?_⟩, fun b ob hlt _ => ?_⟩
    · split at hx
      · exact ⟨w, List.mem_singleton.mp hx⟩
      · cases hx
    · have h0 : ((if (rawCount ow.1.rc).isSome ∧ rc' = ow.1.rc then [InFlight.skippedDrop w]
          else []) ++ [InFlight.stale a w]).count (.skippedInc b) = 0 := by
        split <;> simp
      rw [List.append_assoc, List.count_append, h0, Nat.add_zero] at hlt; omega
  | @scanFinal _ _ i a k w r o ow hr ha _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hL =>
    rw [hL]
    refine ⟨.inr ⟨[], a, w, hsh.active_mem hr ha, by simp, fun x hx => by cases hx⟩,
      fun b ob hlt _ => ?_⟩
    simp [List.count_append] at hlt
  | @free _ _ i a k r o _ _ _ _ _ _ hf _ _ hL =>
    obtain ⟨o', n, -, -, hV', -⟩ := hf
    rw [hL]
    refine ⟨.inl (.inr ⟨a, rfl, by rw [hV']; simp [AllocView.freeObj, LeanHeap.erase]⟩),
      fun b ob hlt _ => ?_⟩
    have := (List.filter_sublist (p := fun x : InFlight => decide (x.src ≠ some a))
      (l := s.L)).count_le (InFlight.skippedInc b)
    omega
  | pop _ _ _ _ _ _ _ hL => rw [hL]; exact ⟨.inl (.refl _ _), .refl _ _⟩
  | finish _ _ _ _ hL => rw [hL]; exact ⟨.inl (.refl _ _), .refl _ _⟩

/-- A drop that leaves its object alive keeps whether it is shared. -/
theorem isUnshared_decRef_eq {rc rc' : Int} (h : decRef rc = some rc') :
    isUnshared rc' = isUnshared rc := by
  have e1 : Layout.rcStuckSt = -2147483648 + 65536 := by decide
  have e2 : Layout.rcStickyDrop = -2147483648 + 536870912 := by decide
  have key : (0 < rc' ∨ rc' ≤ Layout.rcStuckSt) ↔ (0 < rc ∨ rc ≤ Layout.rcStuckSt) := by
    rw [e1]
    unfold decRef decRefCold at h
    by_cases h1 : 1 < rc
    · simp only [h1, ite_true, Option.some.injEq] at h; omega
    by_cases h0 : rc = 0
    · simp [h0] at h; omega
    by_cases hc1 : rc = 1
    · simp [hc1] at h
    by_cases hs : 0 ≤ rc ∨ rc ≤ Layout.rcStickyDrop
    · simp [h1, h0, hc1, hs] at h; omega
    by_cases hm1 : rc = -1
    · subst hm1; simp [Layout.rcStickyDrop, Layout.intMin] at h
    · simp [h1, h0, hc1, hs, hm1] at h
      rw [e2] at hs; omega
  exact Bool.eq_iff_iff.mpr (by rw [isUnshared_iff, isUnshared_iff]; exact key)

/-- What a deletion step does to the heap: an object stays, has its
count moved by a drop that leaves it alive (`scanLive`), or is freed
(`free`). -/
theorem DelStep.heap {c : Nat → Nat} {s s' : GState} (h : DelStep A c s s') (x : Nat) :
    s'.V.heap x = s.V.heap x ∨
      (∃ o rc', s.V.heap x = some o ∧ s'.V.heap x = some ({ o.1 with rc := rc' }, o.2) ∧
        decRef o.1.rc = some rc') ∨
      s'.V.heap x = none := by
  cases h with
  | start _ _ _ _ _ _ _ _ _ hV => rw [hV]; exact .inl rfl
  | @scanLive _ _ i a k w r o ow rc' _ _ _ _ _ hwo _ hdec hup =>
    obtain ⟨ow', hwo', hV', -, -⟩ := hup
    rw [hwo] at hwo'; cases hwo'
    rw [hV']
    by_cases e : x = w
    · subst e
      exact .inr (.inl ⟨ow, rc', hwo, by simp [LeanHeap.setRc, hwo], hdec⟩)
    · exact .inl (by simp [LeanHeap.setRc, e])
  | scanFinal _ _ _ _ _ _ _ _ _ _ _ _ _ _ hV => rw [hV]; exact .inl rfl
  | @free _ _ i a k r o _ _ _ _ _ _ hf =>
    obtain ⟨o', n, -, -, hV', -⟩ := hf
    rw [hV']
    by_cases e : x = a
    · subst e; exact .inr (.inr (by simp [AllocView.freeObj, LeanHeap.erase]))
    · exact .inl (by simp [AllocView.freeObj, LeanHeap.erase, e])
  | pop _ _ _ _ hV => rw [hV]; exact .inl rfl
  | finish _ hV => rw [hV]; exact .inl rfl

/-- A deletion step keeps the body of what stays allocated. -/
theorem DelStep.body {c : Nat → Nat} {s s' : GState} (h : DelStep A c s s') {x : Nat} {o o' : Obj}
    (ho : s.V.heap x = some o) (ho' : s'.V.heap x = some o') : o'.2 = o.2 := by
  rcases h.heap x with e | ⟨o₁, rc', h₁, h₂, -⟩ | h0
  · rw [e, ho] at ho'; cases ho'; rfl
  · rw [ho] at h₁; cases h₁; rw [h₂] at ho'; cases ho'; rfl
  · rw [h0] at ho'; cases ho'

/-- A deletion step frees only an object being deleted. -/
theorem DelStep.freed {c : Nat → Nat} {s s' : GState} (h : DelStep A c s s') (hsh : s.DelShape)
    {x : Nat} {o : Obj} (ho : s.V.heap x = some o) (h0 : s'.V.heap x = none) : x ∈ s.D := by
  cases h with
  | start _ _ _ _ _ _ _ _ _ hV => rw [hV, ho] at h0; cases h0
  | @scanLive _ _ i a k w r o₁ ow rc' _ _ _ _ _ hwo _ _ hup =>
    obtain ⟨ow', hwo', hV', -, -⟩ := hup
    rw [hV'] at h0
    by_cases e : x = w
    · subst e; simp [LeanHeap.setRc, hwo] at h0
    · simp [LeanHeap.setRc, e, ho] at h0
  | scanFinal _ _ _ _ _ _ _ _ _ _ _ _ _ _ hV => rw [hV, ho] at h0; cases h0
  | @free _ _ i a k r o₁ hr ha _ _ _ _ hf =>
    obtain ⟨o', n, -, -, hV', -⟩ := hf
    by_cases e : x = a
    · subst e; exact hsh.active_mem hr ha
    · rw [hV'] at h0; simp [AllocView.freeObj, LeanHeap.erase, e, ho] at h0
  | pop _ _ _ _ hV => rw [hV, ho] at h0; cases h0
  | finish _ hV => rw [hV, ho] at h0; cases h0

/-- An object a deletion step takes off the deletion list is freed. -/
theorem DelStep.D_back {c : Nat → Nat} {s s' : GState} (h : DelStep A c s s') {x : Nat}
    (hx : x ∈ s.D) (hx' : x ∉ s'.D) : s'.V.heap x = none := by
  cases h with
  | start _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hD => rw [hD] at hx'; exact absurd (List.mem_cons_of_mem _ hx) hx'
  | scanLive _ _ _ _ _ _ _ _ _ _ hD => rw [hD] at hx'; exact absurd hx hx'
  | scanFinal _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hD => rw [hD] at hx'; exact absurd (List.mem_cons_of_mem _ hx) hx'
  | @free _ _ i a k r o _ _ _ _ _ _ hf _ hD =>
    obtain ⟨o', n, -, -, hV', -⟩ := hf
    rw [hD] at hx'
    by_cases e : x = a
    · subst e; rw [hV']; simp [AllocView.freeObj, LeanHeap.erase]
    · exact absurd ((List.mem_erase_of_ne e).mpr hx) hx'
  | pop _ _ _ _ _ _ _ _ hD => rw [hD] at hx'; exact absurd hx hx'
  | finish _ _ _ _ _ hD => rw [hD] at hx'; exact absurd hx hx'

/-- An object a deletion step puts on the deletion list: the step
changes no object, nor any `stale` entry from an object off the list;
the object has a count, and either the step consumes the one reference
any thread holds to it (`start`), or none is held and an object being
deleted had an owning edge to it (`scanFinal`). -/
theorem DelStep.D_new {c : Nat → Nat} {s s' : GState} (h : DelStep A c s s') (hsh : s.DelShape) {x : Nat} (hx' : x ∈ s'.D) (hx : x ∉ s.D) :
    s'.V.heap = s.V.heap ∧ (∀ y z, y ∉ s.D → s'.L.count (.stale y z) = s.L.count (.stale y z)) ∧
      (∃ o, s.V.heap x = some o ∧ o.1.rc ≠ 0) ∧
      ((c x = 1 ∧ s.held x = 1) ∨
        (s.held x = 0 ∧ ∃ b ∈ s.D, ∃ ob, s.V.heap b = some ob ∧
          s.L.count (.stale b x) < ob.2.refs.count x)) := by
  cases h with
  | @start _ _ a o ho _ _ hm h1 _ _ _ _ hV _ _ _ _ hL hD _ =>
    rw [hD] at hx'
    rcases List.mem_cons.mp hx' with rfl | hx'
    · refine ⟨by rw [hV], fun y z _ => by rw [hL], ⟨o, ho, fun e => ?_⟩, .inl ⟨by simp [single], h1⟩⟩
      rw [e] at hm; simp [rawCount] at hm
    · exact absurd hx' hx
  | scanLive _ _ _ _ _ _ _ _ _ _ hD => rw [hD] at hx'; exact absurd hx' hx
  | @scanFinal _ _ i a k w r o ow hr ha ho hw _ hwo _ hdec h0 _ _ _ _ _ hV _ _ _ hD hL _ =>
    rw [hD] at hx'
    rcases List.mem_cons.mp hx' with rfl | hx'
    · have haD := hsh.active_mem hr ha
      refine ⟨by rw [hV], fun y z hy => ?_, ⟨ow, hwo, fun e => ?_⟩,
        .inr ⟨h0, a, haD, o, ho, hsh.owning hr ha ho hw⟩⟩
      · have hya : y ≠ a := fun e => hy (e ▸ haD)
        rw [hL, List.count_append]; simp [Ne.symm hya]
      · rcases decRef_eq_none hdec with e' | e' <;> rw [e'] at e <;> cases e
    · exact absurd hx' hx
  | free _ _ _ _ _ _ _ _ hD => rw [hD] at hx'; exact absurd (List.mem_of_mem_erase hx') hx
  | pop _ _ _ _ _ _ _ _ hD => rw [hD] at hx'; exact absurd hx' hx
  | finish _ _ _ _ _ hD => rw [hD] at hx'; exact absurd hx' hx

/-- **A deletion step keeps the deletions' shape.** -/
theorem DelStep.shape {c : Nat → Nat} {s s' : GState} (h : DelStep A c s s') (hinv : s.Inv)
    (hsh : s.DelShape) : s'.DelShape := by
  have hinv' := h.inv hinv hsh
  have hbody : ∀ {x o o'}, s.V.heap x = some o → s'.V.heap x = some o' → o'.2 = o.2 :=
    fun ho ho' => h.body ho ho'
  have hnd : (s.dels.flatMap DelRun.nodes).Nodup := by
    obtain ⟨-, -, -, hnd, -⟩ := hinv.1; exact hsh.perm.nodup_iff.mp hnd
  have hpres : ∀ {b}, b ∈ s'.D → ∃ o', s'.V.heap b = some o' := fun hb => hinv'.1.deleting_live hb
  have hpre : ∀ {b}, b ∈ s.D → ∃ o, s.V.heap b = some o := fun hb => hinv.1.deleting_live hb
  have hnodes : ∀ {r : DelRun} {b}, r ∈ s.dels → b ∈ r.nodes → b ∈ s.D := fun hr hb =>
    hsh.perm.mem_iff.mpr (List.mem_flatMap.mpr ⟨_, hr, hb⟩)
  -- an old deletion's active object, allocated after the step with its `stale` entries
  have hold : ∀ {r' : DelRun} {b k'}, r' ∈ s.dels → r'.active = some (b, k') → b ∈ s'.D →
      (∀ x, s'.L.count (.stale b x) = s.L.count (.stale b x)) →
      ∃ o, s'.V.heap b = some o ∧ k' ≤ (delRefs o.2).length ∧
        ∀ x, s'.L.count (.stale b x) = ((delRefs o.2).take k').count x := by
    intro r' b k' hr' hb hbD hst'
    obtain ⟨ob, hob, hk, hst⟩ := hsh.active r' hr' b k' hb
    obtain ⟨ob', hob'⟩ := hpres hbD
    have e := hbody hob hob'
    exact ⟨ob', hob', by rw [e]; exact hk, fun x => by rw [e, hst', hst]⟩
  -- the nodes of two deletions are disjoint
  have hdisj : ∀ {i j : Nat} {r r' : DelRun} {x}, s.dels[i]? = some r → s.dels[j]? = some r' →
      j ≠ i → x ∈ r.nodes → x ∈ r'.nodes → False :=
    fun hr hj hji hx hx' => flatMap_nodup_disj DelRun.nodes s.dels hnd hr hj (Ne.symm hji) _ hx hx'
  have hkind : ∀ {b}, b ∈ s.D → ∀ o', s'.V.heap b = some o' → DelKind o'.2 := fun hb o' ho' => by
    obtain ⟨o, ho⟩ := hpre hb
    rw [hbody ho ho']; exact hsh.kind _ hb o ho
  cases h with
  | @start _ _ a o ho haD hk _ _ _ hst0 _ _ hV _ _ _ _ hL hD hdl =>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hD, hdl]; simpa [DelRun.nodes] using hsh.perm.cons a
    · intro r' hr' b k' hb
      rw [hdl] at hr'
      rcases List.mem_cons.mp hr' with rfl | hr'
      · simp only [Option.some.injEq, Prod.mk.injEq] at hb; obtain ⟨rfl, rfl⟩ := hb
        exact ⟨o, by rw [hV]; exact ho, Nat.zero_le _, fun x => by rw [hL, hst0]; simp⟩
      · exact hold hr' hb (by rw [hD]; exact List.mem_cons_of_mem _ (hnodes hr' (by simp [DelRun.nodes, hb])))
          fun x => by rw [hL]
    · intro r' hr' t ht x
      rw [hdl] at hr'
      rcases List.mem_cons.mp hr' with rfl | hr'
      · simp at ht
      · rw [hL]; exact hsh.queued r' hr' t ht x
    · intro b hb ob hob
      rw [hD] at hb
      rcases List.mem_cons.mp hb with rfl | hb
      · rw [hV, ho] at hob; cases hob; exact hk
      · exact hkind hb ob hob
    · intro r' hr' t ht
      rw [hdl] at hr'
      rcases List.mem_cons.mp hr' with rfl | hr'
      · simp at ht
      · exact hsh.packed r' hr' t ht
  | @scanLive _ _ i a k w r o ow rc' hr ha ho hw _ hwo _ hdec hup hheld hD hL hdl =>
    have hLc : ∀ b x, s'.L.count (.stale b x) = s.L.count (.stale b x) + if a = b ∧ w = x then 1 else 0 := by
      intro b x
      rw [hL, List.count_append, List.count_append]
      have : List.count (InFlight.stale b x)
          (if (rawCount ow.1.rc).isSome ∧ rc' = ow.1.rc then [InFlight.skippedDrop w] else []) = 0 := by
        split <;> simp
      rw [this]; by_cases e : a = b ∧ w = x
      · obtain ⟨rfl, rfl⟩ := e; simp
      · simp only [e, ite_false, List.count_singleton]
        have : (InFlight.stale a w == InFlight.stale b x) = false := by
          simp only [beq_eq_false_iff_ne, ne_eq, InFlight.stale.injEq]; exact e
        simp [this]
    have hmem := List.mem_of_getElem? hr
    have haD := hsh.active_mem hr ha
    have hra : a ∈ r.nodes := by simp [DelRun.nodes, ha]
    obtain ⟨o₁, ho₁, -, hst⟩ := hsh.active r hmem a k ha
    rw [ho] at ho₁; cases ho₁
    have hrnd := flatMap_nodup_mem DelRun.nodes s.dels hnd hmem
    simp only [DelRun.nodes, ha, Option.map_some, Option.toList_some, List.singleton_append,
      List.nodup_cons] at hrnd
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hD, hdl]
      have hp := flatMap_set_perm DelRun.nodes s.dels i hr ⟨some (a, k + 1), r.todo⟩
      have hn : DelRun.nodes ⟨some (a, k + 1), r.todo⟩ = r.nodes := by simp [DelRun.nodes, ha]
      rw [hn] at hp
      exact hsh.perm.trans ((List.perm_append_right_iff _).mp hp).symm
    · intro r' hr' b k' hb
      rw [hdl] at hr'
      rcases mem_set_cases hr' with rfl | ⟨j, hji, hj⟩
      · simp only [Option.some.injEq, Prod.mk.injEq] at hb; obtain ⟨rfl, rfl⟩ := hb
        obtain ⟨o', ho'⟩ := hpres (by rw [hD]; exact haD)
        have e := hbody ho ho'
        obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp hw
        exact ⟨o', ho', by rw [e]; omega, fun x => by rw [e, hLc, hst, count_take_succ hw]; simp⟩
      · have hbn : b ∈ r'.nodes := by simp [DelRun.nodes, hb]
        have hba : b ≠ a := fun e => hdisj hr hj hji hra (e ▸ hbn)
        exact hold (List.mem_of_getElem? hj) hb (by rw [hD]; exact hnodes (List.mem_of_getElem? hj) hbn)
          fun x => by rw [hLc]; simp [Ne.symm hba]
    · intro r' hr' t ht x
      rw [hdl] at hr'
      rcases mem_set_cases hr' with rfl | ⟨j, hji, hj⟩
      · have hta : t ≠ a := fun e => hrnd.1 (e ▸ ht)
        rw [hLc, hsh.queued r hmem t ht x]; simp [Ne.symm hta]
      · have htn : t ∈ r'.nodes := by simp [DelRun.nodes, ht]
        have hta : t ≠ a := fun e => hdisj hr hj hji hra (e ▸ htn)
        rw [hLc, hsh.queued r' (List.mem_of_getElem? hj) t ht x]; simp [Ne.symm hta]
    · intro b hb ob hob; rw [hD] at hb; exact hkind hb ob hob
    · intro r' hr' t ht
      rw [hdl] at hr'
      rcases mem_set_cases hr' with rfl | ⟨j, -, hj⟩
      · exact hsh.packed r hmem t ht
      · exact hsh.packed r' (List.mem_of_getElem? hj) t ht
  | @scanFinal _ _ i a k w r o ow hr ha ho hw _ hwo _ _ _ _ hsw hkw _ hpw hV _ _ _ hD hL hdl =>
    have hLc : ∀ b x, s'.L.count (.stale b x) = s.L.count (.stale b x) + if a = b ∧ w = x then 1 else 0 := by
      intro b x
      rw [hL, List.count_append]
      by_cases e : a = b ∧ w = x
      · obtain ⟨rfl, rfl⟩ := e; simp
      · simp only [e, ite_false, List.count_singleton]
        have : (InFlight.stale a w == InFlight.stale b x) = false := by
          simp only [beq_eq_false_iff_ne, ne_eq, InFlight.stale.injEq]; exact e
        simp [this]
    have hmem := List.mem_of_getElem? hr
    have haD := hsh.active_mem hr ha
    have hwD : w ∉ s.D := (hinv.1.owning_live ho (hsh.owning hr ha ho hw)).2
    have haw : a ≠ w := fun e => hwD (e ▸ haD)
    have hra : a ∈ r.nodes := by simp [DelRun.nodes, ha]
    obtain ⟨o₁, ho₁, -, hst⟩ := hsh.active r hmem a k ha
    rw [ho] at ho₁; cases ho₁
    have hrnd := flatMap_nodup_mem DelRun.nodes s.dels hnd hmem
    simp only [DelRun.nodes, ha, Option.map_some, Option.toList_some, List.singleton_append,
      List.nodup_cons] at hrnd
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hD, hdl, List.perm_iff_count]; intro y
      have hp := (flatMap_set_perm DelRun.nodes s.dels i hr ⟨some (a, k + 1), w :: r.todo⟩).count_eq y
      have h2 := hsh.perm.count_eq y
      simp only [DelRun.nodes, ha, Option.map_some, Option.toList_some, List.singleton_append,
        List.count_append, List.count_cons] at hp h2 ⊢
      omega
    · intro r' hr' b k' hb
      rw [hdl] at hr'
      rcases mem_set_cases hr' with rfl | ⟨j, hji, hj⟩
      · simp only [Option.some.injEq, Prod.mk.injEq] at hb; obtain ⟨rfl, rfl⟩ := hb
        obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp hw
        exact ⟨o, by rw [hV]; exact ho, by omega, fun x => by rw [hLc, hst, count_take_succ hw]; simp⟩
      · have hbn : b ∈ r'.nodes := by simp [DelRun.nodes, hb]
        have hba : b ≠ a := fun e => hdisj hr hj hji hra (e ▸ hbn)
        exact hold (List.mem_of_getElem? hj) hb
          (by rw [hD]; exact List.mem_cons_of_mem _ (hnodes (List.mem_of_getElem? hj) hbn))
          fun x => by rw [hLc]; simp [Ne.symm hba]
    · intro r' hr' t ht x
      rw [hdl] at hr'
      rcases mem_set_cases hr' with rfl | ⟨j, hji, hj⟩
      · rcases List.mem_cons.mp ht with rfl | ht
        · rw [hLc, hsw]; simp [haw]
        · have hta : t ≠ a := fun e => hrnd.1 (e ▸ ht)
          rw [hLc, hsh.queued r hmem t ht x]; simp [Ne.symm hta]
      · have htn : t ∈ r'.nodes := by simp [DelRun.nodes, ht]
        have hta : t ≠ a := fun e => hdisj hr hj hji hra (e ▸ htn)
        rw [hLc, hsh.queued r' (List.mem_of_getElem? hj) t ht x]; simp [Ne.symm hta]
    · intro b hb ob hob
      rw [hD] at hb
      rcases List.mem_cons.mp hb with rfl | hb
      · rw [hV, hwo] at hob; cases hob; exact hkw
      · exact hkind hb ob hob
    · intro r' hr' t ht
      rw [hdl] at hr'
      rcases mem_set_cases hr' with rfl | ⟨j, -, hj⟩
      · have ht' : t ∈ r.todo := ht
        cases hto : r.todo with
        | nil => rw [hto] at ht'; cases ht'
        | cons h tl =>
          rw [hto] at ht' hpw
          rcases List.mem_cons.mp ht' with rfl | ht'
          · exact hpw
          · exact hsh.packed r hmem t (by rw [hto]; exact ht')
      · exact hsh.packed r' (List.mem_of_getElem? hj) t ht
  | @free _ _ i a k r o hr ha ho hk _ _ hf hheld hD hL hdl =>
    have hLc : ∀ b x, b ≠ a → s'.L.count (.stale b x) = s.L.count (.stale b x) := fun b x hba => by
      rw [hL]; exact List.count_filter (by simp [InFlight.src, hba])
    have hLle : ∀ b x, s'.L.count (.stale b x) ≤ s.L.count (.stale b x) := fun b x => by
      rw [hL]; exact List.filter_sublist.count_le _
    have hmem := List.mem_of_getElem? hr
    have haD := hsh.active_mem hr ha
    have hra : a ∈ r.nodes := by simp [DelRun.nodes, ha]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hD, hdl, List.perm_iff_count]; intro y
      have hp := (flatMap_set_perm DelRun.nodes s.dels i hr ⟨none, r.todo⟩).count_eq y
      have h2 := hsh.perm.count_eq y
      rw [List.count_erase]
      simp only [DelRun.nodes, ha, Option.map_some, Option.map_none, Option.toList_some,
        Option.toList_none, List.singleton_append, List.nil_append, List.count_append,
        List.count_cons] at hp h2 ⊢
      have := List.count_pos_iff.mpr haD
      by_cases e : a = y
      · subst e; simp at hp ⊢; omega
      · simp [e] at hp ⊢; omega
    · intro r' hr' b k' hb
      rw [hdl] at hr'
      rcases mem_set_cases hr' with rfl | ⟨j, hji, hj⟩
      · simp at hb
      · have hbn : b ∈ r'.nodes := by simp [DelRun.nodes, hb]
        have hba : b ≠ a := fun e => hdisj hr hj hji hra (e ▸ hbn)
        exact hold (List.mem_of_getElem? hj) hb
          (by rw [hD]; exact (List.mem_erase_of_ne hba).mpr (hnodes (List.mem_of_getElem? hj) hbn))
          fun x => hLc b x hba
    · intro r' hr' t ht x
      rw [hdl] at hr'
      rcases mem_set_cases hr' with rfl | ⟨j, hji, hj⟩
      · have := hLle t x; rw [hsh.queued r hmem t ht x] at this; omega
      · have := hLle t x; rw [hsh.queued r' (List.mem_of_getElem? hj) t ht x] at this; omega
    · intro b hb ob hob; rw [hD] at hb; exact hkind (List.mem_of_mem_erase hb) ob hob
    · intro r' hr' t ht
      rw [hdl] at hr'
      rcases mem_set_cases hr' with rfl | ⟨j, -, hj⟩
      · exact hsh.packed r hmem t ht
      · exact hsh.packed r' (List.mem_of_getElem? hj) t ht
  | @pop _ _ i t r rest hr ha ht _ hV _ _ hL hD hdl =>
    have hmem := List.mem_of_getElem? hr
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hD, hdl]
      have hp := flatMap_set_perm DelRun.nodes s.dels i hr ⟨some (t, 0), rest⟩
      have hn : DelRun.nodes ⟨some (t, 0), rest⟩ = r.nodes := by simp [DelRun.nodes, ha, ht]
      rw [hn] at hp
      exact hsh.perm.trans ((List.perm_append_right_iff _).mp hp).symm
    · intro r' hr' b k' hb
      rw [hdl] at hr'
      rw [hV, hL]
      rcases mem_set_cases hr' with rfl | ⟨j, -, hj⟩
      · simp only [Option.some.injEq, Prod.mk.injEq] at hb; obtain ⟨rfl, rfl⟩ := hb
        have htr : t ∈ r.todo := by rw [ht]; exact List.mem_cons_self
        obtain ⟨o, ho⟩ := hpre (hnodes (b := t) hmem (by simp [DelRun.nodes, ha, ht]))
        exact ⟨o, ho, Nat.zero_le _, fun x => by rw [hsh.queued r hmem t htr x]; simp⟩
      · exact hsh.active r' (List.mem_of_getElem? hj) b k' hb
    · intro r' hr' t' ht' x
      rw [hdl] at hr'
      rw [hL]
      rcases mem_set_cases hr' with rfl | ⟨j, -, hj⟩
      · exact hsh.queued r hmem t' (by rw [ht]; exact List.mem_cons_of_mem _ ht') x
      · exact hsh.queued r' (List.mem_of_getElem? hj) t' ht' x
    · intro b hb ob hob; rw [hD] at hb; exact hkind hb ob hob
    · intro r' hr' t' ht'
      rw [hdl] at hr'
      rcases mem_set_cases hr' with rfl | ⟨j, -, hj⟩
      · exact hsh.packed r hmem t' (by rw [ht]; exact List.mem_of_mem_tail ht')
      · exact hsh.packed r' (List.mem_of_getElem? hj) t' ht'
  | @finish _ _ i hr hV _ _ hL hD hdl =>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hD, hdl]
      have hp := flatMap_eraseIdx_perm DelRun.nodes s.dels i hr
      simp only [DelRun.nodes, Option.map_none, Option.toList_none, List.append_nil] at hp
      exact hsh.perm.trans hp.symm
    · intro r' hr' b k' hb
      rw [hdl] at hr'; rw [hV, hL]
      exact hsh.active r' (List.mem_of_mem_eraseIdx hr') b k' hb
    · intro r' hr' t ht x
      rw [hdl] at hr'; rw [hL]
      exact hsh.queued r' (List.mem_of_mem_eraseIdx hr') t ht x
    · intro b hb ob hob; rw [hD] at hb; exact hkind hb ob hob
    · intro r' hr' t ht
      rw [hdl] at hr'
      exact hsh.packed r' (List.mem_of_mem_eraseIdx hr') t ht

/-! ## What a split marking's step changes -/

theorem sum_map_set {α : Type} (f : α → Nat) : ∀ (l : List α) (i : Nat) {r x : α},
    l[i]? = some r → f x = f r → ((l.set i x).map f).sum = (l.map f).sum
  | [], _, _, _, h, _ => by simp at h
  | _ :: _, 0, _, _, e, hx => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at e; subst e
    simp [hx]
  | _ :: t, i + 1, _, _, e, hx => by
    simp only [List.getElem?_cons_succ] at e
    simp only [List.set_cons_succ, List.map_cons, List.sum_cons]
    rw [sum_map_set f t i e hx]

theorem sum_map_eraseIdx {α : Type} (f : α → Nat) : ∀ (l : List α) (i : Nat) {r : α},
    l[i]? = some r → ((l.eraseIdx i).map f).sum + f r = (l.map f).sum
  | [], _, _, h => by simp at h
  | _ :: _, 0, _, e => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at e; subst e
    simp; omega
  | _ :: t, i + 1, _, e => by
    simp only [List.getElem?_cons_succ] at e
    have := sum_map_eraseIdx f t i e
    simp; omega

/-- A split marking's step changes the markings: it adds a record,
advances or fails one, or erases one. -/
theorem MarkSplit.marks_ne {Q : Nat → Prop} {s s' : GState} (h : MarkSplit A Q s s') :
    s'.marks ≠ s.marks := by
  cases h with
  | start _ _ _ _ _ _ _ _ _ _ _ _ _ _ hmk =>
    intro e; rw [hmk] at e; have := congrArg List.length e; simp at this
  | @step i r t x rest _ hi _ htd hst _ _ _ _ _ _ _ _ _ _ hmk =>
    intro e; rw [hmk] at e
    have h1 := congrArg (·[i]?) e
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hi).1, hi] at h1
    have e' := Option.some.inj h1
    have htd' : t.todo = r.todo := congrArg Marking.todo e'
    have hdn : t.done = r.done := congrArg Marking.done e'
    cases hst with
    | skip h2 => simp only [Marking.walk] at h2 htd'; rw [h2] at htd'; simp at htd'
    | mark h2 _ _ _ =>
      rw [(MarkWalk.foldl_push _ _).2.1] at hdn
      have := congrArg List.length hdn
      simp only [Marking.walk, List.length_append, List.length_singleton] at this
      omega
  | @fail i r t x rest _ _ hi hfl _ _ _ _ _ _ _ _ _ _ _ _ _ hmk =>
    intro e; rw [hmk] at e
    have h1 := congrArg (·[i]?) e
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hi).1, hi] at h1
    have := congrArg Marking.failed (Option.some.inj h1)
    simp [hfl] at this
  | @finish i r hi _ _ _ _ _ _ _ _ _ _ _ hmk =>
    intro e; rw [hmk] at e
    have hlt := (List.getElem?_eq_some_iff.mp hi).1
    have := congrArg List.length e
    rw [List.length_eraseIdx_of_lt hlt] at this; omega

/-- A persistent object after a split marking's step was there before
it, unchanged: the step writes marked counts, none persistent. -/
theorem MarkSplit.persistent_back {Q : Nat → Prop} {s s' : GState} (h : MarkSplit A Q s s')
    {r : Nat} {o' : Obj} (ho' : s'.V.heap r = some o') (h0 : o'.1.rc = 0) : s.V.heap r = some o' := by
  obtain ⟨N, hW⟩ := h.writes
  by_cases hrN : r ∈ N
  · obtain ⟨-, -, -, ⟨o, ho, hu, -⟩, -⟩ := hW.2.1 r hrN
    rw [hW.2.2.1.1] at ho'
    simp only at ho'
    rw [LeanHeap.markRc_of_mem hrN ho] at ho'
    cases ho'
    exact absurd h0 (markMtRc_ne_zero hu)
  · rw [← hW.heap_eq hrN]; exact ho'

/-- A split marking's step keeps the owning edges: it writes counts, not
bodies, and adds no `stale` entry. -/
theorem MarkSplit.reach_back {Q : Nat → Prop} {s s' : GState} (h : MarkSplit A Q s s')
    {P roots : Nat → Prop} {z : Nat} (hz : OwnedReach s'.V.heap s'.L P roots z) :
    OwnedReach s.V.heap s.L P roots z := by
  obtain ⟨N, hW⟩ := h.writes
  induction hz with
  | root hr => exact .root hr
  | @edge y x o' _ ho' hlt hP ih =>
    have hy : (s'.V.heap y).isSome := by rw [ho']; rfl
    have hst := hW.ledger.1.stale hy x
    rw [hW.2.2.1.1] at ho'
    obtain ⟨o, ho, hb, -⟩ := LeanHeap.markRc_some ho'
    refine .edge ih ho ?_ hP
    rw [← hst, ← hb]; exact hlt

/-- A sum over a list with one element replaced: the replaced term out,
the replacing one in. -/
theorem sum_map_set' {α : Type} (f : α → Nat) : ∀ (l : List α) (i : Nat) {r x : α},
    l[i]? = some r → ((l.set i x).map f).sum + f r = (l.map f).sum + f x
  | [], _, _, _, h => by simp at h
  | _ :: _, 0, _, _, e => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at e; subst e
    simp; omega
  | _ :: t, i + 1, r, x, e => by
    simp only [List.getElem?_cons_succ] at e
    simp only [List.set_cons_succ, List.map_cons, List.sum_cons]
    have := sum_map_set' f t i (r := r) (x := x) e; omega

/-- How a split marking's step parks and returns references: it parks
more, keeping what was reserved and adding a private reservation
(`start`), or erases a record, returning its parked references, which
reach none of what stays reserved (`finish`). -/
theorem MarkSplit.parking {Q : Nat → Prop} {s s' : GState} (h : MarkSplit A Q s s') :
    ((∀ q, s.markHeld q ≤ s'.markHeld q) ∧ ∀ x, s'.Reserved x → s.Reserved x ∨
      (¬ s'.UnparkedReach x ∧ ¬ OwnedReach s.V.heap s.L (fun _ => True) (· ∈ s.D) x)) ∨
    ∃ (i : Nat) (r : Marking), s.marks[i]? = some r ∧ (∀ q, s.markHeld q = s'.markHeld q + r.foreign q) ∧
      (∀ x, s'.Reserved x → s.Reserved x ∧
        ¬ OwnedReach s.V.heap s.L (fun _ => True) (fun q => 0 < r.parked q) x) ∧
      ∀ x, s'.Marked x → ¬ OwnedReach s.V.heap s.L (fun _ => True) (fun q => 0 < r.parked q) x := by
  have hset : ∀ {i : Nat} {r r' : Marking}, s.marks[i]? = some r → s'.marks = s.marks.set i r' →
      r'.res = r.res → (∀ q, r.foreign q ≤ r'.foreign q) →
      ((∀ q, s.markHeld q ≤ s'.markHeld q) ∧ ∀ x, s'.Reserved x → s.Reserved x ∨
        (¬ s'.UnparkedReach x ∧ ¬ OwnedReach s.V.heap s.L (fun _ => True) (· ∈ s.D) x)) :=
    fun {i r r'} hi hmk hres hpk => by
      refine ⟨fun q => ?_, fun x hx => .inl ?_⟩
      · unfold GState.markHeld; rw [hmk]
        have := sum_map_set' (fun r : Marking => r.foreign q) s.marks i (x := r') hi
        have := hpk q; omega
      · obtain ⟨q, hq, hxq⟩ := hx
        rw [hmk] at hq
        rcases mem_set_cases hq with rfl | ⟨j, -, hj⟩
        · rw [hres] at hxq; exact ⟨r, List.mem_of_getElem? hi, hxq⟩
        · exact ⟨q, List.mem_of_getElem? hj, hxq⟩
  cases h with
  | @start w _ M parked _ _ _ _ _ _ hres _ _ _ _ _ _ _ _ hmk =>
    refine .inl ⟨fun q => by simp [GState.markHeld, hmk, Marking.foreign], fun x hx => ?_⟩
    obtain ⟨q, hq, hxq⟩ := hx
    rw [hmk] at hq
    rcases List.mem_append.mp hq with hq | hq
    · exact .inl ⟨q, hq, hxq⟩
    · rw [List.mem_singleton] at hq; subst hq
      obtain ⟨-, -, -, hu, hdl⟩ := hres x hxq
      exact .inr ⟨hu, hdl⟩
  | step hi _ _ _ _ _ _ _ _ _ _ _ _ _ hmk => exact .inl (hset hi hmk rfl fun _ => Nat.le_refl _)
  | fail hi hfl _ _ _ _ _ _ _ _ _ _ _ _ _ hmk =>
    exact .inl (hset hi hmk rfl fun q => by
      simp only [Marking.foreign, hfl]; split <;> simp)
  | @finish i r hi _ _ _ _ _ _ _ _ _ _ _ hmk hnp =>
    refine .inr ⟨i, r, hi, fun q => ?_, fun x hx => ⟨?_, hnp x (.inl hx)⟩, fun x hx => hnp x (.inr hx)⟩
    · unfold GState.markHeld; rw [hmk]
      exact (sum_map_eraseIdx (fun r : Marking => r.foreign q) s.marks i hi).symm
    · obtain ⟨q, hq, hxq⟩ := hx
      rw [hmk] at hq
      exact ⟨q, List.mem_of_mem_eraseIdx hq, hxq⟩

/-! ## Allocation in progress -/

/-- One step of another thread's allocator lifecycle (PLAN.md,
*Runtime contracts*; only the toolchain's mimalloc build), on the storage
tokens of `GState` (`raw`, `resv`), consuming `c` of the thread's
references and producing `p`:
- `alloc`: `mi_malloc(n)` for `0 < n` (`lean_alloc_memory`,
  `lean_alloc_object`, object.cpp:354-380; `lean_alloc_small_object`,
  lean.h:541-562, through `lean_alloc_small_object_core`, which calls
  `mi_theap_malloc_small`, mimalloc.cpp:39-50, the same allocator's
  small-object entry), of at most
  `PTRDIFF_MAX` bytes (`mallocMax`, which mimalloc enforces whatever the
  storage, as `CallStep.alloc` does): a block at a packable object
  address (`Packable`, mimalloc's 48-bit addresses), apart from every
  object, pending block and allocation record, recorded pending, its
  token the thread's to write; of the modelled bytes (objects' and
  blocks'), only its own change: mimalloc's free lists and page
  metadata, which lie in no object or pending block, are not modelled. No header is written here (`m_rc` is uninitialized;
  `m_cs_sz` is written by `lean_alloc_object` and
  `lean_alloc_small_object`, an `init`);
- `reserve`: a successful `mi_malloc(0)`, a block of mimalloc's smallest
  size, which the thread may only free (`AllocView.Reserved`'s, its
  token in `resv`): at any object address of the profile, packable or
  not (`CallStep.reserve`'s, which on a profile wider than 48 bits may be
  at or above `2^48`): a free-only block is never an object, so never
  enters the deletion worklist whose links `Packable` bounds;
- `init`: the thread's writes inside a raw block it owns: the header
  (`lean_set_st_header`, `m_cs_sz`), the fields, the padding;
- `adopt`: a raw block of the object's extent, which the thread owns
  and has filled, becomes the object `o`, single-threaded at a count of
  1 with the header and slots the runtime's allocator and initializer
  leave (`AllocHeader`; `CallStep.publish`'s step, as another thread's):
  the thread gains the reference to it and moves one of its references
  into each of `o`'s slots (`GlobalCount.adopt`). A completed task is adopted so
  (`lean_task_pure`, object.cpp:1247-1267: `m_value` set, `m_imp`
  null); a pending task's null `m_value` is a slot to address 0, of
  which no thread holds a reference under the global invariant, so it
  is not (runs with a pending task are outside the model, below). Its bytes are not
  asked: until another thread can see it (it is unshared and held by
  this thread alone, so a marking, which asks its encoding, comes
  first) nothing reads it;
- `free`: `mi_free` of a raw or reserved block the thread owns, which
  only its bytes record;
- `retire`: the inverse of `adopt`, as `apply_oversat` does with an
  exclusive closure before its call (`OverCall`'s exclusive arm,
  `AllocView.retire`): an object at a count of 1, whose entries are
  `stale` edges to it and none from it (`StaleOnly`, and every entry's
  source not it: checked here, so no `stale` entry of the retired
  object's is left in the ledger), its block recorded, encoded in the
  bytes (`ObjAt`: `lean_is_exclusive` reads the count there, and the
  free after the call the tag and size), stops being an object and
  becomes a raw block of its extent the thread owns, its bytes kept; the thread's reference to it is consumed and its
  references, moved out of its slots, become the thread's
  (`GlobalCount.freeOwned_noSrc`).
Nothing else changes: no count, body, ledger entry or deletion. -/
inductive AllocStep (A : AddrProfile) : (Nat → Nat) → (Nat → Nat) → GState → GState → Prop
  | alloc {s s' : GState} {p n : Nat} :
      0 < n → ObjAddrOK A p n → s.V.Apart p n →
      s'.V = { s.V with pending := (p, n) :: s.V.pending } → WritesOnly s.rd s'.rd p n →
      s'.held = s.held → s'.L = s.L → s'.D = s.D → s'.dels = s.dels →
      s'.raw = (p, n) :: s.raw → s'.resv = s.resv → Packable p → n ≤ mallocMax →
      AllocStep A (fun _ => 0) (fun _ => 0) s s'
  | reserve {s s' : GState} {p : Nat} :
      ObjAddrOK A p (miMallocExtent 0) → s.V.Apart p (miMallocExtent 0) →
      s'.V = { s.V with pending := (p, miMallocExtent 0) :: s.V.pending } →
      WritesOnly s.rd s'.rd p (miMallocExtent 0) →
      s'.held = s.held → s'.L = s.L → s'.D = s.D → s'.dels = s.dels →
      s'.raw = s.raw → s'.resv = (p, miMallocExtent 0) :: s.resv →
      AllocStep A (fun _ => 0) (fun _ => 0) s s'
  | init {s s' : GState} {p n q m : Nat} :
      (p, n) ∈ s.raw → (p, n) ∈ s.V.pending → p ≤ q → q + m ≤ p + n → s'.V = s.V →
      WritesOnly s.rd s'.rd q m →
      s'.held = s.held → s'.L = s.L → s'.D = s.D → s'.dels = s.dels →
      s'.raw = s.raw → s'.resv = s.resv → AllocStep A (fun _ => 0) (fun _ => 0) s s'
  | adopt {s s' : GState} {p : Nat} {o : Obj} :
      (p, o.extent) ∈ s.raw → (p, o.extent) ∈ s.V.pending → s.V.heap p = none → o.WF →
      o.1.rc = 1 → (∀ q, o.2.refs.count q ≤ s.held q) → s'.V = s.V.publish p o → s'.rd = s.rd →
      s'.held = (fun q => s.held q + single p q - o.2.refs.count q) → s'.L = s.L →
      s'.D = s.D → s'.dels = s.dels → s'.raw = s.raw.erase (p, o.extent) → s'.resv = s.resv →
      AllocHeader o → AllocStep A (fun q => o.2.refs.count q) (single p) s s'
  | free {s s' : GState} {p n : Nat} :
      ((p, n) ∈ s.raw ∨ (p, n) ∈ s.resv) → (p, n) ∈ s.V.pending →
      s'.V = { s.V with pending := s.V.pending.erase (p, n) } → WritesOnly s.rd s'.rd p n →
      s'.held = s.held → s'.L = s.L → s'.D = s.D → s'.dels = s.dels →
      s'.raw = s.raw.erase (p, n) → s'.resv = s.resv.erase (p, n) →
      AllocStep A (fun _ => 0) (fun _ => 0) s s'
  | retire {s s' : GState} {p : Nat} {o : Obj} :
      s.V.heap p = some o → o.1.rc = 1 → 1 ≤ s.held p → (p, o.extent) ∈ s.V.blocks →
      StaleOnly s.L p → (∀ x ∈ s.L, x.src ≠ some p) → s'.V = s.V.retire p o.extent →
      s'.rd = s.rd → s'.held = (fun q => s.held q + o.2.refs.count q - single p q) →
      s'.L = s.L → s'.D = s.D → s'.dels = s.dels → s'.raw = (p, o.extent) :: s.raw →
      s'.resv = s.resv → ObjAt A s.rd p o →
      AllocStep A (single p) (fun q => o.2.refs.count q) s s'

theorem AllocView.publish_heap (V : AllocView) (p : Nat) (o : Obj) :
    (V.publish p o).heap = V.heap.set p o := rfl

/-- What an allocator step does to the heap: nothing, but an adoption's
new object, absent before, at a count of 1, holding the consumed
references, and a retirement's object, at a count of 1, gone, its
reference consumed and its references produced. -/
theorem AllocStep.heap {c p : Nat → Nat} {s s' : GState} (h : AllocStep A c p s s') (x : Nat) :
    s'.V.heap x = s.V.heap x ∨ (s.V.heap x = none ∧ ∃ o, s'.V.heap x = some o ∧ o.1.rc = 1 ∧
      (∀ y, o.2.refs.count y = c y) ∧ p = single x) ∨
    (∃ o, s.V.heap x = some o ∧ s'.V.heap x = none ∧ o.1.rc = 1 ∧ c = single x ∧
      ∀ y, p y = o.2.refs.count y) := by
  cases h with
  | @retire _ _ a o ho hrc _ _ _ _ hV =>
    rw [hV]
    by_cases e : x = a
    · subst e
      exact .inr (.inr ⟨o, ho, by simp [AllocView.retire, LeanHeap.erase], hrc, rfl, fun _ => rfl⟩)
    · exact .inl (by simp [AllocView.retire, LeanHeap.erase, e])
  | alloc _ _ _ hV => rw [hV]; exact .inl rfl
  | reserve _ _ hV => rw [hV]; exact .inl rfl
  | init _ _ _ _ hV => rw [hV]; exact .inl rfl
  | @adopt _ _ a o _ _ ha _ hrc _ hV =>
    rw [hV, AllocView.publish_heap]
    by_cases e : x = a
    · subst e; exact .inr (.inl ⟨ha, o, by simp [LeanHeap.set], hrc, fun _ => rfl, rfl⟩)
    · exact .inl (by simp [LeanHeap.set, e])
  | free _ _ hV => rw [hV]; exact .inl rfl

theorem AllocStep.held {c p : Nat → Nat} {s s' : GState} (h : AllocStep A c p s s') :
    ∀ q, s'.held q = s.held q + p q - c q := by
  cases h with
  | alloc _ _ _ _ _ hh => intro q; rw [hh]; rfl
  | reserve _ _ _ _ hh => intro q; rw [hh]; rfl
  | init _ _ _ _ _ _ hh => intro q; rw [hh]; rfl
  | adopt _ _ _ _ _ _ _ _ hh => intro q; rw [hh]
  | free _ _ _ _ hh => intro q; rw [hh]; rfl
  | retire _ _ _ _ _ _ _ _ hh => intro q; rw [hh]

theorem AllocStep.consumed_le {c p : Nat → Nat} {s s' : GState} (h : AllocStep A c p s s') :
    ∀ q, c q ≤ s.held q := by
  cases h with
  | adopt _ _ _ _ _ hle => exact hle
  | @retire _ _ a _ _ _ hf =>
    intro q
    by_cases e : q = a
    · subst e; simpa using hf
    · simp [single_ne e]
  | _ => intro q; exact Nat.zero_le _

theorem AllocStep.kept {c p : Nat → Nat} {s s' : GState} (h : AllocStep A c p s s') :
    s'.L = s.L ∧ s'.D = s.D ∧ s'.dels = s.dels := by
  cases h with
  | alloc _ _ _ _ _ _ hL hD hd => exact ⟨hL, hD, hd⟩
  | reserve _ _ _ _ _ hL hD hd => exact ⟨hL, hD, hd⟩
  | init _ _ _ _ _ _ _ hL hD hd => exact ⟨hL, hD, hd⟩
  | adopt _ _ _ _ _ _ _ _ _ hL hD hd => exact ⟨hL, hD, hd⟩
  | free _ _ _ _ _ hL hD hd => exact ⟨hL, hD, hd⟩
  | retire _ _ _ _ _ _ _ _ _ hL hD hd => exact ⟨hL, hD, hd⟩

/-- **An allocator step keeps the global invariant**: only an adoption
and a retirement change the heap, by `GlobalCount.adopt` and
`GlobalCount.freeOwned_noSrc`. -/
theorem AllocStep.inv {c p : Nat → Nat} {s s' : GState} (h : AllocStep A c p s s') (hinv : s.Inv) :
    s'.Inv := by
  obtain ⟨hG, hblk⟩ := hinv
  cases h with
  | alloc _ _ _ hV _ hh hL hD =>
    unfold GState.Inv; rw [hV, hh, hL, hD]; exact ⟨hG, hblk⟩
  | reserve _ _ hV _ hh hL hD =>
    unfold GState.Inv; rw [hV, hh, hL, hD]; exact ⟨hG, hblk⟩
  | init _ _ _ _ hV _ hh hL hD =>
    unfold GState.Inv; rw [hV, hh, hL, hD]; exact ⟨hG, hblk⟩
  | @adopt _ _ a o _ _ ha _ hrc hle hV _ hh hL hD =>
    unfold GState.Inv; rw [hV, hh, hL, hD]
    have e : (fun q => s.held q + single a q - o.2.refs.count q) =
        fun q => s.held q - o.2.refs.count q + single a q := funext fun q => by
      have := hle q; omega
    rw [e]
    refine ⟨hG.adopt ha o (by rw [hrc]; rfl) hle, fun b hb => ?_⟩
    obtain ⟨n, hn⟩ := hblk b hb
    exact ⟨n, List.mem_cons_of_mem _ hn⟩
  | free _ _ hV _ hh hL hD =>
    unfold GState.Inv; rw [hV, hh, hL, hD]; exact ⟨hG, hblk⟩
  | @retire _ _ a o ho hrc hf _ hSt hsrc hV _ hh hL hD =>
    unfold GState.Inv; rw [hV, hh, hL, hD]
    obtain ⟨-, -, hfD, hG'⟩ := hG.freeOwned_noSrc ho hrc hf hSt hsrc
    refine ⟨hG', fun c hc => ?_⟩
    obtain ⟨m, hm⟩ := hblk c hc
    have hca : c ≠ a := fun e => hfD (e ▸ hc)
    exact ⟨m, List.mem_filter.mpr ⟨hm, by simp [hca]⟩⟩

/-- What an allocator step erases is a retired object, its one
reference the step's (held once, under the global invariant:
`GlobalCount.freeOwned_noSrc`). -/
theorem AllocStep.retired {c p : Nat → Nat} {s s' : GState} (h : AllocStep A c p s s') (hinv : s.Inv)
    {x : Nat} {o : Obj} (ho : s.V.heap x = some o) (hx : s'.V.heap x = none) : s.held x = 1 := by
  rcases h.heap x with e | ⟨h0, -⟩ | -
  · rw [e, ho] at hx; cases hx
  · rw [ho] at h0; cases h0
  cases h with
  | @retire _ _ a o' ho' hrc hf _ hSt hsrc hV =>
    by_cases e : x = a
    · subst e; exact (hinv.1.freeOwned_noSrc ho' hrc hf hSt hsrc).2.1
    · rw [hV] at hx; simp [AllocView.retire, LeanHeap.erase, e, ho] at hx
  | alloc _ _ _ hV => rw [hV, ho] at hx; cases hx
  | reserve _ _ hV => rw [hV, ho] at hx; cases hx
  | init _ _ _ _ hV => rw [hV, ho] at hx; cases hx
  | free _ _ hV => rw [hV, ho] at hx; cases hx
  | @adopt _ _ a _ _ _ _ _ _ _ hV =>
    rw [hV, AllocView.publish_heap] at hx
    by_cases e : x = a
    · subst e; simp [LeanHeap.set] at hx
    · simp [LeanHeap.set, e, ho] at hx

/-- What the deletions in progress reach in `g`: by owning edges from
the objects being deleted (`DelAccess` of a run state is this of its
`GState`). -/
abbrev GState.DelReach (g : GState) : Nat → Prop :=
  OwnedReach g.V.heap g.L (fun _ => True) (· ∈ g.D)

/-- What the other threads' and the failed records' parked references
reach in `g` (`Marking.foreign`): by owning edges from an address with
such a parked reference (`0 < markHeld`). A failed record's cleanup
changes only this (`OtherStep.access`); what the call's own records
park is the call's (`Discipline.callParked`). -/
abbrev GState.ParkedReach (g : GState) : Nat → Prop :=
  OwnedReach g.V.heap g.L (fun _ => True) fun q => 0 < g.markHeld q

/-- What every record's parked references reach in `g`, the call's own
included: by owning edges from an address with a parked reference
(`0 < allParked`, as `GState.UnparkedReach` discounts). A failed record
releases from its reservation only what this misses (`MarkCleanup.release`). -/
abbrev GState.AllParkedReach (g : GState) : Nat → Prop :=
  OwnedReach g.V.heap g.L (fun _ => True) fun q => 0 < g.allParked q

/-- A record with what it marked on the deletion list `D` unmarked: a
mark disappears when its object enters the deletion list. -/
def Marking.unmark (D : List Nat) (r : Marking) : Marking :=
  { r with done := r.done.filter (· ∉ D) }

/-- A record with one of its parked references to `a` spent. -/
def Marking.spend (a : Nat) (r : Marking) : Marking :=
  { r with parked := fun q => r.parked q - single a q }

open Classical in
/-- **The cleanup of a failed marking** (trusted: docs/TRUST.md), the
thread that caught a split marking's failure (`MarkSplit.fail`) spending
the references it parked, one at a time, and the record going:
- `spendLive`: a drop of a parked reference to `a` that frees and allocates
  nothing, an `EnvPrim` consuming it (`lean_dec_ref` of a count that does not
  reach zero), the record's `parked a` one less;
- `spendDel`: a drop of a parked reference to `a` starting its deletion
  (`DelStep.start`, `lean_dec_ref_cold`'s loop, whose progress is
  `DelStep`'s), the record's `parked a` one less; what the deletions
  reach after it (`GState.DelReach`) leaves every reservation, of a
  failed record (that of a marking in progress it must miss: a walk's
  reservation is not deleted under it), and the marks of what enters the
  deletion list go (`Marking.unmark`); a marked object the deletion
  reaches but does not yet delete stays marked until it enters the
  deletion list (`EnvStep.del`): no shared root of `GState.Sees`, though
  one may reach it; what the discipline keeps of it is `markedHidden`;
- `release`: an object of a failed record's reservation that no parked
  reference of any record reaches (`GState.AllParkedReach`, the call's
  own records' included) leaves it; its mark, if any,
  stays (a marked object no reference reaches is a leak, kept marked);
- `erase`: a failed record with nothing parked, reserved or marked goes.
A failed record whose marked objects leak (a sticky count, a cycle)
stays.
A `spendDel` is a `DelStep.start`, so a drop whose deletion would have
to start or queue the deletion of an object of a kind the model's
deletion does not free (`DelKind`: a task, a promise or an external
object) is outside this, as for any deletion (a nonfinal drop of one is
`DelStep.scanLive`'s). A `spendLive` drops no reference to what a
marking in progress reserves (its thread's alone, paused inside
`lean_mark_mt`; the drop may change no count, at a stuck one, and still
the held references).
The record's deletions are pooled as every thread's are (`GState.dels`):
a thread runs a deletion it starts to completion before its next drop
(object.cpp:469-484), which no rule here asks, so a second `spendDel`
while the first deletion runs is an over-approximation of the
interference, sound for a rely condition.
-/
inductive MarkCleanup (A : AddrProfile) : (Nat → Nat) → GState → GState → Prop
  | spendLive {s s' : GState} {i a : Nat} {r : Marking} :
      s.marks[i]? = some r → r.failed = true → 0 < r.parked a →
      EnvPrim A (single a) (fun _ => 0) s { s' with marks := s.marks } →
      (∀ x, (s'.V.heap x).isSome = (s.V.heap x).isSome) →
      s'.marks = s.marks.set i (r.spend a) →
      (∀ r' ∈ s.marks, r'.failed = false → a ∉ r'.res) → MarkCleanup A (single a) s s'
  | spendDel {s s' : GState} {i a : Nat} {r : Marking} :
      s.marks[i]? = some r → r.failed = true → 0 < r.parked a →
      DelStep A (single a) s s' → s'.raw = s.raw → s'.resv = s.resv →
      (∀ r' ∈ s.marks, r'.failed = false → ∀ x ∈ r'.res, ¬ s'.DelReach x) →
      s'.marks = (s.marks.set i (r.spend a)).map (fun r' =>
        { r'.unmark s'.D with res := r'.res.filter fun x => ¬ s'.DelReach x }) →
      s'.pend = s.pend → MarkCleanup A (single a) s s'
  | release {s s' : GState} {i x : Nat} {r : Marking} :
      s.marks[i]? = some r → r.failed = true → x ∈ r.res → ¬ s.AllParkedReach x →
      s' = { s with marks := s.marks.set i { r with res := r.res.erase x } } →
      MarkCleanup A (fun _ => 0) s s'
  | erase {s s' : GState} {i : Nat} {r : Marking} :
      s.marks[i]? = some r → r.failed = true → (∀ q, r.parked q = 0) → r.res = [] →
      r.done = [] → s' = { s with marks := s.marks.eraseIdx i } →
      MarkCleanup A (fun _ => 0) s s'

/-- Every record of the markings unmarked at `D`: the same records,
their reservations, parked references and failures kept. -/
theorem Marking.unmark_res (D : List Nat) (r : Marking) : (r.unmark D).res = r.res := rfl
theorem Marking.unmark_parked (D : List Nat) (r : Marking) : (r.unmark D).parked = r.parked := rfl
theorem Marking.unmark_failed (D : List Nat) (r : Marking) : (r.unmark D).failed = r.failed := rfl

/-- Unmarking keeps the reservations. -/
theorem GState.reserved_unmark {s s' : GState} {D : List Nat}
    (h : s'.marks = s.marks.map (Marking.unmark D)) (x : Nat) : s'.Reserved x ↔ s.Reserved x := by
  unfold GState.Reserved; rw [h]
  exact ⟨fun ⟨r', hr', hx⟩ => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'; exact ⟨r, hr, hx⟩,
    fun ⟨r, hr, hx⟩ => ⟨r.unmark D, List.mem_map_of_mem hr, hx⟩⟩

/-- Unmarking keeps the parked references. -/
theorem GState.markHeld_unmark {s s' : GState} {D : List Nat}
    (h : s'.marks = s.marks.map (Marking.unmark D)) (q : Nat) : s'.markHeld q = s.markHeld q := by
  unfold GState.markHeld; rw [h, List.map_map]; rfl

/-- What is marked after unmarking at `D` was marked, and is off `D`. -/
theorem GState.marked_unmark {s s' : GState} {D : List Nat}
    (h : s'.marks = s.marks.map (Marking.unmark D)) {x : Nat} (hx : s'.Marked x) :
    s.Marked x ∧ x ∉ D := by
  obtain ⟨r', hr', hx⟩ := hx
  rw [h] at hr'
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
  simp only [Marking.unmark, List.mem_filter, decide_eq_true_eq] at hx
  exact ⟨⟨r, hr, hx.1⟩, hx.2⟩

/-- What was marked and is off `D` is marked after unmarking at `D`. -/
theorem GState.marked_of_unmark {s s' : GState} {D : List Nat}
    (h : s'.marks = s.marks.map (Marking.unmark D)) {x : Nat} (hx : s.Marked x) (hxD : x ∉ D) :
    s'.Marked x := by
  obtain ⟨r, hr, hxr⟩ := hx
  refine ⟨r.unmark D, by rw [h]; exact List.mem_map_of_mem hr, ?_⟩
  simp only [Marking.unmark, List.mem_filter, decide_eq_true_eq]; exact ⟨hxr, hxD⟩

/-- Unmarking at nothing keeps the records. -/
theorem Marking.map_unmark_nil (ms : List Marking) : ms.map (Marking.unmark []) = ms := by
  induction ms with
  | nil => rfl
  | cons r rs ih => rw [List.map_cons, ih]; cases r; simp [Marking.unmark]

theorem MarkCleanup.held {c : Nat → Nat} {s s' : GState} (h : MarkCleanup A c s s') :
    ∀ q, s'.held q = s.held q - c q := by
  cases h with
  | spendLive _ _ _ hp => intro q; rw [show s'.held = _ from hp.2.1]; simp
  | spendDel _ _ _ hd => exact hd.held
  | release _ _ _ _ e => subst e; intro q; simp
  | erase _ _ _ _ _ e => subst e; intro q; simp

theorem MarkCleanup.consumed_le {c : Nat → Nat} {s s' : GState} (h : MarkCleanup A c s s') :
    ∀ q, c q ≤ s.held q := by
  cases h with
  | spendLive _ _ _ hp => exact hp.1.consumed_le
  | spendDel _ _ _ hd => exact hd.consumed_le
  | release => intro q; exact Nat.zero_le _
  | erase => intro q; exact Nat.zero_le _

theorem MarkCleanup.inv {c : Nat → Nat} {s s' : GState} (h : MarkCleanup A c s s') (hinv : s.Inv)
    (hsh : s.DelShape) : s'.Inv := by
  cases h with
  | spendLive _ _ _ hp => exact hp.inv
  | spendDel _ _ _ hd => exact hd.inv hinv hsh
  | release _ _ _ _ e => subst e; exact hinv
  | erase _ _ _ _ _ e => subst e; exact hinv

/-- A failed marking's cleanup is a primitive drop on the state with the
markings kept, the start of a deletion, or a change of the markings alone. -/
theorem MarkCleanup.kinds {c : Nat → Nat} {s s' : GState} (h : MarkCleanup A c s s') :
    EnvPrim A c (fun _ => 0) s { s' with marks := s.marks } ∨
      (DelStep A c s s' ∧ s'.raw = s.raw ∧ s'.resv = s.resv) ∨
      (c = (fun _ => 0) ∧ s' = { s with marks := s'.marks }) := by
  cases h with
  | spendLive _ _ _ hp => exact .inl hp
  | spendDel _ _ _ hd hr hv => exact .inr (.inl ⟨hd, hr, hv⟩)
  | release _ _ _ _ e => subst e; exact .inr (.inr ⟨rfl, rfl⟩)
  | erase _ _ _ _ _ e => subst e; exact .inr (.inr ⟨rfl, rfl⟩)

/-- What a list of records with one replaced names, through `f`, the
list before it named, when the replacing record names no more. -/
theorem Marking.mem_set_back {l : List Marking} {i : Nat} {r r' : Marking} (f : Marking → List Nat)
    (hi : l[i]? = some r) (hsub : ∀ x ∈ f r', x ∈ f r) {x : Nat} (hx : ∃ q ∈ l.set i r', x ∈ f q) :
    ∃ q ∈ l, x ∈ f q := by
  obtain ⟨q, hq, hxq⟩ := hx
  rcases mem_set_cases hq with rfl | ⟨j, -, hj⟩
  · exact ⟨r, List.mem_of_getElem? hi, hsub x hxq⟩
  · exact ⟨q, List.mem_of_getElem? hj, hxq⟩

/-- What a list of records with one replaced names, through `f`, when the
replacing record names as much. -/
theorem Marking.mem_set_fwd {l : List Marking} {i : Nat} {r r' : Marking} (f : Marking → List Nat)
    (hi : l[i]? = some r) (hsub : ∀ x ∈ f r, x ∈ f r') {x : Nat} (hx : ∃ q ∈ l, x ∈ f q) :
    ∃ q ∈ l.set i r', x ∈ f q := by
  obtain ⟨q, hq, hxq⟩ := hx
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hq
  by_cases e : j = i
  · subst e; rw [hi] at hj; cases hj
    exact ⟨r', Marking.mem_set_self hi, hsub x hxq⟩
  · exact ⟨q, List.mem_iff_getElem?.mpr ⟨j, by rw [List.getElem?_set_ne (Ne.symm e)]; exact hj⟩, hxq⟩

/-- Spending a parked reference of a record: the parked references, one
less at `a`. -/
theorem GState.markHeld_spend {s s' : GState} {i a : Nat} {r : Marking} (hi : s.marks[i]? = some r)
    (hfl : r.failed = true) (ha : 0 < r.parked a) (hm : s'.marks = s.marks.set i (r.spend a))
    (q : Nat) : s'.markHeld q + single a q = s.markHeld q := by
  unfold GState.markHeld; rw [hm]
  have h1 := sum_map_set' (fun r => r.foreign q) s.marks i (x := r.spend a) hi
  rw [Marking.foreign_failed hfl, Marking.foreign_failed (r := r.spend a) hfl] at h1
  have h2 : (r.spend a).parked q + single a q = r.parked q := by
    simp only [Marking.spend, single]; split <;> rename_i e
    · subst e; omega
    · omega
  omega

/-- A failed marking's cleanup keeps what the markings marked but what
enters the deletion list, and marks nothing. -/
theorem MarkCleanup.marked {c : Nat → Nat} {s s' : GState} (h : MarkCleanup A c s s') {x : Nat} :
    (s'.Marked x → s.Marked x) ∧ (s.Marked x → x ∉ s'.D → s'.Marked x) := by
  cases h with
  | spendLive hi _ _ _ _ hm =>
    unfold GState.Marked; rw [hm]
    exact ⟨Marking.mem_set_back Marking.done hi (fun _ h => by exact h),
      fun h _ => Marking.mem_set_fwd Marking.done hi (fun _ h => by exact h) h⟩
  | spendDel hi _ _ _ _ _ _ hm =>
    unfold GState.Marked; rw [hm]
    refine ⟨fun ⟨q', hq', hxq⟩ => ?_, fun hx hxD => ?_⟩
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hq'
      simp only [Marking.unmark, List.mem_filter] at hxq
      exact Marking.mem_set_back Marking.done hi (fun _ h => by exact h) ⟨q, hq, hxq.1⟩
    · obtain ⟨q, hq, hxq⟩ := Marking.mem_set_fwd Marking.done (r' := Marking.spend _ _) hi
        (fun _ h => by exact h) hx
      exact ⟨_, List.mem_map_of_mem hq, by
        simp only [Marking.unmark, List.mem_filter, decide_eq_true_eq]; exact ⟨hxq, hxD⟩⟩
  | release hi _ _ _ e =>
    subst e; unfold GState.Marked
    exact ⟨Marking.mem_set_back Marking.done hi (fun _ h => by exact h),
      fun h _ => Marking.mem_set_fwd Marking.done hi (fun _ h => by exact h) h⟩
  | erase hi _ _ _ hd e =>
    subst e; unfold GState.Marked
    refine ⟨fun ⟨q, hq, hxq⟩ => ⟨q, List.mem_of_mem_eraseIdx hq, hxq⟩, fun hx _ => ?_⟩
    rcases Marking.mem_done_eraseIdx hi hx with h | h
    · exact h
    · rw [hd] at h; cases h

/-- An object with its count set to the count it has is itself. -/
theorem Obj.with_rc_eq {o : Obj} {rc : Int} (h : o.1.rc = rc) : (({ o.1 with rc := rc }, o.2) : Obj) = o := by
  subst h; rfl

/-- A persistent object after a deletion's step was there before it,
unchanged: a drop keeps a persistent count and makes none. -/
theorem DelStep.persistent_back {c : Nat → Nat} {s s' : GState} (h : DelStep A c s s') {r : Nat}
    {o' : Obj} (ho' : s'.V.heap r = some o') (h0 : o'.1.rc = 0) : s.V.heap r = some o' := by
  rcases h.heap r with e | ⟨o, rc', ho, h₂, hdec⟩ | e
  · rw [← e]; exact ho'
  · rw [h₂] at ho'; cases ho'
    have := decRef_eq_zero (by rw [← h0]; exact hdec)
    rw [ho, Obj.with_rc_eq (o := o) (by rw [this, ← h0])]
  · rw [e] at ho'; cases ho'

/-- A persistent object after a failed marking's cleanup was there before
it, unchanged. -/
theorem MarkCleanup.persistent_back {c : Nat → Nat} {s s' : GState} (h : MarkCleanup A c s s')
    {r : Nat} {o' : Obj} (ho' : s'.V.heap r = some o') (h0 : o'.1.rc = 0) : s.V.heap r = some o' := by
  cases h with
  | spendLive _ _ _ hp =>
    obtain ⟨fresh, hmv⟩ := hp.1.rcMove
    obtain ⟨o, ho, ho0⟩ := hp.1.noNewPersistent r o' ho' h0
    have e := (hmv.2.2 r o o' ho ho').1
    rw [ho, e, h0, Obj.with_rc_eq ho0]
  | spendDel _ _ _ hd => exact hd.persistent_back ho' h0
  | release _ _ _ _ e => subst e; exact ho'
  | erase _ _ _ _ _ e => subst e; exact ho'

/-- A failed marking's cleanup changes the markings, beyond unmarking. -/
theorem MarkCleanup.not_unmark {c : Nat → Nat} {s s' : GState} (h : MarkCleanup A c s s')
    (D : List Nat) : s'.marks ≠ s.marks.map (Marking.unmark D) := by
  intro e
  cases h with
  | @spendLive _ _ i a r hi hfl ha _ _ hm =>
    have := GState.markHeld_spend hi hfl ha hm a
    rw [GState.markHeld_unmark e, single_self] at this; omega
  | @spendDel _ _ i a r hi hfl ha _ _ _ _ hm =>
    have h1 : s'.markHeld a = ((s.marks.set i (r.spend a)).map fun r => r.foreign a).sum := by
      unfold GState.markHeld; rw [hm, List.map_map]; rfl
    have h2 := GState.markHeld_spend (s' := { s with marks := s.marks.set i (r.spend a) }) hi hfl ha rfl a
    have h3 := GState.markHeld_unmark e a
    unfold GState.markHeld at h1 h2 h3; rw [single_self] at h2; dsimp only at h2; omega
  | @release _ _ i x r hi _ hx _ hs =>
    subst hs
    have hlt : i < s.marks.length := (List.getElem?_eq_some_iff.mp hi).1
    have h1 := congrArg (fun l : List Marking => (l[i]?).map fun r => r.res.length) e
    simp only [List.getElem?_set_self hlt, List.getElem?_map, hi, Option.map_some,
      Option.some.injEq, Marking.unmark] at h1
    rw [List.length_erase_of_mem hx] at h1
    have : 0 < r.res.length := List.length_pos_of_mem hx
    omega
  | @erase _ _ i r hi _ _ _ _ hs =>
    subst hs
    have hlt : i < s.marks.length := (List.getElem?_eq_some_iff.mp hi).1
    have := congrArg List.length e
    simp only [List.length_eraseIdx_of_lt hlt, List.length_map] at this; omega

/-- A failed marking's cleanup changes the markings. -/
theorem MarkCleanup.marks_ne {c : Nat → Nat} {s s' : GState} (h : MarkCleanup A c s s') :
    s'.marks ≠ s.marks := fun e =>
  h.not_unmark [] (by rw [Marking.map_unmark_nil]; exact e)

/-- A failed marking's cleanup reserves nothing new. -/
theorem MarkCleanup.reserved_back {c : Nat → Nat} {s s' : GState} (h : MarkCleanup A c s s') {x : Nat}
    (hx : s'.Reserved x) : s.Reserved x := by
  cases h with
  | spendLive hi _ _ _ _ hm =>
    unfold GState.Reserved at hx; rw [hm] at hx
    exact Marking.mem_set_back Marking.res hi (fun _ h => by exact h) hx
  | spendDel hi _ _ _ _ _ _ hm =>
    unfold GState.Reserved at hx; rw [hm] at hx
    obtain ⟨q', hq', hxq⟩ := hx
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hq'
    simp only [List.mem_filter] at hxq
    exact Marking.mem_set_back Marking.res hi (fun _ h => by exact h) ⟨q, hq, hxq.1⟩
  | release hi _ _ _ e =>
    subst e; unfold GState.Reserved at hx
    exact Marking.mem_set_back Marking.res hi (fun _ h => by exact List.mem_of_mem_erase h) hx
  | erase _ _ _ _ _ e =>
    subst e; obtain ⟨q, hq, hxq⟩ := hx; exact ⟨q, List.mem_of_mem_eraseIdx hq, hxq⟩

/-- A deletion's step consuming a reference to `a` is its start on `a`:
it writes `a`'s count bytes alone, and puts `a` on the deletion list. -/
theorem DelStep.consuming {c : Nat → Nat} {s s' : GState} (h : DelStep A c s s') {a : Nat}
    (hc : c a = 1) : s'.V = s.V ∧ s'.L = s.L ∧ s'.D = a :: s.D := by
  cases h with
  | @start _ _ b _ _ _ _ _ _ _ _ _ _ hV _ _ _ _ hL hD =>
    simp only [single] at hc; split at hc
    · subst_vars; exact ⟨hV, hL, hD⟩
    · cases hc
  | _ => cases hc

/-- A failed marking's cleanup frees nothing a reservation holds: what was
allocated is allocated after it. -/
theorem MarkCleanup.isSome {c : Nat → Nat} {s s' : GState} (h : MarkCleanup A c s s') {x : Nat}
    (hx : (s.V.heap x).isSome) : (s'.V.heap x).isSome := by
  cases h with
  | spendLive _ _ _ _ hdom => rw [hdom]; exact hx
  | spendDel _ _ _ hd => rw [(hd.consuming (single_self _)).1]; exact hx
  | release _ _ _ _ e => subst e; exact hx
  | erase _ _ _ _ _ e => subst e; exact hx

/-- A sublist of the flattening: one element's image shrunk. -/
theorem flatMap_set_sublist {α β : Type} (f : α → List β) : ∀ (l : List α) (i : Nat) {r x : α},
    l[i]? = some r → (f x).Sublist (f r) → ((l.set i x).flatMap f).Sublist (l.flatMap f)
  | [], _, _, _, h, _ => by simp at h
  | _ :: _, 0, _, _, e, hs => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at e; subst e
    simp only [List.set_cons_zero, List.flatMap_cons]; exact hs.append (List.Sublist.refl _)
  | _ :: t, i + 1, r, x, e, hs => by
    simp only [List.getElem?_cons_succ] at e
    simp only [List.set_cons_succ, List.flatMap_cons]
    exact (List.Sublist.refl _).append (flatMap_set_sublist f t i (r := r) (x := x) e hs)

/-- A sublist of the flattening: every element's image shrunk. -/
theorem flatMap_map_sublist {α β : Type} (f : α → List β) (g : α → α) (hg : ∀ r, (f (g r)).Sublist (f r)) :
    ∀ l : List α, ((l.map g).flatMap f).Sublist (l.flatMap f)
  | [] => List.Sublist.refl _
  | r :: t => by
    simp only [List.map_cons, List.flatMap_cons]; exact (hg r).append (flatMap_map_sublist f g hg t)

/-- A sublist of the flattening: one element dropped. -/
theorem flatMap_eraseIdx_sublist {α β : Type} (f : α → List β) : ∀ (l : List α) (i : Nat),
    ((l.eraseIdx i).flatMap f).Sublist (l.flatMap f)
  | [], _ => by simp
  | _ :: _, 0 => by simp only [List.eraseIdx_cons_zero, List.flatMap_cons]; exact List.sublist_append_right _ _
  | _ :: t, i + 1 => by
    simp only [List.eraseIdx_cons_succ, List.flatMap_cons]
    exact (List.Sublist.refl _).append (flatMap_eraseIdx_sublist f t i)

open Classical in
/-- A failed marking's cleanup keeps the reservations apart: it only
shrinks them. -/
theorem MarkCleanup.disjoint {c : Nat → Nat} {s s' : GState} (h : MarkCleanup A c s s')
    (hn : (s.marks.flatMap Marking.res).Nodup) : (s'.marks.flatMap Marking.res).Nodup := by
  cases h with
  | spendLive hi _ _ _ _ hm =>
    rw [hm]; refine (flatMap_set_sublist Marking.res _ _ hi ?_).nodup hn; exact List.Sublist.refl _
  | spendDel hi _ _ _ _ _ _ hm =>
    rw [hm]
    refine ((flatMap_map_sublist Marking.res _ ?_ _).trans
      (flatMap_set_sublist Marking.res _ _ hi ?_)).nodup hn
    · intro _; exact List.filter_sublist
    · exact List.Sublist.refl _
  | release hi _ _ _ e =>
    subst e; refine (flatMap_set_sublist Marking.res _ _ hi ?_).nodup hn; exact List.erase_sublist
  | erase _ _ _ _ _ e => subst e; exact (flatMap_eraseIdx_sublist Marking.res _ _).nodup hn

open Classical in
/-- A failed marking's cleanup keeps what a marking in progress marked
among what it reserves. -/
theorem MarkCleanup.marked_res {c : Nat → Nat} {s s' : GState} (h : MarkCleanup A c s s')
    (hm : ∀ r ∈ s.marks, r.failed = false → ∀ x ∈ r.done, x ∈ r.res) :
    ∀ r ∈ s'.marks, r.failed = false → ∀ x ∈ r.done, x ∈ r.res := by
  have hset : ∀ {i : Nat} {r r' : Marking}, s.marks[i]? = some r → r.failed = true →
      r'.failed = true → ∀ q ∈ s.marks.set i r', q.failed = false → ∀ x ∈ q.done, x ∈ q.res :=
    fun {i r r'} _ _ hf' q hq hqf x hx => by
      rcases mem_set_cases hq with rfl | ⟨j, -, hj⟩
      · rw [hf'] at hqf; cases hqf
      · exact hm q (List.mem_of_getElem? hj) hqf x hx
  cases h with
  | spendLive hi hf _ _ _ hm' => rw [hm']; refine hset hi hf ?_; exact hf
  | spendDel hi hf _ _ _ _ hnd hm' =>
    rw [hm']
    intro q' hq' hqf x hx
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hq'
    have hqf' : q.failed = false := hqf
    have hx' : x ∈ q.done := (List.mem_filter.mp hx).1
    have hq0 : q ∈ s.marks := by
      rcases mem_set_cases hq with rfl | ⟨j, -, hj⟩
      · rw [show (Marking.spend _ _).failed = true from hf] at hqf'; cases hqf'
      · exact List.mem_of_getElem? hj
    have hxr := hm q hq0 hqf' x hx'
    exact List.mem_filter.mpr ⟨hxr, decide_eq_true (hnd q hq0 hqf' x hxr)⟩
  | release hi hf _ _ e => subst e; refine hset hi hf ?_; exact hf
  | erase _ _ _ _ _ e =>
    subst e; intro q hq hqf x hx; exact hm q (List.mem_of_mem_eraseIdx hq) hqf x hx

/-- A failed marking's cleanup keeps what the markings marked shared by
count: a drop of a shared object that frees nothing keeps it shared,
and a deletion's start changes no count. -/
theorem MarkCleanup.markedShared {c : Nat → Nat} {s s' : GState} (h : MarkCleanup A c s s')
    (hm : ∀ x, s.Marked x → ∃ o, s.V.heap x = some o ∧ isUnshared o.1.rc = false) :
    ∀ x, s'.Marked x → ∃ o, s'.V.heap x = some o ∧ isUnshared o.1.rc = false := by
  intro x hx
  obtain ⟨o, ho, hu⟩ := hm x (h.marked.1 hx)
  cases h with
  | spendLive _ _ _ hp hdom =>
    obtain ⟨fresh, hmv⟩ := hp.1.rcMove
    obtain ⟨o', ho'⟩ := Option.isSome_iff_exists.mp (by rw [hdom x, ho]; rfl : (s'.V.heap x).isSome)
    refine ⟨o', ho', ?_⟩
    obtain ⟨e, hmt⟩ := hmv.2.2 x o o' ho ho'
    have hu' := (Bool.eq_false_iff.mp hu)
    rw [Ne, isUnshared_iff] at hu'
    rcases Int.lt_or_eq_of_le (show o.1.rc ≤ 0 by omega) with hneg | h0
    · obtain ⟨hn', hor, -⟩ := hmt hneg
      apply Bool.eq_false_iff.mpr; rw [Ne, isUnshared_iff]; omega
    · have := hmv.2.1 x o ho h0
      have e' : s'.V.heap x = some o := this ▸ ho ▸ rfl
      rw [ho'] at e'; cases e'; exact hu
  | spendDel _ _ _ hd => exact ⟨o, by rw [(hd.consuming (single_self _)).1]; exact ho, hu⟩
  | release _ _ _ _ e => subst e; exact ⟨o, ho, hu⟩
  | erase _ _ _ _ _ e => subst e; exact ⟨o, ho, hu⟩

/-- A failed marking's cleanup keeps the owning edges: a drop that frees
nothing changes a count, a deletion's start its bytes. -/
theorem MarkCleanup.reach_back {c : Nat → Nat} {s s' : GState} (h : MarkCleanup A c s s')
    {P roots : Nat → Prop} {z : Nat} (hz : OwnedReach s'.V.heap s'.L P roots z) :
    OwnedReach s.V.heap s.L P roots z := by
  cases h with
  | spendLive _ _ _ hp hdom _ =>
    obtain ⟨fresh, hmv⟩ := hp.1.rcMove
    induction hz with
    | root hr => exact .root hr
    | @edge y x o' _ ho' hlt hP ih =>
      have hy : (s'.V.heap y).isSome := by rw [ho']; rfl
      obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp (by rw [← hdom y]; exact hy)
      have hb := (hmv.2.2 y o o' ho ho').1
      have hst := (hp.1.ledger (R := fun _ => False)).stale hy x
      refine .edge ih ho ?_ hP
      rw [hb] at hlt; rw [← hst]; exact hlt
  | spendDel _ _ _ hd =>
    have e := hd.consuming (single_self _)
    rw [e.1, e.2.1] at hz; exact hz
  | release _ _ _ _ e => subst e; exact hz
  | erase _ _ _ _ _ e => subst e; exact hz

/-- A failed marking's cleanup unparks what it consumes. -/
theorem MarkCleanup.markHeld {c : Nat → Nat} {s s' : GState} (h : MarkCleanup A c s s') (q : Nat) :
    s'.markHeld q + c q = s.markHeld q := by
  cases h with
  | spendLive hi hfl ha _ _ hm => exact GState.markHeld_spend hi hfl ha hm q
  | @spendDel _ _ i a r hi hfl ha _ _ _ _ hm =>
    have h1 : s'.markHeld q = ((s.marks.set i (r.spend a)).map fun r => r.foreign q).sum := by
      unfold GState.markHeld; rw [hm, List.map_map]; rfl
    rw [h1]
    exact GState.markHeld_spend (s' := { s with marks := s.marks.set i (r.spend a) }) hi hfl ha rfl q
  | release hi _ _ _ e =>
    subst e; unfold GState.markHeld; dsimp only
    rw [Nat.add_zero]; refine sum_map_set (fun r => r.foreign q) _ _ hi ?_; rfl
  | erase hi hfl hp _ _ e =>
    subst e; unfold GState.markHeld
    have := sum_map_eraseIdx (fun r => r.foreign q) _ _ hi
    simp only [Marking.foreign_failed hfl, hp] at this; simp only; omega

/-- A failed marking's cleanup deletes only what its deletion starts on. -/
theorem MarkCleanup.D_sub {c : Nat → Nat} {s s' : GState} (h : MarkCleanup A c s s') {x : Nat}
    (hx : x ∈ s.D) : x ∈ s'.D := by
  cases h with
  | spendLive _ _ _ hp => exact (show s'.D = s.D from hp.2.2.1) ▸ hx
  | spendDel _ _ _ hd =>
    rw [(hd.consuming (single_self _)).2.2]; exact List.mem_cons_of_mem _ hx
  | release _ _ _ _ e => subst e; exact hx
  | erase _ _ _ _ _ e => subst e; exact hx

/-- What a failed marking's cleanup leaves reserved, the deletions do not
reach after it: its deletion's start releases what it reaches. -/
theorem MarkCleanup.reserved_notDel {c : Nat → Nat} {s s' : GState} (h : MarkCleanup A c s s')
    (hnd : ∀ x, s.Reserved x → ¬ s.DelReach x) {x : Nat} (hx : s'.Reserved x) : ¬ s'.DelReach x := by
  have hback := fun {P roots : Nat → Prop} {z : Nat} (hz : OwnedReach s'.V.heap s'.L P roots z) =>
    h.reach_back hz
  have hx0 := h.reserved_back hx
  cases h with
  | spendLive _ _ _ hp =>
    intro hr
    have e : s'.D = s.D := hp.2.2.1
    have hr' : OwnedReach s'.V.heap s'.L (fun _ => True) (· ∈ s.D) x := by rw [← e]; exact hr
    exact hnd x hx0 (hback hr')
  | spendDel _ _ _ _ _ _ _ hm =>
    obtain ⟨q', hq', hxq⟩ := hx
    rw [hm] at hq'
    obtain ⟨q, -, rfl⟩ := List.mem_map.mp hq'
    simp only [List.mem_filter, decide_eq_true_eq] at hxq
    exact hxq.2
  | release _ _ _ _ e => subst e; exact hnd x hx0
  | erase _ _ _ _ _ e => subst e; exact hnd x hx0

/-- A step another thread takes, relative to the call's protected
objects `Q`, consuming the thread's references `c` and producing `p`:
- a modelled RC primitive (`EnvPrim`; its skipped increments are of
  untracked counts, `Prim.skipsUntracked`);
- a marking (`EnvMark`) whose marked objects are outside `Q` (the
  quiescence premise: no other thread reaches the marked graph, and the
  caller reaches `Q`) and have no `stale` slot (the traversal follows
  every slot of what it marks, so a slot whose ownership is elsewhere,
  mid `lean_ctor_release` or a reset cell's, is not in a graph being
  marked: its holder is in the middle of an operation on it, and marks
  nothing meanwhile; a deletion's node is not reached by a reference),
  and whose marked objects refer to no `Marked` object (a split
  marking's, shared by count and not yet published). The objects a
  whole marking only reads, its root when shared and the shared children
  of what it marks, are not access-checked: a read of a shared count
  changes nothing, the children are not `Marked` by the clause above,
  and a root marked by a split marking in progress is shared by count
  (`Discipline.markedShared`), so the marking marks nothing (`M = []`),
  an identity step on the heap, bytes and ledger;
- an assumed step (trusted, docs/TRUST.md): a write by another thread to
  objects it holds exclusively that is not an RC primitive (a
  constructor's fields being set, an in-place update after
  `ensure_exclusive`), or the appearance of persistent objects that no
  allocator step makes: every object it changes was absent or held by
  that thread alone (`GlobalExclusive` for its references `own`, among
  the threads'); an object it adds is apart from every object, pending
  block and allocation record before it (`AllocView.Apart`), and it
  frees nothing (a free is a `Prim` or an `AllocStep`). It keeps the
  count of every object that stays (a count changes only by an RC
  primitive), the allocation records (`blocks`) and the pending blocks:
  an allocation through mimalloc, its initialisation and its
  publication are `AllocStep`s (`alloc`), not assumed, and it writes no
  byte of a pending block (another thread's raw blocks are written by
  `AllocStep.init`, and the call's and its caller's by no other
  thread). An object it adds
  is persistent (`m_rc = 0`) and each reference it holds is to a shared
  object off the deletion list: a compacted region read by
  `lean_compacted_region_read` (`compact.cpp`, `region_reader`;
  `module.cpp`, `read_module_data`) appears with its objects persistent
  and no marking, and its objects' references are to objects of the
  region, or of the regions it was compacted against (`dep_regions`,
  read before it, persistent too); a persistent object is never freed,
  so none is on the deletion list. The other objects that exist outside
  mimalloc's allocations are not steps: the image's static objects
  (EmitC's constants at `m_rc = 0`) are there from the program's load,
  but for a compiled module loaded during the run (`Lean.loadPlugin`,
  `lean_dynlib_load`'s `dlopen`, library/dynlib.cpp:70-86), whose static
  constants appear at once, persistent, with no allocation record: an
  assumed step,
  and a closed term initialised lazily is allocated through mimalloc
  and made persistent by a marking (`lean_mark_persistent`,
  `EnvMark.markPersistent`). It keeps the global invariant, the ledger and the deletion list (it is
  not an RC adjustment), and changes the threads' holdings by its own
  consumed and produced references. It keeps the layout of what other
  references see (trusted as its global invariant is): for any
  references `R` beside the ones it consumes (`R q + c q ≤ held q`), if
  every object `R` sees before it (`GState.Sees`, owning edges from
  `R`'s addresses and from shared objects) off the deletion list is
  encoded (`AllocView.LaidOff`), so is every one `R` sees after it,
  every object at an object address and disjoint from the others, its
  blocks and pending blocks well formed. The exceptions are the
  deletion list's nodes, whose headers the worklist has overwritten
  (`set_next` zeroes `m_rc` and `m_cs_sz`), and the objects `R` does
  not see: compiled code's stores in progress (a `lean_string_push`
  between overwriting the old NUL and writing `m_size`, lean.h:1642-1663)
  touch only its thread's private objects, unshared and reached by no
  reference but that thread's, which such an `R` does not see; a step
  that leaves such a store in progress consumes, and produces back, its
  thread's references to the object it writes, so that no `R` beside
  them sees it. That is a fact
  about encodings, not a byte frame: a byte no object's encoding pins
  (an array's unused capacity, say, the slot at `0x58` of an empty
  capacity-1 array at `0x40`) may change, even of an object in `Q`, and
  a compiler refinement must not rely on this step to keep any byte
  beyond the objects' encodings. As another thread's step (`OtherStep`)
  it is subject to the access rules on what it changes, a byte of an
  object's storage included (`GState.Changed`), so it keeps every byte
  of an unshared object the call or its caller holds
  (`OtherStep.held_kept`). These are
  the steps of the interference premise this file does not derive;
- a slot write (`SlotWrite`, by each kind's lifecycle) by another thread
  to an object it may share, not being deleted (an `IO.Ref`'s set, swap,
  take or put; not a get: a multi-threaded ref's is a window,
  `PendStep.getOpen`, a single-threaded one's a read and an increment,
  a persistent or stuck one's an unmodelled window, PREF and STREF; a
  thunk's forcing), on no ref with a get window
  open (the runtime's ref primitives spin while its slot is null), its
  header kept, of an object outside
  `Q`: one the caller does not retain, reading open get windows as their
  slots (`LRetained hf`), a shared ref
  the caller may retain whose exchange keeps what the caller's frame,
  and each suspended caller's in the retention policy `Ψ`
  (`RetPolicy`), retains of its multi-threaded protected objects, and,
  unless the word is kept, that no acquisition in flight borrows
  through (`RefSwapOK`; other threads do swap refs the caller holds), or a shared thunk (`isUnshared` false: a
  multi-threaded, sticky or persistent count), retained or not: a thunk
  the caller holds, which `lean_thunk_get` borrows, any other thread may
  claim and publish (`lean_thunk_get_core`'s atomic exchange and
  store), so what the caller retains only through its closure it may
  lose (`StableReach`, the discipline's retention, does not count that
  slot). Into a thunk the caller retains, what the stored reference
  reaches through owning edges is shared and no split marking's
  unpublished mark, as the call's own publication (`OwnStepM.thunk`):
  the winner marks the result first (`lean_mark_mt`, object.cpp:569),
  so the waiter that reads it reaches no single-threaded object. The
  transfers are per slot: every
  reference the old slots held is the thread's produced reference (`p`),
  every one the new slots hold is consumed (`c`, held), so a swap of a
  slot's value for the same value consumes the writer's reference and
  returns the slot's. No slot written is `stale`. A reference stored
  into a shared object (multi-threaded or persistent, `isUnshared`
  false) is to a shared one: a shared ref's or thunk's value is marked
  before it is stored (`lean_st_ref_put`'s and `lean_st_ref_swap`'s
  `lean_mark_mt` on `ref_maybe_mt`, io.cpp:1529-1603;
  `lean_thunk_get_core`'s on `!is_unshared(t)`, object.cpp:569; a
  `mark` step), and `lean_st_ref_get`'s write-back restores the value
  the ref held, shared as what a shared object holds is. A stuck
  single-threaded ref (`LEAN_RC_STUCK_ST` or below) takes the atomic
  path too, but is unshared: its value may be unshared (stored before
  its count stuck), and `lean_st_ref_get` writes it back unmarked, so
  the rule does not cover it. The ledger and the deletion
  list are kept, and the global invariant follows (`EnvStep.inv`, by
  `GlobalCount.setBody`). Its bytes: it writes only the object's own
  storage (`WritesOnly` of its extent: the runtime stores one word into
  `m_value` or `m_closure`), and an object encoded before it is encoded
  after it with its new slots (each a word, as the stored pointer or
  boxed scalar is); so the layout is kept (`EnvStep.laidOff`). It
  writes no byte unless its slots change: a write of the same word
  changes no byte, so a byte change is a change of the object, which
  `OtherStep`'s rule on what a step changes then covers. For an object
  encoded before it this is no further constraint (an encoded ref's
  encoding pins its every byte, `ObjAt.bytes_eq_of_ref`, and a thunk's
  writes change a slot, `SlotWrite.same`); it rules out a same-word
  write's byte change at an object the reader does not encode.
- an allocator step (`AllocStep`): another thread's block allocation,
  its writes inside the blocks it owns, an adoption, a free of a block
  it owns. Its bytes keep the layout off what the references beside its
  consumed ones do not see (`AllocStep.laidOff`, `RelyPublish.lean`):
  the adopted object is seen by none of them;
- a slot operation (`SlotAct`) by the thread holding its source, a
  `stale` source or one becoming one: an object off the deletion list,
  outside `Q`, that the caller does not retain, under the runtime's
  count guard for an in-place write (`Obj.SlotGuard`), whose
  edge is given up, whose slot is stored, copied over, or whose reset
  cell is retagged or has its scalars stored (`lean_ctor_release`,
  `lean_array_uset`, `lean_array_uswap`, `lean_st_ref_put`'s
  single-threaded path, the compiled reset and reuse). Its ledger
  changes only the `stale` entries from its source, as the action says,
  and the global invariant follows (`SlotAct.globalCount`); that the
  call does not see the source is `OtherStep`'s rule on `stale`
  entries. Its bytes are a slot write's: it writes only the object's
  own storage, and an object encoded before it is encoded after it;
  and it writes no byte unless the object changes, so `OtherStep`'s
  rule on what a step changes applies to it (a same-word store
  rewriting an array's unused capacity, which no encoding pins, is not
  this step; an assumed step may still change such a byte outside the
  pending blocks, as above, under `OtherStep`'s same rule);
- an in-place update (`UpdateStep`): a whole update of an object off the
  deletion list with no `stale` slot, outside `Q`, under the update's
  count guard (`Obj.UpdateGuard`), by the thread holding it: a slot's
  word exchanged for one the thread holds (a single-threaded thunk's
  forcing included), a reuse's retag and scalar stores, a scalar
  array's or a string's bytes (`UpdateAct`); a target whose last stable
  slot it empties reaches no multi-threaded object of `Q` through stable
  slots (`UpdateStep.keepQ`; a thunk's claim of its closure empties
  none). The
  call's own in-place updates are these steps too (`OwnStepM.update`),
  so the call's step is another call's;
- a deletion's step (`DelStep`), the markings unmarked at the deletion
  list after it (`Marking.unmark`: what a failed record marked enters the
  list only once no record reserves it, released by `MarkCleanup.release`
  or by the deletion start a `MarkCleanup.spendDel` is);
- a split marking's step (`MarkSplit`);
- a failed record's cleanup (`MarkCleanup`): a spend of a parked
  reference, by a drop freeing nothing or one starting a deletion, a
  release of what the parked references no longer reach, and the
  record's erase.
- an edge writer's step (`PendStep`): a paused
  `lean_copy_expand_array` or `lean_mk_array` starting, storing a slot
  before its increment (an `edgeInc` entry), resolving the outstanding
  increments, or finishing.
Every step but an allocator one keeps the storage tokens (`raw`,
`resv`).
Not a step: the completion of a pending task (`resolve_core`), by the
scheduler's worker, which reaches the task through its queue without a
reference (`lean_task_spawn`'s `keep_alive = false`). A pending task's
null `m_value` is not represented (`SlotWrite`), so a state of the
global invariant has none, and runs with a pending task are outside
this. Nor is the release of persistent storage while a call runs: a
compacted region's free (`lean_compacted_region_free`, as
`Environment.freeRegions` after an import) or a loaded module's
`dlclose` removes persistent objects, which no step here does, so a run
in which another thread does either, and its storage is then reused, is
outside this.
None of them is asked anything of the state after it about `Q` but a
slot write's ref exchange under `RefSwapOK`, whose premise
`RetPolicy.Keeps` asks that each level of `Ψ` and `(Q, hf)` keep its
multi-threaded objects retained through stable slots after the write (a
write cutting the last such path is not a step,
`RefSwapRetained.OnlyPath.not_ok`): that they leave `Q` as `Rely`
allows is not assumed but follows from the ownership discipline
(`Discipline`) and the rules of `OtherStep`. -/
inductive EnvStep (A : AddrProfile) (Ψ : RetPolicy) (Q : Nat → Prop) (hf : Nat → Nat) :
    (Nat → Nat) → (Nat → Nat) → GState → GState → Prop
  | prim {c p : Nat → Nat} {s s' : GState} : EnvPrim A c p s s' → EnvStep A Ψ Q hf c p s s'
  | mark {M : List Nat} {s s' : GState} : EnvMark A M s s'.V s'.rd s'.L → s'.held = s.held →
      s'.D = s.D → (∀ x ∈ M, ¬ Q x) → (∀ m ∈ M, ∀ x, s.L.count (.stale m x) = 0) →
      s'.dels = s.dels → s'.raw = s.raw → s'.resv = s.resv → s'.marks = s.marks →
      (∀ m ∈ M, ∀ o, s.V.heap m = some o → ∀ b ∈ o.2.refs, ¬ s.Marked b) → s'.pend = s.pend →
      EnvStep A Ψ Q hf (fun _ => 0) (fun _ => 0) s s'
  | assumed {c p own : Nat → Nat} {s s' : GState} : (∀ q, own q ≤ s.held q) →
      (∀ x, s'.V.heap x ≠ s.V.heap x → s.V.heap x = none ∨ GlobalExclusive s.V.heap s.held own s.L x) →
      s'.held = (fun q => s.held q + p q - c q) → (∀ q, c q ≤ s.held q) → (s.Inv → s'.Inv) →
      s'.L = s.L → s'.D = s.D → s'.dels = s.dels →
      (∀ x o', s.V.heap x = none → s'.V.heap x = some o' → s.V.Apart x o'.extent) →
      (∀ x o, s.V.heap x = some o → ∃ o', s'.V.heap x = some o') →
      s'.V.blocks = s.V.blocks → s'.V.pending = s.V.pending →
      (∀ x o o', s.V.heap x = some o → s'.V.heap x = some o' → o'.1.rc = o.1.rc) →
      (∀ x o', s.V.heap x = none → s'.V.heap x = some o' → o'.1.rc = 0 ∧
        ∀ z, 0 < o'.2.refs.count z →
          ∃ oz, s'.V.heap z = some oz ∧ isUnshared oz.1.rc = false ∧ z ∉ s.D ∧ ¬ s.Marked z) →
      (∀ R : Nat → Nat, (∀ q, R q + c q ≤ s.held q) →
        s.V.LaidOff A (fun a => a ∈ s.D ∨ ¬ s.Sees R a) s.rd →
        s'.V.LaidOff A (fun a => a ∈ s'.D ∨ ¬ s'.Sees R a) s'.rd) →
      (∀ b ∈ s.V.pending, ∀ x, b.1 ≤ x → x < b.1 + b.2 → s'.rd x = s.rd x) →
      s'.raw = s.raw → s'.resv = s.resv → s'.marks = s.marks → s'.pend = s.pend →
      EnvStep A Ψ Q hf c p s s'
  | write {c p : Nat → Nat} {s s' : GState} {x : Nat} {o : Obj} {b : ObjBody} :
      s.V.heap x = some o → SlotWrite o.2 b → x ∉ s.D → ¬ Q x →
      (¬ LRetained hf s x ∨ ((∃ size w, o.2 = .sealed .thunk size w) ∧ isUnshared o.1.rc = false ∧
        ∀ y z, 0 < c y → OwnedReach s.V.heap s.L (fun _ => True) (· = y) z →
          ∃ oz, s.V.heap z = some oz ∧ isUnshared oz.1.rc = false ∧ ¬ s.Marked z) ∨
        RefSwapOK Ψ Q hf c s x o b) →
      s'.V = { s.V with heap := s.V.heap.set x (o.1, b) } →
      (∀ y, c y = b.refs.count y) → (∀ y, p y = o.2.refs.count y) →
      (∀ y, c y ≤ s.held y) → s'.held = (fun y => s.held y + p y - c y) →
      (∀ y, s.L.count (.stale x y) = 0) → s'.L = s.L → s'.D = s.D → s'.dels = s.dels →
      (isUnshared o.1.rc = false →
        ∀ y, 0 < c y → ∃ oy, s.V.heap y = some oy ∧ isUnshared oy.1.rc = false ∧ ¬ s.Marked y) →
      WritesOnly s.rd s'.rd x o.extent → (ObjAt A s.rd x o → ObjAt A s'.rd x (o.1, b)) →
      s'.raw = s.raw → s'.resv = s.resv → (s'.rd = s.rd ∨ b ≠ o.2) → s'.marks = s.marks →
      s'.pend = s.pend → ((∃ size v, o.2 = .sealed .ref size v) → ∀ op ∈ s.pend, op.getWord? x = none) →
      EnvStep A Ψ Q hf c p s s'
  | del {c : Nat → Nat} {s s' : GState} : DelStep A c s s' → s'.raw = s.raw → s'.resv = s.resv →
      s'.marks = s.marks.map (Marking.unmark s'.D) → s'.pend = s.pend →
      EnvStep A Ψ Q hf c (fun _ => 0) s s'
  | alloc {c p : Nat → Nat} {s s' : GState} : AllocStep A c p s s' → s'.marks = s.marks →
      s'.pend = s.pend → EnvStep A Ψ Q hf c p s s'
  | slot {c p : Nat → Nat} {s s' : GState} {y : Nat} {o o' : Obj} :
      s.V.heap y = some o → SlotAct y o s.L o' s'.L c p → y ∉ s.D → ¬ Q y → ¬ LRetained hf s y →
      o.SlotGuard → s'.V = { s.V with heap := s.V.heap.set y o' } →
      (∀ q, c q ≤ s.held q) → s'.held = (fun q => s.held q + p q - c q) →
      s'.D = s.D → s'.dels = s.dels →
      WritesOnly s.rd s'.rd y o.extent → (ObjAt A s.rd y o → ObjAt A s'.rd y o') →
      s'.raw = s.raw → s'.resv = s.resv → (s'.rd = s.rd ∨ o' ≠ o) → s'.marks = s.marks →
      s'.pend = s.pend → EnvStep A Ψ Q hf c p s s'
  | walk {s s' : GState} : MarkSplit A Q s s' → EnvStep A Ψ Q hf (fun _ => 0) (fun _ => 0) s s'
  | update {c p : Nat → Nat} {s s' : GState} {y : Nat} {o o' : Obj} :
      UpdateStep A Q c p s s' y o o' → EnvStep A Ψ Q hf c p s s'
  | cleanup {c : Nat → Nat} {s s' : GState} : MarkCleanup A c s s' → EnvStep A Ψ Q hf c (fun _ => 0) s s'
  | pending {c p : Nat → Nat} {s s' : GState} : PendStep A c p s s' →
      (∀ x w b l, s'.pend.count (.refGet x w b l) ≠ s.pend.count (.refGet x w b l) → ¬ Q x) →
      EnvStep A Ψ Q hf c p s s'

theorem EnvStep.inv {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : GState} (h : EnvStep A Ψ Q hf c p s s')
    (hinv : s.Inv) (hsh : s.DelShape) : s'.Inv := by
  cases h with
  | del h => exact h.inv hinv hsh
  | alloc h => exact h.inv hinv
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
  | slot hy ha _ _ _ _ hV hc hheld hD =>
    obtain ⟨hG, hblk⟩ := hinv
    unfold GState.Inv; rw [hV, hheld, hD]
    exact ⟨ha.globalCount hG hy hc, hblk⟩
  | walk h => exact h.inv hinv
  | update h => exact h.inv hinv
  | cleanup h => exact h.inv hinv hsh
  | pending h => exact h.inv hinv

/-- Only a split marking's step and a failed marking's cleanup change the
markings, but for the marks a deletion's step drops on entry to the
deletion list (`Marking.unmark`). -/
theorem EnvStep.marks_or {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : GState}
    (h : EnvStep A Ψ Q hf c p s s') :
    (∃ D, s'.marks = s.marks.map (Marking.unmark D)) ∨ (MarkSplit A Q s s' ∧ c = fun _ => 0) ∨
      MarkCleanup A c s s' := by
  cases h
  case prim hp => exact .inl ⟨[], by rw [Marking.map_unmark_nil]; exact hp.marks⟩
  case walk hw => exact .inr (.inl ⟨hw, rfl⟩)
  case cleanup hc => exact .inr (.inr hc)
  case del => exact .inl ⟨_, by assumption⟩
  case update hu => exact .inl ⟨[], by rw [Marking.map_unmark_nil]; exact hu.marks⟩
  case pending hw => exact .inl ⟨[], by rw [Marking.map_unmark_nil]; exact hw.kept.2.2.2.2⟩
  all_goals exact .inl ⟨[], by rw [Marking.map_unmark_nil]; assumption⟩

/-- A split marking's step keeps the operations in flight. -/
theorem MarkSplit.pend_eq {Q : Nat → Prop} {s s' : GState} (h : MarkSplit A Q s s') :
    s'.pend = s.pend := by
  cases h <;> assumption

/-- A failed marking's cleanup keeps the operations in flight. -/
theorem MarkCleanup.pend_eq {c : Nat → Nat} {s s' : GState} (h : MarkCleanup A c s s') :
    s'.pend = s.pend := by
  cases h with
  | spendLive _ _ _ hp => exact hp.pend
  | spendDel => assumption
  | release _ _ _ _ e => subst e; rfl
  | erase _ _ _ _ _ e => subst e; rfl

/-- **Only an operation's own step begins, advances or ends an operation
in flight**: every `EnvStep` but `EnvStep.pending` (a `PendStep`) keeps
`GState.pend`, each constructor stating it (a prim's `EnvPrim.pend`, an
update's `UpdateStep.pend`, a walk's `MarkSplit.pend_eq`, a cleanup's
`MarkCleanup.pend_eq`). -/
theorem EnvStep.pend_eq {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : GState}
    (h : EnvStep A Ψ Q hf c p s s') : s'.pend = s.pend ∨ PendStep A c p s s' := by
  cases h with
  | prim h => exact .inl h.pend
  | walk h => exact .inl h.pend_eq
  | update h => exact .inl h.pend
  | cleanup h => exact .inl h.pend_eq
  | pending h => exact .inr h
  | _ => exact .inl (by assumption)

/-- **No step opens or keeps a get window on a protected ref** from a state
with none: only a get's own step changes a window's record, and it
changes none on `Q` (`EnvStep.pending`'s premise). -/
theorem EnvStep.winNotQ {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : GState}
    (h : EnvStep A Ψ Q hf c p s s') (hq : ∀ x w b l, .refGet x w b l ∈ s.pend → ¬ Q x) :
    ∀ x w b l, .refGet x w b l ∈ s'.pend → ¬ Q x := by
  intro x w b l hm
  cases h with
  | prim h => rw [h.pend] at hm; exact hq x w b l hm
  | walk h => rw [h.pend_eq] at hm; exact hq x w b l hm
  | update h => rw [h.pend] at hm; exact hq x w b l hm
  | cleanup h => rw [h.pend_eq] at hm; exact hq x w b l hm
  | pending _ hg =>
    by_cases hc : s'.pend.count (.refGet x w b l) = s.pend.count (.refGet x w b l)
    · exact hq x w b l (List.count_pos_iff.1 (by rw [← hc]; exact List.count_pos_iff.2 hm))
    · exact hg x w b l hc
  | _ => rw [(by assumption : s'.pend = s.pend)] at hm; exact hq x w b l hm

/-- **Only a get's own step parks new word references** (`GState.winHeld`,
`PendStep.winHeld_up`): it consumes nothing and leaves the pending increments. -/
theorem EnvStep.winCredit {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : GState}
    (h : EnvStep A Ψ Q hf c p s s') (q : Nat) (hq : 0 < s'.winHeld q - s.winHeld q) :
    c q = 0 ∧ s'.L.count (.incPending q) = s.L.count (.incPending q) := by
  rcases h.pend_eq with e | hp
  · unfold GState.winHeld at hq; rw [e] at hq; omega
  · exact hp.winHeld_up (by omega)

/-- A step consuming a reference to `q` gets no credit there (`OtherStep.notPending`). -/
theorem EnvStep.winCredit_zero {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : GState}
    (h : EnvStep A Ψ Q hf c p s s') {q : Nat} (hc : 0 < c q) :
    min (p q) (s'.winHeld q - s.winHeld q) = 0 := by
  by_cases h0 : 0 < s'.winHeld q - s.winHeld q
  · exact absurd (h.winCredit q h0).1 (by omega)
  · omega

/-- A step changing the markings produces no reference. -/
theorem EnvStep.zero_of_marks {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : GState}
    (h : EnvStep A Ψ Q hf c p s s') (hne : s'.marks ≠ s.marks) : p = (fun _ => 0) := by
  cases h
  case prim hp => exact absurd hp.marks hne
  case walk => rfl
  case cleanup => rfl
  case del => rfl
  case update hu => exact absurd hu.marks hne
  case pending hw => exact absurd hw.kept.2.2.2.2 hne
  all_goals exact absurd (by assumption) hne

theorem EnvStep.held {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : GState}
    (h : EnvStep A Ψ Q hf c p s s') : ∀ q, s'.held q = s.held q + p q - c q := by
  cases h with
  | prim h => intro q; rw [h.2.1]
  | mark _ h1 _ _ => intro q; rw [h1]; rfl
  | assumed _ _ h1 _ _ _ _ _ _ _ _ _ _ _ => intro q; rw [h1]
  | write _ _ _ _ _ _ _ _ _ h1 _ _ _ _ => intro q; rw [h1]
  | del h => intro q; rw [h.held]; simp
  | alloc h => exact h.held
  | slot _ _ _ _ _ _ _ _ h1 => intro q; rw [h1]
  | walk h => intro q; rw [h.held]; rfl
  | update h => intro q; rw [h.held]
  | cleanup h => intro q; rw [h.held]; simp
  | pending h => intro q; rw [h.held_eq]

theorem EnvStep.consumed_le {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : GState}
    (h : EnvStep A Ψ Q hf c p s s') : ∀ q, c q ≤ s.held q := by
  cases h with
  | prim h => exact h.1.consumed_le
  | mark => intro q; exact Nat.zero_le _
  | assumed _ _ _ h _ _ _ _ _ _ _ _ _ _ => exact h
  | write _ _ _ _ _ _ _ _ h _ _ _ _ _ => exact h
  | del h => exact h.consumed_le
  | alloc h => exact h.consumed_le
  | slot _ _ _ _ _ _ _ h => exact h
  | walk => intro q; exact Nat.zero_le _
  | update h => exact h.consumed_le
  | cleanup h => exact h.consumed_le
  | pending h => exact h.consumed_le

theorem EnvStep.deleting {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : GState}
    (h : EnvStep A Ψ Q hf c p s s') : (s'.D = s.D ∧ s'.dels = s.dels) ∨ DelStep A c s s' := by
  cases h with
  | prim h => exact .inl ⟨h.2.2.1, h.dels⟩
  | mark _ _ h _ _ hd => exact .inl ⟨h, hd⟩
  | assumed _ _ _ _ _ _ h hd _ _ _ _ _ _ _ _ => exact .inl ⟨h, hd⟩
  | write _ _ _ _ _ _ _ _ _ _ _ _ h hd _ => exact .inl ⟨h, hd⟩
  | del h => exact .inr h
  | alloc h => exact .inl ⟨h.kept.2.1, h.kept.2.2⟩
  | slot _ _ _ _ _ _ _ _ _ h hd => exact .inl ⟨h, hd⟩
  | walk h => exact .inl ⟨h.kept.1, h.kept.2.1⟩
  | update h => exact .inl ⟨h.D, h.dels⟩
  | pending h => exact .inl ⟨h.kept.1, h.kept.2.1⟩
  | cleanup h =>
    cases h with
    | spendLive _ _ _ hp => exact .inl ⟨hp.2.2.1, hp.dels⟩
    | spendDel _ _ _ hd => exact .inr hd
    | release _ _ _ _ e => subst e; exact .inl ⟨rfl, rfl⟩
    | erase _ _ _ _ _ e => subst e; exact .inl ⟨rfl, rfl⟩

/-- A failed marking's cleanup changes no object's body. -/
theorem MarkCleanup.body {c : Nat → Nat} {s s' : GState} (h : MarkCleanup A c s s') {a : Nat}
    {o o' : Obj} (ho : s.V.heap a = some o) (ho' : s'.V.heap a = some o') : o'.2 = o.2 := by
  cases h with
  | spendLive _ _ _ hp =>
    obtain ⟨fresh, hmv⟩ := hp.1.rcMove
    rw [(hmv.2.2 a o o' ho ho').1]
  | spendDel _ _ _ hd => exact hd.body ho ho'
  | release _ _ _ _ e => subst e; rw [ho] at ho'; cases ho'; rfl
  | erase _ _ _ _ _ e => subst e; rw [ho] at ho'; cases ho'; rfl

/-- A cleanup is a failed marking's. -/
theorem MarkCleanup.failed {c : Nat → Nat} {s s' : GState} (h : MarkCleanup A c s s') :
    ∃ r ∈ s.marks, r.failed = true := by
  cases h with
  | spendLive hi hf => exact ⟨_, List.mem_of_getElem? hi, hf⟩
  | spendDel hi hf => exact ⟨_, List.mem_of_getElem? hi, hf⟩
  | release hi hf => exact ⟨_, List.mem_of_getElem? hi, hf⟩
  | erase hi hf => exact ⟨_, List.mem_of_getElem? hi, hf⟩

/-- A failed marking's cleanup moves a count as a multi-threaded step
may: a drop or a deletion's decrement, or none. -/
theorem MarkCleanup.mtMove {c : Nat → Nat} {s s' : GState} (h : MarkCleanup A c s s') {a : Nat}
    {o o' : Obj} (ho : s.V.heap a = some o) (ho' : s'.V.heap a = some o') :
    o' = ({ o.1 with rc := o'.1.rc }, o.2) ∧ MtMove o.1.rc o'.1.rc := by
  cases h with
  | spendLive _ _ _ hp =>
    obtain ⟨fresh, hmv⟩ := hp.1.rcMove
    exact hmv.2.2 a o o' ho ho'
  | spendDel _ _ _ hdl =>
    rcases hdl.heap a with e | ⟨o₁, rc', h₁, h₂, hdec⟩ | e
    · rw [e, ho] at ho'; cases ho'; exact ⟨rfl, MtMove.refl _⟩
    · rw [ho] at h₁; cases h₁; rw [h₂] at ho'; cases ho'; exact ⟨rfl, mtMove_decRef hdec⟩
    · rw [e] at ho'; cases ho'
  | release _ _ _ _ e => subst e; rw [ho] at ho'; cases ho'; exact ⟨rfl, MtMove.refl _⟩
  | erase _ _ _ _ _ e => subst e; rw [ho] at ho'; cases ho'; exact ⟨rfl, MtMove.refl _⟩

/-- A failed marking's cleanup keeps an allocated object's body and
`stale` entries: it spends a reference without freeing, or starts a
deletion, or edits the markings alone. -/
theorem MarkCleanup.keeps {c : Nat → Nat} {s s' : GState} (h : MarkCleanup A c s s') {b : Nat}
    (hb : (s.V.heap b).isSome) :
    (s.V.heap b).map Prod.snd = (s'.V.heap b).map Prod.snd ∧
      ∀ a, s'.L.count (.stale b a) = s.L.count (.stale b a) := by
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp hb
  obtain ⟨o', ho'⟩ := Option.isSome_iff_exists.mp (h.isSome hb)
  refine ⟨by rw [ho, ho']; simp only [Option.map_some, h.body ho ho'], fun a => ?_⟩
  cases h with
  | spendLive _ _ _ hp => exact (hp.1.ledger (R := fun _ => False)).stale (by rw [ho']; rfl) a
  | spendDel _ _ _ hd => rw [(hd.consuming (single_self _)).2.1]
  | release _ _ _ _ e => subst e; rfl
  | erase _ _ _ _ _ e => subst e; rfl

/-- An operation in flight's step's ledger (`PendStep`): pending
increments (`edgeInc`, `incPending`) go and come, skipped ones
(`skippedInc`) come, every other entry stays. -/
def PendLedger (L L' : List InFlight) : Prop :=
  ∃ L₀ E E', L.Perm (L₀ ++ E) ∧ L'.Perm (L₀ ++ E') ∧
    (∀ x ∈ E, (∃ r a, x = .edgeInc r a) ∨ ∃ a, x = .incPending a) ∧
    ∀ x ∈ E', (∃ r a, x = .edgeInc r a) ∨ (∃ a, x = .incPending a) ∨ ∃ a, x = .skippedInc a

/-- The entries an operation in flight's step does not touch. -/
def InFlight.Untouched (x : InFlight) : Prop :=
  (∀ r a, x ≠ .edgeInc r a) ∧ (∀ a, x ≠ .incPending a) ∧ ∀ a, x ≠ .skippedInc a

theorem PendLedger.count_eq {L L' : List InFlight} (h : PendLedger L L') {x : InFlight}
    (hx : x.Untouched) : L'.count x = L.count x := by
  obtain ⟨he, hi, hs⟩ := hx
  obtain ⟨L₀, E, E', hp, hp', hE, hE'⟩ := h
  rw [hp.count_eq, hp'.count_eq, List.count_append, List.count_append,
    List.count_eq_zero_of_not_mem (l := E) (fun hm => by
      rcases hE _ hm with ⟨r, a, e⟩ | ⟨a, e⟩
      · exact he r a e
      · exact hi a e),
    List.count_eq_zero_of_not_mem (l := E') (fun hm => by
      rcases hE' _ hm with ⟨r, a, e⟩ | ⟨a, e⟩ | ⟨a, e⟩
      · exact he r a e
      · exact hi a e
      · exact hs a e)]

theorem PendLedger.skipped_le {L L' : List InFlight} (h : PendLedger L L') (a : Nat) :
    L.count (.skippedInc a) ≤ L'.count (.skippedInc a) := by
  obtain ⟨L₀, E, E', hp, hp', hE, hE'⟩ := h
  rw [hp.count_eq, hp'.count_eq, List.count_append, List.count_append,
    List.count_eq_zero_of_not_mem (l := E) (fun hm => by
      rcases hE _ hm with ⟨r, b, e⟩ | ⟨b, e⟩ <;> cases e)]
  omega

/-- An operation in flight's step drops only pending increments. -/
theorem PendLedger.count_le {L L' : List InFlight} (h : PendLedger L L') {x : InFlight}
    (he : ∀ r a, x ≠ .edgeInc r a) (hi : ∀ a, x ≠ .incPending a) : L.count x ≤ L'.count x := by
  obtain ⟨L₀, E, E', hp, hp', hE, hE'⟩ := h
  rw [hp.count_eq, hp'.count_eq, List.count_append, List.count_append,
    List.count_eq_zero_of_not_mem (l := E) (fun hm => by
      rcases hE _ hm with ⟨r, b, e⟩ | ⟨b, e⟩
      · exact he r b e
      · exact hi b e)]
  omega

theorem PendLedger.mem_back {L L' : List InFlight} (h : PendLedger L L') {x : InFlight}
    (hx : x.Untouched) (hm : x ∈ L') : x ∈ L :=
  List.count_pos_iff.mp (by rw [← h.count_eq hx]; exact List.count_pos_iff.mpr hm)

theorem InFlight.untouched_stale (y z : Nat) : (InFlight.stale y z).Untouched :=
  ⟨fun _ _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h)⟩

theorem InFlight.untouched_reset (a : Nat) (d : Int) : (InFlight.reset a d).Untouched :=
  ⟨fun _ _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h)⟩

/-- **What an edge writer's step does to the ledger and the bodies**: its
entries are a `PendLedger`'s, the bodies only gain references (a store's
slot), and a skipped increment only at a count the step leaves untracked. -/
theorem PendStep.ledger {c p : Nat → Nat} {s s' : GState} (h : PendStep A c p s s') :
    PendLedger s.L s'.L ∧
      (∀ y o o', s.V.heap y = some o → s'.V.heap y = some o' →
        (∃ size, o'.2 = .sealed .ref size [0]) ∨ ∀ z, o.2.refs.count z ≤ o'.2.refs.count z) ∧
      SkipsUntracked s.L s'.L s'.V.heap := by
  have refl : ∀ L, PendLedger L L := fun L =>
    ⟨L, [], [], by simp, by simp, by simp, by simp⟩
  have bodyEq : ∀ {V : AllocView}, s'.V = V → s.V = V → ∀ y o o', s.V.heap y = some o →
      s'.V.heap y = some o' →
        (∃ size, o'.2 = .sealed .ref size [0]) ∨ ∀ z, o.2.refs.count z ≤ o'.2.refs.count z :=
    fun h1 h2 y o o' ho ho' => .inr fun z => by rw [h1, ← h2, ho] at ho'; cases ho'; exact Nat.le_refl _
  cases h with
  | start _ _ _ _ _ _ _ _ _ _ _ _ _ _ hV _ hL =>
    rw [hL, hV]
    exact ⟨refl _, fun y o o' h1 h2 => .inr fun z => by rw [h1] at h2; cases h2; exact Nat.le_refl _,
      SkipsUntracked.refl _ _⟩
  | @store _ _ w hd cap xs a _ _ hx _ _ _ _ _ hV _ hL =>
    rw [hL, hV]
    refine ⟨?_, fun y o o' h1 h2 => .inr fun z => ?_, fun b ob hlt _ => ?_⟩
    · split
      · exact ⟨s.L, [], [.edgeInc w.dst a], by simp, .refl _, by simp, by simp⟩
      · exact refl _
    · by_cases e : y = w.dst
      · subst e; rw [hx] at h1; cases h1
        simp only [LeanHeap.set, ite_true, Option.some.injEq] at h2; subst h2
        show (ObjBody.array cap xs).refs.count z ≤ _
        rw [array_refs_append]; omega
      · simp only [LeanHeap.set, e, ite_false] at h2; rw [h1] at h2; cases h2; exact Nat.le_refl _
    · split at hlt
      · simp at hlt
      · exact absurd hlt (Nat.lt_irrefl _)
  | @resolve _ _ w a o L₀ _ _ _ _ _ ho hr _ _ _ hi hperm hL =>
    obtain ⟨o', ho', hV', -, -⟩ := hi
    rw [ho] at ho'; cases ho'
    rw [hL, hV']
    refine ⟨⟨L₀, _, _, hperm, .refl _, fun x hx => .inl ⟨_, _, List.eq_of_mem_replicate hx⟩,
        fun x hx => .inr (.inr ⟨_, List.eq_of_mem_replicate hx⟩)⟩,
      fun y o₁ o₁' h1 h2 => .inr fun z => ?_, fun b ob hlt hb => ?_⟩
    · simp only [LeanHeap.setRc] at h2
      split at h2
      · next e => subst e; rw [h1] at h2; simp at h2; subst h2; exact Nat.le_refl _
      · rw [h1] at h2; cases h2; exact Nat.le_refl _
    · rw [hperm.count_eq, List.count_append, List.count_append, List.count_replicate,
        List.count_replicate] at hlt
      simp only [beq_iff_eq, reduceCtorEq, ite_false, Nat.add_zero] at hlt
      split at hlt
      · next e =>
        have e : a = b := by simpa using e
        subst e
        simp only [LeanHeap.setRc, ite_true, ho, Option.map_some, Option.some.injEq] at hb
        subst hb
        exact incRefN_le_stickyDrop hr (by omega)
      · omega
  | finish _ _ _ _ _ hV _ _ hL =>
    rw [hL, hV]
    exact ⟨refl _, fun y o o' h1 h2 => .inr fun z => by rw [h1] at h2; cases h2; exact Nat.le_refl _,
      SkipsUntracked.refl _ _⟩
  | @begin _ _ a n _ _ _ _ _ _ _ _ _ hV _ _ hL =>
    rw [hL]
    refine ⟨⟨s.L, [], _, by simp, .refl _, by simp,
        fun x hx => .inr (.inl ⟨_, List.eq_of_mem_replicate hx⟩)⟩,
      bodyEq hV rfl, fun b ob hlt _ => ?_⟩
    rw [List.count_append, List.count_replicate] at hlt; simp at hlt
  | @commit _ _ a n _ o L₀ _ _ ho _ _ _ _ hi hperm hL =>
    obtain ⟨o', ho', hV', -, -⟩ := hi
    rw [ho] at ho'; cases ho'
    rw [hL]
    refine ⟨⟨L₀, _, [], hperm, by simp, fun x hx => .inr ⟨_, List.eq_of_mem_replicate hx⟩,
        by simp⟩, fun y o₁ o₁' h1 h2 => .inr fun z => ?_, fun b ob hlt _ => ?_⟩
    · rw [hV'] at h2; simp only [LeanHeap.setRc] at h2
      split at h2
      · next e => subst e; rw [h1] at h2; simp at h2; subst h2; exact Nat.le_refl _
      · rw [h1] at h2; cases h2; exact Nat.le_refl _
    · rw [hperm.count_eq, List.count_append, List.count_replicate] at hlt; simp at hlt
  | @getOpen _ _ x w hd size _ hx _ _ _ _ _ _ _ hV _ hL =>
    rw [hL]
    refine ⟨refl _, fun y o o' h1 h2 => ?_, SkipsUntracked.refl _ _⟩
    rw [hV] at h2
    by_cases e : y = x
    · subst e; simp only [LeanHeap.set, ite_true, Option.some.injEq] at h2; subst h2
      exact .inl ⟨size, rfl⟩
    · simp only [LeanHeap.set, e, ite_false] at h2; rw [h1] at h2; cases h2
      exact .inr fun _ => Nat.le_refl _
  | @getInc _ _ x w _ _ hsc hpt =>
    by_cases hs : IsScalar w
    · obtain ⟨hV, -, hL⟩ := hsc hs
      rw [hL]; exact ⟨refl _, bodyEq hV rfl, SkipsUntracked.refl _ _⟩
    · obtain ⟨o, -, ho, hr, -, -, hi, hL⟩ := hpt hs
      obtain ⟨o', ho', hV', -, -⟩ := hi
      rw [ho] at ho'; cases ho'
      rw [hL, hV']
      refine ⟨⟨s.L, [], _, by simp, .refl _, by simp,
          fun x hx => .inr (.inr ⟨_, List.eq_of_mem_replicate hx⟩)⟩,
        fun y o₁ o₁' h1 h2 => .inr fun z => ?_, fun b ob hlt hb => ?_⟩
      · simp only [LeanHeap.setRc] at h2
        split at h2
        · next e => subst e; rw [h1] at h2; simp at h2; subst h2; exact Nat.le_refl _
        · rw [h1] at h2; cases h2; exact Nat.le_refl _
      · rw [List.count_append, List.count_replicate] at hlt
        split at hlt
        · next e =>
          have hpos : 0 < incSkipped o.1.rc 1 := by omega
          have e : w = b := by simpa using e
          subst e
          simp only [LeanHeap.setRc, ite_true, ho, Option.map_some, Option.some.injEq] at hb
          subst hb
          exact incRefN_le_stickyDrop hr hpos
        · omega
  | @getClose _ _ x w hd size _ _ hx _ _ _ hV _ hL =>
    rw [hL]
    refine ⟨refl _, fun y o o' h1 h2 => .inr fun z => ?_, SkipsUntracked.refl _ _⟩
    rw [hV] at h2
    by_cases e : y = x
    · subst e; rw [hx] at h1; cases h1
      exact (ObjBody.ref_null_refs_count size z).symm ▸ Nat.zero_le _
    · simp only [LeanHeap.set, e, ite_false] at h2; rw [h1] at h2; cases h2; exact Nat.le_refl _

/-- Another thread's step's ledger: a `LedgerStepD` adding corrections
of objects outside `Q` alone (a marking's, of what it marks at a count it
resets, `markMtResets`), `stale`
entries only from objects being deleted (a deletion's), or a slot
operation's (`EnvStep.slot`), changing only the `stale` entries of its
source, one off the deletion list, outside `Q` and not retained, whose
owning edges after it are at most those before it and the references
it consumes, the rest of the heap kept; recording skipped increments
only at untracked counts. -/
theorem EnvStep.ledger {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : GState}
    (h : EnvStep A Ψ Q hf c p s s') (hsh : s.DelShape) : ∃ R : Nat → Prop,
      (∀ a, R a → ¬ Q a ∧ (s.V.heap a).any (markMtResets ·.1.rc) = true) ∧
      (LedgerStepD R (· ∈ s.D) s.L s'.L s'.V.heap ∨
        (∃ y o o', y ∉ s.D ∧ ¬ Q y ∧ ¬ Retained hf s y ∧ s.V.heap y = some o ∧
          s'.V.heap y = some o' ∧ (∀ x, x ≠ y → s'.V.heap x = s.V.heap x) ∧
          (∀ z, o'.2.refs.count z + s.L.count (.stale y z) ≤
            o.2.refs.count z + c z + s'.L.count (.stale y z)) ∧
          ∀ x : InFlight, (∀ z, x ≠ .stale y z) → s'.L.count x = s.L.count x) ∨
        (PendStep A c p s s' ∧ PendLedger s.L s'.L ∧
          ∀ y o o', s.V.heap y = some o → s'.V.heap y = some o' →
            (∃ size, o'.2 = .sealed .ref size [0]) ∨ ∀ z, o.2.refs.count z ≤ o'.2.refs.count z)) ∧
      SkipsUntracked s.L s'.L s'.V.heap := by
  cases h with
  | pending h =>
    obtain ⟨h1, h2, h3⟩ := h.ledger
    exact ⟨fun _ => False, fun _ h => h.elim, .inr (.inr ⟨h, h1, h2⟩), h3⟩
  | prim h => exact ⟨fun _ => False, fun _ h => h.elim, .inl (.inl h.1.ledger), h.1.skipsUntracked⟩
  | mark hm _ _ hQ =>
    exact ⟨_, fun a ha => ⟨hQ a ha.1, ha.2⟩, .inl (.inl hm.ledgerReset), hm.ledger.2⟩
  | assumed _ _ _ _ _ h _ _ _ _ _ _ _ _ =>
    rw [h]; exact ⟨fun _ => False, fun _ h => h.elim, .inl (.inl (.refl _ _)), .refl _ _⟩
  | write _ _ _ _ _ _ _ _ _ _ _ h _ _ =>
    rw [h]; exact ⟨fun _ => False, fun _ h => h.elim, .inl (.inl (.refl _ _)), .refl _ _⟩
  | del h => exact ⟨fun _ => False, fun _ h => h.elim, .inl (h.ledger hsh).1, (h.ledger hsh).2⟩
  | alloc h =>
    rw [h.kept.1]; exact ⟨fun _ => False, fun _ h => h.elim, .inl (.inl (.refl _ _)), .refl _ _⟩
  | update h =>
    rw [h.ledger]; exact ⟨fun _ => False, fun _ h => h.elim, .inl (.inl (.refl _ _)), .refl _ _⟩
  | @slot _ _ _ _ y o o' hy ha hyD hQ hR _ hV =>
    have hy' : s'.V.heap y = some o' := by rw [hV]; simp [LeanHeap.set]
    refine ⟨fun _ => False, fun _ h => h.elim,
      .inr (.inl ⟨y, o, o', hyD, hQ, fun h => hR h.lretained, hy, hy', fun x hx => by rw [hV]; simp [LeanHeap.set, hx],
        fun z => by have := ha.balance z; omega, fun x hx => ha.count_other hx⟩),
      fun a _ hlt _ => ?_⟩
    rw [ha.count_other fun z e => by cases e] at hlt; exact absurd hlt (Nat.lt_irrefl _)
  | walk h =>
    obtain ⟨N, hw⟩ := h.writes
    exact ⟨_, fun a ha => ⟨(hw.2.1 a ha.1).1, ha.2⟩, .inl (.inl hw.ledgerReset), hw.ledger.2⟩
  | cleanup h =>
    cases h with
    | spendLive _ _ _ h =>
      exact ⟨fun _ => False, fun _ h => h.elim, .inl (.inl h.1.ledger), h.1.skipsUntracked⟩
    | spendDel _ _ _ h =>
      exact ⟨fun _ => False, fun _ h => h.elim, .inl (h.ledger hsh).1, (h.ledger hsh).2⟩
    | release _ _ _ _ e =>
      subst e; exact ⟨fun _ => False, fun _ h => h.elim, .inl (.inl (.refl _ _)), .refl _ _⟩
    | erase _ _ _ _ _ e =>
      subst e; exact ⟨fun _ => False, fun _ h => h.elim, .inl (.inl (.refl _ _)), .refl _ _⟩

/-- Another thread's step begins and ends no acquisition. -/
theorem EnvStep.incPending_eq {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : GState}
    (h : EnvStep A Ψ Q hf c p s s') (hsh : s.DelShape) (hp : s'.pend = s.pend) (a : Nat) :
    s'.L.count (.incPending a) = s.L.count (.incPending a) := by
  obtain ⟨R, -, hL | ⟨_, _, _, -, -, -, -, -, -, -, hc⟩ | ⟨hW, -⟩, -⟩ := h.ledger hsh
  · exact hL.incPending a
  · exact hc _ fun _ h => by cases h
  · exact absurd hp hW.pend_ne

/-- **Another thread's step but an operation in flight's adds no undercounting
correction of an object it leaves at count 1**: each source-less entry about
`a` of negative weight after it was there before it. A pending increment
begins and an edge is written before its increment only in an operation in
flight's step; a skipped increment is recorded only at an untracked count,
and a marking's correction only of an object it resets, none at count 1. -/
theorem EnvStep.negSrcless_back {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : GState}
    (h : EnvStep A Ψ Q hf c p s s') (hsh : s.DelShape) (hp : s'.pend = s.pend) {a : Nat} {o : Obj}
    (ho : s.V.heap a = some o) (hrc : o.1.rc = 1) (ho' : s'.V.heap a = some o) :
    ∀ x ∈ s'.L, x.target = a → x.src = none → x.weight < 0 → x ∈ s.L := by
  obtain ⟨R, hRQ, hL | ⟨y₀, _, _, -, -, -, -, -, -, -, hc⟩ | ⟨hW, -⟩, hsk⟩ := h.ledger hsh
  · have hR : ¬ R a := fun hR => by
      have := (hRQ a hR).2; rw [ho] at this; simp [markMtResets, hrc] at this
      exact absurd this (by decide)
    exact hL.negSrcless_back hsk hR ho' (by rw [hrc]; decide)
  · intro x hx _ hxs _
    have hns : ∀ z, x ≠ .stale y₀ z := fun z e => by rw [e] at hxs; cases hxs
    exact List.count_pos_iff.mp (by rw [← hc x hns]; exact List.count_pos_iff.mpr hx)
  · exact absurd hp hW.pend_ne

/-- An operation in flight's step adds pending acquisitions only as references
it produces (an acquisition's `begin`). -/
theorem PendStep.incPending_le {c p : Nat → Nat} {s s' : GState} (h : PendStep A c p s s') (q : Nat) :
    s'.L.count (.incPending q) ≤ s.L.count (.incPending q) + p q := by
  cases h with
  | start _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hL => rw [hL]; omega
  | store _ _ _ _ _ _ _ _ _ _ hL =>
    rw [hL]; split
    · rw [List.count_append]; simp
    · omega
  | resolve _ _ _ _ _ _ _ _ _ _ _ hperm hL =>
    rw [hL, hperm.count_eq, List.count_append, List.count_append, List.count_replicate,
      List.count_replicate]; simp
  | finish _ _ _ _ _ _ _ _ hL => rw [hL]; omega
  | begin _ _ _ _ _ _ _ _ _ _ hL =>
    rw [hL, List.count_append, List.count_replicate]
    split
    · next e => simp only [beq_iff_eq, InFlight.incPending.injEq] at e; subst e; simp
    · simp
  | commit _ _ _ _ _ _ _ _ hperm hL =>
    rw [hL, hperm.count_eq, List.count_append]; omega
  | getOpen _ _ _ _ _ _ _ _ _ _ hL => rw [hL]; omega
  | @getInc _ _ _ w _ _ hsc hpt =>
    by_cases hs : IsScalar w
    · rw [(hsc hs).2.2]; omega
    · obtain ⟨_, -, -, -, -, -, -, hL⟩ := hpt hs
      rw [hL, List.count_append, List.count_replicate]; simp
  | getClose _ _ _ _ _ _ _ hL => rw [hL]; omega

/-- Another thread's step adds pending acquisitions only as references it
produces. -/
theorem EnvStep.incPending_le {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : GState}
    (h : EnvStep A Ψ Q hf c p s s') (hsh : s.DelShape) (q : Nat) :
    s'.L.count (.incPending q) ≤ s.L.count (.incPending q) + p q := by
  obtain ⟨R, -, hL | ⟨_, _, _, -, -, -, -, -, -, -, hc⟩ | ⟨hP, -⟩, -⟩ := h.ledger hsh
  · rw [hL.incPending q]; omega
  · rw [hc _ fun _ h => by cases h]; omega
  · exact hP.incPending_le q

/-- Another thread's step but an edge writer's (one keeping the operations in
flight, `PendStep.pend_ne`) writes no edge before its increment, and
resolves none so written. -/
theorem EnvStep.edgeInc_eq {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : GState}
    (h : EnvStep A Ψ Q hf c p s s') (hsh : s.DelShape) (hp : s'.pend = s.pend) (r a : Nat) :
    s'.L.count (.edgeInc r a) = s.L.count (.edgeInc r a) := by
  obtain ⟨R, -, hL | ⟨_, _, _, -, -, -, -, -, -, -, hc⟩ | ⟨hW, -⟩, -⟩ := h.ledger hsh
  · exact hL.edgeInc r a
  · exact hc _ fun _ h => by cases h
  · exact absurd hp hW.pend_ne

/-- Another thread's step adds no correction of an object of `Q`. -/
theorem EnvStep.reset_back {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : GState}
    (h : EnvStep A Ψ Q hf c p s s') (hsh : s.DelShape) {a : Nat} (hq : Q a) {d : Int}
    (hx : .reset a d ∈ s'.L) : .reset a d ∈ s.L := by
  obtain ⟨R, hRQ, hL | ⟨_, _, _, -, -, -, -, -, -, -, hc⟩ | ⟨-, hW, -⟩, -⟩ := h.ledger hsh
  · exact hL.reset (fun hR => (hRQ a hR).1 hq) hx
  · have := List.count_pos_iff.mpr hx
    rw [hc _ fun _ h => by cases h] at this
    exact List.count_pos_iff.mp this
  · exact hW.mem_back (InFlight.untouched_reset _ _) hx

/-! ## Undercounted objects are untracked

The ledger's lasting corrections that leave a count short of its
references, a skipped increment (`skippedInc`) or a negative `reset`
(`Undercounts`), are recorded only of objects at counts the runtime does
not track: `lean_inc_ref_n` skips only at a frozen count, and
`lean_mark_mt` resets only to `LEAN_RC_STICKY`. No step makes an untracked
count tracked again: a persistent count is kept, a frozen one is only
lowered (an increment) or kept (a drop's `lean_is_never_freed` test), a
stuck one is marked up to `LEAN_RC_STICKY`, and `lean_mark_persistent`
writes 0. (Each modelled drop is whole, its test and write one step; a
runtime drop that passed `lean_is_never_freed` before an increment froze
the count, and commits after, raises the frozen count, by one at
`LEAN_RC_STICKY` with one drop pending: these lemmas do not cover that
interleaving, which is bounded only by the no-thaw clause of the trusted
margin, `Headroom.lean`, keeping an undercounted count at or below
`LEAN_RC_STICKY_DROP` once its pending drops commit.) So every undercounted
object is untracked
(`GState.LedgerWF`), at every state of a run (`EnvStep.ledgerWF`,
`OwnStepM.ledgerWF`). An object absent before a step has no such entry
(`GlobalCount.target_live`), so an adoption at a reused address starts
clean. -/

/-- **The ledger's corrections are well formed** (trusted, docs/TRUST.md; the
`Discipline` field `ledgerWF`): every allocated object the ledger undercounts
(`Undercounts`: a skipped increment, or a `reset` of negative weight) is at a
count with no logical count (`RcKind.logical`: persistent, or multi-threaded at
`LEAN_RC_STICKY_DROP` or below, or overflowed single-threaded), whatever the
protected objects; and no `reset` entry has weight 0 (`markResetLedger` records
a reset only when the frozen count differs from the references). Neither is
enforced by the global invariant (`GlobalCount`'s balance, which reads the
frozen and sticky-drop bands too through `rawCount`, and its other checks,
such as a source's slot bound, admit a negative `reset` or a `skippedInc` of an
object at a tracked count that balances, and a `reset` of weight 0:
`tests/LeanObjectModelTests/RelySteps.lean`, `inv_t`, `inv_skip`, `inv_zero`); both hold of the ledgers the modelled
steps leave (`EnvStep.ledgerWF`). A persistent object may be undercounted: a
quiescent `lean_mark_persistent` rewrites a frozen count to 0 and keeps the
ledger. -/
structure GState.LedgerWF (g : GState) : Prop where
  /-- No undercounted object has a logical count. -/
  undercount : ∀ a o, g.V.heap a = some o → Undercounts g.L a → (rcKind o.1.rc).logical = none
  /-- No correction of weight 0. -/
  resetNonzero : ∀ a d, InFlight.reset a d ∈ g.L → d ≠ 0

/-- A count has no logical value exactly when it is persistent or at
most `LEAN_RC_STICKY_DROP` (sticky-drop, frozen or stuck). -/
theorem logical_none_iff {rc : Int} :
    (rcKind rc).logical = none ↔ rc = 0 ∨ rc ≤ Layout.rcStickyDrop := by
  unfold rcKind
  by_cases h1 : 0 < rc
  · have : Layout.rcStickyDrop < 0 := by decide
    simp only [h1, ite_true, RcKind.logical, reduceCtorEq, false_iff]; omega
  by_cases h2 : rc = 0
  · simp [h2, RcKind.logical]
  by_cases h3 : Layout.rcStickyDrop < rc
  · simp only [h1, h2, h3, ite_true, ite_false, RcKind.logical, reduceCtorEq, false_iff]
    simp only [false_or, Int.not_le]; exact h3
  simp only [h1, h2, h3, ite_false]
  constructor
  · intro _; omega
  · intro _; split <;> (try split) <;> rfl

/-- A count at `LEAN_RC_STICKY_DROP` or below has no logical count. -/
theorem untracked_of_le {rc : Int} (h : rc ≤ Layout.rcStickyDrop) : (rcKind rc).logical = none :=
  logical_none_iff.mpr (.inr h)

/-- A count move keeping a multi-threaded count multi-threaded, and a persistent
one persistent, keeps an untracked count untracked. -/
theorem MtMove.untracked {rc rc' : Int} (hm : MtMove rc rc') (h0 : rc = 0 → rc' = 0)
    (h : (rcKind rc).logical = none) : (rcKind rc').logical = none := by
  rcases logical_none_iff.mp h with h | h
  · exact logical_none_iff.mpr (.inl (h0 h))
  · have hn : rc < 0 := by simp only [Layout.rcStickyDrop, Layout.intMin] at h; omega
    exact untracked_of_le (Int.le_trans ((hm hn).2.2 h) h)

/-- A heap move keeps every untracked count untracked (not trusted: a proof
device). -/
def KeepsUntracked (H H' : LeanHeap) : Prop :=
  ∀ a o o', H a = some o → H' a = some o' → (rcKind o.1.rc).logical = none →
    (rcKind o'.1.rc).logical = none

theorem KeepsUntracked.refl (H : LeanHeap) : KeepsUntracked H H := fun _ o o' h h' hn => by
  rw [h] at h'; cases h'; exact hn

/-- A count update (`RCMove`) keeps every untracked count untracked. -/
theorem RCMove.keepsUntracked {H H' : LeanHeap} {f : Nat → Prop} (h : RCMove H H' f) :
    KeepsUntracked H H' := fun a o o' ho ho' hn => by
  by_cases h0 : o.1.rc = 0
  · rw [h.2.1 a o ho h0, ho] at ho'; cases ho'; exact hn
  · exact (h.2.2 a o o' ho ho').2.untracked (fun e => absurd e h0) hn

/-- A drop keeps an untracked count untracked: it writes nothing at a frozen or
persistent count. -/
theorem decRef_keepsUntracked {rc rc' : Int} (h : decRef rc = some rc') (hn : (rcKind rc).logical = none) :
    (rcKind rc').logical = none :=
  (mtMove_decRef h).untracked (fun e => by subst e; simp [decRef] at h; omega) hn

/-- `lean_mark_mt`'s rewrite keeps an untracked count untracked: a stuck count
becomes `LEAN_RC_STICKY`, a persistent one is not marked (and stays 0). -/
theorem markMtRc_untracked {rc : Int} (h : (rcKind rc).logical = none) :
    (rcKind (markMtRc rc)).logical = none := by
  unfold markMtRc
  split
  · exact untracked_of_le (by decide)
  · rcases logical_none_iff.mp h with h | h
    · subst h; exact logical_none_iff.mpr (.inl rfl)
    · next hn =>
      have : Layout.rcStickyDrop < 0 := by decide
      exact absurd (.inl (by omega)) hn

/-- Rewriting counts by a function that keeps untracked counts untracked. -/
theorem LeanHeap.markRc_keepsUntracked {H : LeanHeap} {M : List Nat} {f : Int → Int}
    (hf : ∀ rc, (rcKind rc).logical = none → (rcKind (f rc)).logical = none) :
    KeepsUntracked H (H.markRc M f) := fun a o o' ho ho' hn => by
  obtain ⟨o₀, h0, -, -, -, -, hrc⟩ := LeanHeap.markRc_some ho'
  rw [ho] at h0; cases h0
  rw [hrc]; split
  · exact hf _ hn
  · exact hn

/-- The corrections a marking appends are nonzero, of objects it leaves at
`LEAN_RC_STICKY`. -/
theorem markResetLedger_new {H : LeanHeap} {S N : List Nat} {held : Nat → Nat} {L : List InFlight}
    {a : Nat} {d : Int} (hx : InFlight.reset a d ∈ markResetLedger H S held L N) :
    d ≠ 0 ∧ ∀ o', H.markRc N markMtRc a = some o' → (rcKind o'.1.rc).logical = none := by
  obtain ⟨c, hc, hr, hg, e⟩ := markResetLedger_mem hx
  cases e
  refine ⟨hg, fun o' ho' => ?_⟩
  obtain ⟨o, ho, -, -, -, -, hrc⟩ := LeanHeap.markRc_some ho'
  rw [ho] at hr
  simp only [Option.any_some] at hr
  have hr' : o.1.rc < 0 ∨ -o.1.rc ≤ Layout.rcStickyDrop := by simpa [markMtResets] using hr
  simp only [hrc, hc, ite_true, markMtRc, hr', ite_true]
  exact untracked_of_le (by decide)

/-- The corrections a step adds are nonzero, of objects it leaves untracked (not
trusted: a proof device). -/
def NewResetsUntracked (L L' : List InFlight) (H' : LeanHeap) : Prop :=
  ∀ a d, InFlight.reset a d ∈ L' → InFlight.reset a d ∉ L →
    d ≠ 0 ∧ ∀ o', H' a = some o' → (rcKind o'.1.rc).logical = none

theorem NewResetsUntracked.of_mem {L L' : List InFlight} {H' : LeanHeap}
    (h : ∀ a d, InFlight.reset a d ∈ L' → InFlight.reset a d ∈ L) : NewResetsUntracked L L' H' :=
  fun a d hx hn => absurd (h a d hx) hn

theorem NewResetsUntracked.refl (L : List InFlight) (H' : LeanHeap) : NewResetsUntracked L L H' :=
  .of_mem fun _ _ h => h

/-- A marking's writes and its corrections (`markResetLedger`). -/
theorem NewResetsUntracked.markRc {H : LeanHeap} {S N : List Nat} {held : Nat → Nat}
    {L : List InFlight} {H' : LeanHeap} (hH : H' = H.markRc N markMtRc) :
    NewResetsUntracked L (L ++ markResetLedger H S held L N) H' := fun a d hx hn => by
  rcases List.mem_append.mp hx with hx | hx
  · exact absurd hx hn
  · subst hH; exact markResetLedger_new hx

/-- A whole marking's corrections are nonzero, of objects it leaves untracked. -/
theorem EnvMark.newResets {M : List Nat} {s : GState} {V' : AllocView} {rd' : ByteReader}
    {L' : List InFlight} (h : EnvMark A M s V' rd' L') : NewResetsUntracked s.L L' V'.heap := by
  have hk := h.heap
  cases h with
  | markMt _ _ _ _ hM hm =>
    intro a d hx hn
    rcases List.mem_append.mp hx with hx | hx
    · exact absurd hx hn
    obtain ⟨hd0, hpost⟩ := markResetLedger_new hx
    refine ⟨hd0, fun o' ho' => ?_⟩
    rcases hk with e | e
    · rw [e] at ho'; exact hpost o' ho'
    · rw [e] at ho'
      obtain ⟨o, -, -, -, -, -, hrc⟩ := LeanHeap.markRc_some ho'
      rw [hrc]; split
      · exact logical_none_iff.mpr (.inl rfl)
      · next hc =>
        obtain ⟨c, hc', -, -, e⟩ := markResetLedger_mem hx
        cases e; exact absurd hc' hc
  | markPersistent => exact .refl _ _

/-- A split marking's step: its corrections are nonzero, of objects it leaves
at `LEAN_RC_STICKY`, and its writes keep untracked counts untracked. -/
theorem MarkSplit.newResets {Q : Nat → Prop} {s s' : GState} (h : MarkSplit A Q s s') :
    NewResetsUntracked s.L s'.L s'.V.heap ∧ KeepsUntracked s.V.heap s'.V.heap := by
  obtain ⟨N, -, -, hW, S, -, hL⟩ := h.writes
  rw [hL, hW.1]
  exact ⟨.markRc rfl, LeanHeap.markRc_keepsUntracked fun _ => markMtRc_untracked⟩

/-- Replacing an object by one at the same count. -/
theorem KeepsUntracked.set_rc {H : LeanHeap} {x : Nat} {o₁ : Obj} (ho : H x = some o₁) {o' : Obj}
    (hrc : o'.1.rc = o₁.1.rc) : KeepsUntracked H (H.set x o') := fun a o o₂ h h' hn => by
  by_cases e : a = x
  · subst e; rw [ho] at h; cases h
    simp only [LeanHeap.set, ite_true, Option.some.injEq] at h'; subst h'; rw [hrc]; exact hn
  · simp only [LeanHeap.set, e, ite_false] at h'; rw [h] at h'; cases h'; exact hn

/-- A deletion's step: a decrement (`decRef`), or a free. -/
theorem DelStep.keepsUntracked {c : Nat → Nat} {s s' : GState} (h : DelStep A c s s') :
    KeepsUntracked s.V.heap s'.V.heap := fun a o o' ho ho' hn => by
  rcases h.heap a with e | ⟨o₁, rc', h₁, h₂, hdec⟩ | e
  · rw [e, ho] at ho'; cases ho'; exact hn
  · rw [ho] at h₁; cases h₁; rw [h₂] at ho'; cases ho'; exact decRef_keepsUntracked hdec hn
  · rw [e] at ho'; cases ho'

/-- An allocator step changes no surviving count. -/
theorem AllocStep.keepsUntracked {c p : Nat → Nat} {s s' : GState} (h : AllocStep A c p s s') :
    KeepsUntracked s.V.heap s'.V.heap := fun a o o' ho ho' hn => by
  rcases h.heap a with e | ⟨e, -⟩ | ⟨-, -, e, -⟩
  · rw [e, ho] at ho'; cases ho'; exact hn
  · rw [e] at ho; cases ho
  · rw [e] at ho'; cases ho'

/-- An operation in flight's step: a count update, or a store into a writer's
destination, at count 1. -/
theorem PendStep.keepsUntracked {c p : Nat → Nat} {s s' : GState} (h : PendStep A c p s s') :
    KeepsUntracked s.V.heap s'.V.heap := by
  rcases h.rcMove_or with hm | ⟨w, hd, cap, xs, -, hx, hrc, hne⟩ | ⟨x, hd, size, v, v', hx, hx', -, hne, -⟩
  · exact hm.keepsUntracked
  · intro a o o' ho ho' hn
    by_cases e : a = w.dst
    · subst e; rw [hx] at ho; cases ho; simp [hrc, rcKind, RcKind.logical] at hn
    · rw [hne a e, ho] at ho'; cases ho'; exact hn
  · intro a o o' ho ho' hn
    by_cases e : a = x
    · subst e; rw [hx] at ho; rw [hx'] at ho'; cases ho; cases ho'; exact hn
    · rw [hne a e, ho] at ho'; cases ho'; exact hn

/-- A failed marking's cleanup: a primitive's drop, a deletion's step, or no
count change. -/
theorem MarkCleanup.keepsUntracked {c : Nat → Nat} {s s' : GState} (h : MarkCleanup A c s s') :
    KeepsUntracked s.V.heap s'.V.heap := by
  cases h with
  | spendLive _ _ _ hp => obtain ⟨_, hm⟩ := hp.1.rcMove; exact hm.keepsUntracked
  | spendDel _ _ _ hdl => exact hdl.keepsUntracked
  | release _ _ _ _ e => subst e; exact .refl _
  | erase _ _ _ _ _ e => subst e; exact .refl _

/-- **Every step of the threads keeps an untracked count untracked**: a
primitive's or an operation in flight's count update (`RCMove`: a
persistent count kept, a frozen one only lowered), a deletion's
decrement (`decRef`, which skips at a frozen count), a marking's rewrite
(`markMtRc`: a stuck count to `LEAN_RC_STICKY`; persistence to 0), the
rest no count change but a new object's (absent before) or a freed one. -/
theorem EnvStep.keepsUntracked {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : GState}
    (h : EnvStep A Ψ Q hf c p s s') : KeepsUntracked s.V.heap s'.V.heap := by
  cases h with
  | prim h => obtain ⟨_, hm⟩ := h.1.rcMove; exact hm.keepsUntracked
  | mark hm =>
    rcases hm.heap with e | e <;> rw [e]
    · exact LeanHeap.markRc_keepsUntracked fun _ => markMtRc_untracked
    · exact LeanHeap.markRc_keepsUntracked fun _ _ => logical_none_iff.mpr (.inl rfl)
  | assumed _ _ _ _ _ _ _ _ _ _ _ _ hrc =>
    intro a o o' ho ho' hn; rw [hrc a o o' ho ho']; exact hn
  | write hx _ _ _ _ hV => rw [hV]; exact KeepsUntracked.set_rc hx rfl
  | del h => exact h.keepsUntracked
  | alloc h => exact h.keepsUntracked
  | slot hy ha _ _ _ _ hV => rw [hV]; exact KeepsUntracked.set_rc hy ha.rc
  | walk h => exact h.newResets.2
  | update h => rw [h.view]; exact KeepsUntracked.set_rc h.obj h.act.rc
  | cleanup h => exact h.keepsUntracked
  | pending h => exact h.keepsUntracked

/-- **Every step of the threads adds only nonzero corrections, of objects it
leaves untracked**: only a marking adds one (`markResetLedger`, a nonzero
gap, at `LEAN_RC_STICKY`). -/
theorem EnvStep.newResets {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : GState}
    (h : EnvStep A Ψ Q hf c p s s') (hsh : s.DelShape) : NewResetsUntracked s.L s'.L s'.V.heap := by
  cases h with
  | mark hm => exact hm.newResets
  | walk h => exact h.newResets.1
  | pending h =>
    obtain ⟨hP, -⟩ := h.ledger
    exact .of_mem fun a d hx => List.count_pos_iff.mp (by
      rw [← hP.count_eq (by unfold InFlight.Untouched; exact ⟨fun _ _ e => (by cases e), fun _ e => (by cases e), fun _ e => (by cases e)⟩)]
      exact List.count_pos_iff.mpr hx)
  | slot _ ha =>
    exact .of_mem fun a d hx => List.count_pos_iff.mp (by
      rw [← ha.count_other fun z e => by cases e]; exact List.count_pos_iff.mpr hx)
  | prim h => exact .of_mem fun a d hx => (h.1.ledger (R := fun _ => False)).reset id hx
  | del h => exact .of_mem fun a d hx => (h.ledger hsh).1.reset id hx
  | assumed _ _ _ _ _ hL => rw [hL]; exact .refl _ _
  | write _ _ _ _ _ _ _ _ _ _ _ hL => rw [hL]; exact .refl _ _
  | alloc h => rw [h.kept.1]; exact .refl _ _
  | update h => rw [h.ledger]; exact .refl _ _
  | cleanup h =>
    cases h with
    | spendLive _ _ _ hp => exact .of_mem fun a d hx => (hp.1.ledger (R := fun _ => False)).reset id hx
    | spendDel _ _ _ hdl => exact .of_mem fun a d hx => (hdl.ledger hsh).1.reset id hx
    | release _ _ _ _ e => subst e; exact .refl _ _
    | erase _ _ _ _ _ e => subst e; exact .refl _ _

/-- **A step keeps the ledger well formed** when it keeps untracked counts
untracked, records skipped increments only at untracked counts, and adds only
nonzero corrections of objects it leaves untracked. An old correction is of an
object allocated before the step (`GlobalCount.target_live`: an entry without a
source is about an allocated object), untracked there. -/
theorem GState.LedgerWF.step {g g' : GState} (hw : g.LedgerWF)
    (hG : GlobalCount g.V.heap g.held g.L g.D) (hk : KeepsUntracked g.V.heap g'.V.heap)
    (hsk : SkipsUntracked g.L g'.L g'.V.heap) (hr : NewResetsUntracked g.L g'.L g'.V.heap) :
    g'.LedgerWF := by
  -- an old correction is about an object allocated before the step, untracked there
  have hold : ∀ {x : InFlight}, x ∈ g.L → x.src = none → Undercounts g.L x.target →
      ∀ o', g'.V.heap x.target = some o' → (rcKind o'.1.rc).logical = none :=
    fun {x} hx hs hu o' ho' => by
      obtain ⟨-, o, ho⟩ := hG.target_live hx hs
      exact hk _ o o' ho ho' (hw.undercount _ o ho hu)
  refine ⟨fun a o' ho' hu => ?_, fun a d hx => ?_⟩
  · rcases hu with hx | ⟨d, hd, hx⟩
    · by_cases hm : InFlight.skippedInc a ∈ g.L
      · exact hold hm rfl (.inl hm) o' ho'
      · exact untracked_of_le (hsk a o' (by
          rw [List.count_eq_zero_of_not_mem hm]; exact List.count_pos_iff.mpr hx) ho')
    · by_cases hm : InFlight.reset a d ∈ g.L
      · exact hold hm rfl (.inr ⟨d, hd, hm⟩) o' ho'
      · exact (hr a d hx hm).2 o' ho'
  · by_cases hm : InFlight.reset a d ∈ g.L
    · exact hw.resetNonzero a d hm
    · exact (hr a d hx hm).1

/-- Whether an entry is one `GState.LedgerWF` constrains: a skipped increment
or a `reset` (not trusted: a proof device for concrete ledgers). -/
def InFlight.isCorrection : InFlight → Bool
  | .skippedInc _ | .reset _ _ => true
  | _ => false

/-- A ledger with no skipped increment and no `reset` is well formed
(`Discipline.ledgerWF`, vacuously), decided on a concrete ledger. -/
theorem GState.ledgerWF_of_clean {g : GState}
    (h : g.L.all (fun x => !x.isCorrection) = true := by decide) : g.LedgerWF := by
  have hc : ∀ x ∈ g.L, x.isCorrection = false := fun x hx => by
    have := List.all_eq_true.mp h x hx; simpa using this
  refine ⟨fun a o _ hu => ?_, fun a d hx => ?_⟩
  · rcases hu with hx | ⟨d, -, hx⟩
    · have := hc _ hx; simp [InFlight.isCorrection] at this
    · have := hc _ hx; simp [InFlight.isCorrection] at this
  · have := hc _ hx; simp [InFlight.isCorrection] at this

/-- **Every step of the threads keeps the ledger well formed.** -/
theorem EnvStep.ledgerWF {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : GState}
    (h : EnvStep A Ψ Q hf c p s s') (hinv : s.Inv) (hsh : s.DelShape) (hw : s.LedgerWF) :
    s'.LedgerWF :=
  let ⟨_, _, _, hsk⟩ := h.ledger hsh
  hw.step hinv.1 h.keepsUntracked hsk (h.newResets hsh)

/-- **Another thread's step makes no edge owning but by a store**: an
object's references to `z` after it, less its `stale` entries to `z`,
are at most those before it plus the references to `z` it consumes,
unless the object gains references to `z`. -/
theorem EnvStep.owning_back {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : GState}
    (h : EnvStep A Ψ Q hf c p s s') (hsh : s.DelShape) {y z : Nat} {o o' : Obj}
    (ho : s.V.heap y = some o) (ho' : s'.V.heap y = some o') :
    o'.2.refs.count z + s.L.count (.stale y z) ≤ o.2.refs.count z + c z + s'.L.count (.stale y z) ∨
      o.2.refs.count z < o'.2.refs.count z := by
  obtain ⟨R, -, hL | ⟨y₀, o₀, o₀', -, -, -, h₀, h₀', hk, hb, hc⟩ | ⟨-, hW, -⟩, -⟩ := h.ledger hsh
  · have := hL.stale_le (by rw [ho']; rfl) z
    by_cases hg : o.2.refs.count z < o'.2.refs.count z
    · exact .inr hg
    · exact .inl (by omega)
  · by_cases e : y = y₀
    · subst e; rw [h₀] at ho; cases ho; rw [h₀'] at ho'; cases ho'; exact .inl (hb z)
    · rw [hk y e, ho] at ho'; cases ho'
      rw [hc (.stale y z) fun w h => e (by cases h; rfl)]
      exact .inl (by omega)
  · have := hW.count_eq (InFlight.untouched_stale y z)
    by_cases hg : o.2.refs.count z < o'.2.refs.count z
    · exact .inr hg
    · exact .inl (by omega)

/-- A step that keeps the deletion list and the deletions, and the
bodies and `stale` entries of the objects being deleted, keeps the
deletions' shape. -/
theorem GState.DelShape.keep {s s' : GState} (hsh : s.DelShape) (hinv : s.Inv) (hinv' : s'.Inv)
    (hD : s'.D = s.D) (hdl : s'.dels = s.dels)
    (hbody : ∀ a ∈ s.D, ∀ o o', s.V.heap a = some o → s'.V.heap a = some o' → o'.2 = o.2)
    (hstale : ∀ a ∈ s.D, ∀ x, s'.L.count (.stale a x) = s.L.count (.stale a x)) :
    s'.DelShape where
  perm := by rw [hD, hdl]; exact hsh.perm
  packed r hr := by rw [hdl] at hr; exact hsh.packed r hr
  active r hr a k ha := by
    rw [hdl] at hr
    have haD : a ∈ s.D :=
      hsh.perm.mem_iff.mpr (List.mem_flatMap.mpr ⟨r, hr, by simp [DelRun.nodes, ha]⟩)
    obtain ⟨o, ho, hk, hst⟩ := hsh.active r hr a k ha
    obtain ⟨o', ho'⟩ := hinv'.1.deleting_live (by rw [hD]; exact haD)
    have e := hbody a haD o o' ho ho'
    exact ⟨o', ho', by rw [e]; exact hk, fun x => by rw [e, hstale a haD, hst]⟩
  queued r hr t ht x := by
    rw [hdl] at hr
    have htD : t ∈ s.D :=
      hsh.perm.mem_iff.mpr (List.mem_flatMap.mpr ⟨r, hr, by simp [DelRun.nodes, ht]⟩)
    rw [hstale t htD]; exact hsh.queued r hr t ht x
  kind a ha o' ho' := by
    rw [hD] at ha
    obtain ⟨o, ho⟩ := hinv.1.deleting_live ha
    rw [hbody a ha o o' ho ho']; exact hsh.kind a ha o ho

/-- **Another thread's step keeps the deletions' shape.** Only a
deletion step changes an object being deleted, or its `stale` entries:
a primitive and a marking change counts alone, an assumed step only
objects another thread holds (none being deleted), a slot write an
object off the deletion list. -/
theorem EnvStep.shape {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : GState}
    (h : EnvStep A Ψ Q hf c p s s') (hinv : s.Inv) (hsh : s.DelShape) : s'.DelShape := by
  have hinv' := h.inv hinv hsh
  have hpres : ∀ {a}, a ∈ s'.D → (s'.V.heap a).isSome := fun ha => by
    obtain ⟨o', ho'⟩ := hinv'.1.deleting_live ha; rw [ho']; rfl
  cases h with
  | del h => exact h.shape hinv hsh
  | @update _ _ _ _ y o o' h =>
    refine hsh.keep hinv hinv' h.D h.dels (fun a ha o₁ o₁' ho ho' => ?_) fun a _ x => by rw [h.ledger]
    have hay : a ≠ y := fun e => h.notD (e ▸ ha)
    rw [h.heap_ne hay, ho] at ho'; cases ho'; rfl
  | alloc h =>
    obtain ⟨hL, hD, hdl⟩ := h.kept
    refine hsh.keep hinv hinv' hD hdl (fun a ha o o' ho ho' => ?_) fun a _ x => by rw [hL]
    rcases h.heap a with e | ⟨h0, -⟩ | ⟨-, -, e, -⟩
    · rw [e, ho] at ho'; cases ho'; rfl
    · rw [ho] at h0; cases h0
    · rw [e] at ho'; cases ho'
  | prim h =>
    obtain ⟨fresh, hmv⟩ := h.1.rcMove
    exact hsh.keep hinv hinv' h.2.2.1 h.dels
      (fun a _ o o' ho ho' => by
        have e : o' = _ := (hmv.2.2 a o o' ho ho').1
        rw [e])
      fun a ha x => (h.1.ledger (R := fun _ => False)).stale (hpres (by rw [h.2.2.1]; exact ha)) x
  | mark hm _ hD _ _ hdl =>
    exact hsh.keep hinv hinv' hD hdl (fun a _ o o' ho ho' => hm.body ho ho')
      fun a ha x => hm.ledger.1.stale (hpres (by rw [hD]; exact ha)) x
  | assumed _ hx _ _ _ hL hD hdl =>
    refine hsh.keep hinv hinv' hD hdl (fun a ha o o' ho ho' => ?_) fun a _ x => by rw [hL]
    by_cases e : s'.V.heap a = s.V.heap a
    · rw [e, ho] at ho'; cases ho'; rfl
    · rcases hx a e with h0 | ⟨-, -, h1, -⟩
      · rw [ho] at h0; cases h0
      · have := hinv.1.held_deleting ha; omega
  | @write _ _ _ _ x o b _ _ hxD _ _ hV _ _ _ _ _ hL hD hdl =>
    refine hsh.keep hinv hinv' hD hdl (fun a ha o₁ o₁' ho ho' => ?_) fun a _ x => by rw [hL]
    have hax : a ≠ x := fun e => hxD (e ▸ ha)
    have : s'.V.heap a = s.V.heap a := by
      rw [hV]; exact ite_eq_right_iff.mpr fun h => absurd h hax
    rw [this, ho] at ho'; cases ho'; rfl
  | @slot _ _ _ _ y o o' _ ha hyD _ _ _ hV _ _ hD hdl =>
    refine hsh.keep hinv hinv' hD hdl (fun a ha' o₁ o₁' ho ho' => ?_) fun a ha' x => ?_
    · have hay : a ≠ y := fun e => hyD (e ▸ ha')
      have : s'.V.heap a = s.V.heap a := by
        rw [hV]; exact ite_eq_right_iff.mpr fun h => absurd h hay
      rw [this, ho] at ho'; cases ho'; rfl
    · exact ha.count_other fun z e => by cases e; exact hyD ha'
  | walk h =>
    obtain ⟨N, hw⟩ := h.writes
    obtain ⟨hD, hdl, -, -⟩ := h.kept
    refine hsh.keep hinv hinv' hD hdl (fun a _ o o' ho ho' => ?_)
      fun a ha x => hw.ledger.1.stale (hpres (by rw [hD]; exact ha)) x
    exact hw.body ho ho'
  | pending h =>
    obtain ⟨hD, hdl, -⟩ := h.kept
    exact hsh.keep hinv hinv' hD hdl (fun a ha o o' ho ho' => h.body_D ha ho ho')
      fun a _ x => h.ledger.1.count_eq (InFlight.untouched_stale a x)
  | cleanup h =>
    cases h with
    | spendLive _ _ _ h =>
      obtain ⟨fresh, hmv⟩ := h.1.rcMove
      exact hsh.keep hinv hinv' h.2.2.1 h.dels
        (fun a _ o o' ho ho' => by
          have e : o' = _ := (hmv.2.2 a o o' ho ho').1
          rw [e])
        fun a ha x => (h.1.ledger (R := fun _ => False)).stale (hpres (by rw [h.2.2.1]; exact ha)) x
    | spendDel _ _ _ h => exact h.shape hinv hsh
    | release _ _ _ _ e => subst e; exact ⟨hsh.perm, hsh.active, hsh.queued, hsh.kind, hsh.packed⟩
    | erase _ _ _ _ _ e => subst e; exact ⟨hsh.perm, hsh.active, hsh.queued, hsh.kind, hsh.packed⟩

/-- An object another thread's step takes off the deletion list is
freed. -/
theorem EnvStep.D_back {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : GState}
    (h : EnvStep A Ψ Q hf c p s s') {x : Nat} (hx : x ∈ s.D) (hx' : x ∉ s'.D) : s'.V.heap x = none := by
  rcases h.deleting with ⟨hD, -⟩ | hd
  · rw [hD] at hx'; exact absurd hx hx'
  · exact hd.D_back hx hx'

/-- A marked object is allocated. -/
theorem MarkReach.isSome {P : Int → Bool} {H : LeanHeap} {r c : Nat} (h : MarkReach P H r c) :
    (H c).isSome := by
  cases h with
  | root ho _ => rw [ho]; rfl
  | child _ _ _ hb _ => rw [hb]; rfl

/-- What a marking marks is allocated, and a child of a marked object is
marked or shared already: `lean_mark_mt` marks every unshared child,
`lean_mark_persistent` every child not persistent (`MarkSet.closed`). -/
theorem EnvMark.closed {M : List Nat} {s : GState} {V' : AllocView} {rd' : ByteReader}
    {L' : List InFlight} (h : EnvMark A M s V' rd' L') :
    (∀ c ∈ M, (s.V.heap c).isSome) ∧
      ∀ c ∈ M, ∀ o, s.V.heap c = some o → ∀ b ∈ o.2.refs, ∀ ob, s.V.heap b = some ob →
        b ∈ M ∨ isUnshared ob.1.rc = false := by
  cases h with
  | markMt _ _ _ _ hM _ =>
    refine ⟨fun c hc => (hM.sound c hc).isSome, fun c hc o ho b hb ob hob => ?_⟩
    by_cases hu : isUnshared ob.1.rc = true
    · exact .inl (hM.closed c hc o ho b hb ob hob hu)
    · exact .inr (by simpa using hu)
  | markPersistent _ _ _ hM _ =>
    refine ⟨fun c hc => (hM.sound c hc).isSome, fun c hc o ho b hb ob hob => ?_⟩
    by_cases hu : hasRc ob.1.rc = true
    · exact .inl (hM.closed c hc o ho b hb ob hob hu)
    · simp only [hasRc, bne_iff_ne, ne_eq, Decidable.not_not] at hu
      exact .inr (by rw [hu]; decide)

/-- `EnvStep.shares` for a split marking's step that publishes nothing:
what it marks stays a marking's, so nothing becomes shared off the
markings. -/
theorem MarkSplit.shares_nil {Q : Nat → Prop} {s s' : GState} {N : List Nat}
    (hW : MarkSplit.Writes A Q s s' N) (hNm : ∀ x ∈ N, s'.Marked x)
    (hmb : ∀ x, s.Marked x → s'.Marked x) :
    (∀ r o', ¬ s'.Marked r → s'.V.heap r = some o' → isUnshared o'.1.rc = false →
        r ∈ ([] : List Nat) ∨ (∃ o, s.V.heap r = some o ∧ isUnshared o.1.rc = false) ∨
          s.V.heap r = none) ∧
      (∀ r o', s.V.heap r = none → s'.V.heap r = some o' → isUnshared o'.1.rc = false →
        ∀ z, 0 < o'.2.refs.count z →
          ∃ oz, s'.V.heap z = some oz ∧ isUnshared oz.1.rc = false ∧ z ∉ s.D ∧ ¬ s'.Marked z) ∧
      (∀ x o o' y, s.V.heap x = some o → s'.V.heap x = some o' →
        o.2.refs.count y < o'.2.refs.count y → isUnshared o.1.rc = false →
        ∃ oy, s.V.heap y = some oy ∧ isUnshared oy.1.rc = false ∧ ¬ s.Marked y ∧ 0 < (fun _ => 0) y) ∧
      ∀ r, s.Marked r → ¬ s'.Marked r → r ∈ ([] : List Nat) := by
  refine ⟨fun r o' hm ho' hs => ?_, fun r o' hr ho' _ => ?_, fun x o o' y ho ho' hlt _ => ?_,
    fun r h1 h2 => absurd (hmb r h1) h2⟩
  · by_cases hr : r ∈ N
    · exact absurd (hNm r hr) hm
    · rw [hW.heap_eq hr] at ho'; exact .inr (.inl ⟨o', ho', hs⟩)
  · by_cases hrN : r ∈ N
    · obtain ⟨-, -, -, ⟨o, ho, -⟩, -⟩ := hW.2.1 r hrN
      rw [hr] at ho; cases ho
    · rw [hW.heap_eq hrN, hr] at ho'; cases ho'
  · rw [hW.body ho ho'] at hlt; exact absurd hlt (Nat.lt_irrefl _)

/-- **What another thread's step shares, and links into shared
objects.** Its marked objects `M` (none but a marking's) have no `stale`
slot, are allocated, and have each child marked or shared already, and
keep their bodies and their `stale` entries; an object shared after it is marked or was shared
before it (no primitive shares an object, `Prim.noNewShared`; an
assumed step keeps the counts of the objects it keeps, and a fresh object
it shares, a compacted region's, holds references only to shared objects
off the deletion list; a slot write keeps its object's header); and a reference
an object shared before it gains (a slot write's into a shared ref or
thunk) is one it consumes, to an object shared before it (the
publication rule). -/
theorem EnvStep.shares {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : GState}
    (h : EnvStep A Ψ Q hf c p s s') : ∃ M : List Nat,
      (∀ m ∈ M, ∀ x, s.L.count (.stale m x) = 0) ∧ (∀ m ∈ M, (s.V.heap m).isSome) ∧
      (∀ m ∈ M, ∀ o, s.V.heap m = some o → ∀ b ∈ o.2.refs, ∀ ob, s.V.heap b = some ob →
        b ∈ M ∨ (isUnshared ob.1.rc = false ∧ ¬ s.Marked b)) ∧
      (∀ m o o', m ∈ M → s.V.heap m = some o → s'.V.heap m = some o' → o'.2 = o.2) ∧
      (∀ r o', ¬ s'.Marked r → s'.V.heap r = some o' → isUnshared o'.1.rc = false →
        r ∈ M ∨ (∃ o, s.V.heap r = some o ∧ isUnshared o.1.rc = false) ∨ s.V.heap r = none) ∧
      (∀ r o', s.V.heap r = none → s'.V.heap r = some o' → isUnshared o'.1.rc = false →
        ∀ z, 0 < o'.2.refs.count z →
          ∃ oz, s'.V.heap z = some oz ∧ isUnshared oz.1.rc = false ∧ z ∉ s.D ∧ ¬ s'.Marked z) ∧
      (∀ x o o' y, s.V.heap x = some o → s'.V.heap x = some o' →
        o.2.refs.count y < o'.2.refs.count y → isUnshared o.1.rc = false →
        ∃ oy, s.V.heap y = some oy ∧ isUnshared oy.1.rc = false ∧ ¬ s.Marked y ∧ 0 < c y) ∧
      (∀ m ∈ M, ∀ o, s.V.heap m = some o → ObjAt A s.rd m o) ∧
      (∀ m ∈ M, ∀ x, (s'.V.heap m).isSome → s'.L.count (.stale m x) = s.L.count (.stale m x)) ∧
      (∀ r, s.Marked r → ¬ s'.Marked r → r ∈ M ∨ r ∈ s'.D) ∧
      ∀ m ∈ M, (s'.V.heap m ≠ s.V.heap m ∧ s'.marks = s.marks) ∨
        ∃ i r, s.marks[i]? = some r ∧ r.failed = false ∧ m ∈ r.done ∧
          s'.marks = s.marks.eraseIdx i := by
  cases h with
  | pending h =>
    have hmk := h.kept.2.2.2.2
    refine ⟨[], fun _ => nofun, fun _ => nofun, fun _ => nofun,
      fun _ _ _ => nofun, fun r o' _ ho' hs => .inr ?_, fun r o' hr ho' _ => ?_,
      fun x o o' y ho ho' hlt hs => ?_, fun _ => nofun, fun _ => nofun,
      fun _ h1 h2 => absurd (GState.marked_of_eq hmk h1) h2, fun _ => nofun⟩
    · rcases h.heap_cases r with e | ⟨hd, cap, xs, a, h1, h2, hrc⟩ | ⟨o, n, h1, h2, hr⟩ |
          ⟨hd, size, v, v', h1, h2, hsh, -⟩
      · rw [e] at ho'; exact .inl ⟨o', ho', hs⟩
      · rw [h2] at ho'; cases ho'; simp [isUnshared, hrc] at hs
      · rw [h2] at ho'; cases ho'
        refine .inl ⟨o, h1, ?_⟩
        cases hu : isUnshared o.1.rc
        · rfl
        · have := hr hu; simp only at hs; rw [this] at hs; cases hs
      · exact .inl ⟨_, h1, hsh⟩
    · rcases h.heap_cases r with e | ⟨hd, cap, xs, a, h1, h2, hrc⟩ | ⟨o, n, h1, h2, -⟩ |
          ⟨hd, size, v, v', h1, -⟩
      · rw [e, hr] at ho'; cases ho'
      · rw [h1] at hr; cases hr
      · rw [h1] at hr; cases hr
      · rw [h1] at hr; cases hr
    · rcases h.heap_cases x with e | ⟨hd, cap, xs, a, h1, h2, hrc⟩ | ⟨o₁, n, h1, h2, hr⟩ |
          ⟨hd, size, v, v', h1, h2, hsh, hvv⟩
      · rw [e, ho] at ho'; cases ho'; exact absurd hlt (Nat.lt_irrefl _)
      · rw [h1] at ho; cases ho; simp [isUnshared, hrc] at hs
      · rw [h1] at ho; cases ho; rw [h2] at ho'; cases ho'; exact absurd hlt (Nat.lt_irrefl _)
      · rw [h1] at ho; cases ho; rw [h2] at ho'; cases ho'
        rcases hvv with rfl | ⟨rfl, hv', hgain⟩
        · simp [ObjBody.refs] at hlt
        · rw [ObjBody.ref_null_refs_count, ObjBody.ref_refs_count hv'] at hlt
          split at hlt
          · next e =>
            obtain ⟨rfl, hsc⟩ := e
            obtain ⟨hc, ow, hw, hwu, hwm⟩ := hgain hsc
            exact ⟨ow, hw, hwu, hwm, hc⟩
          · exact absurd hlt (Nat.lt_irrefl _)
  | @update _ _ _ _ y o o' h =>
    have hy' := h.heap_y
    have hu' : isUnshared o'.1.rc = true := by rw [h.act.rc]; exact h.guard.unshared
    have hmk := h.marks
    refine ⟨[], fun _ => nofun, fun _ => nofun, fun _ => nofun,
      fun _ _ _ => nofun, fun r o₁ _ ho₁ hs => .inr (.inl ?_), fun r o₁ hr ho₁ _ => ?_,
      fun x ox ox' z ho ho' hlt hs => ?_, fun _ => nofun, fun _ => nofun,
      fun _ h1 h2 => absurd (GState.marked_of_eq hmk h1) h2, fun _ => nofun⟩
    · by_cases e : r = y
      · subst e; rw [hy'] at ho₁; cases ho₁; rw [hu'] at hs; cases hs
      · rw [h.heap_ne e] at ho₁; exact ⟨o₁, ho₁, hs⟩
    · by_cases e : r = y
      · subst e; rw [h.obj] at hr; cases hr
      · rw [h.heap_ne e, hr] at ho₁; cases ho₁
    · by_cases e : x = y
      · subst e; rw [h.obj] at ho; cases ho; rw [h.guard.unshared] at hs; cases hs
      · rw [h.heap_ne e, ho] at ho'; cases ho'; exact absurd hlt (Nat.lt_irrefl _)
  | alloc ha =>
    have hmk : s'.marks = s.marks := by assumption
    refine ⟨[], fun _ => nofun, fun _ => nofun, fun _ => nofun,
      fun _ _ _ => nofun, fun r o' _ ho' hs => ?_, fun r o' hr ho' hs => ?_,
      fun x o o' y ho ho' hlt _ => ?_, fun _ => nofun, fun _ => nofun, fun _ h1 h2 => absurd (GState.marked_of_eq hmk h1) h2, fun _ => nofun⟩
    · rcases ha.heap r with e | ⟨-, o, ho, hrc, -⟩ | ⟨-, -, e, -⟩
      · rw [e] at ho'; exact .inr (.inl ⟨o', ho', hs⟩)
      · rw [ho] at ho'; cases ho'; rw [hrc] at hs; cases hs
      · rw [e] at ho'; cases ho'
    · rcases ha.heap r with e | ⟨-, o, ho, hrc, -⟩ | ⟨-, -, e, -⟩
      · rw [e, hr] at ho'; cases ho'
      · rw [ho] at ho'; cases ho'; rw [hrc] at hs; cases hs
      · rw [e] at ho'; cases ho'
    · rcases ha.heap x with e | ⟨h0, -⟩ | ⟨-, -, e, -⟩
      · rw [e, ho] at ho'; cases ho'; exact absurd hlt (Nat.lt_irrefl _)
      · rw [ho] at h0; cases h0
      · rw [e] at ho'; cases ho'
  | del hd _ _ hmk =>
    refine ⟨[], fun _ => nofun, fun _ => nofun, fun _ => nofun,
      fun _ _ _ => nofun, fun r o' _ ho' hs => ?_, fun r o' hr ho' _ => ?_,
      fun x o o' y ho ho' hlt _ => ?_, fun _ => nofun, fun _ => nofun,
      fun r h1 h2 => .inr (Classical.byContradiction fun hD => h2 (GState.marked_of_unmark hmk h1 hD)),
      fun _ => nofun⟩
    · rcases hd.heap r with e | ⟨o, rc', ho, ho'', hdec⟩ | e
      · rw [e] at ho'; exact .inr (.inl ⟨o', ho', hs⟩)
      · rw [ho''] at ho'; cases ho'
        exact .inr (.inl ⟨o, ho, by rw [← isUnshared_decRef_eq hdec]; exact hs⟩)
      · rw [e] at ho'; cases ho'
    · rcases hd.heap r with e | ⟨o, rc', ho, -, -⟩ | e
      · rw [e, hr] at ho'; cases ho'
      · rw [hr] at ho; cases ho
      · rw [e] at ho'; cases ho'
    · rcases hd.heap x with e | ⟨o₁, rc', ho₁, ho'', -⟩ | e
      · rw [e, ho] at ho'; cases ho'; exact absurd hlt (Nat.lt_irrefl _)
      · rw [ho] at ho₁; cases ho₁; rw [ho''] at ho'; cases ho'
        exact absurd hlt (Nat.lt_irrefl _)
      · rw [e] at ho'; cases ho'
  | prim hp =>
    have hmk := hp.marks
    obtain ⟨fresh, hmv⟩ := hp.1.rcMove
    refine ⟨[], fun _ => nofun, fun _ => nofun, fun _ => nofun,
      fun _ _ _ => nofun, fun r o' _ ho' hs => .inr (.inl (hp.1.noNewShared r o' ho' hs)),
      fun r o' hr ho' hs => ?_, fun x o o' y ho ho' hlt _ => ?_, fun _ => nofun, fun _ => nofun, fun _ h1 h2 => absurd (GState.marked_of_eq hmk h1) h2, fun _ => nofun⟩
    · obtain ⟨o, ho, -⟩ := hp.1.noNewShared r o' ho' hs
      rw [hr] at ho; cases ho
    · rw [(hmv.2.2 x o o' ho ho').1] at hlt; exact absurd hlt (Nat.lt_irrefl _)
  | @mark M _ _ hm _ _ _ hst _ _ _ hmk hnm =>
    obtain ⟨hl, hc⟩ := hm.closed
    refine ⟨_, hst, hl, fun m hm' o ho b hb ob hob =>
        (hc m hm' o ho b hb ob hob).imp_right fun h => ⟨h, hnm m hm' o ho b hb⟩, fun _ _ _ _ ho ho' => hm.body ho ho', fun r o' _ ho' hs => ?_,
      fun r o' hr ho' _ => ?_, fun x o o' y ho ho' hlt _ => ?_, hm.marked_objAt,
      fun _ _ x hm' => hm.ledger.1.stale hm' x,
      fun _ h1 h2 => absurd (GState.marked_of_eq hmk h1) h2, fun m hm' => .inl ⟨hm.changes hm', hmk⟩⟩
    · by_cases hr : r ∈ M
      · exact .inl hr
      · rw [hm.heap_eq hr] at ho'; exact .inr (.inl ⟨o', ho', hs⟩)
    · by_cases hrM : r ∈ M
      · have := hl r hrM; rw [hr] at this; cases this
      · rw [hm.heap_eq hrM, hr] at ho'; cases ho'
    · rw [hm.body ho ho'] at hlt; exact absurd hlt (Nat.lt_irrefl _)
  | assumed _ hx _ _ _ _ _ _ _ _ _ _ hrc hfr =>
    have hmk : s'.marks = s.marks := by assumption
    refine ⟨[], fun _ => nofun, fun _ => nofun, fun _ => nofun,
      fun _ _ _ => nofun, fun r o' _ ho' hs => ?_, fun r o' hr ho' hs => ?_,
      fun x o o' y ho ho' hlt hs => ?_, fun _ => nofun, fun _ => nofun, fun _ h1 h2 => absurd (GState.marked_of_eq hmk h1) h2, fun _ => nofun⟩
    · cases ho : s.V.heap r with
      | none => exact .inr (.inr rfl)
      | some o => exact .inr (.inl ⟨o, rfl, by rw [← hrc r o o' ho ho']; exact hs⟩)
    · intro z hz
      obtain ⟨oz, hoz, hsz, hzD, hzm⟩ := (hfr r o' hr ho').2 z hz
      exact ⟨oz, hoz, hsz, hzD, fun h => hzm (GState.marked_of_eq hmk.symm h)⟩
    · by_cases e : s'.V.heap x = s.V.heap x
      · rw [e, ho] at ho'; cases ho'; exact absurd hlt (Nat.lt_irrefl _)
      rcases hx x e with h0 | ⟨⟨o₁, ho₁, h1⟩, -⟩
      · rw [ho] at h0; cases h0
      · rw [ho] at ho₁; cases ho₁; rw [h1] at hs; cases hs
  | @write _ _ _ _ x o b hx _ _ _ _ hV hc _ _ _ _ _ _ _ hpub =>
    have hmk : s'.marks = s.marks := by assumption
    have hne : ∀ a, a ≠ x → s'.V.heap a = s.V.heap a := fun a hne => by
      rw [hV]; exact ite_eq_right_iff.mpr fun h => absurd h hne
    have hx' : s'.V.heap x = some (o.1, b) := by rw [hV]; simp [LeanHeap.set]
    refine ⟨[], fun _ => nofun, fun _ => nofun, fun _ => nofun,
      fun _ _ _ => nofun, fun r o' _ ho' hs => .inr (.inl ?_), fun r o' hr ho' _ => ?_,
      fun y oy oy' z ho ho' hlt hs => ?_, fun _ => nofun, fun _ => nofun, fun _ h1 h2 => absurd (GState.marked_of_eq hmk h1) h2, fun _ => nofun⟩
    · by_cases e : r = x
      · subst e; rw [hx'] at ho'; cases ho'; exact ⟨o, hx, hs⟩
      · rw [hne r e] at ho'; exact ⟨o', ho', hs⟩
    · by_cases e : r = x
      · subst e; rw [hx] at hr; cases hr
      · rw [hne r e, hr] at ho'; cases ho'
    · by_cases e : y = x
      · subst e
        rw [hx] at ho; cases ho; rw [hx'] at ho'; cases ho'
        have hlt' : o.2.refs.count z < b.refs.count z := hlt
        have hcz : 0 < c z := by rw [hc z]; omega
        obtain ⟨oz, hoz, hsz, hzm⟩ := hpub hs z hcz
        exact ⟨oz, hoz, hsz, hzm, hcz⟩
      · rw [hne y e, ho] at ho'; cases ho'; exact absurd hlt (Nat.lt_irrefl _)
  | @slot _ _ _ _ y o o' hy ha _ _ _ hu hV =>
    have hmk : s'.marks = s.marks := by assumption
    have hne : ∀ a, a ≠ y → s'.V.heap a = s.V.heap a := fun a hne => by
      rw [hV]; exact ite_eq_right_iff.mpr fun h => absurd h hne
    have hy' : s'.V.heap y = some o' := by rw [hV]; simp [LeanHeap.set]
    have hu' : isUnshared o'.1.rc = true := by rw [ha.rc]; exact hu.unshared
    refine ⟨[], fun _ => nofun, fun _ => nofun, fun _ => nofun,
      fun _ _ _ => nofun, fun r o₁ _ ho₁ hs => .inr (.inl ?_), fun r o₁ hr ho₁ _ => ?_,
      fun x ox ox' z ho ho' hlt hs => ?_, fun _ => nofun, fun _ => nofun, fun _ h1 h2 => absurd (GState.marked_of_eq hmk h1) h2, fun _ => nofun⟩
    · by_cases e : r = y
      · subst e; rw [hy'] at ho₁; cases ho₁; rw [hu'] at hs; cases hs
      · rw [hne r e] at ho₁; exact ⟨o₁, ho₁, hs⟩
    · by_cases e : r = y
      · subst e; rw [hy] at hr; cases hr
      · rw [hne r e, hr] at ho₁; cases ho₁
    · by_cases e : x = y
      · subst e; rw [hy] at ho; cases ho; rw [hu.unshared] at hs; cases hs
      · rw [hne x e, ho] at ho'; cases ho'; exact absurd hlt (Nat.lt_irrefl _)
  | walk hw =>
    rcases hw.marked with ⟨N, hW, hNm, hmb⟩ | ⟨i, r, hi, hfl, htd, hfin, hV, hrd, hL, hmk⟩
    · obtain ⟨h5, h6, h7, h10⟩ := MarkSplit.shares_nil hW hNm hmb
      exact ⟨[], fun _ => nofun, fun _ => nofun, fun _ => nofun, fun _ _ _ => nofun, h5, h6, h7,
        fun _ => nofun, fun _ => nofun, fun r h1 h2 => .inl (h10 r h1 h2), fun _ => nofun⟩
    · have hsame : ∀ a, s'.V.heap a = s.V.heap a := fun a => by rw [hV]
      refine ⟨r.done, fun m hm => ?_, fun m hm => ?_,
        fun m hm o ho b hb ob hob => ?_, fun m o o' _ ho ho' => ?_, fun r' o' _ ho' hs => ?_,
        fun r' o' hr ho' _ => ?_, fun x o o' y ho ho' hlt _ => ?_, fun m hm o ho => ?_,
        fun m _ x _ => by rw [hL], fun x h1 h2 => .inl ?_, fun m hm => .inr ⟨i, r, hi, hfl, hm, hmk⟩⟩
      · obtain ⟨o, -, -, hst, -⟩ := hfin m hm; exact hst
      · obtain ⟨o, ho, -⟩ := hfin m hm; rw [ho]; rfl
      · obtain ⟨o₁, ho₁, -, -, hrf⟩ := hfin m hm
        rw [ho] at ho₁; cases ho₁
        rcases hrf b hb with h | ⟨⟨ob', hob', hs⟩, -, hbm⟩
        · exact .inl h
        · rw [hob] at hob'; cases hob'; exact .inr ⟨hs, hbm⟩
      · rw [hsame, ho] at ho'; cases ho'; rfl
      · rw [hsame] at ho'; exact .inr (.inl ⟨o', ho', hs⟩)
      · rw [hsame, hr] at ho'; cases ho'
      · rw [hsame, ho] at ho'; cases ho'; exact absurd hlt (Nat.lt_irrefl _)
      · obtain ⟨o₁, ho₁, hob, -⟩ := hfin m hm
        rw [ho] at ho₁; cases ho₁; exact hob
      · rcases Marking.mem_done_eraseIdx hi h1 with h' | h'
        · exact absurd (by unfold GState.Marked; rw [hmk]; exact h') h2
        · exact h'
  | cleanup hc =>
    have hmk := fun x => hc.marked (x := x)
    have hmD : ∀ r, s.Marked r → ¬ s'.Marked r → r ∈ ([] : List Nat) ∨ r ∈ s'.D := fun r h1 h2 =>
      .inr (Classical.byContradiction fun hD => h2 ((hmk r).2 h1 hD))
    cases hc with
    | spendLive _ _ _ hp =>
      obtain ⟨fresh, hmv⟩ := hp.1.rcMove
      refine ⟨[], fun _ => nofun, fun _ => nofun, fun _ => nofun,
        fun _ _ _ => nofun, fun r o' _ ho' hs => .inr (.inl (hp.1.noNewShared r o' ho' hs)),
        fun r o' hr ho' hs => ?_, fun x o o' y ho ho' hlt _ => ?_, fun _ => nofun, fun _ => nofun,
        hmD, fun _ => nofun⟩
      · obtain ⟨o, ho, -⟩ := hp.1.noNewShared r o' ho' hs
        rw [hr] at ho; cases ho
      · rw [(hmv.2.2 x o o' ho ho').1] at hlt; exact absurd hlt (Nat.lt_irrefl _)
    | spendDel _ _ _ hd =>
      refine ⟨[], fun _ => nofun, fun _ => nofun, fun _ => nofun,
        fun _ _ _ => nofun, fun r o' _ ho' hs => ?_, fun r o' hr ho' _ => ?_,
        fun x o o' y ho ho' hlt _ => ?_, fun _ => nofun, fun _ => nofun, hmD, fun _ => nofun⟩
      · rcases hd.heap r with e | ⟨o, rc', ho, ho'', hdec⟩ | e
        · rw [e] at ho'; exact .inr (.inl ⟨o', ho', hs⟩)
        · rw [ho''] at ho'; cases ho'
          exact .inr (.inl ⟨o, ho, by rw [← isUnshared_decRef_eq hdec]; exact hs⟩)
        · rw [e] at ho'; cases ho'
      · rcases hd.heap r with e | ⟨o, rc', ho, -, -⟩ | e
        · rw [e, hr] at ho'; cases ho'
        · rw [hr] at ho; cases ho
        · rw [e] at ho'; cases ho'
      · rcases hd.heap x with e | ⟨o₁, rc', ho₁, ho'', -⟩ | e
        · rw [e, ho] at ho'; cases ho'; exact absurd hlt (Nat.lt_irrefl _)
        · rw [ho] at ho₁; cases ho₁; rw [ho''] at ho'; cases ho'
          exact absurd hlt (Nat.lt_irrefl _)
        · rw [e] at ho'; cases ho'
    | release _ _ _ _ e =>
      subst e
      refine ⟨[], fun _ => nofun, fun _ => nofun, fun _ => nofun, fun _ _ _ => nofun,
        fun r o' _ ho' hs => .inr (.inl ⟨o', ho', hs⟩), fun r o' hr ho' _ => ?_,
        fun x o o' y ho ho' hlt _ => ?_, fun _ => nofun, fun _ => nofun, hmD, fun _ => nofun⟩
      · change s.V.heap r = _ at ho'; rw [hr] at ho'; cases ho'
      · change s.V.heap x = _ at ho'; rw [ho] at ho'; cases ho'; exact absurd hlt (Nat.lt_irrefl _)
    | erase _ _ _ _ _ e =>
      subst e
      refine ⟨[], fun _ => nofun, fun _ => nofun, fun _ => nofun, fun _ _ _ => nofun,
        fun r o' _ ho' hs => .inr (.inl ⟨o', ho', hs⟩), fun r o' hr ho' _ => ?_,
        fun x o o' y ho ho' hlt _ => ?_, fun _ => nofun, fun _ => nofun, hmD, fun _ => nofun⟩
      · change s.V.heap r = _ at ho'; rw [hr] at ho'; cases ho'
      · change s.V.heap x = _ at ho'; rw [ho] at ho'; cases ho'; exact absurd hlt (Nat.lt_irrefl _)


/-! ## Calls among other threads -/

/-- A state of a call's run: the global state, the call's own
references among the threads' (`mine`), and the storage tokens among
the threads' (`g.raw`, `g.resv`) that are the call's (`mineTok`: the
pending blocks it has allocated or reserved and not yet adopted or
freed) and its caller's (`hfTok`: pending blocks of the caller's
frames, which the call does not use). They partition the tokens as
`mine` and the caller's `hf` partition the references
(`Discipline.tokens`): the rest are the other threads', the only ones an
`OtherStep` may use, and the call's own allocator steps use only
`mineTok` (`OwnStepM.alloc`). -/
structure RunState where
  g : GState
  mine : Nat → Nat
  mineTok : Nat × Nat → Prop := fun _ => False
  hfTok : Nat × Nat → Prop := fun _ => False

/-- What the other threads can reach, for a call holding `s.mine` and
its caller `hf`: by owning edges (`OwnedReach`) from an address of
which the threads hold more references than the call and its caller
(`mine r + hf r < held r`: one another thread holds, or borrows from
what it holds), or from a persistent object off the deletion list
(count 0: every thread reaches the persistent objects, through the
globals that hold them; an object being deleted is reached by no
reference, whatever its ghost count). -/
abbrev Accessible (hf : Nat → Nat) (s : RunState) : Nat → Prop :=
  OwnedReach s.g.V.heap s.g.L (fun _ => True) fun r =>
    s.mine r + hf r < s.g.held r ∨ (∃ o, s.g.V.heap r = some o ∧ o.1.rc = 0) ∧ r ∉ s.g.D

/-- What the other threads reach through references they use: by owning
edges from an address of which the threads hold more references than the
call, its caller, the parked references (`GState.parkedHeld`: the
markings' and the operations in flight's) and the results of the
acquisitions pending on it (`incPending`: counted in `held`, not yet
usable) together (`mine r + hf r + parkedHeld r + incPending r < held r`),
or from a persistent object off the deletion list.
A marking thread's parked references are set aside while it marks
(`Marking.parked`): what it reaches only through them, its reservation,
no step of another thread acquires, changes or stores (`OtherStep`), but
the marking's own (`MarkSplit`); a paused operation's lender reference
likewise (`PendingOp.parked`): what is reached only through it no other
thread's step changes, acquires into or stores to. Within `Accessible`
(`OtherAccessible.accessible`), and equal to it with no marking, no
operation in flight and no increment pending (`Accessible.other_of_nil`).

The other threads' access is through their own references and the
owning edges from them (compiled Lean shares the modelled objects
across threads only so: `Task.spawn` and `IO.asTask` move an owned
closure, `lean_task_get` borrows the result from a completed task's
`m_value`, `IO.Ref`'s operations take or give counted references, and
borrowed parameters stay within one thread's calls): a reference the
call, its caller, a marking or a paused operation holds backs no other
thread's step. The task scheduler is the runtime's exception: a worker
runs and resolves a pending task through a raw pointer it holds without
a count (`lean_task_spawn` passes `keep_alive = false`; the scheduler
manages the task's lifetime itself), and pending tasks, with the
scheduler, are outside the model (PLAN.md: tasks only when completed).
Otherwise a pointer lent to another thread without an increment, backed
only by such a reference, is a C/FFI pattern outside the claim
(docs/TRUST.md; `tests/LeanObjectModelTests/CrossBorrow.lean`). What a paused
operation exposes is kept out of the markings meanwhile
(`Discipline.pendPublic`). -/
abbrev OtherAccessible (hf : Nat → Nat) (s : RunState) : Nat → Prop :=
  OwnedReach s.g.V.heap s.g.L (fun _ => True) fun r =>
    s.mine r + hf r + s.g.parkedHeld r + s.g.L.count (.incPending r) < s.g.held r ∨
      (∃ o, s.g.V.heap r = some o ∧ o.1.rc = 0) ∧ r ∉ s.g.D

theorem OtherAccessible.accessible {hf : Nat → Nat} {s : RunState} {x : Nat}
    (h : OtherAccessible hf s x) : Accessible hf s x :=
  h.trans_roots fun r hr => .root (hr.imp_left fun h => by omega)

theorem OtherAccessible.unparked {hf : Nat → Nat} {s : RunState} {x : Nat}
    (hc : ∀ q, s.g.callParked q ≤ s.mine q + hf q) (h : OtherAccessible hf s x) : s.g.UnparkedReach x :=
  h.trans_roots fun r hr => .root (hr.imp_left fun h => by
    simp only [GState.parkedHeld] at h; rw [GState.allParked_eq]; have := hc r; omega)

/-- With no marking (`h0`), no operation in flight (`hp`) and no
increment pending (`hi`), nothing is parked and nothing pending: what the
other threads reach is what they reach through all their references. -/
theorem Accessible.other_of_nil {hf : Nat → Nat} {s : RunState} (h0 : s.g.marks = [])
    (hp : s.g.pend = []) (hi : ∀ r, s.g.L.count (.incPending r) = 0) {x : Nat}
    (h : Accessible hf s x) : OtherAccessible hf s x :=
  h.trans_roots fun r hr => .root (hr.imp_left fun h => by
    simp only [GState.parkedHeld]
    rw [GState.markHeld_nil h0, GState.pendHeld_nil hp, hi]; omega)

/-- What the deletions in progress reach: by owning edges from the
objects being deleted (the references of their nodes not yet dropped,
and what those own). A deletion's steps change only these
(`DelStep`), and only they may change what is reached only from here
(`OtherStep`: what is also `Accessible` may change by any step); they
acquire nothing: what they reach is no reference any
thread can store (`OtherStep`'s store rule asks `Accessible`). -/
abbrev DelAccess (s : RunState) : Nat → Prop :=
  OwnedReach s.g.V.heap s.g.L (fun _ => True) (· ∈ s.g.D)

/-- What the call can reach: by owning edges (`OwnedReach`) from an
address of which the call or its caller holds a reference
(`0 < mine r + hf r`: the caller's borrowed arguments included), or from
a persistent object off the deletion list. -/
abbrev CallAccessible (hf : Nat → Nat) (s : RunState) : Nat → Prop :=
  OwnedReach s.g.V.heap s.g.L (fun _ => True) fun r =>
    0 < s.mine r + hf r ∨ (∃ o, s.g.V.heap r = some o ∧ o.1.rc = 0) ∧ r ∉ s.g.D

/-- An unreferenced object (no thread holds it, beyond `held'`, and each
edge to it is `stale`) that is not persistent is beyond the call's reach,
when the call and its caller hold none of it beyond `held'`. -/
theorem CallAccessible.not_of_unreferenced {hf held' : Nat → Nat} {s : RunState} {y : Nat}
    (hU : Unreferenced s.g.V.heap held' s.g.L y) (hroot : s.mine y + hf y ≤ held' y)
    (hnp : ∀ o, s.g.V.heap y = some o → o.1.rc ≠ 0) : ¬ CallAccessible hf s y := by
  intro h
  cases h with
  | root hr =>
    rcases hr with hr | ⟨⟨o, ho, h0⟩, -⟩
    · have := hU.1; omega
    · exact hnp o ho h0
  | edge _ hy hlt _ => rw [hU.2.2 _ _ hy] at hlt; exact Nat.lt_irrefl _ hlt

/-- What the call may come to see: by owning edges (`OwnedReach`) from
an address of which the call or its caller holds a reference
(`0 < mine r + hf r`), or from a shared object off the deletion list
(multi-threaded or persistent, `isUnshared` false, `is_unshared`:
any thread may reach a shared object, so what hangs from it by owning
edges may reach the call through a step of another thread). A stuck
single-threaded count (`LEAN_RC_STUCK_ST` or below) is unshared: such an
object is one thread's, as a single-threaded one is. Everything the call
reaches is visible (`CallAccessible.visible`); no step makes an old
object visible that was not (`OwnStepM.visible_back`,
`OtherStep.visible_back`). -/
abbrev Visible (hf : Nat → Nat) (s : RunState) : Nat → Prop :=
  OwnedReach s.g.V.heap s.g.L (fun _ => True) fun r =>
    0 < s.mine r + hf r ∨
      (∃ o, s.g.V.heap r = some o ∧ isUnshared o.1.rc = false ∧ (o.1.rc = 0 ∨ ¬ s.g.Marked r)) ∧
        r ∉ s.g.D

/-- What the call reaches is visible: a persistent count is shared. -/
theorem CallAccessible.visible {hf : Nat → Nat} {s : RunState} {x : Nat}
    (h : CallAccessible hf s x) : Visible hf s x :=
  h.trans_roots fun r hr => .root (by
    rcases hr with hr | ⟨⟨o, ho, h0⟩, hD⟩
    · exact .inl hr
    · exact .inr ⟨⟨o, ho, by rw [h0]; decide, .inl h0⟩, hD⟩)

/-- What is visible is allocated and off the deletion list, under the
global invariant with the call's and the caller's references among the
threads'. -/
theorem Visible.live {hf : Nat → Nat} {s : RunState} (hG : GlobalCount s.g.V.heap s.g.held s.g.L s.g.D)
    (hge : ∀ q, s.mine q + hf q ≤ s.g.held q) {x : Nat} (h : Visible hf s x) :
    (s.g.V.heap x).isSome ∧ x ∉ s.g.D := by
  cases h with
  | root hr =>
    rcases hr with hr | ⟨⟨o, ho, -⟩, hD⟩
    · obtain ⟨hD, _, h⟩ := hG.held_live (a := x) (by have := hge x; omega)
      exact ⟨by rw [h]; rfl, hD⟩
    · exact ⟨by rw [ho]; rfl, hD⟩
  | edge _ ho hlt _ => exact hG.owning_live ho hlt

/-- **A closed set beyond the call's sight**: an object of a set `P`
closed under owning-edge parents (an object with an owning edge into
`P` is in `P`), none of whose objects the call or its caller holds a
reference to, and none shared off the deletion list, is not visible. -/
theorem Visible.not_of {hf : Nat → Nat} {s : RunState} {P : Nat → Prop}
    (hroot : ∀ z, P z → s.mine z + hf z = 0 ∧
      ∀ o, s.g.V.heap z = some o → z ∉ s.g.D → isUnshared o.1.rc = true)
    (hclosed : ∀ z w ow, P z → s.g.V.heap w = some ow →
      s.g.L.count (.stale w z) < ow.2.refs.count z → P w)
    {x : Nat} (hx : P x) : ¬ Visible hf s x := by
  intro hv
  induction hv with
  | root hr =>
    obtain ⟨h0, hu⟩ := hroot _ hx
    rcases hr with hr | ⟨⟨o, ho, hs, -⟩, hD⟩
    · omega
    · rw [hu o ho hD] at hs; cases hs
  | edge _ hy hlt _ ih => exact ih (hclosed _ _ _ hx hy hlt)

/-- A primitive meets `OtherStep`'s rule on gained references: it gains
none (`Prim.no_gain`). -/
theorem EnvPrim.gain {c p hf : Nat → Nat} {s s' : RunState} (h : EnvPrim A c p s.g s'.g) :
    ∀ x o o' y, s.g.V.heap x = some o → s'.g.V.heap x = some o' →
      o.2.refs.count y < o'.2.refs.count y → isUnshared o.1.rc = true → Visible hf s x →
      Visible hf s y :=
  fun _ _ _ y ho ho' hlt _ _ => absurd hlt (by rw [h.1.no_gain ho ho' y]; exact Nat.lt_irrefl _)

/-- A primitive meets `OtherStep`'s rule on `stale` entries: it keeps
those of what stays allocated (`Prim.ledger`). -/
theorem EnvPrim.staleRule {c p hf : Nat → Nat} {s s' : RunState} (h : EnvPrim A c p s.g s'.g) :
    ∀ y z, y ∉ s.g.D → (s'.g.V.heap y).isSome →
      s'.g.L.count (.stale y z) ≠ s.g.L.count (.stale y z) → OtherAccessible hf s y ∧ ¬ Visible hf s y :=
  fun _ z _ hy hne => absurd ((h.1.ledger (R := fun _ => False)).stale hy z) hne

/-- **Where `stale` edges live, beyond the call's reach.** An object
being deleted that is not persistent, or one another thread holds
exclusively (`GlobalExclusive` for references `own` beside the call's
and its caller's), is not `CallAccessible`, under the global invariant
and the references partitioned by thread. (The discipline's
`staleSource` admits every source that is not `Visible`, at any count.) -/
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

/-- **The operations in flight, well formed** (ghost state, extended by
later kinds of operation): the ledger's pending acquisitions of each
object are the acquisitions in flight (`incPending a` entries as many
as the `acquire a` records' counts), and each operation's lender is
one. -/
structure GState.PendingWF (g : GState) : Prop where
  ledger : ∀ a, g.L.count (.incPending a) = g.pendAcq a
  lender : ∀ op ∈ g.pend, op.OK g

/-- With no operation in flight and no increment pending, the record is
well formed. -/
theorem GState.PendingWF.nil {g : GState} (hp : g.pend = [] := by rfl)
    (hi : ∀ a, g.L.count (.incPending a) = 0 := by intro a; first | rfl | simp) :
    g.PendingWF :=
  ⟨fun a => by rw [hi a, GState.pendAcq_nil hp], fun op h => by rw [hp] at h; cases h⟩

/-- What holds of a chain's first object, and of each next one when of
the one before, holds of every object of the chain. -/
theorem chain_forall {chain : List Nat} {P : Nat → Prop} (h0 : ∀ h : 0 < chain.length, P chain[0])
    (hs : ∀ k (hk : k + 1 < chain.length), P chain[k] → P chain[k + 1]) : ∀ y ∈ chain, P y := by
  intro y hy
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
  clear hy
  induction k with
  | zero => exact h0 hk
  | succ k ih => exact hs k hk (ih (by omega))

/-- A chain's objects are allocated. -/
theorem GState.ChainTo.live {g : GState} {chain : List Nat} {a : Nat} (h : g.ChainTo chain a)
    {y : Nat} (hy : y ∈ chain) : ∃ o, g.V.heap y = some o := by
  obtain ⟨-, -, hch, src, hlast, o, ho, -⟩ := h
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
  by_cases hk' : k + 1 < chain.length
  · obtain ⟨o, ho, -⟩ := hch k chain[k] chain[k + 1] (List.getElem?_eq_getElem hk)
      (List.getElem?_eq_getElem hk')
    exact ⟨o, ho⟩
  · have : chain.getLast? = some chain[k] := by
      rw [List.getLast?_eq_getElem?, show chain.length - 1 = k by omega, List.getElem?_eq_getElem hk]
    rw [hlast] at this; cases this; exact ⟨o, ho⟩

/-- **The roots an operation in flight exposes** (trusted, with
`GState.PendReach`): the references the operations park (`pendHeld`:
a lender's, which its paused operation keeps), the objects they acquire
(`pendAcq`), and the objects their lenders' slots hang from
(`PendingOp.nodes`). When the operation commits or finishes, these are
what its thread uses again (the target's new references among them),
so what owning edges reach from them is in public use. -/
def GState.PendRoot (g : GState) (r : Nat) : Prop :=
  0 < g.pendHeld r ∨ 0 < g.pendAcq r ∨ ∃ op ∈ g.pend, r ∈ op.nodes

/-- What owning edges reach from the roots the operations in flight
expose (`GState.PendRoot`). -/
abbrev GState.PendReach (g : GState) : Nat → Prop :=
  OwnedReach g.V.heap g.L (fun _ => True) g.PendRoot

/-- **The roots one operation in flight holds or borrows through** (trusted,
with `GState.OpReach`): the references it parks (`PendingOp.parked`: a
lender's, a writer's destination, source and fill argument), the object it
acquires (`PendingOp.acquires`), and the objects its lender's slots hang
from (`PendingOp.nodes`). -/
def PendingOp.Root (op : PendingOp) (r : Nat) : Prop :=
  0 < op.parked r ∨ 0 < op.acquires r ∨ r ∈ op.nodes

/-- **What one operation in flight reaches** (trusted: docs/TRUST.md): owning
edges from its roots (`PendingOp.Root`). An operation's own step
(`PendStep`) touches only this: the objects its thread holds (its parked
references) or borrows through its lender, and what their owning edges
reach (an acquisition's target, through its lender's chain; a writer's
destination, and the source's slot words it stores). So
`OtherStep.access` and `OtherStep.stores` admit an operation's step on
it, tied to the acting record (the one whose multiplicity in `pend` the
step changes): another operation's objects are not this one's to touch.
This excludes no real run, the runtime's paused thread using only what
it holds or borrows, and admits nothing the runtime cannot do. -/
abbrev GState.OpReach (g : GState) (op : PendingOp) : Nat → Prop :=
  OwnedReach g.V.heap g.L (fun _ => True) op.Root

/-- The exposed roots are the operations': kept with them. -/
theorem GState.pendRoot_of_eq {g g' : GState} (h : g'.pend = g.pend) (r : Nat) :
    g'.PendRoot r ↔ g.PendRoot r := by
  unfold GState.PendRoot GState.pendHeld GState.pendAcq; rw [h]

/-- With no operation in flight nothing is exposed. -/
theorem GState.not_pendReach_nil {g : GState} (h : g.pend = []) (x : Nat) : ¬ g.PendReach x :=
  fun hx => by
    induction hx with
    | root hr =>
      rcases hr with hr | hr | ⟨op, hop, -⟩
      · rw [GState.pendHeld_nil h] at hr; exact Nat.lt_irrefl 0 hr
      · rw [GState.pendAcq_nil h] at hr; exact Nat.lt_irrefl 0 hr
      · rw [h] at hop; cases hop
    | edge _ _ _ _ ih => exact ih

/-- With no operation in flight, nothing exposed is marked or reserved
(`Discipline.pendPublic`, vacuously). -/
theorem GState.pendPublic_nil {g : GState} (h : g.pend = [] := by rfl) :
    ∀ x, g.PendReach x → ¬ g.Marked x ∧ ¬ g.Reserved x :=
  fun x hx => absurd hx (GState.not_pendReach_nil h x)

/-- With no marking in progress, nothing is marked or reserved
(`Discipline.pendPublic`, vacuously). -/
theorem GState.pendPublic_of_marks {g : GState} (h : g.marks = [] := by rfl) :
    ∀ x, g.PendReach x → ¬ g.Marked x ∧ ¬ g.Reserved x :=
  fun x _ => ⟨GState.not_marked_nil h x, GState.not_reserved_nil h x⟩

/-- An operation in flight that borrows, an acquisition or a get window, has
a lender at its target, whose objects are the operation's and whose parked
reference it parks; the others are edge writers. -/
theorem PendingOp.OK.lender_or {g : GState} {op : PendingOp} (h : op.OK g) :
    (∃ (a : Nat) (l : Lender), l.OK g a ∧ op.nodes = l.nodes ∧ ∀ q, l.parkedAt q ≤ op.parked q) ∨
      ∃ w, op = .writer w := by
  cases op with
  | acquire a n l => exact .inl ⟨a, l, h.2.1, rfl, fun _ => Nat.le_refl _⟩
  | writer w => exact .inr ⟨w, rfl⟩
  | refGet x w b l =>
    exact .inl ⟨x, l, h.2.2.2.2.2.1, rfl, fun _ => by simp only [PendingOp.parked]; omega⟩

/-- An operation in flight's parked references are among those all of them park. -/
theorem PendingOp.parked_le_pendHeld {g : GState} {op : PendingOp} (h : op ∈ g.pend) (q : Nat) :
    op.parked q ≤ g.pendHeld q := by
  unfold GState.pendHeld
  generalize g.pend = l at h
  induction l with
  | nil => cases h
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h; omega

/-- An operation's acquisitions are among those in flight. -/
theorem GState.acquires_le_pendAcq {g : GState} {op : PendingOp} (h : op ∈ g.pend) (q : Nat) :
    op.acquires q ≤ g.pendAcq q := by
  unfold GState.pendAcq
  generalize g.pend = l at h
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h; omega

/-- What an operation in flight reaches is what the operations expose. -/
theorem GState.OpReach.pendReach {g : GState} {op : PendingOp} (hop : op ∈ g.pend) {x : Nat}
    (hx : g.OpReach op x) : g.PendReach x :=
  hx.trans_roots fun r hr => .root (by
    rcases hr with h | h | h
    · exact .inl (Nat.lt_of_lt_of_le h (PendingOp.parked_le_pendHeld hop r))
    · exact .inr (.inl (Nat.lt_of_lt_of_le h (GState.acquires_le_pendAcq hop r)))
    · exact .inr (.inr ⟨op, hop, h⟩))

/-- An operation in flight's step drops a pending acquisition only by
committing it (`PendStep.commit`): its target is exposed before it. -/
theorem PendStep.incPending_drop {c p : Nat → Nat} {s s' : GState} (h : PendStep A c p s s') {q : Nat}
    (hq : s'.L.count (.incPending q) < s.L.count (.incPending q)) : s.PendRoot q := by
  cases h with
  | start _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hL => rw [hL] at hq; omega
  | store _ _ _ _ _ _ _ _ _ _ hL =>
    rw [hL] at hq; split at hq
    · rw [List.count_append] at hq; omega
    · omega
  | resolve _ _ _ _ _ _ _ _ _ _ _ hperm hL =>
    rw [hL, hperm.count_eq, List.count_append, List.count_append, List.count_replicate,
      List.count_replicate] at hq; simp at hq
  | finish _ _ _ _ _ _ _ _ hL => rw [hL] at hq; omega
  | begin _ _ _ _ _ _ _ _ _ _ hL => rw [hL, List.count_append] at hq; omega
  | @commit _ _ a n l _ L₀ hop _ _ _ _ _ _ _ hperm hL =>
    rw [hL, hperm.count_eq, List.count_append, List.count_replicate] at hq
    by_cases e : q = a
    · subst e
      refine .inr (.inl (Nat.lt_of_lt_of_le ?_ (GState.acquires_le_pendAcq hop q)))
      simp [PendingOp.acquires] at hq ⊢; omega
    · simp [Ne.symm e] at hq
  | getOpen _ _ _ _ _ _ _ _ _ _ hL => rw [hL] at hq; omega
  | @getInc _ _ _ w _ _ hsc hpt =>
    by_cases hs : IsScalar w
    · rw [(hsc hs).2.2] at hq; omega
    · obtain ⟨_, -, -, -, -, -, -, hL⟩ := hpt hs
      rw [hL, List.count_append, List.count_replicate] at hq; simp at hq
  | getClose _ _ _ _ _ _ _ hL => rw [hL] at hq; omega

/-- A persistent object after an operation in flight's step was there
before it, unchanged: a store writes its fresh destination's slot (at
count 1), a resolution moves a count that is not persistent unless it
leaves it so (`incRefN_ne_zero`), a commit a multi-threaded one. -/
theorem PendStep.persistent_back {c p : Nat → Nat} {s s' : GState} (h : PendStep A c p s s')
    {r : Nat} {o' : Obj} (ho' : s'.V.heap r = some o') (h0 : o'.1.rc = 0) : s.V.heap r = some o' := by
  cases h with
  | start _ _ _ _ _ _ _ _ _ _ _ _ _ _ hV => rw [hV] at ho'; exact ho'
  | @store _ _ w hd cap xs a _ _ _ _ _ _ _ _ hV _ _ _ _ _ _ _ _ _ _ _ hrc =>
    rw [hV] at ho'; simp only [LeanHeap.set] at ho'
    split at ho'
    · cases ho'; rw [hrc] at h0; cases h0
    · exact ho'
  | @resolve _ _ w a o L₀ _ _ _ _ _ ho hr _ _ _ hi =>
    obtain ⟨o₁, ho₁, hV', -, -⟩ := hi
    rw [ho] at ho₁; cases ho₁
    rw [hV'] at ho'; simp only [LeanHeap.setRc] at ho'
    split at ho'
    · subst r; rw [ho] at ho'; simp only [Option.map_some, Option.some.injEq] at ho'; subst ho'
      by_cases hz : o.1.rc = 0
      · rw [ho, Obj.with_rc_eq (o := o) (by rw [hz, incRefN_zero])]
      · exact absurd h0 (incRefN_ne_zero _ hr hz)
    · exact ho'
  | finish _ _ _ _ _ hV => rw [hV] at ho'; exact ho'
  | begin _ _ _ _ _ _ _ hV => rw [hV] at ho'; exact ho'
  | @commit _ _ a n l o L₀ _ _ ho hrc _ _ _ hi =>
    obtain ⟨o₁, ho₁, hV', -, -⟩ := hi
    rw [ho] at ho₁; cases ho₁
    rw [hV'] at ho'; simp only [LeanHeap.setRc] at ho'
    split at ho'
    · subst r; rw [ho] at ho'; simp only [Option.map_some, Option.some.injEq] at ho'; subst ho'
      simp only at h0; omega
    · exact ho'
  | @getOpen _ _ x w hd size _ hx _ _ _ _ _ _ _ hV _ _ _ _ _ _ _ _ _ _ hnz =>
    rw [hV] at ho'; simp only [LeanHeap.set] at ho'
    split at ho'
    · cases ho'; exact absurd h0 hnz
    · exact ho'
  | @getInc _ _ _ w _ _ hsc hpt =>
    by_cases hs : IsScalar w
    · rw [(hsc hs).1] at ho'; exact ho'
    · obtain ⟨o, -, ho, hr, -, -, hi, -⟩ := hpt hs
      obtain ⟨o₁, ho₁, hV', -, -⟩ := hi
      rw [ho] at ho₁; cases ho₁
      rw [hV'] at ho'; simp only [LeanHeap.setRc] at ho'
      split at ho'
      · subst r; rw [ho] at ho'; simp only [Option.map_some, Option.some.injEq] at ho'; subst ho'
        by_cases hz : o.1.rc = 0
        · rw [ho, Obj.with_rc_eq (o := o) (by rw [hz, incRefN_zero])]
        · exact absurd h0 (incRefN_ne_zero 1 hr hz)
      · exact ho'
  | @getClose _ _ x w hd size _ _ hx _ _ _ hV _ _ _ _ _ _ _ _ _ _ _ _ hnz =>
    rw [hV] at ho'; simp only [LeanHeap.set] at ho'
    split at ho'
    · cases ho'; exact absurd h0 hnz
    · exact ho'

/-- An edge writer parks its destination. -/
theorem EdgeWriter.parked_dst (w : EdgeWriter) : 1 ≤ w.parked w.dst := by
  unfold EdgeWriter.parked; simp

/-- An edge writer parks its source. -/
theorem EdgeWriter.parked_node {w : EdgeWriter} {y : Nat} (hy : y ∈ w.nodes) : 1 ≤ w.parked y := by
  unfold EdgeWriter.nodes at hy
  unfold EdgeWriter.parked
  split at hy
  · next src e => rw [List.mem_singleton] at hy; subst hy; simp
  · cases hy

/-- An operation in flight's lender's objects outside an acquisition's chain
(an edge writer's source) have a parked reference. -/
theorem GState.pendHeld_writerNode {g : GState} {w : EdgeWriter} (hop : .writer w ∈ g.pend)
    {y : Nat} (hy : y ∈ w.nodes) : 1 ≤ g.pendHeld y := by
  have h1 := PendingOp.parked_le_pendHeld (g := g) hop y
  have h2 := EdgeWriter.parked_node hy
  simp only [PendingOp.parked] at h1; omega

/-- **What the operations in flight expose is reached from their
references, their pending acquisitions or a persistent object**: a
family of roots holding each address of which an operation parks a
reference, each with an increment pending, and each persistent object
off the deletion list reaches it, through the lenders' chains
(`Lender.OK`: a slot's chain from a parked root, a persistent chain
from a persistent one) for their nodes. -/
theorem GState.PendReach.of_roots {g : GState} {Rt : Nat → Prop} (hw : g.PendingWF)
    (h1 : ∀ r, 0 < g.pendHeld r → Rt r) (h2 : ∀ r, 0 < g.L.count (.incPending r) → Rt r)
    (h3 : ∀ r o, g.V.heap r = some o → o.1.rc = 0 → r ∉ g.D → Rt r) {x : Nat}
    (hx : g.PendReach x) : OwnedReach g.V.heap g.L (fun _ => True) Rt x := by
  refine hx.trans_roots fun r hr => ?_
  rcases hr with hr | hr | ⟨op, hop, hn⟩
  · exact .root (h1 r hr)
  · exact .root (h2 r (by rw [hw.ledger]; exact hr))
  · rcases (hw.lender _ hop).lender_or with ⟨a, l, hok, hnl, hpk⟩ | ⟨w, rfl⟩
    rotate_left
    · exact .root (h1 r (by have := GState.pendHeld_writerNode hop hn; omega))
    rw [hnl] at hn
    -- along a chain, each next object by an owning edge from the one before
    have hchain : ∀ {chain : List Nat}, g.ChainTo chain a →
        (∀ h : 0 < chain.length, OwnedReach g.V.heap g.L (fun _ => True) Rt chain[0]) →
        ∀ y ∈ chain, OwnedReach g.V.heap g.L (fun _ => True) Rt y := fun {chain} hc h0 =>
      chain_forall h0 fun k hk ih => by
        obtain ⟨o, ho, hlt⟩ := hc.2.2.1 k chain[k] chain[k + 1]
          (List.getElem?_eq_getElem (by omega)) (List.getElem?_eq_getElem hk)
        exact .edge ih ho (by omega) trivial
    cases l with
    | parked q => simp [Lender.nodes] at hn
    | slot chain =>
      refine hchain hok (fun h0 => .root (h1 _ ?_)) r hn
      cases chain with
      | nil => cases h0
      | cons c t =>
        have h₁ := PendingOp.parked_le_pendHeld hop c; have h₂ := hpk c
        simp [Lender.parkedAt] at h₂ ⊢; omega
    | persistent chain =>
      obtain ⟨hc, r0, o, hh, ho, h0⟩ := hok
      refine hchain hc (fun hl => .root ?_) r hn
      cases chain with
      | nil => cases hl
      | cons c t =>
        simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
        exact h3 _ o ho h0 (hc.2.1 _ List.mem_cons_self)

/-- **What the operations in flight expose the threads reach**, as
`Accessible` counts: an operation's parked references and pending
acquisitions are among the threads' beside the call's and its caller's
(`Discipline.committed`). -/
theorem GState.PendReach.accessible {hf : Nat → Nat} {s : RunState} (hw : s.g.PendingWF)
    (hcom : ∀ q, s.mine q + hf q + s.g.markHeld q + s.g.pendHeld q + s.g.L.count (.incPending q) ≤
      s.g.held q) {x : Nat} (hx : s.g.PendReach x) : Accessible hf s x :=
  GState.PendReach.of_roots hw (fun r h => .inl (by have := hcom r; omega))
    (fun r h => .inl (by have := hcom r; omega)) (fun r o ho h0 hrD => .inr ⟨⟨o, ho, h0⟩, hrD⟩) hx

/-- What the operations in flight expose is reached through references
no marking parks (`GState.UnparkedReach`): the markings park the call's
and its caller's references and the others' they hold apart from the
operations' (`Discipline.committed`, `Discipline.callParked`). -/
theorem GState.PendReach.unparked {hf : Nat → Nat} {s : RunState} (hw : s.g.PendingWF)
    (hcom : ∀ q, s.mine q + hf q + s.g.markHeld q + s.g.pendHeld q + s.g.L.count (.incPending q) ≤
      s.g.held q) (hcp : ∀ q, s.g.callParked q ≤ s.mine q + hf q) {x : Nat}
    (hx : s.g.PendReach x) : s.g.UnparkedReach x :=
  GState.PendReach.of_roots hw
    (fun r h => .inl (by rw [GState.allParked_eq]; have := hcom r; have := hcp r; omega))
    (fun r h => .inl (by rw [GState.allParked_eq]; have := hcom r; have := hcp r; omega))
    (fun r o ho h0 hrD => .inr ⟨⟨o, ho, h0⟩, hrD⟩) hx

/-- What an operation in flight exposes is allocated: a parked
reference's object and an acquisition's target are held
(`Discipline.committed`), a lender's nodes are its chain's
(`GState.ChainTo.live`). -/
theorem GState.PendRoot.isSome {g : GState} {m : Nat → Nat}
    (hG : GlobalCount g.V.heap g.held g.L g.D) (hw : g.PendingWF)
    (hcom : ∀ q, m q + g.markHeld q + g.pendHeld q + g.L.count (.incPending q) ≤ g.held q)
    {r : Nat} (hr : g.PendRoot r) : (g.V.heap r).isSome := by
  have hlive : 1 ≤ g.held r → (g.V.heap r).isSome := fun h1 => by
    obtain ⟨-, o, ho⟩ := hG.held_live h1; rw [ho]; rfl
  rcases hr with hr | hr | ⟨op, hop, hn⟩
  · exact hlive (by have := hcom r; omega)
  · exact hlive (by have := hcom r; rw [hw.ledger] at this; omega)
  · rcases (hw.lender _ hop).lender_or with ⟨a, l, hok, hnl, -⟩ | ⟨w, rfl⟩
    rotate_left
    · exact hlive (by have := hcom r; have := GState.pendHeld_writerNode hop hn; omega)
    rw [hnl] at hn
    cases l with
    | parked q => simp [Lender.nodes] at hn
    | slot chain => obtain ⟨o, ho⟩ := GState.ChainTo.live hok hn; rw [ho]; rfl
    | persistent chain => obtain ⟨o, ho⟩ := GState.ChainTo.live hok.1 hn; rw [ho]; rfl

/-- A chain stays one where its objects stay off the deletion list and
keep their owning edges. -/
theorem GState.ChainTo.mono {g g' : GState} {chain : List Nat} {a : Nat} (h : g.ChainTo chain a)
    (hD : ∀ y ∈ chain, y ∉ g'.D) (hown : ∀ y ∈ chain, ∀ x, g.OwnsEdge y x → g'.OwnsEdge y x) :
    g'.ChainTo chain a := by
  obtain ⟨hne, -, hch, src, hlast, he⟩ := h
  exact ⟨hne, hD, fun k y x hy hx => hown y (List.mem_of_getElem? hy) x (hch k y x hy hx), src, hlast,
    hown src (List.mem_of_getLast? hlast) a he⟩

/-- A chain's first object, at index 0. -/
theorem chain_head {chain : List Nat} {r : Nat} (h : chain.head? = some r) :
    ∀ h0 : 0 < chain.length, chain[0] = r := by
  match chain, h with
  | _ :: _, rfl => intro _; rfl

/-- A lender's chain and what roots it: a reference parked to its first
object (`slot`), or a persistent first object (`persistent`). -/
theorem Lender.OK.chain {g : GState} {a : Nat} {l : Lender} (h : l.OK g a) (hn : l.nodes ≠ []) :
    g.ChainTo l.nodes a ∧ ((∀ h0 : 0 < l.nodes.length, l.parkedAt l.nodes[0] = 1) ∨
      ∀ h0 : 0 < l.nodes.length, ∃ o, g.V.heap l.nodes[0] = some o ∧ o.1.rc = 0) := by
  cases l with
  | parked q => exact absurd rfl hn
  | slot chain =>
    refine ⟨h, .inl fun h0 => ?_⟩
    match chain, h0 with
    | r :: _, _ => simp [Lender.nodes, Lender.parkedAt]
  | persistent chain =>
    obtain ⟨hc, r, o, hr, ho, h0⟩ := h
    refine ⟨hc, .inr fun hl => ⟨o, ?_, h0⟩⟩
    simp only [Lender.nodes, chain_head hr]; exact ho

/-- A lender's objects are off the deletion list. -/
theorem Lender.OK.nodes_notD {g : GState} {a : Nat} {l : Lender} (h : l.OK g a) {y : Nat}
    (hy : y ∈ l.nodes) : y ∉ g.D :=
  (h.chain (List.ne_nil_of_mem hy)).1.2.1 y hy

/-- A lender's objects are allocated. -/
theorem Lender.OK.nodes_live {g : GState} {a : Nat} {l : Lender} (h : l.OK g a) {y : Nat}
    (hy : y ∈ l.nodes) : ∃ o, g.V.heap y = some o :=
  (h.chain (List.ne_nil_of_mem hy)).1.live hy

/-- An operation in flight's lender's objects are off the deletion list. -/
theorem PendingOp.OK.nodes_notD {g : GState} {op : PendingOp} (h : op.OK g) {y : Nat}
    (hy : y ∈ op.nodes) : y ∉ g.D := by
  cases op with
  | acquire a n l => exact h.2.1.nodes_notD hy
  | writer w => exact (h y hy).1
  | refGet x w b l => exact h.2.2.2.2.2.1.nodes_notD hy


/-- A lender stays one, through no closure slot, across a step keeping its
objects: their bodies, a persistent count, off the deletion list, and
their `stale` entries and attributed pending increments. -/
theorem Lender.OK.step {g g' : GState} {l : Lender} {a : Nat} (hok : l.OK g a)
    (hncl : ∀ y ∈ l.nodes, g.NoClosureLender y)
    (hn : ∀ y ∈ l.nodes, ∀ o, g.V.heap y = some o →
      (∃ o', g'.V.heap y = some o' ∧ o'.2 = o.2 ∧ (o.1.rc = 0 → o'.1.rc = 0)) ∧ y ∉ g'.D ∧
        (∀ z, g'.L.count (.stale y z) = g.L.count (.stale y z)) ∧
        ∀ z, g'.L.count (.edgeInc y z) = g.L.count (.edgeInc y z)) :
    l.OK g' a ∧ ∀ y ∈ l.nodes, g'.NoClosureLender y := by
  have hown : ∀ y ∈ l.nodes, ∀ x, g.OwnsEdge y x → g'.OwnsEdge y x := fun y hy x ⟨o, ho, hlt⟩ => by
    obtain ⟨⟨o', ho', hb, -⟩, -, hst, hei⟩ := hn y hy o ho
    exact ⟨o', ho', by rw [hst, hei, hb]; exact hlt⟩
  have hD : ∀ y ∈ l.nodes, y ∉ g'.D := fun y hy => by
    obtain ⟨oy, hoy⟩ := hok.nodes_live hy
    exact (hn y hy oy hoy).2.1
  refine ⟨?_, fun y hy o' size v cl ho' hb' => ?_⟩
  rotate_left
  · obtain ⟨oy, hoy⟩ := hok.nodes_live hy
    obtain ⟨⟨o'', ho'', hb, -⟩, -⟩ := hn y hy oy hoy
    rw [ho''] at ho'; cases ho'
    exact hncl y hy oy size v cl hoy (hb ▸ hb')
  cases l with
  | parked q => exact hok
  | slot chain => exact GState.ChainTo.mono hok hD hown
  | persistent chain =>
    obtain ⟨hc, r, o, hr, ho, h0⟩ := hok
    have hrm : r ∈ chain := List.mem_of_mem_head? hr
    obtain ⟨⟨o', ho', -, hrc⟩, -⟩ := hn r hrm o ho
    exact ⟨hc.mono hD hown, r, o', hr, ho', hrc h0⟩

/-- **The operations in flight stay well formed** across a step that keeps
them and the pending acquisitions, and keeps each lender's objects: their
bodies, a persistent count, off the deletion list, and their `stale`
entries and attributed pending increments. -/
theorem GState.PendingWF.step {g g' : GState} (hw : g.PendingWF)
    (hp : ∀ op ∈ g'.pend, op ∈ g.pend) (ha : ∀ a, g'.pendAcq a = g.pendAcq a)
    (hi : ∀ a, g'.L.count (.incPending a) = g.L.count (.incPending a))
    (hnode : ∀ op ∈ g.pend, ∀ y ∈ op.nodes, ∀ o, g.V.heap y = some o →
      (∃ o', g'.V.heap y = some o' ∧ o'.2 = o.2 ∧ (o.1.rc = 0 → o'.1.rc = 0)) ∧ y ∉ g'.D ∧
        (∀ z, g'.L.count (.stale y z) = g.L.count (.stale y z)) ∧
        ∀ z, g'.L.count (.edgeInc y z) = g.L.count (.edgeInc y z))
    (hwin : ∀ x w b l, .refGet x w b l ∈ g'.pend → ∀ o, g.V.heap x = some o →
      (∃ o', g'.V.heap x = some o' ∧ o'.2 = o.2 ∧ (o.1.rc ≠ 0 → o'.1.rc ≠ 0)) ∧ x ∉ g'.D)
    (hwsh : ∀ x w b l, .refGet x w b l ∈ g'.pend → ∀ y o, (y = x ∨ y = w ∧ ¬ IsScalar w) → g.V.heap y = some o →
      isUnshared o.1.rc = false → ∃ o', g'.V.heap y = some o' ∧ isUnshared o'.1.rc = false)
    (hwc : ∀ x, g'.winCount x ≤ g.winCount x) :
    g'.PendingWF := by
  refine ⟨fun a => by rw [hi, hw.ledger, ha], fun op hop' => ?_⟩
  have hop := hp op hop'
  have hok := hw.lender op hop
  have hn := hnode op hop
  cases op with
  | acquire t n l =>
    obtain ⟨hnb, hok, hncl⟩ := hok
    exact ⟨hnb, hok.step hncl hn⟩
  | writer w =>
    intro y hy
    obtain ⟨hyD, h, cap, ys, hys⟩ := hok y hy
    obtain ⟨⟨o', ho', hb, -⟩, hD', -⟩ := hn y hy _ hys
    exact ⟨hD', o'.1, cap, ys, by rw [ho']; exact congrArg some (Prod.ext rfl hb)⟩
  | refGet x w b l =>
    obtain ⟨hw0, -, ⟨h, size, hx, hxs, hnz⟩, hc, hws, hok, hncl, hxn⟩ := hok
    obtain ⟨⟨o', ho', hb, hnz'⟩, hD'⟩ := hwin x w b l hop' _ hx
    obtain ⟨o'', ho'', hxs'⟩ := hwsh x w b l hop' x _ (.inl rfl) hx hxs
    rw [ho'] at ho''; cases ho''
    refine ⟨hw0, hD', ⟨o'.1, size, by rw [ho']; exact congrArg some (Prod.ext rfl hb), hxs', hnz' hnz⟩,
      Nat.le_trans (hwc x) hc, fun hs => ?_, (hok.step hncl hn).1, (hok.step hncl hn).2, hxn⟩
    obtain ⟨ow, how, hwu⟩ := hws hs
    exact hwsh x w b l hop' w ow (.inr ⟨rfl, hs⟩) how hwu

/-- `GState.PendingWF.step` for a step keeping the operations in flight. -/
theorem GState.PendingWF.step_eq {g g' : GState} (hw : g.PendingWF) (hp : g'.pend = g.pend)
    (hi : ∀ a, g'.L.count (.incPending a) = g.L.count (.incPending a))
    (hnode : ∀ op ∈ g.pend, ∀ y ∈ op.nodes, ∀ o, g.V.heap y = some o →
      (∃ o', g'.V.heap y = some o' ∧ o'.2 = o.2 ∧ (o.1.rc = 0 → o'.1.rc = 0)) ∧ y ∉ g'.D ∧
        (∀ z, g'.L.count (.stale y z) = g.L.count (.stale y z)) ∧
        ∀ z, g'.L.count (.edgeInc y z) = g.L.count (.edgeInc y z))
    (hwin : ∀ x w b l, .refGet x w b l ∈ g'.pend → ∀ o, g.V.heap x = some o →
      (∃ o', g'.V.heap x = some o' ∧ o'.2 = o.2 ∧ (o.1.rc ≠ 0 → o'.1.rc ≠ 0)) ∧ x ∉ g'.D)
    (hwsh : ∀ x w b l, .refGet x w b l ∈ g'.pend → ∀ y o, (y = x ∨ y = w ∧ ¬ IsScalar w) → g.V.heap y = some o →
      isUnshared o.1.rc = false → ∃ o', g'.V.heap y = some o' ∧ isUnshared o'.1.rc = false) :
    g'.PendingWF :=
  hw.step (fun op h => hp ▸ h) (fun a => by unfold GState.pendAcq; rw [hp]) hi hnode hwin hwsh
    fun x => Nat.le_of_eq (by unfold GState.winCount; rw [hp])

/-- An unshared object has no get window open: a window's ref is shared. -/
theorem GState.PendingWF.getWin_none {g : GState} (hw : g.PendingWF) {y : Nat} {o : Obj}
    (ho : g.V.heap y = some o) (hu : isUnshared o.1.rc = true) : g.getWin y = none := by
  cases e : g.getWin y with
  | none => rfl
  | some w =>
    obtain ⟨b, l, hm⟩ := GState.getWin_mem e
    obtain ⟨-, -, ⟨h, size, hx, hxs, -⟩, -⟩ := hw.lender _ hm
    rw [ho] at hx; cases hx; rw [hu] at hxs; cases hxs

/-- An open get window's word, not a scalar, is shared: what a get takes
from a shared ref is published. -/
theorem GState.PendingWF.winWord_shared {g : GState} (hw : g.PendingWF) {y w : Nat}
    (h : g.getWin y = some w) (hs : ¬ IsScalar w) :
    ∃ o, g.V.heap w = some o ∧ isUnshared o.1.rc = false :=
  let ⟨_, _, hm⟩ := GState.getWin_mem h
  (hw.lender _ hm).2.2.2.2.1 hs

/-- An address the heap does not hold has no get window open: a window's
ref is allocated. -/
theorem GState.PendingWF.getWin_none_of_heap {g : GState} (hw : g.PendingWF) {y : Nat}
    (h : g.V.heap y = none) : g.getWin y = none := by
  cases e : g.getWin y with
  | none => rfl
  | some w =>
    obtain ⟨b, l, hm⟩ := GState.getWin_mem e
    obtain ⟨-, -, ⟨hh, size, hx, -⟩, -⟩ := hw.lender _ hm
    rw [h] at hx; cases hx

/-- An object whose body is not an emptied ref has no get window open:
a window's ref is a ref, its slot null. -/
theorem GState.PendingWF.noWindow_of_body {g : GState} (hw : g.PendingWF) {t : Nat} {o : Obj}
    (ho : g.V.heap t = some o) (hb : ∀ size, o.2 ≠ .sealed .ref size [0]) :
    ∀ w b l, PendingOp.refGet t w b l ∉ g.pend := fun _ _ _ hm => by
  obtain ⟨-, -, ⟨h, size, hx, -⟩, -⟩ := hw.lender _ hm
  rw [ho] at hx; cases hx; exact hb size rfl

theorem ledgerAt_filter_split (p : InFlight → Bool) (L : List InFlight) (a : Nat) :
    ledgerAt L a = ledgerAt (L.filter p) a + ledgerAt (L.filter fun x => !p x) a := by
  induction L with
  | nil => simp [ledgerAt_nil]
  | cons x t ih =>
    by_cases hx : p x = true
    · simp only [List.filter_cons, hx, Bool.not_true, ite_true, Bool.false_eq_true, ite_false,
        ledgerAt_cons]
      omega
    · simp only [List.filter_cons, hx, Bool.not_false, ite_true, Bool.false_eq_true, ite_false,
        ledgerAt_cons]
      omega

theorem ledgerAt_nonneg_of_nonneg {L : List InFlight} {a : Nat} (h : ∀ x ∈ L, x.target = a → 0 ≤ x.weight) :
    0 ≤ ledgerAt L a := by
  induction L with
  | nil => simp [ledgerAt_nil]
  | cons x t ih =>
    rw [ledgerAt_cons]
    have := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    split
    · have := h x List.mem_cons_self ‹_›; omega
    · omega

/-- **An object counted by its holders' references alone has no live
slot to it**: at a count the threads' references make up (`n ≤ held a`),
with every ledger entry about it of nonnegative weight but its `stale`
ones, each object's slots to it are its `stale` entries for them. -/
theorem GlobalCount.refs_eq_stale {H : LeanHeap} {held : Nat → Nat} {L : List InFlight}
    {D : List Nat} (h : GlobalCount H held L D) {a : Nat} {o : Obj} (ho : H a = some o)
    (haD : a ∉ D) {n : Nat} (hn : rawCount o.1.rc = some n) (hle : n ≤ held a)
    (hw : ∀ x ∈ L, x.target = a → x.src.isSome ∨ 0 ≤ x.weight) :
    ∀ c oc, H c = some oc → oc.2.refs.count a = L.count (.stale c a) := by
  obtain ⟨S, hS, hcnt, -, -, -, hst⟩ := h
  have he := hcnt a o n ho haD hn
  let p : InFlight → Bool := fun x => decide (x.target = a → x.src.isSome)
  have hsplit := ledgerAt_filter_split p L a
  have hpos : 0 ≤ ledgerAt (L.filter fun x => !p x) a := ledgerAt_nonneg_of_nonneg fun x hx hxa => by
    obtain ⟨hxL, hpx⟩ := List.mem_filter.mp hx
    simp only [p, Bool.not_eq_true', decide_eq_false_iff_not] at hpx
    exact (hw x hxL hxa).resolve_left fun hs => hpx fun _ => hs
  have hstale : ∀ c, (L.filter p).count (.stale c a) = L.count (.stale c a) := fun c =>
    List.count_filter (by simp [p, InFlight.src])
  have hU := unreferenced_of_balance (held := fun _ => 0) (L := L.filter p) hS
    (fun src => by rw [hstale]; exact hst src a) rfl
    (fun x hx hxa => by
      have := (List.mem_filter.mp hx).2
      simp only [p, decide_eq_true_eq] at this
      exact this hxa)
    (by omega)
  intro c oc hc
  rw [hU.2.2 c oc hc, hstale]

/-- **An edge writer's record, well formed in `g`** (`PendingEdgesWF`): its
destination is an allocated array `.array cap xs`, `xs` the
`cursor` slots stored (at most `size`, at most `cap`), off the deletion list,
reserved by no marking, with no `stale` slot; its outstanding slots are
distinct stored pointer slots. The destination is the writing thread's
fresh object, private to it until `finish` returns it: the threads hold
one reference to it, the one the writer parks (`held`), no object has an
edge to it (`unref`), and a fill's stored slots each hold its argument
(`fill`). These are what `PendStep.start` asks, kept because no other
thread has a reference to the destination to store, acquire or drop
(`OtherStep.writerFrame`); dst is a fresh object private to the writing
thread until finish, so no real run is excluded. Each outstanding slot's
word has a lender (`lend`, as `PendStep.store` asks): an owning edge from
the destination (a fill's first slot) or the copy's source (its slot of
the same index), both parked, so what the call's drop can exhaust is no
outstanding slot's word (`Discipline.noSrcless_of_exhausts`); the
lender's objects are kept by the other threads' steps
(`OtherStep.pendFrame`, the source being `PendingOp.nodes`). -/
structure EdgeWriter.WF (g : GState) (w : EdgeWriter) : Prop where
  body : ∃ h cap xs, g.V.heap w.dst = some (h, .array cap xs) ∧ xs.length = w.cursor ∧
    w.cursor ≤ w.size ∧ w.size ≤ cap
  notD : w.dst ∉ g.D
  notReserved : ¬ g.Reserved w.dst
  noStale : ∀ z, g.L.count (.stale w.dst z) = 0
  outNodup : w.out.Nodup
  out : ∀ k ∈ w.out, k < w.cursor ∧ ¬ IsScalar (g.slotWord w.dst k)
  held : g.held w.dst = 1
  rc : ∀ o, g.V.heap w.dst = some o → o.1.rc = 1
  noNeg : ∀ x ∈ g.L, x.target = w.dst → x.src.isSome ∨ 0 ≤ x.weight
  srcClean : ∀ y, w.op = .copy y → (g.V.heap y).isSome ∧ ∀ z, g.L.count (.stale y z) = 0
  fill : ∀ v, w.op = .fill v → ∀ k < w.cursor, g.slotWord w.dst k = v
  lend : ∀ k ∈ w.out, ∃ y, (y = w.dst ∨ w.op = .copy y) ∧ g.OwnsEdge y (g.slotWord w.dst k)

/-- **No object has a live slot to a writer's destination** (derived from the
global count): its count, 1, is its one reference's, the parked one, and no
ledger entry about it but its `stale` ones has negative weight (`noNeg`), so
each object's slots to it are its `stale` entries for them: slots naming its
address from before the address was reused, which own nothing. -/
theorem EdgeWriter.WF.unref {g : GState} {w : EdgeWriter} (hwf : w.WF g)
    (hG : GlobalCount g.V.heap g.held g.L g.D) :
    ∀ y o, g.V.heap y = some o → o.2.refs.count w.dst = g.L.count (.stale y w.dst) := by
  obtain ⟨hd, cap, xs, hb, -⟩ := hwf.body
  have hrc : hd.rc = 1 := hwf.rc _ hb
  exact hG.refs_eq_stale hb hwf.notD (n := 1) (by simp [hrc, rawCount])
    (Nat.le_of_eq hwf.held.symm) hwf.noNeg

/-- So no owning edge reaches it. -/
theorem EdgeWriter.WF.not_owned {g : GState} {w : EdgeWriter} (hwf : w.WF g)
    (hG : GlobalCount g.V.heap g.held g.L g.D) {y : Nat} {o : Obj} (hy : g.V.heap y = some o) :
    ¬ g.L.count (.stale y w.dst) < o.2.refs.count w.dst := by
  rw [hwf.unref hG y o hy]; exact Nat.lt_irrefl _

/-- **The pending increments of written edges, each its writer's** (part of the
ownership discipline, `Discipline.pendingEdge`; trusted: docs/TRUST.md):
- `ledger`: the ledger's `edgeInc` entries are the projection of the writers'
  outstanding slots (`GState.writerEntries`: each key `(writer, slot k, target
  a)` an `edgeInc dst a` entry, `a` the word the destination holds at `k`). The
  entries are a multiset by source and target; the key, the slot, is the
  writer's record's, so two slots holding the same pointer are two keys, and a
  writer's step resolving a slot names it from its own record (`PendStep`).
  With the destinations distinct (`dsts`), the records determine the keyed
  multiset, and an entry is attributed to its writer and slot by the ledger
  tie, not by a premise at the run's entry;
- `wf`: each record is well formed (`EdgeWriter.WF`): its destination's stored
  slots and its outstanding ones (the destination's bytes are not in the
  record: a writer's `finish` asks them encoded, and no other thread's step
  changes them, `OtherStep.writer_unchanged`);
- `hidden`: each destination is not `Visible` to the call. It is out of the
  other threads' reach too (`Discipline.dst_not_otherAccessible`:
  `OtherAccessible` discounts the parked references, the destination's one
  among them, and no object has an owning edge to it): another thread's step
  keeping the operations in flight leaves its heap entry and bytes as they
  are by the access rule (`OtherStep.writer_unchanged`), its references,
  deletion, reservation and `stale` entries by `OtherStep.writerFrame`, and
  the call's own steps change only what they see. -/
structure PendingEdgesWF (hf : Nat → Nat) (s : RunState) : Prop where
  ledger : ∀ r a, s.g.L.count (.edgeInc r a) = s.g.writerEntries.count (.edgeInc r a)
  dsts : (s.g.writers.map (·.dst)).Nodup
  wf : ∀ w ∈ s.g.writers, w.WF s.g
  hidden : ∀ w ∈ s.g.writers, ¬ Visible hf s w.dst

/-- With no writer in flight and no `edgeInc` entry, there is no writer's
record to keep. -/
theorem PendingEdgesWF.of_noWriters {hf : Nat → Nat} {s : RunState} (hw : s.g.writers = [])
    (hL : ∀ r a, s.g.L.count (.edgeInc r a) = 0) : PendingEdgesWF hf s where
  ledger r a := by rw [hL]; simp [GState.writerEntries, hw]
  dsts := by rw [hw]; exact List.nodup_nil
  wf w h := by rw [hw] at h; cases h
  hidden w h := by rw [hw] at h; cases h

/-- With no operation in flight and no `edgeInc` entry, there is no writer's
record to keep. -/
theorem PendingEdgesWF.of_nil {hf : Nat → Nat} {s : RunState} (hp : s.g.pend = [])
    (hL : ∀ r a, s.g.L.count (.edgeInc r a) = 0) : PendingEdgesWF hf s :=
  .of_noWriters (GState.writers_nil hp) hL

/-- The indices of a list's elements equal to `a`, counted, are its count of `a`. -/
theorem List.length_filter_range_getD (xs : List Nat) (a : Nat) :
    ((List.range xs.length).filter fun k => xs.getD k 0 = a).length = xs.count a := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_map]
    simp only [Function.comp_def, List.getD_cons_succ, List.getD_cons_zero, List.count_cons]
    by_cases e : x = a
    · subst e; simpa [List.getD_eq_getElem?_getD] using ih
    · have : (x == a) = false := by simpa using e
      simpa [e, this, List.getD_eq_getElem?_getD] using ih

/-- A sum over a list of writers keyed by distinct destinations, each term
nonzero only at the destination `r` and there at most `B`, is at most `B`. -/
theorem List.sum_map_le_of_nodup_key {α : Type} (l : List α) (d : α → Nat) (g : α → Nat)
    (r B : Nat) (hn : (l.map d).Nodup) (hg : ∀ w ∈ l, g w ≠ 0 → d w = r ∧ g w ≤ B) :
    (l.map g).sum ≤ B := by
  induction l with
  | nil => simp
  | cons w t ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    simp only [List.map_cons, List.sum_cons]
    have iht := ih hn.2 fun w' hw' => hg w' (List.mem_cons_of_mem _ hw')
    by_cases h0 : g w = 0
    · rw [h0]; omega
    · obtain ⟨hd, hle⟩ := hg w (List.mem_cons_self ..) h0
      have : (t.map g).sum = 0 := by
        refine List.sum_eq_zero_iff_forall_eq_nat.2 fun n hn' => ?_
        obtain ⟨w', hw', rfl⟩ := List.mem_map.1 hn'
        refine Nat.eq_zero_of_not_pos fun hp => ?_
        obtain ⟨hd', -⟩ := hg w' (List.mem_cons_of_mem _ hw') (Nat.pos_iff_ne_zero.1 hp)
        exact hn.1 (List.mem_map.2 ⟨w', hw', by rw [hd, hd']⟩)
      omega

/-- **One writer's outstanding increments of an edge are among the edge's
slots** (`EdgeWriter.WF`'s `out`: distinct stored pointer slots). -/
theorem EdgeWriter.WF.count_le {g : GState} {w : EdgeWriter} (hw : w.WF g) (a : Nat) :
    ∃ o, g.V.heap w.dst = some o ∧
      (w.out.map fun k => InFlight.edgeInc w.dst (g.slotWord w.dst k)).count
        (.edgeInc w.dst a) ≤ o.2.refs.count a := by
  obtain ⟨h, cap, xs, hb, hlen, -⟩ := hw.body
  refine ⟨_, hb, ?_⟩
  have hs : ∀ k, g.slotWord w.dst k = xs.getD k 0 := fun k => by
    simp [GState.slotWord, hb, ObjBody.elems]
  have hc : (w.out.map fun k => InFlight.edgeInc w.dst (g.slotWord w.dst k)).count
      (.edgeInc w.dst a) = (w.out.filter fun k => xs.getD k 0 == a).length := by
    unfold List.count
    rw [List.countP_map, List.countP_eq_length_filter]
    congr 1
    refine List.filter_congr fun k _ => ?_
    simp only [Function.comp_def, hs]
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, InFlight.edgeInc.injEq]
    exact ⟨And.right, fun h => ⟨rfl, h⟩⟩
  rw [hc]
  by_cases ha : IsScalar a
  · -- a scalar is in no outstanding slot
    suffices (w.out.filter fun k => xs.getD k 0 == a) = [] by rw [this]; exact Nat.zero_le _
    refine List.filter_eq_nil_iff.2 fun k hk he => ?_
    have he : xs.getD k 0 = a := by simpa using he
    exact (hw.out k hk).2 (by rw [hs, he]; exact ha)
  have hsub : (w.out.filter fun k => xs.getD k 0 == a) ⊆
      ((List.range xs.length).filter fun k => xs.getD k 0 = a) := fun k hk => by
    obtain ⟨hk, he⟩ := List.mem_filter.1 hk
    exact List.mem_filter.2 ⟨List.mem_range.2 (hlen ▸ (hw.out k hk).1), by simpa using he⟩
  refine Nat.le_trans (List.Nodup.length_le_of_subset (hw.outNodup.filter _) hsub) ?_
  rw [List.length_filter_range_getD]
  simp only [ObjBody.refs, ObjBody.fields]
  rw [List.count_filter (by simp [ha])]
  exact Nat.le_refl _

/-- **An attributed pending increment is backed by its edge**, of an object
off the deletion list, reserved by no marking and not visible to the other
threads (its writer's destination): the bound
`GlobalCount.staleTo_add_edgeIncTo_le` asks. -/
theorem PendingEdgesWF.edge_le {hf : Nat → Nat} {s : RunState} (hp : PendingEdgesWF hf s)
    (r a : Nat) (hpos : 0 < s.g.L.count (.edgeInc r a)) :
    r ∉ s.g.D ∧ ¬ s.g.Reserved r ∧ ¬ Visible hf s r ∧
      ∃ o, s.g.V.heap r = some o ∧
        s.g.L.count (.stale r a) + s.g.L.count (.edgeInc r a) ≤ o.2.refs.count a := by
  rw [hp.ledger] at hpos ⊢
  obtain ⟨w, hw, hm⟩ := List.mem_flatMap.1 (List.count_pos_iff.1 hpos)
  obtain ⟨k, -, he⟩ := List.mem_map.1 hm
  simp only [InFlight.edgeInc.injEq] at he
  obtain ⟨rfl, -⟩ := he
  have hwf := hp.wf w hw
  obtain ⟨o, ho, -⟩ := hwf.count_le a
  refine ⟨hwf.notD, hwf.notReserved, hp.hidden w hw, o, ho, ?_⟩
  rw [hwf.noStale, Nat.zero_add, GState.writerEntries, List.count_flatMap]
  refine List.sum_map_le_of_nodup_key _ (·.dst) _ w.dst _ hp.dsts fun w' hw' h0 => ?_
  simp only [Function.comp] at h0 ⊢
  obtain ⟨k', -, he'⟩ := List.mem_map.1 (List.count_pos_iff.1 (Nat.pos_of_ne_zero h0))
  simp only [InFlight.edgeInc.injEq] at he'
  obtain ⟨hd, -⟩ := he'
  refine ⟨hd, ?_⟩
  obtain ⟨o', ho', hle⟩ := (hp.wf w' hw').count_le a
  rw [hd, ho] at ho'; cases ho'
  rw [← hd]; exact hle

/-- **An attributed increment has a lender** (`EdgeWriter.WF.lend`): an
`edgeInc r a` entry is a writer's, `r` its destination and `a` an
outstanding slot's word, owned by an edge from the destination or the
copy's source. -/
theorem PendingEdgesWF.edgeLender {hf : Nat → Nat} {s : RunState} (hp : PendingEdgesWF hf s)
    {r a : Nat} (hpos : 0 < s.g.L.count (.edgeInc r a)) :
    ∃ w ∈ s.g.writers, ∃ y, (y = w.dst ∨ w.op = .copy y) ∧ s.g.OwnsEdge y a := by
  rw [hp.ledger] at hpos
  obtain ⟨w, hw, hm⟩ := List.mem_flatMap.1 (List.count_pos_iff.1 hpos)
  obtain ⟨k, hk, he⟩ := List.mem_map.1 hm
  simp only [InFlight.edgeInc.injEq] at he
  obtain ⟨-, rfl⟩ := he
  exact ⟨w, hw, (hp.wf w hw).lend k hk⟩

theorem List.flatMap_congr_mem {α β : Type} {f g : α → List β} :
    ∀ {l : List α}, (∀ a ∈ l, f a = g a) → l.flatMap f = l.flatMap g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.flatMap_cons, List.flatMap_cons, h a List.mem_cons_self,
      List.flatMap_congr_mem fun b hb => h b (List.mem_cons_of_mem _ hb)]

/-- The writers' keyed entries depend only on the writers and their
destinations' heap entries. -/
theorem GState.slotWord_congr {g g' : GState} {r : Nat}
    (hh : (g'.V.heap r).map Prod.snd = (g.V.heap r).map Prod.snd) (k : Nat) :
    g'.slotWord r k = g.slotWord r k := by
  unfold GState.slotWord
  cases h1 : g'.V.heap r <;> cases h2 : g.V.heap r <;> rw [h1, h2] at hh <;> simp at hh ⊢
  rw [hh]

theorem GState.writerEntries_congr {g g' : GState} (hw : g'.writers = g.writers)
    (hh : ∀ w ∈ g.writers, (g'.V.heap w.dst).map Prod.snd = (g.V.heap w.dst).map Prod.snd) :
    g'.writerEntries = g.writerEntries := by
  unfold GState.writerEntries; rw [hw]
  refine List.flatMap_congr_mem fun w hw' => List.map_congr_left fun k _ => ?_
  rw [GState.slotWord_congr (hh w hw')]

/-- The objects a step must keep for an operation in flight (`GState.PendKept`):
its lender's (`PendingOp.nodes`), and an open get window's ref while the
window stays open past the step (`op ∈ g'.pend`): the window's own steps
(`PendStep.getInc`, `getClose`) replace or erase its record, and every
other ref primitive on the ref spins while its slot is null. -/
def PendingOp.keptAt (g' : GState) : PendingOp → List Nat
  | .refGet x w b l => if PendingOp.refGet x w b l ∈ g'.pend then x :: l.nodes else l.nodes
  | op => op.nodes

/-- A lender's objects are among those a step keeps. -/
theorem PendingOp.nodes_keptAt {op : PendingOp} (g' : GState) {y : Nat} (h : y ∈ op.nodes) :
    y ∈ op.keptAt g' := by
  cases op with
  | refGet x w b l =>
    simp only [PendingOp.keptAt]; split
    · exact List.mem_cons_of_mem _ h
    · exact h
  | _ => exact h

/-- What a step keeps of a well-formed operation is off the deletion list. -/
theorem PendingOp.OK.keptAt_notD {g g' : GState} {op : PendingOp} (h : op.OK g) {y : Nat}
    (hy : y ∈ op.keptAt g') : y ∉ g.D := by
  cases op with
  | refGet x w b l =>
    simp only [PendingOp.keptAt] at hy
    split at hy
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact h.2.1
      · exact h.nodes_notD hy
    · exact h.nodes_notD hy
  | _ => exact h.nodes_notD hy

/-- **A step keeps the lenders' objects and the open get windows' refs**
(`PendingOp.keptAt`): each keeps its body, a persistent count, stays off
the deletion list and keeps its `stale` entries; an open window's ref
does not become persistent: `lean_mark_persistent` (object.cpp) reads
a ref's `m_value` and writes its `m_rc` non-atomically, a data race with
the getter's exchanges of the slot while the window is open, so no
race-free execution marks a window's ref mid-window (a persistent ref's
get, a window on a ref already persistent, is not modelled: PREF). -/
def GState.PendKept (g g' : GState) : Prop :=
  ∀ op ∈ g.pend, ∀ y ∈ op.keptAt g', ∀ o, g.V.heap y = some o →
    (∃ o', g'.V.heap y = some o' ∧ o'.2 = o.2 ∧ (o.1.rc = 0 → o'.1.rc = 0) ∧
      ((op.getWord? y).isSome → o'.1.rc = 0 → o.1.rc = 0)) ∧ y ∉ g'.D ∧
      ∀ z, g'.L.count (.stale y z) = g.L.count (.stale y z)

/-- A step keeping the lenders' objects keeps each one's body and a persistent count. -/
theorem GState.PendKept.body {g g' : GState} (h : g.PendKept g') {op : PendingOp} (hop : op ∈ g.pend)
    {y : Nat} (hy : y ∈ op.keptAt g') {o : Obj} (ho : g.V.heap y = some o) :
    ∃ o', g'.V.heap y = some o' ∧ o'.2 = o.2 ∧ (o.1.rc = 0 → o'.1.rc = 0) :=
  let ⟨⟨o', a, b, c, _⟩, _⟩ := h op hop y hy o ho
  ⟨o', a, b, c⟩

/-- With no operation in flight, any step keeps the lenders' objects. -/
theorem GState.PendKept.of_nil {g g' : GState} (h : g.pend = []) : g.PendKept g' := by
  intro op hop; rw [h] at hop; cases hop


/-- A step keeps an open get window's ref while the window stays open. -/
theorem GState.PendKept.window {g g' : GState} (h : g.PendKept g') {x w : Nat} {b : Bool} {l : Lender}
    (hm : .refGet x w b l ∈ g.pend) (hm' : .refGet x w b l ∈ g'.pend) {o : Obj} (ho : g.V.heap x = some o) :
    (∃ o', g'.V.heap x = some o' ∧ o'.2 = o.2 ∧ (o.1.rc ≠ 0 → o'.1.rc ≠ 0)) ∧ x ∉ g'.D := by
  obtain ⟨⟨o', ho', hb, -, hnz⟩, hD, -⟩ := h _ hm x (by simp [PendingOp.keptAt, hm']) o ho
  exact ⟨⟨o', ho', hb, fun h0 h0' => h0 (hnz (by simp [PendingOp.getWord?]) h0')⟩, hD⟩

/-- A writer is an operation in flight. -/
theorem GState.writer_mem {g : GState} {w : EdgeWriter} (hw : w ∈ g.writers) : .writer w ∈ g.pend := by
  obtain ⟨op, hop, e⟩ := List.mem_filterMap.1 hw
  cases op with
  | acquire => cases e
  | writer y => cases e; exact hop
  | refGet => cases e

/-- An object keeping its body, its `stale` entries and its attributed
pending increments keeps its owning edges. -/
theorem GState.OwnsEdge.of_keep {g g' : GState} {y x : Nat} (h : g.OwnsEdge y x)
    (hb : ∀ o, g.V.heap y = some o → ∃ o', g'.V.heap y = some o' ∧ o'.2 = o.2)
    (hst : g'.L.count (.stale y x) = g.L.count (.stale y x))
    (he : g'.L.count (.edgeInc y x) = g.L.count (.edgeInc y x)) : g'.OwnsEdge y x := by
  obtain ⟨o, ho, hlt⟩ := h
  obtain ⟨o', ho', hb'⟩ := hb o ho
  exact ⟨o', ho', by rw [hst, he, hb']; exact hlt⟩

/-- With no undercounting correction of a writer's destination added, none
is in flight after the step. -/
theorem EdgeWriter.WF.noNeg_of {g g' : GState} {w : EdgeWriter} (hwf : w.WF g)
    (hneg : ∀ x ∈ g'.L, x.target = w.dst → x.src = none → x.weight < 0 → x ∈ g.L) :
    ∀ x ∈ g'.L, x.target = w.dst → x.src.isSome ∨ 0 ≤ x.weight := fun x hx hxa => by
  cases hs : x.src with
  | some _ => exact .inl rfl
  | none =>
    refine .inr (Int.not_lt.mp fun hw => ?_)
    rcases hwf.noNeg x (hneg x hx hxa hs hw) hxa with h | h
    · rw [hs] at h; cases h
    · exact absurd hw (Int.not_lt.mpr h)

/-- A step keeping a writer's destination keeps its record well formed,
given its destination off the deletion list, reserved by no marking, its
`stale` entries and its threads' reference kept, no undercounting correction
of it added, and its lenders' owning edges kept. -/
theorem EdgeWriter.WF.frame {g g' : GState} {w : EdgeWriter} (hwf : w.WF g)
    (hh : g'.V.heap w.dst = g.V.heap w.dst) (hD : w.dst ∉ g'.D)
    (hR : ¬ g'.Reserved w.dst)
    (hst : ∀ z, g'.L.count (.stale w.dst z) = g.L.count (.stale w.dst z))
    (hhd : g'.held w.dst = g.held w.dst)
    (hneg : ∀ x ∈ g'.L, x.target = w.dst → x.src = none → x.weight < 0 → x ∈ g.L)
    (hsrc : ∀ y o, w.op = .copy y → g.V.heap y = some o →
      (g'.V.heap y).isSome ∧ ∀ z, g'.L.count (.stale y z) = g.L.count (.stale y z))
    (hown : ∀ y x, (y = w.dst ∨ w.op = .copy y) → g.OwnsEdge y x → g'.OwnsEdge y x) : w.WF g' := by
  have hsw := GState.slotWord_congr (g := g) (g' := g') (by rw [hh])
  obtain ⟨hd, cap, xs, hb, h1⟩ := hwf.body
  exact ⟨⟨hd, cap, xs, by rw [hh, hb], h1⟩, hD, hR, fun z => by rw [hst]; exact hwf.noStale z,
    hwf.outNodup, fun k hk => by rw [hsw]; exact hwf.out k hk, by rw [hhd]; exact hwf.held,
    fun o ho => hwf.rc o (by rw [← hh]; exact ho), hwf.noNeg_of hneg,
    fun y hy => by
      obtain ⟨hl, h0⟩ := hwf.srcClean y hy
      obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp hl
      obtain ⟨hl', he⟩ := hsrc y o hy ho
      exact ⟨hl', fun z => by rw [he]; exact h0 z⟩,
    fun v hv k hk => by rw [hsw]; exact hwf.fill v hv k hk,
    fun k hk => by
      obtain ⟨y, hy, ho⟩ := hwf.lend k hk
      exact ⟨y, hy, by rw [hsw]; exact hown y _ hy ho⟩⟩

/-- **The writers' records are kept by a step keeping them and their
destinations**: their heap entries, off the deletion list, reserved by no
marking, their `stale` entries, the ledger's `edgeInc` entries, and not
visible after it. -/
theorem PendingEdgesWF.frame {hf hf' : Nat → Nat} {s s' : RunState} (hp : PendingEdgesWF hf s)
    (hwr : s'.g.writers = s.g.writers)
    (hL : ∀ r a, s'.g.L.count (.edgeInc r a) = s.g.L.count (.edgeInc r a))
    (hw : ∀ w ∈ s.g.writers,
      s'.g.V.heap w.dst = s.g.V.heap w.dst ∧ w.dst ∉ s'.g.D ∧
      ¬ s'.g.Reserved w.dst ∧
      (∀ z, s'.g.L.count (.stale w.dst z) = s.g.L.count (.stale w.dst z)) ∧
      ¬ Visible hf' s' w.dst ∧ s'.g.held w.dst = s.g.held w.dst ∧
      ∀ x ∈ s'.g.L, x.target = w.dst → x.src = none → x.weight < 0 → x ∈ s.g.L)
    (hpk : s.g.PendKept s'.g) :
    PendingEdgesWF hf' s' := by
  have hE := GState.writerEntries_congr hwr fun w h => by rw [(hw w h).1]
  refine ⟨fun r a => by rw [hL, hE, hp.ledger], by rw [hwr]; exact hp.dsts, fun w h => ?_,
    fun w h => ?_⟩
  · rw [hwr] at h
    obtain ⟨hh, hD, hR, hst, -, hhd, hng⟩ := hw w h
    have hsrc : ∀ y o, w.op = .copy y → s.g.V.heap y = some o →
        (s'.g.V.heap y).isSome ∧ ∀ z, s'.g.L.count (.stale y z) = s.g.L.count (.stale y z) :=
      fun y o hy hyo => by
        obtain ⟨⟨o', ho', -, -⟩, -, hz⟩ := hpk _ (GState.writer_mem h) y
          (show y ∈ w.nodes by simp [EdgeWriter.nodes, hy]) o hyo
        exact ⟨by rw [ho']; rfl, hz⟩
    refine (hp.wf w h).frame hh hD hR hst hhd hng hsrc fun y x hy ho => ho.of_keep ?_ ?_ (hL y x)
    · intro o hyo
      rcases hy with rfl | hy
      · exact ⟨o, by rw [hh, hyo], rfl⟩
      · obtain ⟨⟨o', ho', hb, -⟩, -⟩ := hpk _ (GState.writer_mem h) y
          (show y ∈ w.nodes by simp [EdgeWriter.nodes, hy]) o hyo
        exact ⟨o', ho', hb⟩
    · rcases hy with rfl | hy
      · exact hst x
      · obtain ⟨o, hyo⟩ := ho
        exact (hpk _ (GState.writer_mem h) y (show y ∈ w.nodes by simp [EdgeWriter.nodes, hy]) o hyo.1).2.2 x
  · rw [hwr] at h; exact (hw w h).2.2.2.2.1

theorem List.sum_map_replace {α : Type} [DecidableEq α] {l : List α} {w w' : α}
    {F F' : α → Nat} {δ δ' : Nat} (hn : l.Nodup) (hw : w ∈ l) (hF : F' w' + δ' = F w + δ)
    (hx : ∀ x ∈ l, x ≠ w → F' x = F x) :
    ((l.map fun x => if x = w then w' else x).map F').sum + δ' = (l.map F).sum + δ := by
  induction l with
  | nil => cases hw
  | cons y t ih =>
    rw [List.nodup_cons] at hn
    simp only [List.map_cons, List.sum_cons]
    by_cases e : y = w
    · subst e
      have ht : (t.map fun x => if x = y then w' else x) = t :=
        List.map_congr_left (l := t) (g := id) (fun x hx => by
          have : x ≠ y := fun h => hn.1 (h ▸ hx)
          simp [this]) |>.trans (List.map_id t)
      have hs : (t.map F').sum = (t.map F).sum := by
        congr 1
        exact List.map_congr_left fun z hz => hx z (List.mem_cons_of_mem _ hz) fun h => hn.1 (h ▸ hz)
      simp only [ite_true, ht, hs]
      omega
    · have hw' : w ∈ t := (List.mem_cons.mp hw).resolve_left (Ne.symm e)
      have := ih hn.2 hw' fun z hz => hx z (List.mem_cons_of_mem _ hz)
      simp only [e, ite_false, hx y List.mem_cons_self e]
      omega

/-- Two distinct elements' terms are at most the sum. -/
theorem List.le_sum_two {α : Type} [DecidableEq α] {l : List α} {F : α → Nat} {a b : α}
    (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) : F a + F b ≤ (l.map F).sum := by
  have h1 := List.sum_map_erase (F := F) ha
  have h2 := List.sum_map_erase (F := F) ((List.mem_erase_of_ne (Ne.symm hab)).2 hb)
  omega

/-- A writer's destination has a parked reference. -/
theorem GState.pendHeld_dst {g : GState} {w : EdgeWriter} (hw : w ∈ g.writers) :
    1 ≤ g.pendHeld w.dst := by
  have h1 := PendingOp.parked_le_pendHeld (g := g) (GState.writer_mem hw) w.dst
  have h2 := w.parked_dst
  simp only [PendingOp.parked] at h1; omega

/-- **A destination's one parked reference is its writer's**: with at most one
reference to a writer's destination parked, an operation in flight parking one
is the writer, parking only that one. -/
theorem GState.parked_dst {g : GState} {y : EdgeWriter} (hy : .writer y ∈ g.pend)
    (hph : g.pendHeld y.dst ≤ 1) {op : PendingOp} (hop : op ∈ g.pend) (hpos : 0 < op.parked y.dst) :
    op = .writer y ∧ op.parked y.dst = 1 := by
  by_cases e : op = .writer y
  · subst e; have := PendingOp.parked_le_pendHeld (g := g) hop y.dst; exact ⟨rfl, by omega⟩
  · have := List.le_sum_two (F := fun op => op.parked y.dst) hop hy e
    have := y.parked_dst
    unfold GState.pendHeld at hph; simp only [PendingOp.parked] at *; omega

/-- A pointer element of an array is one of its references. -/
theorem array_refs_count_pos {cap : Nat} {ys : List Nat} {x : Nat} (hx : x ∈ ys) (hs : ¬ IsScalar x) :
    0 < (ObjBody.array cap ys).refs.count x := by
  simp only [ObjBody.refs, ObjBody.fields]
  exact List.count_pos_iff.2 (List.mem_filter.2 ⟨hx, by simp [hs]⟩)

/-- **What a step changing one object's edges reaches**, for the call: with
the call's references, the deletion list and the markings kept, and the
shared roots and owning edges after it, but `d`'s edges, as before it, what
is visible after it was visible before it, or `d` was. -/
theorem Visible.back_or {hf : Nat → Nat} {s s' : RunState} (d : Nat) (hm : s'.mine = s.mine)
    (hD : s'.g.D = s.g.D) (hmk : s'.g.marks = s.g.marks)
    (hroot : ∀ r o', s'.g.V.heap r = some o' → isUnshared o'.1.rc = false →
      ∃ o, s.g.V.heap r = some o ∧ isUnshared o.1.rc = false ∧ (o'.1.rc = 0 → o.1.rc = 0))
    (he : ∀ y x o', y ≠ d → s'.g.V.heap y = some o' →
      s'.g.L.count (.stale y x) < o'.2.refs.count x →
      ∃ o, s.g.V.heap y = some o ∧ s.g.L.count (.stale y x) < o.2.refs.count x)
    {x : Nat} (h : Visible hf s' x) : Visible hf s x ∨ Visible hf s d := by
  have hM : ∀ r, s'.g.Marked r ↔ s.g.Marked r := fun r => by unfold GState.Marked; rw [hmk]
  refine OwnedReach.back_or d (fun r hr => ?_) he h
  rcases hr with hr | ⟨⟨o', ho', hu, hz⟩, hrD⟩
  · exact .inl (by rw [← hm]; exact hr)
  · obtain ⟨o, ho, hu0, h0⟩ := hroot r o' ho' hu
    refine .inr ⟨⟨o, ho, hu0, ?_⟩, by rw [← hD]; exact hrD⟩
    rcases hz with hz | hz
    · exact .inl (h0 hz)
    · exact .inr fun h => hz ((hM r).2 h)

theorem List.eq_of_map_nodup {α β : Type} {f : α → β} :
    ∀ {l : List α}, (l.map f).Nodup → ∀ {x y}, x ∈ l → y ∈ l → f x = f y → x = y
  | [], _, _, _, hx, _, _ => by cases hx
  | a :: l, hn, x, y, hx, hy, he => by
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp hx with hx | hx <;> rcases List.mem_cons.mp hy with hy | hy
    · rw [hx, hy]
    · rw [hx] at he; exact absurd (List.mem_map.2 ⟨y, hy, he.symm⟩) hn.1
    · rw [hy] at he; exact absurd (List.mem_map.2 ⟨x, hx, he⟩) hn.1
    · exact List.eq_of_map_nodup hn.2 hx hy he

/-- The heap's bodies after a count update are the heap's. -/
theorem LeanHeap.setRc_snd (H : LeanHeap) (a : Nat) (r : Int) (y : Nat) :
    ((H.setRc a r) y).map Prod.snd = (H y).map Prod.snd := by
  unfold LeanHeap.setRc; split
  · next e => subst e; cases H y <;> rfl
  · rfl

theorem List.getD_append_lt {l l' : List Nat} {i : Nat} (h : i < l.length) :
    (l ++ l').getD i 0 = l.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem List.getD_concat_length (l : List Nat) (a : Nat) : (l ++ [a]).getD l.length 0 = a := by
  simp [List.getD_eq_getElem?_getD]

/-- A writer's entries: its outstanding slots' `edgeInc` entries. -/
abbrev EdgeWriter.entries (g : GState) (w : EdgeWriter) : List InFlight :=
  w.out.map fun k => .edgeInc w.dst (g.slotWord w.dst k)

theorem GState.writerEntries_count (g : GState) (x : InFlight) :
    g.writerEntries.count x = (g.writers.map fun w => (EdgeWriter.entries g w).count x).sum := by
  unfold GState.writerEntries; rw [List.count_flatMap]; rfl

theorem PendingOp.erase_ne_cons {l : List PendingOp} {a b : PendingOp} : l.erase a ≠ b :: l :=
  fun e => by have h1 := congrArg List.length e; have h2 := List.length_erase_le (l := l) (a := a); simp at h1; omega

theorem PendingOp.map_ne_cons {l : List PendingOp} {f : PendingOp → PendingOp} {b : PendingOp} :
    l.map f ≠ b :: l := fun e => by have h1 := congrArg List.length e; simp at h1

/-- **An operation in flight's step keeps every owning edge**: a store adds a
slot with at most its pending increment, a resolution settles pending
increments as it moves a count, the others change no body nor any
`edgeInc` entry. -/
theorem PendStep.ownsEdge {c p : Nat → Nat} {g g' : GState} (h : PendStep A c p g g') {y x : Nat}
    (hyx : g.OwnsEdge y x) (hno : ∀ w l, g'.pend ≠ .refGet y w false l :: g.pend) : g'.OwnsEdge y x := by
  have hst : ∀ y x, g'.L.count (.stale y x) = g.L.count (.stale y x) := fun y x =>
    h.ledger.1.count_eq (InFlight.untouched_stale y x)
  obtain ⟨o, ho, hlt⟩ := hyx
  cases h with
  | start _ _ _ _ _ _ _ _ _ _ _ _ _ _ hV _ hL =>
    exact ⟨o, by rw [hV]; exact ho, by rw [hst, hL]; exact hlt⟩
  | @store _ _ w hd cap xs a _ _ hheap _ _ _ _ _ hV _ hL =>
    have hheap' : ∀ y, g'.V.heap y =
        if y = w.dst then some (hd, .array cap (xs ++ [a])) else g.V.heap y := fun y => by
      rw [hV]; rfl
    by_cases e : y = w.dst
    · subst e; rw [hheap] at ho; cases ho
      refine ⟨_, by rw [hheap']; exact ite_eq_left rfl, ?_⟩
      show _ + _ < (ObjBody.array cap (xs ++ [a])).refs.count x
      rw [array_refs_append, hst, hL]
      have hlt' : g.L.count (.stale w.dst x) + g.L.count (.edgeInc w.dst x) <
          (ObjBody.array cap xs).refs.count x := hlt
      by_cases ho : w.owes a = true
      · rw [ite_eq_left ho, List.count_append]
        have hs := ((EdgeWriter.owes_iff w a).1 ho).1
        by_cases ex : x = a
        · subst ex; simp [hs]; omega
        · have : InFlight.edgeInc w.dst a ≠ .edgeInc w.dst x := fun e => by cases e; exact ex rfl
          simp [this, ex]; omega
      · rw [ite_eq_right ho]; omega
    · refine ⟨o, by rw [hheap', ite_eq_right e]; exact ho, ?_⟩
      rw [hst, hL]
      split
      · rw [List.count_append]
        have : InFlight.edgeInc w.dst a ≠ .edgeInc y x := fun e' => by cases e'; exact e rfl
        simp [this]; exact hlt
      · exact hlt
  | @resolve _ _ w a o₀ L₀ _ _ _ _ _ ho₀ _ _ _ _ hinc hperm hL =>
    obtain ⟨o₁, ho₁, hV, -, -⟩ := hinc
    rw [ho₀] at ho₁; cases ho₁
    have hb := LeanHeap.setRc_snd g.V.heap a (incRefN o₀.1.rc w.out.length) y
    rw [ho, show g.V.heap.setRc a (incRefN o₀.1.rc w.out.length) = g'.V.heap by rw [hV]] at hb
    cases e : g'.V.heap y with
    | none => rw [e] at hb; cases hb
    | some o₂ =>
      rw [e] at hb; simp only [Option.map_some, Option.some.injEq] at hb
      refine ⟨o₂, e, ?_⟩
      rw [hb, hst]
      have hle : g'.L.count (.edgeInc y x) ≤ g.L.count (.edgeInc y x) := by
        rw [hperm.count_eq, hL, List.count_append, List.count_append, List.count_replicate]
        simp
      omega
  | finish _ _ _ _ _ hV _ _ hL =>
    exact ⟨o, by rw [hV]; exact ho, by rw [hst, hL]; exact hlt⟩
  | begin _ _ _ _ _ _ _ hV _ _ hL =>
    refine ⟨o, by rw [hV]; exact ho, ?_⟩
    rw [hst, hL, List.count_append, List.count_replicate]; simpa using hlt
  | @commit _ _ a n l o₀ L₀ _ _ ho₀ _ _ _ _ hinc hperm hL =>
    obtain ⟨o₁, ho₁, hV, -, -⟩ := hinc
    rw [ho₀] at ho₁; cases ho₁
    have hb := LeanHeap.setRc_snd g.V.heap a (o₀.1.rc - n) y
    rw [ho, show g.V.heap.setRc a (o₀.1.rc - n) = g'.V.heap by rw [hV]] at hb
    cases e : g'.V.heap y with
    | none => rw [e] at hb; cases hb
    | some o₂ =>
      rw [e] at hb; simp only [Option.map_some, Option.some.injEq] at hb
      refine ⟨o₂, e, ?_⟩
      have h1 := hperm.count_eq (InFlight.edgeInc y x)
      rw [List.count_append, List.count_replicate] at h1
      simp only [beq_iff_eq, reduceCtorEq, ite_false, Nat.add_zero] at h1
      rw [hb, hst, hL, ← h1]; exact hlt
  | @getOpen _ _ x' w hd size l hx _ _ _ _ _ _ _ hV _ hL _ _ _ _ _ hp =>
    by_cases e : y = x'
    · subst e; exact absurd hp (hno w l)
    · exact ⟨o, by rw [hV]; simp [LeanHeap.set, e, ho], by rw [hst, hL]; exact hlt⟩
  | @getInc _ _ _ w _ _ hsc hpt =>
    by_cases hs : IsScalar w
    · obtain ⟨hV, -, hL⟩ := hsc hs
      exact ⟨o, by rw [hV]; exact ho, by rw [hst, hL]; exact hlt⟩
    · obtain ⟨o₀, -, ho₀, -, -, -, hinc, hL⟩ := hpt hs
      obtain ⟨o₁, ho₁, hV, -, -⟩ := hinc
      rw [ho₀] at ho₁; cases ho₁
      have hb := LeanHeap.setRc_snd g.V.heap w (incRefN o₀.1.rc 1) y
      rw [ho, show g.V.heap.setRc w (incRefN o₀.1.rc 1) = g'.V.heap by rw [hV]] at hb
      cases e : g'.V.heap y with
      | none => rw [e] at hb; cases hb
      | some o₂ =>
        rw [e] at hb; simp only [Option.map_some, Option.some.injEq] at hb
        refine ⟨o₂, e, ?_⟩
        rw [hb, hst, hL, List.count_append, List.count_replicate]; simpa using hlt
  | @getClose _ _ x' w hd size _ _ hx _ _ _ hV _ hL =>
    by_cases e : y = x'
    · subst e; rw [hx] at ho; cases ho
      simp only [ObjBody.ref_null_refs_count] at hlt; omega
    · exact ⟨o, by rw [hV]; simp [LeanHeap.set, e, ho], by rw [hst, hL]; exact hlt⟩

/-- **An operation in flight's step keeps the writers' records well formed**
(`PendingEdgesWF`): a start adds a record with nothing outstanding, its
destination unreachable (no reference to it but the thread's, parked: none of
the call's or its caller's, `OtherStep.notPending`; single-threaded, so no
shared root); a store extends its destination's prefix by a word, outstanding
if it owes its increment, and changes no other object's edges; a resolution
the target's count alone, its entries the record's outstanding slots; a finish
drops a record with nothing outstanding; an acquisition's steps change no
writer's record, entry or destination's body. -/
theorem PendStep.pendingEdges {hf c p : Nat → Nat} {s s' : RunState} (h : PendStep A c p s.g s'.g)
    (hp : PendingEdgesWF hf s) (hm : s'.mine = s.mine)
    (hroot : ∀ q, s.mine q + hf q + s'.g.pendHeld q ≤ s.g.held q + min (p q) (s'.g.winHeld q - s.g.winHeld q))
    (hph : ∀ q, s.g.pendHeld q ≤ s.g.held q) (hpk : s.g.PendKept s'.g)
    (hG : GlobalCount s.g.V.heap s.g.held s.g.L s.g.D) : PendingEdgesWF hf s' := by
  obtain ⟨hD, -, -, -, hmk⟩ := h.kept
  -- no object has a live slot to a writer's destination, so none owns an edge to it
  have hunr0 : ∀ y ∈ s.g.writers, ∀ z o, s.g.V.heap z = some o →
      o.2.refs.count y.dst = s.g.L.count (.stale z y.dst) := fun y hy => (hp.wf y hy).unref hG
  have hnown : ∀ y ∈ s.g.writers, ∀ z a, s.g.OwnsEdge z a → a ≠ y.dst := fun y hy z a ho e => by
    subst e; obtain ⟨o, hz, hlt⟩ := ho; rw [hunr0 y hy z o hz] at hlt; omega
  have hown : ∀ y x, (∀ w l, s'.g.pend ≠ .refGet y w false l :: s.g.pend) → s.g.OwnsEdge y x →
      s'.g.OwnsEdge y x := fun _ _ hno hyx => h.ownsEdge hyx hno
  -- a writer's destination has one parked reference, the writer's
  have hone : ∀ y ∈ s.g.writers, s.g.pendHeld y.dst ≤ 1 := fun y hy => by
    have := hph y.dst; have := (hp.wf y hy).held; omega
  have hmemw : ∀ {g : GState} {y : EdgeWriter}, y ∈ g.writers → .writer y ∈ g.pend := fun hy => by
    obtain ⟨op, hop, e⟩ := List.mem_filterMap.1 hy
    cases op with
    | acquire => cases e
    | writer y' => cases e; exact hop
    | refGet => cases e
  have hRes : ∀ x, s'.g.Reserved x ↔ s.g.Reserved x := fun x => by
    unfold GState.Reserved; rw [hmk]
  have hst : ∀ y z, s'.g.L.count (.stale y z) = s.g.L.count (.stale y z) := fun y z =>
    h.ledger.1.count_eq (InFlight.untouched_stale y z)
  have hnodup : s.g.writers.Nodup :=
    List.Pairwise.of_map EdgeWriter.dst (fun _ _ h e => h (congrArg _ e)) hp.dsts
  -- a step changing no edge but `d`'s hides what was hidden, given `d` hidden
  have hide : ∀ d, ¬ Visible hf s d →
      (∀ r o', s'.g.V.heap r = some o' → isUnshared o'.1.rc = false →
        ∃ o, s.g.V.heap r = some o ∧ isUnshared o.1.rc = false ∧ (o'.1.rc = 0 → o.1.rc = 0)) →
      (∀ y o', y ≠ d → s'.g.V.heap y = some o' → ∃ o, s.g.V.heap y = some o ∧ o'.2 = o.2) →
      ∀ x, ¬ Visible hf s x → ¬ Visible hf s' x := by
    intro d hd hr hb x hx hv
    refine (Visible.back_or d hm hD hmk hr (fun y z o' hy ho' hlt => ?_) hv).elim hx hd
    obtain ⟨o, ho, e⟩ := hb y o' hy ho'
    exact ⟨o, ho, by rw [← e, ← hst]; exact hlt⟩
  -- the same, for a step changing no body
  have hide' : (∀ r o', s'.g.V.heap r = some o' → isUnshared o'.1.rc = false →
        ∃ o, s.g.V.heap r = some o ∧ isUnshared o.1.rc = false ∧ (o'.1.rc = 0 → o.1.rc = 0)) →
      (∀ y o', s'.g.V.heap y = some o' → ∃ o, s.g.V.heap y = some o ∧ o'.2 = o.2) →
      ∀ x, ¬ Visible hf s x → ¬ Visible hf s' x :=
    fun hr hb x hx => hide x hx hr (fun y o' _ ho' => hb y o' ho') x hx
  have hsame : ∀ {V : AllocView}, s'.g.V = V → s.g.V = V → ∀ x, ¬ Visible hf s x → ¬ Visible hf s' x :=
    fun h1 h2 => hide' (fun r o' ho' hu => ⟨o', by rw [h2, ← h1]; exact ho', hu, id⟩)
      fun y o' ho' => ⟨o', by rw [h2, ← h1]; exact ho', rfl⟩
  -- a writer's destination its body kept and owned by no edge stays hidden
  have hhid : ∀ y ∈ s.g.writers, s'.g.V.heap y.dst = s.g.V.heap y.dst →
      (∀ z o, s'.g.V.heap z = some o → o.2.refs.count y.dst = s'.g.L.count (.stale z y.dst)) →
      ¬ Visible hf s' y.dst := fun y hy he hin => by
    refine OwnedReach.not_of_unowned ?_ hin
    rintro (h0 | ⟨⟨o, ho, hu, -⟩, -⟩)
    · exact hp.hidden y hy (.root (.inl (by rw [← hm]; exact h0)))
    · rw [he] at ho; have := (hp.wf y hy).rc o ho; simp [isUnshared, this] at hu
  generalize hg : s.g = g₀ at h
  generalize hg' : s'.g = g₁ at h
  cases h with
  | @start _ _ w hd cap hc0 hout hheap _ hrc hsz hnD hnR hh1 hnst hneg0 hdst hcp _ hV hH hL _ _ _ _ _ hpd =>
    subst hg hg'
    have hwr' : s'.g.writers = w :: s.g.writers := by
      unfold GState.writers; rw [hpd, PendingOp.writers_cons]; rfl
    have hvis := hsame hV rfl
    have hE : s'.g.writerEntries = s.g.writerEntries := by
      unfold GState.writerEntries
      rw [hwr', List.flatMap_cons, hout, List.map_nil, List.nil_append]
      exact List.flatMap_congr_mem fun x _ => List.map_congr_left fun k _ => by
        simp only [GState.slotWord, hV]
    refine ⟨fun r a => by rw [hL, hE, hp.ledger], ?_, fun x hx => ?_, fun x hx => ?_⟩
    · rw [hwr', List.map_cons, List.nodup_cons]
      exact ⟨fun hm' => by obtain ⟨x, hx, e⟩ := List.mem_map.1 hm'; exact hdst x hx e, hp.dsts⟩
    · rw [hwr'] at hx
      rcases List.mem_cons.mp hx with e | hx
      · subst e
        exact ⟨⟨hd, cap, [], by rw [hV]; exact hheap, by simp [hc0], by omega, hsz⟩,
          by rw [hD]; exact hnD, fun h' => hnR ((hRes _).1 h'), fun z => by rw [hL]; exact hnst z,
          by rw [hout]; exact List.nodup_nil, by rw [hout]; nofun, by rw [hH]; exact hh1,
          fun o ho => by rw [hV, hheap] at ho; cases ho; exact hrc, by rw [hL]; exact hneg0,
          fun y hy => by
            obtain ⟨-, -, hz, _, _, _, hys, -, -⟩ := hcp y hy
            exact ⟨by rw [hV, hys]; rfl, fun z => by rw [hL]; exact hz z⟩,
          fun _ _ k hk => by rw [hc0] at hk; omega, by rw [hout]; nofun⟩
      · have hwf := hp.wf x hx
        exact hwf.frame (by rw [hV]) (by rw [hD]; exact hwf.notD)
          (fun h' => hwf.notReserved ((hRes _).1 h')) (hst _) (by rw [hH])
          (fun y hy _ _ _ => by rw [hL] at hy; exact hy)
          (fun y o _ hy => ⟨by rw [hV, hy]; rfl, hst y⟩)
          fun y x _ => hown y x (fun w _ e => by rw [hpd] at e; simp at e)
    · rw [hwr'] at hx
      rcases List.mem_cons.mp hx with e | hx
      · subst e
        refine hvis x.dst (OwnedReach.not_of_unowned ?_
          (hG.refs_eq_stale hheap hnD (n := 1) (by simp [hrc, rawCount]) (Nat.le_of_eq hh1.symm) hneg0))
        rintro (h0 | ⟨⟨o, ho, hu, -⟩, -⟩)
        · have := hroot x.dst
          have hwh : s'.g.winHeld x.dst = s.g.winHeld x.dst := by
            unfold GState.winHeld; rw [hpd]; simp [PendingOp.winParked]
          have hph : 1 ≤ s'.g.pendHeld x.dst := by
            unfold GState.pendHeld
            rw [hpd]
            simp only [List.map_cons, List.sum_cons, PendingOp.parked, EdgeWriter.parked, ite_true]
            omega
          have h1 := ‹s.g.held x.dst = 1›
          omega
        · rw [hheap] at ho; cases ho; simp [isUnshared, hrc] at hu
      · exact hvis _ (hp.hidden x hx)
  | @store _ _ w hd cap xs a hmem hcur hheap hlen hcopy hfill _ _ hV hH hL _ _ _ _ _ hpd _ _ _ hrc1 _
      hlend =>
    subst hg hg'
    have hwm : w ∈ s.g.writers := List.mem_filterMap.2 ⟨_, hmem, rfl⟩
    have hwf := hp.wf w hwm
    have hwr' : s'.g.writers = s.g.writers.map fun x => if x = w then w.stored a else x := by
      unfold GState.writers; rw [hpd, PendingOp.writers_map]
    have hheap' : ∀ y, s'.g.V.heap y =
        if y = w.dst then some (hd, .array cap (xs ++ [a])) else s.g.V.heap y := fun y => by
      rw [hV]; rfl
    have hne : ∀ x ∈ s.g.writers, x ≠ w → x.dst ≠ w.dst := fun x hx e he =>
      e (List.eq_of_map_nodup hp.dsts hx hwm he)
    have hso : ∀ x ∈ s.g.writers, x ≠ w → s'.g.V.heap x.dst = s.g.V.heap x.dst := fun x hx e => by
      rw [hheap', ite_eq_right (hne x hx e)]
    have hsw : ∀ k, s'.g.slotWord w.dst k = (xs ++ [a]).getD k 0 := fun k => by
      simp [GState.slotWord, hheap', ObjBody.elems]
    have hsw0 : ∀ k, s.g.slotWord w.dst k = xs.getD k 0 := fun k => by
      simp [GState.slotWord, hheap, ObjBody.elems]
    have hlt : ∀ k ∈ w.out, k < xs.length := fun k hk => hlen ▸ (hwf.out k hk).1
    -- the word stored is no writer's destination: a copy's is the source's slot, a
    -- fill's its argument, parked by the fill before its first store, and in its
    -- destination's first slot after
    have hna : ¬ IsScalar a → ∀ y ∈ s.g.writers, a ≠ y.dst := by
      intro hs y hy e
      cases hop : w.op with
      | copy src =>
        obtain ⟨-, hs', caps, ys, hsrc, hys⟩ := hcopy src hop
        have h0 := hunr0 y hy src _ hsrc
        rw [(hwf.srcClean src hop).2] at h0
        have h1 := array_refs_count_pos (cap := caps) (List.mem_of_getElem? hys) hs
        rw [e] at h1; simp only at h0; omega
      | fill v =>
        have hav := hfill v hop
        subst hav
        by_cases hc : w.cursor = 0
        · have hpos : 0 < (PendingOp.writer w).parked y.dst := by
            rw [← e]; simp [PendingOp.parked, EdgeWriter.parked, hop, hc, hs]
          obtain ⟨e1, e2⟩ := GState.parked_dst (hmemw hy) (hone y hy) hmem hpos
          cases e1
          rw [← e] at e2
          simp [PendingOp.parked, EdgeWriter.parked, hop, hc, e] at e2
          exact hs (by rw [e]; exact e2)
        · have hf0 := hwf.fill a hop 0 (by omega)
          rw [hsw0] at hf0
          have hx : a ∈ xs := by
            cases xs with
            | nil => simp at hlen; omega
            | cons x t => simp at hf0; subst hf0; exact List.mem_cons_self
          have h0 := hunr0 y hy _ _ hheap
          rw [hwf.noStale] at h0
          have h1 := array_refs_count_pos (cap := cap) hx hs
          rw [e] at h1; simp only at h0; omega
    have hheld : ∀ y ∈ s.g.writers, s'.g.held y.dst = s.g.held y.dst := fun y hy => by
      rw [hH]
      by_cases hm : w.movesIn a = true
      · have := hna (EdgeWriter.movesIn_scalar hm) y hy
        simp [hm, Ne.symm this]
      · simp [hm]
    -- the entry the store adds is of its word, no writer's destination
    have hneg' : ∀ y ∈ s.g.writers, ∀ x ∈ s'.g.L, x.target = y.dst → x.src = none →
        x.weight < 0 → x ∈ s.g.L := fun y hy x hx hxa _ _ => by
      rw [hL] at hx
      split at hx
      · next ho =>
        rcases List.mem_append.mp hx with hx | hx
        · exact hx
        · rw [List.mem_singleton] at hx; subst hx
          exact absurd hxa (hna ((EdgeWriter.owes_iff w a).1 ho).1 y hy)
      · exact hx
    have hsrc' : ∀ y z o, s.g.V.heap y = some o →
        (s'.g.V.heap y).isSome ∧ s'.g.L.count (.stale y z) = s.g.L.count (.stale y z) :=
      fun y z o hy => ⟨by rw [hheap']; split <;> simp [hy], hst y z⟩
    -- the store's record: its old entries, and the new slot's if it owes
    have hent : EdgeWriter.entries s'.g (w.stored a) =
        EdgeWriter.entries s.g w ++ if w.owes a then [.edgeInc w.dst a] else [] := by
      unfold EdgeWriter.entries
      have hold : (w.out.map fun k => InFlight.edgeInc w.dst (s'.g.slotWord w.dst k)) =
          w.out.map fun k => InFlight.edgeInc w.dst (s.g.slotWord w.dst k) :=
        List.map_congr_left fun k hk => by
          rw [hsw, hsw0, List.getD_append_lt (hlt k hk)]
      simp only [EdgeWriter.stored]
      split
      · rw [List.map_append, hold, List.map_singleton, hsw, ← hlen, List.getD_concat_length]
      · rw [hold, List.append_nil]
    refine ⟨fun r b => ?_, ?_, fun x hx => ?_, fun x hx => ?_⟩
    · rw [GState.writerEntries_count, hwr']
      have key := List.sum_map_replace (l := s.g.writers) (w := w) (w' := w.stored a)
        (F := fun x => (EdgeWriter.entries s.g x).count (.edgeInc r b))
        (F' := fun x => (EdgeWriter.entries s'.g x).count (.edgeInc r b))
        (δ := (if w.owes a then [InFlight.edgeInc w.dst a] else []).count (.edgeInc r b)) (δ' := 0)
        hnodup hwm (by rw [Nat.add_zero, hent, List.count_append])
        (fun x hx e => by
          unfold EdgeWriter.entries
          rw [List.map_congr_left fun k _ => by rw [GState.slotWord_congr (g := s.g) (g' := s'.g) (r := x.dst) (by rw [hso x hx e])]])
      have hc := hp.ledger r b
      rw [GState.writerEntries_count] at hc
      rw [Nat.add_zero] at key
      rw [key, ← hc, hL]
      by_cases ho : w.owes a = true
      · simp only [ho, ite_true, List.count_append]
      · simp only [ho, ite_false, Bool.false_eq_true, List.count_nil, Nat.add_zero]
    · rw [hwr', List.map_map]
      have : (EdgeWriter.dst ∘ fun x => if x = w then w.stored a else x) = EdgeWriter.dst := by
        funext x; simp only [Function.comp]; by_cases e : x = w
        · rw [ite_eq_left e, e]; rfl
        · rw [ite_eq_right e]
      rw [this]; exact hp.dsts
    · rw [hwr'] at hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      by_cases e : y = w
      · subst y
        simp only [ite_true]
        obtain ⟨hd', cap', xs', hb, -, -, hsz⟩ := hwf.body
        rw [hheap] at hb; cases hb
        refine ⟨⟨hd, cap, xs ++ [a], by rw [hheap']; exact ite_eq_left rfl, by simp [hlen, EdgeWriter.stored],
            by simp only [EdgeWriter.stored]; omega, hsz⟩, by rw [hD]; exact hwf.notD,
          fun h' => hwf.notReserved ((hRes _).1 h'), fun z => by rw [hst]; exact hwf.noStale z,
          ?_, fun k hk => ?_, (hheld w hwm).trans hwf.held,
          fun o ho => by
            change s'.g.V.heap w.dst = some o at ho
            rw [hheap', ite_eq_left rfl] at ho; cases ho; exact hrc1,
          hwf.noNeg_of (hneg' w hwm), fun y hy => by
            obtain ⟨hl, h0⟩ := hwf.srcClean y hy
            obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp hl
            exact ⟨(hsrc' y 0 o ho).1, fun z => by rw [(hsrc' y z o ho).2]; exact h0 z⟩,
          fun v hv k hk => ?_, fun k hk => ?_⟩
        · simp only [EdgeWriter.stored]
          by_cases ho : w.owes a = true
          · rw [ite_eq_left ho]
            refine List.nodup_append.2 ⟨hwf.outNodup, List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩,
              fun k hk j hj e => ?_⟩
            rw [List.mem_singleton] at hj; have := hlt k hk; omega
          · rw [ite_eq_right ho]; exact hwf.outNodup
        · simp only [EdgeWriter.stored] at hk ⊢
          have hk' : k ∈ w.out ∨ (w.owes a = true ∧ k = w.cursor) := by
            by_cases ho : w.owes a = true
            · rw [ite_eq_left ho] at hk
              rcases List.mem_append.1 hk with hk | hk
              · exact .inl hk
              · exact .inr ⟨ho, List.mem_singleton.1 hk⟩
            · rw [ite_eq_right ho] at hk; exact .inl hk
          rcases hk' with hk | ⟨ho, rfl⟩
          · refine ⟨by have := hlt k hk; omega, ?_⟩
            rw [hsw, List.getD_append_lt (hlt k hk), ← hsw0]; exact (hwf.out k hk).2
          · refine ⟨by omega, ?_⟩
            rw [hsw, ← hlen, List.getD_concat_length]
            exact ((EdgeWriter.owes_iff w a).1 ho).1
        · simp only [EdgeWriter.stored] at hv hk
          show s'.g.slotWord w.dst k = v
          rw [hsw]
          by_cases hkc : k < w.cursor
          · rw [List.getD_append_lt (by omega), ← hsw0]; exact hwf.fill v hv k hkc
          · have : k = xs.length := by omega
            rw [this, List.getD_concat_length]; exact hfill v hv
        · simp only [EdgeWriter.stored] at hk ⊢
          by_cases ho : w.owes a = true
          · rw [ite_eq_left ho] at hk
            rcases List.mem_append.1 hk with hk | hk
            · obtain ⟨y, hy, hyo⟩ := hwf.lend k hk
              refine ⟨y, hy, ?_⟩
              rw [hsw, List.getD_append_lt (hlt k hk), ← hsw0]; exact hown _ _ (fun w _ e => PendingOp.map_ne_cons (hpd.symm.trans e)) hyo
            · rw [List.mem_singleton] at hk; subst hk
              obtain ⟨y, hy, hyo⟩ := hlend ho
              refine ⟨y, hy, ?_⟩
              rw [hsw, ← hlen, List.getD_concat_length]; exact hown _ _ (fun w _ e => PendingOp.map_ne_cons (hpd.symm.trans e)) hyo
          · rw [ite_eq_right ho] at hk
            obtain ⟨y, hy, hyo⟩ := hwf.lend k hk
            refine ⟨y, hy, ?_⟩
            rw [hsw, List.getD_append_lt (hlt k hk), ← hsw0]; exact hown _ _ (fun w _ e => PendingOp.map_ne_cons (hpd.symm.trans e)) hyo
      · simp only [e, ite_false]
        have hwf' := hp.wf y hy
        exact hwf'.frame (hso y hy e) (by rw [hD]; exact hwf'.notD)
          (fun h' => hwf'.notReserved ((hRes _).1 h')) (hst _) (hheld y hy) (hneg' y hy)
          (fun z o _ hz => ⟨(hsrc' z 0 o hz).1, fun x => (hsrc' z x o hz).2⟩)
          fun y x _ => hown y x (fun w _ e => PendingOp.map_ne_cons (hpd.symm.trans e))
    · rw [hwr'] at hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      have hdy : (if y = w then w.stored a else y).dst = y.dst := by
        by_cases e : y = w
        · rw [ite_eq_left e, e]; rfl
        · rw [ite_eq_right e]
      rw [hdy]
      refine hide w.dst (hp.hidden w hwm) (fun r o' ho' hu => ?_) (fun z o' hz ho' => ?_) y.dst
        (hp.hidden y hy)
      · rw [hheap'] at ho'
        split at ho'
        · next er => cases ho'; exact ⟨(hd, .array cap xs), by rw [er, hheap], hu, id⟩
        · exact ⟨o', ho', hu, id⟩
      · rw [hheap', ite_eq_right hz] at ho'; exact ⟨o', ho', rfl⟩
  | @resolve _ _ w a o L₀ hmem hne0 hall _ _ ho hr _ _ _ hinc hperm hL hH _ _ _ _ _ hpd =>
    subst hg hg'
    obtain ⟨o₁, ho₁, hV, -, -⟩ := hinc
    rw [ho] at ho₁; cases ho₁
    have hwm : w ∈ s.g.writers := List.mem_filterMap.2 ⟨_, hmem, rfl⟩
    have hwr' : s'.g.writers = s.g.writers.map fun x => if x = w then { w with out := [] } else x := by
      unfold GState.writers; rw [hpd, PendingOp.writers_map]
    have hheap' : ∀ y, s'.g.V.heap y = (s.g.V.heap.setRc a (incRefN o.1.rc w.out.length)) y :=
      fun y => by rw [hV]
    have hsnd : ∀ y, (s'.g.V.heap y).map Prod.snd = (s.g.V.heap y).map Prod.snd := fun y => by
      rw [hheap', LeanHeap.setRc_snd]
    have hsw : ∀ y k, s'.g.slotWord y k = s.g.slotWord y k := fun y k => GState.slotWord_congr (hsnd y) k
    -- the word resolved is owned by the slot's lender, so is no writer's destination
    have hane : ∀ y ∈ s.g.writers, a ≠ y.dst := fun y hy => by
      obtain ⟨k, hk⟩ := List.exists_mem_of_ne_nil w.out hne0
      obtain ⟨y', -, hyo⟩ := (hp.wf w hwm).lend k hk
      rw [hall k hk] at hyo
      exact hnown y hy y' a hyo
    have hdst' : ∀ y ∈ s.g.writers, s'.g.V.heap y.dst = s.g.V.heap y.dst := fun y hy => by
      rw [hheap', LeanHeap.setRc_apply, ite_eq_right (Ne.symm (hane y hy))]
    have hneg' : ∀ y ∈ s.g.writers, ∀ x ∈ s'.g.L, x.target = y.dst → x.src = none →
        x.weight < 0 → x ∈ s.g.L := fun y hy x hx hxa _ _ => by
      rw [hL] at hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hperm.mem_iff.mpr (List.mem_append_left _ hx)
      · rw [(List.mem_replicate.mp hx).2] at hxa; exact absurd hxa (hane y hy)
    refine ⟨fun r b => ?_, ?_, fun x hx => ?_, fun x hx => ?_⟩
    · rw [GState.writerEntries_count, hwr']
      have hFw : (EdgeWriter.entries s.g w).count (.edgeInc r b) =
          (List.replicate w.out.length (InFlight.edgeInc w.dst a)).count (.edgeInc r b) := by
        unfold EdgeWriter.entries
        rw [List.map_congr_left (g := fun _ => InFlight.edgeInc w.dst a) fun k hk => by rw [hall k hk],
          List.map_const']
      have key := List.sum_map_replace (l := s.g.writers) (w := w) (w' := { w with out := [] })
        (F := fun x => (EdgeWriter.entries s.g x).count (.edgeInc r b))
        (F' := fun x => (EdgeWriter.entries s'.g x).count (.edgeInc r b))
        (δ := 0) (δ' := (List.replicate w.out.length (InFlight.edgeInc w.dst a)).count (.edgeInc r b))
        hnodup hwm (by rw [Nat.add_zero, hFw]; simp [EdgeWriter.entries])
        (fun x _ _ => by unfold EdgeWriter.entries; simp only [hsw])
      have hc := hp.ledger r b
      rw [GState.writerEntries_count] at hc
      rw [Nat.add_zero] at key
      have h1 := hperm.count_eq (InFlight.edgeInc r b)
      rw [List.count_append] at h1
      rw [hL, List.count_append, List.count_replicate]
      simp only [beq_iff_eq, reduceCtorEq, ite_false, Nat.add_zero]
      omega
    · rw [hwr', List.map_map]
      have : (EdgeWriter.dst ∘ fun x => if x = w then { w with out := [] } else x) = EdgeWriter.dst := by
        funext x; simp only [Function.comp]; by_cases e : x = w
        · rw [ite_eq_left e, e]
        · rw [ite_eq_right e]
      rw [this]; exact hp.dsts
    · rw [hwr'] at hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      have hwf := hp.wf y hy
      have hfr := hwf.frame (hdst' y hy) (by rw [hD]; exact hwf.notD)
        (fun h' => hwf.notReserved ((hRes _).1 h')) (hst _) (by rw [hH]) (hneg' y hy)
        (fun z o _ hz => ⟨Option.isSome_iff_ne_none.mpr (fun h0 => by
          rw [hheap', LeanHeap.setRc_none, hz] at h0; cases h0), hst z⟩)
        fun y x _ => hown y x (fun w _ e => PendingOp.map_ne_cons (hpd.symm.trans e))
      split
      · next e => subst e; exact ⟨hfr.body, hfr.notD, hfr.notReserved, hfr.noStale, List.nodup_nil, nofun,
          hfr.held, hfr.rc, hfr.noNeg, hfr.srcClean, hfr.fill, nofun⟩
      · exact hfr
    · rw [hwr'] at hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      have hd : (if y = w then { w with out := [] } else y).dst = y.dst := by
        by_cases e : y = w
        · rw [ite_eq_left e, e]
        · rw [ite_eq_right e]
      rw [hd]
      refine hide' (fun r o' ho' hu => ?_) (fun z o' ho' => ?_) _ (hp.hidden y hy)
      · rw [hheap'] at ho'; unfold LeanHeap.setRc at ho'
        split at ho'
        · next er =>
          subst er; rw [ho] at ho'; simp only [Option.map_some, Option.some.injEq] at ho'; subst ho'
          refine ⟨o, ho, ?_, fun h0 => ?_⟩
          · cases hu0 : isUnshared o.1.rc
            · rfl
            · have := isUnshared_incRefN w.out.length hr hu0; simp only at hu; rw [this] at hu; cases hu
          · exact Classical.byContradiction fun hn => incRefN_ne_zero _ hr hn h0
        · exact ⟨o', ho', hu, id⟩
      · rw [hheap'] at ho'
        have := LeanHeap.setRc_snd s.g.V.heap a (incRefN o.1.rc w.out.length) z
        rw [ho'] at this
        cases e : s.g.V.heap z with
        | none => rw [e] at this; cases this
        | some o₀ => rw [e] at this; simp at this; exact ⟨o₀, rfl, this⟩
  | @finish _ _ w o hmem _ hout _ _ hV _ hH hL _ _ _ _ _ hpd =>
    subst hg hg'
    have hwm : w ∈ s.g.writers := List.mem_filterMap.2 ⟨_, hmem, rfl⟩
    have hwr' : s'.g.writers = s.g.writers.erase w := by
      unfold GState.writers; rw [hpd, PendingOp.writers_erase_writer]
    have hvis := hsame hV rfl
    refine ⟨fun r b => ?_, ?_, fun x hx => ?_, fun x hx => ?_⟩
    · rw [GState.writerEntries_count, hwr', hL, hp.ledger, GState.writerEntries_count]
      have := List.sum_map_erase (F := fun x => (EdgeWriter.entries s.g x).count (.edgeInc r b)) hwm
      simp only [EdgeWriter.entries, hout, List.map_nil, List.count_nil, Nat.add_zero] at this
      rw [← this]
      congr 1
      exact List.map_congr_left fun x _ => by simp only [EdgeWriter.entries, GState.slotWord, hV]
    · rw [hwr']; exact (List.erase_sublist.map _).nodup hp.dsts
    · rw [hwr'] at hx
      have hx := List.mem_of_mem_erase hx
      have hwf := hp.wf x hx
      exact hwf.frame (by rw [hV]) (by rw [hD]; exact hwf.notD)
        (fun h' => hwf.notReserved ((hRes _).1 h')) (hst _) (by rw [hH])
        (fun y hy _ _ _ => by rw [hL] at hy; exact hy)
        (fun y o _ hy => ⟨by rw [hV, hy]; rfl, hst y⟩)
        fun y x _ => hown y x (fun w _ e => PendingOp.erase_ne_cons (hpd.symm.trans e))
    · rw [hwr'] at hx; exact hvis _ (hp.hidden x (List.mem_of_mem_erase hx))
  | @getOpen _ _ x w hd size _ hx hw0 _ _ _ _ _ hnost hV hH hL _ _ _ _ _ hpd =>
    subst hg hg'
    have hwr' : s'.g.writers = s.g.writers := by
      unfold GState.writers; rw [hpd, PendingOp.writers_cons]; rfl
    have hxd : ∀ y ∈ s.g.writers, x ≠ y.dst := fun y hy e => by
      obtain ⟨hd', cap, xs, hb, -⟩ := (hp.wf y hy).body
      rw [← e, hx] at hb; cases hb
    have hwd : ∀ y ∈ s.g.writers, ¬ IsScalar w → w ≠ y.dst := fun y hy hs e => by
      have h0 := hunr0 y hy x _ hx
      rw [hnost, ← e] at h0
      have h1 := ObjBody.ref_refs_count (size := size) hw0 w
      simp only [hs, and_true, ite_true, not_false_eq_true] at h1
      change (ObjBody.sealed .ref size [w]).refs.count w = 0 at h0
      omega
    have hsame' : ∀ z, z ≠ x → s'.g.V.heap z = s.g.V.heap z := fun z hz => by
      rw [hV]; simp [LeanHeap.set, hz]
    refine hp.frame hwr' (fun r a => by rw [hL]) (fun y hy => ?_) hpk
    have hyx := hxd y hy
    refine ⟨hsame' _ (Ne.symm hyx), by rw [hD]; exact (hp.wf y hy).notD,
      fun h' => (hp.wf y hy).notReserved ((hRes _).1 h'), hst _, ?_, ?_,
      fun e he _ _ _ => by rw [hL] at he; exact he⟩
    · refine hhid y hy (hsame' _ (Ne.symm hyx)) fun z o hz => ?_
      rw [hst]
      by_cases e : z = x
      · subst e; rw [hV] at hz; simp [LeanHeap.set] at hz; subst hz
        rw [hnost]; exact ObjBody.ref_null_refs_count size _
      · rw [hsame' z e] at hz; exact hunr0 y hy z o hz
    · have : ¬ (y.dst = w ∧ ¬ IsScalar w) := fun ⟨e, hs⟩ => hwd y hy hs e.symm
      rw [hH]; simp [this]
  | @getInc _ _ x w l hmem hsc hpt hH _ _ _ _ _ hpd =>
    subst hg hg'
    have hwr' : s'.g.writers = s.g.writers := by
      unfold GState.writers; rw [hpd, PendingOp.writers_map_refGet]
    have hwd : ∀ y ∈ s.g.writers, ¬ IsScalar w → w ≠ y.dst := fun y hy hs e => by
      have hpos : 0 < (PendingOp.refGet x w false l).parked y.dst := by
        simp only [PendingOp.parked, ← e, hs, not_false_eq_true, and_self, ite_true, Bool.false_eq_true, ite_false]; omega
      obtain ⟨e1, -⟩ := GState.parked_dst (hmemw hy) (hone y hy) hmem hpos
      cases e1
    have hfacts : (∀ z, (s'.g.V.heap z).map Prod.snd = (s.g.V.heap z).map Prod.snd) ∧
        (∀ y ∈ s.g.writers, s'.g.V.heap y.dst = s.g.V.heap y.dst) ∧
        ∃ k, s'.g.L = s.g.L ++ List.replicate k (.skippedInc w) ∧ (k ≠ 0 → ¬ IsScalar w) := by
      by_cases hs : IsScalar w
      · obtain ⟨hV, -, hL⟩ := hsc hs
        exact ⟨fun z => by rw [hV], fun y _ => by rw [hV], 0, by rw [hL]; simp,
          fun h => absurd rfl h⟩
      · obtain ⟨o₀, -, ho₀, -, -, -, hinc, hL⟩ := hpt hs
        obtain ⟨o₁, ho₁, hV, -, -⟩ := hinc
        rw [ho₀] at ho₁; cases ho₁
        have hheap' : ∀ z, s'.g.V.heap z = (s.g.V.heap.setRc w (incRefN o₀.1.rc 1)) z :=
          fun z => by rw [hV]
        exact ⟨fun z => by rw [hheap', LeanHeap.setRc_snd], fun y hy => by
          rw [hheap', LeanHeap.setRc_apply, ite_eq_right (Ne.symm (hwd y hy hs))], _, hL,
          fun _ => hs⟩
    obtain ⟨hsnd, hdst, k, hL, hk⟩ := hfacts
    refine hp.frame hwr' (fun r a => by rw [hL, List.count_append, List.count_replicate]; simp)
      (fun y hy => ?_) hpk
    refine ⟨hdst y hy, by rw [hD]; exact (hp.wf y hy).notD,
      fun h' => (hp.wf y hy).notReserved ((hRes _).1 h'), hst _, ?_, ?_, fun e he ht _ _ => ?_⟩
    · refine hhid y hy (hdst y hy) fun z o hz => ?_
      rw [hst]
      have := hsnd z; rw [hz] at this
      cases e : s.g.V.heap z with
      | none => rw [e] at this; cases this
      | some o₀ =>
        rw [e] at this; simp only [Option.map_some, Option.some.injEq] at this
        rw [this]; exact hunr0 y hy z o₀ e
    · have : ¬ (y.dst = w ∧ ¬ IsScalar w) := fun ⟨e, hs⟩ => hwd y hy hs e.symm
      rw [hH]; simp [this]
    · rw [hL] at he
      rcases List.mem_append.mp he with he | he
      · exact he
      · have hk0 : k ≠ 0 := fun h => by subst h; simp at he
        rw [(List.mem_replicate.mp he).2] at ht; exact absurd ht (hwd y hy (hk hk0))
  | @getClose _ _ x w hd size _ hmem hx _ hw0 _ hV hH hL _ _ _ _ _ hpd _ _ _ hshw =>
    subst hg hg'
    have hwr' : s'.g.writers = s.g.writers := by
      unfold GState.writers; rw [hpd, PendingOp.writers_erase_refGet]
    have hxd : ∀ y ∈ s.g.writers, x ≠ y.dst := fun y hy e => by
      obtain ⟨hd', cap, xs, hb, -⟩ := (hp.wf y hy).body
      rw [← e, hx] at hb; cases hb
    have hwd : ∀ y ∈ s.g.writers, ¬ IsScalar w → w ≠ y.dst := fun y hy hs e => by
      obtain ⟨ow, how, hu, -⟩ := hshw hs
      rw [e] at how; have := (hp.wf y hy).rc ow how; simp [isUnshared, this] at hu
    have hsame' : ∀ z, z ≠ x → s'.g.V.heap z = s.g.V.heap z := fun z hz => by
      rw [hV]; simp [LeanHeap.set, hz]
    refine hp.frame hwr' (fun r a => by rw [hL]) (fun y hy => ?_) hpk
    have hyx := hxd y hy
    refine ⟨hsame' _ (Ne.symm hyx), by rw [hD]; exact (hp.wf y hy).notD,
      fun h' => (hp.wf y hy).notReserved ((hRes _).1 h'), hst _, ?_, ?_,
      fun e he _ _ _ => by rw [hL] at he; exact he⟩
    · refine hhid y hy (hsame' _ (Ne.symm hyx)) fun z o hz => ?_
      rw [hst]
      by_cases e : z = x
      · subst e; rw [hV] at hz; simp [LeanHeap.set] at hz; subst hz
        have h0 := hunr0 y hy z _ hx
        rw [← h0]
        change (ObjBody.sealed .ref size [w]).refs.count y.dst =
          (ObjBody.sealed .ref size [0]).refs.count y.dst
        rw [ObjBody.ref_refs_count hw0, ObjBody.ref_null_refs_count]
        by_cases hs : IsScalar w
        · simp [hs]
        · simp [Ne.symm (hwd y hy hs)]
      · rw [hsame' z e] at hz; exact hunr0 y hy z o hz
    · have : ¬ (y.dst = w ∧ ¬ IsScalar w) := fun ⟨e, hs⟩ => hwd y hy hs e.symm
      rw [hH]; simp [this]
  | @begin _ _ a n l o _ _ hl _ _ _ _ hV _ hH hL _ _ _ _ _ hpd =>
    subst hg hg'
    have hwr' : s'.g.writers = s.g.writers := by
      unfold GState.writers; rw [hpd, PendingOp.writers_cons]; rfl
    have hvis := hsame hV rfl
    -- the acquisition is of no writer's destination: its lender would park a second
    -- reference to it, or an object would have an edge to it
    have hneA : ∀ w ∈ s.g.writers, a ≠ w.dst := by
      intro w hw e
      cases l with
      | parked q =>
        have hq : q = a := hl
        have hpos : 0 < (PendingOp.acquire a n (.parked q)).parked w.dst := by
          simp [PendingOp.parked, Lender.parkedAt, ← e, hq]
        have hle : s'.g.pendHeld w.dst ≤ 1 := by
          have hwh : s'.g.winHeld w.dst = s.g.winHeld w.dst := by
            unfold GState.winHeld; rw [hpd]; simp [PendingOp.winParked]
          have := hroot w.dst; have := (hp.wf w hw).held; omega
        obtain ⟨e1, -⟩ := GState.parked_dst (g := s'.g)
          (by rw [hpd]; exact List.mem_cons_of_mem _ (hmemw hw)) hle
          (by rw [hpd]; exact List.mem_cons_self) hpos
        cases e1
      | slot chain =>
        obtain ⟨-, -, -, src, -, o, ho, hlt⟩ := hl
        have := hunr0 w hw src o ho
        rw [e] at hlt; omega
      | persistent chain =>
        obtain ⟨⟨-, -, -, src, -, o, ho, hlt⟩, -⟩ := hl
        have := hunr0 w hw src o ho
        rw [e] at hlt; omega
    refine hp.frame hwr' (fun r b => by rw [hL, List.count_append, List.count_replicate]; simp)
      (fun w hw => ⟨by rw [hV], by rw [hD]; exact (hp.wf w hw).notD,
        fun h' => (hp.wf w hw).notReserved ((hRes _).1 h'), hst _, hvis _ (hp.hidden w hw),
        by rw [hH]; simp; exact fun h => absurd h.symm (hneA w hw),
        fun x hx hxa _ _ => by
          rw [hL] at hx
          rcases List.mem_append.mp hx with hx | hx
          · exact hx
          · rw [(List.mem_replicate.mp hx).2] at hxa; exact absurd hxa (hneA w hw)⟩) hpk
  | @commit _ _ a n l o L₀ _ _ ho hrc hk _ _ hinc hperm hL hH _ _ _ _ _ hpd =>
    subst hg hg'
    obtain ⟨o₁, ho₁, hV, -, -⟩ := hinc
    rw [ho] at ho₁; cases ho₁
    have hwr' : s'.g.writers = s.g.writers := by
      unfold GState.writers; rw [hpd, PendingOp.writers_erase_acquire]
    have hheap' : ∀ y, s'.g.V.heap y = (s.g.V.heap.setRc a (o.1.rc - n)) y := fun y => by rw [hV]
    have hsnd : ∀ y, (s'.g.V.heap y).map Prod.snd = (s.g.V.heap y).map Prod.snd := fun y => by
      rw [hheap', LeanHeap.setRc_snd]
    have hvis := hide' (fun r o' ho' hu => by
        rw [hheap'] at ho'; unfold LeanHeap.setRc at ho'
        split at ho'
        · next er =>
          subst er; rw [ho] at ho'; simp only [Option.map_some, Option.some.injEq] at ho'; subst ho'
          refine ⟨o, ho, ?_, fun h0 => by simp at h0; omega⟩
          simp only [isUnshared, Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
        · exact ⟨o', ho', hu, id⟩)
      fun z o' ho' => by
        have := LeanHeap.setRc_snd s.g.V.heap a (o.1.rc - n) z
        rw [← hheap', ho'] at this
        cases e : s.g.V.heap z with
        | none => rw [e] at this; cases this
        | some o₀ => rw [e] at this; simp at this; exact ⟨o₀, rfl, this⟩
    -- the count committed is multi-threaded, so no writer's destination's
    have hane : ∀ w ∈ s.g.writers, a ≠ w.dst := fun w hw e => by
      subst e
      have := (hp.wf w hw).rc o ho; omega
    refine hp.frame hwr' (fun r b => ?_)
      (fun w hw => ⟨by rw [hheap', LeanHeap.setRc_apply, ite_eq_right (Ne.symm (hane w hw))],
        by rw [hD]; exact (hp.wf w hw).notD,
        fun h' => (hp.wf w hw).notReserved ((hRes _).1 h'), hst _, hvis _ (hp.hidden w hw),
        by rw [hH], fun x hx _ _ _ => by
          rw [hL] at hx; exact hperm.mem_iff.mpr (List.mem_append_left _ hx)⟩) hpk
    have h1 := hperm.count_eq (InFlight.edgeInc r b)
    rw [List.count_append, List.count_replicate] at h1
    simp only [beq_iff_eq, reduceCtorEq, ite_false, Nat.add_zero] at h1
    rw [hL, h1]


/-- A lender stays one through a step keeping the deletion list's
complement, every owning edge and every persistent count. -/
theorem Lender.OK.mono {g g' : GState} {a : Nat} {l : Lender} (h : l.OK g a)
    (hD : ∀ y, y ∉ g.D → y ∉ g'.D) (hown : ∀ y x, g.OwnsEdge y x → g'.OwnsEdge y x)
    (hper : ∀ r o, g.V.heap r = some o → o.1.rc = 0 → ∃ o', g'.V.heap r = some o' ∧ o'.1.rc = 0) :
    l.OK g' a := by
  cases l with
  | parked q => exact h
  | slot chain =>
    exact GState.ChainTo.mono (g := g) h (fun y hy => hD y (h.2.1 y hy)) fun y _ => hown y
  | persistent chain =>
    obtain ⟨hc, r, o, hr, ho, h0⟩ := h
    obtain ⟨o', ho', h0'⟩ := hper r o ho h0
    exact ⟨GState.ChainTo.mono (g := g) hc (fun y hy => hD y (hc.2.1 y hy)) fun y _ => hown y,
      r, o', hr, ho', h0'⟩

theorem GState.pendAcq_cons (g : GState) {op : PendingOp} {l : List PendingOp}
    (h : g.pend = op :: l) (a : Nat) :
    g.pendAcq a = op.acquires a + (l.map fun op => op.acquires a).sum := by
  unfold GState.pendAcq; rw [h, List.map_cons, List.sum_cons]

theorem List.sum_map_erase' {α : Type} [DecidableEq α] {l : List α} {w : α} {F : α → Nat}
    (hw : w ∈ l) : ((l.erase w).map F).sum + F w = (l.map F).sum := List.sum_map_erase hw

/-- The acquisitions in flight after a writer's record is replaced are those before. -/
theorem PendingOp.acquires_map (w w' : EdgeWriter) (l : List PendingOp) (a : Nat) :
    ((l.map fun op => if op = .writer w then .writer w' else op).map fun op => op.acquires a).sum =
      (l.map fun op => op.acquires a).sum := by
  rw [List.map_map]; congr 1
  refine List.map_congr_left fun op _ => ?_
  simp only [Function.comp]; split
  · next e => rw [e]; rfl
  · rfl

/-- A lender stays one through a step keeping the deletion list's
complement, and its own objects' owning edges and persistent counts. -/
theorem Lender.OK.mono_nodes {g g' : GState} {a : Nat} {l : Lender} (h : l.OK g a)
    (hD : ∀ y, y ∉ g.D → y ∉ g'.D) (hown : ∀ y ∈ l.nodes, ∀ x, g.OwnsEdge y x → g'.OwnsEdge y x)
    (hper : ∀ r ∈ l.nodes, ∀ o, g.V.heap r = some o → o.1.rc = 0 →
      ∃ o', g'.V.heap r = some o' ∧ o'.1.rc = 0) :
    l.OK g' a := by
  cases l with
  | parked q => exact h
  | slot chain => exact GState.ChainTo.mono (g := g) h (fun y hy => hD y (h.2.1 y hy)) hown
  | persistent chain =>
    obtain ⟨hc, r, o, hr, ho, h0⟩ := h
    obtain ⟨o', ho', h0'⟩ := hper r (List.mem_of_mem_head? hr) o ho h0
    exact ⟨GState.ChainTo.mono (g := g) hc (fun y hy => hD y (hc.2.1 y hy)) hown, r, o', hr, ho', h0'⟩

theorem GState.winCount_cons {g g' : GState} {op : PendingOp} (h : g'.pend = op :: g.pend) (x : Nat) :
    g'.winCount x = g.winCount x + if (op.getWord? x).isSome then 1 else 0 := by
  unfold GState.winCount; rw [h, List.countP_cons]

theorem GState.winCount_erase {g g' : GState} {op : PendingOp} (hm : op ∈ g.pend)
    (h : g'.pend = g.pend.erase op) (x : Nat) :
    g'.winCount x + (if (op.getWord? x).isSome then 1 else 0) = g.winCount x := by
  unfold GState.winCount; rw [h, (List.perm_cons_erase hm).countP_eq, List.countP_cons]

theorem GState.winCount_map {g g' : GState} {f : PendingOp → PendingOp} {x : Nat}
    (h : g'.pend = g.pend.map f) (hf : ∀ op, (f op).getWord? x = op.getWord? x) :
    g'.winCount x = g.winCount x := by
  unfold GState.winCount; rw [h, List.countP_map]
  exact List.countP_congr fun op _ => by simp [Function.comp, hf]

theorem GState.winCount_pos {g : GState} {x w : Nat} {b : Bool} {l : Lender} (h : .refGet x w b l ∈ g.pend) :
    1 ≤ g.winCount x := by
  unfold GState.winCount; exact List.countP_pos_iff.2 ⟨_, h, by simp [PendingOp.getWord?]⟩

/-- Marking a window incremented keeps every ref's get windows. -/
theorem PendingOp.getWord_getMap (x w y : Nat) (l : Lender) (op : PendingOp) :
    (if op = .refGet x w false l then .refGet x w true l else op).getWord? y = op.getWord? y := by
  split
  · next e => subst e; rfl
  · rfl

/-- Replacing a writer's record keeps every ref's get windows. -/
theorem PendingOp.getWord_writerMap (w w' : EdgeWriter) (x : Nat) (op : PendingOp) :
    (if op = .writer w then .writer w' else op).getWord? x = op.getWord? x := by
  split
  · next e => subst e; rfl
  · rfl

theorem List.findSome?_erase_of_none {α β : Type} [DecidableEq α] {f : α → Option β} {a : α}
    (hf : f a = none) (l : List α) : (l.erase a).findSome? f = l.findSome? f := by
  induction l with
  | nil => rfl
  | cons b t ih =>
    by_cases e : b = a
    · subst e; rw [List.erase_cons_head, List.findSome?_cons, hf]
    · rw [List.erase_cons_tail (by simpa using e), List.findSome?_cons, List.findSome?_cons, ih]

/-- An operation added that opens no window on `y` keeps `y`'s window. -/
theorem GState.getWin_cons {g g' : GState} {op : PendingOp} (h : g'.pend = op :: g.pend) {y : Nat}
    (hn : op.getWord? y = none) : g'.getWin y = g.getWin y := by
  unfold GState.getWin; rw [h, List.findSome?_cons, hn]

/-- An operation removed that is no window on `y` keeps `y`'s window. -/
theorem GState.getWin_erase {g g' : GState} {op : PendingOp} (h : g'.pend = g.pend.erase op) {y : Nat}
    (hn : op.getWord? y = none) : g'.getWin y = g.getWin y := by
  unfold GState.getWin; rw [h, List.findSome?_erase_of_none hn]

/-- Operations rewritten keeping their windows keep each ref's window. -/
theorem GState.getWin_map {g g' : GState} {f : PendingOp → PendingOp} (h : g'.pend = g.pend.map f)
    {y : Nat} (hf : ∀ op, (f op).getWord? y = op.getWord? y) : g'.getWin y = g.getWin y := by
  unfold GState.getWin; rw [h, List.findSome?_map]
  exact congrArg (fun F => List.findSome? F g.pend) (funext fun op => hf op)

/-- With no window on `y` counted, `y` has none open. -/
theorem GState.getWin_of_winCount {g : GState} {y : Nat} (h : g.winCount y = 0) :
    g.getWin y = none := by
  unfold GState.getWin
  unfold GState.winCount at h
  refine List.findSome?_eq_none_iff.2 fun op hop => ?_
  have := List.countP_eq_zero.1 h op hop
  simpa using this

/-- Closing the one window on `x`: it was the window `x` had, and `x` has none after. -/
theorem GState.getWin_close {g g' : GState} (hw : g.PendingWF) {x w : Nat} {b : Bool} {l : Lender}
    (hm : .refGet x w b l ∈ g.pend) (h : g'.pend = g.pend.erase (.refGet x w b l)) :
    g.getWin x = some w ∧ g'.getWin x = none := by
  have h1 := (hw.lender _ hm).2.2.2.1
  have h2 := GState.winCount_erase hm h x
  simp only [PendingOp.getWord?, ite_true, Option.isSome_some] at h2
  have h0 : g'.winCount x = 0 := by omega
  refine ⟨?_, GState.getWin_of_winCount h0⟩
  cases e : g.getWin x with
  | none =>
    unfold GState.getWin at e
    have := List.findSome?_eq_none_iff.1 e _ hm
    simp [PendingOp.getWord?] at this
  | some w' =>
    obtain ⟨b', l', hm'⟩ := GState.getWin_mem e
    by_cases ew : PendingOp.refGet x w' b' l' = .refGet x w b l
    · cases ew; rfl
    · have hm'' : PendingOp.refGet x w' b' l' ∈ g'.pend := by rw [h]; exact (List.mem_erase_of_ne ew).2 hm'
      unfold GState.winCount at h0
      have := List.countP_eq_zero.1 h0 _ hm''
      simp [PendingOp.getWord?] at this

/-- **An operation in flight's step keeps the bodies the heap retention
reads** (`GState.logHeap`) but at a writer's destination: a get window's
opening empties a ref's slot the window refills, its close stores back
the word the window refilled with, and a count update keeps bodies. -/
theorem PendStep.logBody {c p : Nat → Nat} {s s' : GState} (h : PendStep A c p s s')
    (hw : s.PendingWF) {a : Nat} (ha : ∀ w, .writer w ∈ s.pend → w.dst ≠ a) {o o' : Obj}
    (ho : s.logHeap a = some o) (ho' : s'.logHeap a = some o') : o'.2 = o.2 := by
  -- the physical bodies but at a ref whose window opens or closes
  have hphys : ∀ x, (∀ y, y ≠ x → s'.V.heap y = s.V.heap y) → a ≠ x →
      ∀ q q', s.V.heap a = some q → s'.V.heap a = some q' → q'.2 = q.2 := fun x hu hx q q' hq hq' => by
    rw [hu a hx, hq] at hq'; cases hq'; rfl
  have hmove : RCMove s.V.heap s'.V.heap (fun _ => False) →
      ∀ q q', s.V.heap a = some q → s'.V.heap a = some q' → q'.2 = q.2 :=
    fun hmv q q' hq hq' => by rw [(hmv.2.2 a q q' hq hq').1]
  cases h with
  | start _ _ _ _ _ _ _ _ _ _ _ _ _ _ hV _ _ _ _ _ _ _ hpd =>
    exact GState.logHeap_body_of_win (GState.getWin_cons hpd rfl)
      (hmove (by rw [hV]; exact RCMove.refl _ _)) ho ho'
  | @store _ _ w _ _ _ _ hmem _ _ _ _ _ _ _ hV _ _ _ _ _ _ _ hpd =>
    exact GState.logHeap_body_of_win (GState.getWin_map hpd (PendingOp.getWord_writerMap _ _ _))
      (hphys w.dst (fun y hy => by rw [hV]; exact ite_eq_right_iff.mpr fun h => absurd h hy)
        (Ne.symm (ha w hmem))) ho ho'
  | resolve _ _ _ _ _ _ _ _ _ _ hi _ _ _ _ _ _ _ _ hpd =>
    exact GState.logHeap_body_of_win (GState.getWin_map hpd (PendingOp.getWord_writerMap _ _ _))
      (hmove hi.rcMove) ho ho'
  | finish _ _ _ _ _ hV _ _ _ _ _ _ _ _ hpd =>
    exact GState.logHeap_body_of_win (GState.getWin_erase hpd rfl)
      (hmove (by rw [hV]; exact RCMove.refl _ _)) ho ho'
  | begin _ _ _ _ _ _ _ hV _ _ _ _ _ _ _ _ hpd =>
    exact GState.logHeap_body_of_win (GState.getWin_cons hpd rfl)
      (hmove (by rw [hV]; exact RCMove.refl _ _)) ho ho'
  | @commit _ _ a' n _ q _ _ _ hq hrc hk _ _ hi _ _ _ _ _ _ _ _ hpd =>
    obtain ⟨q₁, hq₁, hV, -, -⟩ := hi
    rw [hq] at hq₁; cases hq₁
    exact GState.logHeap_body_of_win (GState.getWin_erase hpd rfl)
      (hmove (by
        rw [hV]
        exact RCMove.setRc (r := q.1.rc - n) hq
          (fun _ => ⟨by omega, .inr (by omega), fun _ => by omega⟩) fun h0 => by omega)) ho ho'
  | @getInc _ _ _ w _ _ hsc hpt _ _ _ _ _ _ hpd =>
    refine GState.logHeap_body_of_win (GState.getWin_map hpd (PendingOp.getWord_getMap _ _ _ _))
      (hmove ?_) ho ho'
    by_cases hs : IsScalar w
    · rw [(hsc hs).1]; exact RCMove.refl _ _
    · obtain ⟨_, -, -, -, -, -, hi, -⟩ := hpt hs
      exact hi.rcMove
  | @getOpen _ _ x w hd size l hx _ _ _ _ hnowin _ _ hV _ _ _ _ _ _ _ hpd =>
    by_cases e : a = x
    · subst e
      have hw0 : s.getWin a = none := by
        unfold GState.getWin; exact List.findSome?_eq_none_iff.2 hnowin
      have hw1 : s'.getWin a = some w := by
        unfold GState.getWin; rw [hpd, List.findSome?_cons]; simp [PendingOp.getWord?]
      unfold GState.logHeap at ho ho'
      rw [hw0, hx] at ho; rw [hw1, hV] at ho'
      simp [LeanHeap.set, ObjBody.refill] at ho'
      cases ho; rw [← ho']
    · have hn : (PendingOp.refGet x w false l).getWord? a = none := by
        simp [PendingOp.getWord?, Ne.symm e]
      exact GState.logHeap_body_of_win (GState.getWin_cons hpd hn)
        (hphys x (fun y hy => by rw [hV]; exact ite_eq_right_iff.mpr fun h => absurd h hy) e) ho ho'
  | @getClose _ _ x w hd size l hmem hx _ _ _ hV _ _ _ _ _ _ _ hpd =>
    by_cases e : a = x
    · subst e
      obtain ⟨hw0, hw1⟩ := GState.getWin_close hw hmem hpd
      unfold GState.logHeap at ho ho'
      rw [hw0, hx] at ho; rw [hw1, hV] at ho'
      simp [LeanHeap.set] at ho'
      simp [ObjBody.refill] at ho
      cases ho; rw [← ho']
    · have hn : (PendingOp.refGet x w true l).getWord? a = none := by
        simp [PendingOp.getWord?, Ne.symm e]
      exact GState.logHeap_body_of_win (GState.getWin_erase hpd hn)
        (hphys x (fun y hy => by rw [hV]; exact ite_eq_right_iff.mpr fun h => absurd h hy) e) ho ho'

/-- **An operation in flight's step keeps the operations in flight well
formed** (`GState.PendingWF`): a writer's step acquires nothing, and keeps
every owning edge (a store adds a slot with at most its pending increment,
a resolution settles pending increments), the deletion list and every
persistent count; an acquisition's `begin` adds its record, its lender one
(`Lender.OK`, kept as `begin` changes no edge), and its `n` pending
increments; its `commit` removes both. A get's `getOpen` adds its window,
whose saved word is shared as `hopen` asks (a premise of this theorem, not
of the step: the ref's slot is an owning edge of a shared, unmarked ref
off the deletion list, so the discipline's `sharedClosed` gives it,
`OtherStep.discipline`). -/
theorem PendStep.pendWF {c p : Nat → Nat} {g g' : GState} (h : PendStep A c p g g')
    (hw : g.PendingWF)
    (hopen : ∀ x w l, g'.pend = .refGet x w false l :: g.pend → ¬ IsScalar w →
      ∃ ow, g.V.heap w = some ow ∧ isUnshared ow.1.rc = false) :
    g'.PendingWF := by
  obtain ⟨hD, -, -, -, -⟩ := h.kept
  have hDc : ∀ y, y ∉ g.D → y ∉ g'.D := fun y hy => by rw [hD]; exact hy
  -- the common part: the acquisitions' records kept, their lenders with them
  have keep : ∀ (hpend : ∀ op ∈ g'.pend, op.writer? = none → (∀ x w b l, op ≠ .refGet x w b l) →
        op ∈ g.pend)
      (ha : ∀ a, g'.pendAcq a = g.pendAcq a)
      (hi : ∀ a, g'.L.count (.incPending a) = g.L.count (.incPending a))
      (hown : ∀ op ∈ g.pend, ∀ y ∈ op.nodes, ∀ x, g.OwnsEdge y x → g'.OwnsEdge y x)
      (hper : ∀ op ∈ g.pend, ∀ r ∈ op.nodes, ∀ o, g.V.heap r = some o → o.1.rc = 0 →
        ∃ o', g'.V.heap r = some o' ∧ o'.1.rc = 0)
      (hcl : ∀ y, g.NoClosureLender y → g'.NoClosureLender y)
      (hwk : ∀ w, .writer w ∈ g'.pend → (PendingOp.writer w).OK g')
      (hrk : ∀ x w b l, .refGet x w b l ∈ g'.pend →
        ((l.OK g' x ∧ ∀ y ∈ l.nodes, g'.NoClosureLender y) → (PendingOp.refGet x w b l).OK g') ∧
        ((∃ b₀, PendingOp.refGet x w b₀ l ∈ g.pend) ∨ (l.OK g' x ∧ ∀ y ∈ l.nodes, g'.NoClosureLender y))),
      g'.PendingWF := fun hpend ha hi hown hper hcl hwk hrk => by
    refine ⟨fun a => by rw [hi, hw.ledger, ha], fun op hop' => ?_⟩
    cases op with
    | writer w => exact hwk w hop'
    | refGet x w b l =>
      obtain ⟨hf, hor⟩ := hrk x w b l hop'
      rcases hor with ⟨b₀, hm⟩ | hl
      · obtain ⟨-, -, -, -, -, hok, hncl, -⟩ := hw.lender _ hm
        exact hf ⟨hok.mono_nodes hDc (hown _ hm) (hper _ hm), fun y hy => hcl y (hncl y hy)⟩
      · exact hf hl
    | acquire t n l =>
      have hm := hpend _ hop' rfl fun _ _ _ _ e => by cases e
      have hok := hw.lender _ hm
      exact ⟨hok.1, hok.2.1.mono_nodes hDc (hown _ hm) (hper _ hm), fun y hy => hcl y (hok.2.2 y hy)⟩
  -- a get window kept, its ref's body kept up to its header
  have hrk_of : ∀ {x w : Nat} {b : Bool} {l : Lender} (b' : Bool), .refGet x w b l ∈ g.pend →
      (∀ h size, g.V.heap x = some (h, .sealed .ref size [0]) →
        ∃ h', g'.V.heap x = some (h', .sealed .ref size [0])) →
      g'.winCount x ≤ g.winCount x →
      ((l.OK g' x ∧ ∀ y ∈ l.nodes, g'.NoClosureLender y) → (PendingOp.refGet x w b' l).OK g') ∧
        ((∃ b₀, PendingOp.refGet x w b₀ l ∈ g.pend) ∨
          (l.OK g' x ∧ ∀ y ∈ l.nodes, g'.NoClosureLender y)) := fun b' hm hb hwc => by
    refine ⟨fun hl => ?_, .inl ⟨_, hm⟩⟩
    obtain ⟨hw0, hxD, ⟨h₀, size, hx, hxs, hnz⟩, hc, hws, -, -, hxn⟩ := hw.lender _ hm
    obtain ⟨h', hx'⟩ := hb h₀ size hx
    have hneg : h₀.rc < 0 := by
      simp only [isUnshared, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hxs; omega
    refine ⟨hw0, hDc _ hxD, ⟨h', size, hx', h.shared_fwd hx hx' hxs,
      Int.ne_of_lt (h.neg_fwd hx hx' hneg)⟩, Nat.le_trans hwc hc, fun hs => ?_, hl.1, hl.2, hxn⟩
    obtain ⟨ow, how, hwu⟩ := hws hs
    obtain ⟨ow', how'⟩ := h.isSome_fwd how
    exact ⟨ow', how', h.shared_fwd how how' hwu⟩
  have hshf : ∀ y o, g.V.heap y = some o → isUnshared o.1.rc = false →
      ∃ o', g'.V.heap y = some o' ∧ isUnshared o'.1.rc = false := fun y o ho hu =>
    let ⟨o', ho'⟩ := h.isSome_fwd ho
    ⟨o', ho', h.shared_fwd ho ho' hu⟩
  have hrefRc : ∀ {a : Nat} {rc : Int}, (∀ y, g'.V.heap y = (g.V.heap.setRc a rc) y) →
      ∀ y h size, g.V.heap y = some (h, .sealed .ref size [0]) →
        ∃ h', g'.V.heap y = some (h', .sealed .ref size [0]) := fun {a rc} hh y h size hy => by
    rw [hh]; unfold LeanHeap.setRc
    split
    · next e => subst e; rw [hy]; exact ⟨_, rfl⟩
    · exact ⟨h, hy⟩
  have hsame : ∀ {V : AllocView}, g'.V = V → g.V = V → (∀ y x, g'.L.count (.stale y x) = g.L.count (.stale y x)) →
      (∀ y x, g'.L.count (.edgeInc y x) = g.L.count (.edgeInc y x)) →
      (∀ y x, g.OwnsEdge y x → g'.OwnsEdge y x) ∧
        ∀ r o, g.V.heap r = some o → o.1.rc = 0 → ∃ o', g'.V.heap r = some o' ∧ o'.1.rc = 0 :=
    fun h1 h2 hs he => ⟨fun y x ⟨o, ho, hlt⟩ => ⟨o, by rw [h1, ← h2]; exact ho, by rw [hs, he]; exact hlt⟩,
      fun r o ho h0 => ⟨o, by rw [h1, ← h2]; exact ho, h0⟩⟩
  have hst : ∀ y x, g'.L.count (.stale y x) = g.L.count (.stale y x) := fun y x =>
    h.ledger.1.count_eq (InFlight.untouched_stale y x)
  -- a writer's source, an array off the deletion list, stays one
  have hcarry : (∀ y h cap ys, g.V.heap y = some (h, .array cap ys) →
      ∃ h' cap' ys', g'.V.heap y = some (h', .array cap' ys')) →
      ∀ w, .writer w ∈ g.pend → (PendingOp.writer w).OK g' := fun harr w hw0 y hy => by
    obtain ⟨hyD, hh, cap, ys, hys⟩ := hw.lender _ hw0 y hy
    exact ⟨hDc y hyD, harr y hh cap ys hys⟩
  have harrV : g'.V = g.V → ∀ y h cap ys, g.V.heap y = some (h, .array cap ys) →
      ∃ h' cap' ys', g'.V.heap y = some (h', .array cap' ys') := fun hV y h cap ys hy =>
    ⟨h, cap, ys, by rw [hV]; exact hy⟩
  have harrRc : ∀ {a : Nat} {rc : Int}, (∀ y, g'.V.heap y = (g.V.heap.setRc a rc) y) →
      ∀ y h cap ys, g.V.heap y = some (h, .array cap ys) →
      ∃ h' cap' ys', g'.V.heap y = some (h', .array cap' ys') := fun {a rc} hh y h cap ys hy => by
    rw [hh]; unfold LeanHeap.setRc
    split
    · next e => subst e; rw [hy]; exact ⟨_, cap, ys, rfl⟩
    · exact ⟨h, cap, ys, hy⟩
  cases h with
  | start _ _ _ _ _ _ _ _ _ _ _ _ hcopy _ hV _ hL _ _ _ _ _ hpd =>
    obtain ⟨h1, h2⟩ := hsame hV rfl hst (fun y x => by rw [hL])
    refine keep (fun op hop hn _ => ?_) (fun a => ?_) (fun a => by rw [hL]) (fun _ _ y _ => h1 y)
      (fun _ _ r _ => h2 r) (fun y hy => hy.of_snd (by rw [hV])) (fun w' hw' => ?_)
      (fun x w b l hm => hrk_of b (by rw [hpd] at hm; simpa using hm)
        (fun h size hx => ⟨h, by rw [hV]; exact hx⟩)
        (by rw [GState.winCount_cons hpd]; simp [PendingOp.getWord?]))
    · rw [hpd] at hop
      rcases List.mem_cons.mp hop with rfl | hop
      · cases hn
      · exact hop
    · rw [GState.pendAcq_cons _ hpd]; show 0 + _ = _; rw [Nat.zero_add]; rfl
    · rw [hpd] at hw'
      rcases List.mem_cons.mp hw' with e | hw'
      · injection e with e
        subst e
        intro y hy
        cases hop : w'.op with
        | fill v => simp [EdgeWriter.nodes, hop] at hy
        | copy src =>
          simp only [EdgeWriter.nodes, hop, List.mem_singleton] at hy; subst hy
          obtain ⟨-, hsD, -, hs, caps, ys, hsrc, -⟩ := hcopy _ hop
          exact ⟨hDc _ hsD, hs, caps, ys, by rw [hV]; exact hsrc⟩
      · exact hcarry (harrV hV) w' hw'
  | @store _ _ w hd cap xs a _ _ hheap _ _ _ _ _ hV _ hL _ _ _ _ _ hpd =>
    have hheap' : ∀ y, g'.V.heap y =
        if y = w.dst then some (hd, .array cap (xs ++ [a])) else g.V.heap y := fun y => by
      rw [hV]; rfl
    refine keep (fun op hop hn _ => ?_) (fun b => ?_) (fun b => ?_) (fun _ _ y _ x ⟨o, ho, hlt⟩ => ?_)
      (fun _ _ r _ o ho h0 => ?_) (fun y hy o' size v cl ho' hb' => ?_) (fun w' hw' => ?_)
      (fun x w' b l hm => ?_)
    rotate_left 7
    · rw [hpd] at hm
      obtain ⟨op', hop', e⟩ := List.mem_map.1 hm
      have hop'' : op' = .refGet x w' b l := by split at e <;> first | exact e | cases e
      subst hop''
      refine hrk_of b hop' (fun h size hx => ⟨h, ?_⟩)
        (Nat.le_of_eq (GState.winCount_map hpd (PendingOp.getWord_writerMap _ _ x)))
      rw [hheap', ite_eq_right fun e => by rw [e, hheap] at hx; cases hx]; exact hx
    · rw [hpd] at hop
      obtain ⟨op', hop', rfl⟩ := List.mem_map.1 hop
      split
      · next e => subst e; simp [PendingOp.writer?] at hn
      · exact hop'
    · unfold GState.pendAcq; rw [hpd]; exact PendingOp.acquires_map _ _ _ _
    · rw [hL]; split
      · rw [List.count_append]; simp
      · rfl
    · by_cases e : y = w.dst
      · subst e; rw [hheap] at ho; cases ho
        refine ⟨_, by rw [hheap']; exact ite_eq_left rfl, ?_⟩
        show _ + _ < (ObjBody.array cap (xs ++ [a])).refs.count x
        rw [array_refs_append, hst, hL]
        have hlt' : g.L.count (.stale w.dst x) + g.L.count (.edgeInc w.dst x) <
            (ObjBody.array cap xs).refs.count x := hlt
        by_cases ho : w.owes a = true
        · rw [ite_eq_left ho, List.count_append]
          have hs := ((EdgeWriter.owes_iff w a).1 ho).1
          by_cases ex : x = a
          · subst ex; simp [hs]; omega
          · have : InFlight.edgeInc w.dst a ≠ .edgeInc w.dst x := fun e => by cases e; exact ex rfl
            simp [this, ex]; omega
        · rw [ite_eq_right ho]; omega
      · refine ⟨o, by rw [hheap', ite_eq_right e]; exact ho, ?_⟩
        rw [hst, hL]
        split
        · rw [List.count_append]
          have : InFlight.edgeInc w.dst a ≠ .edgeInc y x := fun e' => by cases e'; exact e rfl
          simp [this]; exact hlt
        · exact hlt
    · rw [hheap']
      by_cases e : r = w.dst
      · subst e; rw [hheap] at ho; cases ho; exact ⟨_, ite_eq_left rfl, h0⟩
      · exact ⟨o, by rw [ite_eq_right e]; exact ho, h0⟩
    · rw [hheap'] at ho'
      by_cases e : y = w.dst
      · rw [ite_eq_left e] at ho'; cases ho'; cases hb'
      · rw [ite_eq_right e] at ho'; exact hy o' size v cl ho' hb'
    · have harr : ∀ y h cap ys, g.V.heap y = some (h, .array cap ys) →
          ∃ h' cap' ys', g'.V.heap y = some (h', .array cap' ys') := fun y h₀ cap₀ ys₀ hy => by
        rw [hheap']
        by_cases e : y = w.dst
        · exact ⟨hd, cap, xs ++ [a], ite_eq_left e⟩
        · exact ⟨h₀, cap₀, ys₀, by rw [ite_eq_right e]; exact hy⟩
      rw [hpd] at hw'
      obtain ⟨op', hop', e⟩ := List.mem_map.1 hw'
      split at e
      · next e' => subst e'; cases e; exact hcarry harr w hop'
      · subst e; exact hcarry harr w' hop'
  | @resolve _ _ w a o L₀ hmem _ hall _ _ ho hr _ _ _ hinc hperm hL _ _ _ _ _ _ hpd =>
    obtain ⟨o₁, ho₁, hV, -, -⟩ := hinc
    rw [ho] at ho₁; cases ho₁
    have hheap' : ∀ y, g'.V.heap y = (g.V.heap.setRc a (incRefN o.1.rc w.out.length)) y :=
      fun y => by rw [hV]
    have hcnt : ∀ x, x ≠ InFlight.edgeInc w.dst a → (∀ b, x ≠ .skippedInc b) →
        g'.L.count x = g.L.count x := fun x h1 h2 => by
      rw [hperm.count_eq, hL, List.count_append, List.count_append, List.count_replicate,
        List.count_replicate]
      have h3 : (InFlight.skippedInc a == x) = false := by
        simpa using fun e => h2 a e.symm
      have h4 : (InFlight.edgeInc w.dst a == x) = false := by simpa using Ne.symm h1
      simp only [h3, h4, Bool.false_eq_true, ite_false]
    refine keep (fun op hop hn _ => ?_) (fun b => ?_) (fun b => hcnt _ (fun e => by cases e) fun _ e => by cases e)
      (fun _ _ y _ x ⟨o', ho', hlt⟩ => ?_) (fun _ _ r _ o' ho' h0 => ?_)
      (fun y hy => hy.of_snd (by rw [hheap']; exact LeanHeap.setRc_snd _ _ _ _)) (fun w' hw' => ?_)
      (fun x w' b l hm => by
        rw [hpd] at hm
        obtain ⟨op', hop', e⟩ := List.mem_map.1 hm
        have hop'' : op' = .refGet x w' b l := by split at e <;> first | exact e | cases e
        subst hop''
        exact hrk_of b hop' (fun h size hx => hrefRc hheap' x h size hx)
          (Nat.le_of_eq (GState.winCount_map hpd (PendingOp.getWord_writerMap _ _ x))))
    · rw [hpd] at hop
      obtain ⟨op', hop', rfl⟩ := List.mem_map.1 hop
      split
      · next e => subst e; simp [PendingOp.writer?] at hn
      · exact hop'
    · unfold GState.pendAcq; rw [hpd]; exact PendingOp.acquires_map _ _ _ _
    · have hb := LeanHeap.setRc_snd g.V.heap a (incRefN o.1.rc w.out.length) y
      rw [← hheap', ho'] at hb
      cases e : g'.V.heap y with
      | none => rw [e] at hb; cases hb
      | some o₂ =>
        rw [e] at hb; simp only [Option.map_some, Option.some.injEq] at hb
        refine ⟨o₂, e, ?_⟩
        rw [hb, hst]
        have hle : g'.L.count (.edgeInc y x) ≤ g.L.count (.edgeInc y x) := by
          rw [hperm.count_eq, hL, List.count_append, List.count_append, List.count_replicate]
          simp
        omega
    · rw [hheap']; unfold LeanHeap.setRc
      split
      · next e => subst e; rw [ho'] at ho; cases ho; rw [ho']
                  exact ⟨_, rfl, by simp [h0, incRefN_zero]⟩
      · exact ⟨o', ho', h0⟩
    · rw [hpd] at hw'
      obtain ⟨op', hop', e⟩ := List.mem_map.1 hw'
      split at e
      · next e' => subst e'; cases e; exact hcarry (harrRc hheap') w hop'
      · subst e; exact hcarry (harrRc hheap') w' hop'
  | @finish _ _ w o hmem _ hout _ _ hV _ _ hL _ _ _ _ _ hpd =>
    obtain ⟨h1, h2⟩ := hsame hV rfl hst (fun y x => by rw [hL])
    refine keep (fun op hop hn _ => ?_) (fun b => ?_) (fun a => by rw [hL]) (fun _ _ y _ => h1 y)
      (fun _ _ r _ => h2 r) (fun y hy => hy.of_snd (by rw [hV]))
      (fun w' hw' => by rw [hpd] at hw'; exact hcarry (harrV hV) w' (List.mem_of_mem_erase hw'))
      (fun x w' b l hm => hrk_of b (by rw [hpd] at hm; exact List.mem_of_mem_erase hm)
        (fun h size hx => ⟨h, by rw [hV]; exact hx⟩)
        (by have := GState.winCount_erase hmem hpd x; simp [PendingOp.getWord?] at this; omega))
    · rw [hpd] at hop; exact List.mem_of_mem_erase hop
    · unfold GState.pendAcq; rw [hpd]
      have := List.sum_map_erase (F := fun op => PendingOp.acquires op b) hmem
      simp only [PendingOp.acquires, Nat.add_zero] at this; exact this
  | @begin _ _ a n l o _ hn hl haD _ _ _ hV _ hh hL _ _ _ _ _ hpd hncl =>
    obtain ⟨h1, h2⟩ := hsame hV rfl hst (fun y x => by rw [hL, List.count_append, List.count_replicate]; simp)
    refine ⟨fun b => ?_, fun op hop => ?_⟩
    · rw [hL, List.count_append, List.count_replicate, hw.ledger, GState.pendAcq_cons _ hpd]
      have hac : (PendingOp.acquire a n l).acquires b = if b = a then n else 0 := rfl
      rw [hac]; unfold GState.pendAcq
      by_cases e : b = a
      · subst e; simp only [beq_self_eq_true, ite_true]; omega
      · have : (InFlight.incPending a == .incPending b) = false := by simpa using Ne.symm e
        simp only [this, e, Bool.false_eq_true, ite_false]; omega
    · rw [hpd] at hop
      rcases List.mem_cons.mp hop with rfl | hop
      · exact ⟨hn, hl.mono hDc h1 h2, fun y hy => (hncl y hy).of_snd (by rw [hV])⟩
      · cases op with
        | writer w => exact hcarry (harrV hV) w hop
        | refGet x w b l =>
          obtain ⟨-, -, -, -, -, hlk, hncl', -⟩ := hw.lender _ hop
          exact (hrk_of b hop (fun h size hx => ⟨h, by rw [hV]; exact hx⟩)
            (by rw [GState.winCount_cons hpd]; simp [PendingOp.getWord?])).1
            ⟨hlk.mono hDc h1 h2, fun y hy => (hncl' y hy).of_snd (by rw [hV])⟩
        | acquire t m l' =>
          have hok := hw.lender _ hop
          exact ⟨hok.1, hok.2.1.mono hDc h1 h2, fun y hy => (hok.2.2 y hy).of_snd (by rw [hV])⟩
  | @commit _ _ a n l o L₀ hmem _ ho hrc hk _ _ hinc hperm hL _ _ _ _ _ _ hpd =>
    obtain ⟨o₁, ho₁, hV, -, -⟩ := hinc
    rw [ho] at ho₁; cases ho₁
    have hheap' : ∀ y, g'.V.heap y = (g.V.heap.setRc a (o.1.rc - n)) y := fun y => by rw [hV]
    have hcnt : ∀ x, x ≠ InFlight.incPending a → g'.L.count x = g.L.count x := fun x h1 => by
      rw [hperm.count_eq, hL, List.count_append, List.count_replicate]
      simp [Ne.symm h1]
    have h1 : ∀ y x, g.OwnsEdge y x → g'.OwnsEdge y x := fun y x ⟨o', ho', hlt⟩ => by
      have hb := LeanHeap.setRc_snd g.V.heap a (o.1.rc - n) y
      rw [← hheap', ho'] at hb
      cases e : g'.V.heap y with
      | none => rw [e] at hb; cases hb
      | some o₂ =>
        rw [e] at hb; simp only [Option.map_some, Option.some.injEq] at hb
        refine ⟨o₂, e, ?_⟩
        rw [hb, hcnt _ (fun e => by cases e), hcnt _ (fun e => by cases e)]; exact hlt
    refine ⟨fun b => ?_, fun op hop => ?_⟩
    · have hsum := List.sum_map_erase (F := fun op => PendingOp.acquires op b) hmem
      unfold GState.pendAcq; rw [hpd]
      have hl := hw.ledger b
      unfold GState.pendAcq at hl
      have hac : (PendingOp.acquire a n l).acquires b = if b = a then n else 0 := rfl
      simp only [hac] at hsum
      by_cases e : b = a
      · subst e
        have h2 := hperm.count_eq (InFlight.incPending b)
        rw [List.count_append, List.count_replicate_self] at h2
        rw [hL]; simp only [ite_true] at hsum; omega
      · rw [hcnt _ (fun h => e (by cases h; rfl))]
        simp only [e, ite_false, Nat.add_zero] at hsum; omega
    · rw [hpd] at hop
      have hop := List.mem_of_mem_erase hop
      cases op with
      | writer w => exact hcarry (harrRc hheap') w hop
      | refGet x w b l =>
        obtain ⟨-, -, -, -, -, hlk, hncl', -⟩ := hw.lender _ hop
        refine (hrk_of b hop (hrefRc hheap' x)
          (by have := GState.winCount_erase hmem hpd x; simp [PendingOp.getWord?] at this; omega)).1
          ⟨hlk.mono hDc h1 fun r o' ho' h0 => ?_,
            fun y hy => (hncl' y hy).of_snd (by rw [hheap']; exact LeanHeap.setRc_snd _ _ _ _)⟩
        rw [hheap']; unfold LeanHeap.setRc
        split
        · next e => subst e; rw [ho'] at ho; cases ho; omega
        · exact ⟨o', ho', h0⟩
      | acquire t m l' =>
        have hok := hw.lender _ hop
        refine ⟨hok.1, hok.2.1.mono hDc h1 fun r o' ho' h0 => ?_,
          fun y hy => (hok.2.2 y hy).of_snd (by rw [hheap']; exact LeanHeap.setRc_snd _ _ _ _)⟩
        rw [hheap']; unfold LeanHeap.setRc
        split
        · next e => subst e; rw [ho'] at ho; cases ho; omega
        · exact ⟨o', ho', h0⟩
  | @getOpen _ _ x w hd size l hx hw0 hxsh hxD hlend hnowin hnodes _ hV _ hL _ _ _ _ _ hpd _ _ hnz =>
    have hsame' : ∀ z, z ≠ x → g'.V.heap z = g.V.heap z := fun z hz => by
      rw [hV]; simp [LeanHeap.set, hz]
    have hx' : g'.V.heap x = some (hd, .sealed .ref size [0]) := by rw [hV]; simp [LeanHeap.set]
    have hwc : g'.winCount x = 1 := by
      rw [GState.winCount_cons hpd]
      have : g.winCount x = 0 := by
        unfold GState.winCount; rw [List.countP_eq_zero]
        intro op hop; simp [hnowin op hop]
      rw [this]; simp [PendingOp.getWord?]
    have hnx : ∀ op ∈ g.pend, ∀ y ∈ op.nodes, y ≠ x := fun op hop y hy e =>
      hnodes op hop (e ▸ hy)
    refine keep (fun op hop _ hn => ?_) (fun a => ?_) (fun a => by rw [hL])
      (fun op hop y hy z ⟨o, ho, hlt⟩ =>
        ⟨o, by rw [hsame' y (hnx op hop y hy)]; exact ho, by rw [hL]; exact hlt⟩)
      (fun op hop r hr o ho h0 => ⟨o, by rw [hsame' r (hnx op hop r hr)]; exact ho, h0⟩)
      (fun y hy o' size' v cl ho' hb' => ?_) (fun w' hw' => ?_) (fun x' w' b l' hm => ?_)
    · rw [hpd] at hop
      rcases List.mem_cons.mp hop with rfl | hop
      · exact absurd rfl (hn x w false l)
      · exact hop
    · rw [GState.pendAcq_cons _ hpd]; show 0 + _ = _; rw [Nat.zero_add]; rfl
    · by_cases e : y = x
      · subst e; rw [hx'] at ho'; cases ho'; cases hb'
      · rw [hsame' y e] at ho'; exact hy o' size' v cl ho' hb'
    · rw [hpd] at hw'
      rcases List.mem_cons.mp hw' with e | hw'
      · cases e
      · refine hcarry (fun y h cap ys hy => ⟨h, cap, ys, ?_⟩) w' hw'
        rw [hsame' y fun e => by rw [e, hx] at hy; cases hy]; exact hy
    · rw [hpd] at hm
      rcases List.mem_cons.mp hm with e | hm
      · cases e
        have hnl : ∀ y ∈ l.nodes, y ≠ x := fun y hy e => hlend.2.2 (e ▸ hy)
        refine ⟨fun hl => ⟨hw0, by rw [hD]; exact hxD, ⟨hd, size, hx', hxsh, hnz⟩, by omega, fun hs => ?_,
          hl.1, hl.2, hlend.2.2⟩, .inr ⟨hlend.1.mono_nodes hDc
            (fun y hy z ⟨o, ho, hlt⟩ => ⟨o, by rw [hsame' y (hnl y hy)]; exact ho, by rw [hL]; exact hlt⟩)
            (fun r hr o ho h0 => ⟨o, by rw [hsame' r (hnl r hr)]; exact ho, h0⟩),
            fun y hy => (hlend.2.1 y hy).of_snd (by rw [hsame' y (hnl y hy)])⟩⟩
        obtain ⟨ow, how, hwu⟩ := hopen x w l hpd hs
        exact hshf w ow how hwu
      · have hne : x' ≠ x := fun e => by
          have := hnowin _ hm; subst e; simp [PendingOp.getWord?] at this
        exact hrk_of b hm (fun h size hy => ⟨h, by rw [hsame' x' hne]; exact hy⟩)
          (by rw [GState.winCount_cons hpd]; simp [PendingOp.getWord?, Ne.symm hne])
  | @getInc _ _ x w l hmem hsc hpt _ _ _ _ _ _ hpd =>
    have hwc : ∀ y, g'.winCount y = g.winCount y := fun y =>
      GState.winCount_map hpd (PendingOp.getWord_getMap x w y l)
    have hpend : ∀ op ∈ g'.pend, op.writer? = none → (∀ x w b l, op ≠ .refGet x w b l) →
        op ∈ g.pend := fun op hop _ hn => by
      rw [hpd] at hop
      obtain ⟨op', hop', rfl⟩ := List.mem_map.1 hop
      split
      · next e => exact (hn x w true l (by simp [e])).elim
      · exact hop'
    have ha : ∀ a, g'.pendAcq a = g.pendAcq a := fun a => by
      unfold GState.pendAcq; rw [hpd, List.map_map]; congr 1
      refine List.map_congr_left fun op _ => ?_
      simp only [Function.comp]; split
      · next e => rw [e]; rfl
      · rfl
    have hrk : (∀ y h size, g.V.heap y = some (h, .sealed .ref size [0]) →
        ∃ h', g'.V.heap y = some (h', .sealed .ref size [0])) →
        ∀ x' w' b l', .refGet x' w' b l' ∈ g'.pend →
          ((l'.OK g' x' ∧ ∀ y ∈ l'.nodes, g'.NoClosureLender y) → (PendingOp.refGet x' w' b l').OK g') ∧
          ((∃ b₀, PendingOp.refGet x' w' b₀ l' ∈ g.pend) ∨
            (l'.OK g' x' ∧ ∀ y ∈ l'.nodes, g'.NoClosureLender y)) :=
      fun hb x' w' b l' hm => by
        rw [hpd] at hm
        obtain ⟨op', hop', e⟩ := List.mem_map.1 hm
        split at e
        · next e' => subst e'; cases e; exact hrk_of _ hop' (hb _) (Nat.le_of_eq (hwc _))
        · subst e; exact hrk_of _ hop' (hb _) (Nat.le_of_eq (hwc _))
    have hwk : (∀ y h cap ys, g.V.heap y = some (h, .array cap ys) →
        ∃ h' cap' ys', g'.V.heap y = some (h', .array cap' ys')) →
        ∀ w', .writer w' ∈ g'.pend → (PendingOp.writer w').OK g' := fun harr w' hw' => by
      rw [hpd] at hw'
      obtain ⟨op', hop', e⟩ := List.mem_map.1 hw'
      split at e
      · cases e
      · subst e; exact hcarry harr w' hop'
    by_cases hs : IsScalar w
    · obtain ⟨hV, -, hL⟩ := hsc hs
      obtain ⟨h1, h2⟩ := hsame hV rfl hst (fun y x => by rw [hL])
      exact keep hpend ha (fun a => by rw [hL]) (fun _ _ y _ => h1 y) (fun _ _ r _ => h2 r)
        (fun y hy => hy.of_snd (by rw [hV])) (hwk (harrV hV))
        (hrk fun y h size hy => ⟨h, by rw [hV]; exact hy⟩)
    · obtain ⟨o₀, -, ho₀, -, -, -, hinc, hL⟩ := hpt hs
      obtain ⟨o₁, ho₁, hV, -, -⟩ := hinc
      rw [ho₀] at ho₁; cases ho₁
      have hheap' : ∀ y, g'.V.heap y = (g.V.heap.setRc w (incRefN o₀.1.rc 1)) y :=
        fun y => by rw [hV]
      refine keep hpend ha (fun a => by rw [hL, List.count_append, List.count_replicate]; simp)
        (fun _ _ y _ z ⟨o', ho', hlt⟩ => ?_) (fun _ _ r _ o' ho' h0 => ?_)
        (fun y hy => hy.of_snd (by rw [hheap']; exact LeanHeap.setRc_snd _ _ _ _))
        (hwk (harrRc hheap')) (hrk (hrefRc hheap'))
      · have hb := LeanHeap.setRc_snd g.V.heap w (incRefN o₀.1.rc 1) y
        rw [← hheap', ho'] at hb
        cases e : g'.V.heap y with
        | none => rw [e] at hb; cases hb
        | some o₂ =>
          rw [e] at hb; simp only [Option.map_some, Option.some.injEq] at hb
          refine ⟨o₂, e, ?_⟩
          rw [hb, hL, List.count_append, List.count_append, List.count_replicate,
            List.count_replicate]
          simpa using hlt
      · rw [hheap']; unfold LeanHeap.setRc
        split
        · next e => subst e; rw [ho'] at ho₀; cases ho₀; rw [ho']
                    exact ⟨_, rfl, by simp [h0, incRefN_zero]⟩
        · exact ⟨o', ho', h0⟩
  | @getClose _ _ x w hd size _ hmem hx hxD _ _ hV _ hL _ _ _ _ _ hpd =>
    have hsame' : ∀ z, z ≠ x → g'.V.heap z = g.V.heap z := fun z hz => by
      rw [hV]; simp [LeanHeap.set, hz]
    have hx' : g'.V.heap x = some (hd, .sealed .ref size [w]) := by rw [hV]; simp [LeanHeap.set]
    have hwc0 : g'.winCount x = 0 := by
      have h1 := GState.winCount_erase hmem hpd x
      have h2 := (hw.lender _ hmem).2.2.2.1
      simp [PendingOp.getWord?] at h1; omega
    refine keep (fun op hop _ _ => by rw [hpd] at hop; exact List.mem_of_mem_erase hop) (fun a => ?_)
      (fun a => by rw [hL]) (fun _ _ y _ z ⟨o, ho, hlt⟩ => ?_) (fun _ _ r _ o ho h0 => ?_)
      (fun y hy o' size' v cl ho' hb' => ?_) (fun w' hw' => ?_) (fun x' w' b l hm => ?_)
    · unfold GState.pendAcq; rw [hpd]
      have := List.sum_map_erase (F := fun op => PendingOp.acquires op a) hmem
      simp only [PendingOp.acquires, Nat.add_zero] at this; exact this
    · by_cases e : y = x
      · subst e; rw [hx] at ho; cases ho
        have h0 := ObjBody.ref_null_refs_count size z
        change _ < (ObjBody.sealed .ref size [0]).refs.count z at hlt
        omega
      · exact ⟨o, by rw [hsame' y e]; exact ho, by rw [hL]; exact hlt⟩
    · by_cases e : r = x
      · subst e; rw [hx] at ho; cases ho; exact ⟨_, hx', h0⟩
      · exact ⟨o, by rw [hsame' r e]; exact ho, h0⟩
    · by_cases e : y = x
      · subst e; rw [hx'] at ho'; cases ho'; cases hb'
      · rw [hsame' y e] at ho'; exact hy o' size' v cl ho' hb'
    · rw [hpd] at hw'
      refine hcarry (fun y h cap ys hy => ⟨h, cap, ys, ?_⟩) w' (List.mem_of_mem_erase hw')
      rw [hsame' y fun e => by rw [e, hx] at hy; cases hy]; exact hy
    · have hne : x' ≠ x := fun e => by
        subst e; have := GState.winCount_pos hm; omega
      rw [hpd] at hm
      exact hrk_of b (List.mem_of_mem_erase hm)
        (fun h size hy => ⟨h, by rw [hsame' x' hne]; exact hy⟩)
        (by have := GState.winCount_erase hmem hpd x'
            simp [PendingOp.getWord?, Ne.symm hne] at this; omega)

/-- An object with no references is none of the lenders' objects of the
acquisitions in flight: each has an owning edge (`GState.ChainTo`). -/
theorem GState.PendingWF.not_node {g : GState} (hw : g.PendingWF) {t : Nat} {o : Obj}
    (ht : g.V.heap t = some o) (hz : ∀ x, o.2.refs.count x = 0) :
    ∀ op ∈ g.pend, op.writer? = none → t ∉ op.nodes := by
  intro op hop hwr hm
  have hedge : ∀ x, ¬ g.OwnsEdge t x := fun x ⟨o', ho', hlt⟩ => by
    rw [ht] at ho'; cases ho'; rw [hz x] at hlt; omega
  have hchain : ∀ chain a, g.ChainTo chain a → t ∉ chain := by
    intro chain a ⟨_, _, hch, src, hlast, hsrc⟩ hmem
    obtain ⟨k, hk, e⟩ := List.getElem_of_mem hmem
    by_cases hk1 : k + 1 < chain.length
    · exact hedge _ (e ▸ hch k chain[k] chain[k + 1] (List.getElem?_eq_getElem hk)
        (List.getElem?_eq_getElem hk1))
    · have hkl : k = chain.length - 1 := by omega
      rw [List.getLast?_eq_getElem?, ← hkl, List.getElem?_eq_getElem hk] at hlast
      cases hlast
      exact hedge a (e ▸ hsrc)
  cases op with
  | acquire a n l =>
    cases l with
    | parked q => simp [PendingOp.nodes, Lender.nodes] at hm
    | slot chain => exact hchain chain a (hw.lender _ hop).2.1 hm
    | persistent chain => exact hchain chain a (hw.lender _ hop).2.1.1 hm
  | writer w => cases hwr
  | refGet x w b l =>
    cases l with
    | parked q => simp [PendingOp.nodes, Lender.nodes] at hm
    | slot chain => exact hchain chain x (hw.lender _ hop).2.2.2.2.2.1 hm
    | persistent chain => exact hchain chain x (hw.lender _ hop).2.2.2.2.2.1.1 hm

/-- A thunk a slot write writes is none of the lenders' objects of the
operations in flight: the exchange's, not yet forced
(`GState.NoClosureLender`), and the store's, both slots null, so with no
edge (`GState.PendingWF.not_node`); an edge writer's source is an array. -/
theorem GState.PendingWF.not_slotWrite {g : GState} (hw : g.PendingWF) {t : Nat} {o : Obj}
    {b : ObjBody} (ht : g.V.heap t = some o) (hs : SlotWrite o.2 b)
    (hth : ∃ size w, o.2 = .sealed .thunk size w) : ∀ op ∈ g.pend, t ∉ op.nodes := by
  obtain ⟨size, w, hb⟩ := hth
  intro op hop hm
  have hncl : op.writer? = none → g.NoClosureLender t := fun hwr => by
    cases op with
    | refGet x w b l => exact (hw.lender _ hop).2.2.2.2.2.2.1 t hm
    | writer w' => cases hwr
    | acquire a n l => exact (hw.lender _ hop).2.2 t hm
  cases op with
  | writer w' =>
    obtain ⟨-, h, cap, ys, hys⟩ := hw.lender _ hop t hm
    rw [ht] at hys; cases hys; cases hb
  | _ =>
  obtain ⟨oh, ob⟩ := o
  simp only at hs hb
  cases hs with
  | ref => cases hb
  | @thunkClaim size' cl hcl => exact hcl (hncl rfl _ size' 0 cl ht rfl)
  | thunkValue _ =>
    exact hw.not_node ht (fun x => by simp [ObjBody.refs]) _ hop rfl hm

/-- **What a shared object owns is shared** (trusted, docs/TRUST.md; the
`Discipline` field `sharedClosed`): a shared object (`isUnshared` false:
multi-threaded or persistent) off the deletion list and no marking's has
each owning edge, an edge to `x` beyond its `stale` entries to `x`, to an
allocated shared object. Three exclusions, each needed for the
invariant over bare states (each tested in
tests/LeanObjectModelTests/SharedClosed.lean, at a state that is
`SharedClosed` where the form without it fails), the first two at states
the model's steps reach:
(i) a marked source: a walk in progress (`MarkSplit.step`) writes the
popped object's count shared and then pushes its unshared children, so a
marked object's children may be unshared until the walk reaches them, and
a failed record (`MarkSplit.fail`) keeps such marks (`pause_closed`, by
the split steps);
(ii) a source on the deletion list: a failed record's marked object, its
children unshared, enters the deletion list (`MarkCleanup.spendDel`,
`EnvStep.del`), and its mark goes (`Marking.unmark`) (`spendDel_closed`,
by the split steps and the cleanup's spend);
(iii) `stale` edges: a slot a deletion already dropped stays in its
object as a `stale` entry, whose target may be freed and its address
adopted again at count 1 (`AllocStep.adopt`) (`stale_closed`, a state
built directly). In the discipline (iii) is implied, not needed: a shared
object off the deletion list and unmarked is `Visible`, so
`Discipline.staleSource` leaves it no `stale` entry (and `MarkSplit.step`
and `MarkSplit.fail` mark no source with one); the owning-edge form is
kept for the bare-state lemmas, where it is weaker. A chain `R → S → T` with `S` alone shared is not
`SharedClosed` (`chain_not_closed`). -/
def GState.SharedClosed (g : GState) : Prop :=
  ∀ y oy x, g.V.heap y = some oy → isUnshared oy.1.rc = false → y ∉ g.D → ¬ g.Marked y →
    g.L.count (.stale y x) < oy.2.refs.count x →
    ∃ ox, g.V.heap x = some ox ∧ isUnshared ox.1.rc = false

/-- **The shared closure, decided on a finite heap** (for test fixtures): a
heap of the objects `l` (`LeanHeap.ofList`) each shared one of which off the
deletion list and no marking's has its every reference to an object of `l`
that is shared. It asks more than `GState.SharedClosed` (no `stale` entry is
discounted), and holds vacuously when no object is shared. -/
theorem GState.sharedClosed_of_ofList {g : GState} (l : List (Nat × Obj))
    (hH : g.V.heap = LeanHeap.ofList l := by rfl)
    (h : (l.all fun p => isUnshared p.2.1.rc || g.D.contains p.1 ||
      (g.marks.any fun r => r.done.contains p.1) ||
      p.2.2.refs.all fun x => (l.lookup x).any fun ox => !isUnshared ox.1.rc) = true := by first | decide | rfl) :
    g.SharedClosed := by
  intro y oy x hy hu hyD hym hlt
  rw [hH] at hy
  have hc := List.all_eq_true.mp h (y, oy) (mem_of_lookup_eq_some hy)
  have hD : g.D.contains y = false := by simpa using hyD
  have hM : (g.marks.any fun r => r.done.contains y) = false := by
    simp only [List.any_eq_false, List.contains_iff_mem]
    intro r hr; simpa using fun hd => hym ⟨r, hr, hd⟩
  simp only [hu, hD, hM, Bool.false_or] at hc
  have hx := List.all_eq_true.mp hc x (List.count_pos_iff.mp (by omega))
  rw [hH]
  cases e : l.lookup x with
  | none => rw [e] at hx; cases hx
  | some ox =>
    rw [e] at hx
    exact ⟨ox, e, by simpa using hx⟩


/-- **A shared ref's word is shared**, from the shared closure: the slot of
a shared ref off the deletion list and unmarked, holding a pointer `w`
with no `stale` entry to it, is an owning edge, so `w` is allocated and
shared. (What `PendStep.getOpen`'s window saves, `OtherStep.discipline`.) -/
theorem GState.SharedClosed.ref_word {g : GState} (hS : g.SharedClosed) {x w size : Nat} {h : ObjHdr}
    (hx : g.V.heap x = some (h, .sealed .ref size [w])) (hu : isUnshared h.rc = false)
    (hxD : x ∉ g.D) (hxm : ¬ g.Marked x) (hst : g.L.count (.stale x w) = 0) (hw0 : w ≠ 0)
    (hs : ¬ IsScalar w) : ∃ ow, g.V.heap w = some ow ∧ isUnshared ow.1.rc = false :=
  hS x _ w hx hu hxD hxm (by rw [hst, ObjBody.ref_refs_count hw0]; simp [hs])

/-- **The ownership discipline**, relative to a call holding `s.mine`
whose caller's other references `hf` protect the objects `Q` (trusted:
docs/TRUST.md). The runtime's state is in it at the call's entry; that
each modelled step keeps it is proved (`OwnStep.discipline`,
`OtherStep.discipline`), from the steps' rules.
- `inv`: the global invariant (`GlobalInv`).
- `markHeld_le`: the references are partitioned by thread: the threads'
  references to `q` include the call's, the caller's and the ones the
  markings in progress or failed park (`GState.markHeld`), apart
  (`Discipline.held_ge`: the call's and the caller's).
- `committed`: on every object, the call's and the caller's references
  are committed: the threads' references to it cover theirs, the
  markings' parked ones, the references the operations in flight park
  as their lenders (`GState.pendHeld`) and every pending increment of it
  (`incPending`), which is another thread's (an acquisition whose atomic
  add has not run, the acquiring thread's, counted among `held`). It
  asks of every object, protected or not, held by the caller or not: a
  drop of the call's can exhaust an unprotected object, and a pending
  increment of it would then be outstanding on a freed object
  (tests/LeanObjectModelTests/RelySteps.lean, `Hazard`); and a callee's
  discipline asks it of its frame, which holds what its caller keeps
  (`Discipline.callee`). A pending increment of an edge written before
  its increment (a paused array copy's) is the copying thread's, but is
  not among the references held: attributed to its edge, it is an
  `edgeInc` entry, which this clause does not count, backed by its edge
  (`pendingEdge`); left unattributed (an `incPending` entry), it has no
  operation in flight to account for it (`pendWF`), and is outside the
  discipline. So too is an object while a marking's parked references
  to it are among `held`: its holders' parking does not make room for
  the pending increment, and a `start` parking them there is rejected
  (`OtherStep.notPending`), as a drop of them would be.
- `present`: every address of `Q` holds an object.
- `notDeleting`: no object of `Q` is on the deletion worklist.
- `retained`: every multi-threaded object of `Q` is reached from the
  caller's references through owning edges of stable slots
  (`StableReach`: a thunk's closure slot is not one, as another thread
  may claim a shared thunk the caller holds; roots and parents need not
  be in `Q`). So a protected object reached only through an unforced
  thunk's closure is outside the discipline: a sufficient form, not an
  exact one. Nothing such an object hangs from is
  freed (a root keeps the caller's reference; a parent keeps its body
  and its owning edge), so, by the global invariant's clause that what
  has no object is `Unreferenced`, no step frees it.
- `owned`: an unshared object of `Q` (`isUnshared`: a single-threaded
  count, or one overflowed from a single-threaded count, at or below
  `LEAN_RC_STUCK_ST`, which the runtime still treats as one thread's,
  `is_unshared`) is the call's thread's alone: the other threads cannot
  reach it (`Accessible`). A handoff to another thread is a marking
  (`lean_mark_mt`), which needs quiescence and does not mark `Q`.
- `staleSource`: the source of every `stale` entry (an object with an
  edge whose ownership is elsewhere, over any object, of `Q` or not) is
  being deleted (whatever its header, which the worklist overwrites:
  a node's `m_rc` may be zeroed, as may a multi-threaded root's by its
  final decrement), or is not `Visible`: not reached through owning
  edges from the call's or the caller's references, nor from a shared
  object (multi-threaded or persistent) off the deletion list. The
  source may be at any count, single-threaded or stuck, and its
  references, and its owning ancestors, are other threads'. The runtime
  writes a `stale` edge only in the middle of an operation on its
  source: by the thread that deletes it (`lean_del_core`, the source on
  the worklist), or by the one thread holding it, between a slot's
  drop and its store (`lean_ctor_release` after a successful reset,
  `lean_array_uset`, `lean_array_uswap`'s middle state, on an exclusive
  object; `lean_st_ref_put`'s single-threaded path, at a positive count,
  which drops the old value before it stores the new one: a stuck ref
  takes the atomic path, `ref_maybe_mt`; `lean_copy_expand_array`'s
  exclusive path between the copy and the source's free), and by the
  compiled code's reset/reuse, whose reset cell keeps the dropped fields
  as `stale` slots until it is reused or freed, across calls. Such a
  source is unshared (the single-threaded paths; a shared ref takes
  `lean_st_ref_put`'s atomic path), and its owning ancestors are its
  holder's unshared objects, or objects being deleted: no shared object
  has an owning path to it, and the call reaches it only through a
  reference the call or its caller holds to it or an ancestor. A caller
  holding such a cell (or a reference to a source mid-operation, or to
  an owning ancestor of one) is in the discipline with that reference
  counted outside `hf` (`hf c = 0`, the reference among the other
  threads' `held` beside the call's): `hf` is the caller's references
  the call may read through, and the caller does not read through a
  cell with `stale` slots during the call. A source reached from the
  call's or the caller's references, or from a shared object, is outside
  this (the tests' `not_discipline_parent`, `not_discipline_shared`). So
  what the call rules read, from the call's and the caller's references
  and the persistent objects off the deletion list, is what the call
  reaches through owning edges, none of it a `stale` source
  (`CallState.Reads.callAccessible_of_discipline`). A deletion step
  adds a `stale` entry only from an object being deleted
  (`LedgerStepD.stale`; a free removes its object's), a holder's slot
  operation changes them only on a source the other threads reach and
  the call does not see (`OtherStep.staleRule`), an object leaves
  the deletion list only when freed (`DelStep.D_back`), and no step
  makes an old object visible that was not (`OwnStepM.visible_back`, `OtherStep.visible_back`): no
  primitive shares an object (`Prim.noNewShared`), and a copy's fresh
  result holds only its source's references; a marking shares only
  objects with no `stale` slot (`EnvStep.mark`), whose children it
  marks or are shared already (`MarkSet.closed`); an assumed step's
  fresh objects are unshared, or shared with only shared references
  off the deletion list (a compacted region's); a slot write into a shared object stores
  only shared ones, and one into an unshared object links nothing
  visible to what was not (`OtherStep`). So a source keeps its status
  (`Discipline.staleSource_step`). While a call runs, the holders'
  remaining steps on their sources progress: a slot's give-up, store
  and copy, and a reuse's retag and scalar stores, as slot operations
  on a source off the deletion list, neither of `Q` nor retained, under
  the runtime's count guard (`EnvStep.slot`, `SlotAct`,
  `Obj.SlotGuard`), whose `stale` entries
  change only on a source the other threads reach and the call does not
  see (`OtherStep.staleRule`); and a source's free, a `Prim`. The
  deletions already running do too (`EnvStep.del`). A marking shares
  only on completion: `EnvMark` as one step, or a split marking's
  `MarkSplit.finish`, publishing objects with no `stale` slot that it
  reserved, none of them visible until then (`reserved`).
- `owned`: no unshared object of `Q` (single-threaded, or overflowed
  from a single-threaded count) is `Accessible` to the other threads,
  nor `DelAccess`: one reached from the deletion list
  is not protectable, since the deletion will drop it (only a
  deletion's step changes what is reached only from there).
- `deletions`: the deletions in progress are in shape
  (`GState.DelShape`).
- `tokens`: the storage tokens are partitioned by thread, as the
  references are (`markHeld_le`): the call's (`mineTok`) and the caller's
  (`hfTok`) are apart, and each is one of the threads' tokens (`raw`,
  `resv`); the rest are the other threads'.
- `reserved`, `marked`, `reservedLive`, `disjoint`, `reservedPrivate`,
  `markedShared`, `markedHidden`:
  the split markings in progress or failed (`GState.marks`) each
  reserve allocated objects (`res`), one marking an object, none of `Q`,
  none being deleted, none visible to the call; what one not failed
  marked so far (`done`) it reserves; and the other threads reach none
  of it through the references they use (`OtherAccessible`), nor do the
  deletions in progress (`DelAccess`); what they marked is shared by
  count (`markedShared`: so a `finish` publishes only shared objects; a
  count fact, not a provenance one: another step may have made a marked
  object shared too); and what they marked is hidden as what they
  reserve, but from the deletions (`markedHidden`: a failed record's
  cleanup releases a marked object a deletion reaches, which stays
  marked until it enters the deletion list). At the call's entry with no
  marking in progress these hold trivially.
- `pendingEdge`: the edge writers' records account for the ledger's
  `edgeInc` entries (`PendingEdgesWF`): the entries are the projection of
  the writers' outstanding slots, each `edgeInc dst a` the slot's word
  `a`, the destinations distinct, each record well formed
  (`EdgeWriter.WF`: the destination the writer's fresh array, its stored
  prefix, one reference, unreferenced, off the deletion list, reserved by
  no marking) and each destination not `Visible`. So the edge and its
  entry cancel in the count, and a protected multi-threaded count still
  covers the caller's references (`staleTo_add_edgeIncTo_le`). The
  attribution is checked at the run's entry and kept along it: an entry
  for a slot no record names, or for a word its slot does not hold, is
  no state of the discipline, and only the writer's own steps
  (`PendStep`) add or settle one; the other threads' steps freeze the
  destination's heap entry and references (`OtherStep.writerFrame`).
- `ledgerWF`: the ledger's corrections are well formed at every object,
  whatever `Q` (`GState.LedgerWF`): an undercounted object (a skipped
  increment, a negative `reset`) has no logical count, and no `reset` has
  weight 0. Every step keeps it (`EnvStep.ledgerWF`, `OwnStepM.ledgerWF`).
  So no object a drop of the call's can exhaust, nor one the call reads at
  a tracked count, is undercounted (`Discipline.noUndercount_of_exhausts`,
  `Discipline.noUndercount_of_tracked`).
- `sharedClosed`: a shared object off the deletion list and unmarked has
  owning edges (its `stale` entries excluded) only to shared objects
  (`GState.SharedClosed`, which names its three exclusions: a walk in
  progress, a failed record's marked object entering the deletion list,
  `stale` edges). Every step keeps it (`EnvStep.sharedClosed`,
  `OwnStepM.sharedClosed`, from `markedShared`).
Persistent objects of `Q` need nothing: no step changes them. -/
structure Discipline (Q : Nat → Prop) (hf : Nat → Nat) (s : RunState) : Prop where
  inv : s.g.Inv
  /-- The call's, the caller's and the markings' parked references are among the
  threads', apart. -/
  markHeld_le : ∀ q, s.mine q + hf q + s.g.markHeld q ≤ s.g.held q
  committed : ∀ q,
    s.mine q + hf q + s.g.markHeld q + s.g.pendHeld q + s.g.L.count (.incPending q) ≤ s.g.held q
  present : ∀ a, Q a → (s.g.V.heap a).isSome
  notDeleting : ∀ a, Q a → a ∉ s.g.D
  retained : ∀ a o, Q a → s.g.V.heap a = some o → o.1.rc < 0 → StableReach hf s.g a
  owned : ∀ a o, Q a → s.g.V.heap a = some o → isUnshared o.1.rc = true →
    ¬ Accessible hf s a ∧ ¬ DelAccess s a
  staleSource : ∀ y x, 0 < s.g.L.count (.stale y x) → y ∈ s.g.D ∨ ¬ Visible hf s y
  deletions : s.g.DelShape
  tokens : (∀ b, s.mineTok b → ¬ s.hfTok b) ∧
    ∀ b, s.mineTok b ∨ s.hfTok b → b ∈ s.g.raw ++ s.g.resv
  /-- What the markings in progress or failed reserve is another thread's, private: not
  visible to the call, none of `Q`, none being deleted; what they marked they reserve. -/
  reserved : ∀ x, s.g.Reserved x → (¬ s.g.CallReserved x → ¬ Visible hf s x) ∧ ¬ Q x ∧ x ∉ s.g.D
  marked : ∀ r ∈ s.g.marks, r.failed = false → ∀ x ∈ r.done, x ∈ r.res
  /-- What the markings reserve is allocated, each object reserved by one marking
  alone, once. -/
  reservedLive : ∀ x, s.g.Reserved x → (s.g.V.heap x).isSome
  disjoint : (s.g.marks.flatMap Marking.res).Nodup
  /-- What the markings reserve is private to their threads: the other threads do not
  reach it through the references they use, nor do the deletions in progress. -/
  reservedPrivate : ∀ x, s.g.Reserved x → ¬ OtherAccessible hf s x ∧ ¬ DelAccess s x
  /-- What the markings marked is shared by count: its count is one `lean_mark_mt`
  wrote or another step's sharing, so a `finish` publishes only shared
  objects (a count fact, not a claim on who marked them). -/
  markedShared : ∀ x, s.g.Marked x → ∃ o, s.g.V.heap x = some o ∧ isUnshared o.1.rc = false
  /-- Each pending increment attributed to an edge is an edge writer's outstanding
  slot, of a private destination no other thread changes (`PendingEdgesWF`). -/
  pendingEdge : PendingEdgesWF hf s
  /-- What the markings marked is hidden as what they reserve is: not reached by the call,
  none of `Q`, not being deleted, and not reached by the other threads through the
  references they use (a failed marking's cleanup releases a marked object from the
  reservation when a deletion reaches it, its mark kept until it enters the deletion
  list).

  `CallAccessible`, not `Visible`: `Visible` (as `GState.Sees`) takes no marked object
  at a nonzero count as a shared root, and a marked object off the deletion list at a
  persistent count would be `CallAccessible`; but `Visible` also starts from every
  shared unmarked object off the deletion list, one the threads reach only through
  parked references or only from objects being deleted included, which neither
  `CallAccessible` nor `OtherAccessible` counts, and a marked object hanging by owning
  edges from such a root is `Visible`. That the discipline excludes this is not
  proved, nor needed: what the proofs need is that the call's own steps leave marked
  objects unchanged: an own step changes
  only what is `CallAccessible` (`OwnStepM.facts_or`' `access`), and an own step's
  `CallAccessible` after it was so before it or fresh (`OwnStepM.callAccessible_back`). -/
  markedHidden : ∀ x, s.g.Marked x →
    (¬ s.g.CallReserved x → ¬ CallAccessible hf s x) ∧ ¬ Q x ∧ x ∉ s.g.D ∧ ¬ OtherAccessible hf s x
  /-- The call's own marking parks only the call's references and its caller's (`hf`:
  a suspended frame of the same thread, whose references the runtime's `lean_mark_mt`
  counts as the thread's), its record in progress
  (no caught failure of the call's), and what it reserves is reached from the
  references it parks by owning edges through what it reserves: the call sees it, and
  its finish publishes nothing the call did not see. -/
  callParked : ∀ q, s.g.callParked q ≤ s.mine q + hf q
  callMark : ∀ r ∈ s.g.marks, r.byCall = true → r.failed = false ∧ ∀ x ∈ r.res,
    OwnedReach s.g.V.heap s.g.L (· ∈ r.res) (fun q => 0 < r.parked q ∧ q ∈ r.res) x
  /-- The call has at most one record in progress: a thread runs one
  `lean_mark_mt` at a time (`OwnStepM.walk`'s `one`, other threads' steps
  keeping the call's records). -/
  callOne : (s.g.marks.filter (·.byCall)).length ≤ 1
  /-- The operations in flight are the ledger's pending acquisitions, each with a lender
  (`PendingWF`): a reference the acquiring thread holds to the object itself (parked,
  `Lender.parked`), a slot of an object it holds through a chain of owning edges
  (`Lender.slot`), or a slot of a persistent object (`Lender.persistent`). Each lender
  keeps the object alive while the increment is pending, so a drop of the call's
  exhausts no object with a pending increment (`Discipline.noSrcless_of_exhausts`;
  no object it can exhaust is undercounted, `Discipline.noUndercount_of_exhausts`). -/
  pendWF : s.g.PendingWF
  /-- **What an operation in flight exposes is no marking's** (`pendPublic`): nothing
  owning edges reach from its roots (`GState.PendRoot`: its parked references, its
  target, its lender's nodes) is marked or reserved. An object reachable from another
  thread's paused operation is that thread's to use again when the operation commits or
  finishes, so it is not private to a marking; `OtherAccessible` leaves the parked
  references out (`GState.parkedHeld`), and this is what keeps their objects out of the
  markings meanwhile. -/
  pendPublic : ∀ x, s.g.PendReach x → ¬ s.g.Marked x ∧ ¬ s.g.Reserved x
  /-- **The ledger's corrections are well formed, at every object** (`GState.LedgerWF`):
  an undercounted object (`Undercounts`: a skipped increment or a negative `reset`)
  has no logical count, and no `reset` has weight 0. It is about every allocated
  object, not `Q`'s alone, so it does not change when `Q` does (a protected
  object's corrections need nothing more: a persistent one may carry one, a
  frozen count with a skip or a negative `reset` rewritten to 0 by a quiescent
  `lean_mark_persistent`); it holds of the ledgers the modelled steps leave
  (`EnvStep.ledgerWF`). It is what bounds an object the call's drop can exhaust
  (`Discipline.noUndercount_of_exhausts`) and an object the call reads
  (`Discipline.callReads_at`). -/
  ledgerWF : s.g.LedgerWF
  /-- **No open get window is on a protected ref** (QREF): another thread's
  get of a ref in `Q` is not a step (`EnvStep.pending`'s premise on the windows
  a step opens, increments or closes), so none is open at the call's entry
  either, and none opens (`EnvStep.winNotQ`). -/
  winNotQ : ∀ x w b l, .refGet x w b l ∈ s.g.pend → ¬ Q x := by
    first | (apply GState.winNotQ_of_nil; rfl) | intro _ _ _ _ h; simp at h
  /-- **What a shared object owns is shared** (`GState.SharedClosed`): a shared
  object (multi-threaded or persistent) off the deletion list and no marking's
  has each owning edge, its `stale` entries excluded, to an allocated shared
  object. Excluded: (i) a walk in progress (its root marked shared before its
  children), (ii) a failed record's marked object entering the deletion list
  and then unmarked, (iii) `stale` edges, whose target may be freed and its
  address adopted again at count 1. It holds of the states the modelled steps
  leave (`EnvStep.sharedClosed`, `OwnStepM.sharedClosed`). -/
  sharedClosed : s.g.SharedClosed

/-- What an operation in flight reaches the threads reach
(`GState.PendReach.accessible`). -/
theorem Discipline.opAccessible {Q : Nat → Prop} {hf : Nat → Nat} {s : RunState}
    (hd : Discipline Q hf s) {op : PendingOp} (hop : op ∈ s.g.pend) {x : Nat}
    (hx : s.g.OpReach op x) : Accessible hf s x :=
  GState.PendReach.accessible hd.pendWF hd.committed (GState.OpReach.pendReach hop hx)

/-- What the operations in flight expose the threads reach
(`GState.PendReach.accessible`). -/
theorem Discipline.pendAccessible {Q : Nat → Prop} {hf : Nat → Nat} {s : RunState}
    (hd : Discipline Q hf s) {x : Nat} (hx : s.g.PendReach x) : Accessible hf s x :=
  GState.PendReach.accessible hd.pendWF hd.committed hx

/-- What an operation in flight reaches is no marking's (`Discipline.pendPublic`). -/
theorem Discipline.opPublic {Q : Nat → Prop} {hf : Nat → Nat} {s : RunState}
    (hd : Discipline Q hf s) {op : PendingOp} (hop : op ∈ s.g.pend) {x : Nat}
    (hx : s.g.OpReach op x) : ¬ s.g.Marked x ∧ ¬ s.g.Reserved x :=
  hd.pendPublic x (GState.OpReach.pendReach hop hx)

/-- The call's own records, in progress, have marked only what they reserve
(`Discipline.callMark`, `Discipline.marked`). -/
theorem Discipline.callDone {Q : Nat → Prop} {hf : Nat → Nat} {s : RunState}
    (hd : Discipline Q hf s) : ∀ r ∈ s.g.marks, r.byCall = true → ∀ x ∈ r.done, x ∈ r.res :=
  fun r hr hb => hd.marked r hr (hd.callMark r hr hb).1

/-- The call's and the caller's references are among the threads'. -/
theorem Discipline.held_ge {Q : Nat → Prop} {hf : Nat → Nat} {s : RunState}
    (hd : Discipline Q hf s) (q : Nat) : s.mine q + hf q ≤ s.g.held q :=
  Nat.le_trans (Nat.le_add_right _ _) (hd.markHeld_le q)

/-- With no marking in progress, the parked references are none: the
call's and the caller's among the threads' is `Discipline.markHeld_le`. -/
theorem RunState.markHeld_le_of_nil {hf : Nat → Nat} {s : RunState} (h0 : s.g.marks = [])
    (h : ∀ q, s.mine q + hf q ≤ s.g.held q) (q : Nat) :
    s.mine q + hf q + s.g.markHeld q ≤ s.g.held q := by
  rw [GState.markHeld_nil h0, Nat.add_zero]; exact h q

/-- **The call's own exchange of the shared ref at `x`**, from its body
`o.2` to `b` (`lean_st_ref_swap`'s atomic path; the rules are
`OwnStepM.refx`'s, stated there): the step `OwnStepM.refx` takes, indexed
by the ref it exchanges, so that a lifted contract exchange of `x`
(`ILiftTrace.refSwap`) names this step, not another own step with the same
transfers. -/
structure OwnRefx (A : AddrProfile) (Ψ : RetPolicy) (Q Qm : Nat → Prop) (hf c p : Nat → Nat)
    (s s' : RunState) (x : Nat) (o : Obj) (b : ObjBody) : Prop where
  obj : s.g.V.heap x = some o
  write : SlotWrite o.2 b
  ok : RefSwapOK Ψ Qm hf c s.g x o b
  notQ : ¬ Q x
  notD : x ∉ s.g.D
  noStale : ∀ z, s.g.L.count (.stale x z) = 0
  reach : CallAccessible hf s x
  view : s'.g.V = { s.g.V with heap := s.g.V.heap.set x (o.1, b) }
  consumedEq : ∀ y, c y = b.refs.count y
  producedEq : ∀ y, p y = o.2.refs.count y
  consumed : ∀ q, c q ≤ s.mine q
  consumedHeld : ∀ q, c q ≤ s.g.held q
  mine : s'.mine = fun q => s.mine q + p q - c q
  held : s'.g.held = fun q => s.g.held q + p q - c q
  ledger : s'.g.L = s.g.L
  D : s'.g.D = s.g.D
  dels : s'.g.dels = s.g.dels
  raw : s'.g.raw = s.g.raw
  resv : s'.g.resv = s.g.resv
  marks : s'.g.marks = s.g.marks
  writes : WritesOnly s.g.rd s'.g.rd x o.extent
  objAt : ObjAt A s.g.rd x o → ObjAt A s'.g.rd x (o.1, b)
  stutter : s'.g.rd = s.g.rd ∨ b ≠ o.2
  mineTok : s'.mineTok = s.mineTok
  hfTok : s'.hfTok = s.hfTok
  idle : s.g.CallIdle
  pend : s'.g.pend = s.g.pend
  nonnull : ∃ size v v', o.2 = .sealed .ref size [v] ∧ b = .sealed .ref size [v'] ∧ v ≠ 0 ∧ v' ≠ 0
  /-- No get window is open on the ref (`EnvStep.write`'s last premise):
  an open window's ref holds null, and the exchanged word is not
  (`nonnull`; `GState.PendingWF.noWindow_of_body` derives it in the
  discipline). -/
  noWin : ∀ op ∈ s.g.pend, op.getWord? x = none

/-- A step of the call itself, one of five kinds, each an `EnvStep` of
the same kind (`OwnStep.envStep`), so another thread's step when another
call takes it:
- `prim`: a modelled primitive in its domain (`EnvPrim`, legal under its
  sequential contract over the global invariant; its skipped increments
  are of untracked counts, `Prim.skipsUntracked`), which changes no
  single-threaded object of the caller's protected objects `Q` (a call
  that increments one, or updates one in place, is outside this; the
  sequential call rules, `CallRules.lean`, cover it), consumes only the
  call's references, and changes or acquires only objects absent before
  it or the call reaches (`CallAccessible`, from the call's and the
  caller's references), the call's references updated by what it
  consumed and produced; it uses no storage token, the call's included;
- `alloc`: an allocator step (`AllocStep`: a block allocated or reserved,
  written, adopted as an object, freed, or an object retired to a
  pending block) on the call's own storage: it
  consumes only the call's references (an adoption's, moved into the
  new object's slots; a retirement's, the one reference to the retired
  object, whose references the call gains), the call's references
  updated by them and the adopted object's or the retired one's; it changes no token's block but the call's own
  (`mineTok`): every other token keeps its records, as a token and as a
  pending block (their counts, so no duplicate record can be spent in its
  place), and its bytes (the model's state records the bytes, not the
  accesses, so a store of
  the bytes already there is a stutter for the block, as for
  `WritesOnly`), and a token it makes (a new block's) becomes the
  call's, the ones it spends no longer; an object it adopts is encoded
  where it stands, its padding zero (`ObjAt`, `ZeroPadded`, as
  `CallStep.publish` asks: the call reads what it publishes, and
  `lean_alloc_ctor_memory` zeroes a constructor's padding, which
  `lean_sharecommon_eq` compares; another thread's adoption is not read
  before a marking). It changes nothing but the adopted
  object, absent before it, or the retired one, which the call holds
  (so it acquires only what is fresh or the call reaches), and, as a
  primitive, no single-threaded object of `Q` (`stQ`: a retired object
  is single-threaded and is gone);
- `update`: an in-place update (`UpdateStep`, the step another thread's
  update is, `EnvStep.update`) of an object outside `Q`, by the call:
  an exclusive object the call holds beyond what the step consumes
  (`c y < s.mine y`), or a ref or a thunk the call or its caller holds
  (`lean_thunk_get` borrows its thunk, `b_lean_obj_arg`); the call's thread's alone (neither `Accessible`
  to the other threads nor reached from the deletions); its exchanged
  references the call's (the new word's consumed, the old word's
  produced). An object of the caller's protected set that the caller
  lets the call update is outside the `Q` of the call's own steps and in
  that of the other threads' (`GRun.callMut`);
- `thunk`: a shared thunk's write by the call (`SlotWrite`, the step
  another thread's is, `EnvStep.write`): `lean_thunk_get_core`'s path on
  a thunk that is not `is_unshared` (a multi-threaded, sticky or
  persistent count), the atomic exchange of `m_closure` with null
  (`SlotWrite.thunkClaim`, the closure's reference the call's) or the
  store of `m_value` (`SlotWrite.thunkValue`, the result's reference,
  the call's, the thunk's), of a thunk outside `Q`, off the deletion
  list, with no `stale` slot, that the call reaches (`CallAccessible`:
  `lean_thunk_get` borrows it). Its header is kept and its transfers are
  per slot, as another thread's. Its publication rule: what the stored
  reference reaches through owning edges is shared (`isUnshared` false)
  and no split marking's unpublished mark (`GState.Marked`): another
  thread reaching the thunk reaches all of it, so none of it may be one
  thread's (`lean_thunk_get_core` marks the result first, `lean_mark_mt`,
  object.cpp:569), whoever holds it. Its bytes are a slot write's. It
  keeps the operations in flight; the thunk is none of their lenders'
  objects, which the discipline gives (`GState.PendingWF.not_slotWrite`:
  no lender's object is an unforced thunk, `GState.NoClosureLender`,
  and a thunk with both slots null has no edge). That only the
  exchange's winner stores the value, once, is not the step's rule but
  the run's: a forcing that wins the exchange protects the thunk from
  the other threads until its store (the thunk in their `Q`);
- `refx`: a shared ref's exchange by the call (`OwnRefx`, its fields; `SlotWrite.ref`, the step
  another thread's exchange of a ref the caller retains is,
  `EnvStep.write`'s third case): `lean_st_ref_swap`'s atomic path
  (io.cpp:1591, which `Ref.set` is, its result then dropped; the
  `compare_exchange` of a non-null `m_value` for the new word, the old
  word's reference the call's, the new one's the ref's; both words not
  null, `nonnull`: the new one is an object pointer or a boxed scalar,
  and the loop retries while another thread's `lean_st_ref_get` has
  taken the old one out), of a ref outside
  `Q`, off the deletion list, with no `stale` slot, that the call reaches
  (`CallAccessible`: the runtime borrows the ref, `b_obj_arg`), under
  `RefSwapOK` at the discipline's set `Qm` and frame `hf` and the policy
  `Ψ` of the suspended callers: a ref at a shared count, the stored word's
  owning reach shared and no unpublished mark (the runtime marks the new
  value first, `lean_mark_mt`, an own walk before this step), each
  level's stable retention of its multi-threaded protected objects kept,
  and no operation in flight borrowing through the slot unless the word
  is kept. Its header, transfers, bytes, ledger and the operations in
  flight are as a thunk's write. A protected ref the caller lends
  (`Qm \ Q`, `GRun.callMut`) is the client's assumption, made in
  choosing `Qm`, that no other thread writes it during the call: the
  runtime has no protocol that keeps a shared ref's body, as it has for
  a claimed thunk. A stuck single-threaded ref, which `ref_maybe_mt`
  sends down the atomic path too, is not covered (STREF);
- `walk`: a step of the call's own `lean_mark_mt`, split as another
  thread's is (`MarkSplit`, so an `EnvStep.walk` when another call takes
  it): its start, an iteration or its finish on the call's own record
  (`Marking.byCall`), the other threads' records kept; at most one record
  is the call's after it (before it, at a state of the discipline,
  `Discipline.callOne`), in progress (no failure: the callers modelled let
  `std::bad_alloc` propagate, an abort), parking only the call's
  references and its caller's (`hf`: a suspended frame of the same
  thread holds those, and the runtime's `lean_mark_mt` counts them as
  the thread's, so a leaf at count 2 whose caller keeps one reference
  and passes the other is marked by the callee), which stay theirs
  (`mine` kept, so a walk consumes and produces nothing). Its split step
  checks the protected set `Qm` (`MarkSplit A Qm`: what a start reserves
  is none of `Qm`), the discipline's (`GRun.callMut`'s `Q`), which may
  protect more than the call's other own steps' `Q`: an object the
  caller lets the call update in place is outside `Q` but its frame's
  references to it, now parkable, do not keep the call's marking from
  reserving it, so the walk asks it of `Qm` itself. A root the caller
  lends directly (`b_lean_obj_arg`: the parked references all the
  frame's, `mine = 0 < hf`) is admitted, as the runtime marks it whoever
  of the thread's frames holds it; as with another thread's walk, a
  root reached only through a field of another object, held by no
  frame, is outside the rule.
All but `walk` are taken only by an idle call (`GState.CallIdle`): a
thread inside `lean_mark_mt` does nothing else until it returns.
The index `Ψ` is the retention policy of the suspended callers
(`RetPolicy`), as `OtherStep`'s: the call's own exchange of a shared
ref (`refx`) asks `RefSwapOK` over it, and a callee's step is its
caller's with one level popped (`OwnStepM.resume`). -/
inductive OwnStepM (A : AddrProfile) (Ψ : RetPolicy) (Q Qm : Nat → Prop) (hf c p : Nat → Nat) :
    RunState → RunState → Prop
  | prim {s s' : RunState} (step : EnvPrim A c p s.g s'.g)
      (stQ : ∀ x o, Q x → s.g.V.heap x = some o → 0 < o.1.rc → s'.g.V.heap x = s.g.V.heap x)
      (consumed : ∀ q, c q ≤ s.mine q) (mine : s'.mine = fun q => s.mine q + p q - c q)
      (access : ∀ x, (s'.g.V.heap x ≠ s.g.V.heap x ∨ 0 < p x) →
        s.g.V.heap x = none ∨ CallAccessible hf s x)
      (mineTok : s'.mineTok = s.mineTok) (hfTok : s'.hfTok = s.hfTok) (idle : s.g.CallIdle) :
      OwnStepM A Ψ Q Qm hf c p s s'
  | alloc {s s' : RunState} (step : AllocStep A c p s.g s'.g)
      (consumed : ∀ q, c q ≤ s.mine q) (mine : s'.mine = fun q => s.mine q + p q - c q)
      (others : ∀ b, b ∈ s.g.raw ++ s.g.resv → ¬ s.mineTok b →
        (s'.g.raw ++ s'.g.resv).count b = (s.g.raw ++ s.g.resv).count b ∧
          s'.g.V.pending.count b = s.g.V.pending.count b ∧
          ∀ x, b.1 ≤ x → x < b.1 + b.2 → s'.g.rd x = s.g.rd x)
      (mineTok : s'.mineTok = fun b =>
        (s.mineTok b ∨ b ∉ s.g.raw ++ s.g.resv) ∧ b ∈ s'.g.raw ++ s'.g.resv)
      (hfTok : s'.hfTok = s.hfTok)
      (reads : ∀ x o, s.g.V.heap x = none → s'.g.V.heap x = some o →
        ObjAt A s'.g.rd x o ∧ ZeroPadded s'.g.rd x o)
      (stQ : ∀ x o, Q x → s.g.V.heap x = some o → 0 < o.1.rc → s'.g.V.heap x = s.g.V.heap x)
      (marks : s'.g.marks = s.g.marks) (idle : s.g.CallIdle) (pend : s'.g.pend = s.g.pend) :
      OwnStepM A Ψ Q Qm hf c p s s'
  | update {s s' : RunState} {y : Nat} {o o' : Obj} (step : UpdateStep A Q c p s.g s'.g y o o')
      (own : c y < s.mine y ∨
        ∃ size w, (o.2 = .sealed .ref size w ∨ o.2 = .sealed .thunk size w) ∧ 0 < hf y)
      (priv : ¬ Accessible hf s y ∧ ¬ DelAccess s y)
      (consumed : ∀ q, c q ≤ s.mine q) (mine : s'.mine = fun q => s.mine q + p q - c q)
      (mineTok : s'.mineTok = s.mineTok) (hfTok : s'.hfTok = s.hfTok) (idle : s.g.CallIdle) :
      OwnStepM A Ψ Q Qm hf c p s s'
  | thunk {s s' : RunState} {t : Nat} {o : Obj} {b : ObjBody} (obj : s.g.V.heap t = some o)
      (write : SlotWrite o.2 b) (isThunk : ∃ size w, o.2 = .sealed .thunk size w)
      (shared : isUnshared o.1.rc = false) (notQ : ¬ Q t) (notD : t ∉ s.g.D)
      (noStale : ∀ z, s.g.L.count (.stale t z) = 0) (reach : CallAccessible hf s t)
      (view : s'.g.V = { s.g.V with heap := s.g.V.heap.set t (o.1, b) })
      (consumedEq : ∀ y, c y = b.refs.count y) (producedEq : ∀ y, p y = o.2.refs.count y)
      (consumed : ∀ q, c q ≤ s.mine q) (consumedHeld : ∀ q, c q ≤ s.g.held q)
      (mine : s'.mine = fun q => s.mine q + p q - c q)
      (held : s'.g.held = fun q => s.g.held q + p q - c q)
      (publish : ∀ z x, 0 < c z → OwnedReach s.g.V.heap s.g.L (fun _ => True) (· = z) x →
        ∃ ox, s.g.V.heap x = some ox ∧ isUnshared ox.1.rc = false ∧ ¬ s.g.Marked x)
      (ledger : s'.g.L = s.g.L) (D : s'.g.D = s.g.D) (dels : s'.g.dels = s.g.dels)
      (raw : s'.g.raw = s.g.raw) (resv : s'.g.resv = s.g.resv) (marks : s'.g.marks = s.g.marks)
      (writes : WritesOnly s.g.rd s'.g.rd t o.extent)
      (objAt : ObjAt A s.g.rd t o → ObjAt A s'.g.rd t (o.1, b))
      (stutter : s'.g.rd = s.g.rd ∨ b ≠ o.2)
      (mineTok : s'.mineTok = s.mineTok) (hfTok : s'.hfTok = s.hfTok) (idle : s.g.CallIdle)
      (pend : s'.g.pend = s.g.pend) :
      OwnStepM A Ψ Q Qm hf c p s s'
  | refx {s s' : RunState} {x : Nat} {o : Obj} {b : ObjBody}
      (h : OwnRefx A Ψ Q Qm hf c p s s' x o b) :
      OwnStepM A Ψ Q Qm hf c p s s'
  | walk {s s' : RunState} (step : MarkSplit A Qm s.g s'.g)
      (others : s'.g.marks.filter (fun r => !r.byCall) = s.g.marks.filter (fun r => !r.byCall))
      (calls : ∀ r ∈ s.g.marks ++ s'.g.marks, r.byCall = true →
        r.failed = false ∧ ∀ q, r.parked q ≤ s.mine q + hf q)
      (one : (s'.g.marks.filter (·.byCall)).length ≤ 1)
      (mine : s'.mine = s.mine) (mineTok : s'.mineTok = s.mineTok) (hfTok : s'.hfTok = s.hfTok)
      (c0 : c = fun _ => 0) (p0 : p = fun _ => 0) :
      OwnStepM A Ψ Q Qm hf c p s s'


/-- The call's own steps with one protected set for both its own steps and
its marking's reservations (`OwnStepM A Ψ Q Q`): the steps of a call whose
caller lets it update nothing in place (`GRun.call`; `GRun.callMut`'s
runs are of `OwnStepM A Ψ Q₀ Q`). -/
abbrev OwnStep (A : AddrProfile) (Ψ : RetPolicy) (Q : Nat → Prop) (hf c p : Nat → Nat) : RunState → RunState → Prop :=
  OwnStepM A Ψ Q Q hf c p
/-- A byte of an object's storage that a step changes: an object of `s`,
a byte of its extent (`Obj.extent` at `s`: header, slots, scalar data
and unused capacity) differing at `s'`. -/
def GState.ByteChanged (s s' : GState) (x : Nat) : Prop :=
  ∃ o, s.V.heap x = some o ∧ ¬ Agree s.rd s'.rd x o.extent

/-- What a step changes of an object: its heap entry, or a byte of its
storage at the state before it (`GState.ByteChanged`), so that a byte no
encoding pins (an unused capacity's) left with a different value counts
as a change. The states are compared, not the writes: a byte written
back with the value it had is no change. -/
def GState.Changed (s s' : GState) (x : Nat) : Prop :=
  s'.V.heap x ≠ s.V.heap x ∨ s.ByteChanged s' x

/-- A byte change confined to the `n` bytes from `a`, apart from every
object but `y`, is `y`'s. -/
theorem GState.ByteChanged.eq_of_writes {s s' : GState} {a n y x : Nat}
    (hw : WritesOnly s.rd s'.rd a n)
    (hap : ∀ z o, s.V.heap z = some o → z ≠ y → a + n ≤ z ∨ z + o.extent ≤ a)
    (hx : s.ByteChanged s' x) : x = y := by
  obtain ⟨o, ho, hne⟩ := hx
  refine Classical.byContradiction fun e => hne fun b h1 h2 => ?_
  rcases hap x o ho e with h | h
  · exact hw b (.inr (by omega))
  · exact hw b (.inl (by omega))

/-- A byte change confined to the `n` bytes from `a`, apart from every
object, changes no object's byte. -/
theorem GState.ByteChanged.false_of_writes {s s' : GState} {a n x : Nat}
    (hw : WritesOnly s.rd s'.rd a n)
    (hap : ∀ z o, s.V.heap z = some o → a + n ≤ z ∨ z + o.extent ≤ a) :
    ¬ s.ByteChanged s' x := fun ⟨o, ho, hne⟩ => hne fun b h1 h2 => by
  rcases hap x o ho with h | h
  · exact hw b (.inr (by omega))
  · exact hw b (.inl (by omega))

/-- A step keeping the bytes changes no byte of any object. -/
theorem GState.not_byteChanged {s s' : GState} (hrd : s'.rd = s.rd) (x : Nat) :
    ¬ s.ByteChanged s' x := fun ⟨_, _, hne⟩ => hne fun _ _ _ => by rw [hrd]

/-- In a laid-out heap, the first `n` bytes of an object, `n` at most its
extent, are apart from every other object. -/
theorem LeanHeap.LaidOff.apart_obj {X : Nat → Prop} {H : LeanHeap} {rd : ByteReader}
    (hl : H.LaidOff A X rd) {y : Nat} {oy : Obj} (hy : H y = some oy) {n : Nat}
    (hn : n ≤ oy.extent) : ∀ z o, H z = some o → z ≠ y → y + n ≤ z ∨ z + o.extent ≤ y :=
  fun z o hz e => (hl.2.2 y z oy o hy hz (Ne.symm e)).imp (fun h => by omega) id

/-- In a laid-out view, an allocator block is apart from every object but
its own. -/
theorem AllocView.LaidOff.apart_block {X : Nat → Prop} {V : AllocView} {rd : ByteReader}
    (hl : V.LaidOff A X rd) {y n : Nat} (hb : (y, n) ∈ V.blocks) :
    ∀ z o, V.heap z = some o → z ≠ y → y + n ≤ z ∨ z + o.extent ≤ y :=
  fun z o hz e => (hl.2.2.2.2.1 (y, n) hb).2.1 z o hz e

/-- A step writing only the first `n` bytes of the object at `a` (`n` at
most its extent, in a laid-out heap) and changing no other heap entry
changes only `a`. -/
theorem GState.Changed.eq_of_writes {X : Nat → Prop} {s s' : GState} {a n x : Nat} {oa : Obj}
    (hlay : s.V.heap.LaidOff A X s.rd) (ha : s.V.heap a = some oa) (hn : n ≤ oa.extent)
    (hw : WritesOnly s.rd s'.rd a n) (hheap : ∀ y, y ≠ a → s'.V.heap y = s.V.heap y)
    (hx : s.Changed s' x) : x = a :=
  hx.elim (fun hne => Classical.byContradiction fun e => hne (hheap x e))
    fun hb => hb.eq_of_writes hw (hlay.apart_obj ha hn)

/-- Bytes rewritten with what they held: the reader is unchanged. -/
theorem ByteReader.eq_of_rewrite {rd rd' : ByteReader} {a : Nat} {bs : List UInt8}
    (hw : WritesOnly rd rd' a bs.length) (h : BytesAt rd a bs) (h' : BytesAt rd' a bs) :
    rd' = rd := by
  funext b
  by_cases hb : a ≤ b ∧ b < a + bs.length
  · obtain ⟨i, rfl⟩ : ∃ i, b = a + i := ⟨b - a, by omega⟩
    rw [h i (by omega), h' i (by omega)]
  · exact hw b (by omega)

/-- A changed byte is an object's: absent objects have none. -/
theorem GState.ByteChanged.present {s s' : GState} {x : Nat} (h : s.ByteChanged s' x) :
    (s.V.heap x).isSome := let ⟨_, ho, _⟩ := h; by rw [ho]; rfl

/-- What a step writing only the first `n` bytes of the object at `a` (`n`
at most its extent, in a laid-out heap) changes is a heap entry or `a`. -/
theorem GState.Changed.heap_or_eq {X : Nat → Prop} {s s' : GState} {a n x : Nat} {oa : Obj}
    (hlay : s.V.heap.LaidOff A X s.rd) (ha : s.V.heap a = some oa) (hn : n ≤ oa.extent)
    (hw : WritesOnly s.rd s'.rd a n) (hx : s.Changed s' x) : s'.V.heap x ≠ s.V.heap x ∨ x = a :=
  hx.imp id fun hb => hb.eq_of_writes hw (hlay.apart_obj ha hn)

/-- What a step changes of an address absent before it is its heap entry. -/
theorem GState.Changed.heap_of_absent {s s' : GState} {x : Nat} (h0 : s.V.heap x = none)
    (h : s.Changed s' x) : s'.V.heap x ≠ s.V.heap x :=
  h.resolve_right fun hb => by have := hb.present; rw [h0] at this; cases this

/-- What a step keeping the bytes changes of an object is its heap entry. -/
theorem GState.Changed.heap_of_rd {s s' : GState} {x : Nat} (h : s.Changed s' x)
    (hrd : s'.rd = s.rd) : s'.V.heap x ≠ s.V.heap x :=
  h.resolve_right (GState.not_byteChanged hrd x)

/-- A step keeping the view and the bytes changes nothing. -/
theorem GState.not_changed {s s' : GState} (hV : s'.V = s.V) (hrd : s'.rd = s.rd) (x : Nat) :
    ¬ s.Changed s' x := fun h =>
  h.elim (fun e => e (by rw [hV])) fun ⟨_, _, hne⟩ => hne fun _ _ _ => by rw [hrd]

/-- A step of another thread (`EnvStep`), with the ownership
discipline's rules for it:
- it consumes none of the call's references, nor the caller's `hf`,
  nor the markings' parked ones, before or after it (`notCall`): its
  consumed ones are among the other threads' in use; and, on every
  object, none whose increment is pending, beside the markings' and the
  operations in flight's parked ones too (`notPending`: a thread does
  not release a reference before its acquisition commits, nor a lender
  its parked reference);
- it changes only objects it has access to: each object it changes (its
  heap entry or a byte of its storage, `GState.Changed`), or acquires a
  reference to, was absent before it or is reachable by
  owning edges from an address the other threads hold a reference to
  that is neither parked, by a marking or as an operation's lender
  (`GState.parkedHeld`), nor the result of an acquisition still pending
  (`incPending`), or from a persistent object off the deletion list
  (`OtherAccessible`), or, for a split marking's step alone, one its
  marking reserves, or,
  for a deletion's step (`DelStep`) alone, from an object being deleted
  (`DelAccess`: its drops and frees act there; the paused deletion
  holds no reference another step could use);
- it stores only references it has access to: each reference an object
  it writes gains (more slots to `y` than the object had) is to an
  object that was absent before it or is `Accessible` (a persistent
  one, reached through the globals, included);
- a single-threaded object it changes is not one the call or its
  caller holds;
- a slot write (`EnvStep.write`, relative to the caller's `hf`) writes
  no object of `Q`, and none the caller retains but a shared thunk,
  whose claim and publication another thread may make while the caller
  waits on it, what it publishes there shared throughout (a thunk the
  call forces itself it protects, `Discipline.protect`), or a shared
  ref whose exchange keeps what each level of the retention policy `Ψ`
  retains (`RefSwapOK`; `OtherStep.frame` reports it as the step's one
  change);
- an unshared object it writes (single-threaded or stuck, `isUnshared`)
  that the call may see (`Visible`) gains references only to objects
  the call may see. In the runtime, between whole markings, such an
  object is the call's thread's: what hangs by owning edges from a
  shared object is shared once a marking completes (`lean_mark_mt`
  marks what it reaches, and a shared object's slot takes only marked
  values, `EnvStep.write`), so a visible unshared object is reached
  from the call's or the caller's references through unshared objects,
  which no other thread writes, nor do the caller's suspended frames.
  A marking paused part way (`object.cpp` 689-702, a parent's `m_rc`
  already -1, a child not yet visited) leaves an unshared child below a
  shared-by-count parent; `GState.Sees` takes no marked object as a
  shared root, and what a marking reserves is not visible
  (`Discipline.reserved`) nor written by another step
  (`OtherStep.reserved`), so the rule stands at every pause. (A write into a shared object stores only shared
  references, which are visible, by `EnvStep.write`'s publication
  rule; no other step adds a reference to an object it keeps, but an
  assumed step's, to an object another thread holds exclusively, which
  is not visible.) This keeps the call from coming to see a `stale`
  source it could not see before (`OtherStep.visible_back`);
- it changes the `stale` entries of an object off the deletion list
  that survives it only on a source it has access to
  (`OtherAccessible`) that the call may not see (`Visible`): the runtime writes a `stale`
  edge, other than a deletion's, only in the middle of an operation of
  the one thread holding its source, a single-threaded or stuck one
  reached only through that thread's unshared objects (`SlotAct`, the
  discipline's `staleSource`).
- an edge writer's destination, but by its writer's own step
  (`PendStep`, through `EnvStep.pending`), keeps its references, its
  deletion and reservation status and its `stale` entries
  (`writerFrame`), and its heap entry and every byte of its storage by the
  access rule (`OtherStep.writer_unchanged`); the writer's lenders' objects
  are kept (`pendFrame`), and its parked references are not consumed
  (`notPending`).
So another thread cannot adjust, acquire, write or link to an object
reached only through the call's or the caller's references. The other
threads are pooled: one step may act for several of them (its consumed
references, and an assumed step's exclusive ones, are among all the
other threads'). That only over-approximates them: each step of one
thread, from what it holds and reaches (`Accessible.of_thread`,
`GlobalExclusive.accessible`), is such a step. -/
structure OtherStep (A : AddrProfile) (Ψ : RetPolicy) (Q : Nat → Prop) (hf c p : Nat → Nat) (s s' : RunState) :
    Prop where
  /-- The modelled step of the other threads. -/
  step : EnvStep A Ψ Q hf c p s.g s'.g
  /-- It consumes none of the call's references, nor the caller's, nor any a marking
  parks after it (a reference it consumes that was parked is one a failed marking's
  cleanup spends, `MarkCleanup`, which parks it no more). -/
  notCall : ∀ q, c q + s.mine q + hf q + s'.g.markHeld q ≤ s.g.held q
  /-- None whose increment is pending, nor any an operation in flight parks after it
  (`GState.pendHeld`): a thread does not release a reference before its
  acquisition commits, nor the reference or the chain root it lent the
  acquisition from, nor an edge writer's parked references (a writer's step
  parks its destination and source as it starts, `PendStep.start`, and its
  first fill store spends the argument's reference it parked). A get's own
  steps park the references to its word they produce (`PendStep.getOpen`,
  the slot's, which the exchange hands the thread; `getInc`, the
  increment's): those are not among the references held before the step,
  so the newly parked word references (`GState.winHeld`'s increase, at most
  the step's produced ones) are credited. -/
  notPending : ∀ q, c q + s.mine q + hf q + s'.g.markHeld q + s'.g.pendHeld q +
    s.g.L.count (.incPending q) ≤ s.g.held q + min (p q) (s'.g.winHeld q - s.g.winHeld q)
  /-- The call's references are unchanged. -/
  mine_eq : s'.mine = s.mine
  /-- Each object it changes (`GState.Changed`: its heap entry or a byte of its storage),
  or acquires a reference to, was absent before it, is
  reached through references the other threads use (`OtherAccessible`), or, for a
  deletion's step alone, is reached from an object being deleted (`DelAccess`), or,
  for a marking's step alone (`MarkSplit`), is one the markings reserve, or, for a
  failed marking's cleanup alone (`MarkCleanup`), is one its parked references reach,
  or, for an operation in flight's own step alone (`PendStep`, the operation the one
  whose record it changes), is one that operation reaches (`GState.OpReach`: it holds
  or borrows it through its lender), not another operation's. -/
  access : ∀ x, (s.g.Changed s'.g x ∨ 0 < p x) →
    s.g.V.heap x = none ∨ OtherAccessible hf s x ∨ (DelStep A c s.g s'.g ∧ DelAccess s x) ∨
      (MarkSplit A Q s.g s'.g ∧ s.g.Reserved x) ∨ (MarkCleanup A c s.g s'.g ∧ s.g.ParkedReach x) ∨
      (PendStep A c p s.g s'.g ∧
        ∃ op ∈ s.g.pend, s'.g.pend.count op ≠ s.g.pend.count op ∧ s.g.OpReach op x)
  /-- Each object an object it writes gains slots to was absent before it or is
  reached through references the other threads use (`OtherAccessible`), or, for an
  operation in flight's own step alone (`PendStep`), is one that operation reaches
  (`GState.OpReach`: an edge writer's source words and fill argument). -/
  stores : ∀ x o' y, s'.g.V.heap x = some o' →
    ((s.g.V.heap x).map fun o => o.2.refs.count y).getD 0 < o'.2.refs.count y →
    s.g.V.heap y = none ∨ OtherAccessible hf s y ∨
      (PendStep A c p s.g s'.g ∧
        ∃ op ∈ s.g.pend, s'.g.pend.count op ≠ s.g.pend.count op ∧ s.g.OpReach op y)
  /-- An unshared object it changes (`isUnshared`: single-threaded, or overflowed from
  a single-threaded count, at or below `LEAN_RC_STUCK_ST`, still one thread's until
  `lean_mark_mt` makes it sticky), its heap entry or a byte of its storage
  (`GState.Changed`), is not one the call or its caller holds. -/
  notHeld : ∀ x o, s.g.V.heap x = some o → isUnshared o.1.rc = true →
    s.g.Changed s'.g x →
    s.mine x + hf x = 0
  /-- A visible unshared object it writes gains references only to visible objects. -/
  visibleGain : ∀ x o o' y, s.g.V.heap x = some o → s'.g.V.heap x = some o' →
    o.2.refs.count y < o'.2.refs.count y → isUnshared o.1.rc = true → Visible hf s x →
    Visible hf s y
  /-- Which tokens are the call's and the caller's is unchanged. -/
  mineTok_eq : s'.mineTok = s.mineTok
  hfTok_eq : s'.hfTok = s.hfTok
  /-- It changes no token of the call's or the caller's: each keeps its records, as
  a token and as a pending block (their counts: it is neither adopted nor freed, nor a
  duplicate record spent in its place), and its block keeps its bytes (the
  state records bytes, not accesses: a store of the bytes already there is a
  stutter for the block). -/
  tokens : ∀ b, s.mineTok b ∨ s.hfTok b →
    (s'.g.raw ++ s'.g.resv).count b = (s.g.raw ++ s.g.resv).count b ∧
      s'.g.V.pending.count b = s.g.V.pending.count b ∧
      ∀ x, b.1 ≤ x → x < b.1 + b.2 → s'.g.rd x = s.g.rd x

  /-- A surviving source off the deletion list whose `stale` entries change is one the
  other threads reach through references they use (`OtherAccessible`, the parked ones
  excluded) and the call does not see. -/
  staleRule : ∀ y z, y ∉ s.g.D → (s'.g.V.heap y).isSome →
    s'.g.L.count (.stale y z) ≠ s.g.L.count (.stale y z) → OtherAccessible hf s y ∧ ¬ Visible hf s y
  /-- Only a split marking's step (`MarkSplit`, whichever record it iterates) changes an
  object a marking in progress reserves, and only such a step or a failed record's
  cleanup (`MarkCleanup`) one a failed record reserves: its heap entry or a byte of its
  storage (`GState.Changed`), its `stale` entries, or whether it is being deleted. That
  another record's step leaves a reservation alone, bytes included, is derived, in a
  laid-out heap with the reservations disjoint, for the call's own (`MarkSplit.callFree`,
  `MarkSplit.Writes.agree`, `OtherStep.callBytes`): in a heap not laid out, one object's
  count word may lie in another's storage.
  (An unshared object a marking in progress reserves is its thread's alone, and that
  thread, paused inside `lean_mark_mt`, runs no cleanup.) -/
  reserved : ∀ x, s.g.Reserved x → (s.g.Changed s'.g x ∨
    (∃ z, s'.g.L.count (.stale x z) ≠ s.g.L.count (.stale x z)) ∨ (x ∈ s'.g.D ∧ x ∉ s.g.D)) →
    MarkSplit A Q s.g s'.g ∨
      (MarkCleanup A c s.g s'.g ∧ ∀ r ∈ s.g.marks, r.failed = false → x ∉ r.res)
  /-- A marking reserves only what the call may not see: the thread marks an object it
  holds privately, before publishing it. -/
  newReserved : ∀ x, s'.g.Reserved x → ¬ s.g.Reserved x → ¬ Visible hf s x
  /-- **An edge writer's destination keeps its status** through every step but the
  writer's own (`PendStep`, whose record then changes): its references (`held`, all
  parked), off the deletion list, reserved by no marking, its `stale` entries. The
  writer is paused part way, the object its own; no other thread has a reference to it
  to reach it through (its one reference is the parked one); dst is a fresh object
  private to the writing thread until finish, so no real run is excluded. Its heap
  entry and bytes are not framed here: the access rule leaves them as they are
  (`OtherStep.writer_unchanged`), and no object gains a slot to it but by the stores
  rule (`OtherStep.stores`). -/
  writerFrame : ∀ w ∈ s.g.writers, w ∈ s'.g.writers →
    s'.g.held w.dst = s.g.held w.dst ∧ w.dst ∉ s'.g.D ∧ ¬ s'.g.Reserved w.dst ∧
      ∀ z, s'.g.L.count (.stale w.dst z) = s.g.L.count (.stale w.dst z)
  /-- It leaves the call's own marking's records as they are (`Marking.byCall`): the
  call's thread alone starts, iterates and finishes its marking (`OwnStepM.walk`). -/
  callMarks : s'.g.marks.filter (·.byCall) = s.g.marks.filter (·.byCall)
  /-- The operations in flight are unchanged, their threads paused part way, but by an
  edge writer's own step (`PendStep`), which changes its record alone. -/
  pend_eq : s'.g.pend = s.g.pend ∨ PendStep A c p s.g s'.g
  /-- What an operation in flight's lender hangs from (`PendingOp.nodes`: a chain's
  objects) keeps its body, stays off the deletion list and keeps its `stale` entries:
  the paused thread holds the chain's root, or it is persistent, and reads through it.
  Its count may move, but for a persistent one. -/
  pendFrame : GState.PendKept s.g s'.g

/-- With no marking in progress before or after a step, nothing is parked:
`OtherStep.notCall` is that the step consumes none of the call's
references, nor the caller's. -/
theorem RunState.notCall_of_nil {c hf : Nat → Nat} {s s' : RunState} (_h0 : s.g.marks = [])
    (h0' : s'.g.marks = []) (h : ∀ q, c q + s.mine q + hf q ≤ s.g.held q) (q : Nat) :
    c q + s.mine q + hf q + s'.g.markHeld q ≤ s.g.held q := by
  rw [GState.markHeld_nil h0', Nat.add_zero]; exact h q

/-- With no marking in progress, nothing is parked: a step's consumed
references beside the call's and the caller's are beside the parked
ones too (`DelStep.otherStep`, `AllocStep.otherStep`). -/
theorem RunState.consumed_of_nil {c hf : Nat → Nat} {s : RunState} (h0 : s.g.marks = [])
    (h : ∀ q, c q + s.mine q + hf q ≤ s.g.held q) (q : Nat) :
    c q + s.mine q + hf q + s.g.markHeld q ≤ s.g.held q := by
  rw [GState.markHeld_nil h0, Nat.add_zero]; exact h q

/-- With no marking and no operation in flight, nothing is parked, and with
no pending acquisition nothing is pending: `Discipline.committed` is the call's
and the caller's references among the threads'. -/
theorem RunState.committed_of_nil {hf : Nat → Nat} {s : RunState}
    (h0 : s.g.marks = []) (h : ∀ q, s.mine q + hf q ≤ s.g.held q)
    (hp : s.g.pend = [] := by rfl)
    (hi : ∀ q, s.g.L.count (.incPending q) = 0 := by intro q; first | rfl | simp) (q : Nat) :
    s.mine q + hf q + s.g.markHeld q + s.g.pendHeld q + s.g.L.count (.incPending q) ≤
      s.g.held q := by
  rw [GState.markHeld_nil h0, GState.pendHeld_nil hp, hi q]; exact h q

/-- With no marking and no operation in flight, nothing is parked, and with
no pending acquisition nothing is pending: a step's consumed references beside
the call's and the caller's are beside the parked and pending ones too
(`DelStep.otherStep`, `AllocStep.otherStep`). -/
theorem RunState.pending_of_nil {c hf : Nat → Nat} {s : RunState} (h0 : s.g.marks = [])
    (h : ∀ q, c q + s.mine q + hf q ≤ s.g.held q)
    (hp : s.g.pend = [] := by rfl)
    (hi : ∀ q, s.g.L.count (.incPending q) = 0 := by intro q; first | rfl | simp) (q : Nat) :
    c q + s.mine q + hf q + s.g.markHeld q + s.g.pendHeld q + s.g.L.count (.incPending q) ≤
      s.g.held q := by
  rw [GState.markHeld_nil h0, GState.pendHeld_nil hp, hi q]; exact h q

/-- With no marking in progress before or after a step, no operation in flight
and no pending acquisition: `OtherStep.notPending` is the step's consumed
references beside the call's and the caller's. -/
theorem RunState.notPending_of_nil {c p hf : Nat → Nat} {s s' : RunState}
    (_h0 : s.g.marks = []) (h0' : s'.g.marks = [])
    (h : ∀ q, c q + s.mine q + hf q ≤ s.g.held q)
    (hp' : s'.g.pend = [] := by rfl)
    (hi : ∀ q, s.g.L.count (.incPending q) = 0 := by intro q; first | rfl | simp) (q : Nat) :
    c q + s.mine q + hf q + s'.g.markHeld q + s'.g.pendHeld q +
      s.g.L.count (.incPending q) ≤ s.g.held q + min (p q) (s'.g.winHeld q - s.g.winHeld q) := by
  rw [GState.markHeld_nil h0', GState.pendHeld_nil hp', hi q]; exact Nat.le_trans (h q) (Nat.le_add_right _ _)

/-- `OtherStep`'s rule on `stale` entries, for a step that keeps every
`stale` entry of what stays allocated off the deletion list. -/
theorem OtherStep.staleRule_of {hf : Nat → Nat} {s s' : RunState}
    (h : ∀ y z, y ∉ s.g.D → (s'.g.V.heap y).isSome →
      s'.g.L.count (.stale y z) = s.g.L.count (.stale y z)) :
    ∀ y z, y ∉ s.g.D → (s'.g.V.heap y).isSome →
      s'.g.L.count (.stale y z) ≠ s.g.L.count (.stale y z) → OtherAccessible hf s y ∧ ¬ Visible hf s y :=
  fun y z hyD hy hne => absurd (h y z hyD hy) hne

/-- The call's own step as a step of another thread: each kind is an
`EnvStep` of that kind, relative to the same protected objects and
frame, under the same retention policy (the call's own ref exchange,
`OwnStepM.refx`, asks `RefSwapOK` at it, as `EnvStep.write`'s third case
does). It
is not one of another call's: that call's protected objects and frame
are its own. -/
theorem OwnStep.envStep {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : OwnStep A Ψ Q hf c p s s') : EnvStep A Ψ Q hf c p s.g s'.g := by
  cases h with
  | prim step => exact .prim step
  | alloc step _ _ _ _ _ _ _ hmk _ hpd => exact .alloc step hmk hpd
  | update step => exact .update step
  | walk step _ _ _ _ _ _ c0 p0 => subst c0 p0; exact .walk step
  | thunk obj write isThunk shared notQ notD noStale _ view hc hp _ hle _ held publish ledger D dels raw
      resv marks writes objAt stutter _ _ _ pend =>
    exact .write obj write notD notQ (.inr (.inl ⟨isThunk, shared, publish⟩)) view hc hp hle held noStale ledger D dels
      (fun _ y hy => publish y y hy (.root rfl))
      writes objAt raw resv stutter marks pend
      (fun ⟨_, _, e⟩ => by obtain ⟨_, _, e'⟩ := isThunk; rw [e'] at e; cases e)
  | refx hrefx =>
    obtain ⟨obj, write, ok, notQ, notD, noStale, _, view, hc, hp, _, hle, _, held, ledger, D, dels,
        raw, resv, marks, writes, objAt, stutter, _, _, _, pend, _, noWin⟩ := hrefx
    exact .write obj write notD notQ (.inr (.inr ok)) view hc hp hle held noStale ledger D dels
      (fun _ y hy => ok.2.2.1 y y hy (.root rfl))
      writes objAt raw resv stutter marks pend (fun _ => noWin)

/-- The call's own step as a step of another thread, each kind an `EnvStep` of
that kind (`OwnStep.envStep`), its walk's relative to the marking's protected set. -/
theorem OwnStepM.envStep_some {Q Qm : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : OwnStepM A Ψ Q Qm hf c p s s') : ∃ Q' : Nat → Prop, EnvStep A Ψ Q' hf c p s.g s'.g := by
  cases h with
  | prim step => exact ⟨Q, .prim step⟩
  | alloc step _ _ _ _ _ _ _ hmk _ hpd => exact ⟨Q, .alloc step hmk hpd⟩
  | update step => exact ⟨Q, .update step⟩
  | walk step _ _ _ _ _ _ c0 p0 => subst c0 p0; exact ⟨Qm, .walk step⟩
  | thunk obj write isThunk shared notQ notD noStale _ view hc hp _ hle _ held publish ledger D dels raw
      resv marks writes objAt stutter _ _ _ pend =>
    exact ⟨Q, .write obj write notD notQ (.inr (.inl ⟨isThunk, shared, publish⟩)) view hc hp hle held noStale ledger D dels
      (fun _ y hy => publish y y hy (.root rfl))
      writes objAt raw resv stutter marks pend
      (fun ⟨_, _, e⟩ => by obtain ⟨_, _, e'⟩ := isThunk; rw [e'] at e; cases e)⟩
  | @refx x o b hrefx =>
    obtain ⟨obj, write, ok, -, notD, noStale, _, view, hc, hp, _, hle, _, held, ledger, D, dels,
        raw, resv, marks, writes, objAt, stutter, _, _, _, pend, _, noWin⟩ := hrefx
    -- another thread's exchange protecting the marking's set but the ref, a level below it
    have ok' : RefSwapOK Ψ (fun y => Qm y ∧ y ≠ x) hf c s.g x o b := ok.mono fun P R hm => by
      rcases List.mem_cons.mp hm with e | hm
      · cases e; exact ⟨Qm, List.mem_cons_self, fun _ h => h.1⟩
      · exact ⟨P, List.mem_cons_of_mem _ hm, fun _ h => h⟩
    exact ⟨_, .write obj write notD (fun h => h.2 rfl) (.inr (.inr ok')) view hc hp hle held noStale
      ledger D dels (fun _ y hy => ok.2.2.1 y y hy (.root rfl))
      writes objAt raw resv stutter marks pend (fun _ => noWin)⟩

/-- **The call's own steps keep the ledger well formed** (`EnvStep.ledgerWF`). -/
theorem OwnStepM.ledgerWF {Q Qm : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : OwnStepM A Ψ Q Qm hf c p s s') (hinv : s.g.Inv) (hsh : s.g.DelShape) (hw : s.g.LedgerWF) :
    s'.g.LedgerWF :=
  let ⟨_, he⟩ := h.envStep_some; he.ledgerWF hinv hsh hw

/-- **What every kind of the call's own step gives**, the facts the
discipline, the visibility and the layout of a run are proved from,
once for every kind: the global invariant after it, the threads'
references moved by what it consumed and produced, the deletions kept;
its heap move an `RCMove` (survivors keep everything but their counts,
which move as `MtMove`), its ledger a `LedgerStep` with its skipped
increments at untracked counts; nothing made persistent or shared; a
fresh object's references each consumed by the step, or held, by a slot,
by an object whose reference it consumes; and the call-side clauses:
no single-threaded object of `Q` changed, only the call's references
consumed, the call's references moved by the step's, what it changes or
acquires absent before or reached by the call (`CallAccessible`), the
caller's tokens kept. -/
structure OwnWalk (A : AddrProfile) (Q : Nat → Prop) (hf c p : Nat → Nat) (s s' : RunState) :
    Prop where
  step : MarkSplit A Q s.g s'.g
  others : s'.g.marks.filter (fun r => !r.byCall) = s.g.marks.filter (fun r => !r.byCall)
  calls : ∀ r ∈ s.g.marks ++ s'.g.marks, r.byCall = true →
    r.failed = false ∧ ∀ q, r.parked q ≤ s.mine q + hf q
  one : (s'.g.marks.filter (·.byCall)).length ≤ 1
  mine : s'.mine = s.mine
  mineTok : s'.mineTok = s.mineTok
  hfTok : s'.hfTok = s.hfTok
  c0 : c = fun _ => 0
  p0 : p = fun _ => 0

/-- The call's walk step keeps the operations in flight (`MarkSplit.pend_eq`). -/
theorem OwnWalk.pend {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (hw : OwnWalk A Q hf c p s s') : s'.g.pend = s.g.pend := hw.step.pend_eq

/-- The facts of the call's write of a shared thunk or ref `t`
(`OwnStepM.thunk`, `OwnStepM.refx`), from `o` to the body `b`: the
step's own clauses, its heap the object's body replaced. -/
structure OwnSlotWrite (Q : Nat → Prop) (hf c : Nat → Nat) (s s' : RunState) (t : Nat) (o : Obj)
    (b : ObjBody) : Prop where
  obj : s.g.V.heap t = some o
  write : SlotWrite o.2 b
  kind : SlotWriteKind o.2 b
  shared : isUnshared o.1.rc = false
  notQ : ¬ Q t
  notD : t ∉ s.g.D
  noStale : ∀ z, s.g.L.count (.stale t z) = 0
  reach : CallAccessible hf s t
  heap : s'.g.V.heap = s.g.V.heap.set t (o.1, b)
  consumedEq : ∀ y, c y = b.refs.count y
  publish : ∀ z x, 0 < c z → OwnedReach s.g.V.heap s.g.L (fun _ => True) (· = z) x →
    ∃ ox, s.g.V.heap x = some ox ∧ isUnshared ox.1.rc = false ∧ ¬ s.g.Marked x
  ledger : s'.g.L = s.g.L

theorem OwnSlotWrite.heap_ne {Q : Nat → Prop} {hf c : Nat → Nat} {s s' : RunState} {t : Nat} {o : Obj}
    {b : ObjBody} (hw : OwnSlotWrite Q hf c s s' t o b) {x : Nat} (hx : x ≠ t) :
    s'.g.V.heap x = s.g.V.heap x := by
  rw [hw.heap]; simp [LeanHeap.set, hx]

theorem OwnSlotWrite.heap_t {Q : Nat → Prop} {hf c : Nat → Nat} {s s' : RunState} {t : Nat} {o : Obj}
    {b : ObjBody} (hw : OwnSlotWrite Q hf c s s' t o b) : s'.g.V.heap t = some (o.1, b) := by
  rw [hw.heap]; simp [LeanHeap.set]

/-- **What every kind of the call's own step but its marking's gives**
(`OwnStepM.facts_or`; a step of its own marking is an `OwnWalk`), the
facts the discipline, the visibility and the layout of a run are proved
from. -/
structure OwnFacts (A : AddrProfile) (Ψ : RetPolicy) (Q Qm : Nat → Prop) (hf c p : Nat → Nat)
    (s s' : RunState) : Prop where
  inv : s'.g.Inv
  held : s'.g.held = fun q => s.g.held q + p q - c q
  D : s'.g.D = s.g.D
  dels : s'.g.dels = s.g.dels
  move : (∃ fresh, RCMove s.g.V.heap s'.g.V.heap fresh) ∨
    (∃ y o o', UpdateStep A Q c p s.g s'.g y o o' ∧ ¬ Accessible hf s y ∧ ¬ DelAccess s y ∧
      0 < s.mine y + hf y) ∨
    ∃ y o b, OwnSlotWrite Q hf c s s' y o b ∧
      ((∃ size w, o.2 = .sealed .thunk size w) ∨ RefSwapOK Ψ Qm hf c s.g y o b)
  ledger : ∀ R : Nat → Prop, LedgerStep R s.g.L s'.g.L s'.g.V.heap
  skips : SkipsUntracked s.g.L s'.g.L s'.g.V.heap
  noNewPersistent : NoNewPersistent s.g.V.heap s'.g.V.heap
  noNewShared : NoNewShared s.g.V.heap s'.g.V.heap
  freshRefs : ∀ x o', s.g.V.heap x = none → s'.g.V.heap x = some o' → ∀ z,
    0 < o'.2.refs.count z → 0 < c z ∨ ∃ a oa, 0 < c a ∧ s.g.V.heap a = some oa ∧ 0 < oa.2.refs.count z
  stQ : ∀ x o, Q x → s.g.V.heap x = some o → 0 < o.1.rc → s'.g.V.heap x = s.g.V.heap x
  consumed : ∀ q, c q ≤ s.mine q
  mine : s'.mine = fun q => s.mine q + p q - c q
  access : ∀ x, (s'.g.V.heap x ≠ s.g.V.heap x ∨ 0 < p x) →
    s.g.V.heap x = none ∨ CallAccessible hf s x
  hfTok : s'.hfTok = s.hfTok
  marks : s'.g.marks = s.g.marks
  idle : s.g.CallIdle
  pend : s'.g.pend = s.g.pend

/-- What an allocator step produces: an adoption's new object, absent
before, or a retirement's children, each the target of an owning
reference of the retired object (consumed, with no `stale` entry from
it). -/
theorem AllocStep.produced {c p : Nat → Nat} {s s' : GState} (h : AllocStep A c p s s') {x : Nat}
    (hx : 0 < p x) : s.V.heap x = none ∨ ∃ a o, c = single a ∧ s.V.heap a = some o ∧
      0 < o.2.refs.count x ∧ ∀ e ∈ s.L, e.src ≠ some a := by
  cases h with
  | @adopt _ _ a _ _ _ ha =>
    by_cases e : x = a
    · subst e; exact .inl ha
    · simp [single_ne e] at hx
  | @retire _ _ a o ho _ _ _ _ hsrc => exact .inr ⟨a, o, rfl, ho, hx, hsrc⟩
  | _ => simp at hx

/-- **Each kind of the call's own step gives its facts**, from a state
of the global invariant. A primitive's
are its contract's (`Prim.rcMove`, `Prim.ledger`, `Prim.fresh_refs`,
...); an allocator step's are those of a step that changes nothing but
an adoption's new object (`AllocStep.heap`), at a count of 1, holding
the references the step consumes, and no `stale` entry from its
address (`GlobalCount.stale_none`; entries to it, from stale slots of
other objects into a reused address, are kept), or a retired object,
erased at a count of 1 (an `RCMove`), consumed and so a root the call
reaches, its references produced and reached by its owning edges (no
`stale` entry from it, `AllocStep.produced`). -/
theorem OwnStepM.facts_or {Q Qm : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : OwnStepM A Ψ Q Qm hf c p s s') (hinv : s.g.Inv) :
    OwnFacts A Ψ Q Qm hf c p s s' ∨ OwnWalk A Qm hf c p s s' := by
  cases h with
  | walk hw ho hc h1 hm hmt hht c0 p0 => exact .inr ⟨hw, ho, hc, h1, hm, hmt, hht, c0, p0⟩
  | @thunk y o b obj write isThunk shared notQ notD noStale reach view hc hp hcm hle hm hheld publish
      hL hD hdl _ _ hmk _ _ _ _ hhf hid hpd =>
    refine .inl ?_
    have hH : s'.g.V.heap = s.g.V.heap.set y (o.1, b) := by rw [view]
    have hne : ∀ x, x ≠ y → s'.g.V.heap x = s.g.V.heap x := fun x hx => by
      rw [hH]; simp [LeanHeap.set, hx]
    have hy : s'.g.V.heap y = some (o.1, b) := by rw [hH]; simp [LeanHeap.set]
    refine { inv := ?_, held := hheld, D := hD, dels := hdl,
             move := .inr (.inr ⟨y, o, b, ⟨obj, write, .inl isThunk,
               shared, notQ, notD, noStale, reach, hH, hc, publish, hL⟩, .inl isThunk⟩),
             ledger := fun _ => by rw [hL]; exact LedgerStep.refl _ _,
             skips := by rw [hL]; exact SkipsUntracked.refl _ _,
             noNewPersistent := fun x o' hx' h0 => ?_, noNewShared := fun x o' hx' h0 => ?_,
             freshRefs := fun x o' hx hx' z hz => ?_, stQ := fun x ox hq hx _ => ?_,
             consumed := hcm, mine := hm, access := fun x hx => ?_, hfTok := hhf,
             marks := hmk, idle := hid, pend := hpd }
    · obtain ⟨hG, hblk⟩ := hinv
      unfold GState.Inv; rw [view, hheld, hL, hD]
      refine ⟨hG.setBody obj b (fun z => ?_) (fun z hz hU => ?_) (fun src z => ?_), hblk⟩
      · have := hc z; have := hp z; have := hle z
        omega
      · have h1 := hU.2.2 y o obj
        have := hU.1; have := noStale z; have := hc z; have := hp z; have := hle z
        refine ⟨by omega, by omega, fun _ hx _ => .inl hx, fun _ => rfl⟩
      · by_cases hs : src = y
        · subst hs; rw [noStale z]; exact Nat.zero_le _
        · simp only [LeanHeap.set, hs, ite_false]; exact hG.stale_le src z
    · by_cases e : x = y
      · subst e; rw [hy] at hx'; cases hx'; exact ⟨o, obj, h0⟩
      · rw [hne x e] at hx'; exact ⟨o', hx', h0⟩
    · by_cases e : x = y
      · subst e; rw [hy] at hx'; cases hx'; exact ⟨o, obj, h0⟩
      · rw [hne x e] at hx'; exact ⟨o', hx', h0⟩
    · by_cases e : x = y
      · subst e; rw [obj] at hx; cases hx
      · rw [hne x e, hx] at hx'; cases hx'
    · exact hne x fun e => notQ (e ▸ hq)
    · by_cases e : x = y
      · subst e; exact .inr reach
      · rcases hx with hx | hx
        · exact absurd (hne x e) hx
        · rw [hp x] at hx
          exact .inr (.edge reach obj (by rw [noStale x]; exact hx) trivial)
  | @refx y o b hrefx =>
    obtain ⟨obj, write, ok, notQ, notD, noStale, reach, view, hc, hp, hcm, hle, hm, hheld, hL, hD,
        hdl, _, _, hmk, _, _, _, _, hhf, hid, hpd, hnn⟩ := hrefx
    refine .inl ?_
    have hH : s'.g.V.heap = s.g.V.heap.set y (o.1, b) := by rw [view]
    have hne : ∀ x, x ≠ y → s'.g.V.heap x = s.g.V.heap x := fun x hx => by
      rw [hH]; simp [LeanHeap.set, hx]
    have hy : s'.g.V.heap y = some (o.1, b) := by rw [hH]; simp [LeanHeap.set]
    refine { inv := ?_, held := hheld, D := hD, dels := hdl,
             move := .inr (.inr ⟨y, o, b, ⟨obj, write, .inr hnn,
               ok.2.1, notQ, notD, noStale, reach, hH, hc, ok.2.2.1, hL⟩, .inr ok⟩),
             ledger := fun _ => by rw [hL]; exact LedgerStep.refl _ _,
             skips := by rw [hL]; exact SkipsUntracked.refl _ _,
             noNewPersistent := fun x o' hx' h0 => ?_, noNewShared := fun x o' hx' h0 => ?_,
             freshRefs := fun x o' hx hx' z hz => ?_, stQ := fun x ox hq hx _ => ?_,
             consumed := hcm, mine := hm, access := fun x hx => ?_, hfTok := hhf,
             marks := hmk, idle := hid, pend := hpd }
    · obtain ⟨hG, hblk⟩ := hinv
      unfold GState.Inv; rw [view, hheld, hL, hD]
      refine ⟨hG.setBody obj b (fun z => ?_) (fun z hz hU => ?_) (fun src z => ?_), hblk⟩
      · have := hc z; have := hp z; have := hle z
        omega
      · have h1 := hU.2.2 y o obj
        have := hU.1; have := noStale z; have := hc z; have := hp z; have := hle z
        refine ⟨by omega, by omega, fun _ hx _ => .inl hx, fun _ => rfl⟩
      · by_cases hs : src = y
        · subst hs; rw [noStale z]; exact Nat.zero_le _
        · simp only [LeanHeap.set, hs, ite_false]; exact hG.stale_le src z
    · by_cases e : x = y
      · subst e; rw [hy] at hx'; cases hx'; exact ⟨o, obj, h0⟩
      · rw [hne x e] at hx'; exact ⟨o', hx', h0⟩
    · by_cases e : x = y
      · subst e; rw [hy] at hx'; cases hx'; exact ⟨o, obj, h0⟩
      · rw [hne x e] at hx'; exact ⟨o', hx', h0⟩
    · by_cases e : x = y
      · subst e; rw [obj] at hx; cases hx
      · rw [hne x e, hx] at hx'; cases hx'
    · exact hne x fun e => notQ (e ▸ hq)
    · by_cases e : x = y
      · subst e; exact .inr reach
      · rcases hx with hx | hx
        · exact absurd (hne x e) hx
        · rw [hp x] at hx
          exact .inr (.edge reach obj (by rw [noStale x]; exact hx) trivial)
  | prim hp hst hcm hm hca _ hhf hid =>
    refine .inl ?_
    exact { inv := hp.inv, held := hp.2.1, D := hp.2.2.1, dels := hp.dels,
            move := .inl hp.1.rcMove, ledger := fun _ => hp.1.ledger, skips := hp.1.skipsUntracked,
            noNewPersistent := hp.1.noNewPersistent, noNewShared := hp.1.noNewShared,
            freshRefs := fun _ _ hx hx' _ hz => .inr (hp.1.fresh_refs hx hx' hz),
            stQ := hst, consumed := hcm, mine := hm, access := hca, hfTok := hhf,
            marks := hp.marks, idle := hid, pend := hp.pend }
  | alloc ha hcm hm _ _ hhf _ hst hmk hid hpd =>
    obtain ⟨hL, hD, hdl⟩ := ha.kept
    have hH := ha.heap
    refine .inl ?_
    refine { inv := ha.inv hinv, held := funext ha.held, D := hD, dels := hdl,
             move := .inl ⟨fun _ => True, fun x hx h => ?_, fun x o hx h0 => ?_, fun x o o' hx hx' => ?_⟩,
             ledger := fun _ => by rw [hL]; exact LedgerStep.refl _ _,
             skips := by rw [hL]; exact SkipsUntracked.refl _ _,
             noNewPersistent := fun x o' hx' h0 => ?_, noNewShared := fun x o' hx' h0 => ?_,
             freshRefs := fun x o' hx hx' z hz => ?_, stQ := hst,
             consumed := hcm, mine := hm, access := fun x hx => ?_, hfTok := hhf,
             marks := hmk, idle := hid, pend := hpd }
    · exact absurd trivial h
    · rcases hH x with e | ⟨h0', -⟩ | ⟨o₁, ho₁, -, hrc, -⟩
      · exact e
      · rw [hx] at h0'; cases h0'
      · rw [hx] at ho₁; cases ho₁; rw [hrc] at h0; cases h0
    · rcases hH x with e | ⟨h0, -⟩ | ⟨-, -, e, -⟩
      · rw [e, hx] at hx'; cases hx'; exact ⟨rfl, MtMove.refl _⟩
      · rw [hx] at h0; cases h0
      · rw [e] at hx'; cases hx'
    · rcases hH x with e | ⟨-, o, ho, hrc, -⟩ | ⟨-, -, e, -⟩
      · rw [e] at hx'; exact ⟨o', hx', h0⟩
      · rw [ho] at hx'; cases hx'; rw [hrc] at h0; cases h0
      · rw [e] at hx'; cases hx'
    · rcases hH x with e | ⟨-, o, ho, hrc, -⟩ | ⟨-, -, e, -⟩
      · rw [e] at hx'; exact ⟨o', hx', h0⟩
      · rw [ho] at hx'; cases hx'; rw [hrc] at h0; cases h0
      · rw [e] at hx'; cases hx'
    · rcases hH x with e | ⟨-, o, ho, -, hc, -⟩ | ⟨-, -, e, -⟩
      · rw [e, hx] at hx'; cases hx'
      · rw [ho] at hx'; cases hx'; exact .inl (by rw [← hc]; exact hz)
      · rw [e] at hx'; cases hx'
    · have hroot : ∀ a, c = single a → CallAccessible hf s a := fun a hc =>
        .root (.inl (by have := hcm a; rw [hc, single_self] at this; omega))
      rcases hx with hx | hx
      · rcases hH x with e | ⟨h0, -⟩ | ⟨-, -, -, -, hc, -⟩
        · exact absurd e hx
        · exact .inl h0
        · exact .inr (hroot x hc)
      · rcases ha.produced hx with h0 | ⟨a, o, hc, ho, hz, hsrc⟩
        · exact .inl h0
        · refine .inr (.edge (hroot a hc) ho ?_ trivial)
          rw [List.count_eq_zero.mpr fun hm => hsrc _ hm rfl]; exact hz
  | @update y o o' hu hown hpriv hcm hm _ hhf hid =>
    refine .inl ?_
    have hpos : 0 < s.mine y + hf y := by
      rcases hown with h | ⟨_, _, _, h⟩ <;> omega
    have hrc := hu.act.rc
    have hgp := hu.guard.ne_zero
    refine { inv := hu.inv hinv, held := hu.held, D := hu.D, dels := hu.dels,
             move := .inr (.inl ⟨y, o, o', hu, hpriv.1, hpriv.2, hpos⟩),
             ledger := fun _ => by rw [hu.ledger]; exact LedgerStep.refl _ _,
             skips := by rw [hu.ledger]; exact SkipsUntracked.refl _ _,
             noNewPersistent := fun x o₁ hx' h0 => ?_, noNewShared := fun x o₁ hx' h0 => ?_,
             freshRefs := fun x o₁ hx hx' z hz => ?_, stQ := fun x o₁ hq _ _ => ?_,
             consumed := hcm, mine := hm, access := fun x hx => ?_, hfTok := hhf, marks := hu.marks,
             idle := hid, pend := hu.pend }
    · by_cases e : x = y
      · subst e; rw [hu.heap_y] at hx'; cases hx'; exact absurd (hrc.symm.trans h0) hgp
      · rw [hu.heap_ne e] at hx'; exact ⟨o₁, hx', h0⟩
    · by_cases e : x = y
      · subst e; rw [hu.heap_y] at hx'; cases hx'
        rw [hrc, hu.guard.unshared] at h0; cases h0
      · rw [hu.heap_ne e] at hx'; exact ⟨o₁, hx', h0⟩
    · by_cases e : x = y
      · subst e; rw [hu.obj] at hx; cases hx
      · rw [hu.heap_ne e, hx] at hx'; cases hx'
    · exact hu.heap_ne fun e => hu.notQ (e ▸ hq)
    · have hroot : CallAccessible hf s y := .root (.inl hpos)
      rcases hx with hx | hx
      · by_cases e : x = y
        · subst e; exact .inr hroot
        · exact absurd (hu.heap_ne e) hx
      · refine .inr (.edge hroot hu.obj ?_ trivial)
        rw [hu.noStale x]; exact hu.act.produced hx

/-- **How an own step changes an old object**: as a primitive or an
allocator step does (an `RCMove`: its body kept, its count moved as
`MtMove`, a persistent count kept), or, an in-place update's object,
outside `Q`, off the deletion list, with no `stale` slot, the call's
thread's alone, its count kept and positive, gaining only references the
step consumes. -/
theorem OwnFacts.cases {Q Qm : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (hF : OwnFacts A Ψ Q Qm hf c p s s') {x : Nat} {o o' : Obj} (ho : s.g.V.heap x = some o)
    (ho' : s'.g.V.heap x = some o') :
    (o' = ({ o.1 with rc := o'.1.rc }, o.2) ∧ MtMove o.1.rc o'.1.rc ∧ (o.1.rc = 0 → o'.1.rc = 0)) ∨
      (¬ Q x ∧ x ∉ s.g.D ∧ ¬ Accessible hf s x ∧ ¬ DelAccess s x ∧ 0 < s.mine x + hf x ∧
        o'.1.rc = o.1.rc ∧ isUnshared o.1.rc = true ∧ (∀ z, s.g.L.count (.stale x z) = 0) ∧
        ∀ z, o'.2.refs.count z ≤ o.2.refs.count z + c z) ∨
      (o' = (o.1, o'.2) ∧ OwnSlotWrite Q hf c s s' x o o'.2) := by
  rcases hF.move with ⟨fresh, hmv⟩ | ⟨y, oy, oy', hu, hna, hnd, hpos⟩ | ⟨y, oy, b, hw, hk⟩
  · obtain ⟨e, hm⟩ := hmv.2.2 x o o' ho ho'
    refine .inl ⟨e, hm, fun h0 => ?_⟩
    rw [hmv.2.1 x o ho h0, ho] at ho'; cases ho'; exact h0
  · by_cases e : x = y
    · subst e
      rw [hu.obj] at ho; cases ho; rw [hu.heap_y] at ho'; cases ho'
      exact .inr (.inl ⟨hu.notQ, hu.notD, hna, hnd, hpos, hu.act.rc, hu.guard.unshared, hu.noStale,
        fun z => by have := hu.act.balance z; omega⟩)
    · rw [hu.heap_ne e, ho] at ho'; cases ho'
      exact .inl ⟨rfl, MtMove.refl _, id⟩
  · by_cases e : x = y
    · subst e
      rw [hw.obj] at ho; cases ho; rw [hw.heap_t] at ho'; cases ho'
      exact .inr (.inr ⟨rfl, hw⟩)
    · rw [hw.heap_ne e, ho] at ho'; cases ho'
      exact .inl ⟨rfl, MtMove.refl _, id⟩


/-- **An own step gains no edge to an object none of whose references it
consumes and to which no object has an edge**: what it keeps keeps its body, an
in-place update gains only what it consumes, and a fresh object holds only what
it consumes or reads from what it consumes. -/
theorem OwnFacts.noGain {Q Qm : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (hF : OwnFacts A Ψ Q Qm hf c p s s') {x : Nat} (hc : c x = 0)
    (hu : ∀ y o, s.g.V.heap y = some o → o.2.refs.count x = 0) : s.g.NoGain s'.g x :=
  fun y o' hy => by
    cases e : s.g.V.heap y with
    | none =>
      simp only [Option.map_none, Option.getD_none]
      refine Nat.le_of_not_lt fun hpos => ?_
      rcases hF.freshRefs y o' e hy x hpos with h | ⟨a, oa, -, hoa, hz⟩
      · omega
      · rw [hu a oa hoa] at hz; omega
    | some o =>
      simp only [Option.map_some, Option.getD_some]
      rcases hF.cases e hy with ⟨he, -⟩ | ⟨-, -, -, -, -, -, -, -, hle⟩ | ⟨-, hw⟩
      · rw [he]; exact Nat.le_refl _
      · have := hle x; omega
      · have := hw.consumedEq x; omega
/-- The threads' references after the call's own step: moved by what it consumed and
produced. -/
theorem OwnStepM.held_eq {Qm : Nat → Prop} {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : OwnStepM A Ψ Q Qm hf c p s s') (hinv : s.g.Inv) : s'.g.held = fun q => s.g.held q + p q - c q :=
  (h.facts_or hinv).elim (fun hF => hF.held) fun hw => by
    rw [hw.step.held, hw.c0, hw.p0]; funext q; simp

/-- The call's own step begins and ends no pending increment. -/
theorem OwnStepM.incPending_eq {Qm : Nat → Prop} {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : OwnStepM A Ψ Q Qm hf c p s s') (hinv : s.g.Inv) (_hsh : s.g.DelShape) (q : Nat) :
    s'.g.L.count (.incPending q) = s.g.L.count (.incPending q) :=
  (h.facts_or hinv).elim (fun hF => (hF.ledger fun _ => True).incPending q)
    fun hw => by obtain ⟨N, hw'⟩ := hw.step.writes; exact hw'.ledger.1.incPending q

/-- The call's own step keeps the caller's tokens. -/
theorem OwnStepM.hfTok_eq {Qm : Nat → Prop} {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : OwnStepM A Ψ Q Qm hf c p s s') (hinv : s.g.Inv) : s'.hfTok = s.hfTok :=
  (h.facts_or hinv).elim (fun hF => hF.hfTok) fun hw => hw.hfTok

/-- What the call's own step consumes is the call's. -/
theorem OwnStepM.consumed {Qm : Nat → Prop} {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : OwnStepM A Ψ Q Qm hf c p s s') : ∀ q, c q ≤ s.mine q := by
  cases h with
  | prim _ _ hcm => exact hcm
  | alloc _ hcm => exact hcm
  | update _ _ _ hcm => exact hcm
  | thunk _ _ _ _ _ _ _ _ _ _ _ hcm => exact hcm
  | refx hrefx =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hcm, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hrefx
    exact hcm
  | walk _ _ _ _ _ _ _ c0 => subst c0; exact fun _ => Nat.zero_le _

/-- The call's references after its own step: moved by what it consumed and produced. -/
theorem OwnStepM.mine_eq {Qm : Nat → Prop} {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : OwnStepM A Ψ Q Qm hf c p s s') : s'.mine = fun q => s.mine q + p q - c q := by
  cases h with
  | prim _ _ _ hm => exact hm
  | alloc _ _ hm => exact hm
  | update _ _ _ _ hm => exact hm
  | thunk _ _ _ _ _ _ _ _ _ _ _ _ _ hm => exact hm
  | refx hrefx =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hm, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hrefx
    exact hm
  | walk _ _ _ _ hm _ _ c0 p0 => subst c0 p0; rw [hm]; rfl

/-- A step of the call's own marking changes only what the markings reserve. -/
theorem OwnWalk.heap_eq {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (hw : OwnWalk A Q hf c p s s') {x : Nat} (hx : ¬ s.g.Reserved x) : s'.g.V.heap x = s.g.V.heap x := by
  obtain ⟨N, hW⟩ := hw.step.writes
  exact hW.heap_eq fun hxN => hx (hW.2.1 x hxN).2.2.1

/-- An own step keeps a persistent object of its protected objects (a
shared thunk or ref the call writes, persistent or not, is outside them). -/
theorem OwnFacts.persist {Q Qm : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (hF : OwnFacts A Ψ Q Qm hf c p s s') {x : Nat} {o : Obj} (ho : s.g.V.heap x = some o)
    (h0 : o.1.rc = 0) (hq : Q x) : s'.g.V.heap x = s.g.V.heap x := by
  rcases hF.move with ⟨fresh, hmv⟩ | ⟨y, oy, oy', hu, -, -, -⟩ | ⟨y, oy, b, hw, hk⟩
  · exact hmv.2.1 x o ho h0
  · by_cases e : x = y
    · subst e; rw [hu.obj] at ho; cases ho; exact absurd h0 hu.guard.ne_zero
    · exact hu.heap_ne e
  · exact hw.heap_ne fun e => hw.notQ (e ▸ hq)

/-- An owning edge after an own step, from an object allocated before
it, was one before it, or is one the in-place update stored, or the
shared thunk's or ref's write, to a reference the step consumed. -/
theorem OwnFacts.edge_back {Q Qm : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (hF : OwnFacts A Ψ Q Qm hf c p s s') {y z : Nat} {o o' : Obj} (ho : s.g.V.heap y = some o)
    (ho' : s'.g.V.heap y = some o') (hlt : s'.g.L.count (.stale y z) < o'.2.refs.count z) :
    s.g.L.count (.stale y z) < o.2.refs.count z ∨
      (0 < c z ∧ ¬ Accessible hf s y ∧ ¬ DelAccess s y ∧ 0 < s.mine y + hf y) ∨
      (0 < c z ∧ ∃ b, OwnSlotWrite Q hf c s s' y o b) := by
  have hst := (hF.ledger fun _ => False).stale (H' := s'.g.V.heap) (y := y) (by rw [ho']; rfl) z
  rcases hF.cases ho ho' with ⟨e, -⟩ | ⟨-, -, hna, hnd, hpos, -, -, h0, hle⟩ |
      ⟨e, hw⟩
  · rw [e, hst] at hlt; exact .inl hlt
  · rw [hst, h0] at hlt
    by_cases hz : 0 < o.2.refs.count z
    · exact .inl (by rw [h0]; exact hz)
    · exact .inr (.inl ⟨by have := hle z; omega, hna, hnd, hpos⟩)
  · rw [hst, hw.noStale z] at hlt
    by_cases hz : 0 < o.2.refs.count z
    · exact .inl (by rw [hw.noStale z]; exact hz)
    · refine .inr (.inr ⟨?_, _, hw⟩)
      rw [hw.consumedEq z]; omega

/-- What the call's own publication of a shared thunk's value
(`OwnStepM.thunk`) or a shared ref's (`OwnStepM.refx`) may make
reachable that was not: an object the call reaches, shared and unmarked
(`OwnStepM.thunk`'s `publish`, `RefSwapOK`'s third clause). The call and its caller may
still hold it: an object already multi-threaded, an alias of which the
caller's frame keeps, is published as the runtime publishes it. -/
def OwnPublished (hf : Nat → Nat) (s : RunState) (x : Nat) : Prop :=
  CallAccessible hf s x ∧ (∃ ox, s.g.V.heap x = some ox ∧ isUnshared ox.1.rc = false) ∧
    ¬ s.g.Marked x

/-- What owning edges reach after one of the call's own steps, from
roots that were roots before it, they reached before it, or it is
reached from a reference a shared thunk's or ref's write consumed: the
step changes only objects private to the call (`hpriv`) and the written
object. -/
theorem OwnFacts.reach_back {Q Qm : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (hF : OwnFacts A Ψ Q Qm hf c p s s') {R R' : Nat → Prop}
    (hroot : ∀ r, R' r → R r ∧ (s.g.V.heap r).isSome)
    (hpriv : ∀ y, OwnedReach s.g.V.heap s.g.L (fun _ => True) R y → Accessible hf s y ∨ DelAccess s y)
    (hG : GlobalCount s.g.V.heap s.g.held s.g.L s.g.D) {x : Nat}
    (hx : OwnedReach s'.g.V.heap s'.g.L (fun _ => True) R' x) :
    (s.g.V.heap x).isSome ∧ (OwnedReach s.g.V.heap s.g.L (fun _ => True) R x ∨
      ∃ z t o b, 0 < c z ∧ OwnSlotWrite Q hf c s s' t o b ∧
        OwnedReach s.g.V.heap s.g.L (fun _ => True) (· = z) x) := by
  have hL := hF.ledger (fun _ => False)
  induction hx with
  | root hr => exact ⟨(hroot _ hr).2, .inl (.root (hroot _ hr).1)⟩
  | @edge y z o' _ ho' hlt _ ih =>
    obtain ⟨hy, ihy⟩ := ih
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp hy
    have hlive' := (hF.inv.1.owning_live ho' hlt).1
    rcases hF.edge_back ho ho' hlt with hlt' | ⟨hcz, hna, hnd, -⟩ | ⟨hcz, b, hw⟩
    · refine ⟨(hG.owning_live ho hlt').1, ?_⟩
      rcases ihy with ihy | ⟨z', t, ot, bt, hcz', hw, hr⟩
      · exact .inl (.edge ihy ho hlt' trivial)
      · exact .inr ⟨z', t, ot, bt, hcz', hw, .edge hr ho hlt' trivial⟩
    · rcases ihy with ihy | ⟨z', t, ot, bt, -, hw, -⟩
      · exact absurd (hpriv y ihy) (by rintro (h | h) <;> contradiction)
      · refine ⟨?_, .inr ⟨z, t, ot, bt, hcz, hw, .root rfl⟩⟩
        by_cases e : z = t
        · rw [e, hw.obj]; rfl
        · rwa [← hw.heap_ne e]
    · refine ⟨?_, .inr ⟨z, y, o, b, hcz, hw, .root rfl⟩⟩
      by_cases e : z = y
      · rw [e, ho]; rfl
      · rwa [← hw.heap_ne e]

/-- What a shared thunk's or ref's write consumed reaches is published
(`OwnPublished`). -/
theorem OwnSlotWrite.published {Q : Nat → Prop} {hf c : Nat → Nat} {s s' : RunState} {t : Nat}
    {o : Obj} {b : ObjBody} (hw : OwnSlotWrite Q hf c s s' t o b) (hcm : ∀ q, c q ≤ s.mine q)
    {z x : Nat} (hcz : 0 < c z) (hr : OwnedReach s.g.V.heap s.g.L (fun _ => True) (· = z) x) :
    OwnPublished hf s x := by
  obtain ⟨ox, hox, hsh, hnm⟩ := hw.publish z x hcz hr
  refine ⟨hr.trans_roots fun r e => .root (.inl ?_), ⟨ox, hox, hsh⟩, hnm⟩
  subst e; have := hcm r; omega

/-- **The call's own step publishes `x`**: it is a shared thunk's or
ref's write (`OwnSlotWrite`) one of whose consumed references reaches `x` by owning
edges. Evidence of the step, not of the state: what the step publishes
is published (`OwnStepPublishes.published`), but a published object
(`OwnPublished`, say a multi-threaded object the call holds) need not
be what any step publishes. -/
def OwnStepPublishes (Q : Nat → Prop) (hf c : Nat → Nat) (s s' : RunState) (x : Nat) : Prop :=
  ∃ z t o b, 0 < c z ∧ OwnSlotWrite Q hf c s s' t o b ∧
    OwnedReach s.g.V.heap s.g.L (fun _ => True) (· = z) x

/-- What a step publishes is published. -/
theorem OwnStepPublishes.published {Q : Nat → Prop} {hf c : Nat → Nat} {s s' : RunState} {x : Nat}
    (h : OwnStepPublishes Q hf c s s' x) (hcm : ∀ q, c q ≤ s.mine q) : OwnPublished hf s x :=
  let ⟨_, _, _, _, hcz, hw, hr⟩ := h
  hw.published hcm hcz hr

/-- **The call's own step keeps the token partition**: the call's and
its caller's tokens stay disjoint and stay allocator blocks. A
primitive changes no token or block; an allocator step keeps the
caller's tokens (`others`), and the call's tokens after it are blocks
after it, either its own before or new ones (so not the caller's). -/
theorem OwnStepM.tokens_part {Qm : Nat → Prop} {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState} (h : OwnStepM A Ψ Q Qm hf c p s s')
    (ht : (∀ b, s.mineTok b → ¬ s.hfTok b) ∧ ∀ b, s.mineTok b ∨ s.hfTok b → b ∈ s.g.raw ++ s.g.resv) :
    (∀ b, s'.mineTok b → ¬ s'.hfTok b) ∧
      ∀ b, s'.mineTok b ∨ s'.hfTok b → b ∈ s'.g.raw ++ s'.g.resv := by
  cases h with
  | prim hp _ _ _ _ hmt hht =>
    obtain ⟨hr, hv⟩ := hp.store
    rw [hmt, hht, hr, hv]; exact ht
  | update hu _ _ _ _ hmt hht =>
    rw [hmt, hht, hu.raw, hu.resv]; exact ht
  | thunk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr hv _ _ _ _ hmt hht =>
    rw [hmt, hht, hr, hv]; exact ht
  | refx hrefx =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hr, hv, _, _, _, _, hmt, hht, _, _,
        _⟩ := hrefx
    rw [hmt, hht, hr, hv]; exact ht
  | walk hw _ _ _ _ hmt hht =>
    rw [hmt, hht, hw.kept.2.2.1, hw.kept.2.2.2]; exact ht
  | alloc _ _ _ hoth hmt hht _ =>
    rw [hmt, hht]
    refine ⟨fun b ⟨hb, _⟩ hh => ?_, fun b hb => ?_⟩
    · rcases hb with hb | hb
      · exact ht.1 b hb hh
      · exact hb (ht.2 b (.inr hh))
    · rcases hb with ⟨-, hb⟩ | hh
      · exact hb
      · have hm := ht.2 b (.inr hh)
        exact List.count_pos_iff.mp
          ((hoth b hm (fun hm' => ht.1 b hm' hh)).1 ▸ List.count_pos_iff.mpr hm)

/-- `OtherStep.access` on an object whose heap entry the step changes. -/
theorem OtherStep.access_heap {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : OtherStep A Ψ Q hf c p s s') (x : Nat) (hx : s'.g.V.heap x ≠ s.g.V.heap x) :
    s.g.V.heap x = none ∨ OtherAccessible hf s x ∨ (DelStep A c s.g s'.g ∧ DelAccess s x) ∨
      (MarkSplit A Q s.g s'.g ∧ s.g.Reserved x) ∨ (MarkCleanup A c s.g s'.g ∧ s.g.ParkedReach x) ∨
      (PendStep A c p s.g s'.g ∧
        ∃ op ∈ s.g.pend, s'.g.pend.count op ≠ s.g.pend.count op ∧ s.g.OpReach op x) :=
  h.access x (.inl (.inl hx))

/-- `OtherStep.access` on an object the step acquires a reference to. -/
theorem OtherStep.access_acquired {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : OtherStep A Ψ Q hf c p s s') (x : Nat) (hx : 0 < p x) :
    s.g.V.heap x = none ∨ OtherAccessible hf s x ∨ (DelStep A c s.g s'.g ∧ DelAccess s x) ∨
      (MarkSplit A Q s.g s'.g ∧ s.g.Reserved x) ∨ (MarkCleanup A c s.g s'.g ∧ s.g.ParkedReach x) ∨
      (PendStep A c p s.g s'.g ∧
        ∃ op ∈ s.g.pend, s'.g.pend.count op ≠ s.g.pend.count op ∧ s.g.OpReach op x) :=
  h.access x (.inr hx)

/-- `OtherStep.notHeld` on an object whose heap entry the step changes. -/
theorem OtherStep.notHeld_heap {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : OtherStep A Ψ Q hf c p s s') (x : Nat) (o : Obj) (ho : s.g.V.heap x = some o)
    (hu : isUnshared o.1.rc = true) (hx : s'.g.V.heap x ≠ s.g.V.heap x) : s.mine x + hf x = 0 :=
  h.notHeld x o ho hu (.inl hx)

/-- **Another thread's step keeps what the call or its caller holds of an
unshared object**: its heap entry and every byte of its storage
(`OtherStep.notHeld`, keyed to `GState.Changed`). -/
theorem OtherStep.held_kept {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : OtherStep A Ψ Q hf c p s s') {x : Nat} {o : Obj} (ho : s.g.V.heap x = some o)
    (hu : isUnshared o.1.rc = true) (hm : 0 < s.mine x + hf x) :
    s'.g.V.heap x = some o ∧ Agree s.g.rd s'.g.rd x o.extent := by
  refine ⟨?_, ?_⟩
  · refine Classical.byContradiction fun hne => ?_
    have := h.notHeld x o ho hu (.inl (by rw [ho]; exact hne)); omega
  · refine Classical.byContradiction fun hne => ?_
    have := h.notHeld x o ho hu (.inr ⟨o, ho, hne⟩); omega

/-- **Another thread's step keeps what a marking reserves, bytes
included** (the frame of `OtherStep.reserved`): a step that is no split
marking's, and no failed record's cleanup unless a marking in progress
reserves the object, keeps a reserved object's heap entry, every byte of
its storage (`Agree` over its extent), and its `stale` entries. -/
theorem OtherStep.reserved_kept {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : OtherStep A Ψ Q hf c p s s') {x : Nat} (hx : s.g.Reserved x)
    (hns : ¬ MarkSplit A Q s.g s'.g)
    (hnc : ¬ MarkCleanup A c s.g s'.g ∨ ∃ r ∈ s.g.marks, r.failed = false ∧ x ∈ r.res) :
    s'.g.V.heap x = s.g.V.heap x ∧
      (∀ o, s.g.V.heap x = some o → Agree s.g.rd s'.g.rd x o.extent) ∧
      ∀ z, s'.g.L.count (.stale x z) = s.g.L.count (.stale x z) := by
  have key : ∀ (P : Prop), (P → s.g.Changed s'.g x ∨
      (∃ z, s'.g.L.count (.stale x z) ≠ s.g.L.count (.stale x z)) ∨ (x ∈ s'.g.D ∧ x ∉ s.g.D)) →
      ¬ P := fun P hP hp => by
    rcases h.reserved x hx (hP hp) with hw | ⟨hc, hn⟩
    · exact hns hw
    · rcases hnc with hnc | ⟨r, hr, hf, hxr⟩
      · exact hnc hc
      · exact hn r hr hf hxr
  refine ⟨Classical.byContradiction (key _ fun e => .inl (.inl e)),
    fun o ho => Classical.byContradiction (key _ fun e => .inl (.inr ⟨o, ho, e⟩)),
    fun z => Classical.byContradiction (key _ fun e => .inr (.inl ⟨z, e⟩))⟩

/-- **Another thread's step keeps the token partition**: it changes
neither token set (`mineTok_eq`, `hfTok_eq`) and keeps every token a
block (`tokens`). -/
theorem OtherStep.tokens_part {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState} (h : OtherStep A Ψ Q hf c p s s')
    (ht : (∀ b, s.mineTok b → ¬ s.hfTok b) ∧ ∀ b, s.mineTok b ∨ s.hfTok b → b ∈ s.g.raw ++ s.g.resv) :
    (∀ b, s'.mineTok b → ¬ s'.hfTok b) ∧
      ∀ b, s'.mineTok b ∨ s'.hfTok b → b ∈ s'.g.raw ++ s'.g.resv := by
  rw [h.mineTok_eq, h.hfTok_eq]
  exact ⟨ht.1, fun b hb => List.count_pos_iff.mp
    ((h.tokens b hb).1 ▸ List.count_pos_iff.mpr (ht.2 b hb))⟩

/-- **One thread's reach is the other threads' pooled reach.** What an
owning-edge path reaches from the references `own` of one other thread
(beside the call's and the caller's, `mine r + hf r + own r ≤ held r`),
or from a persistent object off the deletion list, is `Accessible`. -/
theorem Accessible.of_thread {hf own : Nat → Nat} {s : RunState}
    (hown : ∀ r, s.mine r + hf r + own r ≤ s.g.held r) {x : Nat}
    (h : OwnedReach s.g.V.heap s.g.L (fun _ => True)
      (fun r => 1 ≤ own r ∨ (∃ o, s.g.V.heap r = some o ∧ o.1.rc = 0) ∧ r ∉ s.g.D) x) :
    Accessible hf s x := by
  induction h with
  | @root r hr =>
    rcases hr with hr | hr
    · exact .root (.inl (by have := hown r; omega))
    · exact .root (.inr hr)
  | edge _ ho hlt hP ih => exact .edge ih ho hlt hP

/-- **One thread's reach through the references it uses is the other
threads' pooled reach through theirs**: as `Accessible.of_thread`, the
thread's references beside the markings' parked ones too. -/
theorem OtherAccessible.of_thread {hf own : Nat → Nat} {s : RunState}
    (hown : ∀ r, s.mine r + hf r + s.g.parkedHeld r + s.g.L.count (.incPending r) + own r ≤
      s.g.held r) {x : Nat}
    (h : OwnedReach s.g.V.heap s.g.L (fun _ => True)
      (fun r => 1 ≤ own r ∨ (∃ o, s.g.V.heap r = some o ∧ o.1.rc = 0) ∧ r ∉ s.g.D) x) :
    OtherAccessible hf s x := by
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
of what it retains: it is not being deleted before, still allocated
after, and still retained. -/
theorem Retained.step {g g' : GState}
    (hG : GlobalCount g.V.heap g.held g.L g.D) (hG' : GlobalCount g'.V.heap g'.held g'.L g'.D)
    (hroot : ∀ r, 1 ≤ hf r → 1 ≤ g.held r ∧ 1 ≤ g'.held r)
    (hbody : ∀ a o o', Retained hf g a → g.V.heap a = some o → g'.V.heap a = some o' → o'.2 = o.2)
    (hstale : ∀ y z, Retained hf g y → (g'.V.heap y).isSome →
      g'.L.count (.stale y z) = g.L.count (.stale y z))
    {x : Nat} (h : Retained hf g x) :
    x ∉ g.D ∧ (∃ o', g'.V.heap x = some o') ∧ Retained hf g' x := by
  induction h with
  | root hr =>
    obtain ⟨h1, h2⟩ := hroot _ hr
    exact ⟨(hG.held_live h1).1, (hG'.held_live h2).2, .root hr⟩
  | @edge y x o hy ho hlt hq ih =>
    obtain ⟨hyD, ⟨o', ho'⟩, hy'⟩ := ih
    have hb := hbody y o o' hy ho ho'
    have hs := hstale y x hy (by rw [ho']; rfl)
    refine ⟨fun hxD => ?_, ?_, .edge hy' ho' (by rw [hs, hb]; exact hlt) hq⟩
    · have := (hG.unref (.inl hxD)).2.2 y o ho; omega
    · cases hx : g'.V.heap x with
      | none =>
        have := (hG'.unref (.inr hx)).2.2 y o' ho'
        rw [hs, hb] at this; omega
      | some ox => exact ⟨ox, rfl⟩

/-- What the caller retains through stable slots survives a step that
keeps the caller's references, loses no stable slot of what it so
retains, and keeps those objects' `stale` entries: it is not being
deleted before, still allocated after, and still so retained. -/
theorem StableReach.step {g g' : GState}
    (hG : GlobalCount g.V.heap g.held g.L g.D) (hG' : GlobalCount g'.V.heap g'.held g'.L g'.D)
    (hroot : ∀ r, 1 ≤ hf r → 1 ≤ g.held r ∧ 1 ≤ g'.held r)
    (hbody : ∀ a o o', StableReach hf g a → g.logHeap a = some o → g'.logHeap a = some o' →
      ∀ z, o.2.stable.refs.count z ≤ o'.2.stable.refs.count z)
    (hstale : ∀ y z, StableReach hf g y → (g'.V.heap y).isSome →
      g'.L.count (.stale y z) = g.L.count (.stale y z))
    (hwin : ∀ y w, g.getWin y = some w → ¬ IsScalar w → 1 ≤ g.held w)
    (hwin' : ∀ y w, g'.getWin y = some w → ¬ IsScalar w → 1 ≤ g'.held w)
    {x : Nat} (h : StableReach hf g x) :
    x ∉ g.D ∧ (∃ o', g'.V.heap x = some o') ∧ StableReach hf g' x := by
  induction h with
  | root hr =>
    obtain ⟨h1, h2⟩ := hroot _ hr
    exact ⟨(hG.held_live h1).1, (hG'.held_live h2).2, .root hr⟩
  | @edge y x os hy hos hlt hq ih =>
    obtain ⟨o, ho, rfl⟩ := LeanHeap.stable_some hos
    obtain ⟨hyD, ⟨o', ho'⟩, hy'⟩ := ih
    obtain ⟨oL', hoL', -, -⟩ := GState.logHeap_some ho'
    have hb := hbody y o oL' hy ho hoL' x
    have hs := hstale y x hy (by rw [ho']; rfl)
    have hle := ObjBody.stable_count_le o.2 x
    have hle' := ObjBody.stable_count_le oL'.2 x
    obtain ⟨op, hop, -, hc⟩ := GState.logHeap_count_le ho
    obtain ⟨op', hop', -, hc'⟩ := GState.logHeap_count_le hoL'
    have hc := hc x
    have hc' := hc' x
    simp only at hlt
    refine ⟨fun hxD => ?_, ?_, .edge hy' (LeanHeap.stable_eq_some hoL') (by simp only; omega) hq⟩
    · by_cases hw : g.getWin y = some x ∧ ¬ IsScalar x
      · exact (hG.held_live (hwin y x hw.1 hw.2)).1 hxD
      · simp only [hw, ite_false, Nat.add_zero] at hc
        have := (hG.unref (.inl hxD)).2.2 y op hop; omega
    · by_cases hw : g'.getWin y = some x ∧ ¬ IsScalar x
      · exact (hG'.held_live (hwin' y x hw.1 hw.2)).2
      · simp only [hw, ite_false, Nat.add_zero] at hc'
        cases hx : g'.V.heap x with
        | none =>
          have := (hG'.unref (.inr hx)).2.2 y op' hop'
          omega
        | some ox => exact ⟨ox, rfl⟩

/-- More of the caller's references retain more. -/
theorem StableReach.mono {hf hf' : Nat → Nat} {g : GState} (hle : ∀ q, hf q ≤ hf' q) {x : Nat}
    (h : StableReach hf g x) : StableReach hf' g x :=
  h.trans_roots fun r hr => .root (Nat.le_trans hr (hle r))

/-- What the caller retains is visible to the call. -/
theorem Retained.visible {s : RunState} {x : Nat} (h : Retained hf s.g x) : Visible hf s x :=
  h.trans_roots fun _ hr => .root (.inl (by omega))

/-- What the caller retains is allocated, under the global invariant. -/
theorem Retained.isSome {g : GState} (hG : GlobalCount g.V.heap g.held g.L g.D)
    (hge : ∀ r, hf r ≤ g.held r) {x : Nat} (h : Retained hf g x) : (g.V.heap x).isSome :=
  OwnedReach.isSome hG (fun r hr => by
    obtain ⟨_, h⟩ := (hG.held_live (a := r) (by have := hge r; omega)).2
    rw [h]; rfl) h

theorem nat_le_sum_of_mem {l : List Nat} {x : Nat} (h : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · have := ih h; simp only [List.sum_cons]; omega

/-- An open get window's word, not a scalar, is parked by the window. -/
theorem GState.pendHeld_windowWord {g : GState} {x w : Nat} {b : Bool} {l : Lender}
    (hm : .refGet x w b l ∈ g.pend) (hs : ¬ IsScalar w) : 1 ≤ g.pendHeld w := by
  have := nat_le_sum_of_mem (List.mem_map_of_mem (f := fun op : PendingOp => op.parked w) hm)
  unfold GState.pendHeld
  refine Nat.le_trans ?_ this
  cases b <;> simp [PendingOp.parked, hs] <;> omega

/-- An open get window's word, not a scalar, is parked by the window. -/
theorem GState.getWin_pendHeld {g : GState} {y w : Nat} (h : g.getWin y = some w)
    (hs : ¬ IsScalar w) : 1 ≤ g.pendHeld w :=
  let ⟨_, _, hm⟩ := GState.getWin_mem h
  GState.pendHeld_windowWord hm hs

/-- What the caller retains reading open get windows as their slots is
allocated: a window's word is held by its parked reference. -/
theorem LRetained.isSome {g : GState} (hG : GlobalCount g.V.heap g.held g.L g.D)
    (hge : ∀ r, hf r ≤ g.held r) (hph : ∀ q, g.pendHeld q ≤ g.held q) {x : Nat}
    (h : LRetained hf g x) : (g.V.heap x).isSome := by
  induction h with
  | @root r hr =>
    obtain ⟨_, h⟩ := (hG.held_live (a := r) (by have := hge r; omega)).2
    rw [h]; rfl
  | @edge y x o _ ho hlt _ _ =>
    obtain ⟨op, hop, -, hc⟩ := GState.logHeap_count_le ho
    have hc := hc x
    by_cases hw : g.getWin y = some x ∧ ¬ IsScalar x
    · obtain ⟨_, h⟩ := (hG.held_live (a := x)
        (Nat.le_trans (GState.getWin_pendHeld hw.1 hw.2) (hph x))).2
      rw [h]; rfl
    · simp only [hw, ite_false, Nat.add_zero] at hc
      cases hx : g.V.heap x with
      | none => have := (hG.unref (.inr hx)).2.2 y op hop; omega
      | some _ => rfl

/-- What the caller retains reading open get windows as their slots is off
the deletion list: a window's word is held by its parked reference. -/
theorem LRetained.notD {g : GState} (hG : GlobalCount g.V.heap g.held g.L g.D)
    (hge : ∀ r, hf r ≤ g.held r) (hph : ∀ q, g.pendHeld q ≤ g.held q) {x : Nat}
    (h : LRetained hf g x) : x ∉ g.D := by
  cases h with
  | root hr => exact fun hx => by have := hG.held_deleting hx; have := hge x; omega
  | @edge y _ o _ ho hlt _ =>
    obtain ⟨op, hop, -, hc⟩ := GState.logHeap_count_le ho
    have hc := hc x
    by_cases hw : g.getWin y = some x ∧ ¬ IsScalar x
    · exact (hG.held_live (Nat.le_trans (GState.getWin_pendHeld hw.1 hw.2) (hph x))).1
    · simp only [hw, ite_false, Nat.add_zero] at hc
      exact (hG.owning_live hop (by omega)).2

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
      rcases ha with ha | ⟨⟨o', ho', h0⟩, -⟩
      · omega
      · rw [ho] at ho'; cases ho'; omega
    | edge _ hy hlt _ => have := hu _ _ hy; omega
  | edge _ hy hlt _ => have := hu _ _ hy; omega

/-- An object an assumed step may change (`GlobalExclusive`) and the
other threads reach (`Accessible`) is not one the caller retains reading
the open get windows as their slots: a window's word is shared, not
exclusive. -/
theorem GlobalExclusive.not_lretained {s : RunState} {own : Nat → Nat} {x : Nat}
    (hx : GlobalExclusive s.g.V.heap s.g.held own s.g.L x) (ha : Accessible hf s x)
    (hnw : ∀ y w, s.g.getWin y = some w → ¬ IsScalar w →
      ∃ o, s.g.V.heap w = some o ∧ isUnshared o.1.rc = false) :
    ¬ LRetained hf s.g x := by
  obtain ⟨⟨o, ho, hrc⟩, -, h1, -, -, hu⟩ := hx
  intro hr
  cases hr with
  | root hr =>
    cases ha with
    | root ha =>
      rcases ha with ha | ⟨⟨o', ho', h0⟩, -⟩
      · omega
      · rw [ho] at ho'; cases ho'; omega
    | edge _ hy hlt _ => have := hu _ _ hy; omega
  | @edge y _ oy _ hy hlt _ =>
    obtain ⟨op, hop, -, hc⟩ := GState.logHeap_count_le hy
    have hc := hc x
    have h0 := hu _ _ hop
    by_cases hw : s.g.getWin y = some x ∧ ¬ IsScalar x
    · obtain ⟨o', ho', hsh⟩ := hnw y x hw.1 hw.2
      rw [ho] at ho'; cases ho'
      simp [hrc, isUnshared] at hsh
    · simp only [hw, ite_false, Nat.add_zero] at hc; omega

/-- What the caller retains reading the open get windows as their slots
is visible to the call: a window's word is shared, off the deletion list
(held by its parked reference) and no marking's (`pendPublic`). -/
theorem LRetained.visible {Q : Nat → Prop} {s : RunState} (hd : Discipline Q hf s) {x : Nat}
    (h : LRetained hf s.g x) : Visible hf s x := by
  induction h with
  | root hr => exact .root (.inl (by omega))
  | @edge y x o _ ho hlt hP ih =>
    obtain ⟨op, hop, -, hc⟩ := GState.logHeap_count_le ho
    have hc := hc x
    by_cases hw : s.g.getWin y = some x ∧ ¬ IsScalar x
    · obtain ⟨o', ho', hsh⟩ := hd.pendWF.winWord_shared hw.1 hw.2
      have hph := GState.getWin_pendHeld hw.1 hw.2
      have hheld : 1 ≤ s.g.held x := by have := hd.committed x; omega
      have hpub := hd.pendPublic x (.root (.inl (by omega)))
      exact .root (.inr ⟨⟨o', ho', hsh, .inr hpub.1⟩, (hd.inv.1.held_live hheld).1⟩)
    · simp only [hw, ite_false, Nat.add_zero] at hc
      exact .edge ih hop (by omega) hP

/-- An object an assumed step may change (`GlobalExclusive`) is not one
being deleted, nor reached by an owning edge from one: no thread holds a
reference to an object being deleted, and nothing has an owning edge to
an exclusive object. -/
theorem GlobalExclusive.not_delAccess {s : RunState} {own : Nat → Nat} {x : Nat}
    (hx : GlobalExclusive s.g.V.heap s.g.held own s.g.L x)
    (hG : GlobalCount s.g.V.heap s.g.held s.g.L s.g.D) : ¬ DelAccess s x := by
  obtain ⟨-, -, h1, -, -, hu⟩ := hx
  intro hd
  cases hd with
  | root hr => have := hG.held_deleting hr; omega
  | edge _ hy hlt _ => have := hu _ _ hy; omega

/-- What the caller retains is off the deletion list. -/
theorem Retained.notD {g : GState} (hG : GlobalCount g.V.heap g.held g.L g.D)
    (hge : ∀ r, hf r ≤ g.held r) {x : Nat} (h : Retained hf g x) : x ∉ g.D := by
  cases h with
  | root hr => exact fun hx => by have := hG.held_deleting hx; have := hge x; omega
  | edge _ hy hlt _ => exact (hG.owning_live hy hlt).2

/-- **The caller's and the call's references floor a single-threaded
count** of a protected object the caller holds: a positive count of an
object of `Q` with `0 < hf a` is at least `mine a + hf a`. The count is
its edges and held references with the ledger (`GlobalCount`); the
edges cover the `stale` entries and attributed increments to it
(`pendingEdge`, `staleTo_add_edgeIncTo_le`), a positive count has no
skipped increment or negative correction (`ledgerWF`: an undercounted
object has no logical count), and
the pending increments are beside the committed references
(`committed`). -/
theorem Discipline.held_le_of_pos {s : RunState} (hd : Discipline Q hf s) {a : Nat} {o : Obj}
    (hq : Q a) (ho : s.g.V.heap a = some o) (hpos : 0 < o.1.rc) :
    ((s.mine a + hf a : Nat) : Int) ≤ o.1.rc := by
  have hG := hd.inv.1
  obtain ⟨S, hS, -⟩ := hd.inv.1
  have hc := hG.count_eq hS ho (hd.notDeleting a hq) (rawCount_pos hpos)
  have hl := ledgerAt_eq_counts s.g.L a
  have hst := hG.staleTo_add_edgeIncTo_le hS (fun r b hp => (hd.pendingEdge.edge_le r b hp).2.2.2) a
  have hfz : Undercounts s.g.L a → False := fun hu => by
    rcases logical_none_iff.mp (hd.ledgerWF.undercount a o ho hu) with h | h
    · omega
    · simp only [Layout.rcStickyDrop, Layout.intMin] at h; omega
  have hsk : s.g.L.count (.skippedInc a) = 0 := Nat.eq_zero_of_not_pos fun h =>
    hfz (.inl (List.count_pos_iff.mp h))
  have hrd : resetDown s.g.L a = 0 := resetDown_eq_zero fun d hx =>
    Classical.byContradiction fun hn => hfz (.inr ⟨d, by omega, hx⟩)
  have := hd.committed a
  have := Int.toNat_of_nonneg (Int.le_of_lt hpos)
  unfold acquiring at hl
  omega

/-- In the discipline, a visible object has no `stale` slot: it is off
the deletion list (`Visible.live`), so not a `stale` source. -/
theorem Discipline.noStale {s : RunState} (hd : Discipline Q hf s) {x : Nat} (hv : Visible hf s x)
    (z : Nat) : s.g.L.count (.stale x z) = 0 := by
  rcases Nat.eq_zero_or_pos (s.g.L.count (.stale x z)) with h | h
  · exact h
  · rcases hd.staleSource x z h with hD | hn
    · exact absurd hD (Visible.live hd.inv.1 hd.held_ge hv).2
    · exact absurd hv hn

/-- A list with one element erased counts it out. -/
theorem List.countP_eraseIdx_add {α : Type} (p : α → Bool) :
    ∀ (l : List α) (i : Nat) {a : α}, l[i]? = some a →
      (l.eraseIdx i).countP p + (if p a then 1 else 0) = l.countP p
  | [], _, _, h => by simp at h
  | b :: t, 0, a, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h
    simp only [List.eraseIdx_cons_zero, List.countP_cons]
  | b :: t, i + 1, a, h => by
    simp only [List.getElem?_cons_succ] at h
    simp only [List.eraseIdx_cons_succ, List.countP_cons]
    have := List.countP_eraseIdx_add p t i h; omega

/-- A step keeping the other threads' records erases only one of the call's. -/
theorem OwnWalk.erased_byCall {Q : Nat → Prop} {c p : Nat → Nat} {s s' : RunState}
    (hw : OwnWalk A Q hf c p s s') {i : Nat} {r : Marking} (hi : s.g.marks[i]? = some r)
    (hmk : s'.g.marks = s.g.marks.eraseIdx i) : r.byCall = true := by
  cases hb : r.byCall
  · have h1 := List.countP_eraseIdx_add (fun r : Marking => !r.byCall) s.g.marks i hi
    have h2 := congrArg List.length hw.others
    rw [hmk, ← List.countP_eq_length_filter, ← List.countP_eq_length_filter] at h2
    simp only [hb, Bool.not_false, ↓reduceIte] at h1; omega
  · rfl

/-- The call's own marking parks no reference of the other threads'. -/
theorem OwnWalk.markHeld {Q : Nat → Prop} {c p : Nat → Nat} {s s' : RunState}
    (hw : OwnWalk A Q hf c p s s') (q : Nat) : s'.g.markHeld q = s.g.markHeld q := by
  rw [GState.markHeld_eq_filter (fun r hr hb => (hw.calls r (List.mem_append_right _ hr) hb).1),
    GState.markHeld_eq_filter (fun r hr hb => (hw.calls r (List.mem_append_left _ hr) hb).1),
    hw.others]

/-- The call's own step keeps what the markings park of the other threads' references. -/
theorem OwnStepM.markHeld_eq {Qm : Nat → Prop} {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : OwnStepM A Ψ Q Qm hf c p s s') (hinv : s.g.Inv) (q : Nat) : s'.g.markHeld q = s.g.markHeld q :=
  (h.facts_or hinv).elim (fun hF => by unfold GState.markHeld; rw [hF.marks]) fun hw => hw.markHeld q

/-- What a step of the call's own marking reaches, by owning edges from roots it keeps,
it reached before it: its count writes keep every edge and `stale` entry. -/
theorem OwnWalk.reach_roots {Q : Nat → Prop} {c p : Nat → Nat} {s s' : RunState}
    (hw : OwnWalk A Q hf c p s s') {P roots roots' : Nat → Prop} (hr : ∀ r, roots' r → roots r) {z : Nat}
    (hz : OwnedReach s'.g.V.heap s'.g.L P roots' z) : OwnedReach s.g.V.heap s.g.L P roots z :=
  (hw.step.reach_back hz).trans_roots fun r h => .root (hr r h)

theorem OwnWalk.persistent_root {Q : Nat → Prop} {c p : Nat → Nat} {s s' : RunState}
    (hw : OwnWalk A Q hf c p s s') {r : Nat}
    (h : (∃ o, s'.g.V.heap r = some o ∧ o.1.rc = 0) ∧ r ∉ s'.g.D) :
    (∃ o, s.g.V.heap r = some o ∧ o.1.rc = 0) ∧ r ∉ s.g.D :=
  let ⟨⟨o', ho', h0⟩, hrD⟩ := h
  ⟨⟨o', hw.step.persistent_back ho' h0, h0⟩, by rw [← hw.step.kept.1]; exact hrD⟩

/-- Reachability allocated from allocated roots, under the global invariant. -/
theorem OwnWalk.held_isSome {s : RunState} (hinv : s.g.Inv) {r : Nat} (h : 0 < s.g.held r) :
    (s.g.V.heap r).isSome := by
  cases e : s.g.V.heap r with
  | none => have := (hinv.1.unref (.inr e)).1; omega
  | some _ => rfl

theorem OwnWalk.otherAccessible_back {Q : Nat → Prop} {c p : Nat → Nat} {s s' : RunState}
    (hw : OwnWalk A Q hf c p s s') (hinv : s.g.Inv) {z : Nat} (hz : OtherAccessible hf s' z) :
    (s.g.V.heap z).isSome ∧ OtherAccessible hf s z := by
  have h : OtherAccessible hf s z := hw.reach_roots (fun r hr => by
    rcases hr with hr | hr
    · left; simp only [GState.parkedHeld] at hr ⊢
      rw [hw.mine, hw.step.held, hw.markHeld, GState.pendHeld_of_eq hw.pend,
        hw.step.incPending_eq] at hr; exact hr
    · exact .inr (hw.persistent_root hr)) hz
  refine ⟨OwnedReach.isSome hinv.1 (fun r hr => ?_) h, h⟩
  rcases hr with hr | ⟨⟨o, ho, -⟩, -⟩
  · exact OwnWalk.held_isSome hinv (by omega)
  · rw [ho]; rfl

theorem OwnWalk.accessible_back {Q : Nat → Prop} {c p : Nat → Nat} {s s' : RunState}
    (hw : OwnWalk A Q hf c p s s') (hinv : s.g.Inv) {z : Nat} (hz : Accessible hf s' z) :
    (s.g.V.heap z).isSome ∧ Accessible hf s z := by
  have h : Accessible hf s z := hw.reach_roots (fun r hr => by
    rcases hr with hr | hr
    · left; rw [hw.mine, hw.step.held] at hr; exact hr
    · exact .inr (hw.persistent_root hr)) hz
  refine ⟨OwnedReach.isSome hinv.1 (fun r hr => ?_) h, h⟩
  rcases hr with hr | ⟨⟨o, ho, -⟩, -⟩
  · exact OwnWalk.held_isSome hinv (by omega)
  · rw [ho]; rfl

theorem OwnWalk.delAccess_back {Q : Nat → Prop} {c p : Nat → Nat} {s s' : RunState}
    (hw : OwnWalk A Q hf c p s s') (hinv : s.g.Inv) {z : Nat} (hz : DelAccess s' z) :
    (s.g.V.heap z).isSome ∧ DelAccess s z := by
  have h : DelAccess s z := hw.reach_roots (fun r hr => by
    show r ∈ s.g.D; rw [← hw.step.kept.1]; exact hr) hz
  refine ⟨OwnedReach.isSome hinv.1 (fun r hr => ?_) h, h⟩
  obtain ⟨o, ho⟩ := hinv.1.deleting_live hr
  rw [ho]; rfl

theorem OwnWalk.callAccessible_back {Q : Nat → Prop} {c p : Nat → Nat} {s s' : RunState}
    (hw : OwnWalk A Q hf c p s s') {x : Nat} (hx : CallAccessible hf s' x) : CallAccessible hf s x :=
  hw.reach_roots (fun r hr => by
    rcases hr with hr | hr
    · left; rw [hw.mine] at hr; exact hr
    · exact .inr (hw.persistent_root hr)) hx

theorem OwnedReach.mono_P {H : LeanHeap} {L : List InFlight} {P P' roots roots' : Nat → Prop}
    (hP : ∀ x, P x → P' x) (hr : ∀ x, roots x → roots' x) {x : Nat}
    (h : OwnedReach H L P roots x) : OwnedReach H L P' roots' x := by
  induction h with
  | root h => exact .root (hr _ h)
  | edge _ ho hlt hp ih => exact .edge ih ho hlt (hP _ hp)

/-- What the call's own marking reserves the call sees: reached from its parked
references, which are its own. -/
theorem Discipline.callReserved_visible {Q : Nat → Prop} {s : RunState} (hd : Discipline Q hf s)
    {r : Marking} (hr : r ∈ s.g.marks) (hb : r.byCall = true) {x : Nat} (hx : x ∈ r.res) :
    Visible hf s x := by
  have hle : ∀ q, r.parked q ≤ s.mine q + hf q := fun q => by
    have := hd.callParked q
    rw [GState.callParked_eq_filter] at this
    have hfl := (hd.callMark r hr hb).1
    have hm : r ∈ s.g.marks.filter (·.byCall) := List.mem_filter.mpr ⟨hr, hb⟩
    have := nat_le_sum_of_mem (List.mem_map_of_mem (f := fun r : Marking =>
      if !r.failed then r.parked q else 0) hm)
    simp only [hfl, Bool.not_false, ↓reduceIte] at this; omega
  exact ((hd.callMark r hr hb).2 x hx).mono_P (fun _ _ => trivial)
    (fun q hq => .inl (by have := hle q; omega))

/-- **A step of the call's own marking makes nothing visible that was not**: it
writes counts of what it marks (marked, so no shared root) and keeps every edge, and
its finish publishes what the call's record reserves, which the call saw through its
parked references (`Discipline.callMark`). -/
theorem OwnWalk.visible_back {Q Q₁ : Nat → Prop} {c p : Nat → Nat} {s s' : RunState}
    (hw : OwnWalk A Q hf c p s s') (hd : Discipline Q₁ hf s) {x : Nat} (hx : Visible hf s' x) :
    (s.g.V.heap x).isSome ∧ Visible hf s x := by
  have hG := hd.inv.1
  suffices h : Visible hf s x from ⟨(Visible.live hG hd.held_ge h).1, h⟩
  have hD := hw.step.kept.1
  rcases hw.step.marked with ⟨N, hW, hNm, hmm⟩ | ⟨i, r, hi, hfl, -, -, hV, -, hL, hmk⟩
  · induction hx with
    | @root a hr =>
      rcases hr with hr | ⟨⟨o', ho', hsh, h0⟩, haD⟩
      · rw [hw.mine] at hr; exact .root (.inl hr)
      · rw [hD] at haD
        rcases h0 with h0 | h0
        · exact .root (.inr ⟨⟨o', hw.step.persistent_back ho' h0, hsh, .inl h0⟩, haD⟩)
        · by_cases haN : a ∈ N
          · exact absurd (hNm a haN) h0
          · rw [hW.heap_eq haN] at ho'
            exact .root (.inr ⟨⟨o', ho', hsh, .inr fun hm => h0 (hmm a hm)⟩, haD⟩)
    | @edge y z o' _ ho' hlt _ ih =>
      obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp (Visible.live hG hd.held_ge ih).1
      have hb := hW.body ho ho'
      have hst := hW.ledger.1.stale (H' := s'.g.V.heap) (y := y) (by rw [ho']; rfl) z
      exact .edge ih ho (by rw [← hst, ← hb]; exact hlt) trivial
  · have hbc := hw.erased_byCall hi hmk
    have hL' : s'.g.L = s.g.L := hL
    induction hx with
    | @root a hr =>
      rcases hr with hr | ⟨⟨o', ho', hsh, h0⟩, haD⟩
      · rw [hw.mine] at hr; exact .root (.inl hr)
      · rw [hD] at haD; rw [hV] at ho'
        by_cases hm : s.g.Marked a
        · rcases h0 with h0 | h0
          · exact .root (.inr ⟨⟨o', ho', hsh, .inl h0⟩, haD⟩)
          rcases Marking.mem_done_eraseIdx hi hm with hm' | hm'
          · exact absurd (by unfold GState.Marked; rw [hmk]; exact hm') h0
          · exact hd.callReserved_visible (List.mem_of_getElem? hi) hbc
              (hd.marked r (List.mem_of_getElem? hi) hfl a hm')
        · exact .root (.inr ⟨⟨o', ho', hsh, .inr hm⟩, haD⟩)
    | @edge y z o' _ ho' hlt _ ih =>
      rw [hV] at ho'; rw [hL'] at hlt
      exact .edge ih ho' hlt trivial
/-- In the discipline, what the drop of a reference the call holds can
exhaust, on a heap with the state's bodies (the state's, or one after
increments), is visible: each such object other than the root is
referred to by one the drop can exhaust, visible, so with no `stale`
slot (`Discipline.noStale`): the edge is owning. -/
theorem Discipline.visible_of_exhausts {Q : Nat → Prop} {hf : Nat → Nat} {s : RunState}
    (hd : Discipline Q hf s) {a : Nat} (ha : 1 ≤ s.mine a) {H : LeanHeap}
    (hH : ∀ b ob, H b = some ob → ∃ ob', s.g.V.heap b = some ob' ∧ ob'.2 = ob.2) {c : Nat}
    (h : DropExhausts H a c) : Visible hf s c := by
  induction h with
  | @mk c o n R _ hn _ _ hle ih =>
    by_cases e : c = a
    · subst e; exact .root (.inl (by omega))
    · simp only [e, ite_false, Nat.add_zero] at hle
      have hpos : 0 < n := by rcases rcKind_logical_iff.mp hn with h | h <;> omega
      obtain ⟨b, hb, ob, hob, hm⟩ := edgesFrom_pos (show 0 < edgesFrom H R c by omega)
      have hv := ih b hb
      obtain ⟨ob', hob', he⟩ := hH b ob hob
      refine .edge hv hob' ?_ trivial
      rw [hd.noStale hv, he]; exact List.count_pos_iff.mpr hm

/-- In the discipline, no ledger entry is from a visible object (it is
off the deletion list, so not a `stale` source). -/
theorem Discipline.noSrc_of_visible {Q : Nat → Prop} {hf : Nat → Nat} {s : RunState}
    (hd : Discipline Q hf s) {c : Nat} (hv : Visible hf s c) : ∀ x ∈ s.g.L, x.src ≠ some c := by
  intro x hx e
  cases x with
  | stale y z =>
    simp only [InFlight.src, Option.some.injEq] at e; subst e
    rcases hd.staleSource y z (List.count_pos_iff.mpr hx) with h | h
    · exact (Visible.live hd.inv.1 hd.held_ge hv).2 h
    · exact h hv
  | _ => simp [InFlight.src] at e

/-- An acquisition in flight of `a` is one of the ledger's pending ones'
records: with a pending acquisition of `a`, some operation in flight
acquires `a`. -/
theorem GState.PendingWF.acquire_of_pending {g : GState} (h : g.PendingWF) {a : Nat}
    (hp : 0 < g.L.count (.incPending a)) : ∃ n l, PendingOp.acquire a n l ∈ g.pend := by
  rw [h.ledger a] at hp
  unfold GState.pendAcq at hp
  generalize g.pend = l at hp ⊢
  induction l with
  | nil => simp at hp
  | cons op l ih =>
    simp only [List.map_cons, List.sum_cons] at hp
    cases op with
    | acquire b m lb =>
      by_cases e : a = b
      · subst e; exact ⟨m, lb, List.mem_cons_self⟩
      · simp only [PendingOp.acquires, e, ite_false, Nat.zero_add] at hp
        obtain ⟨n', l', hl'⟩ := ih hp
        exact ⟨n', l', List.mem_cons_of_mem _ hl'⟩
    | writer _ | refGet _ _ _ =>
      simp only [PendingOp.acquires, Nat.zero_add] at hp
      obtain ⟨n', l', hl'⟩ := ih hp
      exact ⟨n', l', List.mem_cons_of_mem _ hl'⟩

/-- The `stale` entries and attributed pending increments to `c` from an
object a drop of the call can exhaust are none: it is visible, so no
`stale` source (`Discipline.noSrc_of_visible`), and no attributed
increment's edge is from a visible object (`Discipline.pendingEdge`). -/
theorem Discipline.noLedger_of_exhausts {s : RunState} (hd : Discipline Q hf s) {a : Nat}
    (ha : 1 ≤ s.mine a) {y : Nat} (hy : DropExhausts s.g.V.heap a y) (c : Nat) :
    s.g.L.count (.stale y c) = 0 ∧ s.g.L.count (.edgeInc y c) = 0 := by
  have hv := hd.visible_of_exhausts ha (fun _ ob h => ⟨ob, h, rfl⟩) hy
  refine ⟨hd.noStale hv c, Nat.eq_zero_of_not_pos fun hp => (hd.pendingEdge.edge_le y c hp).2.2.1 hv⟩

/-- **No object a drop can exhaust is undercounted**, in the discipline: it has
a tracked count (`DropExhausts.tracked`), and no undercounted object does
(`Discipline.ledgerWF`), so the ledger records no skipped acquisition of it and
no reset lowering its count. -/
theorem Discipline.noUndercount_of_exhausts {s : RunState} (hd : Discipline Q hf s) {a y : Nat}
    (hy : DropExhausts s.g.V.heap a y) :
    s.g.L.count (.skippedInc y) = 0 ∧ resetDown s.g.L y = 0 := by
  obtain ⟨o, ho⟩ : ∃ o, s.g.V.heap y = some o := by cases hy with | mk _ ho => exact ⟨_, ho⟩
  have hn : ¬ Undercounts s.g.L y := fun hu => by
    have := hy.tracked ho; rw [hd.ledgerWF.undercount y o ho hu] at this; cases this
  exact ⟨List.count_eq_zero.mpr fun hx => hn (.inl hx),
    resetDown_eq_zero fun d hx => Classical.byContradiction fun h => hn (.inr ⟨d, by omega, hx⟩)⟩

/-- **A parked object is not what the call's drop can exhaust**, in the
discipline, off the deletion list: its parked reference is beside the call's
references and the drop's own (`Discipline.committed`), and no object the drop
can exhaust is undercounted (`Discipline.noUndercount_of_exhausts`). -/
theorem Discipline.parked_not_exhausts {s : RunState} (hd : Discipline Q hf s) {a : Nat}
    (ha : 1 ≤ s.mine a)
    {y : Nat} (hpk : 1 ≤ s.g.pendHeld y) (hyD : y ∉ s.g.D) : ¬ DropExhausts s.g.V.heap a y := by
  have hpe : ∀ r b, 0 < s.g.L.count (.edgeInc r b) → ∃ o, s.g.V.heap r = some o ∧
      s.g.L.count (.stale r b) + s.g.L.count (.edgeInc r b) ≤ o.2.refs.count b :=
    fun r b hp => (hd.pendingEdge.edge_le r b hp).2.2.2
  intro hE
  obtain ⟨h1, h2⟩ := hd.noUndercount_of_exhausts hE
  have hc := hd.committed y
  refine hd.inv.1.not_exhausts hpe hyD
    (fun y hy => hd.noLedger_of_exhausts ha hy _) (Nat.zero_le 1) (fun h => absurd h (by omega))
    ?_ hE
  rw [h1, h2]
  split
  · next e => subst e; omega
  · omega

/-- **A lender's objects are not what the call's drop can exhaust**, in
the discipline (no object the drop can exhaust is undercounted,
`Discipline.noUndercount_of_exhausts`): a chain's root is parked for the operation,
so held beyond the call's references, its pending acquisitions and the
drop's own (`Discipline.committed`); each next object of the chain has
an owning edge from the one before, which the drop does not exhaust
(`GlobalCount.not_exhausts`); a persistent object has no tracked count. -/
theorem Discipline.lender_not_exhausts {s : RunState} (hd : Discipline Q hf s) {a : Nat}
    (ha : 1 ≤ s.mine a)
    {op : PendingOp} (hop : op ∈ s.g.pend) {y : Nat} (hy : y ∈ op.nodes) :
    ¬ DropExhausts s.g.V.heap a y := by
  have hG := hd.inv.1
  have hpe : ∀ r b, 0 < s.g.L.count (.edgeInc r b) → ∃ o, s.g.V.heap r = some o ∧
      s.g.L.count (.stale r b) + s.g.L.count (.edgeInc r b) ≤ o.2.refs.count b :=
    fun r b hp => (hd.pendingEdge.edge_le r b hp).2.2.2
  rcases (hd.pendWF.lender op hop).lender_or with ⟨t, l, hl, hnl, hpkl⟩ | ⟨w, rfl⟩
  rotate_left
  · exact hd.parked_not_exhausts ha (GState.pendHeld_writerNode hop hy)
      ((hd.pendWF.lender _ hop) y hy).1
  rw [hnl] at hy
  · obtain ⟨⟨-, hD, hch, -⟩, hroot⟩ := hl.chain (List.ne_nil_of_mem hy)
    refine chain_forall (P := fun y => ¬ DropExhausts s.g.V.heap a y) (fun (h0 : 0 < l.nodes.length) hE => ?_)
      (fun k (hk : k + 1 < l.nodes.length) hnot hE => ?_) y hy
    · rcases hroot with hpk | hper
      · obtain ⟨h1, h2⟩ := hd.noUndercount_of_exhausts hE
        have hpk : 1 ≤ s.g.pendHeld l.nodes[0] := by
          have := PendingOp.parked_le_pendHeld hop l.nodes[0]
          have := hpkl l.nodes[0]
          rw [hpk h0] at this; omega
        have hc := hd.committed l.nodes[0]
        refine hG.not_exhausts hpe (hD _ (List.getElem_mem h0))
          (fun y hy => hd.noLedger_of_exhausts ha hy _) (Nat.zero_le 1) (fun h => absurd h (by omega))
          ?_ hE
        rw [h1, h2]
        split
        · next e => subst e; omega
        · omega
      · obtain ⟨o, ho, h0'⟩ := hper h0
        have := hE.tracked ho
        rw [h0'] at this; exact absurd this (by decide)
    · obtain ⟨h1, h2⟩ := hd.noUndercount_of_exhausts hE
      obtain ⟨o, ho, hlt⟩ := hch k l.nodes[k] l.nodes[k + 1] (by simp) (by simp)
      have hc := hd.committed l.nodes[k + 1]
      refine hG.not_exhausts hpe (hD _ (List.getElem_mem hk))
        (fun y hy => hd.noLedger_of_exhausts ha hy _) (Nat.le_refl 1)
        (fun _ => ⟨l.nodes[k], o, hnot, ho, hlt⟩) ?_ hE
      rw [h1, h2]
      split
      · next e => subst e; omega
      · omega

/-- **No entry without a source but a zero reset is about what the call's
drop can exhaust**, in the discipline, none of those objects having a
skipped acquisition or an undercounting reset
(`Discipline.noUndercount_of_exhausts`): a positive
entry leaves the count above what the drop removes (`Discipline.committed`
keeps the threads' other references above the call's and the pending
acquisitions), a pending acquisition has a lender (`Discipline.pendWF`)
the drop does not exhaust: a parked reference to the object itself, or an
owning edge from a lender's object (`Discipline.lender_not_exhausts`), and
an attributed increment (`edgeInc`) has an owning edge from its writer's
destination or copy's source (`PendingEdgesWF.edgeLender`), both parked
(`Discipline.parked_not_exhausts`). A zero reset is none either
(`Discipline.ledgerWF`'s `resetNonzero`): `Discipline.src_of_exhausts`. -/
theorem Discipline.noSrcless_of_exhausts {s : RunState} (hd : Discipline Q hf s) {a : Nat}
    (ha : 1 ≤ s.mine a)
    {c : Nat} (hc : DropExhausts s.g.V.heap a c) :
    ∀ x ∈ s.g.L, x.target = c → x.src.isSome ∨ x = .reset c 0 := by
  have hG := hd.inv.1
  have hpe : ∀ r b, 0 < s.g.L.count (.edgeInc r b) → ∃ o, s.g.V.heap r = some o ∧
      s.g.L.count (.stale r b) + s.g.L.count (.edgeInc r b) ≤ o.2.refs.count b :=
    fun r b hp => (hd.pendingEdge.edge_le r b hp).2.2.2
  have hcD : c ∉ s.g.D := (Visible.live hd.inv.1 hd.held_ge
    (hd.visible_of_exhausts ha (fun _ ob h => ⟨ob, h, rfl⟩) hc)).2
  have hno := fun y (hy : DropExhausts s.g.V.heap a y) => hd.noLedger_of_exhausts ha hy c
  obtain ⟨h1, h2⟩ := hd.noUndercount_of_exhausts hc
  have hcm := hd.committed c
  have hma : (if c = a then 1 else 0) ≤ s.mine c := by
    split
    · next e => subst e; exact ha
    · omega
  intro x hx ht
  have hpos : ∀ n, 0 < n → n ≤ s.g.L.count (.decPending c) + s.g.L.count (.skippedDrop c) +
      s.g.L.count (.ghost c) + resetUp s.g.L c → False := fun n hn hle =>
    hG.not_exhausts hpe hcD hno (Nat.zero_le 1) (fun h => absurd h (by omega))
      (by rw [h1, h2]; omega) hc
  cases x with
  | stale y b => exact .inl rfl
  | edgeInc r b =>
    simp only [InFlight.target] at ht; subst b
    exfalso
    obtain ⟨w, hw, y, hy, o, ho, hlt⟩ := hd.pendingEdge.edgeLender (List.count_pos_iff.mpr hx)
    have hny : ¬ DropExhausts s.g.V.heap a y := by
      rcases hy with rfl | hcp
      · exact hd.parked_not_exhausts ha (GState.pendHeld_dst hw) (hd.pendingEdge.wf w hw).notD
      · have hn : y ∈ w.nodes := by unfold EdgeWriter.nodes; rw [hcp]; exact List.mem_singleton_self _
        exact hd.lender_not_exhausts ha (op := .writer w) (GState.writer_mem hw) hn
    exact hG.not_exhausts hpe hcD hno (Nat.le_refl 1) (fun _ => ⟨y, o, hny, ho, hlt⟩)
      (by rw [h1, h2]; omega) hc
  | skippedInc b =>
    simp only [InFlight.target] at ht; subst b
    exact absurd (List.count_pos_iff.mpr hx) (by omega)
  | decPending b =>
    simp only [InFlight.target] at ht; subst b
    exact (hpos 1 (by omega) (by have := List.count_pos_iff.mpr hx; omega)).elim
  | skippedDrop b =>
    simp only [InFlight.target] at ht; subst b
    exact (hpos 1 (by omega) (by have := List.count_pos_iff.mpr hx; omega)).elim
  | ghost b =>
    simp only [InFlight.target] at ht; subst b
    exact (hpos 1 (by omega) (by have := List.count_pos_iff.mpr hx; omega)).elim
  | reset b d =>
    simp only [InFlight.target] at ht; subst b
    by_cases hd0 : 0 < d
    · exact (hpos d.toNat (by omega) (by have := resetUp_ge_of_mem hx; omega)).elim
    · have := resetDown_ge_of_mem hx
      exact .inr (by congr 1; omega)
  | incPending b =>
    simp only [InFlight.target] at ht; subst b
    obtain ⟨n, l, hl⟩ := hd.pendWF.acquire_of_pending (List.count_pos_iff.mpr hx)
    have hok := (hd.pendWF.lender _ hl).2.1
    exfalso
    cases l with
    | parked q =>
      have e : q = c := hok
      subst e
      have := PendingOp.parked_le_pendHeld hl q
      simp only [PendingOp.parked, Lender.parkedAt, ite_true] at this
      exact hG.not_exhausts hpe hcD hno (Nat.zero_le 1) (fun h => absurd h (by omega))
        (by rw [h1, h2]; omega) hc
    | slot chain =>
      obtain ⟨-, -, -, src, hlast, o, ho, hlt'⟩ := hok
      have hsrc : src ∈ (PendingOp.acquire c n (.slot chain)).nodes := List.mem_of_getLast? hlast
      exact hG.not_exhausts hpe hcD hno (Nat.le_refl 1)
        (fun _ => ⟨src, o, hd.lender_not_exhausts ha hl hsrc, ho, hlt'⟩)
        (by rw [h1, h2]; omega) hc
    | persistent chain =>
      obtain ⟨⟨-, -, -, src, hlast, o, ho, hlt'⟩, -⟩ := hok
      have hsrc : src ∈ (PendingOp.acquire c n (.persistent chain)).nodes := List.mem_of_getLast? hlast
      exact hG.not_exhausts hpe hcD hno (Nat.le_refl 1)
        (fun _ => ⟨src, o, hd.lender_not_exhausts ha hl hsrc, ho, hlt'⟩)
        (by rw [h1, h2]; omega) hc


/-- **Every entry about what the call's drop can exhaust has a source**, in the
discipline: `Discipline.noSrcless_of_exhausts`, no `reset` having weight 0
(`Discipline.ledgerWF`). This is `DropLedgerOK`'s source half. -/
theorem Discipline.src_of_exhausts {s : RunState} (hd : Discipline Q hf s) {a : Nat}
    (ha : 1 ≤ s.mine a) {c : Nat} (hc : DropExhausts s.g.V.heap a c) :
    ∀ x ∈ s.g.L, x.target = c → x.src.isSome := fun x hx ht =>
  (hd.noSrcless_of_exhausts ha hc x hx ht).resolve_right fun e => by
    subst e; exact hd.ledgerWF.resetNonzero c 0 hx rfl

/-- **The call's own steps make nothing old visible that was not.** What
is visible after an `OwnStep` from a state of the discipline was
visible before it, or is fresh (a copy's result), holding only
references to what was visible before it: the call's references after
the step are its references before it, or ones it produced, to what it
reached (`OwnStep`'s access clause) or to a fresh object, whose
references are its source's (`Prim.fresh_refs`), a reference the call
consumed, whose edges are owning (it is visible, so no `stale` source);
no primitive shares an object (`Prim.noNewShared`); and an old object
keeps its body and its `stale` entries. -/
theorem OwnStepM.visible_back {Qm : Nat → Prop} {Q₀ : Nat → Prop} {c p : Nat → Nat} {s s' : RunState}
    (h : OwnStepM A Ψ Q₀ Qm hf c p s s')
    (hd : Discipline Q hf s) {x : Nat} (hx : Visible hf s' x) :
    ((s.g.V.heap x).isSome ∧ Visible hf s x) ∨
      (s.g.V.heap x = none ∧ ∃ o', s'.g.V.heap x = some o' ∧
        ∀ z, 0 < o'.2.refs.count z → (s.g.V.heap z).isSome ∧ Visible hf s z) := by
  rcases h.facts_or hd.inv with hF | hw
  rotate_left
  · exact .inl (hw.visible_back hd hx)
  have hcm := hF.consumed
  have hm := hF.mine
  have hca := hF.access
  have hG := hd.inv.1
  have hfresh : ∀ r o', s.g.V.heap r = none → s'.g.V.heap r = some o' →
      ∀ z, 0 < o'.2.refs.count z → (s.g.V.heap z).isSome ∧ Visible hf s z := by
    intro r o' hr hr' z hz
    rcases hF.freshRefs r o' hr hr' z hz with hcz | ⟨a, oa, hca0, ha, hza⟩
    · have hvz : Visible hf s z := .root (.inl (by have := hcm z; omega))
      exact ⟨(Visible.live hG hd.held_ge hvz).1, hvz⟩
    have hva : Visible hf s a := .root (.inl (by have := hcm a; omega))
    have h0 := hd.noStale hva z
    have hlt : s.g.L.count (.stale a z) < oa.2.refs.count z := by omega
    exact ⟨(hG.owning_live ha hlt).1, .edge hva ha hlt trivial⟩
  induction hx with
  | @root r hr =>
    rcases hr with hr | ⟨⟨o', ho', hsh⟩, hrD⟩
    · rw [hm] at hr; dsimp only at hr
      by_cases hp0 : p r = 0
      · have hv : Visible hf s r := .root (.inl (by omega))
        exact .inl ⟨(Visible.live hG hd.held_ge hv).1, hv⟩
      · rcases hca r (.inr (by omega)) with h0 | hca'
        · obtain ⟨-, o', ho'⟩ := hF.inv.1.held_live (a := r) (by
            rw [hF.held]; dsimp only; have := hcm r; have := hd.held_ge r; omega)
          exact .inr ⟨h0, o', ho', hfresh r o' h0 ho'⟩
        · have hv := hca'.visible
          exact .inl ⟨(Visible.live hG hd.held_ge hv).1, hv⟩
    · obtain ⟨hsh, hmk'⟩ := hsh
      obtain ⟨o, ho, hsh0⟩ := hF.noNewShared r o' ho' hsh
      have hrD' : r ∉ s.g.D := by rw [← hF.D]; exact hrD
      refine .inl ⟨by rw [ho]; rfl, .root (.inr ⟨⟨o, ho, hsh0, ?_⟩, hrD'⟩)⟩
      by_cases hmr : s.g.Marked r
      · rcases hmk' with h0 | hn
        · by_cases e : s'.g.V.heap r = s.g.V.heap r
          · rw [e, ho] at ho'; cases ho'; exact .inl h0
          · rcases hca r (.inl e) with h1 | h1
            · rw [ho] at h1; cases h1
            · exact absurd h1 ((hd.markedHidden r hmr).1 (hF.idle.not_callReserved r))
        · exact absurd (GState.marked_of_eq hF.marks hmr) hn
      · exact .inr hmr
  | @edge y z o' _ ho' hlt _ ih =>
    rcases ih with ⟨hy, hv⟩ | ⟨-, oy', hoy', hch⟩
    · cases ho : s.g.V.heap y with
      | none => rw [ho] at hy; cases hy
      | some o =>
        rcases (hF.edge_back ho ho' hlt).imp_right (Or.elim · And.left And.left) with hlt' | hcz
        · exact .inl ⟨(hG.owning_live ho hlt').1, .edge hv ho hlt' trivial⟩
        · have hvz : Visible hf s z := .root (.inl (by have := hcm z; omega))
          exact .inl ⟨(Visible.live hG hd.held_ge hvz).1, hvz⟩
    · rw [hoy'] at ho'; cases ho'
      exact .inl (hch z (by omega))

/-- An object marked after another thread's step at a persistent count
is as it was: the step changed no object a marking reserves but by
marking it, and a marking writes no persistent count. -/
theorem OtherStep.marked_unchanged {c p : Nat → Nat} {s s' : RunState} (h : OtherStep A Ψ Q hf c p s s')
    (hd : Discipline Q hf s) {r : Nat} {o' : Obj} (hm : s'.g.Marked r) (ho' : s'.g.V.heap r = some o')
    (h0 : o'.1.rc = 0) : s.g.V.heap r = some o' := by
  rcases h.step.marks_or with ⟨D, hmk⟩ | hw | hc
  · have hmr := (GState.marked_unmark hmk hm).1
    by_cases e : s'.g.V.heap r = s.g.V.heap r
    · rw [← e]; exact ho'
    obtain ⟨o, ho, -⟩ := hd.markedShared r hmr
    rcases h.access_heap r e with h0' | ha | ⟨hdl, -⟩ | ⟨hw, -⟩ | ⟨hc, -⟩ | ⟨-, op, hop, -, hx⟩
    · rw [ho] at h0'; cases h0'
    · exact absurd ha (hd.markedHidden r hmr).2.2.2
    · exact hdl.persistent_back ho' h0
    · exact hw.persistent_back ho' h0
    · exact hc.persistent_back ho' h0
    · exact absurd hmr (hd.pendPublic r (GState.OpReach.pendReach hop hx)).1
  · exact hw.1.persistent_back ho' h0
  · exact hc.persistent_back ho' h0

/-- **Other threads' steps make nothing old visible that was not, beyond
what they mark.** What is visible after an `OtherStep` from a state of
the discipline is allocated before it, and was visible before it or is
marked by it (`EnvStep.shares`; a marked object has no `stale` slot),
or is fresh and shared:
the call's references are kept; an object shared after the step was
shared before it, is marked, or is fresh; a marked object's children are marked or
shared already; an old object the call sees keeps its `stale` entries
(another thread changes them only on a source the call does not see,
`OtherStep.staleRule`), and gains an owning edge only by a slot write, into a shared object to a shared one
(the publication rule), or into an unshared visible one to a visible
one (`OtherStep`'s rule). A fresh object visible after it is shared (an
assumed step's compacted region): the call holds no reference to it, no
old object gains an owning edge to it from a visible one, and a shared
fresh object's references are to shared objects off the deletion list,
fresh ones or old ones visible before it or marked. -/
theorem OtherStep.visible_back {c p : Nat → Nat} {s s' : RunState} (h : OtherStep A Ψ Q hf c p s s')
    (hd : Discipline Q hf s) : ∃ M : List Nat, (∀ m ∈ M, ∀ x, s.g.L.count (.stale m x) = 0) ∧
      (∀ x, Visible hf s' x → ((s.g.V.heap x).isSome ∧ (Visible hf s x ∨ x ∈ M)) ∨
        (s.g.V.heap x = none ∧ ∃ o', s'.g.V.heap x = some o' ∧ isUnshared o'.1.rc = false)) ∧
      (∀ m ∈ M, ∀ o, s.g.V.heap m = some o → ObjAt A s.g.rd m o) ∧
      (∀ m ∈ M, ∀ x, (s'.g.V.heap m).isSome → s'.g.L.count (.stale m x) = s.g.L.count (.stale m x)) ∧
      (∀ m ∈ M, ¬ s'.g.Reserved m) ∧ ∀ m ∈ M, s'.g.V.heap m ≠ s.g.V.heap m ∨ s.g.Reserved m := by
  have h₀ := h
  obtain ⟨he, -, -, hm, -, -, -, hgain, -, -, -, hsr, -, -, -⟩ := h
  obtain ⟨M, hMs, hMl, hMc, hMb, hsh, hfr, hpub, hMo, hMk, hMm, hMr⟩ := he.shares
  have hG := hd.inv.1
  -- an object shared after the step, off the deletion list
  have hshared : ∀ r o', s'.g.V.heap r = some o' → isUnshared o'.1.rc = false →
      (o'.1.rc = 0 ∨ ¬ s'.g.Marked r) → r ∉ s.g.D → r ∉ s'.g.D →
      ((s.g.V.heap r).isSome ∧ (Visible hf s r ∨ r ∈ M)) ∨
        (s.g.V.heap r = none ∧ ∃ o', s'.g.V.heap r = some o' ∧ isUnshared o'.1.rc = false) := by
    intro r o' ho' hs hmk' hrD hrD'
    by_cases hm' : s'.g.Marked r
    · have h0 : o'.1.rc = 0 := hmk'.resolve_right fun h => h hm'
      have ho := h₀.marked_unchanged hd hm' ho' h0
      exact .inl ⟨by rw [ho]; rfl, .inl (.root (.inr ⟨⟨o', ho, hs, .inl h0⟩, hrD⟩))⟩
    rcases hsh r o' hm' ho' hs with hM | ⟨o, ho, hs0⟩ | h0
    · exact .inl ⟨hMl r hM, .inr hM⟩
    · by_cases hmr : s.g.Marked r
      · have hM := (hMm r hmr hm').resolve_right hrD'
        exact .inl ⟨hMl r hM, .inr hM⟩
      · exact .inl ⟨by rw [ho]; rfl, .inl (.root (.inr ⟨⟨o, ho, hs0, .inr hmr⟩, hrD⟩))⟩
    · exact .inr ⟨h0, o', ho', hs⟩
  have hMR : ∀ m ∈ M, ¬ s'.g.Reserved m := fun m hm' hres => by
    rcases hMr m hm' with ⟨e, hmk⟩ | ⟨i, r, hi, hfl, hmr, hmk⟩
    · have hres' : s.g.Reserved m := by unfold GState.Reserved at hres ⊢; rw [← hmk]; exact hres
      exact (h₀.reserved m hres' (.inl (.inl e))).elim (fun w => w.marks_ne hmk) (fun w => w.1.marks_ne hmk)
    · refine Marking.not_reserved_eraseIdx hd.disjoint hi
        (hd.marked r (List.mem_of_getElem? hi) hfl m hmr) ?_
      unfold GState.Reserved at hres; rw [hmk] at hres; exact hres
  have hMc' : ∀ m ∈ M, s'.g.V.heap m ≠ s.g.V.heap m ∨ s.g.Reserved m := fun m hm' => by
    rcases hMr m hm' with ⟨e, -⟩ | ⟨i, r, hi, hfl, hmr, -⟩
    · exact .inl e
    · exact .inr ⟨r, List.mem_of_getElem? hi, hd.marked r (List.mem_of_getElem? hi) hfl m hmr⟩
  refine ⟨M, hMs, fun x hx => ?_, hMo, hMk, hMR, hMc'⟩
  induction hx with
  | @root r hr =>
    rcases hr with hr | ⟨⟨o', ho', hs, hmk'⟩, hrD⟩
    · rw [hm] at hr
      have hv : Visible hf s r := .root (.inl hr)
      exact .inl ⟨(Visible.live hG hd.held_ge hv).1, .inl hv⟩
    · exact hshared r o' ho' hs hmk' (fun hr => by
        have := he.D_back hr hrD; rw [ho'] at this; cases this) hrD
  | @edge y z o' _ ho' hlt _ ih =>
    rcases ih with ⟨hy, ih⟩ | ⟨hy0, oy', hoy', hsy⟩
    · cases ho : s.g.V.heap y with
      | none => rw [ho] at hy; cases hy
      | some o =>
        refine .inl ?_
        rcases ih with hv | hM
        · by_cases hg : o.2.refs.count z < o'.2.refs.count z
          · by_cases hu : isUnshared o.1.rc = true
            · have hvz := hgain y o o' z ho ho' hg hu hv
              exact ⟨(Visible.live hG hd.held_ge hvz).1, .inl hvz⟩
            · obtain ⟨oz, hoz, hsz, hzm, hcz⟩ := hpub y o o' z ho ho' hg (by simpa using hu)
              have hzD := (hG.held_live (a := z) (by have := he.consumed_le z; omega)).1
              exact ⟨by rw [hoz]; rfl, .inl (.root (.inr ⟨⟨oz, hoz, hsz, .inr hzm⟩, hzD⟩))⟩
          · -- a visible source keeps its `stale` entries (`OtherStep`'s rule on them)
            have hst : s'.g.L.count (.stale y z) = s.g.L.count (.stale y z) :=
              Classical.byContradiction fun e =>
                (hsr y z (Visible.live hG hd.held_ge hv).2 (by rw [ho']; rfl) e).2 hv
            have hlt' : s.g.L.count (.stale y z) < o.2.refs.count z := by omega
            exact ⟨(hG.owning_live ho hlt').1, .inl (.edge hv ho hlt' trivial)⟩
        · have e := hMb y o o' hM ho ho'
          have h0 := hMs y hM z
          have hz : 0 < o.2.refs.count z := by rw [← e]; omega
          have hlt' : s.g.L.count (.stale y z) < o.2.refs.count z := by omega
          obtain ⟨hzs, hzD⟩ := hG.owning_live ho hlt'
          cases hoz : s.g.V.heap z with
          | none => rw [hoz] at hzs; cases hzs
          | some oz =>
            rcases hMc y hM o ho z (List.count_pos_iff.mp hz) oz hoz with hzM | hsz
            · exact ⟨rfl, .inr hzM⟩
            · exact ⟨rfl, .inl (.root (.inr ⟨⟨oz, hoz, hsz.1, .inr hsz.2⟩, hzD⟩))⟩
    · rw [hoy'] at ho'; cases ho'
      obtain ⟨oz, hoz, hsz, hzD, hzm⟩ := hfr y _ hy0 hoy' hsy z (by omega)
      refine hshared z oz hoz hsz (.inr hzm) hzD fun hzD' => ?_
      rcases he.deleting with ⟨e, -⟩ | hdl
      · rw [e] at hzD'; exact hzD hzD'
      · have e := (hdl.D_new hd.deletions hzD' hzD).1
        rw [e, hy0] at hoy'; cases hoy'

/-- **The `stale` sources keep their status** across a step from a
state of the discipline, into a state of the global invariant, that
keeps on the deletion list what it does not free, and the `stale`
entries of what stays allocated off it, but of sources not visible
after it (a deletion adds one only from an object being deleted,
`LedgerStepD.stale`; another thread's slot operation on its source,
`SlotAct`, which the call does not see), when a source off the
deletion list visible after the step was visible before it. -/
theorem Discipline.staleSource_step {s s' : RunState} (hd : Discipline Q hf s)
    (hinv' : s'.g.Inv) (hDk : ∀ y ∈ s.g.D, (s'.g.V.heap y).isSome → y ∈ s'.g.D)
    (hstale : ∀ y z, y ∉ s.g.D → (s'.g.V.heap y).isSome →
      s'.g.L.count (.stale y z) = s.g.L.count (.stale y z) ∨ ¬ Visible hf s' y)
    (hback : ∀ y x, 0 < s.g.L.count (.stale y x) → y ∉ s.g.D → Visible hf s' y → Visible hf s y) :
    ∀ y x, 0 < s'.g.L.count (.stale y x) → y ∈ s'.g.D ∨ ¬ Visible hf s' y := by
  intro y x hpos'
  have hy : (s'.g.V.heap y).isSome := by
    have := hinv'.1.stale_le y x
    cases e : s'.g.V.heap y with
    | none => rw [e] at this; simp only [Option.map_none, Option.getD_none] at this; omega
    | some _ => rfl
  by_cases hyD : y ∈ s.g.D
  · exact .inl (hDk y hyD hy)
  rcases hstale y x hyD hy with e | hnv
  · have hpos : 0 < s.g.L.count (.stale y x) := by rw [← e]; exact hpos'
    rcases hd.staleSource y x hpos with hyD' | hnv
    · exact absurd hyD' hyD
    · exact .inr fun hv => hnv (hback y x hpos hyD hv)
  · exact .inr hnv

/-- What the call reaches after one of its own steps it reached before
it, or is fresh: a root the step gave the call is fresh or was reached,
a fresh object holds only what the call reached, and an old object
keeps its body and `stale` entries. -/
theorem OwnStepM.callAccessible_back {Qm : Nat → Prop} {Q₀ : Nat → Prop} {c p : Nat → Nat} {s s' : RunState}
    (h : OwnStepM A Ψ Q₀ Qm hf c p s s')
    (hd : Discipline Q hf s) {x : Nat} (hx : CallAccessible hf s' x) :
    s.g.V.heap x = none ∨ CallAccessible hf s x := by
  rcases h.facts_or hd.inv with hF | hw
  rotate_left
  · exact .inr (hw.callAccessible_back hx)
  have hcm := hF.consumed
  have hm := hF.mine
  have hca := hF.access
  have hG := hd.inv.1
  induction hx with
  | @root r hr =>
    rcases hr with hr | ⟨⟨o', ho', h0⟩, hrD⟩
    · rw [hm] at hr; dsimp only at hr
      by_cases hp0 : p r = 0
      · exact .inr (.root (.inl (by have := hcm r; omega)))
      · exact hca r (.inr (by omega))
    · obtain ⟨o, ho, h0'⟩ := hF.noNewPersistent r o' ho' h0
      exact .inr (.root (.inr ⟨⟨o, ho, h0'⟩, by rw [← hF.D]; exact hrD⟩))
  | @edge y z o' _ ho' hlt _ ih =>
    cases ez : s.g.V.heap z with
    | none => exact .inl rfl
    | some oz =>
    refine .inr ?_
    rcases ih with hy0 | hv
    · rcases hF.freshRefs y o' hy0 ho' z (by omega) with hcz | ⟨a, oa, hca0, ha, hza⟩
      · exact .root (.inl (by have := hcm z; omega))
      have hva : CallAccessible hf s a := .root (.inl (by have := hcm a; omega))
      have h0 := hd.noStale hva.visible z
      exact .edge hva ha (by omega) trivial
    · cases ho : s.g.V.heap y with
      | none =>
        have := (Visible.live hG hd.held_ge hv.visible).1; rw [ho] at this; cases this
      | some o =>
        rcases (hF.edge_back ho ho' hlt).imp_right (Or.elim · And.left And.left) with hlt' | hcz
        · exact .edge hv ho hlt' trivial
        · exact .root (.inl (by have := hcm z; omega))

/-- What the other threads reach after one of the call's own steps they
reached before it, allocated, or the call published (`OwnStepPublishes`,
through a shared thunk's value or a shared ref's): the call's primitive moves references
between the call and the heap only, makes nothing persistent, keeps the
bodies of what survives and the `stale` entries of what stays
allocated, and nothing has an owning edge to an address that had no
object (`GlobalCount`'s `Unreferenced`). -/
theorem OwnStepM.accessible_back {Qm : Nat → Prop} {c p : Nat → Nat} {s s' : RunState}
    (h : OwnStepM A Ψ Q Qm hf c p s s') (hinv : s.g.Inv) {z : Nat} (hz : Accessible hf s' z) :
    (s.g.V.heap z).isSome ∧ (Accessible hf s z ∨ OwnStepPublishes Q hf c s s' z) := by
  rcases h.facts_or hinv with hF | hw
  rotate_left
  · exact (hw.accessible_back hinv hz).imp_right .inl
  have hcm := hF.consumed
  have hm := hF.mine
  have hnp := hF.noNewPersistent
  have hheld := hF.held
  have hG := hinv.1
  obtain ⟨h1, h2⟩ := hF.reach_back (R := fun r => s.mine r + hf r < s.g.held r ∨
      (∃ o, s.g.V.heap r = some o ∧ o.1.rc = 0) ∧ r ∉ s.g.D) (fun r hr => by
    rcases hr with hr | ⟨⟨o', ho', h0⟩, hrD⟩
    · rw [hm, hheld] at hr
      simp only at hr
      have hlt : s.mine r + hf r < s.g.held r := by have := hcm r; omega
      refine ⟨.inl hlt, ?_⟩
      cases e : s.g.V.heap r with
      | none => have := (hG.unref (.inr e)).1; omega
      | some _ => rfl
    · obtain ⟨o, ho, h0'⟩ := hnp r o' ho' h0
      exact ⟨.inr ⟨⟨o, ho, h0'⟩, by rw [← hF.D]; exact hrD⟩, by rw [ho]; rfl⟩)
    (fun y hy => .inl hy) hG hz
  exact ⟨h1, h2.imp_right fun ⟨z, t, o, b, hcz, hw, hr⟩ => ⟨z, t, o, b, hcz, hw, hr⟩⟩

/-- What the other threads reach through the references they use after
one of the call's own steps they so reached before it, allocated, or
the call published (`OwnStepPublishes`): as `OwnStepM.accessible_back`, the
markings and their parked references kept. -/
theorem OwnStepM.otherAccessible_back {Qm : Nat → Prop} {c p : Nat → Nat} {s s' : RunState}
    (h : OwnStepM A Ψ Q Qm hf c p s s') (hinv : s.g.Inv) {z : Nat} (hz : OtherAccessible hf s' z) :
    (s.g.V.heap z).isSome ∧ (OtherAccessible hf s z ∨ OwnStepPublishes Q hf c s s' z) := by
  rcases h.facts_or hinv with hF | hw
  rotate_left
  · exact (hw.otherAccessible_back hinv hz).imp_right .inl
  have hcm := hF.consumed
  have hm := hF.mine
  have hnp := hF.noNewPersistent
  have hheld := hF.held
  have hmh : ∀ q, s'.g.markHeld q = s.g.markHeld q := fun q => by
    unfold GState.markHeld; rw [hF.marks]
  have hG := hinv.1
  have hph : ∀ q, s'.g.pendHeld q = s.g.pendHeld q := GState.pendHeld_of_eq hF.pend
  have hip : ∀ q, s'.g.L.count (.incPending q) = s.g.L.count (.incPending q) := fun q =>
    (hF.ledger fun _ => True).incPending q
  obtain ⟨h1, h2⟩ := hF.reach_back (R := fun r =>
      s.mine r + hf r + s.g.parkedHeld r + s.g.L.count (.incPending r) < s.g.held r ∨
      (∃ o, s.g.V.heap r = some o ∧ o.1.rc = 0) ∧ r ∉ s.g.D) (fun r hr => by
    rcases hr with hr | ⟨⟨o', ho', h0⟩, hrD⟩
    · simp only [GState.parkedHeld] at hr ⊢
      rw [hm, hheld, hmh, hph, hip] at hr
      simp only at hr
      have hlt : s.mine r + hf r + (s.g.markHeld r + s.g.pendHeld r) +
          s.g.L.count (.incPending r) < s.g.held r := by have := hcm r; omega
      refine ⟨.inl hlt, ?_⟩
      cases e : s.g.V.heap r with
      | none => have := (hG.unref (.inr e)).1; omega
      | some _ => rfl
    · obtain ⟨o, ho, h0'⟩ := hnp r o' ho' h0
      exact ⟨.inr ⟨⟨o, ho, h0'⟩, by rw [← hF.D]; exact hrD⟩, by rw [ho]; rfl⟩)
    (fun y hy => .inl (OtherAccessible.accessible hy)) hG hz
  exact ⟨h1, h2.imp_right fun ⟨z, t, o, b, hcz, hw, hr⟩ => ⟨z, t, o, b, hcz, hw, hr⟩⟩

/-- What the other threads are deleting from after one of the call's own
steps they were deleting from before it, allocated, or the call
published (`OwnStepPublishes`): the call's primitive keeps the deletion
list, the bodies of what survives and the `stale` entries of what stays
allocated. -/
theorem OwnStepM.delAccess_back {Qm : Nat → Prop} {c p : Nat → Nat} {s s' : RunState}
    (h : OwnStepM A Ψ Q Qm hf c p s s') (hinv : s.g.Inv) {z : Nat} (hz : DelAccess s' z) :
    (s.g.V.heap z).isSome ∧ (DelAccess s z ∨ OwnStepPublishes Q hf c s s' z) := by
  rcases h.facts_or hinv with hF | hw
  rotate_left
  · exact (hw.delAccess_back hinv hz).imp_right .inl
  have hG := hinv.1
  obtain ⟨h1, h2⟩ := hF.reach_back (R := (· ∈ s.g.D)) (fun r hr => by
    rw [hF.D] at hr
    obtain ⟨o, ho⟩ := hG.deleting_live hr
    exact ⟨hr, by rw [ho]; rfl⟩) (fun y hy => .inr hy) hG hz
  exact ⟨h1, h2.imp_right fun ⟨z, t, o, b, hcz, hw, hr⟩ => ⟨z, t, o, b, hcz, hw, hr⟩⟩

/-- What the caller retains survives an in-place update, or is reached
through owning edges from what the update takes out (`p`): the update
changes only its object's body, keeping its `stale` entries (none) and
the ledger. -/
theorem Retained.update {Q : Nat → Prop} {c p : Nat → Nat} {g g' : GState} {y : Nat} {o o' : Obj}
    (hu : UpdateStep A Q c p g g' y o o') {x : Nat} (h : Retained hf g x) :
    Retained hf g' x ∨
      OwnedReach g.V.heap g.L (fun _ => True) (fun u => 0 < p u ∧ o'.2.refs.count u = 0) x := by
  induction h with
  | root hr => exact .inl (.root hr)
  | @edge y₁ x o₁ _ ho₁ hlt _ ih =>
    rcases ih with ih | ih
    · by_cases e : y₁ = y
      · subst e
        rw [hu.obj] at ho₁; cases ho₁
        have hb := hu.act.balance x
        rw [hu.noStale x] at hlt
        by_cases hx : 0 < o'.2.refs.count x
        · refine .inl (.edge ih hu.heap_y ?_ trivial)
          rw [hu.ledger, hu.noStale x]; exact hx
        · exact .inr (.root ⟨by omega, by omega⟩)
      · refine .inl (.edge ih (by rw [hu.heap_ne e]; exact ho₁) ?_ trivial)
        rw [hu.ledger]; exact hlt
    · exact .inr (.edge ih ho₁ hlt trivial)

/-- An in-place update loses a stable slot's edge only by taking out its
reference (`p`), the object keeping no edge to it: a thunk's two writes
lose no stable slot (the claim nulls the closure slot, which is not one),
and every other body is its stable slots. -/
theorem UpdateAct.stable_lost {o o' : Obj} {c p : Nat → Nat} (h : UpdateAct o o' c p) {z : Nat}
    (hz : 0 < o.2.stable.refs.count z) (hz' : o'.2.stable.refs.count z = 0) :
    0 < p z ∧ o'.2.refs.count z = 0 := by
  have hb := h.balance z
  obtain ⟨h₀, b₀⟩ := o
  cases h with
  | push he | layout he | sarray he | string he =>
    simp only at he; subst he; dsimp only [ObjBody.stable] at hz hz' hb ⊢; exact ⟨by omega, hz'⟩
  | store hs =>
    cases hs with
    | ctor _ | array _ | ref => dsimp only [ObjBody.stable] at hz hz' hb ⊢; exact ⟨by omega, hz'⟩
    | thunkClaim _ => simp [ObjBody.stable, ObjBody.refs] at hz
    | thunkValue _ => simp [ObjBody.stable, ObjBody.refs] at hz
  | @rewrite o' hi =>
    -- a rewrite is of a constructor, an array, a scalar array or a string, none a thunk
    obtain ⟨h₁, b₁⟩ := o'
    have hb₀ : ∀ size w, b₀ ≠ .sealed .thunk size w := by
      rintro size w rfl; simp [InPlace] at hi
    have hb₁ : ∀ size w, b₁ ≠ .sealed .thunk size w := by
      rintro size w rfl; cases b₀ <;> simp [InPlace] at hi
    simp only at hz hz' ⊢
    rw [ObjBody.stable_eq hb₀] at hz; rw [ObjBody.stable_eq hb₁] at hz'
    exact ⟨by omega, hz'⟩

/-- The rule over every slot (a reference the update takes out, `p`,
the object keeping no edge to it, reaches no multi-threaded object of
`Q` through owning edges) implies `UpdateStep.keepQ`'s over stable
slots: a stable slot an update empties is a reference it takes out
(`UpdateAct.stable_lost`), and owning reach through stable slots is
owning reach. -/
theorem UpdateAct.keepQ_of_refs {Q : Nat → Prop} {H G : LeanHeap} {L : List InFlight} {o o' : Obj}
    {c p : Nat → Nat} (hact : UpdateAct o o' c p)
    (h : ∀ u, 0 < p u → o'.2.refs.count u = 0 → ∀ a oa, Q a → H a = some oa → oa.1.rc < 0 →
      ¬ OwnedReach G L (fun _ => True) (· = u) a) :
    ∀ u, 0 < o.2.stable.refs.count u → o'.2.stable.refs.count u = 0 →
      ∀ a oa, Q a → H a = some oa → oa.1.rc < 0 →
      ¬ OwnedReach G.stable L (fun _ => True) (· = u) a := fun u h1 h2 a oa hq ho hn hr =>
  let ⟨hp, hz⟩ := hact.stable_lost h1 h2
  h u hp hz a oa hq ho hn (OwnedReach.of_stable hr)

/-- What the caller retains through stable slots survives an in-place
update, or is reached through owning edges of stable slots from a
target whose last stable slot the update empties. -/
theorem StableReach.update {Q : Nat → Prop} {c p : Nat → Nat} {g g' : GState} {y : Nat} {o o' : Obj}
    (hu : UpdateStep A Q c p g g' y o o') (hw : g.getWin y = none) {x : Nat} (h : StableReach hf g x) :
    StableReach hf g' x ∨
      OwnedReach g.logHeap.stable g.L (fun _ => True)
        (fun u => 0 < o.2.stable.refs.count u ∧ o'.2.stable.refs.count u = 0) x := by
  have hwin : g'.getWin = g.getWin := by funext z; unfold GState.getWin; rw [hu.pend]
  have hly : g.logHeap y = some o := by unfold GState.logHeap; rw [hw]; exact hu.obj
  have hly' : g'.logHeap y = some o' := by
    unfold GState.logHeap; rw [hwin, hw]; exact hu.heap_y
  have hlne : ∀ z, z ≠ y → g'.logHeap z = g.logHeap z := fun z hz => by
    unfold GState.logHeap; rw [hwin, hu.heap_ne hz]
  induction h with
  | root hr => exact .inl (.root hr)
  | @edge y₁ x os₁ hy ho₁ hlt _ ih =>
    obtain ⟨o₁, ho₁', rfl⟩ := LeanHeap.stable_some ho₁
    simp only at hlt
    rcases ih with ih | ih
    · by_cases e : y₁ = y
      · subst e
        rw [hly] at ho₁'; cases ho₁'
        rw [hu.noStale x] at hlt
        by_cases hx : 0 < o'.2.stable.refs.count x
        · refine .inl (.edge ih (LeanHeap.stable_eq_some hly') ?_ trivial)
          rw [hu.ledger, hu.noStale x]; exact hx
        · exact .inr (.root ⟨hlt, by omega⟩)
      · refine .inl (.edge ih (LeanHeap.stable_eq_some (by rw [hlne _ e]; exact ho₁')) ?_ trivial)
        rw [hu.ledger]; exact hlt
    · exact .inr (.edge ih ho₁ hlt trivial)

/-- **The common core of the step theorems**, for a step whose own
protected objects `Q₀` are among the discipline's `Q`, the rest of `Q`
objects the caller holds (`hM`): a step from a state of the
discipline into one of the global invariant and the deletions' shape,
that puts no object of `Q` on the deletion list, keeps the partition
and the committed references, moves the counts of `Q` only by
`MtMove`s (a persistent one kept), keeps the objects of `Q₀` up to
their counts (unchanged when not multi-threaded), keeps what the caller
retains of the multi-threaded objects of `Q` allocated and retained,
and leaves a well-formed ledger (`hlw`, which bounds a protected
multi-threaded count's corrections after the step) and the shared
closure (`hsc`), is a `Rely`
step on `Q₀` into a state of the discipline for `Q`, given that the
other threads cannot reach a single-threaded object of `Q` after it,
through their references or their deletions, that its `stale` sources
are as the discipline asks (`Discipline.staleSource_step`), and its
attributed pending increments' edges too. -/
theorem Discipline.step {Q₀ : Nat → Prop} {s s' : RunState} (hd : Discipline Q hf s)
    (hQ₀ : ∀ a, Q₀ a → Q a) (hM : ∀ a, Q a → ¬ Q₀ a → 0 < hf a) (hinv' : s'.g.Inv)
    (hQD : ∀ a, Q a → a ∉ s'.g.D)
    (hge : ∀ q, s'.mine q + hf q ≤ s'.g.held q)
    (hcom : ∀ q,
      s'.mine q + hf q + s'.g.markHeld q + s'.g.pendHeld q + s'.g.L.count (.incPending q) ≤
        s'.g.held q)
    (hmv : ∀ a o o', Q a → s.g.V.heap a = some o → s'.g.V.heap a = some o' →
      MtMove o.1.rc o'.1.rc ∧ (o.1.rc = 0 → o'.1.rc = 0))
    (hshape : ∀ a o o', Q₀ a → s.g.V.heap a = some o → s'.g.V.heap a = some o' →
      o' = ({ o.1 with rc := o'.1.rc }, o.2))
    (hkeep : ∀ a o, Q₀ a → s.g.V.heap a = some o → 0 ≤ o.1.rc → s'.g.V.heap a = s.g.V.heap a)
    (hret : ∀ a o, Q a → s.g.V.heap a = some o → o.1.rc < 0 →
      (∃ o', s'.g.V.heap a = some o') ∧ StableReach hf s'.g a)
    (howned : ∀ a o, Q a → s'.g.V.heap a = some o → isUnshared o.1.rc = true →
      ¬ Accessible hf s' a ∧ ¬ DelAccess s' a)
    (hsrc : ∀ y x, 0 < s'.g.L.count (.stale y x) → y ∈ s'.g.D ∨ ¬ Visible hf s' y)
    (hsh' : s'.g.DelShape)
    (htok : (∀ b, s'.mineTok b → ¬ s'.hfTok b) ∧
      ∀ b, s'.mineTok b ∨ s'.hfTok b → b ∈ s'.g.raw ++ s'.g.resv)
    (hres : ∀ x, s'.g.Reserved x → (¬ s'.g.CallReserved x → ¬ Visible hf s' x) ∧ ¬ Q x ∧ x ∉ s'.g.D)
    (hmkd : ∀ r ∈ s'.g.marks, r.failed = false → ∀ x ∈ r.done, x ∈ r.res)
    (hlive : ∀ x, s'.g.Reserved x → (s'.g.V.heap x).isSome)
    (hdisj : (s'.g.marks.flatMap Marking.res).Nodup)
    (hmh : ∀ q, s'.mine q + hf q + s'.g.markHeld q ≤ s'.g.held q)
    (hpriv : ∀ x, s'.g.Reserved x → ¬ OtherAccessible hf s' x ∧ ¬ DelAccess s' x)
    (hmsh : ∀ x, s'.g.Marked x → ∃ o, s'.g.V.heap x = some o ∧ isUnshared o.1.rc = false)
    (hpend : PendingEdgesWF hf s')
    (hmhid : ∀ x, s'.g.Marked x →
      (¬ s'.g.CallReserved x → ¬ CallAccessible hf s' x) ∧ ¬ Q x ∧ x ∉ s'.g.D ∧ ¬ OtherAccessible hf s' x)
    (hcp : ∀ q, s'.g.callParked q ≤ s'.mine q + hf q)
    (hcmk : ∀ r ∈ s'.g.marks, r.byCall = true → r.failed = false ∧ ∀ x ∈ r.res,
      OwnedReach s'.g.V.heap s'.g.L (· ∈ r.res) (fun q => 0 < r.parked q ∧ q ∈ r.res) x)
    (hone : (s'.g.marks.filter (·.byCall)).length ≤ 1)
    (hpw : s'.g.PendingWF) (hpp : ∀ x, s'.g.PendReach x → ¬ s'.g.Marked x ∧ ¬ s'.g.Reserved x)
    (hlw : s'.g.LedgerWF) (hwq : ∀ x w b l, .refGet x w b l ∈ s'.g.pend → ¬ Q x)
    (hsc : s'.g.SharedClosed) :
    Rely Q₀ hf s.g.V.heap s'.g.V.heap ∧ Discipline Q hf s' ∧
      ∀ a o o', Q a → s.g.V.heap a = some o → s'.g.V.heap a = some o' → o.1.rc < 0 →
        RelyCount (hf a) o.1.rc o'.1.rc := by
  have hG := hd.inv.1
  have hG' := hinv'.1
  have hobj : ∀ a, Q a → ∃ o, s.g.V.heap a = some o := fun a hq => by
    have := hd.present a hq
    cases ho : s.g.V.heap a with
    | none => rw [ho] at this; cases this
    | some o => exact ⟨o, rfl⟩
  have hheldQ : ∀ a, Q a → ¬ Q₀ a → ∃ o', s'.g.V.heap a = some o' := fun a hq hq₀ => by
    have := hM a hq hq₀; have := hge a
    obtain ⟨-, o', ho'⟩ := hG'.held_live (a := a) (by omega)
    exact ⟨o', ho'⟩
  -- an undercounted object after the step has no logical count (`ledgerWF`)
  have hfz : ∀ a o', s'.g.V.heap a = some o' → Undercounts s'.g.L a →
      o'.1.rc = 0 ∨ o'.1.rc ≤ Layout.rcStickyDrop := fun a o' ho' hu =>
    logical_none_iff.mp (hlw.undercount a o' ho' hu)
  -- a multi-threaded count of `Q` covers the caller's references after the step as before
  have hcount : ∀ a o o', Q a → s.g.V.heap a = some o → s'.g.V.heap a = some o' → o.1.rc < 0 →
      RelyCount (hf a) o.1.rc o'.1.rc := by
    intro a o o' hq ho ho' hneg
    obtain ⟨hneg', hor, hsd⟩ := (hmv a o o' hq ho ho').1 hneg
    refine RelyCount.of_mt hneg hneg' hor hsd fun hle => ?_
    by_cases hup : o'.1.rc ≤ o.1.rc
    · omega
    rcases hor with e' | hst
    · omega
    have hn := rawCount_neg hneg' hst
    have hG'' := hG'
    obtain ⟨S, hS, -⟩ := hG''
    have hc := hG'.count_eq hS ho' (hQD a hq) hn
    have hl := ledgerAt_eq_counts s'.g.L a
    have hst' := hG'.staleTo_add_edgeIncTo_le hS
      (fun r b hp => (hpend.edge_le r b hp).2.2.2) a
    have hsk : s'.g.L.count (.skippedInc a) = 0 := by
      rcases Nat.eq_zero_or_pos (s'.g.L.count (.skippedInc a)) with h0 | h0
      · exact h0
      · have := hsd
        rcases hfz a o' ho' (.inl (List.count_pos_iff.mp h0)) with h | h <;> omega
    have hrd : resetDown s'.g.L a = 0 := resetDown_eq_zero fun d hx =>
      Classical.byContradiction fun hneg => by
        have := hsd
        rcases hfz a o' ho' (.inr ⟨d, by omega, hx⟩) with h | h <;> omega
    rcases Nat.eq_zero_or_pos (hf a) with hf0 | hf0
    · omega
    have := hcom a
    unfold acquiring at hl
    omega
  refine ⟨fun a hq₀ => ?_, ⟨hinv', hmh, hcom, fun a hq => ?_, hQD,
    fun a o' hq ho' hneg => ?_, howned, hsrc, hsh', htok, hres, hmkd, hlive, hdisj, hpriv, hmsh, hpend, hmhid, hcp, hcmk, hone, hpw, hpp, hlw, hwq, hsc⟩,
    hcount⟩
  · have hq := hQ₀ a hq₀
    obtain ⟨o, ho⟩ := hobj a hq
    by_cases hneg : o.1.rc < 0
    · obtain ⟨⟨o', ho'⟩, -⟩ := hret a o hq ho hneg
      have e := hshape a o o' hq₀ ho ho'
      refine ⟨by unfold SameShape; rw [ho, ho', e]; rfl, fun o₁ o₁' h₁ h₁' => ?_⟩
      rw [ho] at h₁; cases h₁; rw [ho'] at h₁'; cases h₁'
      exact ⟨by rw [e], hcount a o o' hq ho ho' hneg⟩
    · have e := hkeep a o hq₀ ho (by omega)
      refine ⟨by unfold SameShape; rw [e], fun o₁ o₁' h₁ h₁' => ?_⟩
      rw [e, h₁] at h₁'; cases h₁'; exact ⟨rfl, RelyCount.refl _ _⟩
  · obtain ⟨o, ho⟩ := hobj a hq
    by_cases hneg : o.1.rc < 0
    · obtain ⟨⟨o', ho'⟩, -⟩ := hret a o hq ho hneg
      rw [ho']; rfl
    · by_cases hq₀ : Q₀ a
      · rw [hkeep a o hq₀ ho (by omega), ho]; rfl
      · obtain ⟨o', ho'⟩ := hheldQ a hq hq₀; rw [ho']; rfl
  · obtain ⟨o, ho⟩ := hobj a hq
    by_cases h0 : o.1.rc < 0
    · exact (hret a o hq ho h0).2
    · by_cases hq₀ : Q₀ a
      · rw [hkeep a o hq₀ ho (by omega), ho] at ho'; cases ho'; omega
      · exact .root (hM a hq hq₀)

/-- An unshared object of `Q` after a step that moves the counts of `Q`
only as `Discipline.step` asks was unshared before it: a negative count
moves only to itself or into the multi-threaded range (`MtMove`). -/
theorem Discipline.st_back {s s' : RunState} (hd : Discipline Q hf s)
    (hmv : ∀ a o o', Q a → s.g.V.heap a = some o → s'.g.V.heap a = some o' →
      MtMove o.1.rc o'.1.rc ∧ (o.1.rc = 0 → o'.1.rc = 0))
    {a : Nat} {o' : Obj} (hq : Q a) (ho' : s'.g.V.heap a = some o') (hpos : isUnshared o'.1.rc = true) :
    ∃ o, s.g.V.heap a = some o ∧ isUnshared o.1.rc = true := by
  have := hd.present a hq
  cases ho : s.g.V.heap a with
  | none => rw [ho] at this; cases this
  | some o =>
    refine ⟨o, rfl, ?_⟩
    have hm := hmv a o o' hq ho ho'
    simp only [isUnshared, Bool.or_eq_true, decide_eq_true_eq] at hpos ⊢
    by_cases hneg : o.1.rc < 0
    · obtain ⟨h1, h2, -⟩ := hm.1 hneg; omega
    · by_cases h0 : o.1.rc = 0
      · have := hm.2 h0; omega
      · omega

/-- A lender's objects are reached by the threads beside the call and its
caller (`Accessible`): a chain's root is parked beyond the call's and the
caller's references (`Discipline.committed`), or persistent, a root off the
deletion list, and each next object is reached by an owning edge. (The parked
lender reference supplies no root of `OtherAccessible`, `GState.parkedHeld`;
the lender's objects may still be `OtherAccessible` through other references.) -/
theorem Discipline.lender_accessible {Q₀ : Nat → Prop} {s : RunState}
    (hd : Discipline Q₀ hf s) {op : PendingOp} (hop : op ∈ s.g.pend) {y : Nat}
    (hy : y ∈ op.nodes) : Accessible hf s y := by
  rcases (hd.pendWF.lender op hop).lender_or with ⟨t, l, hl, hnl, hpkl⟩ | ⟨w, rfl⟩
  rotate_left
  · have hpk := GState.pendHeld_writerNode hop hy
    have := hd.committed y
    exact .root (.inl (by omega))
  rw [hnl] at hy
  · obtain ⟨⟨-, hD, hch, -⟩, hroot⟩ := hl.chain (List.ne_nil_of_mem hy)
    refine chain_forall (P := fun y => Accessible hf s y) (fun (h0 : 0 < l.nodes.length) => ?_)
      (fun k (hk : k + 1 < l.nodes.length) ih => ?_) y hy
    · rcases hroot with hpk | hper
      · have hpk : 1 ≤ s.g.pendHeld l.nodes[0] := by
          have := PendingOp.parked_le_pendHeld hop l.nodes[0]
          have := hpkl l.nodes[0]
          rw [hpk h0] at this; omega
        have := hd.committed l.nodes[0]
        exact .root (.inl (by omega))
      · obtain ⟨o, ho, h0'⟩ := hper h0
        exact .root (.inr ⟨⟨o, ho, h0'⟩, hD _ (List.getElem_mem h0)⟩)
    · obtain ⟨o, ho, hlt⟩ := hch k l.nodes[k] l.nodes[k + 1] (List.getElem?_eq_getElem (by omega))
        (List.getElem?_eq_getElem hk)
      exact .edge ih ho (by omega) trivial

/-- **A slot write keeps every lender's object**: a thunk's, as no
lender's object is a thunk it writes (`GState.PendingWF.not_slotWrite`);
a ref's, as `RefSwapOK`'s lender-slot frame keeps it off every lender
chain unless its word is kept, when its entry is unchanged. -/
theorem OwnSlotWrite.keep_node {Q Qm : Nat → Prop} {hf c : Nat → Nat} {s s' : RunState} {y₀ : Nat}
    {oy : Obj} {bt : ObjBody} (hw : OwnSlotWrite Q hf c s s' y₀ oy bt)
    (hk : (∃ size w, oy.2 = .sealed .thunk size w) ∨ RefSwapOK Ψ Qm hf c s.g y₀ oy bt)
    (hwf : s.g.PendingWF) {op : PendingOp} (hop : op ∈ s.g.pend) {y : Nat} (hy : y ∈ op.nodes)
    {o : Obj} (ho : s.g.V.heap y = some o) : s'.g.V.heap y = some o := by
  by_cases e : y = y₀
  · subst e
    rcases hk with hth | ok
    · exact absurd hy (hwf.not_slotWrite hw.obj hw.write hth op hop)
    · by_cases hb : bt = oy.2
      · rw [hw.obj] at ho; cases ho; rw [hw.heap_t, hb]
      · exact absurd hy (ok.2.2.2.2 hb op hop)
  · rw [hw.heap_ne e, ho]

/-- **The call's own steps keep the operations in flight well formed**: they
keep the operations and the pending acquisitions, and each lender's objects. A
chain's root stays held, so allocated (the call consumes only its own
references, and the root's parked one is beside them, `Discipline.committed`);
each next object keeps an owning edge from the one before, so is not freed
(an address with no object has only `stale` edges to it); a primitive keeps
every surviving object's body and a persistent count (`RCMove`), and an in-place
update changes an object no other thread reaches, which a lender's is not
(`Discipline.lender_accessible`). An edge writer's source is parked, so
held. -/
theorem OwnFacts.pendKept {Q₀ : Nat → Prop} {c p : Nat → Nat} {s s' : RunState}
    (hF : OwnFacts A Ψ Q₀ Q hf c p s s') (hd : Discipline Q hf s) : s.g.PendKept s'.g := by
  have hG' := hF.inv.1
  have hL := hF.ledger (fun _ => False)
  -- the heap entry of a lender's object after the step, given that it survives
  have hkeep : ∀ op ∈ s.g.pend, ∀ y ∈ op.nodes, ∀ o, s.g.V.heap y = some o →
      (∃ o', s'.g.V.heap y = some o') →
      ∃ o', s'.g.V.heap y = some o' ∧ o'.2 = o.2 ∧ (o.1.rc = 0 → o'.1.rc = 0) := by
    intro op hop y hy o ho ⟨o', ho'⟩
    rcases hF.move with ⟨fresh, hmv⟩ | ⟨y₀, oy, oy', hu, hna, -, -⟩ | ⟨y₀, oy, bt, hw, hk⟩
    · obtain ⟨e, -⟩ := hmv.2.2 y o o' ho ho'
      refine ⟨o', ho', by rw [e], fun h0 => ?_⟩
      rw [hmv.2.1 y o ho h0, ho] at ho'; cases ho'; exact h0
    · have hne : y ≠ y₀ := fun e => hna (e ▸ hd.lender_accessible hop hy)
      rw [hu.heap_ne hne, ho] at ho'; cases ho'
      exact ⟨o, by rw [hu.heap_ne hne, ho], rfl, id⟩
    · have hk' := hw.keep_node hk hd.pendWF hop hy ho
      rw [hk'] at ho'; cases ho'; exact ⟨o, hk', rfl, id⟩
  -- every lender's object survives
  have hlive : ∀ op ∈ s.g.pend, ∀ y ∈ op.nodes, ∃ o', s'.g.V.heap y = some o' := by
    intro op hop y hy
    rcases (hd.pendWF.lender op hop).lender_or with ⟨t, l, hl, hnl, hpkl⟩ | ⟨w, rfl⟩
    rotate_left
    · have hpk := GState.pendHeld_writerNode hop hy
      have := hd.committed y
      have := hF.consumed y
      obtain ⟨-, o', ho'⟩ := hG'.held_live (a := y) (by rw [hF.held]; simp only; omega)
      exact ⟨o', ho'⟩
    have hmem : ∀ {z}, z ∈ l.nodes → z ∈ op.nodes := fun hz => by rw [hnl]; exact hz
    rw [hnl] at hy
    · obtain ⟨⟨-, -, hch, -⟩, hroot⟩ := hl.chain (List.ne_nil_of_mem hy)
      refine chain_forall (P := fun y => ∃ o', s'.g.V.heap y = some o')
        (fun (h0 : 0 < l.nodes.length) => ?_) (fun k (hk : k + 1 < l.nodes.length) ih => ?_) y hy
      · rcases hroot with hpk | hper
        · have hpk : 1 ≤ s.g.pendHeld l.nodes[0] := by
            have := PendingOp.parked_le_pendHeld hop l.nodes[0]
            have := hpkl l.nodes[0]
            rw [hpk h0] at this; omega
          have := hd.committed l.nodes[0]
          have := hF.consumed l.nodes[0]
          obtain ⟨-, o', ho'⟩ := hG'.held_live (a := l.nodes[0]) (by rw [hF.held]; simp only; omega)
          exact ⟨o', ho'⟩
        · obtain ⟨o, ho, h0'⟩ := hper h0
          rcases hF.move with ⟨fresh, hmv⟩ | ⟨y₀, oy, oy', hu, hna, -, -⟩ | ⟨y₀, oy, bt, hw, hk⟩
          · exact ⟨o, by rw [hmv.2.1 _ o ho h0', ho]⟩
          · have hne : l.nodes[0] ≠ y₀ := fun e => hna (e ▸ hd.lender_accessible hop
              (hmem (List.getElem_mem h0)))
            exact ⟨o, by rw [hu.heap_ne hne, ho]⟩
          · exact ⟨o, hw.keep_node hk hd.pendWF hop (hmem (List.getElem_mem h0)) ho⟩
      · obtain ⟨o, ho, hlt⟩ := hch k l.nodes[k] l.nodes[k + 1] (List.getElem?_eq_getElem (by omega))
          (List.getElem?_eq_getElem hk)
        obtain ⟨o', ho', hb, -⟩ := hkeep _ hop l.nodes[k] (hmem (List.getElem_mem _)) o ho ih
        cases hn : s'.g.V.heap l.nodes[k + 1] with
        | some o₁ => exact ⟨o₁, rfl⟩
        | none =>
          exfalso
          have hU := (hG'.unref (.inr hn)).2.2 _ o' ho'
          rw [hL.stale (by rw [ho']; rfl), hb] at hU
          omega
  -- a lender's objects: kept, off the deletion list
  have hnode : ∀ op ∈ s.g.pend, op.writer? = none → ∀ y ∈ op.nodes, ∀ o, s.g.V.heap y = some o →
      (∃ o', s'.g.V.heap y = some o' ∧ o'.2 = o.2 ∧ (o.1.rc = 0 → o'.1.rc = 0) ∧
        ((op.getWord? y).isSome → o'.1.rc = 0 → o.1.rc = 0)) ∧ y ∉ s'.g.D ∧
        ∀ z, s'.g.L.count (.stale y z) = s.g.L.count (.stale y z) := fun op hop hwr y hy o ho => by
    obtain ⟨o', ho', hb, hrc⟩ := hkeep _ hop y hy o ho (hlive _ hop y hy)
    have hyD : y ∉ s.g.D := (hd.pendWF.lender _ hop).nodes_notD hy
    refine ⟨⟨o', ho', hb, hrc, fun hw0 h0' => ?_⟩, by rw [hF.D]; exact hyD,
      fun z => hL.stale (by rw [ho']; rfl) z⟩
    -- a window's ref is no lender's object of its own window
    cases op with
    | refGet x w b l =>
      simp only [PendingOp.getWord?] at hw0
      split at hw0
      · next e => subst e; exact absurd hy (hd.pendWF.lender _ hop).2.2.2.2.2.2.2
      · cases hw0
    | _ => simp [PendingOp.getWord?] at hw0
  intro op hop y hy o ho
  cases op with
  | refGet x w b l =>
    simp only [PendingOp.keptAt] at hy
    split at hy
    · rcases List.mem_cons.mp hy with rfl | hy
      · -- a get window's ref: shared, so no update's or thunk write's; its lender keeps it
        obtain ⟨-, hxD, ⟨h₀, size, hx, hxs, hnz⟩, -, -, hl, -, hxn⟩ := hd.pendWF.lender _ hop
        rw [hx] at ho; cases ho
        have hneg : h₀.rc < 0 := by
          simp only [isUnshared, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hxs; omega
        -- it survives: parked, so held, or the last object of the chain has an owning edge to it
        have hsurv : ∃ o', s'.g.V.heap y = some o' := by
          cases l with
          | parked q =>
            have h1 := PendingOp.parked_le_pendHeld hop y
            have hq : q = y := hl
            have h2 : (Lender.parked q).parkedAt y = 1 := by simp [Lender.parkedAt, hq]
            simp only [PendingOp.parked] at h1
            have := hd.committed y; have := hF.consumed y
            obtain ⟨-, o', ho'⟩ := hG'.held_live (a := y) (by rw [hF.held]; simp only; omega)
            exact ⟨o', ho'⟩
          | slot chain | persistent chain =>
            obtain ⟨-, -, -, src, hlast, os, hos, hlt⟩ : s.g.ChainTo chain y := by
              first | exact hl | exact hl.1
            have hsrc : src ∈ chain := List.mem_of_getLast? hlast
            obtain ⟨o', ho', hb, -⟩ := hkeep _ hop src hsrc os hos (hlive _ hop src hsrc)
            cases hn : s'.g.V.heap y with
            | some o₁ => exact ⟨o₁, rfl⟩
            | none =>
              exfalso
              have hU := (hG'.unref (.inr hn)).2.2 _ o' ho'
              rw [hL.stale (by rw [ho']; rfl), hb] at hU
              omega
        obtain ⟨o', ho'⟩ := hsurv
        refine ⟨⟨o', ho', ?_⟩, by rw [hF.D]; exact hxD, fun z => hL.stale (by rw [ho']; rfl) z⟩
        rcases hF.move with ⟨fresh, hmv⟩ | ⟨y₀, oy, oy', hu, -, -, -⟩ | ⟨y₀, oy, bt, hw, -⟩
        · obtain ⟨e, hmt⟩ := hmv.2.2 y _ o' hx ho'
          have hn' := (hmt hneg).1
          refine ⟨by rw [e], fun h0 => absurd h0 hnz, fun _ h0 => absurd h0 (Int.ne_of_lt hn')⟩
        · have hne : y ≠ y₀ := fun e => by
            subst e; rw [hu.obj] at hx; cases hx; rw [hu.guard.unshared] at hxs; cases hxs
          rw [hu.heap_ne hne, hx] at ho'; cases ho'; exact ⟨rfl, id, fun _ => id⟩
        · have hne : y ≠ y₀ := fun e => by
            subst e; rw [hw.obj] at hx; cases hx
            rcases hw.kind with ⟨_, _, e'⟩ | ⟨_, _, _, e', -, hv, -⟩
            · cases e'
            · cases e'; exact hv rfl
          rw [hw.heap_ne hne, hx] at ho'; cases ho'; exact ⟨rfl, id, fun _ => id⟩
      · exact hnode _ hop rfl y hy o ho
    · exact hnode _ hop rfl y hy o ho
  | acquire t n l => exact hnode _ hop rfl y hy o ho
  | writer w =>
    obtain ⟨o', ho', hb, hrc⟩ := hkeep _ hop y hy o ho (hlive _ hop y hy)
    have hyD : y ∉ s.g.D := (hd.pendWF.lender _ hop y hy).1
    exact ⟨⟨o', ho', hb, hrc, fun h => by simp [PendingOp.getWord?] at h⟩, by rw [hF.D]; exact hyD,
      fun z => hL.stale (by rw [ho']; rfl) z⟩

/-- **The call's own step but a marking's keeps a surviving shared object
shared** (`OwnFacts`; a marking's, `OwnWalk`, is `MarkSplit.shared_fwd`): it
moves counts as the RC primitives do (`RCMove`), or updates an unshared
object, or writes a thunk's or ref's slot, keeping its header. -/
theorem OwnFacts.shared_fwd {Q₀ : Nat → Prop} {c p : Nat → Nat} {s s' : RunState}
    (hF : OwnFacts A Ψ Q₀ Q hf c p s s') {x : Nat} {o o' : Obj} (ho : s.g.V.heap x = some o)
    (ho' : s'.g.V.heap x = some o') (hu : isUnshared o.1.rc = false) : isUnshared o'.1.rc = false := by
  rcases hF.move with ⟨fresh, hmv⟩ | ⟨y₀, oy, oy', hup, -, -, -⟩ | ⟨y₀, oy, bt, hw, -⟩
  · exact hmv.shared_fwd ho ho' hu
  · by_cases e : x = y₀
    · subst e; rw [hup.obj] at ho; cases ho; rw [hup.guard.unshared] at hu; cases hu
    · rw [hup.heap_ne e, ho] at ho'; cases ho'; exact hu
  · by_cases e : x = y₀
    · subst e; rw [hw.obj] at ho; cases ho; rw [hw.heap_t] at ho'; cases ho'; exact hu
    · rw [hw.heap_ne e, ho] at ho'; cases ho'; exact hu

/-- **The call's own steps keep the operations in flight well formed**: they
keep the operations, the pending acquisitions, each lender's objects and
each open get window's ref (`OwnFacts.pendKept`), and a window's ref and
word, parked, alive and shared (`OwnFacts.shared_fwd`). -/
theorem OwnFacts.pendWF {Q₀ : Nat → Prop} {c p : Nat → Nat} {s s' : RunState}
    (hF : OwnFacts A Ψ Q₀ Q hf c p s s') (hd : Discipline Q hf s) : s'.g.PendingWF := by
  have hL := hF.ledger (fun _ => False)
  have hk := hF.pendKept hd
  refine hd.pendWF.step_eq hF.pend (fun a => hL.incPending a) (fun op hop y hy o ho =>
    ⟨hk.body hop (op.nodes_keptAt _ hy) ho, (hk op hop y (op.nodes_keptAt _ hy) o ho).2.1,
      (hk op hop y (op.nodes_keptAt _ hy) o ho).2.2, fun z => hL.edgeInc y z⟩)
    (fun x w b l hm' o ho => hk.window (by rw [← hF.pend]; exact hm') hm' ho)
    fun x w b l hm' y o hy ho hu => ?_
  have hm : PendingOp.refGet x w b l ∈ s.g.pend := by rw [← hF.pend]; exact hm'
  rcases hy with rfl | ⟨e, hs⟩
  · obtain ⟨⟨o', ho', -⟩, -⟩ := hk.window hm hm' ho
    exact ⟨o', ho', hF.shared_fwd ho ho' hu⟩
  rw [e] at ho ⊢
  have hpk : 1 ≤ s.g.pendHeld w := GState.pendHeld_windowWord hm hs
  have := hd.committed w; have := hF.consumed w
  obtain ⟨-, o', ho'⟩ := hF.inv.1.held_live (a := w) (by rw [hF.held]; simp only; omega)
  exact ⟨o', ho', hF.shared_fwd ho ho' hu⟩

/-- A step keeping the parked references consumes none of them: what it
consumes is unparked, or, for an operation in flight's own step alone
(`PendStep`: a fill's first store spends the argument's reference it
parked), exposed by the operations (`GState.PendReach`). -/
theorem OtherStep.unparked_of_unmark {c p : Nat → Nat} {s s' : RunState} (h : OtherStep A Ψ Q hf c p s s')
    {D : List Nat} (hmk : s'.g.marks = s.g.marks.map (Marking.unmark D)) :
    ∀ q, 0 < c q → s.mine q + hf q + s.g.parkedHeld q + s.g.L.count (.incPending q) < s.g.held q ∨
      (PendStep A c p s.g s'.g ∧ s.g.PendReach q) := fun q hq => by
  have := h.notPending q; rw [GState.markHeld_unmark hmk, h.step.winCredit_zero hq] at this
  by_cases hle : s.g.pendHeld q ≤ s'.g.pendHeld q
  · left; simp only [GState.parkedHeld]; omega
  · right
    rcases h.pend_eq with e | hp
    · rw [GState.pendHeld_of_eq e] at hle; exact absurd (Nat.le_refl _) hle
    · exact ⟨hp, .root (.inl (by omega))⟩

/-- A step keeping the markings consumes no parked reference, but an
operation in flight's own step one it exposes. -/
theorem OtherStep.unparked_of_eq {c p : Nat → Nat} {s s' : RunState} (h : OtherStep A Ψ Q hf c p s s')
    (hmk : s'.g.marks = s.g.marks) : ∀ q, 0 < c q →
      s.mine q + hf q + s.g.parkedHeld q + s.g.L.count (.incPending q) < s.g.held q ∨
        (PendStep A c p s.g s'.g ∧ s.g.PendReach q) :=
  h.unparked_of_unmark (D := []) (by rw [Marking.map_unmark_nil]; exact hmk)

/-- An object another thread's step puts on the deletion list the other
threads reached, through the references they use, before it (`start`:
the reference it drops is theirs, none parked), or was being deleted
from (`scanFinal`: an owning edge from an object being deleted). (An
operation in flight's step deletes nothing.) -/
theorem OtherStep.newD_other {c p : Nat → Nat} {s s' : RunState} (h : OtherStep A Ψ Q hf c p s s')
    (hsh : s.g.DelShape) (hcq : ∀ q, 0 < c q →
      s.mine q + hf q + s.g.parkedHeld q + s.g.L.count (.incPending q) < s.g.held q ∨
        (PendStep A c p s.g s'.g ∧ s.g.PendReach q)) {x : Nat} (hx' : x ∈ s'.g.D) (hx : x ∉ s.g.D) :
    OtherAccessible hf s x ∨ DelAccess s x := by
  rcases h.1.deleting with ⟨hD, -⟩ | hdl
  · rw [hD] at hx'; exact absurd hx' hx
  obtain ⟨-, -, -, ⟨hc1, hh1⟩ | ⟨-, b, hb, ob, hob, hlt⟩⟩ := hdl.D_new hsh hx' hx
  · rcases hcq x (by omega) with h1 | ⟨hp, -⟩
    · exact .inl (.root (.inl h1))
    · rw [hp.kept.1] at hx'; exact absurd hx' hx
  · exact .inr (.edge (.root hb) hob hlt trivial)

/-- An object another thread's step puts on the deletion list the other
threads reached before it, or was being deleted from. -/
theorem OtherStep.newD {c p : Nat → Nat} {s s' : RunState} (h : OtherStep A Ψ Q hf c p s s')
    (hsh : s.g.DelShape) {x : Nat} (hx' : x ∈ s'.g.D) (hx : x ∉ s.g.D) :
    Accessible hf s x ∨ DelAccess s x := by
  rcases h.1.deleting with ⟨hD, -⟩ | hdl
  · rw [hD] at hx'; exact absurd hx' hx
  obtain ⟨-, -, -, ⟨hc1, -⟩ | ⟨-, b, hb, ob, hob, hlt⟩⟩ := hdl.D_new hsh hx' hx
  · exact .inl (.root (.inl (by have := h.notCall x; omega)))
  · exact .inr (.edge (.root hb) hob hlt trivial)

/-- What owning edges reach after another thread's step, from roots that
were absent before it, reached by the other threads through the
references they use, in a family `R` closed under the owning edges
before it, or, for an operation in flight's own step, exposed by the
operations (`GState.PendReach`), was absent before it, so reached, in `R`
or so exposed: the step stores only what the other threads so reach, or
what the operation reaches (`GState.OpReach`), and makes an edge owning
that was `stale` only by storing a reference it consumes
(`EnvStep.owning_back`), none parked but one such an operation's step
spends. -/
theorem OtherStep.reach_back_gen {c p : Nat → Nat} {s s' : RunState} (h : OtherStep A Ψ Q hf c p s s')
    (hsh : s.g.DelShape) (hcq : ∀ q, 0 < c q →
      s.mine q + hf q + s.g.parkedHeld q + s.g.L.count (.incPending q) < s.g.held q ∨
        (PendStep A c p s.g s'.g ∧ s.g.PendReach q))
    {R roots : Nat → Prop}
    (hR : ∀ {y z : Nat} {o : Obj}, R y → s.g.V.heap y = some o →
      s.g.L.count (.stale y z) < o.2.refs.count z → R z)
    (hroots : ∀ r, roots r → s.g.V.heap r = none ∨ OtherAccessible hf s r ∨ R r ∨
      (PendStep A c p s.g s'.g ∧ s.g.PendReach r)) {z : Nat}
    (hz : OwnedReach s'.g.V.heap s'.g.L (fun _ => True) roots z) :
    s.g.V.heap z = none ∨ OtherAccessible hf s z ∨ R z ∨
      (PendStep A c p s.g s'.g ∧ s.g.PendReach z) := by
  obtain ⟨he, hcm, -, -, -, hstore, -⟩ := h
  induction hz with
  | root hr => exact hroots _ hr
  | @edge y z o' _ ho' hlt _ ih =>
    by_cases hg : ((s.g.V.heap y).map fun o => o.2.refs.count z).getD 0 < o'.2.refs.count z
    · rcases hstore y o' z ho' hg with h | h | ⟨hp, op, hop, -, hx⟩
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inr ⟨hp, GState.OpReach.pendReach hop hx⟩))
    cases ho : s.g.V.heap y with
    | none =>
      rw [ho] at hg; simp only [Option.map_none, Option.getD_none, Nat.not_lt] at hg; omega
    | some o =>
      rw [ho] at hg ih
      simp only [Option.map_some, Option.getD_some, Nat.not_lt] at hg
      rcases he.owning_back hsh ho ho' (z := z) with hle | hgt
      · by_cases hcz : 0 < c z
        · rcases hcq z hcz with h1 | h1
          · exact .inr (.inl (.root (.inl h1)))
          · exact .inr (.inr (.inr h1))
        have hlt' : s.g.L.count (.stale y z) < o.2.refs.count z := by omega
        rcases ih with h0 | ih | ih | ⟨hp, ih⟩
        · cases h0
        · exact .inr (.inl (.edge ih ho hlt' trivial))
        · exact .inr (.inr (.inl (hR ih ho hlt')))
        · exact .inr (.inr (.inr ⟨hp, .edge ih ho hlt' trivial⟩))
      · omega

/-- What owning edges reach after another thread's step, from roots that
were absent before it or that the other threads reached, through the
references they use, or were deleting before it, or, for an operation in
flight's own step, that the operations exposed, was absent before it, or
so reached, being deleted from or exposed before it
(`OtherStep.reach_back_gen`). -/
theorem OtherStep.otherReach_back {c p : Nat → Nat} {s s' : RunState} (h : OtherStep A Ψ Q hf c p s s')
    (hsh : s.g.DelShape) (hcq : ∀ q, 0 < c q →
      s.mine q + hf q + s.g.parkedHeld q + s.g.L.count (.incPending q) < s.g.held q ∨
        (PendStep A c p s.g s'.g ∧ s.g.PendReach q)) {roots : Nat → Prop}
    (hroots : ∀ r, roots r → s.g.V.heap r = none ∨ OtherAccessible hf s r ∨ DelAccess s r ∨
      (PendStep A c p s.g s'.g ∧ s.g.PendReach r)) {z : Nat}
    (hz : OwnedReach s'.g.V.heap s'.g.L (fun _ => True) roots z) :
    s.g.V.heap z = none ∨ OtherAccessible hf s z ∨ DelAccess s z ∨
      (PendStep A c p s.g s'.g ∧ s.g.PendReach z) :=
  h.reach_back_gen hsh hcq (R := DelAccess s) (fun hy ho hlt => .edge hy ho hlt trivial) hroots hz

/-- What owning edges reach after another thread's step, from roots that
were absent before it or that the other threads reached or were
deleting before it, was absent before it, or reached or being deleted
from before it: the step stores only what the other threads reach, or,
for an operation in flight's own step, what the operation reaches
(`GState.OpReach`), which they reach as well (`hpa`: what the operations
expose the threads reach, `GState.PendReach.accessible`). -/
theorem OtherStep.reach_back {c p : Nat → Nat} {s s' : RunState} (h : OtherStep A Ψ Q hf c p s s')
    (hsh : s.g.DelShape) (hpa : PendStep A c p s.g s'.g → ∀ x, s.g.PendReach x → Accessible hf s x)
    {roots : Nat → Prop}
    (hroots : ∀ r, roots r → s.g.V.heap r = none ∨ Accessible hf s r ∨ DelAccess s r) {z : Nat}
    (hz : OwnedReach s'.g.V.heap s'.g.L (fun _ => True) roots z) :
    s.g.V.heap z = none ∨ Accessible hf s z ∨ DelAccess s z := by
  obtain ⟨he, hcm, -, -, -, hstore, -⟩ := h
  induction hz with
  | root hr => exact hroots _ hr
  | @edge y z o' _ ho' hlt _ ih =>
    by_cases hg : ((s.g.V.heap y).map fun o => o.2.refs.count z).getD 0 < o'.2.refs.count z
    · rcases hstore y o' z ho' hg with h | h | ⟨hp, op, hop, -, hx⟩
      · exact .inl h
      · exact .inr (.inl h.accessible)
      · exact .inr (.inl (hpa hp z (GState.OpReach.pendReach hop hx)))
    cases ho : s.g.V.heap y with
    | none =>
      rw [ho] at hg; simp only [Option.map_none, Option.getD_none, Nat.not_lt] at hg; omega
    | some o =>
      rw [ho] at hg ih
      simp only [Option.map_some, Option.getD_some, Nat.not_lt] at hg
      rcases he.owning_back hsh ho ho' (z := z) with hle | hgt
      · by_cases hcz : 0 < c z
        · exact .inr (.inl (.root (.inl (by have := hcm z; omega))))
        have hlt' : s.g.L.count (.stale y z) < o.2.refs.count z := by omega
        rcases ih with h0 | ih | ih
        · cases h0
        · exact .inr (.inl (.edge ih ho hlt' trivial))
        · exact .inr (.inr (.edge ih ho hlt' trivial))
      · omega

/-- What the other threads reach after another thread's step was absent
before it, or reached or being deleted from before it: the step
acquires and stores only what they reach, or, for an operation in
flight's own step, what the operation reaches, which they reach as well
(`hpa`), and a persistent object off the deletion list after it was
persistent and off it before (a deletion frees what it takes off; a
marking writes no persistent count). -/
theorem OtherStep.accessible_back {c p : Nat → Nat} {s s' : RunState}
    (h : OtherStep A Ψ Q hf c p s s') (hsh : s.g.DelShape)
    (hpa : PendStep A c p s.g s'.g → ∀ x, s.g.PendReach x → Accessible hf s x) {z : Nat}
    (hz : Accessible hf s' z) :
    s.g.V.heap z = none ∨ Accessible hf s z ∨ DelAccess s z := by
  have hheld := h.1.held
  refine h.reach_back hsh hpa (fun r hr => ?_) hz
  rcases hr with hr | ⟨⟨o', ho', h0⟩, hrD⟩
  · rw [h.mine_eq, hheld] at hr
    by_cases h' : s.mine r + hf r < s.g.held r
    · exact .inr (.inl (.root (.inl h')))
    · have hp : 0 < p r := by omega
      rcases h.access_acquired r hp with h0 | ha | ⟨-, hda⟩ | ⟨hw, -⟩ | ⟨hc, -⟩ | ⟨hps, op, hop, -, hx⟩
      · exact .inl h0
      · exact .inr (.inl ha.accessible)
      · exact .inr (.inr hda)
      · rw [h.step.zero_of_marks hw.marks_ne] at hp; exact absurd hp (Nat.lt_irrefl 0)
      · rw [h.step.zero_of_marks hc.marks_ne] at hp; exact absurd hp (Nat.lt_irrefl 0)
      · exact .inr (.inl (hpa hps r (GState.OpReach.pendReach hop hx)))
  · by_cases e : s'.g.V.heap r = s.g.V.heap r
    · rw [e] at ho'
      refine .inr (.inl (.root (.inr ⟨⟨o', ho', h0⟩, fun hr => ?_⟩)))
      have := h.1.D_back hr hrD; rw [e, ho'] at this; cases this
    · rcases h.access_heap r e with h0' | ha | ⟨-, hda⟩ | ⟨hw, -⟩ | ⟨hc, -⟩ | ⟨hps, op, hop, -, hx⟩
      · exact .inl h0'
      · exact .inr (.inl ha.accessible)
      · exact .inr (.inr hda)
      · exact absurd (ho'.trans (hw.persistent_back ho' h0).symm) e
      · exact absurd (ho'.trans (hc.persistent_back ho' h0).symm) e
      · exact .inr (.inl (hpa hps r (GState.OpReach.pendReach hop hx)))

/-- What is being deleted from after another thread's step was being
deleted from, or reached by the other threads, before it
(`OtherStep.newD`). -/
theorem OtherStep.delAccess_back {c p : Nat → Nat} {s s' : RunState}
    (h : OtherStep A Ψ Q hf c p s s') (hsh : s.g.DelShape)
    (hpa : PendStep A c p s.g s'.g → ∀ x, s.g.PendReach x → Accessible hf s x) {z : Nat}
    (hz : DelAccess s' z) :
    s.g.V.heap z = none ∨ Accessible hf s z ∨ DelAccess s z :=
  h.reach_back hsh hpa (fun r hr => by
    by_cases hrD : r ∈ s.g.D
    · exact .inr (.inr (.root hrD))
    · exact .inr (h.newD hsh hr hrD)) hz

/-- What the other threads reach through the references they use after
another thread's step that keeps the markings was absent before it, or
so reached or being deleted from before it, or, for an operation in
flight's own step, exposed by the operations before it (an operation's
step publishes what it parked or acquired: an edge writer's `finish`
returns its destination, an acquisition's `commit` its target): as
`accessible_back`, the markings' parked references the same. Where the
operations' exposure is no marking's (`Discipline.pendPublic`), the
last case gives what the first three do for a marking's reservations. -/
theorem OtherStep.otherAccessible_back {c p : Nat → Nat} {s s' : RunState}
    (h : OtherStep A Ψ Q hf c p s s') (hsh : s.g.DelShape) {D : List Nat}
    (hmk : s'.g.marks = s.g.marks.map (Marking.unmark D)) {z : Nat}
    (hz : OtherAccessible hf s' z) :
    s.g.V.heap z = none ∨ OtherAccessible hf s z ∨ DelAccess s z ∨
      (PendStep A c p s.g s'.g ∧ s.g.PendReach z) := by
  have hheld := h.1.held
  have hmh : ∀ q, s'.g.markHeld q = s.g.markHeld q := GState.markHeld_unmark hmk
  refine h.otherReach_back hsh (h.unparked_of_unmark hmk) (fun r hr => ?_) hz
  rcases hr with hr | ⟨⟨o', ho', h0⟩, hrD⟩
  · rw [h.mine_eq, hheld] at hr
    by_cases h' : s.mine r + hf r + s.g.parkedHeld r + s.g.L.count (.incPending r) < s.g.held r
    · exact .inr (.inl (.root (.inl h')))
    by_cases hp : 0 < p r
    · rcases h.access_acquired r hp with h0 | ha | ⟨-, hda⟩ | ⟨hw, -⟩ | ⟨hc, -⟩ | ⟨hps, op, hop, -, hx⟩
      · exact .inl h0
      · exact .inr (.inl ha)
      · exact .inr (.inr (.inl hda))
      · rw [h.step.zero_of_marks hw.marks_ne] at hp; exact absurd hp (Nat.lt_irrefl 0)
      · rw [h.step.zero_of_marks hc.marks_ne] at hp; exact absurd hp (Nat.lt_irrefl 0)
      · exact .inr (.inr (.inr ⟨hps, GState.OpReach.pendReach hop hx⟩))
    rcases h.pend_eq with e | hps
    · have := GState.parkedHeld_of hmh e r; have := h.step.incPending_eq hsh e r; omega
    · refine .inr (.inr (.inr ⟨hps, .root ?_⟩))
      simp only [GState.parkedHeld] at hr h'
      have := hmh r
      by_cases hph : s'.g.pendHeld r < s.g.pendHeld r
      · exact .inl (by omega)
      · exact hps.incPending_drop (by omega)
  · by_cases e : s'.g.V.heap r = s.g.V.heap r
    · rw [e] at ho'
      refine .inr (.inl (.root (.inr ⟨⟨o', ho', h0⟩, fun hr => ?_⟩)))
      have := h.1.D_back hr hrD; rw [e, ho'] at this; cases this
    · rcases h.access_heap r e with h0' | ha | ⟨-, hda⟩ | ⟨hw, -⟩ | ⟨hc, -⟩ | ⟨hps, op, hop, -, hx⟩
      · exact .inl h0'
      · exact .inr (.inl ha)
      · exact .inr (.inr (.inl hda))
      · exact absurd (ho'.trans (hw.persistent_back ho' h0).symm) e
      · exact absurd (ho'.trans (hc.persistent_back ho' h0).symm) e
      · exact .inr (.inr (.inr ⟨hps, GState.OpReach.pendReach hop hx⟩))

/-- What is being deleted from after another thread's step was being
deleted from, or reached by the other threads through the references
they use, before it (`OtherStep.newD_other`), or, for an operation in
flight's own step, exposed by the operations. -/
theorem OtherStep.delAccess_other {c p : Nat → Nat} {s s' : RunState}
    (h : OtherStep A Ψ Q hf c p s s') (hsh : s.g.DelShape) (hcq : ∀ q, 0 < c q →
      s.mine q + hf q + s.g.parkedHeld q + s.g.L.count (.incPending q) < s.g.held q ∨
        (PendStep A c p s.g s'.g ∧ s.g.PendReach q))
    {z : Nat} (hz : DelAccess s' z) :
    s.g.V.heap z = none ∨ OtherAccessible hf s z ∨ DelAccess s z ∨
      (PendStep A c p s.g s'.g ∧ s.g.PendReach z) :=
  h.otherReach_back hsh hcq (fun r hr => by
    by_cases hrD : r ∈ s.g.D
    · exact .inr (.inr (.inl (.root hrD)))
    · exact (h.newD_other hsh hcq hr hrD).elim (.inr ∘ .inl) (.inr ∘ .inr ∘ .inl)) hz

/-- **A split marking's step keeps the reservations private**: what it
leaves reserved was reserved and private before it, and what it
reserves is checked private after the parking (`MarkSplit.start`); the
references a finished marking returns reach nothing still reserved
(`MarkSplit.finish`); it changes no owning edge and makes nothing
persistent. -/
theorem MarkSplit.reservedPrivate {s s' : RunState} (hw : MarkSplit A Q s.g s'.g)
    (hm : s'.mine = s.mine)
    (hpriv : ∀ x, s.g.Reserved x → ¬ OtherAccessible hf s x ∧ ¬ DelAccess s x)
    (hcp : ∀ q, s'.g.callParked q ≤ s'.mine q + hf q) {z : Nat}
    (hz : s'.g.Reserved z) : ¬ OtherAccessible hf s' z ∧ ¬ DelAccess s' z := by
  have hheld := hw.held
  have hD := hw.kept.1
  have hroot : ∀ {r : Nat}, ((∃ o, s'.g.V.heap r = some o ∧ o.1.rc = 0) ∧ r ∉ s'.g.D) →
      (∃ o, s.g.V.heap r = some o ∧ o.1.rc = 0) ∧ r ∉ s.g.D := fun ⟨⟨o', ho', h0⟩, hrD⟩ =>
    ⟨⟨o', hw.persistent_back ho' h0, h0⟩, by rw [← hD]; exact hrD⟩
  have hdel : ∀ {x : Nat}, DelAccess s' x → OwnedReach s.g.V.heap s.g.L (fun _ => True) (· ∈ s.g.D) x :=
    fun hx => by have := hw.reach_back hx; rw [hD] at this; exact this
  rcases hw.parking with ⟨hle, hres⟩ | ⟨i, r, -, hmh, hres, -⟩
  · have hback : ∀ {x : Nat}, OtherAccessible hf s' x → OtherAccessible hf s x := fun hx =>
      (hw.reach_back hx).trans_roots fun r hr => .root (by
        rcases hr with hr | hr
        · simp only [GState.parkedHeld] at hr ⊢
          rw [hm, hheld, GState.pendHeld_of_eq hw.pend_eq, hw.incPending_eq] at hr
          have := hle r; exact .inl (by omega)
        · exact .inr (hroot hr))
    rcases hres z hz with hz0 | ⟨hu, hdl⟩
    · have := hpriv z hz0
      exact ⟨fun ha => this.1 (hback ha), fun ha => this.2 (hdel ha)⟩
    · exact ⟨fun ha => hu (ha.unparked hcp), fun ha => hdl (hdel ha)⟩
  · obtain ⟨hz0, hnp⟩ := hres z hz
    have := hpriv z hz0
    refine ⟨fun ha => ?_, fun ha => this.2 (hdel ha)⟩
    have ha' : OwnedReach s.g.V.heap s.g.L (fun _ => True) (fun q =>
        (s.mine q + hf q + s.g.parkedHeld q + s.g.L.count (.incPending q) < s.g.held q ∨
          (∃ o, s.g.V.heap q = some o ∧ o.1.rc = 0) ∧ q ∉ s.g.D) ∨ 0 < r.parked q) z :=
      (hw.reach_back ha).trans_roots fun q hq => .root (by
        rcases hq with hq | hq
        · simp only [GState.parkedHeld] at hq
          rw [hm, hheld, GState.pendHeld_of_eq hw.pend_eq, hw.incPending_eq] at hq
          have := hmh q; have := r.foreign_le q
          by_cases hp : 0 < r.parked q
          · exact .inr hp
          · exact .inl (.inl (by simp only [GState.parkedHeld]; omega))
        · exact .inl (.inr (hroot hq)))
    rcases ha'.or_roots with h1 | h2
    · exact this.1 h1
    · exact hnp h2

/-- **A failed marking's cleanup keeps the reservations private**: what
it leaves reserved was reserved and private before it, the reference it
spends parks no more and is gone, it changes no owning edge and makes
nothing persistent, and its deletion's start releases what it reaches. -/
theorem MarkCleanup.reservedPrivate {c : Nat → Nat} {s s' : RunState} (hc : MarkCleanup A c s.g s'.g)
    (hm : s'.mine = s.mine)
    (hip : ∀ q, s'.g.L.count (.incPending q) = s.g.L.count (.incPending q))
    (hpriv : ∀ x, s.g.Reserved x → ¬ OtherAccessible hf s x ∧ ¬ DelAccess s x) {z : Nat}
    (hz : s'.g.Reserved z) : ¬ OtherAccessible hf s' z ∧ ¬ DelAccess s' z := by
  have hz0 := hc.reserved_back hz
  refine ⟨fun ha => (hpriv z hz0).1 ?_, hc.reserved_notDel (fun x hx => (hpriv x hx).2) hz⟩
  refine (hc.reach_back ha).trans_roots fun r hr => .root ?_
  rcases hr with hr | ⟨⟨o', ho', h0⟩, hrD⟩
  · left; simp only [GState.parkedHeld] at hr ⊢
    rw [hm, hc.held, GState.pendHeld_of_eq hc.pend_eq, hip] at hr
    have := hc.markHeld r; have := hc.consumed_le r; omega
  · right; exact ⟨⟨o', hc.persistent_back ho' h0, h0⟩, fun h => hrD (hc.D_sub h)⟩

/-- Replacing an element of a filtered-in kind by a different one changes the filter. -/
theorem List.filter_set_ne {α : Type} (p : α → Bool) : ∀ (l : List α) (i : Nat) {a b : α},
    l[i]? = some a → p a = true → b ≠ a → (l.set i b).filter p ≠ l.filter p
  | [], _, _, _, h, _, _ => by simp at h
  | c :: t, 0, a, b, h, ha, hne => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h
    simp only [List.set_cons_zero, List.filter_cons, ha]
    by_cases hb : p b = true
    · simp only [hb, ↓reduceIte]; intro e; exact hne (List.cons.inj e).1
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, ↓reduceIte]
      intro e
      have := congrArg List.length e
      have h2 := List.length_filter_le p t
      simp only [List.length_cons] at this; omega
  | c :: t, i + 1, a, b, h, ha, hne => by
    simp only [List.getElem?_cons_succ] at h
    simp only [List.set_cons_succ, List.filter_cons]
    have ih := List.filter_set_ne p t i h ha hne
    split
    · intro e; exact ih (List.cons.inj e).2
    · exact ih

/-- A record iterated is a different record. -/
theorem Marking.iter_ne {H : LeanHeap} {r : Marking} {t : MarkWalk}
    (hst : MarkStep isUnshared markMtRc (r.walk H) t) :
    ({ r with todo := t.todo, cap := t.cap, reqs := t.reqs, done := t.done } : Marking) ≠ r := by
  intro e
  have htd : t.todo = r.todo := congrArg Marking.todo e
  have hdn : t.done = r.done := congrArg Marking.done e
  cases hst with
  | skip h1 => simp only [Marking.walk] at h1 htd; rw [h1] at htd; simp at htd
  | mark h1 _ _ _ =>
    rw [(MarkWalk.foldl_push _ _).2.1] at hdn
    have := congrArg List.length hdn
    simp only [Marking.walk, List.length_append, List.length_singleton] at this
    omega

/-- **A split marking's step on another thread's record writes apart from
the call's own reservation**: what it writes the counts of (`N`) is among what
its record reserves, which is none of what the call's records reserve. -/
theorem MarkSplit.callFree {Q : Nat → Prop} {s s' : GState} (h : MarkSplit A Q s s')
    (hcm : s'.marks.filter (·.byCall) = s.marks.filter (·.byCall))
    (hdisj : (s.marks.flatMap Marking.res).Nodup) {x : Nat} (hx : s.CallReserved x) :
    ∃ N, MarkSplit.Writes A Q s s' N ∧ x ∉ N := by
  obtain ⟨c, hc, hcb, hxc⟩ := hx
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hc
  -- a record the step iterates is not the call's: its record changes
  have hnot : ∀ {i : Nat} {r r' : Marking}, s.marks[i]? = some r → r' ≠ r → r'.byCall = r.byCall →
      s'.marks = s.marks.set i r' → ∀ y ∈ r.res, y ≠ x := by
    intro i r r' hi hne hb hmk y hy e
    subst e
    have hij : i = j := Classical.byContradiction fun hij =>
      flatMap_nodup_disj Marking.res s.marks hdisj hi hj hij y hy hxc
    subst hij
    rw [hi] at hj; cases hj
    exact List.filter_set_ne (·.byCall) s.marks i hi hcb hne (by rw [← hmk]; exact hcm)
  cases h with
  | start _ _ _ _ _ _ hV hrd _ hL => exact ⟨[], .nil hV hrd hL, List.not_mem_nil⟩
  | finish _ _ _ _ hV hrd _ hL => exact ⟨[], .nil hV hrd hL, List.not_mem_nil⟩
  | @step i r t y rest S hi _ he hst' _ hy _ hMW _ _ _ _ _ _ hmk =>
    exact ⟨_, MarkSplit.Writes.iter (List.mem_of_getElem? hi) he hst' (by assumption) hy (by assumption)
      hMW (by assumption), fun hxN => hnot hi (Marking.iter_ne hst') rfl hmk x (hy x hxN).1 rfl⟩
  | @fail i r t y rest S k hi hfl he hst' _ _ hy _ hMW _ _ _ _ _ _ hmk =>
    have hne : ({ r with todo := [], cap := 0, reqs := t.reqs.take k, done := t.done, failed := true } :
        Marking) ≠ r := fun e => by have := congrArg Marking.failed e; simp [hfl] at this
    exact ⟨_, MarkSplit.Writes.iter (List.mem_of_getElem? hi) he hst' (by assumption) hy (by assumption)
      hMW (by assumption), fun hxN => hnot hi hne rfl hmk x (hy x hxN).1 rfl⟩

/-- **A split marking's step on another thread's record leaves the call's own
reservation as it is**: it writes only what its record reserves, apart from what the
call's record reserves, and keeps every `stale` entry of an allocated object. -/
theorem MarkSplit.callFrame {Q : Nat → Prop} {s s' : GState} (h : MarkSplit A Q s s')
    (hcm : s'.marks.filter (·.byCall) = s.marks.filter (·.byCall))
    (hdisj : (s.marks.flatMap Marking.res).Nodup) {x : Nat} (hx : s.CallReserved x)
    (hlive : (s.V.heap x).isSome) :
    s'.V.heap x = s.V.heap x ∧ ∀ z, s'.L.count (.stale x z) = s.L.count (.stale x z) := by
  obtain ⟨N, hW, hxN⟩ := h.callFree hcm hdisj hx
  exact ⟨hW.heap_eq hxN, fun z => hW.ledger.1.stale (h.isSome hlive) z⟩

/-- A split marking's step writing the counts of `N` keeps every byte of an
object not in `N`, in a laid-out heap: it writes only the count words of `N`,
each apart from every other object. -/
theorem MarkSplit.Writes.agree {Q : Nat → Prop} {X : Nat → Prop} {s s' : GState} {N : List Nat}
    (h : MarkSplit.Writes A Q s s' N) (hlay : s.V.heap.LaidOff A X s.rd) {x : Nat} {o : Obj}
    (ho : s.V.heap x = some o) (hx : x ∉ N) : Agree s.rd s'.rd x o.extent := fun b h1 h2 =>
  h.2.2.1.2.1 b fun c hc => by
    obtain ⟨-, -, -, ⟨oc, hoc, -⟩, -⟩ := h.2.1 c hc
    have hne : x ≠ c := fun e => hx (e ▸ hc)
    rcases hlay.apart_obj hoc (n := 4) (by have := (hlay.2.1 c oc hoc).2; omega) x o ho hne with
      h | h <;> omega

/-- **A split marking's step on another thread's record keeps the bytes of the
call's own reservation**, the reservations disjoint (`hdisj`) and the heap laid out
(`MarkSplit.callFree`,
`MarkSplit.Writes.agree`). -/
theorem MarkSplit.callBytes {Q : Nat → Prop} {X : Nat → Prop} {s s' : GState}
    (h : MarkSplit A Q s s') (hcm : s'.marks.filter (·.byCall) = s.marks.filter (·.byCall))
    (hdisj : (s.marks.flatMap Marking.res).Nodup) (hlay : s.V.heap.LaidOff A X s.rd) {x : Nat}
    (hx : s.CallReserved x) {o : Obj} (ho : s.V.heap x = some o) : Agree s.rd s'.rd x o.extent :=
  let ⟨_, hW, hxN⟩ := h.callFree hcm hdisj hx
  hW.agree hlay ho hxN

/-- **Another thread's step leaves the call's own reservation as it is**: only a
marking's step or a failed record's cleanup changes a reserved object, a marking's
step on another record writes apart from the call's (`MarkSplit.callFrame`), and a
cleanup changes none a record in progress reserves. -/
theorem OtherStep.callFrame {c p : Nat → Nat} {s s' : RunState} (h : OtherStep A Ψ Q hf c p s s')
    (hd : Discipline Q hf s) {x : Nat} (hx : s.g.CallReserved x) :
    s'.g.V.heap x = s.g.V.heap x ∧ ∀ z, s'.g.L.count (.stale x z) = s.g.L.count (.stale x z) := by
  have hr := hx.reserved
  by_cases hchg : s.g.Changed s'.g x ∨
      (∃ z, s'.g.L.count (.stale x z) ≠ s.g.L.count (.stale x z)) ∨ (x ∈ s'.g.D ∧ x ∉ s.g.D)
  · rcases h.reserved x hr hchg with hw | ⟨-, hn⟩
    · exact hw.callFrame h.callMarks hd.disjoint hx (hd.reservedLive x hr)
    · obtain ⟨c, hc, hcb, hxc⟩ := hx
      exact absurd hxc (hn c hc (hd.callMark c hc hcb).1)
  · simp only [not_or, not_exists, Classical.not_not] at hchg
    exact ⟨Classical.byContradiction fun e => hchg.1 (.inl e), hchg.2.1⟩

/-- **Another thread's step keeps the bytes of the call's own
reservation**, from a state of the discipline (its reservations disjoint,
`Discipline.disjoint`) in a laid-out heap: a byte change of a reserved object is a
marking's step (`OtherStep.reserved`), which on another thread's record writes
apart from the call's (`MarkSplit.callBytes`), or a failed record's cleanup,
which changes none a record in progress reserves. -/
theorem OtherStep.callBytes {X : Nat → Prop} {c p : Nat → Nat} {s s' : RunState}
    (h : OtherStep A Ψ Q hf c p s s') (hd : Discipline Q hf s) (hlay : s.g.V.heap.LaidOff A X s.g.rd)
    {x : Nat} (hx : s.g.CallReserved x) {o : Obj} (ho : s.g.V.heap x = some o) :
    Agree s.g.rd s'.g.rd x o.extent := by
  refine Classical.byContradiction fun hne => ?_
  rcases h.reserved x hx.reserved (.inl (.inr ⟨o, ho, hne⟩)) with hw | ⟨-, hn⟩
  · exact hne (hw.callBytes h.callMarks hd.disjoint hlay hx ho)
  · obtain ⟨c, hc, hcb, hxc⟩ := hx
    exact hn c hc (hd.callMark c hc hcb).1 hxc

/-- Another thread's step keeps what the call's own reservation reaches inside it. -/
theorem OtherStep.callReach {c p : Nat → Nat} {s s' : RunState} (h : OtherStep A Ψ Q hf c p s s')
    (hd : Discipline Q hf s) {r : Marking} (hr : r ∈ s.g.marks) (hb : r.byCall = true) {x : Nat}
    (hx : OwnedReach s.g.V.heap s.g.L (· ∈ r.res) (fun q => 0 < r.parked q ∧ q ∈ r.res) x) :
    OwnedReach s'.g.V.heap s'.g.L (· ∈ r.res) (fun q => 0 < r.parked q ∧ q ∈ r.res) x := by
  have hin : ∀ {y}, OwnedReach s.g.V.heap s.g.L (· ∈ r.res) (fun q => 0 < r.parked q ∧ q ∈ r.res) y →
      y ∈ r.res := fun hy => by
    cases hy with
    | root h => exact h.2
    | edge _ _ _ hP => exact hP
  induction hx with
  | root h0 => exact .root h0
  | @edge y z o hy ho hlt hP ih =>
    obtain ⟨e1, e2⟩ := h.callFrame hd ⟨r, hr, hb, hin hy⟩
    exact .edge ih (by rw [e1]; exact ho) (by rw [e2]; exact hlt) hP

/-- **Another thread's step keeps the reservations private.** -/
theorem OtherStep.reservedPrivate {c p : Nat → Nat} {s s' : RunState} (h : OtherStep A Ψ Q hf c p s s')
    (hd : Discipline Q hf s) {z : Nat} (hz : s'.g.Reserved z) :
    ¬ OtherAccessible hf s' z ∧ ¬ DelAccess s' z := by
  rcases h.step.marks_or with ⟨D, hmk⟩ | ⟨hw, -⟩ | hc
  · have hz0 : s.g.Reserved z := (GState.reserved_unmark hmk z).1 hz
    obtain ⟨hna, hnd⟩ := hd.reservedPrivate z hz0
    have hlz := hd.reservedLive z hz0
    have hnot : ∀ {P : Prop}, (s.g.V.heap z = none ∨ OtherAccessible hf s z ∨ DelAccess s z ∨
        (PendStep A c p s.g s'.g ∧ s.g.PendReach z)) → P :=
      fun h' => by
        rcases h' with h0 | ha | ha | ⟨-, ha⟩
        · rw [h0] at hlz; cases hlz
        · exact absurd ha hna
        · exact absurd ha hnd
        · exact absurd hz0 (hd.pendPublic z ha).2
    exact ⟨fun ha => hnot (h.otherAccessible_back hd.deletions hmk ha),
      fun ha => hnot (h.delAccess_other hd.deletions (h.unparked_of_unmark hmk) ha)⟩
  · exact hw.reservedPrivate h.mine_eq hd.reservedPrivate
      (fun q => by rw [GState.callParked_congr h.callMarks, h.mine_eq]; exact hd.callParked q) hz
  · exact hc.reservedPrivate h.mine_eq (h.step.incPending_eq hd.deletions hc.pend_eq)
      hd.reservedPrivate hz

/-- What a step marks after it was marked before it, or reserved: a
split marking's step marks only what its marking reserves. -/
theorem EnvStep.marked_back {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : GState}
    (h : EnvStep A Ψ Q hf c p s s') {x : Nat} (hx : s'.Marked x) : s.Marked x ∨ s.Reserved x := by
  rcases h.marks_or with ⟨D, hmk⟩ | ⟨hw, -⟩ | hc
  · exact .inl (GState.marked_unmark hmk hx).1
  · obtain ⟨N, hW, hN⟩ := hw.marked_fwd
    exact (hN x hx).imp id fun hxN => (hW.2.1 x hxN).2.2.1
  · exact .inl (hc.marked.1 hx)

/-- What is marked and being deleted after a step was being deleted
before it: a deletion's start unmarks what it puts on the list. -/
theorem EnvStep.marked_D {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : GState}
    (h : EnvStep A Ψ Q hf c p s s') {x : Nat} (hx : s'.Marked x) (hxD : x ∈ s'.D) : x ∈ s.D := by
  have hD : s'.D = s.D → x ∈ s.D := fun e => e ▸ hxD
  cases h with
  | prim h => exact hD h.2.2.1
  | mark _ _ h _ _ _ => exact hD h
  | assumed _ _ _ _ _ _ h _ _ _ _ _ _ _ _ _ => exact hD h
  | write _ _ _ _ _ _ _ _ _ _ _ _ h _ _ => exact hD h
  | del _ _ _ hmk => exact absurd hxD (GState.marked_unmark hmk hx).2
  | alloc h => exact hD h.kept.2.1
  | slot _ _ _ _ _ _ _ _ _ h _ => exact hD h
  | walk h => exact hD h.kept.1
  | update h => exact hD h.D
  | pending h => exact hD h.kept.1
  | cleanup h =>
    cases h with
    | spendLive _ _ _ hp => exact hD hp.2.2.1
    | spendDel _ _ _ _ _ _ _ hm =>
      obtain ⟨q', hq', hxq⟩ := hx
      rw [hm] at hq'
      obtain ⟨q, -, rfl⟩ := List.mem_map.mp hq'
      exact absurd hxD (of_decide_eq_true (List.mem_filter.mp hxq).2)
    | release _ _ _ _ e => subst e; exact hxD
    | erase _ _ _ _ _ e => subst e; exact hxD

/-! ### The call's own marking keeps the discipline -/

theorem List.mem_set_of_ne {α : Type} {l : List α} {i j : Nat} {a c : α} (hj : l[j]? = some c)
    (hij : j ≠ i) : c ∈ l.set i a :=
  List.mem_iff_getElem?.mpr ⟨j, by rw [List.getElem?_set_ne (Ne.symm hij)]; exact hj⟩

theorem List.mem_set_self_of {α : Type} {l : List α} {i : Nat} {a b : α} (hi : l[i]? = some a) :
    b ∈ l.set i b := by
  obtain ⟨h, -⟩ := List.getElem?_eq_some_iff.mp hi
  exact List.mem_iff_getElem?.mpr ⟨i, List.getElem?_set_self h⟩

/-- A split marking's step for fewer protected objects is one for more, when what it
marks was reserved, so off the more, and what it starts reserving is off them
when unreached by the threads' unparked references. -/
theorem MarkSplit.lift {Q Q' : Nat → Prop} {s s' : GState} (h : MarkSplit A Q s s')
    (hres : ∀ x, s.Reserved x → ¬ Q' x)
    (hnew : ∀ x, ¬ Q x → ¬ s'.UnparkedReach x → ¬ Q' x) : MarkSplit A Q' s s' := by
  cases h with
  | start h1 h2 h3 h4 h5 h6 =>
    apply MarkSplit.start h1 h2 h3 h4 h5
      (fun x hx => ⟨hnew x (h6 x hx).1 (h6 x hx).2.2.2.1, (h6 x hx).2⟩) <;> assumption
  | @step i r t y rest S h1 h2 h3 h4 h5 h6 =>
    apply MarkSplit.step h1 h2 h3 h4 h5
      (fun y hy => ⟨(h6 y hy).1, hres y ⟨r, List.mem_of_getElem? h1, (h6 y hy).1⟩, (h6 y hy).2.2⟩)
      <;> assumption
  | @fail i r t y rest S k h1 h2 h3 h4 h5 h6 h7 =>
    apply MarkSplit.fail h1 h2 h3 h4 h5 h6
      (fun y hy => ⟨(h7 y hy).1, hres y ⟨r, List.mem_of_getElem? h1, (h7 y hy).1⟩, (h7 y hy).2.2⟩)
      <;> assumption
  | finish h1 h2 h3 h4 => apply MarkSplit.finish h1 h2 h3 h4 <;> assumption

/-- A split marking's step keeps the `stale` entries of what is allocated after it. -/
theorem MarkSplit.stale_eq {Q : Nat → Prop} {s s' : GState} (h : MarkSplit A Q s s') {y : Nat}
    (hy : (s'.V.heap y).isSome) (z : Nat) : s'.L.count (.stale y z) = s.L.count (.stale y z) := by
  rcases h.marked with ⟨N, hW, -, -⟩ | ⟨-, -, -, -, -, -, -, -, hL, -⟩
  · exact hW.ledger.1.stale hy z
  · rw [hL]

/-- A split marking's step keeps every body. -/
theorem MarkSplit.body_eq {Q : Nat → Prop} {s s' : GState} (h : MarkSplit A Q s s') {a : Nat}
    {o o' : Obj} (ho : s.V.heap a = some o) (ho' : s'.V.heap a = some o') : o'.2 = o.2 := by
  rcases h.marked with ⟨N, hW, -, -⟩ | ⟨-, -, -, -, -, -, hV, -, -, -⟩
  · exact hW.body ho ho'
  · rw [hV, ho] at ho'; cases ho'; rfl

/-- A split marking's step gains no edge: it writes counts alone. -/
theorem MarkSplit.noGain {Q : Nat → Prop} {s s' : GState} (h : MarkSplit A Q s s') (x : Nat) :
    s.NoGain s' x := GState.NoGain.of_body fun y o' hy => by
  rcases h.marked with ⟨N, hW, -, -⟩ | ⟨-, -, -, -, -, -, hV, -, -, -⟩
  · rw [hW.2.2.1.1] at hy
    obtain ⟨o₀, h₀, hb, -⟩ := LeanHeap.markRc_some hy
    exact ⟨o₀, h₀, hb⟩
  · rw [hV] at hy; exact ⟨o', hy, rfl⟩

/-- A split marking's step keeps each object's persistent count: it writes the
counts of what it marks, unshared ones. -/
theorem MarkSplit.persistent_fwd {Q : Nat → Prop} {s s' : GState} (h : MarkSplit A Q s s')
    {r : Nat} {o : Obj} (ho : s.V.heap r = some o) (h0 : o.1.rc = 0) : s'.V.heap r = some o := by
  obtain ⟨N, hW⟩ := h.writes
  by_cases hrN : r ∈ N
  · obtain ⟨-, -, -, ⟨o₁, ho₁, hu, -⟩, -⟩ := hW.2.1 r hrN
    rw [ho] at ho₁; cases ho₁
    simp [isUnshared, h0, Layout.rcStuckSt, Layout.intMin, Layout.rcIncMax] at hu
  · rw [hW.heap_eq hrN]; exact ho

/-- A split marking's step keeps a shared object shared: it writes the
counts of what it marks, unshared ones. -/
theorem MarkSplit.shared_fwd {Q : Nat → Prop} {s s' : GState} (h : MarkSplit A Q s s')
    {x : Nat} {o : Obj} (ho : s.V.heap x = some o) (hu : isUnshared o.1.rc = false) :
    s'.V.heap x = some o := by
  obtain ⟨N, hW⟩ := h.writes
  by_cases hxN : x ∈ N
  · obtain ⟨-, -, -, ⟨o₁, h₁, hu₁, -⟩, -⟩ := hW.2.1 x hxN
    rw [ho] at h₁; cases h₁; rw [hu] at hu₁; cases hu₁
  · rw [hW.heap_eq hxN]; exact ho

/-- **A split marking's step keeps the lenders' objects**: it frees nothing,
keeps every body, persistent count and `stale` entry, and the deletion list. -/
theorem MarkSplit.pendKept {Q : Nat → Prop} {s s' : GState} (h : MarkSplit A Q s s')
    (hw : s.PendingWF) : s.PendKept s' := by
  intro op hop y hy o ho
  obtain ⟨o', ho'⟩ := Option.isSome_iff_exists.mp (h.isSome (x := y) (by rw [ho]; rfl))
  refine ⟨⟨o', ho', h.body_eq ho ho', fun h0 => ?_, fun hwn h0' => ?_⟩, ?_,
    fun z => h.stale_eq (by rw [ho']; rfl) z⟩
  · rw [h.persistent_fwd ho h0] at ho'; cases ho'; exact h0
  · -- a window's ref is shared, which a marking does not write
    cases op with
    | refGet x w b l =>
      simp only [PendingOp.getWord?] at hwn
      split at hwn
      · next e =>
        subst e
        obtain ⟨-, -, ⟨h₀, size, hx, hxs, -⟩, -⟩ := hw.lender _ hop
        rw [hx] at ho; cases ho
        rw [h.shared_fwd hx hxs] at ho'; cases ho'; exact h0'
      · cases hwn
    | _ => simp [PendingOp.getWord?] at hwn
  · rw [h.kept.1]
    exact (hw.lender _ hop).keptAt_notD hy


/-- **The call's own step keeps a surviving shared object shared**: an RC
primitive moves counts (`RCMove`), an allocator's step adds or removes
unshared entries, an update writes an unshared object, a thunk's or a
ref's slot write keeps the header, and a marking's step writes unshared counts
alone (`MarkSplit.shared_fwd`). -/
theorem OwnStepM.shared_fwd {Q Qm : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : OwnStepM A Ψ Q Qm hf c p s s') {x : Nat} {o o' : Obj}
    (ho : s.g.V.heap x = some o) (ho' : s'.g.V.heap x = some o') (hu : isUnshared o.1.rc = false) :
    isUnshared o'.1.rc = false := by
  cases h with
  | prim hp => obtain ⟨fresh, hmv⟩ := hp.1.rcMove; exact hmv.shared_fwd ho ho' hu
  | alloc ha =>
    rcases ha.heap x with e | ⟨hn, -⟩ | ⟨-, -, hn, -⟩
    · rw [e, ho] at ho'; cases ho'; exact hu
    · rw [ho] at hn; cases hn
    · rw [ho'] at hn; cases hn
  | @update y oy oy' hup =>
    by_cases e : x = y
    · subst e; rw [hup.obj] at ho; cases ho; rw [hup.guard.unshared] at hu; cases hu
    · rw [hup.heap_ne e, ho] at ho'; cases ho'; exact hu
  | @thunk y oy b obj _ _ _ _ _ _ _ view =>
    have hH : s'.g.V.heap = s.g.V.heap.set y (oy.1, b) := by rw [view]
    rw [hH] at ho'
    by_cases e : x = y
    · subst e; simp [LeanHeap.set] at ho'; rw [ho] at obj; cases obj; rw [← ho']; exact hu
    · simp [LeanHeap.set, e] at ho'; rw [ho] at ho'; cases ho'; exact hu
  | @refx y oy b hr =>
    have hH : s'.g.V.heap = s.g.V.heap.set y (oy.1, b) := by rw [hr.view]
    rw [hH] at ho'
    by_cases e : x = y
    · subst e; simp [LeanHeap.set] at ho'; have := hr.obj; rw [ho] at this; cases this; rw [← ho']; exact hu
    · simp [LeanHeap.set, e] at ho'; rw [ho] at ho'; cases ho'; exact hu
  | walk hw => rw [hw.shared_fwd ho hu] at ho'; cases ho'; exact hu

/-- **A split marking's step keeps the operations in flight well formed**, those
kept (`MarkSplit.pendKept`), the pending increments and edges. -/
theorem MarkSplit.pendWF {Q : Nat → Prop} {s s' : GState} (h : MarkSplit A Q s s')
    (hw : s.PendingWF) (hp : s'.pend = s.pend) : s'.PendingWF := by
  have hpl : (∀ a, s'.L.count (.incPending a) = s.L.count (.incPending a)) ∧
      ∀ y z, s'.L.count (.edgeInc y z) = s.L.count (.edgeInc y z) := by
    rcases h.marked with ⟨N, hW, -, -⟩ | ⟨-, -, -, -, -, -, -, -, hL, -⟩
    · exact ⟨fun a => hW.ledger.1.incPending a, fun y z => hW.ledger.1.edgeInc y z⟩
    · rw [hL]; exact ⟨fun _ => rfl, fun _ _ => rfl⟩
  have hk := h.pendKept hw
  exact hw.step_eq hp hpl.1 (fun op hop y hy o ho =>
    ⟨hk.body hop (op.nodes_keptAt _ hy) ho, (hk op hop y (op.nodes_keptAt _ hy) o ho).2.1,
      (hk op hop y (op.nodes_keptAt _ hy) o ho).2.2, hpl.2 y⟩)
    (fun x w b l hm' o ho => hk.window (by rw [← hp]; exact hm') hm' ho)
    fun _ _ _ _ _ y o _ ho hu => ⟨o, h.shared_fwd ho hu, hu⟩

/-- What is reached by owning edges before a split marking's step is reached after it:
it keeps every edge and `stale` entry. -/
theorem MarkSplit.reach_fwd {Q : Nat → Prop} {s s' : GState} (h : MarkSplit A Q s s')
    {P roots : Nat → Prop} {x : Nat} (hx : OwnedReach s.V.heap s.L P roots x) :
    OwnedReach s'.V.heap s'.L P roots x := by
  induction hx with
  | root h0 => exact .root h0
  | @edge y z o _ ho hlt hP ih =>
    obtain ⟨o', ho'⟩ := Option.isSome_iff_exists.mp (h.isSome (x := y) (by rw [ho]; rfl))
    exact .edge ih ho' (by rw [h.stale_eq (by rw [ho']; rfl), h.body_eq ho ho']; exact hlt) hP

/-- What the caller retains through stable slots before a split marking's step it so
retains after it: the step keeps every body and `stale` entry. -/
theorem MarkSplit.stable_fwd {Q : Nat → Prop} {s s' : GState} (h : MarkSplit A Q s s')
    {hf : Nat → Nat} {x : Nat} (hx : StableReach hf s x) : StableReach hf s' x := by
  induction hx with
  | root h0 => exact .root h0
  | @edge y z os _ hos hlt hP ih =>
    obtain ⟨o, ho, rfl⟩ := LeanHeap.stable_some hos
    obtain ⟨q, hq, -⟩ := GState.logHeap_some_inv ho
    obtain ⟨q', hq'⟩ := Option.isSome_iff_exists.mp (h.isSome (x := y) (by rw [hq]; rfl))
    obtain ⟨o', ho', -, -⟩ := GState.logHeap_some hq'
    have hb := GState.logHeap_body h.pend_eq (fun _ _ h1 h2 => h.body_eq h1 h2) ho ho'
    exact .edge ih (LeanHeap.stable_eq_some ho')
      (by rw [h.stale_eq (by rw [hq']; rfl), hb]; exact hlt) hP

/-- What the call's own records reserve after a split marking's step, when still
reserved or marked, they reserved before it: a `finish` of the call's record leaves
nothing reserved or marked its parked references reach. -/
theorem MarkSplit.callReserved_fwd {Q : Nat → Prop} {s s' : GState} (h : MarkSplit A Q s s')
    (hreach : ∀ r ∈ s.marks, r.byCall = true → ∀ x ∈ r.res,
      OwnedReach s.V.heap s.L (fun _ => True) (fun q => 0 < r.parked q) x)
    {x : Nat} (hx : s'.Reserved x ∨ s'.Marked x) (hc : s.CallReserved x) : s'.CallReserved x := by
  obtain ⟨c, hcm, hcb, hxc⟩ := hc
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hcm
  cases h with
  | start _ _ _ _ _ _ _ _ _ _ _ _ _ _ hmk _ =>
    exact ⟨c, by rw [hmk]; exact List.mem_append_left _ hcm, hcb, hxc⟩
  | @step i r t y rest S hi _ _ _ _ _ _ _ _ _ _ _ _ _ hmk =>
    by_cases hji : j = i
    · subst hji; rw [hi] at hj; cases hj
      show ∃ r ∈ _, _; rw [hmk]
      exact ⟨_, List.mem_set_self_of hi, hcb, hxc⟩
    · exact ⟨c, by rw [hmk]; exact List.mem_set_of_ne hj hji, hcb, hxc⟩
  | @fail i r t y rest S k hi _ _ _ _ _ _ _ _ _ _ _ _ _ _ hmk =>
    by_cases hji : j = i
    · subst hji; rw [hi] at hj; cases hj
      show ∃ r ∈ _, _; rw [hmk]
      exact ⟨_, List.mem_set_self_of hi, hcb, hxc⟩
    · exact ⟨c, by rw [hmk]; exact List.mem_set_of_ne hj hji, hcb, hxc⟩
  | @finish i r hi _ _ _ _ _ _ _ _ _ _ _ hmk hnr =>
    by_cases hji : j = i
    · subst hji; rw [hi] at hj; cases hj
      exact absurd (hreach _ (List.mem_of_getElem? hi) hcb x hxc) (hnr x hx)
    · exact ⟨c, by rw [hmk]; exact List.mem_eraseIdx_iff_getElem?.mpr ⟨j, hji, hj⟩, hcb, hxc⟩

/-- What a split marking's step keeping the other threads' records starts reserving is
the call's own record's. -/
theorem MarkSplit.new_reserved {Q : Nat → Prop} {s s' : GState} (h : MarkSplit A Q s s')
    (hoth : s'.marks.filter (fun r => !r.byCall) = s.marks.filter (fun r => !r.byCall))
    {x : Nat} (hx : s'.Reserved x) (hnx : ¬ s.Reserved x) : s'.CallReserved x := by
  obtain ⟨c, hcm, hxc⟩ := hx
  cases h with
  | start _ _ _ _ _ _ _ _ _ _ _ _ _ _ hmk _ =>
    have hcm' := hcm
    rw [hmk] at hcm'
    rcases List.mem_append.mp hcm' with hc | hc
    · exact absurd ⟨c, hc, hxc⟩ hnx
    · rw [List.mem_singleton] at hc
      refine ⟨c, hcm, ?_, hxc⟩
      cases hb : c.byCall
      · rw [hmk, List.filter_append] at hoth
        have := congrArg List.length hoth
        subst hc
        simp only at hb
        simp [hb] at this
      · rfl
  | @step i r t y rest S hi _ _ _ _ _ _ _ _ _ _ _ _ _ hmk =>
    rw [hmk] at hcm
    rcases List.mem_or_eq_of_mem_set hcm with hc | hc
    · exact absurd ⟨c, hc, hxc⟩ hnx
    · subst hc; exact absurd ⟨r, List.mem_of_getElem? hi, hxc⟩ hnx
  | @fail i r t y rest S k hi _ _ _ _ _ _ _ _ _ _ _ _ _ _ hmk =>
    rw [hmk] at hcm
    rcases List.mem_or_eq_of_mem_set hcm with hc | hc
    · exact absurd ⟨c, hc, hxc⟩ hnx
    · subst hc; exact absurd ⟨r, List.mem_of_getElem? hi, hxc⟩ hnx
  | finish _ _ _ _ _ _ _ _ _ _ _ _ hmk _ =>
    rw [hmk] at hcm
    exact absurd ⟨c, List.mem_of_mem_eraseIdx hcm, hxc⟩ hnx

/-- A record after a split marking's step is one before it, its reservation and parked
references kept, or the one it starts, of a `MarkSet` from its root with a parked
reference to it, over the heap and ledger it keeps. -/
theorem MarkSplit.call_fwd {Q : Nat → Prop} {s s' : GState} (h : MarkSplit A Q s s') {r' : Marking}
    (hr' : r' ∈ s'.marks) :
    (∃ r ∈ s.marks, r.byCall = r'.byCall ∧ r.res = r'.res ∧ r.parked = r'.parked) ∨
      (s'.V = s.V ∧ s'.L = s.L ∧ MarkSet isUnshared s.V.heap r'.root r'.res ∧
        0 < r'.parked r'.root) := by
  cases h with
  | start _ _ hp hM _ _ hV _ _ hL _ _ _ _ hmk _ =>
    rw [hmk] at hr'
    rcases List.mem_append.mp hr' with hc | hc
    · exact .inl ⟨r', hc, rfl, rfl, rfl⟩
    · rw [List.mem_singleton] at hc; subst hc; exact .inr ⟨hV, hL, hM, hp⟩
  | @step i r t y rest S hi _ _ _ _ _ _ _ _ _ _ _ _ _ hmk =>
    rw [hmk] at hr'
    rcases List.mem_or_eq_of_mem_set hr' with hc | hc
    · exact .inl ⟨r', hc, rfl, rfl, rfl⟩
    · subst hc; exact .inl ⟨r, List.mem_of_getElem? hi, rfl, rfl, rfl⟩
  | @fail i r t y rest S k hi _ _ _ _ _ _ _ _ _ _ _ _ _ _ hmk =>
    rw [hmk] at hr'
    rcases List.mem_or_eq_of_mem_set hr' with hc | hc
    · exact .inl ⟨r', hc, rfl, rfl, rfl⟩
    · subst hc; exact .inl ⟨r, List.mem_of_getElem? hi, rfl, rfl, rfl⟩
  | finish _ _ _ _ _ _ _ _ _ _ _ _ hmk _ =>
    rw [hmk] at hr'; exact .inl ⟨r', List.mem_of_mem_eraseIdx hr', rfl, rfl, rfl⟩

/-- What a `MarkSet` from an object the call parks a reference to lists is reached
from that reference by owning edges through the set: a visible object has no `stale`
slot (`Discipline.noStale`). -/
theorem Discipline.markReach_own {s : RunState} (hd : Discipline Q hf s) {w : Nat} {M : List Nat}
    {parked : Nat → Nat} (hM : MarkSet isUnshared s.g.V.heap w M) (hw : 0 < parked w)
    (hle : ∀ q, parked q ≤ s.mine q + hf q) {x : Nat} (hx : x ∈ M) :
    OwnedReach s.g.V.heap s.g.L (· ∈ M) (fun q => 0 < parked q ∧ q ∈ M) x := by
  have key : ∀ {c}, MarkReach isUnshared s.g.V.heap w c → c ∈ M →
      OwnedReach s.g.V.heap s.g.L (· ∈ M) (fun q => 0 < parked q ∧ q ∈ M) c := by
    intro c hc
    induction hc with
    | root _ _ => exact fun hm => .root ⟨hw, hm⟩
    | @child a b o ob ha ho hb _ _ ih =>
      intro hbM
      have iha := ih (hM.complete ha)
      have hva : Visible hf s a := iha.mono_P (fun _ _ => trivial)
        (fun q hq => .inl (by have := hle q; have := hq.1; omega))
      exact .edge iha ho (by rw [hd.noStale hva b]; exact List.count_pos_iff.mpr hb) hbM
  exact key (hM.sound x hx) hx

/-- What the call's own marking reserves the call sees, when the call parks at most
its references and its records reach what they reserve from them. -/
theorem RunState.callReserved_visible {s : RunState}
    (hcp : ∀ q, s.g.callParked q ≤ s.mine q + hf q)
    (hcmk : ∀ r ∈ s.g.marks, r.byCall = true → r.failed = false ∧ ∀ x ∈ r.res,
      OwnedReach s.g.V.heap s.g.L (· ∈ r.res) (fun q => 0 < r.parked q ∧ q ∈ r.res) x)
    {x : Nat} (hx : s.g.CallReserved x) : Visible hf s x := by
  obtain ⟨r, hr, hb, hxr⟩ := hx
  have hle : ∀ q, r.parked q ≤ s.mine q + hf q := fun q => by
    have := hcp q
    rw [GState.callParked_eq_filter] at this
    have hfl := (hcmk r hr hb).1
    have hm : r ∈ s.g.marks.filter (·.byCall) := List.mem_filter.mpr ⟨hr, hb⟩
    have := nat_le_sum_of_mem (List.mem_map_of_mem (f := fun r : Marking =>
      if !r.failed then r.parked q else 0) hm)
    simp only [hfl, Bool.not_false, ↓reduceIte] at this; omega
  exact ((hcmk r hr hb).2 x hxr).mono_P (fun _ _ => trivial)
    (fun q hq => .inl (by have := hle q; omega))

/-- **A split marking's step keeps what the operations in flight expose
public**: it keeps the operations and the owning edges, what it marks it
reserved, and what it starts reserving no unparked reference reaches
(`MarkSplit.parking`), while what an operation exposes is so reached
(`GState.PendReach.unparked`). -/
theorem MarkSplit.pendPublic {hf : Nat → Nat} {s s' : RunState} (hw : MarkSplit A Q s.g s'.g)
    (hpp : ∀ x, s.g.PendReach x → ¬ s.g.Marked x ∧ ¬ s.g.Reserved x) (hpw : s'.g.PendingWF)
    (hcom : ∀ q, s'.mine q + hf q + s'.g.markHeld q + s'.g.pendHeld q +
      s'.g.L.count (.incPending q) ≤ s'.g.held q)
    (hcp : ∀ q, s'.g.callParked q ≤ s'.mine q + hf q) {x : Nat} (hx : s'.g.PendReach x) :
    ¬ s'.g.Marked x ∧ ¬ s'.g.Reserved x := by
  have hx0 : s.g.PendReach x :=
    (hw.reach_back hx).trans_roots fun r hr => .root ((GState.pendRoot_of_eq hw.pend_eq r).1 hr)
  refine ⟨fun hm => ?_, fun hr => ?_⟩
  · rcases (EnvStep.walk (Ψ := []) (hf := hf) hw).marked_back hm with h | h
    · exact (hpp x hx0).1 h
    · exact (hpp x hx0).2 h
  · rcases hw.parking with ⟨-, hr1⟩ | ⟨i, r, -, -, hr2, -⟩
    · rcases hr1 x hr with h | ⟨hu, -⟩
      · exact (hpp x hx0).2 h
      · exact hu (GState.PendReach.unparked (s := s') hpw hcom hcp hx)
    · exact (hpp x hx0).2 (hr2 x hr).1

/-- A deletion's step keeps an object off the list shared by count: its
decrement keeps a shared count shared, and it frees only what is on the
list. -/
theorem DelStep.shared_keep {c : Nat → Nat} {s s' : GState} (h : DelStep A c s s') (hsh : s.DelShape)
    {x : Nat} {o : Obj} (ho : s.V.heap x = some o) (hu : isUnshared o.1.rc = false) (hx : x ∉ s.D) :
    ∃ o', s'.V.heap x = some o' ∧ isUnshared o'.1.rc = false := by
  rcases h.heap x with e | ⟨o₁, rc', h₁, h₂, hdec⟩ | e
  · exact ⟨o, by rw [e]; exact ho, hu⟩
  · rw [ho] at h₁; cases h₁
    refine ⟨_, h₂, ?_⟩
    have hu' := Bool.eq_false_iff.mp hu
    rw [Ne, isUnshared_iff] at hu'
    dsimp only
    rcases Int.lt_or_eq_of_le (show o.1.rc ≤ 0 by omega) with hneg | h0
    · obtain ⟨hn', hor, -⟩ := mtMove_decRef hdec hneg
      apply Bool.eq_false_iff.mpr; rw [Ne, isUnshared_iff]; omega
    · have : rc' = o.1.rc := by rw [h0] at hdec; simp [decRef] at hdec; omega
      rw [this]; exact hu
  · exact absurd (h.freed hsh ho e) hx

/-- **Another thread's step keeps a surviving shared object shared**, read
on the ghost heap (`V.heap`): an RC primitive's or a failed marking's
cleanup's count move keeps a multi-threaded count multi-threaded and a
persistent one untouched (`RCMove`, `MtMove`); a marking writes
`markMtRc`, or clears a count, either shared; a split marking writes
unshared counts alone; a deletion's step leaves an entry, decrements its
count keeping it shared (`isUnshared_decRef_eq`), or removes it
(`DelStep.heap`); an assumed step keeps every count; a slot write keeps
the header and a slot action the count; an update or a writer's store
writes an unshared entry alone, and a get window's step a ref's slot alone; an allocator's step leaves every entry
or adds or removes unshared ones (`AllocStep.heap`). -/
theorem EnvStep.shared_fwd {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : GState}
    (h : EnvStep A Ψ Q hf c p s s') {x : Nat} {o o' : Obj}
    (ho : s.V.heap x = some o) (ho' : s'.V.heap x = some o') (hu : isUnshared o.1.rc = false) :
    isUnshared o'.1.rc = false := by
  have hdel : ∀ {c : Nat → Nat}, DelStep A c s s' → isUnshared o'.1.rc = false := fun hdl => by
    rcases hdl.heap x with e | ⟨o₁, rc', h₁, h₂, hdec⟩ | e
    · rw [e, ho] at ho'; cases ho'; exact hu
    · rw [ho] at h₁; cases h₁; rw [h₂] at ho'; cases ho'
      exact (isUnshared_decRef_eq hdec).trans hu
    · rw [e] at ho'; cases ho'
  cases h with
  | prim hp => obtain ⟨fresh, hmv⟩ := hp.1.rcMove; exact hmv.shared_fwd ho ho' hu
  | mark hm =>
    have hb : ∀ f : Int → Int, (∀ rc, isUnshared rc = false → isUnshared (f rc) = false) →
        ∀ M, s'.V.heap = s.V.heap.markRc M f → isUnshared o'.1.rc = false := fun f hf M e => by
      rw [e] at ho'
      obtain ⟨o₀, h₀, -, -, -, -, hrc⟩ := LeanHeap.markRc_some ho'
      rw [ho] at h₀; cases h₀; rw [hrc]
      split
      · exact hf _ hu
      · exact hu
    rcases hm.heap with e | e
    · exact hb _ (fun rc _ => isUnshared_markMtRc_false rc) _ e
    · exact hb _ (fun _ _ => rfl) _ e
  | assumed _ _ _ _ _ _ _ _ _ _ _ _ hrc => rw [hrc x o o' ho ho']; exact hu
  | @write _ _ _ _ y oy b hy _ _ _ _ hV =>
    rw [hV] at ho'
    by_cases e : x = y
    · subst e; simp [LeanHeap.set] at ho'; rw [ho] at hy; cases hy; rw [← ho']; exact hu
    · simp [LeanHeap.set, e] at ho'; rw [ho] at ho'; cases ho'; exact hu
  | del hd _ _ _ _ => exact hdel hd
  | alloc ha =>
    rcases ha.heap x with e | ⟨hn, -⟩ | ⟨-, -, hn, -⟩
    · rw [e, ho] at ho'; cases ho'; exact hu
    · rw [ho] at hn; cases hn
    · rw [ho'] at hn; cases hn
  | @slot _ _ _ _ y oy oy' hy hact _ _ _ _ hV =>
    rw [hV] at ho'
    by_cases e : x = y
    · subst e; simp [LeanHeap.set] at ho'; rw [ho] at hy; cases hy; rw [← ho', hact.rc]; exact hu
    · simp [LeanHeap.set, e] at ho'; rw [ho] at ho'; cases ho'; exact hu
  | walk hw => rw [hw.shared_fwd ho hu] at ho'; cases ho'; exact hu
  | @update _ _ _ _ y oy oy' hup =>
    by_cases e : x = y
    · subst e; rw [hup.obj] at ho; cases ho; rw [hup.guard.unshared] at hu; cases hu
    · rw [hup.heap_ne e, ho] at ho'; cases ho'; exact hu
  | cleanup hc =>
    cases hc with
    | spendLive _ _ _ hp => obtain ⟨fresh, hmv⟩ := hp.1.rcMove; exact hmv.shared_fwd ho ho' hu
    | spendDel _ _ _ hdl => exact hdel hdl
    | release _ _ _ _ e => subst e; rw [ho] at ho'; cases ho'; exact hu
    | erase _ _ _ _ _ e => subst e; rw [ho] at ho'; cases ho'; exact hu
  | pending hp => exact hp.shared_fwd ho ho' hu

/-- An owning edge is to an allocated object: an address without an object
is `Unreferenced`, every edge to it a `stale` entry. -/
theorem GState.Inv.owning_live {s : GState} (hinv : s.Inv) {y x : Nat} {oy : Obj}
    (hy : s.V.heap y = some oy) (hlt : s.L.count (.stale y x) < oy.2.refs.count x) :
    ∃ ox, s.V.heap x = some ox := by
  cases hx : s.V.heap x with
  | some ox => exact ⟨ox, rfl⟩
  | none =>
    have := (hinv.1.unref (.inr hx)).2.2 y oy hy
    omega

/-- **A step keeps the shared closure** when it keeps shared objects shared
and each owning edge of a shared source after it, off the deletion list
and unmarked, is to an object shared before it or after it, or was an
owning edge of the same source before it, shared, off the list and
unmarked: an owning edge after the step is to an allocated object (the
global invariant after it, `GState.Inv.owning_live`). -/
theorem GState.SharedClosed.of_src {s s' : GState} (hS : s.SharedClosed) (hinv' : s'.Inv)
    (hfwd : ∀ x o o', s.V.heap x = some o → s'.V.heap x = some o' → isUnshared o.1.rc = false →
      isUnshared o'.1.rc = false)
    (hsrc : ∀ y oy' x, s'.V.heap y = some oy' → isUnshared oy'.1.rc = false → y ∉ s'.D →
      ¬ s'.Marked y → s'.L.count (.stale y x) < oy'.2.refs.count x →
      (∃ ox, s.V.heap x = some ox ∧ isUnshared ox.1.rc = false) ∨
      (∃ ox', s'.V.heap x = some ox' ∧ isUnshared ox'.1.rc = false) ∨
      ∃ oy, s.V.heap y = some oy ∧ isUnshared oy.1.rc = false ∧ y ∉ s.D ∧ ¬ s.Marked y ∧
        s.L.count (.stale y x) < oy.2.refs.count x) :
    s'.SharedClosed := by
  intro y oy' x hy hu hyD hym hlt
  obtain ⟨ox', hx'⟩ := hinv'.owning_live hy hlt
  rcases hsrc y oy' x hy hu hyD hym hlt with ⟨ox, hx, hux⟩ | h2 | ⟨oy, hy₀, hu₀, hyD₀, hym₀, hlt₀⟩
  · exact ⟨ox', hx', hfwd x ox ox' hx hx' hux⟩
  · exact h2
  · obtain ⟨ox, hx, hux⟩ := hS y oy x hy₀ hu₀ hyD₀ hym₀ hlt₀
    exact ⟨ox', hx', hfwd x ox ox' hx hx' hux⟩

/-- A source a step keeps, with its body, its count shared, off the
deletion list, unmarked and its `stale` entries not fewer, had the owning
edge before it. -/
theorem GState.SharedClosed.src_kept {s s' : GState} {y x : Nat} {oy oy' : Obj}
    (hy : s.V.heap y = some oy) (hb : oy'.2 = oy.2) (hu : isUnshared oy.1.rc = false)
    (hyD : y ∉ s.D) (hym : ¬ s.Marked y)
    (hst : s.L.count (.stale y x) ≤ s'.L.count (.stale y x))
    (hlt : s'.L.count (.stale y x) < oy'.2.refs.count x) :
    (∃ ox, s.V.heap x = some ox ∧ isUnshared ox.1.rc = false) ∨
      (∃ ox', s'.V.heap x = some ox' ∧ isUnshared ox'.1.rc = false) ∨
      ∃ oy, s.V.heap y = some oy ∧ isUnshared oy.1.rc = false ∧ y ∉ s.D ∧ ¬ s.Marked y ∧
        s.L.count (.stale y x) < oy.2.refs.count x :=
  .inr (.inr ⟨oy, hy, hu, hyD, hym, by rw [hb] at hlt; omega⟩)

/-- A primitive's shared object after it was there before it, shared
(`Prim.noNewShared`), with its body (`RCMove`) and its `stale` entries
(`LedgerStep.stale`). -/
theorem EnvPrim.shared_src {c p : Nat → Nat} {s t : GState} (hp : EnvPrim A c p s t) {y : Nat}
    {oy' : Obj} (hy : t.V.heap y = some oy') (hu : isUnshared oy'.1.rc = false) :
    ∃ oy, s.V.heap y = some oy ∧ isUnshared oy.1.rc = false ∧ oy'.2 = oy.2 ∧
      ∀ x, t.L.count (.stale y x) = s.L.count (.stale y x) := by
  obtain ⟨fresh, hmv⟩ := hp.1.rcMove
  obtain ⟨oy, hy₀, hu₀⟩ := hp.1.noNewShared y oy' hy hu
  exact ⟨oy, hy₀, hu₀, by rw [(hmv.2.2 y oy oy' hy₀ hy).1],
    fun x => (hp.1.ledger (R := fun _ => False)).stale (by rw [hy]; rfl) x⟩

/-- A deletion's step's shared object off the deletion list after it was
there before it, shared (`isUnshared_decRef_eq`), off the list
(`DelStep.D_back`), with its body, and its `stale` entries not more
(`LedgerStepD.stale_le`). -/
theorem DelStep.shared_src {c : Nat → Nat} {s s' : GState} (hd : DelStep A c s s')
    (hsh : s.DelShape) {y : Nat} {oy' : Obj} (hy : s'.V.heap y = some oy')
    (hu : isUnshared oy'.1.rc = false) (hyD : y ∉ s'.D) :
    ∃ oy, s.V.heap y = some oy ∧ isUnshared oy.1.rc = false ∧ oy'.2 = oy.2 ∧ y ∉ s.D ∧
      ∀ x, s.L.count (.stale y x) ≤ s'.L.count (.stale y x) := by
  have hyD₀ : y ∉ s.D := fun hm => by rw [hd.D_back hm hyD] at hy; cases hy
  have hst : ∀ x, s.L.count (.stale y x) ≤ s'.L.count (.stale y x) :=
    fun x => (hd.ledger hsh).1.stale_le (by rw [hy]; rfl) x
  rcases hd.heap y with e | ⟨o, rc', ho, ho', hdec⟩ | e
  · rw [e] at hy; exact ⟨oy', hy, hu, rfl, hyD₀, hst⟩
  · rw [ho'] at hy; cases hy
    exact ⟨o, ho, (isUnshared_decRef_eq hdec).symm.trans hu, rfl, hyD₀, hst⟩
  · rw [e] at hy; cases hy

/-- **Another thread's step keeps the shared closure.** A primitive, a
deletion's step, an allocator's step, an operation in flight's, a failed
marking's cleanup and a split marking's step that publishes nothing keep
every shared source's body and its `stale` entries (or grow the latter),
and share nothing new but what a marking marks, so excluded; a slot
action and an update change unshared objects alone; a slot write into a
shared object stores only references to shared ones (`EnvStep.write`'s
publication premise), as does an assumed step's fresh object; a
marking's sources are closed (`EnvMark.closed`); a split marking's
`finish` publishes objects whose references it marked, shared by count
(`hms`, the discipline's `markedShared`), or are shared already; and a get
window's step changes a shared ref's slot alone, `getOpen` to null, no
edge, `getClose` back to its saved word, shared (`getClose`'s premise). -/
theorem EnvStep.sharedClosed {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : GState}
    (h : EnvStep A Ψ Q hf c p s s') (hinv : s.Inv) (hsh : s.DelShape)
    (hms : ∀ x, s.Marked x → ∃ o, s.V.heap x = some o ∧ isUnshared o.1.rc = false)
    (hS : s.SharedClosed) : s'.SharedClosed := by
  have hinv' := h.inv hinv hsh
  refine hS.of_src hinv' (fun x o o' ho ho' hu => h.shared_fwd ho ho' hu) ?_
  intro y oy' x hy hu hyD hym hlt
  cases h with
  | prim hp =>
    obtain ⟨oy, hy₀, hu₀, hb, hst⟩ := hp.shared_src hy hu
    exact GState.SharedClosed.src_kept hy₀ hb hu₀ (by rw [← hp.2.2.1]; exact hyD)
      (fun hm => hym (GState.marked_of_eq hp.marks hm)) (Nat.le_of_eq (by rw [hst])) hlt
  | @mark M _ _ hm _ hD _ hst₀ _ _ _ hmk =>
    by_cases hyM : y ∈ M
    · obtain ⟨oy, hy₀⟩ := Option.isSome_iff_exists.mp (hm.closed.1 y hyM)
      have hb := hm.body hy₀ hy
      have hlt₀ : s.L.count (.stale y x) < oy.2.refs.count x := by
        rw [hst₀ y hyM x, ← hb]; omega
      obtain ⟨ox, hx⟩ := hinv.owning_live hy₀ hlt₀
      rcases hm.closed.2 y hyM oy hy₀ x (List.count_pos_iff.mp (by omega)) ox hx with hxM | hux
      · obtain ⟨ox', hx'⟩ := hinv'.owning_live hy hlt
        refine .inr (.inl ⟨ox', hx', ?_⟩)
        rcases hm.heap with e | e <;> rw [e] at hx' <;>
          obtain ⟨o₀, -, -, -, -, -, hrc⟩ := LeanHeap.markRc_some hx' <;> rw [hrc, ite_eq_left hxM]
        · exact isUnshared_markMtRc_false _
        · rfl
      · exact .inl ⟨ox, hx, hux⟩
    · have e := hm.heap_eq hyM
      have hst := hm.ledgerReset.stale (by rw [hy]; rfl) x
      rw [e] at hy
      exact GState.SharedClosed.src_kept hy rfl hu (by rw [← hD]; exact hyD)
        (fun hm' => hym (GState.marked_of_eq hmk hm')) (Nat.le_of_eq (by rw [hst])) hlt
  | assumed _ hchg _ _ _ hL hD _ _ _ _ _ hrc hfresh _ _ _ _ hmk =>
    rcases Option.eq_none_or_eq_some (s.V.heap y) with hy₀ | ⟨oy, hy₀⟩
    · obtain ⟨-, hch⟩ := hfresh y oy' hy₀ hy
      obtain ⟨oz, hz, huz, -, -⟩ := hch x (by omega)
      exact .inr (.inl ⟨oz, hz, huz⟩)
    ·
      by_cases e : s'.V.heap y = s.V.heap y
      · rw [e, hy₀] at hy; cases hy
        exact GState.SharedClosed.src_kept hy₀ rfl hu (by rw [← hD]; exact hyD)
          (fun hm => hym (GState.marked_of_eq hmk hm)) (Nat.le_of_eq (by rw [hL])) hlt
      · rcases hchg y e with hn | ⟨⟨o, ho, h1⟩, -⟩
        · rw [hy₀] at hn; cases hn
        · rw [hy₀] at ho; cases ho
          rw [hrc y _ oy' hy₀ hy, h1] at hu; cases hu
  | @write _ _ _ _ xw o b hx _ _ _ _ hV hc _ _ _ hst₀ hL hD _ hpub _ _ _ _ _ hmk =>
    have hH : s'.V.heap = s.V.heap.set xw (o.1, b) := by rw [hV]
    rw [hH] at hy
    by_cases e : y = xw
    · subst e
      simp only [LeanHeap.set, ite_true, Option.some.injEq] at hy
      subst hy
      rw [hL, hst₀ x] at hlt
      obtain ⟨ox, hx, hux, -⟩ := hpub hu x (by rw [hc x]; exact hlt)
      exact .inl ⟨ox, hx, hux⟩
    · simp only [LeanHeap.set, e, ite_false] at hy
      exact GState.SharedClosed.src_kept hy rfl hu (by rw [← hD]; exact hyD)
        (fun hm => hym (GState.marked_of_eq hmk hm)) (Nat.le_of_eq (by rw [hL])) hlt
  | del hd _ _ hmk =>
    obtain ⟨oy, hy₀, hu₀, hb, hyD₀, hst⟩ := hd.shared_src hsh hy hu hyD
    exact GState.SharedClosed.src_kept hy₀ hb hu₀ hyD₀
      (fun hm => hym (GState.marked_of_unmark hmk hm hyD)) (hst x) hlt
  | alloc ha hmk =>
    rcases ha.heap y with e | ⟨-, o, ho, hrc, -⟩ | ⟨-, -, e, -⟩
    · rw [e] at hy
      exact GState.SharedClosed.src_kept hy rfl hu (by rw [← ha.kept.2.1]; exact hyD)
        (fun hm => hym (GState.marked_of_eq hmk hm)) (Nat.le_of_eq (by rw [ha.kept.1])) hlt
    · rw [ho] at hy; cases hy; rw [hrc] at hu; cases hu
    · rw [e] at hy; cases hy
  | @slot _ _ _ _ ys o o' _ ha _ _ _ hg hV _ _ hD _ _ _ _ _ _ hmk =>
    by_cases e : y = ys
    · subst e
      rw [hV] at hy; simp only [LeanHeap.set, ite_true, Option.some.injEq] at hy
      subst hy
      rw [ha.rc, hg.unshared] at hu; cases hu
    · rw [hV] at hy; simp only [LeanHeap.set, e, ite_false] at hy
      have hst := ha.count_other (x := .stale y x) fun z hz => e (InFlight.stale.inj hz).1
      exact GState.SharedClosed.src_kept hy rfl hu (by rw [← hD]; exact hyD)
        (fun hm => hym (GState.marked_of_eq hmk hm)) (Nat.le_of_eq (by rw [hst])) hlt
  | walk hw =>
    rcases hw.marked with ⟨N, hW, hNm, hmf⟩ | ⟨i, r, hi, -, -, hfin, hV, -, hL, hmk⟩
    · have e := hW.heap_eq (fun hm => hym (hNm y hm))
      have hst := hW.ledgerReset.stale (by rw [hy]; rfl) x
      rw [e] at hy
      exact GState.SharedClosed.src_kept hy rfl hu (by rw [← hw.kept.1]; exact hyD)
        (fun hm => hym (hmf y hm)) (Nat.le_of_eq (by rw [hst])) hlt
    · rw [hV] at hy
      by_cases hyr : y ∈ r.done
      · obtain ⟨o, ho, -, -, hrefs⟩ := hfin y hyr
        rw [ho] at hy; cases hy
        rcases hrefs x (List.count_pos_iff.mp (by omega)) with hxd | ⟨⟨ox, hx, hux⟩, -, -⟩
        · obtain ⟨ox, hx, hux⟩ := hms x ⟨r, List.mem_of_getElem? hi, hxd⟩
          exact .inl ⟨ox, hx, hux⟩
        · exact .inl ⟨ox, hx, hux⟩
      · have hym₀ : ¬ s.Marked y := fun hm => by
          rcases Marking.mem_done_eraseIdx hi hm with h' | h'
          · exact hym (by unfold GState.Marked; rw [hmk]; exact h')
          · exact hyr h'
        exact GState.SharedClosed.src_kept hy rfl hu (by rw [← hw.kept.1]; exact hyD) hym₀
          (Nat.le_of_eq (by rw [hL])) hlt
  | @update _ _ _ _ yu o o' hup =>
    by_cases e : y = yu
    · subst e
      rw [hup.heap_y] at hy; cases hy
      rw [hup.act.rc, hup.guard.unshared] at hu; cases hu
    · rw [hup.heap_ne e] at hy
      exact GState.SharedClosed.src_kept hy rfl hu (by rw [← hup.D]; exact hyD)
        (fun hm => hym (GState.marked_of_eq hup.marks hm)) (Nat.le_of_eq (by rw [hup.ledger])) hlt
  | cleanup hc =>
    have hym₀ : ¬ s.Marked y := fun hm => hym ((hc.marked).2 hm hyD)
    cases hc with
    | spendLive _ _ _ hp =>
      obtain ⟨oy, hy₀, hu₀, hb, hst⟩ := hp.shared_src hy hu
      exact GState.SharedClosed.src_kept hy₀ hb hu₀ (by rw [← hp.2.2.1]; exact hyD) hym₀
        (Nat.le_of_eq (hst x).symm) hlt
    | spendDel _ _ _ hd =>
      obtain ⟨oy, hy₀, hu₀, hb, hyD₀, hst⟩ := hd.shared_src hsh hy hu hyD
      exact GState.SharedClosed.src_kept hy₀ hb hu₀ hyD₀ hym₀ (hst x) hlt
    | release _ _ _ _ e =>
      subst e
      exact GState.SharedClosed.src_kept hy rfl hu hyD hym₀ (Nat.le_refl _) hlt
    | erase _ _ _ _ _ e =>
      subst e
      exact GState.SharedClosed.src_kept hy rfl hu hyD hym₀ (Nat.le_refl _) hlt
  | pending hp =>
    obtain ⟨hD, -, -, -, hmk⟩ := hp.kept
    have hst := hp.ledger.1.count_eq (InFlight.untouched_stale y x)
    rcases hp.heap_cases y with e | ⟨hd, cap, xs, a, -, h2, hrc⟩ | ⟨o, r, h1, h2, hr⟩ |
        ⟨hd, size, v, v', -, h2, -, hv⟩
    · rw [e] at hy
      exact GState.SharedClosed.src_kept hy rfl hu (by rw [← hD]; exact hyD)
        (fun hm => hym (GState.marked_of_eq hmk hm)) (Nat.le_of_eq (by rw [hst])) hlt
    · rw [h2] at hy; cases hy; simp [isUnshared, hrc] at hu
    · rw [h2] at hy; cases hy
      cases hu₀ : isUnshared o.1.rc with
      | true => rw [hr hu₀] at hu; cases hu
      | false =>
        exact GState.SharedClosed.src_kept h1 rfl hu₀ (by rw [← hD]; exact hyD)
          (fun hm => hym (GState.marked_of_eq hmk hm)) (Nat.le_of_eq (by rw [hst])) hlt
    · rw [h2] at hy; cases hy
      rcases hv with rfl | ⟨-, hv0, hpt⟩
      · rw [ObjBody.ref_null_refs_count] at hlt; omega
      · rw [ObjBody.ref_refs_count hv0] at hlt
        split at hlt
        · next e =>
          obtain ⟨rfl, hs⟩ := e
          obtain ⟨-, ow, hw, huw, -⟩ := hpt hs
          exact .inl ⟨ow, hw, huw⟩
        · omega

/-- **The call's own steps keep the shared closure**: each is an `EnvStep`
(`OwnStepM.envStep_some`, `EnvStep.sharedClosed`). -/
theorem OwnStepM.sharedClosed {Q Qm : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : OwnStepM A Ψ Q Qm hf c p s s') (hinv : s.g.Inv) (hsh : s.g.DelShape)
    (hms : ∀ x, s.g.Marked x → ∃ o, s.g.V.heap x = some o ∧ isUnshared o.1.rc = false)
    (hS : s.g.SharedClosed) : s'.g.SharedClosed :=
  let ⟨_, he⟩ := h.envStep_some; he.sharedClosed hinv hsh hms hS

/-- **A step of the call's own marking keeps the discipline**, a `Rely` step: it
changes no object of `Q` (what it writes it reserves, none of `Q`; what it starts
reserving is none of `Q`, which its start checks, `OwnStepM`'s `Qm`), and what it
reserves the call sees through its parked references, which are the call's and its
caller's (`Discipline.callParked`, `callMark`). -/
theorem OwnWalk.discipline_mut {Q₀ : Nat → Prop} {c p : Nat → Nat} {s s' : RunState}
    (hw : OwnWalk A Q hf c p s s') (hQ₀ : ∀ a, Q₀ a → Q a) (hM : ∀ a, Q a → ¬ Q₀ a → 0 < hf a)
    (hd : Discipline Q hf s) :
    Rely Q₀ hf s.g.V.heap s'.g.V.heap ∧ Discipline Q hf s' ∧ s'.g.Inv ∧
      ∀ a o o', Q a → s.g.V.heap a = some o → s'.g.V.heap a = some o' → o.1.rc < 0 →
        RelyCount (hf a) o.1.rc o'.1.rc := by
  have hD := hw.step.kept.1
  have hheld := hw.step.held
  have hmh := hw.markHeld
  -- the call parks at most its references and its caller's
  have hcp : ∀ q, s'.g.callParked q ≤ s'.mine q + hf q := fun q => by
    rw [hw.mine]
    exact GState.callParked_le_of_one hw.one
      (fun r hr hb => (hw.calls r (List.mem_append_right _ hr) hb).2) q
  -- the walk reserves none of `Q`: its start checks the discipline's protected set
  have hstep : MarkSplit A Q s.g s'.g := hw.step
  have he : EnvStep A [] Q hf (fun _ => 0) (fun _ => 0) s.g s'.g := .walk hstep
  have hinv' := he.inv hd.inv hd.deletions
  have hsh' := he.shape hd.inv hd.deletions
  have hQh : ∀ a, Q a → s'.g.V.heap a = s.g.V.heap a := fun a hq =>
    hw.step.heap_eq_of hq
  have hcallreach : ∀ r ∈ s.g.marks, r.byCall = true → ∀ x ∈ r.res,
      OwnedReach s.g.V.heap s.g.L (fun _ => True) (fun q => 0 < r.parked q) x :=
    fun r hr hb x hx => ((hd.callMark r hr hb).2 x hx).mono_P (fun _ _ => trivial) fun _ h => h.1
  have hcfwd : ∀ {x}, s'.g.Reserved x ∨ s'.g.Marked x → s.g.CallReserved x → s'.g.CallReserved x :=
    fun hx hc => hw.step.callReserved_fwd hcallreach hx hc
  -- the call's records reach what they reserve from what they park
  have hcmk : ∀ r ∈ s'.g.marks, r.byCall = true → r.failed = false ∧ ∀ x ∈ r.res,
      OwnedReach s'.g.V.heap s'.g.L (· ∈ r.res) (fun q => 0 < r.parked q ∧ q ∈ r.res) x := by
    intro r' hr' hb
    have hcl := hw.calls r' (List.mem_append_right _ hr') hb
    refine ⟨hcl.1, fun x hx => ?_⟩
    rcases hw.step.call_fwd hr' with ⟨r, hr, hb', hres, hpk⟩ | ⟨hV, hL, hMS, hp⟩
    · rw [← hres, ← hpk]
      exact hw.step.reach_fwd ((hd.callMark r hr (hb'.trans hb)).2 x (by rw [hres]; exact hx))
    · rw [hV, hL]
      exact hd.markReach_own hMS hp hcl.2 hx
  have hvis' : ∀ {x}, s'.g.CallReserved x → Visible hf s' x := fun hx =>
    RunState.callReserved_visible hcp hcmk hx
  have hvb : ∀ {x}, Visible hf s' x → Visible hf s x := fun hx => (hw.visible_back hd hx).2
  obtain ⟨-, -, -, hskip⟩ := he.ledger hd.deletions
  have hstaleSrc : ∀ y x, 0 < s'.g.L.count (.stale y x) → y ∈ s'.g.D ∨ ¬ Visible hf s' y := by
    intro y x hpos
    have hy : (s'.g.V.heap y).isSome := by
      have := hinv'.1.stale_le y x
      cases e : s'.g.V.heap y with
      | none => rw [e] at this; simp only [Option.map_none, Option.getD_none] at this; omega
      | some _ => rfl
    rw [hw.step.stale_eq hy] at hpos
    rcases hd.staleSource y x hpos with h | h
    · exact .inl (by rw [hD]; exact h)
    · exact .inr fun hv => h (hvb hv)
  have hres : ∀ x, s'.g.Reserved x → (¬ s'.g.CallReserved x → ¬ Visible hf s' x) ∧ ¬ Q x ∧
      x ∉ s'.g.D := by
    intro x hx
    by_cases hr : s.g.Reserved x
    · obtain ⟨h1, h2, h3⟩ := hd.reserved x hr
      exact ⟨fun hnc hv => h1 (fun hc => hnc (hcfwd (.inl hx) hc)) (hvb hv), h2, by rw [hD]; exact h3⟩
    · rcases hstep.reserved_back hx with h | ⟨-, hq, hxD, -⟩
      · exact absurd h hr
      · exact ⟨fun hnc => absurd (hw.step.new_reserved hw.others hx hr) hnc, hq, by rw [hD]; exact hxD⟩
  have hlive : ∀ x, s'.g.Reserved x → (s'.g.V.heap x).isSome := by
    intro x hx
    by_cases hr : s.g.Reserved x
    · exact hw.step.isSome (hd.reservedLive x hr)
    · rcases hstep.reserved_back hx with h | ⟨h1, -, -, hV⟩
      · exact absurd h hr
      · rw [hV]; exact h1
  -- the writers' records are kept: their destinations are reserved by no marking, so
  -- the marking's step keeps them, and stay hidden
  have hpend : PendingEdgesWF hf s' :=
    hd.pendingEdge.frame (hpk := hw.step.pendKept hd.pendWF) (by unfold GState.writers; rw [hw.pend])
      (fun r a => he.edgeInc_eq hd.deletions hw.pend r a) fun w hw' => by
      have hwf := hd.pendingEdge.wf w hw'
      have hnv := hd.pendingEdge.hidden w hw'
      have hhr := hw.heap_eq hwf.notReserved
      obtain ⟨_, _, _, hb, -⟩ := hwf.body
      exact ⟨by rw [hhr], by rw [hD]; exact hwf.notD,
        fun hr' => hnv (hvb (hvis' (hw.step.new_reserved hw.others hr' hwf.notReserved))),
        fun z => by rw [hw.step.stale_eq (by rw [hhr, hb]; rfl)], fun hv => hnv (hvb hv),
        by rw [hw.step.held],
        he.negSrcless_back hd.deletions hw.pend hb (hwf.rc _ hb) (by rw [hhr, hb])⟩
  have hmhid : ∀ x, s'.g.Marked x →
      (¬ s'.g.CallReserved x → ¬ CallAccessible hf s' x) ∧ ¬ Q x ∧ x ∉ s'.g.D ∧
        ¬ OtherAccessible hf s' x := by
    intro x hx
    have hor := he.marked_back hx
    refine ⟨fun hnc hca => ?_, ?_, ?_, fun ha => ?_⟩
    · have hnc0 : ¬ s.g.CallReserved x := fun hc => hnc (hcfwd (.inr hx) hc)
      have hca0 := hw.callAccessible_back hca
      rcases hor with hm | hr
      · exact (hd.markedHidden x hm).1 hnc0 hca0
      · exact (hd.reserved x hr).1 hnc0 hca0.visible
    · rcases hor with hm | hr
      · exact (hd.markedHidden x hm).2.1
      · exact (hd.reserved x hr).2.1
    · rw [hD]
      rcases hor with hm | hr
      · exact (hd.markedHidden x hm).2.2.1
      · exact (hd.reserved x hr).2.2
    · have ha0 := (hw.otherAccessible_back hd.inv ha).2
      rcases hor with hm | hr
      · exact (hd.markedHidden x hm).2.2.2 ha0
      · exact (hd.reservedPrivate x hr).1 ha0
  have hcom : ∀ q, s'.mine q + hf q + s'.g.markHeld q + s'.g.pendHeld q +
      s'.g.L.count (.incPending q) ≤ s'.g.held q := fun q => by
    rw [hw.mine, hheld, hmh, he.incPending_eq hd.deletions hw.pend, show s'.g.pendHeld q = s.g.pendHeld q by
      unfold GState.pendHeld; rw [hw.pend]]
    exact hd.committed q
  have hpw := hw.step.pendWF hd.pendWF hw.pend
  obtain ⟨h1, h2, h3⟩ := hd.step hQ₀ hM hinv'
    (fun a hq => by rw [hD]; exact hd.notDeleting a hq)
    (fun q => by rw [hw.mine, hheld]; exact hd.held_ge q)
    hcom
    (fun a o o' hq ho ho' => by rw [hQh a hq, ho] at ho'; cases ho'; exact ⟨MtMove.refl _, id⟩)
    (fun a o o' hq ho ho' => by rw [hQh a (hQ₀ a hq), ho] at ho'; cases ho'; rfl)
    (fun a _ hq _ _ => hQh a (hQ₀ a hq))
    (fun a o hq ho hneg => ⟨⟨o, by rw [hQh a hq]; exact ho⟩,
      hw.step.stable_fwd (hd.retained a o hq ho hneg)⟩)
    (fun a o hq ho hpos => by
      rw [hQh a hq] at ho
      obtain ⟨h1, h2⟩ := hd.owned a o hq ho hpos
      refine ⟨fun ha => h1 (hw.reach_roots (fun r hr => ?_) ha),
        fun ha => h2 (hw.delAccess_back hd.inv ha).2⟩
      rcases hr with hr | hr
      · left; rw [hw.mine, hheld] at hr; exact hr
      · exact .inr (hw.persistent_root hr))
    hstaleSrc hsh'
    (by rw [hw.mineTok, hw.hfTok, hw.step.kept.2.2.1, hw.step.kept.2.2.2]; exact hd.tokens)
    hres (hw.step.marked_res hd.marked) hlive (hw.step.disjoint hd.disjoint)
    (fun q => by rw [hw.mine, hmh, hheld]; exact hd.markHeld_le q)
    (fun x hx => hstep.reservedPrivate hw.mine hd.reservedPrivate hcp hx)
    (hw.step.markedShared hd.markedShared) hpend hmhid hcp hcmk hw.one hpw
    (fun x hx => hw.step.pendPublic hd.pendPublic hpw hcom hcp hx)
    (he.ledgerWF hd.inv hd.deletions hd.ledgerWF)
    (fun x w b l hm => hd.winNotQ x w b l (by rw [← hw.step.pend_eq]; exact hm))
    (he.sharedClosed hd.inv hd.deletions hd.markedShared hd.sharedClosed)
  exact ⟨h1, h2, hinv', h3⟩

/-- **The call's own steps keep the discipline**, for own steps whose
protected objects `Q₀` are among the discipline's `Q`, the rest objects
the caller holds (`hM`: the objects the caller lets the call update in
place), and whose marking checks `Q` (`OwnStepM A Ψ Q₀ Q`). Such a step
from a state of the discipline is a `Rely` step on `Q₀`, into a state of
the discipline for `Q` (so of the global invariant). -/
theorem OwnStepM.discipline_mut {Q₀ : Nat → Prop} {c p : Nat → Nat} {s s' : RunState}
    (h : OwnStepM A Ψ Q₀ Q hf c p s s') (hQ₀ : ∀ a, Q₀ a → Q a) (hM : ∀ a, Q a → ¬ Q₀ a → 0 < hf a)
    (hd : Discipline Q hf s) :
    Rely Q₀ hf s.g.V.heap s'.g.V.heap ∧ Discipline Q hf s' ∧ s'.g.Inv ∧
      ∀ a o o', Q a → s.g.V.heap a = some o → s'.g.V.heap a = some o' → o.1.rc < 0 →
        RelyCount (hf a) o.1.rc o'.1.rc := by
  rcases h.facts_or hd.inv with hF | hw
  rotate_left
  · exact hw.discipline_mut hQ₀ hM hd
  have hvb := fun {x : Nat} (hx : Visible hf s' x) => h.visible_back hd hx
  have hidle' : s'.g.CallIdle := fun r hr => hF.idle r (by rw [← hF.marks]; exact hr)
  have hst := hF.stQ
  have hcm := hF.consumed
  have hm := hF.mine
  have hL := hF.ledger (fun _ => False)
  have hG := hd.inv.1
  have hmv : ∀ a o o', Q a → s.g.V.heap a = some o → s'.g.V.heap a = some o' →
      MtMove o.1.rc o'.1.rc ∧ (o.1.rc = 0 → o'.1.rc = 0) := fun a o o' _ ho ho' => by
    rcases hF.cases ho ho' with ⟨-, h1, h2⟩ | ⟨-, -, -, -, -, e, -⟩ | ⟨e, -⟩
    · exact ⟨h1, h2⟩
    · rw [e]; exact ⟨MtMove.refl _, id⟩
    · rw [e]; exact ⟨MtMove.refl _, id⟩
  have hshape : ∀ a o o', Q₀ a → s.g.V.heap a = some o → s'.g.V.heap a = some o' →
      o' = ({ o.1 with rc := o'.1.rc }, o.2) := fun a o o' hq ho ho' => by
    rcases hF.cases ho ho' with ⟨e, -⟩ | ⟨hnq, -⟩ | ⟨-, hw⟩
    · exact e
    · exact absurd hq hnq
    · exact absurd hq hw.notQ
  have hkeep : ∀ a o, Q₀ a → s.g.V.heap a = some o → 0 ≤ o.1.rc → s'.g.V.heap a = s.g.V.heap a := by
    intro a o hq ho h0
    rcases Int.lt_or_eq_of_le h0 with hpos | h0
    · exact hst a o hq ho hpos
    · exact hF.persist ho h0.symm hq
  have hheld := hF.held
  have hge : ∀ q, s'.mine q + hf q ≤ s'.g.held q := fun q => by
    rw [hm, hheld]; have := hd.held_ge q; have := hcm q; simp only; omega
  have hcom : ∀ q,
      s'.mine q + hf q + s'.g.markHeld q + s'.g.pendHeld q + s'.g.L.count (.incPending q) ≤
        s'.g.held q :=
    fun q => by
    rw [hm, hheld, hL.incPending, show s'.g.markHeld q = s.g.markHeld q by
      unfold GState.markHeld; rw [hF.marks], show s'.g.pendHeld q = s.g.pendHeld q by
      unfold GState.pendHeld; rw [hF.pend]]
    have := hd.committed q; have := hcm q; simp only; omega
  have hDe : s'.g.D = s.g.D := hF.D
  -- a `stale` source off the deletion list visible after the step was visible before it
  have hsrc := hd.staleSource_step hF.inv (fun y hy _ => by rw [hDe]; exact hy)
    (fun y z _ hy => .inl (hL.stale hy z))
    fun y x hx _ hv => by
      rcases hvb hv with ⟨-, h⟩ | ⟨h0, -⟩
      · exact h
      · have := hd.inv.1.stale_le y x
        rw [h0] at this; simp only [Option.map_none, Option.getD_none] at this; omega
  have hsh' : s'.g.DelShape :=
    hd.deletions.keep hd.inv hF.inv hDe hF.dels
      (fun a ha o o' ho ho' => by
        rcases hF.cases ho ho' with ⟨e, -⟩ | ⟨-, hnD, -⟩ | ⟨-, hw⟩
        · rw [e]
        · exact absurd ha hnD
        · exact absurd ha hw.notD)
      fun a ha x => hL.stale (by
        obtain ⟨o', ho'⟩ := hF.inv.1.deleting_live (by rw [hDe]; exact ha); rw [ho']; rfl) x
  -- the markings are kept, and what they reserve is not the call's to change
  have hRes : ∀ {x}, s'.g.Reserved x → s.g.Reserved x := fun {x} hx => by
    unfold GState.Reserved at hx ⊢; rw [hF.marks] at hx; exact hx
  have hlive : ∀ x, s'.g.Reserved x → (s'.g.V.heap x).isSome := fun x hx => by
    have hx := hRes hx
    by_cases e : s'.g.V.heap x = s.g.V.heap x
    · rw [e]; exact hd.reservedLive x hx
    rcases hF.access x (.inl e) with h0 | hca
    · have := hd.reservedLive x hx; rw [h0] at this; cases this
    · exact absurd hca.visible ((hd.reserved x hx).1 (hF.idle.not_callReserved x))
  have hres : ∀ x, s'.g.Reserved x → (¬ s'.g.CallReserved x → ¬ Visible hf s' x) ∧ ¬ Q x ∧
      x ∉ s'.g.D := fun x hx => by
    have hx := hRes hx
    refine ⟨fun _ hv => ?_, (hd.reserved x hx).2.1, by rw [hDe]; exact (hd.reserved x hx).2.2⟩
    rcases hvb hv with ⟨-, hv⟩ | ⟨h0, -⟩
    · exact (hd.reserved x hx).1 (hF.idle.not_callReserved x) hv
    · have := hd.reservedLive x hx; rw [h0] at this; cases this
  -- the parked references are not the call's, and what they reserve stays private
  have hmhe : ∀ q, s'.g.markHeld q = s.g.markHeld q := fun q => by
    unfold GState.markHeld; rw [hF.marks]
  have hmh : ∀ q, s'.mine q + hf q + s'.g.markHeld q ≤ s'.g.held q := fun q => by
    have := hd.markHeld_le q; have := hcm q
    rw [hm, hheld, hmhe]; simp only; omega
  have hpriv : ∀ x, s'.g.Reserved x → ¬ OtherAccessible hf s' x ∧ ¬ DelAccess s' x := fun x hx =>
    have hp := hd.reservedPrivate x (hRes hx)
    have hpub : ¬ OwnPublished hf s x := fun hpub =>
      (hd.reserved x (hRes hx)).1 (hF.idle.not_callReserved x) hpub.1.visible
    ⟨fun ha => (h.otherAccessible_back hd.inv ha).2.elim hp.1 fun hq => hpub (hq.published h.consumed),
      fun ha => (h.delAccess_back hd.inv ha).2.elim hp.2 fun hq => hpub (hq.published h.consumed)⟩
  have hmsh : ∀ x, s'.g.Marked x → ∃ o, s'.g.V.heap x = some o ∧ isUnshared o.1.rc = false :=
    fun x hx => by
    have hx : s.g.Marked x := by unfold GState.Marked at hx ⊢; rw [hF.marks] at hx; exact hx
    obtain ⟨o, ho, hu⟩ := hd.markedShared x hx
    by_cases e : s'.g.V.heap x = s.g.V.heap x
    · rw [e]; exact ⟨o, ho, hu⟩
    rcases hF.access x (.inl e) with h0 | hca
    · rw [h0] at ho; cases ho
    · exact absurd hca ((hd.markedHidden x hx).1 (hF.idle.not_callReserved x))
  -- what the caller retains of the multi-threaded objects of `Q` survives
  have hret : ∀ a o, Q a → s.g.V.heap a = some o → o.1.rc < 0 →
      (∃ o', s'.g.V.heap a = some o') ∧ StableReach hf s'.g a := by
    intro a o hq ho hneg
    by_cases hq₀ : Q₀ a
    · have hr := hd.retained a o hq ho hneg
      have hph' : ∀ q, s'.g.pendHeld q ≤ s'.g.held q := fun q => by have := hcom q; omega
      have hwin := fun y w (hw : s.g.getWin y = some w) hs =>
        Nat.le_trans (GState.getWin_pendHeld hw hs)
          (show s.g.pendHeld w ≤ s.g.held w by have := hd.committed w; omega)
      have hwin' := fun y w (hw : s'.g.getWin y = some w) hs =>
        Nat.le_trans (GState.getWin_pendHeld hw hs) (hph' w)
      have hlive : ∀ {x}, StableReach hf s'.g x → ∃ o', s'.g.V.heap x = some o' := fun hx => by
        have := LRetained.isSome hF.inv.1 (fun r => by have := hge r; omega) hph' hx.retained
        cases e : s'.g.V.heap _ with
        | none => rw [e] at this; cases this
        | some o' => exact ⟨o', rfl⟩
      rcases hF.move with ⟨fresh, hmv'⟩ | ⟨y, oy, oy', hu, -⟩ | ⟨y, oy, b, hw, hk⟩
      · obtain ⟨-, h1, h2⟩ := StableReach.step hG hF.inv.1
          (fun r hr => ⟨by have := hd.held_ge r; omega, by have := hge r; omega⟩)
          (fun a o o' _ ho ho' z => by
            rw [GState.logHeap_body hF.pend (fun o o' ho ho' => by
              rw [(hmv'.2.2 a o o' ho ho').1]) ho ho']; exact Nat.le_refl _)
          (fun y z _ hy => hL.stale hy z) hwin hwin' hr
        exact ⟨h1, h2⟩
      rotate_left
      · rcases hk with hth | ok
        · obtain ⟨-, h1, h2⟩ := StableReach.step hG hF.inv.1
            (fun r hr => ⟨by have := hd.held_ge r; omega, by have := hge r; omega⟩)
            (fun a o o' _ ho ho' z => by
              by_cases e : a = y
              · subst e
                obtain ⟨sz, ws, eth⟩ := hth
                have hnr : ∀ size, oy.2 ≠ .sealed .ref size [0] := fun _ e' => by rw [eth] at e'; cases e'
                have hnr' : ∀ size, b ≠ .sealed .ref size [0] := fun _ e' => by
                  have hsw := hw.write; rw [eth, e'] at hsw; cases hsw
                rw [GState.logHeap_of_body hw.obj hnr] at ho; cases ho
                rw [GState.logHeap_of_body hw.heap_t hnr'] at ho'; cases ho'
                exact hw.write.stable_le ⟨sz, ws, eth⟩ z
              · rw [GState.logHeap_body hF.pend (fun o o' ho ho' => by
                  rw [hw.heap_ne e, ho] at ho'; cases ho'; rfl) ho ho']; exact Nat.le_refl _)
            (fun y z _ hy => hL.stale hy z) hwin hwin' hr
          exact ⟨h1, h2⟩
        · -- a ref's exchange keeps what the discipline's level retains (`RefSwapOK`)
          have h2 : StableReach hf s'.g a := by
            have h0 := ok.2.2.2.1 Q hf List.mem_cons_self a o hq ho hneg hr
            have e : ({ s.g with V := { s.g.V with heap := s.g.V.heap.set y (oy.1, b) } } : GState).logHeap =
                s'.g.logHeap := by
              funext z; unfold GState.logHeap GState.getWin; rw [hw.heap, hF.pend]
            unfold StableReach at h0 ⊢; rw [e] at h0; rw [hw.ledger]; exact h0
          exact ⟨hlive h2, h2⟩
      · rcases StableReach.update hu (hd.pendWF.getWin_none hu.obj hu.guard.unshared) hr with h1 | h1
        · exact ⟨hlive h1, h1⟩
        · obtain ⟨u, ⟨hu0, hz⟩, hreach⟩ := h1.exists_root
          exact absurd hreach (hu.keepQ u hu0 hz a o hq₀ ho hneg)
    · have hf0 := hM a hq hq₀
      obtain ⟨-, o', ho'⟩ := hF.inv.1.held_live (a := a) (by have := hge a; omega)
      exact ⟨⟨o', ho'⟩, .root hf0⟩
  -- the writers' records are kept: the call changes only what it sees, and their
  -- destinations it does not
  have hpend : PendingEdgesWF hf s' :=
    hd.pendingEdge.frame (hpk := hF.pendKept hd) (by unfold GState.writers; rw [hF.pend])
      (fun r a => hL.edgeInc r a)
      fun w hw' => by
      have hwf := hd.pendingEdge.wf w hw'
      have hnv := hd.pendingEdge.hidden w hw'
      obtain ⟨_, _, _, hb, -⟩ := hwf.body
      have hr' : s'.g.V.heap w.dst = s.g.V.heap w.dst := by
        refine Classical.byContradiction fun hne => ?_
        rcases hF.access w.dst (.inl hne) with h0 | hca
        · rw [hb] at h0; cases h0
        · exact hnv hca.visible
      -- none of the destination's references is the call's: its one is parked
      have hc0 : c w.dst = 0 := by
        have := hF.consumed w.dst; have := hd.committed w.dst
        have := GState.pendHeld_dst hw'; have := hwf.held; omega
      have hp0 : p w.dst = 0 := Nat.eq_zero_of_not_pos fun hpos => by
        rcases hF.access w.dst (.inr hpos) with h0 | hca
        · rw [hb] at h0; cases h0
        · exact hnv hca.visible
      refine ⟨by rw [hr'], by rw [hDe]; exact hwf.notD, fun hx => hwf.notReserved (hRes hx),
        fun z => hL.stale (by rw [hr', hb]; rfl) z, fun hv => ?_,
        by rw [hF.held]; simp only; omega,
        hL.negSrcless_back hF.skips id (by rw [hr']; exact hb) (by rw [hwf.rc _ hb]; decide)⟩
      rcases hvb hv with ⟨-, h⟩ | ⟨h0, -⟩
      · exact hnv h
      · rw [hb] at h0; cases h0
  have hmhid : ∀ x, s'.g.Marked x →
      (¬ s'.g.CallReserved x → ¬ CallAccessible hf s' x) ∧ ¬ Q x ∧ x ∉ s'.g.D ∧
        ¬ OtherAccessible hf s' x := fun x hx => by
    have hx : s.g.Marked x := by unfold GState.Marked at hx ⊢; rw [hF.marks] at hx; exact hx
    obtain ⟨hnv, hnq, hnd, hna⟩ := hd.markedHidden x hx
    obtain ⟨o, ho, -⟩ := hd.markedShared x hx
    exact ⟨fun _ hv => hnv (hF.idle.not_callReserved x)
      ((h.callAccessible_back hd hv).resolve_left (by rw [ho]; simp)), hnq,
      by rw [hDe]; exact hnd,
      fun ha => (h.otherAccessible_back hd.inv ha).2.elim hna fun hpub => (hpub.published h.consumed).2.2 hx⟩
  -- what the operations in flight expose after the step they exposed before it, or the
  -- call published, which is shared, unmarked and not another thread's reservation
  have hpp : ∀ x, s'.g.PendReach x → ¬ s'.g.Marked x ∧ ¬ s'.g.Reserved x := fun x hx => by
    have hmk : s'.g.Marked x → s.g.Marked x := fun hx => by
      unfold GState.Marked at hx ⊢; rw [hF.marks] at hx; exact hx
    have hrs : s'.g.Reserved x → s.g.Reserved x := fun hx => by
      unfold GState.Reserved at hx ⊢; rw [hF.marks] at hx; exact hx
    obtain ⟨-, hb⟩ := hF.reach_back (R := s.g.PendRoot) (R' := s'.g.PendRoot)
      (fun r hr => have hr0 := (GState.pendRoot_of_eq hF.pend r).1 hr
        ⟨hr0, GState.PendRoot.isSome (m := fun q => s.mine q + hf q) hd.inv.1 hd.pendWF
          (fun q => by have := hd.committed q; omega) hr0⟩)
      (fun y hy => .inl (GState.PendReach.accessible hd.pendWF hd.committed hy)) hd.inv.1 hx
    rcases hb with hq | ⟨z, t, o, b, hcz, hw, hr⟩
    · exact ⟨fun hm => (hd.pendPublic x hq).1 (hmk hm), fun hr => (hd.pendPublic x hq).2 (hrs hr)⟩
    · have hpub := hw.published hcm hcz hr
      exact ⟨fun hm => hpub.2.2 (hmk hm),
        fun hr => (hd.reserved x (hrs hr)).1 (hF.idle.not_callReserved x) hpub.1.visible⟩
  obtain ⟨hr, hd', hcnt⟩ := hd.step hQ₀ hM (hsrc := hsrc) (hsh' := hsh') (htok := h.tokens_part hd.tokens)
    (hlw := h.ledgerWF hd.inv hd.deletions hd.ledgerWF)
    (hwq := fun x w b l hm => hd.winNotQ x w b l (by rw [← hF.pend]; exact hm))
    (hsc := h.sharedClosed hd.inv hd.deletions hd.markedShared hd.sharedClosed)
    (hmsh := hmsh) (hmhid := hmhid) (hpw := hF.pendWF hd) (hpp := hpp)
    (hres := hres) (hmkd := by rw [hF.marks]; exact hd.marked) (hlive := hlive)
    (hdisj := by rw [hF.marks]; exact hd.disjoint) (hmh := hmh) (hpriv := hpriv)
    (hpend := hpend) (hcp := fun q => by rw [GState.callParked_of_idle hidle']; exact Nat.zero_le _)
    (hcmk := fun r hr hb => by rw [hidle' r hr] at hb; cases hb) (hone := hidle'.callOne) hF.inv
    (fun a hq => by rw [hDe]; exact hd.notDeleting a hq) hge hcom hmv hshape hkeep hret
    fun a o' hq ho' hpos => by
      obtain ⟨o, ho, hpos₀⟩ := hd.st_back hmv hq ho' hpos
      have hown := hd.owned a o hq ho hpos₀
      have hpub : ¬ OwnPublished hf s a := fun ⟨_, ⟨ox, hox, hsh⟩, _⟩ => by
        rw [ho] at hox; cases hox; rw [hsh] at hpos₀; cases hpos₀
      exact ⟨fun hz => (h.accessible_back hd.inv hz).2.elim hown.1 fun hq => hpub (hq.published h.consumed),
        fun hz => (h.delAccess_back hd.inv hz).2.elim hown.2 fun hq => hpub (hq.published h.consumed)⟩
  exact ⟨hr, hd', hF.inv, hcnt⟩

/-- **The call's own steps keep the discipline.** An `OwnStep` from a
state of the discipline is a `Rely` step on the caller's protected
objects, into a state of the discipline (so of the global invariant). -/
theorem OwnStep.discipline {c p : Nat → Nat} {s s' : RunState} (h : OwnStep A Ψ Q hf c p s s')
    (hd : Discipline Q hf s) :
    Rely Q hf s.g.V.heap s'.g.V.heap ∧ Discipline Q hf s' ∧ s'.g.Inv :=
  let ⟨hr, hd', hinv', _⟩ := h.discipline_mut (fun _ h => h) (fun _ h h' => absurd h h') hd
  ⟨hr, hd', hinv'⟩

/-- What the other threads reach through the references they use after a
failed marking's cleanup they reached before it: it spends a parked
reference, changes no owning edge and makes nothing persistent. -/
theorem MarkCleanup.otherAccessible_back {c : Nat → Nat} {s s' : RunState}
    (hc : MarkCleanup A c s.g s'.g) (hm : s'.mine = s.mine)
    (hip : ∀ q, s'.g.L.count (.incPending q) = s.g.L.count (.incPending q)) {z : Nat}
    (hz : OtherAccessible hf s' z) : OtherAccessible hf s z := by
  refine (hc.reach_back hz).trans_roots fun r hr => .root ?_
  rcases hr with hr | ⟨⟨o', ho', h0⟩, hrD⟩
  · left; simp only [GState.parkedHeld] at hr ⊢
    rw [hm, hc.held, GState.pendHeld_of_eq hc.pend_eq, hip] at hr
    have := hc.markHeld r; have := hc.consumed_le r; omega
  · right; exact ⟨⟨o', hc.persistent_back ho' h0, h0⟩, fun h => hrD (hc.D_sub h)⟩

/-- **A split marking's step keeps the marked objects private**: what is
marked after it was marked or reserved before it, so private, and the
references a finished marking returns reach nothing still marked
(`MarkSplit.finish`). -/
theorem MarkSplit.markedPrivate {s s' : RunState} (hw : MarkSplit A Q s.g s'.g)
    (hm : s'.mine = s.mine)
    (hhid : ∀ x, s.g.Marked x ∨ s.g.Reserved x → ¬ OtherAccessible hf s x) {z : Nat}
    (hz : s'.g.Marked z) : ¬ OtherAccessible hf s' z := by
  have hheld := hw.held
  have hD := hw.kept.1
  have hroot : ∀ {r : Nat}, ((∃ o, s'.g.V.heap r = some o ∧ o.1.rc = 0) ∧ r ∉ s'.g.D) →
      (∃ o, s.g.V.heap r = some o ∧ o.1.rc = 0) ∧ r ∉ s.g.D := fun ⟨⟨o', ho', h0⟩, hrD⟩ =>
    ⟨⟨o', hw.persistent_back ho' h0, h0⟩, by rw [← hD]; exact hrD⟩
  have hz0 : s.g.Marked z ∨ s.g.Reserved z := by
    obtain ⟨N, hW, hN⟩ := hw.marked_fwd
    exact (hN z hz).imp id fun hzN => (hW.2.1 z hzN).2.2.1
  have hna := hhid z hz0
  rcases hw.parking with ⟨hle, -⟩ | ⟨i, r, -, hmh, -, hnm⟩
  · exact fun ha => hna ((hw.reach_back ha).trans_roots fun r hr => .root (by
      rcases hr with hr | hr
      · simp only [GState.parkedHeld] at hr ⊢
        rw [hm, hheld, GState.pendHeld_of_eq hw.pend_eq, hw.incPending_eq] at hr
        have := hle r; exact .inl (by omega)
      · exact .inr (hroot hr)))
  · intro ha
    have ha' : OwnedReach s.g.V.heap s.g.L (fun _ => True) (fun q =>
        (s.mine q + hf q + s.g.parkedHeld q + s.g.L.count (.incPending q) < s.g.held q ∨
          (∃ o, s.g.V.heap q = some o ∧ o.1.rc = 0) ∧ q ∉ s.g.D) ∨ 0 < r.parked q) z :=
      (hw.reach_back ha).trans_roots fun q hq => .root (by
        rcases hq with hq | hq
        · simp only [GState.parkedHeld] at hq
          rw [hm, hheld, GState.pendHeld_of_eq hw.pend_eq, hw.incPending_eq] at hq
          have := hmh q; have := r.foreign_le q
          by_cases hp : 0 < r.parked q
          · exact .inr hp
          · exact .inl (.inl (by simp only [GState.parkedHeld]; omega))
        · exact .inl (.inr (hroot hq)))
    rcases ha'.or_roots with h1 | h2
    · exact hna h1
    · exact hnm z hz h2

/-- What the other threads reach through the references they use after
another thread's step that keeps the markings (but for unmarking) was
absent before it, or so reached before it, or, for an operation in
flight's own step, exposed by the operations before it: as
`otherAccessible_back`, a deletion's step producing no reference and
making nothing persistent. -/
theorem OtherStep.otherAccessible_tight {c p : Nat → Nat} {s s' : RunState}
    (h : OtherStep A Ψ Q hf c p s s') (hsh : s.g.DelShape) {D : List Nat}
    (hmk : s'.g.marks = s.g.marks.map (Marking.unmark D)) {z : Nat}
    (hz : OtherAccessible hf s' z) :
    s.g.V.heap z = none ∨ OtherAccessible hf s z ∨ (PendStep A c p s.g s'.g ∧ s.g.PendReach z) := by
  have hheld := h.1.held
  have hmh : ∀ q, s'.g.markHeld q = s.g.markHeld q := GState.markHeld_unmark hmk
  have := h.reach_back_gen hsh (h.unparked_of_unmark hmk) (R := fun _ => False) (fun hy _ _ => hy)
    (fun r hr => ?_) hz
  · exact this.imp_right (Or.imp_right fun h' => h'.resolve_left id)
  rcases hr with hr | ⟨⟨o', ho', h0⟩, hrD⟩
  · rw [h.mine_eq, hheld] at hr
    by_cases h' : s.mine r + hf r + s.g.parkedHeld r + s.g.L.count (.incPending r) < s.g.held r
    · exact .inr (.inl (.root (.inl h')))
    by_cases hp : 0 < p r
    · rcases h.access_acquired r hp with h0 | ha | ⟨hdl, -⟩ | ⟨hw, -⟩ | ⟨hc, -⟩ | ⟨hps, op, hop, -, hx⟩
      · exact .inl h0
      · exact .inr (.inl ha)
      · have h1 := hdl.held r; have h2 := hheld r; have h3 := h.1.consumed_le r; omega
      · rw [h.step.zero_of_marks hw.marks_ne] at hp; exact absurd hp (Nat.lt_irrefl 0)
      · rw [h.step.zero_of_marks hc.marks_ne] at hp; exact absurd hp (Nat.lt_irrefl 0)
      · exact .inr (.inr (.inr ⟨hps, GState.OpReach.pendReach hop hx⟩))
    rcases h.pend_eq with e | hps
    · have := GState.parkedHeld_of hmh e r; have := h.step.incPending_eq hsh e r; omega
    · refine .inr (.inr (.inr ⟨hps, .root ?_⟩))
      simp only [GState.parkedHeld] at hr h'
      have := hmh r
      by_cases hph : s'.g.pendHeld r < s.g.pendHeld r
      · exact .inl (by omega)
      · exact hps.incPending_drop (by omega)
  · by_cases e : s'.g.V.heap r = s.g.V.heap r
    · rw [e] at ho'
      refine .inr (.inl (.root (.inr ⟨⟨o', ho', h0⟩, fun hr => ?_⟩)))
      have := h.1.D_back hr hrD; rw [e, ho'] at this; cases this
    · rcases h.access_heap r e with h0' | ha | ⟨hdl, -⟩ | ⟨hw, -⟩ | ⟨hc, -⟩ | ⟨hps, -⟩
      · exact .inl h0'
      · exact .inr (.inl ha)
      · exact absurd (ho'.trans (hdl.persistent_back ho' h0).symm) e
      · exact absurd (ho'.trans (hw.persistent_back ho' h0).symm) e
      · exact absurd (ho'.trans (hc.persistent_back ho' h0).symm) e
      · exact absurd (ho'.trans (hps.persistent_back ho' h0).symm) e

/-- What the call reaches after another thread's step was absent before
it, reached by the other threads through the references they use, or
reached by the call, or, for an operation in flight's own step, exposed
by the operations: the call's references are kept, the step stores
only what the other threads reach or the operation does, and a failed
marking's cleanup changes no owning edge. -/
theorem OtherStep.callAccessible_back {c p : Nat → Nat} {s s' : RunState}
    (h : OtherStep A Ψ Q hf c p s s') (hsh : s.g.DelShape) {z : Nat} (hz : CallAccessible hf s' z) :
    s.g.V.heap z = none ∨ OtherAccessible hf s z ∨ CallAccessible hf s z ∨
      (PendStep A c p s.g s'.g ∧ s.g.PendReach z) := by
  have hroots : ∀ r, (0 < s'.mine r + hf r ∨ (∃ o, s'.g.V.heap r = some o ∧ o.1.rc = 0) ∧
      r ∉ s'.g.D) → s.g.V.heap r = none ∨ OtherAccessible hf s r ∨ CallAccessible hf s r ∨
        (PendStep A c p s.g s'.g ∧ s.g.PendReach r) := by
    intro r hr
    rcases hr with hr | ⟨⟨o', ho', h0⟩, hrD⟩
    · rw [h.mine_eq] at hr; exact .inr (.inr (.inl (.root (.inl hr))))
    · by_cases e : s'.g.V.heap r = s.g.V.heap r
      · rw [e] at ho'
        refine .inr (.inr (.inl (.root (.inr ⟨⟨o', ho', h0⟩, fun hr => ?_⟩))))
        have := h.1.D_back hr hrD; rw [e, ho'] at this; cases this
      · rcases h.access_heap r e with h0' | ha | ⟨hdl, -⟩ | ⟨hw, -⟩ | ⟨hc, -⟩ | ⟨hps, -⟩
        · exact .inl h0'
        · exact .inr (.inl ha)
        · exact absurd (ho'.trans (hdl.persistent_back ho' h0).symm) e
        · exact absurd (ho'.trans (hw.persistent_back ho' h0).symm) e
        · exact absurd (ho'.trans (hc.persistent_back ho' h0).symm) e
        · exact absurd (ho'.trans (hps.persistent_back ho' h0).symm) e
  have hR : ∀ {y z : Nat} {o : Obj}, CallAccessible hf s y → s.g.V.heap y = some o →
      s.g.L.count (.stale y z) < o.2.refs.count z → CallAccessible hf s z :=
    fun hy ho hlt => .edge hy ho hlt trivial
  rcases h.step.marks_or with ⟨D, hmk⟩ | ⟨-, hc0⟩ | hc
  · exact h.reach_back_gen hsh (h.unparked_of_unmark hmk) hR hroots hz
  · exact h.reach_back_gen hsh (fun q hq => by subst hc0; exact absurd hq (Nat.lt_irrefl 0)) hR
      hroots hz
  · refine .inr (.inr (.inl ((hc.reach_back hz).trans_roots fun r hr => .root ?_)))
    rcases hr with hr | ⟨⟨o', ho', h0⟩, hrD⟩
    · rw [h.mine_eq] at hr; exact .inl hr
    · exact .inr ⟨⟨o', hc.persistent_back ho' h0, h0⟩, fun h => hrD (hc.D_sub h)⟩

/-- **An edge writer's destination is no other thread's to reach**
(`OtherAccessible`): no object has an owning edge to it, and its threads'
one reference is the writer's parked one. -/
theorem Discipline.dst_not_otherAccessible {Q : Nat → Prop} {hf : Nat → Nat} {s : RunState}
    (hd : Discipline Q hf s) {w : EdgeWriter} (hw : w ∈ s.g.writers) :
    ¬ OtherAccessible hf s w.dst := by
  have hwf := hd.pendingEdge.wf w hw
  obtain ⟨hd₀, cap, xs, hb, -⟩ := hwf.body
  have hrc : hd₀.rc = 1 := hwf.rc _ hb
  have hph := GState.pendHeld_dst hw
  have hheld := hwf.held
  refine OwnedReach.not_of_unowned ?_ (hwf.unref hd.inv.1)
  rintro (hlt | ⟨⟨o, ho, h0⟩, -⟩)
  · unfold GState.parkedHeld at hlt; omega
  · rw [hb] at ho; cases ho; rw [hrc] at h0; cases h0

/-- **Another thread's step keeping the operations in flight leaves each edge
writer's destination as it is, its heap entry and every byte of its storage**
(`GState.Changed`), derived from the access rule (`OtherStep.access`): no
object has an owning edge to the destination (`EdgeWriter.WF.unref`), so each
of the rule's cases would make it a root. Its threads' one reference is the
writer's parked one, so it is no root of the other threads' references
(`OtherAccessible`) and no marking parks it (`GState.ParkedReach`); it is off
the deletion list (`DelAccess`), reserved by no marking (`MarkSplit`), and with
no operation's record changed, no operation in flight's step acts. -/
theorem OtherStep.writer_unchanged {c p : Nat → Nat} {s s' : RunState}
    (h : OtherStep A Ψ Q hf c p s s') (hd : Discipline Q hf s) (hpe : s'.g.pend = s.g.pend)
    {w : EdgeWriter} (hw : w ∈ s.g.writers) : ¬ s.g.Changed s'.g w.dst := by
  intro hc
  have hwf := hd.pendingEdge.wf w hw
  have hun := hwf.unref hd.inv.1
  obtain ⟨hd₀, cap, xs, hb, -⟩ := hwf.body
  have hrc : hd₀.rc = 1 := hwf.rc _ hb
  have hph := GState.pendHeld_dst hw
  have hcm := hd.committed w.dst
  have hheld := hwf.held
  have hnr : ∀ {roots : Nat → Prop}, ¬ roots w.dst →
      ¬ OwnedReach s.g.V.heap s.g.L (fun _ => True) roots w.dst := fun hr =>
    OwnedReach.not_of_unowned hr hun
  rcases h.access w.dst (.inl hc) with h0 | ha | ⟨-, hda⟩ | ⟨-, hr⟩ | ⟨-, hpr⟩ | ⟨-, op, -, hne, -⟩
  · rw [hb] at h0; cases h0
  · exact hd.dst_not_otherAccessible hw ha
  · exact hnr hwf.notD hda
  · exact hwf.notReserved hr
  · exact hnr (fun h0 => by omega) hpr
  · exact hne (by rw [hpe])

/-- What another thread's step keeps, from a state of the discipline: the
objects of `Q` up to `MtMove`s of their counts (unchanged when not
multi-threaded), and the bodies of what the caller retains unless the
step is an in-place update (`UpdateStep`) (`OtherStep.discipline`'s
frame). -/
theorem OtherStep.frame {c p : Nat → Nat} {s s' : RunState} (h : OtherStep A Ψ Q hf c p s s')
    (hd : Discipline Q hf s) :
    (∀ a o o', Q a → s.g.V.heap a = some o → s'.g.V.heap a = some o' →
        o' = ({ o.1 with rc := o'.1.rc }, o.2) ∧ MtMove o.1.rc o'.1.rc) ∧
      (∀ a o, Q a → s.g.V.heap a = some o → 0 ≤ o.1.rc → s'.g.V.heap a = s.g.V.heap a) ∧
      ((∀ a o o', LRetained hf s.g a → s.g.V.heap a = some o → s'.g.V.heap a = some o' →
        o'.2 = o.2 ∨ SlotWrite o.2 o'.2 ∧ ∃ size w, o.2 = .sealed .thunk size w) ∨
        (∃ y o o', UpdateStep A Q c p s.g s'.g y o o') ∨
        (∃ x o b, s.g.V.heap x = some o ∧ SlotWrite o.2 b ∧
          s'.g.V.heap = s.g.V.heap.set x (o.1, b) ∧ s'.g.L = s.g.L ∧ s'.g.pend = s.g.pend ∧
          (∀ z, s.g.L.count (.stale x z) = 0) ∧ RefSwapOK Ψ Q hf c s.g x o b) ∨
        PendStep A c p s.g s'.g) := by
  obtain ⟨he, -, -, -, hch, -⟩ := h
  -- the other threads cannot reach a single-threaded object of `Q`, so do not change it
  have hst : ∀ a o, Q a → s.g.V.heap a = some o → 0 < o.1.rc → s'.g.V.heap a = s.g.V.heap a := by
    intro a o hq ho hpos
    refine Classical.byContradiction fun hne => ?_
    rcases hch a (.inl (.inl hne)) with h0 | hacc | ⟨-, hdacc⟩ | ⟨-, hrs⟩ | ⟨-, hpr⟩ | hpr
    · rw [ho] at h0; cases h0
    · exact (hd.owned a o hq ho (by simp [isUnshared, hpos])).1 hacc.accessible
    · exact (hd.owned a o hq ho (by simp [isUnshared, hpos])).2 hdacc
    · exact (hd.reserved a hrs).2.1 hq
    · exact (hd.owned a o hq ho (by simp [isUnshared, hpos])).1 (hpr.trans_roots fun r hr => .root (.inl (by
        have := hd.markHeld_le r; omega)))
    · obtain ⟨-, op, hop, -, hx⟩ := hpr
      exact (hd.owned a o hq ho (by simp [isUnshared, hpos])).1 (hd.opAccessible hop hx)
  have hmk : ∀ {H' : LeanHeap}, (∀ a, Q a → H' a = s.g.V.heap a) →
      (∀ a o o', Q a → s.g.V.heap a = some o → H' a = some o' →
        o' = ({ o.1 with rc := o'.1.rc }, o.2) ∧ MtMove o.1.rc o'.1.rc) := by
    intro H' hu a o o' hq ho ho'
    rw [hu a hq, ho] at ho'; cases ho'; exact ⟨rfl, MtMove.refl _⟩
  obtain ⟨hmove, hkeep, hbody⟩ : (∀ a o o', Q a → s.g.V.heap a = some o → s'.g.V.heap a = some o' →
        o' = ({ o.1 with rc := o'.1.rc }, o.2) ∧ MtMove o.1.rc o'.1.rc) ∧
      (∀ a o, Q a → s.g.V.heap a = some o → 0 ≤ o.1.rc → s'.g.V.heap a = s.g.V.heap a) ∧
      ((∀ a o o', LRetained hf s.g a → s.g.V.heap a = some o → s'.g.V.heap a = some o' →
        o'.2 = o.2 ∨ SlotWrite o.2 o'.2 ∧ ∃ size w, o.2 = .sealed .thunk size w) ∨
        (∃ y o o', UpdateStep A Q c p s.g s'.g y o o') ∨
        (∃ x o b, s.g.V.heap x = some o ∧ SlotWrite o.2 b ∧
          s'.g.V.heap = s.g.V.heap.set x (o.1, b) ∧ s'.g.L = s.g.L ∧ s'.g.pend = s.g.pend ∧
          (∀ z, s.g.L.count (.stale x z) = 0) ∧ RefSwapOK Ψ Q hf c s.g x o b) ∨
        PendStep A c p s.g s'.g) := by
    cases he with
    | prim hp =>
      obtain ⟨fresh, hmv⟩ := hp.1.rcMove
      refine ⟨fun a o o' _ ho ho' => hmv.2.2 a o o' ho ho', fun a o hq ho h0 => ?_,
        .inl fun a o o' _ ho ho' => .inl (by rw [(hmv.2.2 a o o' ho ho').1])⟩
      rcases Int.lt_or_eq_of_le h0 with hpos | h0
      · exact hst a o hq ho hpos
      · exact hmv.2.1 a o ho h0.symm
    | mark hm' _ _ hQ =>
      have hu : ∀ a, Q a → s'.g.V.heap a = s.g.V.heap a := fun a hq => hm'.heap_eq fun hM => hQ a hM hq
      exact ⟨hmk hu, fun a _ hq _ _ => hu a hq, .inl fun a o o' _ ho ho' => .inl (hm'.body ho ho')⟩
    | assumed _ hx =>
      have hu : ∀ a, Q a → s'.g.V.heap a = s.g.V.heap a := fun a hq => by
        refine Classical.byContradiction fun hne => ?_
        rcases hx a hne with h0 | ⟨⟨o, ho, hrc⟩, -⟩
        · have := hd.present a hq; rw [h0] at this; cases this
        · exact hne (hst a o hq ho (by omega))
      refine ⟨hmk hu, fun a _ hq _ _ => hu a hq, .inl fun a o o' hr ho ho' => .inl ?_⟩
      by_cases e : s'.g.V.heap a = s.g.V.heap a
      · rw [e, ho] at ho'; cases ho'; rfl
      rcases hx a e with h0 | hx'
      · rw [ho] at h0; cases h0
      rcases hch a (.inl (.inl e)) with h0 | hacc | ⟨-, hdacc⟩ | ⟨hw, -⟩ | ⟨hc, -⟩ |
          ⟨-, op, hop, -, hpx⟩
      · rw [ho] at h0; cases h0
      · exact absurd hr (hx'.not_lretained hacc.accessible (fun _ _ => hd.pendWF.winWord_shared))
      · exact absurd hdacc (hx'.not_delAccess hd.inv.1)
      · obtain ⟨N, hW⟩ := hw.writes; exact hW.body ho ho'
      · exact hc.body ho ho'
      · exact absurd hr (hx'.not_lretained (hd.opAccessible hop hpx) (fun _ _ => hd.pendWF.winWord_shared))
    | @write _ _ _ _ x ox b hx hsw _ hQx hRx hV _ _ _ _ hns hL _ _ _ _ _ _ _ _ _ hpd _ =>
      have hu : ∀ a, a ≠ x → s'.g.V.heap a = s.g.V.heap a := fun a hne => by
        rw [hV]; exact ite_eq_right_iff.mpr fun h => absurd h hne
      have hq : ∀ a, Q a → s'.g.V.heap a = s.g.V.heap a := fun a hq => hu a fun e => hQx (e ▸ hq)
      refine ⟨hmk hq, fun a _ hq' _ _ => hq a hq', ?_⟩
      rcases hRx with hRx | ⟨hth, -⟩ | hok
      rotate_right
      · exact .inr (.inr (.inl ⟨x, ox, b, hx, hsw, by rw [hV], hL, hpd, hns, hok⟩))
      all_goals refine .inl fun a o o' hr ho ho' => ?_
      all_goals by_cases e : a = x
      rotate_left
      · rw [hu a e, ho] at ho'; cases ho'; exact .inl rfl
      rotate_left
      · rw [hu a e, ho] at ho'; cases ho'; exact .inl rfl
      · subst e; exact absurd hr hRx
      · subst e
        rw [hx] at ho; cases ho
        rw [hV] at ho'; simp only [LeanHeap.set, ite_true] at ho'; cases ho'
        exact .inr ⟨hsw, hth⟩
    | @slot _ _ _ _ y _ _ _ _ _ hQy hRy _ hV =>
      have hu : ∀ a, a ≠ y → s'.g.V.heap a = s.g.V.heap a := fun a hne => by
        rw [hV]; exact ite_eq_right_iff.mpr fun h => absurd h hne
      have hq : ∀ a, Q a → s'.g.V.heap a = s.g.V.heap a := fun a hq => hu a fun e => hQy (e ▸ hq)
      refine ⟨hmk hq, fun a _ hq' _ _ => hq a hq', .inl fun a o o' hr ho ho' => .inl ?_⟩
      rw [hu a fun e => hRy (e ▸ hr), ho] at ho'; cases ho'; rfl
    | alloc ha =>
      have hu : ∀ a o o', s.g.V.heap a = some o → s'.g.V.heap a = some o' → o' = o :=
        fun a o o' ho ho' => by
          rcases ha.heap a with e | ⟨h0, -⟩ | ⟨-, -, e, -⟩
          · rw [e, ho] at ho'; cases ho'; rfl
          · rw [ho] at h0; cases h0
          · rw [e] at ho'; cases ho'
      refine ⟨fun a o o' _ ho ho' => ?_, fun a o hq ho _ => ?_, .inl fun a o o' _ ho ho' => .inl ?_⟩
      · cases hu a o o' ho ho'; exact ⟨rfl, MtMove.refl _⟩
      · rcases ha.heap a with e | ⟨h0, -⟩ | ⟨o₁, ho₁, -, hrc, -⟩
        · exact e
        · rw [ho] at h0; cases h0
        · rw [ho] at ho₁; cases ho₁; exact hst a o hq ho (by rw [hrc]; decide)
      · cases hu a o o' ho ho'; rfl
    | del hdl =>
      refine ⟨fun a o o' _ ho ho' => ?_, fun a o hq ho h0 => ?_,
        .inl fun a o o' _ ho ho' => .inl (hdl.body ho ho')⟩
      · rcases hdl.heap a with e | ⟨o₁, rc', h₁, h₂, hdec⟩ | e
        · rw [e, ho] at ho'; cases ho'; exact ⟨rfl, MtMove.refl _⟩
        · rw [ho] at h₁; cases h₁; rw [h₂] at ho'; cases ho'; exact ⟨rfl, mtMove_decRef hdec⟩
        · rw [e] at ho'; cases ho'
      · rcases Int.lt_or_eq_of_le h0 with hpos | h0
        · exact hst a o hq ho hpos
        rcases hdl.heap a with e | ⟨o₁, rc', h₁, h₂, hdec⟩ | e
        · exact e
        · rw [ho] at h₁; cases h₁
          have : rc' = o.1.rc := by
            rw [← h0] at hdec ⊢; simp [decRef] at hdec; omega
          rw [h₂, ho, this]
        · exact absurd (hdl.freed hd.deletions ho e) (hd.notDeleting a hq)
    | walk hw =>
      obtain ⟨N, hW⟩ := hw.writes
      have hu : ∀ a, Q a → s'.g.V.heap a = s.g.V.heap a := fun a hq =>
        hW.heap_eq fun hN => (hW.2.1 a hN).1 hq
      exact ⟨hmk hu, fun a _ hq _ _ => hu a hq, .inl fun a o o' _ ho ho' => .inl (hW.body ho ho')⟩
    | @update _ _ _ _ y o o' hu =>
      have hq : ∀ a, Q a → s'.g.V.heap a = s.g.V.heap a := fun a hq =>
        hu.heap_ne fun e => hu.notQ (e ▸ hq)
      exact ⟨hmk hq, fun a _ hq' _ _ => hq a hq', .inr (.inl ⟨y, o, o', hu⟩)⟩
    | pending hp hpq =>
      -- the bodies the caller retains, read with the open get windows, are another
      -- matter (`PendStep.logBody`); here the objects of `Q`
      refine ⟨?_, ?_, .inr (.inr (.inr hp))⟩ <;>
        rcases hp.rcMove_or with hmv | ⟨w, hd', cap, xs, hmem, hx, hrc, hu⟩ |
          ⟨x, hx₀, size, v, v', hx, hx', -, hu, w, b, l, hcnt⟩
      · exact fun a o o' _ ho ho' => hmv.2.2 a o o' ho ho'
      · have hq : ∀ a, Q a → s'.g.V.heap a = s.g.V.heap a := fun b hq => by
          by_cases e : b = w.dst
          · subst e; exact hst _ _ hq hx (by rw [hrc]; decide)
          · exact hu b e
        exact hmk hq
      · exact hmk fun a hq => hu a fun e => hpq x w b l hcnt (e ▸ hq)
      · intro a o hq ho h0
        rcases Int.lt_or_eq_of_le h0 with hpos | h0
        · exact hst a o hq ho hpos
        · exact hmv.2.1 a o ho h0.symm
      · intro b _ hq _ _
        by_cases e : b = w.dst
        · subst e; exact hst _ _ hq hx (by rw [hrc]; decide)
        · exact hu b e
      · exact fun a _ hq _ _ => hu a fun e => hpq x w b l hcnt (e ▸ hq)
    | cleanup hc =>
      cases hc with
      | spendLive _ _ _ hp =>
        obtain ⟨fresh, hmv⟩ := hp.1.rcMove
        refine ⟨fun a o o' _ ho ho' => hmv.2.2 a o o' ho ho', fun a o hq ho h0 => ?_,
          .inl fun a o o' _ ho ho' => .inl (by rw [(hmv.2.2 a o o' ho ho').1])⟩
        rcases Int.lt_or_eq_of_le h0 with hpos | h0
        · exact hst a o hq ho hpos
        · exact hmv.2.1 a o ho h0.symm
      | spendDel _ _ _ hdl =>
        refine ⟨fun a o o' _ ho ho' => ?_, fun a o hq ho h0 => ?_,
          .inl fun a o o' _ ho ho' => .inl (hdl.body ho ho')⟩
        · rcases hdl.heap a with e | ⟨o₁, rc', h₁, h₂, hdec⟩ | e
          · rw [e, ho] at ho'; cases ho'; exact ⟨rfl, MtMove.refl _⟩
          · rw [ho] at h₁; cases h₁; rw [h₂] at ho'; cases ho'; exact ⟨rfl, mtMove_decRef hdec⟩
          · rw [e] at ho'; cases ho'
        · rcases Int.lt_or_eq_of_le h0 with hpos | h0
          · exact hst a o hq ho hpos
          rcases hdl.heap a with e | ⟨o₁, rc', h₁, h₂, hdec⟩ | e
          · exact e
          · rw [ho] at h₁; cases h₁
            have : rc' = o.1.rc := by
              rw [← h0] at hdec ⊢; simp [decRef] at hdec; omega
            rw [h₂, ho, this]
          · exact absurd (hdl.freed hd.deletions ho e) (hd.notDeleting a hq)
      | release _ _ _ _ e =>
        have hV : s'.g.V = s.g.V := by rw [e]
        exact ⟨hmk fun _ _ => by rw [hV], fun _ _ _ _ _ => by rw [hV],
          .inl fun a o o' _ ho ho' => .inl (by rw [hV, ho] at ho'; cases ho'; rfl)⟩
      | erase _ _ _ _ _ e =>
        have hV : s'.g.V = s.g.V := by rw [e]
        exact ⟨hmk fun _ _ => by rw [hV], fun _ _ _ _ _ => by rw [hV],
          .inl fun a o o' _ ho ho' => .inl (by rw [hV, ho] at ho'; cases ho'; rfl)⟩
  exact ⟨hmove, hkeep, hbody⟩

/-- **Other threads' steps keep the discipline.** An `OtherStep` from a
state of the discipline is a `Rely` step on the caller's protected
objects, into a state of the discipline (so of the global invariant):
the count bound and the liveness that `Rely` asks follow from the
step's rules, not from a premise about the state after it. -/
theorem OtherStep.discipline {c p : Nat → Nat} {s s' : RunState} (h : OtherStep A Ψ Q hf c p s s')
    (hd : Discipline Q hf s) :
    Rely Q hf s.g.V.heap s'.g.V.heap ∧ Discipline Q hf s' ∧ s'.g.Inv := by
  obtain ⟨M, hMs, hvb, -, hMk, hMr, hMc⟩ := h.visible_back hd
  -- what the markings reserve after the step they reserved before it, or the marking it
  -- starts reserves: allocated, none of `Q`, off the deletion list, not visible
  have hRb : ∀ x, s'.g.Reserved x → s.g.Reserved x ∨ ((s.g.V.heap x).isSome ∧ ¬ Q x ∧
      x ∉ s.g.D ∧ s'.g.V = s.g.V ∧ s'.g.D = s.g.D ∧ ¬ Visible hf s x) := fun x hx => by
    by_cases hr : s.g.Reserved x
    · exact .inl hr
    rcases h.step.marks_or with ⟨D, hmk⟩ | ⟨hw, -⟩ | hc
    · exact absurd ((GState.reserved_unmark hmk x).1 hx) hr
    · rcases hw.reserved_back hx with h' | ⟨h1, h2, h3, h4⟩
      · exact absurd h' hr
      · exact .inr ⟨h1, h2, h3, h4, hw.kept.1, h.newReserved x hx hr⟩
    · exact absurd (hc.reserved_back hx) hr
  have hlive : ∀ x, s'.g.Reserved x → (s'.g.V.heap x).isSome := fun x hx => by
    rcases hRb x hx with hr | ⟨h1, -, -, h4, -⟩
    · by_cases e : s'.g.V.heap x = s.g.V.heap x
      · rw [e]; exact hd.reservedLive x hr
      rcases h.reserved x hr (.inl (.inl e)) with hw | hc
      · exact hw.isSome (hd.reservedLive x hr)
      · exact hc.1.isSome (hd.reservedLive x hr)
    · rw [h4]; exact h1
  have hres : ∀ x, s'.g.Reserved x → (¬ s'.g.CallReserved x → ¬ Visible hf s' x) ∧ ¬ Q x ∧
      x ∉ s'.g.D := fun x hx => by
    refine ⟨fun hnc hv => ?_, ?_, ?_⟩
    · rcases hvb x hv with ⟨-, hv0 | hM⟩ | ⟨h0, -⟩
      · rcases hRb x hx with hr | ⟨-, -, -, -, -, hnv⟩
        · exact (hd.reserved x hr).1 (fun hc => hnc ((GState.callReserved_congr h.callMarks x).2 hc)) hv0
        · exact hnv hv0
      · exact hMr x hM hx
      · rcases hRb x hx with hr | ⟨h1, -⟩
        · have := hd.reservedLive x hr; rw [h0] at this; cases this
        · rw [h0] at h1; cases h1
    · rcases hRb x hx with hr | ⟨-, h2, -⟩
      · exact (hd.reserved x hr).2.1
      · exact h2
    · intro hxD
      rcases hRb x hx with hr | ⟨-, -, h3, -, h5, -⟩
      · by_cases hxD0 : x ∈ s.g.D
        · exact (hd.reserved x hr).2.2 hxD0
        rcases h.reserved x hr (.inr (.inr ⟨hxD, hxD0⟩)) with hw | hc
        · rw [hw.kept.1] at hxD; exact hxD0 hxD
        · exact hc.1.reserved_notDel (fun y hy => (hd.reservedPrivate y hy).2) hx (.root hxD)
      · rw [h5] at hxD; exact h3 hxD
  have hmkd : ∀ r ∈ s'.g.marks, r.failed = false → ∀ x ∈ r.done, x ∈ r.res := by
    rcases h.step.marks_or with ⟨D, hmk⟩ | ⟨hw, -⟩ | hc
    · rw [hmk]; intro r' hr' hfl x hx
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
      exact hd.marked r hr hfl x (List.mem_filter.mp hx).1
    · exact hw.marked_res hd.marked
    · exact hc.marked_res hd.marked
  have hdisj : (s'.g.marks.flatMap Marking.res).Nodup := by
    rcases h.step.marks_or with ⟨D, hmk⟩ | ⟨hw, -⟩ | hc
    · rw [hmk]
      exact (flatMap_map_sublist Marking.res (Marking.unmark D) (fun _ => List.Sublist.refl _) _).nodup
        hd.disjoint
    · exact hw.disjoint hd.disjoint
    · exact hc.disjoint hd.disjoint
  have hacc := fun {z} (hz : Accessible hf s' z) => h.accessible_back hd.deletions (fun _ x hx => hd.pendAccessible hx) hz
  have hdacc := fun {z} (hz : DelAccess s' z) => h.delAccess_back hd.deletions (fun _ x hx => hd.pendAccessible hx) hz
  have hnewD := fun x (hx' : x ∈ s'.g.D) (hx : x ∉ s.g.D) => h.newD hd.deletions hx' hx
  have hsr := h.staleRule
  have htok := h.tokens_part hd.tokens
  have hpriv := fun x (hx : s'.g.Reserved x) => h.reservedPrivate hd hx
  have hmsh : ∀ x, s'.g.Marked x → ∃ o, s'.g.V.heap x = some o ∧ isUnshared o.1.rc = false := by
    intro x hx'
    rcases h.step.marks_or with ⟨D, hmk⟩ | ⟨hw, -⟩ | hc
    · obtain ⟨hx, hxD⟩ := GState.marked_unmark hmk hx'
      obtain ⟨o, ho, hu⟩ := hd.markedShared x hx
      by_cases e : s'.g.V.heap x = s.g.V.heap x
      · rw [e]; exact ⟨o, ho, hu⟩
      rcases h.access_heap x e with h0 | ha | ⟨hdl, -⟩ | ⟨hw, -⟩ | ⟨hc, -⟩ | ⟨-, op, hop, -, hpx⟩
      · rw [h0] at ho; cases ho
      · exact absurd ha (hd.markedHidden x hx).2.2.2
      · exact hdl.shared_keep hd.deletions ho hu (hd.markedHidden x hx).2.2.1
      · exact hw.markedShared hd.markedShared x hx'
      · exact hc.markedShared hd.markedShared x hx'
      · exact absurd hx (hd.opPublic hop hpx).1
    · exact hw.markedShared hd.markedShared x hx'
    · exact hc.markedShared hd.markedShared x hx'
  -- what is marked after the step was marked or reserved before it, so hidden as it is
  have hmhid : ∀ x, s'.g.Marked x →
      (¬ s'.g.CallReserved x → ¬ CallAccessible hf s' x) ∧ ¬ Q x ∧ x ∉ s'.g.D ∧
        ¬ OtherAccessible hf s' x := by
    have hhid : ∀ x, s.g.Marked x ∨ s.g.Reserved x → (s.g.V.heap x).isSome ∧
        (¬ s.g.CallReserved x → ¬ CallAccessible hf s x) ∧ ¬ Q x ∧ x ∉ s.g.D ∧
          ¬ OtherAccessible hf s x := by
      intro x hx
      rcases hx with hm | hr
      · obtain ⟨o, ho, -⟩ := hd.markedShared x hm
        obtain ⟨h1, h2, h3, h4⟩ := hd.markedHidden x hm
        exact ⟨by rw [ho]; rfl, h1, h2, h3, h4⟩
      · obtain ⟨h1, h2, h3⟩ := hd.reserved x hr
        exact ⟨hd.reservedLive x hr, fun hnc hv => h1 hnc hv.visible, h2, h3,
          (hd.reservedPrivate x hr).1⟩
    intro x hx'
    have hh := hhid x (h.step.marked_back hx')
    refine ⟨fun hnc hv => ?_, hh.2.2.1, fun hxD => hh.2.2.2.1 (h.step.marked_D hx' hxD), fun ha => ?_⟩
    · have hnc' : ¬ s.g.CallReserved x := fun hc => hnc ((GState.callReserved_congr h.callMarks x).2 hc)
      rcases h.callAccessible_back hd.deletions hv with h0 | ha | hv0 | ⟨-, hq⟩
      · have := hh.1; rw [h0] at this; cases this
      · exact hh.2.2.2.2 ha
      · exact hh.2.1 hnc' hv0
      · exact (h.step.marked_back hx').elim (hd.pendPublic x hq).1 (hd.pendPublic x hq).2
    · rcases h.step.marks_or with ⟨D, hmk⟩ | ⟨hw, -⟩ | hc
      · rcases h.otherAccessible_tight hd.deletions hmk ha with h0 | ha0 | ⟨-, hq⟩
        · have := hh.1; rw [h0] at this; cases this
        · exact hh.2.2.2.2 ha0
        · exact (h.step.marked_back hx').elim (hd.pendPublic x hq).1 (hd.pendPublic x hq).2
      · exact hw.markedPrivate h.mine_eq (fun y hy => (hhid y hy).2.2.2.2) hx' ha
      · exact hh.2.2.2.2 (hc.otherAccessible_back h.mine_eq
          (h.step.incPending_eq hd.deletions hc.pend_eq) ha)
  have hwfr := h.writerFrame
  have hwu := h.writer_unchanged hd
  -- the call's own records are kept, what they reserve and reach with them
  have hcp : ∀ q, s'.g.callParked q ≤ s'.mine q + hf q := fun q => by
    rw [GState.callParked_congr h.callMarks, h.mine_eq]; exact hd.callParked q
  have hcmk : ∀ r ∈ s'.g.marks, r.byCall = true → r.failed = false ∧ ∀ x ∈ r.res,
      OwnedReach s'.g.V.heap s'.g.L (· ∈ r.res) (fun q => 0 < r.parked q ∧ q ∈ r.res) x := by
    intro r hr hb
    have : r ∈ s'.g.marks.filter (·.byCall) := List.mem_filter.mpr ⟨hr, hb⟩
    rw [h.callMarks] at this
    have hr0 := (List.mem_filter.mp this).1
    exact ⟨(hd.callMark r hr0 hb).1, fun x hx => h.callReach hd hr0 hb ((hd.callMark r hr0 hb).2 x hx)⟩
  have hone : (s'.g.marks.filter (·.byCall)).length ≤ 1 := by rw [h.callMarks]; exact hd.callOne
  have hpe := h.pend_eq
  have hpf := h.pendFrame
  have hpw : s'.g.PendingWF := by
    rcases hpe with hpe | hps
    · refine hd.pendWF.step_eq hpe (fun a => h.step.incPending_eq hd.deletions hpe a)
        (fun op hop y hy o ho =>
          let ⟨_, h2, h3⟩ := hpf op hop y (op.nodes_keptAt _ hy) o ho
          ⟨hpf.body hop (op.nodes_keptAt _ hy) ho, h2, h3, fun z => h.step.edgeInc_eq hd.deletions hpe y z⟩)
        (fun x w b l hm' o ho => hpf.window (by rw [← hpe]; exact hm') hm' ho)
        fun x w b l hm' y o hy ho hu => ?_
      have hm : PendingOp.refGet x w b l ∈ s.g.pend := by rw [← hpe]; exact hm'
      rcases hy with rfl | ⟨e, hs⟩
      · obtain ⟨⟨o', ho', -⟩, -⟩ := hpf.window hm hm' ho
        exact ⟨o', ho', h.step.shared_fwd ho ho' hu⟩
      rw [e] at ho ⊢
      have hpk : 1 ≤ s.g.pendHeld w ∧ 1 ≤ s'.g.pendHeld w :=
        ⟨GState.pendHeld_windowWord hm hs, GState.pendHeld_windowWord hm' hs⟩
      have := hd.committed w; have := h.notPending w; have := h.step.held w
      obtain ⟨-, o', ho'⟩ := (h.step.inv hd.inv hd.deletions).1.held_live (a := w) (by omega)
      exact ⟨o', ho', h.step.shared_fwd ho ho' hu⟩
    · -- a window's saved word is shared: the ref, unmarked, owns it (`sharedClosed`)
      refine hps.pendWF hd.pendWF fun x w l hpd hs => ?_
      obtain ⟨hd₀, size, hx, hx', hw0, hxsh, hxD, hst⟩ := hps.open_heap hpd
      have hb : ∀ {o o' : Obj}, s.g.V.heap x = some o → s'.g.V.heap x = some o' → o'.2 ≠ o.2 :=
        fun ho ho' e => by
          rw [hx] at ho; rw [hx'] at ho'; cases ho; cases ho'
          simp only [ObjBody.sealed.injEq, List.cons.injEq, and_true, true_and] at e
          exact hw0 e.symm
      have hne : s'.g.V.heap x ≠ s.g.V.heap x := fun e => hb hx (e ▸ hx) rfl
      have hxm : ¬ s.g.Marked x := fun hm => by
        rcases h.access_heap x hne with h0 | ha | ⟨hdl, -⟩ | ⟨hw, -⟩ | ⟨hc, -⟩ | ⟨-, op, hop, -, hr⟩
        · rw [hx] at h0; cases h0
        · exact (hd.markedHidden x hm).2.2.2 ha
        · exact hb hx hx' (hdl.body hx hx')
        · exact hb hx hx' (hw.body_eq hx hx')
        · exact hb hx hx' (hc.body hx hx')
        · exact (hd.pendPublic x (GState.OpReach.pendReach hop hr)).1 hm
      exact hd.sharedClosed.ref_word hx hxsh hxD hxm (hst w) hw0 hs
  -- what the operations in flight expose after the step they exposed before it, or the
  -- other threads reached, or it was absent: a step but an operation's own keeps the
  -- operations, and an operation's own step parks or acquires only what the other
  -- threads reached (`OtherStep.notPending`, `OtherStep.access`)
  have hpb : ∀ x, s'.g.PendReach x →
      s.g.V.heap x = none ∨ OtherAccessible hf s x ∨ s.g.PendReach x := fun x hx => by
    rcases h.step.marks_or with ⟨D, hmk⟩ | ⟨hw, -⟩ | hc
    · have hmh := GState.markHeld_unmark hmk
      have hx' := GState.PendReach.of_roots hpw (Rt := fun r => 0 < s'.g.pendHeld r ∨
          0 < s'.g.L.count (.incPending r) ∨
            ((∃ o, s'.g.V.heap r = some o ∧ o.1.rc = 0) ∧ r ∉ s'.g.D))
        (fun r h => .inl h) (fun r h => .inr (.inl h))
        (fun r o ho h0 hrD => .inr (.inr ⟨⟨o, ho, h0⟩, hrD⟩)) hx
      have := h.reach_back_gen hd.deletions (h.unparked_of_unmark hmk) (R := s.g.PendReach)
        (fun hy ho hlt => .edge hy ho hlt trivial) (fun r hr => ?_) hx'
      · exact this.imp_right (Or.imp_right fun h' => h'.elim id And.right)
      rcases hr with hr | hr | ⟨⟨o', ho', h0⟩, hrD⟩
      · by_cases hle : s'.g.pendHeld r ≤ s.g.pendHeld r
        · exact .inr (.inr (.inl (.root (.inl (by omega)))))
        by_cases hcr : min (p r) (s'.g.winHeld r - s.g.winHeld r) = 0
        · refine .inr (.inl (.root (.inl ?_)))
          have := h.notPending r; have := hmh r; simp only [GState.parkedHeld]; omega
        -- a get's own step parks the word reference it produces
        have hp : 0 < p r := by omega
        rcases h.access_acquired r hp with h0 | ha | ⟨hdl, -⟩ | ⟨hw, -⟩ | ⟨hc, -⟩ |
            ⟨hps, op, hop, -, hpx⟩
        · exact .inl h0
        · exact .inr (.inl ha)
        · have h1 := hdl.held r; have h2 := h.1.held r; have h3 := h.1.consumed_le r; omega
        · rw [h.step.zero_of_marks hw.marks_ne] at hp; exact absurd hp (Nat.lt_irrefl 0)
        · rw [h.step.zero_of_marks hc.marks_ne] at hp; exact absurd hp (Nat.lt_irrefl 0)
        · exact .inr (.inr (.inl (GState.OpReach.pendReach hop hpx)))
      · by_cases hle : s'.g.L.count (.incPending r) ≤ s.g.L.count (.incPending r)
        · refine .inr (.inr (.inl (.root (.inr (.inl ?_)))))
          rw [← hd.pendWF.ledger]; omega
        have hp : 0 < p r := by have := h.step.incPending_le hd.deletions r; omega
        rcases h.access_acquired r hp with h0 | ha | ⟨hdl, -⟩ | ⟨hw, -⟩ | ⟨hc, -⟩ |
            ⟨hps, op, hop, -, hpx⟩
        · exact .inl h0
        · exact .inr (.inl ha)
        · have h1 := hdl.held r; have h2 := h.1.held r; have h3 := h.1.consumed_le r; omega
        · rw [h.step.zero_of_marks hw.marks_ne] at hp; exact absurd hp (Nat.lt_irrefl 0)
        · rw [h.step.zero_of_marks hc.marks_ne] at hp; exact absurd hp (Nat.lt_irrefl 0)
        · exact .inr (.inr (.inl (GState.OpReach.pendReach hop hpx)))
      · by_cases e : s'.g.V.heap r = s.g.V.heap r
        · rw [e] at ho'
          refine .inr (.inl (.root (.inr ⟨⟨o', ho', h0⟩, fun hr => ?_⟩)))
          have := h.1.D_back hr hrD; rw [e, ho'] at this; cases this
        · rcases h.access_heap r e with h0' | ha | ⟨hdl, -⟩ | ⟨hw, -⟩ | ⟨hc, -⟩ | ⟨hps, -⟩
          · exact .inl h0'
          · exact .inr (.inl ha)
          · exact absurd (ho'.trans (hdl.persistent_back ho' h0).symm) e
          · exact absurd (ho'.trans (hw.persistent_back ho' h0).symm) e
          · exact absurd (ho'.trans (hc.persistent_back ho' h0).symm) e
          · exact absurd (ho'.trans (hps.persistent_back ho' h0).symm) e
    · exact .inr (.inr ((hw.reach_back hx).trans_roots fun r hr =>
        .root ((GState.pendRoot_of_eq hw.pend_eq r).1 hr)))
    · exact .inr (.inr ((hc.reach_back hx).trans_roots fun r hr =>
        .root ((GState.pendRoot_of_eq hc.pend_eq r).1 hr)))
  -- what is reserved after the step was before it, or the marking it starts reserves,
  -- which no reference left unparked reaches
  have hRu : ∀ x, s'.g.Reserved x → s.g.Reserved x ∨ ¬ s'.g.UnparkedReach x := fun x hx => by
    rcases h.step.marks_or with ⟨D, hmk⟩ | ⟨hw, -⟩ | hc
    · exact .inl ((GState.reserved_unmark hmk x).1 hx)
    · rcases hw.parking with ⟨-, hr1⟩ | ⟨i, r, -, -, hr2, -⟩
      · exact (hr1 x hx).imp_right fun h => h.1
      · exact .inl (hr2 x hx).1
    · exact .inl (hc.reserved_back hx)
  have hold : ∀ x, s.g.Marked x ∨ s.g.Reserved x → s'.g.PendReach x → False := fun x hx hp => by
    have hlive : (s.g.V.heap x).isSome := hx.elim
      (fun hm => let ⟨o, ho, _⟩ := hd.markedShared x hm; by rw [ho]; rfl) (hd.reservedLive x)
    have hna : ¬ OtherAccessible hf s x :=
      hx.elim (fun hm => (hd.markedHidden x hm).2.2.2) fun hr => (hd.reservedPrivate x hr).1
    rcases hpb x hp with h0 | ha | hq
    · rw [h0] at hlive; cases hlive
    · exact hna ha
    · exact hx.elim (hd.pendPublic x hq).1 (hd.pendPublic x hq).2
  have hmb : ∀ x, s'.g.Marked x → s.g.Marked x ∨ s.g.Reserved x := fun x hm => h.step.marked_back hm
  obtain ⟨hmove, hkeep, hbody⟩ := h.frame hd
  obtain ⟨he, hcm, hcmQ, hm, hch, -, -, -⟩ := h
  -- what the markings park is beside the call's and the caller's after the step
  have hmh : ∀ q, s'.mine q + hf q + s'.g.markHeld q ≤ s'.g.held q := fun q => by
    have := hcm q
    rw [hm, he.held q]; omega
  obtain ⟨-, -, -, hskip⟩ := he.ledger hd.deletions
  have hinv' := he.inv hd.inv hd.deletions
  have hsh' := he.shape hd.inv hd.deletions
  have hheld := he.held
  have hge : ∀ q, s'.mine q + hf q ≤ s'.g.held q := fun q => by
    rw [hm, hheld]; have := hcm q; omega
  -- the committed references: a step's new pending acquisitions are references it
  -- produces (`EnvStep.incPending_le`), the rest `OtherStep.notPending`'s
  have hcom : ∀ q,
      s'.mine q + hf q + s'.g.markHeld q + s'.g.pendHeld q + s'.g.L.count (.incPending q) ≤
        s'.g.held q :=
    fun q => by
    have h1 := hcmQ q
    have h2 := he.incPending_le hd.deletions q
    rw [hm, hheld]
    by_cases h0 : 0 < s'.g.winHeld q - s.g.winHeld q
    · have := (he.winCredit q h0).2; omega
    · omega
  -- a `stale` source off the deletion list visible after the step was visible before it
  have hsrc' := hd.staleSource_step hinv'
    (fun y hy hy' => Classical.byContradiction fun hn => by
      have := he.D_back hy hn; rw [this] at hy'; cases hy')
    (fun y z hyD hy => by
      -- a source whose `stale` entries change is one the call did not see, nor sees after
      by_cases e : s'.g.L.count (.stale y z) = s.g.L.count (.stale y z)
      · exact .inl e
      refine .inr fun hv => ?_
      obtain ⟨hay, hnv⟩ := hsr y z hyD hy e
      rcases hvb y hv with ⟨-, h | hM⟩ | ⟨h0, -⟩
      · exact hnv h
      · exact e (hMk y hM z hy)
      · have := OwnedReach.isSome hd.inv.1 (fun r hr => by
          rcases hr with hr | ⟨⟨o, ho, -⟩, -⟩
          · obtain ⟨_, _, h⟩ := hd.inv.1.held_live (a := r) (by omega); rw [h]; rfl
          · rw [ho]; rfl) hay
        rw [h0] at this; cases this)
    fun y x hx _ hv => by
      rcases hvb y hv with ⟨-, h | hM⟩ | ⟨h0, -⟩
      · exact h
      · have := hMs y hM x; omega
      · have := hd.inv.1.stale_le y x
        rw [h0] at this; simp only [Option.map_none, Option.getD_none] at this; omega
  have hph : ∀ q, s.g.pendHeld q ≤ s.g.held q := fun q => by have := hd.committed q; omega
  have hph' : ∀ q, s'.g.pendHeld q ≤ s'.g.held q := fun q => by have := hcom q; omega
  -- no object of `Q` is put on the deletion list: a single-threaded one is not the other
  -- threads', and a multi-threaded one, which the caller retains, keeps another reference
  have hQD : ∀ a, Q a → a ∉ s'.g.D := by
    intro a hq ha'
    have ha := hd.notDeleting a hq
    rcases he.deleting with ⟨hD, -⟩ | hdl
    · rw [hD] at ha'; exact ha ha'
    obtain ⟨hV, hLs, ⟨o, ho, hrc⟩, hnew⟩ := hdl.D_new hd.deletions ha' ha
    rcases Int.lt_or_gt_of_ne hrc with hneg | hpos
    · cases (hd.retained a o hq ho hneg).retained with
      | root hr =>
        rcases hnew with ⟨hc1, hh1⟩ | ⟨hh0, -⟩
        · have := hcm a; omega
        · have := hd.held_ge a; omega
      | @edge y _ oy hy hoy hlt _ =>
        have hyD := LRetained.notD hd.inv.1 (fun r => by have := hd.held_ge r; omega) hph hy
        obtain ⟨op, hop, -, hc⟩ := GState.logHeap_count_le hoy
        have hc := hc a
        by_cases hw : s.g.getWin y = some a ∧ ¬ IsScalar a
        · -- a window's word is parked by the window: the deletion drops no last reference
          have hpk := GState.getWin_pendHeld hw.1 hw.2
          rcases hpe with hpe | hps
          · have e : s'.g.pendHeld a = s.g.pendHeld a := by unfold GState.pendHeld; rw [hpe]
            have e' : s'.g.winHeld a = s.g.winHeld a := by unfold GState.winHeld; rw [hpe]
            have := hcmQ a; have := hph a
            rcases hnew with ⟨hc1, hh1⟩ | ⟨hh0, -⟩ <;> omega
          · rw [hps.kept.1] at ha'; exact ha ha'
        · simp only [hw, ite_false, Nat.add_zero] at hc
          have := (hinv'.1.unref (.inl ha')).2.2 y op (by rw [hV]; exact hop)
          rw [hLs y a hyD] at this; omega
    · have hown := hd.owned a o hq ho (by simp [isUnshared, hpos])
      rcases hnewD a ha' ha with h | h
      · exact hown.1 h
      · exact hown.2 h
  have hmv : ∀ a o o', Q a → s.g.V.heap a = some o → s'.g.V.heap a = some o' →
      MtMove o.1.rc o'.1.rc ∧ (o.1.rc = 0 → o'.1.rc = 0) := fun a o o' hq ho ho' =>
    ⟨(hmove a o o' hq ho ho').2, fun h0 => by
      rw [hkeep a o hq ho (by omega), ho] at ho'; cases ho'; exact h0⟩
  have hstale : ∀ y z, LRetained hf s.g y → (s'.g.V.heap y).isSome →
      s'.g.L.count (.stale y z) = s.g.L.count (.stale y z) := fun y z hry hy =>
    Classical.byContradiction fun e =>
      (hsr y z (LRetained.notD hd.inv.1 (fun r => by have := hd.held_ge r; omega) hph hry) hy e).2
        (LRetained.visible hd hry)
  have hwin : ∀ y w, s.g.getWin y = some w → ¬ IsScalar w → 1 ≤ s.g.held w := fun y w hy hs =>
    Nat.le_trans (GState.getWin_pendHeld hy hs) (hph w)
  have hwin' : ∀ y w, s'.g.getWin y = some w → ¬ IsScalar w → 1 ≤ s'.g.held w := fun y w hy hs =>
    Nat.le_trans (GState.getWin_pendHeld hy hs) (hph' w)
  -- the bodies the caller retains, read with the open get windows: kept, but at a
  -- writer's destination, which the call does not see (`PendingEdgesWF.hidden`)
  have hlog : (∀ a o o', LRetained hf s.g a → s.g.V.heap a = some o → s'.g.V.heap a = some o' →
        o'.2 = o.2 ∨ SlotWrite o.2 o'.2 ∧ ∃ size w, o.2 = .sealed .thunk size w) ∨
        PendStep A c p s.g s'.g →
      ∀ a o o', StableReach hf s.g a → s.g.logHeap a = some o → s'.g.logHeap a = some o' →
        ∀ z, o.2.stable.refs.count z ≤ o'.2.stable.refs.count z := by
    intro hb a o o' hr ho ho' z
    have hrl := hr.retained
    rcases hpe with hpe | hps
    · rcases hb with hb | hps
      · obtain ⟨q, hq, hq1⟩ := GState.logHeap_some_inv ho
        obtain ⟨q', hq', hq1'⟩ := GState.logHeap_some_inv ho'
        rcases hb a q q' hrl hq hq' with e | ⟨hsw, size, w, hth⟩
        · rw [GState.logHeap_body hpe (fun _ _ h1 h2 => by
            rw [hq] at h1; rw [hq'] at h2; cases h1; cases h2; exact e) ho ho']
          exact Nat.le_refl _
        · have e1 := GState.logHeap_of_body hq (by rw [hth]; intro _ h; cases h)
          rw [ho] at e1; cases e1
          have e2 := GState.logHeap_of_body hq' (fun size' h' => by
            rw [hth, h'] at hsw; cases hsw)
          rw [ho'] at e2; cases e2
          exact hsw.stable_le ⟨size, w, hth⟩ z
      · rw [hps.logBody hd.pendWF (fun w hw e => ?_) ho ho']; exact Nat.le_refl _
        subst e
        have hw' : w ∈ s.g.writers := List.mem_filterMap.2 ⟨_, hw, rfl⟩
        exact (hd.pendingEdge.hidden w hw') (LRetained.visible hd hrl)
    · rw [hps.logBody hd.pendWF (fun w hw e => ?_) ho ho']; exact Nat.le_refl _
      subst e
      have hw' : w ∈ s.g.writers := List.mem_filterMap.2 ⟨_, hw, rfl⟩
      exact (hd.pendingEdge.hidden w hw') (LRetained.visible hd hrl)
  -- what the caller retains of the multi-threaded objects of `Q` survives: the step keeps
  -- the bodies of what the caller retains, or is an update that empties no stable slot
  -- on a stable path to one (`UpdateStep.keepQ`), or a ref's exchange that keeps what each level
  -- retains (`RefSwapOK`)
  have hret : ∀ a o, Q a → s.g.V.heap a = some o → o.1.rc < 0 →
      (∃ o', s'.g.V.heap a = some o') ∧ StableReach hf s'.g a := by
    intro a o hq ho hneg
    have hr := hd.retained a o hq ho hneg
    have hstep := fun (hb : ∀ a o o', StableReach hf s.g a → s.g.logHeap a = some o →
        s'.g.logHeap a = some o' → ∀ z, o.2.stable.refs.count z ≤ o'.2.stable.refs.count z) => by
      obtain ⟨-, h1, h2⟩ := StableReach.step hd.inv.1 hinv'.1
        (fun r hr => ⟨by have := hd.held_ge r; omega, by have := hge r; omega⟩)
        hb (fun y z hy => hstale y z hy.retained) hwin hwin' hr
      exact (⟨h1, h2⟩ : (∃ o', s'.g.V.heap a = some o') ∧ StableReach hf s'.g a)
    rcases hbody with hbody | ⟨y, oy, oy', hu⟩ | ⟨x, ox, b, hx, hsw, hH, hL, hpd, hns, hok⟩ | hps
    · exact hstep (hlog (.inl hbody))
    · rcases StableReach.update hu (hd.pendWF.getWin_none hu.obj hu.guard.unshared) hr with h1 | h1
      · refine ⟨Option.isSome_iff_exists.mp ?_, h1⟩
        exact LRetained.isSome hinv'.1 (fun r => by have := hge r; omega) hph' h1.retained
      · obtain ⟨u, ⟨hu0, hz⟩, hreach⟩ := h1.exists_root
        exact absurd hreach (hu.keepQ u hu0 hz a o hq ho hneg)
    · -- a ref's exchange keeps what the frame retains (`RefSwapOK`, the policy's head)
      have h1 : StableReach hf s'.g a := by
        have h0 := hok.2.2.2.1 Q hf (List.mem_cons_self ..) a o hq ho hneg hr
        refine (?_ : ∀ g : GState, StableReach hf g a → g.V.heap = s'.g.V.heap →
          g.pend = s'.g.pend → g.L = s'.g.L → StableReach hf s'.g a) _ h0
          (by rw [hH]) (by rw [hpd]) (by rw [hL])
        intro g hg h1 h2 h3
        have e : g.logHeap = s'.g.logHeap := by
          funext y; unfold GState.logHeap GState.getWin; rw [h1, h2]
        unfold StableReach at hg ⊢; rw [e, h3] at hg; exact hg
      exact ⟨Option.isSome_iff_exists.mp
        (LRetained.isSome hinv'.1 (fun r => by have := hge r; omega) hph' h1.retained), h1⟩
    · exact hstep (hlog (.inr hps))
  -- the writers' records: a writer's own step keeps them (`PendStep.pendingEdges`), any
  -- other step keeps each destination as it was (`OtherStep.writerFrame`), hidden
  have hpend : PendingEdgesWF hf s' := by
    rcases hpe with hpe | hps
    · refine hd.pendingEdge.frame (hpk := hpf) (by unfold GState.writers; rw [hpe])
        (fun r a => he.edgeInc_eq hd.deletions hpe r a) fun w hw => ?_
      have hw' : w ∈ s'.g.writers := by unfold GState.writers; rw [hpe]; exact hw
      obtain ⟨hhd', hrD', hrR', hst'⟩ := hwfr w hw hw'
      have hr' : s'.g.V.heap w.dst = s.g.V.heap w.dst :=
        Classical.byContradiction fun hne => hwu hpe hw (.inl hne)
      have hnv := hd.pendingEdge.hidden w hw
      have hrR := (hd.pendingEdge.wf w hw).notReserved
      obtain ⟨hd₀, cap, xs, ho, -⟩ := (hd.pendingEdge.wf w hw).body
      refine ⟨hr', hrD', hrR', hst', fun hv => ?_, hhd',
        he.negSrcless_back hd.deletions hpe ho ((hd.pendingEdge.wf w hw).rc _ ho) (by rw [hr', ho])⟩
      rcases hvb w.dst hv with ⟨-, h | hM⟩ | ⟨h0, -⟩
      · exact hnv h
      · rcases hMc w.dst hM with e | hR
        · exact e hr'
        · exact hrR hR
      · rw [ho] at h0; cases h0
    · exact hps.pendingEdges (hpk := hpf) hd.pendingEdge hm (fun q => by have := hcmQ q; omega)
        (fun q => by have := hd.committed q; omega) hd.inv.1
  have hpp : ∀ x, s'.g.PendReach x → ¬ s'.g.Marked x ∧ ¬ s'.g.Reserved x := fun x hx =>
    ⟨fun hm => hold x (hmb x hm) hx, fun hr => (hRu x hr).elim (fun hr0 => hold x (.inr hr0) hx)
      fun hu => hu (GState.PendReach.unparked hpw hcom hcp hx)⟩
  obtain ⟨hr, hd', -⟩ := hd.step (fun _ h => h) (fun _ h h' => absurd h h')
    (hsrc := hsrc') (hsh' := hsh') (htok := htok)
    (hres := hres) (hmkd := hmkd) (hlive := hlive) (hdisj := hdisj) (hmh := hmh) (hpriv := hpriv)
    (hmsh := hmsh) (hpend := hpend) (hmhid := hmhid) (hcp := hcp) (hcmk := hcmk) (hone := hone) (hpw := hpw) (hpp := hpp)
    (hlw := he.ledgerWF hd.inv hd.deletions hd.ledgerWF) (hwq := he.winNotQ hd.winNotQ)
    (hsc := he.sharedClosed hd.inv hd.deletions hd.markedShared hd.sharedClosed)
    hinv' hQD hge hcom hmv (fun a o o' hq ho ho' => (hmove a o o' hq ho ho').1) hkeep hret
    fun a o' hq ho' hpos => by
      obtain ⟨o, ho, hpos₀⟩ := hd.st_back hmv hq ho' hpos
      have hown := hd.owned a o hq ho hpos₀
      refine ⟨fun hz => ?_, fun hz => ?_⟩
      · rcases hacc hz with h0 | h | h
        · rw [ho] at h0; cases h0
        · exact hown.1 h
        · exact hown.2 h
      · rcases hdacc hz with h0 | h | h
        · rw [ho] at h0; cases h0
        · exact hown.1 h
        · exact hown.2 h
  exact ⟨hr, hd', hinv'⟩

/-- Bytes written apart from a range keep it. -/
theorem Agree.of_writesOnly {rd rd' : ByteReader} {p n c m : Nat} (hw : WritesOnly rd rd' p n)
    (h : p + n ≤ c ∨ c + m ≤ p) : Agree rd rd' c m :=
  fun x h1 h2 => hw x (by omega)

/-- A writer's destination's one reference is parked: a step consuming
references beside the parked ones (`OtherStep.notPending`) consumes none of it. -/
theorem PendingEdgesWF.consumed {hf c : Nat → Nat} {s : RunState} (hp : PendingEdgesWF hf s)
    {g' : GState} (hc : ∀ q, c q + s.mine q + hf q + g'.markHeld q + s.g.pendHeld q +
      s.g.L.count (.incPending q) ≤ s.g.held q) {w : EdgeWriter} (hw : w ∈ s.g.writers) :
    c w.dst = 0 := by
  have := hc w.dst; have := GState.pendHeld_dst hw; have := (hp.wf w hw).held; omega

/-- **A deletion step is another thread's step**: a deletion step from a
state of the global invariant and the deletions' shape, consuming only
references beside the call's and the caller's (the drop of the last
reference that starts it), producing none, and decrementing no
unshared object the call or the caller holds (`hst`), with the
call's and the caller's tokens kept as `OtherStep.tokens` asks (`hmt`,
`hht`, `htok`), the markings kept (`hmk`) and what they reserve allocated and private
(`hlive`, `hpriv`: `Discipline.reservedLive`, `Discipline.reservedPrivate`), the
call's own records' marked objects among what they reserve (`hcd`:
`Discipline.callDone`, so the deletion, which unmarks only what it deletes, keeps
the call's records), meets
`OtherStep`'s rules: what it changes is the object it frees, being
deleted, or the child it drops, reached by an owning edge from one
(`DelAccess`), or, at its start, the root whose count word it rewrites
in place (its heap entry kept: a multi-threaded `-1` zeroed, a
single-threaded `1` left as it is), `OtherAccessible` through the
reference whose drop starts it; it stores nothing; and it changes no body. Its consumed
reference is beside the markings' parked ones too (`hc`), so it is none
of a reserved object's (a reserved object's references are all parked).
The edge writers' records (`hpe`, the discipline's `pendingEdge`) give
`OtherStep.writerFrame`: a destination holds one reference, the
writer's, and no edge, so the deletion neither frees nor reaches it. The
view is laid out
(`hlay`), so the bytes the step writes (a count word, a worklist link, a
freed block with its allocator slack) change no byte of another object's
storage, which `OtherStep`'s byte-keyed rules (`GState.Changed`) ask. -/
theorem DelStep.otherStep {c : Nat → Nat} {s s' : RunState} {X : Nat → Prop}
    (h : DelStep A c s.g s'.g) (hinv : s.g.Inv) (hsh : s.g.DelShape)
    (hlay : s.g.V.LaidOff A X s.g.rd)
    (hc : ∀ q, c q + s.mine q + hf q + s.g.markHeld q ≤ s.g.held q)
    (hcQ : ∀ q, c q + s.mine q + hf q + s.g.markHeld q + s.g.pendHeld q +
      s.g.L.count (.incPending q) ≤ s.g.held q)
    (hm : s'.mine = s.mine)
    (hst : ∀ x o, s.g.V.heap x = some o → isUnshared o.1.rc = true → DelAccess s x →
      s.mine x + hf x = 0)
    (hraw : s'.g.raw = s.g.raw) (hresv : s'.g.resv = s.g.resv)
    (hmt : s'.mineTok = s.mineTok) (hht : s'.hfTok = s.hfTok)
    (htok : ∀ b, s.mineTok b ∨ s.hfTok b →
      (s'.g.raw ++ s'.g.resv).count b = (s.g.raw ++ s.g.resv).count b ∧
        s'.g.V.pending.count b = s.g.V.pending.count b ∧
        ∀ x, b.1 ≤ x → x < b.1 + b.2 → s'.g.rd x = s.g.rd x)
    (hmk : s'.g.marks = s.g.marks.map (Marking.unmark s'.g.D))
    (hlive : ∀ x, s.g.Reserved x → (s.g.V.heap x).isSome)
    (hpriv : ∀ x, s.g.Reserved x → ¬ OtherAccessible hf s x ∧ ¬ DelAccess s x)
    (hpe : PendingEdgesWF hf s)
    (hcd : ∀ r ∈ s.g.marks, r.byCall = true → ∀ x ∈ r.done, x ∈ r.res)
    (hpd : s'.g.pend = s.g.pend := by exact rfl)
    (hpk : s.g.PendKept s'.g := by exact GState.PendKept.of_nil rfl) :
    OtherStep A Ψ Q hf c (fun _ => 0) s s' := by
  -- a reserved object's references are all parked: the step consumes none of them
  have hres : ∀ x, s.g.Reserved x → (s.g.V.heap x).isSome ∧ c x = 0 ∧ ¬ DelAccess s x :=
    fun x hx => ⟨hlive x hx, Nat.eq_zero_of_not_pos fun hp =>
      (hpriv x hx).1 (.root (.inl (by have := hcQ x; simp only [GState.parkedHeld]; omega))),
      (hpriv x hx).2⟩
  -- a reserved object is not deleted: the call's records are kept
  have hresD : ∀ x, s.g.Reserved x → x ∉ s'.g.D := fun x hx hxD' => by
    obtain ⟨-, hcx, hdx⟩ := hres x hx
    by_cases hxD : x ∈ s.g.D
    · exact hdx (.root hxD)
    · obtain ⟨-, -, -, ⟨hc1, -⟩ | ⟨-, b, hb, ob, hob, hlt⟩⟩ := h.D_new hsh hxD' hxD
      · omega
      · exact hdx (.edge (.root hb) hob hlt trivial)
  have hcm : s'.g.marks.filter (·.byCall) = s.g.marks.filter (·.byCall) := by
    rw [hmk, List.filter_map]
    have key : ∀ l : List Marking, (∀ r ∈ l, r.byCall = true → ∀ x ∈ r.done, x ∈ r.res) →
        (∀ r ∈ l, ∀ x ∈ r.res, x ∉ s'.g.D) →
        (l.filter ((·.byCall) ∘ Marking.unmark s'.g.D)).map (Marking.unmark s'.g.D) =
          l.filter (·.byCall) := by
      intro l h1 h2
      induction l with
      | nil => rfl
      | cons r t ih =>
        have ih' := ih (fun r' hr' => h1 r' (List.mem_cons_of_mem _ hr'))
          (fun r' hr' => h2 r' (List.mem_cons_of_mem _ hr'))
        cases hb : r.byCall
        · simp only [List.filter_cons, Function.comp, Marking.unmark, hb, Bool.false_eq_true,
            ↓reduceIte]
          exact ih'
        · simp only [List.filter_cons, Function.comp, Marking.unmark, hb, ↓reduceIte, List.map_cons]
          rw [ih']
          congr 1
          have hf : r.done.filter (fun x => decide (x ∉ s'.g.D)) = r.done :=
            List.filter_eq_self.mpr fun x hx =>
              decide_eq_true (h2 r List.mem_cons_self x (h1 r List.mem_cons_self hb x hx))
          rw [hf]
          cases r; cases hb; rfl
    exact key _ hcd fun r hr x hx => hresD x ⟨r, hr, hx⟩
  have hmh : ∀ q, s'.g.markHeld q = s.g.markHeld q := fun q => by
    exact GState.markHeld_unmark hmk q
  have hc' : ∀ q, c q + s.mine q + hf q + s'.g.markHeld q ≤ s.g.held q :=
    fun q => by rw [hmh]; exact hc q
  have hcQ' : ∀ q, c q + s.mine q + hf q + s'.g.markHeld q + s.g.pendHeld q +
      s.g.L.count (.incPending q) ≤ s.g.held q :=
    fun q => by rw [hmh]; exact hcQ q
  -- what the step changes is being deleted, or the child it drops
  have hch : ∀ x, s'.g.V.heap x ≠ s.g.V.heap x →
      DelAccess s x ∧ (x ∈ s.g.D ∨ ∀ o, s.g.V.heap x = some o → isUnshared o.1.rc = true →
        s.mine x + hf x = 0) := by
    intro x hx
    cases h with
    | start _ _ _ _ _ _ _ _ _ hV => exact absurd (by rw [hV]) hx
    | @scanLive _ _ i a k w r o ow rc' hr ha ho hw _ hwo _ _ hup =>
      obtain ⟨ow', hwo', hV', -, -⟩ := hup
      by_cases e : x = w
      · subst e
        have hdx : DelAccess s x :=
          .edge (.root (hsh.active_mem hr ha)) ho (hsh.owning hr ha ho hw) trivial
        exact ⟨hdx, .inr fun o' ho' hpos => hst x o' ho' hpos hdx⟩
      · exact absurd (by rw [hV']; simp [LeanHeap.setRc, e]) hx
    | scanFinal _ _ _ _ _ _ _ _ _ _ _ _ _ _ hV => exact absurd (by rw [hV]) hx
    | @free _ _ i a k r o hr ha _ _ _ _ hf =>
      obtain ⟨o', n, -, -, hV', -⟩ := hf
      by_cases e : x = a
      · subst e; exact ⟨.root (hsh.active_mem hr ha), .inl (hsh.active_mem hr ha)⟩
      · exact absurd (by rw [hV']; simp [AllocView.freeObj, LeanHeap.erase, e]) hx
    | pop _ _ _ _ hV => exact absurd (by rw [hV]) hx
    | finish _ hV => exact absurd (by rw [hV]) hx
  -- a byte it changes of an object kept is the start's root's, whose last reference it
  -- consumes, or the dropped child's, which the deletion reaches
  have hbyte : ∀ x, s.g.ByteChanged s'.g x → s'.g.V.heap x ≠ s.g.V.heap x ∨
      ((OtherAccessible hf s x ∨ DelAccess s x) ∧ ∀ o, s.g.V.heap x = some o →
        isUnshared o.1.rc = true → s.mine x + hf x = 0) := by
    intro x hx
    cases h with
    | @start _ _ a o ho _ _ _ hheld _ _ _ _ _ hw _ _ _ _ _ _ =>
      obtain rfl := hx.eq_of_writes hw (hlay.1.apart_obj ho (by have := (hlay.1.2.1 a o ho).2; omega))
      have := hcQ x; simp only [single, ↓reduceIte] at this
      refine .inr ⟨.inl (.root (.inl (by simp only [GState.parkedHeld]; omega))), fun _ _ _ => by omega⟩
    | @scanLive _ _ i a k w r o ow rc' hr ha ho hw _ hwo _ _ hup =>
      obtain ⟨ow', hwo', -, hW, -⟩ := hup
      rw [hwo] at hwo'; cases hwo'
      obtain rfl := hx.eq_of_writes hW (hlay.1.apart_obj hwo (by have := (hlay.1.2.1 w ow hwo).2; omega))
      have hdx : DelAccess s x :=
        .edge (.root (hsh.active_mem hr ha)) ho (hsh.owning hr ha ho hw) trivial
      exact .inr ⟨.inr hdx, fun o' ho' hpos => hst x o' ho' hpos hdx⟩
    | @scanFinal _ _ i a k w r o ow hr ha ho hw _ hwo _ _ _ _ _ _ _ _ _ hW =>
      obtain rfl := hx.eq_of_writes hW (hlay.1.apart_obj hwo (by have := (hlay.1.2.1 w ow hwo).2; omega))
      have hdx : DelAccess s x :=
        .edge (.root (hsh.active_mem hr ha)) ho (hsh.owning hr ha ho hw) trivial
      exact .inr ⟨.inr hdx, fun o' ho' hpos => hst x o' ho' hpos hdx⟩
    | @free _ _ i a k r o hr ha _ _ _ _ hf =>
      obtain ⟨o', n, -, hb, hV', hW⟩ := hf
      obtain rfl := hx.eq_of_writes hW (hlay.apart_block hb)
      exact .inr ⟨.inr (.root (hsh.active_mem hr ha)), fun _ _ _ => by
        have := hinv.1.held_deleting (hsh.active_mem hr ha); have := hc x; omega⟩
    | pop _ _ _ _ _ hrd => exact absurd hx (GState.not_byteChanged hrd x)
    | finish _ _ hrd => exact absurd hx (GState.not_byteChanged hrd x)
  -- an object allocated after the step was before it, with its body
  have hback : ∀ x o', s'.g.V.heap x = some o' → ∃ o, s.g.V.heap x = some o ∧ o'.2 = o.2 := by
    intro x o' ho'
    rcases h.heap x with e | ⟨o, rc', h₁, h₂, -⟩ | e
    · rw [e] at ho'; exact ⟨o', ho', rfl⟩
    · rw [h₂] at ho'; cases ho'; exact ⟨o, h₁, rfl⟩
    · rw [e] at ho'; cases ho'
  refine ⟨.del h hraw hresv hmk hpd, hc', fun q => by rw [GState.pendHeld_of_eq hpd]; exact hcQ' q, hm, fun x hx => ?_, fun x o' y hx hy => ?_,
    fun x o ho hpos hx => ?_, fun x o o' y ho ho' hlt _ _ => ?_, hmt, hht, htok,
    OtherStep.staleRule_of fun y z hyD hy => (h.ledger hsh).1.stale hy hyD z,
    fun x hx hchg => (?_ : False).elim, fun x hx hnx => absurd ((GState.reserved_unmark hmk x).1 hx) hnx,
    fun w hw _ => ?_, hcm, .inl hpd, hpk⟩
  · rcases hx with (hx | hx) | hx
    · exact .inr (.inr (.inl ⟨h, (hch x hx).1⟩))
    · rcases hbyte x hx with hx | ⟨ha | ha, -⟩
      · exact .inr (.inr (.inl ⟨h, (hch x hx).1⟩))
      · exact .inr (.inl ha)
      · exact .inr (.inr (.inl ⟨h, ha⟩))
    · exact absurd hx (Nat.lt_irrefl 0)
  · obtain ⟨o, ho, hb⟩ := hback x o' hx
    rw [ho, hb] at hy; exact absurd hy (Nat.lt_irrefl _)
  · rcases hx with hx | hx
    · rcases (hch x hx).2 with hxD | h0
      · have := hinv.1.held_deleting hxD; have := hc x; omega
      · exact h0 o ho hpos
    · rcases hbyte x hx with hx | ⟨-, h0⟩
      · rcases (hch x hx).2 with hxD | h0
        · have := hinv.1.held_deleting hxD; have := hc x; omega
        · exact h0 o ho hpos
      · exact h0 o ho hpos
  · rw [h.body ho ho'] at hlt; exact absurd hlt (Nat.lt_irrefl _)
  · -- a reservation is not the deletion's: it changes no reserved object
    obtain ⟨hlx, hcx, hdx⟩ := hres x hx
    rcases hchg with e | ⟨z, e⟩ | ⟨hxD, hxD0⟩
    · rcases e with e | hb
      · exact hdx (hch x e).1
      · rcases hbyte x hb with e | ⟨ha | ha, -⟩
        · exact hdx (hch x e).1
        · exact (hpriv x hx).1 ha
        · exact hdx ha
    · by_cases hxD : x ∈ s.g.D
      · exact hdx (.root hxD)
      by_cases hx' : (s'.g.V.heap x).isSome
      · exact e ((h.ledger hsh).1.stale hx' hxD z)
      · refine hdx (hch x fun e' => hx' ?_).1; rw [e']; exact hlx
    · obtain ⟨-, -, -, ⟨hc1, -⟩ | ⟨-, b, hb, ob, hob, hlt⟩⟩ := h.D_new hsh hxD hxD0
      · omega
      · exact hdx (.edge (.root hb) hob hlt trivial)
  · -- a writer's destination is not the deletion's: none of its references is
    -- consumed (its one is parked), and no object has an edge to it
    have hwf := hpe.wf w hw
    have hc0 : c w.dst = 0 := hpe.consumed hcQ' hw
    have hrD : w.dst ∉ s.g.D := hwf.notD
    have hun := hwf.unref hinv.1
    have hdr : ¬ DelAccess s w.dst := OwnedReach.not_of_unowned hrD hun
    have hr' : s'.g.V.heap w.dst = s.g.V.heap w.dst :=
      Classical.byContradiction fun e => hdr (hch _ e).1
    obtain ⟨hd₀, cap, xs, hb, -⟩ := hwf.body
    refine ⟨by rw [h.held, hc0, Nat.sub_zero], fun hx => ?_,
      fun hx => hwf.notReserved ((GState.reserved_unmark hmk _).1 hx),
      fun z => (h.ledger hsh).1.stale (by rw [hr', hb]; rfl) hrD z⟩
    obtain ⟨-, -, -, ⟨hc1, -⟩ | ⟨-, b, -, ob, hob, hlt⟩⟩ := h.D_new hsh hx hrD
    · omega
    · rw [hun b ob hob] at hlt; omega

/-- **An allocator step changes no byte of an object**, in a laid-out
view: it writes a block apart from every object (`alloc`, `reserve`), a
pending block (`init`, `free`), apart from every object too, or no byte
(`adopt`, `retire`). -/
theorem AllocStep.not_byteChanged {c p : Nat → Nat} {s s' : GState} {X : Nat → Prop}
    (h : AllocStep A c p s s') (hlay : s.V.LaidOff A X s.rd) (x : Nat) :
    ¬ s.ByteChanged s' x := by
  have hpend : ∀ b ∈ s.V.pending, ∀ z o, s.V.heap z = some o → b.1 + b.2 ≤ z ∨ z + o.extent ≤ b.1 :=
    fun b hb => (hlay.2.2.1 b hb).2.2.1
  cases h with
  | alloc _ _ hap _ hw => exact GState.ByteChanged.false_of_writes hw hap.1
  | reserve _ hap _ hw => exact GState.ByteChanged.false_of_writes hw hap.1
  | @init _ _ q n q' m _ hp h1 h2 _ hw =>
    exact GState.ByteChanged.false_of_writes hw fun z o hz =>
      (hpend _ hp z o hz).imp (fun h => by simp only at h; omega) fun h => by simp only at h; omega
  | adopt _ _ _ _ _ _ _ hrd => exact GState.not_byteChanged hrd x
  | retire _ _ _ _ _ _ _ hrd => exact GState.not_byteChanged hrd x
  | free _ hp _ hw => exact GState.ByteChanged.false_of_writes hw (hpend _ hp)

/-- **An allocator step is another thread's step**, its consumed
references beside the call's and the caller's, and, on an object of `Q`
the caller holds, beside those whose increment is pending (`hcQ`, as
for every other thread's step), the call's references unchanged (`hm`),
and the call's and the caller's tokens unchanged, none of their records
spent nor their blocks' bytes changed (`hmt`, `hht`, `htok`, as
`OtherStep.tokens` asks), from a state of the global invariant: it
changes no present object but one it retires, a root of its own (the
one reference to it the thread's, `AllocStep.retired`, so neither the
call's nor the caller's), whose children it reaches by owning edges (no
`stale` entry from it); and the object it adopts, at a free address,
holds only references the thread consumes, which it reaches
(`Accessible.of_thread`). It writes no byte of a present object's
storage (`hbytes`: `AllocStep.not_byteChanged` from a laid-out view, or
the reader kept, `GState.not_byteChanged`). The edge writers' records
(`hpe`, the discipline's `pendingEdge`) give `OtherStep.writerFrame`: a
destination is no object the step retires or adopts. -/
theorem AllocStep.otherStep {c p : Nat → Nat} {s s' : RunState}
    (h : AllocStep A c p s.g s'.g) (hinv : s.g.Inv) (hbytes : ∀ x, ¬ s.g.ByteChanged s'.g x)
    (hc : ∀ q, c q + s.mine q + hf q + s.g.markHeld q ≤ s.g.held q)
    (hcQ : ∀ q, c q + s.mine q + hf q + s.g.markHeld q + s.g.pendHeld q +
      s.g.L.count (.incPending q) ≤ s.g.held q)
    (hm : s'.mine = s.mine)
    (hmt : s'.mineTok = s.mineTok) (hht : s'.hfTok = s.hfTok)
    (htok : ∀ b, s.mineTok b ∨ s.hfTok b →
      (s'.g.raw ++ s'.g.resv).count b = (s.g.raw ++ s.g.resv).count b ∧
        s'.g.V.pending.count b = s.g.V.pending.count b ∧
        ∀ x, b.1 ≤ x → x < b.1 + b.2 → s'.g.rd x = s.g.rd x)
    (hmk : s'.g.marks = s.g.marks)
    (hlive₀ : ∀ x, s.g.Reserved x → (s.g.V.heap x).isSome)
    (hpriv : ∀ x, s.g.Reserved x → ¬ OtherAccessible hf s x ∧ ¬ DelAccess s x)
    (hpe : PendingEdgesWF hf s)
    (hpd : s'.g.pend = s.g.pend := by exact rfl)
    (hpk : s.g.PendKept s'.g := by exact GState.PendKept.of_nil rfl) :
    OtherStep A Ψ Q hf c p s s' := by
  -- a reserved object's references are all parked: the step consumes none of them
  have hlive : ∀ x, s.g.Reserved x → (s.g.V.heap x).isSome ∧ c x = 0 :=
    fun x hx => ⟨hlive₀ x hx, Nat.eq_zero_of_not_pos fun hp =>
      (hpriv x hx).1 (.root (.inl (by have := hcQ x; simp only [GState.parkedHeld]; omega)))⟩
  have hmh : ∀ q, s'.g.markHeld q = s.g.markHeld q := fun q => by
    unfold GState.markHeld; rw [hmk]
  have hc' : ∀ q, c q + s.mine q + hf q + s'.g.markHeld q ≤ s.g.held q :=
    fun q => by rw [hmh]; exact hc q
  have hcQ' : ∀ q, c q + s.mine q + hf q + s'.g.markHeld q + s.g.pendHeld q +
      s.g.L.count (.incPending q) ≤ s.g.held q :=
    fun q => by rw [hmh]; exact hcQ q
  have hH := h.heap
  have hroot : ∀ a, c = single a → OtherAccessible hf s a := fun a hca =>
    .root (.inl (by have := hcQ a; rw [hca, single_self] at this; simp only [GState.parkedHeld]; omega))
  have hkeep : ∀ x o', s'.g.V.heap x = some o' → s.g.V.heap x = none ∨ s'.g.V.heap x = s.g.V.heap x :=
    fun x o' hx => by
      rcases hH x with e | ⟨h0, -⟩ | ⟨-, -, e, -⟩
      · exact .inr e
      · exact .inl h0
      · rw [e] at hx; cases hx
  refine ⟨.alloc h hmk hpd, hc', fun q => by
      rw [GState.pendHeld_of_eq hpd]; exact Nat.le_trans (hcQ' q) (Nat.le_add_right _ _), hm, fun x hx => ?_, fun x o' y hx hy => ?_,
    fun x o ho hrc hx => ?_, fun x o o' y ho ho' hlt _ _ => ?_, hmt, hht, htok,
    OtherStep.staleRule_of fun y z _ _ => by rw [h.kept.1],
    fun x hx hchg => (?_ : False).elim, fun x hx hnx => absurd (by
      unfold GState.Reserved at hx ⊢; rw [← hmk]; exact hx) hnx, fun w hw _ => ?_, by rw [hmk], .inl hpd, hpk⟩
  · rcases hH x with e | ⟨h0, -⟩ | ⟨-, -, -, -, hcx, -⟩
    · have hp : 0 < p x :=
        hx.resolve_left (fun hne => (hne.resolve_right (hbytes x)) e)
      rcases h.produced hp with h0 | ⟨a, oa, hca, hoa, hz, hsrc⟩
      · exact .inl h0
      · refine .inr (.inl (.edge (hroot a hca) hoa ?_ trivial))
        rw [List.count_eq_zero.mpr fun hm => hsrc _ hm rfl]; exact hz
    · exact .inl h0
    · exact .inr (.inl (hroot x hcx))
  · rcases hkeep x o' hx with hx0 | e
    · rw [hx0] at hy
      rcases hH x with e | ⟨-, o₁, ho₁, -, hc', -⟩ | ⟨-, -, e, -⟩
      · rw [e, hx0] at hx; cases hx
      · rw [hx] at ho₁; cases ho₁
        exact .inr (.inl (OtherAccessible.of_thread (own := c) (fun r => by
          have := hcQ r; have := GState.pendHeld_of_eq hpd r; simp only [GState.parkedHeld]; omega)
          (.root (.inl (by rw [← hc' y]; exact hy)))))
      · rw [e] at hx; cases hx
    · rw [← e, hx] at hy; exact absurd hy (Nat.lt_irrefl _)
  · rcases hH x with e | ⟨h0, -⟩ | ⟨-, -, e', -, hcx, -⟩
    · exact absurd e (hx.resolve_right (hbytes x))
    · rw [ho] at h0; cases h0
    · have h1 := h.retired hinv ho e'
      have := hc x; rw [hcx, single_self, h1] at this; omega
  · rcases hkeep x o' ho' with h0 | e
    · rw [ho] at h0; cases h0
    · rw [e, ho] at ho'; cases ho'; exact absurd hlt (Nat.lt_irrefl _)
  · -- the step changes, of what is allocated, only what it retires, which it holds
    rcases hchg with e | ⟨z, e⟩ | ⟨hxD, hxD0⟩
    · replace e := e.resolve_right (hbytes x)
      obtain ⟨hl, hc0⟩ := hlive x hx
      rcases hH x with e' | ⟨h0, -⟩ | ⟨-, -, -, -, hcx, -⟩
      · exact e e'
      · rw [h0] at hl; cases hl
      · rw [hcx, single_self] at hc0; cases hc0
    · exact e (by rw [h.kept.1])
    · rw [h.kept.2.1] at hxD; exact hxD0 hxD
  · -- a writer's destination is not the allocator's: none of its references is
    -- consumed (its one is parked), so it is not retired, and none produced
    have hwf := hpe.wf w hw
    have hc0 : c w.dst = 0 := hpe.consumed hcQ' hw
    obtain ⟨hd₀, cap, xs, hb, -⟩ := hwf.body
    have hp0 : p w.dst = 0 := Nat.eq_zero_of_not_pos fun hpos => by
      rcases h.produced hpos with h0 | ⟨a, oa, -, hoa, hz, hno⟩
      · rw [hb] at h0; cases h0
      · rw [hwf.unref hinv.1 a oa hoa,
          List.count_eq_zero_of_not_mem fun hm => hno _ hm rfl] at hz
        omega
    exact ⟨by rw [h.held, hc0, hp0]; rfl, by rw [h.kept.2.1]; exact hwf.notD, fun hx => hwf.notReserved (by
      unfold GState.Reserved at hx ⊢; rw [← hmk]; exact hx), fun z => by rw [h.kept.1]⟩

end DisciplineSteps

/-- **A failed marking's record edit is another thread's step**: a
release or an erase (`MarkCleanup` consuming nothing) changes the
markings alone, so each of `OtherStep`'s rules holds, from the parked
references beside the call's and the caller's (`Discipline.markHeld_le`,
`Discipline.committed`). -/
theorem MarkCleanup.otherStep {Q : Nat → Prop} {hf : Nat → Nat} {s s' : RunState} (h : MarkCleanup A (fun _ => 0) s.g s'.g)
    (hV : s'.g.V = s.g.V) (hrd : s'.g.rd = s.g.rd) (hL : s'.g.L = s.g.L) (hD : s'.g.D = s.g.D)
    (hraw : s'.g.raw = s.g.raw) (hresv : s'.g.resv = s.g.resv) (hm : s'.mine = s.mine)
    (hmt : s'.mineTok = s.mineTok) (hht : s'.hfTok = s.hfTok)
    (hc : ∀ q, s.mine q + hf q + s.g.markHeld q ≤ s.g.held q)
    (hcQ : ∀ q, s.mine q + hf q + s.g.markHeld q + s.g.pendHeld q +
      s.g.L.count (.incPending q) ≤ s.g.held q)
    (hpe : PendingEdgesWF hf s)
    (hcm : s'.g.marks.filter (·.byCall) = s.g.marks.filter (·.byCall))
    (hpd : s'.g.pend = s.g.pend := by exact rfl)
    (hpk : s.g.PendKept s'.g := by exact GState.PendKept.of_nil rfl) :
    OtherStep A Ψ Q hf (fun _ => 0) (fun _ => 0) s s' where
  callMarks := hcm
  step := .cleanup h
  notCall q := by
    have := h.markHeld q; have := hc q
    show 0 + s.mine q + hf q + s'.g.markHeld q ≤ s.g.held q; omega
  notPending q := by
    have := h.markHeld q; have := hcQ q
    have hpH : s'.g.pendHeld q = s.g.pendHeld q := by unfold GState.pendHeld; rw [hpd]
    show 0 + s.mine q + hf q + s'.g.markHeld q + s'.g.pendHeld q + s.g.L.count (.incPending q) ≤
      s.g.held q; omega
  mine_eq := hm
  access x hx := hx.elim (fun e => absurd e (GState.not_changed hV hrd x))
    fun h => absurd h (Nat.lt_irrefl 0)
  stores x o' y hx hlt := by
    rw [hV] at hx; rw [hx] at hlt; simp at hlt
  notHeld x o _ _ hne := absurd hne (GState.not_changed hV hrd x)
  visibleGain x o o' y hx hx' hlt _ _ := by
    rw [hV, hx] at hx'; cases hx'; exact absurd hlt (Nat.lt_irrefl _)
  mineTok_eq := hmt
  hfTok_eq := hht
  tokens _ _ := ⟨by rw [hraw, hresv], by rw [hV], fun _ _ _ => by rw [hrd]⟩
  staleRule _ _ _ _ hne := absurd (by rw [hL]) hne
  reserved x _ hch := by
    rcases hch with e | ⟨_, e⟩ | ⟨h1, h2⟩
    · exact absurd e (GState.not_changed hV hrd x)
    · exact absurd (by rw [hL]) e
    · rw [hD] at h1; exact absurd h1 h2
  newReserved _ hx hn := absurd (h.reserved_back hx) hn
  writerFrame w hw _ := ⟨by rw [h.held]; simp, by rw [hD]; exact (hpe.wf w hw).notD,
    fun hx => (hpe.wf w hw).notReserved (h.reserved_back hx), fun _ => by rw [hL]⟩
  pend_eq := .inl hpd
  pendFrame := hpk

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
    (h : GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) c p s s') (hd : Discipline Q hf s) :
    Discipline Q hf s' ∧ s'.g.Inv ∧ (∀ q, s'.mine q + hf q ≤ s'.g.held q) ∧
      (∀ q, s'.mine q + c q = s.mine q + p q) ∧ Rely Q hf s.g.V.heap s'.g.V.heap := by
  induction h with
  | done s =>
    exact ⟨hd, hd.inv, hd.held_ge, fun _ => rfl, Rely.refl _ _⟩
  | @own c p c' p' s s₁ s₂ hs _ ih =>
    obtain ⟨hr, hd₁, -⟩ := hs.discipline hd
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih hd₁
    have hcm := hs.consumed
    have hm := hs.mine_eq
    refine ⟨h1, h2, h3, fun q => ?_, hr.trans h5⟩
    have := h4 q; have := hcm q; rw [hm] at *; simp only at *; omega
  | @env c p c' p' s s₁ s₂ hs _ ih =>
    obtain ⟨hr, hd₁, -⟩ := hs.discipline hd
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih hd₁
    exact ⟨h1, h2, h3, fun q => by rw [h4 q, hs.mine_eq], hr.trans h5⟩

/-- **A call among other threads that updates objects of its caller in
place.** As `GRun.call`, for a run whose own steps protect `Q₀` and
whose other threads' steps, the discipline and the call's own marking's
reservations protect `Q` (`Q₀ ⊆ Q`; `OwnStepM A Ψ Q₀ Q`),
the rest of `Q` objects the caller holds (`hM`): the objects the caller
lets the call update in place (`OwnStepM.update` on an object outside
`Q₀`), which the other threads leave as `Q` asks. At the end the
discipline for `Q` holds, the call's references are accounted, the run
is a `Rely` step on `Q₀`, and each object of `Q` outside `Q₀` is
allocated before and after, related by an `InPlaceRun`: its body
changed only by in-place updates (`UpdateAct`: a slot exchanged, a
retag, scalar data rewritten, its extent and count kept), its other
steps keeping its body and header but for a count, single-threaded
before the step, or moving as `RelyCount` allows. `GRun.call` is the
case `Q₀ = Q`. -/
theorem GRun.callMut {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {c p : Nat → Nat} {s s' : RunState}
    (h : GRun (OwnStepM A Ψ Q₀ Q hf) (OtherStep A Ψ Q hf) c p s s') (hd : Discipline Q hf s)
    (hQ₀ : ∀ a, Q₀ a → Q a) (hM : ∀ a, Q a → ¬ Q₀ a → 0 < hf a) :
    Discipline Q hf s' ∧ s'.g.Inv ∧ (∀ q, s'.mine q + hf q ≤ s'.g.held q) ∧
      (∀ q, s'.mine q + c q = s.mine q + p q) ∧ Rely Q₀ hf s.g.V.heap s'.g.V.heap ∧
      ∀ a, Q a → ¬ Q₀ a → ∃ o o', s.g.V.heap a = some o ∧ s'.g.V.heap a = some o' ∧
        InPlaceRun (hf a) o o' := by
  induction h with
  | done s =>
    refine ⟨hd, hd.inv, hd.held_ge, fun _ => rfl, Rely.refl _ _, fun a hq _ => ?_⟩
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp (hd.present a hq)
    exact ⟨o, o, ho, ho, .refl o⟩
  | @own c p c' p' s s₁ s₂ hs _ ih =>
    obtain ⟨hr, hd₁, -, hcnt⟩ := hs.discipline_mut hQ₀ hM hd
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih hd₁
    have hcm := hs.consumed
    have hm := hs.mine_eq
    refine ⟨h1, h2, h3, fun q => ?_, hr.trans h5, fun a hq hq₀ => ?_⟩
    · have := h4 q; have := hcm q; rw [hm] at *; simp only at *; omega
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp (hd.present a hq)
    obtain ⟨o₁, ho₁⟩ := Option.isSome_iff_exists.mp (hd₁.present a hq)
    obtain ⟨o₁', o', ho₁', ho', hrun⟩ := h6 a hq hq₀
    rw [ho₁] at ho₁'; cases ho₁'
    refine ⟨o, o', ho, ho', .step ?_ hrun⟩
    rcases hs.facts_or hd.inv with hF | hw
    rotate_left
    · rw [hw.step.heap_eq_of hq, ho] at ho₁; cases ho₁
      exact InPlaceStep.refl _ _
    -- the call's step: a count moved (`RCMove`), or an in-place update
    have hcount : o₁ = ({ o.1 with rc := o₁.1.rc }, o.2) → MtMove o.1.rc o₁.1.rc →
        (o.1.rc = 0 → o₁.1.rc = 0) → InPlaceStep (hf a) o o₁ := fun e _ h0 => by
      refine .inl ⟨by rw [e], by rw [e], by rw [e], by rw [e], ?_⟩
      rcases Int.lt_trichotomy o.1.rc 0 with hneg | h0' | hpos
      · exact .inr (hcnt a o o₁ hq ho ho₁ hneg)
      · have e' := h0 h0'
        refine .inr ?_; rw [h0', e']; exact RelyCount.refl _ _
      · have hf0 := hM a hq hq₀
        have hle := hd.held_le_of_pos hq ho hpos
        refine .inl ⟨hpos, by omega, ?_⟩
        cases hsh : isUnshared o₁.1.rc
        · obtain ⟨o₂, ho₂, hs₂⟩ := hF.noNewShared a o₁ ho₁ hsh
          rw [ho] at ho₂; cases ho₂
          simp [isUnshared, hpos] at hs₂
        · simp only [isUnshared, Bool.or_eq_true, decide_eq_true_eq] at hsh
          rcases hsh with h₁ | h₁
          · exact .inl ⟨h₁, by have := hd₁.held_le_of_pos hq ho₁ h₁; omega⟩
          · exact .inr h₁
    rcases hF.move with ⟨fresh, hmv⟩ | ⟨y, oy, oy', hu, -⟩ | ⟨y, oy, b, hw, hk⟩
    · obtain ⟨e, hm⟩ := hmv.2.2 a o o₁ ho ho₁
      exact hcount e hm fun h0 => by rw [hmv.2.1 a o ho h0, ho] at ho₁; cases ho₁; exact h0
    · by_cases e : a = y
      · subst e
        rw [hu.obj] at ho; cases ho; rw [hu.heap_y] at ho₁; cases ho₁
        refine .inr (.inl ⟨hu.guard, ?_, _, _, hu.act⟩)
        have hf0 := hM a hq hq₀
        have hsh := hu.guard.unshared
        simp only [isUnshared, Bool.or_eq_true, decide_eq_true_eq] at hsh
        rcases hsh with h₁ | h₁
        · exact .inl ⟨h₁, by have := hd.held_le_of_pos hq hu.obj h₁; omega⟩
        · exact .inr h₁
      · rw [hu.heap_ne e, ho] at ho₁; cases ho₁; exact InPlaceStep.refl _ _
    · by_cases e : a = y
      · subst e
        rw [hw.obj] at ho; cases ho; rw [hw.heap_t] at ho₁; cases ho₁
        exact .inr (.inr ⟨rfl, hw.write, hw.kind, hw.shared⟩)
      · rw [hw.heap_ne e, ho] at ho₁; cases ho₁; exact InPlaceStep.refl _ _
  | @env c p c' p' s s₁ s₂ hs _ ih =>
    obtain ⟨hr, hd₁, -⟩ := hs.discipline hd
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih hd₁
    refine ⟨h1, h2, h3, fun q => by rw [h4 q, hs.mine_eq], (hr.mono hQ₀).trans h5,
      fun a hq hq₀ => ?_⟩
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp (hd.present a hq)
    obtain ⟨o₁, ho₁⟩ := Option.isSome_iff_exists.mp (hd₁.present a hq)
    obtain ⟨o₁', o', ho₁', ho', hrun⟩ := h6 a hq hq₀
    rw [ho₁] at ho₁'; cases ho₁'
    refine ⟨o, o', ho, ho', .step ?_ hrun⟩
    -- another thread's step: a `Rely` step on `Q`
    obtain ⟨hsh, hc⟩ := hr a hq
    obtain ⟨hcs, hrc⟩ := hc o o₁ ho ho₁
    unfold SameShape at hsh; rw [ho, ho₁] at hsh
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hsh
    exact .inl ⟨hsh.2.2.symm, hsh.1.symm, hsh.2.1.symm, hcs, .inr hrc⟩

/-- **A live loan of an object the caller moves into the call**
(trusted: docs/TRUST.md; `TRun.loan`): the object at `a` is `o`, the
call holds a reference to it (`mine`), and it is the call's thread's
alone: no other thread reaches it through the references they use
(`Accessible`), nor do the deletions in progress (`DelAccess`), and no
marking reserves it (`GState.Reserved`: a thread's `lean_mark_mt` makes
what it reserves multi-threaded, so the call's own marking reserving it
ends the loan, as `OwnStepM.walk`'s start may; another thread's cannot,
the object being the call's, `Discipline.reserved`). An
exclusive constructor, array, scalar array or string whose one
reference the caller passes as an owned argument (`lean_array_push`'s
array, a reset cell's) is one at the call's entry. The call's own steps
keep the object out of the other threads' and the deletions' reach
(`OwnStepM.unreached`) unless they publish it, so a loan ends only when
the call no longer holds a reference to it, dropped (and the object
freed or retired) or moved into a slot, when the call's own marking
starts and reserves it (before any count is written: `lean_mark_mt` is
about to make it multi-threaded), or, the object already shared, when
the call stores a reference reaching it as a shared thunk's value
(`OwnStepM.thunk`) or a shared ref's (`OwnStepM.refx`), the other
threads then reaching it. A walk step that leaves a loan live leaves the object
as it was (`OwnStepM.loanStep`); a start reserving it ends the loan. -/
def LoanLive (hf : Nat → Nat) (s : RunState) (a : Nat) (o : Obj) : Prop :=
  s.g.V.heap a = some o ∧ 0 < s.mine a ∧ ¬ Accessible hf s a ∧ ¬ DelAccess s a ∧ ¬ s.g.Reserved a

/-- Another thread's step keeps a live loan: it changes only what it
reaches, what is being deleted, what a marking reserves (none of what
the call holds is) or what a failed marking's cleanup reaches from its
parked references, so not the loaned object; and it gives the other
threads and the deletions no new access to it. -/
theorem OtherStep.loanLive {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState} (h : OtherStep A Ψ Q hf c p s s')
    (hd : Discipline Q hf s) {a : Nat} {o : Obj} (hl : LoanLive hf s a o) : LoanLive hf s' a o := by
  obtain ⟨ho, hm, hna, hnd, hnr⟩ := hl
  -- no marking reserves it after the step: another thread's cannot reserve what the
  -- call sees, and the call's own records are kept
  have hnr' : ¬ s'.g.Reserved a := fun hr' => by
    by_cases hc : s'.g.CallReserved a
    · exact hnr ((GState.callReserved_congr h.callMarks a).1 hc).reserved
    · exact ((h.discipline hd).2.1.reserved a hr').1 hc (.root (.inl (by rw [h.mine_eq]; omega)))
  have hsame : s'.g.V.heap a = s.g.V.heap a := by
    obtain ⟨-, -, -, -, hch, -⟩ := h
    refine Classical.byContradiction fun hne => ?_
    rcases hch a (.inl (.inl hne)) with h0 | hacc | ⟨-, hdacc⟩ | ⟨-, hrs⟩ | ⟨-, hpr⟩ |
        ⟨-, op, hop, -, hpx⟩
    · rw [ho] at h0; cases h0
    · exact hna hacc.accessible
    · exact hnd hdacc
    · exact hnr hrs
    · exact hna (hpr.trans_roots fun r hr => .root (.inl (by
        have := hd.markHeld_le r; omega)))
    · exact hna (hd.opAccessible hop hpx)
  have hback : ∀ {P : Prop}, (s.g.V.heap a = none ∨ Accessible hf s a ∨ DelAccess s a) → P :=
    fun h' => by
      rcases h' with h0 | h1 | h1
      · rw [ho] at h0; cases h0
      · exact absurd h1 hna
      · exact absurd h1 hnd
  exact ⟨by rw [hsame]; exact ho, by rw [h.mine_eq]; exact hm,
    fun ha => hback (h.accessible_back hd.deletions (fun _ x hx => hd.pendAccessible hx) ha),
    fun ha => hback (h.delAccess_back hd.deletions (fun _ x hx => hd.pendAccessible hx) ha), hnr'⟩

/-- The call's own step on a loan that stays live moves it as an
`InPlaceStep` does (with no references of the caller's to floor it):
its count as the call moves its references, unshared when it was
single-threaded, or it is updated in place; a step of the call's own
marking leaves it, no marking reserving it before the step. -/
theorem OwnStepM.loanStep {Qm : Nat → Prop} {Q₀ : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : OwnStepM A Ψ Q₀ Qm hf c p s s') (hinv : s.g.Inv) {a : Nat} {o o' : Obj} (hnr : ¬ s.g.Reserved a)
    (ho : s.g.V.heap a = some o) (ho' : s'.g.V.heap a = some o') : InPlaceStep 0 o o' := by
  rcases h.facts_or hinv with hF | hw
  rotate_left
  · -- a walk writes only what a marking reserves
    rw [hw.heap_eq hnr, ho] at ho'; cases ho'; exact InPlaceStep.refl _ _
  rcases hF.move with ⟨fresh, hmv⟩ | ⟨y, oy, oy', hu, -⟩ | ⟨y, oy, b, hw, hk⟩
  · obtain ⟨e, hmt⟩ := hmv.2.2 a o o' ho ho'
    refine .inl ⟨by rw [e], by rw [e], by rw [e], by rw [e], ?_⟩
    rcases Int.lt_trichotomy o.1.rc 0 with hneg | h0 | hpos
    · obtain ⟨hneg', hor, hsd⟩ := hmt hneg
      exact .inr (RelyCount.of_mt hneg hneg' hor hsd fun _ => by omega)
    · have := hmv.2.1 a o ho h0
      rw [this, ho] at ho'; cases ho'
      exact .inr (RelyCount.refl _ _)
    · refine .inl ⟨hpos, by simp; omega, ?_⟩
      cases hsh : isUnshared o'.1.rc
      · obtain ⟨o₂, ho₂, hs₂⟩ := hF.noNewShared a o' ho' hsh
        rw [ho] at ho₂; cases ho₂
        simp [isUnshared, hpos] at hs₂
      · simp only [isUnshared, Bool.or_eq_true, decide_eq_true_eq] at hsh
        rcases hsh with h₁ | h₁
        · exact .inl ⟨h₁, by simp; omega⟩
        · exact .inr h₁
  · by_cases e : a = y
    · subst e
      rw [hu.obj] at ho; cases ho; rw [hu.heap_y] at ho'; cases ho'
      refine .inr (.inl ⟨hu.guard, ?_, _, _, hu.act⟩)
      have hsh := hu.guard.unshared
      simp only [isUnshared, Bool.or_eq_true, decide_eq_true_eq] at hsh
      rcases hsh with h₁ | h₁
      · exact .inl ⟨h₁, by simp; omega⟩
      · exact .inr h₁
    · rw [hu.heap_ne e, ho] at ho'; cases ho'; exact InPlaceStep.refl _ _
  · by_cases e : a = y
    · subst e
      rw [hw.obj] at ho; cases ho; rw [hw.heap_t] at ho'; cases ho'
      exact .inr (.inr ⟨rfl, hw.write, hw.kind, hw.shared⟩)
    · rw [hw.heap_ne e, ho] at ho'; cases ho'; exact InPlaceStep.refl _ _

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
    (h : GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) c p s s') (hd : Discipline Q hf s)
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
  have hc' := hc'.of_neg hmt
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
  | scratch => rcases hx with hx | hx <;> simp at hx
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
the call reaches (`CallAccessible`), the call's and the caller's tokens
kept. Every such step is an `OwnStep`
(`OwnPrimStep.ownStep`): the access clause follows (`Prim.callAccessible`). -/
def OwnPrimStep (A : AddrProfile) (Q : Nat → Prop) (hf c p : Nat → Nat) (s s' : RunState) : Prop :=
  EnvPrim A c p s.g s'.g ∧
    (∀ x o, Q x → s.g.V.heap x = some o → 0 < o.1.rc → s'.g.V.heap x = s.g.V.heap x) ∧
    (∀ q, c q ≤ s.mine q) ∧ (s'.mine = fun q => s.mine q + p q - c q) ∧
    ((∀ q, c q = 0) → ∀ x, 0 < p x → CallAccessible hf s x) ∧
    s'.mineTok = s.mineTok ∧ s'.hfTok = s.hfTok ∧ s.g.CallIdle

theorem OwnPrimStep.ownStep {Q Qm : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : OwnPrimStep A Q hf c p s s') : OwnStepM A Ψ Q Qm hf c p s s' :=
  let ⟨hp, hst, hc, hm, hret, hmt, hht, hid⟩ := h
  .prim hp hst hc hm (fun _ hx => hp.1.callAccessible hc hret hx) hmt hht hid

/-- The call's own step whose marking checks the protected objects `Qm'`
is one checking any fewer `Qm`. -/
theorem OwnStepM.monoM {Q Qm Qm' : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (hQ : ∀ x, Qm x → Qm' x) (h : OwnStepM A Ψ Q Qm' hf c p s s') : OwnStepM A Ψ Q Qm hf c p s s' := by
  cases h with
  | prim step stQ consumed mine access mineTok hfTok idle =>
    exact .prim step stQ consumed mine access mineTok hfTok idle
  | alloc step consumed mine others mineTok hfTok reads stQ marks idle pend =>
    exact .alloc step consumed mine others mineTok hfTok reads stQ marks idle pend
  | update step own priv consumed mine mineTok hfTok idle =>
    exact .update step own priv consumed mine mineTok hfTok idle
  | thunk obj write isThunk shared notQ notD noStale reach view hc hp consumed consumedHeld mine held
      publish ledger D dels raw resv marks writes objAt stutter mineTok hfTok idle pend =>
    exact .thunk obj write isThunk shared notQ notD noStale reach view hc hp
      consumed consumedHeld mine held publish ledger D dels raw resv marks writes objAt stutter
      mineTok hfTok idle pend
  | refx hrefx =>
    obtain ⟨obj, write, ok, notQ, notD, noStale, reach, view, hc, hp, consumed, consumedHeld, mine,
        held, ledger, D, dels, raw, resv, marks, writes, objAt, stutter, mineTok, hfTok, idle,
        pend, nonnull, noWin⟩ := hrefx
    exact .refx ⟨obj, write, (ok.mono fun P R hm => by
        rcases List.mem_cons.mp hm with e | hm
        · cases e; exact ⟨Qm', List.mem_cons_self, hQ⟩
        · exact ⟨P, List.mem_cons_of_mem _ hm, fun _ h => h⟩), notQ, notD, noStale, reach, view, hc, hp,
      consumed, consumedHeld, mine, held, ledger, D, dels, raw, resv, marks, writes, objAt, stutter,
      mineTok, hfTok, idle, pend, nonnull, noWin⟩
  | walk step others calls one mine mineTok hfTok c0 p0 =>
    exact .walk (step.mono hQ) others calls one mine mineTok hfTok c0 p0

/-- A run whose own steps are `OwnPrimStep`s is a run of `OwnStep`s. -/
theorem GRun.ofPrim {Q Qm : Nat → Prop} {hf : Nat → Nat}
    {env : (Nat → Nat) → (Nat → Nat) → RunState → RunState → Prop} {c p : Nat → Nat}
    {s s' : RunState} (h : GRun (OwnPrimStep A Q hf) env c p s s') :
    GRun (OwnStepM A Ψ Q Qm hf) env c p s s' := by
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
    (h : GRun (OwnPrimStep A Q hf) (OtherStep A Ψ Q hf) c p s s') (hd : Discipline Q hf s) :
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
    (hret : (∀ q, c q = 0) → ∀ x, 0 < p x → CallAccessible hf s x) (idle : s.g.CallIdle) :
    ∃ L', OwnStep A Ψ Q hf c p s
      ⟨⟨V', rd', fun q => s.g.held q + p q - c q, L', s.g.D, s.g.dels, s.g.raw, s.g.resv, s.g.marks, s.g.pend⟩,
        fun q => s.mine q + p q - c q, s.mineTok, s.hfTok⟩ := by
  obtain ⟨L', hp⟩ := h.envPrim hinv
  exact ⟨L', OwnPrimStep.ownStep ⟨hp, hst, hc, rfl, hret, rfl, rfl, idle⟩⟩

/-- A single-primitive call among other threads (the drop, a copy, an
increment, a free, `ensure_exclusive`): other threads' steps, the call's
primitive in its domain, then other threads' steps again. The facts of
`GRun.call` hold, with the call's references at the end its references
at entry less what the primitive consumed plus what it produced. -/
theorem GRun.once {Q : Nat → Prop} {hf c p : Nat → Nat} {s₀ s₁ s₂ s₃ : RunState}
    (hpre : GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) (fun _ => 0) (fun _ => 0) s₀ s₁)
    (hown : OwnStep A Ψ Q hf c p s₁ s₂)
    (hpost : GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) (fun _ => 0) (fun _ => 0) s₂ s₃)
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
    (hpre : GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) (fun _ => 0) (fun _ => 0) s₀ s₁)
    (hprim : Prim A c p s₁.g V' rd' L₀) (hc : ∀ q, c q ≤ s₁.mine q)
    (hst : ∀ x o, Q x → s₁.g.V.heap x = some o → 0 < o.1.rc → V'.heap x = s₁.g.V.heap x)
    (hret : (∀ q, c q = 0) → ∀ x, 0 < p x → CallAccessible hf s₁ x)
    (hd : Discipline Q hf s₀) (hidle : s₁.g.CallIdle) :
    ∃ L', let s₂ : RunState :=
        ⟨⟨V', rd', fun q => s₁.g.held q + p q - c q, L', s₁.g.D, s₁.g.dels, s₁.g.raw, s₁.g.resv, s₁.g.marks, s₁.g.pend⟩, fun q => s₁.mine q + p q - c q, s₁.mineTok, s₁.hfTok⟩
      ∀ s₃, GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) (fun _ => 0) (fun _ => 0) s₂ s₃ →
      Discipline Q hf s₃ ∧ s₃.g.Inv ∧ (∀ q, s₃.mine q + hf q ≤ s₃.g.held q) ∧
        (∀ q, s₃.mine q + c q = s₀.mine q + p q) ∧ Rely Q hf s₀.g.V.heap s₃.g.V.heap := by
  have hinv₁ := (hpre.call hd).2.1
  obtain ⟨L', hown⟩ := hprim.ownStep (Q := Q) hinv₁ hc hst hret hidle
  exact ⟨L', fun s₃ hpost => GRun.once hpre hown hpost hd⟩

/-- The drop (`lean_dec_ref`, its deletion included) as a call among
other threads: the call's reference to `a` consumed, with the ledger
`DropPreGlobal.decRef` gives (its skips are of drops), when the drop
changes no single-threaded object of `Q`. No access premise: what the
drop changes is reached from the consumed reference through owning
edges (`Prim.callAccessible`). -/
theorem GRun.dropCall {Q : Nat → Prop} {hf own : Nat → Nat} {s₀ s₁ : RunState} {a : Nat}
    {V' : AllocView} {rd' : ByteReader}
    (hpre : GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) (fun _ => 0) (fun _ => 0) s₀ s₁)
    (hdom : DropPreGlobal A s₁.g.held own s₁.g.L s₁.g.D a s₁.g.V s₁.g.rd)
    (hd : DecRef a s₁.g.V s₁.g.rd (.ok (V', rd'))) (ha : 1 ≤ s₁.mine a)
    (hst : ∀ x o, Q x → s₁.g.V.heap x = some o → 0 < o.1.rc → V'.heap x = s₁.g.V.heap x)
    (hdis : Discipline Q hf s₀) (hidle : s₁.g.CallIdle) :
    ∃ L', let s₂ : RunState := ⟨⟨V', rd', fun q => s₁.g.held q + 0 - single a q, L', s₁.g.D, s₁.g.dels, s₁.g.raw, s₁.g.resv, s₁.g.marks, s₁.g.pend⟩,
        fun q => s₁.mine q + 0 - single a q, s₁.mineTok, s₁.hfTok⟩
      ∀ s₃, GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) (fun _ => 0) (fun _ => 0) s₂ s₃ →
      Discipline Q hf s₃ ∧ (∀ q, s₃.mine q + hf q ≤ s₃.g.held q) ∧
        (∀ q, s₃.mine q + single a q = s₀.mine q) ∧ Rely Q hf s₀.g.V.heap s₃.g.V.heap := by
  have hc : ∀ q, single a q ≤ s₁.mine q := fun q => by
    by_cases e : q = a
    · subst e; simpa using ha
    · simp [single_ne e]
  obtain ⟨L₂, hS, hL₂, hG, -⟩ := hdom.decRef_skips hd
  have hown : OwnStep A Ψ Q hf (single a) (fun _ => 0) s₁
      ⟨⟨V', rd', fun q => s₁.g.held q + 0 - single a q, s₁.g.L ++ L₂, s₁.g.D, s₁.g.dels, s₁.g.raw, s₁.g.resv, s₁.g.marks, s₁.g.pend⟩,
        fun q => s₁.mine q + 0 - single a q, s₁.mineTok, s₁.hfTok⟩ :=
    OwnPrimStep.ownStep ⟨⟨.decRef hdom hd hL₂ hS, rfl, rfl, by simpa [GState.Inv] using hG, rfl, rfl, rfl, rfl, rfl⟩, hst,
      hc, rfl, fun h0 => absurd (h0 a) (by simp), rfl, rfl, hidle⟩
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
    (hpre : GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) (fun _ => 0) (fun _ => 0) s₀ s₁)
    (hdom : CopySarrayPreGlobal A s₁.g.held own s₁.g.L s₁.g.D a cap s₁.g.V s₁.g.rd)
    (hext : ∀ c o, s₁.g.V.heap c = some o → 8 ≤ o.extent)
    (hcopy : CopySarray E a cap s₁.g.V s₁.g.rd (.ok (r, V', rd'))) (ha : 1 ≤ s₁.mine a)
    (hst : ∀ x o, Q x → s₁.g.V.heap x = some o → 0 < o.1.rc → V'.heap x = s₁.g.V.heap x)
    (hdis : Discipline Q hf s₀) (hidle : s₁.g.CallIdle) :
    ∃ L', let s₂ : RunState :=
        ⟨⟨V', rd', fun q => s₁.g.held q + single r q - single a q, L', s₁.g.D, s₁.g.dels, s₁.g.raw, s₁.g.resv, s₁.g.marks, s₁.g.pend⟩,
          fun q => s₁.mine q + single r q - single a q, s₁.mineTok, s₁.hfTok⟩
      ∀ s₃, GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) (fun _ => 0) (fun _ => 0) s₂ s₃ →
      Discipline Q hf s₃ ∧ (∀ q, s₃.mine q + hf q ≤ s₃.g.held q) ∧
        (∀ q, s₃.mine q + single a q = s₀.mine q + single r q) ∧
        Rely Q hf s₀.g.V.heap s₃.g.V.heap := by
  have hc : ∀ q, single a q ≤ s₁.mine q := fun q => by
    by_cases e : q = a
    · subst e; simpa using ha
    · simp [single_ne e]
  obtain ⟨-, -, -, -, -, -, L₂, hS, hL₂, hG, -⟩ := hdom.copy_skips hext hcopy
  have hown : OwnStep A Ψ Q hf (single a) (single r) s₁
      ⟨⟨V', rd', fun q => s₁.g.held q + single r q - single a q, s₁.g.L ++ L₂, s₁.g.D, s₁.g.dels, s₁.g.raw, s₁.g.resv, s₁.g.marks, s₁.g.pend⟩,
        fun q => s₁.mine q + single r q - single a q, s₁.mineTok, s₁.hfTok⟩ :=
    OwnPrimStep.ownStep ⟨⟨.copySarray hdom hext hcopy hL₂ hS, rfl, rfl, hG, rfl, rfl, rfl, rfl, rfl⟩, hst, hc, rfl,
      fun h0 => absurd (h0 a) (by simp), rfl, rfl, hidle⟩
  exact ⟨_, fun s₃ hpost => let k := GRun.once hpre hown hpost hdis
    ⟨k.1, k.2.2.1, k.2.2.2.1, k.2.2.2.2⟩⟩

end LeanObjectModel
