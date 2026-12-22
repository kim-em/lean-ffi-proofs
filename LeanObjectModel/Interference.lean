/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.Ownership

/-!
# The interference argument's statement (milestone 5)

PLAN.md, *Concurrency* and milestone 5: from milestone 5, multi-threaded
objects rest on a stated assumption. During a call, other threads
change only the RC fields of the objects the call's references protect,
and free none of them; elsewhere they may free, allocate and write what
they hold exclusively. `RCBalanced` and `FrameOK` cannot carry over
unchanged, since another thread's drop can fall between a call's entry
and return, and other threads can change objects outside the call's
reach. This file states their replacements as definitions with their
basic lemmas:
- `Rely Q held H H'`: a step of the other threads, seen from a call whose
  protected objects are `Q` and which holds `held a` references to `a`:
  on `Q` it keeps every object's shape and `m_cs_sz`, moves counts only
  as `RelyCount` allows (multi-threaded stays multi-threaded and keeps
  the call's references, anything else unchanged), and neither frees nor
  allocates. Off `Q` it says nothing. It excludes other threads'
  `IO.Ref` accesses, thunk forcing and task completion on protected
  objects.
- `Interleaved own env`: a run of the call's own steps and the other
  threads' steps, in any order.
- `CallBalanced`, `CountsFollow` and `CallRun`: per-call ownership
  accounting. On each of the call's own steps, its logical ownership
  change on each object (references acquired less released; the
  physical `m_rc` follows it by `CountStep`, so a sticky drop that
  writes nothing still releases) is the change in the references
  from the objects it writes, less what it consumed, plus what it
  produced; `CallRun` sums these over the call's steps, so other
  threads' count changes, and their reuse of addresses the call freed,
  are not in it.

The global invariant with its signed ledger of transfers in flight and
the deletion-in-progress state is `GlobalInv.lean`'s. What is not here,
and waits (STATUS.md, *Waiting on*), is any theorem about a call made
from several threads to the image. That needs the concurrent
per-invocation source statement of `lean-verified-c-compiler`'s
milestone 10, applied to `lean.h` under the `m_rc` premise
(`docs/TRUST.md`, decision 32 b: its plain `m_rc` accesses behave as
relaxed atomics, so its RC code is data-race-free in that model).
Nothing here depends on either.
-/

@[expose] public section

namespace LeanObjectModel

variable {held : Nat → Nat}

/-- The count moves another thread may make on an object the call
protects, of which the call holds `held` references. A multi-threaded
count (`m_rc = -n` for `n` references) above the stuck band
(`LEAN_RC_STUCK_ST`) stays there, multi-threaded, and keeps at least
the call's `held` references when it did: other threads add and drop
only their own, so it never becomes exclusive (`lean_is_exclusive`
tests for a single-threaded 1) and never drops below what the call
holds, and it does not enter the stuck band: no drop lowers a count,
and an increment's check at `LEAN_RC_STICKY` (above the band) leaves
room for the increments in flight only under a bound on them (the
atomic model's `Headroom`, from which `EnvRC.rely` derives it; the
discipline's steps derive it from `MtMove`). The floor holds while
the call's references are at most `-LEAN_RC_STICKY_DROP`'s: a release's
commit raises a count, possibly one frozen at or below
`LEAN_RC_STICKY_DROP` and short of its references (`RelMove`, its check
having passed before the count froze), so a count that is exactly the
call's references can fall below them there, and the floor is stated in
the form that composes over a run (`RelyCount.trans`). Any other count is
unchanged: a stuck one (at or below
`LEAN_RC_STUCK_ST`, which is also at or below `LEAN_RC_STICKY_DROP`, so
neither an increment nor a drop writes it), a persistent one, and a
single-threaded one, to which no other thread holds a reference. -/
def RelyCount (held : Nat) (rc rc' : Int) : Prop :=
  if Layout.rcStuckSt < rc ∧ rc < 0 then
    Layout.rcStuckSt < rc' ∧ rc' < 0 ∧
      ((held : Int) ≤ -rc → (held : Int) ≤ -rc' ∨ -Layout.rcStickyDrop < (held : Int))
  else rc' = rc

theorem RelyCount.refl (held : Nat) (rc : Int) : RelyCount held rc rc := by
  unfold RelyCount; split
  · exact ⟨by omega, by omega, .inl⟩
  · rfl

theorem RelyCount.trans {held : Nat} {rc₁ rc₂ rc₃ : Int} (h₁ : RelyCount held rc₁ rc₂)
    (h₂ : RelyCount held rc₂ rc₃) : RelyCount held rc₁ rc₃ := by
  unfold RelyCount at *; split at h₁ <;> split at h₂ <;> split <;> omega

/-- A multi-threaded count stays multi-threaded, with the call's
references when it had them. -/
theorem RelyCount.of_neg {held : Nat} {rc rc' : Int} (h : RelyCount held rc rc') (hneg : rc < 0) :
    rc' < 0 ∧ ((held : Int) ≤ -rc → (held : Int) ≤ -rc' ∨ -Layout.rcStickyDrop < (held : Int)) := by
  unfold RelyCount at h; split at h
  · exact ⟨h.2.1, h.2.2⟩
  · subst h; exact ⟨hneg, .inl⟩

/-- A multi-threaded count moved as `MtMove`-like steps allow: one that
stays multi-threaded, keeps a count above the stuck band there or is
unchanged, and is not raised at or below `LEAN_RC_STICKY_DROP`, moves
as `RelyCount` allows once it keeps the call's references. -/
theorem RelyCount.of_mt {held : Nat} {rc rc' : Int} (hneg : rc < 0) (hneg' : rc' < 0)
    (hor : rc' = rc ∨ Layout.rcStuckSt < rc') (hsd : rc ≤ Layout.rcStickyDrop → rc' ≤ rc)
    (hle : (held : Int) ≤ -rc → (held : Int) ≤ -rc') : RelyCount held rc rc' := by
  unfold RelyCount
  have : Layout.rcStuckSt ≤ Layout.rcStickyDrop := by decide
  split
  · refine ⟨?_, hneg', fun h => .inl (hle h)⟩
    rcases hor with e | h
    · omega
    · exact h
  · rcases hor with e | h
    · exact e
    · have := hsd (by omega); omega

/-- Another thread's step, relative to the protected objects `Q`: each
keeps its shape (tag, `m_other`, body; allocated or not) and its
`m_cs_sz`, and its count moves only as `RelyCount` allows, given that
the call holds `held a` references to `a`.

This is the premise of PLAN.md's *Concurrency* for the objects the call
protects, and it excludes, on those objects, the runtime steps that
change a shared object's body: another thread's `lean_st_ref_get`,
`lean_st_ref_swap` (`Ref.set`), `lean_st_ref_take` or `lean_st_ref_put` on a
protected multi-threaded `IO.Ref` (`lean_st_ref_get` exchanges
`m_value` with null and back, io.cpp:1531-1545), forcing a protected
thunk (`lean_thunk_get_core` sets `m_value` and clears `m_closure`), and
completing a protected task (`resolve_core`). A call that shares such an
object with other threads is outside what this states, but for a shared
thunk the call forces itself: it protects the thunk from its own claim
to its own publication (`Discipline.protect`,
`ThunkForceShared.winnerRun`), when no other thread writes its slots (a
claim needs a closure, which the call's has taken, and a publication
the claim's null slots, `SlotWrite`), while other threads still move
its count as `RelyCount` allows; a thunk it waits on it does not
protect. -/
def Rely (Q : Nat → Prop) (held : Nat → Nat) (H H' : LeanHeap) : Prop :=
  ∀ a, Q a → SameShape H H' a ∧
    ∀ o o', H a = some o → H' a = some o' → o'.1.csSz = o.1.csSz ∧ RelyCount (held a) o.1.rc o'.1.rc

theorem Rely.refl (Q : Nat → Prop) (H : LeanHeap) : Rely Q held H H :=
  fun _ _ => ⟨rfl, fun _ _ h h' => by rw [h] at h'; cases h'; exact ⟨rfl, RelyCount.refl _ _⟩⟩

theorem Rely.trans {Q : Nat → Prop} {H₁ H₂ H₃ : LeanHeap} (h₁ : Rely Q held H₁ H₂) (h₂ : Rely Q held H₂ H₃) :
    Rely Q held H₁ H₃ := by
  intro a ha
  obtain ⟨s₁, c₁⟩ := h₁ a ha
  obtain ⟨s₂, c₂⟩ := h₂ a ha
  refine ⟨s₁.trans s₂, fun o o'' ho ho'' => ?_⟩
  cases hm : H₂ a with
  | none =>
    unfold SameShape at s₁; rw [ho, hm] at s₁; cases s₁
  | some o' =>
    obtain ⟨e₁, r₁⟩ := c₁ o o' ho hm
    obtain ⟨e₂, r₂⟩ := c₂ o' o'' hm ho''
    exact ⟨e₂.trans e₁, r₁.trans r₂⟩

/-- `RelyCount` with the floor outright: the call's references stay at
most the count's, whatever their number. The atomic model's other threads
(`EnvRC`) keep it (`EnvRC.relyStrict`): their increments only lower a
count, and a drop's commit (`RCEnvStep.commitDec`, which has no sticky
test either) is admitted only while `Protects` holds of the object, its
committed references, the call's among them, outnumbering the drops
pending, so the count after it still covers the call's
(`GlobalCount.protects_count`). The split model's release commit
(`RelMove`) is admitted by the discipline, which lets an undercounted
count fall short of the caller's references. This is the relation
`Interleaved.valueAt_rc` asks of the call's own steps. -/
def RelyCountStrict (held : Nat) (rc rc' : Int) : Prop :=
  if Layout.rcStuckSt < rc ∧ rc < 0 then
    Layout.rcStuckSt < rc' ∧ rc' < 0 ∧ ((held : Int) ≤ -rc → (held : Int) ≤ -rc')
  else rc' = rc

theorem RelyCountStrict.refl (held : Nat) (rc : Int) : RelyCountStrict held rc rc := by
  unfold RelyCountStrict; split
  · exact ⟨by omega, by omega, id⟩
  · rfl

theorem RelyCountStrict.trans {held : Nat} {rc₁ rc₂ rc₃ : Int} (h₁ : RelyCountStrict held rc₁ rc₂)
    (h₂ : RelyCountStrict held rc₂ rc₃) : RelyCountStrict held rc₁ rc₃ := by
  unfold RelyCountStrict at *; split at h₁ <;> split at h₂ <;> split <;> omega

theorem RelyCountStrict.relyCount {held : Nat} {rc rc' : Int} (h : RelyCountStrict held rc rc') :
    RelyCount held rc rc' := by
  unfold RelyCountStrict at h; unfold RelyCount
  split at h <;> split
  · exact ⟨h.1, h.2.1, fun hle => .inl (h.2.2 hle)⟩
  · omega
  · omega
  · exact h

theorem RelyCountStrict.of_neg {held : Nat} {rc rc' : Int} (h : RelyCountStrict held rc rc')
    (hneg : rc < 0) : rc' < 0 ∧ ((held : Int) ≤ -rc → (held : Int) ≤ -rc') := by
  unfold RelyCountStrict at h; split at h
  · exact ⟨h.2.1, h.2.2⟩
  · subst h; exact ⟨hneg, id⟩

/-- `Rely` with `RelyCountStrict`'s floor: the atomic model's steps. -/
def RelyStrict (Q : Nat → Prop) (held : Nat → Nat) (H H' : LeanHeap) : Prop :=
  ∀ a, Q a → SameShape H H' a ∧
    ∀ o o', H a = some o → H' a = some o' → o'.1.csSz = o.1.csSz ∧
      RelyCountStrict (held a) o.1.rc o'.1.rc

theorem RelyStrict.refl (Q : Nat → Prop) (H : LeanHeap) : RelyStrict Q held H H :=
  fun _ _ => ⟨rfl, fun _ _ h h' => by rw [h] at h'; cases h'; exact ⟨rfl, RelyCountStrict.refl _ _⟩⟩

theorem RelyStrict.rely {Q : Nat → Prop} {H H' : LeanHeap} (h : RelyStrict Q held H H') :
    Rely Q held H H' :=
  fun a ha => ⟨(h a ha).1, fun o o' ho ho' =>
    ⟨((h a ha).2 o o' ho ho').1, ((h a ha).2 o o' ho ho').2.relyCount⟩⟩

theorem RelyStrict.trans {Q : Nat → Prop} {H₁ H₂ H₃ : LeanHeap} (h₁ : RelyStrict Q held H₁ H₂)
    (h₂ : RelyStrict Q held H₂ H₃) : RelyStrict Q held H₁ H₃ := by
  intro a ha
  obtain ⟨s₁, c₁⟩ := h₁ a ha
  obtain ⟨s₂, c₂⟩ := h₂ a ha
  refine ⟨s₁.trans s₂, fun o o'' ho ho'' => ?_⟩
  cases hm : H₂ a with
  | none =>
    unfold SameShape at s₁; rw [ho, hm] at s₁; cases s₁
  | some o' =>
    obtain ⟨e₁, r₁⟩ := c₁ o o' ho hm
    obtain ⟨e₂, r₂⟩ := c₂ o' o'' hm ho''
    exact ⟨e₂.trans e₁, r₁.trans r₂⟩

theorem Rely.mono {Q Q' : Nat → Prop} {H H' : LeanHeap} (h : Rely Q held H H') (hq : ∀ a, Q' a → Q a) :
    Rely Q' held H H' :=
  fun a ha => h a (hq a ha)

/-- A count update, as the RC primitives perform on another thread, is
a `Rely` step when it moves a protected count only as `RelyCount`
allows. -/
theorem Rely.setRc {Q : Nat → Prop} {H : LeanHeap} {a : Nat} {rc : Int}
    (hc : Q a → ∀ o, H a = some o → RelyCount (held a) o.1.rc rc) : Rely Q held H (H.setRc a rc) := by
  intro b hb'
  by_cases hb : b = a
  · subst hb
    refine ⟨?_, fun o o' ho ho' => ?_⟩
    · unfold SameShape LeanHeap.setRc; cases H b <;> simp
    · simp only [LeanHeap.setRc, ite_true, ho, Option.map_some, Option.some.injEq] at ho'
      subst ho'; exact ⟨rfl, hc hb' o ho⟩
  · refine ⟨?_, fun o o' ho ho' => ?_⟩
    · unfold SameShape LeanHeap.setRc; simp [hb]
    · simp only [LeanHeap.setRc, hb, ite_false] at ho'; rw [ho] at ho'; cases ho'
      exact ⟨rfl, RelyCount.refl _ _⟩

/-- `Rely.setRc` for `RelyStrict`. -/
theorem RelyStrict.setRc {Q : Nat → Prop} {H : LeanHeap} {a : Nat} {rc : Int}
    (hc : Q a → ∀ o, H a = some o → RelyCountStrict (held a) o.1.rc rc) :
    RelyStrict Q held H (H.setRc a rc) := by
  intro b hb'
  by_cases hb : b = a
  · subst hb
    refine ⟨?_, fun o o' ho ho' => ?_⟩
    · unfold SameShape LeanHeap.setRc; cases H b <;> simp
    · simp only [LeanHeap.setRc, ite_true, ho, Option.map_some, Option.some.injEq] at ho'
      subst ho'; exact ⟨rfl, hc hb' o ho⟩
  · refine ⟨?_, fun o o' ho ho' => ?_⟩
    · unfold SameShape LeanHeap.setRc; simp [hb]
    · simp only [LeanHeap.setRc, hb, ite_false] at ho'; rw [ho] at ho'; cases ho'
      exact ⟨rfl, RelyCountStrict.refl _ _⟩

/-- A protected multi-threaded object stays non-exclusive under the
other threads' steps. -/
theorem Rely.not_exclusive {Q : Nat → Prop} {H H' : LeanHeap} {a : Nat} {o o' : Obj}
    (h : Rely Q held H H') (ha : Q a) (ho : H a = some o) (ho' : H' a = some o') (hmt : o.1.rc < 0) :
    o'.1.rc ≠ 1 := by
  have := ((h a ha).2 o o' ho ho').2
  have := (this.of_neg hmt).1; omega

/-- The other threads do not drop the call's references: a protected
multi-threaded object of which the call holds `held a` references keeps
at least that many, when they are at most `-LEAN_RC_STICKY_DROP`'s
(`RelyCount`'s floor). -/
theorem Rely.keeps_held {Q : Nat → Prop} {H H' : LeanHeap} {a : Nat} {o o' : Obj}
    (h : Rely Q held H H') (ha : Q a) (ho : H a = some o) (ho' : H' a = some o') (hmt : o.1.rc < 0)
    (hheld : (held a : Int) ≤ -o.1.rc) (hsd : (held a : Int) ≤ -Layout.rcStickyDrop) :
    (held a : Int) ≤ -o'.1.rc := by
  have := ((h a ha).2 o o' ho ho').2
  exact ((this.of_neg hmt).2 hheld).resolve_right (by omega)

/-- The other threads keep what a protected object refers to, so
everything reachable from the call's roots stays reachable. -/
theorem Reachable.rely {H H' : LeanHeap} {roots : Nat → Prop}
    (hr : Rely (Reachable H roots) held H H') {a : Nat} (h : Reachable H roots a) :
    Reachable H' roots a := by
  induction h with
  | root h => exact .root h
  | @edge a b o ha ho hb ih =>
    obtain ⟨hd', ho', -, -⟩ := (hr a ha).1.some (hd := o.1) (b := o.2) ho
    exact .edge ih ho' hb

/-- The footprint of a word whose footprint is protected does not grow
under the other threads' steps. -/
theorem Footprint.rely {H H' : LeanHeap} {w : Nat} (hr : Rely (Footprint H w) held H H')
    {a : Nat} (h : Footprint H' w a) : Footprint H w a := by
  induction h with
  | root h => exact Reachable.root h
  | @edge a b o' ha ho' hb ih =>
    have hs := (hr a ih).1
    cases ho : H a with
    | none => unfold SameShape at hs; rw [ho, ho'] at hs; cases hs
    | some o =>
      obtain ⟨hd', ho'', -, -⟩ := hs.some (hd := o.1) (b := o.2) ho
      rw [ho'] at ho''; cases ho''
      exact .edge ih ho hb

/-- A representation fact whose footprint is protected survives the
other threads' steps. -/
theorem LeanRepr.boxed_rely {α : Type} [LeanRepr α] [LeanRepr.Local α] {H H' : LeanHeap}
    {x : α} {w : Nat} (hr : Rely (Footprint H w) held H H') (h : LeanRepr.boxed H x w) :
    LeanRepr.boxed H' x w :=
  LeanRepr.Local.frame (fun a ha => (hr a ha).1) h

/-- A run of the call's own steps (`own`) and the other threads' steps
(`env`), interleaved in any order. -/
inductive Interleaved (own env : LeanHeap → LeanHeap → Prop) : LeanHeap → LeanHeap → Prop
  | done (H : LeanHeap) : Interleaved own env H H
  | own {H H₁ H₂ : LeanHeap} : own H H₁ → Interleaved own env H₁ H₂ → Interleaved own env H H₂
  | env {H H₁ H₂ : LeanHeap} : env H H₁ → Interleaved own env H₁ H₂ → Interleaved own env H H₂

/-- The interference-tolerant frame condition: when neither the call's
own steps nor the other threads' disturb the shapes on `Q`, the whole
run does not. -/
theorem Interleaved.rely {own env : LeanHeap → LeanHeap → Prop} {Q : Nat → Prop}
    (hown : ∀ H H', own H H' → Rely Q held H H') (henv : ∀ H H', env H H' → Rely Q held H H')
    {H H' : LeanHeap} (h : Interleaved own env H H') : Rely Q held H H' := by
  induction h with
  | done H => exact Rely.refl Q H
  | own hs _ ih => exact (hown _ _ hs).trans ih
  | env hs _ ih => exact (henv _ _ hs).trans ih

/-- `Interleaved.rely` for `RelyStrict` steps. -/
theorem Interleaved.relyStrict {own env : LeanHeap → LeanHeap → Prop} {Q : Nat → Prop}
    (hown : ∀ H H', own H H' → RelyStrict Q held H H')
    (henv : ∀ H H', env H H' → RelyStrict Q held H H')
    {H H' : LeanHeap} (h : Interleaved own env H H') : RelyStrict Q held H H' := by
  induction h with
  | done H => exact RelyStrict.refl Q H
  | own hs _ ih => exact (hown _ _ hs).trans ih
  | env hs _ ih => exact (henv _ _ hs).trans ih

/-- A step of the call meeting the sequential frame condition outside
its reach, freeing and allocating nothing in `Q`, is a `Rely Q` step
when `Q` is outside its reach. -/
theorem FrameOK.rely {H H' : LeanHeap} {reach Q : Nat → Prop} (hf : FrameOK H H' reach)
    (hq : ∀ a, Q a → ¬ reach a) (hkeep : ∀ a, Q a → (H a).isSome → (H' a).isSome) :
    Rely Q held H H' := by
  intro a ha
  rcases hf a (hq a ha) with h | h
  · refine ⟨by unfold SameShape; rw [h], fun o o' ho ho' => ?_⟩
    rw [h, ho] at ho'; cases ho'; exact ⟨rfl, RelyCount.refl _ _⟩
  · cases ho : H a with
    | none => exact ⟨by unfold SameShape; rw [h, ho], fun _ _ h' => by cases h'⟩
    | some o => have := hkeep a ha (by rw [ho]; rfl); rw [h] at this; cases this

/-- A caller's representation fact survives a call run among other
threads, when the call's own steps and the other threads' steps keep
its footprint's shapes. -/
theorem Interleaved.boxed {own env : LeanHeap → LeanHeap → Prop} {α : Type} [LeanRepr α]
    [LeanRepr.Local α] {H H' : LeanHeap} {x : α} {w : Nat}
    (hown : ∀ H₁ H₂, own H₁ H₂ → Rely (Footprint H w) held H₁ H₂)
    (henv : ∀ H₁ H₂, env H₁ H₂ → Rely (Footprint H w) held H₁ H₂)
    (hrun : Interleaved own env H H') (h : LeanRepr.boxed H x w) : LeanRepr.boxed H' x w :=
  LeanRepr.boxed_rely (hrun.rely hown henv) h

/-- Per-call ownership accounting, for one of the call's own steps (or
a stretch of them with no other thread's step between). `W` lists the
objects the call itself writes (those it allocates or holds
exclusively); `own a` is the call's logical ownership change on `a`:
the references to `a` it acquired less those it released, a drop
counting −1 whether or not it writes `m_rc` (a drop at
`LEAN_RC_STICKY_DROP`, or of a persistent object, writes nothing). It
is not the physical change of `m_rc`, which `CountsFollow` relates to
it. Each is the change in the references to `a` from the objects at
`W`, less the references the call consumed, plus those it produced.
Read at two endpoints by address, it is meaningful only when no other
thread reuses an address of `W` in between; `CallRun` therefore
accumulates it over the call's own steps. -/
def CallBalanced (H H' : LeanHeap) (W : List Nat) (consumed produced : Nat → Nat)
    (own : Nat → Int) : Prop :=
  ∀ a, own a = (edgesFrom H' W a : Int) - edgesFrom H W a - consumed a + produced a

/-- The physical counts of one of the call's own steps follow its
logical changes `own`, as the runtime adjusts them (`CountStep`):
exactly for tracked counts, not at all for persistent, sticky and
frozen ones. A drop that passed its check before another thread's
increments moved the count across a band boundary commits as one atomic
add of 1 to the stored value (`lean_dec_ref_cold`, object.cpp:469-476),
so it may also cross back: from the sticky-drop band to a tracked count
(passed at `LEAN_RC_STICKY_DROP + 1`, committed from the threshold), or
from the frozen band into the sticky-drop band (committed from
`LEAN_RC_STICKY`), exactly `m_rc + 1`. The commit itself leaves no
slack (its pending entry goes as the raw count drops by one); slack
comes from a separate drop that checked the count in the band and wrote
nothing, which the global invariant records as that drop's
`skippedDrop` entry (`GlobalInv.lean`). `CountsFollow` does not cover
transfers split over several steps, which the global invariant's
ledger records (an edge published before its increment changes
ownership with no count change, and its increment the reverse). -/
def CountsFollow (H H' : LeanHeap) (own : Nat → Int) : Prop :=
  ∀ a o o', H a = some o → H' a = some o' →
    CountStep (rcKind o.1.rc) (rcKind o'.1.rc) (own a) ∨
    (own a = -1 ∧ o'.1.rc = o.1.rc + 1 ∧
      ((rcKind o.1.rc = .mtStickyDrop ∧ ∃ n, rcKind o'.1.rc = .mt n) ∨
       (rcKind o.1.rc = .mtFrozen ∧ rcKind o'.1.rc = .mtStickyDrop)))

/-- A drop at the sticky-drop threshold writes nothing, yet is a logical
release: its physical count follows the logical change −1. -/
theorem countStep_stickyDrop : CountStep .mtStickyDrop .mtStickyDrop (-1) := trivial

/-- A call writing no references moves each count by what it produced
less what it consumed. -/
theorem CallBalanced.of_edges {H H' : LeanHeap} {W : List Nat} {consumed produced : Nat → Nat}
    {own : Nat → Int} (h : CallBalanced H H' W consumed produced own)
    (he : ∀ a, edgesFrom H' W a = edgesFrom H W a) (a : Nat) :
    own a = (produced a : Int) - consumed a := by
  have := h a; rw [he a] at this; omega

/-- Two phases of a call compose: their counts, consumptions and
productions add up. -/
theorem CallBalanced.trans {H₁ H₂ H₃ : LeanHeap} {W : List Nat}
    {c₁ p₁ c₂ p₂ : Nat → Nat} {o₁ o₂ : Nat → Int}
    (h₁ : CallBalanced H₁ H₂ W c₁ p₁ o₁) (h₂ : CallBalanced H₂ H₃ W c₂ p₂ o₂) :
    CallBalanced H₁ H₃ W (fun a => c₁ a + c₂ a) (fun a => p₁ a + p₂ a) (fun a => o₁ a + o₂ a) := by
  intro a; have := h₁ a; have := h₂ a; push_cast; omega

/-- Steps that keep the shapes of the objects at `W` keep the
references from them. -/
theorem edgesFrom_rely {H H' : LeanHeap} {W : List Nat} (hr : Rely (fun a => a ∈ W) held H H')
    (a : Nat) : edgesFrom H' W a = edgesFrom H W a := by
  unfold edgesFrom; congr 1
  apply List.map_congr_left
  intro b hb
  have hs := (hr b hb).1
  unfold SameShape at hs
  cases h' : H b with
  | none => rw [h'] at hs; cases h'' : H' b <;> simp_all
  | some o' =>
    rw [h'] at hs
    cases h'' : H' b with
    | none => rw [h''] at hs; cases hs
    | some o'' =>
      rw [h''] at hs; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hs
      simp [hs.2.2]

/-- Other threads' steps that leave the call's objects alone, before or
after a stretch, do not change its ledger. -/
theorem CallBalanced.rely {H H' H'' : LeanHeap} {W : List Nat} {consumed produced : Nat → Nat}
    {own : Nat → Int} (h : CallBalanced H H' W consumed produced own)
    (hr : Rely (fun a => a ∈ W) held H' H'') : CallBalanced H H'' W consumed produced own := by
  intro a; rw [h a, edgesFrom_rely hr]

theorem CallBalanced.rely_left {H H' H'' : LeanHeap} {W : List Nat} {consumed produced : Nat → Nat}
    {own : Nat → Int} (hr : Rely (fun a => a ∈ W) held H H') (h : CallBalanced H' H'' W consumed produced own) :
    CallBalanced H H'' W consumed produced own := by
  intro a; rw [h a, edgesFrom_rely hr]

/-- A call's run among other threads, with its ledger accumulated over
its own steps: `step H H' c p d` is one of the call's steps with the
references it consumed (`c`) and produced (`p`) and its own net count
changes (`d`); the other threads' steps (`env`) add nothing. The totals
are those of the call's own steps, whatever the other threads do with
addresses in between. -/
inductive CallRun (step : LeanHeap → LeanHeap → (Nat → Nat) → (Nat → Nat) → (Nat → Int) → Prop)
    (env : LeanHeap → LeanHeap → Prop) :
    LeanHeap → LeanHeap → (Nat → Nat) → (Nat → Nat) → (Nat → Int) → Prop
  | done (H : LeanHeap) : CallRun step env H H (fun _ => 0) (fun _ => 0) (fun _ => 0)
  | own {H H₁ H₂ : LeanHeap} {c p c' p' : Nat → Nat} {d d' : Nat → Int} :
      step H H₁ c p d → CallRun step env H₁ H₂ c' p' d' →
      CallRun step env H H₂ (fun a => c a + c' a) (fun a => p a + p' a) (fun a => d a + d' a)
  | env {H H₁ H₂ : LeanHeap} {c p : Nat → Nat} {d : Nat → Int} :
      env H H₁ → CallRun step env H₁ H₂ c p d → CallRun step env H H₂ c p d

/-- When each of the call's own steps is balanced on `W` and the other
threads leave the objects at `W` alone (so none of them reuses an
address of `W`), the run's accumulated ledger is balanced end to end. -/
theorem CallRun.balanced
    {step : LeanHeap → LeanHeap → (Nat → Nat) → (Nat → Nat) → (Nat → Int) → Prop}
    {env : LeanHeap → LeanHeap → Prop} {W : List Nat}
    (hstep : ∀ H H' c p d, step H H' c p d → CallBalanced H H' W c p d)
    (henv : ∀ H H', env H H' → Rely (fun a => a ∈ W) held H H')
    {H H' : LeanHeap} {c p : Nat → Nat} {d : Nat → Int} (h : CallRun step env H H' c p d) :
    CallBalanced H H' W c p d := by
  induction h with
  | done H => intro a; simp
  | own hs _ ih => exact (hstep _ _ _ _ _ hs).trans ih
  | env he _ ih => exact CallBalanced.rely_left (henv _ _ he) ih

end LeanObjectModel
