/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanFFICore.Ownership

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
- `Rely Q H H'`: a step of the other threads, seen from a call whose
  protected objects are `Q`: on `Q` it keeps every object's shape and
  `m_cs_sz` (only `m_rc` may change) and neither frees nor allocates.
  Off `Q` it says nothing.
- `Interleaved own env`: a run of the call's own steps and the other
  threads' steps, in any order.
- `CallBalanced`: per-call ownership accounting. The call's own net
  count change on each object (`own`, the sum of its increments and
  decrements) is the change in the references from the objects it
  writes, less what it consumed, plus what it produced. Other threads'
  count changes are not in it.

What is not here, and waits (STATUS.md, *Waiting on*): the global
invariant with its signed ledger of transfers in flight and the
deletion-in-progress state, and any theorem about a call made from
several threads to the image. These need the concurrent
per-invocation source statement of `lean-verified-c-compiler`'s
milestone 10, and a data-race-free `lean.h` (the relaxed-atomic RC
change, not yet in a Lean release). Nothing here depends on either.
-/

@[expose] public section

namespace LeanFFI

/-- Another thread's step, relative to the protected objects `Q`: each
keeps its shape (tag, `m_other`, body; allocated or not) and its
`m_cs_sz`. Only its count may change. -/
def Rely (Q : Nat → Prop) (H H' : LeanHeap) : Prop :=
  ∀ a, Q a → SameShape H H' a ∧
    ∀ o o', H a = some o → H' a = some o' → o'.1.csSz = o.1.csSz

theorem Rely.refl (Q : Nat → Prop) (H : LeanHeap) : Rely Q H H :=
  fun _ _ => ⟨rfl, fun _ _ h h' => by rw [h] at h'; cases h'; rfl⟩

theorem Rely.trans {Q : Nat → Prop} {H₁ H₂ H₃ : LeanHeap} (h₁ : Rely Q H₁ H₂) (h₂ : Rely Q H₂ H₃) :
    Rely Q H₁ H₃ := by
  intro a ha
  obtain ⟨s₁, c₁⟩ := h₁ a ha
  obtain ⟨s₂, c₂⟩ := h₂ a ha
  refine ⟨s₁.trans s₂, fun o o'' ho ho'' => ?_⟩
  cases hm : H₂ a with
  | none =>
    unfold SameShape at s₁; rw [ho, hm] at s₁; cases s₁
  | some o' => rw [c₂ o' o'' hm ho'', c₁ o o' ho hm]

theorem Rely.mono {Q Q' : Nat → Prop} {H H' : LeanHeap} (h : Rely Q H H') (hq : ∀ a, Q' a → Q a) :
    Rely Q' H H' :=
  fun a ha => h a (hq a ha)

/-- A count update, as the RC primitives perform on another thread, is
a `Rely` step for every `Q`. -/
theorem Rely.setRc (Q : Nat → Prop) (H : LeanHeap) (a : Nat) (rc : Int) :
    Rely Q H (H.setRc a rc) := by
  intro b _
  by_cases hb : b = a
  · subst hb
    refine ⟨?_, fun o o' ho ho' => ?_⟩
    · unfold SameShape LeanHeap.setRc; cases H b <;> simp
    · simp only [LeanHeap.setRc, ite_true, ho, Option.map_some, Option.some.injEq] at ho'
      subst ho'; rfl
  · refine ⟨?_, fun o o' ho ho' => ?_⟩
    · unfold SameShape LeanHeap.setRc; simp [hb]
    · simp only [LeanHeap.setRc, hb, ite_false] at ho'; rw [ho] at ho'; cases ho'; rfl

/-- The other threads keep what a protected object refers to, so
everything reachable from the call's roots stays reachable. -/
theorem Reachable.rely {H H' : LeanHeap} {roots : Nat → Prop}
    (hr : Rely (Reachable H roots) H H') {a : Nat} (h : Reachable H roots a) :
    Reachable H' roots a := by
  induction h with
  | root h => exact .root h
  | @edge a b o ha ho hb ih =>
    obtain ⟨hd', ho', -, -⟩ := (hr a ha).1.some (hd := o.1) (b := o.2) ho
    exact .edge ih ho' hb

/-- The footprint of a word whose footprint is protected does not grow
under the other threads' steps. -/
theorem Footprint.rely {H H' : LeanHeap} {w : Nat} (hr : Rely (Footprint H w) H H')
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
    {x : α} {w : Nat} (hr : Rely (Footprint H w) H H') (h : LeanRepr.boxed H x w) :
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
    (hown : ∀ H H', own H H' → Rely Q H H') (henv : ∀ H H', env H H' → Rely Q H H')
    {H H' : LeanHeap} (h : Interleaved own env H H') : Rely Q H H' := by
  induction h with
  | done H => exact Rely.refl Q H
  | own hs _ ih => exact (hown _ _ hs).trans ih
  | env hs _ ih => exact (henv _ _ hs).trans ih

/-- A step of the call meeting the sequential frame condition outside
its reach, freeing and allocating nothing in `Q`, is a `Rely Q` step
when `Q` is outside its reach. -/
theorem FrameOK.rely {H H' : LeanHeap} {reach Q : Nat → Prop} (hf : FrameOK H H' reach)
    (hq : ∀ a, Q a → ¬ reach a) (hkeep : ∀ a, Q a → (H a).isSome → (H' a).isSome) :
    Rely Q H H' := by
  intro a ha
  rcases hf a (hq a ha) with h | h
  · refine ⟨by unfold SameShape; rw [h], fun o o' ho ho' => ?_⟩
    rw [h, ho] at ho'; cases ho'; rfl
  · cases ho : H a with
    | none => exact ⟨by unfold SameShape; rw [h, ho], fun _ _ h' => by cases h'⟩
    | some o => have := hkeep a ha (by rw [ho]; rfl); rw [h] at this; cases this

/-- A caller's representation fact survives a call run among other
threads, when the call's own steps and the other threads' steps keep
its footprint's shapes. -/
theorem Interleaved.boxed {own env : LeanHeap → LeanHeap → Prop} {α : Type} [LeanRepr α]
    [LeanRepr.Local α] {H H' : LeanHeap} {x : α} {w : Nat}
    (hown : ∀ H₁ H₂, own H₁ H₂ → Rely (Footprint H w) H₁ H₂)
    (henv : ∀ H₁ H₂, env H₁ H₂ → Rely (Footprint H w) H₁ H₂)
    (hrun : Interleaved own env H H') (h : LeanRepr.boxed H x w) : LeanRepr.boxed H' x w :=
  LeanRepr.boxed_rely (hrun.rely hown henv) h

/-- Per-call ownership accounting. `W` lists the objects the call itself
writes (those it allocates or holds exclusively); `own a` is the net of
the call's own increments and decrements of `a`. Each is the change in
the references to `a` from those objects, less the references the call
consumed, plus those it produced. -/
def CallBalanced (H H' : LeanHeap) (W : List Nat) (consumed produced : Nat → Nat)
    (own : Nat → Int) : Prop :=
  ∀ a, own a = (edgesFrom H' W a : Int) - edgesFrom H W a - consumed a + produced a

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

/-- The other threads' steps leave the call's ledger alone: they write
none of the call's objects' references when those are protected. -/
theorem CallBalanced.rely {H H' H'' : LeanHeap} {W : List Nat} {consumed produced : Nat → Nat}
    {own : Nat → Int} (h : CallBalanced H H' W consumed produced own)
    (hr : Rely (fun a => a ∈ W) H' H'') : CallBalanced H H'' W consumed produced own := by
  intro a
  have he : edgesFrom H'' W a = edgesFrom H' W a := by
    unfold edgesFrom; congr 1
    apply List.map_congr_left
    intro b hb
    have hs := (hr b hb).1
    unfold SameShape at hs
    cases h' : H' b with
    | none => rw [h'] at hs; cases h'' : H'' b <;> simp_all
    | some o' =>
      rw [h'] at hs
      cases h'' : H'' b with
      | none => rw [h''] at hs; cases hs
      | some o'' =>
        rw [h''] at hs; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hs
        simp [hs.2.2]
  rw [h a, he]

end LeanFFI
