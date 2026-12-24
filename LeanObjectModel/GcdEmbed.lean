/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.GcdWord

/-!
# The gcd call's embedding

Not trusted (docs/TRUST.md, *Not trusted*): definitions that are proof
devices or conclusions' shapes, and lemmas. The cursor invariant's core
holds at the trace's start (`GcdInvCore.start`: the entry's word has the
word's facts, `GcdEntry.wordOK`), and at its end gives the end's
accounting and count (`GcdInvCore.finish`).
-/

@[expose] public section

namespace LeanObjectModel

/-- The tracked operand is not scalar: a heap operand, a `Nat` object. -/
theorem GcdEntry.target_not_scalar {tid : Nat} {g : GcdArgs} {s₀ : RunState} {t : Nat}
    (he : GcdEntry tid g s₀) (ht : g.target = some t) : ¬ IsScalar t := by
  unfold GcdArgs.target at ht
  split at ht <;> split at ht
  · cases ht
  · cases ht; rename_i hs; exact fun h => hs ((he.2.2.1.isScalar_iff).mp h)
  · cases ht
  · cases ht; rename_i hs; exact fun h => hs ((he.2.2.2.isScalar_iff).mp h)

/-- The expanded word never starts with a landing: its splits adjacent
(`GcdEvsExp.splitOK`). -/
theorem GcdExpands.openChk_start {xa xb : Nat} {fin : List GcdFin} {word : List GcdAct}
    (h : GcdExpands xa xb fin word) (g : GcdArgs) : gcdOpenChk g (GcdCursor.start word) = none := by
  obtain ⟨-, evs, -, hw⟩ := h
  have hs := hw.splitOK
  unfold gcdOpenChk
  split
  · rename_i r l he
    simp only [GcdCursor.start] at he
    rw [he, gcdSplitOK_false_of_land] at hs
    cases hs
  · rfl

/-- **The invariant's core at the trace's start** (`DecInvCore.start`'s
counterpart): the discipline at the empty index, the entry's checks and
releases closed, the word's facts, the call holding none of `t`; the
accounting empty. -/
theorem GcdInvCore.start {Q : Nat → Prop} {hf : Nat → Nat} {tid : Nat} {g : GcdArgs} {t : Nat}
    {s₀ : RunState} {fin : List GcdFin} {word : List GcdAct} (he : GcdEntry tid g s₀)
    (hx : GcdExpands g.xa g.xb fin word) (hd : DisciplineS Q (fun _ => False) hf [] s₀)
    (ht : g.target = some t) (hmine : s₀.mine t = 0) :
    GcdInvCore Q hf tid g t [] (.idle, GcdCursor.start word) s₀ ∧
      gcdT g t (GcdCursor.start word) s₀ = ⟨0, [], false, ()⟩ := by
  have hchk := hx.openChk_start g
  have hinc : ¬ gcdIncOpen g t (GcdCursor.start word) := by
    rintro ⟨r, l, hl, hr, -⟩
    unfold gcdOpenChk at hchk
    rw [hl] at hchk
    simp only at hchk
    rw [hchk] at hr; cases hr
  refine ⟨⟨hd, rfl, he.target_not_scalar ht, he.wordOK hx, ?_, fun b => ?_, he.1, nofun, nofun,
    fun h => absurd rfl h, nofun, nofun, fun h => h.1⟩, ?_⟩
  · simp [gcdCnt, gcdIs, gcdZeroRef, GcdCursor.start, hmine, gcdRelOpen]
  · rw [hchk]
    simpa using List.count_eq_zero.mpr (he.2.1 b)
  · have hsp : ¬ gcdSpare t (GcdCursor.start word) := fun h => by cases h.1
    simp only [gcdT, hmine, hsp, decide_eq_false hinc, ↓reduceIte]; rfl

/-- **The invariant's core at the trace's end** (`DecInvCore.finish`'s
counterpart): nothing to do and nothing bound but the reservation `ro`,
the index empty, the accounting closed, the call holding exactly the
reserved reference of `t`, no release or check of the call's in flight. -/
theorem GcdInvCore.finish {Q : Nat → Prop} {hf : Nat → Nat} {tid : Nat} {g : GcdArgs} {t : Nat}
    {W : List Nat} {s : RunState} {ro : Option Nat}
    (hI : GcdInvCore Q hf tid g t W (.idle, GcdCursor.final ro) s) :
    W = [] ∧ gcdT g t (GcdCursor.final ro) s = ⟨0, [], false, ()⟩ ∧
      s.mine t = (if ro = some t then 1 else 0) ∧ ClosedEntry tid s.g ∧
      ∀ b, .staleCheck tid b ∉ s.g.pend := by
  have hc := hI.count
  have hro : (s.mine t : Int) = if ro = some t then 1 else 0 := by
    have hr : ¬ gcdRelOpen t PhaseR.idle (GcdCursor.final ro) := fun h => by
      obtain ⟨⟨_, _, h⟩, -⟩ := h; cases h
    simp only [hr, ↓reduceIte] at hc
    rw [hc]
    by_cases h : ro = some t <;> simp [h, gcdCnt, gcdIs, gcdZeroRef, GcdCursor.final, GcdCursor.start]
  have hm : s.mine t = if ro = some t then 1 else 0 := by
    split <;> rename_i h <;> simp only [h, ↓reduceIte] at hro <;> omega
  have hinc : ¬ gcdIncOpen g t (GcdCursor.final ro) := by
    rintro ⟨r, l, hl, -⟩; cases hl
  refine ⟨hI.W_nil, ?_, hm, hI.rel, fun b hb => ?_⟩
  · have hsp : gcdSpare t (GcdCursor.final ro) ↔ ro = some t := by
      simp [gcdSpare, GcdCursor.final, GcdCursor.start]
    have hn : s.mine t - (if gcdSpare t (GcdCursor.final ro) then 1 else 0) = 0 := by
      by_cases h : ro = some t
      · have hs := hsp.mpr h
        rw [hm]; simp only [hs, ↓reduceIte]; simp only [h, ↓reduceIte]
      · have : ¬ gcdSpare t (GcdCursor.final ro) := fun h' => h (hsp.mp h')
        simp only [this, ↓reduceIte, hm, h]
    simp only [gcdT, hn, decide_eq_false hinc]; rfl
  · have := hI.checks b
    simp only [gcdOpenChk, GcdCursor.final, GcdCursor.start] at this
    exact (List.count_eq_zero.mp (by simpa using this)) hb

end LeanObjectModel
