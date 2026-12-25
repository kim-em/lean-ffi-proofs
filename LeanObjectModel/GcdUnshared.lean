/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.GcdProv
public import LeanObjectModel.DecUnshared

/-!
# The gcd call from an unshared entry

Not trusted (docs/TRUST.md, *Not trusted*): proof devices and lemmas.
`GcdTraceOn.unshared_noSkips`: a trace of the gcd call (`GcdTraceOn`)
read at the lent domain `Q₀ = fun b => Q b ∧ b ≠ t`, at its tracked heap
operand `t` (`g.target = some t`), whose steps are all the call's, from
an entry where `t`'s count is positive and within `TempSafeRc`, logs no
skip on `t`: at every cut `t` is present at a positive count and the
ledger's entries on `t` are the entry's, and the log of its matched
actions (`GcdProv`) records no skip entry on `t`. Its sign (`DecSign`)
follows with no skip logged (`GcdTraceOn.unshared_sign`). Nothing in the
proof reads `Q₀`, so it is also stated for any `Q₀`
(`GcdTraceOn.seq_noSkips`). Among the other threads' steps, where the
caller holds a reference to `t` (`0 < hf t`), the positive count and the
sign hold as well (`GcdTraceOn.unshared_sign_env`), the other threads'
steps leaving `t` alone (`OtherStepT.unshared_keep`); that theorem does
not claim the ledger.

The proof carries an exact count (`GcdUnshCut.count`): at every cut,
`t`'s count is the entry's `rc₀` plus the count's cursor side
(`gcdPhi`), the live pairs' fields equal to `t` (`gcdH`), the cursor's
reference bindings equal to `t` (`gcdCnt`), and, when the divisor is
`t`, its window's outstanding retains (`gcdY`, `gcdDY`). A whole retain
of `t` raises both sides by one, and a whole drop lowers both by one
(`gcdPhi_inc`, `gcdPhi_dec`). The pairs' adoptions and retirements move
`t`'s references between the bindings and the pair fields, and the
other actions and the private edges keep the count
(`GcdUnshCut.other_arm`).

The bounds are lemmas:
- the pair fields: `gcdH` is at most 4 (`gcdH_bounds`);
- the bindings: `gcdCnt` is at most 10 (`gcdCnt_bounds`);
- the window lemma: a state's retirement opens a window of net divisor
  weight 0 (`GcdWordOK.segY`), and each iteration holds at most 66 landings
  (`GcdLoopL`, `gcdLoop_land`), so `gcdY` is at most 66 (`gcdY_bounds`,
  `GcdEntry.dyLe`). The loop's shape with its landings refines the
  loop's shape (`GcdLoopL.toW`, `GcdWordShapeL.toShape`);
- the cut-wise bound: `gcdPhi` is at most 80 at every cut (`gcdPhi_bounds`).

From a positive entry count, `TempSafeRc` gives at most `2 ^ 30`
(`TempSafeRc.le_of_pos`). The count plus one therefore stays within
`Layout.intMax` (`gcd_headroom`), so no retain of `t` wraps or skips.

The identity, not positivity alone, is what excludes a freeing drop of
`t`. A free needs a count of 1 (`GcdDecOp`'s `.free`). At a free of a role bound to `t`, that
binding is still counted in the cursor side, so the count is at least
`rc₀ + 1` (`gcdPhi_dec`, `GcdUnshCut.drop_gt`), which is at least 2.
Positivity alone would allow a count of 1 there, for instance at the
dividend's drop with the divisor still `t`. The other retains and
releases need a count that is not positive and do not occur at `t`: a
skipped retain (persistent or sticky), a stale one (`StaleSkip.band`), a
checked landing (`CheckedLand`) and a split release's check (`OwnRel`).
No release of `t` is ever open (`GcdUnshCut.phase`).
-/

@[expose] public section

namespace LeanObjectModel
variable {A : AddrProfile}

/-! ## The divisor's landings -/

/-- The landings on the divisor (a proof device): the number of actions
of divisor weight one, the divisor's retain actions. -/
def gcdLand (l : List GcdAct) : Nat := l.countP fun a => a.divW = 1

theorem gcdLand_append (l₁ l₂ : List GcdAct) : gcdLand (l₁ ++ l₂) = gcdLand l₁ + gcdLand l₂ :=
  List.countP_append ..

theorem gcdLand_cons (a : GcdAct) (l : List GcdAct) :
    gcdLand (a :: l) = gcdLand l + (if a.divW = 1 then 1 else 0) := by
  simp [gcdLand, List.countP_cons]

theorem GcdAct.divW_le (a : GcdAct) : a.divW ≤ 1 := by
  unfold GcdAct.divW; split <;> decide

/-- A list's divisor weight is at most its landings. -/
theorem gcdW_le_land : ∀ l : List GcdAct, gcdW l ≤ gcdLand l
  | [] => by simp [gcdW, gcdLand]
  | a :: l => by
    have ih := gcdW_le_land l
    have h1 := a.divW_le
    rw [gcdW_cons, gcdLand_cons]
    split <;> omega

/-- The events retaining the divisor (a proof device): the loop's, Newton's
and `recip`'s retains. -/
def GcdEv.divRet : GcdEv → Bool
  | .retainDiv _ | .retainNewton _ | .recipRetain _ => true
  | _ => false

theorem GcdEvExp.land_le {e : GcdEv} {acts : List GcdAct} (h : GcdEvExp e acts) :
    gcdLand acts ≤ if e.divRet then 1 else 0 := by
  cases h <;> (try rename_i hx; cases hx) <;> simp [gcdLand, GcdEv.divRet, GcdAct.divW]

theorem GcdEvsExp.land_le {evs : List GcdEv} {w : List GcdAct} (h : GcdEvsExp evs w) :
    gcdLand w ≤ evs.countP GcdEv.divRet := by
  induction h with
  | nil => simp [gcdLand]
  | @cons e es acts rest he _ ih =>
    have := he.land_le
    rw [gcdLand_append, List.countP_cons]
    split at this <;> simp_all <;> omega

/-- **`recip` retains the divisor at most once per level of its fuel.** -/
theorem gcdRecipEvs_divRet (o : GcdOrigin) (m : Nat) :
    ∀ fuel L, (gcdRecipEvs o m fuel L).countP GcdEv.divRet ≤ fuel
  | 0, L => by simp [gcdRecipEvs]
  | fuel + 1, L => by
    have ih := gcdRecipEvs_divRet o m fuel (L / 2 + 1)
    rw [show gcdRecipEvs o m (fuel + 1) L = if L + 64 < m then [.recipTrunc o]
        else if L < 2048 then [.recipBase o (m % 64 != 0)]
        else .recipRetain o :: gcdRecipEvs o m fuel (L / 2 + 1) ++ [.recipDrop o] from rfl]
    split
    · simp [GcdEv.divRet]
    · split
      · simp [GcdEv.divRet]
      · simp only [List.cons_append, List.countP_cons, List.countP_append, GcdEv.divRet]
        simp
        omega

/-- **A division retains its divisor at most 65 times**: Newton's retain
and `recip`'s, at its fuel of 64; a basecase and a finish retain none. -/
theorem gcdDivEvs_divRet {ox oy : GcdOrigin} {x y : Nat} {fin : List GcdFin} {evs : List GcdEv}
    {st : GcdStatus} {o : GcdOrigin} {fin' : List GcdFin}
    (h : gcdDivEvs ox oy x y fin = (evs, st, o, fin')) : evs.countP GcdEv.divRet ≤ 65 := by
  have hr := gcdRecipEvs_divRet oy (gcdBitLen y) 64 (gcdBitLen x - gcdBitLen y + 1)
  unfold gcdDivEvs at h
  split at h
  · split at h
    · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
      simp [List.countP_cons, GcdEv.divRet]; omega
    · split at h
      · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
        simp [List.countP_cons, GcdEv.divRet]; omega
      · split at h
        · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
          simp [List.countP_cons, GcdEv.divRet]; omega
        · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
          simp only [List.countP_append, List.countP_cons, GcdEv.divRet]
          generalize gcdBasecase x y = b
          cases b <;> simp [GcdEv.divRet] <;> omega
        · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
          simp [List.countP_cons, List.countP_append, GcdEv.divRet]; omega
        · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
          simp [List.countP_cons, List.countP_append, GcdEv.divRet]; omega
  · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
    generalize gcdBasecase x y = b
    cases b <;> simp [GcdEv.divRet]

/-- **The loop's actions with their landings** (a proof device): the
loop's shape (`GcdLoopW`), each iteration with at most 66 landings on its
divisor. -/
inductive GcdLoopL : List GcdAct → Prop
  | exit {r tail : List GcdAct} : GcdRetExp .st0 r → (∀ a ∈ tail, a.calm = true) →
      GcdLoopL (r ++ .retireFinal :: tail)
  | iter {seg rest : List GcdAct} : GcdSegOK seg → gcdLand seg ≤ 66 → GcdLoopL rest →
      GcdLoopL (seg ++ .readopt :: rest)

/-- **The loop's actions have the loop's shape with its landings**: the
loop's retain of the divisor and the division's at most 65
(`gcdDivEvs_divRet`). -/
theorem gcdLoop_land : ∀ (fuel x : Nat) (ox : GcdOrigin) (y : Nat) (oy : GcdOrigin)
    (fin : List GcdFin) {evs : List GcdEv} {w : List GcdAct},
    gcdLoop fuel x ox y oy fin = (evs, .done) → gcdBitLen x ≤ 2 ^ 63 → gcdBitLen y ≤ 2 ^ 63 →
    GcdEvsExp evs w → GcdLoopL w
  | 0, x, ox, y, oy, fin, evs, w, h, _, _, _ => by simp [gcdLoop] at h
  | fuel + 1, x, ox, y, oy, fin, evs, w, h, hx, hy, hw => by
    unfold gcdLoop at h
    split at h
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      obtain ⟨a, r, rfl, ha, hr⟩ := hw.cons_inv
      obtain ⟨b, r', rfl, hb, hr'⟩ := hr.cons_inv
      cases ha; cases hb
      rename_i hst
      exact .exit hst (hr'.calm (by intro e he; split at he <;> simp at he <;>
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl))
    · rename_i hy0
      dsimp only at h
      split at h
      · rename_i hd
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, hrest⟩ := h
        simp only [List.append_assoc, List.cons_append, List.nil_append] at hw
        obtain ⟨a₁, r₁, rfl, h₁, hr₁⟩ := hw.cons_inv
        obtain ⟨a₂, r₂, rfl, h₂, hr₂⟩ := hr₁.cons_inv
        obtain ⟨a₃, r₃, rfl, h₃, hr₃⟩ := hr₂.cons_inv
        obtain ⟨wd, r₄, rfl, h₄, hr₄⟩ := hr₃.append_inv
        obtain ⟨a₅, r₅, rfl, h₅, hr₅⟩ := hr₄.cons_inv
        obtain ⟨a₆, r₆, rfl, h₆, hr₆⟩ := hr₅.cons_inv
        obtain ⟨a₇, r₇, rfl, h₇, hr₇⟩ := hr₆.cons_inv
        obtain ⟨a₈, r₈, rfl, h₈, hr₈⟩ := hr₇.cons_inv
        have l₃ := h₃.land_le
        have l₄ := h₄.land_le
        have l₄' := gcdDivEvs_divRet (show gcdDivEvs ox oy x y fin =
          ((gcdDivEvs ox oy x y fin).1, .done, (gcdDivEvs ox oy x y fin).2.2.1,
            (gcdDivEvs ox oy x y fin).2.2.2) from Prod.ext rfl (Prod.ext hd rfl))
        have l₆ := h₆.land_le
        simp only [GcdEv.divRet, ↓reduceIte, Bool.false_eq_true] at l₃ l₆
        cases h₁; cases h₂; cases h₃; cases h₅; cases h₆; cases h₇; cases h₈
        rename_i hdy hq
        obtain ⟨d, pub, rfl, hd', hdw, hds, hpub⟩ :=
          gcdDivEvs_divActs (Prod.ext rfl (Prod.ext hd rfl)) hx h₄
        have hxy : gcdBitLen (x % y) ≤ 2 ^ 63 :=
          Nat.le_trans (gcdBitLen_mono (Nat.le_of_lt (Nat.mod_lt x (Nat.pos_of_ne_zero hy0)))) hy
        have hl := gcdLoop_land fuel y oy (x % y) _ _ (Prod.ext rfl hrest) hy hxy hr₈
        have e : [GcdAct.retireState] ++ ([GcdAct.freeState] ++ (a₃ ++ (d ++ pub ++ ([GcdAct.retireRes] ++
            (a₆ ++ ([GcdAct.initSlot0] ++ ([GcdAct.readopt] ++ r₈))))))) =
            (GcdAct.retireState :: GcdAct.freeState :: (a₃ ++ d ++ pub ++ GcdAct.retireRes :: a₆ ++
              [GcdAct.initSlot0])) ++ GcdAct.readopt :: r₈ := by simp
        rw [e]
        refine .iter ⟨a₃, d, pub, a₆, rfl, hdy, hd', hdw, hds, hpub, hq⟩ ?_ hl
        have e0 : gcdLand ([] : List GcdAct) = 0 := rfl
        simp only [gcdLand_cons, gcdLand_append, GcdAct.divW] at l₄ ⊢
        simp
        omega
      · simp only [Prod.mk.injEq] at h
        exact absurd h.2 ‹_›

/-- **The loop's shape with its landings refines the loop's shape**:
forgetting the landings gives `GcdLoopW`, so `gcdLoop_shape` is a
consequence of `gcdLoop_land`. -/
theorem GcdLoopL.toW {l : List GcdAct} (h : GcdLoopL l) : GcdLoopW l := by
  induction h with
  | exit hr ht => exact .exit hr ht
  | iter hs _ _ ih => exact .iter hs ih

/-- **The loop's windows hold at most 66 outstanding divisor retains**:
an iteration's actions balanced (`GcdSegOK.noDelim`), a suffix of one
weighs minus what came before it in the iteration, at most its landings. -/
theorem GcdLoopL.dyLe {l : List GcdAct} (h : GcdLoopL l) : gcdSuf (fun m => gcdDY m ≤ 66) l := by
  induction h with
  | @exit r tail hr ht =>
    have hcalm : ∀ a ∈ tail, a.delim = false ∧ a.divW = 0 := fun a ha => by
      have := ht a ha
      simp only [GcdAct.calm, GcdAct.plain, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at this
      exact ⟨this.1.1.1.1.1.1, this.2⟩
    refine gcdSuf_append ?_ fun l₁ a' he => ?_
    · rw [gcdSuf_cons]
      refine ⟨by rw [gcdDY_delim rfl]; decide, fun l₁ l₂ he => ?_⟩
      show gcdDY l₂ ≤ 66
      rw [gcdDY_quiet (fun a ha => hcalm a (by rw [he]; exact List.mem_append_right _ ha))]
      decide
    · have hr' : ∀ a ∈ a', a.delim = false ∧ a.divW = 0 := fun a ha => by
        have hm : a ∈ r := by rw [he]; exact List.mem_append_right _ ha
        cases hr <;> simp at hm <;> (try rcases hm with rfl | rfl) <;> (try subst hm) <;>
          simp [GcdAct.delim, GcdAct.divW]
      rw [gcdDY_append_of (fun a ha => (hr' a ha).1), gcdW_quiet (fun a ha => (hr' a ha).2),
        gcdDY_delim rfl]
      decide
  | @iter seg rest hs hl _ ih =>
    obtain ⟨hdl, hw, -, -⟩ := hs.noDelim
    refine gcdSuf_append ?_ fun l₁ a' he => ?_
    · rw [gcdSuf_cons]
      exact ⟨by rw [gcdDY_delim rfl]; decide, ih⟩
    · rw [gcdDY_append_of (fun a ha => hdl a (by rw [he]; exact List.mem_append_right _ ha)),
        gcdDY_delim rfl]
      rw [he, gcdW_append] at hw
      have h1 := gcdW_le_land l₁
      have h2 : gcdLand l₁ ≤ gcdLand seg := by rw [he, gcdLand_append]; omega
      omega

/-- **The word's shape with its landings** (a proof device): empty, or
calm actions, the state adopted, and the loop with its landings. -/
def GcdWordShapeL (w : List GcdAct) : Prop :=
  w = [] ∨ ∃ e l, w = e ++ .adoptState :: l ∧ (∀ a ∈ e, a.calm = true) ∧ GcdLoopL l

/-- **A word expanding a completed skeleton has the shape with its
landings**, the operands' bit lengths at most `2^63`. -/
theorem GcdExpands.shapeL {xa xb : Nat} {fin : List GcdFin} {word : List GcdAct}
    (h : GcdExpands xa xb fin word) (ha : gcdBitLen xa ≤ 2 ^ 63) (hb : gcdBitLen xb ≤ 2 ^ 63) :
    GcdWordShapeL word := by
  obtain ⟨fuel, evs, hs, hw⟩ := h
  unfold gcdSkel at hs
  split at hs
  · simp only [Prod.mk.injEq] at hs
    obtain ⟨rfl, -⟩ := hs
    cases hw; exact .inl rfl
  · dsimp only at hs
    simp only [Prod.mk.injEq] at hs
    obtain ⟨rfl, hl⟩ := hs
    obtain ⟨a₁, r₁, rfl, h₁, hr₁⟩ := hw.cons_inv
    obtain ⟨a₂, r₂, rfl, h₂, hr₂⟩ := hr₁.cons_inv
    obtain ⟨a₃, r₃, rfl, h₃, hr₃⟩ := hr₂.cons_inv
    cases h₃
    have hcalm := (GcdEvsExp.cons h₁ (GcdEvsExp.cons h₂ .nil)).calm (by
      intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> split <;> rfl)
    refine .inr ⟨a₁ ++ a₂, r₃, by simp, fun a ha => hcalm a (by simpa using ha), ?_⟩
    exact gcdLoop_land fuel xa _ xb _ fin (Prod.ext rfl hl) ha hb hr₃

/-- **The word's shape with its landings refines the word's shape**,
so `GcdExpands.shape` is a consequence of `GcdExpands.shapeL`. -/
theorem GcdWordShapeL.toShape {w : List GcdAct} (h : GcdWordShapeL w) : GcdWordShape w := by
  rcases h with h | ⟨e, l, hw, he, hl⟩
  · exact .inl h
  · exact .inr ⟨e, l, hw, he, hl.toW⟩

/-- **Every window of a word of the shape holds at most 66 outstanding
divisor retains.** -/
theorem GcdWordShapeL.dyLe {w : List GcdAct} (h : GcdWordShapeL w) :
    gcdSuf (fun m => gcdDY m ≤ 66) w := by
  rcases h with rfl | ⟨e, l, rfl, he, hl⟩
  · intro l₁ l₂ h
    rcases List.append_eq_nil_iff.mp h.symm with ⟨-, rfl⟩
    decide
  have e' : e ++ GcdAct.adoptState :: l = (e ++ [.adoptState]) ++ l := by simp
  rw [e']
  refine gcdSuf_append hl.dyLe fun l₁ a' h => ?_
  have hq : ∀ a ∈ a', a.delim = false ∧ a.divW = 0 := fun a ha => by
    have hm : a ∈ e ++ [.adoptState] := by rw [h]; exact List.mem_append_right _ ha
    rcases List.mem_append.mp hm with hm | hm
    · have h1 := he a hm
      simp only [GcdAct.calm, GcdAct.plain, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h1
      exact ⟨h1.1.1.1.1.1.1, h1.2⟩
    · simp at hm; subst hm; exact ⟨rfl, rfl⟩
  rw [gcdDY_append_of (fun a ha => (hq a ha).1), gcdW_quiet (fun a ha => (hq a ha).2)]
  simpa using hl.dyLe [] l rfl

/-- **The window lemma** at the entry's word: every suffix's window
holds at most 66 outstanding divisor retains, the operands `Nat`s
(`GcdEntry`). With `GcdWordOK.segY` (each iteration's window balanced
from the state's retirement on) this is the divisor's whole budget. -/
theorem GcdEntry.dyLe {tid : Nat} {g : GcdArgs} {s₀ : RunState} {fin : List GcdFin}
    {word : List GcdAct} (he : GcdEntry tid g s₀) (h : GcdExpands g.xa g.xb fin word) :
    gcdSuf (fun m => gcdDY m ≤ 66) word :=
  (h.shapeL (gcdBitLen_le_of_isNat he.2.2.1) (gcdBitLen_le_of_isNat he.2.2.2)).dyLe

/-! ## The count's cursor side -/

/-- A live pair's fields equal to `t`, with multiplicity (a proof device). -/
def gcdPairT (t : Nat) : Option GcdPair → Int
  | some (.live _ f₀ f₁) => (if f₀ = t then 1 else 0) + (if f₁ = t then 1 else 0)
  | _ => 0

/-- **The live pairs' fields equal to `t`** (a proof device), with
multiplicity: the state's and the result's. -/
def gcdH (t : Nat) (cur : GcdCursor) : Int := gcdPairT t cur.st + gcdPairT t cur.res

/-- **The divisor's outstanding retains when it is `t`** (a proof
device): its window's (`gcdDY`). -/
def gcdY (t : Nat) (cur : GcdCursor) : Int := if cur.y = some t then gcdDY cur.rest else 0

/-- **The count's cursor side** (a proof device): the references to `t`
the cursor's bindings and live pairs account for, and the divisor's
outstanding retains when it is `t`. From an unshared entry, `t`'s count
is the entry's plus this, at every cut (`GcdUnshCut.count`). -/
def gcdPhi (t : Nat) (cur : GcdCursor) : Int := gcdH t cur + gcdCnt t cur + gcdY t cur

theorem gcdIs_le (t : Nat) (o : Option Nat) : gcdIs t o ≤ 1 := by
  unfold gcdIs; split <;> omega

theorem gcdPairT_bounds (t : Nat) (o : Option GcdPair) : 0 ≤ gcdPairT t o ∧ gcdPairT t o ≤ 2 := by
  match o with
  | some (.live _ f₀ f₁) => simp only [gcdPairT]; split <;> split <;> omega
  | some (.retired _ _) => simp [gcdPairT]
  | none => simp [gcdPairT]

/-- **At most four pair fields are `t`**: two live pairs of two fields. -/
theorem gcdH_bounds (t : Nat) (cur : GcdCursor) : 0 ≤ gcdH t cur ∧ gcdH t cur ≤ 4 := by
  have h₁ := gcdPairT_bounds t cur.st
  have h₂ := gcdPairT_bounds t cur.res
  unfold gcdH; omega

/-- **At most ten bindings are `t`**: the ten reference slots `gcdCnt`
reads. -/
theorem gcdCnt_bounds (t : Nat) (cur : GcdCursor) : 0 ≤ gcdCnt t cur ∧ gcdCnt t cur ≤ 10 := by
  have := gcdIs_nonneg t cur.ra; have := gcdIs_le t cur.ra
  have := gcdIs_nonneg t cur.rb; have := gcdIs_le t cur.rb
  have := gcdIs_nonneg t cur.x; have := gcdIs_le t cur.x
  have := gcdIs_nonneg t cur.y; have := gcdIs_le t cur.y
  have := gcdIs_nonneg t cur.ltZero; have := gcdIs_le t cur.ltZero
  have := gcdIs_nonneg t cur.quot; have := gcdIs_le t cur.quot
  have := gcdIs_nonneg t cur.rem; have := gcdIs_le t cur.rem
  have := gcdIs_nonneg t cur.fin0; have := gcdIs_le t cur.fin0
  have := gcdIs_nonneg t (gcdZeroRef cur); have := gcdIs_le t (gcdZeroRef cur)
  have := gcdIs_nonneg t cur.resv; have := gcdIs_le t cur.resv
  unfold gcdCnt; omega

/-- The divisor's outstanding retains: nonnegative (`GcdWordOK.winNeg`)
and at most 66 (the window lemma, `GcdEntry.dyLe`). -/
theorem gcdY_bounds {t : Nat} {cur : GcdCursor} (hw : GcdWordOK cur.rest)
    (hd : gcdSuf (fun m => gcdDY m ≤ 66) cur.rest) : 0 ≤ gcdY t cur ∧ gcdY t cur ≤ 66 := by
  have h₁ := hw.winNeg [] cur.rest rfl
  have h₂ := hd [] cur.rest rfl
  unfold gcdY; split <;> omega

/-- **The count's cursor side is at most 80**: four pair fields, ten
bindings, 66 outstanding divisor retains. -/
theorem gcdPhi_bounds {t : Nat} {cur : GcdCursor} (hw : GcdWordOK cur.rest)
    (hd : gcdSuf (fun m => gcdDY m ≤ 66) cur.rest) : 0 ≤ gcdPhi t cur ∧ gcdPhi t cur ≤ 80 := by
  have := gcdH_bounds t cur
  have := gcdCnt_bounds t cur
  have := gcdY_bounds (t := t) hw hd
  unfold gcdPhi; omega

/-- **`TempSafeRc`'s bound at a positive count**: at most `2 ^ 30`
(`TempSafeRc`'s third arm; the others are not positive). -/
theorem TempSafeRc.le_of_pos {rc : Int} (h : TempSafeRc rc) (hpos : 0 < rc) : rc ≤ 2 ^ 30 := by
  have : Layout.rcSticky < 0 := by decide
  have := hpos
  unfold TempSafeRc at h; omega

/-- **The headroom**: from a positive count within `TempSafeRc`
(`TempSafeRc.le_of_pos`, at most `2 ^ 30`), a count at most 80 above it
leaves room for one more whole increment at or below `Layout.intMax`
(`2 ^ 31 - 1`). -/
theorem gcd_headroom {rc₀ φ : Int} (h0 : 0 < rc₀) (hs : TempSafeRc rc₀) (hφ : φ ≤ 80) :
    rc₀ + φ + 1 ≤ Layout.intMax := by
  have := hs.le_of_pos h0
  have hI : Layout.intMax = 2 ^ 31 - 1 := rfl
  omega

theorem gcdPhi_rest (t : Nat) (cur : GcdCursor) (l : List GcdAct) :
    gcdPhi t { cur with rest := l } = gcdH t cur + gcdCnt t cur + (if cur.y = some t then gcdDY l else 0) :=
  rfl

theorem gcdDY_annots {pre : List GcdAct} (h : ∀ a ∈ pre, a.annot = true) (l : List GcdAct) :
    gcdDY (pre ++ l) = gcdDY l := by
  rw [gcdDY_append_of (fun a ha => (GcdAct.annot_facts (h a ha)).2.2.2.1),
    gcdW_quiet (fun a ha => (GcdAct.annot_facts (h a ha)).2.2.2.2.1)]
  omega

/-- **The annotations keep the count's cursor side**: they bind fresh
references and a fresh result pair, none `t`. -/
theorem GcdAnnotShape.phi {g : GcdArgs} {cur cur₁ : GcdCursor} {t : Nat}
    (h : GcdAnnotShape g cur cur₁) (ht : t ∈ g.heapOps) :
    gcdH t cur₁ = gcdH t cur ∧ gcdCnt t cur₁ = gcdCnt t cur ∧ cur₁.y = cur.y ∧
      cur₁.rest = cur.rest ∧ cur₁.resv = cur.resv := by
  obtain ⟨hrest, hcnt, -, hy, hresv, hst, -, -⟩ := h.keeps ht
  refine ⟨?_, hcnt, hy, hrest, hresv⟩
  have hres : gcdPairT t cur₁.res = gcdPairT t cur.res := by
    rcases h.2.2.1 with hr | ⟨h0, q, f₀, f₁, -, h₀, h₁, e⟩
    · rw [hr]
    · rw [e, h0]
      have a₀ : f₀ ≠ t := fun e => h₀ (e ▸ ht)
      have a₁ : f₁ ≠ t := fun e => h₁ (e ▸ ht)
      simp [gcdPairT, a₀, a₁]
  unfold gcdH; rw [hst, hres]

/-- **A retain moves the count's cursor side by its landing on `t`**:
an operand's resolving retain binds it, the exit's reserves the result
(none reserved before: `resvOnce`), the divisor's moves its window. -/
theorem gcdPhi_inc {g : GcdArgs} {t : Nat} {cur cur₁ cur' : GcdCursor} {pre : List GcdAct}
    {r : GcdRole} {k : GcdInc} {b : Nat} (ht : t ∈ g.heapOps) (hw : GcdWordOK cur.rest)
    (hro : cur.resv ≠ none → cur.rest.any GcdAct.st0Land = false)
    (hr : cur.rest = pre ++ .inc r k :: cur'.rest) (hA : ∀ a ∈ pre, a.annot = true)
    (hsh : GcdAnnotShape g cur cur₁) (hb : cur₁.rcAddr g r = some b)
    (hcur' : cur' = { (if k = .check then cur₁ else cur₁.afterRc g b true r) with rest := cur'.rest }) :
    gcdPhi t cur' = gcdPhi t cur + (if b = t ∧ k ≠ .check then 1 else 0) ∧
      (cur'.resv = cur.resv ∨ (r = .st0 ∧ k ≠ .check ∧ cur'.resv = some b)) := by
  obtain ⟨hH, hC, hy, -, hresv⟩ := hsh.phi ht
  have hdy : gcdDY cur.rest = -(GcdAct.inc r k).divW + gcdDY cur'.rest := by
    rw [hr, gcdDY_annots hA, gcdDY_cons_of rfl]
  have hrole := hw.incRole r k (by rw [hr]; simp)
  rw [GcdAct.divW_inc] at hdy
  by_cases hk : k = .check
  · subst hk
    simp only [↓reduceIte] at hcur'
    refine ⟨?_, .inl (by rw [hcur']; exact hresv)⟩
    have e : gcdDY cur'.rest = gcdDY cur.rest := by rw [hdy]; simp
    rw [hcur', gcdPhi_rest, hH, hC, hy, e]
    simp [gcdPhi, gcdY]
  · simp only [hk, ↓reduceIte] at hcur'
    rcases hrole with rfl | rfl | rfl | rfl
    · simp only [GcdCursor.rcAddr] at hb
      split at hb
      · rename_i hra
        cases hb
        refine ⟨?_, .inl (by rw [hcur']; simp [GcdCursor.afterRc, hresv])⟩
        rw [hcur', gcdPhi_rest]
        simp only [GcdCursor.afterRc, ↓reduceIte] at ⊢
        simp only [reduceCtorEq, false_and, ↓reduceIte] at hdy
        have e₁ : gcdH t { cur₁ with ra := some g.a } = gcdH t cur₁ := rfl
        rw [e₁, gcdCnt_ra, hra, hH, hC,
            show ({ cur₁ with ra := some g.a } : GcdCursor).y = cur₁.y from rfl,
          hy, gcdIs_none, gcdIs_some]
        unfold gcdPhi gcdY; rw [hdy]
        by_cases h : g.a = t <;> simp [h, hk] <;> omega
      · cases hb
    · simp only [GcdCursor.rcAddr] at hb
      split at hb
      · rename_i hrb
        cases hb
        refine ⟨?_, .inl (by rw [hcur']; simp [GcdCursor.afterRc, hresv])⟩
        rw [hcur', gcdPhi_rest]
        simp only [GcdCursor.afterRc, ↓reduceIte] at ⊢
        simp only [reduceCtorEq, false_and, ↓reduceIte] at hdy
        have e₁ : gcdH t { cur₁ with rb := some g.b } = gcdH t cur₁ := rfl
        rw [e₁, gcdCnt_rb, hrb, hH, hC,
            show ({ cur₁ with rb := some g.b } : GcdCursor).y = cur₁.y from rfl,
          hy, gcdIs_none, gcdIs_some]
        unfold gcdPhi gcdY; rw [hdy]
        by_cases h : g.b = t <;> simp [h, hk] <;> omega
      · cases hb
    · simp only [GcdCursor.rcAddr, GcdCursor.role] at hb
      refine ⟨?_, .inl (by rw [hcur']; simp [GcdCursor.afterRc, hresv])⟩
      rw [hcur', gcdPhi_rest]
      simp only [GcdCursor.afterRc]
      simp only [hk, ne_eq, not_false_eq_true, and_self, ↓reduceIte] at hdy
      have hcy : cur.y = some b := hy ▸ hb
      rw [hH, hC]
      unfold gcdPhi gcdY
      simp only [hb, hcy]
      by_cases h : b = t
      · subst h; simp [hk]; omega
      · simp [h]
    · simp only [GcdCursor.rcAddr, GcdCursor.role] at hb
      have hr0 : cur.resv = none := Classical.byContradiction fun hn => by
        have h := hro hn
        rw [List.any_eq_false] at h
        exact h (.inc .st0 k) (by rw [hr]; simp) (by rw [GcdAct.st0Land_inc]; simp [hk])
      refine ⟨?_, .inr ⟨rfl, hk, by rw [hcur']; rfl⟩⟩
      rw [hcur', gcdPhi_rest]
      simp only [GcdCursor.afterRc, ↓reduceIte]
      simp only [reduceCtorEq, false_and, ↓reduceIte] at hdy
      have e₁ : gcdH t { cur₁ with resv := some b } = gcdH t cur₁ := rfl
      rw [e₁, gcdCnt_resv, hresv, hr0, hH, hC,
        show ({ cur₁ with resv := some b } : GcdCursor).y = cur₁.y from rfl, hy, gcdIs_none,
            gcdIs_some]
      unfold gcdPhi gcdY; rw [hdy]
      by_cases h : b = t <;> simp [h, hk] <;> omega

/-- **A drop moves the count's cursor side by its effect on `t`**: off
`t` nothing; a whole or freeing drop of `t` one (the dividend's, the
quotient's, the moved slot 0's or the reservation's binding ended, or
the divisor's window). -/
theorem gcdPhi_dec {g : GcdArgs} {t : Nat} {cur cur₁ cur' : GcdCursor} {pre : List GcdAct}
    {r : GcdRole} {k : GcdDec} {b : Nat} (ht : t ∈ g.heapOps) (hw : GcdWordOK cur.rest)
    (hr : cur.rest = pre ++ .dec r k :: cur'.rest) (hA : ∀ a ∈ pre, a.annot = true)
    (hsh : GcdAnnotShape g cur cur₁) (hb : cur₁.role r = some b)
    (hcur' : cur' = { (if k = .relCheck then cur₁ else cur₁.afterRc g b false r) with
      rest := cur'.rest }) :
    (b ≠ t → gcdPhi t cur' = gcdPhi t cur) ∧
      (b = t → k ≠ .relCheck → k ≠ .relLand → gcdPhi t cur' + 1 = gcdPhi t cur) ∧
      (cur'.resv = cur.resv ∨ cur'.resv = none) := by
  obtain ⟨hH, hC, hy, -, hresv⟩ := hsh.phi ht
  have hdy : gcdDY cur.rest = -(GcdAct.dec r k).divW + gcdDY cur'.rest := by
    rw [hr, gcdDY_annots hA, gcdDY_cons_of rfl]
  have hrole := hw.decRole r k (by rw [hr]; simp)
  rw [GcdAct.divW_dec] at hdy
  have hyb : r = .divY → cur₁.y = some b := fun e => by subst e; exact hb
  by_cases hk : k = .relCheck
  · subst hk
    simp only [↓reduceIte] at hcur'
    refine ⟨fun hbt => ?_, fun _ h => absurd rfl h, .inl (by rw [hcur']; exact hresv)⟩
    rw [hcur', gcdPhi_rest, hH, hC, hy]
    unfold gcdPhi gcdY
    by_cases hry : r = .divY
    · have hy' := hyb hry
      rw [hy] at hy'
      simp [hy', hbt]
    · simp only [hry, false_and, ↓reduceIte] at hdy
      have e : gcdDY cur'.rest = gcdDY cur.rest := by rw [hdy]; simp
      rw [e]
  · simp only [hk, ↓reduceIte] at hcur'
    have hX := GcdCursor.afterRc_false g cur₁ b r
    have hcnt := gcdCnt_afterRc_false (g := g) (t := t) hrole hb
    have hH' : gcdH t (cur₁.afterRc g b false r) = gcdH t cur₁ := by
      unfold gcdH; rw [hX.1, hX.2.1]
    refine ⟨fun hbt => ?_, fun hbt _ hk' => ?_, ?_⟩
    · rw [hcur', gcdPhi_rest, hH', hcnt, hX.2.2.2.1, hH, hC, hy]
      simp only [hbt, false_and, ↓reduceIte, Int.sub_zero]
      unfold gcdPhi gcdY
      by_cases hry : r = .divY
      · have hy' := hyb hry
        rw [hy] at hy'
        simp [hy', hbt]
      · simp only [hry, false_and, ↓reduceIte] at hdy
        have e : gcdDY cur'.rest = gcdDY cur.rest := by rw [hdy]; simp
        rw [e]
    · subst hbt
      rw [hcur', gcdPhi_rest, hH', hcnt, hX.2.2.2.1, hH, hC, hy]
      unfold gcdPhi gcdY
      by_cases hry : r = .divY
      · have hy' := hyb hry
        rw [hy] at hy'
        simp only [hry, hk', ne_eq, not_false_eq_true, and_self, ↓reduceIte] at hdy
        simp only [hry, ne_eq, not_true_eq_false, and_false, ↓reduceIte, hy']
        omega
      · simp only [hry, false_and, ↓reduceIte] at hdy
        simp only [hry, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
        have e : gcdDY cur'.rest = gcdDY cur.rest := by rw [hdy]; simp
        rw [e]; omega
    · rw [hcur']
      by_cases hrr : r = .resv
      · subst hrr; exact .inr rfl
      · exact .inl ((hX.2.2.2.2 hrr).trans hresv)

/-! ## The cut invariant -/

/-- **The count of `t` at a cut, from an unshared entry** (a proof
device): the rest's word facts and its windows' bound, the reservation
made at most once, no release of `t` open, `t` at the entry's count
`rc₀` plus the count's cursor side (`gcdPhi`), and its ledger entries the
entry's `L₀`. -/
structure GcdUnshCut (g : GcdArgs) (t : Nat) (rc₀ : Int) (L₀ : List InFlight)
    (x : PhaseR × GcdCursor) (s : RunState) : Prop where
  word : GcdWordOK x.2.rest
  dy : gcdSuf (fun m => gcdDY m ≤ 66) x.2.rest
  resvOnce : x.2.resv ≠ none → x.2.rest.any GcdAct.st0Land = false
  phase : ∀ rcT tg, x.1 ≠ .rel t rcT tg
  count : ∃ o, s.g.V.heap t = some o ∧ o.1.rc = rc₀ + gcdPhi t x.2
  ledger : s.g.L.filter (fun e => decide (e.target = t)) = L₀

/-- At a cut of the invariant from a positive entry count, `t` is at a
positive count at most 80 above the entry's. -/
theorem GcdUnshCut.pos {g : GcdArgs} {t : Nat} {rc₀ : Int} {L₀ : List InFlight}
    {x : PhaseR × GcdCursor} {s : RunState} (hI : GcdUnshCut g t rc₀ L₀ x s) (h0 : 0 < rc₀) :
    ∃ o, s.g.V.heap t = some o ∧ 0 < o.1.rc ∧ o.1.rc ≤ rc₀ + 80 := by
  obtain ⟨o, ho, hrc⟩ := hI.count
  have := gcdPhi_bounds (t := t) hI.word hI.dy
  exact ⟨o, ho, by omega, by omega⟩

theorem gcd_filter_append_ne {t : Nat} {L l : List InFlight} (h : ∀ e ∈ l, e.target ≠ t) :
    (L ++ l).filter (fun e => decide (e.target = t)) = L.filter (fun e => decide (e.target = t)) := by
  rw [List.filter_append]
  rw [show l.filter (fun e => decide (e.target = t)) = [] from
    List.filter_eq_nil_iff.mpr (fun e he => by simp [h e he]), List.append_nil]

theorem gcd_filter_replicate_ne {t b n : Nat} {L : List InFlight} (h : b ≠ t) :
    (L ++ List.replicate n (InFlight.skippedInc b)).filter (fun e => decide (e.target = t)) =
      L.filter (fun e => decide (e.target = t)) :=
  gcd_filter_append_ne fun e he => by
    rw [List.eq_of_mem_replicate he]; exact h

/-- The reservation made at most once after an action keeping or ending it. -/
theorem gcd_resvOnce_next {cur cur' : GcdCursor} {pre : List GcdAct} {act : GcdAct}
    (hr : cur.rest = pre ++ act :: cur'.rest)
    (hro : cur.resv ≠ none → cur.rest.any GcdAct.st0Land = false)
    (h : cur'.resv = cur.resv ∨ cur'.resv = none) :
    cur'.resv ≠ none → cur'.rest.any GcdAct.st0Land = false := by
  intro hn
  rcases h with h | h
  · rw [h] at hn
    have := hro hn
    rw [List.any_eq_false] at this ⊢
    exact fun a ha => this a (by rw [hr]; simp [ha])
  · exact absurd h hn

/-- No landing retain of slot 0 after one. -/
theorem gcd_st0_after {pre l : List GcdAct} {act : GcdAct} (hw : GcdWordOK (pre ++ act :: l))
    (ha : act.st0Land = true) : l.any GcdAct.st0Land = false := by
  have h := hw.st0
  rw [List.filter_append, List.filter_cons, ha] at h
  simp only [↓reduceIte, List.length_append, List.length_cons] at h
  have : (l.filter GcdAct.st0Land).length = 0 := by omega
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff] at this
  rw [List.any_eq_false]; exact fun a ha' => by simpa using this a ha'

section Arms

variable {Ψ : RetPolicy} {Q₀ Q : Nat → Prop} {tid : Nat} {hf : Nat → Nat} {g : GcdArgs} {t : Nat}
  {W : List Nat} {φ φ' : PhaseR} {cur cur₁ cur' : GcdCursor} {c p : Nat → Nat} {s s' : RunState}
  {pre : List GcdAct} {rc₀ : Int} {L₀ : List InFlight}

/-- **A retain keeps the invariant** and logs no skip on `t`: on `t` at a
positive count only a whole increment occurs, the count and the cursor
side up by one, nothing skipped under the headroom (`gcd_headroom`);
elsewhere `t` and its ledger entries kept. -/
theorem GcdUnshCut.inc_arm {r : GcdRole} {k : GcdInc} (hI : GcdUnshCut g t rc₀ L₀ (φ, cur) s)
    (ht : g.target = some t) (h0 : 0 < rc₀) (hs : TempSafeRc rc₀)
    (hr : cur.rest = pre ++ .inc r k :: cur'.rest) (hpre : GcdAnnots g s pre cur cur₁)
    (hop : GcdActOp A tid hf g W φ c p s s' φ' cur₁ cur' (.inc r k)) :
    GcdUnshCut g t rc₀ L₀ (φ', cur') s' ∧ tempEvSkips t (GcdStepEv g t s φ' cur cur') = [] := by
  have htm := GcdArgs.target_mem ht
  obtain ⟨b, hb, hk, hcur'⟩ := hop
  have hsh := hpre.shape
  have hA := hpre.annot
  have hb0 := hsh.rcAddr hb
  have hev := GcdStepEv.of_action (g := g) (t := t) (s := s) (φ' := φ') hA rfl hr
  have hw : GcdWordOK (pre ++ .inc r k :: cur'.rest) := hr ▸ hI.word
  have hd' : gcdSuf (fun m => gcdDY m ≤ 66) cur'.rest := fun l₁ l₂ e =>
    hI.dy (pre ++ .inc r k :: l₁) l₂ (by rw [hr, e]; simp)
  obtain ⟨hΦ, hres⟩ := gcdPhi_inc htm hI.word hI.resvOnce hr hA hsh hb hcur'
  have hro' : cur'.resv ≠ none → cur'.rest.any GcdAct.st0Land = false := by
    rcases hres with hres | ⟨rfl, hk', -⟩
    · exact gcd_resvOnce_next hr hI.resvOnce (.inl hres)
    · exact fun _ => gcd_st0_after hw (by rw [GcdAct.st0Land_inc]; simp [hk'])
  obtain ⟨o, ho, hrc⟩ := hI.count
  have hbd := gcdPhi_bounds (t := t) hI.word hI.dy
  dsimp only at hrc hbd
  have hpos : 0 < o.1.rc := by omega
  have hroom := gcd_headroom h0 hs hbd.2
  have hnT : b ≠ t → ¬ gcdTmpInc g t cur r cur'.rest := fun hbt h =>
    hbt (Option.some.inj (hb0.symm.trans h.1))
  -- the invariant from the heap and ledger at `t`
  have done : ∀ {o' : Obj}, φ' = .idle → s'.g.V.heap t = some o' →
      o'.1.rc = rc₀ + gcdPhi t cur' →
      s'.g.L.filter (fun e => decide (e.target = t)) = s.g.L.filter (fun e => decide (e.target = t)) →
      GcdUnshCut g t rc₀ L₀ (φ', cur') s' := fun hφ' ho' hrc' hL' =>
    ⟨hw.after, hd', hro', (by intro _ _ h; rw [hφ'] at h; cases h), ⟨_, ho', hrc'⟩,
      (by rw [hL']; exact hI.ledger)⟩
  rw [hev]
  cases k with
  | imm =>
    obtain ⟨-, rfl, hc0, hp1, hE, -, hinc⟩ := hk
    by_cases hbt : b = t
    · subst hbt
      have h1 : o.1.rc + 1 ≤ Layout.intMax := by omega
      obtain ⟨o₂, ho₂, hV', -, -⟩ := hinc
      rw [ho] at ho₂; cases ho₂
      have hrcN : incRefN o.1.rc 1 = o.1.rc + 1 := by
        have := incRefN_st (n := 1) hpos (by decide) (by exact_mod_cast h1)
        rwa [Int.natCast_one] at this
      have hsk := incSkipped_one_pos hpos h1
      obtain ⟨o₃, -, ho₃, -, -, -, -, -, hL'⟩ := prim_incRefN (k := 1) (funext hc0)
        (funext fun q => by rw [hp1 q]; rfl) (Nat.le_refl 1) hE.1.toPrim
      rw [ho] at ho₃; cases ho₃
      refine ⟨done rfl (by rw [hV']; exact LeanHeap.setRc_self' ho) ?_ ?_, ?_⟩
      · simp only [and_true, ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte] at hΦ
        show incRefN o.1.rc 1 = _
        rw [hrcN, hΦ, hrc]; omega
      · rw [hL', hsk, List.replicate_zero, List.append_nil]
      · simp only [GcdAct.ev, ho, tempEvSkips, TempEv.ofInc, hsk]
        split <;> (try split) <;> rfl
    · have hH : s'.g.V.heap t = s.g.V.heap t := hinc.heap_ne (Ne.symm hbt)
      obtain ⟨o₃, -, -, -, -, -, -, -, hL'⟩ := prim_incRefN (k := 1) (funext hc0)
        (funext fun q => by rw [hp1 q]; rfl) (Nat.le_refl 1) hE.1.toPrim
      refine ⟨done rfl (by rw [hH]; exact ho) (by rw [hΦ]; simp [hbt]; exact hrc) ?_, ?_⟩
      · rw [hL']; exact gcd_filter_replicate_ne hbt
      · simp [GcdAct.ev, hnT hbt, tempEvSkips]
  | skip =>
    obtain ⟨-, rfl, hc0, hp1, hE, ⟨o₁, ho₁, h0'⟩, hinc⟩ := hk
    by_cases hbt : b = t
    · subst hbt
      rw [ho] at ho₁; cases ho₁
      have : Layout.rcSticky < 0 := by decide
      omega
    · have hH : s'.g.V.heap t = s.g.V.heap t := hinc.heap_ne (Ne.symm hbt)
      obtain ⟨o₃, -, -, -, -, -, -, -, hL'⟩ := prim_incRefN (k := 1) (funext hc0)
        (funext fun q => by rw [hp1 q]; rfl) (Nat.le_refl 1) hE.1.toPrim
      refine ⟨done rfl (by rw [hH]; exact ho) (by rw [hΦ]; simp [hbt]; exact hrc) ?_, ?_⟩
      · rw [hL']; exact gcd_filter_replicate_ne hbt
      · simp [GcdAct.ev, hnT hbt, tempEvSkips]
  | stale =>
    obtain ⟨-, rfl, -, -, hS⟩ := hk
    by_cases hbt : b = t
    · subst hbt
      obtain ⟨o₁, ho₁, hneg, -⟩ := hS.band
      rw [ho] at ho₁; cases ho₁
      omega
    · have hF := hS.facts
      refine ⟨done rfl (by rw [hF.1]; exact ho) (by rw [hΦ]; simp [hbt]; exact hrc) ?_, ?_⟩
      · rw [hF.2.2.2.2.2.2.2.1]; exact gcd_filter_replicate_ne hbt
      · simp [GcdAct.ev, hnT hbt, tempEvSkips]
  | check =>
    obtain ⟨-, rfl, hP, hrec⟩ := hk
    have hframe := (hP.check_frame hrec).1
    refine ⟨done rfl (by rw [hframe]; exact ho) (by rw [hΦ]; simp; exact hrc) (by rw [hframe]), ?_⟩
    simp [GcdAct.ev, tempEvSkips]
  | land =>
    obtain ⟨-, rfl, -, -, hL⟩ := hk
    have hF := hL.facts
    by_cases hbt : b = t
    · subst hbt
      have := (hF.2.1 o ho).2.1
      omega
    · refine ⟨done rfl (by rw [hF.1 t (Ne.symm hbt)]; exact ho) (by rw [hΦ]; simp [hbt]; exact hrc)
        (by rw [hF.2.2.2.2.2.2.2.2.1]), ?_⟩
      simp [GcdAct.ev, hnT hbt, tempEvSkips]

/-- **A count-moving drop of `t` starts at a count above the entry's**:
at a whole or freeing drop of a role bound to `t`, the cursor side falls
by one (`gcdPhi_dec`): for a dividend or a binding that binding is still
counted, and for the divisor its window's outstanding retain is. After
the drop the cursor side is still nonnegative (`gcdPhi_bounds`), so the
identity gives at least `rc₀ + 1`. -/
theorem GcdUnshCut.drop_gt {r : GcdRole} {k : GcdDec} (hI : GcdUnshCut g t rc₀ L₀ (φ, cur) s)
    (ht : g.target = some t) (hk : k ≠ .relCheck) (hk' : k ≠ .relLand)
    (hr : cur.rest = pre ++ .dec r k :: cur'.rest) (hpre : GcdAnnots g s pre cur cur₁)
    (hb : cur₁.role r = some t)
    (hcur' : cur' = { (if k = .relCheck then cur₁ else cur₁.afterRc g t false r) with
      rest := cur'.rest }) :
    ∃ o, s.g.V.heap t = some o ∧ rc₀ + 1 ≤ o.1.rc := by
  have hw : GcdWordOK (pre ++ .dec r k :: cur'.rest) := hr ▸ hI.word
  have hd' : gcdSuf (fun m => gcdDY m ≤ 66) cur'.rest := fun l₁ l₂ e =>
    hI.dy (pre ++ .dec r k :: l₁) l₂ (by rw [hr, e]; simp)
  obtain ⟨-, hΦeq, -⟩ := gcdPhi_dec (GcdArgs.target_mem ht) hI.word hr hpre.annot hpre.shape hb hcur'
  have heq := hΦeq rfl hk hk'
  have hbd' := gcdPhi_bounds (t := t) hw.after hd'
  obtain ⟨o, ho, hrc⟩ := hI.count
  have hrc' : o.1.rc = rc₀ + gcdPhi t cur := hrc
  exact ⟨o, ho, by omega⟩

/-- **A drop keeps the invariant** and logs no skip on `t`: a whole drop
of `t` starts above 1, the count and the cursor side down by one; a
freeing drop of `t` is excluded, the cursor side counting the dropped
reference (`gcdPhi_dec`), so the count is at least the entry's plus one;
a split release of `t` needs a shared count; elsewhere `t` and its
ledger entries kept. -/
theorem GcdUnshCut.dec_arm {r : GcdRole} {k : GcdDec} (hI : GcdUnshCut g t rc₀ L₀ (φ, cur) s)
    (ht : g.target = some t) (h0 : 0 < rc₀)
    (hr : cur.rest = pre ++ .dec r k :: cur'.rest) (hpre : GcdAnnots g s pre cur cur₁)
    (hop : GcdActOp A tid hf g W φ c p s s' φ' cur₁ cur' (.dec r k)) :
    GcdUnshCut g t rc₀ L₀ (φ', cur') s' ∧ tempEvSkips t (GcdStepEv g t s φ' cur cur') = [] := by
  have htm := GcdArgs.target_mem ht
  obtain ⟨b, hb, hk, hcur'⟩ := hop
  have hsh := hpre.shape
  have hA := hpre.annot
  have hev := GcdStepEv.of_action (g := g) (t := t) (s := s) (φ' := φ') hA rfl hr
  have hw : GcdWordOK (pre ++ .dec r k :: cur'.rest) := hr ▸ hI.word
  have hd' : gcdSuf (fun m => gcdDY m ≤ 66) cur'.rest := fun l₁ l₂ e =>
    hI.dy (pre ++ .dec r k :: l₁) l₂ (by rw [hr, e]; simp)
  have hrole := hI.word.decRole r k (by rw [hr]; simp)
  have hb0 : cur.role r = some b := by
    rw [← hsh.role (by rcases hrole with rfl | rfl | rfl | rfl | rfl <;> nofun)
      (by rcases hrole with rfl | rfl | rfl | rfl | rfl <;> nofun)]; exact hb
  obtain ⟨hΦne, hΦeq, hres⟩ := gcdPhi_dec htm hI.word hr hA hsh hb hcur'
  dsimp only at hΦne hΦeq hres
  have hro' := gcd_resvOnce_next hr hI.resvOnce hres
  obtain ⟨o, ho, hrc⟩ := hI.count
  have hbd := gcdPhi_bounds (t := t) hI.word hI.dy
  have hbd' := gcdPhi_bounds (t := t) hw.after hd'
  dsimp only at hrc hbd
  have hpos : 0 < o.1.rc := by omega
  have hnR : b ≠ t → cur.role r ≠ some t := fun hbt h => hbt (Option.some.inj (hb0.symm.trans h))
  have done : ∀ {o' : Obj}, (∀ rcT tg, φ' ≠ .rel t rcT tg) → s'.g.V.heap t = some o' →
      o'.1.rc = rc₀ + gcdPhi t cur' →
      s'.g.L.filter (fun e => decide (e.target = t)) = s.g.L.filter (fun e => decide (e.target = t)) →
      GcdUnshCut g t rc₀ L₀ (φ', cur') s' := fun hφ' ho' hrc' hL' =>
    ⟨hw.after, hd', hro', hφ', ⟨_, ho', hrc'⟩, (by rw [hL']; exact hI.ledger)⟩
  have idle : ∀ rcT tg, (PhaseR.idle) ≠ .rel t rcT tg := fun _ _ h => by cases h
  rw [hev]
  cases k with
  | whole =>
    obtain ⟨-, rfl, hc1, hp0, hE, o₁, rc', ho₁, hdr, -, hH⟩ := hk
    have hLd := PrimX.decWhole hE.1 hc1 hp0 ho₁ hdr hH
    by_cases hbt : b = t
    · subst hbt
      rw [ho] at ho₁; cases ho₁
      obtain ⟨h1, rfl⟩ := decRef_pos hpos hdr
      have hte : tempEntry b o.1.rc false = [] := by
        rw [tempEntry_dec b hdr]; simp [show o.1.rc - 1 ≠ o.1.rc by omega]
      have heq := hΦeq rfl nofun nofun
      refine ⟨done idle (by rw [hH]; exact LeanHeap.setRc_self' ho) ?_ ?_, ?_⟩
      · show o.1.rc - 1 = _
        omega
      · rw [hLd, hte, List.append_nil]
      · simp [GcdAct.ev, hb0, ho, tempEvSkips, tempEvEntry, hte]
    · have hne := hΦne hbt
      refine ⟨done idle (by rw [hH,
          LeanHeap.setRc_ne' (Ne.symm hbt)]; exact ho) (by rw [hne]; exact hrc)
        ?_, ?_⟩
      · rw [hLd]
        refine gcd_filter_append_ne fun e he => ?_
        simp only [tempEntry, Bool.false_eq_true, ↓reduceIte] at he
        split at he
        · simp at he; subst he; exact hbt
        · simp at he
      · simp [GcdAct.ev, hnR hbt, tempEvSkips]
  | free =>
    obtain ⟨-, rfl, hc1, hp0, hE, o₁, ho₁, h1, hrefs, hnone, hL, -, hdr⟩ := hk
    by_cases hbt : b = t
    · obtain ⟨o', ho', h2⟩ := hI.drop_gt ht (by decide) (by decide) hr hpre
        (by rw [← hbt]; exact hb) (by rw [← hbt]; exact hcur')
      rw [← hbt, ho₁] at ho'; cases ho'
      omega
    · have hne := hΦne hbt
      have hH : s'.g.V.heap t = s.g.V.heap t := Classical.byContradiction fun hx =>
        (DropBy.touches hdr hx).elim (fun e => hbt e.symm) fun ⟨b', ob, hx', hb', hq'⟩ => by
          have := Reachable.eq_of_refs_nil ho₁ hrefs hx'.reachable
          subst this; rw [ho₁] at hb'; cases hb'; rw [hrefs] at hq'; cases hq'
      refine ⟨done idle (by rw [hH]; exact ho) (by rw [hne]; exact hrc) (by rw [hL]), ?_⟩
      simp [GcdAct.ev, tempEvSkips]
  | relCheck =>
    obtain ⟨rcT, -, rfl, hOR⟩ := hk
    obtain ⟨o₁, ho₁, hobs, hneg, hV, hL⟩ : ∃ o₁, s.g.V.heap b = some o₁ ∧ o₁.1.rc = rcT ∧ rcT < 0 ∧
        s'.g.V = s.g.V ∧ s'.g.L = s.g.L := by
      cases hOR with
      | check _ _ _ obj obs _ _ hi V _ _ L => exact ⟨_, obj, obs, hi, V, L⟩
    by_cases hbt : b = t
    · subst hbt
      rw [ho] at ho₁; cases ho₁
      omega
    · have hne := hΦne hbt
      have htg : decide (g.target = some b) = false := by simp [ht]; exact Ne.symm hbt
      refine ⟨done (fun _ _ h => by cases h; exact hbt rfl) (by rw [hV]; exact ho)
        (by rw [hne]; exact hrc) (by rw [hL]), ?_⟩
      simp [GcdAct.ev, htg, tempEvSkips]
  | relLand =>
    obtain ⟨rcT, hφ, rfl, hOR⟩ := hk
    by_cases hbt : b = t
    · subst hbt
      exact absurd hφ (hI.phase _ _)
    · have hne := hΦne hbt
      obtain ⟨hu, hL⟩ : RcUpdate (fun rc => rc + 1) b s.g.V s.g.rd s'.g.V s'.g.rd ∧ s'.g.L = s.g.L := by
        cases hOR with
        | commit _ _ _ _ _ _ _ _ update _ L => exact ⟨update, L⟩
      obtain ⟨o₁, ho₁, -⟩ := id hu
      have hH : s'.g.V.heap t = s.g.V.heap t := by
        rw [hu.heap_apply ho₁ t]; simp [Ne.symm hbt]
      refine ⟨done idle (by rw [hH]; exact ho) (by rw [hne]; exact hrc) (by rw [hL]), ?_⟩
      simp [GcdAct.ev, tempEvSkips]

end Arms

theorem gcdPhi_of_annots {g : GcdArgs} {t : Nat} {cur cur₁ : GcdCursor} (h : GcdAnnotShape g cur cur₁)
    (ht : t ∈ g.heapOps) :
    gcdPhi t cur = gcdH t cur₁ + gcdCnt t cur₁ + (if cur₁.y = some t then gcdDY cur.rest else 0) := by
  obtain ⟨hH, hC, hy, -, -⟩ := h.phi ht
  unfold gcdPhi gcdY; rw [hH, hC, hy]

/-- No divisor weight in a list: its window balanced. -/
theorem gcdDY_zero_of : ∀ {l : List GcdAct}, (∀ a ∈ l, a.divW = 0) → gcdDY l = 0
  | [], _ => rfl
  | a :: l, h => by
    by_cases ha : a.delim = true
    · exact gcdDY_delim ha l
    · rw [gcdDY_cons_of (by simpa using ha), h a List.mem_cons_self,
        gcdDY_zero_of (fun b hb => h b (List.mem_cons_of_mem a hb))]
      rfl

/-- `t` and its ledger entries kept by an edge keeping it. -/
theorem GcdKeepsBut.at_t {g : GcdArgs} {cur : GcdCursor} {ex : List Nat} {c p : Nat → Nat}
    {s s' : RunState} {t : Nat} (h : GcdKeepsBut g cur ex c p s s') (ht : t ∈ g.heapOps)
    (hx : t ∉ ex) :
    s'.g.V.heap t = s.g.V.heap t ∧
      s'.g.L.filter (fun e => decide (e.target = t)) = s.g.L.filter (fun e => decide (e.target = t)) := by
  obtain ⟨-, -, hH, -, -, -, hL⟩ := h t (List.mem_append_left _ ht) hx
  exact ⟨hH, hL⟩

/-- A pair block or zero the cursor binds after the annotations is not `t`. -/
theorem GcdRoles.block_ne {g : GcdArgs} {cur cur₁ : GcdCursor} {t q : Nat} (hR : GcdRoles g cur)
    (h : GcdAnnotShape g cur cur₁) (ht : t ∈ g.heapOps) (hq : q ∈ cur₁.blocks) : q ≠ t := by
  rintro rfl
  have hrefs : q ∈ cur.refs g := by simp [GcdCursor.refs, ht]
  have e := h.2.2.2
  rcases h.2.2.1 with hr | ⟨h0, q', f₀, f₁, hq', -, -, e'⟩
  · have : cur₁.blocks = cur.blocks := by
      rw [e]; simp only [GcdCursor.blocks]; rw [hr]
    rw [this] at hq
    exact hR.2.2 q hq hrefs
  · rw [e] at hq
    simp only [GcdCursor.blocks, e'] at hq
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with (hq | hq) | hq
    · exact hR.2.2 q (by simp only [GcdCursor.blocks, List.mem_append]; exact .inl (.inl hq)) hrefs
    · exact hq' (hq ▸ ht)
    · exact hR.2.2 q (by simp only [GcdCursor.blocks, List.mem_append]; exact .inr hq) hrefs

theorem gcdIs_ne {t x : Nat} (h : x ≠ t) : gcdIs t (some x) = 0 := by simp [gcdIs, h]

theorem gcdPairT_live (t q a b : Nat) :
    gcdPairT t (some (.live q a b)) = gcdIs t (some a) + gcdIs t (some b) := by
  simp only [gcdPairT, gcdIs, Option.some.injEq]

theorem gcdPairT_retired (t q e : Nat) : gcdPairT t (some (.retired q e)) = 0 := rfl

theorem gcdPairT_none (t : Nat) : gcdPairT t none = 0 := rfl

section Arms2

variable {Ψ : RetPolicy} {Q₀ Q : Nat → Prop} {tid : Nat} {hf : Nat → Nat} {g : GcdArgs} {t : Nat}
  {W : List Nat} {φ φ' : PhaseR} {cur cur₁ cur' : GcdCursor} {c p : Nat → Nat} {s s' : RunState}
  {pre : List GcdAct} {rc₀ : Int} {L₀ : List InFlight}

/-- **Every other action keeps the invariant** and logs nothing: the
pairs' adoptions, retirements and frees, the slot writes and the zero's
retirement move `t`'s references between the cursor's bindings and the
live pairs' fields, leaving its count (the blocks apart from `t`,
`GcdRoles`), its ledger entries and the count's cursor side as they were
(a state's retirement opens a balanced window, `GcdWordOK.segY`; after
the final retirement no divisor weight, `GcdWordOK.final`). -/
theorem GcdUnshCut.other_arm {act : GcdAct} (hI : GcdUnshCut g t rc₀ L₀ (φ, cur) s)
    (ht : g.target = some t) (hR : GcdRoles g cur)
    (hr : cur.rest = pre ++ act :: cur'.rest) (hact : act.annot = false)
    (hinc : ∀ r k, act ≠ .inc r k) (hdec : ∀ r k, act ≠ .dec r k)
    (hpre : GcdAnnots g s pre cur cur₁)
    (hop : GcdActOp A tid hf g W φ c p s s' φ' cur₁ cur' act) :
    GcdUnshCut g t rc₀ L₀ (φ', cur') s' ∧ tempEvSkips t (GcdStepEv g t s φ' cur cur') = [] := by
  have htm := GcdArgs.target_mem ht
  have hsh := hpre.shape
  have hA := hpre.annot
  have hev := GcdStepEv.of_action (g := g) (t := t) (s := s) (φ' := φ') hA hact hr
  have hw : GcdWordOK (pre ++ act :: cur'.rest) := hr ▸ hI.word
  have hd' : gcdSuf (fun m => gcdDY m ≤ 66) cur'.rest := fun l₁ l₂ e =>
    hI.dy (pre ++ act :: l₁) l₂ (by rw [hr, e]; simp)
  obtain ⟨o, ho, hrc⟩ := hI.count
  dsimp only at hrc
  obtain ⟨-, -, -, -, hresv1⟩ := hsh.phi htm
  have hΦ0 := gcdPhi_of_annots hsh htm
  have hdw : act.divW = 0 := by
    cases act <;> first | rfl | exact absurd rfl (hinc _ _) | exact absurd rfl (hdec _ _)
  have hdy : act.delim = false → gcdDY cur.rest = gcdDY cur'.rest := fun hd => by
    rw [hr, gcdDY_annots hA, gcdDY_cons_of hd, hdw]; omega
  have hdy0 : act.delim = true → gcdDY cur.rest = 0 := fun hd => by
    rw [hr, gcdDY_annots hA, gcdDY_delim hd]
  have hev0 : tempEvSkips t (GcdStepEv g t s φ' cur cur') = [] := by
    rw [hev]
    cases act <;> first | rfl | exact absurd rfl (hinc _ _) | exact absurd rfl (hdec _ _)
  have done : φ' = .idle → cur'.resv = cur₁.resv → s'.g.V.heap t = s.g.V.heap t →
      gcdPhi t cur' = gcdPhi t cur →
      s'.g.L.filter (fun e => decide (e.target = t)) = s.g.L.filter (fun e => decide (e.target = t)) →
      GcdUnshCut g t rc₀ L₀ (φ', cur') s' ∧ tempEvSkips t (GcdStepEv g t s φ' cur cur') = [] :=
    fun hφ' hrv hH hΦ hL' =>
      ⟨⟨hw.after, hd', gcd_resvOnce_next hr hI.resvOnce (.inl (hrv.trans hresv1)),
        (by intro _ _ h; rw [hφ'] at h; cases h), ⟨o, by rw [hH]; exact ho, by rw [hΦ]; exact hrc⟩,
        (by rw [hL']; exact hI.ledger)⟩, hev0⟩
  have hqt : ∀ {q : Nat}, q ∉ cur₁.addrs g → q ≠ t := fun hq e =>
    hq (e ▸ List.mem_append_left _ (List.mem_append_left _ htm))
  cases act with
  | inc r k => exact absurd rfl (hinc r k)
  | dec r k => exact absurd rfl (hdec r k)
  | bindConv _ => cases hact
  | bindRes => cases hact
  | adoptState =>
    obtain ⟨-, rfl, hst, -, q, ra, rb, h, hra, hrb, hq, -, hadopt, -, hcur'⟩ := hop
    have hF := hadopt.facts
    refine done rfl (by rw [hcur']) (hF.2.2.2 t (Ne.symm (hqt hq))) ?_ (by rw [hadopt.1.kept.1])
    rw [hΦ0, hdy rfl, hcur']
    simp only [gcdPhi, gcdH, gcdCnt, gcdY, gcdZeroRef, gcdPairT_live, gcdPairT_none, gcdIs_none,
        hst, hra, hrb]
    all_goals omega
  | retireState =>
    obtain ⟨-, rfl, hA', -, hx, hy, q, f₀, f₁, o', hst, hq, -, -, hq', -, -, vx, vy, -, -,
        hcur'⟩ := hop
    have hqt' : q ≠ t := hR.block_ne hsh htm (by simp [GcdCursor.blocks, hst])
    have hF := AllocStep.retire_facts hA' hq hq'
    have hseg := hI.word.segY pre cur'.rest hr
    refine done rfl (by rw [hcur']) (hF.2.2 t (Ne.symm hqt')) ?_ (by rw [hA'.kept.1])
    rw [hΦ0, hdy rfl, hcur']
    simp only [gcdPhi, gcdH, gcdCnt, gcdY, gcdZeroRef, gcdPairT_live, gcdPairT_retired,
        gcdIs_none, hst, hx, hy, hseg, reduceCtorEq, ↓reduceIte, ite_self]
    all_goals omega
  | freeState =>
    obtain ⟨-, rfl, -, -, -, -, hk, q, e, hst, -, -, -, hcur'⟩ := hop
    have hK := hk.at_t htm List.not_mem_nil
    refine done rfl (by rw [hcur']) hK.1 ?_ hK.2
    rw [hΦ0, hdy rfl, hcur']
    simp only [gcdPhi, gcdH, gcdCnt, gcdY, gcdZeroRef, gcdPairT_retired, gcdPairT_none, hst]
    all_goals omega
  | adoptLtZero =>
    obtain ⟨-, rfl, hlz, -, hk, z, h, hz, -, -, -, hcur'⟩ := hop
    have hK := hk.at_t htm List.not_mem_nil
    have hzt := hqt hz
    refine done rfl (by rw [hcur']) hK.1 ?_ hK.2
    rw [hΦ0, hdy rfl, hcur']
    simp only [gcdPhi, gcdH, gcdCnt, gcdY, gcdZeroRef, gcdIs_none, hlz, gcdIs_ne hzt]
    all_goals omega
  | adoptResMoved =>
    obtain ⟨-, rfl, hres, -, q, z, x, h, hx, hlz, hq, -, hadopt, -, hcur'⟩ := hop
    have hF := hadopt.facts
    refine done rfl (by rw [hcur']) (hF.2.2.2 t (Ne.symm (hqt hq))) ?_ (by rw [hadopt.1.kept.1])
    rw [hΦ0, hdy rfl, hcur']
    simp only [gcdPhi, gcdH, gcdCnt, gcdY, gcdZeroRef, gcdPairT_live, gcdPairT_none, gcdIs_none,
        hres, hx, hlz]
    all_goals omega
  | retireRes =>
    obtain ⟨-, rfl, hA', -, hqu, hrm, q, f₀, f₁, o', hres, hq, -, -, hq', -, -, hcur'⟩ := hop
    have hqt' : q ≠ t := hR.block_ne hsh htm (by simp [GcdCursor.blocks, hres])
    have hF := AllocStep.retire_facts hA' hq hq'
    refine done rfl (by rw [hcur']) (hF.2.2 t (Ne.symm hqt')) ?_ (by rw [hA'.kept.1])
    rw [hΦ0, hdy rfl, hcur']
    simp only [gcdPhi, gcdH, gcdCnt, gcdY, gcdZeroRef, gcdPairT_live, gcdPairT_retired,
        gcdIs_none, hres, hqu, hrm]
    all_goals omega
  | initSlot0 =>
    obtain ⟨-, rfl, -, hk, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hcur'⟩ := hop
    have hK := hk.at_t htm List.not_mem_nil
    refine done rfl (by rw [hcur']) hK.1 ?_ hK.2
    rw [hΦ0, hdy rfl, hcur']
    simp only [gcdPhi, gcdH, gcdCnt, gcdY, gcdZeroRef]
    all_goals omega
  | readopt =>
    obtain ⟨-, rfl, hst, hx, hqu, q, e, y, r, h, hres, hy, hrm, -, -, hadopt, -, -, hcur'⟩ := hop
    have hF := hadopt.facts
    have hqt' : q ≠ t := fun hq => by
      have := hadopt.2.1; rw [hq, ho] at this; cases this
    refine done rfl (by rw [hcur']) (hF.2.2.2 t (Ne.symm hqt')) ?_ (by rw [hadopt.1.kept.1])
    rw [hΦ0, hdy0 rfl, hcur']
    simp only [gcdPhi, gcdH, gcdCnt, gcdY, gcdZeroRef, gcdPairT_live, gcdPairT_retired,
        gcdPairT_none, gcdIs_none, hst, hres, hx, hqu, hy, hrm, reduceCtorEq, ↓reduceIte, ite_self]
    all_goals omega
  | retireFinal =>
    obtain ⟨-, rfl, hA', -, hf0, hz, q, f₀, f₁, o', hst, hq, -, -, hq', -, -, hcur'⟩ := hop
    have hqt' : q ≠ t := hR.block_ne hsh htm (by simp [GcdCursor.blocks, hst])
    have hF := AllocStep.retire_facts hA' hq hq'
    have hfin := gcdDY_zero_of (hI.word.final pre cur'.rest hr)
    refine done rfl (by rw [hcur']) (hF.2.2 t (Ne.symm hqt')) ?_ (by rw [hA'.kept.1])
    rw [hΦ0, hdy0 rfl, hcur']
    simp only [gcdPhi, gcdH, gcdCnt, gcdY, gcdZeroRef, gcdPairT_live, gcdPairT_retired,
        gcdIs_none, hst, hf0, hz, hfin, ite_self]
    all_goals omega
  | retireZero =>
    obtain ⟨-, rfl, -, -, z, o', cap, d, hz, -, -, -, -, hk, hcur'⟩ := hop
    have hzt : z ≠ t := hR.block_ne hsh htm (by simp [GcdCursor.blocks, hz])
    have hK := hk.at_t htm (by simp [Ne.symm hzt])
    refine done rfl (by rw [hcur']) hK.1 ?_ hK.2
    rw [hΦ0, hdy rfl, hcur']
    simp only [gcdPhi, gcdH, gcdCnt, gcdY, gcdZeroRef, gcdIs_none, hz, gcdIs_ne hzt]
    all_goals omega
  | linkZero =>
    obtain ⟨-, rfl, -, hk, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hcur'⟩ := hop
    have hK := hk.at_t htm List.not_mem_nil
    refine done rfl (by rw [hcur']) hK.1 ?_ hK.2
    rw [hΦ0, hdy rfl, hcur']
    simp only [gcdPhi, gcdH, gcdCnt, gcdY, gcdZeroRef]
    all_goals omega
  | freeFinal =>
    obtain ⟨-, rfl, -, -, -, -, hk, q, e, hst, -, -, -, hcur'⟩ := hop
    have hK := hk.at_t htm List.not_mem_nil
    refine done rfl (by rw [hcur']) hK.1 ?_ hK.2
    rw [hΦ0, hdy rfl, hcur']
    simp only [gcdPhi, gcdH, gcdCnt, gcdY, gcdZeroRef, gcdPairT_retired, gcdPairT_none, hst]
    all_goals omega
  | freeZero =>
    obtain ⟨-, rfl, -, -, -, -, hk, -, z, e, hz, -, -, -, hcur'⟩ := hop
    have hK := hk.at_t htm List.not_mem_nil
    refine done rfl (by rw [hcur']) hK.1 ?_ hK.2
    rw [hΦ0, hdy rfl, hcur']
    simp only [gcdPhi, gcdH, gcdCnt, gcdY, gcdZeroRef, gcdIs_none, hz]
    all_goals omega

end Arms2

/-! ## One own edge -/

section Step

variable {Ψ : RetPolicy} {Q₀ Q : Nat → Prop} {tid : Nat} {hf : Nat → Nat} {g : GcdArgs} {t : Nat}
  {W : List Nat} {φ φ' : PhaseR} {cur cur' : GcdCursor} {c p : Nat → Nat} {s s' : RunState}
  {rc₀ : Int} {L₀ : List InFlight}

/-- **One own edge keeps the count identity** and logs no skip on `t`,
from an entry count `rc₀` positive and within `TempSafeRc`. -/
theorem GcdOwnE.unshared_step
    (step : GcdOwnE A Ψ Q₀ Q tid hf g W (φ, cur) c p s s' (φ', cur'))
    (hI : GcdUnshCut g t rc₀ L₀ (φ, cur) s) (ht : g.target = some t) (h0 : 0 < rc₀)
    (hs : TempSafeRc rc₀) :
    GcdUnshCut g t rc₀ L₀ (φ', cur') s' ∧ tempEvSkips t (GcdStepEv g t s φ' cur cur') = [] := by
  obtain ⟨-, hR, hstep⟩ := step
  rcases hstep with ⟨pre, act, cur₁, hr, hact, hpre, hop⟩ | ⟨-, rfl, rfl, hpriv⟩
  · cases act with
    | inc r k => exact hI.inc_arm ht h0 hs hr hpre hop
    | dec r k => exact hI.dec_arm ht h0 hr hpre hop
    | _ => exact hI.other_arm ht hR hr hact (fun _ _ h => by cases h) (fun _ _ h => by cases h) hpre hop
  · obtain ⟨-, -, -, -, hk, -, -⟩ := hpriv
    have hK := hk.at_t (GcdArgs.target_mem ht) List.not_mem_nil
    obtain ⟨o, ho, hrc⟩ := hI.count
    refine ⟨⟨hI.word, hI.dy, hI.resvOnce, (fun _ _ h => by cases h), ⟨o, by rw [hK.1]; exact ho,
        hrc⟩,
      by rw [hK.2]; exact hI.ledger⟩, ?_⟩
    rw [GcdStepEv.of_same]; rfl

end Step

/-! ## The run -/

section Run

variable {Ψ : RetPolicy} {Q₀ Q : Nat → Prop} {tid : Nat} {hf : Nat → Nat} {g : GcdArgs} {t : Nat}
  {rc₀ : Int} {L₀ : List InFlight}

/-- **The count identity at the entry**: nothing bound, the cursor side 0. -/
theorem GcdUnshCut.start {tid : Nat} {s₀ : RunState} {fin : List GcdFin} {word : List GcdAct}
    (he : GcdEntry tid g s₀) (hx : GcdExpands g.xa g.xb fin word) {o₀ : Obj}
    (ho₀ : s₀.g.V.heap t = some o₀) :
    GcdUnshCut g t o₀.1.rc (s₀.g.L.filter fun e => decide (e.target = t))
      (.idle, GcdCursor.start word) s₀ :=
  ⟨he.wordOK hx, he.dyLe hx, (fun h => absurd rfl h), (fun _ _ h => by cases h),
    ⟨o₀, ho₀, by simp [gcdPhi, gcdH, gcdCnt, gcdY, gcdPairT_none, gcdIs_none, gcdZeroRef,
      GcdCursor.start]⟩, rfl⟩

/-- **A sequential spine keeps the count identity** from a cut where it
holds, at an entry count `rc₀` positive and within `TempSafeRc`: at
every cut after it `t` is at a positive count with the ledger entries
`L₀`, the identity holds at its end, and the log-carrying spine appends
no skip on `t`. -/
theorem GcdTraceOn.seq_noSkips_of {W : List Nat} {x xₑ : PhaseR × GcdCursor} {s : RunState}
    {tr : List RunStep}
    (h : GRunS.SeqOn A Ψ (PhaseR × GcdCursor) (GcdOwnE A Ψ Q₀ Q tid hf g) (GcdEnvE tid) Q
      (fun _ => False) tid hf W x s tr xₑ)
    (hseq : ∀ st ∈ tr, st.own = true) (ht : g.target = some t) (h0 : 0 < rc₀)
    (hs : TempSafeRc rc₀) (hI : GcdUnshCut g t rc₀ L₀ x s) (log : List TempEv) :
    (∀ k, ∃ o, (RunStep.last s (tr.take k)).g.V.heap t = some o ∧ 0 < o.1.rc ∧
      (RunStep.last s (tr.take k)).g.L.filter (fun e => decide (e.target = t)) = L₀) ∧
    GcdUnshCut g t rc₀ L₀ xₑ (RunStep.last s tr) ∧
    ∃ logR, GRunS.SeqOn A Ψ (PhaseR × GcdCursor × List TempEv) (GcdProvOwnE A Ψ Q₀ Q tid hf g t)
        (GcdProvEnvE tid) Q (fun _ => False) tid hf W (x.1, x.2, log) s tr
        (xₑ.1, xₑ.2, log ++ logR) ∧ tempEvSkips t logR = [] := by
  induction h generalizing log with
  | done W x s =>
    obtain ⟨o, ho, hpos, -⟩ := hI.pos h0
    refine ⟨fun k => ⟨o, ?_⟩, hI, [], ?_, rfl⟩
    · simp only [List.take_nil, RunStep.last]; exact ⟨ho, hpos, hI.ledger⟩
    · rw [List.append_nil]; exact .done _ _ _
  | @own W x x₁ xₑ c p s s₁ tr step seqCheck seqWriter seqSlot _ ih =>
    obtain ⟨φ, cur⟩ := x
    obtain ⟨φ₁, cur₁⟩ := x₁
    obtain ⟨hI₁, hev⟩ := GcdOwnE.unshared_step step hI ht h0 hs
    obtain ⟨hk, hend, logR, hp, hsk⟩ := ih (fun st hst => hseq st (List.mem_cons_of_mem _ hst))
      hI₁ (log ++ GcdStepEv g t s φ₁ cur cur₁)
    obtain ⟨o, ho, hpos, -⟩ := hI.pos h0
    refine ⟨fun k => ?_, hend, GcdStepEv g t s φ₁ cur cur₁ ++ logR, ?_, ?_⟩
    · cases k with
      | zero => exact ⟨o, ho, hpos, hI.ledger⟩
      | succ k => exact hk k
    · rw [← List.append_assoc]
      exact .own ⟨step, rfl⟩ seqCheck seqWriter seqSlot hp
    · simp only [tempEvSkips, List.flatMap_append] at hev hsk ⊢
      rw [hev, hsk]; rfl
  | env step frame _ ih =>
    exact absurd (hseq _ List.mem_cons_self) nofun

/-- **The gcd call from a positive count, sequentially, logs no skip on
`t`**, at any reading `Q₀` of the call's own edges: a `GcdTraceOn` trace
whose steps are all the call's, from an entry where `t`'s count `rc₀` is
positive and within `TempSafeRc`, keeps `t` at a positive count and its
ledger entries as they were at every cut, and the log of its matched
actions (`GcdProv`) records no skip entry on `t`. -/
theorem GcdTraceOn.seq_noSkips {r : Nat} {s₀ : RunState} {tr : List RunStep}
    {fin : List GcdFin} {word : List GcdAct} (hg : GcdTraceOn A Ψ Q₀ Q tid hf g r s₀ tr fin word)
    (hseq : ∀ st ∈ tr, st.own = true) (ht : g.target = some t) {o₀ : Obj}
    (ho₀ : s₀.g.V.heap t = some o₀) (hpos : 0 < o₀.1.rc) (hsafe : TempSafeRc o₀.1.rc) :
    (∀ k, ∃ o, (RunStep.last s₀ (tr.take k)).g.V.heap t = some o ∧ 0 < o.1.rc ∧
      (RunStep.last s₀ (tr.take k)).g.L.filter (fun e => decide (e.target = t)) =
        s₀.g.L.filter (fun e => decide (e.target = t))) ∧
    ∃ ro log, GcdProv A Ψ Q₀ Q tid hf g t s₀ tr word ro log ∧ tempEvSkips t log = [] := by
  obtain ⟨he, hx, ro, hs, -⟩ := hg
  obtain ⟨hk, -, logR, hp, hsk⟩ :=
    GcdTraceOn.seq_noSkips_of hs hseq ht hpos hsafe (GcdUnshCut.start he hx ho₀) []
  exact ⟨hk, ro, logR, hp, hsk⟩

/-- **The gcd call from an unshared entry, sequentially, logs no skip on
`t`**: `GcdTraceOn.seq_noSkips` at the lent reading `Q₀ = fun b => Q b ∧ b ≠ t`. -/
theorem GcdTraceOn.unshared_noSkips {r : Nat} {s₀ : RunState} {tr : List RunStep}
    {fin : List GcdFin} {word : List GcdAct}
    (hg : GcdTraceOn A Ψ (fun b => Q b ∧ b ≠ t) Q tid hf g r s₀ tr fin word)
    (hseq : ∀ st ∈ tr, st.own = true) (ht : g.target = some t) {o₀ : Obj}
    (ho₀ : s₀.g.V.heap t = some o₀) (hpos : 0 < o₀.1.rc) (hsafe : TempSafeRc o₀.1.rc) :
    (∀ k, ∃ o, (RunStep.last s₀ (tr.take k)).g.V.heap t = some o ∧ 0 < o.1.rc ∧
      (RunStep.last s₀ (tr.take k)).g.L.filter (fun e => decide (e.target = t)) =
        s₀.g.L.filter (fun e => decide (e.target = t))) ∧
    ∃ ro log, GcdProv A Ψ (fun b => Q b ∧ b ≠ t) Q tid hf g t s₀ tr word ro log ∧
      tempEvSkips t log = [] :=
  hg.seq_noSkips hseq ht ho₀ hpos hsafe

/-- **The gcd call's sign from an unshared entry, sequentially**: the log
of `GcdTraceOn.unshared_noSkips` signed (`DecSign`), with no skip logged. -/
theorem GcdTraceOn.unshared_sign {r : Nat} {s₀ : RunState} {tr : List RunStep}
    {fin : List GcdFin} {word : List GcdAct}
    (hg : GcdTraceOn A Ψ (fun b => Q b ∧ b ≠ t) Q tid hf g r s₀ tr fin word)
    (hseq : ∀ st ∈ tr, st.own = true) (ht : g.target = some t) {o₀ : Obj}
    (ho₀ : s₀.g.V.heap t = some o₀) (hpos : 0 < o₀.1.rc) (hsafe : TempSafeRc o₀.1.rc) :
    ∃ ro log, GcdProv A Ψ (fun b => Q b ∧ b ≠ t) Q tid hf g t s₀ tr word ro log ∧
      tempEvSkips t log = [] ∧ DecSign t s₀ tr log := by
  obtain ⟨-, ro, log, hp, hsk⟩ := hg.unshared_noSkips hseq ht ho₀ hpos hsafe
  exact ⟨ro, log, hp, hsk, DecSign.of_noSkips hsk⟩

end Run

/-! ## Among the other threads' steps -/

section Env

variable {Ψ : RetPolicy} {Q : Nat → Prop} {tid : Nat} {hf : Nat → Nat} {g : GcdArgs} {t : Nat}
  {rc₀ : Int}

/-- **A spine among the other threads' steps keeps the count identity**,
from a cut of the discipline where the caller lends `t` (`0 < hf t`), the
call's own edges reading `t` as lent: the ledger's entries on `t` are not
claimed (the identity is carried at whatever they are at each cut), the
other threads' edges keeping `t` (`OtherStepT.unshared_keep`) and the
cursor. -/
theorem GcdTraceOn.env_noSkips_of {W : List Nat} {x xₑ : PhaseR × GcdCursor} {s : RunState}
    {tr : List RunStep}
    (h : GRunS.SeqOn A Ψ (PhaseR × GcdCursor) (GcdOwnE A Ψ (fun b => Q b ∧ b ≠ t) Q tid hf g)
      (GcdEnvE tid) Q (fun _ => False) tid hf W x s tr xₑ)
    (hd : DisciplineS Q (fun _ => False) hf W s) (hhf : 0 < hf t) (ht : g.target = some t)
    (h0 : 0 < rc₀) (hs : TempSafeRc rc₀) {L₀ : List InFlight} (hI : GcdUnshCut g t rc₀ L₀ x s)
    (log : List TempEv) :
    (∀ k, ∃ o, (RunStep.last s (tr.take k)).g.V.heap t = some o ∧ 0 < o.1.rc) ∧
    ∃ logR, GRunS.SeqOn A Ψ (PhaseR × GcdCursor × List TempEv)
        (GcdProvOwnE A Ψ (fun b => Q b ∧ b ≠ t) Q tid hf g t) (GcdProvEnvE tid) Q
        (fun _ => False) tid hf W (x.1, x.2, log) s tr (xₑ.1, xₑ.2, log ++ logR) ∧
      tempEvSkips t logR = [] := by
  induction h generalizing L₀ log with
  | done W x s =>
    obtain ⟨o, ho, hpos, -⟩ := hI.pos h0
    refine ⟨fun k => ⟨o, ?_⟩, [], ?_, rfl⟩
    · simp only [List.take_nil, RunStep.last]; exact ⟨ho, hpos⟩
    · rw [List.append_nil]; exact .done _ _ _
  | @own W x x₁ xₑ c p s s₁ tr step seqCheck seqWriter seqSlot _ ih =>
    obtain ⟨φ, cur⟩ := x
    obtain ⟨φ₁, cur₁⟩ := x₁
    obtain ⟨hI₁, hev⟩ := GcdOwnE.unshared_step step hI ht h0 hs
    have hd₁ := SeqR.own_disc step.1 hd (fun _ hb => hb.1) fun b hb hn => by
      have e : b = t := Classical.byContradiction fun e => hn ⟨hb, e⟩
      subst e; exact hhf
    obtain ⟨hk, logR, hp, hsk⟩ := ih hd₁ hI₁ (log ++ GcdStepEv g t s φ₁ cur cur₁)
    obtain ⟨o, ho, hpos, -⟩ := hI.pos h0
    refine ⟨fun k => ?_, GcdStepEv g t s φ₁ cur cur₁ ++ logR, ?_, ?_⟩
    · cases k with
      | zero => exact ⟨o, ho, hpos⟩
      | succ k => exact hk k
    · rw [← List.append_assoc]
      exact .own ⟨step, rfl⟩ seqCheck seqWriter seqSlot hp
    · simp only [tempEvSkips, List.flatMap_append] at hev hsk ⊢
      rw [hev, hsk]; rfl
  | @env W x x₁ xₑ c p s s₁ tr step frame _ ih =>
    obtain ⟨o, ho, hpos, -⟩ := hI.pos h0
    have hH := step.unshared_keep hhf ho hpos
    obtain ⟨o', ho', hrc⟩ := hI.count
    have hI₁ : GcdUnshCut g t rc₀ (s₁.g.L.filter fun e => decide (e.target = t)) x₁ s₁ := by
      obtain ⟨φ, cur⟩ := x
      obtain ⟨φ₁, cur₁⟩ := x₁
      obtain ⟨⟨hφ, -⟩, hc⟩ := id frame
      dsimp only at hφ hc
      subst hφ hc
      exact ⟨hI.word, hI.dy, hI.resvOnce, hI.phase, ⟨o', by rw [hH]; exact ho', hrc⟩, rfl⟩
    obtain ⟨hk, logR, hp, hsk⟩ := ih (hd.otherStepT step) hI₁ log
    refine ⟨fun k => ?_, logR, .env (φ₁ := (x₁.1, x₁.2, log)) step ⟨frame, rfl⟩ hp, hsk⟩
    cases k with
    | zero => exact ⟨o, ho, hpos⟩
    | succ k => exact hk k

/-- **The gcd call's sign from an unshared entry, among the other
threads' steps**: a `GcdTraceOn` trace at the lent reading
`Q₀ = fun b => Q b ∧ b ≠ t`, from a state of the discipline at no writer
of the call's where the caller holds a reference to `t` (`0 < hf t`) and
`t`'s count is positive and within `TempSafeRc`: at every cut `t` is
present at a positive count, and the log of its matched actions
(`GcdProv`) records no skip entry on `t`, so its sign (`DecSign`) has no
skipped retain or drop and no residue. The ledger is not claimed. -/
theorem GcdTraceOn.unshared_sign_env {r : Nat} {s₀ : RunState} {tr : List RunStep}
    {fin : List GcdFin} {word : List GcdAct}
    (hg : GcdTraceOn A Ψ (fun b => Q b ∧ b ≠ t) Q tid hf g r s₀ tr fin word)
    (hd : DisciplineS Q (fun _ => False) hf [] s₀) (hhf : 0 < hf t) (ht : g.target = some t)
    {o₀ : Obj} (ho₀ : s₀.g.V.heap t = some o₀) (hpos : 0 < o₀.1.rc)
    (hsafe : TempSafeRc o₀.1.rc) :
    (∀ k, ∃ o, (RunStep.last s₀ (tr.take k)).g.V.heap t = some o ∧ 0 < o.1.rc) ∧
    ∃ ro log, GcdProv A Ψ (fun b => Q b ∧ b ≠ t) Q tid hf g t s₀ tr word ro log ∧
      tempEvSkips t log = [] ∧ DecSign t s₀ tr log := by
  obtain ⟨he, hx, ro, hs, -⟩ := hg
  obtain ⟨hk, logR, hp, hsk⟩ :=
    GcdTraceOn.env_noSkips_of hs hd hhf ht hpos hsafe (GcdUnshCut.start he hx ho₀) []
  exact ⟨hk, ro, logR, hp, hsk, DecSign.of_noSkips hsk⟩

end Env

end LeanObjectModel
