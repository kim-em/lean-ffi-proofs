/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.GcdInv

/-!
# The gcd call's word facts

Not trusted (docs/TRUST.md, *Not trusted*): definitions that are proof
devices, and lemmas. A word expanding a completed skeleton
(`GcdExpands`) has the facts the cursor invariant reads from the rest
(`GcdWordOK`): its split retains and releases adjacent and its roles
the allowed ones, for any expansion of any events (`GcdEvsExp.splitOK`,
`GcdEvsExp.incRole`, `GcdEvsExp.decRole`); and, from the skeleton's
loop, the divisor's window balanced and nonnegative, the exit's slot 0
retained once, and the pairs' stage (`GcdExpands.wordOK`). The loop's
shape is read with each iteration's landings on its divisor, at most 66
(`gcdLoop_land`, `GcdExpands.shapeL`), and the shape alone follows
(`GcdLoopL.toW`, `GcdWordShapeL.toShape`).
-/

@[expose] public section

namespace LeanObjectModel

/-! ## Split adjacency -/

/-- The split retains and releases adjacent (a proof device): every
check directly followed by its landing on the same role, every landing
after its check. -/
def gcdSplitOK : List GcdAct → Bool
  | .inc r .check :: .inc r' .land :: l => r == r' && gcdSplitOK l
  | .dec r .relCheck :: .dec r' .relLand :: l => r == r' && gcdSplitOK l
  | .inc _ .check :: _ => false
  | .inc _ .land :: _ => false
  | .dec _ .relCheck :: _ => false
  | .dec _ .relLand :: _ => false
  | _ :: l => gcdSplitOK l
  | [] => true

/-- A split's half (a proof device). -/
def GcdAct.half : GcdAct → Bool
  | .inc _ .check | .inc _ .land | .dec _ .relCheck | .dec _ .relLand => true
  | _ => false

theorem gcdSplitOK_cons_of {a : GcdAct} {l : List GcdAct} (ha : a.half = false) :
    gcdSplitOK (a :: l) = gcdSplitOK l := by
  rcases a with ⟨r, k⟩ | ⟨r, k⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
    first | (cases k <;> simp_all [GcdAct.half, gcdSplitOK]) | simp [gcdSplitOK]

theorem gcdSplitOK_inc {r : GcdRole} {l : List GcdAct} :
    gcdSplitOK (.inc r .check :: .inc r .land :: l) = gcdSplitOK l := by simp [gcdSplitOK]

theorem gcdSplitOK_dec {r : GcdRole} {l : List GcdAct} :
    gcdSplitOK (.dec r .relCheck :: .dec r .relLand :: l) = gcdSplitOK l := by simp [gcdSplitOK]

/-- An event's expansion keeps split adjacency. -/
theorem GcdEvExp.splitOK {e : GcdEv} {acts : List GcdAct} (h : GcdEvExp e acts)
    (l : List GcdAct) : gcdSplitOK (acts ++ l) = gcdSplitOK l := by
  have ret : ∀ {r : GcdRole} {acts : List GcdAct}, GcdRetExp r acts →
      gcdSplitOK (acts ++ l) = gcdSplitOK l := fun h => by
    cases h <;> simp [gcdSplitOK]
  have drop : ∀ {r : GcdRole} {acts : List GcdAct}, GcdDropExp r acts →
      gcdSplitOK (acts ++ l) = gcdSplitOK l := fun h => by
    cases h <;> simp [gcdSplitOK]
  cases h <;> first | exact ret ‹_› | exact drop ‹_› | simp [gcdSplitOK]

/-- **An expansion of any events has its splits adjacent.** -/
theorem GcdEvsExp.splitOK {evs : List GcdEv} {word : List GcdAct} (h : GcdEvsExp evs word) :
    gcdSplitOK word = true := by
  induction h with
  | nil => rfl
  | cons he _ ih => rw [he.splitOK]; exact ih

/-- What split adjacency says at one position (a proof device). -/
def gcdSplitAt (l₁ : List GcdAct) (x : GcdAct) (l₂ : List GcdAct) : Prop :=
  match x with
  | .inc r .check => l₂.head? = some (.inc r .land)
  | .dec r .relCheck => l₂.head? = some (.dec r .relLand)
  | .inc r .land => l₁.getLast? = some (.inc r .check)
  | .dec r .relLand => l₁.getLast? = some (.dec r .relCheck)
  | _ => True

theorem gcdSplitOK_false_of_land {r : GcdRole} {l : List GcdAct} :
    gcdSplitOK (.inc r .land :: l) = false := by simp [gcdSplitOK]

theorem gcdSplitOK_false_of_relLand {r : GcdRole} {l : List GcdAct} :
    gcdSplitOK (.dec r .relLand :: l) = false := by simp [gcdSplitOK]

/-- **Split adjacency at every position.** -/
theorem gcdSplitOK.at : ∀ (l₁ : List GcdAct) {x : GcdAct} {l₂ : List GcdAct},
    gcdSplitOK (l₁ ++ x :: l₂) = true → gcdSplitAt l₁ x l₂
  | [], x, l₂, h => by
    rw [List.nil_append] at h
    rcases x with ⟨r, k⟩ | ⟨r, k⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
      (try cases k) <;> simp only [gcdSplitAt] <;>
      first
      | trivial
      | (simp [gcdSplitOK] at h)
      | (rcases l₂ with _ | ⟨b, l₃⟩
         · simp [gcdSplitOK] at h
         · rcases b with ⟨r₁, k₁⟩ | ⟨r₁, k₁⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
             (try cases k₁) <;> simp_all [gcdSplitOK])
  | [a], x, l₂, h => by
    simp only [List.cons_append, List.nil_append] at h
    by_cases ha : a.half
    · rcases a with ⟨r₀, k₀⟩ | ⟨r₀, k₀⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
        (try cases k₀) <;> simp [GcdAct.half] at ha <;>
        rcases x with ⟨r, k⟩ | ⟨r, k⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
        (try cases k) <;> simp_all [gcdSplitAt, gcdSplitOK]
    · rw [gcdSplitOK_cons_of (Bool.eq_false_iff.mpr ha)] at h
      have ih := gcdSplitOK.at [] (x := x) (l₂ := l₂) (by simpa using h)
      rcases x with ⟨r, k⟩ | ⟨r, k⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
        (try cases k) <;> simp_all [gcdSplitAt]
  | a :: b :: l₁, x, l₂, h => by
    have glast : ∀ (m : List GcdAct), m ≠ [] → ∀ c d : GcdAct,
        (c :: d :: m).getLast? = m.getLast? := fun m hm c d => by
      rw [List.getLast?_cons_cons]
      rcases m with _ | ⟨e, m⟩
      · exact absurd rfl hm
      · exact List.getLast?_cons_cons
    by_cases ha : a.half
    · rcases a with ⟨r₀, k₀⟩ | ⟨r₀, k₀⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
        (try cases k₀) <;> simp [GcdAct.half] at ha
      · -- check: `b` its landing
        rcases b with ⟨r₁, k₁⟩ | ⟨r₁, k₁⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
          (try cases k₁) <;> simp only [List.cons_append, gcdSplitOK] at h <;>
          (try simp at h)
        try simp only [Bool.and_eq_true, beq_iff_eq] at h
        have ih := gcdSplitOK.at l₁ h.2
        rcases l₁ with _ | ⟨c, l₁⟩
        · rcases x with ⟨r, k⟩ | ⟨r, k⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
            (try cases k) <;> simp_all [gcdSplitAt]
        · rcases x with ⟨r, k⟩ | ⟨r, k⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
            (try cases k) <;> simp only [gcdSplitAt] at ih ⊢ <;>
            first | trivial | exact ih | (rw [glast _ (List.cons_ne_nil c l₁)]; exact ih)
      · simp [gcdSplitOK] at h
      · rcases b with ⟨r₁, k₁⟩ | ⟨r₁, k₁⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
          (try cases k₁) <;> simp only [List.cons_append, gcdSplitOK] at h <;>
          (try simp at h)
        try simp only [Bool.and_eq_true, beq_iff_eq] at h
        have ih := gcdSplitOK.at l₁ h.2
        rcases l₁ with _ | ⟨c, l₁⟩
        · rcases x with ⟨r, k⟩ | ⟨r, k⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
            (try cases k) <;> simp_all [gcdSplitAt]
        · rcases x with ⟨r, k⟩ | ⟨r, k⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
            (try cases k) <;> simp only [gcdSplitAt] at ih ⊢ <;>
            first | trivial | exact ih | (rw [glast _ (List.cons_ne_nil c l₁)]; exact ih)
      · simp [gcdSplitOK] at h
    · rw [List.cons_append, gcdSplitOK_cons_of (Bool.eq_false_iff.mpr ha)] at h
      have ih := gcdSplitOK.at (b :: l₁) h
      rcases x with ⟨r, k⟩ | ⟨r, k⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
        (try cases k) <;> simp only [gcdSplitAt] at ih ⊢ <;>
        first | trivial | exact ih | (rw [List.getLast?_cons_cons]; exact ih)
  termination_by l₁ => l₁.length

/-! ## The allowed roles -/

/-- **An expansion of any events retains only the allowed roles.** -/
theorem GcdEvsExp.incRole {evs : List GcdEv} {word : List GcdAct} (h : GcdEvsExp evs word) :
    ∀ r k, .inc r k ∈ word → r = .refA ∨ r = .refB ∨ r = .divY ∨ r = .st0 := by
  induction h with
  | nil => intro r k hm; cases hm
  | cons he _ ih =>
    intro r k hm
    rcases List.mem_append.mp hm with hm | hm
    · cases he <;> (try rename_i hx; cases hx) <;> simp at hm <;>
        (try rcases hm with ⟨rfl, -⟩ | ⟨rfl, -⟩) <;> (try obtain ⟨rfl, -⟩ := hm) <;> simp
    · exact ih r k hm

/-- **An expansion of any events drops only the allowed roles.** -/
theorem GcdEvsExp.decRole {evs : List GcdEv} {word : List GcdAct} (h : GcdEvsExp evs word) :
    ∀ r k, .dec r k ∈ word → r = .divX ∨ r = .divY ∨ r = .quot ∨ r = .fin0 ∨ r = .resv := by
  induction h with
  | nil => intro r k hm; cases hm
  | cons he _ ih =>
    intro r k hm
    rcases List.mem_append.mp hm with hm | hm
    · cases he <;> (try rename_i hx; cases hx) <;> simp at hm <;>
        (try rcases hm with ⟨rfl, -⟩ | ⟨rfl, -⟩) <;> (try obtain ⟨rfl, -⟩ := hm) <;> simp
    · exact ih r k hm

/-! ## The divisor's weight -/

/-- An action list's divisor weight (a proof device). -/
def gcdW (l : List GcdAct) : Int := (l.map GcdAct.divW).sum

/-- A window's end (a proof device). -/
def GcdAct.delim : GcdAct → Bool
  | .readopt | .retireFinal => true
  | _ => false

theorem gcdW_append (l₁ l₂ : List GcdAct) : gcdW (l₁ ++ l₂) = gcdW l₁ + gcdW l₂ := by
  simp [gcdW]

theorem gcdW_cons (a : GcdAct) (l : List GcdAct) : gcdW (a :: l) = a.divW + gcdW l := by
  simp [gcdW]

theorem gcdWin_cons_of {a : GcdAct} (ha : a.delim = false) (l : List GcdAct) :
    gcdWin (a :: l) = a :: gcdWin l := by
  rcases a with ⟨r, k⟩ | ⟨r, k⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
    simp_all [gcdWin, GcdAct.delim]

theorem gcdDY_cons_of {a : GcdAct} (ha : a.delim = false) (l : List GcdAct) :
    gcdDY (a :: l) = -a.divW + gcdDY l := by
  simp only [gcdDY, gcdWin_cons_of ha, List.map_cons, List.sum_cons]; omega

theorem gcdDY_append_of {l₁ : List GcdAct} (h : ∀ a ∈ l₁, a.delim = false) (l₂ : List GcdAct) :
    gcdDY (l₁ ++ l₂) = -gcdW l₁ + gcdDY l₂ := by
  induction l₁ with
  | nil => simp [gcdW]
  | cons a l₁ ih =>
    rw [List.cons_append, gcdDY_cons_of (h a List.mem_cons_self),
      ih (fun b hb => h b (List.mem_cons_of_mem a hb)), gcdW_cons]
    omega

theorem gcdDY_delim {a : GcdAct} (ha : a.delim = true) (l : List GcdAct) : gcdDY (a :: l) = 0 := by
  rcases a with ⟨r, k⟩ | ⟨r, k⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
    simp_all [gcdDY, gcdWin, GcdAct.delim]

/-- Every suffix weighs at most `c` (a proof device). -/
def gcdSufN (c : Int) (l : List GcdAct) : Prop := ∀ l₁ l₂, l = l₁ ++ l₂ → gcdW l₂ ≤ c

theorem gcdSufN.append {c : Int} {a b : List GcdAct} (hb : gcdSufN c b)
    (ha : gcdSufN (c - gcdW b) a) : gcdSufN c (a ++ b) := by
  intro l₁ l₂ he
  rcases List.append_eq_append_iff.mp he.symm with ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
  · have := ha l₁ a' h1
    rw [h2, gcdW_append]; omega
  · exact hb c' l₂ h2

theorem gcdSufN_nil {c : Int} : gcdSufN c [] ↔ 0 ≤ c := by
  constructor
  · intro h; simpa [gcdW] using h [] [] rfl
  · intro hc l₁ l₂ he
    rcases List.append_eq_nil_iff.mp he.symm with ⟨-, h2⟩
    subst h2; simpa [gcdW] using hc

theorem gcdSufN_cons {c : Int} {a : GcdAct} {l : List GcdAct} :
    gcdSufN c (a :: l) ↔ gcdW (a :: l) ≤ c ∧ gcdSufN c l := by
  constructor
  · intro h
    exact ⟨h [] _ rfl, fun l₁ l₂ he => h (a :: l₁) l₂ (by rw [he]; rfl)⟩
  · rintro ⟨h1, h2⟩ l₁ l₂ he
    rcases l₁ with _ | ⟨b, l₁⟩
    · rw [List.nil_append] at he; rw [← he]; exact h1
    · simp only [List.cons_append, List.cons.injEq] at he
      exact h2 l₁ l₂ he.2

theorem gcdSufN.mono {c c' : Int} {l : List GcdAct} (h : gcdSufN c l) (hc : c ≤ c') :
    gcdSufN c' l := fun l₁ l₂ he => Int.le_trans (h l₁ l₂ he) hc

theorem gcdW_quiet {l : List GcdAct} (h : ∀ a ∈ l, a.divW = 0) : gcdW l = 0 := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [gcdW_cons, h b List.mem_cons_self, ih (fun a ha => h a (List.mem_cons_of_mem b ha))]; rfl

/-- A quiet list: no divisor weight anywhere. -/
theorem gcdSufN.quiet {l : List GcdAct} (h : ∀ a ∈ l, a.divW = 0) {c : Int} (hc : 0 ≤ c) :
    gcdSufN c l := by
  intro l₁ l₂ he
  rw [gcdW_quiet (fun a ha => h a (by rw [he]; exact List.mem_append_right _ ha))]; exact hc

/-- A divisor retain's expansion: weight one, every suffix at most one. -/
theorem GcdRetExp.divY_w {acts : List GcdAct} (h : GcdRetExp .divY acts) :
    gcdW acts = 1 ∧ gcdSufN 1 acts ∧ ∀ a ∈ acts, a.delim = false := by
  cases h <;> simp [gcdW, GcdAct.divW, GcdAct.delim, gcdSufN_cons, gcdSufN_nil]

/-- A divisor drop's expansion: weight minus one, every suffix at most zero. -/
theorem GcdDropExp.divY_w {acts : List GcdAct} (h : GcdDropExp .divY acts) :
    gcdW acts = -1 ∧ gcdSufN 0 acts ∧ ∀ a ∈ acts, a.delim = false := by
  cases h <;> simp [gcdW, GcdAct.divW, GcdAct.delim, gcdSufN_cons, gcdSufN_nil]

/-! ## The word's shape -/

/-- An action the pair stage and the windows ignore (a proof device): no
window end, no landing retain of slot 0, no pair made or ended. -/
def GcdAct.plain (a : GcdAct) : Bool :=
  !a.delim && !a.st0Land && !a.stMade && !a.resMade && !a.stEnds && !a.resEnds

/-- A plain action of no divisor weight (a proof device). -/
def GcdAct.calm (a : GcdAct) : Bool := a.plain && a.divW == 0

/-- An action a position-wise word fact speaks of (a proof device). -/
def GcdAct.trig (a : GcdAct) : Bool := a.stEnds || a.delim || a.stMade || a.resMade

theorem GcdAct.trig_of_plain {a : GcdAct} (h : a.plain = true) : a.trig = false := by
  rcases a with ⟨r, k⟩ | ⟨r, k⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
    (try cases r) <;> (try cases k) <;> simp_all [GcdAct.plain, GcdAct.trig, GcdAct.delim,
      GcdAct.st0Land, GcdAct.stMade, GcdAct.resMade, GcdAct.stEnds, GcdAct.resEnds]

/-- **A loop iteration's actions** (a proof device): the state retired
and freed, the divisor retained, the division's own actions (plain, of
weight minus one, every suffix at most zero), its result published, then
retired, its quotient dropped and slot 0 written. -/
def GcdSegOK (seg : List GcdAct) : Prop :=
  ∃ r d pub q, seg = .retireState :: .freeState :: (r ++ d ++ pub ++ .retireRes :: q ++ [.initSlot0]) ∧
    GcdRetExp .divY r ∧ (∀ a ∈ d, a.plain = true) ∧ gcdW d = -1 ∧ gcdSufN 0 d ∧
    (pub = [.bindRes] ∨ pub = [.adoptLtZero, .adoptResMoved]) ∧ GcdDropExp .quot q

/-- **The loop's actions** (a proof device): iterations, each re-adopting
the pair, then the exit: slot 0 retained, the final pair retired, and
calm actions. -/
inductive GcdLoopW : List GcdAct → Prop
  | exit {r tail : List GcdAct} : GcdRetExp .st0 r → (∀ a ∈ tail, a.calm = true) →
      GcdLoopW (r ++ .retireFinal :: tail)
  | iter {seg rest : List GcdAct} : GcdSegOK seg → GcdLoopW rest → GcdLoopW (seg ++ .readopt :: rest)

/-- **The word's shape** (a proof device): empty (both operands scalar),
or calm actions, the state adopted, and the loop. -/
def GcdWordShape (w : List GcdAct) : Prop :=
  w = [] ∨ ∃ e l, w = e ++ .adoptState :: l ∧ (∀ a ∈ e, a.calm = true) ∧ GcdLoopW l

/-! ## Facts at every suffix -/

/-- A fact of every suffix (a proof device). -/
def gcdSuf (P : List GcdAct → Prop) (l : List GcdAct) : Prop := ∀ l₁ l₂, l = l₁ ++ l₂ → P l₂

theorem gcdSuf_cons {P : List GcdAct → Prop} {x : GcdAct} {l : List GcdAct} :
    gcdSuf P (x :: l) ↔ P (x :: l) ∧ gcdSuf P l := by
  constructor
  · intro h; exact ⟨h [] _ rfl, fun l₁ l₂ he => h (x :: l₁) l₂ (by rw [he]; rfl)⟩
  · rintro ⟨h1, h2⟩ l₁ l₂ he
    rcases l₁ with _ | ⟨b, l₁⟩
    · rw [List.nil_append] at he; rw [← he]; exact h1
    · simp only [List.cons_append, List.cons.injEq] at he
      exact h2 l₁ l₂ he.2

theorem gcdSuf_append {P : List GcdAct → Prop} {a b : List GcdAct} (hb : gcdSuf P b)
    (ha : ∀ l₁ a', a = l₁ ++ a' → P (a' ++ b)) : gcdSuf P (a ++ b) := by
  intro l₁ l₂ he
  rcases List.append_eq_append_iff.mp he.symm with ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
  · rw [h2]; exact ha l₁ a' h1
  · exact hb c' l₂ h2

theorem gcdSuf_append_head {P : List GcdAct → Prop} (hP : ∀ x m, x.trig = false → P (x :: m))
    {a b : List GcdAct} (hb : gcdSuf P b) (ha : ∀ x ∈ a, x.trig = false) : gcdSuf P (a ++ b) := by
  induction a with
  | nil => exact hb
  | cons x a ih =>
    rw [List.cons_append, gcdSuf_cons]
    exact ⟨hP x _ (ha x List.mem_cons_self), ih (fun y hy => ha y (List.mem_cons_of_mem x hy))⟩

/-- The word's position-wise facts at one suffix (a proof device): at a
state's retirement the window after it balanced, after the final
retirement no divisor weight, after a pair made the pair stage. -/
def gcdPHead (m : List GcdAct) : Prop :=
  (∀ m', m = .retireState :: m' → gcdDY m' = 0) ∧
  (∀ m', m = .retireFinal :: m' → ∀ act ∈ m', act.divW = 0) ∧
  (∀ act m', m = act :: m' → act.stMade = true → gcdFirst GcdAct.stEnds GcdAct.resMade m') ∧
  (∀ act m', m = act :: m' → act.resMade = true → gcdFirst GcdAct.resEnds GcdAct.stMade m')

theorem gcdPHead_of_trig {x : GcdAct} {m : List GcdAct} (hx : x.trig = false) :
    gcdPHead (x :: m) := by
  have h1 : x ≠ .retireState := by rintro rfl; simp [GcdAct.trig, GcdAct.stEnds] at hx
  have h2 : x ≠ .retireFinal := by rintro rfl; simp [GcdAct.trig, GcdAct.stEnds] at hx
  have hx' := hx
  simp only [GcdAct.trig, Bool.or_eq_false_iff] at hx'
  have h3 : x.stMade = false := hx'.1.2
  have h4 : x.resMade = false := hx'.2
  refine ⟨fun m' he => ?_, fun m' he => ?_, fun act m' he hs => ?_, fun act m' he hs => ?_⟩
  · cases he; exact absurd rfl h1
  · cases he; exact absurd rfl h2
  · cases he; rw [h3] at hs; cases hs
  · cases he; rw [h4] at hs; cases hs

theorem gcdPHead_nil : gcdSuf gcdPHead [] := by
  intro l₁ l₂ he
  rcases List.append_eq_nil_iff.mp he.symm with ⟨-, rfl⟩
  exact ⟨nofun, nofun, nofun, nofun⟩

theorem gcdSuf_head_trig {a : List GcdAct} (ha : ∀ x ∈ a, x.trig = false) : gcdSuf gcdPHead a := by
  simpa using gcdSuf_append_head (fun x m hx => gcdPHead_of_trig (m := m) hx) gcdPHead_nil ha

theorem GcdRetExp.trig {r : GcdRole} {acts : List GcdAct} (h : GcdRetExp r acts) :
    ∀ x ∈ acts, x.trig = false := by
  cases h <;> simp [GcdAct.trig, GcdAct.stEnds, GcdAct.delim, GcdAct.stMade, GcdAct.resMade]

theorem GcdDropExp.trig {r : GcdRole} {acts : List GcdAct} (h : GcdDropExp r acts) :
    ∀ x ∈ acts, x.trig = false := by
  cases h <;> simp [GcdAct.trig, GcdAct.stEnds, GcdAct.delim, GcdAct.stMade, GcdAct.resMade]

theorem GcdLoopW.first {l : List GcdAct} (h : GcdLoopW l) :
    gcdFirst GcdAct.stEnds GcdAct.resMade l := by
  cases h with
  | exit hr _ =>
    cases hr <;> simp [gcdFirst, GcdAct.stEnds, GcdAct.resMade]
  | iter hs _ =>
    obtain ⟨r, d, pub, q, rfl, -⟩ := hs
    simp [gcdFirst, GcdAct.stEnds]

theorem GcdSegOK.noDelim {seg : List GcdAct} (h : GcdSegOK seg) :
    (∀ a ∈ seg, a.delim = false) ∧ gcdW seg = 0 ∧ gcdSufN 0 seg ∧
      ∀ rest, gcdDY (seg.tail ++ .readopt :: rest) = 0 := by
  obtain ⟨r, d, pub, q, rfl, hr, hd, hdw, hds, hpub, hq⟩ := h
  have hrw := hr.divY_w
  have hdd : ∀ a ∈ d, a.delim = false := fun a ha => by
    have := hd a ha; simp only [GcdAct.plain, Bool.and_eq_true, Bool.not_eq_true'] at this
    exact this.1.1.1.1.1
  have hpq : (∀ a ∈ pub ++ .retireRes :: q ++ [.initSlot0], a.delim = false ∧ a.divW = 0) := by
    rcases hpub with rfl | rfl <;> cases hq <;> simp [GcdAct.delim, GcdAct.divW]
  have hpw : gcdW (pub ++ .retireRes :: q ++ [.initSlot0]) = 0 :=
    gcdW_quiet fun a ha => (hpq a ha).2
  have hall : ∀ a ∈ GcdAct.freeState :: (r ++ d ++ pub ++ .retireRes :: q ++ [.initSlot0]),
      a.delim = false := by
    have e : r ++ d ++ pub ++ .retireRes :: q ++ [.initSlot0] =
        r ++ (d ++ (pub ++ .retireRes :: q ++ [.initSlot0])) := by simp
    intro a ha
    rw [e] at ha
    rcases List.mem_cons.mp ha with rfl | ha
    · rfl
    rcases List.mem_append.mp ha with ha | ha
    · exact hrw.2.2 a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact hdd a ha
    · exact (hpq a ha).1
  have hw : gcdW (GcdAct.freeState :: (r ++ d ++ pub ++ .retireRes :: q ++ [.initSlot0])) = 0 := by
    have e : r ++ d ++ pub ++ .retireRes :: q ++ [.initSlot0] =
        r ++ (d ++ (pub ++ .retireRes :: q ++ [.initSlot0])) := by simp
    rw [gcdW_cons, e, gcdW_append, gcdW_append, hpw, hrw.1, hdw]; rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · rfl
    · exact hall a ha
  · rw [gcdW_cons, hw]; rfl
  · have e : GcdAct.retireState :: GcdAct.freeState :: (r ++ d ++ pub ++ .retireRes :: q ++ [.initSlot0]) =
        [.retireState, .freeState] ++ (r ++ (d ++ (pub ++ .retireRes :: q ++ [.initSlot0]))) := by simp
    rw [e]
    have hps : gcdSufN 0 (pub ++ .retireRes :: q ++ [.initSlot0]) :=
      gcdSufN.quiet (fun a ha => (hpq a ha).2) (Int.le_refl 0)
    refine gcdSufN.append (gcdSufN.append (gcdSufN.append hps (by rw [hpw]; simpa using hds)) ?_) ?_
    · rw [gcdW_append, hpw, hdw]; simpa using hrw.2.1
    · refine gcdSufN.quiet (by simp [GcdAct.divW]) ?_
      rw [gcdW_append, gcdW_append, hpw, hdw, hrw.1]; decide
  · intro rest; rw [List.tail_cons, gcdDY_append_of hall, gcdDY_delim rfl, hw]; rfl

/-- **The loop's position-wise facts.** -/
theorem GcdLoopW.head {l : List GcdAct} (h : GcdLoopW l) : gcdSuf gcdPHead l := by
  induction h with
  | exit hr ht =>
    refine gcdSuf_append_head (fun x m hx => gcdPHead_of_trig hx) ?_ hr.trig
    rw [gcdSuf_cons]
    refine ⟨⟨fun m' he => by simp at he, fun m' he act ha => ?_, fun act m' he hs => ?_,
      fun act m' he hs => ?_⟩, gcdSuf_head_trig fun x hx => GcdAct.trig_of_plain ?_⟩
    · cases he
      have := ht act ha; simp only [GcdAct.calm, Bool.and_eq_true, beq_iff_eq] at this
      exact this.2
    · cases he; cases hs
    · cases he; cases hs
    · have := ht x hx; simp only [GcdAct.calm, Bool.and_eq_true] at this; exact this.1
  | @iter seg rest hs hrest ih =>
    have hseg := hs
    obtain ⟨r, d, pub, q, rfl, hr, hd, -, -, hpub, hq⟩ := hs
    have hrd : gcdSuf gcdPHead (GcdAct.readopt :: rest) := by
      rw [gcdSuf_cons]
      refine ⟨⟨fun m' he => by simp at he, fun m' he => by simp at he, fun act m' he _ => ?_,
        fun act m' he hs => ?_⟩, ih⟩
      · cases he; exact hrest.first
      · cases he; cases hs
    have e : (GcdAct.retireState :: GcdAct.freeState :: (r ++ d ++ pub ++ .retireRes :: q ++
        [.initSlot0])) ++ GcdAct.readopt :: rest = GcdAct.retireState :: GcdAct.freeState ::
        (r ++ (d ++ (pub ++ (GcdAct.retireRes :: (q ++ GcdAct.initSlot0 :: GcdAct.readopt :: rest))))) := by
      simp
    rw [e, gcdSuf_cons]
    refine ⟨⟨fun m' he => ?_, fun m' he => by simp at he, fun act m' he hs => ?_,
      fun act m' he hs => ?_⟩, ?_⟩
    · cases he
      have := hseg.noDelim.2.2.2 rest
      simpa using this
    · cases he; cases hs
    · cases he; cases hs
    rw [gcdSuf_cons]
    refine ⟨gcdPHead_of_trig rfl, gcdSuf_append_head (fun x m hx => gcdPHead_of_trig hx) ?_ hr.trig⟩
    refine gcdSuf_append_head (fun x m hx => gcdPHead_of_trig hx) ?_
      (fun x hx => GcdAct.trig_of_plain (hd x hx))
    have hq' : gcdSuf gcdPHead (GcdAct.retireRes :: (q ++ GcdAct.initSlot0 :: GcdAct.readopt :: rest)) := by
      rw [gcdSuf_cons]
      refine ⟨gcdPHead_of_trig rfl, gcdSuf_append_head (fun x m hx => gcdPHead_of_trig hx) ?_ hq.trig⟩
      rw [gcdSuf_cons]; exact ⟨gcdPHead_of_trig rfl, hrd⟩
    have hres : ∀ m', gcdFirst GcdAct.resEnds GcdAct.stMade (GcdAct.retireRes :: m') :=
      fun m' => Or.inl rfl
    rcases hpub with rfl | rfl
    · rw [List.singleton_append, gcdSuf_cons]
      refine ⟨⟨fun m' he => by simp at he, fun m' he => by simp at he, fun act m' he hs => ?_,
        fun act m' he _ => ?_⟩, hq'⟩
      · cases he; cases hs
      · cases he; exact hres _
    · rw [List.cons_append, gcdSuf_cons, List.singleton_append, gcdSuf_cons]
      refine ⟨gcdPHead_of_trig rfl, ⟨fun m' he => by simp at he, fun m' he => by simp at he,
        fun act m' he hs => ?_, fun act m' he _ => ?_⟩, hq'⟩
      · cases he; cases hs
      · cases he; exact hres _

theorem GcdSegOK.noSt0 {seg : List GcdAct} (h : GcdSegOK seg) : ∀ a ∈ seg, a.st0Land = false := by
  obtain ⟨r, d, pub, q, rfl, hr, hd, -, -, hpub, hq⟩ := h
  have e : GcdAct.retireState :: GcdAct.freeState :: (r ++ d ++ pub ++ .retireRes :: q ++ [.initSlot0]) =
      [.retireState, .freeState] ++ (r ++ (d ++ (pub ++ .retireRes :: q ++ [.initSlot0]))) := by simp
  have hp : ∀ a ∈ pub ++ .retireRes :: q ++ [.initSlot0], a.st0Land = false := by
    rcases hpub with rfl | rfl <;> cases hq <;> simp [GcdAct.st0Land]
  rw [e]
  intro a ha
  rcases List.mem_append.mp ha with ha | ha
  · simp at ha; rcases ha with rfl | rfl <;> rfl
  rcases List.mem_append.mp ha with ha | ha
  · cases hr <;> simp at ha <;> (try rcases ha with rfl | rfl) <;> (try subst ha) <;> rfl
  rcases List.mem_append.mp ha with ha | ha
  · have := hd a ha; simp only [GcdAct.plain, Bool.and_eq_true, Bool.not_eq_true'] at this
    exact this.1.1.1.1.2
  · exact hp a ha

theorem gcdDY_quiet {l : List GcdAct} (h : ∀ a ∈ l, a.delim = false ∧ a.divW = 0) : gcdDY l = 0 := by
  have := gcdDY_append_of (fun a ha => (h a ha).1) []
  rw [List.append_nil, gcdW_quiet (fun a ha => (h a ha).2)] at this
  rw [this]; rfl

/-- **The loop's windows nonnegative.** -/
theorem GcdLoopW.winNeg {l : List GcdAct} (h : GcdLoopW l) : gcdSuf (fun m => 0 ≤ gcdDY m) l := by
  induction h with
  | @exit r tail hr ht =>
    have hcalm : ∀ a ∈ tail, a.delim = false ∧ a.divW = 0 := fun a ha => by
      have := ht a ha
      simp only [GcdAct.calm, GcdAct.plain, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at this
      exact ⟨this.1.1.1.1.1.1, this.2⟩
    refine gcdSuf_append ?_ fun l₁ a' he => ?_
    · rw [gcdSuf_cons]
      refine ⟨by rw [gcdDY_delim rfl]; exact Int.le_refl 0, fun l₁ l₂ he => ?_⟩
      show 0 ≤ gcdDY l₂
      rw [gcdDY_quiet (fun a ha => hcalm a (by rw [he]; exact List.mem_append_right _ ha))]
      exact Int.le_refl 0
    · have hr' : ∀ a ∈ a', a.delim = false ∧ a.divW = 0 := fun a ha => by
        have hm : a ∈ r := by rw [he]; exact List.mem_append_right _ ha
        cases hr <;> simp at hm <;> (try rcases hm with rfl | rfl) <;> (try subst hm) <;>
          simp [GcdAct.delim, GcdAct.divW]
      rw [gcdDY_append_of (fun a ha => (hr' a ha).1), gcdW_quiet (fun a ha => (hr' a ha).2),
        gcdDY_delim rfl]
      exact Int.le_refl _
  | @iter seg rest hs _ ih =>
    obtain ⟨hdl, -, hsn, -⟩ := hs.noDelim
    refine gcdSuf_append ?_ fun l₁ a' he => ?_
    · rw [gcdSuf_cons]
      exact ⟨by rw [gcdDY_delim rfl]; exact Int.le_refl 0, ih⟩
    · rw [gcdDY_append_of (fun a ha => hdl a (by rw [he]; exact List.mem_append_right _ ha)),
        gcdDY_delim rfl]
      have := hsn l₁ a' he
      omega

/-- **The exit's slot 0 retained once.** -/
theorem GcdLoopW.st0 {l : List GcdAct} (h : GcdLoopW l) : (l.filter GcdAct.st0Land).length ≤ 1 := by
  induction h with
  | @exit r tail hr ht =>
    have : tail.filter GcdAct.st0Land = [] := List.filter_eq_nil_iff.mpr fun a ha => by
      have := ht a ha
      simp only [GcdAct.calm, GcdAct.plain, Bool.and_eq_true, Bool.not_eq_true'] at this
      simp [this.1.1.1.1.1.2]
    rw [List.filter_append, List.filter_cons, this]
    cases hr <;> simp [GcdAct.st0Land, List.filter_cons]
  | @iter seg rest hs _ ih =>
    have : seg.filter GcdAct.st0Land = [] := List.filter_eq_nil_iff.mpr fun a ha => by
      simp [hs.noSt0 a ha]
    rw [List.filter_append, List.filter_cons, this]
    simpa [GcdAct.st0Land] using ih

/-- **A word of the shape has the position-wise facts.** -/
theorem GcdWordShape.facts {w : List GcdAct} (h : GcdWordShape w) :
    gcdSuf gcdPHead w ∧ gcdSuf (fun m => 0 ≤ gcdDY m) w ∧ (w.filter GcdAct.st0Land).length ≤ 1 := by
  rcases h with rfl | ⟨e, l, rfl, he, hl⟩
  · refine ⟨gcdPHead_nil, fun l₁ l₂ h => ?_, by simp⟩
    rcases List.append_eq_nil_iff.mp h.symm with ⟨-, rfl⟩
    exact Int.le_refl _
  have hcalm : ∀ a ∈ e, a.delim = false ∧ a.divW = 0 ∧ a.st0Land = false ∧ a.trig = false :=
    fun a ha => by
      have h1 := he a ha
      have h2 := GcdAct.trig_of_plain (by simp only [GcdAct.calm, Bool.and_eq_true] at h1; exact h1.1)
      simp only [GcdAct.calm, GcdAct.plain, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h1
      exact ⟨h1.1.1.1.1.1.1, h1.2, h1.1.1.1.1.1.2, h2⟩
  refine ⟨?_, ?_, ?_⟩
  · refine gcdSuf_append_head (fun x m hx => gcdPHead_of_trig hx) ?_ (fun a ha => (hcalm a ha).2.2.2)
    rw [gcdSuf_cons]
    refine ⟨⟨fun m' h => by simp at h, fun m' h => by simp at h, fun act m' h _ => ?_,
      fun act m' h hs => ?_⟩, hl.head⟩
    · cases h; exact hl.first
    · cases h; cases hs
  · have e' : e ++ GcdAct.adoptState :: l = (e ++ [.adoptState]) ++ l := by simp
    rw [e']
    refine gcdSuf_append hl.winNeg fun l₁ a' h => ?_
    have hq : ∀ a ∈ a', a.delim = false ∧ a.divW = 0 := fun a ha => by
      have hm : a ∈ e ++ [.adoptState] := by rw [h]; exact List.mem_append_right _ ha
      rcases List.mem_append.mp hm with hm | hm
      · exact ⟨(hcalm a hm).1, (hcalm a hm).2.1⟩
      · simp at hm; subst hm; exact ⟨rfl, rfl⟩
    rw [gcdDY_append_of (fun a ha => (hq a ha).1), gcdW_quiet (fun a ha => (hq a ha).2)]
    simpa using hl.winNeg [] l rfl
  · have : e.filter GcdAct.st0Land = [] := List.filter_eq_nil_iff.mpr fun a ha => by
      simp [(hcalm a ha).2.2.1]
    rw [List.filter_append, List.filter_cons, this]
    simpa [GcdAct.st0Land] using hl.st0

/-- **An expanded word of the shape has the word's facts.** -/
theorem GcdWordOK.of_shape {evs : List GcdEv} {w : List GcdAct} (hx : GcdEvsExp evs w)
    (h : GcdWordShape w) : GcdWordOK w := by
  obtain ⟨hh, hw, hs⟩ := h.facts
  have hsp := hx.splitOK
  refine ⟨fun l₁ r l₂ he => ?_, fun l₁ r l₂ he => ?_, fun l₁ b r l₂ he => ?_,
    fun l₁ b r l₂ he => ?_, fun l₁ l₂ he => (hh l₁ _ he).1 l₂ rfl,
    fun l₁ l₂ he => (hh l₁ _ he).2.1 l₂ rfl, fun l₁ l₂ he => hw l₁ l₂ he, hs, hx.incRole,
    hx.decRole, fun l₁ act l₂ he => (hh l₁ _ he).2.2.1 act l₂ rfl,
    fun l₁ act l₂ he => (hh l₁ _ he).2.2.2 act l₂ rfl⟩
  · rw [he] at hsp; exact gcdSplitOK.at l₁ hsp
  · rw [he] at hsp; exact gcdSplitOK.at l₁ hsp
  · rw [he, show l₁ ++ b :: GcdAct.inc r .land :: l₂ = (l₁ ++ [b]) ++ GcdAct.inc r .land :: l₂ by simp]
      at hsp
    have := gcdSplitOK.at (l₁ ++ [b]) hsp
    simpa [gcdSplitAt] using this
  · rw [he, show l₁ ++ b :: GcdAct.dec r .relLand :: l₂ = (l₁ ++ [b]) ++ GcdAct.dec r .relLand :: l₂ by
      simp] at hsp
    have := gcdSplitOK.at (l₁ ++ [b]) hsp
    simpa [gcdSplitAt] using this

/-! ## From the skeleton to the shape -/

theorem GcdEvsExp.cons_inv {e : GcdEv} {es : List GcdEv} {w : List GcdAct} (h : GcdEvsExp (e :: es) w) :
    ∃ a r, w = a ++ r ∧ GcdEvExp e a ∧ GcdEvsExp es r := by
  cases h; exact ⟨_, _, rfl, ‹_›, ‹_›⟩

theorem GcdEvsExp.append_inv : ∀ {e₁ e₂ : List GcdEv} {w : List GcdAct}, GcdEvsExp (e₁ ++ e₂) w →
    ∃ w₁ w₂, w = w₁ ++ w₂ ∧ GcdEvsExp e₁ w₁ ∧ GcdEvsExp e₂ w₂
  | [], _, w, h => ⟨[], w, rfl, .nil, h⟩
  | e :: e₁, e₂, w, h => by
    obtain ⟨a, r, rfl, ha, hr⟩ := GcdEvsExp.cons_inv h
    obtain ⟨w₁, w₂, rfl, h₁, h₂⟩ := GcdEvsExp.append_inv hr
    exact ⟨a ++ w₁, w₂, by simp, .cons ha h₁, h₂⟩

/-- A division's own actions (a proof device): plain, of weight minus
one, every suffix at most zero, then its result published. -/
def GcdDivActs (w : List GcdAct) : Prop :=
  ∃ d pub, w = d ++ pub ∧ (∀ a ∈ d, a.plain = true) ∧ gcdW d = -1 ∧ gcdSufN 0 d ∧
    (pub = [.bindRes] ∨ pub = [.adoptLtZero, .adoptResMoved])

/-- Plain actions of no divisor weight before a division's actions. -/
theorem GcdDivActs.quiet_pre {p w : List GcdAct} (hp : ∀ a ∈ p, a.plain = true ∧ a.divW = 0)
    (hw : GcdDivActs w) : GcdDivActs (p ++ w) := by
  obtain ⟨d, pub, rfl, hd, hdw, hds, hpub⟩ := hw
  refine ⟨p ++ d, pub, by simp, fun a ha => ?_, ?_, ?_, hpub⟩
  · rcases List.mem_append.mp ha with ha | ha
    · exact (hp a ha).1
    · exact hd a ha
  · rw [gcdW_append, gcdW_quiet (fun a ha => (hp a ha).2), hdw]; rfl
  · exact gcdSufN.append hds (gcdSufN.quiet (fun a ha => (hp a ha).2) (by rw [hdw]; decide))

/-- Plain actions of weight zero, every suffix at most one, before a
division's actions. -/
theorem GcdDivActs.pre {p w : List GcdAct} (hp : ∀ a ∈ p, a.plain = true) (hpw : gcdW p = 0)
    (hps : gcdSufN 1 p) (hw : GcdDivActs w) : GcdDivActs (p ++ w) := by
  obtain ⟨d, pub, rfl, hd, hdw, hds, hpub⟩ := hw
  refine ⟨p ++ d, pub, by simp, fun a ha => ?_, ?_, ?_, hpub⟩
  · rcases List.mem_append.mp ha with ha | ha
    · exact hp a ha
    · exact hd a ha
  · rw [gcdW_append, hpw, hdw]; rfl
  · exact gcdSufN.append hds (by rw [hdw]; simpa using hps)

theorem GcdRetExp.divY_plain {acts : List GcdAct} (h : GcdRetExp .divY acts) :
    ∀ a ∈ acts, a.plain = true := by
  cases h <;> simp [GcdAct.plain, GcdAct.delim, GcdAct.st0Land, GcdAct.stMade, GcdAct.resMade,
    GcdAct.stEnds, GcdAct.resEnds]

theorem GcdDropExp.plain_quiet {r : GcdRole} (hr : r ≠ .divY) {acts : List GcdAct}
    (h : GcdDropExp r acts) : ∀ a ∈ acts, a.plain = true ∧ a.divW = 0 := by
  cases r <;> (try exact absurd rfl hr) <;> cases h <;>
    simp [GcdAct.plain, GcdAct.delim, GcdAct.st0Land, GcdAct.stMade, GcdAct.resMade,
      GcdAct.stEnds, GcdAct.resEnds, GcdAct.divW]

theorem GcdRetExp.plain_quiet {r : GcdRole} (hr : r ≠ .divY) (hs : r ≠ .st0) {acts : List GcdAct}
    (h : GcdRetExp r acts) : ∀ a ∈ acts, a.plain = true ∧ a.divW = 0 := by
  cases r <;> (try exact absurd rfl hr) <;> (try exact absurd rfl hs) <;> cases h <;>
    simp [GcdAct.plain, GcdAct.delim, GcdAct.st0Land, GcdAct.stMade, GcdAct.resMade,
      GcdAct.stEnds, GcdAct.resEnds, GcdAct.divW]

theorem GcdDropExp.divY_plain {acts : List GcdAct} (h : GcdDropExp .divY acts) :
    ∀ a ∈ acts, a.plain = true := by
  cases h <;> simp [GcdAct.plain, GcdAct.delim, GcdAct.st0Land, GcdAct.stMade, GcdAct.resMade,
    GcdAct.stEnds, GcdAct.resEnds]

/-- A divisor drop, plain actions of no weight, then a scratch result. -/
theorem GcdDivActs.of_drops {y x : List GcdAct} (hy : GcdDropExp .divY y)
    (hx : ∀ a ∈ x, a.plain = true ∧ a.divW = 0) (yFirst : Bool) :
    GcdDivActs ((if yFirst then y ++ x else x ++ y) ++ [.bindRes]) := by
  have hyw := hy.divY_w
  refine ⟨if yFirst then y ++ x else x ++ y, [.bindRes], rfl, fun a ha => ?_, ?_, ?_, .inl rfl⟩
  · cases yFirst <;> simp only [Bool.false_eq_true, ↓reduceIte, List.mem_append] at ha <;>
      rcases ha with ha | ha <;> first | exact (hx a ha).1 | exact hy.divY_plain a ha
  · cases yFirst <;> simp only [Bool.false_eq_true, ↓reduceIte, gcdW_append,
      gcdW_quiet (fun a ha => (hx a ha).2), hyw.1] <;> rfl
  · cases yFirst <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact gcdSufN.append hyw.2.1 (gcdSufN.quiet (fun a ha => (hx a ha).2) (by rw [hyw.1]; decide))
    · exact gcdSufN.append (gcdSufN.quiet (fun a ha => (hx a ha).2) (Int.le_refl 0))
        (by rw [gcdW_quiet (fun a ha => (hx a ha).2)]; exact hyw.2.1)

/-- **A basecase division's actions.** -/
theorem gcdBase_divActs {ox oy : GcdOrigin} {b : GcdBase} {evs : List GcdEv} {o : GcdOrigin}
    {w : List GcdAct}
    (h : (match b with
      | .lt => ([.dropDivisor oy .lt, .publishMoved ox], .done, ox)
      | .small => ([.dropDivisor oy .small, .dropDividend ox .small, .publishScratch], .done, .scratch)
      | .knuth sh =>
        ([.dropDivisor oy (.knuth sh), .dropDividend ox (.knuth sh), .publishScratch], .done, .scratch)
      | .sizeLimit => (([] : List GcdEv), GcdStatus.sizeLimit, GcdOrigin.scratch)) = (evs, .done, o))
    (hw : GcdEvsExp evs w) : GcdDivActs w := by
  cases b with
  | lt =>
    simp only [Prod.mk.injEq] at h; obtain ⟨rfl, -, -⟩ := h
    obtain ⟨a₁, r₁, rfl, h₁, hr₁⟩ := hw.cons_inv
    obtain ⟨a₂, r₂, rfl, h₂, hr₂⟩ := hr₁.cons_inv
    cases hr₂; cases h₁; cases h₂
    rename_i hy
    have hyw := hy.divY_w
    exact ⟨a₁, [.adoptLtZero, .adoptResMoved], by simp, hy.divY_plain, hyw.1, hyw.2.1, .inr rfl⟩
  | small =>
    simp only [Prod.mk.injEq] at h; obtain ⟨rfl, -, -⟩ := h
    obtain ⟨a₁, r₁, rfl, h₁, hr₁⟩ := hw.cons_inv
    obtain ⟨a₂, r₂, rfl, h₂, hr₂⟩ := hr₁.cons_inv
    obtain ⟨a₃, r₃, rfl, h₃, hr₃⟩ := hr₂.cons_inv
    cases hr₃; cases h₁; cases h₂; cases h₃
    rename_i hy hx
    simpa using GcdDivActs.of_drops hy (hx.plain_quiet (by decide)) true
  | knuth sh =>
    simp only [Prod.mk.injEq] at h; obtain ⟨rfl, -, -⟩ := h
    obtain ⟨a₁, r₁, rfl, h₁, hr₁⟩ := hw.cons_inv
    obtain ⟨a₂, r₂, rfl, h₂, hr₂⟩ := hr₁.cons_inv
    obtain ⟨a₃, r₃, rfl, h₃, hr₃⟩ := hr₂.cons_inv
    cases hr₃; cases h₁; cases h₂; cases h₃
    rename_i hy hx
    simpa using GcdDivActs.of_drops hy (hx.plain_quiet (by decide)) true
  | sizeLimit => simp at h

theorem GcdEvsExp.recipRetains {o : GcdOrigin} : ∀ {k : Nat} {w : List GcdAct},
    GcdEvsExp (List.replicate k (.recipRetain o)) w →
      (∀ a ∈ w, a.plain = true) ∧ gcdW w = k ∧ gcdSufN k w
  | 0, w, h => by cases h; exact ⟨nofun, rfl, gcdSufN_nil.mpr (Int.le_refl 0)⟩
  | k + 1, w, h => by
    rw [List.replicate_succ] at h
    obtain ⟨a, r, rfl, ha, hr⟩ := h.cons_inv
    obtain ⟨hp, hw, hs⟩ := GcdEvsExp.recipRetains hr
    cases ha
    rename_i hy
    have hyw := hy.divY_w
    refine ⟨fun b hb => ?_, ?_, ?_⟩
    · rcases List.mem_append.mp hb with hb | hb
      · exact hy.divY_plain b hb
      · exact hp b hb
    · rw [gcdW_append, hyw.1, hw]; omega
    · exact gcdSufN.append (hs.mono (by omega)) (by rw [hw]; exact hyw.2.1.mono (by omega))

theorem GcdEvsExp.recipDrops {o : GcdOrigin} : ∀ {k : Nat} {w : List GcdAct},
    GcdEvsExp (List.replicate k (.recipDrop o)) w →
      (∀ a ∈ w, a.plain = true) ∧ gcdW w = -k ∧ gcdSufN 0 w
  | 0, w, h => by cases h; exact ⟨nofun, rfl, gcdSufN_nil.mpr (Int.le_refl 0)⟩
  | k + 1, w, h => by
    rw [List.replicate_succ] at h
    obtain ⟨a, r, rfl, ha, hr⟩ := h.cons_inv
    obtain ⟨hp, hw, hs⟩ := GcdEvsExp.recipDrops hr
    cases ha
    rename_i hy
    have hyw := hy.divY_w
    refine ⟨fun b hb => ?_, ?_, ?_⟩
    · rcases List.mem_append.mp hb with hb | hb
      · exact hy.divY_plain b hb
      · exact hp b hb
    · rw [gcdW_append, hyw.1, hw]; omega
    · exact gcdSufN.append hs (by rw [hw]; exact hyw.2.1.mono (by omega))

/-- **Newton's retain and `recip`'s events on the divisor**, at their
shape: plain, balanced, every suffix at most one. -/
theorem GcdEvsExp.newtonPre {o : GcdOrigin} {k : Nat} {w : List GcdAct}
    (h : GcdEvsExp (.retainNewton o :: (List.replicate k (.recipRetain o) ++
      .recipTrunc o :: List.replicate k (.recipDrop o))) w) :
    (∀ a ∈ w, a.plain = true) ∧ gcdW w = 0 ∧ gcdSufN 1 w := by
  obtain ⟨a, r, rfl, ha, hr⟩ := h.cons_inv
  obtain ⟨w₁, w₂, rfl, h₁, h₂⟩ := hr.append_inv
  obtain ⟨b, w₃, rfl, hb, h₃⟩ := h₂.cons_inv
  cases ha; cases hb
  rename_i hn ht
  obtain ⟨p₁, e₁, s₁⟩ := h₁.recipRetains
  obtain ⟨p₃, e₃, s₃⟩ := h₃.recipDrops
  have hn' := hn.divY_w
  have ht' := ht.divY_w
  refine ⟨fun c hc => ?_, ?_, ?_⟩
  · simp only [List.mem_append] at hc
    rcases hc with hc | hc | hc | hc
    · exact hn.divY_plain c hc
    · exact p₁ c hc
    · exact ht.divY_plain c hc
    · exact p₃ c hc
  · rw [gcdW_append, gcdW_append, gcdW_append, hn'.1, e₁, ht'.1, e₃]; omega
  · refine gcdSufN.append (gcdSufN.append (gcdSufN.append (s₃.mono (by decide)) ?_) ?_) ?_
    · rw [e₃]; exact ht'.2.1.mono (by omega)
    · rw [gcdW_append, e₃, ht'.1]; exact s₁.mono (by omega)
    · rw [gcdW_append, gcdW_append, e₁, e₃, ht'.1]; exact hn'.2.1.mono (by omega)

/-- **A completed division's actions** (`gcdDivEvs`): the basecase's,
or Newton's at `recip`'s shape (`gcdRecipEvs_shape64`, the dividend's bit
length at most `2^63`) followed by its finish. -/
theorem gcdDivEvs_divActs {ox oy : GcdOrigin} {x y : Nat} {fin : List GcdFin} {evs : List GcdEv}
    {o : GcdOrigin} {fin' : List GcdFin} {w : List GcdAct}
    (h : gcdDivEvs ox oy x y fin = (evs, .done, o, fin')) (hx : gcdBitLen x ≤ 2 ^ 63)
    (hw : GcdEvsExp evs w) : GcdDivActs w := by
  unfold gcdDivEvs at h
  split at h
  · rename_i hn
    have hm : 2112 ≤ gcdBitLen y := by unfold gcdNewton at hn; omega
    obtain ⟨k, hk⟩ := gcdRecipEvs_shape64 (o := oy) hm (L := gcdBitLen x - gcdBitLen y + 1) (by omega)
    split at h
    · simp at h
    · split at h
      · simp at h
      · split at h
        · simp at h
        · simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, hd, -, -⟩ := h
          rw [hk] at hw
          obtain ⟨w₁, w₂, rfl, h₁, h₂⟩ := hw.append_inv
          obtain ⟨a, w₃, rfl, ha, h₃⟩ := h₂.cons_inv
          cases ha
          obtain ⟨p₁, e₁, s₁⟩ := h₁.newtonPre
          exact GcdDivActs.pre p₁ e₁ s₁ (by
            simpa using gcdBase_divActs (Prod.ext rfl (Prod.ext hd rfl)) h₃)
        · simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, -, -, -⟩ := h
          rw [hk] at hw
          obtain ⟨w₁, w₂, rfl, h₁, h₂⟩ := hw.append_inv
          obtain ⟨a₀, r₀, rfl, h₀', hr₀⟩ := h₂.cons_inv
          obtain ⟨a₁, r₁, rfl, h₁', hr₁⟩ := hr₀.cons_inv
          obtain ⟨a₂, r₂, rfl, h₂', hr₂⟩ := hr₁.cons_inv
          obtain ⟨a₃, r₃, rfl, h₃', hr₃⟩ := hr₂.cons_inv
          cases hr₃; cases h₀'; cases h₁'; cases h₂'; cases h₃'
          rename_i hy hx'
          obtain ⟨p₁, e₁, s₁⟩ := h₁.newtonPre
          exact GcdDivActs.pre p₁ e₁ s₁ (by
            simpa using GcdDivActs.of_drops hy (hx'.plain_quiet (by decide)) true)
        · simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, -, -, -⟩ := h
          rw [hk] at hw
          obtain ⟨w₁, w₂, rfl, h₁, h₂⟩ := hw.append_inv
          obtain ⟨a₀, r₀, rfl, h₀', hr₀⟩ := h₂.cons_inv
          obtain ⟨a₁, r₁, rfl, h₁', hr₁⟩ := hr₀.cons_inv
          obtain ⟨a₂, r₂, rfl, h₂', hr₂⟩ := hr₁.cons_inv
          obtain ⟨a₃, r₃, rfl, h₃', hr₃⟩ := hr₂.cons_inv
          cases hr₃; cases h₀'; cases h₁'; cases h₂'; cases h₃'
          rename_i hx' hy
          obtain ⟨p₁, e₁, s₁⟩ := h₁.newtonPre
          exact GcdDivActs.pre p₁ e₁ s₁ (by
            simpa using GcdDivActs.of_drops hy (hx'.plain_quiet (by decide)) false)
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, hd, -, -⟩ := h
    exact gcdBase_divActs (Prod.ext rfl (Prod.ext hd rfl)) hw

theorem gcdBitLen_mono {a b : Nat} (h : a ≤ b) : gcdBitLen a ≤ gcdBitLen b := by
  unfold gcdBitLen
  by_cases ha : a = 0
  · simp [ha]
  have hb : b ≠ 0 := by omega
  simp only [ha, hb, ↓reduceIte]
  have := (Nat.le_log2 hb).mpr (Nat.le_trans ((Nat.le_log2 ha).mp (Nat.le_refl _)) h)
  omega

/-- The events whose expansions are calm (a proof device): the operands'
retains and conversions, and the exit's after the final retirement. -/
def GcdEv.calmEv : GcdEv → Bool
  | .retainOp _ | .convOp _ | .dropFinal0 _ | .retireZero | .linkZero | .freeFinal | .freeZero
  | .boxResult _ => true
  | _ => false

theorem GcdEvsExp.calm {es : List GcdEv} {w : List GcdAct} (h : GcdEvsExp es w)
    (he : ∀ e ∈ es, e.calmEv = true) : ∀ a ∈ w, a.calm = true := by
  induction h with
  | nil => intro a ha; cases ha
  | cons hx _ ih =>
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · have hc := he _ List.mem_cons_self
      cases hx <;> simp [GcdEv.calmEv] at hc <;> (try rename_i hr; cases hr) <;>
        simp at ha <;> (try rcases ha with rfl | rfl) <;> (try subst ha) <;>
        simp [GcdAct.calm, GcdAct.plain, GcdAct.delim, GcdAct.st0Land, GcdAct.stMade,
          GcdAct.resMade, GcdAct.stEnds, GcdAct.resEnds, GcdAct.divW]
    · exact ih (fun e he' => he e (List.mem_cons_of_mem _ he')) a ha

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

/-- **The loop's actions have the loop's shape**, the values' bit
lengths at most `2^63` (the loop's values only decrease). -/
theorem gcdLoop_shape : ∀ (fuel x : Nat) (ox : GcdOrigin) (y : Nat) (oy : GcdOrigin)
    (fin : List GcdFin) {evs : List GcdEv} {w : List GcdAct},
    gcdLoop fuel x ox y oy fin = (evs, .done) → gcdBitLen x ≤ 2 ^ 63 → gcdBitLen y ≤ 2 ^ 63 →
    GcdEvsExp evs w → GcdLoopW w
  | fuel, x, ox, y, oy, fin, _, _, h, hx, hy, hw => (gcdLoop_land fuel x ox y oy fin h hx hy hw).toW

/-- **A word expanding a completed skeleton has the shape**, the
operands' bit lengths at most `2^63`. -/
theorem GcdExpands.shape {xa xb : Nat} {fin : List GcdFin} {word : List GcdAct}
    (h : GcdExpands xa xb fin word) (ha : gcdBitLen xa ≤ 2 ^ 63) (hb : gcdBitLen xb ≤ 2 ^ 63) :
    ∃ evs, GcdEvsExp evs word ∧ GcdWordShape word := by
  obtain ⟨fuel, evs, hs, hw⟩ := h
  exact ⟨evs, hw, (GcdExpands.shapeL ⟨fuel, evs, hs, hw⟩ ha hb).toShape⟩

/-- **A word expanding a completed skeleton has the word's facts**
(`GcdWordOK`), the operands' bit lengths at most `2^63`. -/
theorem GcdExpands.wordOK {xa xb : Nat} {fin : List GcdFin} {word : List GcdAct}
    (h : GcdExpands xa xb fin word) (ha : gcdBitLen xa ≤ 2 ^ 63) (hb : gcdBitLen xb ≤ 2 ^ 63) :
    GcdWordOK word := by
  obtain ⟨evs, hw, hs⟩ := h.shape ha hb
  exact GcdWordOK.of_shape hw hs

/-- **The entry's word has the word's facts**: the operands `Nat`s
(`GcdEntry`), their bit lengths at most `2^63` (`gcdBitLen_le_of_isNat`). -/
theorem GcdEntry.wordOK {tid : Nat} {g : GcdArgs} {s₀ : RunState} {fin : List GcdFin}
    {word : List GcdAct} (he : GcdEntry tid g s₀) (h : GcdExpands g.xa g.xb fin word) :
    GcdWordOK word :=
  h.wordOK (gcdBitLen_le_of_isNat he.2.2.1) (gcdBitLen_le_of_isNat he.2.2.2)

end LeanObjectModel
