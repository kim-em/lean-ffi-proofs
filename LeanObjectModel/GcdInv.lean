/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.GcdFacts
public import LeanObjectModel.DecEmbed

/-!
# The gcd call's cursor invariant

Not trusted (docs/TRUST.md, *Not trusted*): definitions that are proof
devices, and lemmas. The gcd call's trace (`GcdTraceOn`, `GcdGrammar.lean`)
carries a cursor invariant at every cut, the counterpart of the decimal
split path's (`DecInvCore`, `DecEmbed.lean`). An action's address is its
role's binding at its cut, so the word has no static weight on the
tracked operand `t`. Its count is local instead (`GcdInvCore.count`): the
reference bindings equal to `t`, plus the divisor's outstanding retains
read from the rest of the word up to the next re-adoption (`gcdDY`), less
an open release's landing. The accounting (`gcdT`) is that count less the
call's spare result reference, which is spare only when no box drop of
the reservation is left.

The word's facts (`GcdWordOK`) are about the rest alone, closed under its
suffixes. Another thread's step keeps the invariant and the accounting
(`GcdInvCore.env`).
-/

@[expose] public section

namespace LeanObjectModel
variable {A : AddrProfile}

/-! ## The divisor's weights -/

/-- A divisor action's weight on its reference (a proof device): `+1`
for every retain that lands (immediate, skipped, stale, a split's
landing), `-1` for every drop that commits its decrement (whole,
freeing, a split release's check), zero otherwise. -/
def GcdAct.divW : GcdAct → Int
  | .inc .divY .imm | .inc .divY .skip | .inc .divY .stale | .inc .divY .land => 1
  | .dec .divY .whole | .dec .divY .free | .dec .divY .relCheck => -1
  | _ => 0

/-- The window the divisor's binding lasts through (a proof device): the
rest up to the next re-adoption or final retirement. -/
def gcdWin : List GcdAct → List GcdAct
  | [] => []
  | .readopt :: _ => []
  | .retireFinal :: _ => []
  | act :: l => act :: gcdWin l

/-- The divisor's outstanding retains (a proof device): minus the weight
of the window. -/
def gcdDY (l : List GcdAct) : Int := -((gcdWin l).map GcdAct.divW).sum

/-- A landing retain of the exit's slot 0 (a proof device). -/
def GcdAct.st0Land : GcdAct → Bool
  | .inc .st0 .check => false
  | .inc .st0 _ => true
  | _ => false

/-- A drop of the reservation (a proof device): the box drop's. -/
def GcdAct.resvDrop : GcdAct → Bool
  | .dec .resv _ => true
  | _ => false

/-- The first of the actions satisfying `p` or `q` satisfies `p` (a
proof device), or there is none. -/
def gcdFirst (p q : GcdAct → Bool) : List GcdAct → Prop
  | [] => True
  | a :: l => p a = true ∨ (q a = false ∧ gcdFirst p q l)

/-- A state pair made live: adopted or re-adopted (a proof device). -/
def GcdAct.stMade : GcdAct → Bool
  | .adoptState | .readopt => true
  | _ => false

/-- A live state pair's end: its retirement (a proof device). -/
def GcdAct.stEnds : GcdAct → Bool
  | .retireState | .retireFinal => true
  | _ => false

/-- A result pair made live: bound or adopted (a proof device). -/
def GcdAct.resMade : GcdAct → Bool
  | .bindRes | .adoptResMoved => true
  | _ => false

/-- A live result pair's end: its retirement (a proof device). -/
def GcdAct.resEnds : GcdAct → Bool
  | .retireRes => true
  | _ => false

/-- **The word's facts** (a proof device), each closed under the rest's
suffixes:
- `chk`, `rel`: a split retain's check directly followed by its landing,
  a split release's check by its landing, on the same role;
- `land`, `relLand`: conversely, every landing after its check;
- `segY`: at a state's retirement, the window after it balanced;
- `final`: no divisor action after the final retirement;
- `winNeg`: every suffix of a window weighs at most zero;
- `st0`: at most one landing retain of the exit's slot 0;
- `incRole`, `decRole`: retains only of the operands, the divisor and the
  exit's slot 0, drops only of the dividend, the divisor, the quotient,
  the moved slot 0 and the reservation;
- `stAfter`: after a state's adoption, its retirement comes before any
  result pair's binding;
- `resAfter`: after a result pair's binding, its retirement comes before
  any state's adoption. -/
structure GcdWordOK (l : List GcdAct) : Prop where
  chk : ∀ i r, l[i]? = some (.inc r .check) → l[i+1]? = some (.inc r .land)
  rel : ∀ i r, l[i]? = some (.dec r .relCheck) → l[i+1]? = some (.dec r .relLand)
  land : ∀ i r, l[i+1]? = some (.inc r .land) → l[i]? = some (.inc r .check)
  relLand : ∀ i r, l[i+1]? = some (.dec r .relLand) → l[i]? = some (.dec r .relCheck)
  segY : ∀ i, l[i]? = some GcdAct.retireState → gcdDY (l.drop (i + 1)) = 0
  final : ∀ i j : Nat, l[i]? = some GcdAct.retireFinal → i < j → ∀ act : GcdAct, l[j]? = some act →
    act.divW = 0
  winNeg : ∀ i, 0 ≤ gcdDY (l.drop i)
  st0 : (l.filter GcdAct.st0Land).length ≤ 1
  incRole : ∀ r k, .inc r k ∈ l → r = .refA ∨ r = .refB ∨ r = .divY ∨ r = .st0
  decRole : ∀ r k, .dec r k ∈ l → r = .divX ∨ r = .divY ∨ r = .quot ∨ r = .fin0 ∨ r = .resv
  stAfter : ∀ i act, l[i]? = some act → act.stMade = true →
    gcdFirst GcdAct.stEnds GcdAct.resMade (l.drop (i + 1))
  resAfter : ∀ i act, l[i]? = some act → act.resMade = true →
    gcdFirst GcdAct.resEnds GcdAct.stMade (l.drop (i + 1))

theorem GcdWordOK.drop {l : List GcdAct} (h : GcdWordOK l) (n : Nat) : GcdWordOK (l.drop n) := by
  refine ⟨fun i r hi => ?_, fun i r hi => ?_, fun i r hi => ?_, fun i r hi => ?_,
    fun i hi => ?_, fun i j hi hij act hj => ?_, fun i => ?_, ?_,
    fun r k hm => h.incRole r k (List.mem_of_mem_drop hm),
    fun r k hm => h.decRole r k (List.mem_of_mem_drop hm),
    fun i act hi hm => ?_, fun i act hi hm => ?_⟩
  · simp only [List.getElem?_drop] at hi ⊢
    have := h.chk (n + i) r hi; rwa [Nat.add_assoc] at this
  · simp only [List.getElem?_drop] at hi ⊢
    have := h.rel (n + i) r hi; rwa [Nat.add_assoc] at this
  · simp only [List.getElem?_drop] at hi ⊢
    exact h.land (n + i) r (by rwa [Nat.add_assoc])
  · simp only [List.getElem?_drop] at hi ⊢
    exact h.relLand (n + i) r (by rwa [Nat.add_assoc])
  · simp only [List.getElem?_drop] at hi
    rw [List.drop_drop, ← Nat.add_assoc]
    exact h.segY (n + i) hi
  · simp only [List.getElem?_drop] at hi hj
    exact h.final (n + i) (n + j) hi (by omega) act hj
  · rw [List.drop_drop]; exact h.winNeg (n + i)
  · exact Nat.le_trans ((List.drop_sublist n l).filter _).length_le h.st0
  · rw [List.getElem?_drop] at hi
    rw [List.drop_drop, ← Nat.add_assoc]; exact h.stAfter (n + i) act hi hm
  · rw [List.getElem?_drop] at hi
    rw [List.drop_drop, ← Nat.add_assoc]; exact h.resAfter (n + i) act hi hm

theorem GcdWordOK.tail {l : List GcdAct} (h : GcdWordOK l) : GcdWordOK l.tail := by
  simpa using h.drop 1

/-! ## The count -/

/-- `1` when the binding is `t`, else `0` (a proof device). -/
def gcdIs (t : Nat) (o : Option Nat) : Int := if o = some t then 1 else 0

/-- The live final zero's reference (a proof device). -/
def gcdZeroRef (cur : GcdCursor) : Option Nat :=
  match cur.zero with
  | some (.live z) => some z
  | _ => none

/-- **The reference bindings equal to `t`** (a proof device), with
multiplicity: the operands' resolved references, the division's dividend
and divisor, the `lt` result's zero, the quotient and remainder, the
final state's moved slot 0 and its live zero, the reservation. The
pairs' fields are their holders' (`gcdHolders`). -/
def gcdCnt (t : Nat) (cur : GcdCursor) : Int :=
  gcdIs t cur.ra + gcdIs t cur.rb + gcdIs t cur.x + gcdIs t cur.y + gcdIs t cur.ltZero +
    gcdIs t cur.quot + gcdIs t cur.rem + gcdIs t cur.fin0 +
    gcdIs t (gcdZeroRef cur) + gcdIs t cur.resv

/-- A release's landing next on a role other than the divisor (a proof
device): its check has spent the reference, its binding not yet ended. -/
def gcdRelOpen (t : Nat) (φ : PhaseR) (cur : GcdCursor) : Prop :=
  (∃ rcT tg, φ = .rel t rcT tg) ∧ ∃ r l, r ≠ .divY ∧ cur.rest = .dec r .relLand :: l

instance (t : Nat) (φ : PhaseR) (cur : GcdCursor) : Decidable (gcdRelOpen t φ cur) := by
  unfold gcdRelOpen
  refine @instDecidableAnd _ _ ?_ ?_
  · cases φ with
    | idle => exact isFalse (by rintro ⟨_, _, h⟩; cases h)
    | rel b rcT tg =>
      exact if h : b = t then isTrue ⟨rcT, tg, by rw [h]⟩
        else isFalse (by rintro ⟨_, _, h'⟩; cases h'; exact h rfl)
  · match cur.rest with
    | .dec r .relLand :: l =>
      exact if h : r = .divY then isFalse (by rintro ⟨r', l', hr, he⟩; cases he; exact hr h)
        else isTrue ⟨r, l, h, rfl⟩
    | [] => exact isFalse (by rintro ⟨_, _, _, h⟩; cases h)
    | .inc _ _ :: _ | .dec _ .whole :: _ | .dec _ .free :: _ | .dec _ .relCheck :: _
    | .bindConv _ :: _ | .bindRes :: _ | .adoptLtZero :: _ | .adoptState :: _
    | .retireState :: _ | .freeState :: _ | .adoptResMoved :: _ | .retireRes :: _
    | .initSlot0 :: _ | .readopt :: _ | .retireFinal :: _ | .retireZero :: _ | .linkZero :: _
    | .freeFinal :: _ | .freeZero :: _ =>
      exact isFalse (by rintro ⟨_, _, _, h⟩; cases h)

/-- The address of the split retain whose landing is next (a proof
device). -/
def gcdOpenChk (g : GcdArgs) (cur : GcdCursor) : Option Nat :=
  match cur.rest with
  | .inc r .land :: _ => cur.rcAddr g r
  | _ => none

/-! ## The accounting -/

/-- The call's spare result reference (a proof device): the
reservation `t` with no box drop of it left. -/
def gcdSpare (t : Nat) (cur : GcdCursor) : Prop :=
  cur.resv = some t ∧ cur.rest.any GcdAct.resvDrop = false

instance (t : Nat) (cur : GcdCursor) : Decidable (gcdSpare t cur) := by
  unfold gcdSpare; infer_instance

/-- The holders of `t` (a proof device): the live pairs with `t` among
their fields. -/
def gcdHolders (t : Nat) (cur : GcdCursor) : List Nat :=
  (match cur.st with | some (.live q f₀ f₁) => if f₀ = t ∨ f₁ = t then [q] else [] | _ => []) ++
    (match cur.res with | some (.live q f₀ f₁) => if f₀ = t ∨ f₁ = t then [q] else [] | _ => [])

/-- A split retain of `t` open, its landing next (a proof device): any
role's but the exit's slot 0 when its reference is spare (no box drop
left after the landing). -/
def gcdIncOpen (g : GcdArgs) (t : Nat) (cur : GcdCursor) : Prop :=
  ∃ r l, cur.rest = .inc r .land :: l ∧ cur.rcAddr g r = some t ∧
    (r ≠ .st0 ∨ l.any GcdAct.resvDrop = true)

instance (g : GcdArgs) (t : Nat) (cur : GcdCursor) : Decidable (gcdIncOpen g t cur) := by
  unfold gcdIncOpen
  match cur.rest with
  | .inc r .land :: l =>
    exact if h : cur.rcAddr g r = some t ∧ (r ≠ .st0 ∨ l.any GcdAct.resvDrop = true) then
      isTrue ⟨r, l, rfl, h⟩ else isFalse (by rintro ⟨r', l', he, h'⟩; cases he; exact h h')
  | [] => exact isFalse (by rintro ⟨_, _, h, -⟩; cases h)
  | .inc _ .imm :: _ | .inc _ .skip :: _ | .inc _ .stale :: _ | .inc _ .check :: _ | .dec _ _ :: _
  | .bindConv _ :: _ | .bindRes :: _ | .adoptLtZero :: _ | .adoptState :: _
  | .retireState :: _ | .freeState :: _ | .adoptResMoved :: _ | .retireRes :: _
  | .initSlot0 :: _ | .readopt :: _ | .retireFinal :: _ | .retireZero :: _ | .linkZero :: _
  | .freeFinal :: _ | .freeZero :: _ =>
    exact isFalse (by rintro ⟨_, _, h, -⟩; cases h)

/-- **The temporary accounting at a cut** (a proof device; `decTemp`'s
counterpart): the call's references to `t` other than the spare result
reference are temporaries, the live pairs holding `t` the holders, a
split retain open exactly when its landing is next. -/
def gcdT (g : GcdArgs) (t : Nat) (cur : GcdCursor) (s : RunState) : TempPh Unit :=
  ⟨s.mine t - (if gcdSpare t cur then 1 else 0), gcdHolders t cur, decide (gcdIncOpen g t cur), ()⟩

/-! ## The invariant's core -/

/-- A live pair bound (a proof device). -/
def gcdLive : Option GcdPair → Prop
  | some (.live _ _ _) => True
  | _ => False

/-- **The cursor invariant's core** (a proof device), the counterpart of
the decimal split path's `DecInvCore`: the discipline with no writers of
the call's, `t` not scalar, the rest's word facts, the local count of the
call's references to `t`, the checks in flight, the release phase and its
landing, the retired blocks the call's tokens, the reservation made
at most once, and the pairs' stage: at most one live pair, a live one
retired before the other kind is made. -/
structure GcdInvCore (Q : Nat → Prop) (hf : Nat → Nat) (tid : Nat) (g : GcdArgs) (t : Nat)
    (W : List Nat) (x : PhaseR × GcdCursor) (s : RunState) : Prop where
  disc : DisciplineS Q (fun _ => False) hf W s
  W_nil : W = []
  scalar : ¬ IsScalar t
  word : GcdWordOK x.2.rest
  count : (s.mine t : Int) = gcdCnt t x.2 + (if x.2.y = some t then gcdDY x.2.rest else 0) -
    (if gcdRelOpen t x.1 x.2 then 1 else 0)
  checks : ∀ b, s.g.pend.count (.staleCheck tid b) = if gcdOpenChk g x.2 = some b then 1 else 0
  rel : DecRelInv tid s x.1
  relHead : ∀ b rcT tg, x.1 = .rel b rcT tg →
    ∃ r l, x.2.rest = .dec r .relLand :: l ∧ x.2.role r = some b ∧ tg = decide (g.target = some b)
  retired : ∀ blk ∈ x.2.rawBlocks, s.mineTok blk ∧ blk ∈ s.g.raw
  resvOnce : x.2.resv ≠ none → x.2.rest.any GcdAct.st0Land = false
  stLive : gcdLive x.2.st → gcdFirst GcdAct.stEnds GcdAct.resMade x.2.rest
  resLive : gcdLive x.2.res → gcdFirst GcdAct.resEnds GcdAct.stMade x.2.rest
  onePair : ¬ (gcdLive x.2.st ∧ gcdLive x.2.res)

/-- **Another thread's step keeps the invariant's core and the
accounting** (`DecInvCore.env`'s counterpart): the cursor and the phase
kept, the call's references, checks and tokens kept. -/
theorem GcdInvCore.env {Ψ : RetPolicy} {Q : Nat → Prop} {tid : Nat} {hf : Nat → Nat}
    {g : GcdArgs} {t : Nat} {W : List Nat} {x x' : PhaseR × GcdCursor} {c p : Nat → Nat}
    {s s' : RunState}
    (hI : GcdInvCore Q hf tid g t W x s)
    (h : OtherStepT A Ψ Q (fun _ => False) tid (· ∈ W) hf c p s s')
    (hf' : GcdEnvE tid W x c p s s' x') :
    GcdInvCore Q hf tid g t (s'.g.keepW W) x' s' ∧ gcdT g t x'.2 s' = gcdT g t x.2 s := by
  obtain ⟨⟨hφ, hfr⟩, hc⟩ := hf'
  have hm := h.mine_eq
  have hW := hI.W_nil
  subst hW
  refine ⟨⟨hI.disc.otherStepT h, ?_, hI.scalar, hc ▸ hI.word, ?_, fun b => ?_, ?_,
    fun b rcT tg he => ?_, fun blk hb => ?_, hc ▸ hI.resvOnce, hc ▸ hI.stLive,
    hc ▸ hI.resLive, hc ▸ hI.onePair⟩, ?_⟩
  · simp [GState.keepW]
  · rw [hm, hc, hφ]; exact hI.count
  · rw [h.callChecks, hc]; exact hI.checks b
  · have hr := hI.rel
    rw [hφ]
    revert hr
    cases x.1 with
    | idle => exact hfr.closedEntry
    | rel b rcT t => exact fun _ => trivial
  · rw [hc]; exact hI.relHead b rcT tg (hφ ▸ he)
  · rw [hc] at hb
    obtain ⟨h1, h2⟩ := hI.retired blk hb
    exact ⟨by rw [h.mineTok_eq]; exact h1, h.raw_mem h1 h2⟩
  · simp only [gcdT, hm, hc]

theorem gcdIs_nonneg (t : Nat) (o : Option Nat) : 0 ≤ gcdIs t o := by
  unfold gcdIs; split <;> omega

/-- **The spare result reference is the call's** (`gcdT`'s subtraction
exact): the reservation `t` counted, the divisor's outstanding retains
nonnegative (`GcdWordOK.winNeg`), an open release's landing on another
binding of `t` than the reservation's (`relHead`, `decRole`). -/
theorem GcdInvCore.spare_mine {Q : Nat → Prop} {hf : Nat → Nat} {tid : Nat} {g : GcdArgs}
    {t : Nat} {W : List Nat} {x : PhaseR × GcdCursor} {s : RunState}
    (hI : GcdInvCore Q hf tid g t W x s) (hs : gcdSpare t x.2) : 1 ≤ s.mine t := by
  obtain ⟨hr, hnd⟩ := hs
  have hc := hI.count
  have hy : 0 ≤ (if x.2.y = some t then gcdDY x.2.rest else 0) := by
    split
    · simpa using hI.word.winNeg 0
    · exact Int.le_refl 0
  have h1 : gcdIs t x.2.resv = 1 := by simp [gcdIs, hr]
  have hn := fun o => gcdIs_nonneg t o
  unfold gcdCnt at hc
  by_cases ho : gcdRelOpen t x.1 x.2
  · simp only [ho, ↓reduceIte] at hc
    obtain ⟨⟨rcT, tg, hφ⟩, r, l, hrd, hl⟩ := ho
    obtain ⟨r', l', hl', hrole, -⟩ := hI.relHead t rcT tg hφ
    rw [hl] at hl'
    cases hl'
    have hmem : GcdAct.dec r .relLand ∈ x.2.rest := by rw [hl]; exact List.mem_cons_self
    rcases hI.word.decRole r .relLand hmem with e | e | e | e | e <;> subst e
    · have : gcdIs t x.2.x = 1 := by simp [gcdIs, GcdCursor.role] at hrole ⊢; exact hrole
      have := hn x.2.ra; have := hn x.2.rb; have := hn x.2.y; have := hn x.2.ltZero
      have := hn x.2.quot; have := hn x.2.rem; have := hn x.2.fin0
      have := hn (gcdZeroRef x.2)
      omega
    · exact absurd rfl hrd
    · have : gcdIs t x.2.quot = 1 := by simp [gcdIs, GcdCursor.role] at hrole ⊢; exact hrole
      have := hn x.2.ra; have := hn x.2.rb; have := hn x.2.y; have := hn x.2.ltZero
      have := hn x.2.x; have := hn x.2.rem; have := hn x.2.fin0
      have := hn (gcdZeroRef x.2)
      omega
    · have : gcdIs t x.2.fin0 = 1 := by simp [gcdIs, GcdCursor.role] at hrole ⊢; exact hrole
      have := hn x.2.ra; have := hn x.2.rb; have := hn x.2.y; have := hn x.2.ltZero
      have := hn x.2.x; have := hn x.2.rem; have := hn x.2.quot
      have := hn (gcdZeroRef x.2)
      omega
    · rw [hl] at hnd; simp [GcdAct.resvDrop] at hnd
  · simp only [ho, ↓reduceIte] at hc
    have := hn x.2.ra; have := hn x.2.rb; have := hn x.2.y; have := hn x.2.ltZero
    have := hn x.2.x; have := hn x.2.rem; have := hn x.2.quot; have := hn x.2.fin0
    have := hn (gcdZeroRef x.2)
    omega

end LeanObjectModel
