/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel.GcdUnshared
import LeanObjectModelTests.GcdProv
import LeanObjectModelTests.RelySteps

/-!
# Tests for the gcd call from an unshared entry (`LeanObjectModel/GcdUnshared.lean`)

`lean_nat_gcd t t` at the value `2 ^ 63` (`GcdProv`'s tests' operands
`gA`), read at an entry count of 1.
- **The identity excludes a freeing drop of `t`** (`free_excluded`,
  `free_not`). The real word of a completed skeleton takes whole retains
  and a freeing drop of the dividend in place of its whole one
  (`wordF`, `expandsF`). At the cut before that drop (`curF`), the
  dividend and the divisor are both `t`. A positive count alone would
  allow a count of 1 there, and so the free. The identity
  (`GcdUnshCut.count`) forces the count to 3 at an entry count of 1
  (`phiF`), and the free's operational content (`GcdDecOp`'s `.free`)
  asks for 1.
- **The lent prefix** (`lent_counts`): the call's own edges read `t` as
  lent (`Q₀ = fun b => Q b ∧ b ≠ t`). The caller holds the one
  reference (`hf t = 1`), the entry count is 1 and the ledger is empty.
  The word has whole retains and drops (`wordL`, `expandsL`). The
  prefix runs three own edges (`spine`), each the runtime's step and the
  word's next action:
  - two whole retains of `t`, `lean_inc_ref` at counts 1 and 2
    (`OwnStepS.prim`, `GcdIncOp`'s `.imm`; `retainR_own`, `step₁`,
    `step₂`);
  - the state pair's adoption with both slots `t` (`adopt_own`, `step₃`).
  The counts are read off the identity that `GcdTraceOn.seq_noSkips_of`
  carries from the entry (`cut₀`). After the first retain the count is
  2 and after the second it is 3, so it goes above 1 where the retains
  land. After the adoption it is still 3, the pair's slots now holding
  two of the references. The ledger's entries on `t` stay empty, and no
  skip on `t` is logged.
  At the shared reading (`Q₀ = Q`) these edges are not the call's: the
  own step's premise keeps a protected object's positive count, and the
  retains change it.
-/

namespace LeanObjectModelTests.GcdUnshared

open LeanObjectModel
open LeanObjectModelTests.GcdProv (t gA hP pairTT pairTT_extent refs_le heldOf_succ noCheck noWriter)
open LeanObjectModelTests.GlobalInv (heldOf Check globalCount_of_check)
open LeanObjectModelTests.RelySteps (setRcBytes setRcBytes_at)

private abbrev A : AddrProfile := .aarch64_va48

/-! ## The freeing drop excluded -/

/-- The word with whole retains, and the dividend's drop a free. -/
def wordF : List GcdAct :=
  [.inc .refA .imm, .inc .refB .imm, .adoptState, .retireState, .freeState, .inc .divY .imm,
    .dec .divY .whole, .dec .divX .free, .bindRes, .retireRes, .dec .quot .whole, .initSlot0,
    .readopt, .inc .st0 .imm, .retireFinal, .dec .fin0 .whole, .retireZero, .linkZero,
    .freeFinal, .freeZero]

/-- **The word is a real expansion**, of the same skeleton as `GcdProv`'s tests'. -/
theorem expandsF : GcdExpands (2 ^ 63) (2 ^ 63) [] wordF :=
  ⟨3, _, rfl, .cons (.retainA .imm) <| .cons (.retainB .imm) <| .cons .adoptState <|
    .cons .retireState <| .cons .freeState <| .cons (.retainDiv .imm) <|
    .cons (.dropDivisor .whole) <| .cons (.dropDividend .free) <| .cons .publishScratch <|
    .cons .retireResult <| .cons (.dropQuot .whole) <| .cons .initSlot0 <| .cons .readoptResult <|
    .cons (.retainResult .imm) <| .cons .retireFinal <| .cons (.dropFinal0 .whole) <|
    .cons .retireZero <| .cons .linkZero <| .cons .freeFinal <| .cons .freeZero .nil⟩

/-- The cursor before the dividend's drop: the state retired and freed,
its fields the dividend and the divisor, both `t`. -/
def curF : GcdCursor :=
  { GcdCursor.start (wordF.drop 7) with x := some t, y := some t, vals := some (2 ^ 63, 2 ^ 63) }

/-- The free's address is `t`. -/
theorem curF_role : curF.role .divX = some t := rfl

/-- **The cursor side there is 2**: the dividend's and the divisor's
bindings, no outstanding divisor retain. -/
theorem phiF : gcdPhi t curF = 2 := by decide

/-- **The identity forces the count to 3 there**, at an entry count of 1. -/
theorem free_excluded {L₀ : List InFlight} {φ : PhaseR} {s : RunState}
    (h : GcdUnshCut gA t 1 L₀ (φ, curF) s) : ∃ o, s.g.V.heap t = some o ∧ o.1.rc = 3 := by
  obtain ⟨o, ho, hrc⟩ := h.count
  refine ⟨o, ho, ?_⟩
  rw [hrc]; dsimp only; rw [phiF]; rfl

/-- **So the free does not occur there**: its content asks for a count of 1. -/
theorem free_not {L₀ : List InFlight} {φ φ' : PhaseR} {s s' : RunState} {tid : Nat}
    {hf : Nat → Nat} {W : List Nat} {c p : Nat → Nat}
    (h : GcdUnshCut gA t 1 L₀ (φ, curF) s) : ¬ GcdDecOp A tid gA t hf W φ c p s s' φ' .free := by
  rintro ⟨-, -, -, -, -, o, ho, h1, -⟩
  obtain ⟨o', ho', h3⟩ := free_excluded h
  rw [ho] at ho'; cases ho'
  omega

/-! ## The lent prefix: two whole retains of `t` at a positive count -/

/-- `t`'s object at count `rc`: `2 ^ 63`, one limb. -/
def tObjR (rc : Int) : Obj :=
  (⟨rc, objectCsSz, 1, Layout.tagScalarArray⟩, .sarray 8 (bigNatBytes (2 ^ 63)))

def lR (rc : Int) : List (Nat × Obj) := [(t, tObjR rc)]

/-- The view at `t`'s count `rc`: the pair's block `(0x1000, 24)` pending. -/
def VR (rc : Int) : AllocView := ⟨.ofList (lR rc), [(0x1000, 24)], [(t, 32)]⟩

/-- The bytes at the entry: `t` at count 1, the pair's initialization
already written in its raw block; then `t`'s count word rewritten. -/
def lB : List (Nat × Obj) := [(t, tObjR 1), (0x1000, pairTT)]
def rdB : ByteReader := readerOf lB
def rdR (rc : Int) : ByteReader := setRcBytes rdB rc

/-- The caller's one reference to `t`, lent: the call's own edges read
`t` as unprotected. -/
abbrev Q : Nat → Prop := (· = t)
abbrev Q₀ : Nat → Prop := fun b => Q b ∧ b ≠ t
abbrev hf : Nat → Nat := heldOf [(t, 1)]

/-- The states before the adoption: the call holding `n` references to
`t`, at count `n + 1`, the ledger empty. -/
def sR (n : Nat) : RunState :=
  ⟨⟨VR ((n + 1 : Nat) : Int), rdR ((n + 1 : Nat) : Int), heldOf [(t, n + 1)], [], [], [],
      [(0x1000, 24)], [], [], []⟩, heldOf [(t, n)], (· = (0x1000, 24)), fun _ => False⟩

abbrev s₀ : RunState := sR 0

theorem tObjR_extent (rc : Int) : (tObjR rc).extent = 32 := rfl

/-- **The entry**: `t` the `Nat` `2 ^ 63` at count 1, nothing of the call's in flight. -/
theorem entryR : GcdEntry 0 gA s₀ := by
  have hN : IsNat s₀.g.V.heap t (2 ^ 63) := by
    unfold IsNat
    simp only [show ¬ SmallNat (2 ^ 63) from by decide, ↓reduceIte]
    exact ⟨⟨by decide, _, _, rfl, rfl, rfl⟩, by decide⟩
  exact ⟨by simp [ClosedEntry, GState.releasers, sR], by simp [sR], hN, hN⟩

/-- The word with whole retains and drops. -/
def wordL : List GcdAct :=
  [.inc .refA .imm, .inc .refB .imm, .adoptState, .retireState, .freeState, .inc .divY .imm,
    .dec .divY .whole, .dec .divX .whole, .bindRes, .retireRes, .dec .quot .whole, .initSlot0,
    .readopt, .inc .st0 .imm, .retireFinal, .dec .fin0 .whole, .retireZero, .linkZero,
    .freeFinal, .freeZero]

theorem expandsL : GcdExpands (2 ^ 63) (2 ^ 63) [] wordL :=
  ⟨3, _, rfl, .cons (.retainA .imm) <| .cons (.retainB .imm) <| .cons .adoptState <|
    .cons .retireState <| .cons .freeState <| .cons (.retainDiv .imm) <|
    .cons (.dropDivisor .whole) <| .cons (.dropDividend .whole) <| .cons .publishScratch <|
    .cons .retireResult <| .cons (.dropQuot .whole) <| .cons .initSlot0 <| .cons .readoptResult <|
    .cons (.retainResult .imm) <| .cons .retireFinal <| .cons (.dropFinal0 .whole) <|
    .cons .retireZero <| .cons .linkZero <| .cons .freeFinal <| .cons .freeZero .nil⟩

/-! ### The retains -/

theorem setRcBytes_out {rd : ByteReader} {rc : Int} {x : Nat} (h : x < 0x40 ∨ 0x44 ≤ x) :
    setRcBytes rd rc x = rd x := by
  simp only [setRcBytes]
  split
  · omega
  · rfl

theorem heap_ne {rc : Int} {x : Nat} (h : x ≠ t) : (VR rc).heap x = none := by
  simp [VR, lR, LeanHeap.ofList, List.lookup, beq_false_of_ne h]

theorem apartR (rc : Int) : (VR rc).CountApart t := by
  refine ⟨fun d od hd hne => ?_, fun q hq => ?_, fun b hb hne => ?_⟩
  · rw [heap_ne hne] at hd; cases hd
  · simp only [VR, List.mem_singleton] at hq; subst hq; decide
  · simp only [VR, List.mem_singleton] at hb; subst hb; exact absurd rfl hne

theorem countWordR (rc : Int) (hr : RcRange rc) : CountWordAt A (VR rc) (rdR rc) t :=
  ⟨tObjR rc, rfl, by decide, hr, setRcBytes_at _ rc, by rw [tObjR_extent]; decide,
    fun _ => apartR rc⟩

/-- **`lean_inc_ref` of `t` at count `rc`** writes its count word. -/
theorem incR {rc rc' : Int} (e : incRefN rc 1 = rc') :
    IncRefN t 1 (VR rc) (rdR rc) (.ok (VR rc', rdR rc')) := by
  refine ⟨tObjR rc, rfl, ?_, fun x hx => ?_, ?_⟩
  · show VR rc' = { VR rc with heap := (VR rc).heap.setRc t (incRefN rc 1) }
    rw [e]
    simp only [VR, AllocView.mk.injEq, and_true]
    funext c
    by_cases h : c = t
    · subst h; rfl
    · simp [LeanHeap.setRc, LeanHeap.ofList, lR, List.lookup, h, beq_false_of_ne h]
  · simp only [rdR]
    rw [setRcBytes_out (by omega), setRcBytes_out (by omega)]
  · show BytesAt (rdR rc') t (rcBytes (incRefN rc 1))
    rw [e]; exact setRcBytes_at _ _

theorem invR (n : Nat) (h : Check (lR ((n + 1 : Nat) : Int)) [(t, n + 1)] [] []) : (sR n).g.Inv :=
  ⟨globalCount_of_check h, fun _ h => by cases h⟩

/-- **The retain at count `n + 1` is a whole primitive of its domain.** -/
theorem retainR_env (n : Nat) (e : incRefN ((n + 1 : Nat) : Int) 1 = ((n + 2 : Nat) : Int))
    (hr : RcRange ((n + 1 : Nat) : Int)) (hs : incSkipped ((n + 1 : Nat) : Int) 1 = 0)
    (hinv : (sR (n + 1)).g.Inv) :
    EnvPrimX A (fun _ => 0) (single t) (sR n).g (sR (n + 1)).g := by
  have h := PrimX.incRefN (A := A) (s := (sR n).g) (o := tObjR ((n + 1 : Nat) : Int)) (n := 1)
    List.not_mem_nil rfl hr (countWordR _ hr) (fun _ _ _ => apartR _) (by decide)
    (.inr (by simp only [tObjR]; omega)) (incR e)
  rw [show (tObjR ((n + 1 : Nat) : Int)).1.rc = ((n + 1 : Nat) : Int) from rfl, hs] at h
  exact ⟨h, heldOf_succ (n + 1), rfl, hinv, rfl, rfl, rfl, rfl, rfl⟩

/-- **The retain is an own edge of the call at the lent reading**: `t`'s
count changes, which the lent domain allows. -/
theorem retainR_own (n : Nat) (e : incRefN ((n + 1 : Nat) : Int) 1 = ((n + 2 : Nat) : Int))
    (hr : RcRange ((n + 1 : Nat) : Int)) (hs : incSkipped ((n + 1 : Nat) : Int) 1 = 0)
    (hinv : (sR (n + 1)).g.Inv) (W : List Nat) (Ψ : RetPolicy) :
    OwnE_R A Ψ Q₀ Q 0 hf W .idle (fun _ => 0) (single t) (sR n) (sR (n + 1)) .idle :=
  .inl ⟨rfl, rfl, .prim (retainR_env n e hr hs hinv) (fun _ _ hx _ _ => absurd hx.1 hx.2)
    (fun _ => Nat.zero_le _) (heldOf_succ n) (fun x hx => by
      have hx : x = t := Classical.byContradiction fun h => by
        rcases hx with hx | hx
        · exact hx (by simp only [sR]; rw [heap_ne h, heap_ne h])
        · simp [single, h] at hx
      rw [hx]; exact .inr (.root (.inl (by simp [sR, heldOf, List.lookup]))))
    rfl rfl (GState.callIdle_nil rfl)⟩

theorem inc₁ : incRefN ((0 + 1 : Nat) : Int) 1 = ((0 + 2 : Nat) : Int) := by decide
theorem inc₂ : incRefN ((1 + 1 : Nat) : Int) 1 = ((1 + 2 : Nat) : Int) := by decide
theorem rr₁ : RcRange ((0 + 1 : Nat) : Int) := by unfold RcRange; decide
theorem rr₂ : RcRange ((1 + 1 : Nat) : Int) := by unfold RcRange; decide
theorem sk₁ : incSkipped ((0 + 1 : Nat) : Int) 1 = 0 := by decide
theorem sk₂ : incSkipped ((1 + 1 : Nat) : Int) 1 = 0 := by decide
theorem inv₁ : (sR 1).g.Inv := invR 1 (by decide)
theorem inv₂ : (sR 2).g.Inv := invR 2 (by decide)

/-- The cursors: the word's start, then `a`'s and `b`'s references resolved. -/
def c₀ : GcdCursor := GcdCursor.start wordL
def c₁ : GcdCursor := { c₀.afterRc gA t true .refA with rest := wordL.drop 1 }
def c₂ : GcdCursor := { c₁.afterRc gA t true .refB with rest := wordL.drop 2 }

theorem step₁ (W : List Nat) :
    GcdStep A Q₀ 0 hf gA W .idle (fun _ => 0) (single t) (sR 0) (sR 1) .idle c₀ c₁ :=
  ⟨by unfold GcdRoles; decide, .inl ⟨[], .inc .refA .imm, c₀, rfl, rfl, rfl, t, rfl,
    ⟨rfl, rfl, fun _ => rfl, fun _ => rfl, retainR_env 0 inc₁ rr₁ sk₁ inv₁,
      ⟨tObjR 1, rfl, by decide⟩, incR inc₁⟩, rfl⟩⟩

theorem step₂ (W : List Nat) :
    GcdStep A Q₀ 0 hf gA W .idle (fun _ => 0) (single t) (sR 1) (sR 2) .idle c₁ c₂ :=
  ⟨by unfold GcdRoles; decide, .inl ⟨[], .inc .refB .imm, c₁, rfl, rfl, rfl, t, rfl,
    ⟨rfl, rfl, fun _ => rfl, fun _ => rfl, retainR_env 1 inc₂ rr₂ sk₂ inv₂,
      ⟨tObjR 2, rfl, by decide⟩, incR inc₂⟩, rfl⟩⟩

/-! ### The state pair adopted with both slots `t` -/

def V₃ : AllocView := (VR 3).publish 0x1000 pairTT
def raw₃ : List (Nat × Nat) := [(0x1000, 24)].erase (0x1000, 24)
def s₃ : RunState :=
  ⟨⟨V₃, rdR 3, fun q => heldOf [(t, 3)] q + single 0x1000 q - pairTT.2.refs.count q, [], [], [],
      raw₃, [], [], []⟩,
    fun q => heldOf [(t, 2)] q + single 0x1000 q - pairTT.2.refs.count q,
    fun b => (b = (0x1000, 24) ∨ b ∉ [(0x1000, 24)] ++ []) ∧ b ∈ raw₃ ++ [], fun _ => False⟩

def c₃ : GcdCursor :=
  { c₂ with rest := wordL.drop 3, ra := none, rb := none, st := some (.live 0x1000 t t) }

theorem adopt_alloc :
    AllocStep A (fun q => pairTT.2.refs.count q) (single 0x1000) (sR 2).g s₃.g :=
  .adopt (by rw [pairTT_extent]; exact List.mem_singleton_self _)
    (by rw [pairTT_extent]; exact List.mem_singleton_self _) rfl (by decide) rfl (refs_le 3 (by omega))
    rfl rfl rfl rfl rfl rfl (by rw [pairTT_extent]; rfl) rfl trivial

theorem pair_objAt : ObjAt A (rdR 3) 0x1000 pairTT := by
  have hnd : (lB.map (·.1)).Nodup := by decide
  have hl : HeapListOK A lB := by decide
  have hm : ((0x1000 : Nat), pairTT) ∈ lB := by simp [lB]
  obtain ⟨hok, hwf, hen⟩ := hl.1 _ hm
  refine ObjAt.frame (rd := rdB) (fun x h1 h2 => ?_)
    (.of_encode hok hwf hen (readerOf_bytesAt hnd (fun q hq => (hl.1 q hq).2.1) hl.2.2 hm))
  rw [pairTT_extent] at h2
  exact setRcBytes_out (by omega)

theorem adopt_own (W : List Nat) (Ψ : RetPolicy) :
    OwnE_R A Ψ Q₀ Q 0 hf W .idle (fun q => pairTT.2.refs.count q) (single 0x1000) (sR 2) s₃ .idle :=
  .inl ⟨rfl, rfl, .alloc adopt_alloc (refs_le 2 (by omega)) rfl
    (fun b hb hn => by
      simp only [sR, List.append_nil, List.mem_singleton] at hb
      exact absurd hb hn)
    rfl rfl
    (fun x o h0 h1 => by
      have hx : x = 0x1000 := Classical.byContradiction fun hne => by
        simp only [s₃, V₃, AllocView.publish, hne, ↓reduceIte] at h1
        rw [show (sR 2).g.V.heap x = (VR 3).heap x from rfl, h1] at h0; cases h0
      subst hx
      simp only [s₃, V₃, AllocView.publish, ↓reduceIte, Option.some.injEq] at h1
      subst h1
      refine .inl ⟨pair_objAt, fun objs sc he y hy1 hy2 => ?_⟩
      cases he
      rw [pairTT_extent] at hy2
      simp [Layout.ctorObjsOff] at hy1
      omega)
    (fun _ _ hx _ _ => absurd hx.1 hx.2)
    rfl (GState.callIdle_nil rfl) rfl⟩

theorem step₃ (W : List Nat) :
    GcdStep A Q₀ 0 hf gA W .idle (fun q => pairTT.2.refs.count q) (single 0x1000) (sR 2) s₃ .idle
      c₂ c₃ :=
  ⟨by unfold GcdRoles; decide, .inl ⟨[], .adoptState, c₂, rfl, rfl, rfl, rfl, rfl, rfl,
    fun _ hb => by simp [c₂, c₁, c₀, GcdCursor.rawBlocks, GcdPair.block, GcdCursor.start,
      GcdCursor.afterRc] at hb,
    0x1000, t, t, hP, rfl, rfl, by decide,
    fun b hb hx => by
      have e : gA.heapOps ++ c₂.liveAddrs = [t, t, t, t] := by decide
      rw [e] at hb
      simp_all,
    ⟨adopt_alloc, rfl, rfl⟩, rfl, rfl⟩⟩

/-! ### The counts, read off the identity -/

def st₁ : RunStep := ⟨true, fun _ => 0, single t, sR 1⟩
def st₂ : RunStep := ⟨true, fun _ => 0, single t, sR 2⟩
def st₃ : RunStep := ⟨true, fun q => pairTT.2.refs.count q, single 0x1000, s₃⟩

/-- The spine over the first `k` edges of the prefix, `k ≤ 3`. -/
theorem spine (Ψ : RetPolicy) :
    GRunS.SeqOn A Ψ (PhaseR × GcdCursor) (GcdOwnE A Ψ Q₀ Q 0 hf gA) (GcdEnvE 0) Q (fun _ => False)
        0 hf [] (.idle, c₀) s₀ [st₁] (.idle, c₁) ∧
      GRunS.SeqOn A Ψ (PhaseR × GcdCursor) (GcdOwnE A Ψ Q₀ Q 0 hf gA) (GcdEnvE 0) Q
        (fun _ => False) 0 hf [] (.idle, c₀) s₀ [st₁, st₂] (.idle, c₂) ∧
      GRunS.SeqOn A Ψ (PhaseR × GcdCursor) (GcdOwnE A Ψ Q₀ Q 0 hf gA) (GcdEnvE 0) Q
        (fun _ => False) 0 hf [] (.idle, c₀) s₀ [st₁, st₂, st₃] (.idle, c₃) := by
  have e₁ : GcdOwnE A Ψ Q₀ Q 0 hf gA [] (.idle, c₀) (fun _ => 0) (single t) (sR 0) (sR 1)
      (.idle, c₁) := ⟨retainR_own 0 inc₁ rr₁ sk₁ inv₁ _ Ψ, step₁ _⟩
  have e₂ : GcdOwnE A Ψ Q₀ Q 0 hf gA ((sR 0).g.callW [] (sR 1).g) (.idle, c₁) (fun _ => 0)
      (single t) (sR 1) (sR 2) (.idle, c₂) := ⟨retainR_own 1 inc₂ rr₂ sk₂ inv₂ _ Ψ, step₂ _⟩
  have e₃ : GcdOwnE A Ψ Q₀ Q 0 hf gA ((sR 1).g.callW ((sR 0).g.callW [] (sR 1).g) (sR 2).g)
      (.idle, c₂) (fun q => pairTT.2.refs.count q) (single 0x1000) (sR 2) s₃ (.idle, c₃) :=
    ⟨adopt_own _ Ψ, step₃ _⟩
  have hc : ∀ (s : RunState), s.g.pend = [] → ∀ a, ¬ 0 < s.g.pend.count (.staleCheck 0 a) :=
    fun s h a => noCheck s h 0 a
  have o₁ := fun {W x} (h : GRunS.SeqOn A Ψ (PhaseR × GcdCursor) (GcdOwnE A Ψ Q₀ Q 0 hf gA)
      (GcdEnvE 0) Q (fun _ => False) 0 hf ((sR 0).g.callW [] (sR 1).g) (.idle, c₁) (sR 1) W x) =>
    GRunS.SeqOn.own e₁ (fun a h => absurd h (hc _ rfl a)) (fun h => absurd h (noWriter _ rfl _))
      (fun h => absurd h (noWriter _ rfl _)) h
  have o₂ := fun {W x} (h : GRunS.SeqOn A Ψ (PhaseR × GcdCursor) (GcdOwnE A Ψ Q₀ Q 0 hf gA)
      (GcdEnvE 0) Q (fun _ => False) 0 hf ((sR 1).g.callW ((sR 0).g.callW [] (sR 1).g) (sR 2).g)
      (.idle, c₂) (sR 2) W x) =>
    GRunS.SeqOn.own e₂ (fun a h => absurd h (hc _ rfl a)) (fun h => absurd h (noWriter _ rfl _))
      (fun h => absurd h (noWriter _ rfl _)) h
  refine ⟨o₁ (.done _ _ _), o₁ (o₂ (.done _ _ _)), o₁ (o₂ ?_)⟩
  exact .own e₃ (fun a h => absurd h (hc _ rfl a)) (fun h => absurd h (noWriter _ rfl _))
    (fun h => absurd h (noWriter _ rfl _)) (.done _ _ _)

theorem ht : gA.target = some t := by decide

/-- The identity at the entry: count 1, the cursor side 0, the ledger empty. -/
theorem cut₀ : GcdUnshCut gA t 1 [] (.idle, c₀) s₀ :=
  GcdUnshCut.start (o₀ := tObjR 1) entryR expandsL rfl

theorem own_all (l : List RunStep) (h : l ⊆ [st₁, st₂, st₃]) : ∀ st ∈ l, st.own = true := by
  intro st hst
  have := h hst
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl <;> rfl

/-- **The count goes above 1 where the retains land, read off the
identity** (`GcdUnshCut.count`, carried by `GcdTraceOn.seq_noSkips_of`):
after the first retain `t`'s count is 2, after the second 3, and after
the adoption still 3, now held by the pair's two slots; the ledger's
entries on `t` stay empty and no skip on `t` is logged. -/
theorem lent_counts (Ψ : RetPolicy) :
    (∃ o, (sR 1).g.V.heap t = some o ∧ o.1.rc = 2) ∧
    (∃ o, (sR 2).g.V.heap t = some o ∧ o.1.rc = 3) ∧
    (∃ o, s₃.g.V.heap t = some o ∧ o.1.rc = 3) ∧
    s₃.g.L.filter (fun e => decide (e.target = t)) = [] ∧
    ∃ logR, GRunS.SeqOn A Ψ (PhaseR × GcdCursor × List TempEv) (GcdProvOwnE A Ψ Q₀ Q 0 hf gA t)
        (GcdProvEnvE 0) Q (fun _ => False) 0 hf [] (.idle, c₀, []) s₀ [st₁, st₂, st₃]
        (.idle, c₃, [] ++ logR) ∧ tempEvSkips t logR = [] := by
  obtain ⟨h₁, h₂, h₃⟩ := spine Ψ
  have r := fun {tr : List RunStep} {xₑ : PhaseR × GcdCursor} (hs : tr ⊆ [st₁, st₂, st₃])
      (h : GRunS.SeqOn A Ψ (PhaseR × GcdCursor) (GcdOwnE A Ψ Q₀ Q 0 hf gA) (GcdEnvE 0) Q
        (fun _ => False) 0 hf [] (.idle, c₀) s₀ tr xₑ) =>
    GcdTraceOn.seq_noSkips_of h (own_all tr hs) ht (by decide) (by decide) cut₀ []
  obtain ⟨-, e₁, -⟩ := r (by simp) h₁
  obtain ⟨-, e₂, -⟩ := r (by simp) h₂
  obtain ⟨-, e₃, logR, hp, hsk⟩ := r (fun _ h => h) h₃
  obtain ⟨o₁, ho₁, hrc₁⟩ := e₁.count
  obtain ⟨o₂, ho₂, hrc₂⟩ := e₂.count
  obtain ⟨o₃, ho₃, hrc₃⟩ := e₃.count
  have p₁ : gcdPhi t c₁ = 1 := by decide
  have p₂ : gcdPhi t c₂ = 2 := by decide
  have p₃ : gcdPhi t c₃ = 2 := by decide
  dsimp only at hrc₁ hrc₂ hrc₃
  rw [p₁] at hrc₁; rw [p₂] at hrc₂; rw [p₃] at hrc₃
  exact ⟨⟨o₁, ho₁, by rw [hrc₁]; rfl⟩, ⟨o₂, ho₂, by rw [hrc₂]; rfl⟩, ⟨o₃, ho₃, by rw [hrc₃]; rfl⟩,
    e₃.ledger, logR, hp, hsk⟩

/-- The concrete heap agrees: the counts are the states' own, 2 and 3. -/
example : (sR 1).g.V.heap t = some (tObjR 2) ∧ (sR 2).g.V.heap t = some (tObjR 3) := ⟨rfl, rfl⟩

end LeanObjectModelTests.GcdUnshared
