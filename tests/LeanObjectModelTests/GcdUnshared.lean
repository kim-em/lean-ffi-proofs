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
`gA`; the entry `entryR`), at the lent reading: the call's own edges
read `t` as lent (`Q₀ = fun b => Q b ∧ b ≠ t`). The caller holds the one
reference (`hf t = 1`, `hf`), the entry count is 1 (`cut₀`) and the
ledger is empty (`s₀`). Two real words of a completed skeleton share their first
seven actions (`p7`), with whole retains: `wordL`, whose drops are all
whole (`expandsL`), and `wordF`, whose dividend's drop is a free
(`expandsF`). Each own edge
below is the runtime's step and the word's next action, at either word
(the cursors `c₀` to `c₇` at the tail `tl`):
1. `a`'s and `b`'s retains of `t`, `lean_inc_ref` at counts 1 and 2
   (`OwnStepS.prim`, `GcdIncOp`'s `.imm`; `step₁`, `step₂`);
2. the state pair's adoption with both slots `t` (`OwnStepS.alloc`,
   `AllocStep.adopt`; `step₃`);
3. its retirement to the call's raw token, its fields the division's
   dividend and divisor (`AllocStep.retire`, `retireState`; `step₄`);
4. its block's free (`AllocStep.free`, `freeState`; `step₅`);
5. the divisor's retain of `t` at count 3 and its whole drop at count 4
   (`GcdIncOp`'s `.imm`, `GcdDecOp`'s `.whole`, `PrimX.decRefLive`;
   `step₆`, `step₇`).

The edges' prefixes, each a `GRunS.SeqOn` spine, are `spine`'s.

- **The counts, read off the identity** (`lent_counts`). The identity
  (`GcdUnshCut.count`) is carried from the entry (`cut₀`) by
  `GcdTraceOn.seq_noSkips_of` over the one-, two- and three-edge
  prefixes on `wordL`. After `a`'s retain the count is 2 and after `b`'s
  it is 3, so it goes above 1 where the retains land. After the
  adoption it is still 3, two of the three references now held by the
  pair's slots. The ledger's entries on `t` stay empty, and no skip on
  `t` is logged.
- **The identity excludes a freeing drop of `t` at a reached cut**
  (`free_reached`). The seven-edge prefix on `wordF` (`spine`,
  `expandsF`) reaches the cut before the dividend's drop (`c₇`), the
  dividend and the divisor both `t`, and the identity carried there
  forces the count to 3
  (`free_excluded`, from `phiF`). A positive count alone would allow a
  count of 1 there, which satisfies the free's count guard
  (`GcdDecOp`'s `.free` asks for 1); at 3 that guard fails, so the free
  does not occur (`free_not`).
- **The divisor's retain and drop on the free word** (`div_counts`). On
  `wordF` the identity reads the count as 3 after the state's block's
  free, 4 after the divisor's retain and 3 after its whole drop.
- At the shared reading (`Q₀ = Q`) the two retains of `t` are not the
  call's edges: the own step's premise keeps a protected object's
  positive count, and they change it. So these prefixes do not run
  there.
-/

namespace LeanObjectModelTests.GcdUnshared

open LeanObjectModel
open LeanObjectModelTests.GcdProv (t gA hP pairTT pairTT_extent refs_le heldOf_succ noCheck
  noWriter)
open LeanObjectModelTests.GlobalInv (heldOf Check globalCount_of_check)
open LeanObjectModelTests.RelySteps (setRcBytes setRcBytes_at)

private abbrev A : AddrProfile := .aarch64_va48

/-! ## The words -/

/-- The first seven actions: both retains, the state's adoption,
retirement and free, the divisor's retain and drop. -/
def p7 : List GcdAct :=
  [.inc .refA .imm, .inc .refB .imm, .adoptState, .retireState, .freeState, .inc .divY .imm,
    .dec .divY .whole]

/-- The rest after the dividend's drop. -/
def tl₀ : List GcdAct :=
  [.bindRes, .retireRes, .dec .quot .whole, .initSlot0, .readopt, .inc .st0 .imm, .retireFinal,
    .dec .fin0 .whole, .retireZero, .linkZero, .freeFinal, .freeZero]

/-- The word with whole retains and drops. -/
def wordL : List GcdAct :=
  [.inc .refA .imm, .inc .refB .imm, .adoptState, .retireState, .freeState, .inc .divY .imm,
    .dec .divY .whole, .dec .divX .whole, .bindRes, .retireRes, .dec .quot .whole, .initSlot0,
    .readopt, .inc .st0 .imm, .retireFinal, .dec .fin0 .whole, .retireZero, .linkZero,
    .freeFinal, .freeZero]

/-- The word with whole retains, and the dividend's drop a free. -/
def wordF : List GcdAct :=
  [.inc .refA .imm, .inc .refB .imm, .adoptState, .retireState, .freeState, .inc .divY .imm,
    .dec .divY .whole, .dec .divX .free, .bindRes, .retireRes, .dec .quot .whole, .initSlot0,
    .readopt, .inc .st0 .imm, .retireFinal, .dec .fin0 .whole, .retireZero, .linkZero,
    .freeFinal, .freeZero]

theorem expandsL : GcdExpands (2 ^ 63) (2 ^ 63) [] wordL :=
  ⟨3, _, rfl, .cons (.retainA .imm) <| .cons (.retainB .imm) <| .cons .adoptState <|
    .cons .retireState <| .cons .freeState <| .cons (.retainDiv .imm) <|
    .cons (.dropDivisor .whole) <| .cons (.dropDividend .whole) <| .cons .publishScratch <|
    .cons .retireResult <| .cons (.dropQuot .whole) <| .cons .initSlot0 <| .cons .readoptResult <|
    .cons (.retainResult .imm) <| .cons .retireFinal <| .cons (.dropFinal0 .whole) <|
    .cons .retireZero <| .cons .linkZero <| .cons .freeFinal <| .cons .freeZero .nil⟩

/-- **The free word is a real expansion**, of the same skeleton. -/
theorem expandsF : GcdExpands (2 ^ 63) (2 ^ 63) [] wordF :=
  ⟨3, _, rfl, .cons (.retainA .imm) <| .cons (.retainB .imm) <| .cons .adoptState <|
    .cons .retireState <| .cons .freeState <| .cons (.retainDiv .imm) <|
    .cons (.dropDivisor .whole) <| .cons (.dropDividend .free) <| .cons .publishScratch <|
    .cons .retireResult <| .cons (.dropQuot .whole) <| .cons .initSlot0 <| .cons .readoptResult <|
    .cons (.retainResult .imm) <| .cons .retireFinal <| .cons (.dropFinal0 .whole) <|
    .cons .retireZero <| .cons .linkZero <| .cons .freeFinal <| .cons .freeZero .nil⟩

/-! ## The states -/

/-- `t`'s object at count `rc`: `2 ^ 63`, one limb. -/
def tObjR (rc : Int) : Obj :=
  (⟨rc, objectCsSz, 1, Layout.tagScalarArray⟩, .sarray 8 (bigNatBytes (2 ^ 63)))

def lR (rc : Int) : List (Nat × Obj) := [(t, tObjR rc)]

/-- The view at `t`'s count `rc`, with pending blocks `P` and blocks `B`. -/
def VP (rc : Int) (P B : List (Nat × Nat)) : AllocView := ⟨.ofList (lR rc), P, B⟩

/-- The view before the state's retirement: the pair's block `(0x1000, 24)` pending. -/
abbrev VR (rc : Int) : AllocView := VP rc [(0x1000, 24)] [(t, 32)]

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
      [(0x1000, 24)], [], [], []⟩, heldOf [(t, n)], (· = (0x1000, 24)), fun _ => False, none⟩

abbrev s₀ : RunState := sR 0

theorem tObjR_extent (rc : Int) : (tObjR rc).extent = 32 := rfl

/-- **The entry**: `t` the `Nat` `2 ^ 63` at count 1, nothing of the call's in flight. -/
theorem entryR : GcdEntry 0 gA s₀ := by
  have hN : IsNat s₀.g.V.heap t (2 ^ 63) := by
    unfold IsNat
    simp only [show ¬ SmallNat (2 ^ 63) from by decide, ↓reduceIte]
    exact ⟨⟨by decide, _, _, rfl, rfl, rfl⟩, by decide⟩
  exact ⟨by simp [ClosedEntry, GState.releasers, sR], by simp [sR], hN, hN⟩

/-! ## The count's primitives -/

theorem setRcBytes_out {rd : ByteReader} {rc : Int} {x : Nat} (h : x < 0x40 ∨ 0x44 ≤ x) :
    setRcBytes rd rc x = rd x := by
  simp only [setRcBytes]
  split
  · omega
  · rfl

theorem heap_ne {rc : Int} {P B : List (Nat × Nat)} {x : Nat} (h : x ≠ t) :
    (VP rc P B).heap x = none := by
  simp [VP, lR, LeanHeap.ofList, List.lookup, beq_false_of_ne h]

theorem apartP (rc : Int) {P B : List (Nat × Nat)} (hP : ∀ q ∈ P, t + 4 ≤ q.1 ∨ q.1 + q.2 ≤ t)
    (hB : B = [(t, 32)]) : (VP rc P B).CountApart t := by
  refine ⟨fun d od hd hne => ?_, hP, fun b hb hne => ?_⟩
  · rw [heap_ne hne] at hd; cases hd
  · simp only [VP, hB, List.mem_singleton] at hb; subst hb; exact absurd rfl hne

theorem countWordP (rc : Int) {P B : List (Nat × Nat)}
    (hP : ∀ q ∈ P, t + 4 ≤ q.1 ∨ q.1 + q.2 ≤ t) (hB : B = [(t, 32)]) (hr : RcRange rc) :
    CountWordAt A (VP rc P B) (rdR rc) t :=
  ⟨tObjR rc, rfl, by decide, hr, setRcBytes_at _ rc, by rw [tObjR_extent]; decide,
    fun _ => apartP rc hP hB⟩

/-- **A count update of `t`** writes its count word. -/
theorem rcUpdate {f : Int → Int} {rc rc' : Int} {P B : List (Nat × Nat)} (e : f rc = rc') :
    RcUpdate f t (VP rc P B) (rdR rc) (VP rc' P B) (rdR rc') := by
  refine ⟨tObjR rc, rfl, ?_, fun x hx => ?_, ?_⟩
  · show VP rc' P B = { VP rc P B with heap := (VP rc P B).heap.setRc t (f rc) }
    rw [e]
    simp only [VP, AllocView.mk.injEq, and_true]
    funext c
    by_cases h : c = t
    · subst h; rfl
    · simp [LeanHeap.setRc, LeanHeap.ofList, lR, List.lookup, h, beq_false_of_ne h]
  · simp only [rdR]
    rw [setRcBytes_out (by omega), setRcBytes_out (by omega)]
  · show BytesAt (rdR rc') t (rcBytes (f rc))
    rw [e]; exact setRcBytes_at _ _

theorem invR (n : Nat) (h : Check (lR ((n + 1 : Nat) : Int)) [(t, n + 1)] [] []) : (sR n).g.Inv :=
  ⟨globalCount_of_check h, fun _ h => by cases h⟩

/-- **The retain at count `n + 1` is a whole primitive of its domain.** -/
theorem retainR_env (n : Nat) (e : incRefN ((n + 1 : Nat) : Int) 1 = ((n + 2 : Nat) : Int))
    (hr : RcRange ((n + 1 : Nat) : Int)) (hs : incSkipped ((n + 1 : Nat) : Int) 1 = 0)
    (hinv : (sR (n + 1)).g.Inv) :
    EnvPrimX A (fun _ => 0) (single t) (sR n).g (sR (n + 1)).g := by
  have h := PrimX.incRefN (A := A) (s := (sR n).g) (o := tObjR ((n + 1 : Nat) : Int)) (n := 1)
    List.not_mem_nil rfl hr (countWordP _ (by decide) rfl hr) (fun _ _ _ => apartP _ (by decide) rfl)
    (by decide) (.inr (by simp only [tObjR]; omega)) (rcUpdate (f := fun rc => incRefN rc 1) e)
  rw [show (tObjR ((n + 1 : Nat) : Int)).1.rc = ((n + 1 : Nat) : Int) from rfl, hs] at h
  exact ⟨h, heldOf_succ (n + 1), rfl, hinv, rfl, rfl, rfl, rfl, rfl⟩

/-- The heap is changed at `t` alone, and a reference produced to `t` alone. -/
theorem only_t {H H' : LeanHeap} {p : Nat → Nat} (hH : ∀ x, x ≠ t → H' x = H x)
    (hp : ∀ x, x ≠ t → p x = 0) {x : Nat} (hx : H' x ≠ H x ∨ 0 < p x) : x = t :=
  Classical.byContradiction fun h => by
    rcases hx with hx | hx
    · exact hx (hH x h)
    · rw [hp x h] at hx; exact absurd hx (Nat.lt_irrefl 0)

/-- **The retain is an own edge of the call at the lent reading**: `t`'s
count changes, which the lent domain allows. -/
theorem retainR_own (n : Nat) (e : incRefN ((n + 1 : Nat) : Int) 1 = ((n + 2 : Nat) : Int))
    (hr : RcRange ((n + 1 : Nat) : Int)) (hs : incSkipped ((n + 1 : Nat) : Int) 1 = 0)
    (hinv : (sR (n + 1)).g.Inv) (W : List Nat) (Ψ : RetPolicy) :
    OwnE_R A Ψ Q₀ Q 0 hf W .idle (fun _ => 0) (single t) (sR n) (sR (n + 1)) .idle :=
  .inl ⟨rfl, rfl, .prim (retainR_env n e hr hs hinv) (fun _ _ hx _ _ => absurd hx.1 hx.2)
    (fun _ => Nat.zero_le _) (heldOf_succ n) (fun x hx => by
      have hx := only_t (fun x h => by simp only [sR]; rw [heap_ne h, heap_ne h])
        (fun x h => single_ne h) hx
      rw [hx]; exact .inr (.root (.inl (by simp [sR, heldOf, List.lookup]))))
    rfl rfl (GState.callIdle_nil rfl) rfl rfl⟩

theorem inc₁ : incRefN ((0 + 1 : Nat) : Int) 1 = ((0 + 2 : Nat) : Int) := by decide
theorem inc₂ : incRefN ((1 + 1 : Nat) : Int) 1 = ((1 + 2 : Nat) : Int) := by decide
theorem rr₁ : RcRange ((0 + 1 : Nat) : Int) := by unfold RcRange; decide
theorem rr₂ : RcRange ((1 + 1 : Nat) : Int) := by unfold RcRange; decide
theorem sk₁ : incSkipped ((0 + 1 : Nat) : Int) 1 = 0 := by decide
theorem sk₂ : incSkipped ((1 + 1 : Nat) : Int) 1 = 0 := by decide
theorem inv₁ : (sR 1).g.Inv := invR 1 (by decide)
theorem inv₂ : (sR 2).g.Inv := invR 2 (by decide)

/-! ## The cursors, at the tail `tl` -/

def c₀ (tl : List GcdAct) : GcdCursor := GcdCursor.start (p7 ++ tl)
def c₁ (tl : List GcdAct) : GcdCursor := { (c₀ tl).afterRc gA t true .refA with rest := (p7 ++ tl).drop 1 }
def c₂ (tl : List GcdAct) : GcdCursor := { (c₁ tl).afterRc gA t true .refB with rest := (p7 ++ tl).drop 2 }
def c₃ (tl : List GcdAct) : GcdCursor :=
  { c₂ tl with rest := (p7 ++ tl).drop 3, ra := none, rb := none, st := some (.live 0x1000 t t) }
def c₄ (tl : List GcdAct) : GcdCursor :=
  { c₃ tl with
    rest := (p7 ++ tl).drop 4
    st := some (.retired 0x1000 24)
    x := some t
    y := some t
    vals := some (2 ^ 63, 2 ^ 63) }
def c₅ (tl : List GcdAct) : GcdCursor := { c₄ tl with rest := (p7 ++ tl).drop 5, st := none }
def c₆ (tl : List GcdAct) : GcdCursor := { c₅ tl with rest := (p7 ++ tl).drop 6 }
def c₇ (tl : List GcdAct) : GcdCursor := { c₆ tl with rest := (p7 ++ tl).drop 7 }

/-- The cursors' roles at a tail, before each of the seven edges. -/
abbrev Roles (tl : List GcdAct) : Prop :=
  GcdRoles gA (c₀ tl) ∧ GcdRoles gA (c₁ tl) ∧ GcdRoles gA (c₂ tl) ∧ GcdRoles gA (c₃ tl) ∧
    GcdRoles gA (c₄ tl) ∧ GcdRoles gA (c₅ tl) ∧ GcdRoles gA (c₆ tl)

theorem rolesL : Roles (.dec .divX .whole :: tl₀) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (unfold GcdRoles; decide)

theorem rolesF : Roles (.dec .divX .free :: tl₀) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (unfold GcdRoles; decide)

/-! ## The retains and the adoption -/

theorem step₁ (tl : List GcdAct) (hR : Roles tl) (W : List Nat) :
    GcdStep A Q₀ 0 hf gA W .idle (fun _ => 0) (single t) (sR 0) (sR 1) .idle (c₀ tl) (c₁ tl) :=
  ⟨hR.1, .inl ⟨[], .inc .refA .imm, c₀ tl, rfl, rfl, rfl, t,
    rfl, ⟨rfl, rfl, fun _ => rfl, fun _ => rfl, retainR_env 0 inc₁ rr₁ sk₁ inv₁,
      ⟨tObjR 1, rfl, by decide⟩, rcUpdate (f := fun rc => incRefN rc 1) inc₁⟩, rfl⟩⟩

theorem step₂ (tl : List GcdAct) (hR : Roles tl) (W : List Nat) :
    GcdStep A Q₀ 0 hf gA W .idle (fun _ => 0) (single t) (sR 1) (sR 2) .idle (c₁ tl) (c₂ tl) :=
  ⟨hR.2.1, .inl ⟨[], .inc .refB .imm, c₁ tl, rfl, rfl, rfl, t,
    rfl, ⟨rfl, rfl, fun _ => rfl, fun _ => rfl, retainR_env 1 inc₂ rr₂ sk₂ inv₂,
      ⟨tObjR 2, rfl, by decide⟩, rcUpdate (f := fun rc => incRefN rc 1) inc₂⟩, rfl⟩⟩

/-- After the adoption: the pair published at `0x1000`, the call's two
references to `t` moved into its slots. -/
def V₃ : AllocView := (VR 3).publish 0x1000 pairTT
def raw₃ : List (Nat × Nat) := [(0x1000, 24)].erase (0x1000, 24)
def mt₃ : Nat × Nat → Prop := fun b => (b = (0x1000, 24) ∨ b ∉ [(0x1000, 24)] ++ []) ∧ b ∈ raw₃ ++ []
def s₃ : RunState :=
  ⟨⟨V₃, rdR 3, fun q => heldOf [(t, 3)] q + single 0x1000 q - pairTT.2.refs.count q, [], [], [],
      raw₃, [], [], []⟩,
    fun q => heldOf [(t, 2)] q + single 0x1000 q - pairTT.2.refs.count q, mt₃, fun _ => False, none⟩

theorem adopt_alloc :
    AllocStep A (fun q => pairTT.2.refs.count q) (single 0x1000) (sR 2).g s₃.g :=
  .adopt (by rw [pairTT_extent]; exact List.mem_singleton_self _)
    (by rw [pairTT_extent]; exact List.mem_singleton_self _) rfl (by decide) rfl
    (refs_le 3 (by omega)) rfl rfl rfl rfl rfl rfl (by rw [pairTT_extent]; rfl) rfl trivial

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
    rfl (GState.callIdle_nil rfl) rfl rfl rfl⟩

theorem step₃ (tl : List GcdAct) (hR : Roles tl) (W : List Nat) :
    GcdStep A Q₀ 0 hf gA W .idle (fun q => pairTT.2.refs.count q) (single 0x1000) (sR 2) s₃ .idle
      (c₂ tl) (c₃ tl) :=
  ⟨hR.2.2.1, .inl ⟨[], .adoptState, c₂ tl, rfl, rfl, rfl, rfl,
    rfl, rfl,
    fun _ hb => by simp [c₀, c₁, c₂, GcdCursor.rawBlocks, GcdPair.block, GcdCursor.start,
      GcdCursor.afterRc] at hb,
    0x1000, t, t, hP, rfl, rfl, by
      rw [show (c₂ tl).addrs gA = [t, t, t, t] from rfl]; decide,
    fun b hb hx => by
      have e : gA.heapOps ++ (c₂ tl).liveAddrs = [t, t, t, t] := rfl
      rw [e] at hb
      simp_all,
    ⟨adopt_alloc, rfl, rfl⟩, rfl, rfl⟩⟩

/-! ## The state's retirement and free -/

theorem refs_count (q : Nat) : pairTT.2.refs.count q = if q = t then 2 else 0 := by
  by_cases h : q = t
  · subst h; decide
  · rw [show (if q = t then 2 else 0) = 0 from by simp [h], List.count_eq_zero.2]
    intro hm
    have hm' : q ∈ ([t, t] : List Nat).filter (fun w => !decide (IsScalar w)) := hm
    have : q ∈ [t, t] := List.filter_sublist.subset hm'
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at this
    exact h this

/-- `heldOf [(t, n)]` at any address, by cases. -/
theorem heldOf_t (n q : Nat) : heldOf [(t, n)] q = if q = t then n else 0 := by
  by_cases h : q = t
  · subst h; simp [heldOf, List.lookup]
  · simp [heldOf, List.lookup, h, beq_false_of_ne h]

/-- After the retirement: the pair gone, its block the call's raw token
again, its two references to `t` the call's. -/
def raw₄ : List (Nat × Nat) := [(0x1000, 24)]
def mt₄ : Nat × Nat → Prop := fun b => (mt₃ b ∨ b ∉ raw₃ ++ []) ∧ b ∈ raw₄ ++ []
def s₄ : RunState :=
  ⟨⟨VR 3, rdR 3, heldOf [(t, 3)], [], [], [], raw₄, [], [], []⟩, heldOf [(t, 2)], mt₄,
    fun _ => False, none⟩

theorem retire_V : (VR 3) = V₃.retire 0x1000 pairTT.extent := by
  rw [pairTT_extent]
  simp only [VP, V₃, AllocView.retire, AllocView.publish, AllocView.mk.injEq]
  refine ⟨?_, by decide, by decide⟩
  funext c
  by_cases h : c = 0x1000
  · subst h; rfl
  · simp [LeanHeap.erase, h]

theorem held₄ : heldOf [(t, 3)] = fun q => (fun q => heldOf [(t, 3)] q + single 0x1000 q -
    pairTT.2.refs.count q) q + pairTT.2.refs.count q - single 0x1000 q := by
  funext q
  simp only [heldOf_t, refs_count, single]
  by_cases h : q = t
  · subst h; decide
  · by_cases h' : q = 0x1000
    · subst h'; decide
    · simp [h, h']

theorem mine₄ : heldOf [(t, 2)] = fun q => (fun q => heldOf [(t, 2)] q + single 0x1000 q -
    pairTT.2.refs.count q) q + pairTT.2.refs.count q - single 0x1000 q := by
  funext q
  simp only [heldOf_t, refs_count, single]
  by_cases h : q = t
  · subst h; decide
  · by_cases h' : q = 0x1000
    · subst h'; decide
    · simp [h, h']

theorem retire_alloc :
    AllocStep A (single 0x1000) (fun q => pairTT.2.refs.count q) s₃.g s₄.g :=
  .retire (o := pairTT) rfl rfl (by decide) (by rw [pairTT_extent]; decide) (StaleOnly.nil _)
    (fun _ h => by cases h) retire_V rfl held₄ rfl rfl rfl (by rw [pairTT_extent]; rfl) rfl
    pair_objAt

theorem retire_own (W : List Nat) (Ψ : RetPolicy) :
    OwnE_R A Ψ Q₀ Q 0 hf W .idle (single 0x1000) (fun q => pairTT.2.refs.count q) s₃ s₄ .idle :=
  .inl ⟨rfl, rfl, .alloc retire_alloc
    (fun q => by
      simp only [s₃, heldOf_t, refs_count, single]
      by_cases h : q = 0x1000
      · subst h; decide
      · simp [h])
    mine₄
    (fun b hb _ => by simp [s₃, raw₃] at hb)
    rfl rfl
    (fun x o h0 h1 => by
      by_cases h : x = t
      · subst h; rw [show s₃.g.V.heap t = some (tObjR 3) from rfl] at h0; cases h0
      · rw [show s₄.g.V.heap x = (VR 3).heap x from rfl, heap_ne h] at h1; cases h1)
    (fun _ _ hx _ _ => absurd hx.1 hx.2)
    rfl (GState.callIdle_nil rfl) rfl rfl rfl⟩

theorem mt₄_blk : mt₄ (0x1000, 24) := by simp [mt₄, mt₃, raw₃, raw₄]

theorem gcdVal₃ : GcdVal s₃.g.V.heap t (2 ^ 63) := ⟨⟨by decide, _, _, rfl, rfl, rfl⟩, by decide⟩

theorem step₄ (tl : List GcdAct) (hR : Roles tl) (W : List Nat) :
    GcdStep A Q₀ 0 hf gA W .idle (single 0x1000) (fun q => pairTT.2.refs.count q) s₃ s₄ .idle
      (c₃ tl) (c₄ tl) := by
  refine ⟨hR.2.2.2.1, .inl ⟨[], .retireState, c₃ tl, rfl, rfl, rfl,
    rfl, rfl, retire_alloc, ?_, rfl, rfl, 0x1000, t, t, pairTT, rfl, rfl, rfl, rfl, rfl,
    by rw [pairTT_extent]; exact mt₄_blk, ?_, 2 ^ 63, 2 ^ 63, gcdVal₃, gcdVal₃, ?_⟩⟩
  · intro blk hb
    simp [c₀, c₁, c₂, c₃, GcdCursor.rawBlocks, GcdPair.block, GcdCursor.start, GcdCursor.afterRc] at hb
  · intro b hb hx
    have e : gA.heapOps ++ (c₃ tl).liveAddrs = [t, t, 0x1000, t, t] := rfl
    rw [e] at hb
    simp_all
  · rw [pairTT_extent]; rfl

/-- After the free: the block erased from the raw blocks and the pending ones. -/
def mt₅ : Nat × Nat → Prop := fun b => (mt₄ b ∨ b ∉ raw₄ ++ []) ∧ b ∈ ([] : List (Nat × Nat)) ++ []
def s₅ : RunState :=
  ⟨⟨VP 3 [] [(t, 32)], rdR 3, heldOf [(t, 3)], [], [], [], [], [], [], []⟩, heldOf [(t, 2)], mt₅,
    fun _ => False, none⟩

theorem free_alloc : AllocStep A (fun _ => 0) (fun _ => 0) s₄.g s₅.g :=
  .free (p := 0x1000) (n := 24) (.inl (by decide)) (by decide) rfl (fun _ _ => rfl) rfl rfl rfl rfl rfl rfl

theorem free_own (W : List Nat) (Ψ : RetPolicy) :
    OwnE_R A Ψ Q₀ Q 0 hf W .idle (fun _ => 0) (fun _ => 0) s₄ s₅ .idle :=
  .inl ⟨rfl, rfl, .alloc free_alloc (fun _ => Nat.zero_le _) (by funext q; simp [s₄, s₅])
    (fun b hb hn => by
      simp only [s₄, raw₄, List.append_nil, List.mem_singleton] at hb
      subst hb; exact absurd mt₄_blk hn)
    rfl rfl
    (fun x o h0 h1 => by
      rw [show s₅.g.V.heap x = s₄.g.V.heap x from rfl, h0] at h1; cases h1)
    (fun _ _ hx _ _ => absurd hx.1 hx.2)
    rfl (GState.callIdle_nil rfl) rfl rfl rfl⟩

theorem step₅ (tl : List GcdAct) (hR : Roles tl) (W : List Nat) :
    GcdStep A Q₀ 0 hf gA W .idle (fun _ => 0) (fun _ => 0) s₄ s₅ .idle (c₄ tl) (c₅ tl) := by
  refine ⟨hR.2.2.2.2.1, .inl ⟨[], .freeState, c₄ tl, rfl, rfl, rfl,
    rfl, rfl, free_alloc, fun _ => rfl, fun _ => rfl, rfl, ?_, 0x1000, 24, rfl, ?_, rfl, rfl, rfl⟩⟩
  · intro b hb _
    have e : gA.heapOps ++ (c₄ tl).liveAddrs = [t, t, t, t] := rfl
    rw [e] at hb
    have hb : b = t := by simpa using hb
    subst hb
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ _ _ _ => rfl, rfl⟩
  · intro blk hb hx
    simp [c₀, c₁, c₂, c₃, c₄, GcdCursor.rawBlocks, GcdPair.block, GcdCursor.start, GcdCursor.afterRc] at hb
    exact absurd (by simp [hb]) hx

/-! ## The divisor's retain and drop -/

def s₆ : RunState :=
  ⟨⟨VP 4 [] [(t, 32)], rdR 4, heldOf [(t, 4)], [], [], [], [], [], [], []⟩, heldOf [(t, 3)], mt₅,
    fun _ => False, none⟩

def s₇ : RunState :=
  ⟨⟨VP 3 [] [(t, 32)], rdR 3, heldOf [(t, 3)], [], [], [], [], [], [], []⟩, heldOf [(t, 2)], mt₅,
    fun _ => False, none⟩

theorem inv₆ : s₆.g.Inv := ⟨globalCount_of_check (l := lR 4) (hl := [(t, 4)]) (by decide),
  fun _ h => by cases h⟩
theorem inv₇ : s₇.g.Inv := ⟨globalCount_of_check (l := lR 3) (hl := [(t, 3)]) (by decide),
  fun _ h => by cases h⟩

theorem inc₃ : incRefN 3 1 = 4 := by decide

theorem retainY_env : EnvPrimX A (fun _ => 0) (single t) s₅.g s₆.g :=
  ⟨.incRefN (o := tObjR 3) (n := 1) List.not_mem_nil rfl (by unfold RcRange; decide)
      (countWordP _ (by decide) rfl (by unfold RcRange; decide))
      (fun _ _ _ => apartP _ (by decide) rfl) (by decide) (.inr (by decide)) (rcUpdate (f := fun rc => incRefN rc 1) inc₃),
    heldOf_succ 3, rfl, inv₆, rfl, rfl, rfl, rfl, rfl⟩

theorem retainY_own (W : List Nat) (Ψ : RetPolicy) :
    OwnE_R A Ψ Q₀ Q 0 hf W .idle (fun _ => 0) (single t) s₅ s₆ .idle :=
  .inl ⟨rfl, rfl, .prim retainY_env (fun _ _ hx _ _ => absurd hx.1 hx.2)
    (fun _ => Nat.zero_le _) (heldOf_succ 2) (fun x hx => by
      have hx := only_t (fun x h => by simp only [s₅, s₆]; rw [heap_ne h, heap_ne h])
        (fun x h => single_ne h) hx
      rw [hx]; exact .inr (.root (.inl (by simp [s₅, heldOf, List.lookup]))))
    rfl rfl (GState.callIdle_nil rfl) rfl rfl⟩

theorem step₆ (tl : List GcdAct) (hR : Roles tl) (W : List Nat) :
    GcdStep A Q₀ 0 hf gA W .idle (fun _ => 0) (single t) s₅ s₆ .idle (c₅ tl) (c₆ tl) :=
  ⟨hR.2.2.2.2.2.1, .inl ⟨[], .inc .divY .imm, c₅ tl, rfl, rfl, rfl, t,
    rfl, ⟨rfl, rfl, fun _ => rfl, fun _ => rfl, retainY_env, ⟨tObjR 3, rfl, by decide⟩,
      rcUpdate (f := fun rc => incRefN rc 1) inc₃⟩, rfl⟩⟩

theorem dec₄ : decRef 4 = some 3 := by decide

/-- `heldOf [(t, n + 1)]` less one reference to `t` is `heldOf [(t, n)]`. -/
theorem heldOf_pred (n : Nat) : heldOf [(t, n)] = fun q => heldOf [(t, n + 1)] q + 0 - single t q := by
  funext q
  simp only [heldOf_t, single]
  by_cases h : q = t <;> simp [h]

theorem dropY_env : EnvPrimX A (single t) (fun _ => 0) s₆.g s₇.g :=
  ⟨.decRefLive (o := tObjR 4) (by decide) rfl dec₄
      (countWordP _ (by decide) rfl (by unfold RcRange; decide))
      ⟨tObjR 4, 3, rfl, dec₄, rcUpdate (f := fun _ => 3) rfl⟩,
    heldOf_pred 3, rfl, inv₇, rfl, rfl, rfl, rfl, rfl⟩

theorem dropY_own (W : List Nat) (Ψ : RetPolicy) :
    OwnE_R A Ψ Q₀ Q 0 hf W .idle (single t) (fun _ => 0) s₆ s₇ .idle :=
  .inl ⟨rfl, rfl, .prim dropY_env (fun _ _ hx _ _ => absurd hx.1 hx.2)
    (fun q => by
      simp only [s₆, heldOf_t, single]
      by_cases h : q = t <;> simp [h])
    (heldOf_pred 2) (fun x hx => by
      have hx := only_t (fun x h => by simp only [s₆, s₇]; rw [heap_ne h, heap_ne h])
        (fun _ _ => rfl) hx
      rw [hx]; exact .inr (.root (.inl (by simp [s₆, heldOf, List.lookup]))))
    rfl rfl (GState.callIdle_nil rfl) rfl rfl⟩

theorem setRc_VP : (VP 3 [] [(t, 32)]).heap = (VP 4 [] [(t, 32)]).heap.setRc t 3 := by
  have := (rcUpdate (f := fun _ => (3 : Int)) (rc := 4) (P := []) (B := [(t, 32)]) rfl)
  obtain ⟨o, ho, hV, -, -⟩ := this
  rw [hV]

theorem step₇ (tl : List GcdAct) (hR : Roles tl) (W : List Nat) :
    GcdStep A Q₀ 0 hf gA W .idle (single t) (fun _ => 0) s₆ s₇ .idle (c₆ tl) (c₇ tl) :=
  ⟨hR.2.2.2.2.2.2, .inl ⟨[], .dec .divY .whole, c₆ tl, rfl, rfl, rfl, t,
    rfl, ⟨rfl, rfl, fun _ => rfl, fun _ => rfl, dropY_env, tObjR 4, 3, rfl, dec₄, .inl (by decide),
      setRc_VP⟩, rfl⟩⟩

/-! ## The spines -/

theorem noCheck' (s : RunState) (h : s.g.pend = []) :
    ∀ a, 0 < s.g.pend.count (.staleCheck 0 a) → False := fun a ha => noCheck s h 0 a ha

/-- The prefix's steps. -/
def st₁ : RunStep := ⟨true, fun _ => 0, single t, sR 1⟩
def st₂ : RunStep := ⟨true, fun _ => 0, single t, sR 2⟩
def st₃ : RunStep := ⟨true, fun q => pairTT.2.refs.count q, single 0x1000, s₃⟩
def st₄ : RunStep := ⟨true, single 0x1000, fun q => pairTT.2.refs.count q, s₄⟩
def st₅ : RunStep := ⟨true, fun _ => 0, fun _ => 0, s₅⟩
def st₆ : RunStep := ⟨true, fun _ => 0, single t, s₆⟩
def st₇ : RunStep := ⟨true, single t, fun _ => 0, s₇⟩

abbrev Spine (Ψ : RetPolicy) (W : List Nat) (x : PhaseR × GcdCursor) (s : RunState)
    (tr : List RunStep) (xₑ : PhaseR × GcdCursor) : Prop :=
  GRunS.SeqOn A Ψ (PhaseR × GcdCursor) (GcdOwnE A Ψ Q₀ Q 0 hf gA) (GcdEnvE 0) Q (fun _ => False)
    0 hf W x s tr xₑ

/-- One own edge on an idle state with nothing pending, prepended. -/
theorem cons {Ψ : RetPolicy} {W : List Nat} {x x₁ xₑ : PhaseR × GcdCursor} {c p : Nat → Nat}
    {s s₁ : RunState} {tr : List RunStep} (hs : s.g.pend = [])
    (e : GcdOwnE A Ψ Q₀ Q 0 hf gA W x c p s s₁ x₁)
    (h : Spine Ψ (s.g.callW W s₁.g) x₁ s₁ tr xₑ) : Spine Ψ W x s (⟨true, c, p, s₁⟩ :: tr) xₑ :=
  .own e (fun a ha => (noCheck' s hs a ha).elim) (fun h => absurd h (noWriter _ hs _))
    (fun h => absurd h (noWriter _ hs _)) h

/-- **The spines over the one-, two-, three-, five-, six- and seven-edge
prefixes**, at the tail `tl`. -/
theorem spine (Ψ : RetPolicy) (tl : List GcdAct) (hR : Roles tl) :
    Spine Ψ [] (.idle, c₀ tl) s₀ [st₁] (.idle, c₁ tl) ∧
      Spine Ψ [] (.idle, c₀ tl) s₀ [st₁, st₂] (.idle, c₂ tl) ∧
      Spine Ψ [] (.idle, c₀ tl) s₀ [st₁, st₂, st₃] (.idle, c₃ tl) ∧
      Spine Ψ [] (.idle, c₀ tl) s₀ [st₁, st₂, st₃, st₄, st₅] (.idle, c₅ tl) ∧
      Spine Ψ [] (.idle, c₀ tl) s₀ [st₁, st₂, st₃, st₄, st₅, st₆] (.idle, c₆ tl) ∧
      Spine Ψ [] (.idle, c₀ tl) s₀ [st₁, st₂, st₃, st₄, st₅, st₆, st₇] (.idle, c₇ tl) := by
  have e₁ := fun W => (⟨retainR_own 0 inc₁ rr₁ sk₁ inv₁ W Ψ, step₁ tl hR W⟩ :
    GcdOwnE A Ψ Q₀ Q 0 hf gA W (.idle, c₀ tl) _ _ (sR 0) (sR 1) (.idle, c₁ tl))
  have e₂ := fun W => (⟨retainR_own 1 inc₂ rr₂ sk₂ inv₂ W Ψ, step₂ tl hR W⟩ :
    GcdOwnE A Ψ Q₀ Q 0 hf gA W (.idle, c₁ tl) _ _ (sR 1) (sR 2) (.idle, c₂ tl))
  have e₃ := fun W => (⟨adopt_own W Ψ, step₃ tl hR W⟩ :
    GcdOwnE A Ψ Q₀ Q 0 hf gA W (.idle, c₂ tl) _ _ (sR 2) s₃ (.idle, c₃ tl))
  have e₄ := fun W => (⟨retire_own W Ψ, step₄ tl hR W⟩ :
    GcdOwnE A Ψ Q₀ Q 0 hf gA W (.idle, c₃ tl) _ _ s₃ s₄ (.idle, c₄ tl))
  have e₅ := fun W => (⟨free_own W Ψ, step₅ tl hR W⟩ :
    GcdOwnE A Ψ Q₀ Q 0 hf gA W (.idle, c₄ tl) _ _ s₄ s₅ (.idle, c₅ tl))
  have e₆ := fun W => (⟨retainY_own W Ψ, step₆ tl hR W⟩ :
    GcdOwnE A Ψ Q₀ Q 0 hf gA W (.idle, c₅ tl) _ _ s₅ s₆ (.idle, c₆ tl))
  have e₇ := fun W => (⟨dropY_own W Ψ, step₇ tl hR W⟩ :
    GcdOwnE A Ψ Q₀ Q 0 hf gA W (.idle, c₆ tl) _ _ s₆ s₇ (.idle, c₇ tl))
  exact ⟨cons rfl (e₁ _) (.done _ _ _), cons rfl (e₁ _) (cons rfl (e₂ _) (.done _ _ _)),
    cons rfl (e₁ _) (cons rfl (e₂ _) (cons rfl (e₃ _) (.done _ _ _))),
    cons rfl (e₁ _) (cons rfl (e₂ _) (cons rfl (e₃ _) (cons rfl (e₄ _)
      (cons rfl (e₅ _) (.done _ _ _))))),
    cons rfl (e₁ _) (cons rfl (e₂ _) (cons rfl (e₃ _) (cons rfl (e₄ _)
      (cons rfl (e₅ _) (cons rfl (e₆ _) (.done _ _ _)))))),
    cons rfl (e₁ _) (cons rfl (e₂ _) (cons rfl (e₃ _) (cons rfl (e₄ _)
      (cons rfl (e₅ _) (cons rfl (e₆ _) (cons rfl (e₇ _) (.done _ _ _)))))))⟩

theorem ht : gA.target = some t := by decide

/-- The identity at the entry: count 1, the cursor side 0, the ledger empty. -/
theorem cut₀ {tl : List GcdAct} (hx : GcdExpands gA.xa gA.xb [] (p7 ++ tl)) :
    GcdUnshCut gA t 1 [] (.idle, c₀ tl) s₀ :=
  GcdUnshCut.start (o₀ := tObjR 1) entryR hx rfl

/-- The identity carried along a prefix whose steps are the call's. -/
theorem carried {Ψ : RetPolicy} {tl : List GcdAct} {tr : List RunStep} {xₑ : PhaseR × GcdCursor}
    (hx : GcdExpands gA.xa gA.xb [] (p7 ++ tl)) (hseq : ∀ st ∈ tr, st.own = true)
    (h : Spine Ψ [] (.idle, c₀ tl) s₀ tr xₑ) :
    GcdUnshCut gA t 1 [] xₑ (RunStep.last s₀ tr) ∧
    ∃ logR, GRunS.SeqOn A Ψ (PhaseR × GcdCursor × List TempEv) (GcdProvOwnE A Ψ Q₀ Q 0 hf gA t)
        (GcdProvEnvE 0) Q (fun _ => False) 0 hf [] (.idle, c₀ tl, []) s₀ tr
        (xₑ.1, xₑ.2, [] ++ logR) ∧ tempEvSkips t logR = [] := by
  obtain ⟨-, he, hlog⟩ := GcdTraceOn.seq_noSkips_of h hseq ht (by decide) (by decide) (cut₀ hx) []
  exact ⟨he, hlog⟩

/-! ## The counts, read off the identity -/

/-- The whole word's tail after the prefix. -/
abbrev tlL : List GcdAct := .dec .divX .whole :: tl₀

/-- **The count goes above 1 where the retains land, read off the
identity** (`GcdUnshCut.count`, carried by `GcdTraceOn.seq_noSkips_of`):
after `a`'s retain `t`'s count is 2, after `b`'s 3, and after the
adoption still 3, two of the three references now held by the pair's
slots; the ledger's
entries on `t` stay empty and no skip on `t` is logged. -/
theorem lent_counts (Ψ : RetPolicy) :
    (∃ o, (sR 1).g.V.heap t = some o ∧ o.1.rc = 2) ∧
    (∃ o, (sR 2).g.V.heap t = some o ∧ o.1.rc = 3) ∧
    (∃ o, s₃.g.V.heap t = some o ∧ o.1.rc = 3) ∧
    s₃.g.L.filter (fun e => decide (e.target = t)) = [] ∧
    ∃ logR, GRunS.SeqOn A Ψ (PhaseR × GcdCursor × List TempEv) (GcdProvOwnE A Ψ Q₀ Q 0 hf gA t)
        (GcdProvEnvE 0) Q (fun _ => False) 0 hf [] (.idle, c₀ tlL, []) s₀ [st₁, st₂, st₃]
        (.idle, c₃ tlL, [] ++ logR) ∧ tempEvSkips t logR = [] := by
  obtain ⟨h₁, h₂, h₃, -⟩ := spine Ψ tlL rolesL
  have hx : GcdExpands gA.xa gA.xb [] (p7 ++ tlL) := expandsL
  obtain ⟨e₁, -⟩ := carried hx (fun _ h => by simp [st₁] at h; subst h; rfl) h₁
  obtain ⟨e₂, -⟩ := carried hx (fun _ h => by
    simp [st₁, st₂] at h; rcases h with rfl | rfl <;> rfl) h₂
  obtain ⟨e₃, logR, hp, hsk⟩ := carried hx (fun _ h => by
    simp [st₁, st₂, st₃] at h; rcases h with rfl | rfl | rfl <;> rfl) h₃
  obtain ⟨o₁, ho₁, hrc₁⟩ := e₁.count
  obtain ⟨o₂, ho₂, hrc₂⟩ := e₂.count
  obtain ⟨o₃, ho₃, hrc₃⟩ := e₃.count
  have p₁ : gcdPhi t (c₁ tlL) = 1 := by decide
  have p₂ : gcdPhi t (c₂ tlL) = 2 := by decide
  have p₃ : gcdPhi t (c₃ tlL) = 2 := by decide
  dsimp only at hrc₁ hrc₂ hrc₃
  rw [p₁] at hrc₁; rw [p₂] at hrc₂; rw [p₃] at hrc₃
  exact ⟨⟨o₁, ho₁, by rw [hrc₁]; rfl⟩, ⟨o₂, ho₂, by rw [hrc₂]; rfl⟩, ⟨o₃, ho₃, by rw [hrc₃]; rfl⟩,
    e₃.ledger, logR, hp, hsk⟩

/-- The concrete heap agrees: the counts are the states' own, 2 and 3. -/
example : (sR 1).g.V.heap t = some (tObjR 2) ∧ (sR 2).g.V.heap t = some (tObjR 3) := ⟨rfl, rfl⟩

/-! ## The freeing drop excluded -/

/-- The free word's tail after the prefix. -/
abbrev tlF : List GcdAct := .dec .divX .free :: tl₀

/-- The cut before the dividend's drop: the state retired and freed,
its fields the dividend and the divisor, both `t`. -/
abbrev curF : GcdCursor := c₇ tlF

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

/-- **The free is excluded at the reached cut**: the seven-edge prefix on
the free word, from the entry, reaches the cut before the dividend's drop
with the identity, at which `t`'s count is 3 and no free of `t` occurs. -/
theorem free_reached (Ψ : RetPolicy) :
    GcdUnshCut gA t 1 [] (.idle, curF) s₇ ∧ (∃ o, s₇.g.V.heap t = some o ∧ o.1.rc = 3) ∧
      ∀ {s' : RunState} {φ' : PhaseR} {W : List Nat} {c p : Nat → Nat},
        ¬ GcdDecOp A 0 gA t hf W .idle c p s₇ s' φ' .free := by
  obtain ⟨-, -, -, -, -, h₇⟩ := spine Ψ tlF rolesF
  obtain ⟨e, -⟩ := carried expandsF (fun _ h => by
    simp [st₁, st₂, st₃, st₄, st₅, st₆, st₇] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl) h₇
  exact ⟨e, free_excluded e, free_not e⟩

/-- **The divisor's retain and drop, read off the identity**: on the way
to that cut, after the state's free `t`'s count is 3, after the
divisor's retain 4 (its window's one outstanding retain, `gcdY`), and
after its drop 3. -/
theorem div_counts (Ψ : RetPolicy) :
    (∃ o, s₅.g.V.heap t = some o ∧ o.1.rc = 3) ∧ (∃ o, s₆.g.V.heap t = some o ∧ o.1.rc = 4) ∧
      (∃ o, s₇.g.V.heap t = some o ∧ o.1.rc = 3) := by
  obtain ⟨-, -, -, h₅, h₆, h₇⟩ := spine Ψ tlF rolesF
  have hs : ∀ l : List RunStep, l ⊆ [st₁, st₂, st₃, st₄, st₅, st₆, st₇] → ∀ st ∈ l, st.own = true :=
    fun l hl st hst => by
      have := hl hst
      simp [st₁, st₂, st₃, st₄, st₅, st₆, st₇] at this
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  obtain ⟨e₅, -⟩ := carried expandsF (hs _ (by simp)) h₅
  obtain ⟨e₆, -⟩ := carried expandsF (hs _ (by simp)) h₆
  obtain ⟨e₇, -⟩ := carried expandsF (hs _ (fun _ h => h)) h₇
  obtain ⟨o₅, ho₅, hrc₅⟩ := e₅.count
  obtain ⟨o₆, ho₆, hrc₆⟩ := e₆.count
  obtain ⟨o₇, ho₇, hrc₇⟩ := e₇.count
  have p₅ : gcdPhi t (c₅ tlF) = 2 := by decide
  have p₆ : gcdPhi t (c₆ tlF) = 3 := by decide
  have p₇ : gcdPhi t (c₇ tlF) = 2 := by decide
  dsimp only at hrc₅ hrc₆ hrc₇
  rw [p₅] at hrc₅; rw [p₆] at hrc₆; rw [p₇] at hrc₇
  exact ⟨⟨o₅, ho₅, by rw [hrc₅]; rfl⟩, ⟨o₆, ho₆, by rw [hrc₆]; rfl⟩, ⟨o₇, ho₇, by rw [hrc₇]; rfl⟩⟩

end LeanObjectModelTests.GcdUnshared
