/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.GlobalInv
import LeanObjectModelTests.RelySteps
import LeanObjectModelTests.DecTraceKit
import LeanObjectModelTests.DecWitness

/-!
# The decimal split path's holders charged, at a reached cut (DEC-PROVENANCE)

`LeanObjectModel/DecCharged.lean`'s provenance on real edges.
- **The input** `x₄ = 10^4608 - 1`: 240 limbs; the power table reaches
  `10^4608`, so the top quotient is zero and the tracked call first takes
  the `.basecaseLt` branch (`skel`). Proved in the kernel; the input was
  chosen with a Python mirror of `decSkel`, which nothing here relies on.
- **The segment**: seven own edges of the call's from the real entry
  (`entry`, `expands`, `disc`), at the persistent reading (`a` at count
  0, `Q₀ = Q`): the export's retain (`incSkip`), the root accumulator,
  the zero, the pair `(zero, a)`'s adoption (the call's references to the
  zero and to `a` consumed into it), the zero's retain (1 to 2, reached
  through the pair), the remainder's retain and the pair's retirement
  (its references returned). The raw blocks are the call's tokens at
  entry, each holding the object it is adopted as.
- **The provenance**: `DecChargedCuts.of_inv` charges the first four
  edges (`chargedA`, `cutA`). At the pair's adoption the holder list is
  nonempty and charges the log's one unspent retain (`holderA`); at the
  cut the entry reaches (`reachedA`) a log without it and one doubled are
  rejected (`not_chargedA_nil`, `not_chargedA_twice`). From that cut's
  invariants each later edge is charged in turn on one chain
  (`charged_edge`), with the provenance before and after each and its
  exact log; just before the retirement the pair's slot is the second
  of the call's two references to `a`, just after it is a direct one,
  the log unchanged (`handover`). `DecTraceOn.holders_charged` is applied to
  `tests/LeanObjectModelTests/DecWitness.lean`'s full trace.
-/

namespace LeanObjectModelTests.DecCharged

open LeanObjectModel LeanObjectModelTests LeanObjectModelTests.GlobalInv

private abbrev A : AddrProfile := .aarch64_va48

/-! ## The input -/

/-- The input: `10^4608 - 1`, 240 limbs; the power table reaches `10^4608`, so the
top quotient is zero and the tracked call first takes the `.basecaseLt` branch. -/
@[irreducible] def x₄ : Nat := 10 ^ 4608 - 1

theorem limbs : decLimbs x₄ = 240 := by decide +kernel
theorem split : decSplitDigits ≤ decLimbs x₄ := by decide +kernel
theorem bytes_len : (bigNatBytes x₄).length = 1920 := by decide +kernel
theorem skel : decSkel x₄ =
    [.retainA .export, .allocAcc,
     .allocZero, .adoptPair .basecaseLt, .retainZero, .retainA .remProj, .retirePair .basecaseLt,
     .dropZeroSlot, .dropA .pairSlot1, .freePair .basecaseLt, .dropZeroProj,
     .dropA .dividend, .fill 0, .fill 0, .fill 0, .fill 0] := by
  decide +kernel

/-- A fill of length 0's actions. -/
abbrev fill0 : List DecAct := DecAct.fillAlloc 0 :: .fillStart :: List.replicate 0 .fillStore ++ [.fillFinish]

/-- The matched word: the export's retain and the remainder's each a skip at the persistent
count, the drops whole decrements. -/
def wordC : List DecAct :=
  [.incSkip] ++ ([.accAlloc] ++ ([.zeroAlloc] ++ ([.adoptPair .basecaseLt] ++ ([.zeroInc] ++
    ([.incSkip] ++ ([.retirePair] ++ ([.zeroDecSlot] ++ ([.decWhole .pairSlot1] ++ ([.freePair] ++
    ([.zeroDecProj] ++ ([.decWhole .dividend] ++ (fill0 ++ (fill0 ++ (fill0 ++ (fill0 ++
    [])))))))))))))))

theorem expands : DecExpands x₄ wordC := by
  unfold DecExpands; rw [skel]
  exact .cons (.retSkip _) <| .cons .allocAcc <| .cons .allocZero <| .cons (.adoptPair _) <|
    .cons .retainZero <| .cons (.retSkip _) <| .cons (.retirePair _) <| .cons .dropZeroSlot <|
    .cons (.dropWhole _) <| .cons (.freePair _) <| .cons .dropZeroProj <| .cons (.dropWhole _) <|
    .cons (.fill 0) <| .cons (.fill 0) <| .cons (.fill 0) <| .cons (.fill 0) .nil

/-! ## The objects -/

/-- The argument at `0x40`, at count `r`. -/
def aObj (r : Int) : Obj := (⟨r, 0, 1, Layout.tagScalarArray⟩, .sarray 1920 (bigNatBytes x₄))
/-- The root accumulator, an empty array of capacity 0. -/
def Z : Obj := (⟨1, 0, 0, Layout.tagArray⟩, .array 0 [])
/-- The zero quotient's zero, `lean_alloc_sarray(1, 0, 0)`, at count `r`. -/
def Zr (r : Int) : Obj := (⟨r, 0, 1, Layout.tagScalarArray⟩, .sarray 0 [])
/-- The pair `(zero, a)`. -/
def Pr : Obj := (⟨1, 24, 2, 0⟩, .ctor [0x840, 0x40] [])

theorem aObj_extent (r : Int) : (aObj r).extent = 1944 := by
  simp only [aObj, Obj.extent, ObjHdr.elemSize, Layout.sarrayDataOff, Layout.linearMarkMask]

/-- Every object, each where it stands (the raw blocks hold what they are adopted as). -/
def Lall : List (Nat × Obj) := [(0x800, Z), (0x840, Zr 1), (0x880, Pr), (0x40, aObj 0)]
def rdS : ByteReader := readerOf Lall
/-- The zero's count word holding `k`. -/
def rdZ (k : Nat) : ByteReader := fun x =>
  if 0x840 ≤ x ∧ x < 0x844 then (rcBytes (k : Int))[x - 0x840]? else rdS x
/-- The bytes: `a`'s count word holding `rc`, the zero's `k`. -/
def rdOf (k : Nat) (rc : Int) : ByteReader := RelySteps.setRcBytes (rdZ k) rc

theorem rdOf_low {k k' : Nat} {rc : Int} {x : Nat} (h : x < 0x840) : rdOf k' rc x = rdOf k rc x := by
  have h1 : ¬ (0x840 ≤ x ∧ x < 0x844) := by omega
  simp only [rdOf, RelySteps.setRcBytes, rdZ, h1, ite_false]

theorem argW : DecTraceKit.Arg aObj rdOf where
  rc _ := rfl
  set _ _ := rfl
  writes _ _ _ x hx := by
    have : ¬ (0x40 ≤ x ∧ x < 0x44) := by omega
    simp only [rdOf, RelySteps.setRcBytes, this, ite_false]
  word _ rc := RelySteps.setRcBytes_at _ rc
  ext r := by rw [aObj_extent]; decide
  low _ _ r x h := by rw [aObj_extent] at h; exact rdOf_low (by omega)

/-! ## The states -/

abbrev rs := DecTraceKit.rs aObj rdOf
abbrev gs := DecTraceKit.gs aObj rdOf
abbrev heapOf := DecTraceKit.heapOf aObj

def rawAll : List (Nat × Nat) := [(0x800, 24), (0x840, 24), (0x880, 24)]
def r1 : List (Nat × Nat) := [(0x840, 24), (0x880, 24)]
def r2 : List (Nat × Nat) := [(0x880, 24)]
def b1 : List (Nat × Nat) := [(0x800, 24)]
def b2 : List (Nat × Nat) := (0x840, 24) :: b1
def l2 : List (Nat × Obj) := [(0x800, Z)]
def l3 : List (Nat × Obj) := [(0x840, Zr 1), (0x800, Z)]

def P0 : RunState := rs 0 0 0 [] rawAll [] 1 [] none
def P1 : RunState := rs 0 1 1 [] rawAll [] 1 [] none
def P2 : RunState := rs 0 1 1 l2 r1 b1 1 [] none
def P3 : RunState := rs 0 1 1 l3 r2 b2 1 [] none

def cu (k : Nat) (acc : Option Nat) (pair : Option DecPair) (zero : Option Nat) : DecCursor :=
  ⟨wordC.drop k, acc, pair, zero, none⟩

abbrev Qa : Nat → Prop := (· = 0x40)
abbrev hfP : Nat → Nat := fun _ => 0

/-! ## The bytes -/

theorem Lall_wf : ∀ q ∈ Lall, q.2.WF := by
  intro q hq
  simp only [Lall, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide +kernel

theorem Lall_bytes {q : Nat × Obj} (hq : q ∈ Lall) : BytesAt rdS q.1 q.2.encode :=
  readerOf_bytesAt (by decide) Lall_wf (by
    intro q hq r hr hne
    simp only [Lall, List.mem_cons, List.not_mem_nil, or_false] at hq hr
    rcases hq with rfl | rfl | rfl | rfl <;>
      rcases hr with rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hne | ((try simp only [aObj_extent]); decide)) hq

theorem objAt_S {q : Nat × Obj} (hq : q ∈ Lall) (hok : ObjAddrOK A q.1 q.2.extent) (hn : q.1 ≠ 0x40) :
    ObjAt A rdS q.1 q.2 :=
  ObjAt.of_encode hok (Lall_wf q hq) (by
    simp only [Lall, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | trivial | exact absurd rfl hn) (Lall_bytes hq)

theorem rdZ_one : rdZ 1 = rdS := funext fun x => by
  unfold rdZ
  split
  · rename_i h
    have hb := Lall_bytes (q := (0x840, Zr 1)) (by simp [Lall])
    obtain ⟨i, rfl⟩ : ∃ i, x = 0x840 + i := ⟨x - 0x840, by omega⟩
    rw [Nat.add_sub_cancel_left]
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> (rw [hb _ (by decide)]; rfl)
  · rfl

theorem rdOf_eq {k : Nat} {rc : Int} {x : Nat} (h1 : 0x44 ≤ x) (h2 : ¬ (0x840 ≤ x ∧ x < 0x844)) :
    rdOf k rc x = rdS x := by
  have : ¬ (0x40 ≤ x ∧ x < 0x44) := by omega
  simp [rdOf, RelySteps.setRcBytes, rdZ, this, h2]

theorem rdOf_one {rc : Int} {x : Nat} (h1 : 0x44 ≤ x) : rdOf 1 rc x = rdS x := by
  have : ¬ (0x40 ≤ x ∧ x < 0x44) := by omega
  simp only [rdOf, RelySteps.setRcBytes, this, ite_false, rdZ_one]

theorem objAt_one {q : Nat × Obj} (hq : q ∈ Lall) (hok : ObjAddrOK A q.1 q.2.extent) (hn : 0x44 ≤ q.1)
    (rc : Int) : ObjAt A (rdOf 1 rc) q.1 q.2 :=
  (objAt_S hq hok (by omega)).frame fun x hx _ => rdOf_one (by omega)

theorem reads_Z (rc : Int) : DecTraceKit.AdoptReads (rdOf 1 rc) 0x800 Z :=
  .inl ⟨objAt_one (q := (0x800, Z)) (by simp [Lall]) (by decide) (by decide) rc, DecTraceKit.zp_array⟩

theorem reads_Zr (rc : Int) : DecTraceKit.AdoptReads (rdOf 1 rc) 0x840 (Zr 1) :=
  .inl ⟨objAt_one (q := (0x840, Zr 1)) (by simp [Lall]) (by decide) (by decide) rc,
    fun _ _ e => by cases e⟩

theorem objAt_Pr (rc : Int) : ObjAt A (rdOf 1 rc) 0x880 Pr :=
  objAt_one (q := (0x880, Pr)) (by simp [Lall]) (by decide) (by decide) rc

/-! ## The first three edges: the export's retain, the root accumulator, the zero -/

theorem keepsL {c : Nat → Nat} {rc : Int} {ha ma : Nat} {l : List (Nat × Obj)} {R B : List (Nat × Nat)}
    {pre : Nat} {p q : Nat} {o : Obj} (hc : c q = 0) (hq : q ≠ p) (ha' : q ≠ 0x40) (hp : p ≠ 0x40) :
    DecKeeps c (single p) (rs rc ha ma l ((p, o.extent) :: R) B pre [] none)
      (rs rc ha ma ((p, o) :: l) R ((p, o.extent) :: B) pre [] none) q :=
  ⟨hc, single_ne hq,
    by show DecTraceKit.heapOf aObj rc ((p, o) :: l) q = DecTraceKit.heapOf aObj rc l q
       rw [DecTraceKit.heapOf_cons hp]; simp [hq],
    by simp only [rs, DecTraceKit.rs, reduceCtorEq, ite_false, DecTraceKit.heldL, List.map_cons,
         DecTraceKit.heldOf_cons_ne ha', DecTraceKit.heldOf_cons_ne hq],
    by simp only [rs, DecTraceKit.rs, DecTraceKit.gs, DecTraceKit.heldL, List.map_cons,
         DecTraceKit.heldOf_cons_ne ha', DecTraceKit.heldOf_cons_ne hq],
    fun _ _ _ _ _ => rfl, rfl⟩

theorem invP1 : (gs 0 (0 + 1) [] rawAll [] 1 []).Inv :=
  ⟨globalCount_of_check (l := [(0x40, aObj 0)]) (hl := [(0x40, 1)]) (L := []) (D := [])
    (by decide +kernel), fun _ h => by cases h⟩

theorem e1 :
    DecOwnE A [] Qa Qa 0 0x40 hfP [] (.idle, DecCursor.start wordC) (fun _ => 0) (single 0x40)
      P0 P1 (.idle, cu 1 none none none) :=
  have hp := DecTraceKit.retain_prim argW (rc₀ := 0) (rc₁ := 0) (k := 0) (pre := 1) (l := [])
    (R := rawAll) (B := []) (fun _ => DecTraceKit.countApart (by simp) (by decide) (by simp))
    (by unfold RcRange; decide) (by decide) (by decide) (by decide) invP1
  ⟨.inl ⟨rfl, rfl, DecTraceKit.retain_own argW (ma := 0) hp (fun _ _ h => absurd h (by decide))
      (.inr rfl)⟩,
    DecTraceKit.roles_none _ rfl (by decide) (by decide),
    .inl ⟨.incSkip, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, hp,
      ⟨aObj 0, DecTraceKit.heapOf_a 0 [], .inl rfl⟩,
      DecTraceKit.rcUpdate argW (f := fun rc => incRefN rc 1) (l := []) (R := rawAll) (B := [])
        (pre := 1) (by decide)⟩⟩

theorem e2 :
    DecOwnE A [] Qa Qa 0 0x40 hfP [] (.idle, cu 1 none none none) (fun q => Z.2.refs.count q)
      (single 0x800) P1 P2 (.idle, cu 2 (some 0x800) none none) :=
  ⟨.inl ⟨rfl, rfl, DecTraceKit.adopt_own (p := 0x800) (o := Z) (by decide) (by decide) (by decide)
      rfl rfl ⟨rfl, .inl rfl⟩ (reads_Z 0)⟩,
    DecTraceKit.roles_none _ rfl (by decide) (by decide),
    .inl ⟨.accAlloc, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      DecTraceKit.keepsBut_of (fun _ h => by simp [cu, DecCursor.liveAddrs] at h)
        (DecTraceKit.keepsA argW (by rfl) (single_ne (by decide)) (by simp) (by simp)),
      DecTraceKit.retiredKept_of rfl, 0x800, Z.1, rfl, by decide,
      DecTraceKit.adopts (p := 0x800) (o := Z) (by decide) (by decide) (by decide) rfl rfl
        ⟨rfl, .inl rfl⟩, rfl, rfl⟩⟩

theorem e3 :
    DecOwnE A [] Qa Qa 0 0x40 hfP [] (.idle, cu 2 (some 0x800) none none)
      (fun q => (Zr 1).2.refs.count q) (single 0x840) P2 P3
      (.idle, cu 3 (some 0x800) none (some 0x840)) :=
  ⟨.inl ⟨rfl, rfl, DecTraceKit.adopt_own (p := 0x840) (o := Zr 1) (by decide) (by decide) (by decide)
      rfl rfl rfl (reads_Zr 0)⟩,
    DecTraceKit.roles_none _ rfl (by decide) (by decide),
    .inl ⟨.zeroAlloc, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      fun b hb _ => by
        simp only [cu, DecCursor.liveAddrs, Option.toList, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl
        · exact DecTraceKit.keepsA argW (by rfl) (single_ne (by decide)) (by simp) (by simp)
        · exact keepsL (q := 0x800) (p := 0x840) (o := Zr 1) rfl (by decide) (by decide) (by decide),
      DecTraceKit.retiredKept_of rfl, 0x840, (Zr 1).1, rfl, by decide,
      DecTraceKit.adopts (p := 0x840) (o := Zr 1) (by decide) (by decide) (by decide) rfl rfl rfl,
      rfl, rfl⟩⟩

/-! ## The pair's adoption: the call's references to the zero and to `a` move into it -/

/-- A state off the kit's shape: the heap at `a`'s count 0, the holdings and the call's
references listed, the zero's count word `k`. -/
def cs (l : List (Nat × Obj)) (hl ml : List (Nat × Nat)) (R B : List (Nat × Nat)) (k : Nat) :
    RunState :=
  ⟨⟨⟨heapOf 0 l, R, B⟩, rdOf k 0, heldOf hl, [], [], [], R, [], [], []⟩, heldOf ml, (· ∈ R),
    fun _ => False⟩

def l4 : List (Nat × Obj) := (0x880, Pr) :: l3
def b3 : List (Nat × Nat) := (0x880, 24) :: b2
def h4 : List (Nat × Nat) := [(0x40, 0), (0x880, 1), (0x840, 0), (0x800, 1)]
def P4 : RunState := cs l4 h4 h4 [] b3 1

theorem refs_Pr : Pr.2.refs = [0x840, 0x40] := by decide

theorem fun_eq_on {f g : Nat → Nat} (S : List Nat) (h1 : ∀ q ∈ S, f q = g q)
    (h2 : ∀ q, q ∉ S → f q = g q) : f = g :=
  funext fun q => if h : q ∈ S then h1 q h else h2 q h

theorem count_Pr_off {q : Nat} (h1 : q ≠ 0x40) (h2 : q ≠ 0x840) : Pr.2.refs.count q = 0 := by
  rw [refs_Pr]; exact List.count_eq_zero_of_not_mem (by simp; omega)

theorem off4 {q : Nat} (h : q ∉ [0x40, 0x800, 0x840, 0x880]) :
    q ≠ 0x40 ∧ q ≠ 0x800 ∧ q ≠ 0x840 ∧ q ≠ 0x880 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  exact h

/-- The held and owned references after the adoption: the pair's one, the zero's and `a`'s
gone into it. -/
theorem held4 : heldOf h4 = fun q => DecTraceKit.heldL 1 l3 q + single 0x880 q - Pr.2.refs.count q :=
  fun_eq_on [0x40, 0x800, 0x840, 0x880] (by decide) fun q hq => by
    obtain ⟨e1, e2, e3, e4⟩ := off4 hq
    rw [count_Pr_off e1 e3, single_ne e4]
    simp [heldOf, h4, DecTraceKit.heldL, l3, List.lookup, beq_false_of_ne e1, beq_false_of_ne e2,
      beq_false_of_ne e3, beq_false_of_ne e4]

theorem mine4 : heldOf h4 = fun q => P3.mine q + single 0x880 q - Pr.2.refs.count q :=
  fun_eq_on [0x40, 0x800, 0x840, 0x880] (by decide) fun q hq => by
    obtain ⟨e1, e2, e3, e4⟩ := off4 hq
    rw [count_Pr_off e1 e3, single_ne e4]
    simp [heldOf, h4, P3, DecTraceKit.rs, DecTraceKit.heldL, l3, List.lookup, beq_false_of_ne e1,
      beq_false_of_ne e2, beq_false_of_ne e3, beq_false_of_ne e4]

theorem le4 {f : Nat → Nat} (hS : ∀ q ∈ [0x40, 0x840], Pr.2.refs.count q ≤ f q) (q : Nat) :
    Pr.2.refs.count q ≤ f q :=
  if h : q ∈ [0x40, 0x840] then hS q h else by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
    rw [count_Pr_off h.1 h.2]; exact Nat.zero_le _

theorem heap4 : heapOf 0 l4 = fun x => if x = 0x880 then some Pr else heapOf 0 l3 x :=
  (DecTraceKit.heapOf_publish (by decide)).symm

theorem adopt4 : AllocStep A (fun q => Pr.2.refs.count q) (single 0x880) P3.g P4.g :=
  .adopt (by decide) (by decide) rfl (by decide) rfl
    (le4 (by decide))
    (by
      show AllocView.mk (heapOf 0 l4) [] b3 =
        AllocView.mk (fun x => if x = 0x880 then some Pr else heapOf 0 l3 x) (r2.erase (0x880, 24))
          ((0x880, 24) :: b2)
      rw [heap4]; rfl)
    rfl held4 rfl rfl rfl (by decide) rfl trivial

theorem e4 :
    DecOwnE A [] Qa Qa 0 0x40 hfP [] (.idle, cu 3 (some 0x800) none (some 0x840))
      (fun q => Pr.2.refs.count q) (single 0x880) P3 P4
      (.idle, cu 4 (some 0x800) (some (.live .basecaseLt 0x880 0x840)) (some 0x840)) :=
  ⟨.inl ⟨rfl, rfl, .alloc adopt4
      (le4 (by decide))
      mine4
      (fun b hb hn => absurd (by simpa [P3, DecTraceKit.rs, DecTraceKit.gs] using hb) hn)
      (funext fun b => propext (by
        simp only [P3, P4, cs, DecTraceKit.rs, DecTraceKit.gs, List.append_nil, List.mem_cons,
          List.not_mem_nil, r2]
        constructor
        · intro h; exact h.elim
        · intro h; exact h.2))
      rfl
      (fun x o' hx hx' => by
        change heapOf 0 l4 x = some o' at hx'
        change heapOf 0 l3 x = none at hx
        rw [heap4] at hx'
        by_cases e : x = 0x880
        · subst e; simp only [ite_true, Option.some.injEq] at hx'; subst hx'
          exact .inl ⟨objAt_Pr 0, fun _ _ e x h1 h2 => by
            cases e; exact absurd (Nat.lt_of_le_of_lt h1 h2) (by decide)⟩
        · simp only [e, ite_false] at hx'; rw [hx] at hx'; cases hx')
      (fun x _ hQ _ _ => by subst hQ; rfl)
      rfl (GState.callIdle_nil rfl) rfl⟩,
    DecTraceKit.roles_none _ rfl (by decide) (by decide),
    .inl ⟨.adoptPair .basecaseLt, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      0x880, 0x840, Pr.1, rfl, by decide, rfl, by decide,
      fun b hb hn => by
        have : b = 0x800 := by simp [cu, DecCursor.liveAddrs] at hb hn; omega
        subst this
        exact ⟨by decide, single_ne (by decide), rfl, by decide, by decide,
          fun _ _ _ _ _ => rfl, rfl⟩,
      ⟨adopt4, rfl, by rw [show P4.g.V.heap = heapOf 0 l4 from rfl, heap4]; rfl⟩, rfl⟩⟩

/-! ## The entry -/

theorem isNat_a : IsNat (heapOf 0 []) 0x40 x₄ := by
  have hs : ¬ SmallNat x₄ := by decide +kernel
  unfold IsNat
  simp only [hs, ↓reduceIte]
  refine ⟨⟨by decide, (aObj 0).1, 1920, ?_, rfl, rfl⟩, by rw [bytes_len]; decide⟩
  rfl

theorem entry : DecEntry 0 0x40 x₄ P0 :=
  ⟨by simp [ClosedEntry, GState.releasers, P0, DecTraceKit.rs, DecTraceKit.gs],
    fun b => DecTraceKit.nochk_nil 0 b, isNat_a, by decide, split⟩

theorem held_le (q : Nat) : P0.mine q + hfP q ≤ P0.g.held q := by
  show (if (none : Option Nat) = some q then 0 else DecTraceKit.heldL 0 [] q) + 0 ≤
    DecTraceKit.heldL 0 [] q
  simp

theorem disc₀ : Discipline Qa hfP P0 where
  inv := ⟨globalCount_of_check (l := [(0x40, aObj 0)]) (hl := [(0x40, 0)]) (L := []) (D := [])
    (by decide +kernel), fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl held_le
  committed := RunState.committed_of_nil rfl held_le
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList [(0x40, aObj 0)]
  threadLocal := RunState.threadLocal_of_ofList [(0x40, aObj 0)]
  present a ha := by subst ha; rfl
  notDeleting _ _ h := by cases h
  retained a o ha ho h := by
    subst ha; change heapOf 0 [] 0x40 = some o at ho
    rw [show heapOf 0 [] 0x40 = some (aObj 0) from rfl] at ho; cases ho
    exact absurd h (by decide)
  owned a o ha ho hu := by
    subst ha; change heapOf 0 [] 0x40 = some o at ho
    rw [show heapOf 0 [] 0x40 = some (aObj 0) from rfl] at ho; cases ho
    exact absurd hu (by decide)
  staleSource _ _ h := absurd h (by simp [P0, DecTraceKit.rs, DecTraceKit.gs])
  pendingEdge := .of_nil rfl fun _ _ => rfl
  deletions := .empty rfl rfl
  tokens := ⟨fun _ _ h => h, fun b h => by
    rcases h with h | h
    · exact List.mem_append_left _ h
    · exact h.elim⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne

theorem disc : DisciplineS Qa (fun _ => False) hfP [] P0 := DisciplineS.iff_nil.mpr disc₀

/-! ## The segment to the pair's adoption, charged -/

/-- The cursor after the pair's adoption: the root accumulator, the pair `(zero, a)` at
`0x880`, the zero bound. -/
def cuA : DecCursor := cu 4 (some 0x800) (some (.live .basecaseLt 0x880 0x840)) (some 0x840)

def tr4 : List RunStep :=
  [⟨true, fun _ => 0, single 0x40, P1⟩, ⟨true, fun q => Z.2.refs.count q, single 0x800, P2⟩,
   ⟨true, fun q => (Zr 1).2.refs.count q, single 0x840, P3⟩,
   ⟨true, fun q => Pr.2.refs.count q, single 0x880, P4⟩]

theorem seg4 :
    GRunS.SeqOn A [] (PhaseR × DecCursor) (DecOwnE A [] Qa Qa 0 0x40 hfP) (DecEnvE 0) Qa
      (fun _ => False) 0 hfP [] (.idle, DecCursor.start wordC) P0 tr4 (.idle, cuA) := by
  refine .own e1 (DecTraceKit.gChk fun b => DecTraceKit.nochk_nil 0 b) (DecTraceKit.gWnil rfl)
    (DecTraceKit.gSlot fun b => DecTraceKit.nochk_nil 0 b) ?_
  refine .own e2 (DecTraceKit.gChk fun b => DecTraceKit.nochk_nil 0 b) (DecTraceKit.gWnil rfl)
    (DecTraceKit.gSlot fun b => DecTraceKit.nochk_nil 0 b) ?_
  refine .own e3 (DecTraceKit.gChk fun b => DecTraceKit.nochk_nil 0 b) (DecTraceKit.gWnil rfl)
    (DecTraceKit.gSlot fun b => DecTraceKit.nochk_nil 0 b) ?_
  refine .own e4 (DecTraceKit.gChk fun b => DecTraceKit.nochk_nil 0 b) (DecTraceKit.gWnil rfl)
    (DecTraceKit.gSlot fun b => DecTraceKit.nochk_nil 0 b) ?_
  exact .done _ _ _

/-- **The charged spine of the real entry's first four edges**, and the provenance at its
end, the pair's adoption: `DecChargedCuts.of_inv` from the cursor invariant and the labelled
run's at the entry (`DecInv.start`, `TempRunOn.Good.start`). -/
theorem chargedA : ∃ log,
    GRunS.SeqOn A [] (PhaseR × DecCursor × List TempEv) (DecChargedOwnE A [] Qa 0 hfP 0x40)
      (DecChargedEnvE 0 0x40) Qa (fun _ => False) 0 hfP [] (.idle, DecCursor.start wordC, []) P0 tr4
      (.idle, cuA, log) ∧
    DecCharged 0x40 (GRunS.endW [] P0 tr4) (.idle, cuA, log) P4 := by
  obtain ⟨hI₀, hT₀⟩ := DecInv.start (Q := Qa) (hf := hfP) entry expands disc rfl
  have hG₀ : TempRunOn.Good Qa (fun _ => False) hfP 0x40 scalarInv [] P0
      (decTemp 0x40 (DecCursor.start wordC) P0) [] := by
    rw [hT₀]
    exact TempRunOn.Good.start disc ((scalarFill_ok (A := A) (Ψ := []) (Q₀ := Qa) (tid := 0)
      (Φ := PhaseR) (relOf := relOfR)).init disc)
  obtain ⟨log, hc, -, hGe⟩ := DecChargedCuts.of_inv (A := A) (Ψ := []) (Q := Qa) (tid := 0) (hf := hfP) rfl seg4 [] hI₀ hG₀
  simp only [List.nil_append] at hc hGe
  exact ⟨log, hc, DecCharged.of_good hGe⟩

/-- **A reached cut with a nonempty holder list charges its holder**: at the pair's
adoption, the call holds no direct reference to `a` (it moved into the pair), the pair's
slot naming `a` is the stock, and the log has one unspent retain. -/
theorem holderA : ∃ log, DecCharged 0x40 (GRunS.endW [] P0 tr4) (.idle, cuA, log) P4 ∧
    decPairS cuA = [0x880] ∧ P4.mine 0x40 = 0 ∧ tempExcess (log.map TempEv.kind) = 1 := by
  obtain ⟨log, -, hc⟩ := chargedA
  have := hc.holder_pos (site := .basecaseLt) (q := 0x880) (m := 0x840) (h := Pr.1) (sc := [])
    (by decide) rfl (by decide) rfl
  exact ⟨log, hc, rfl, rfl, by rw [this]; rfl⟩

theorem edgesA : edgesFrom P4.g.V.heap (decPairS cuA) 0x40 = 1 := by decide

/-- The real entry's first four edges reach the adoption's state. -/
theorem reachedA : RunStep.last P0 tr4 = P4 := rfl

/-- **Under-charged**: at the cut the real entry reaches, without the export's retain logged
the holder's slot is unaccounted. -/
theorem not_chargedA_nil (W : List Nat) :
    ¬ DecCharged 0x40 W (.idle, cuA, []) (RunStep.last P0 tr4) := fun h => by
  rw [reachedA] at h
  have := h.1
  rw [edgesA] at this
  exact absurd this (by decide)

/-- **Over-charged**: at the cut the real entry reaches, the reached log twice charges two
retains for one reference. -/
theorem not_chargedA_twice (W : List Nat) : ∀ log,
    DecCharged 0x40 (GRunS.endW [] P0 tr4) (.idle, cuA, log) (RunStep.last P0 tr4) →
    ¬ DecCharged 0x40 W (.idle, cuA, log ++ log) (RunStep.last P0 tr4) := fun log h h' => by
  rw [reachedA] at h h'
  have e1 := h.1
  have e2 := h'.1
  rw [edgesA] at e1 e2
  simp only [List.map_append, tempExcess, List.count_append] at e1 e2
  push_cast at e1 e2
  omega

/-! ## Past the pair's adoption: the zero's retain, the remainder's, the pair's retirement -/

theorem rdOf_zero_word (k : Nat) (rc : Int) : BytesAt (rdOf k rc) 0x840 (rcBytes (k : Int)) := by
  intro i hi
  have hi' : i < 4 := by simpa [rcBytes, leBytes] using hi
  have h1 : ¬ (0x40 ≤ 0x840 + i ∧ 0x840 + i < 0x44) := by omega
  simp only [rdOf, RelySteps.setRcBytes, h1, rdZ,
    show 0x840 ≤ 0x840 + i ∧ 0x840 + i < 0x844 by omega, and_self, ↓reduceIte,
    Nat.add_sub_cancel_left]
  exact List.getElem?_eq_getElem hi

theorem rdOf_zero_writes (k k' : Nat) (rc : Int) : WritesOnly (rdOf k rc) (rdOf k' rc) 0x840 4 :=
  fun x hx => by
    have h1 : ¬ (0x840 ≤ x ∧ x < 0x844) := by omega
    simp only [rdOf, RelySteps.setRcBytes, rdZ, h1, ite_false]

def l5 : List (Nat × Obj) := [(0x880, Pr), (0x840, Zr 2), (0x800, Z)]
def P5 : RunState := rs 0 0 0 l5 [] b3 2 [] none
def P6 : RunState := rs 0 1 1 l5 [] b3 2 [] none

/-- The heaps of `l4` and `l5` differ at the zero alone. -/
theorem heap45 {x : Nat} (h : x ≠ 0x840) : heapOf 0 l5 x = heapOf 0 l4 x := by
  by_cases h1 : x = 0x40
  · subst h1; rfl
  rw [show heapOf 0 l5 x = l5.lookup x from DecTraceKit.heapOf_ne h1,
    show heapOf 0 l4 x = l4.lookup x from DecTraceKit.heapOf_ne h1]
  by_cases h2 : x = 0x880
  · subst h2; rfl
  simp [l5, l4, l3, List.lookup, beq_false_of_ne h, beq_false_of_ne h2]

theorem heap5 : heapOf 0 l5 = (heapOf 0 l4).setRc 0x840 (incRefN 1 1) := funext fun x => by
  by_cases h : x = 0x840
  · subst h; rfl
  · rw [heap45 h]; simp [LeanHeap.setRc, h]

theorem apartZ : AllocView.CountApart ⟨heapOf 0 l4, [], b3⟩ 0x840 := by
  refine ⟨fun d od hd hne => ?_, (fun q hq => by cases hq), by decide⟩
  change DecTraceKit.heapOf aObj 0 l4 d = some od at hd
  by_cases h1 : d = 0x40
  · subst h1; cases hd; right; rw [aObj_extent]; decide
  rw [DecTraceKit.heapOf_ne h1] at hd
  have hm := mem_of_lookup hd
  simp only [l4, l3, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · left; decide
  · exact absurd rfl hne
  · right; decide

theorem countWordZ : CountWordAt A ⟨heapOf 0 l4, [], b3⟩ (rdOf 1 0) 0x840 :=
  ⟨Zr 1, rfl, by decide, by unfold RcRange; decide, rdOf_zero_word 1 0, by decide, fun _ => apartZ⟩

theorem incZ : IncRefN 0x840 1 P4.g.V P4.g.rd (.ok (P5.g.V, P5.g.rd)) :=
  ⟨Zr 1, rfl, by
      show AllocView.mk (heapOf 0 l5) [] b3 = AllocView.mk ((heapOf 0 l4).setRc 0x840 _) [] b3
      rw [heap5]; rfl,
    rdOf_zero_writes 1 2 0, rdOf_zero_word 2 0⟩

theorem inv5 : P5.g.Inv :=
  ⟨globalCount_of_check (l := (0x40, aObj 0) :: l5)
    (hl := [(0x40, 0), (0x880, 1), (0x840, 1), (0x800, 1)]) (L := []) (D := []) (by decide +kernel),
    fun _ h => by cases h⟩

theorem held5 : P5.g.held = fun q => P4.g.held q + single 0x840 q - (fun _ => 0) q :=
  fun_eq_on [0x40, 0x800, 0x840, 0x880] (by decide) fun q hq => by
    obtain ⟨e1, e2, e3, e4⟩ := off4 hq
    rw [single_ne e3]
    simp [P5, P4, cs, heldOf, h4, DecTraceKit.rs, DecTraceKit.gs, DecTraceKit.heldL, l5,
      List.lookup, beq_false_of_ne e1, beq_false_of_ne e2, beq_false_of_ne e3, beq_false_of_ne e4]

theorem mine5 : P5.mine = fun q => P4.mine q + single 0x840 q - (fun _ => 0) q :=
  fun_eq_on [0x40, 0x800, 0x840, 0x880] (by decide) fun q hq => by
    obtain ⟨e1, e2, e3, e4⟩ := off4 hq
    rw [single_ne e3]
    simp [P5, P4, cs, heldOf, h4, DecTraceKit.rs, DecTraceKit.heldL, l5,
      List.lookup, beq_false_of_ne e1, beq_false_of_ne e2, beq_false_of_ne e3, beq_false_of_ne e4]

theorem primZ : EnvPrimX A (fun _ => 0) (single 0x840) P4.g P5.g := by
  have h := PrimX.incRefN (A := A) (s := P4.g) (a := 0x840) (n := 1) (o := Zr 1)
    List.not_mem_nil rfl (by unfold RcRange; decide) countWordZ (fun _ _ _ => apartZ) (by decide)
    (.inr (by decide)) incZ
  rw [show incSkipped (Zr 1).1.rc 1 = 0 by decide] at h
  exact ⟨h, held5, rfl, inv5, rfl, rfl, rfl, rfl, rfl⟩

/-- The zero reached through the pair, the call's. -/
theorem accZ : CallAccessible hfP P4 0x840 :=
  .edge (y := 0x880) (o := Pr) (.root (.inl (by decide))) rfl (by decide) trivial

def cu5 : DecCursor := cu 5 (some 0x800) (some (.live .basecaseLt 0x880 0x840)) (some 0x840)
def cu6 : DecCursor := cu 6 (some 0x800) (some (.live .basecaseLt 0x880 0x840)) (some 0x840)
def cuB : DecCursor := cu 7 (some 0x800) (some (.retired .basecaseLt 0x880 24)) (some 0x840)

theorem roles_live {k : Nat} :
    DecRoles 0x40 (cu k (some 0x800) (some (.live .basecaseLt 0x880 0x840)) (some 0x840)) :=
  ⟨by simp only [cu, DecCursor.addrs, DecCursor.liveAddrs, Option.toList]; decide,
    by simp only [cu, DecCursor.addrs, DecCursor.liveAddrs, Option.toList]; decide,
    fun _ _ e => by cases e; rfl⟩

theorem retiredKept_live {k : Nat} {s s' : RunState} :
    DecRetiredKept (cu k (some 0x800) (some (.live .basecaseLt 0x880 0x840)) (some 0x840)) s s' :=
  fun _ _ _ e => by cases e

theorem e5 :
    DecOwnE A [] Qa Qa 0 0x40 hfP [] (.idle, cuA) (fun _ => 0) (single 0x840) P4 P5 (.idle, cu5) :=
  ⟨.inl ⟨rfl, rfl, .prim primZ (fun x _ hQ _ _ => by subst hQ; rfl) (fun _ => Nat.zero_le _) mine5
      (fun x hx => by
        by_cases e : x = 0x840
        · subst e; exact .inr accZ
        · rcases hx with hx | hx
          · exact absurd (heap45 e) hx
          · rw [single_ne e] at hx; exact absurd hx (Nat.lt_irrefl 0))
      rfl rfl (GState.callIdle_nil rfl)⟩,
    roles_live,
    .inl ⟨.zeroInc, rfl, rfl, rfl, rfl, rfl, rfl, rfl, retiredKept_live,
      0x840, Zr 1, rfl, by decide,
      fun b hb hn => by
        have : b = 0x40 ∨ b = 0x800 ∨ b = 0x880 := by
          revert hb hn; simp [cuA, cu, DecCursor.liveAddrs]; omega
        rcases this with rfl | rfl | rfl
        · exact ⟨rfl, rfl, rfl, by decide, by decide,
            fun o ho x _ h2 => by
              change heapOf 0 l4 0x40 = some o at ho; cases ho
              rw [aObj_extent] at h2
              show rdOf 2 0 x = rdOf 1 0 x
              exact rdOf_low (by omega), rfl⟩
        · exact ⟨rfl, rfl, rfl, by decide, by decide,
            fun o ho x h1 h2 => by
              change heapOf 0 l4 0x800 = some o at ho; cases ho
              have : Z.extent = 24 := rfl
              show rdOf 2 0 x = rdOf 1 0 x
              rw [rdOf_eq (by omega) (by omega), rdOf_eq (by omega) (by omega)], rfl⟩
        · exact ⟨rfl, rfl, rfl, by decide, by decide,
            fun o ho x h1 h2 => by
              change heapOf 0 l4 0x880 = some o at ho; cases ho
              have : Pr.extent = 24 := rfl
              show rdOf 2 0 x = rdOf 1 0 x
              rw [rdOf_eq (by omega) (by omega), rdOf_eq (by omega) (by omega)], rfl⟩,
      fun _ => rfl, fun _ => rfl, primZ, rfl, rfl, incZ⟩⟩

theorem invP6 : (gs 0 (0 + 1) l5 [] b3 2 []).Inv :=
  ⟨globalCount_of_check (l := (0x40, aObj 0) :: l5)
    (hl := [(0x40, 1), (0x880, 1), (0x840, 1), (0x800, 1)]) (L := []) (D := []) (by decide +kernel),
    fun _ h => by cases h⟩

theorem e6 :
    DecOwnE A [] Qa Qa 0 0x40 hfP [] (.idle, cu5) (fun _ => 0) (single 0x40) P5 P6 (.idle, cu6) :=
  have hp := DecTraceKit.retain_prim argW (rc₀ := 0) (rc₁ := 0) (k := 0) (pre := 2) (l := l5)
    (R := []) (B := b3) (fun _ => DecTraceKit.countApart (by decide) (by simp) (by decide))
    (by unfold RcRange; decide) (by decide) (by decide) (by decide) invP6
  ⟨.inl ⟨rfl, rfl, DecTraceKit.retain_own argW (ma := 0) hp (fun _ _ h => absurd h (by decide))
      (.inr rfl)⟩,
    roles_live,
    .inl ⟨.incSkip, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, hp,
      ⟨aObj 0, DecTraceKit.heapOf_a 0 l5, .inl rfl⟩,
      DecTraceKit.rcUpdate argW (f := fun rc => incRefN rc 1) (l := l5) (R := []) (B := b3)
        (pre := 2) (by decide)⟩⟩

def l7 : List (Nat × Obj) := [(0x840, Zr 2), (0x800, Z)]
def h7 : List (Nat × Nat) := [(0x40, 2), (0x880, 0), (0x840, 2), (0x800, 1)]
def P7 : RunState := cs l7 h7 h7 [(0x880, 24)] b2 2

theorem heap7 : heapOf 0 l7 = (heapOf 0 l5).erase 0x880 := funext fun x => by
  by_cases h : x = 0x880
  · subst h; rfl
  · simp only [LeanHeap.erase, h, ite_false]
    by_cases h1 : x = 0x40
    · subst h1; rfl
    rw [show heapOf 0 l7 x = l7.lookup x from DecTraceKit.heapOf_ne h1,
      show heapOf 0 l5 x = l5.lookup x from DecTraceKit.heapOf_ne h1]
    simp [l7, l5, List.lookup, beq_false_of_ne h]

theorem held7 : heldOf h7 = fun q => DecTraceKit.heldL 1 l5 q + Pr.2.refs.count q - single 0x880 q :=
  fun_eq_on [0x40, 0x800, 0x840, 0x880] (by decide) fun q hq => by
    obtain ⟨e1, e2, e3, e4⟩ := off4 hq
    rw [count_Pr_off e1 e3, single_ne e4]
    simp [heldOf, h7, DecTraceKit.heldL, l5, List.lookup, beq_false_of_ne e1, beq_false_of_ne e2,
      beq_false_of_ne e3, beq_false_of_ne e4]

theorem mine7 : heldOf h7 = fun q => P6.mine q + Pr.2.refs.count q - single 0x880 q :=
  fun_eq_on [0x40, 0x800, 0x840, 0x880] (by decide) fun q hq => by
    obtain ⟨e1, e2, e3, e4⟩ := off4 hq
    rw [count_Pr_off e1 e3, single_ne e4]
    simp [heldOf, h7, P6, DecTraceKit.rs, DecTraceKit.heldL, l5, List.lookup, beq_false_of_ne e1,
      beq_false_of_ne e2, beq_false_of_ne e3, beq_false_of_ne e4]

theorem retire7 : AllocStep A (single 0x880) (fun q => Pr.2.refs.count q) P6.g P7.g :=
  .retire rfl rfl (by decide) (by decide) (StaleOnly.nil _) (fun _ h => by cases h)
    (by
      show AllocView.mk (heapOf 0 l7) [(0x880, 24)] b2 =
        AllocView.mk ((heapOf 0 l5).erase 0x880) ((0x880, 24) :: []) (b3.filter fun b => b.1 ≠ 0x880)
      rw [heap7]; rfl)
    rfl held7 rfl rfl rfl rfl rfl
    ((objAt_S (q := (0x880, Pr)) (by simp [Lall]) (by decide) (by decide)).frame fun x hx _ =>
      rdOf_eq (by omega) (by omega))

theorem e7 :
    DecOwnE A [] Qa Qa 0 0x40 hfP [] (.idle, cu6) (single 0x880) (fun q => Pr.2.refs.count q) P6 P7
      (.idle, cuB) :=
  ⟨.inl ⟨rfl, rfl, .alloc retire7
      (fun q => by
        by_cases e : q = 0x880
        · subst e; decide
        · rw [single_ne e]; exact Nat.zero_le _)
      mine7
      (fun b hb _ => by simp [P6, DecTraceKit.rs, DecTraceKit.gs] at hb)
      (funext fun b => propext (by simp [P6, P7, cs, DecTraceKit.rs, DecTraceKit.gs]))
      rfl
      (fun x o hx hx' => by
        change heapOf 0 l7 x = some o at hx'
        change heapOf 0 l5 x = none at hx
        rw [heap7] at hx'
        simp only [LeanHeap.erase] at hx'
        split at hx'
        · cases hx'
        · rw [hx] at hx'; cases hx')
      (fun x _ hQ _ _ => by subst hQ; rfl)
      rfl (GState.callIdle_nil rfl) rfl⟩,
    roles_live,
    .inl ⟨.retirePair, rfl, rfl, rfl, rfl, rfl, rfl, retire7,
      .basecaseLt, 0x880, 0x840, Pr, rfl, rfl, by decide, rfl, rfl, rfl, rfl, List.mem_cons_self,
      fun b hb hn => by
        have : b = 0x800 := by revert hb hn; simp [cu6, cu, DecCursor.liveAddrs, DecPairSite.fields]; omega
        subst this
        exact ⟨single_ne (by decide), by decide, rfl, by decide, by decide, fun _ _ _ _ _ => rfl, rfl⟩⟩⟩

/-! ## The charged edges past the adoption, each from the cut before it -/

theorem peel {Ψ : RetPolicy} {Φ : Type}
    {OwnE EnvE : List Nat → Φ → (Nat → Nat) → (Nat → Nat) → RunState → RunState → Φ → Prop}
    {Q P : Nat → Prop} {tid : Nat} {hf : Nat → Nat} {W : List Nat} {x xₑ : Φ} {c p : Nat → Nat}
    {s s₁ : RunState}
    (h : GRunS.SeqOn A Ψ Φ OwnE EnvE Q P tid hf W x s [⟨true, c, p, s₁⟩] xₑ) :
    OwnE W x c p s s₁ xₑ := by
  cases h with
  | own step _ _ _ rest => cases rest; exact step

/-- **One charged own edge from a cut of both invariants** (`DecChargedCuts.of_inv` on the
one-edge segment): the edge's provenance before and after, its log the cut's and the
matched action's events, and both invariants after it. -/
theorem charged_edge {φ φ' : PhaseR} {cur cur' : DecCursor} {c p : Nat → Nat}
    {s s₁ : RunState} {log : List TempEv}
    (hI : DecInv Qa hfP 0 0x40 [] (φ, cur) s)
    (hG : TempRunOn.Good Qa (fun _ => False) hfP 0x40 scalarInv [] s (decTemp 0x40 cur s) log)
    (e : DecOwnE A [] Qa Qa 0 0x40 hfP [] (φ, cur) c p s s₁ (φ', cur'))
    (hs : s.g.pend = []) (hW : s.g.callW [] s₁.g = []) :
    DecChargedOwnE A [] Qa 0 hfP 0x40 [] (φ, cur, log) c p s s₁
      (φ', cur', log ++ DecStepEv 0x40 s φ' cur cur') ∧
    DecInv Qa hfP 0 0x40 [] (φ', cur') s₁ ∧
    TempRunOn.Good Qa (fun _ => False) hfP 0x40 scalarInv [] s₁
      (decTemp 0x40 cur' s₁) (log ++ DecStepEv 0x40 s φ' cur cur') := by
  have hseq : GRunS.SeqOn A [] (PhaseR × DecCursor) (DecOwnE A [] Qa Qa 0 0x40 hfP) (DecEnvE 0) Qa
      (fun _ => False) 0 hfP [] (φ, cur) s [⟨true, c, p, s₁⟩] (φ', cur') :=
    .own e (DecTraceKit.gChk fun b => by rw [hs]; exact DecTraceKit.nochk_nil 0 b)
      (DecTraceKit.gWnil hs) (DecTraceKit.gSlot fun b => by rw [hs]; exact DecTraceKit.nochk_nil 0 b)
      (by rw [hW]; exact .done _ _ _)
  obtain ⟨logR, hc, hIe, hGe⟩ := DecChargedCuts.of_inv (A := A) (Ψ := []) (Q := Qa) (tid := 0)
    (hf := hfP) rfl hseq log hI hG
  have he := peel hc
  have hl : log ++ logR = log ++ DecStepEv 0x40 s φ' cur cur' := he.2.1.2
  obtain rfl := List.append_cancel_left hl
  have hW' : GRunS.endW [] s [⟨true, c, p, s₁⟩] = [] := hW
  rw [hW'] at hIe hGe
  exact ⟨he, hIe, hGe⟩

/-- The adoption's cut with both invariants, from the real entry. -/
theorem cutA : ∃ log, DecInv Qa hfP 0 0x40 [] (.idle, cuA) P4 ∧
    TempRunOn.Good Qa (fun _ => False) hfP 0x40 scalarInv [] P4 (decTemp 0x40 cuA P4) log ∧
    DecCharged 0x40 [] (.idle, cuA, log) P4 := by
  obtain ⟨hI₀, hT₀⟩ := DecInv.start (Q := Qa) (hf := hfP) entry expands disc rfl
  have hG₀ : TempRunOn.Good Qa (fun _ => False) hfP 0x40 scalarInv [] P0
      (decTemp 0x40 (DecCursor.start wordC) P0) [] := by
    rw [hT₀]
    exact TempRunOn.Good.start disc ((scalarFill_ok (A := A) (Ψ := []) (Q₀ := Qa) (tid := 0)
      (Φ := PhaseR) (relOf := relOfR)).init disc)
  obtain ⟨log, -, hIe, hGe⟩ := DecChargedCuts.of_inv (A := A) (Ψ := []) (Q := Qa) (tid := 0)
    (hf := hfP) rfl seg4 [] hI₀ hG₀
  have hW : GRunS.endW [] P0 tr4 = [] := rfl
  rw [hW] at hIe hGe
  simp only [List.nil_append] at hGe
  exact ⟨log, hIe, hGe, DecCharged.of_good hGe⟩

/-- **The handover, edge by edge on one charged chain from the real entry**: from the
adoption's cut (`cutA`), the zero's retain (no event), the remainder's retain (one logged
retain at the persistent count) and the pair's retirement (no event), each a charged own
edge with the provenance before and after. Just before the retirement the call holds one
direct reference to `a` and the pair's slot is the other, the log's excess 2; just after,
the slot is back as a direct reference, two and no holder, the log unchanged. -/
theorem handover : ∃ logA,
    DecCharged 0x40 [] (.idle, cuA, logA) P4 ∧ tempExcess (logA.map TempEv.kind) = 1 ∧
    DecChargedOwnE A [] Qa 0 hfP 0x40 [] (.idle, cuA, logA) (fun _ => 0) (single 0x840) P4 P5
      (.idle, cu5, logA) ∧
    DecChargedOwnE A [] Qa 0 hfP 0x40 [] (.idle, cu5, logA) (fun _ => 0) (single 0x40) P5 P6
      (.idle, cu6, logA ++ [TempEv.ofInc 0]) ∧
    DecChargedOwnE A [] Qa 0 hfP 0x40 [] (.idle, cu6, logA ++ [TempEv.ofInc 0]) (single 0x880)
      (fun q => Pr.2.refs.count q) P6 P7 (.idle, cuB, logA ++ [TempEv.ofInc 0]) ∧
    P6.mine 0x40 = 1 ∧ edgesFrom P6.g.V.heap (decPairS cu6) 0x40 = 1 ∧
    P7.mine 0x40 = 2 ∧ decPairS cuB = [] ∧
    tempExcess ((logA ++ [TempEv.ofInc 0]).map TempEv.kind) = 2 := by
  obtain ⟨logA, hI4, hG4, hc4⟩ := cutA
  obtain ⟨h5, hI5, hG5⟩ := charged_edge hI4 hG4 e5 rfl rfl
  obtain ⟨h6, hI6, hG6⟩ := charged_edge hI5 hG5 e6 rfl rfl
  obtain ⟨h7, -, -⟩ := charged_edge hI6 hG6 e7 rfl rfl
  have ev5 : DecStepEv 0x40 P4 .idle cuA cu5 = [] := by decide
  have ev6 : DecStepEv 0x40 P5 .idle cu5 cu6 = [TempEv.ofInc 0] := by decide
  have ev7 : DecStepEv 0x40 P6 .idle cu6 cuB = [] := by decide
  rw [ev5, List.append_nil] at h5 h6 h7
  rw [ev6] at h6 h7
  rw [ev7, List.append_nil] at h7
  have e1 := hc4.holder_pos (site := .basecaseLt) (q := 0x880) (m := 0x840) (h := Pr.1) (sc := [])
    (by decide) rfl (by decide) rfl
  have e2 : ((P7.mine 0x40 : Int) + edgesFrom P7.g.V.heap (decPairS cuB) 0x40) =
      tempExcess ((logA ++ [TempEv.ofInc 0]).map TempEv.kind) := h7.2.2.2.1
  have hB : decPairS cuB = [] := rfl
  rw [hB, edgesFrom_nil] at e2
  exact ⟨logA, hc4, by rw [e1]; rfl, h5, h6, h7, rfl, by decide, rfl, hB, by rw [← e2]; rfl⟩

/-! ## The full witness's trace, charged -/

example : ∃ log, DecEmbedded A [] DecWitness.Qa 0 DecWitness.hfP 0x40 (DecWitness.P0 0 0)
      DecWitness.trP DecWitness.wordP log ∧
    DecCharged 0x40 [] (.idle, DecCursor.start DecWitness.wordP, []) (DecWitness.P0 0 0) ∧
    DecChargedCuts A [] DecWitness.Qa 0 DecWitness.hfP 0x40 (DecWitness.P0 0 0) DecWitness.trP
      DecWitness.wordP log :=
  DecWitness.traceP.holders_charged DecWitness.discP rfl (by decide)

end LeanObjectModelTests.DecCharged
