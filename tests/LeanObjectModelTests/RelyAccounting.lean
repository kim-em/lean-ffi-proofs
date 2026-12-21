/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.GlobalInv
import LeanObjectModelTests.ArrayGlobal
import LeanObjectModelTests.RelySteps

/-!
# A writing call's accounting, on small heaps

Non-vacuity of `Prim.accounting`, `TRun.accounting`, `TRun.balanced` and
`ARun.unique` (`RelyAccounting.lean`), each on a concrete heap:
- a drop freeing a constructor with a child (`RelySteps`' tests' drop of
  `P`): the write set is `P`'s address, and the child's logical change
  is `-1`, its edge from `P` gone, which its count follows;
- a shared array copy whose source holds the same element twice: the
  write set is the fresh copy's address, and the element's logical
  change is `+2` (its two new edges), the source's `-1`;
- a free of a constructor whose one edge is `stale` (its ownership is
  elsewhere, its count not written): the physical-only accounting
  (`CallBalanced`) gives the child `-1`, which its unchanged count does
  not follow, for every ledger it balances; the owning-edge accounting
  gives `0`, which it does;
- an interleaved run, one other thread's step (`RelySteps`' tests' drop
  of `P`) between two own steps (increments of the box): the
  accumulated accounting on the run's trace (`ARun`), `+2` on the box
  over an empty write set;
- the trace fixes the change: two drops of a shared constructor `K` (at
  `-2`, with an owning edge to a surviving box), the call's and another
  thread's, in either order. The two runs have the same endpoints,
  ledgers and totals, and so the same `GRun` indices, and different
  traces; the call's change on the box is `0` when it drops first (a
  live decrement) and `-1` when it drops second (its drop frees `K`),
  each fixed by its trace.
-/

namespace LeanObjectModelTests.RelyAccounting

open LeanObjectModel LeanObjectModelTests.GlobalInv

/-- The address profile these tests are stated at, as the other unit
tests' (`aarch64_va48`). -/
private abbrev A : AddrProfile := .aarch64_va48

/-! ## A drop freeing a constructor with a child -/

section Drop

open LeanObjectModelTests.RelySteps

/-- The drop of `P` (`RelySteps`' tests): it frees `P` and decrements
the box. -/
theorem dropPrim {rd : ByteReader} (hV : V₀.WF A rd) :
    Prim A (single 0x400) (fun _ => 0) (s₀ rd).g V₁ (setRcBytes rd (-2)) ([] ++ []) :=
  .decRef (L₂ := []) (pre hV) (drop rd) (by simp) skips

/-- Its write set is `P`'s address: `P` disappears, the box keeps its
body. -/
theorem drop_writes : WritesExactly V₀.heap V₁.heap [0x400] := by
  refine ⟨List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, fun x => ?_⟩
  by_cases h1 : x = 0x400
  · subst h1; decide
  by_cases h2 : x = 0x40
  · subst h2; decide
  · have e1 : (x == 0x400) = false := beq_false_of_ne h1
    have e2 : (x == 0x40) = false := beq_false_of_ne h2
    simp [V₀, V₁, H₁, RelySteps.l₀, RelySteps.l₁, LeanHeap.ofList, List.lookup, e1, e2, h1]

/-- The drop's accounting: its write set is `[0x400]`, the box's logical
change `-1` (its edge from `P`), `P`'s `-1` (the consumed reference),
and the box's count follows. -/
theorem drop_accounting {rd : ByteReader} (hV : V₀.WF A rd) :
    ∃ d, StepAccounted V₀.heap [] V₁.heap [] (single 0x400) (fun _ => 0) d ∧
      ∃ W, WritesExactly V₀.heap V₁.heap W ∧ W.Perm [0x400] ∧
      CallOwnedBalanced V₀.heap [] V₁.heap [] W (single 0x400) (fun _ => 0) d ∧
      CountsFollow V₀.heap V₁.heap d ∧ d 0x40 = -1 ∧ d 0x400 = -1 := by
  obtain ⟨d, hd⟩ := (dropPrim hV).accounting
  obtain ⟨W, hW, -, hB, hC⟩ := id hd
  have hp := hW.perm drop_writes
  refine ⟨d, hd, W, hW, hp, hB, hC, ?_, ?_⟩
  · rw [hB, ownedEdgesFrom_perm hp, ownedEdgesFrom_perm hp]; dsimp only [s₀]; decide
  · rw [hB, ownedEdgesFrom_perm hp, ownedEdgesFrom_perm hp]; dsimp only [s₀]; decide

example : ∃ d, StepAccounted V₀.heap [] V₁.heap [] (single 0x400) (fun _ => 0) d ∧ d 0x40 = -1 := by
  obtain ⟨rd, hV⟩ := wf₀
  obtain ⟨d, hd, -, -, -, -, -, h, -⟩ := drop_accounting hV
  exact ⟨d, hd, h⟩

end Drop

/-! ## A free with a stale edge -/

namespace Stale

/-- The constructor `C` (at `0x600`), whose one field is the leaf. -/
def C : Obj := (⟨1, 16, 1, 0⟩, .ctor [0x800] [])

/-- The leaf (at `0x800`), with no fields. -/
def leaf : Obj := (⟨1, 8, 0, 0⟩, .ctor [] [])

def l : List (Nat × Obj) := [(0x600, C), (0x800, leaf)]

/-- The invocation holds `C`; another thread holds the leaf, and `C`'s
edge to it is `stale`: its ownership is that thread's reference, its
count not written. -/
def hl : List (Nat × Nat) := [(0x600, 1), (0x800, 1)]

def own : Nat → Nat := heldOf [(0x600, 1)]

def L : List InFlight := [.stale 0x600 0x800]

def V : AllocView := ⟨.ofList l, [], [(0x600, 16), (0x800, 8)]⟩

theorem inv : GlobalInv V (heldOf hl) L [] :=
  ⟨globalCount_of_check (by decide), fun _ h => by cases h⟩

theorem own_le (q : Nat) : own q ≤ heldOf hl q := by
  simp only [own, heldOf, hl, List.lookup]
  by_cases h1 : q = 0x600
  · subst h1; decide
  · by_cases h2 : q = 0x800
    · subst h2; decide
    · simp [beq_false_of_ne h1, beq_false_of_ne h2]

theorem wf : ∃ rd, V.WF A rd := by
  obtain ⟨rd, h, hW⟩ := HeapListOK.encodes_within (A := A) (l := l) (by decide) (by decide)
  refine ⟨rd, h, List.nodup_nil, by simp [V], by decide, fun b hb => ?_, hW⟩
  have key : ∀ b ∈ V.blocks, ((LeanHeap.ofList l b.1).any fun o => decide (o.extent ≤ b.2)) ∧
      (∀ p ∈ l, p.1 ≠ b.1 → b.1 + b.2 ≤ p.1 ∨ p.1 + p.2.extent ≤ b.1) ∧ ObjAddrOK A b.1 b.2 := by
    decide
  obtain ⟨k1, k2, k3⟩ := key b hb
  unfold AllocView.BlockOK
  refine ⟨?_, fun c oc hc hne => k2 (c, oc) (mem_of_lookup hc) hne, fun q hq => ?_, k3⟩
  · cases hH : LeanHeap.ofList l b.1 with
    | none => rw [hH] at k1; cases k1
    | some o => rw [hH] at k1; exact ⟨o, hH, by simpa using k1⟩
  · simp [V] at hq

theorem freeRight {rd : ByteReader} (hV : V.WF A rd) :
    FreeObjectPreGlobal A V (heldOf hl) own L [] 0x600 rd :=
  ⟨⟨inv, own_le, by decide, fun x hx _ => by
      simp only [L, List.mem_singleton] at hx; subst hx; rfl,
    ⟨16, by simp [V], hV.2.2.2.2.1 _ (by simp [V]), hV.soleBlock (by simp [V])⟩,
    C, rfl, rfl⟩,
    C, rfl, trivial, ⟨16, by simp [V]⟩, hV.1.objAt rfl⟩

def s (rd : ByteReader) : GState := ⟨V, rd, heldOf hl, L, []⟩

/-- `lean_free_object(C)`: it hands its thread `C`'s owning edges, none
(`C`'s edge to the leaf is stale). -/
theorem freePrim {rd : ByteReader} (hV : V.WF A rd) :
    Prim A (single 0x600) (fun q => C.2.refs.count q - L.count (.stale 0x600 q)) (s rd)
      (V.freeObj 0x600) rd (L.filter fun x => x.src ≠ some 0x600) :=
  .freeObject (s := s rd) (op := C) (freeRight hV) rfl ⟨C, 16, rfl, (by decide : (0x600, 16) ∈ V.blocks), rfl, fun _ _ => rfl⟩

theorem free_writes : WritesExactly V.heap (V.freeObj 0x600).heap [0x600] := by
  refine ⟨List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, fun x => ?_⟩
  by_cases h1 : x = 0x600
  · subst h1; decide
  · simp [AllocView.freeObj, LeanHeap.erase, h1]

/-- **The physical-only accounting breaks.** Every ledger balanced on
the free's write set over physical edges gives the leaf `-1`, its edge
from `C` gone, and the leaf's count, unchanged, does not follow it. -/
theorem physical_fails (d : Nat → Int)
    (hB : CallBalanced V.heap (V.freeObj 0x600).heap [0x600] (single 0x600)
      (fun q => C.2.refs.count q - L.count (.stale 0x600 q)) d) :
    ¬ CountsFollow V.heap (V.freeObj 0x600).heap d := by
  intro hC
  have hd : d 0x800 = -1 := by rw [hB]; decide
  have := hC 0x800 leaf leaf rfl rfl
  rw [hd] at this
  have hk : rcKind leaf.1.rc = .st 1 := by decide
  rw [hk] at this
  simp [CountStep] at this

/-- **The owning-edge accounting holds.** The free's accounting: the
leaf's logical change is `0` (the stale edge owned nothing), which its
count follows; no ledger with this change is balanced over physical
edges. -/
theorem owned_holds {rd : ByteReader} (hV : V.WF A rd) :
    ∃ d, StepAccounted V.heap L (V.freeObj 0x600).heap (L.filter fun x => x.src ≠ some 0x600)
      (single 0x600) (fun q => C.2.refs.count q - L.count (.stale 0x600 q)) d ∧
      d 0x800 = 0 ∧ d 0x600 = -1 ∧
      ¬ CallBalanced V.heap (V.freeObj 0x600).heap [0x600] (single 0x600)
        (fun q => C.2.refs.count q - L.count (.stale 0x600 q)) d := by
  obtain ⟨d, hd⟩ := (freePrim hV).accounting
  obtain ⟨W, hW, -, hB, hC⟩ := id hd
  have hp := hW.perm free_writes
  have h8 : d 0x800 = 0 := by
    rw [hB, ownedEdgesFrom_perm hp, ownedEdgesFrom_perm hp]; dsimp only [s]; decide
  refine ⟨d, hd, h8, ?_, fun hP => physical_fails d hP hC⟩
  rw [hB, ownedEdgesFrom_perm hp, ownedEdgesFrom_perm hp]; dsimp only [s]; decide

example : ∃ d : Nat → Int, StepAccounted V.heap L (V.freeObj 0x600).heap []
    (single 0x600) (fun _ => 0) d ∧ d 0x800 = 0 := by
  obtain ⟨rd, hV⟩ := wf
  obtain ⟨d, h, h8, -⟩ := owned_holds hV
  have e : (fun q => C.2.refs.count q - L.count (.stale 0x600 q)) = fun _ => 0 := by
    funext q
    by_cases hq : q = 0x800
    · subst hq; decide
    · simp [C, L, ObjBody.refs, ObjBody.fields, IsScalar, Ne.symm hq]
  have e' : (L.filter fun x => x.src ≠ some 0x600) = [] := by decide
  rw [e, e'] at h
  exact ⟨d, h, h8⟩

end Stale

/-! ## An interleaved run -/

section Interleaved

open LeanObjectModelTests.RelySteps

/-- Before the call's first step: `P` and the box at `-2` (its edge from
`P` and the caller's reference). -/
def lPre : List (Nat × Obj) := [(0x400, P), (0x40, box (-2))]

def VPre : AllocView := ⟨.ofList lPre, [], [(0x400, 16), (0x40, 16)]⟩

def heldPre : Nat → Nat := heldOf [(0x400, 1), (0x40, 1)]

/-- The run's first state: the call holds nothing yet. -/
def sPre (rd : ByteReader) : RunState := ⟨⟨VPre, setRcBytes rd (-2), heldPre, [], []⟩, fun _ => 0⟩

theorem countWordPre (rd : ByteReader) : CountWordAt A VPre (setRcBytes rd (-2)) 0x40 :=
  LeanObjectModelTests.ArrayGlobal.countWordAt_ofList (o := box (-2)) rfl (by decide)
    (by simp [RcRange, RelySteps.box, Layout.intMin, Layout.intMax]) (setRcBytes_at rd (-2)) (by decide)
    (by decide) (by simp) (by decide)

theorem incApartPre : IncCountApart VPre 0x40 := fun _ _ _ =>
  LeanObjectModelTests.ArrayGlobal.countApart_ofList (by decide) (by simp) (by decide)

theorem setRcPre : V₀ = { VPre with heap := VPre.heap.setRc 0x40 (incRefN (box (-2)).1.rc 1) } := by
  have e : incRefN (box (-2)).1.rc 1 = -3 := by decide
  rw [e]
  show (⟨_, _, _⟩ : AllocView) = ⟨_, _, _⟩
  congr 1
  funext x
  by_cases h1 : x = 0x40
  · subst h1; rfl
  · have e1 : (x == 0x40) = false := beq_false_of_ne h1
    simp [LeanHeap.setRc, VPre, lPre, RelySteps.l₀, LeanHeap.ofList, List.lookup, e1, h1]

/-- The call's first step: the increment of the box, `-2` to `-3`,
leaving the bytes encoding the heap after it. -/
theorem ownPre {rd : ByteReader} (hV : V₀.WF A rd) :
    OwnStep A Q caller (fun _ => 0) (fun q => if q = 0x40 then 1 else 0) (sPre rd) (s₀ rd) := by
  have hL : (sPre rd).g.L ++ List.replicate (incSkipped (box (-2)).1.rc 1) (.skippedInc 0x40) = [] :=
    show ([] : List InFlight) ++ _ = [] by decide
  have hinc : IncRefN 0x40 1 VPre (setRcBytes rd (-2)) (.ok (V₀, rd)) := by
    refine ⟨box (-2), rfl, setRcPre, fun x hx => (setRcBytes_writes rd (-2) x hx).symm, ?_⟩
    have e : incRefN (box (-2)).1.rc 1 = (box (-3)).1.rc := by decide
    show BytesAt rd 0x40 (rcBytes (incRefN (box (-2)).1.rc 1))
    rw [e]
    exact (hV.1.objAt (show V₀.heap 0x40 = some (box (-3)) from rfl)).rcBytes
  refine ⟨⟨?_, ?_, rfl, (discipline₀ rd).inv⟩, fun c o hc ho h => ?_, fun q => Nat.zero_le _,
    ?_, fun x hx => ?_⟩
  · have hp := Prim.incRefN (s := (sPre rd).g) (fun h => by cases h) rfl
      (by simp [RcRange, RelySteps.box, Layout.intMin, Layout.intMax]) (countWordPre rd) incApartPre
      (by decide) hinc
    rw [hL] at hp
    exact hp
  · funext q
    show held₀ q = heldPre q + _ - 0
    simp only [held₀, heldPre, heldOf, List.lookup, Nat.sub_zero]
    by_cases h1 : q = 0x400
    · subst h1; decide
    · by_cases h2 : q = 0x40
      · subst h2; decide
      · simp [beq_false_of_ne h1, beq_false_of_ne h2, h2]
  · obtain rfl := footprint hc; cases ho; exact absurd h (by decide)
  · funext q
    show mine q = 0 + _ - 0
    simp only [mine, heldOf, List.lookup]
    by_cases h : q = 0x40
    · subst h; decide
    · simp [beq_false_of_ne h, h]
  · -- it changes and acquires only the box, which the caller holds
    by_cases h : x = 0x40
    · subst h; exact .inr (.root (.inl (show 0 < 0 + caller 0x40 by decide)))
    · exfalso
      have e : (s₀ rd).g.V.heap x = (sPre rd).g.V.heap x := by
        have e1 : (x == 0x40) = false := beq_false_of_ne h
        simp [s₀, sPre, V₀, VPre, RelySteps.l₀, lPre, LeanHeap.ofList, List.lookup, e1]
      simp [e, h] at hx

/-- The increments keep every body. -/
theorem pre_bodies (rd : ByteReader) (x : Nat)
    (hx : ((sPre rd).g.V.heap x).map Prod.snd ≠ ((s₀ rd).g.V.heap x).map Prod.snd) : x ∈ ([] : List Nat) := by
  refine absurd ?_ hx
  by_cases h1 : x = 0x400
  · subst h1; rfl
  by_cases h2 : x = 0x40
  · subst h2; rfl
  · have e1 : (x == 0x400) = false := beq_false_of_ne h1
    have e2 : (x == 0x40) = false := beq_false_of_ne h2
    simp [s₀, sPre, V₀, VPre, RelySteps.l₀, lPre, LeanHeap.ofList, List.lookup, e1, e2]

theorem own_bodies (rd : ByteReader) (x : Nat)
    (hx : ((s₁ rd).g.V.heap x).map Prod.snd ≠ ((s₂ rd).g.V.heap x).map Prod.snd) : x ∈ ([] : List Nat) := by
  refine absurd ?_ hx
  by_cases h2 : x = 0x40
  · subst h2; rfl
  · have e2 : (x == 0x40) = false := beq_false_of_ne h2
    simp [s₁, s₂, V₁, V₂, H₁, H₂, RelySteps.l₁, LeanHeap.ofList, List.lookup, e2]

/-- **The accumulated accounting of an interleaved run.** The call's
increment of the box, another thread's drop of `P` (freeing `P`, the
box `-3` to `-2`), the call's second increment of the box: a `GRun`
whose accumulated logical change is `+2` on the box and nothing
elsewhere, balanced end to end on the empty write set (the call's steps
write no body), the other thread's step outside the call's ledger. -/
theorem interleaved {rd : ByteReader} (hV : V₀.WF A rd) :
    ∃ tr c p d, ARun (OwnStep A Q caller) (OtherStep A Q caller) tr c p d (sPre rd) (s₂ rd) ∧
      CallOwnedBalanced VPre.heap [] H₂ [] [] c p d ∧ d 0x40 = 2 ∧ ∀ a, a ≠ 0x40 → d a = 0 := by
  have hrun := TRun.own (own := fun c p s₁ s₂ => OwnStep A Q caller c p s₁ s₂ ∧
      ∀ x, (s₁.g.V.heap x).map Prod.snd ≠ (s₂.g.V.heap x).map Prod.snd → x ∈ ([] : List Nat))
    (env := fun c p s₁ s₂ => OtherStep A Q caller c p s₁ s₂ ∧ ∀ b ∈ ([] : List Nat),
      (s₁.g.V.heap b).map Prod.snd = (s₂.g.V.heap b).map Prod.snd ∧
        ∀ a, s₂.g.L.count (.stale b a) = s₁.g.L.count (.stale b a))
    ⟨ownPre hV, pre_bodies rd⟩
    (.env ⟨envStep hV, fun _ h => absurd h List.not_mem_nil⟩
      (.own ⟨ownStep rd, own_bodies rd⟩ (.done _)))
  obtain ⟨d, hR, hB⟩ := TRun.balanced List.nodup_nil hrun
  refine ⟨_, _, _, d, hR, hB, ?_, ?_⟩
  · rw [hB]; simp [ownedEdgesFrom_nil]
  · intro a ha
    rw [hB]; simp [ownedEdgesFrom_nil, ha]

/-- Its run and its heaps' `CallRun`, with the same change. -/
example : ∃ (rd : ByteReader) (c p : Nat → Nat) (d : Nat → Int),
    GRun (OwnStep A Q caller) (OtherStep A Q caller) c p (sPre rd) (s₂ rd) ∧
    CallRun OwnAccounted (EnvHeaps (OtherStep A Q caller)) VPre.heap H₂ c p d ∧ d 0x40 = 2 := by
  obtain ⟨rd, hV⟩ := wf₀
  obtain ⟨_, c, p, d, hR, -, h, -⟩ := interleaved hV
  exact ⟨rd, c, p, d, hR.grun, hR.callRun, h⟩

end Interleaved

/-! ## A shared array copy with a repeated element -/

namespace Copy

open LeanObjectModelTests.ArrayGlobal (sarr anyFresh countWordAt_ofList countApart_ofList)

/-- An `Array` at the count `rc` holding the element `e` twice. -/
def arr2 (rc : Int) (e : Nat) : Obj := (⟨rc, 0, 0, Layout.tagArray⟩, .array 2 [e, e])

/-- The source `S` (`0x500`), multi-threaded at `-2` (two references
held), holding the `ByteArray` at `0x800` twice; the element at `-2`,
its two edges from `S`. -/
def l : List (Nat × Obj) := [(0x500, arr2 (-2) 0x800), (0x800, sarr (-2))]

def hl : List (Nat × Nat) := [(0x500, 2)]

/-- The invocation's reference to `S`. -/
def own : Nat → Nat := heldOf [(0x500, 1)]

def V : AllocView := ⟨.ofList l, [], [(0x500, 40), (0x800, 27)]⟩

def rd : ByteReader := readerOf l

theorem heap_S : V.heap 0x500 = some (arr2 (-2) 0x800) := rfl

theorem inv : GlobalInv V (heldOf hl) [] [] :=
  ⟨globalCount_of_check (by decide), fun _ h => by cases h⟩

theorem own_le (q : Nat) : own q ≤ heldOf hl q := by
  simp only [own, hl, heldOf, List.lookup]
  by_cases h : q = 0x500
  · subst h; decide
  · simp [beq_false_of_ne h]

theorem refs_S : (ObjBody.array 2 [0x800, 0x800]).refs = [0x800, 0x800] := rfl

/-- After the increments the drop of `S` exhausts nothing: `S` keeps a
reference besides the invocation's. -/
theorem not_exhausts {c : Nat} (h : DropExhausts (V.heap.incEach [0x800, 0x800]) 0x500 c) : False := by
  induction h with
  | @mk c o n R ho hn hR _ hle ih =>
    have hR0 : R = [] := by
      cases R with
      | nil => rfl
      | cons b R => exact absurd (ih b List.mem_cons_self) id
    subst hR0
    have key : ∀ p ∈ l, ((V.heap.incEach [0x800, 0x800]) p.1).all fun o =>
        (rcKind o.1.rc).logical.all fun n => 1 < n := by decide
    obtain ⟨o₁, ho₁, -⟩ := LeanHeap.incEach_some ho
    have k := key (c, o₁) (mem_of_lookup ho₁)
    simp only [ho, Option.all_some, hn] at k
    have hlt : 1 < n := by simpa using k
    have hle' : n ≤ edgesFrom (V.heap.incEach [0x800, 0x800]) [] c + (if c = 0x500 then 1 else 0) := hle
    have h0 : edgesFrom (V.heap.incEach [0x800, 0x800]) [] c = 0 := rfl
    split at hle' <;> omega

theorem countWord_e : CountWordAt A V rd 0x800 :=
  countWordAt_ofList rfl (by decide) (by unfold RcRange; decide) (by decide) (by decide) (by decide)
    (by simp) (by decide)

theorem countWord_S : CountWordAt A V rd 0x500 :=
  countWordAt_ofList rfl (by decide) (by unfold RcRange; decide) (by decide) (by decide) (by decide)
    (by simp) (by decide)

/-- The copy's domain: the shared path, the element's count word
readable and apart, the drop of `S` after the increments exhausting
nothing. -/
theorem copyPre : CopyArrayPreGlobal A (heldOf hl) own [] [] 0x500 false V rd := by
  refine ⟨inv, own_le, by decide, _, _, _, heap_S,
    (by decide : ObjAt A rd 0x500 (arr2 (-2) 0x800)).arraySourceAt, by decide, by simp,
    fun h => absurd h (by decide), fun _ => ⟨fun c hc => ⟨by simp, ?_⟩, ?_⟩⟩
  · rw [refs_S] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hc; subst hc
    exact ⟨countWord_e, fun _ _ _ => countApart_ofList (by decide) (by simp) (by decide)⟩
  rw [refs_S]
  refine ⟨inv, own_le, by decide, fun x hx => by simp at hx, fun c hc => ?_,
    fun c hc => absurd hc fun h => not_exhausts h⟩
  rcases hc with rfl | ⟨b, ob, hb, -, -⟩
  · exact countWord_S
  · exact (not_exhausts hb).elim

/-- The copy, at `0xa00`. -/
def o : Obj := copyArrayObj (arr2 (-2) 0x800).1 (expandCap 2 false) [0x800, 0x800]

def rd₁ : ByteReader := fun x =>
  if 0xa00 ≤ x ∧ x < 0xa28 then readerOf [(0xa00, o)] x else rd x

/-- After the increments: the element at `-4`. -/
def V₂ : AllocView := { (V.addObj 0xa00 o) with heap := (V.addObj 0xa00 o).heap.incEach [0x800, 0x800] }

def rd₂ : ByteReader := fun x =>
  if 0x800 ≤ x ∧ x < 0x804 then (rcBytes (-4))[x - 0x800]? else rd₁ x

theorem inc : IncEach (ObjBody.array 2 [0x800, 0x800]).refs (V.addObj 0xa00 o) rd₁ V₂ rd₂ := by
  rw [refs_S]
  refine ⟨rfl, fun x hx => ?_, fun c oc hc hne => ?_⟩
  · have k := hx 0x800 (sarr (-2)) rfl (by decide)
    simp only [rd₂]; split
    · omega
    · rfl
  · by_cases h : c = 0x800
    · subst h
      have e : (V.addObj 0xa00 o).heap 0x800 = some (sarr (-2)) := rfl
      rw [e] at hc; cases hc; decide
    · have e : [0x800, 0x800].count c = 0 := by simp [Ne.symm h]
      rw [e] at hne; exact absurd rfl hne

/-- After the drop of `S`: `S` at `-1`. -/
def V' : AllocView := { V₂ with heap := V₂.heap.setRc 0x500 (-1) }

def rd' : ByteReader := fun x =>
  if 0x500 ≤ x ∧ x < 0x504 then (rcBytes (-1))[x - 0x500]? else rd₂ x

theorem dec : DecRef 0x500 V₂ rd₂ (.ok (V', rd')) := by
  refine ⟨arr2 (-2) 0x800, rfl, ?_⟩
  show RcUpdate (fun _ => -1) 0x500 V₂ rd₂ V' rd'
  refine ⟨arr2 (-2) 0x800, rfl, rfl, fun x hx => ?_, ?_⟩
  · simp only [rd']; split
    · omega
    · rfl
  · intro i hi
    have hi' : i < 4 := by simpa [rcBytes, leBytes] using hi
    simp only [rd', show 0x500 ≤ 0x500 + i ∧ 0x500 + i < 0x504 by omega, and_self, ↓reduceIte,
      Nat.add_sub_cancel_left]
    exact List.getElem?_eq_getElem hi

/-- The run of the shared path: the copy written at `0xa00`, the element
incremented twice (`-2` to `-4`), `S` decremented (`-2` to `-1`). -/
theorem run : CopyExpandArray anyFresh 0x500 false V rd (.ok (0xa00, V', rd')) := by
  refine ⟨(arr2 (-2) 0x800).1, 2, [0x800, 0x800], rfl, ?_⟩
  refine ⟨⟨by decide, by decide, by decide, fun c oc hc => ?_, fun q hq => by simp [V] at hq,
    fun b hb => ?_⟩, rd₁, fun x hx => ?_, by decide, ⟨V₂, rd₂, inc, dec⟩⟩
  · have hm := mem_of_lookup hc
    simp only [l, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with e | e <;> cases e <;> decide
  · simp only [V, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> decide
  · have hx' : ¬ (0xa00 ≤ x ∧ x < 0xa28) := by
      have : o.extent = 40 := by decide
      change x < 0xa00 ∨ 0xa00 + o.extent ≤ x at hx
      rw [this] at hx; omega
    simp only [rd₁, hx', ite_false]

theorem skips : CopyArraySkips V.heap V'.heap 0x500 0xa00 [] := by
  refine ⟨_, heap_S, fun h => absurd h (by decide), fun _ => ⟨o, rfl, [], [], ⟨by simp, fun c => ?_⟩,
    .inl ⟨_, _, rfl, rfl, by decide⟩, by simp⟩⟩
  by_cases h : c = 0x800
  · subst h; decide
  · have e : o.2.refs.count c = 0 := by
      simp [o, copyArrayObj, ObjBody.refs, ObjBody.fields, IsScalar, Ne.symm h]
    simp only [e, List.count_nil]
    cases V.heap.set 0xa00 o c <;> rfl

def g : GState := ⟨V, rd, heldOf hl, [], []⟩

theorem copyPrim : Prim A (single 0x500) (single 0xa00) g V' rd' ([] ++ []) :=
  .copyArray (s := g) (own := own) copyPre
    (fun c oc hc => by
      have hm := mem_of_lookup hc
      simp only [l, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with e | e <;> cases e <;> decide)
    (fun c oc hc => by
      have hm := mem_of_lookup hc
      simp only [l, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with e | e <;> cases e <;> (unfold RcRange; decide))
    run (by simp) (fun _ _ _ => rfl) skips

/-- Its write set is the copy's address: `S` and the element keep their
bodies, only their counts move. -/
theorem copy_writes : WritesExactly V.heap V'.heap [0xa00] := by
  refine ⟨List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, fun x => ?_⟩
  by_cases h1 : x = 0xa00
  · subst h1; decide
  by_cases h2 : x = 0x500
  · subst h2; decide
  by_cases h3 : x = 0x800
  · subst h3; decide
  · have e2 : (x == 0x500) = false := beq_false_of_ne h2
    have e3 : (x == 0x800) = false := beq_false_of_ne h3
    simp [V', V₂, V, l, LeanHeap.setRc, AllocView.addObj, LeanHeap.set, LeanHeap.incEach,
      LeanHeap.ofList, List.lookup, h1, h2, e2, e3]

/-- **The shared copy's accounting.** Its write set is `[0xa00]`; the
element's logical change is `+2`, its two new edges from the copy (the
repeated element counted twice), which its count follows (`-2` to
`-4`); `S`'s is `-1`, the consumed reference (`-2` to `-1`), though `S`
is outside the write set; the copy's `+1`, the produced one. -/
theorem copy_accounting :
    ∃ d W, WritesExactly V.heap V'.heap W ∧ W.Perm [0xa00] ∧
      CallOwnedBalanced V.heap [] V'.heap [] W (single 0x500) (single 0xa00) d ∧
      CountsFollow V.heap V'.heap d ∧ d 0x800 = 2 ∧ d 0x500 = -1 ∧ d 0xa00 = 1 := by
  obtain ⟨d, W, hW, -, hB, hC⟩ := copyPrim.accounting
  have hp := hW.perm copy_writes
  refine ⟨d, W, hW, hp, hB, hC, ?_, ?_, ?_⟩ <;>
    (rw [hB, ownedEdgesFrom_perm hp, ownedEdgesFrom_perm hp]; dsimp only [g]; decide)

end Copy

/-! ## The trace fixes the change: two orders of two drops -/

namespace Order

open LeanObjectModelTests.RelySteps (box)

/-- A constructor (at `0x400`) with one field, the box at `0x40`. -/
def K (rc : Int) : Obj := (⟨rc, 16, 1, 0⟩, .ctor [0x40] [])

/-- `K` multi-threaded at `-2`, held by the call and by another thread;
the box at `-2`, its edge from `K` and a third reference. -/
def l₀ : List (Nat × Obj) := [(0x400, K (-2)), (0x40, box (-2))]

def l₁ : List (Nat × Obj) := [(0x400, K (-1)), (0x40, box (-2))]

def l₂ : List (Nat × Obj) := [(0x40, box (-1))]

def blocks : List (Nat × Nat) := [(0x400, 16), (0x40, 16)]

def V₀ : AllocView := ⟨.ofList l₀, [], blocks⟩

def V₁ : AllocView := ⟨.ofList l₁, [], blocks⟩

def H₂ : LeanHeap := .ofList l₂

def V₂ : AllocView := { V₁ with heap := H₂, blocks := V₁.blocks.filter fun b => b.1 ∉ [0x400] }

def held₀ : Nat → Nat := heldOf [(0x400, 2), (0x40, 1)]

def held₁ : Nat → Nat := heldOf [(0x400, 1), (0x40, 1)]

def held₂ : Nat → Nat := heldOf [(0x40, 1)]

/-- The bytes with the count word at `a` holding `rc`. -/
def setRcAt (rd : ByteReader) (a : Nat) (rc : Int) : ByteReader := fun x =>
  if a ≤ x ∧ x < a + 4 then (rcBytes rc)[x - a]? else rd x

theorem setRcAt_at (rd : ByteReader) (a : Nat) (rc : Int) : BytesAt (setRcAt rd a rc) a (rcBytes rc) := by
  intro i hi
  have hi' : i < 4 := by simpa [rcBytes, leBytes] using hi
  simp only [setRcAt, show a ≤ a + i ∧ a + i < a + 4 by omega, and_self, ↓reduceIte,
    Nat.add_sub_cancel_left]
  exact List.getElem?_eq_getElem hi

theorem setRcAt_writes (rd : ByteReader) (a : Nat) (rc : Int) : WritesOnly rd (setRcAt rd a rc) a 4 := by
  intro x hx
  simp only [setRcAt]
  split
  · omega
  · rfl

theorem wf₀ : ∃ rd, V₀.WF A rd := by
  obtain ⟨rd, h, hW⟩ := HeapListOK.encodes_within (A := A) (l := l₀) (by decide) (by decide)
  refine ⟨rd, h, List.nodup_nil, by simp [V₀], by decide, fun b hb => ?_, hW⟩
  have key : ∀ b ∈ V₀.blocks, ((LeanHeap.ofList l₀ b.1).any fun o => decide (o.extent ≤ b.2)) ∧
      (∀ p ∈ l₀, p.1 ≠ b.1 → b.1 + b.2 ≤ p.1 ∨ p.1 + p.2.extent ≤ b.1) ∧ ObjAddrOK A b.1 b.2 := by
    decide
  obtain ⟨k1, k2, k3⟩ := key b hb
  unfold AllocView.BlockOK
  refine ⟨?_, fun c oc hc hne => k2 (c, oc) (mem_of_lookup hc) hne, fun q hq => ?_, k3⟩
  · cases hH : LeanHeap.ofList l₀ b.1 with
    | none => rw [hH] at k1; cases k1
    | some o => rw [hH] at k1; exact ⟨o, hH, by simpa using k1⟩
  · simp [V₀] at hq

theorem setRc₀ : V₁ = { V₀ with heap := V₀.heap.setRc 0x400 ((fun _ => (-1 : Int)) (K (-2)).1.rc) } := by
  show (⟨_, _, _⟩ : AllocView) = ⟨_, _, _⟩
  congr 1
  funext x
  by_cases h1 : x = 0x400
  · subst h1; rfl
  · have e1 : (x == 0x400) = false := beq_false_of_ne h1
    simp [LeanHeap.setRc, V₀, l₀, l₁, LeanHeap.ofList, List.lookup, e1, h1]

/-- The first drop (`lean_dec_ref` of `K`, `-2` to `-1`): a live
decrement, whoever makes it. -/
theorem rcUpd (rd : ByteReader) :
    RcUpdate (fun _ => -1) 0x400 V₀ rd V₁ (setRcAt rd 0x400 (-1)) :=
  ⟨K (-2), rfl, setRc₀, setRcAt_writes _ _ _, setRcAt_at _ _ _⟩

theorem wf₁ {rd : ByteReader} (hV : V₀.WF A rd) : V₁.WF A (setRcAt rd 0x400 (-1)) :=
  hV.rcUpdate (rcUpd rd) fun _ _ => by simp [Layout.intMin, Layout.intMax]

def s₀ (rd : ByteReader) : RunState := ⟨⟨V₀, rd, held₀, [], []⟩, fun _ => 0⟩

def s₁ (rd : ByteReader) : RunState := ⟨⟨V₁, setRcAt rd 0x400 (-1), held₁, [], []⟩, fun _ => 0⟩

def s₂ (rd : ByteReader) : RunState :=
  ⟨⟨V₂, setRcAt (setRcAt rd 0x400 (-1)) 0x40 (-1), held₂, [], []⟩, fun _ => 0⟩

/-- The steps, by either thread: a modelled primitive (`EnvPrim`). -/
abbrev Step (c p : Nat → Nat) (s s' : RunState) : Prop := EnvPrim A c p s.g s'.g

theorem step₁ {rd : ByteReader} (hV : V₀.WF A rd) :
    Step (single 0x400) (fun _ => 0) (s₀ rd) (s₁ rd) := by
  have hL : (s₀ rd).g.L ++
      (if (rawCount (K (-2)).1.rc).isSome ∧ (-1 : Int) = (K (-2)).1.rc then [.skippedDrop 0x400] else []) =
      [] := show ([] : List InFlight) ++ _ = [] by decide
  have hp := Prim.decRefLive (s := (s₀ rd).g) (a := 0x400) (o := K (-2)) (rc' := -1)
    (show 1 ≤ held₀ 0x400 by decide) rfl (by decide) (hV.countWordAt rfl)
    ⟨K (-2), -1, rfl, by decide, rcUpd rd⟩
  rw [hL] at hp
  refine ⟨hp, ?_, rfl,
    show GlobalInv V₁ held₁ [] [] from ⟨globalCount_of_check (l := l₁) (by decide), fun _ h => by cases h⟩⟩
  funext q
  show held₁ q = held₀ q + 0 - single 0x400 q
  simp only [held₀, held₁, heldOf, List.lookup, Nat.add_zero]
  by_cases h1 : q = 0x400
  · subst h1; decide
  · by_cases h2 : q = 0x40
    · subst h2; decide
    · simp [beq_false_of_ne h1, beq_false_of_ne h2, single_ne h1]

/-- What the second drop of `K` can exhaust: `K` alone. -/
theorem exhausts_eq {c : Nat} (h : DropExhausts V₁.heap 0x400 c) : c = 0x400 := by
  induction h with
  | @mk c o n R ho hn hR _ hle ih =>
    by_cases e : c = 0x400
    · exact e
    have key : ∀ p ∈ l₁, p.1 ≠ 0x400 → (rcKind p.2.1.rc).logical.all
        fun n => edgesFrom V₁.heap [0x400] p.1 + single 0x400 p.1 < n := by decide
    have k := key (c, o) (mem_of_lookup ho) e
    rw [hn] at k
    have hlt : edgesFrom V₁.heap [0x400] c + single 0x400 c < n := by simpa using k
    have hle' : n ≤ edgesFrom V₁.heap R c + single 0x400 c := hle
    have := edgesFrom_le_of_sub (H := V₁.heap) (S := [0x400]) hR (by decide)
      (fun b hb => by simp [ih b hb]) c
    omega

theorem other_le (q : Nat) : heldOf [(0x400, 1)] q ≤ held₁ q := by
  simp only [held₁, heldOf, List.lookup]
  by_cases h1 : q = 0x400
  · subst h1; decide
  · by_cases h2 : q = 0x40
    · subst h2; decide
    · simp [beq_false_of_ne h1, beq_false_of_ne h2]

theorem pre {rd : ByteReader} (hV : V₁.WF A rd) :
    DropPreGlobal A held₁ (heldOf [(0x400, 1)]) [] [] 0x400 V₁ rd := by
  refine ⟨⟨globalCount_of_check (l := l₁) (by decide), fun _ h => by cases h⟩, other_le, by decide,
    DropLedgerOK.nil _ _, hV.dropCountWords rfl, hV.dropFrees fun c hc o ho => ?_⟩
  obtain rfl := exhausts_eq hc
  cases ho
  exact ⟨⟨16, by simp [V₁, blocks]⟩, by unfold Packable; decide, fun _ _ => by simp [K]⟩

theorem del : Deletion V₁.heap 0x400 [0x400] H₂ where
  nodup := by decide
  head := rfl
  lifo := ⟨1, by decide⟩
  order := by
    intro i hi
    simp only [List.length_singleton, Nat.lt_one_iff] at hi; subst hi
    refine ⟨K (-1), rfl, ?_⟩
    simp [edgesFrom]
    decide
  freed := by
    intro c hc
    simp only [List.mem_singleton] at hc; subst hc; rfl
  survivors := by
    intro c o hc hcF
    have hm := mem_of_lookup hc
    simp only [l₁, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp at hcF
    · exact ⟨_, by decide, rfl⟩
  absent := by
    intro c hc
    by_cases h1 : c = 0x400
    · subst h1; cases hc
    · by_cases h2 : c = 0x40
      · subst h2; cases hc
      · have e2 : (c == 0x40) = false := beq_false_of_ne h2
        simp [H₂, LeanHeap.ofList, l₂, List.lookup, e2]

theorem bytes (rd : ByteReader) :
    DeletionBytes V₁.blocks V₁.heap H₂ [0x400] rd (setRcAt rd 0x40 (-1)) := by
  have changed : ∀ c o o', V₁.heap c = some o → H₂ c = some o' → o'.1.rc ≠ o.1.rc →
      c = 0x40 ∧ o' = box (-1) := by
    intro c o o' hc hc' hne
    by_cases h2 : c = 0x40
    · subst h2; cases hc'; exact ⟨rfl, rfl⟩
    · have e2 : (c == 0x40) = false := beq_false_of_ne h2
      simp [H₂, LeanHeap.ofList, l₂, List.lookup, e2] at hc'
  refine ⟨fun x _ _ hrc => ?_, fun c o o' hc hc' hne => ?_⟩
  · have k := hrc 0x40 (box (-2)) (box (-1)) rfl rfl (by decide)
    exact setRcAt_writes rd 0x40 (-1) x (by omega)
  · obtain ⟨rfl, rfl⟩ := changed c o o' hc hc' hne
    exact setRcAt_at rd 0x40 (-1)

theorem skips : DropSkips V₁.heap V₂.heap 0x400 [] := by
  refine .inr ⟨[0x400], del, by simp, fun c => ?_⟩
  simp only [List.count_nil, deletionSkipped]
  by_cases h1 : c = 0x400
  · subst h1; decide
  by_cases h2 : c = 0x40
  · subst h2; decide
  · have e1 : (c == 0x400) = false := beq_false_of_ne h1
    have e2 : (c == 0x40) = false := beq_false_of_ne h2
    simp [V₁, l₁, LeanHeap.ofList, List.lookup, e1, e2]

/-- The second drop (`lean_dec_ref` of `K`, from `-1`): it frees `K` and
decrements the box, whoever makes it. -/
theorem step₂ {rd : ByteReader} (hV : V₀.WF A rd) :
    Step (single 0x400) (fun _ => 0) (s₁ rd) (s₂ rd) := by
  have hp := Prim.decRef (s := (s₁ rd).g) (L₂ := []) (pre (wf₁ hV))
    ⟨K (-1), rfl, ⟨[0x400], H₂, del, rfl, bytes _⟩⟩ (by simp) skips
  refine ⟨hp, ?_, rfl,
    show GlobalInv V₂ held₂ [] [] from ⟨globalCount_of_check (l := l₂) (by decide), fun _ h => by cases h⟩⟩
  funext q
  show held₂ q = held₁ q + 0 - single 0x400 q
  simp only [held₁, held₂, heldOf, List.lookup, Nat.add_zero]
  by_cases h1 : q = 0x400
  · subst h1; decide
  · by_cases h2 : q = 0x40
    · subst h2; decide
    · simp [beq_false_of_ne h1, beq_false_of_ne h2, single_ne h1]

/-- The call drops first: its step is the live decrement. -/
def trFirst (rd : ByteReader) : List RunStep :=
  [⟨true, single 0x400, fun _ => 0, s₁ rd⟩, ⟨false, single 0x400, fun _ => 0, s₂ rd⟩]

/-- The call drops second: its step frees `K`. -/
def trSecond (rd : ByteReader) : List RunStep :=
  [⟨false, single 0x400, fun _ => 0, s₁ rd⟩, ⟨true, single 0x400, fun _ => 0, s₂ rd⟩]

/-- The two runs have the same endpoints, ledgers and totals (the same
`GRun` indices) and different traces. -/
theorem runs {rd : ByteReader} (hV : V₀.WF A rd) :
    TRun Step Step (trFirst rd) (fun q => single 0x400 q + (fun _ => 0) q)
      (fun q => (fun _ => 0) q + (fun _ => 0) q) (s₀ rd) (s₂ rd) ∧
    TRun Step Step (trSecond rd) (fun q => single 0x400 q + (fun _ => 0) q)
      (fun q => (fun _ => 0) q + (fun _ => 0) q) (s₀ rd) (s₂ rd) ∧
    trFirst rd ≠ trSecond rd :=
  ⟨.own (step₁ hV) (.env (step₂ hV) (.done _)), .env (step₁ hV) (.own (step₂ hV) (.done _)),
    fun h => by cases h⟩

theorem writes₁ : WritesExactly V₀.heap V₁.heap [] := by
  refine ⟨List.nodup_nil, fun x => ?_⟩
  simp only [List.not_mem_nil, false_iff, Decidable.not_not]
  by_cases h1 : x = 0x400
  · subst h1; rfl
  by_cases h2 : x = 0x40
  · subst h2; rfl
  · have e1 : (x == 0x400) = false := beq_false_of_ne h1
    have e2 : (x == 0x40) = false := beq_false_of_ne h2
    simp [V₀, V₁, l₀, l₁, LeanHeap.ofList, List.lookup, e1, e2]

theorem writes₂ : WritesExactly V₁.heap V₂.heap [0x400] := by
  refine ⟨List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, fun x => ?_⟩
  by_cases h1 : x = 0x400
  · subst h1; decide
  by_cases h2 : x = 0x40
  · subst h2; decide
  · have e1 : (x == 0x400) = false := beq_false_of_ne h1
    have e2 : (x == 0x40) = false := beq_false_of_ne h2
    simp [V₁, V₂, H₂, l₁, l₂, LeanHeap.ofList, List.lookup, e1, e2, h1]

/-- When the call drops first, its change on the box is `0`. -/
theorem first_box {rd : ByteReader} {c p : Nat → Nat} {d : Nat → Int}
    (h : ARun Step Step (trFirst rd) c p d (s₀ rd) (s₂ rd)) : d 0x40 = 0 := by
  cases h with
  | own _ ha h' =>
    cases h' with
    | env _ h'' =>
      cases h''
      obtain ⟨W, hW, -, hB, -⟩ := ha
      have hp := hW.perm writes₁
      show _ + 0 = 0
      rw [hB, ownedEdgesFrom_perm hp, ownedEdgesFrom_perm hp]; dsimp only [s₀, s₁]; decide

/-- When the call drops second, its drop frees `K`, and its change on the
box is `-1`. -/
theorem second_box {rd : ByteReader} {c p : Nat → Nat} {d : Nat → Int}
    (h : ARun Step Step (trSecond rd) c p d (s₀ rd) (s₂ rd)) : d 0x40 = -1 := by
  cases h with
  | env _ h' =>
    cases h' with
    | own _ ha h'' =>
      cases h''
      obtain ⟨W, hW, -, hB, -⟩ := ha
      have hp := hW.perm writes₂
      show _ + 0 = -1
      rw [hB, ownedEdgesFrom_perm hp, ownedEdgesFrom_perm hp]; dsimp only [s₁, s₂]; decide

/-- **The two orders.** Each traced run is accounted, its change fixed by
its trace (`ARun.unique`), and the changes differ on the box: `0` when
the call drops first, `-1` when it drops second. -/
theorem orders {rd : ByteReader} (hV : V₀.WF A rd) :
    ∃ d₁ d₂, ARun Step Step (trFirst rd) (fun q => single 0x400 q + (fun _ => 0) q)
        (fun q => (fun _ => 0) q + (fun _ => 0) q) d₁ (s₀ rd) (s₂ rd) ∧
      ARun Step Step (trSecond rd) (fun q => single 0x400 q + (fun _ => 0) q)
        (fun q => (fun _ => 0) q + (fun _ => 0) q) d₂ (s₀ rd) (s₂ rd) ∧
      d₁ 0x40 = 0 ∧ d₂ 0x40 = -1 ∧ d₁ ≠ d₂ := by
  obtain ⟨hA, hB, -⟩ := runs hV
  obtain ⟨d₁, h₁⟩ := hA.accounted fun _ _ _ _ h => h.1.accounting
  obtain ⟨d₂, h₂⟩ := hB.accounted fun _ _ _ _ h => h.1.accounting
  have e₁ := first_box h₁
  have e₂ := second_box h₂
  exact ⟨d₁, d₂, h₁, h₂, e₁, e₂, fun h => by rw [h] at e₁; omega⟩

/-- Uniqueness on each trace. -/
example {rd : ByteReader} {c p c' p' : Nat → Nat} {d d' : Nat → Int}
    (h : ARun Step Step (trSecond rd) c p d (s₀ rd) (s₂ rd))
    (h' : ARun Step Step (trSecond rd) c' p' d' (s₀ rd) (s₂ rd)) : d = d' := h.unique h'

example : ∃ (rd : ByteReader) (d₁ d₂ : Nat → Int),
    ARun Step Step (trFirst rd) (fun q => single 0x400 q + (fun _ => 0) q)
        (fun q => (fun _ => 0) q + (fun _ => 0) q) d₁ (s₀ rd) (s₂ rd) ∧
      ARun Step Step (trSecond rd) (fun q => single 0x400 q + (fun _ => 0) q)
        (fun q => (fun _ => 0) q + (fun _ => 0) q) d₂ (s₀ rd) (s₂ rd) ∧ d₁ ≠ d₂ := by
  obtain ⟨rd, hV⟩ := wf₀
  obtain ⟨d₁, d₂, h₁, h₂, -, -, h⟩ := orders hV
  exact ⟨rd, d₁, d₂, h₁, h₂, h⟩

end Order

end LeanObjectModelTests.RelyAccounting
