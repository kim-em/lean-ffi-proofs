/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.GetSplit

/-!
# The call's fixed reach needs `DisciplineS.threadLocal`

`OtherStepT.callStableReach_keep` (CallStableKeep.lean) keeps what the
call reaches through fixed slots across another thread's step, from a
state of `DisciplineS`. Its `OtherStepT` fields alone do not give it.

The call and another thread each hold one reference to a constructor `r`
(at `0x100`, count 2). Its field owns a single-threaded array `y` (at
`0x200`, count 1) `[a, lean_box(0)]`, whose first slot is the sole owning
edge to a multi-threaded `a` (at `0x300`, count -1). The call reaches `a`
through fixed slots, `r → y → a` (`reach₀`). The other thread copies the
scalar over the first slot and takes the displaced reference to `a`
(`SlotAct.copy`, `EnvStepX.slot`): an `OtherStepT` step (`step`), its
`access` met through the other thread's reference to `r`, its `notHeld`
by `y` (which neither the call nor its caller holds), its `stores` with
no slot gained, its `staleRule` with no `stale` entry changed. After it
the call does not reach `a` at all (`lost`). `DisciplineS.threadLocal`
excludes the state before it: `y` is single-threaded, the call reaches
it, and the other thread reaches it too (`not_threadLocal`), so no
`DisciplineS` holds there (`no_discipline`).

**An unshared ref's word is a fixed slot** (`UnsharedRef`): the call
holds a single-threaded `ST.Ref` (at `0x100`, count 1) whose word is its
only path to a multi-threaded, unfrozen box (at `0x40`, count -1), the
`lean_st_ref_get` single-threaded path (io.cpp:1548-1553: read the word,
increment its target). The call reaches the box through fixed slots
(`reachU`; `ObjBody.fixed` alone would drop the word, `word_dropped`), so
its checked increment's test opens (`check_own`, `OwnStepS.check`) and
its add lands (`land_own`, `OwnStepS.land`, `CheckedLand`). Another
thread, which reaches the box by no path, cannot open a check on it
(`env_check_rejected`, `OtherStepT.checkAccess`), though the record would
charge the box's headroom (`env_check_charges`); nor can it when only a
deletion reaches the box (`del_check_rejected`).
-/

namespace LeanObjectModelTests.CallStableKeep

open LeanObjectModel

private abbrev A : AddrProfile := .aarch64_va48

/-- The constructor `r`, held twice, its one field `y`. -/
def R : Obj := (⟨2, 16, 1, 0⟩, .ctor [0x200] [])

/-- The array `y`, single-threaded: `[a, lean_box(0)]`. -/
def Yarr : Obj := (⟨1, 0, 0, Layout.tagArray⟩, .array 2 [0x300, 1])

/-- `y` after the copy: the scalar over the first slot. -/
def Y' : Obj := (Yarr.1, .array 2 ([0x300, 1].set 0 1))

/-- The target `a`, multi-threaded. -/
def T : Obj := (⟨-1, 8, 0, 0⟩, .ctor [] [])

def H₀ : LeanHeap := fun x =>
  if x = 0x100 then some R else if x = 0x200 then some Yarr else if x = 0x300 then some T else none

def V₀ : AllocView := ⟨H₀, [], []⟩

def V₁ : AllocView := { V₀ with heap := V₀.heap.set 0x200 Y' }

/-- The threads hold two references to `r`. -/
def held₀ : Nat → Nat := fun q => if q = 0x100 then 2 else 0

/-- The other thread takes the displaced reference to `a`. -/
def held₁ : Nat → Nat := fun q => held₀ q + single 0x300 q - (fun _ => 0) q

/-- The call holds one of them; the caller nothing. -/
def mineR : Nat → Nat := fun q => if q = 0x100 then 1 else 0

def hf : Nat → Nat := fun _ => 0

def s₀ : RunState := ⟨⟨V₀, fun _ => none, held₀, [], [], [], [], [], [], []⟩, mineR,
  fun _ => False, fun _ => False, none⟩

def s₁ : RunState := ⟨⟨V₁, fun _ => none, held₁, [], [], [], [], [], [], []⟩, mineR,
  fun _ => False, fun _ => False, none⟩

/-! ## Before the step: the call reaches `a` through fixed slots -/

theorem reachY : CallAccessible hf s₀ 0x200 :=
  .edge (y := 0x100) (o := R) (.root (.inl (by decide))) rfl (by decide) trivial

/-- **The call reaches `a` through fixed slots**, `r → y → a`. -/
theorem reach₀ : CallStableReach hf s₀ 0x300 :=
  .edge (y := 0x200) (o := (Yarr.1, if isUnshared Yarr.1.rc then Yarr.2 else Yarr.2.fixed))
    (.edge (y := 0x100) (o := (R.1, if isUnshared R.1.rc then R.2 else R.2.fixed)) (.root (.inl (by decide)))
      (LeanHeap.fixed_eq_some (rfl : s₀.g.V.heap 0x100 = some R)) (by decide) trivial)
    (LeanHeap.fixed_eq_some (rfl : s₀.g.V.heap 0x200 = some Yarr)) (by decide) trivial

/-! ## The other thread's copy -/

theorem act : SlotAct 0x200 Yarr [] Y' [] (fun _ => 0) (single 0x300) :=
  SlotAct.copy (u := 0x300) (w := 1) (cap := 2) (elems := [0x300, 1]) rfl (.array (i := 0) rfl)
    (by decide) fun _ => by decide

/-- The caller holds nothing, so retains nothing. -/
theorem not_lretained {g : GState} {x : Nat} (h : LRetained hf g x) : False := by
  induction h with
  | root hr => exact absurd hr (Nat.lt_irrefl 0)
  | edge _ _ _ _ ih => exact ih

theorem heap_ne {x : Nat} (hx : x ≠ 0x200) : s₁.g.V.heap x = s₀.g.V.heap x := by
  show (if x = 0x200 then _ else _) = _
  exact ite_eq_right_iff.mpr fun h => absurd h hx

theorem not_changed {x : Nat} (hx : x ≠ 0x200) : ¬ s₀.g.Changed s₁.g x := fun h =>
  h.elim (fun e => e (heap_ne hx)) fun ⟨_, _, hne⟩ => hne fun _ _ _ => rfl

theorem Y'_refs (q : Nat) : Y'.2.refs.count q = 0 := by
  rw [show Y'.2.refs = [] by decide]; rfl

theorem heap₁_y : s₁.g.V.heap 0x200 = some Y' := rfl

theorem slot : EnvStepX A [] (fun _ => False) (fun _ => False) hf (fun _ => 0) (single 0x300)
    s₀.g s₁.g :=
  .slot (y := 0x200) (rfl : s₀.g.V.heap 0x200 = some Yarr) act (by decide) id
    (fun h => not_lretained h) (show (1 : Int) = 1 from rfl) rfl (fun _ => Nat.zero_le _) rfl rfl rfl
    (fun _ _ => rfl) (fun h => absurd h (by decide)) rfl rfl (.inr (by decide)) rfl rfl

theorem notPending {c p : Nat → Nat} (h : ∀ q, c q + s₀.mine q + hf q ≤ s₀.g.held q) (q : Nat) :
    c q + s₀.mine q + hf q + s₁.g.markHeld q + s₁.g.pendHeld q + s₀.g.L.count (.incPending q) ≤
      s₀.g.held q + min (p q + (s₀.g.L.count (.incPending q) - s₁.g.L.count (.incPending q)))
        (s₁.g.winHeld q - s₀.g.winHeld q) := by
  rw [GState.markHeld_nil rfl]
  have e : s₁.g.pendHeld q = 0 := by simp [GState.pendHeld, s₁]
  rw [e, show s₀.g.L = [] from rfl, List.count_nil]
  have := h q; omega

theorem mine_le (q : Nat) : 0 + s₀.mine q + hf q ≤ s₀.g.held q := by
  show 0 + (if q = 0x100 then 1 else 0) + 0 ≤ (if q = 0x100 then 2 else 0)
  split <;> omega

/-- **The copy is another thread's step** (`OtherStepT`, the call with no
writers): `access` through the other thread's reference to `r`, `notHeld`
at `y`, no slot gained (`stores`, `visibleGain`), no `stale` entry
changed (`staleRule`). -/
theorem step : OtherStepT A [] (fun _ => False) (fun _ => False) 1 (· ∈ ([] : List Nat)) hf
    (fun _ => 0) (single 0x300) s₀ s₁ where
  step := slot
  notCall := RunState.notCall_of_nil rfl rfl mine_le
  notPending := notPending mine_le
  mine_eq := rfl
  access x hx := by
    by_cases e₂ : x = 0x200
    · subst e₂; exact .inr (.inl (.edge (y := 0x100) (o := R) (.root (.inl (by decide))) rfl
        (by decide) trivial))
    by_cases e₃ : x = 0x300
    · subst e₃
      exact .inr (.inl (.edge (y := 0x200) (o := Yarr)
        (.edge (y := 0x100) (o := R) (.root (.inl (by decide))) rfl (by decide) trivial) rfl
        (by decide) trivial))
    rcases hx with hx | hx
    · exact absurd hx (not_changed e₂)
    · rw [single_ne e₃] at hx; exact absurd hx (Nat.lt_irrefl 0)
  stores x o' y hx hlt := by
    by_cases e : x = 0x200
    · subst e; rw [heap₁_y] at hx; cases hx; rw [Y'_refs] at hlt; exact absurd hlt (Nat.not_lt_zero _)
    · rw [heap_ne e] at hx; rw [hx] at hlt; exact absurd hlt (Nat.lt_irrefl _)
  notHeld x _ _ _ hch := by
    by_cases e : x = 0x200
    · subst e; decide
    · exact absurd hch (not_changed e)
  visibleGain x o o' y ho ho' hlt _ _ := by
    by_cases e : x = 0x200
    · subst e; rw [heap₁_y] at ho'; cases ho'; rw [Y'_refs] at hlt; exact absurd hlt (Nat.not_lt_zero _)
    · rw [heap_ne e, ho] at ho'; cases ho'; exact absurd hlt (Nat.lt_irrefl _)
  mineTok_eq := rfl
  hfTok_eq := rfl
  tokens _ h := by rcases h with h | h <;> exact h.elim
  staleRule _ _ _ _ hne := absurd rfl hne
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  newReserved _ h := absurd h (GState.not_reserved_nil rfl _)
  writerFrame _ hw _ := absurd hw (by rw [GState.writers_nil rfl]; exact List.not_mem_nil)
  callMarks := rfl
  pend_eq := .inl rfl
  pendFrame := GState.PendKept.of_nil rfl
  callChecks _ := rfl
  callWriters _ _ := rfl
  checkAccess _ _ h := absurd h (Nat.lt_irrefl _)
  callWin := rfl
  callWinRec _ _ _ _ := rfl
  noCallLoan _ _ := rfl

/-! ## After the step: the call does not reach `a` -/

theorem heap₁_cases {x : Nat} {o : Obj} (h : s₁.g.V.heap x = some o) :
    (x = 0x100 ∧ o = R) ∨ (x = 0x200 ∧ o = Y') ∨ (x = 0x300 ∧ o = T) := by
  by_cases e₂ : x = 0x200
  · subst e₂; rw [heap₁_y] at h; cases h; exact .inr (.inl ⟨rfl, rfl⟩)
  rw [heap_ne e₂] at h
  change (if x = 0x100 then some R else if x = 0x200 then some Yarr else
    if x = 0x300 then some T else none) = some o at h
  by_cases e₁ : x = 0x100
  · simp only [e₁, ↓reduceIte, Option.some.injEq] at h; exact .inl ⟨e₁, h.symm⟩
  simp only [e₁, e₂, ↓reduceIte] at h
  by_cases e₃ : x = 0x300
  · simp only [e₃, ↓reduceIte, Option.some.injEq] at h; exact .inr (.inr ⟨e₃, h.symm⟩)
  simp only [e₃, ↓reduceIte, reduceCtorEq] at h

/-- What the call reaches after the copy: `r` and `y` alone. -/
theorem reach₁ {x : Nat} (h : CallAccessible hf s₁ x) : x = 0x100 ∨ x = 0x200 := by
  induction h with
  | @root r hr =>
    rcases hr with hr | ⟨⟨o, ho, h0⟩, -⟩
    · by_cases e : r = 0x100
      · exact .inl e
      · exact absurd hr (by simp [s₁, mineR, hf, e])
    · rcases heap₁_cases ho with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> exact absurd h0 (by decide)
  | @edge y x o _ ho hlt _ ih =>
    rcases heap₁_cases ho with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
    · by_cases e : x = 0x200
      · exact .inr e
      · have hz : [0x200].count x = 0 := List.count_eq_zero.mpr (by simp [e])
        rw [show R.2.refs = [0x200] by decide, hz] at hlt
        exact absurd hlt (Nat.not_lt_zero _)
    · rw [Y'_refs] at hlt; exact absurd hlt (Nat.not_lt_zero _)
    · rw [show T.2.refs = [] by decide] at hlt; exact absurd hlt (Nat.not_lt_zero _)

/-- **The call loses `a`**: not even `CallAccessible` after the copy. -/
theorem lost : ¬ CallAccessible hf s₁ 0x300 := fun h => by
  rcases reach₁ h with e | e <;> exact absurd e (by decide)

/-- **`OtherStepT`'s fields alone do not keep the call's fixed reach**. -/
theorem fields_alone :
    OtherStepT A [] (fun _ => False) (fun _ => False) 1 (· ∈ ([] : List Nat)) hf (fun _ => 0)
      (single 0x300) s₀ s₁ ∧ CallStableReach hf s₀ 0x300 ∧ ¬ CallStableReach hf s₁ 0x300 :=
  ⟨step, reach₀, fun h => lost (CallStableReach.callAccessible h)⟩

/-! ## `DisciplineS.threadLocal` excludes the state before it -/

/-- The other thread reaches `y` through its reference to `r`. -/
theorem accY : AccessibleS hf [] s₀ 0x200 :=
  .edge (y := 0x100) (o := R) (.root (.inl (by rw [GState.callPark_nil]; decide))) rfl (by decide)
    trivial

/-- **`threadLocal` fails before the copy**: the call reaches the
single-threaded `y`, and so does the other thread. -/
theorem not_threadLocal : ¬ s₀.ThreadLocalS hf [] := fun htl =>
  (htl 0x200 Yarr (.inl reachY) rfl (by decide)).1 accY

/-- **No `DisciplineS` holds before the copy**, so
`OtherStepT.callStableReach_keep` does not apply to it. -/
theorem no_discipline (Q P : Nat → Prop) : ¬ DisciplineS Q P hf [] s₀ := fun hd =>
  not_threadLocal hd.threadLocal

/-! ## An unshared ref's word: the check opens and lands -/

namespace UnsharedRef

open LeanObjectModelTests.GlobalInv (heldOf globalCount_of_check mem_of_lookup)
open LeanObjectModelTests.RelySteps (setRcBytes setRcBytes_writes setRcBytes_at)
open LeanObjectModelTests.GetSplit (Vw rdR lw setRc_Vw countWord_Vw apart_Vw)

/-- A single-threaded `ST.Ref`, its word the box at `0x40`. -/
def refU : Obj := (⟨1, 16, 0, Layout.tagRef⟩, .sealed .ref 16 [0x40])

theorem refU_extent : refU.extent = 16 := by decide

/-- The projection of every body to `ObjBody.fixed` would drop the word. -/
theorem word_dropped : refU.2.fixed.refs = [] := by decide

/-- The call holds the ref alone; the box at `-1`, its one reference the
ref's word. -/
def g₀ : GState := ⟨Vw (-1) refU, rdR (-1), heldOf [(0x100, 1)], [], [], [], [], [], [], []⟩

/-- The call's test passed, its record open. -/
def g₁ : GState := { g₀ with pend := [.staleCheck 0 0x40] }

/-- The add at the current count: a write, to `-2`, the record in flight. -/
def gI : GState :=
  ⟨Vw (-2) refU, setRcBytes (rdR (-1)) (-2), heldOf [(0x100, 1), (0x40, 1)],
    [] ++ List.replicate (incSkipped (RelySteps.box (-1)).1.rc 1) (.skippedInc 0x40),
    [], [], [], [], [], [.staleCheck 0 0x40]⟩

/-- The add landed, its record retired. -/
def g₂ : GState := { gI with pend := [] }

def mineU : Nat → Nat := heldOf [(0x100, 1)]

def pU : Nat → Nat := fun q => if q = 0x40 then 1 else 0

def r₀ : RunState := ⟨g₀, mineU, fun _ => False, fun _ => False, none⟩
def r₁ : RunState := ⟨g₁, mineU, fun _ => False, fun _ => False, none⟩
def r₂ : RunState := ⟨g₂, fun q => mineU q + pU q, fun _ => False, fun _ => False, none⟩

/-- **The call reaches the box through fixed slots**: the ref is
unshared, so its word is fixed. -/
theorem reachU : CallStableReach hf r₀ 0x40 :=
  .edge (y := 0x100) (o := (refU.1, if isUnshared refU.1.rc then refU.2 else refU.2.fixed))
    (.root (.inl (by decide))) rfl (by decide) trivial

theorem check_step : PendStepX A (fun _ => 0) (fun _ => 0) g₀ g₁ :=
  .staleCheck (o := RelySteps.box (-1)) (by decide) (by decide) List.not_mem_nil rfl
    (countWord_Vw _ _ refU_extent (by unfold RcRange; decide)) (by decide) (by decide)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- **The test opens as the call's own step** (`OwnStepS.check`), its
`access` the fixed reach through the ref's word. -/
theorem check_own {Ψ : RetPolicy} {Q Qm : Nat → Prop} :
    OwnStepS A Ψ Q Qm 0 (fun _ => False) hf (fun _ => 0) (fun _ => 0) r₀ r₁ :=
  .check check_step rfl
    (.inl ⟨fun _ h => absurd h (by rw [GState.writers_nil rfl]; exact List.not_mem_nil), reachU⟩)
    rfl rfl rfl (GState.callIdle_nil rfl) rfl rfl

theorem held_I (q : Nat) : heldOf [(0x100, 1), (0x40, 1)] q = heldOf [(0x100, 1)] q + pU q - 0 := by
  by_cases e : q = 0x40
  · subst e; decide
  · by_cases e' : q = 0x100
    · subst e'; decide
    · simp [heldOf, List.lookup, pU, e, beq_false_of_ne e, beq_false_of_ne e']

theorem inc_I : IncRefN 0x40 1 g₁.V g₁.rd (.ok (gI.V, gI.rd)) :=
  ⟨RelySteps.box (-1), rfl, by
      show Vw (-2) refU = { Vw (-1) refU with
        heap := (Vw (-1) refU).heap.setRc 0x40 (incRefN (RelySteps.box (-1)).1.rc 1) }
      rw [show incRefN (RelySteps.box (-1)).1.rc 1 = -2 by decide, setRc_Vw]; rfl,
    setRcBytes_writes _ _, setRcBytes_at _ _⟩

theorem prim_I : EnvPrim A (fun _ => 0) pU g₁ gI :=
  ⟨.incRefN (o := RelySteps.box (-1)) List.not_mem_nil rfl (by unfold RcRange; decide)
      (countWord_Vw _ _ refU_extent (by unfold RcRange; decide))
      (fun _ _ _ => apart_Vw _ _ refU_extent) (by decide) inc_I,
    funext held_I, rfl,
    ⟨globalCount_of_check (l := lw (-2) refU) (hl := [(0x100, 1), (0x40, 1)]) (by decide),
      fun _ h => by cases h⟩,
    rfl, rfl, rfl, rfl, rfl⟩

/-- The add lands with its record retired (`CheckedLand`). -/
theorem land_step : CheckedLand A 0 0x40 1 g₁ g₂ :=
  ⟨by decide, Nat.le_refl _, by decide, ⟨_, rfl, by decide, by decide⟩, gI,
    ⟨gI, prim_I, .refl, rfl, rfl, rfl, rfl, rfl, rfl⟩, .inl rfl, by decide, rfl⟩

/-- **The add lands as the call's own step** (`OwnStepS.land`), its
`access` the fixed reach kept by the check's opening
(`CallStableReach.check`). -/
theorem land_own {Ψ : RetPolicy} {Q Qm : Nat → Prop} :
    OwnStepS A Ψ Q Qm 0 (fun _ => False) hf (fun _ => 0) pU r₁ r₂ :=
  .land land_step rfl rfl (CallStableReach.check (s := r₀) (s' := r₁) check_step rfl rfl reachU).callAccessible rfl rfl rfl
    (GState.callIdle_nil rfl) rfl rfl

/-! ### Another thread cannot open a check on the box -/

/-- Another thread's test on the box, from `r₀`. -/
def gE : GState := { g₀ with pend := [.staleCheck 1 0x40] }

def rE : RunState := ⟨gE, mineU, fun _ => False, fun _ => False, none⟩

theorem env_check_step : PendStepX A (fun _ => 0) (fun _ => 0) g₀ gE :=
  .staleCheck (o := RelySteps.box (-1)) (by decide) (by decide) List.not_mem_nil rfl
    (countWord_Vw _ _ refU_extent (by unfold RcRange; decide)) (by decide) (by decide)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- The record would be charged against the box's headroom. -/
theorem env_check_charges : g₀.pendStale 0x40 = 0 ∧ gE.pendStale 0x40 = 1 :=
  ⟨by decide, by decide⟩

/-- The other threads hold nothing and no object is persistent. -/
theorem not_other (x : Nat) : ¬ OtherAccessible hf r₀ x := fun h => by
  induction h with
  | root hr =>
    rename_i r
    rcases hr with hr | ⟨⟨o, ho, h0⟩, -⟩
    · have e : r₀.g.held r = r₀.mine r := rfl
      omega
    · have hm := mem_of_lookup ho
      simp only [lw, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with e | e <;> cases e <;> revert h0 <;> decide
  | edge _ _ _ _ ih => exact ih

/-- **No other thread's step opens a check on an object only the call
reaches** (`OtherStepT.checkAccess`): the box is reached through the
call's ref alone, so another thread's test on it, which would charge its
headroom (`env_check_charges`), is no `OtherStepT` step. -/
theorem env_check_rejected {Ψ : RetPolicy} {Q P : Nat → Prop} {c p : Nat → Nat} :
    ¬ OtherStepT A Ψ Q P 0 (fun _ => False) hf c p r₀ rE := fun h => by
  rcases h.checkAccess 1 0x40 (by decide) with h | ⟨_, hw, -⟩
  · exact not_other _ h.otherAccessible
  · exact absurd hw (by rw [GState.writers_nil rfl]; exact List.not_mem_nil)

/-! ### Nor on one only a deletion reaches -/

/-- The ref being deleted (on the deletion list), no thread holding
anything: the box's one reference is the dying ref's word. -/
def gD : GState := ⟨Vw (-1) refU, rdR (-1), heldOf [], [], [0x100], [], [], [], [], []⟩

def rD : RunState := ⟨gD, fun _ => 0, fun _ => False, fun _ => False, none⟩

def rDE : RunState := ⟨{ gD with pend := [.staleCheck 1 0x40] }, fun _ => 0, fun _ => False,
  fun _ => False, none⟩

/-- The box is reached from the deletion list, -/
theorem del_reach : DelAccess rD 0x40 :=
  .edge (y := 0x100) (o := refU) (.root (by decide)) rfl (by decide) trivial

/-- and by no reference of the other threads. -/
theorem not_otherD (x : Nat) : ¬ OtherAccessible hf rD x := fun h => by
  induction h with
  | root hr =>
    rename_i r
    rcases hr with hr | ⟨⟨o, ho, h0⟩, -⟩
    · have e : rD.g.held r = 0 := rfl
      omega
    · have hm := mem_of_lookup ho
      simp only [lw, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with e | e <;> cases e <;> revert h0 <;> decide
  | edge _ _ _ _ ih => exact ih

/-- **No other thread's step opens a check on an object only a deletion
reaches** (`OtherStepT.checkAccess`): a deletion only decrements the
children it reaches. -/
theorem del_check_rejected {Ψ : RetPolicy} {Q P : Nat → Prop} {c p : Nat → Nat} :
    ¬ OtherStepT A Ψ Q P 0 (fun _ => False) hf c p rD rDE := fun h => by
  rcases h.checkAccess 1 0x40 (by decide) with h | ⟨_, hw, -⟩
  · exact not_otherD _ h.otherAccessible
  · exact absurd hw (by rw [GState.writers_nil rfl]; exact List.not_mem_nil)

end UnsharedRef

end LeanObjectModelTests.CallStableKeep
