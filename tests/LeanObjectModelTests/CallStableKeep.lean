/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel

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
  fun _ => False, fun _ => False⟩

def s₁ : RunState := ⟨⟨V₁, fun _ => none, held₁, [], [], [], [], [], [], []⟩, mineR,
  fun _ => False, fun _ => False⟩

/-! ## Before the step: the call reaches `a` through fixed slots -/

theorem reachY : CallAccessible hf s₀ 0x200 :=
  .edge (y := 0x100) (o := R) (.root (.inl (by decide))) rfl (by decide) trivial

/-- **The call reaches `a` through fixed slots**, `r → y → a`. -/
theorem reach₀ : CallStableReach hf s₀ 0x300 :=
  .edge (y := 0x200) (o := (Yarr.1, Yarr.2.fixed))
    (.edge (y := 0x100) (o := (R.1, R.2.fixed)) (.root (.inl (by decide)))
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

end LeanObjectModelTests.CallStableKeep
