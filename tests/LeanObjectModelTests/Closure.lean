/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel

/-!
# Closures (milestone 5)

An extern that applies a closure argument, and completed thunks.
-/

namespace LeanObjectModelTests

open LeanObjectModel

/-- `applyTo(f, n) = lean_apply_1(f, n)` for an owned closure `f`
representing `g : Nat → Nat` and a small `n`: the result represents
`g n`, whether `f` is exclusive or shared. -/
theorem applyTo_correct {S : CodeSpecs} {E : RuntimeEnv} {V V' : AllocView} {rd rd' : ByteReader}
    {f n r : Nat} {g : Nat → Nat} (hf : IsFun S V.heap f g) (hn : SmallNat n)
    (hst : ∀ hdr fn ar fixed, V.heap f = some (hdr, .closure fn ar fixed) → 0 < hdr.rc)
    (h : Apply1 S E f (box n) V rd (.ok (r, V', rd'))) : LeanRepr.boxed V'.heap (g n) r := by
  have hb : LeanRepr.boxed V.heap n (box n) := (IsNat.small hn).mpr rfl
  refine apply1_correct hf (nat_dom n ?_) hb hst (fun c hc => ?_) h
  · have : digitCount n ≤ 1 := by
      simp only [digitCount]
      split
      · omega
      · have := Nat.log2_lt (n := n) (k := 63) (by omega) |>.mpr (by
          simp only [SmallNat, Layout.maxSmallNat] at hn; omega)
        omega
    simp only [Layout.bigMaxBytes]; omega
  · -- a tagged scalar has an empty footprint
    exfalso
    have key : ∀ c, Footprint V.heap (box n) c → False := by
      intro c hc
      induction hc with
      | root h => exact h.2 (h.1 ▸ box_isScalar n)
      | edge _ _ _ ih => exact ih
    exact key c hc

/-- The spec of code returning its argument unchanged: its domain is
every state, so it accepts every argument. -/
def idSpec : CodeSpec where
  Pre _ _ _ := True
  Post args V rd
    | .ok (r, V', rd') => args = [r] ∧ V' = V ∧ rd' = rd
    | .abort => False

def idSpecs : CodeSpecs := fun fn => if fn = 0x1000 then some idSpec else none

/-- An exclusive closure of the identity code, at 0x40. -/
def idClosure : LeanHeap :=
  LeanHeap.ofList [(0x40, (⟨1, 0, 0, Layout.tagClosure⟩, .closure 0x1000 1 []))]

/-- `IsFun` is satisfiable: the closure represents `id : Nat → Nat`,
with a spec that accepts every argument and returns. -/
example : IsFun idSpecs idClosure 0x40 (id : Nat → Nat) := by
  refine ⟨by decide, ⟨1, 0, 0, Layout.tagClosure⟩, 0x1000, [], idSpec, fun _ => True, rfl, rfl, rfl,
    by simp, fun _ _ _ _ => trivial, trivial,
    fun _ aw V rd ext own _ _ hlive _ _ hV hS hle hcnt =>
      ⟨trivial, ⟨aw, V, rd, rfl, rfl, rfl⟩, fun r V' rd' hpost => ?_⟩, ?_⟩
  · obtain ⟨h1, rfl, rfl⟩ := hpost
    simp only [List.nil_append, List.cons.injEq, and_true] at h1
    subst h1
    refine ⟨hV, ?_, fun _ h _ => h, hlive⟩
    -- returning the argument hands its reference back: the counts are unchanged
    have : afterCall ext ([] ++ [aw]) aw = ext := by
      funext q
      simp only [afterCall, List.nil_append]
      by_cases hq : q = aw
      · subst hq
        by_cases hs : IsScalar q
        · simp [hs]
        · have := hcnt q hs; have := hle q
          simp only [List.nil_append, List.count_singleton_self] at *
          simp [hs]; omega
      · have hq' : ¬ aw = q := fun h => hq h.symm
        simp [hq, hq']
    rw [this]; exact hS
  intro x aw V rd r V' rd' _ hx _ hpost
  obtain ⟨h1, rfl, -⟩ := hpost
  simp only [List.nil_append, List.cons.injEq, and_true] at h1
  subst h1; exact hx

/-- The identity closure, allocator-backed with its extent. -/
def idView : AllocView := ⟨idClosure, [], [(0x40, 24)]⟩

/-- `lean_apply_1` of the identity closure has an actual return: the
closure is freed and its argument returned. -/
example (E : RuntimeEnv) (rd : ByteReader) :
    Apply1 idSpecs E 0x40 (box 3) idView rd (.ok (box 3, idView.freeObj 0x40, rd)) := by
  refine ⟨by simp, ?_⟩
  simp only [ApplyAux, List.length_cons, List.length_nil]
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide))]
  refine ⟨⟨1, 0, 0, Layout.tagClosure⟩, 0x1000, 1, [], rfl, ?_⟩
  refine ⟨idSpec, rfl, idView.freeObj 0x40, rd, ?_, trivial, rfl, rfl, rfl⟩
  refine ⟨⟨1, 0, 0, Layout.tagClosure⟩, 0x1000, 1, [], rfl, ?_⟩
  rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
  exact ⟨_, 24, rfl, by simp [idView], rfl, fun _ _ => rfl⟩

/-! ## A closure capturing a heap object -/

/-- The `ByteArray` the closure captures. -/
def capBytes : ByteArray := ⟨#[1, 2]⟩

/-- The spec of code that returns its first argument (a capture, which it
owns and hands back) and ignores its second, a `Unit`. -/
def constSpec : CodeSpec where
  Pre _ _ _ := True
  Post args V rd
    | .ok (r, V', rd') => ∃ c u, args = [c, u] ∧ r = c ∧ V' = V ∧ rd' = rd
    | .abort => False

def constSpecs : CodeSpecs := fun fn => if fn = 0x2000 then some constSpec else none

/-- `fun (_ : Unit) => capBytes`: an exclusive closure at 0x40 whose one
capture is the `ByteArray` at 0x80. -/
def capHeap : LeanHeap := LeanHeap.ofList
  [(0x40, (⟨1, 0, 0, Layout.tagClosure⟩, .closure 0x2000 2 [0x80])),
    (0x80, (⟨1, 0, 1, Layout.tagScalarArray⟩, .sarray 2 [1, 2]))]

/-- The capture invariant: the capture is the `ByteArray` `capBytes`. -/
def capInv (H : LeanHeap) : Prop := IsByteArray H 0x80 capBytes

theorem capInv_capHeap : capInv capHeap := ⟨by decide, _, 2, rfl, rfl, rfl⟩

theorem capturesLocal_capInv : CapturesLocal [0x80] capInv := fun _ _ hag h =>
  (LeanRepr.Local.frame (α := ByteArray) (fun a ha => hag a ⟨0x80, by simp, ha⟩) h :)

/-- `IsFun` holds of a closure capturing a heap object: the closure at
0x40 represents `fun _ => capBytes`. -/
theorem isFun_capHeap : IsFun constSpecs capHeap 0x40 (fun (_ : Unit) => capBytes) := by
  refine ⟨by decide, ⟨1, 0, 0, Layout.tagClosure⟩, 0x2000, [0x80], constSpec, capInv, rfl, rfl,
    rfl, fun c hc d hd => ?_, capturesLocal_capInv, capInv_capHeap,
    fun _ aw V rd ext own _ hx _ hfix _ hV hS hle hcnt =>
      ⟨trivial, ⟨0x80, V, rd, 0x80, aw, rfl, rfl, rfl, rfl⟩, fun r V' rd' hpost => ?_⟩, ?_⟩
  · -- the capture is a scalar array: its footprint is itself
    simp only [List.mem_singleton] at hc; subst hc
    have := Footprint.eq_of_leaf (H := capHeap) (o := (⟨1, 0, 1, Layout.tagScalarArray⟩,
      .sarray 2 [1, 2])) rfl rfl hd
    subst this; decide
  · obtain ⟨c, u, h1, rfl, rfl, rfl⟩ := hpost
    simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true] at h1
    obtain ⟨rfl, rfl⟩ := h1
    have haw : aw = box 0 := hx
    subst haw
    have hn : ¬ IsScalar (0x80 : Nat) := by decide
    have hb : box 0 ≠ 0x80 := by decide
    have hc80 : List.count (0x80 : Nat) ([0x80] ++ [box 0]) = 1 := by simp [hb]
    have h80 := hcnt 0x80 hn
    rw [hc80] at h80
    have := hle 0x80
    refine ⟨hV, hS.mono_ext fun q => ?_, fun _ h _ => h, fun _ => hfix 0x80 (by simp) hn⟩
    -- the capture's reference is consumed and returned; the `Unit` is a scalar
    simp only [afterCall]
    by_cases hq : IsScalar q
    · have hq8 : q ≠ 0x80 := fun e => hn (e ▸ hq)
      simp [hq, hq8]
    · by_cases h8 : q = 0x80
      · subst h8; simp only [hn, ite_false, hc80, not_false_eq_true, and_self, ite_true]; omega
      · have hbq : box 0 ≠ q := fun e => hq (e ▸ box_isScalar 0)
        have hc : List.count q ([0x80] ++ [box 0]) = 0 := by
          simp [List.count_cons, Ne.symm h8]; exact hbq
        simp only [hq, ite_false, hc, h8, false_and, Nat.sub_zero, Nat.add_zero, Nat.le_refl]
  · intro x aw V rd r V' rd' _ _ hcap hpost
    obtain ⟨c, u, h1, rfl, rfl, rfl⟩ := hpost
    simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true] at h1
    obtain ⟨rfl, rfl⟩ := h1
    exact hcap

/-- `lean_apply_1` of that closure to `()` returns the captured
`ByteArray`, from any view whose heap is `capHeap`. -/
example {E : RuntimeEnv} {V V' : AllocView} {rd rd' : ByteReader} {r : Nat}
    (hH : V.heap = capHeap) (h : Apply1 constSpecs E 0x40 (box 0) V rd (.ok (r, V', rd'))) :
    IsByteArray V'.heap r capBytes := by
  have hf : IsFun constSpecs V.heap 0x40 (fun (_ : Unit) => capBytes) := hH ▸ isFun_capHeap
  refine apply1_correct (x := ()) hf trivial rfl (fun hdr fn ar fixed ho => ?_) (fun c hc => ?_) h
  · rw [hH] at ho; simp only [capHeap, LeanHeap.ofList] at ho
    simp at ho; obtain ⟨rfl, -⟩ := ho; decide
  · exfalso
    induction hc with
    | root h => exact h.2 (h.1 ▸ box_isScalar 0)
    | edge _ _ _ ih => exact ih

/-- A forced thunk at 0x40 holding the small `Nat` 7, and its closure
slot null. -/
def forced : LeanHeap := LeanHeap.ofList [(0x40, (⟨1, 24, 0, Layout.tagThunk⟩, .sealed .thunk 24 [box 7, 0]))]

example {rd rd' : ByteReader} {V' : AllocView} {r : Nat}
    (h : ThunkGet 0x40 (.ofHeap forced) rd (.ok (r, V', rd'))) : r = box 7 := by
  have ht : IsForcedThunk forced 0x40 (7 : Nat) :=
    ⟨by decide, _, _, _, _, rfl, rfl, by decide, (IsNat.small (by decide)).mpr rfl⟩
  have := (thunkGet_correct ht h).1
  exact ((IsNat.small (by decide)).mp this)

end LeanObjectModelTests
