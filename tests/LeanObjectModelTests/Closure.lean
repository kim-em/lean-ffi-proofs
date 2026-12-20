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
    (hst : ∀ hdr fn ar fixed, V.heap f = some (hdr, .closure fn ar fixed) →
      0 < hdr.rc ∧ (hdr.rc = 1 → NoRefsTo V.heap f))
    (h : Apply1 S E f (box n) V rd (.ok (r, V', rd'))) : LeanRepr.boxed V'.heap (g n) r := by
  have hb : LeanRepr.boxed V.heap n (box n) := (IsNat.small hn).mpr rfl
  refine apply1_correct hf (nat_dom n ?_) hb (fun hdr fn ar fixed ho => ?_) h
  · have : digitCount n ≤ 1 := by
      simp only [digitCount]
      split
      · omega
      · have := Nat.log2_lt (n := n) (k := 63) (by omega) |>.mpr (by
          simp only [SmallNat, Layout.maxSmallNat] at hn; omega)
        omega
    simp only [Layout.bigMaxBytes]; omega
  · -- a tagged scalar is not the closure
    obtain ⟨h1, h2⟩ := hst hdr fn ar fixed ho
    exact ⟨h1, fun e => ⟨h2 e, fun he => hf.not_isScalar (he ▸ box_isScalar n)⟩⟩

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
    fun _ aw V rd _ _ _ _ hlive _ _ hV _ _ _ hbk =>
      ⟨trivial, ⟨aw, V, rd, rfl, rfl, rfl⟩, fun r V' rd' hpost => ?_⟩, ?_⟩
  · obtain ⟨h1, rfl, rfl⟩ := hpost
    simp only [List.nil_append, List.cons.injEq, and_true] at h1
    subst h1
    -- returning the argument hands its reference back: no step
    refine ⟨hV, ?_, fun _ _ => .inl rfl, fun _ hb => ⟨hb, fun _ _ => rfl⟩, hbk, hlive⟩
    rw [List.nil_append, argRefs_singleton]
    exact .refl _ _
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

/-- `fun (_ : Unit) => capBytes`: a closure at 0x40, of count `rc`, whose
one capture is the `ByteArray` at 0x80. -/
def capHeapRc (rc : Int) : LeanHeap := LeanHeap.ofList
  [(0x40, (⟨rc, 0, 0, Layout.tagClosure⟩, .closure 0x2000 2 [0x80])),
    (0x80, (⟨1, 0, 1, Layout.tagScalarArray⟩, .sarray 2 [1, 2]))]

/-- The capture invariant: the capture is the `ByteArray` `capBytes`. -/
def capInv (H : LeanHeap) : Prop := IsByteArray H 0x80 capBytes

/-- The exclusive one. -/
abbrev capHeap : LeanHeap := capHeapRc 1

theorem capInv_capHeap (rc : Int) : capInv (capHeapRc rc) := ⟨by decide, _, 2, rfl, rfl, rfl⟩

theorem capturesLocal_capInv : CapturesLocal [0x80] capInv := fun _ _ hag h =>
  (LeanRepr.Local.frame (α := ByteArray) (fun a ha => hag a ⟨0x80, by simp, ha⟩) h :)

/-- `IsFun` holds of a closure capturing a heap object: the closure at
0x40 represents `fun _ => capBytes`. -/
theorem isFun_capHeap (rc : Int) :
    IsFun constSpecs (capHeapRc rc) 0x40 (fun (_ : Unit) => capBytes) := by
  refine ⟨by decide, ⟨rc, 0, 0, Layout.tagClosure⟩, 0x2000, [0x80], constSpec, capInv, rfl, rfl,
    rfl, by decide, capturesLocal_capInv, capInv_capHeap rc,
    fun _ aw V rd _ _ _ hx _ hfix _ hV _ _ _ hbk =>
      ⟨trivial, ⟨0x80, V, rd, 0x80, aw, rfl, rfl, rfl, rfl⟩, fun r V' rd' hpost => ?_⟩, ?_⟩
  · obtain ⟨c, u, h1, rfl, rfl, rfl⟩ := hpost
    simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true] at h1
    obtain ⟨rfl, rfl⟩ := h1
    have haw : aw = box 0 := hx
    subst haw
    have hn : ¬ IsScalar (0x80 : Nat) := by decide
    -- the capture's reference is consumed and returned; the `Unit` is a scalar
    have he : argRefs ([0x80] ++ [box 0]) = retRef 0x80 := funext fun q => by
      unfold argRefs retRef
      by_cases hq : IsScalar q
      · have hq8 : q ≠ 0x80 := fun e => hn (e ▸ hq)
        simp [hq, hq8]
      · have hbq : box 0 ≠ q := fun e => hq (e ▸ box_isScalar 0)
        by_cases h8 : q = 0x80
        · subst h8; simp [hn, hbq]
        · simp [hq, h8, Ne.symm h8, hbq]
    exact ⟨hV, he ▸ .refl _ _, fun _ _ => .inl rfl, fun _ hb => ⟨hb, fun _ _ => rfl⟩,
      hbk.mono (by simp),
      fun _ => hfix 0x80 (by simp) hn⟩
  · intro x aw V rd r V' rd' _ _ hcap hpost
    obtain ⟨c, u, h1, rfl, rfl, rfl⟩ := hpost
    simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true] at h1
    obtain ⟨rfl, rfl⟩ := h1
    exact hcap

/-- No object of `capHeapRc rc` refers to the closure. -/
theorem capHeap_noRefs (rc : Int) : NoRefsTo (capHeapRc rc) 0x40 := fun c o hc hm => by
  simp only [capHeapRc, LeanHeap.ofList, List.lookup] at hc
  split at hc
  · cases hc; simp [ObjBody.refs, ObjBody.fields] at hm
  · split at hc
    · cases hc; simp [ObjBody.refs, ObjBody.fields] at hm
    · cases hc

/-- `lean_apply_1` of that closure to `()` returns the captured
`ByteArray`, from any view whose heap is `capHeap`. -/
example {E : RuntimeEnv} {V V' : AllocView} {rd rd' : ByteReader} {r : Nat}
    (hH : V.heap = capHeap) (h : Apply1 constSpecs E 0x40 (box 0) V rd (.ok (r, V', rd'))) :
    IsByteArray V'.heap r capBytes := by
  have hf : IsFun constSpecs V.heap 0x40 (fun (_ : Unit) => capBytes) := hH ▸ isFun_capHeap 1
  refine apply1_correct (x := ()) hf trivial rfl (fun hdr fn ar fixed ho => ?_) h
  rw [hH] at ho ⊢; simp only [capHeap, capHeapRc, LeanHeap.ofList] at ho
  simp at ho; obtain ⟨rfl, -⟩ := ho
  exact ⟨by decide, fun _ => ⟨capHeap_noRefs 1, by decide⟩⟩

/-- The capturing closure and its capture, allocator-backed with their
extents. -/
def capViewRc (rc : Int) : AllocView := ⟨capHeapRc rc, [], [(0x40, 32), (0x80, 26)]⟩

/-- The exclusive one. -/
abbrev capView : AllocView := capViewRc 1

/-- `lean_apply_1` of the exclusive capturing closure has an actual
return: the closure is freed, its capture's reference passes to the
code, which returns it. -/
example (E : RuntimeEnv) (rd : ByteReader) :
    Apply1 constSpecs E 0x40 (box 0) capView rd (.ok (0x80, capView.freeObj 0x40, rd)) := by
  refine ⟨by simp, ?_⟩
  simp only [ApplyAux, List.length_cons, List.length_nil]
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide))]
  refine ⟨⟨1, 0, 0, Layout.tagClosure⟩, 0x2000, 2, [0x80], rfl, ?_⟩
  refine ⟨constSpec, rfl, capView.freeObj 0x40, rd, ?_, trivial, 0x80, box 0, rfl, rfl, rfl, rfl⟩
  refine ⟨⟨1, 0, 0, Layout.tagClosure⟩, 0x2000, 2, [0x80], rfl, ?_⟩
  rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
  exact ⟨_, 32, rfl, by simp [capViewRc], rfl, fun _ _ => rfl⟩

/-- What `capViewRc rc`'s closure and the `Unit` argument reach is
allocator-backed. -/
theorem capView_backed (rc : Int) : ReachBacked (capViewRc rc) [0x40, box 0] := by
  intro c hc
  have hc' : c = 0x40 ∨ c = 0x80 := by
    induction hc with
    | root h =>
      rcases List.mem_cons.mp h.1 with e | e
      · exact .inl e
      · simp only [List.mem_singleton] at e; exact absurd (e ▸ box_isScalar 0) h.2
    | edge _ hb hm ih =>
      rcases ih with rfl | rfl
      · simp [capViewRc, capHeapRc, LeanHeap.ofList, List.lookup] at hb; subst hb
        simp [ObjBody.refs, ObjBody.fields] at hm; exact .inr hm.1
      · simp [capViewRc, capHeapRc, LeanHeap.ofList, List.lookup] at hb; subst hb
        simp [ObjBody.refs, ObjBody.fields] at hm
  intro o ho _
  rcases hc' with rfl | rfl
  · simp [capViewRc, capHeapRc, LeanHeap.ofList, List.lookup] at ho; subst ho
    refine ⟨?_, by unfold Packable; decide, fun _ _ h => nomatch h⟩
    simp [AllocBacked, capViewRc, Obj.extent, Layout.closureObjsOff]
  · simp [capViewRc, capHeapRc, LeanHeap.ofList, List.lookup] at ho; subst ho
    refine ⟨?_, by unfold Packable; decide, fun _ _ h => nomatch h⟩
    simp [AllocBacked, capViewRc, Obj.extent, Layout.sarrayDataOff, ObjHdr.elemSize]
    decide

/-- `lean_apply_1` of the capturing closure, exclusive or shared, with
its counts: from sound counts in which the invocation holds a reference
to the closure, the result is the captured `ByteArray`, the view stays
consistent, the counts stay sound with the closure's reference consumed
and the result's owned, and every object still counted is live. -/
theorem capApply_sound {E : RuntimeEnv} {rd rd' : ByteReader} {V' : AllocView} {r : Nat}
    {ext : Nat → Nat} {rc : Int} (hrc : 0 < rc) (hV : (capViewRc rc).WF rd)
    (hS : RCSoundMT (capHeapRc rc) ext) (h40 : 1 ≤ ext 0x40)
    (h : Apply1 constSpecs E 0x40 (box 0) (capViewRc rc) rd (.ok (r, V', rd'))) :
    IsByteArray V'.heap r capBytes ∧ V'.WF rd' ∧
      RCSoundMT V'.heap
        (afterCall (fun q => if capHeapRc rc q = none then 0 else ext q) [0x40, box 0] r) ∧
      ∀ q, 0 < afterCall (fun q => if capHeapRc rc q = none then 0 else ext q) [0x40, box 0] r q →
        (V'.heap q).isSome := by
  have hown : ∀ q, single 0x40 q ≤ ext q := fun q => by
    by_cases hq : q = 0x40
    · subst hq; simpa using h40
    · simp [single_ne hq]
  have hcnt : ∀ w, ¬ IsScalar w → [0x40, box 0].count w ≤ single 0x40 w := fun w hw => by
    have hb : box 0 ≠ w := fun e => hw (e ▸ box_isScalar 0)
    by_cases hq : w = 0x40
    · subst hq; simp [hb]
    · simp [single_ne hq, Ne.symm hq, hb]
  obtain ⟨h1, h2, h3, h4, -, -, -, -⟩ := apply1_sound (x := ()) (S := constSpecs) (V := capViewRc rc)
    (isFun_capHeap rc) trivial rfl (fun hs => absurd (box_isScalar 0) hs) hV hS hown hcnt
    (capView_backed rc)
    (fun hdr fn ar fixed ho => by
      simp only [capViewRc, capHeapRc, LeanHeap.ofList] at ho; simp at ho; obtain ⟨rfl, -⟩ := ho
      exact hrc) h
  exact ⟨h1, h2, h3, h4⟩

/-- The exclusive closure (its block freed, the capture's reference
moved to the code). -/
example {E : RuntimeEnv} {rd rd' : ByteReader} {V' : AllocView} {r : Nat} {ext : Nat → Nat}
    (hV : capView.WF rd) (hS : RCSoundMT capHeap ext) (h40 : 1 ≤ ext 0x40)
    (h : Apply1 constSpecs E 0x40 (box 0) capView rd (.ok (r, V', rd'))) :
    IsByteArray V'.heap r capBytes :=
  (capApply_sound (by decide) hV hS h40 h).1

/-- The shared closure (the capture incremented, the closure dropped). -/
example {E : RuntimeEnv} {rd rd' : ByteReader} {V' : AllocView} {r : Nat} {ext : Nat → Nat}
    (hV : (capViewRc 2).WF rd) (hS : RCSoundMT (capHeapRc 2) ext) (h40 : 1 ≤ ext 0x40)
    (h : Apply1 constSpecs E 0x40 (box 0) (capViewRc 2) rd (.ok (r, V', rd'))) :
    IsByteArray V'.heap r capBytes :=
  (capApply_sound (by decide) hV hS h40 h).1

/-! ### A shared application, step by step -/

/-- The reader after the shared release's `lean_inc` of the capture:
its count's four bytes are 2. -/
def sharedRd₂ (rd : ByteReader) : ByteReader := fun x =>
  if 0x80 ≤ x ∧ x < 0x84 then some ((rcBytes 2).getD (x - 0x80) 0) else rd x

/-- The reader after the closure's drop: its count's four bytes are 1. -/
def sharedRd₁ (rd : ByteReader) : ByteReader := fun x =>
  if 0x40 ≤ x ∧ x < 0x44 then some ((rcBytes 1).getD (x - 0x40) 0) else sharedRd₂ rd x

/-- The view after the capture's increment. -/
def sharedV₂ : AllocView :=
  { capViewRc 2 with heap := fun c => ((capViewRc 2).heap c).map fun o =>
    ({ o.1 with rc := incIter o.1.rc ((ObjBody.closure 0x2000 2 [0x80]).refs.count c) }, o.2) }

/-- The view after the closure's drop. -/
def sharedV₁ : AllocView := { sharedV₂ with heap := sharedV₂.heap.setRc 0x40 1 }

/-- `lean_apply_1` of the shared capturing closure (count 2) has an
actual return: the capture is incremented, the closure dropped, and the
code returns the capture. -/
theorem shared_apply (E : RuntimeEnv) (rd : ByteReader) :
    Apply1 constSpecs E 0x40 (box 0) (capViewRc 2) rd (.ok (0x80, sharedV₁, sharedRd₁ rd)) := by
  refine ⟨by simp, ?_⟩
  simp only [ApplyAux, List.length_cons, List.length_nil]
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide))]
  refine ⟨⟨2, 0, 0, Layout.tagClosure⟩, 0x2000, 2, [0x80], rfl, ?_⟩
  refine ⟨constSpec, rfl, sharedV₁, sharedRd₁ rd, ?_, trivial, 0x80, box 0, rfl, rfl, rfl, rfl⟩
  refine ⟨⟨2, 0, 0, Layout.tagClosure⟩, 0x2000, 2, [0x80], rfl, ?_⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide))]
  refine ⟨sharedV₂, sharedRd₂ rd, ⟨rfl, fun x hx => ?_, fun c o hc hne => ?_⟩, ?_⟩
  · -- only the capture's count bytes change
    unfold sharedRd₂; split
    · exfalso
      have := hx 0x80 _ rfl (by decide)
      omega
    · rfl
  · -- the capture is the only object whose count changes
    simp only [capViewRc, capHeapRc, LeanHeap.ofList, List.lookup] at hc
    split at hc
    · cases hc
      rename_i h; simp only [beq_iff_eq] at h; subst h
      exact (hne (by decide)).elim
    · split at hc
      · cases hc
        rename_i h; simp only [beq_iff_eq] at h; subst h
        intro i hi
        have hi4 : i < 4 := by
          have e : incIter 1 (List.count 0x80 (ObjBody.closure 0x2000 2 [0x80]).refs) = 2 := by
            decide
          simp only [e] at hi; exact hi
        obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
        all_goals rfl
      · cases hc
  · -- the closure's drop: 2 to 1
    refine ⟨_, rfl, ?_⟩
    have e1 : decRef (incIter 2 (List.count 0x40 (ObjBody.closure 0x2000 2 [0x80]).refs)) =
        some 1 := by decide
    simp only [e1]
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide))]
    refine ⟨_, rfl, rfl, fun x hx => ?_, fun i hi => ?_⟩
    · simp only [sharedRd₁]; split
      · omega
      · rfl
    · have hi4 : i < 4 := hi
      obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      all_goals rfl

/-- Its counts: the closure's goes from 2 to 1, the capture's (now also
the result's) from 1 to 2. -/
example : (sharedV₁.heap 0x40).map (·.1.rc) = some 1 ∧ (sharedV₁.heap 0x80).map (·.1.rc) = some 2 := by
  decide

/-! ### A callee that spends its capture -/

/-- A code that drops the reference it holds to a capture `c` (freeing
it if that was the last, within the free domain) and then allocates a fresh constructor `p` as
its result, possibly at the freed address: its call is a sequence of
two steps, from holding `c`'s reference to holding exactly `p`'s. -/
theorem drop_then_alloc {E : RuntimeEnv} {V V₁ V₂ : AllocView} {rd rd₁ rd₂ : ByteReader}
    {ext : Nat → Nat} {c p tag : Nat} (hV : V.WF rd) (hS : RCSoundMT V.heap ext)
    (hext : 1 ≤ ext c) (hbk : ReachBacked V [c]) (hD : DecRef c V rd (.ok (V₁, rd₁)))
    (hA : AllocCtor E tag 0 0 V₁ rd₁ (.ok (p, V₂, rd₂))) :
    CallSteps V (single c) (V₂.publish p (ctorObj tag [])) (retRef p) := by
  have hV₁ := hV.drop hS hext hD
  have hp : ¬ IsScalar p := by
    obtain ⟨⟨-, -, ⟨-, h8, -⟩, -⟩, -⟩ := hA
    unfold IsScalar; omega
  have h₁ := DecRef.callStep (L := single c) hV hS hext (by simp) hbk hD
  have e₁ : (fun q => (if V.heap q = none then 0 else single c q - single c q) + 0) =
      fun _ => 0 := by funext q; split <;> simp
  rw [e₁] at h₁
  have h₂ := AllocCtor.callStep (L := fun _ => 0) hV₁ hA
  have e₂ : (fun q => (if V₁.heap q = none then 0 else (0 : Nat) - 0) + single p q) = retRef p := by
    funext q
    unfold retRef
    by_cases hq : q = p
    · subst hq; split <;> simp [hp]
    · split <;> simp [hq, single_ne hq]
  rw [e₂] at h₂
  exact .step h₁ (.step h₂ (.refl _ _))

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
