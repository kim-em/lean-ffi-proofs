/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.RCChecks
import LeanObjectModelTests.CallRules

/-!
# Closures (milestone 5)

An extern that applies a closure argument, and completed thunks.
-/

namespace LeanObjectModelTests

open LeanObjectModel

/-- A closure in a finite heap that passes the checks has a well-formed
realization: the heap itself. -/
theorem realizable_ofList {l : List (Nat × Obj)} (hnd : (l.map (·.1)).Nodup) (hok : HeapListOK l)
    (w : Nat) (fixed : List Nat) : ClosureRealizable (.ofList l) w fixed :=
  ⟨⟨.ofList l, [], []⟩, readerOf l, ⟨encodes_readerOf hnd hok, List.nodup_nil, (fun _ h => nomatch h),
    List.nodup_nil, (fun _ h => nomatch h)⟩, rfl, fun _ _ => rfl⟩

/-- `applyTo(f, n) = lean_apply_1(f, n)` for an owned closure `f`
representing `g : Nat → Nat` and a small `n`: the result represents
`g n`, whether `f` is exclusive or shared. -/
theorem applyTo_correct {S : CodeSpecs} {E : RuntimeEnv} {V V' : AllocView} {rd rd' : ByteReader}
    {f n r : Nat} {g : Nat → Nat} (hf : IsFun S V.heap f g) (hn : SmallNat n)
    (hst : ∀ hdr fn ar fixed, V.heap f = some (hdr, .closure fn ar fixed) →
      0 ≤ hdr.rc ∧ ((hdr.rc = 1 → NoRefsTo V.heap f) ∨ ∀ c ∈ fixed, IsScalar c))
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

/-- The identity code accepts every argument: it hands it back, which
obeys the rules with no operation (`CallPost.returnArg`). -/
theorem idSpec_accepts1 {α : Type} [LeanRepr α] {Cap : LeanHeap → Prop} :
    idSpec.Accepts1 (α := α) [] Cap := by
  refine ⟨by simp, ?_⟩
  intro _ aw V rd _ _ _ hw _ _
  have hx : aw < addrSpace := hw aw (by simp)
  refine ⟨trivial, fun out hpost => ?_, ⟨.ok (aw, V, rd), ⟨[], none⟩, ⟨rfl, rfl, rfl⟩,
    CallPost.returnArg (l := []) (by simp) hx, fun h => nomatch h⟩⟩
  match out, hpost with
  | .ok (r, V', rd'), ⟨h1, h2, h3⟩ =>
    simp only [List.nil_append, List.cons.injEq, and_true] at h1
    subst h1 h2 h3
    exact ⟨_, CallPost.returnArg (l := []) (by simp) hx⟩

/-- `IsFun` is satisfiable: the closure represents `id : Nat → Nat`,
with a spec that accepts every argument and returns, and no captures
(the capture invariant `True`). -/
example : IsFun idSpecs idClosure 0x40 (id : Nat → Nat) := by
  refine ⟨by decide, ⟨1, 0, 0, Layout.tagClosure⟩, 0x1000, [], idSpec, fun _ => True, rfl, rfl, rfl,
    by simp, fun _ _ _ h => h, trivial, idSpec_accepts1, realizable_ofList (by decide) (by decide) _ _, ?_⟩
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

/-! ## Applications at other arities -/

/-- A small `Nat`'s box represents it in every heap. -/
theorem scalarArg_small {n : Nat} (hn : SmallNat n) : ScalarArg n (box n) :=
  ⟨box_isScalar n, fun _ => (IsNat.small hn).mpr rfl⟩

/-- The spec of code of two arguments, the first erased, returning the
second: its domain is every state. -/
def sndSpec : CodeSpec where
  Pre _ _ _ := True
  Post args V rd
    | .ok (r, V', rd') => args = [box 0, r] ∧ V' = V ∧ rd' = rd
    | .abort => False

def sndSpecs : CodeSpecs := fun fn => if fn = 0x2000 then some sndSpec else none

/-- A Lean function with an irrelevant first parameter (a proof, here
`PLift True`). `sndSpec` is a synthetic spec for code of two arguments
that hands its second back: a satisfiability witness, not a claim about
the code Lean compiles `snd'` to (whose `lean_inc` and `lean_dec` of the
argument need not cancel at every count, at the sticky-drop threshold
say). -/
def snd' (_ : PLift True) (n : Nat) : Nat := n

/-- An exclusive closure of `snd'`'s code with no fixed arguments, at 0x40. -/
def sndClosure : LeanHeap :=
  LeanHeap.ofList [(0x40, (⟨1, 0, 0, Layout.tagClosure⟩, .closure 0x2000 2 []))]

/-- `IsFun2` is satisfiable, with an erased first parameter: the closure
represents `snd'`, with a spec that accepts every pair of arguments and
returns. -/
theorem snd_isFun2 :
    @IsFun2 (PLift True) Nat Nat (LeanRepr.erased _) _ _ sndSpecs sndClosure 0x40 snd' := by
  refine ⟨by decide, ⟨1, 0, 0, Layout.tagClosure⟩, 0x2000, [], sndSpec, fun _ => True, rfl, rfl, rfl,
    by simp, fun _ _ _ h => h, trivial, ⟨by simp, fun _ _ aw bw V rd _ _ _ hax _ hw _ _ => ?_⟩,
    realizable_ofList (by decide) (by decide) _ _, ?_⟩
  · -- the erased argument holds no reference, and the second is handed back
    have hax : aw = box 0 := hax
    subst hax
    have hx : bw < addrSpace := hw bw (by simp)
    have hl : ∀ w ∈ [box 0], IsScalar w := by simp [box_isScalar]
    have e : ([] : List Nat) ++ [box 0, bw] = [box 0] ++ [bw] := rfl
    refine ⟨trivial, fun out hpost => ?_, ⟨.ok (bw, V, rd), ⟨[], none⟩, ⟨rfl, rfl, rfl⟩,
      e ▸ CallPost.returnArg hl hx, fun h => nomatch h⟩⟩
    match out, hpost with
    | .ok (r, V', rd'), ⟨h1, h2, h3⟩ =>
      simp only [List.nil_append, List.cons.injEq, true_and, and_true] at h1
      subst h1 h2 h3
      exact ⟨_, e ▸ CallPost.returnArg hl hx⟩
  intro x y aw bw V rd r V' rd' _ _ _ hby _ hpost
  obtain ⟨h1, rfl, -⟩ := hpost
  simp only [List.nil_append, List.cons.injEq, and_true] at h1
  rw [← h1.2]; exact hby

/-- `snd'`'s closure, allocator-backed with its extent. -/
def sndView : AllocView := ⟨sndClosure, [], [(0x40, 24)]⟩

/-- The closure `fix_args` builds from `sndClosure` and `lean_box(0)`. -/
def sndPartial : Obj := fixArgsObj 0x2000 2 [box 0]

/-- The owner's references: one to the closure at 0x40. -/
def sndExt : Nat → Nat := fun q => if q = 0x40 then 1 else 0

theorem sndExt_zero : ∀ q, q ∉ [0x40] → sndExt q = 0 := fun q hq => by
  simp only [List.mem_singleton] at hq; simp [sndExt, hq]

/-- `lean_apply_1(f, lean_box(0))` on `snd'`'s closure is in the domain
of an under-application. -/
example : ApplyUnderPre sndExt sndExt 0x40 [box 0] sndView := by
  have hS : Support sndView.heap [0x40] := RCChecks.support_ofList (l := [(0x40, _)]) (by decide)
  have hd := RCChecks.dropPre_of_B (ext := sndExt) (own := sndExt) (a := 0x40) hS sndExt_zero
    (by decide)
  refine ⟨by simp, hd.1, fun a ha => ?_, fun a ha => ?_, hd, ⟨1, 0, 0, Layout.tagClosure⟩,
    0x2000, 2, [], rfl, by decide, by decide⟩
  · by_cases h : a = 0x40
    · subst h; decide
    · have : a ≠ box 0 := fun e => ha (e ▸ box_isScalar 0)
      simp [Ne.symm h, Ne.symm this]
  · simp only [List.mem_singleton] at ha; subst ha
    exact ⟨by decide, fun hn => absurd (box_isScalar 0) hn⟩

/-- `fix_args` has an actual return: from `snd'`'s exclusive closure and
an erased argument, a fresh closure at 0x100 holding `lean_box(0)`, the
old closure freed. -/
theorem snd_under (E : RuntimeEnv) (hE : E.Fresh 0x100 32) (rd : ByteReader) :
    Apply1 sndSpecs E 0x40 (box 0) sndView rd
      (.ok (0x100, (sndView.addObj 0x100 sndPartial).freeObj 0x40,
        writeBytes rd 0x100 sndPartial.encode)) := by
  have ho : sndView.heap 0x40 = some (⟨1, 0, 0, Layout.tagClosure⟩, .closure 0x2000 2 []) := rfl
  unfold Apply1
  rw [Apply.under_iff ho (by decide) (by simp) (by decide)]
  have he : sndPartial.extent = 32 := by decide
  have hlen : sndPartial.encode.length ≤ 32 := he ▸ Obj.encode_length_le (by decide)
  refine ⟨⟨1, 0, 0, Layout.tagClosure⟩, 0x2000, 2, [], ho, ?_, writeBytes rd 0x100 sndPartial.encode,
    ?_, ?_, ?_⟩
  · show sndView.FreshBlock E sndPartial.extent 0x100
    rw [he]
    refine ⟨by decide, hE, by decide, ?_, by simp [sndView], ?_⟩
    · intro a o h
      by_cases ha : a = 0x40
      · subst ha; rw [ho] at h; cases h; decide
      · simp only [sndView, sndClosure, LeanHeap.ofList, List.lookup] at h
        split at h
        · simp_all
        · cases h
    · intro b hb; simp only [sndView, List.mem_singleton] at hb; subst hb; decide
  · show WritesOnly rd _ 0x100 sndPartial.extent
    rw [he]; exact fun x hx => writeBytes_writesOnly rd 0x100 sndPartial.encode x (by omega)
  · show ObjAt _ 0x100 sndPartial
    exact ObjAt.of_encode (by decide) (by decide) (by decide) (writeBytes_bytesAt _ _ _)
  · show ReleaseClosure 0x40 (sndView.addObj 0x100 sndPartial) _ _ _
    refine ⟨⟨1, 0, 0, Layout.tagClosure⟩, 0x2000, 2, [], by simp [AllocView.addObj, LeanHeap.set, ho], ?_⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    exact ⟨(⟨1, 0, 0, Layout.tagClosure⟩, .closure 0x2000 2 []), 24,
      by simp [AllocView.addObj, LeanHeap.set, ho], by simp [AllocView.addObj, sndView], rfl,
      fun _ _ => rfl⟩

/-- After `snd_under`, the heap holds only the fresh closure. -/
theorem sndAfter_heap {c : Nat} {o : Obj}
    (h : ((sndView.addObj 0x100 sndPartial).freeObj 0x40).heap c = some o) : c = 0x100 ∧ o = sndPartial := by
  by_cases h40 : c = 0x40
  · subst h40; simp [AllocView.freeObj, LeanHeap.erase] at h
  · by_cases h100 : c = 0x100
    · subst h100
      simp only [AllocView.freeObj, AllocView.addObj, LeanHeap.erase, LeanHeap.set] at h
      exact ⟨rfl, by simpa using h.symm⟩
    · simp only [AllocView.freeObj, AllocView.addObj, LeanHeap.erase, LeanHeap.set, h40, h100,
        sndView, sndClosure, LeanHeap.ofList, List.lookup, ite_false] at h
      split at h
      · rename_i he; exact absurd (beq_iff_eq.mp he) h40
      · cases h

/-- The fresh closure represents the partially applied function, and
applying it to a small `n` returns the representation of `n`. -/
example (E : RuntimeEnv) (hE : E.Fresh 0x100 32) (rd : ByteReader) {n r : Nat} {V' : AllocView}
    {rd' : ByteReader} (hn : SmallNat n)
    (h : Apply1 sndSpecs E 0x100 (box n) ((sndView.addObj 0x100 sndPartial).freeObj 0x40)
      (writeBytes rd 0x100 sndPartial.encode) (.ok (r, V', rd'))) :
    r = box n := by
  have hf := @applyUnder_correct (PLift True) Nat Nat (LeanRepr.erased _) _ _ sndSpecs E sndView _ rd _
    0x40 (box 0) 0x100 snd' ⟨trivial⟩ snd_isFun2 trivial (scalarArg_erased _)
    (by unfold box addrSpace; decide) (fun hdr _ _ _ h => by cases h; exact ⟨by decide, .inr (by simp)⟩)
    (snd_under E hE rd)
  have := apply1_scalar hf (nat_dom n (by
    have : digitCount n ≤ 1 := by
      simp only [digitCount]
      split
      · omega
      · have := Nat.log2_lt (n := n) (k := 63) (by omega) |>.mpr (by
          simp only [SmallNat, Layout.maxSmallNat] at hn; omega)
        omega
    simp only [Layout.bigMaxBytes]; omega)) (scalarArg_small hn) (fun hdr fn ar fixed ho => ?_) h
  · exact (IsNat.small hn).mp this
  · obtain ⟨-, ho⟩ := sndAfter_heap ho
    simp only [sndPartial, fixArgsObj, Prod.mk.injEq] at ho
    obtain ⟨rfl, -⟩ := ho
    refine .inl ⟨by decide, fun _ c o hc hm => ?_⟩
    obtain ⟨rfl, rfl⟩ := sndAfter_heap hc
    simp [sndPartial, fixArgsObj, ObjBody.refs, ObjBody.fields, box_isScalar] at hm

/-- Over-application is satisfiable: the identity closure, applied to
`lean_box(0)` and `lean_box(3)` (`apply_oversat`), returns `lean_box(0)`,
which then drops `lean_box(3)` as an erased function. -/
example (E : RuntimeEnv) (rd : ByteReader) :
    ApplyOverPre idSpecs (fun g _ _ => ApplyErasedPre g [box 3]) sndExt sndExt 0x40 [box 0, box 3]
      idView rd ∧
    ∃ V' rd', Apply idSpecs E 0x40 [box 0, box 3] idView rd (.ok (box 0, V', rd')) := by
  have hS : Support idView.heap [0x40] := RCChecks.support_ofList (l := [(0x40, _)]) (by decide)
  have hd := RCChecks.dropPre_of_B (ext := sndExt) (own := sndExt) (a := 0x40) hS sndExt_zero
    (by decide)
  have ho : idView.heap 0x40 = some (⟨1, 0, 0, Layout.tagClosure⟩, .closure 0x1000 1 []) := rfl
  refine ⟨⟨hd.1, fun a ha => ?_, fun a ha => ?_, hd, ⟨1, 0, 0, Layout.tagClosure⟩, 0x1000, 1, [],
    idSpec, ho, by decide, by decide, by decide, rfl, fun n V₀ rd₀ _ => ⟨trivial, fun g V₂ rd₂ hp => ?_⟩⟩, ?_⟩
  · by_cases h : a = 0x40
    · subst h; decide
    · have h0 : a ≠ box 0 := fun e => ha (e ▸ box_isScalar 0)
      have h3 : a ≠ box 3 := fun e => ha (e ▸ box_isScalar 3)
      simp [sndExt, Ne.symm h, Ne.symm h0, Ne.symm h3]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> exact ⟨by decide, fun hn => absurd (box_isScalar _) hn⟩
  · obtain ⟨h1, -, -⟩ := hp
    simp only [List.nil_append, List.length_nil, Nat.sub_zero, List.take, List.cons.injEq,
      and_true] at h1
    subst h1
    exact ⟨box_isScalar 0, by decide, by simp, by decide, by simp [box_isScalar]; decide⟩
  · let V₀ := idView.retire 0x40 24
    let V₃ : AllocView := { V₀ with pending := V₀.pending.erase (0x40, 24) }
    refine ⟨V₃, rd, ⟨by simp, ?_⟩⟩
    rw [applyAux_closure ho (by decide)]
    have hcase : applyCase ([] : List Nat).length 1 [box 0, box 3].length = .over false := by decide
    rw [hcase]
    have hpost : idSpec.Post ([] ++ List.take (1 - ([] : List Nat).length) [box 0, box 3]) V₀ rd
        (.ok (box 0, V₀, rd)) := by simp [idSpec]
    refine ⟨idSpec, rfl, 24, V₀, rd, ?_, trivial, .inr ⟨box 0, V₀, rd, V₃, rd, hpost, ?_, ?_⟩⟩
    · simp [OverCall, idView, V₀, Obj.extent, Layout.closureObjsOff]
    · simp [OverReturn, FreeRetired, V₀, V₃, AllocView.retire, WritesOnly]
    · rw [show [box 0, box 3].length = 1 + 1 from rfl]
      simp only [List.length_nil, Nat.sub_zero, List.drop, ApplyAux]
      rw [ite_eq_left_of_eq_true _ _ (eq_true (box_isScalar 0))]
      simp [DecEach, box_isScalar]

/-- A forced thunk at 0x40 holding the small `Nat` 7, and its closure
slot null. -/
def forced : LeanHeap := LeanHeap.ofList [(0x40, (⟨1, 24, 0, Layout.tagThunk⟩, .sealed .thunk 24 [box 7, 0]))]

example {rd rd' : ByteReader} {V' : AllocView} {r : Nat}
    (h : ThunkGet 0x40 (.ofHeap forced) rd (.ok (r, V', rd'))) : r = box 7 := by
  have ht : IsForcedThunk forced 0x40 (7 : Nat) :=
    ⟨by decide, _, _, _, _, rfl, rfl, by decide, (IsNat.small (by decide)).mpr rfl⟩
  have := (thunkGet_correct ht h).1
  exact ((IsNat.small (by decide)).mp this)

/-! ## A closure whose code allocates -/

/-- A model-only spec of code of a `Unit` argument returning a fresh
empty string: it allocates and fills a 33-byte string block wherever one
is free, and runs out of memory where none is. A satisfiability witness
for an allocating `IsFun`, not the contract of compiled `fun () => ""`
(whose allocation mimalloc may refuse even where a block is free). -/
def emptyStrSpec : CodeSpec where
  Pre _ _ _ := True
  Post args V rd
    | .ok (r, V', rd') => args = [box 0] ∧ V.FreshBlock .anyRoom 33 r ∧ Packable r ∧
        V' = ({ V with pending := (r, 33) :: V.pending } : AllocView).publish r (strObj 1) ∧
        rd' = writeBytes rd r (strObj 1).encode
    | .abort => ∀ p, Packable p → ¬ V.FreshBlock .anyRoom 33 p

def emptyStrSpecs : CodeSpecs := fun fn => if fn = 0x3000 then some emptyStrSpec else none

/-- An exclusive closure of that code, at 0x40. -/
def emptyStrClosure : LeanHeap :=
  LeanHeap.ofList [(0x40, (⟨1, 0, 0, Layout.tagClosure⟩, .closure 0x3000 1 []))]

/-- The out-of-memory end of the code: no allocation, an observed
`outOfMemory 33`. -/
theorem emptyStr_oom (args : List Nat) (V : AllocView) (rd : ByteReader) :
    CallPost .anyRoom emptyStrSpec.globals emptyStrSpec.policy args V rd
      ⟨[], some (.outOfMemory 33)⟩ .abort :=
  ⟨⟨_, .refl _⟩, _, rfl, show 0 < 33 by decide⟩

/-- `IsFun` holds for code that allocates its result (decision 26 b′;
the case #60's stopgap was for): the closure represents
`fun () => ""`. Its spec obeys the rules, returns wherever a block is
free, and runs out of memory only where none is. -/
example : IsFun emptyStrSpecs emptyStrClosure 0x40 (fun (_ : Unit) => "") := by
  refine ⟨by decide, ⟨1, 0, 0, Layout.tagClosure⟩, 0x3000, [], emptyStrSpec, fun _ => True, rfl, rfl,
    rfl, by simp, fun _ _ _ h => h, trivial, ⟨by simp, fun _ aw V rd _ _ hax _ _ _ => ?_⟩,
    realizable_ofList (by decide) (by decide) _ _, ?_⟩
  · have hax : aw = box 0 := hax
    subst hax
    refine ⟨trivial, fun out hpost => ?_, ?_⟩
    · match out, hpost with
      | .ok (r, V', rd'), ⟨h1, hf, hpk, h2, h3⟩ =>
        simp only [List.nil_append] at h1
        subst h2 h3
        exact allocString_callPost .anyRoom _ _ V rd hf hpk
      | .abort, _ => exact ⟨_, emptyStr_oom _ V rd⟩
    · by_cases h : ∃ p, Packable p ∧ V.FreshBlock .anyRoom 33 p
      · obtain ⟨p, hpk, hf⟩ := h
        obtain ⟨obs, hobs⟩ := allocString_callPost .anyRoom emptyStrSpec.globals emptyStrSpec.policy
          V rd hf hpk
        exact ⟨.ok (p, _, _), obs, ⟨rfl, hf, hpk, rfl, rfl⟩, hobs, fun h => nomatch h⟩
      · refine ⟨.abort, _, fun p hpk hf => h ⟨p, hpk, hf⟩, emptyStr_oom _ V rd,
          fun _ => ⟨33, rfl, by unfold mallocMax; decide, fun p hpk hf => h ⟨p, hpk, ?_⟩⟩⟩
        exact hf
  intro _ aw V rd r V' rd' _ _ _ hpost
  obtain ⟨-, hf, -, rfl, -⟩ := hpost
  obtain ⟨-, -, ⟨h0, h8, hlt⟩, -⟩ := hf
  exact emptyString_repr V ⟨h0, h8, by unfold addrSpace at hlt; omega⟩

/-! ## A closure capturing a heap object -/

/-- A model-only spec of code with one fixed argument and a `Unit`
argument that returns the fixed argument, its reference passing to the
result: the code of `fun () => s` for a captured `s`. A satisfiability
witness for a heap capture, not the contract of compiled code. -/
def constSpec : CodeSpec where
  Pre _ _ _ := True
  Post args V rd
    | .ok (r, V', rd') => args = [r, box 0] ∧ V' = V ∧ rd' = rd
    | .abort => False

def constSpecs : CodeSpecs := fun fn => if fn = 0x4000 then some constSpec else none

/-- An exclusive closure of that code at 0x80, capturing the exclusive
empty string at 0x40. -/
def constList : List (Nat × Obj) :=
  [(0x40, strObj 1), (0x80, (⟨1, 0, 0, Layout.tagClosure⟩, .closure 0x4000 2 [0x40]))]

def constHeap : LeanHeap := LeanHeap.ofList constList

/-- The closure and its capture are realizable (decision 46 d): the heap
itself. -/
theorem const_realizable : ClosureRealizable constHeap 0x80 [0x40] :=
  realizable_ofList (by decide) (by decide) _ _

/-- The capture invariant: the capture represents `""`. -/
def constCap : LeanHeap → Prop := fun H => LeanRepr.boxed H "" 0x40

/-- Returning a fixed argument, followed by a tagged scalar, obeys the
rules with no operation: the fixed argument's reference is the
result's. -/
theorem returnFixed_callPost (E : RuntimeEnv) (G : Nat → Prop) (P : CallPolicy) {c s : Nat}
    (hs : IsScalar s) (hc : c < addrSpace) (V : AllocView) (rd : ByteReader) :
    CallPost E G P [c, s] V rd ⟨[], none⟩ (.ok (c, V, rd)) := by
  have e : argRefs [c, s] = resultRefs c := by
    funext q
    simp only [argRefs, resultRefs]
    by_cases hq : IsScalar q
    · have : ¬ (q = c ∧ ¬ IsScalar c) := fun ⟨e, h⟩ => h (e ▸ hq)
      simp [hq, this]
    · have hqs : q ≠ s := fun e => hq (e ▸ hs)
      by_cases hqc : q = c
      · subst hqc; simp [hq, Ne.symm hqs]
      · simp [hq, Ne.symm hqc, Ne.symm hqs]; exact fun e => absurd e hqc
  exact ⟨hc, rfl, _, .refl _, rfl, rfl, e, rfl⟩

/-- `IsFun` holds for a closure capturing a heap object: the closure
represents `fun () => ""`, its code reading the string it captures,
under the invariant that the capture represents `""`, which is local to
the capture (`String`'s representation is) and holds now. -/
theorem const_isFun : IsFun constSpecs constHeap 0x80 (fun (_ : Unit) => "") := by
  refine ⟨by decide, ⟨1, 0, 0, Layout.tagClosure⟩, 0x4000, [0x40], constSpec, constCap, rfl, rfl, rfl,
    by simp, fun H H' hsh hc => LeanRepr.Local.frame (fun a ha => hsh a ⟨0x40, by simp, ha⟩) hc,
    ⟨by decide, ⟨1, 0, 0, Layout.tagString⟩, 1, rfl, rfl⟩, ⟨by simp [addrSpace],
      fun _ aw V rd _ _ hax hw _ _ => ?_⟩, const_realizable, ?_⟩
  · have hax : aw = box 0 := hax
    subst hax
    have hc : 0x40 < addrSpace := hw 0x40 (by simp)
    refine ⟨trivial, fun out hpost => ?_, ⟨.ok (0x40, V, rd), ⟨[], none⟩, ⟨rfl, rfl, rfl⟩,
      returnFixed_callPost _ _ _ (box_isScalar 0) hc V rd, fun h => nomatch h⟩⟩
    match out, hpost with
    | .ok (r, _, _), ⟨h1, rfl, rfl⟩ =>
      have hr : r = 0x40 := by
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at h1; exact h1.1.symm
      subst hr
      exact ⟨_, returnFixed_callPost _ _ _ (box_isScalar 0) hc V rd⟩
  intro _ aw V rd r V' rd' _ _ hcap hpost
  obtain ⟨h1, rfl, -⟩ := hpost
  have hr : r = 0x40 := by
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at h1; exact h1.1.symm
  subst hr; exact hcap

/-! ## The call entry, derived (decision 46 d) -/

/-- `constHeap` as a caller's view: both objects allocator-backed with
their extents. -/
def constView : AllocView := ⟨constHeap, [], [(0x40, 33), (0x80, 32)]⟩

theorem constView_heap {c : Nat} {o : Obj} (h : constView.heap c = some o) :
    (c = 0x40 ∧ o = strObj 1) ∨ (c = 0x80 ∧ o = (⟨1, 0, 0, Layout.tagClosure⟩, .closure 0x4000 2 [0x40])) := by
  simp only [constView, constHeap, constList, LeanHeap.ofList, List.lookup] at h
  split at h
  · next he => cases h; exact .inl ⟨by simpa using he, rfl⟩
  · split at h
    · next he => cases h; exact .inr ⟨by simpa using he, rfl⟩
    · cases h

theorem constView_wf : constView.WF (readerOf constList) := by
  refine ⟨encodes_readerOf (by decide) (by decide), List.nodup_nil, (fun _ h => nomatch h), by decide,
    fun b hb => ?_⟩
  simp only [constView, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · refine ⟨⟨strObj 1, rfl, by decide⟩, fun c oc hc hne => ?_, (fun _ h => nomatch h), by decide⟩
    rcases constView_heap hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd rfl hne
    · decide
  · refine ⟨⟨(⟨1, 0, 0, Layout.tagClosure⟩, .closure 0x4000 2 [0x40]), rfl, by decide⟩,
      fun c oc hc hne => ?_, (fun _ h => nomatch h), by decide⟩
    rcases constView_heap hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · decide
    · exact absurd rfl hne

/-- A caller holding the closure and passing `lean_box(0)`, with no other
reference: an entry state of a call on both. -/
theorem const_entry : EntryOK ⟨fun _ => 0, []⟩ (fun _ => False) [0x80, box 0] constView
    (readerOf constList) :=
  entryOK_of constView_wf
    (RCChecks.rcSoundMT_of_B (RCChecks.support_ofList (l := constList) (by decide)) (by decide))
    (fun a ha hs => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · simp [constView, constHeap, constList, LeanHeap.Live, LeanHeap.ofList]
      · exact absurd (box_isScalar 0) hs)
    (fun _ h => by simp at h) (fun _ h => h.elim) (fun _ h => nomatch h)
    (fun c _ o ho _ => by
      rcases constView_heap ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨show (0x40, (strObj 1).extent) ∈ constView.blocks by decide, by unfold Packable; decide⟩
      · exact ⟨show (0x80, Obj.extent (⟨1, 0, 0, Layout.tagClosure⟩, .closure 0x4000 2 [0x40])) ∈
          constView.blocks by decide, by unfold Packable; decide⟩)

/-- `lean_apply_1` of the closure capturing a string, from the caller's
entry state, at its count of 1: the release frees the closure and
passes the string's reference to the code, and `apply1_callPost`
derives the code's entry state (nothing about the release is assumed),
so the return is a legal run, whose summary says the result is live,
and it represents `""`. -/
example (E : RuntimeEnv) {r : Nat} {V' : AllocView} {rd' : ByteReader}
    (h : Apply1 constSpecs E 0x80 (box 0) constView (readerOf constList) (.ok (r, V', rd'))) :
    LeanRepr.boxed V'.heap "" r ∧ V'.heap.Live r := by
  obtain ⟨V₁, rd₁, hdr, fn, fixed, spec, obs, -, -, -, hE, hobs, hr⟩ :=
    apply1_callPost (x := ()) const_isFun trivial rfl (by decide) const_entry h
  exact ⟨hr, ((hobs.summary hE).2.2.1 hr.1.not_isScalar).1⟩

/-! ## Closures a binding can call (decision 46 d) -/

/-- The captured-string closure is callable on its `Unit` argument: the
code's entry state is the string alone, held by the call, with
`lean_box(0)` beside it. -/
theorem const_callable : CallableOn constSpecs constHeap 0x80 (fun _ : Unit => True) := by
  refine ⟨⟨1, 0, 0, Layout.tagClosure⟩, 0x4000, [0x40], constSpec, rfl, rfl, fun _ _ _ =>
    ⟨box 0, strView 1, readerOf [(0x40, strObj 1)], ⟨fun _ => 0, []⟩, ?_, by decide, rfl, ?_⟩⟩
  · rintro a ⟨c, hc, ha⟩
    simp only [List.mem_singleton] at hc; subst hc
    have : a = 0x40 := by
      induction ha with
      | root h => exact h.1
      | @edge a' b o _ ho hb ih =>
        subst ih
        have ho' : constHeap 0x40 = some (strObj 1) := rfl
        rw [ho'] at ho; cases ho
        simp [strObj, ObjBody.refs, ObjBody.fields] at hb
    subst this; rfl
  · exact entryOK_of (strView_wf 1 (.inr (.inl rfl)))
      (RCChecks.rcSoundMT_of_B (RCChecks.support_ofList (l := [(0x40, strObj 1)]) (by decide))
        (by decide))
      (fun a ha hs => by
        simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
          or_false] at ha
        rcases ha with rfl | rfl
        · simp [strView, LeanHeap.Live, LeanHeap.ofList]
        · exact absurd (box_isScalar 0) hs)
      (fun _ h => by simp at h) (fun _ h => h.elim) (fun _ h => nomatch h) (strView_storage 1 _)

/-- The erased-first-argument closure is callable on small `Nat`s: both
arguments are tagged scalars, so the empty view is an entry state. -/
theorem snd_callable2 :
    @CallableOn2 (PLift True) Nat (LeanRepr.erased _) _ sndSpecs sndClosure 0x40
      (fun _ n => SmallNat n) := by
  refine ⟨⟨1, 0, 0, Layout.tagClosure⟩, 0x2000, [], sndSpec, rfl, rfl, fun _ n _ _ hn =>
    ⟨box 0, box n, .ofHeap .empty, fun _ => none, ⟨fun _ => 0, []⟩, ?_, ?_, rfl,
      (IsNat.small hn).mpr rfl, ?_⟩⟩
  · rintro a ⟨c, hc, -⟩; simp at hc
  · intro c hc
    simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> exact box_lt _
  · exact entryOK_of (AllocView.wf_empty _) ⟨[], ⟨List.nodup_nil, fun _ h => by
        simp [AllocView.ofHeap, LeanHeap.empty] at h⟩, fun _ _ _ h => by
        simp [AllocView.ofHeap, LeanHeap.empty] at h⟩
      (fun a ha hs => by
        simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl <;> exact absurd (box_isScalar _) hs)
      (fun _ h => by simp at h) (fun _ h => h.elim) (fun _ h => nomatch h)
      (fun _ _ _ h => by simp [AllocView.ofHeap, LeanHeap.empty] at h)

/-! ## Captures that leave no room for an argument (decision 46 d) -/

/-- `""` is in `String`'s domain: the empty string at 0x40 represents it. -/
theorem empty_dom : LeanRepr.Dom "" :=
  ⟨trivial, .ofList [(0x40, strObj 1)], readerOf [(0x40, strObj 1)], 0x40,
    encodes_readerOf (by simp) (by decide), by decide, ⟨1, 0, 0, Layout.tagString⟩, 1, by decide, rfl⟩

/-- A spec with no outcome at all. -/
def emptySpec : CodeSpec where
  Pre _ _ _ := True
  Post _ _ _ _ := False

def emptySpecs : CodeSpecs := fun fn => if fn = 0x5000 then some emptySpec else none

/-- A persistent byte array at 8 that fills the address space up to its
last 32 bytes. -/
def bigCap : Obj := (⟨0, 0, 1, Layout.tagScalarArray⟩, .sarray (2 ^ 64 - 64) [])

/-- A persistent closure of `emptySpec`'s code in those last 32 bytes,
capturing the byte array. -/
def bigClosure : Obj := (⟨0, 0, 0, Layout.tagClosure⟩, .closure 0x5000 2 [8])

def bigAddr : Nat := 2 ^ 64 - 32

def bigList : List (Nat × Obj) := [(8, bigCap), (bigAddr, bigClosure)]

/-- No consistent view with the capture's shape holds a `String`: the
capture covers every address a string's 33 bytes could start at. -/
theorem big_no_string {V : AllocView} {rd : ByteReader} (hV : V.WF rd)
    (h8 : SameShape (.ofList bigList) V.heap 8) {s : String} {aw : Nat}
    (hs : LeanRepr.boxed V.heap s aw) : False := by
  have hs : IsString V.heap aw s := hs
  obtain ⟨hw, hd, cap, ho, -⟩ := hs
  obtain ⟨hd8, ho8, -, hoth⟩ :=
    SameShape.some (H := .ofList bigList) (hd := bigCap.1) (b := bigCap.2) h8 (by decide)
  have hne : aw ≠ 8 := fun e => by subst e; rw [ho8] at ho; cases ho
  have hdis := hV.1.2.2 8 aw _ _ ho8 ho (Ne.symm hne)
  obtain ⟨⟨-, -, hend⟩, hwf, -⟩ := hV.1.objAt ho
  simp only [Obj.WF] at hwf
  have hcap : s.toUTF8.data.toList.length + 1 ≤ cap := hwf.2.2.2.2.2.2.2.1
  have hext : Obj.extent (hd8, bigCap.2) = 2 ^ 64 - 40 := by
    have hoth : hd8.other = 1 := hoth
    simp [Obj.extent, ObjHdr.elemSize, hoth, bigCap, Layout.sarrayDataOff, Layout.linearMarkMask]
  rw [hext] at hdis
  obtain ⟨h0, h8', -⟩ := hw
  simp only [Obj.extent, Layout.stringDataOff, addrSpace] at hdis hend
  omega

/-- The closure is an `IsFun` of every `String → String`, with a code
that has no outcome: its captures are realizable alone, and its capture
invariant (the capture's shape) admits no entry state with a `String`
argument, so `Accepts1` and `Computes1` hold vacuously. This is the
case decision 46 c's realizability of the captures alone let through
with `Accepts1` vacuous; decision 46 d leaves `IsFun` shape-local and
puts the obligation on the binding (`CallableOn`, below). -/
theorem big_isFun (g : String → String) : IsFun emptySpecs (.ofList bigList) bigAddr g := by
  refine ⟨by decide, ⟨0, 0, 0, Layout.tagClosure⟩, 0x5000, [8], emptySpec,
    fun H => ∀ a, (∃ c ∈ [8], Footprint (.ofList bigList) c a) → SameShape (.ofList bigList) H a,
    by decide, rfl, rfl, by decide, CapturesLocal.shapes _ _, fun _ _ => rfl,
    ⟨by decide, fun x aw V rd F _ hax _ hcap hentry => ?_⟩,
    realizable_ofList (by decide) (by decide) _ _, fun _ _ _ _ _ _ _ _ _ _ h => False.elim h⟩
  exact (big_no_string hentry.wf (hcap 8 ⟨8, by simp, Footprint.root (by decide)⟩) hax).elim

/-- But a binding cannot promise to call it on a `String`: there is no
entry state for any (`CallableOn` fails). -/
theorem big_not_callable : ¬ CallableOn emptySpecs (.ofList bigList) bigAddr (fun _ : String => True) := by
  rintro ⟨hdr, fn, fixed, spec, ho, -, hent⟩
  obtain ⟨aw, V, rd, F, hsh, -, hax, hentry⟩ := hent "" empty_dom trivial
  have ho' : LeanHeap.ofList bigList bigAddr = some bigClosure := by decide
  rw [ho'] at ho
  simp only [bigClosure, Option.some.injEq, Prod.mk.injEq, ObjBody.closure.injEq] at ho
  obtain ⟨-, -, -, rfl⟩ := ho
  exact big_no_string hentry.wf (hsh 8 ⟨8, by simp, Footprint.root (by decide)⟩) hax

/-- And in general a code with no outcome is not callable on any
argument: at a binding, `Accepts1` is not vacuous
(`IsFun.accepts_of_callable`). -/
theorem emptySpec_not_callable {H : LeanHeap} {w : Nat} {g : String → String}
    (hf : IsFun emptySpecs H w g) : ¬ CallableOn emptySpecs H w (fun _ : String => True) := by
  intro hc
  obtain ⟨_, fn, _, spec, _, _, _, _, hs, _, _, _, hprog⟩ :=
    hf.accepts_of_callable hc (x := "") empty_dom trivial
  obtain ⟨out, -, hpost, -⟩ := hprog
  have hsp : spec = emptySpec := by
    simp only [emptySpecs] at hs
    split at hs
    · cases hs; rfl
    · cases hs
  subst hsp
  exact hpost

end LeanObjectModelTests
