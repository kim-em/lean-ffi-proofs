/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.RCChecks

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
    (hst : ∀ hdr fn ar fixed, V.heap f = some (hdr, .closure fn ar fixed) → 0 < hdr.rc ∧ f ∉ fixed)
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

/-- Every call on tagged scalars may be made from the empty view, holding
no reference. -/
theorem callOK_empty {args : List Nat} (hs : ∀ a ∈ args, IsScalar a) (rd : ByteReader) :
    CallOK args (.ofHeap .empty) rd (fun _ => 0) (fun _ => 0) := by
  refine ⟨AllocView.wf_empty rd, ⟨[], ⟨List.nodup_nil, fun a h => by simp [AllocView.ofHeap,
    LeanHeap.empty] at h⟩, fun a o n h => by simp [AllocView.ofHeap, LeanHeap.empty] at h⟩,
    fun _ _ => rfl, fun _ => Nat.le_refl _, fun w hw => ?_⟩
  exact Nat.le_of_eq (List.count_eq_zero.mpr fun hm => hw (hs w hm))

/-- The empty view has room for a block of up to `2 ^ 64 - 8` bytes, at 8. -/
theorem hasRoom_empty {n : Nat} (hn : n ≤ addrSpace - 8) : (AllocView.ofHeap .empty).HasRoom n :=
  ⟨8, ⟨by decide, by decide, by simp only [addrSpace] at hn ⊢; omega⟩,
    fun _ _ h => by simp [AllocView.ofHeap, LeanHeap.empty] at h,
    by simp [AllocView.ofHeap], by simp [AllocView.ofHeap]⟩

/-- Every consistent view has room for no bytes, at the end of the
address space. -/
theorem _root_.LeanObjectModel.AllocView.WF.hasRoom_zero {V : AllocView} {rd : ByteReader}
    (hV : V.WF rd) : V.HasRoom 0 :=
  ⟨addrSpace, ⟨by decide, by decide, by simp⟩, fun _ _ h => .inr (hV.1.objAt h).1.2.2,
    fun b hb => .inr (hV.2.2.1 b hb).2.1.2.2, fun b hb => .inr (hV.2.2.2.2 b hb).2.2.2.2.2⟩

/-- A `Bool`'s box represents it in every heap. -/
theorem scalarArg_bool (b : Bool) : ScalarArg b (box (if b then 1 else 0)) :=
  ⟨box_isScalar _, fun _ => rfl⟩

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
  refine ⟨by decide, ⟨1, 0, 0, Layout.tagClosure⟩, 0x1000, [], idSpec, rfl, rfl, by simp, rfl,
    ⟨fun _ => 0, fun _ aw V rd ext own _ hb hl hok => ⟨aw, V, rd, ext, own, hb, hl, hok,
      hok.1.hasRoom_zero⟩,
    fun _ aw V rd ext own _ _ hlive ⟨hV, hS, _, hle, hcnt⟩ =>
      ⟨trivial, .inl ⟨aw, V, rd, ⟨rfl, rfl, rfl⟩, hV, ?_, fun _ h _ => h, hlive⟩⟩⟩, ?_⟩
  · -- returning the argument hands its reference back: the counts are unchanged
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
  intro x aw V rd r V' rd' _ hx hpost
  obtain ⟨h1, rfl, -⟩ := hpost
  simp only [List.nil_append, List.cons.injEq, and_true] at h1
  subst h1; exact hx

/-! ## A code that allocates its result -/

/-- An environment in which every range is fresh storage: the spec below
allocates anywhere apart from the view. -/
def anyFresh : RuntimeEnv := ⟨fun _ _ => True⟩

/-- The spec of code returning `some b` for a `Bool` argument `b`:
`lean_alloc_ctor(1, 1, 0)` at a fresh block apart from the view, its
field written and the constructor published; or an abort, out of memory,
from any state. -/
def someSpec : CodeSpec where
  Pre _ _ _ := True
  Post args V rd
    | .ok (r, V', rd') => ∃ b V₁ rd₁, args = [b] ∧ AllocCtor anyFresh 1 1 0 V rd (.ok (r, V₁, rd₁)) ∧
        WritesOnly rd₁ rd' (r + 8) 8 ∧ WordsAt rd' (r + 8) [b] ∧ V' = V₁.publish r (ctorObj 1 [b])
    | .abort => True

def someSpecs : CodeSpecs := fun fn => if fn = 0x3000 then some someSpec else none

/-- An exclusive closure of `someSpec`'s code, at 0x40. -/
def someClosure : LeanHeap :=
  LeanHeap.ofList [(0x40, (⟨1, 0, 0, Layout.tagClosure⟩, .closure 0x3000 1 []))]

/-- The bytes `lean_alloc_ctor(1, 1, 0)` leaves: its header and a zero
field. -/
def someBytes : List UInt8 := hdrBytes (ctorHdr 1 1 0) ++ List.replicate 8 0

/-- From a consistent state with room for its 16 bytes, `someSpec` has a
return: the constructor, published at the room's address. -/
theorem someSpec_returns {aw : Nat} {V : AllocView} {rd : ByteReader} {ext : Nat → Nat} {p : Nat}
    (haw : IsScalar aw ∧ aw < addrSpace) (hV : V.WF rd) (hS : RCSoundMT V.heap ext)
    (hdead : ∀ q, V.heap q = none → ext q = 0) (hok : ObjAddrOK p 16) (hap : V.Apart p 16) :
    someSpec.Returns ([] ++ [aw]) V rd ext := by
  have hlen : someBytes.length = 16 := by decide
  have hsz : align8 (ctorSize [aw].length 0) = 16 := by simp [align8, ctorSize, Layout.ctorObjsOff]
  let rd₁ := writeBytes rd p someBytes
  let V₁ : AllocView := { V with pending := (p, 16) :: V.pending }
  let rd₂ := writeBytes rd₁ (p + 8) (leBytes 8 aw)
  have halloc : AllocCtor anyFresh 1 [aw].length 0 V rd (.ok (p, V₁, rd₁)) := by
    refine fun _ => ⟨⟨by rw [hsz]; omega, trivial, by rw [hsz]; exact hok, by rw [hsz]; exact hap,
      by simp only [V₁, hsz], ?_⟩, ?_, fun h => absurd h (by rw [hsz]; simp [ctorSize, Layout.ctorObjsOff])⟩
    · rw [hsz]; have := writeBytes_writesOnly rd p someBytes; rwa [hlen] at this
    · exact (BytesAt.append.mp (writeBytes_bytesAt rd p someBytes)).1
  have hw : WritesOnly rd₁ rd₂ (p + 8) (8 * [aw].length) := by
    have := writeBytes_writesOnly rd₁ (p + 8) (leBytes 8 aw); simpa using this
  have hf : WordsAt rd₂ (p + 8) [aw] := by
    simpa [WordsAt, wordBytes] using writeBytes_bytesAt rd₁ (p + 8) (leBytes 8 aw)
  have hfs : ∀ f ∈ [aw], f < addrSpace ∧ (IsScalar f ∨ V.heap.Live f) := fun f hf => by
    simp only [List.mem_singleton] at hf; subst hf; exact ⟨haw.2, .inl haw.1⟩
  have hres := hV.ctorResult (tag := 1) halloc (by decide) (by simp [Layout.maxCtorNumObjs]) hw hf hfs
  have hrefs : ∀ c, (ctorObj 1 [aw]).2.refs.count c = 0 := fun c => by
    simp [ctorObj, ObjBody.refs, ObjBody.fields, haw.1]
  have hS' := hV.ctorResult_rcSoundMT hS halloc (by decide) (by simp [Layout.maxCtorNumObjs])
    (fun f hf => (hfs f hf).2) (fun c => by
    rw [hrefs c]; exact Nat.zero_le _)
  have hp : ¬ IsScalar p := fun h => by simp only [IsScalar] at h; have := hok.2.1; omega
  have hH : ∀ c, (V₁.publish p (ctorObj 1 [aw])).heap c =
      if c = p then some (ctorObj 1 [aw]) else V.heap c := fun c => by simp [AllocView.publish, V₁]
  refine ⟨p, V₁.publish p (ctorObj 1 [aw]), rd₂, ⟨aw, V₁, rd₁, by simp, halloc, hw, hf, rfl⟩, hres.1,
    ?_, fun q hq _ => ?_, fun _ => by simp [hres.2]⟩
  · -- the call consumes no reference (its argument is a tagged scalar) and produces the result's
    have e : afterCall ext ([] ++ [aw]) p = fun c =>
        (if V.heap c = none then 0 else ext c - (ctorObj 1 [aw]).2.refs.count c) + single p c := by
      funext c
      have hc : (if IsScalar c then 0 else ([] ++ [aw]).count c) = 0 := by
        split
        · rfl
        · rename_i hc
          exact List.count_eq_zero.mpr fun hm => hc (by simp at hm; exact hm ▸ haw.1)
      simp only [afterCall, hc, hrefs, Nat.sub_zero, single]
      by_cases hn : V.heap c = none
      · simp [hn, hdead c hn, hp]
      · simp [hn, hp]
    rw [e]; exact hS'
  · rw [hH]; split
    · simp
    · exact hq

/-- `IsFun` is satisfiable by a code that allocates its result: the
closure represents `some : Bool → Option Bool`, with a spec that has a
possible return, a fresh constructor, from every callable state with
room for it, and allows an abort (out of memory) from every state, with
room or without. -/
theorem some_isFun : IsFun someSpecs someClosure 0x40 (some : Bool → Option Bool) := by
  refine ⟨by decide, ⟨1, 0, 0, Layout.tagClosure⟩, 0x3000, [], someSpec, rfl, rfl, by simp, rfl,
    ⟨fun _ => 16, fun x _ _ _ _ _ _ _ _ _ => ⟨_, .ofHeap .empty, fun _ => none, _, _, (scalarArg_bool x).2 _,
      fun h => absurd (scalarArg_bool x).1 h, callOK_empty (by simp [(scalarArg_bool x).1]) _,
      hasRoom_empty (by simp [addrSpace])⟩,
    fun x aw V rd ext own _ hax _ ⟨hV, hS, hdead, _, _⟩ => ⟨trivial, ?_⟩⟩, ?_⟩
  · by_cases hroom : V.HasRoom 16
    · obtain ⟨p, hok, hap⟩ := hroom
      have hax : aw = box (if x then 1 else 0) := hax
      exact .inl (someSpec_returns ⟨hax ▸ box_isScalar _, hax ▸ box_lt _⟩ hV hS hdead hok hap)
    · exact .inr ⟨hroom, trivial⟩
  intro x aw V rd r V' rd' _ hax hpost
  obtain ⟨b, V₁, rd₁, hargs, halloc, -, -, rfl⟩ := hpost
  obtain ⟨⟨-, -, hok, -⟩, -⟩ := halloc (by decide)
  simp only [List.nil_append, List.cons.injEq, and_true] at hargs
  subst hargs
  refine ⟨aw, ⟨⟨hok.1, hok.2.1, ?_⟩, ⟨1, align8 (ctorSize 1 0), 1, 1⟩, by simp [AllocView.publish, ctorObj],
    rfl, rfl⟩, hax⟩
  have := hok.2.2; simp only [addrSpace, align8, ctorSize, Layout.ctorObjsOff] at this; omega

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
  refine ⟨by decide, ⟨1, 0, 0, Layout.tagClosure⟩, 0x2000, [], sndSpec, rfl, rfl, by simp, rfl,
    ⟨fun _ _ => 0, fun _ _ aw bw V rd ext own _ _ ha hb hla hlb hok =>
      ⟨aw, bw, V, rd, ext, own, ha, hb, hla, hlb, hok, hok.1.hasRoom_zero⟩,
    fun _ _ aw bw V rd ext own _ _ hax _ _ hlive ⟨hV, hS, _, hle, hcnt⟩ =>
      ⟨trivial, .inl ⟨bw, V, rd, ⟨by simp [show aw = box 0 from hax], rfl, rfl⟩, hV, ?_,
        fun _ h _ => h, hlive⟩⟩⟩, ?_⟩
  · -- the erased argument holds no reference, and the second is handed back
    have hax : aw = box 0 := hax
    subst hax
    have : afterCall ext ([] ++ [box 0, bw]) bw = ext := by
      funext q
      simp only [afterCall, List.nil_append]
      by_cases hs : IsScalar q
      · have : ¬ (q = bw ∧ ¬ IsScalar bw) := fun ⟨e, h⟩ => h (e ▸ hs)
        simp [hs, this]
      · have hq0 : box 0 ≠ q := fun e => hs (e ▸ box_isScalar 0)
        have h1 := hcnt q hs; have h2 := hle q
        by_cases hq : q = bw
        · subst hq
          have hc : List.count q [box 0, q] = 1 := by simp [hq0]
          rw [List.nil_append, hc] at h1
          simp only [hs, hc, true_and, not_false_eq_true, ↓reduceIte]
          omega
        · have hc : List.count q [box 0, bw] = 0 := by simp [hq0, Ne.symm hq]
          simp only [hs, hc, hq, false_and, ↓reduceIte]
          omega
    rw [this]; exact hS
  intro x y aw bw V rd r V' rd' _ _ _ hby hpost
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

/-- The fresh closure represents the partially applied function, and
applying it to a small `n` returns the representation of `n`. -/
example (E : RuntimeEnv) (hE : E.Fresh 0x100 32) (rd : ByteReader) {n r : Nat} {V' : AllocView}
    {rd' : ByteReader} (hn : SmallNat n)
    (h : Apply1 sndSpecs E 0x100 (box n) ((sndView.addObj 0x100 sndPartial).freeObj 0x40)
      (writeBytes rd 0x100 sndPartial.encode) (.ok (r, V', rd'))) :
    r = box n := by
  have hf := @applyUnder_correct (PLift True) Nat Nat (LeanRepr.erased _) _ _ sndSpecs E sndView _ rd _
    0x40 (box 0) 0x100 snd' ⟨trivial⟩ snd_isFun2 trivial (scalarArg_erased _)
    (fun hdr _ _ _ h => by cases h; decide) (snd_under E hE rd)
  have := apply1_scalar hf (nat_dom n (by
    have : digitCount n ≤ 1 := by
      simp only [digitCount]
      split
      · omega
      · have := Nat.log2_lt (n := n) (k := 63) (by omega) |>.mpr (by
          simp only [SmallNat, Layout.maxSmallNat] at hn; omega)
        omega
    simp only [Layout.bigMaxBytes]; omega)) (scalarArg_small hn) h
  exact (IsNat.small hn).mp this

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

end LeanObjectModelTests
