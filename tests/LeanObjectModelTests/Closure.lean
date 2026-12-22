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

/-- The address profile these tests are stated at: `aarch64_va48`, whose
top (`2 ^ 48`) is the bound the tests were written against. -/
private abbrev A : AddrProfile := .aarch64_va48

/-- A closure in a finite heap that passes the checks has a well-formed
realization: the heap itself. -/
theorem realizable_ofList {l : List (Nat × Obj)} (hnd : (l.map (·.1)).Nodup) (hok : HeapListOK A l)
    (w : Nat) (fixed : List Nat) : ClosureRealizable A (.ofList l) w fixed :=
  ⟨⟨.ofList l, [], []⟩, readerOf l, ⟨encodes_readerOf hnd hok, List.nodup_nil, (fun _ h => nomatch h),
    List.nodup_nil, (fun _ h => nomatch h), hok.readerOf_within⟩, rfl, fun _ _ => rfl⟩

/-- `applyTo(f, n) = lean_apply_1(f, n)` for an owned closure `f`
representing `g : Nat → Nat` and a small `n`, in the saturated
application's domain: the result represents `g n`, at any count of `f`. -/
theorem applyTo_correct {S : CodeSpecs} {E : RuntimeEnv A} {ext own : Nat → Nat} {V V' : AllocView}
    {rd rd' : ByteReader} {f n r : Nat} {g : Nat → Nat} (hf : IsFun E S .none V.heap f g) (hn : SmallNat n)
    (hpre : ApplyPre A S ext own f [box n] V rd)
    (h : Apply1 S E f (box n) V rd (.ok (r, V', rd'))) : LeanRepr.boxed V'.heap (g n) r := by
  have hb : LeanRepr.boxed V.heap n (box n) := (IsNat.small hn).mpr rfl
  refine apply1_correct hf (nat_dom n ?_) hb hpre h
  have : digitCount n ≤ 1 := by
    simp only [digitCount]
    split
    · omega
    · have := Nat.log2_lt (n := n) (k := 63) (by omega) |>.mpr (by
        simp only [SmallNat, Layout.maxSmallNat] at hn; omega)
      omega
  simp only [Layout.bigMaxBytes]; omega

/-- An execution observed as no operation asks for nothing. -/
theorem demand_nil (s : CallState) : CallObs.demand ⟨[], none⟩ s = 0 := rfl

/-- The spec of code returning its argument unchanged: its domain is
every state, so it accepts every argument. Its one execution makes no
operation. -/
def idSpec : CodeSpec where
  Pre _ _ _ := True
  Exec args V rd obs
    | .ok (r, V', rd') => obs = ⟨[], none⟩ ∧ args = [r] ∧ V' = V ∧ rd' = rd
    | .abort => False

def idSpecs : CodeSpecs := fun fn => if fn = 0x1000 then some idSpec else none

/-- The identity table is observed as operations alone: its one
execution records no event and ends ordinarily (`CodeSpec.opsOnly_of`),
so the operations-only results (`apply1_callPost`, `CodeSpec.returns`
and the like) apply to it. -/
theorem idSpecs_opsOnly : CodeSpecs.OpsOnly idSpecs := by
  intro fn spec h
  simp only [idSpecs] at h
  split at h
  · cases h
    refine CodeSpec.opsOnly_of fun args V rd io out hx => ?_
    cases out with
    | abort => exact hx.elim
    | ok res =>
      obtain ⟨r, V', rd'⟩ := res
      obtain ⟨rfl, -⟩ := hx
      exact ⟨fun _ h => (nomatch h), fun _ h => (nomatch h)⟩
  · cases h

/-- An exclusive closure of the identity code, at 0x40. -/
def idClosure : LeanHeap :=
  LeanHeap.ofList [(0x40, (⟨1, 0, 0, Layout.tagClosure⟩, .closure 0x1000 1 []))]

/-- The identity code accepts every argument: it hands it back, which
obeys the rules with no operation (`CallPost.returnArg`). -/
theorem idSpec_accepts1 {E : RuntimeEnv A} {α : Type} [LeanRepr α] {Cap : LeanHeap → Prop} :
    idSpec.Accepts1 E .none (α := α) [] Cap := by
  refine ⟨by simp, fun _ h => h, ?_⟩
  intro _ aw V rd _ _ _ hw _ _ _
  have hx : aw < addrSpace := hw aw (by simp)
  refine ⟨trivial, fun obs out hpost => ?_, ⟨⟨[], none⟩, .ok (aw, V, rd), rfl, rfl, rfl, rfl⟩,
    fun _ h => False.elim h, fun _ => ⟨⟨[], none⟩, aw, V, rd, rfl, rfl, rfl, rfl⟩⟩
  match out, hpost with
  | .ok (r, V', rd'), ⟨h0, h1, h2, h3⟩ =>
    simp only [List.nil_append, List.cons.injEq, and_true] at h1
    subst h0 h1 h2 h3
    exact ⟨(CallPost.returnArg (l := []) (by simp) hx).sCallPost, Nat.le_refl 0⟩

/-- `IsFun` is satisfiable: the closure represents `id : Nat → Nat`,
with a spec that accepts every argument and returns, and no captures
(the capture invariant `True`). -/
example : IsFun (.anyRoom A) idSpecs .none idClosure 0x40 (id : Nat → Nat) := by
  refine IsFun.fold ⟨by decide, ⟨1, 0, 0, Layout.tagClosure⟩, 0x1000, [], idSpec, fun _ => True, GlobalEnv.none_realizable, rfl, rfl, rfl,
    by simp, fun _ _ _ h => h, trivial, idSpec_accepts1, realizable_ofList (by decide) (by decide) _ _, ?_⟩
  intro x aw V rd r V' rd' _ hx _ _ hpost
  obtain ⟨_, -, h1, rfl, -⟩ := hpost
  simp only [List.nil_append, List.cons.injEq, and_true] at h1
  subst h1; exact hx

/-- The identity closure, allocator-backed with its extent. -/
def idView : AllocView := ⟨idClosure, [], [(0x40, 24)]⟩

/-- The identity closure as a caller's view. -/
def idList : List (Nat × Obj) := [(0x40, (⟨1, 0, 0, Layout.tagClosure⟩, .closure 0x1000 1 []))]

theorem idView_wf : idView.WF A (readerOf idList) := by
  refine ⟨encodes_readerOf (by decide) (by decide), List.nodup_nil, (fun _ h => nomatch h), by decide,
    fun b hb => ?_, HeapListOK.readerOf_within (by decide)⟩
  simp only [idView, List.mem_singleton] at hb; subst hb
  refine ⟨⟨_, rfl, by decide⟩, fun c oc hc hne => ?_, (fun _ h => nomatch h), by decide⟩
  simp only [idView, idClosure, LeanHeap.ofList, List.lookup] at hc
  split at hc
  · simp_all
  · cases hc

/-- `lean_apply_1` of the identity closure has an actual return: the
closure is freed and its argument returned. -/
example (E : RuntimeEnv A) (rd : ByteReader) :
    Apply1 idSpecs E 0x40 (box 3) idView rd (.ok (box 3, idView.freeObj 0x40, rd)) := by
  refine ⟨by simp, ?_⟩
  simp only [ApplyAux, List.length_cons, List.length_nil]
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide))]
  refine ⟨⟨1, 0, 0, Layout.tagClosure⟩, 0x1000, 1, [], rfl, ?_⟩
  refine ⟨idSpec, rfl, idView.freeObj 0x40, rd, ?_, trivial, ⟨[], none⟩, rfl, rfl, rfl, rfl⟩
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
  Exec args V rd obs
    | .ok (r, V', rd') => obs = ⟨[], none⟩ ∧ args = [box 0, r] ∧ V' = V ∧ rd' = rd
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
    @IsFun2 A (.anyRoom A) (PLift True) Nat Nat (LeanRepr.erased _) _ _ sndSpecs .none sndClosure 0x40 snd' := by
  refine IsFun2.fold ⟨by decide, ⟨1, 0, 0, Layout.tagClosure⟩, 0x2000, [], sndSpec, fun _ => True, GlobalEnv.none_realizable, rfl, rfl, rfl,
    by simp, fun _ _ _ h => h, trivial, ⟨by simp, fun _ h => h, fun _ _ aw bw V rd _ _ _ hax _ hw _ _ _ => ?_⟩,
    realizable_ofList (by decide) (by decide) _ _, ?_⟩
  · -- the erased argument holds no reference, and the second is handed back
    have hax : aw = box 0 := hax
    subst hax
    have hx : bw < addrSpace := hw bw (by simp)
    have hl : ∀ w ∈ [box 0], IsScalar w := by simp [box_isScalar]
    have e : ([] : List Nat) ++ [box 0, bw] = [box 0] ++ [bw] := rfl
    refine ⟨trivial, fun obs out hpost => ?_, ⟨⟨[], none⟩, .ok (bw, V, rd), rfl, rfl, rfl, rfl⟩,
      fun _ h => False.elim h, fun _ => ⟨⟨[], none⟩, bw, V, rd, rfl, rfl, rfl, rfl⟩⟩
    match out, hpost with
    | .ok (r, V', rd'), ⟨h0, h1, h2, h3⟩ =>
      simp only [List.nil_append, List.cons.injEq, true_and, and_true] at h1
      subst h0 h1 h2 h3
      exact ⟨e ▸ (CallPost.returnArg hl hx).sCallPost, Nat.le_refl 0⟩
  intro x y aw bw V rd r V' rd' _ _ _ hby _ _ hpost
  obtain ⟨_, -, h1, rfl, -⟩ := hpost
  simp only [List.nil_append, List.cons.injEq, and_true] at h1
  rw [← h1.2]; exact hby

/-- A synthetic spec for code of three arguments that hands its third
back, the first two erased: a satisfiability witness for `IsFunN` at
arity 3. -/
def thdSpec : CodeSpec where
  Pre _ _ _ := True
  Exec args V rd obs
    | .ok (r, V', rd') => obs = ⟨[], none⟩ ∧ args = [box 0, box 0, r] ∧ V' = V ∧ rd' = rd
    | .abort => False

def thdSpecs : CodeSpecs := fun fn => if fn = 0x7000 then some thdSpec else none

/-- The argument types of `thd'`: two erased, then `Nat`. -/
abbrev thdTs : List ReprTy :=
  [@ReprTy.of (PLift True) (LeanRepr.erased _), @ReprTy.of (PLift True) (LeanRepr.erased _), ReprTy.of Nat]

/-- Three arguments, the first two irrelevant. -/
def thd' (_ _ : PLift True) (n : Nat) : Nat := n

def thdClosure : LeanHeap :=
  LeanHeap.ofList [(0x40, (⟨1, 0, 0, Layout.tagClosure⟩, .closure 0x7000 3 []))]

/-- `IsFunN` is satisfiable at arity 3. -/
theorem thd_isFunN : IsFunN (.anyRoom A) thdSpecs .none thdTs thdClosure 0x40 (β := Nat) thd' := by
  refine ⟨by decide, by simp, ⟨1, 0, 0, Layout.tagClosure⟩, 0x7000, [], thdSpec, fun _ => True,
    GlobalEnv.none_realizable, rfl, rfl, rfl, by simp, fun _ _ _ h => h, trivial,
    ⟨by simp, fun _ h => h, fun ⟨x, y, z, _⟩ ws V rd _ _ hb hw _ _ _ => ?_⟩,
    realizable_ofList (by decide) (by decide) _ _, ?_⟩
  · obtain ⟨aw, _, rfl, hax, bw, _, rfl, hbx, cw, _, rfl, -, rfl⟩ := hb
    have hax : aw = box 0 := hax
    have hbx : bw = box 0 := hbx
    subst hax hbx
    have hx : cw < addrSpace := hw cw (by simp)
    have hl : ∀ w ∈ [box 0, box 0], IsScalar w := by simp [box_isScalar]
    have e : ([] : List Nat) ++ [box 0, box 0, cw] = [box 0, box 0] ++ [cw] := rfl
    refine ⟨trivial, fun obs out hpost => ?_, ⟨⟨[], none⟩, .ok (cw, V, rd), rfl, rfl, rfl, rfl⟩,
      fun _ h => False.elim h, fun _ => ⟨⟨[], none⟩, cw, V, rd, rfl, rfl, rfl, rfl⟩⟩
    match out, hpost with
    | .ok (r, V', rd'), ⟨h0, h1, h2, h3⟩ =>
      simp only [List.nil_append, List.cons.injEq, true_and, and_true] at h1
      subst h0 h1 h2 h3
      exact ⟨e ▸ (CallPost.returnArg hl hx).sCallPost, Nat.le_refl 0⟩
  rintro ⟨x, y, z, _⟩ ws V rd r V' rd' _ hb _ _ hpost
  obtain ⟨aw, _, rfl, -, bw, _, rfl, -, cw, _, rfl, hcw, rfl⟩ := hb
  obtain ⟨_, -, h1, rfl, -⟩ := hpost
  simp only [List.nil_append, List.cons.injEq, and_true] at h1
  rw [← h1.2.2]; exact hcw

/-- Under-application with two of three arguments, from a caller's entry
state, returns a closure representing the rest (`applyUnderN` at
`ts₁ := ` the two erased types, `ts₂ := [Nat]`). -/
example (E : RuntimeEnv A) {F : CallFrame} {V V' : AllocView} {rd rd' : ByteReader}
    {r fuel : Nat} (hpk : Packable r) (hf : IsFunN E thdSpecs .none thdTs V.heap 0x40 (β := Nat) thd')
    (hentry : EntryOK A F (fun _ => False) [0x40, box 0, box 0] V rd)
    (h : ApplyAux thdSpecs E (fuel + 1) 0x40 [box 0, box 0] V rd (.ok (r, V', rd'))) :
    IsFunN E thdSpecs .none [ReprTy.of Nat] V'.heap r (β := Nat) (fun n => n) :=
  (applyUnderN (ts₁ := [@ReprTy.of (PLift True) (LeanRepr.erased _),
      @ReprTy.of (PLift True) (LeanRepr.erased _)]) (ts₂ := [ReprTy.of Nat])
    (g := thd') (xs := (⟨trivial⟩, ⟨trivial⟩, ())) hf ⟨trivial, trivial, trivial⟩
    (fun _ _ => ⟨box 0, [box 0], rfl, rfl, box 0, [], rfl, rfl, rfl⟩) (by simp) hentry trivial hpk h).1

/-- And if the three-argument closure was inheritable on `D`, the new
closure is callable, and inheritable, on the last argument, on the `Nat`s `n` with the
two erased arguments and `n` in `D` that have a compatible entry of its
code (`applyUnderN_callable`). -/
example (E : RuntimeEnv A) {F : CallFrame} {V V' : AllocView} {rd rd' : ByteReader}
    {r fuel : Nat} {D : ReprTy.Args thdTs → Prop} (hpk : Packable r)
    (hf : IsFunN E thdSpecs .none thdTs V.heap 0x40 (β := Nat) thd')
    (hc : CallableOnN.Inheritable A thdSpecs .none thdTs V.heap 0x40 D)
    (hentry : EntryOK A F (fun _ => False) [0x40, box 0, box 0] V rd)
    (h : ApplyAux thdSpecs E (fuel + 1) 0x40 [box 0, box 0] V rd (.ok (r, V', rd'))) :
    ∃ (hdr : ObjHdr) (fn : Nat) (fixed : List Nat),
      V.heap 0x40 = some (hdr, .closure fn (fixed.length + thdTs.length) fixed) ∧
      CallableOnN A thdSpecs .none [ReprTy.of Nat] V'.heap r (fun ys =>
        D (ReprTy.Args.append (ts₁ := [@ReprTy.of (PLift True) (LeanRepr.erased _),
          @ReprTy.of (PLift True) (LeanRepr.erased _)]) (⟨trivial⟩, ⟨trivial⟩, ()) ys) ∧
        ∃ vs W rdW F₀, CallEntry A .none [ReprTy.of Nat] V'.heap (fixed ++ [box 0, box 0]) ys vs W rdW F₀) ∧
      CallableOnN.Inheritable A thdSpecs .none [ReprTy.of Nat] V'.heap r fun ys =>
        D (ReprTy.Args.append (ts₁ := [@ReprTy.of (PLift True) (LeanRepr.erased _),
          @ReprTy.of (PLift True) (LeanRepr.erased _)]) (⟨trivial⟩, ⟨trivial⟩, ()) ys) ∧
        ∃ vs W rdW F₀, CallEntry A .none [ReprTy.of Nat] V'.heap (fixed ++ [box 0, box 0]) ys vs W rdW F₀ :=
  applyUnderN_callable (ts₁ := [@ReprTy.of (PLift True) (LeanRepr.erased _),
      @ReprTy.of (PLift True) (LeanRepr.erased _)]) (ts₂ := [ReprTy.of Nat])
    (g := thd') (xs := (⟨trivial⟩, ⟨trivial⟩, ())) hf hc ⟨trivial, trivial, trivial⟩
    (fun _ _ => ⟨box 0, [box 0], rfl, rfl, box 0, [], rfl, rfl, rfl⟩) (by simp) hentry hpk h

/-- `snd'`'s closure, allocator-backed with its extent. -/
def sndView : AllocView := ⟨sndClosure, [], [(0x40, 24)]⟩

/-- The closure `fix_args` builds from `sndClosure` and `lean_box(0)`. -/
def sndPartial : Obj := fixArgsObj 0x2000 2 [box 0]

/-- The owner's references: one to the closure at 0x40. -/
def sndExt : Nat → Nat := fun q => if q = 0x40 then 1 else 0

theorem sndExt_zero : ∀ q, q ∉ [0x40] → sndExt q = 0 := fun q hq => by
  simp only [List.mem_singleton] at hq; simp [sndExt, hq]

/-- `fix_args` has an actual return: from `snd'`'s exclusive closure and
an erased argument, a fresh closure at 0x100 holding `lean_box(0)`, the
old closure freed. -/
theorem snd_under (E : RuntimeEnv A) (hE : E.Fresh 0x100 32) (rd : ByteReader) :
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
  · show ObjAt A _ 0x100 sndPartial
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
example (hE : (RuntimeEnv.anyRoom A).Fresh 0x100 32) (rd : ByteReader) {n r : Nat} {V' : AllocView}
    {rd' : ByteReader} (hn : SmallNat n)
    (h : Apply1 sndSpecs (.anyRoom A) 0x100 (box n) ((sndView.addObj 0x100 sndPartial).freeObj 0x40)
      (writeBytes rd 0x100 sndPartial.encode) (.ok (r, V', rd'))) :
    r = box n := by
  have hf := @applyUnder_correct A .none (PLift True) Nat Nat (LeanRepr.erased _) _ _ sndSpecs (.anyRoom A) sndView _ rd _
    0x40 (box 0) 0x100 snd' ⟨trivial⟩ snd_isFun2 trivial (scalarArg_erased _)
    (by unfold box addrSpace; decide) (fun hdr _ _ _ h => by cases h; exact ⟨by decide, .inr (by simp)⟩)
    (snd_under _ hE rd)
  have := apply1_scalar_of_counts hf (nat_dom n (by
    have : digitCount n ≤ 1 := by
      simp only [digitCount]
      split
      · omega
      · have := Nat.log2_lt (n := n) (k := 63) (by omega) |>.mpr (by
          simp only [SmallNat, Layout.maxSmallNat] at hn; omega)
        omega
    simp only [Layout.bigMaxBytes]; omega)) (scalarArg_small hn) (fun hdr fn ar fixed ho => ?_)
    (fun _ _ _ => trivial) h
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
example (E : RuntimeEnv A) :
    ApplyOverPre A idSpecs (fun g _ _ => ApplyErasedPre g [box 3]) sndExt sndExt 0x40 [box 0, box 3]
      idView (readerOf idList) ∧
    ∃ V' rd', Apply idSpecs E 0x40 [box 0, box 3] idView (readerOf idList) (.ok (box 0, V', rd')) := by
  have hS : Support idView.heap [0x40] := RCChecks.support_ofList (l := [(0x40, _)]) (by decide)
  have hd := RCChecks.dropPre_of_B (ext := sndExt) (own := sndExt) (a := 0x40) hS sndExt_zero
    (by decide)
  have ho : idView.heap 0x40 = some (⟨1, 0, 0, Layout.tagClosure⟩, .closure 0x1000 1 []) := rfl
  refine ⟨⟨idView_wf, hd.1, fun a ha => ?_, fun a ha => ?_, hd, ?_, ⟨1, 0, 0, Layout.tagClosure⟩, 0x1000,
    1, [], idSpec, ho, by decide, by decide, by decide, rfl,
    fun n V₀ rd₀ _ => ⟨trivial, fun g V₂ rd₂ hp => ?_⟩⟩, ?_⟩
  · by_cases h : a = 0x40
    · subst h; decide
    · have h0 : a ≠ box 0 := fun e => ha (e ▸ box_isScalar 0)
      have h3 : a ≠ box 3 := fun e => ha (e ▸ box_isScalar 3)
      simp [sndExt, Ne.symm h, Ne.symm h0, Ne.symm h3]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> exact ⟨by decide, fun hn => absurd (box_isScalar _) hn⟩
  · intro c _ o ho' _
    simp only [idView, idClosure, LeanHeap.ofList, List.lookup] at ho'
    split at ho'
    · next he =>
      cases ho'
      have hc : c = 0x40 := by simpa using he
      subst hc
      exact ⟨show (0x40, Obj.extent (⟨1, 0, 0, Layout.tagClosure⟩, .closure 0x1000 1 [])) ∈
        idView.blocks by decide, by unfold Packable; decide⟩
    · cases ho'
  · obtain ⟨_, -, h1, -, -⟩ := hp
    simp only [List.nil_append, List.length_nil, Nat.sub_zero, List.take, List.cons.injEq,
      and_true] at h1
    subst h1
    exact ⟨box_isScalar 0, by decide, by simp, by decide, by simp [box_isScalar]; decide⟩
  · let V₀ := idView.retire 0x40 24
    let V₃ : AllocView := { V₀ with pending := V₀.pending.erase (0x40, 24) }
    refine ⟨V₃, readerOf idList, ⟨by simp, ?_⟩⟩
    rw [applyAux_closure ho (by decide)]
    have hcase : applyCase ([] : List Nat).length 1 [box 0, box 3].length = .over false := by decide
    rw [hcase]
    have hpost : idSpec.Post ([] ++ List.take (1 - ([] : List Nat).length) [box 0, box 3]) V₀ (readerOf idList)
        (.ok (box 0, V₀, (readerOf idList))) := ⟨⟨[], none⟩, rfl, rfl, rfl, rfl⟩
    refine ⟨idSpec, rfl, 24, V₀, (readerOf idList), ?_, trivial, .inr ⟨box 0, V₀, (readerOf idList), V₃, (readerOf idList), hpost, ?_, ?_⟩⟩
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
is free (`allocStrObs`), or its allocation fails for lack of storage,
which mimalloc may do in any state. Its bound is the block's 40 bytes. A
satisfiability witness for an allocating `IsFun`, not the contract of
compiled `fun () => ""`. -/
def emptyStrSpec : CodeSpec where
  Pre _ _ _ := True
  Exec args V rd obs
    | .ok (r, V', rd') => args = [box 0] ∧ V.FreshBlock (.anyRoom A) 33 r ∧ Packable r ∧ r + 33 ≤ A.top ∧
        V' = ({ V with pending := (r, 33) :: V.pending } : AllocView).publish r (strObj 1) ∧
        rd' = writeBytes rd r (strObj 1).encode ∧ obs = (allocStrObs V rd r).toI
    | .abort => obs = ⟨[], some (.ordinary (.outOfMemory 33))⟩
  bound _ _ := 40

def emptyStrSpecs : CodeSpecs := fun fn => if fn = 0x3000 then some emptyStrSpec else none

/-- An exclusive closure of that code, at 0x40. -/
def emptyStrClosure : LeanHeap :=
  LeanHeap.ofList [(0x40, (⟨1, 0, 0, Layout.tagClosure⟩, .closure 0x3000 1 []))]

/-- The out-of-memory end of the code: no allocation, an observed
`outOfMemory 33`. -/
theorem emptyStr_oom (args : List Nat) (V : AllocView) (rd : ByteReader) :
    CallPost (.anyRoom A) emptyStrSpec.globals emptyStrSpec.policy args V rd
      ⟨[], some (.outOfMemory 33)⟩ .abort :=
  ⟨⟨_, .refl _⟩, _, rfl, show 0 < 33 ∧ 33 ≤ oomMax A by decide⟩

/-- The code accepts its argument: every execution is a legal run asking
for 40 bytes, and every abort is a resource failure. -/
theorem emptyStr_accepts {V : AllocView} {rd : ByteReader} :
    emptyStrSpec.Legal (.anyRoom A) [box 0] V rd ∧ emptyStrSpec.Progress A [box 0] V rd := by
  refine ⟨fun obs out hx => ?_, ⟨⟨[], some (.ordinary (.outOfMemory 33))⟩, .abort, rfl⟩,
    fun obs hx => by subst hx; exact ⟨_, rfl, 33, rfl⟩,
    fun hroom => by
      rcases hroom with h | ⟨p, hu, hpk, hf⟩
      · cases h
      · obtain ⟨hpk', hu', hf'⟩ := AllocView.Room.start hu hpk hf (m := 33) (q := p) (by decide)
          (Nat.le_refl p) hf.2.2.1.2.1 (show p + 33 ≤ p + 40 by omega)
        exact ⟨_, p, _, _, rfl, hf', hpk', hu', rfl, rfl, rfl⟩⟩
  match out, hx with
  | .ok (r, V', rd'), ⟨_, hf, hpk, hu, h2, h3, h4⟩ =>
    subst h2 h3 h4
    exact ⟨(allocString_callPost (.anyRoom A) _ _ V rd hf hpk hu).sCallPost,
      Nat.le_of_eq ((CallObs.toI_demand _ _).trans (allocStrObs_demand _ _ _ _ rfl))⟩
  | .abort, hx => subst hx; exact ⟨(emptyStr_oom _ V rd).sCallPost, Nat.le_refl 40⟩

/-- `IsFun` holds for code that allocates its result (decision 26 b′;
the case #60's stopgap was for): the closure represents
`fun () => ""`. Its spec obeys the rules, and every abort is a resource
failure. -/
theorem emptyStr_isFun : IsFun (.anyRoom A) emptyStrSpecs .none emptyStrClosure 0x40 (fun (_ : Unit) => "") := by
  refine IsFun.fold ⟨by decide, ⟨1, 0, 0, Layout.tagClosure⟩, 0x3000, [], emptyStrSpec, fun _ => True, GlobalEnv.none_realizable, rfl, rfl,
    rfl, by simp, fun _ _ _ h => h, trivial, ⟨by simp, fun _ h => h, fun _ aw V rd _ _ hax _ _ _ _ => ?_⟩,
    realizable_ofList (by decide) (by decide) _ _, ?_⟩
  · have hax : aw = box 0 := hax
    subst hax
    exact ⟨trivial, emptyStr_accepts⟩
  intro _ aw V rd r V' rd' _ _ _ _ hpost
  obtain ⟨_, -, hf, -, -, rfl, -⟩ := hpost
  obtain ⟨-, -, ⟨h0, h8, hlt⟩, -⟩ := hf
  exact emptyString_repr V ⟨h0, h8, by have := A.top_le; (try simp only [addrSpace] at *); omega⟩

/-- Its executions return from an entry with a free gap of 40 bytes,
under the allocator premise (`CodeSpec.returns`). -/
example {V : AllocView} {rd : ByteReader} {obs : CallObs} {out : Outcome (Nat × AllocView × ByteReader)}
    (hx : emptyStrSpec.Exec [box 0] V rd obs.toI out)
    {M : AllocRel} (hA : AllocServes A (CallState.entry [box 0] V rd) emptyStrSpec.globals 40 M)
    (hF : obs.Follows (CallState.entry [box 0] V rd) M) (hroom : V.Room A 40) :
    ∃ r V' rd', out = .ok (r, V', rd') :=
  let ⟨r, V', rd', h, _⟩ := CodeSpec.returns emptyStr_accepts.1 emptyStr_accepts.2 hx hA hF hroom
  ⟨r, V', rd', h⟩

/-! ## A closure capturing a heap object -/

/-- A model-only spec of code with one fixed argument and a `Unit`
argument that returns the fixed argument, its reference passing to the
result: the code of `fun () => s` for a captured `s`. A satisfiability
witness for a heap capture, not the contract of compiled code. -/
def constSpec : CodeSpec where
  Pre _ _ _ := True
  Exec args V rd obs
    | .ok (r, V', rd') => obs = ⟨[], none⟩ ∧ args = [r, box 0] ∧ V' = V ∧ rd' = rd
    | .abort => False

def constSpecs : CodeSpecs := fun fn => if fn = 0x4000 then some constSpec else none

/-- An exclusive closure of that code at 0x80, capturing the exclusive
empty string at 0x40. -/
def constList : List (Nat × Obj) :=
  [(0x40, strObj 1), (0x80, (⟨1, 0, 0, Layout.tagClosure⟩, .closure 0x4000 2 [0x40]))]

def constHeap : LeanHeap := LeanHeap.ofList constList

/-- The closure and its capture are realizable (decision 46 d): the heap
itself. -/
theorem const_realizable : ClosureRealizable A constHeap 0x80 [0x40] :=
  realizable_ofList (by decide) (by decide) _ _

/-- The capture invariant: the capture represents `""`. -/
def constCap : LeanHeap → Prop := fun H => LeanRepr.boxed H "" 0x40

/-- Returning a fixed argument, followed by a tagged scalar, obeys the
rules with no operation: the fixed argument's reference is the
result's. -/
theorem returnFixed_callPost (E : RuntimeEnv A) (G : Nat → Prop) (P : CallPolicy) {c s : Nat}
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
  exact ⟨hc, rfl, _, .refl _, rfl, rfl, e, rfl, rfl⟩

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

theorem constView_wf : constView.WF A (readerOf constList) := by
  refine ⟨encodes_readerOf (by decide) (by decide), List.nodup_nil, (fun _ h => nomatch h), by decide,
    fun b hb => ?_, HeapListOK.readerOf_within (by decide)⟩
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
theorem const_entry : EntryOK A ⟨fun _ => 0, []⟩ (fun _ => False) [0x80, box 0] constView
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

/-- `IsFun` holds for a closure capturing a heap object: the closure
represents `fun () => ""`, its code reading the string it captures,
under the invariant that the capture represents `""`, which is local to
the capture (`String`'s representation is) and holds now. -/
theorem const_isFun : IsFun (.anyRoom A) constSpecs .none constHeap 0x80 (fun (_ : Unit) => "") := by
  refine IsFun.fold ⟨by decide, ⟨1, 0, 0, Layout.tagClosure⟩, 0x4000, [0x40], constSpec, constCap,
    ⟨_, _, _, _, const_entry, trivial, fun _ _ => rfl⟩, rfl, rfl, rfl,
    by simp, fun H H' hsh hc => LeanRepr.Local.frame (fun a ha => hsh a ⟨0x40, by simp, ha⟩) hc,
    ⟨by decide, ⟨1, 0, 0, Layout.tagString⟩, 1, rfl, rfl⟩, ⟨by simp [addrSpace], fun _ h => h,
      fun _ aw V rd _ _ hax hw _ _ _ => ?_⟩, const_realizable, ?_⟩
  · have hax : aw = box 0 := hax
    subst hax
    have hc : 0x40 < addrSpace := hw 0x40 (by simp)
    refine ⟨trivial, fun obs out hpost => ?_, ⟨⟨[], none⟩, .ok (0x40, V, rd), rfl, rfl, rfl, rfl⟩,
      fun _ h => False.elim h, fun _ => ⟨⟨[], none⟩, 0x40, V, rd, rfl, rfl, rfl, rfl⟩⟩
    match out, hpost with
    | .ok (r, _, _), ⟨h0, h1, rfl, rfl⟩ =>
      have hr : r = 0x40 := by
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at h1; exact h1.1.symm
      subst hr h0
      exact ⟨(returnFixed_callPost _ _ _ (box_isScalar 0) hc V rd).sCallPost, Nat.le_refl 0⟩
  intro _ aw V rd r V' rd' _ _ hcap _ hpost
  obtain ⟨_, -, h1, rfl, -⟩ := hpost
  have hr : r = 0x40 := by
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at h1; exact h1.1.symm
  subst hr; exact hcap

/-! ## The call entry, derived (decision 46 d) -/

/-- `lean_apply_1` of the closure capturing a string, from the caller's
entry state, at its count of 1: the release frees the closure and
passes the string's reference to the code, and `apply1_callPost_events`
derives the code's entry state (nothing about the release is assumed),
so the return is a legal run, whose summary says the result is live,
and it represents `""`. -/
example {r : Nat} {V' : AllocView} {rd' : ByteReader}
    (h : Apply1 constSpecs (.anyRoom A) 0x80 (box 0) constView (readerOf constList) (.ok (r, V', rd'))) :
    LeanRepr.boxed V'.heap "" r ∧ V'.heap.Live r := by
  obtain ⟨V₁, rd₁, hdr, fn, fixed, spec, obs, -, -, -, -, hE, hobs, hr⟩ :=
    apply1_callPost_events (x := ()) const_isFun trivial rfl (by decide) const_entry trivial h
  exact ⟨hr, ((hobs.summary hE).2.2.1 hr.1.not_isScalar).1⟩

/-! ## A closure whose code reads a global -/

/-- The state after a getter's explicit `retain` of the global at 0x40,
by 1 (`lean_inc`: a tracked count one more, a persistent one
unchanged). A getter whose compiled code elides the retain of a
persistent global would need that persistence as a premise, which an
environment's invariant, reading only shapes, cannot state; this one
retains whatever the count. -/
def getterView (V : AllocView) (o : Obj) : AllocView :=
  { V with heap := V.heap.setRc 0x40 (incRefN o.1.rc 1) }

/-- The code of a getter of the global at 0x40 (a declared global,
`globals`): it ignores its `Unit` argument and returns the global,
retained explicitly. -/
def getterSpec : CodeSpec where
  Pre _ _ _ := True
  Exec args V rd obs
    | .ok (r, V', rd') => args = [box 0] ∧ r = 0x40 ∧ ∃ o, V.heap 0x40 = some o ∧
        V' = getterView V o ∧ rd' = writeBytes rd 0x40 (rcBytes (incRefN o.1.rc 1)) ∧
        obs = CallObs.toI ⟨[⟨V', rd', fun q => argRefs args q + if q = 0x40 then 1 else 0, [], []⟩], none⟩
    | .abort => False
  globals := (· = 0x40)

def getterSpecs : CodeSpecs := fun fn => if fn = 0x6000 then some getterSpec else none

/-- The caller's globals: the string at 0x40, which represents `""`. -/
def getterEnv : GlobalEnv where
  roots := (· = 0x40)
  inv H := LeanRepr.boxed H "" 0x40
  inv_local _ _ hsh h := LeanRepr.Local.frame (fun a ha => hsh a (ha.mono_roots fun _ hq => hq.1)) h

/-- Every execution of the getter is a legal run asking for nothing: one
`retain` of a declared global. -/
theorem getter_legal (V : AllocView) (rd : ByteReader) : getterSpec.Legal (.anyRoom A) [box 0] V rd := by
  intro obs out hx
  cases out with
  | abort => exact hx.elim
  | ok res =>
    obtain ⟨r, V', rd'⟩ := res
    obtain ⟨-, rfl, o, ho, rfl, rfl, rfl⟩ := hx
    have h0 : argRefs [box 0] = fun _ => 0 := by
      funext q; simp only [argRefs]; split
      · rfl
      · next h => exact List.count_eq_zero.mpr fun hm => h ((List.mem_singleton.mp hm) ▸ box_isScalar 0)
    refine ⟨CallPost.sCallPost ⟨by unfold addrSpace; decide, rfl, _,
      .step (.retain (a := 0x40) (n := 1) (.root (.inr rfl)) (by unfold addrSpace; decide)
        ⟨o, ho, rfl, fun x hx => writeBytes_writesOnly rd 0x40 _ x (by simpa [rcBytes] using hx),
          writeBytes_bytesAt _ _ _⟩) (.refl _), rfl, rfl, ?_, rfl, rfl⟩, ?_⟩
    · funext q
      simp only [h0, resultRefs]
      by_cases hq : q = 0x40
      · subst hq; simp [IsScalar]
      · simp [hq]
    · simp [CallObs.toI_demand, CallObs.demand, CallObs.requests, CallState.grants, CallState.grant,
        CallState.entry]

/-- The getter's table is observed as operations alone: its execution's
observation is one of operations (`CallObs.toI`). -/
theorem getterSpecs_opsOnly : CodeSpecs.OpsOnly getterSpecs := by
  intro fn spec h args V rd io out hx
  simp only [getterSpecs] at h
  split at h
  · cases h
    cases out with
    | abort => exact hx.elim
    | ok res =>
      obtain ⟨r, V', rd'⟩ := res
      obtain ⟨-, -, o, -, -, -, rfl⟩ := hx
      exact ⟨_, rfl⟩
  · cases h

/-- The getter's closure (no captures) at 0x80, beside the persistent
global it reads. -/
def getterList : List (Nat × Obj) :=
  [(0x40, strObj 0), (0x80, (⟨1, 0, 0, Layout.tagClosure⟩, .closure 0x6000 1 []))]

/-- The getter's closure and its global as a caller's view. -/
def getterVw : AllocView := ⟨.ofList getterList, [], [(0x40, 33), (0x80, 24)]⟩

theorem getterVw_heap {c : Nat} {o : Obj} (h : getterVw.heap c = some o) :
    (c = 0x40 ∧ o = strObj 0) ∨
      (c = 0x80 ∧ o = (⟨1, 0, 0, Layout.tagClosure⟩, .closure 0x6000 1 [])) := by
  simp only [getterVw, getterList, LeanHeap.ofList, List.lookup] at h
  split at h
  · next he => cases h; exact .inl ⟨by simpa using he, rfl⟩
  · split at h
    · next he => cases h; exact .inr ⟨by simpa using he, rfl⟩
    · cases h

theorem getterVw_wf : getterVw.WF A (readerOf getterList) := by
  have hok : HeapListOK A getterList := by decide
  refine ⟨encodes_readerOf (by decide) hok, List.nodup_nil, (fun _ h => nomatch h), by decide,
    fun b hb => ?_, hok.readerOf_within⟩
  simp only [getterVw, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · refine ⟨⟨_, rfl, by decide⟩, fun c oc hc hne => ?_, (fun _ h => nomatch h), by decide⟩
    rcases getterVw_heap hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd rfl hne
    · decide
  · refine ⟨⟨_, rfl, by decide⟩, fun c oc hc hne => ?_, (fun _ h => nomatch h), by decide⟩
    rcases getterVw_heap hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · decide
    · exact absurd rfl hne

/-- The caller's entry state on the closure and `lean_box(0)`, with the
global's variable holding a reference from outside. -/
theorem getter_entry : EntryOK A ⟨fun q => if q = 0x40 then 1 else 0, []⟩ getterEnv.roots
    [0x80, box 0] getterVw (readerOf getterList) :=
  entryOK_of getterVw_wf
    (RCChecks.rcSoundMT_of_B (RCChecks.support_ofList (l := getterList) (by decide)) (by decide))
    (fun a ha hs => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · simp [getterVw, getterList, LeanHeap.Live, LeanHeap.ofList]
      · exact absurd (box_isScalar 0) hs)
    (fun q hq => by
      by_cases h : q = 0x40
      · subst h; simp [getterVw, getterList, LeanHeap.Live, LeanHeap.ofList]
      · simp [h] at hq)
    (fun g hg => by subst hg; decide) (fun _ h => nomatch h)
    (fun c _ o ho _ => by
      rcases getterVw_heap ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨show (0x40, (strObj 0).extent) ∈ getterVw.blocks by decide, by unfold Packable; decide⟩
      · exact ⟨show (0x80, Obj.extent (⟨1, 0, 0, Layout.tagClosure⟩, .closure 0x6000 1 [])) ∈
          getterVw.blocks by decide, by unfold Packable; decide⟩)

/-- **`IsFun` of code that reads a global**: the closure represents
`fun () => ""` under the caller's globals `getterEnv`, which declare the
string at 0x40 and say it represents `""`; the code's spec reads that
global (`globals`), which the environment covers, and its result is
`""` because the environment's invariant says so (`Computes1`). -/
theorem getter_isFun : IsFun (.anyRoom A) getterSpecs getterEnv (.ofList getterList) 0x80 (fun (_ : Unit) => "") := by
  refine IsFun.fold ⟨by decide, ⟨1, 0, 0, Layout.tagClosure⟩, 0x6000, [], getterSpec, fun _ => True,
    ⟨_, _, _, _, getter_entry, show LeanRepr.boxed getterVw.heap "" 0x40 by decide,
      fun _ ⟨_, hc, _⟩ => nomatch hc⟩, rfl, rfl,
    rfl, by simp, fun _ _ _ h => h, trivial,
    ⟨by simp, fun _ h => h, fun _ aw V rd _ _ hax _ _ hΓ _ => ?_⟩,
    realizable_ofList (by decide) (by decide) _ _, ?_⟩
  · have hax : aw = box 0 := hax
    subst hax
    obtain ⟨-, hdr, n, ho, -⟩ := id hΓ
    have hex : ∀ V rd, (V.heap 0x40).isSome → ∃ obs r V' rd',
        getterSpec.Exec ([] ++ [box 0]) V rd obs (.ok (r, V', rd')) := fun V rd hs => by
      obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp hs
      exact ⟨_, _, _, _, rfl, rfl, o, ho, rfl, rfl, rfl⟩
    have hs : (V.heap 0x40).isSome := by simp [ho]
    refine ⟨trivial, getter_legal V rd, ?_, fun _ h => False.elim h, fun _ => hex V rd hs⟩
    obtain ⟨obs, r, V', rd', h⟩ := hex V rd hs
    exact ⟨obs, _, h⟩
  intro _ aw V rd r V' rd' _ _ _ hΓ hpost
  obtain ⟨_, -, rfl, o, -, rfl, -⟩ := hpost
  exact LeanRepr.Local.frame (fun a _ => setRc_sameShape V.heap 0x40 _ a) hΓ

/-- But not under a caller with no globals: a code's declared globals
must be among its caller's (`Accepts1`), so a spec cannot narrow its
entry states by declaring a global the caller does not have. -/
theorem getter_not_isFun_none (g : Unit → String) :
    ¬ IsFun (.anyRoom A) getterSpecs .none (.ofList getterList) 0x80 g := by
  intro h
  obtain ⟨-, hdr, fn, fixed, spec, Cap, -, ho, -, hs, -, -, -, hacc, -⟩ := h.unfold
  have ho' : LeanHeap.ofList getterList 0x80 =
      some (⟨1, 0, 0, Layout.tagClosure⟩, .closure 0x6000 1 []) := by decide
  rw [ho'] at ho
  simp only [Option.some.injEq, Prod.mk.injEq, ObjBody.closure.injEq] at ho
  obtain ⟨-, rfl, -, -⟩ := ho
  have hsp : spec = getterSpec := by
    simp only [getterSpecs] at hs
    split at hs
    · cases hs; rfl
    · cases hs
  subst hsp
  exact hacc.2.1 0x40 rfl

/-- So `lean_apply_1` of the getter's closure, from the caller's entry
state with its globals and their invariant, returns a legal run's
result, live, representing `""` (`apply1_callPost`: the getter's table is
observed as operations alone, `getterSpecs_opsOnly`). -/
example {r : Nat} {V' : AllocView} {rd' : ByteReader}
    (h : Apply1 getterSpecs (.anyRoom A) 0x80 (box 0) getterVw (readerOf getterList) (.ok (r, V', rd'))) :
    LeanRepr.boxed V'.heap "" r ∧ V'.heap.Live r := by
  obtain ⟨V₁, rd₁, hdr, fn, fixed, spec, obs, -, -, -, -, hE, hobs, hr⟩ :=
    apply1_callPost (x := ()) getter_isFun trivial rfl (by decide) getter_entry
      (show LeanRepr.boxed getterVw.heap "" 0x40 by decide) h getterSpecs_opsOnly
  exact ⟨hr, ((hobs.summary hE).2.2.1 hr.1.not_isScalar).1⟩

/-! ## Closures a binding can call (decision 46 d) -/

/-- The captured-string closure is callable on its `Unit` argument: the
code's bound is 0, and a compatible entry is the one its release reaches
from the caller's entry state on the closure and `lean_box(0)`
(`const_entry`, `ReleaseClosure.callEntry`): the release frees the
exclusive closure, which leaves the code's entry with the string alone.
-/
theorem const_callable : CallableOn A constSpecs .none constHeap 0x80 (fun _ : Unit => True) := by
  refine ⟨⟨1, 0, 0, Layout.tagClosure⟩, 0x4000, [0x40], constSpec, rfl, rfl, ?_⟩
  rintro ⟨⟨⟩, ⟨⟩⟩ - -
  have hrel : ReleaseClosure 0x80 constView (readerOf constList) (constView.freeObj 0x80)
      (readerOf constList) := by
    refine ⟨⟨1, 0, 0, Layout.tagClosure⟩, 0x4000, 2, [0x40], rfl, ?_⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    exact ⟨_, 32, rfl, by decide, rfl, fun _ _ => rfl⟩
  exact ⟨0, fun _ _ _ _ _ => Nat.le_refl 0, ⟨[box 0], _, _, _,
      ReleaseClosure.callEntry (V := constView) (by decide) rfl (fun _ _ => rfl) const_entry trivial
        (by decide) (fun _ _ => ⟨box 0, [], rfl, rfl, rfl⟩) hrel, .inl rfl⟩⟩

/-- `snd'`'s closure as a caller's view. -/
def sndList : List (Nat × Obj) := [(0x40, (⟨1, 0, 0, Layout.tagClosure⟩, .closure 0x2000 2 []))]

theorem sndView_wf : sndView.WF A (readerOf sndList) := by
  refine ⟨encodes_readerOf (by decide) (by decide), List.nodup_nil, (fun _ h => nomatch h), by decide,
    fun b hb => ?_, HeapListOK.readerOf_within (by decide)⟩
  simp only [sndView, List.mem_singleton] at hb; subst hb
  refine ⟨⟨_, rfl, by decide⟩, fun c oc hc hne => ?_, (fun _ h => nomatch h), by decide⟩
  simp only [sndView, sndClosure, LeanHeap.ofList, List.lookup] at hc
  split at hc
  · simp_all
  · cases hc

/-- A caller holding `snd'`'s closure, passing two tagged scalars: an
entry state of a call on the three. -/
theorem snd_entry (n : Nat) :
    EntryOK A ⟨fun _ => 0, []⟩ (fun _ => False) [0x40, box 0, box n] sndView (readerOf sndList) := by
  refine EntryOK.of_argRefs (args := [0x40]) (argRefs_congr fun q hq => ?_) ?_
  · have h0 : q ≠ box 0 := fun e => hq (e ▸ box_isScalar 0)
    have hn : q ≠ box n := fun e => hq (e ▸ box_isScalar n)
    simp [List.count_cons, Ne.symm h0, Ne.symm hn]
  exact entryOK_of sndView_wf
    (RCChecks.rcSoundMT_of_B (RCChecks.support_ofList (l := sndList) (by decide)) (by decide))
    (fun a ha _ => by
      simp only [List.mem_singleton] at ha; subst ha
      simp [sndView, sndClosure, LeanHeap.Live, LeanHeap.ofList])
    (fun _ h => by simp at h) (fun _ h => h.elim) (fun _ h => nomatch h)
    (fun c _ o ho _ => by
      simp only [sndView, sndClosure, LeanHeap.ofList, List.lookup] at ho
      split at ho
      · next he =>
        cases ho
        have hc : c = 0x40 := by simpa using he
        subst hc
        exact ⟨show (0x40, Obj.extent (⟨1, 0, 0, Layout.tagClosure⟩, .closure 0x2000 2 [])) ∈
          sndView.blocks by decide, by unfold Packable; decide⟩
      · cases ho)

/-- `lean_apply_1(f, lean_box(0))` on `snd'`'s closure is in the domain
of an under-application. -/
example : ApplyUnderPre A sndExt sndExt 0x40 [box 0] sndView (readerOf sndList) := by
  have hS : Support sndView.heap [0x40] := RCChecks.support_ofList (l := [(0x40, _)]) (by decide)
  have hd := RCChecks.dropPre_of_B (ext := sndExt) (own := sndExt) (a := 0x40) hS sndExt_zero
    (by decide)
  refine ⟨by simp, sndView_wf, hd.1, fun a ha => ?_, fun a ha => ?_, hd, ?_, ⟨1, 0, 0, Layout.tagClosure⟩,
    0x2000, 2, [], rfl, by decide, by decide⟩
  · by_cases h : a = 0x40
    · subst h; decide
    · have : a ≠ box 0 := fun e => ha (e ▸ box_isScalar 0)
      simp [Ne.symm h, Ne.symm this]
  · simp only [List.mem_singleton] at ha; subst ha
    exact ⟨by decide, fun hn => absurd (box_isScalar 0) hn⟩
  · intro c _ o ho _
    simp only [sndView, sndClosure, LeanHeap.ofList, List.lookup] at ho
    split at ho
    · next he =>
      cases ho
      have hc : c = 0x40 := by simpa using he
      subst hc
      exact ⟨show (0x40, Obj.extent (⟨1, 0, 0, Layout.tagClosure⟩, .closure 0x2000 2 [])) ∈
        sndView.blocks by decide, by unfold Packable; decide⟩
    · cases ho

/-- The erased-first-argument closure is callable on small `Nat`s: both
arguments are tagged scalars; the compatible entry is the one the
release of the exclusive closure reaches from the caller's entry state
on it and them. -/
theorem snd_callable2 :
    @CallableOn2 A (PLift True) Nat (LeanRepr.erased _) _ sndSpecs .none sndClosure 0x40
      (fun _ n => SmallNat n) := by
  refine ⟨⟨1, 0, 0, Layout.tagClosure⟩, 0x2000, [], sndSpec, rfl, rfl, ?_⟩
  rintro ⟨_, n, ⟨⟩⟩ - hn
  have hrel : ReleaseClosure 0x40 sndView (readerOf sndList) (sndView.freeObj 0x40)
      (readerOf sndList) := by
    refine ⟨⟨1, 0, 0, Layout.tagClosure⟩, 0x2000, 2, [], rfl, ?_⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    exact ⟨_, 24, rfl, by decide, rfl, fun _ _ => rfl⟩
  refine ⟨0, fun _ _ _ _ _ => Nat.le_refl 0, ⟨[box 0, box n], _, _, _,
      ReleaseClosure.callEntry (by decide) rfl ?_ (snd_entry n) trivial
        (fun w hw => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
                        rcases hw with rfl | rfl <;> exact box_lt _)
        (fun _ _ => ⟨box 0, [box n], rfl, rfl, box n, [], rfl, (IsNat.small hn).mpr rfl, rfl⟩) hrel,
      .inl rfl⟩⟩
  rintro a ⟨c, hc, -⟩; simp at hc

/-! ### A closure its release leaves in the only gap (decision 45) -/

/-- A model-only spec of code of a `Unit` argument whose resource bound
is every byte of the packable range a block can have, `2 ^ 48 - 8`; its
executions do not matter here. The regression is pinned to a profile at
least 48 bits wide (`userMax = 2 ^ 48` today): on a narrower one, such
as four-level x86-64's, no view has room for that bound at all. -/
def wideSpec : CodeSpec where
  Pre _ _ _ := True
  Exec _ _ _ _ _ := False
  bound _ _ := 2 ^ 48 - 8

def wideSpecs : CodeSpecs := fun fn => if fn = 0x6000 then some wideSpec else none

/-- A persistent closure of that code with no captures, at 0x40. -/
def wideClosure : Obj := (⟨0, 0, 0, Layout.tagClosure⟩, .closure 0x6000 1 [])

def wideHeap : LeanHeap := .ofList [(0x40, wideClosure)]

/-- The empty view. -/
def wideEntryView : AllocView := ⟨.ofList [], [], []⟩

/-- A callee entry that leaves the closure out (the empty view, with
`lean_box(0)`, a compatible frame) has room for the whole bound: the
gap from 8 to `2 ^ 48`. -/
theorem wide_room_without_closure : wideEntryView.Room A (2 ^ 48 - 8) := by
  refine .inr ⟨8, by decide, fun q _ h => show q < 2 ^ 48 by omega, by decide, by decide,
    by decide, fun a o h => by simp [wideEntryView, LeanHeap.ofList] at h, (fun _ h => nomatch h),
    (fun _ h => nomatch h)⟩

/-- The empty view's entry state on `lean_box(0)` alone. -/
theorem wide_entry : EntryOK A ⟨fun _ => 0, []⟩ (fun _ => False) [box 0] wideEntryView
    (readerOf ([] : List (Nat × Obj))) := by
  refine EntryOK.of_argRefs (args := []) (argRefs_congr fun q hq => ?_) ?_
  · have h0 : q ≠ box 0 := fun e => hq (e ▸ box_isScalar 0)
    simp [Ne.symm h0]
  exact entryOK_of ⟨encodes_readerOf (l := []) (by decide) (by decide), List.nodup_nil,
      (fun _ h => nomatch h), List.nodup_nil, (fun _ h => nomatch h),
      HeapListOK.readerOf_within (l := []) (by decide)⟩
    (RCChecks.rcSoundMT_of_B (RCChecks.support_ofList (l := []) (by decide)) (by decide))
    (fun _ h => nomatch h) (fun _ h => by simp at h) (fun _ h => h.elim) (fun _ h => nomatch h)
    (fun c hc => by
      exfalso
      induction hc with
      | root h => simp [argRefs] at h
      | edge _ _ _ ih => exact ih)

/-- That entry is a compatible entry of the closure's code on `()`. -/
theorem wide_callEntry : CallEntry A .none [ReprTy.of Unit] wideHeap [] ((), ()) [box 0] wideEntryView
    (readerOf ([] : List (Nat × Obj))) ⟨fun _ => 0, []⟩ := by
  refine ⟨wide_entry, trivial, ?_, ?_, ?_⟩
  · intro c hc
    simp only [List.nil_append, List.mem_singleton] at hc
    subst hc; exact box_lt _
  · rintro _ ⟨_, hc, _⟩; simp at hc
  · exact ⟨box 0, [], rfl, rfl, rfl⟩

/-- **Callability is judged at the code's entry** (decision 46 d): the
persistent closure with the whole-range bound is `CallableOn` its `Unit`
argument, as a compatible entry (the empty view, which the closure is
not in) has room for the bound. Before this, `CallableOn` judged room
where a release of the closure leads, and this closure was not
callable; that room is a return promise's now
(`persistent_gap_no_room`). -/
theorem persistent_gap_callable : CallableOn A wideSpecs .none wideHeap 0x40 (fun _ : Unit => True) := by
  refine ⟨⟨0, 0, 0, Layout.tagClosure⟩, 0x6000, [], wideSpec, by decide, rfl, ?_⟩
  rintro ⟨⟨⟩, ⟨⟩⟩ - -
  exact ⟨2 ^ 48 - 8, fun _ _ _ _ _ => Nat.le_refl _, _, _, _, _, wide_callEntry, wide_room_without_closure⟩

/-- **The persistent closure in the only gap** (decision 45): every
release of the persistent closure leaves it at 0x40 (`DecRef` of a
persistent object changes nothing), and the only gap of `2 ^ 48 - 8`
bytes with packable starts is `[8, 2 ^ 48)`, which holds it. So no
binding admitting a caller state with the closure has room for the
bound after its release (`RoomAfter` through `ReleaseBound`), and a
return promise for the application cannot be made: room for a
particular call is judged where the call reaches. -/
theorem persistent_gap_no_room {P : AllocView → ByteReader → Prop} {V V₁ : AllocView} {rd rd₁ : ByteReader}
    (hP : P V rd) (hV : V.heap 0x40 = some wideClosure) (hrel : ReleaseClosure 0x40 V rd V₁ rd₁) :
    ¬ RoomAfter A P (ReleaseBound wideSpecs 0x40 [box 0]) := by
  intro hroom
  have hroom : V₁.Room A (2 ^ 48 - 8) := hroom V rd V₁ rd₁ _ hP ⟨_, 0x6000, [], wideSpec, hV, rfl, hrel, rfl⟩
  -- the release leaves the persistent closure in place
  have h1 : V₁.heap 0x40 ≠ none := by
    obtain ⟨hdr', fn', ar', fixed', ho₁, hr⟩ := hrel
    rw [hV] at ho₁
    simp only [wideClosure, Option.some.injEq, Prod.mk.injEq, ObjBody.closure.injEq] at ho₁
    obtain ⟨rfl, rfl, rfl, rfl⟩ := ho₁
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide))] at hr
    obtain ⟨V₂, rd₂, ⟨rfl, -⟩, hdec⟩ := hr
    have ho₂ : ({ V with heap := fun c => (V.heap c).map fun o =>
        ({ o.1 with rc := incIter o.1.rc ((ObjBody.closure 0x6000 1 []).refs.count c) }, o.2) } :
        AllocView).heap 0x40 = some wideClosure := by
      simp [hV, wideClosure, ObjBody.refs, ObjBody.fields, incIter]
    obtain ⟨rfl, -⟩ := DecRef.persistent ho₂ rfl hdec
    simp [hV]
  obtain ⟨o, ho₁⟩ := Option.ne_none_iff_exists'.mp h1
  rcases hroom with h | ⟨p, -, hpk, -, -, ⟨hp0, hp8, -⟩, hap, -, -⟩
  · exact absurd h (by decide)
  · have hlast : p + (2 ^ 48 - 8) - 1 < 2 ^ 48 := hpk _ (by omega) (by omega)
    have := hap 0x40 o ho₁
    omega

/-! ## Captures that leave no room for an argument (decision 46 d) -/

/-- `""` is in `String`'s domain: the empty string at 0x40 represents it. -/
theorem empty_dom : LeanRepr.Dom "" :=
  ⟨trivial, .ofList [(0x40, strObj 1)], readerOf [(0x40, strObj 1)], 0x40,
    encodes_readerOf (by simp) (by decide), by decide, ⟨1, 0, 0, Layout.tagString⟩, 1, by decide, rfl⟩

/-- A spec with no outcome at all. -/
def emptySpec : CodeSpec where
  Pre _ _ _ := True
  Exec _ _ _ _ _ := False

def emptySpecs : CodeSpecs := fun fn => if fn = 0x5000 then some emptySpec else none

/-- A persistent byte array at 8 that fills the profile's coordinates up
to their last 32 bytes. -/
def bigCap : Obj := (⟨0, 0, 1, Layout.tagScalarArray⟩, .sarray (2 ^ 48 - 64) [])

/-- A persistent closure of `emptySpec`'s code in those last 32 bytes,
capturing the byte array. -/
def bigClosure : Obj := (⟨0, 0, 0, Layout.tagClosure⟩, .closure 0x5000 2 [8])

def bigAddr : Nat := 2 ^ 48 - 32

def bigList : List (Nat × Obj) := [(8, bigCap), (bigAddr, bigClosure)]

/-- No consistent view with the capture's shape holds a `String`: the
capture covers every address a string's 33 bytes could start at. -/
theorem big_no_string {V : AllocView} {rd : ByteReader} (hV : V.WF A rd)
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
  have hext : Obj.extent (hd8, bigCap.2) = 2 ^ 48 - 40 := by
    have hoth : hd8.other = 1 := hoth
    simp [Obj.extent, ObjHdr.elemSize, hoth, bigCap, Layout.sarrayDataOff, Layout.linearMarkMask]
  rw [hext] at hdis
  obtain ⟨h0, h8', -⟩ := hw
  have htop : A.top = 2 ^ 48 := rfl
  simp only [Obj.extent, Layout.stringDataOff] at hdis hend
  omega

/-- A caller holding nothing, beside the persistent capture and closure:
an entry state of a call on no arguments, at which the capture has its
shape. -/
theorem big_entry : EntryOK A ⟨fun _ => 0, []⟩ (fun _ => False) [] ⟨.ofList bigList, [], []⟩
    (readerOf bigList) :=
  entryOK_of ⟨encodes_readerOf (by decide) (by decide), List.nodup_nil, (fun _ h => nomatch h),
      List.nodup_nil, (fun _ h => nomatch h), HeapListOK.readerOf_within (by decide)⟩
    (RCChecks.rcSoundMT_of_B (RCChecks.support_ofList (l := bigList) (by decide)) (by decide))
    (fun _ h => nomatch h) (fun _ h => by simp at h) (fun _ h => h.elim) (fun _ h => nomatch h)
    (fun c hc => by
      exfalso
      induction hc with
      | root h => simp [argRefs] at h
      | edge _ _ _ ih => exact ih)

/-- The closure is an `IsFun` of every `String → String`, with a code
that has no outcome: its captures are realizable alone, and its capture
invariant (the capture's shape) admits no entry state with a `String`
argument, so `Accepts1` and `Computes1` hold vacuously. This is the
case decision 46 c's realizability of the captures alone let through
with `Accepts1` vacuous; decision 46 d leaves `IsFun` shape-local and
puts the obligation on the binding (`CallableOn`, below). -/
theorem big_isFun (g : String → String) : IsFun (.anyRoom A) emptySpecs .none (.ofList bigList) bigAddr g := by
  refine IsFun.fold ⟨by decide, ⟨0, 0, 0, Layout.tagClosure⟩, 0x5000, [8], emptySpec,
    fun H => ∀ a, (∃ c ∈ [8], Footprint (.ofList bigList) c a) → SameShape (.ofList bigList) H a,
    ⟨_, _, _, _, big_entry, trivial, fun _ _ => rfl⟩, by decide, rfl, rfl, by decide, CapturesLocal.shapes _ _, fun _ _ => rfl,
    ⟨by decide, fun _ h => h, fun x aw V rd F _ hax _ hcap _ hentry => ?_⟩,
    realizable_ofList (by decide) (by decide) _ _, fun _ _ _ _ _ _ _ _ _ _ _ ⟨_, h⟩ => False.elim h⟩
  exact (big_no_string hentry.wf (hcap 8 ⟨8, by simp, Footprint.root (by decide)⟩) hax).elim

/-- But a binding cannot promise to call it on a `String`: there is no
compatible entry for any (`CallableOn` fails), as one keeps the
capture's shape. -/
theorem big_not_callable : ¬ CallableOn A emptySpecs .none (.ofList bigList) bigAddr (fun _ : String => True) := by
  rintro ⟨hdr, fn, fixed, spec, ho, -, hent⟩
  obtain ⟨-, -, ws, V, rd, F, ⟨hE, -, -, hsh, aw, -, -, hax, -⟩, -⟩ := hent ("", ()) ⟨empty_dom, trivial⟩ trivial
  have ho' : LeanHeap.ofList bigList bigAddr = some bigClosure := by decide
  rw [ho'] at ho
  simp only [bigClosure, Option.some.injEq, Prod.mk.injEq, ObjBody.closure.injEq] at ho
  obtain ⟨-, -, -, rfl⟩ := ho
  exact big_no_string hE.wf (hsh 8 ⟨8, by simp, Footprint.root (by decide)⟩) hax

/-- And in general a code with no outcome is not callable on any
argument: at a binding, `Accepts1` is not vacuous
(`IsFun.accepts_of_callable`). -/
theorem emptySpec_not_callable {H : LeanHeap} {w : Nat} {g : String → String}
    (hf : IsFun (.anyRoom A) emptySpecs .none H w g) : ¬ CallableOn A emptySpecs .none H w (fun _ : String => True) := by
  intro hc
  obtain ⟨_, fn, _, spec, _, _, _, _, hs, _, _, _, hprog⟩ :=
    hf.accepts_of_callable hc (x := "") empty_dom trivial
  obtain ⟨obs, out, hpost⟩ := hprog.1.1
  have hsp : spec = emptySpec := by
    simp only [emptySpecs] at hs
    split at hs
    · cases hs; rfl
    · cases hs
  subst hsp
  exact hpost

/-! ### Inheritable callability (decision 46 d) -/

/-- A scalar argument reaches nothing. -/
theorem footprint_box_zero {H : LeanHeap} {a : Nat} (h : Footprint H (box 0) a) : False := by
  induction h with
  | root h => exact h.2 (h.1 ▸ box_isScalar 0)
  | edge _ _ _ ih => exact ih

/-- A persistent closure of the whole-range code missing two `Unit`
arguments. -/
def wide2Heap : LeanHeap := .ofList [(0x40, (⟨0, 0, 0, Layout.tagClosure⟩, .closure 0x6000 2 []))]

/-- The empty view's entry state on two `lean_box(0)`s. -/
theorem wide2_entry : EntryOK A ⟨fun _ => 0, []⟩ (fun _ => False) [box 0, box 0] wideEntryView
    (readerOf ([] : List (Nat × Obj))) := by
  refine EntryOK.of_argRefs (args := [box 0]) (argRefs_congr fun q hq => ?_) wide_entry
  have h0 : q ≠ box 0 := fun e => hq (e ▸ box_isScalar 0)
  simp [Ne.symm h0]

theorem wide2_callEntry : CallEntry A .none [ReprTy.of Unit, ReprTy.of Unit] wide2Heap [] ((), (), ())
    [box 0, box 0] wideEntryView (readerOf ([] : List (Nat × Obj))) ⟨fun _ => 0, []⟩ := by
  refine ⟨wide2_entry, trivial, ?_, ?_, ⟨box 0, [box 0], rfl, rfl, box 0, [], rfl, rfl, rfl⟩⟩
  · intro c hc
    simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> exact box_lt _
  · rintro _ ⟨_, hc, _⟩; simp at hc

/-- **An inheritable closure with a positive bound** (decision 46 d):
the two-argument closure of the whole-range code is callable on its
`Unit` arguments, and inheritable: every prefix of the words at a
compatible entry is `lean_box(0)`s, which reach nothing, so the empty
view's entry, with room for the whole bound, keeps it. -/
theorem wide2_callable_inheritable :
    CallableOnN A wideSpecs .none [ReprTy.of Unit, ReprTy.of Unit] wide2Heap 0x40 (fun _ => True) ∧
    CallableOnN.Inheritable A wideSpecs .none [ReprTy.of Unit, ReprTy.of Unit] wide2Heap 0x40
      (fun _ => True) := by
  refine ⟨⟨⟨0, 0, 0, Layout.tagClosure⟩, 0x6000, [], wideSpec, by decide, rfl, ?_⟩,
    ⟨⟨0, 0, 0, Layout.tagClosure⟩, 0x6000, [], wideSpec, by decide, rfl, ?_⟩⟩
  · rintro ⟨⟨⟩, ⟨⟩, ⟨⟩⟩ - -
    exact ⟨2 ^ 48 - 8, fun _ _ _ _ _ => Nat.le_refl _, _, _, _, _, wide2_callEntry, wide_room_without_closure⟩
  · rintro ⟨⟨⟩, ⟨⟩, ⟨⟩⟩ - -
    refine ⟨2 ^ 48 - 8, fun _ _ _ _ _ => Nat.le_refl _, fun pre ws₀ V₀ rd₀ F₀ _ hp hce => ?_⟩
    obtain ⟨-, -, -, -, w₁, _, rfl, h₁, w₂, _, rfl, h₂, rfl⟩ := hce
    have h₁ : w₁ = box 0 := h₁
    have h₂ : w₂ = box 0 := h₂
    subst h₁ h₂
    refine ⟨[box 0, box 0], _, _, _, hp, wide2_callEntry, fun a ⟨c, hc, hca⟩ => ?_, wide_room_without_closure⟩
    have hc' : c = box 0 := by
      have := hp.subset hc
      simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at this
      exact this
    subst hc'
    exact (footprint_box_zero hca).elim

/-- A model-only spec of code of a `String` and a `Unit` whose bound is
`2 ^ 48 - 48` bytes, as much as fits beside a string at 8; its
executions do not matter here. -/
def bigStrSpec : CodeSpec where
  Pre _ _ _ := True
  Exec _ _ _ _ _ := False
  bound _ _ := 2 ^ 48 - 48

def bigStrSpecs : CodeSpecs := fun fn => if fn = 0x7000 then some bigStrSpec else none

/-- A closure of that code with no captures, at 0x100. -/
def bigStrHeap : LeanHeap := .ofList [(0x100, (⟨1, 0, 0, Layout.tagClosure⟩, .closure 0x7000 2 []))]

/-- The empty string at 8, as a view. -/
def str8View : AllocView := ⟨.ofList [(8, strObj 1)], [], [(8, 33)]⟩

theorem str8View_heap {c : Nat} {o : Obj} (h : str8View.heap c = some o) : c = 8 ∧ o = strObj 1 := by
  simp only [str8View, LeanHeap.ofList, List.lookup] at h
  split at h
  · next he => cases h; exact ⟨by simpa using he, rfl⟩
  · cases h

theorem str8View_wf : str8View.WF A (readerOf [(8, strObj 1)]) := by
  have hok : HeapListOK A [(8, strObj 1)] := by decide
  refine ⟨encodes_readerOf (by simp) hok, List.nodup_nil, (fun _ h => nomatch h), by simp [str8View],
    fun b hb => ?_, hok.readerOf_within⟩
  simp only [str8View, List.mem_singleton] at hb; subst hb
  refine ⟨⟨strObj 1, by simp [str8View, LeanHeap.ofList], by rw [strObj_extent]; exact Nat.le_refl _⟩,
    fun c oc hc hne => absurd (str8View_heap hc).1 hne, (fun _ h => nomatch h), by decide⟩

theorem str8_entry : EntryOK A ⟨fun _ => 0, []⟩ (fun _ => False) [8, box 0] str8View
    (readerOf [(8, strObj 1)]) := by
  refine EntryOK.of_argRefs (args := [8]) (argRefs_congr fun q hq => ?_) ?_
  · have h0 : q ≠ box 0 := fun e => hq (e ▸ box_isScalar 0)
    simp [List.count_cons, Ne.symm h0]
  exact entryOK_of str8View_wf
    (RCChecks.rcSoundMT_of_B (RCChecks.support_ofList (l := [(8, strObj 1)]) (by decide)) (by decide))
    (fun a ha _ => by
      simp only [List.mem_singleton] at ha; subst ha; simp [str8View, LeanHeap.Live, LeanHeap.ofList])
    (fun _ h => by simp at h) (fun _ h => h.elim) (fun _ h => nomatch h)
    (fun c _ o ho _ => by
      obtain ⟨rfl, rfl⟩ := str8View_heap ho
      refine ⟨?_, by unfold Packable; decide⟩
      show (8, (strObj 1).extent) ∈ [(8, 33)]
      rw [strObj_extent]; exact List.mem_cons_self)

/-- The gap from 48 to `2 ^ 48` beside the string at 8. -/
theorem str8_room : str8View.Room A (2 ^ 48 - 48) := by
  refine .inr ⟨48, by decide, fun q _ h => show q < 2 ^ 48 by omega, by decide, by decide,
    by decide, fun a o h => ?_, (fun _ h => nomatch h), fun b hb => ?_⟩
  · obtain ⟨rfl, rfl⟩ := str8View_heap h
    exact .inr (by rw [strObj_extent]; decide)
  · simp only [str8View, List.mem_singleton] at hb; subst hb
    exact .inr (by decide)

/-- **Callable but not inheritable** (decision 46 d): the closure is
`CallableOnN` on `("", ())`, as the empty string at 8 leaves a gap for
the bound, but not `CallableOnN.Inheritable`: the empty string at 0x40
is a compatible prefix, and an entry keeping it there has no gap of the
bound. So a binding that only saturates the closure can promise the
call, and one that partially applies it to an arbitrary representation
of `""` cannot promise calls of the result. -/
theorem bigStr_callable_not_inheritable :
    CallableOnN A bigStrSpecs .none [ReprTy.of String, ReprTy.of Unit] bigStrHeap 0x100
      (fun xs => xs.1 = "") ∧
    ¬ CallableOnN.Inheritable A bigStrSpecs .none [ReprTy.of String, ReprTy.of Unit] bigStrHeap 0x100
      (fun xs => xs.1 = "") := by
  refine ⟨⟨⟨1, 0, 0, Layout.tagClosure⟩, 0x7000, [], bigStrSpec, by decide, rfl, ?_⟩, ?_⟩
  · rintro ⟨s, ⟨⟩, ⟨⟩⟩ - hD
    have hD : s = "" := hD
    subst hD
    refine ⟨2 ^ 48 - 48, fun _ _ _ _ _ => Nat.le_refl _, [8, box 0], _, _, _,
      ⟨str8_entry, trivial, ?_, by rintro _ ⟨_, hc, _⟩; simp at hc,
        ⟨8, [box 0], rfl, show LeanRepr.boxed str8View.heap "" 8 by decide, box 0, [], rfl, rfl, rfl⟩⟩,
      str8_room⟩
    intro c hc
    simp at hc
    rcases hc with rfl | rfl <;> decide
  · rintro ⟨hdr, fn, fixed, spec, ho, hs, hent⟩
    have ho' : bigStrHeap 0x100 = some (⟨1, 0, 0, Layout.tagClosure⟩, .closure 0x7000 2 []) := by decide
    rw [ho'] at ho
    simp only [Option.some.injEq, Prod.mk.injEq, ObjBody.closure.injEq] at ho
    obtain ⟨-, rfl, -, rfl⟩ := ho
    have hsp : spec = bigStrSpec := by
      simp only [bigStrSpecs] at hs
      split at hs
      · cases hs; rfl
      · cases hs
    subst hsp
    obtain ⟨B, hB, hpre⟩ := hent ("", (), ()) ⟨empty_dom, trivial, trivial⟩ rfl
    have E0 : CallEntry A .none [ReprTy.of String, ReprTy.of Unit] bigStrHeap [] ("", (), ())
        [0x40, box 0] (strView 1) (readerOf [(0x40, strObj 1)]) ⟨fun _ => 0, []⟩ := by
      refine ⟨?_, trivial, ?_, by rintro _ ⟨_, hc, _⟩; simp at hc,
        ⟨0x40, [box 0], rfl, show LeanRepr.boxed (strView 1).heap "" 0x40 by decide, box 0, [], rfl, rfl, rfl⟩⟩
      · refine EntryOK.of_argRefs (args := [0x40]) (argRefs_congr fun q hq => ?_) entry_id
        have h0 : q ≠ box 0 := fun e => hq (e ▸ box_isScalar 0)
        simp [List.count_cons, Ne.symm h0]
      · intro c hc
        simp at hc
        rcases hc with rfl | rfl <;> decide
    have hB' : 2 ^ 48 - 48 ≤ B := hB _ _ _ _ E0
    obtain ⟨ws, V, rd, F, -, -, hk, hroom⟩ := hpre [0x40] [0x40, box 0] _ _ _ (by decide) ⟨[box 0], rfl⟩ E0
    have h40 : (strView 1).heap 0x40 = some (strObj 1) := by decide
    obtain ⟨hd', ho₁, -⟩ := SameShape.some (hk 0x40 ⟨0x40, by simp, Footprint.root (by decide)⟩) h40
    rcases hroom.mono hB' with h | ⟨p, hle, -, -, -, -, hap, -, -⟩
    · exact absurd h (by decide)
    · have htop : A.top = 2 ^ 48 := rfl
      have := hap 0x40 _ ho₁
      omega

/-- A closure of the captured-string code at 0xC0 with no captures,
missing a `String` and a `Unit`: `fix_args` on it and the string at
0x40 gives `constHeap`'s closure at 0x80. -/
def pairHeap : LeanHeap := .ofList [(0xC0, (⟨1, 0, 0, Layout.tagClosure⟩, .closure 0x4000 2 []))]

/-- It is inheritable on every pair: the code's bound is 0, so every
compatible entry has room, and the prefix clause is the entry itself. -/
theorem pair_inheritable :
    CallableOnN.Inheritable A constSpecs .none [ReprTy.of String, ReprTy.of Unit] pairHeap 0xC0
      (fun _ => True) :=
  ⟨⟨1, 0, 0, Layout.tagClosure⟩, 0x4000, [], constSpec, by decide, rfl, fun _ _ _ =>
    ⟨0, fun _ _ _ _ _ => Nat.le_refl 0,
      fun _ ws₀ V₀ rd₀ F₀ _ hp hce => ⟨ws₀, V₀, rd₀, F₀, hp, hce, fun _ _ => rfl, .inl rfl⟩⟩⟩

/-- What the string at 0x40 reaches in `constHeap` is itself. -/
theorem const_str_footprint {a : Nat} (h : Footprint constHeap 0x40 a) : a = 0x40 := by
  induction h with
  | root h => exact h.1
  | @edge a b o _ ho hb ih =>
    subst ih
    have e : constHeap 0x40 = some (strObj 1) := by decide
    rw [e] at ho; cases ho
    exact absurd hb (by simp [strObj, ObjBody.refs, ObjBody.fields])

/-- **The inherited domain is inhabited, with a heap prefix** (decision
46 d): the closure at 0x80 holding the string `""` at 0x40 is
`CallableOnN` and inheritable on its `Unit` argument, restricted from
`pairHeap`'s closure with the prefix `""` (`CallableOnN.restrict`), and
`()` is in the restricted domain: a view holding the string alone, of
the shape it has in `constHeap`, is a compatible entry of the new
closure's code on it and `lean_box(0)`. -/
theorem pair_restrict_inhabited :
    CallableOnN A constSpecs .none [ReprTy.of Unit] constHeap 0x80 (fun ys =>
      True ∧ ∃ vs V rd F, CallEntry A .none [ReprTy.of Unit] constHeap ([] ++ [0x40]) ys vs V rd F) ∧
    CallableOnN.Inheritable A constSpecs .none [ReprTy.of Unit] constHeap 0x80 (fun ys =>
      True ∧ ∃ vs V rd F, CallEntry A .none [ReprTy.of Unit] constHeap ([] ++ [0x40]) ys vs V rd F) ∧
    (True ∧ ∃ vs V rd F, CallEntry A .none [ReprTy.of Unit] constHeap ([] ++ [0x40]) ((), ()) vs V rd F) := by
  have hr := CallableOnN.restrict (ts₁ := [ReprTy.of String]) (ts₂ := [ReprTy.of Unit])
    (H' := constHeap) (r := 0x80) (xs := ("", ())) (args := [0x40]) (hdr := ⟨1, 0, 0, Layout.tagClosure⟩)
    (hdr' := ⟨1, 0, 0, Layout.tagClosure⟩) (fn := 0x4000) (ar := 2) (fixed := [])
    pair_inheritable (by decide) (by decide) (by rintro _ ⟨_, hc, _⟩; simp at hc) (by simp)
    ⟨empty_dom, trivial⟩
    (fun H'' hH => ⟨0x40, [], rfl, LeanRepr.Local.frame (fun d hd => hH d ⟨0x40, by simp, hd⟩)
      (show LeanRepr.boxed constHeap "" 0x40 by decide), rfl⟩)
  refine ⟨hr.1, hr.2, trivial, [box 0], strView 1, readerOf [(0x40, strObj 1)], ⟨fun _ => 0, []⟩, ?_, trivial, ?_, ?_,
    ⟨box 0, [], rfl, rfl, rfl⟩⟩
  · refine EntryOK.of_argRefs (args := [0x40]) (argRefs_congr fun q hq => ?_) entry_id
    have h0 : q ≠ box 0 := fun e => hq (e ▸ box_isScalar 0)
    simp [List.count_cons, Ne.symm h0]
  · intro c hc
    simp at hc
    rcases hc with rfl | rfl <;> decide
  · rintro a ⟨c, hc, hca⟩
    simp only [List.nil_append, List.mem_singleton] at hc
    subst hc
    rw [const_str_footprint hca]
    rfl

/-- So a binding has a compatible entry of the new closure's code with
room for its bound on `()`, keeping what the captured string reaches in
the shape it has in `constHeap` (`CallableOnN.bound`). -/
example : ∃ B : Nat, ∃ hdr fn fixed spec ws V rd F,
    constHeap 0x80 = some (hdr, .closure fn (fixed.length + [ReprTy.of Unit].length) fixed) ∧
    constSpecs fn = some spec ∧ CallEntry A .none [ReprTy.of Unit] constHeap fixed ((), ()) ws V rd F ∧
    V.Room A B :=
  let ⟨hc, _, hD⟩ := pair_restrict_inhabited
  let ⟨B, _, h⟩ := hc.bound (xs := ((), ())) ⟨trivial, trivial⟩ hD
  ⟨B, h⟩

/-! ## Resource bounds and allocation attempts (decision 45) -/

/-- A model-only spec whose executions are every legal run within the
bound `B` that returns or ends in a resource failure: a witness for the
regressions below, not the contract of compiled code. -/
def legalSpec (B : List Nat → LeanHeap → Nat)
    (hB : ∀ H args H' args', Relocated H args H' args' → B args H = B args' H') : CodeSpec where
  Pre _ _ _ := True
  Exec args V rd io out := ∃ obs : CallObs, io = obs.toI ∧
    CallPost (.anyRoom A) (fun _ => False) ⟨False⟩ args V rd obs out ∧
    obs.demand (CallState.entry args V rd) ≤ B args V.heap ∧
    (out = .abort → ∃ n, obs.ending = some (.outOfMemory n))
  bound := B
  bound_relocated := hB

theorem legalSpec_legal {B : List Nat → LeanHeap → Nat} {hB} {args : List Nat} {V : AllocView}
    {rd : ByteReader} : (legalSpec B hB).Legal (.anyRoom A) args V rd := by
  rintro _ _ ⟨obs, rfl, h1, h2, -⟩
  exact ⟨h1.sCallPost, (CallObs.toI_demand _ _) ▸ h2⟩

/-- Returning a word after tagged scalars, with no operation, is one of
its executions. -/
theorem legalSpec_ret {B : List Nat → LeanHeap → Nat} {hB} {l : List Nat} {x : Nat} {V : AllocView}
    {rd : ByteReader} (hl : ∀ w ∈ l, IsScalar w) (hx : x < addrSpace) :
    (legalSpec B hB).Exec (l ++ [x]) V rd ⟨[], none⟩ (.ok (x, V, rd)) :=
  ⟨⟨[], none⟩, rfl, CallPost.returnArg hl hx, by rw [demand_nil]; exact Nat.zero_le _, fun h => nomatch h⟩

/-- Its aborts are resource failures. -/
theorem legalSpec_abort {B : List Nat → LeanHeap → Nat} {hB} {args : List Nat} {V : AllocView}
    {rd : ByteReader} {io : ICallObs} (hx : (legalSpec B hB).Exec args V rd io .abort) :
    ∃ e, io.ending = some e ∧ e.AllocFailure := by
  obtain ⟨obs, rfl, -, -, h⟩ := hx
  obtain ⟨n, hn⟩ := h rfl
  exact ⟨.ordinary (.outOfMemory n), by simp [CallObs.toI, hn], n, rfl⟩

/-- Its progress, given a returning execution. -/
theorem legalSpec_progress {B : List Nat → LeanHeap → Nat} {hB} {args : List Nat} {V : AllocView}
    {rd : ByteReader} {io : ICallObs} {r : Nat} {V' : AllocView} {rd' : ByteReader}
    (hx : (legalSpec B hB).Exec args V rd io (.ok (r, V', rd'))) : (legalSpec B hB).Progress A args V rd :=
  ⟨⟨io, _, hx⟩, fun _ => legalSpec_abort, fun _ => ⟨io, r, V', rd', hx⟩⟩

/-- An immediate resource failure of a request of `n` bytes: a legal
end. -/
theorem oom_callPost (G : Nat → Prop) (P : CallPolicy) (args : List Nat) (V : AllocView)
    (rd : ByteReader) {n : Nat} (hn : 0 < n ∧ n ≤ oomMax A) :
    CallPost (.anyRoom A) G P args V rd ⟨[], some (.outOfMemory n)⟩ .abort :=
  ⟨⟨_, .refl _⟩, _, rfl, hn⟩

/-! ### Relocated captures -/

/-- The last aligned packable address. -/
def hiAddr : Nat := 2 ^ 48 - 8

/-- A capture there, and the same capture at 0x40. -/
def hiHeap : LeanHeap := .ofList [(hiAddr, strObj 1)]
def loHeap : LeanHeap := .ofList [(0x40, strObj 1)]

/-- What `[hiAddr, lean_box(0)]` reaches in `hiHeap`: the string and the
scalar. -/
theorem hi_reach {a : Nat} (h : Reachable hiHeap (· ∈ [hiAddr, box 0]) a) :
    a = hiAddr ∨ a = box 0 := by
  induction h with
  | root h => simpa using h
  | @edge a' b o _ ho hb ih =>
    rcases ih with rfl | rfl
    · have : hiHeap hiAddr = some (strObj 1) := rfl
      rw [this] at ho; cases ho
      simp [strObj, ObjBody.refs, ObjBody.fields] at hb
    · have : hiHeap (box 0) = none := by decide
      rw [this] at ho; cases ho

/-- Moving the capture from `hiAddr` to 0x40 is a relocation. -/
theorem hi_relocated : Relocated hiHeap [hiAddr, box 0] loHeap [0x40, box 0] := by
  refine ⟨fun w => if w = hiAddr then 0x40 else w, fun w hw => ?_, by decide, fun a b ha hb => ?_,
    fun a ha hns _ => ?_, fun a ha => ?_⟩
  · have : w ≠ hiAddr := by
      rintro rfl; rcases hw with h | h <;> revert h <;> decide
    simp [this]
  · rcases hi_reach ha with rfl | rfl <;> rcases hi_reach hb with rfl | rfl <;> decide
  · rcases hi_reach ha with rfl | rfl
    · decide
    · exact absurd (box_isScalar 0) hns
  · rcases hi_reach ha with rfl | rfl <;> decide

/-- So no spec's bound depends on where a capture lies: the bound with a
capture at the last packable address, which leaves no packable block of
`mallocMax` bytes (#68's question A), is the bound with the capture at
0x40. -/
theorem bound_placement (spec : CodeSpec) :
    spec.bound [hiAddr, box 0] hiHeap = spec.bound [0x40, box 0] loHeap :=
  spec.bound_relocated _ _ _ _ hi_relocated

/-- A bound read off the capture's address is not a spec's bound. -/
theorem addrBound_not_relocatable :
    ¬ ∀ H args H' args', Relocated H args H' args' →
      (fun (args : List Nat) (_ : LeanHeap) => if hiAddr ∈ args then mallocMax else 0) args H =
        (fun (args : List Nat) (_ : LeanHeap) => if hiAddr ∈ args then mallocMax else 0) args' H' :=
  fun h => absurd (h _ _ _ _ hi_relocated) (by decide)

/-! ### Exclusive and shared copy paths -/

/-- The bound of code that makes its argument exclusive
(`lean_ensure_exclusive_*`): nothing for an exclusive argument, which is
not copied, and a 33-byte copy's 40 bytes for a shared one. It reads the
argument's count, which relocation keeps. -/
def copyBound : List Nat → LeanHeap → Nat
  | [a], H => match H a with
    | some (h, _) => if h.rc = 1 then 0 else 40
    | none => 0
  | _, _ => 0

theorem copyBound_relocated :
    ∀ H args H' args', Relocated H args H' args' → copyBound args H = copyBound args' H' := by
  rintro H args H' args' ⟨σ, -, rfl, -, -, hH⟩
  match args with
  | [] => rfl
  | [a] =>
    simp only [copyBound, List.map_cons, List.map_nil, hH a (.root (by simp))]
    cases H a with
    | none => rfl
    | some o => rfl
  | _ :: _ :: _ => rfl

def copySpec : CodeSpec := legalSpec copyBound copyBound_relocated

/-- An exclusive argument: every execution returns, whatever the room
and whatever the allocator does (`CodeSpec.returns_of_bound_zero_events`). An
abort on this path cannot cite the copy's size. -/
theorem copy_exclusive_returns {V : AllocView} {rd : ByteReader} {obs : ICallObs}
    {out : Outcome (Nat × AllocView × ByteReader)} {h : ObjHdr} {b : ObjBody}
    (ha : V.heap 0x40 = some (h, b)) (h1 : h.rc = 1) (hx : copySpec.Exec [0x40] V rd obs out) :
    ∃ r V' rd', out = .ok (r, V', rd') :=
  have h0 : copySpec.bound [0x40] V.heap = 0 := by
    show copyBound [0x40] V.heap = 0; simp [copyBound, ha, h1]
  let ⟨r, V', rd', e, _⟩ := CodeSpec.returns_of_bound_zero_events legalSpec_legal
    (legalSpec_progress (legalSpec_ret (l := []) (by simp) (by decide))) hx h0
  ⟨r, V', rd', e⟩

/-- In particular the copy's failed request is no execution there. -/
theorem copy_exclusive_no_oom {V : AllocView} {rd : ByteReader} {h : ObjHdr} {b : ObjBody}
    (ha : V.heap 0x40 = some (h, b)) (h1 : h.rc = 1) :
    ¬ copySpec.Exec [0x40] V rd (CallObs.toI ⟨[], some (.outOfMemory 33)⟩) .abort := fun hx =>
  absurd (copy_exclusive_returns ha h1 hx) (by rintro ⟨_, _, _, h⟩; cases h)

/-- A shared argument: the copy's request may fail for lack of storage,
and room for 40 bytes with the allocator premise suffices for a return
(a successful copy is among the executions, `copy_shared_returns`). -/
theorem copy_shared {V : AllocView} {rd : ByteReader} {h : ObjHdr} {b : ObjBody}
    (ha : V.heap 0x40 = some (h, b)) (h2 : h.rc = 2) :
    copySpec.Exec [0x40] V rd (CallObs.toI ⟨[], some (.outOfMemory 33)⟩) .abort ∧
      ∀ (obs : CallObs) out (M : AllocRel), copySpec.Exec [0x40] V rd obs.toI out →
        AllocServes A (CallState.entry [0x40] V rd) copySpec.globals 40 M →
        obs.Follows (CallState.entry [0x40] V rd) M → V.Room A 40 →
          ∃ r V' rd', out = .ok (r, V', rd') := by
  have hb : copySpec.bound [0x40] V.heap = 40 := by
    show copyBound [0x40] V.heap = 40; simp [copyBound, ha, h2]
  refine ⟨⟨_, rfl, oom_callPost _ _ _ V rd (by decide), ?_, fun _ => ⟨33, rfl⟩⟩,
    fun obs out M hx hA hF hroom => ?_⟩
  · have hb' : copyBound [0x40] V.heap = 40 := hb
    rw [hb']; exact Nat.le_refl 40
  · rw [← hb] at hA hroom
    obtain ⟨r, V', rd', e, -⟩ := CodeSpec.returns legalSpec_legal
      (legalSpec_progress (legalSpec_ret (l := []) (by simp) (by decide))) hx hA hF hroom
    exact ⟨r, V', rd', e⟩

/-- The view after the copy's block at 0x80 is allocated. -/
abbrev copyV₁ : AllocView := { strView 2 with pending := (0x80, 33) :: (strView 2).pending }

/-- The view after the copy, an empty string at count 1, is published. -/
abbrev copyV₃ : AllocView := copyV₁.publish 0x80 (strObj 1)

/-- The tokens after the publication: the argument's and the copy's. -/
def copyHeld₃ (q : Nat) : Nat := argRefs [0x40] q - (strObj 1).2.refs.count q + if q = 0x80 then 1 else 0

/-- The observation of a successful copy of the shared string at 0x40
(count 2): `lean_alloc_object` of 33 bytes at 0x80, the copy's bytes
written there, its publication, and the drop of the argument's
reference (2 to 1). -/
def copyObs (rd : ByteReader) : CallObs :=
  ⟨[⟨copyV₁, rd, argRefs [0x40], [(0x80, 33)], []⟩,
    ⟨copyV₁, writeBytes rd 0x80 (strObj 1).encode, argRefs [0x40], [(0x80, 33)], []⟩,
    ⟨copyV₃, writeBytes rd 0x80 (strObj 1).encode, copyHeld₃, [(0x80, 33)].erase (0x80, (strObj 1).extent), []⟩,
    ⟨{ copyV₃ with heap := copyV₃.heap.setRc 0x40 1 },
      writeBytes (writeBytes rd 0x80 (strObj 1).encode) 0x40 (rcBytes 1),
      fun q => copyHeld₃ q - (if q = 0x40 then 1 else 0), [(0x80, 33)].erase (0x80, (strObj 1).extent), []⟩],
    none⟩

/-- **A successful shared copy**: the copy path of a shared argument has a
returning execution, the copy at 0x80, which asks for its 40 bytes,
within the bound. This shows that a successful copy is among the spec's
executions; `copy_shared`'s return guarantee does not require one (the
spec, `legalSpec`, also lists returning the argument with no operation,
which follows any allocator). -/
theorem copy_shared_returns (rd : ByteReader) :
    copySpec.Exec [0x40] (strView 2) rd (copyObs rd).toI
      (.ok (0x80, { copyV₃ with heap := copyV₃.heap.setRc 0x40 1 },
        writeBytes (writeBytes rd 0x80 (strObj 1).encode) 0x40 (rcBytes 1))) := by
  have hok : ObjAddrOK A 0x80 33 := by decide
  have hap : (strView 2).Apart 0x80 33 := by
    refine ⟨fun c o hc => ?_, fun b hb => by simp [strView] at hb, fun b hb => ?_⟩
    · obtain ⟨rfl, rfl⟩ := strView_heap 2 c o hc; decide
    · simp only [strView, List.mem_singleton] at hb; subst hb; decide
  have hlen : (strObj 1).encode.length ≤ 33 := strObj_extent 1 ▸ Obj.encode_length_le (by decide)
  have h40 : copyV₃.heap 0x40 = some (strObj 2) := by
    simp [AllocView.publish, strView, LeanHeap.ofList]
  have hdrop : DecRef 0x40 copyV₃ (writeBytes rd 0x80 (strObj 1).encode)
      (.ok ({ copyV₃ with heap := copyV₃.heap.setRc 0x40 1 },
        writeBytes (writeBytes rd 0x80 (strObj 1).encode) 0x40 (rcBytes 1))) :=
    ⟨strObj 2, h40, by
      simp only [strObj, decRef_st (show (1 : Int) < 2 by decide)]
      exact ⟨strObj 2, h40, rfl, fun x hx => writeBytes_writesOnly _ 0x40 (rcBytes 1) x
        (by simpa [rcBytes] using hx), writeBytes_bytesAt _ _ _⟩⟩
  have hT : TaskFree copyV₃.heap 0x40 := taskFree_of fun c o ho => by
    simp only [AllocView.publish] at ho
    split at ho
    · cases ho; simp [strObj]
    · obtain ⟨rfl, rfl⟩ := strView_heap 2 c o ho; simp [strObj]
  refine ⟨_, rfl, ⟨by decide, rfl, _,
    .step (.alloc (by unfold Packable; decide) (by decide) (by decide) ⟨by decide, by decide, hok, hap, rfl,
      fun _ _ => rfl⟩) <|
    .step (.init (p := 0x80) (n := 33) (q := 0x80) (m := (strObj 1).encode.length) List.mem_cons_self
      (Nat.le_refl _) (by omega) (writeBytes_writesOnly rd 0x80 _)) <|
    .step (.publish (p := 0x80) (o := strObj 1) (by rw [strObj_extent]; exact List.mem_cons_self)
      (ObjAt.of_encode (by rw [strObj_extent]; exact hok) (by decide) (by decide)
        (writeBytes_bytesAt _ _ _)) rfl ⟨rfl, .inl rfl⟩ (fun _ _ h => nomatch h) (by simp [strObj])
        (by simp [strObj, ObjBody.refs, ObjBody.fields])) <|
    .step (.drop (by simp [copyHeld₃, argRefs, IsScalar, strObj, ObjBody.refs, ObjBody.fields]) hT hdrop) <| .refl _, rfl, rfl, ?_, ?_⟩,
    ?_, fun h => nomatch h⟩
  · funext q
    simp only [copyHeld₃, argRefs, resultRefs, strObj, ObjBody.refs, ObjBody.fields, List.filter_nil,
      List.count_nil, Nat.sub_zero]
    by_cases h4 : q = 0x40
    · subst h4; simp [IsScalar]
    · by_cases h8 : q = 0x80
      · subst h8; simp [IsScalar]
      · by_cases hs : IsScalar q
        · simp [hs, h4, h8]
        · simp [hs, h4, h8, Ne.symm h4]
  · simp [strObj_extent]
  · show _ ≤ copyBound [0x40] (strView 2).heap
    simp [copyBound, strView, LeanHeap.ofList, strObj, copyObs, CallObs.demand, CallObs.requests,
      CallState.grants, CallState.grant, CallState.entry, align8, Obj.extent, Layout.stringDataOff]

/-! ### A size rejection before any allocation -/

/-- Code whose execution rejects a request for its size before calling
the allocator: `lean_mk_empty_byte_array` of a capacity that is not a
scalar (`2 ^ 63`), which panics out of memory whatever the free
storage: a request of `2 ^ 63 + 24` bytes, the header included. -/
def rejectSpec : CodeSpec where
  Pre _ _ _ := True
  Exec _ _ _ obs out := obs = ⟨[], some (.ordinary (.sizeRejected (2 ^ 63 + 24)))⟩ ∧ out = .abort
  bound _ _ := align8 (2 ^ 63 + 24)

/-- Its execution is a legal end (a size rejection is permitted)... -/
theorem reject_legal {args : List Nat} {V : AllocView} {rd : ByteReader} :
    rejectSpec.Legal (.anyRoom A) args V rd := by
  rintro obs out ⟨rfl, rfl⟩
  refine ⟨CallPost.sCallPost (obs := ⟨[], some (.sizeRejected (2 ^ 63 + 24))⟩)
    ⟨⟨_, .refl _⟩, _, rfl, trivial⟩, Nat.le_of_eq ?_⟩
  simp [ICallObs.demand, ICallObs.requests, CallEvent.requests, ICallEnd.request, CallEnd.request,
    rejectSpec]

/-- ...but not progress, at any entry: a rejection is not a resource
failure, so a free-storage argument cannot excuse it. -/
theorem reject_not_progress {args : List Nat} {V : AllocView} {rd : ByteReader} :
    ¬ rejectSpec.Progress A args V rd := by
  rintro ⟨-, h, -⟩
  obtain ⟨e, he, hae⟩ := h _ ⟨rfl, rfl⟩
  cases he; obtain ⟨n, hn⟩ := hae; cases hn

/-! ### Two allocations whose lifetimes overlap -/

/-- Code that holds two 32-byte blocks at once: its bound is 64 bytes. -/
def twoSpec : CodeSpec := legalSpec (fun _ _ => 64) (fun _ _ _ _ _ => rfl)

/-- A view whose free storage is two 32-byte gaps, at 0x1000 and
0x2000: scalar arrays fill the rest of the address space. -/
def gapList : List (Nat × Obj) :=
  [(8, (⟨1, 0, 1, Layout.tagScalarArray⟩, .sarray (0x1000 - 8 - 24) [])),
   (0x1020, (⟨1, 0, 1, Layout.tagScalarArray⟩, .sarray (0x2000 - 0x1020 - 24) [])),
   (0x2020, (⟨1, 0, 1, Layout.tagScalarArray⟩, .sarray (2 ^ 64 - 0x2020 - 24) []))]

def gapView : AllocView := ⟨.ofList gapList, [], []⟩

theorem gapView_heap {a : Nat} {o : Obj} (h : gapView.heap a = some o) :
    (a = 8 ∧ o.extent = 0x1000 - 8) ∨ (a = 0x1020 ∧ o.extent = 0x2000 - 0x1020) ∨
      (a = 0x2020 ∧ o.extent = 2 ^ 64 - 0x2020) := by
  simp only [gapView, gapList, LeanHeap.ofList, List.lookup] at h
  split at h
  · next he => cases h; exact .inl ⟨by simpa using he, by decide⟩
  · split at h
    · next he => cases h; exact .inr (.inl ⟨by simpa using he, by decide⟩)
    · split at h
      · next he => cases h; exact .inr (.inr ⟨by simpa using he, by decide⟩)
      · cases h

/-- Each gap holds one block of 32 bytes... -/
theorem gap_room32 : gapView.Room A 32 := by
  refine .inr ⟨0x1000, by decide, fun q _ h => AddrProfile.packable_of_lt_top (A := A) (by decide)
    (by have : A.top = 2 ^ 48 := rfl; omega),
    by decide, by decide, by decide,
    fun a o ho => ?_, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  rcases gapView_heap ho with ⟨rfl, he⟩ | ⟨rfl, he⟩ | ⟨rfl, he⟩ <;> rw [he] <;> decide

/-- ...but no gap holds both. -/
theorem gap_no_room64 : ¬ gapView.Room A 64 := by
  rintro (h | ⟨p, -, -, -, -, ⟨hp0, hp8, hend⟩, hap, -, -⟩)
  · cases h
  · have h1 := hap 8 _ (show gapView.heap 8 = some _ from rfl)
    have h2 := hap 0x1020 _ (show gapView.heap 0x1020 = some _ from rfl)
    have h3 := hap 0x2020 _ (show gapView.heap 0x2020 = some _ from rfl)
    simp only [Obj.extent, ObjHdr.elemSize, Layout.sarrayDataOff, Layout.linearMarkMask] at h1 h2 h3
    have : A.top = 2 ^ 48 := rfl
    omega

/-- Allocating the first block in the gap at 0x1000, then failing the
second request: a legal execution of `twoSpec` from `gapView`. -/
def twoObs (rd : ByteReader) : CallObs :=
  ⟨[⟨{ gapView with pending := [(0x1000, 32)] }, rd, argRefs [box 0], [(0x1000, 32)], []⟩],
    some (.outOfMemory 32)⟩

/-- Its demand counts both blocks, live together: 64 bytes. -/
theorem twoObs_demand (rd : ByteReader) :
    (twoObs rd).demand (CallState.entry [box 0] gapView rd) = 64 := by
  simp [twoObs, CallObs.demand, CallObs.requests, CallState.grants, CallState.grant,
    CallState.entry, CallEnd.request, align8]

/-- So at `gapView`, where each request alone fits, the second request's
failure is an execution the spec admits (`Progress` holds through it),
and no return is claimed: `CodeSpec.returns_events` asks for a 64-byte gap. A
check of each size against the entry alone would count the gap at
0x2000 for both requests. -/
theorem two_overlap (rd : ByteReader) :
    twoSpec.Exec [box 0] gapView rd (twoObs rd).toI .abort ∧ twoSpec.Progress A [box 0] gapView rd ∧
      gapView.Room A 32 ∧ ¬ gapView.Room A (twoSpec.bound [box 0] gapView.heap) := by
  have hx : twoSpec.Exec [box 0] gapView rd (twoObs rd).toI .abort := by
    refine ⟨_, rfl, ⟨⟨_, .step (.alloc (by unfold Packable; decide) (by decide) (by decide)
      ⟨by decide, by decide, by decide, ⟨fun a o ho => ?_, (fun _ h => nomatch h),
        (fun _ h => nomatch h)⟩, rfl, fun _ _ => rfl⟩) (.refl _)⟩, _, rfl,
        show 0 < 32 ∧ 32 ≤ oomMax A by decide⟩,
      Nat.le_of_eq (twoObs_demand rd), fun _ => ⟨32, rfl⟩⟩
    rcases gapView_heap ho with ⟨rfl, he⟩ | ⟨rfl, he⟩ | ⟨rfl, he⟩ <;> rw [he] <;> decide
  exact ⟨hx, ⟨⟨_, _, hx⟩, fun _ => legalSpec_abort, fun h => absurd h gap_no_room64⟩, gap_room32,
    gap_no_room64⟩

/-- Two blocks granted while both are live: the first at 0x1000, the
second at 0x2000. -/
def twoGrantStates (rd : ByteReader) : List CallState :=
  [⟨{ gapView with pending := [(0x1000, 32)] }, rd, argRefs [box 0], [(0x1000, 32)], []⟩,
   ⟨{ gapView with pending := [(0x2000, 32), (0x1000, 32)] }, rd, argRefs [box 0],
     [(0x2000, 32), (0x1000, 32)], []⟩]

/-- They are a legal run from the entry, and both grants are events of
it, so its demand is 64 bytes. -/
theorem two_grants (rd : ByteReader) :
    LegalRun (.anyRoom A) (fun _ => False) (CallState.entry [box 0] gapView rd) (twoGrantStates rd)
        (⟨{ gapView with pending := [(0x2000, 32), (0x1000, 32)] }, rd, argRefs [box 0],
          [(0x2000, 32), (0x1000, 32)], []⟩) ∧
      (CallState.entry [box 0] gapView rd).grants (twoGrantStates rd) = [(0x1000, 32), (0x2000, 32)] ∧
      CallObs.demand ⟨twoGrantStates rd, none⟩ (CallState.entry [box 0] gapView rd) = 64 := by
  refine ⟨.step (.alloc (by unfold Packable; decide) (by decide) (by decide)
      ⟨by decide, by decide, by decide, ⟨fun a o ho => ?_, (fun _ h => nomatch h),
        (fun _ h => nomatch h)⟩, rfl, fun _ _ => rfl⟩) <|
    .step (.alloc (by unfold Packable; decide) (by decide) (by decide)
      ⟨by decide, by decide, by decide, ⟨fun a o ho => ?_, fun b hb => ?_, (fun _ h => nomatch h)⟩,
        rfl, fun _ _ => rfl⟩) (.refl _), ?_, ?_⟩
  · rcases gapView_heap ho with ⟨rfl, he⟩ | ⟨rfl, he⟩ | ⟨rfl, he⟩ <;> rw [he] <;> decide
  · rcases gapView_heap ho with ⟨rfl, he⟩ | ⟨rfl, he⟩ | ⟨rfl, he⟩ <;> rw [he] <;> decide
  · simp only [List.mem_singleton] at hb; subst hb; decide
  · simp [twoGrantStates, CallState.grants, CallState.grant, CallState.entry]
  · simp [twoGrantStates, CallObs.demand, CallObs.requests, CallState.grants, CallState.grant,
      CallState.entry, align8]

/-! ### The allocator, abstractly (decision 45 B) -/

/-- An allocator whose first answer is a block at the start of the gap
at 0x1000, and whose later answers are anything. -/
def firstFitA : AllocRel := fun pre _ r => pre = [] → r = some 0x1000

/-- A run whose first grant is 8 bytes into that gap, a placement the
allocator never chooses, is not reachable under it, so the allocator
premise asks nothing after it (such as granting 24 more bytes in the
16 left behind). -/
theorem offset_unreachable (rd : ByteReader) :
    ¬ firstFitA.Reaches (CallState.entry [box 0] gapView rd) []
      [⟨{ gapView with pending := [(0x1008, 8)] }, rd, argRefs [box 0], [(0x1008, 8)], []⟩] := by
  rintro ⟨h, -⟩
  have := h (0x1008, 8) (by simp [CallState.grant, CallState.entry]) rfl
  simp at this

/-- The run granting 0x1000 first is reachable: prefixes, not completed
runs, are what the premise constrains. -/
theorem twoGrants_reachable (rd : ByteReader) :
    firstFitA.Reaches (CallState.entry [box 0] gapView rd) [] (twoGrantStates rd) := by
  simp [AllocRel.Reaches, firstFitA, twoGrantStates, CallState.grant, CallState.reservation, CallState.entry]

/-! ### A concrete allocator that serves (decision 45 B) -/

/-- A bump allocator for a call entered at `s` whose view has one free gap
of `B` bytes at `p`: each positive request is answered with the next
word-aligned address in the gap after the run's earlier grants (freed or
not), while they and it fit in the gap, and refused otherwise. The
premise constrains only refusals: whether an answer is a legal grant is
checked by the run itself (the `alloc` step asks that the block it
returns be fresh), not by the premise, so an answer at an occupied
address leads to no legal run. -/
def bumpA (s : CallState) (p B : Nat) : AllocRel := fun pre n r =>
  r = if ((((s.grants pre).map (·.2)) ++ [n]).map align8).sum ≤ B then
    some (p + (((s.grants pre).map (·.2)).map align8).sum) else none

/-- It satisfies the allocator premise: the premise is not vacuous. -/
theorem bumpA_serves (s : CallState) (G : Nat → Prop) (p B : Nat) :
    AllocServes A s G B (bumpA s p B) := by
  intro _ tr n _ _ _ hsum h
  simp only [bumpA] at h
  rw [ite_eq_left_of_eq_true _ _ (eq_true hsum)] at h
  cases h

/-- The empty-string code's allocating execution, from the empty view
with the gap at 0x40, follows it: its one grant, 33 bytes at 0x40, is
the allocator's first answer. -/
theorem allocStr_follows (rd : ByteReader) :
    (allocStrObs (.ofHeap .empty) rd 0x40).Follows (CallState.entry [box 0] (.ofHeap .empty) rd)
      (bumpA (CallState.entry [box 0] (.ofHeap .empty) rd) 0x40 40) := by
  refine ⟨?_, fun n h => nomatch h⟩
  simp [allocStrObs, AllocRel.Reaches, CallState.grant, CallState.reservation, CallState.grants, CallState.entry, bumpA,
    align8, strObj_extent]

/-- So both premises of `CodeSpec.returns` hold at once for that code,
with room for its bound: the empty view has a free gap of 40 bytes at
0x40, the bump allocator serves it, and the code's allocating execution
follows the allocator and returns. -/
example (rd : ByteReader) :
    (AllocView.ofHeap .empty).Room A 40 ∧
      AllocServes A (CallState.entry [box 0] (.ofHeap .empty) rd) emptyStrSpec.globals 40
        (bumpA (CallState.entry [box 0] (.ofHeap .empty) rd) 0x40 40) ∧
      ∃ r V' rd', emptyStrSpec.Exec [box 0] (.ofHeap .empty) rd (allocStrObs (.ofHeap .empty) rd 0x40).toI
          (.ok (r, V', rd')) ∧
        (allocStrObs (.ofHeap .empty) rd 0x40).Follows (CallState.entry [box 0] (.ofHeap .empty) rd)
          (bumpA (CallState.entry [box 0] (.ofHeap .empty) rd) 0x40 40) := by
  have hap : ∀ n, (AllocView.ofHeap .empty).Apart 0x40 n := fun _ =>
    ⟨fun _ _ h => by simp [AllocView.ofHeap, LeanHeap.empty] at h, by simp [AllocView.ofHeap],
      by simp [AllocView.ofHeap]⟩
  refine ⟨.inr ⟨0x40, by decide, fun q _ hq => by unfold Packable; omega,
      ⟨by decide, by decide, by decide, hap 40⟩⟩, bumpA_serves _ _ _ _, _, _, _,
    ⟨rfl, ⟨by decide, by decide, by decide, hap 33⟩, by unfold Packable; decide, by decide, rfl, rfl, rfl⟩,
    allocStr_follows rd⟩

/-! ### The largest resource failure (decision 45 C) -/

/-- The largest request a resource failure may be of is the largest
block below the profile's `top` from the first nonzero aligned address. -/
theorem oomMax_eq : oomMax A = A.top - 8 := by decide

/-- In `x86_64_4level` it is `2 ^ 47 - 8`: the profile, not a 48-bit
placeholder, bounds it. -/
theorem oomMax_x86 : oomMax .x86_64_4level = 2 ^ 47 - 8 := by decide

/-- In a profile wider than the allocator's own limit, the limit bounds
it. -/
theorem oomMax_flat : oomMax .flat = mallocMax := by decide

/-- A request of the whole space is not a resource failure: no free
storage holds it, so its failure is a size rejection. -/
theorem whole_space_not_oom (P : CallPolicy) : ¬ CallEnd.Permitted A P (.outOfMemory A.top) :=
  fun h => absurd h.2 (by decide)

/-! ### A good execution does not mask a rejection -/

/-- Code that may return its argument or reject a request for its size at
the same entry. -/
def mixSpec : CodeSpec where
  Pre _ _ _ := True
  Exec args V rd obs out := (obs = ⟨[], none⟩ ∧ out = .ok (box 0, V, rd) ∧ args = [box 0]) ∨
    (obs = ⟨[], some (.ordinary (.sizeRejected 64))⟩ ∧ out = .abort)
  bound _ _ := 64

/-- It has a legal return, yet its progress fails: every execution must
return or fail for lack of storage. -/
theorem mix_not_progress {V : AllocView} {rd : ByteReader} :
    mixSpec.Exec [box 0] V rd ⟨[], none⟩ (.ok (box 0, V, rd)) ∧ ¬ mixSpec.Progress A [box 0] V rd := by
  refine ⟨.inl ⟨rfl, rfl, rfl⟩, fun hP => ?_⟩
  obtain ⟨e, he, hae⟩ := hP.2.1 _ (.inr ⟨rfl, rfl⟩)
  cases he; obtain ⟨n, hn⟩ := hae; cases hn

/-! ## Legality under an environment, and application keeping the invariant -/

/-- An environment that grants nothing at 0x80: narrower than the
profile's geometric room. -/
def noAt80 : RuntimeEnv A := ⟨fun p n => A.RangeOK p n ∧ p ≠ 0x80, A.RangeOK, fun _ _ h => h.1, fun _ _ h => h⟩

/-- No step under `noAt80` from a state with no raw blocks allocates at
0x80. -/
theorem noAt80_step {G : Nat → Prop} {s t : CallState} (hs : s.raw = []) (h : CallStep noAt80 G s t)
    (ht : t.raw = [(0x80, 33)]) : False := by
  cases h with
  | alloc _ _ _ hA =>
    simp only [hs, List.cons.injEq, Prod.mk.injEq, and_true] at ht
    exact hA.2.1.2 ht.1
  | publish => simp [hs] at ht
  | freeRaw => simp [hs] at ht
  | _ => simp_all

/-- **Legality under `E` is a real restriction**: the copy spec is legal
under the geometric room (`legalSpec_legal`), but not under `noAt80`,
because its successful shared copy allocates at 0x80. -/
theorem copySpec_not_legal_noAt80 (rd : ByteReader) : ¬ copySpec.Legal noAt80 [0x40] (strView 2) rd := by
  intro hL
  obtain ⟨-, -, s, hrun, -⟩ := (hL _ _ (copy_shared_returns rd)).1.1
  cases hrun with
  | own h _ => exact noAt80_step rfl h rfl

/-- The identity table is legal under every environment: on 64-bit
argument words, its code hands its argument back. (`CodeSpecs.Legal`
asks this only of word-width arguments: on `[2 ^ 64 + 1]`, an odd word
with no token, its return would not be a 64-bit word.) -/
theorem idSpecs_legal {E : RuntimeEnv A} : CodeSpecs.Legal E idSpecs := by
  intro fn spec h _ args V rd hw _ _ obs out hx
  unfold idSpecs at h
  split at h
  · cases h
    match out, hx with
    | .ok (r, V', rd'), ⟨h0, h1, h2, h3⟩ =>
      subst h0 h1 h2 h3
      exact ⟨(CallPost.returnArg (l := []) (by simp) (hw r (by simp))).sCallPost, Nat.le_refl 0⟩
  · cases h

/-- Every spec of a table of legal specs is legal at every entry. -/
theorem copySpecs_legal : CodeSpecs.Legal (.anyRoom A) (fun _ => some copySpec) :=
  fun _ _ h _ _ _ _ _ _ _ => by cases h; exact legalSpec_legal

/-- **Application keeps `WF A`**: with callees legal under the geometric
room, which in `aarch64_va48` grants packable blocks, every return of
`lean_apply_n` from an entry state leaves a consistent view, and an entry
state on the result. -/
example {F : CallFrame} {G : Nat → Prop} {f r : Nat} {args : List Nat} {V V' : AllocView}
    {rd rd' : ByteReader} (hargs : ∀ w ∈ args, w < addrSpace) (hI : EntryOK A F G (f :: args) V rd)
    (h : Apply (fun _ => some copySpec) (.anyRoom A) f args V rd (.ok (r, V', rd'))) :
    V'.WF A rd' ∧ EntryOK A F G [r] V' rd' :=
  ⟨Apply.wf copySpecs_legal (fun _ _ h _ hq => by cases h; exact (hq : False).elim)
      (RuntimeEnv.packable_of_le _ (by decide)) hargs hI h,
    Apply.entryOK copySpecs_legal (fun _ _ h _ hq => by cases h; exact (hq : False).elim)
      (RuntimeEnv.packable_of_le _ (by decide)) hargs hI h⟩

/-- And so does forcing a thunk, and `lean_thunk_get_own`, from a call
holding no tokens whose thunk's reach is in a drop's domain. -/
example {F : CallFrame} {G : Nat → Prop} {t r : Nat} {V V' : AllocView} {rd rd' : ByteReader}
    (hI : EntryOK A F G [] V rd) (hst : DropStorage V (· = t))
    (h : ThunkGetOwn (fun _ => some copySpec) (.anyRoom A) t V rd (.ok (r, V', rd'))) :
    V'.WF A rd' ∧ EntryOK A F G [r] V' rd' :=
  ⟨ThunkGetOwn.wf copySpecs_legal (fun _ _ h _ hq => by cases h; exact (hq : False).elim)
      (RuntimeEnv.packable_of_le _ (by decide)) hI hst h,
    ThunkGetOwn.entryOK copySpecs_legal (fun _ _ h _ hq => by cases h; exact (hq : False).elim)
      (RuntimeEnv.packable_of_le _ (by decide)) hI hst h⟩

/-- The getter's table is legal at every entry: its code returns only
on the `Unit` argument (`getter_legal`), and on any other its execution
is empty. -/
theorem getterSpecs_legal : CodeSpecs.Legal (.anyRoom A) getterSpecs := by
  intro fn spec hs F args V rd _ _ _
  unfold getterSpecs at hs
  split at hs
  · cases hs
    by_cases ha : args = [box 0]
    · subst ha; exact getter_legal V rd
    · intro obs out hx
      cases out with
      | abort => exact hx.elim
      | ok res => exact absurd hx.1 ha
  · cases hs

/-- An application of a closure whose code reads a global keeps the
invariant of a caller whose globals include it (`getterEnv.roots`),
with the same globals. -/
example {F : CallFrame} {f r : Nat} {args : List Nat} {V V' : AllocView} {rd rd' : ByteReader}
    (hargs : ∀ w ∈ args, w < addrSpace) (hI : EntryOK A F getterEnv.roots (f :: args) V rd)
    (h : Apply getterSpecs (.anyRoom A) f args V rd (.ok (r, V', rd'))) :
    EntryOK A F getterEnv.roots [r] V' rd' :=
  Apply.entryOK getterSpecs_legal (fun fn spec h q hq => by
      unfold getterSpecs at h
      split at h
      · cases h; exact hq
      · cases h)
    (RuntimeEnv.packable_of_le _ (by decide)) hargs hI h

end LeanObjectModelTests
