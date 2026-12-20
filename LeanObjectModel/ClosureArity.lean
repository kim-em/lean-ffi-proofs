/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.Closure

/-!
# Applications at every arity (milestone 5)

`lean_apply_n` beyond the saturated case of `apply1_correct`, still for
closures whose captures are tagged scalars, and for tagged-scalar
arguments (`ScalarArg`), whose representation reads no heap:

- under-application (`fix_args`, which runs no code): `Apply.under`
  unfolds `Apply` to `FixArgs`; `FixArgs.result` finds the new closure,
  with the old fixed arguments followed by the new ones, in the heap
  after `f`'s release; `applyUnder_correct` shows that applying a closure
  representing `g : α → β → γ` (`IsFun2`) to one argument representing
  `x` returns a closure representing `g x` (`IsFun`);
- erased arguments and erased functions: `lean_box(0)` represents every
  value of an erased type (`LeanRepr.erased`, `scalarArg_erased`), so
  `apply1_scalar` gives `apply1_erased`; a tagged-scalar function drops its
  arguments and is its own result (`Apply.scalar`,
  `applyErased_satisfiable`);
- over-application, compositionally: `Apply.over` unfolds `Apply` to the
  call of the closure's code with the arguments it takes (from the state
  `OverCall` gives, within the code spec's `Pre`), and, after its return
  and `OverReturn`, the application of the result to the rest.
  `apply_over1` specializes it to a closure computing `g` (`ComputesAt`,
  `IsFun` without `Accepts1`, which `IsFun.computesAt` gives)
  and `apply_over2_correct` to two arguments, with the code's result
  representing `g x` as a function value (`LeanRepr.ofCode`). The first
  call's code is assumed only to compute (`Computes1`); the closure it
  returns is an `IsFun`, with `Accepts1`. Neither constrains the code's
  effect on the heap;
  for a shared closure, which `apply_oversat` drops after the call, that
  the drop left the returned closure alive comes from the successful
  application of it that follows.

`IsFun2`'s saturated application is `apply2_correct`.
-/

@[expose] public section

namespace LeanObjectModel

/-! ## Tagged-scalar arguments -/

/-- The word `w` is a tagged scalar that represents `x` in every heap
(a scalar type's boxed value, a small `Nat`, an erased argument). -/
def ScalarArg {α : Type} [LeanRepr α] (x : α) (w : Nat) : Prop :=
  IsScalar w ∧ ∀ H, LeanRepr.boxed H x w

/-- `lean_box(0)` represents every value of an erased type. -/
theorem scalarArg_erased {α : Type} (x : α) : @ScalarArg α (LeanRepr.erased α) x (box 0) :=
  ⟨box_isScalar 0, fun _ => rfl⟩

/-- A tagged scalar's footprint is empty. -/
theorem Footprint.not_of_isScalar {H : LeanHeap} {w c : Nat} (hw : IsScalar w) :
    ¬ Footprint H w c := by
  intro hc
  induction hc with
  | root h => exact h.2 (h.1 ▸ hw)
  | edge _ _ _ ih => exact ih

/-! ## Shapes through a release -/

/-- A drop changes only counts of what survives it. -/
theorem DropBy.sameShape_of_live {fd : Int → Option Int} {w c : Nat} {V V' : AllocView}
    {rd rd' : ByteReader} (h : DropBy fd w V rd (.ok (V', rd'))) (hc : (V'.heap c).isSome) :
    SameShape V.heap V'.heap c := by
  obtain ⟨o, -, h⟩ := h
  split at h
  · split at h
    · obtain ⟨rfl, -⟩ := h; rfl
    · obtain ⟨o', -, rfl, -, -⟩ := h
      simp only [SameShape, LeanHeap.setRc]; split
      · subst c; cases V.heap w <;> rfl
      · rfl
  · obtain ⟨F, H', hdel, rfl, -⟩ := h
    cases hco : V.heap c with
    | none => simp [hdel.absent c hco] at hc
    | some oc =>
      by_cases hF : c ∈ F
      · simp [hdel.freed c hF] at hc
      · obtain ⟨rc', -, h'⟩ := hdel.survivors c oc hco hF
        simp [SameShape, hco, h']

/-- What survives a closure's release, other than the closure, keeps its
shape. -/
theorem ReleaseClosure.sameShape_of_live {f c : Nat} {V V₁ : AllocView} {rd rd₁ : ByteReader}
    (h : ReleaseClosure f V rd V₁ rd₁) (hcf : c ≠ f) (hc : (V₁.heap c).isSome) :
    SameShape V.heap V₁.heap c := by
  obtain ⟨hdr, fn, ar, fixed, -, h⟩ := h
  split at h
  · obtain ⟨o, n, -, -, rfl, -⟩ := h
    simp [SameShape, AllocView.freeObj, LeanHeap.erase, hcf]
  · obtain ⟨V₂, rd₂, hinc, hdec⟩ := h
    exact (IncEach.sameShape hinc c).trans (DropBy.sameShape_of_live hdec hc)

/-- Releasing a single-threaded closure (not among its own fixed
arguments) keeps the shape of every other object. -/
theorem ReleaseClosure.sameShape_of_st {f c : Nat} {V V₁ : AllocView} {rd rd₁ : ByteReader}
    {hdr : ObjHdr} {fn ar : Nat} {fixed : List Nat} (ho : V.heap f = some (hdr, .closure fn ar fixed))
    (hpos : 0 < hdr.rc) (hself : f ∉ fixed) (h : ReleaseClosure f V rd V₁ rd₁) (hcf : c ≠ f) :
    SameShape V.heap V₁.heap c := by
  obtain ⟨hdr', fn', ar', fixed', ho', h⟩ := h
  rw [ho] at ho'; cases ho'
  split at h
  · obtain ⟨o, n, -, -, rfl, -⟩ := h
    simp [SameShape, AllocView.freeObj, LeanHeap.erase, hcf]
  · rename_i hrc
    obtain ⟨V₂, rd₂, hinc, hdec⟩ := h
    have hcount : (ObjBody.closure fn ar fixed).refs.count f = 0 := by
      simp only [ObjBody.refs, ObjBody.fields]
      exact List.count_eq_zero.mpr fun hm => hself (List.mem_filter.mp hm).1
    have hf2 : V₂.heap f = some (hdr, .closure fn ar fixed) := by
      rw [hinc.1]; simp [ho, hcount, incIter]
    obtain ⟨o, ho2, hd⟩ := hdec
    rw [hf2] at ho2; cases ho2
    simp only [decRef_st (show 1 < hdr.rc by omega)] at hd
    refine (IncEach.sameShape hinc c).trans ?_
    split at hd
    · obtain ⟨rfl, -⟩ := hd; rfl
    · obtain ⟨o', -, rfl, -, -⟩ := hd
      simp [LeanHeap.setRc, hcf]

/-- `IsFun` reads only the closure's shape. -/
theorem IsFun.of_sameShape {α β : Type} [LeanRepr α] [LeanRepr β] {S : CodeSpecs} {H H' : LeanHeap}
    {w : Nat} {g : α → β} (hs : SameShape H H' w) (h : IsFun S H w g) : IsFun S H' w g := by
  obtain ⟨hp, hdr, fn, fixed, spec, ho, ht, hsc, hS, ha, hc⟩ := h
  obtain ⟨hdr', ho', ht', -⟩ := hs.some ho
  exact ⟨hp, hdr', fn, fixed, spec, ho', ht'.trans ht, hsc, hS, ha, hc⟩

/-- `IsFun2` reads only the closure's shape. -/
theorem IsFun2.of_sameShape {α β γ : Type} [LeanRepr α] [LeanRepr β] [LeanRepr γ] {S : CodeSpecs}
    {H H' : LeanHeap} {w : Nat} {g : α → β → γ} (hs : SameShape H H' w) (h : IsFun2 S H w g) :
    IsFun2 S H' w g := by
  obtain ⟨hp, hdr, fn, fixed, spec, ho, ht, hsc, hS, ha, hc⟩ := h
  obtain ⟨hdr', ho', ht', -⟩ := hs.some ho
  exact ⟨hp, hdr', fn, fixed, spec, ho', ht'.trans ht, hsc, hS, ha, hc⟩

/-! ## Unfolding `Apply` by arm -/

/-- `ApplyAux` on a closure, by the arm `applyCase` picks. -/
theorem applyAux_closure {S : CodeSpecs} {E : RuntimeEnv} {fuel f : Nat} {args : List Nat}
    {V : AllocView} {rd : ByteReader} {out : Outcome (Nat × AllocView × ByteReader)} {hdr : ObjHdr}
    {fn ar : Nat} {fixed : List Nat} (ho : V.heap f = some (hdr, .closure fn ar fixed)) (hp : ¬ IsScalar f) :
    ApplyAux S E (fuel + 1) f args V rd out ↔
      match applyCase fixed.length ar args.length with
      | .under => FixArgs E f args V rd out
      | .exact =>
        ∃ spec, S fn = some spec ∧ ∃ V₁ rd₁, ReleaseClosure f V rd V₁ rd₁ ∧
          spec.Pre (fixed ++ args) V₁ rd₁ ∧ spec.Post (fixed ++ args) V₁ rd₁ out
      | .over releaseFirst =>
        ∃ spec, S fn = some spec ∧ ∃ n V₀ rd₀, OverCall releaseFirst f hdr fn ar fixed n V rd V₀ rd₀ ∧
          spec.Pre (fixed ++ args.take (ar - fixed.length)) V₀ rd₀ ∧
          ((spec.Post (fixed ++ args.take (ar - fixed.length)) V₀ rd₀ .abort ∧ out = .abort) ∨
           ∃ g V₂ rd₂ V₃ rd₃, spec.Post (fixed ++ args.take (ar - fixed.length)) V₀ rd₀ (.ok (g, V₂, rd₂)) ∧
             OverReturn releaseFirst f hdr n rd₀ V₂ rd₂ V₃ rd₃ ∧
             ApplyAux S E fuel g (args.drop (ar - fixed.length)) V₃ rd₃ out) := by
  simp only [ApplyAux]
  rw [ite_eq_right_of_eq_false _ _ (eq_false hp)]
  constructor
  · rintro ⟨hdr', fn', ar', fixed', ho', h⟩
    rw [ho] at ho'; cases ho'; exact h
  · exact fun h => ⟨hdr, fn, ar, fixed, ho, h⟩

/-- An under-application is `fix_args`. -/
theorem Apply.under_iff {S : CodeSpecs} {E : RuntimeEnv} {f : Nat} {args : List Nat} {V : AllocView}
    {rd : ByteReader} {out : Outcome (Nat × AllocView × ByteReader)} {hdr : ObjHdr} {fn ar : Nat}
    {fixed : List Nat} (ho : V.heap f = some (hdr, .closure fn ar fixed)) (hp : ¬ IsScalar f)
    (hargs : args ≠ []) (hlt : fixed.length + args.length < ar) :
    Apply S E f args V rd out ↔ FixArgs E f args V rd out := by
  have hcase : applyCase fixed.length ar args.length = .under := by simp [applyCase, hlt]
  unfold Apply
  rw [applyAux_closure ho hp, hcase]
  exact ⟨fun h => h.2, fun h => ⟨hargs, h⟩⟩

/-- A saturated application releases the closure, then calls its code. -/
theorem Apply.exact {S : CodeSpecs} {E : RuntimeEnv} {f : Nat} {args : List Nat} {V : AllocView}
    {rd : ByteReader} {out : Outcome (Nat × AllocView × ByteReader)} {hdr : ObjHdr} {fn ar : Nat}
    {fixed : List Nat} (ho : V.heap f = some (hdr, .closure fn ar fixed)) (hp : ¬ IsScalar f)
    (heq : fixed.length + args.length = ar) (h : Apply S E f args V rd out) :
    ∃ spec, S fn = some spec ∧ ∃ V₁ rd₁, ReleaseClosure f V rd V₁ rd₁ ∧
      spec.Pre (fixed ++ args) V₁ rd₁ ∧ spec.Post (fixed ++ args) V₁ rd₁ out := by
  have hcase : applyCase fixed.length ar args.length = .exact := by simp [applyCase, heq]
  have h := (applyAux_closure ho hp).mp h.2
  rw [hcase] at h; exact h

/-- An over-application, compositionally: the code is called, from the
state `OverCall` gives and within its spec's domain, with the fixed
arguments and the `k` new ones it takes; it aborts, or it returns `g`,
and after `OverReturn` the result of the whole application is that of
applying `g` to the remaining arguments (with `ApplyAux`'s fuel
`args.length`; `Apply.over_one` gives `Apply` when `k = 1`). -/
theorem Apply.over {S : CodeSpecs} {E : RuntimeEnv} {f : Nat} {args : List Nat} {V : AllocView}
    {rd : ByteReader} {out : Outcome (Nat × AllocView × ByteReader)} {hdr : ObjHdr} {fn ar : Nat}
    {fixed : List Nat} (ho : V.heap f = some (hdr, .closure fn ar fixed)) (hp : ¬ IsScalar f)
    (hgt : ar < fixed.length + args.length) (h : Apply S E f args V rd out) :
    ∃ spec, S fn = some spec ∧ ∃ n V₀ rd₀,
      OverCall (decide (Layout.closureMaxArgs < args.length)) f hdr fn ar fixed n V rd V₀ rd₀ ∧
      spec.Pre (fixed ++ args.take (ar - fixed.length)) V₀ rd₀ ∧
      ((spec.Post (fixed ++ args.take (ar - fixed.length)) V₀ rd₀ .abort ∧ out = .abort) ∨
       ∃ g V₂ rd₂ V₃ rd₃, spec.Post (fixed ++ args.take (ar - fixed.length)) V₀ rd₀ (.ok (g, V₂, rd₂)) ∧
         OverReturn (decide (Layout.closureMaxArgs < args.length)) f hdr n rd₀ V₂ rd₂ V₃ rd₃ ∧
         ApplyAux S E args.length g (args.drop (ar - fixed.length)) V₃ rd₃ out) := by
  have hcase : applyCase fixed.length ar args.length =
      .over (decide (Layout.closureMaxArgs < args.length)) := by
    simp only [applyCase, show ¬ fixed.length + args.length < ar by omega,
      show ¬ fixed.length + args.length = ar by omega, ↓reduceIte]
  have h := (applyAux_closure ho hp).mp h.2
  rw [hcase] at h; exact h

/-- An over-application of a closure missing one argument: the code is
called with the first argument, and the result is applied to the rest,
by `Apply` itself. -/
theorem Apply.over_one {S : CodeSpecs} {E : RuntimeEnv} {f a : Nat} {rest : List Nat}
    {V : AllocView} {rd : ByteReader} {out : Outcome (Nat × AllocView × ByteReader)} {hdr : ObjHdr}
    {fn : Nat} {fixed : List Nat} (ho : V.heap f = some (hdr, .closure fn (fixed.length + 1) fixed))
    (hp : ¬ IsScalar f) (hrest : rest ≠ []) (h : Apply S E f (a :: rest) V rd out) :
    ∃ spec, S fn = some spec ∧ ∃ n V₀ rd₀,
      OverCall (decide (Layout.closureMaxArgs < rest.length + 1)) f hdr fn (fixed.length + 1) fixed n
        V rd V₀ rd₀ ∧
      spec.Pre (fixed ++ [a]) V₀ rd₀ ∧
      ((spec.Post (fixed ++ [a]) V₀ rd₀ .abort ∧ out = .abort) ∨
       ∃ g V₂ rd₂ V₃ rd₃, spec.Post (fixed ++ [a]) V₀ rd₀ (.ok (g, V₂, rd₂)) ∧
         OverReturn (decide (Layout.closureMaxArgs < rest.length + 1)) f hdr n rd₀ V₂ rd₂ V₃ rd₃ ∧
         Apply S E g rest V₃ rd₃ out) := by
  have hlen : 0 < rest.length := List.length_pos_iff.mpr hrest
  have h := Apply.over ho hp (by simp; omega) h
  simp only [List.length_cons, show fixed.length + 1 - fixed.length = 1 by omega, List.take_succ_cons,
    List.take_zero, List.drop_succ_cons, List.drop_zero] at h
  obtain ⟨spec, hs, n, V₀, rd₀, hc, hpre, hpost⟩ := h
  refine ⟨spec, hs, n, V₀, rd₀, hc, hpre, ?_⟩
  rcases hpost with hab | ⟨g, V₂, rd₂, V₃, rd₃, hp', hr, ha⟩
  · exact .inl hab
  · exact .inr ⟨g, V₂, rd₂, V₃, rd₃, hp', hr, hrest, ha⟩

/-- A tagged-scalar `f` (an erased function) drops its arguments and is
its own result. -/
theorem Apply.scalar {S : CodeSpecs} {E : RuntimeEnv} {f r : Nat} {args : List Nat} {V V' : AllocView}
    {rd rd' : ByteReader} (hf : IsScalar f) (h : Apply S E f args V rd (.ok (r, V', rd'))) :
    r = f ∧ DecEach args V rd V' rd' := by
  obtain ⟨-, h⟩ := h
  simp only [ApplyAux] at h
  rw [ite_eq_left_of_eq_true _ _ (eq_true hf)] at h
  exact h

/-- Dropping tagged scalars does nothing. -/
theorem DecEach.scalars {args : List Nat} {V V' : AllocView} {rd rd' : ByteReader}
    (hs : ∀ a ∈ args, IsScalar a) : DecEach args V rd V' rd' ↔ V' = V ∧ rd' = rd := by
  induction args with
  | nil => simp [DecEach, eq_comm]
  | cons a as ih =>
    simp only [DecEach, hs a (by simp), ↓reduceIte]
    exact ih fun b hb => hs b (by simp [hb])

/-- `lean_apply_n` on an erased function, within `ApplyErasedPre`, has
exactly one outcome: `f`, with nothing changed. -/
theorem applyErased_satisfiable {S : CodeSpecs} {E : RuntimeEnv} {f : Nat} {args : List Nat}
    {V : AllocView} {rd : ByteReader} (hpre : ApplyErasedPre f args) :
    Apply S E f args V rd (.ok (f, V, rd)) ∧
      ∀ out, Apply S E f args V rd out → out = .ok (f, V, rd) := by
  obtain ⟨hf, -, hne, -, hs'⟩ := hpre
  have hs : ∀ a ∈ args, IsScalar a := fun a ha => (hs' a ha).1
  have hun : ∀ out, Apply S E f args V rd out ↔
      match out with
      | .abort => False
      | .ok (r, V', rd') => r = f ∧ DecEach args V rd V' rd' := by
    intro out
    unfold Apply
    simp only [ApplyAux]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hf)]
    exact ⟨fun h => h.2, fun h => ⟨hne, h⟩⟩
  refine ⟨(hun _).mpr ⟨rfl, (DecEach.scalars hs).mpr ⟨rfl, rfl⟩⟩, fun out h => ?_⟩
  have h := (hun out).mp h
  match out, h with
  | .ok (r, V', rd'), ⟨hr, hd⟩ =>
    obtain ⟨rfl, rfl⟩ := (DecEach.scalars hs).mp hd
    rw [hr]

/-! ## Under-application -/

/-- `fix_args`'s result: a fresh closure object `r` (apart from `f`),
holding `f`'s function and arity, and `f`'s fixed arguments followed by
the new ones, in the heap after `f`'s release, unless that release freed
it. -/
theorem FixArgs.result_of_live {E : RuntimeEnv} {f r : Nat} {args : List Nat} {V V' : AllocView}
    {rd rd' : ByteReader} {hdr : ObjHdr} {fn ar : Nat} {fixed : List Nat}
    (ho : V.heap f = some (hdr, .closure fn ar fixed)) (h : FixArgs E f args V rd (.ok (r, V', rd'))) :
    IsObjPtr r ∧ r ≠ f ∧ ((V'.heap r).isSome →
      ∃ hdr', V'.heap r = some (hdr', .closure fn ar (fixed ++ args)) ∧ hdr'.tag = Layout.tagClosure) := by
  obtain ⟨hdr₁, fn₁, ar₁, fixed₁, ho₁, hfresh, rd₁, -, -, hrel⟩ := h
  rw [ho] at ho₁; cases ho₁
  obtain ⟨hn, -, ⟨hr0, hr8, hrb⟩, hap, -, -⟩ := hfresh
  have hrf : r ≠ f := by
    intro e
    have := hap f _ ho
    rw [← e] at this
    simp only [Obj.extent, Layout.closureObjsOff] at this hn; omega
  refine ⟨⟨hr0, hr8, by simp only [addrSpace] at hrb; omega⟩, hrf, fun hlive => ?_⟩
  have hs := hrel.sameShape_of_live hrf hlive
  have hnew : (V.addObj r (fixArgsObj fn ar (fixed ++ args))).heap r =
      some (⟨1, objectCsSz, 0, Layout.tagClosure⟩, .closure fn ar (fixed ++ args)) := by
    simp [AllocView.addObj, LeanHeap.set, fixArgsObj]
  obtain ⟨hdr', ho', ht, -⟩ := hs.some hnew
  exact ⟨hdr', ho', ht⟩

/-- `fix_args` of a single-threaded closure (not among its own fixed
arguments): the new closure is in the heap after the release. -/
theorem FixArgs.result {E : RuntimeEnv} {f r : Nat} {args : List Nat} {V V' : AllocView}
    {rd rd' : ByteReader} {hdr : ObjHdr} {fn ar : Nat} {fixed : List Nat}
    (ho : V.heap f = some (hdr, .closure fn ar fixed)) (hpos : 0 < hdr.rc) (hself : f ∉ fixed)
    (h : FixArgs E f args V rd (.ok (r, V', rd'))) :
    IsObjPtr r ∧ r ≠ f ∧
      ∃ hdr', V'.heap r = some (hdr', .closure fn ar (fixed ++ args)) ∧ hdr'.tag = Layout.tagClosure := by
  obtain ⟨hp, hrf, himp⟩ := FixArgs.result_of_live ho h
  refine ⟨hp, hrf, himp ?_⟩
  obtain ⟨hdr₁, fn₁, ar₁, fixed₁, ho₁, -, rd₁, -, -, hrel⟩ := h
  rw [ho] at ho₁; cases ho₁
  have hf₁ : (V.addObj r (fixArgsObj fn ar (fixed ++ args))).heap f = some (hdr, .closure fn ar fixed) := by
    simp [AllocView.addObj, LeanHeap.set, Ne.symm hrf, ho]
  have hs := hrel.sameShape_of_st hf₁ hpos hself hrf
  have hnew : (V.addObj r (fixArgsObj fn ar (fixed ++ args))).heap r =
      some (⟨1, objectCsSz, 0, Layout.tagClosure⟩, .closure fn ar (fixed ++ args)) := by
    simp [AllocView.addObj, LeanHeap.set, fixArgsObj]
  obtain ⟨hdr', ho', -⟩ := hs.some hnew
  simp [ho']

/-- `Accepts2` with a tagged-scalar first argument, fixed, is `Accepts1`
for the second. -/
theorem CodeSpec.accepts1_of_accepts2 {α β : Type} [LeanRepr α] [LeanRepr β] {spec : CodeSpec}
    {fixed : List Nat} {x : α} {a : Nat} (h : spec.Accepts2 (α := α) (β := β) fixed)
    (hx : LeanRepr.Dom x) (ha : ScalarArg x a) : spec.Accepts1 (α := β) (fixed ++ [a]) := by
  obtain ⟨need, hat, h⟩ := h
  have e : ∀ bw, fixed ++ [a] ++ [bw] = fixed ++ [a, bw] := by simp
  refine ⟨need x, fun y bw V rd ext own hy hb hlive hok => ?_, fun y bw V rd ext own hy hb hlive hok => ?_⟩
  · rw [e] at hok
    obtain ⟨aw, bw, V, rd, ext, own, -, hb, -, hlive, ⟨hV, hS, hdead, hle, hcnt⟩, hroom⟩ :=
      hat x y a bw V rd ext own hx hy (ha.2 _) hb (fun hn => absurd ha.1 hn) hlive hok
    refine ⟨bw, V, rd, ext, own, hb, hlive, ⟨hV, hS, hdead, hle, fun w hw => ?_⟩, hroom⟩
    have ha0 : [a].count w = 0 := List.count_eq_zero.mpr fun hm => hw (by
      simp only [List.mem_singleton] at hm; exact hm ▸ ha.1)
    have := hcnt w hw
    simp only [List.count_append, List.count_cons, List.count_nil] at this ⊢
    simp only [List.count_singleton] at ha0
    omega
  · rw [e] at hok ⊢
    exact h x y a bw V rd ext own hx hy (ha.2 _) hb (fun hn => absurd ha.1 hn) hlive hok

/-- `Computes2` with a tagged-scalar first argument representing `x`,
fixed, is `Computes1` for `g x`. -/
theorem CodeSpec.computes1_of_computes2 {α β γ : Type} [LeanRepr α] [LeanRepr β] [LeanRepr γ]
    {spec : CodeSpec} {fixed : List Nat} {g : α → β → γ} {x : α} {a : Nat}
    (h : spec.Computes2 fixed g) (hx : LeanRepr.Dom x) (ha : ScalarArg x a) :
    spec.Computes1 (fixed ++ [a]) (g x) := by
  intro y bw V rd r V' rd' hy hb hpost
  have e : fixed ++ [a] ++ [bw] = fixed ++ [a, bw] := by simp
  rw [e] at hpost
  exact h x y a bw V rd r V' rd' hx hy (ha.2 _) hb hpost

/-- The partially applied function, unless the release freed the new
closure: `lean_apply_1(f, a)` on a closure representing
`g : α → β → γ` and a tagged scalar representing `x` returns a closure
representing `g x`. -/
theorem applyUnder_of_live {α β γ : Type} [LeanRepr α] [LeanRepr β] [LeanRepr γ] {S : CodeSpecs}
    {E : RuntimeEnv} {V V' : AllocView} {rd rd' : ByteReader} {f a r : Nat} {g : α → β → γ} {x : α}
    (hf : IsFun2 S V.heap f g) (hx : LeanRepr.Dom x) (ha : ScalarArg x a)
    (h : Apply1 S E f a V rd (.ok (r, V', rd'))) (hlive : (V'.heap r).isSome) :
    IsFun S V'.heap r (g x) := by
  obtain ⟨hp, hdr, fn, fixed, spec, ho, -, hsc, hs, hacc, hcomp⟩ := hf
  have h := (Apply.under_iff ho hp.not_isScalar (by simp) (by simp)).mp h
  obtain ⟨hrp, -, himp⟩ := FixArgs.result_of_live ho h
  obtain ⟨hdr', ho', ht⟩ := himp hlive
  have e : fixed.length + 2 = (fixed ++ [a]).length + 1 := by simp
  rw [e] at ho'
  refine ⟨hrp, hdr', fn, fixed ++ [a], spec, ho', ht, fun c hc => ?_, hs,
    CodeSpec.accepts1_of_accepts2 hacc hx ha, CodeSpec.computes1_of_computes2 hcomp hx ha⟩
  rcases List.mem_append.mp hc with hc | hc
  · exact hsc c hc
  · simp only [List.mem_singleton] at hc; subst hc; exact ha.1

/-- Under-application represents the partially applied function:
`lean_apply_1(f, a)` on a single-threaded closure representing
`g : α → β → γ` (`IsFun2`, missing two arguments) and a tagged scalar
representing `x` returns a fresh closure representing `g x`. -/
theorem applyUnder_correct {α β γ : Type} [LeanRepr α] [LeanRepr β] [LeanRepr γ] {S : CodeSpecs}
    {E : RuntimeEnv} {V V' : AllocView} {rd rd' : ByteReader} {f a r : Nat} {g : α → β → γ} {x : α}
    (hf : IsFun2 S V.heap f g) (hx : LeanRepr.Dom x) (ha : ScalarArg x a)
    (hst : ∀ hdr fn ar fixed, V.heap f = some (hdr, .closure fn ar fixed) → 0 < hdr.rc)
    (h : Apply1 S E f a V rd (.ok (r, V', rd'))) : IsFun S V'.heap r (g x) := by
  refine applyUnder_of_live hf hx ha h ?_
  obtain ⟨hp, hdr, fn, fixed, spec, ho, -, hsc, -⟩ := hf
  have hself : f ∉ fixed := fun hm => hp.not_isScalar (hsc f hm)
  have h := (Apply.under_iff ho hp.not_isScalar (by simp) (by simp)).mp h
  obtain ⟨-, -, hdr', ho', -⟩ := FixArgs.result ho (hst _ _ _ _ ho) hself h
  simp [ho']

/-! ## Tagged-scalar and erased arguments -/

/-- `lean_apply_1(f, a)` on a closure representing `g` and a tagged
scalar representing `x` returns the representation of `g x`, whatever
`f`'s count: a tagged scalar's representation survives any release. -/
theorem apply1_scalar {α β : Type} [LeanRepr α] [LeanRepr β] {S : CodeSpecs} {E : RuntimeEnv}
    {V V' : AllocView} {rd rd' : ByteReader} {f a r : Nat} {g : α → β} {x : α}
    (hf : IsFun S V.heap f g) (hx : LeanRepr.Dom x) (ha : ScalarArg x a)
    (h : Apply1 S E f a V rd (.ok (r, V', rd'))) : LeanRepr.boxed V'.heap (g x) r := by
  obtain ⟨V₁, rd₁, -, himp⟩ := apply1_of_release hf hx h
  exact himp (ha.2 _)

/-- Applying a closure to an erased argument: `lean_apply_1(f,
lean_box(0))`, on a closure representing `g` whose parameter is erased
(`LeanRepr.erased`), returns the representation of `g x` for every `x`. -/
theorem apply1_erased {α β : Type} [LeanRepr β] {S : CodeSpecs} {E : RuntimeEnv}
    {V V' : AllocView} {rd rd' : ByteReader} {f r : Nat} {g : α → β}
    (hf : @IsFun α β (LeanRepr.erased α) _ S V.heap f g)
    (h : Apply1 S E f (box 0) V rd (.ok (r, V', rd'))) (x : α) : LeanRepr.boxed V'.heap (g x) r :=
  @apply1_scalar α β (LeanRepr.erased α) _ S E V V' rd rd' f (box 0) r g x hf trivial
    (scalarArg_erased x) h

/-! ## Saturated application of two arguments -/

/-- `lean_apply_2(f, a, b)` on a closure representing `g : α → β → γ`
and tagged scalars representing `x` and `y` returns the representation
of `g x y`. -/
theorem apply2_correct {α β γ : Type} [LeanRepr α] [LeanRepr β] [LeanRepr γ] {S : CodeSpecs}
    {E : RuntimeEnv} {V V' : AllocView} {rd rd' : ByteReader} {f a b r : Nat} {g : α → β → γ}
    {x : α} {y : β} (hf : IsFun2 S V.heap f g) (hx : LeanRepr.Dom x) (hy : LeanRepr.Dom y)
    (ha : ScalarArg x a) (hb : ScalarArg y b) (h : Apply S E f [a, b] V rd (.ok (r, V', rd'))) :
    LeanRepr.boxed V'.heap (g x y) r := by
  obtain ⟨hp, hdr, fn, fixed, spec, ho, -, -, hs, -, hcomp⟩ := hf
  obtain ⟨spec', hs', V₁, rd₁, -, -, hpost⟩ := Apply.exact ho hp.not_isScalar (by simp) h
  rw [hs] at hs'; cases hs'
  exact hcomp x y a b V₁ rd₁ r V' rd' hx hy (ha.2 _) (hb.2 _) hpost

/-! ## Over-application -/

/-- `IsFun` without `Accepts1`: a closure missing one argument, with
tagged-scalar captures, whose code computes `g` (`Computes1`). The
over-application theorems need only this, and `IsFun.computesAt` gives
it from an `IsFun` (which a code allocating its result can meet, since
`Accepts1` lets it abort when out of memory). -/
def ComputesAt {α β : Type} [LeanRepr α] [LeanRepr β] (S : CodeSpecs) (H : LeanHeap) (w : Nat)
    (g : α → β) : Prop :=
  IsObjPtr w ∧ ∃ hdr fn fixed spec, H w = some (hdr, .closure fn (fixed.length + 1) fixed) ∧
    hdr.tag = Layout.tagClosure ∧ (∀ c ∈ fixed, IsScalar c) ∧ S fn = some spec ∧
    spec.Computes1 fixed g

theorem IsFun.computesAt {α β : Type} [LeanRepr α] [LeanRepr β] {S : CodeSpecs} {H : LeanHeap}
    {w : Nat} {g : α → β} (h : IsFun S H w g) : ComputesAt S H w g := by
  obtain ⟨hp, hdr, fn, fixed, spec, ho, ht, hsc, hs, -, hc⟩ := h
  exact ⟨hp, hdr, fn, fixed, spec, ho, ht, hsc, hs, hc⟩

/-- Over-application of a closure computing `g` (`ComputesAt`), with a
tagged scalar representing `x` first: the code returns a word `w`
representing `g x` in the heap it returns (`Computes1`, from whatever
state `OverCall` called it in), and the application's result is that of
applying `w` to the rest, after `f`'s release. That release leaves the
heap as the code returned it (through `lean_apply_m`, which released `f`
before the call, or for an exclusive `f`, whose retired block is freed),
or drops a shared `f`. -/
theorem apply_over1 {α δ : Type} [LeanRepr α] [LeanRepr δ] {S : CodeSpecs} {E : RuntimeEnv}
    {V : AllocView} {rd : ByteReader} {f a : Nat} {rest : List Nat} {g : α → δ} {x : α}
    {out : Nat × AllocView × ByteReader}
    (hf : ComputesAt S V.heap f g) (hx : LeanRepr.Dom x) (ha : ScalarArg x a) (hrest : rest ≠ [])
    (h : Apply S E f (a :: rest) V rd (.ok out)) :
    ∃ w V₂ rd₂ V₃ rd₃, LeanRepr.boxed V₂.heap (g x) w ∧
      (V₃.heap = V₂.heap ∨ DecRef f V₂ rd₂ (.ok (V₃, rd₃))) ∧ Apply S E w rest V₃ rd₃ (.ok out) := by
  obtain ⟨hp, hdr, fn, fixed, spec, ho, -, -, hs, hcomp⟩ := hf
  obtain ⟨spec', hs', n, V₀, rd₀, -, -, hpost⟩ := Apply.over_one ho hp.not_isScalar hrest h
  rw [hs] at hs'; cases hs'
  rcases hpost with ⟨-, hab⟩ | ⟨w, V₂, rd₂, V₃, rd₃, hpost, hret, happ⟩
  · cases hab
  refine ⟨w, V₂, rd₂, V₃, rd₃, hcomp x a V₀ rd₀ w V₂ rd₂ hx (ha.2 _) hpost, ?_, happ⟩
  unfold OverReturn at hret
  split at hret
  · exact .inl (by rw [hret.1])
  · split at hret
    · obtain ⟨-, -, rfl, -⟩ := hret; exact .inl rfl
    · exact .inr hret

/-- A successful application of a non-scalar word starts from a live
closure. -/
theorem Apply.closure_of_ok {S : CodeSpecs} {E : RuntimeEnv} {f : Nat} {args : List Nat}
    {V : AllocView} {rd : ByteReader} {out : Nat × AllocView × ByteReader} (hp : ¬ IsScalar f)
    (h : Apply S E f args V rd (.ok out)) : (V.heap f).isSome := by
  obtain ⟨-, h⟩ := h
  simp only [ApplyAux] at h
  rw [ite_eq_right_of_eq_false _ _ (eq_false hp)] at h
  obtain ⟨hdr, fn, ar, fixed, ho, -⟩ := h
  simp [ho]

/-- Over-application of two arguments to a closure missing one, whose
code returns a function value (`LeanRepr.ofCode`): `lean_apply_2(f, a,
b)` (`apply_oversat`), on a closure computing `g : α → β → γ` this way
(`ComputesAt`) and tagged scalars representing `x` and `y`, returns the
representation of `g x y`, whatever `f`'s count. A shared `f` is dropped
after the call, which could free the closure the code returned (the
code's spec does not exclude it); a successful application of that
closure shows it was not freed. -/
theorem apply_over2_correct {α β γ : Type} [LeanRepr α] [LeanRepr β] [LeanRepr γ] {S : CodeSpecs}
    {E : RuntimeEnv} {V V' : AllocView} {rd rd' : ByteReader} {f a b r : Nat} {g : α → β → γ}
    {x : α} {y : β} (hf : @ComputesAt α (β → γ) _ (LeanRepr.ofCode S) S V.heap f g)
    (hx : LeanRepr.Dom x) (hy : LeanRepr.Dom y) (ha : ScalarArg x a) (hb : ScalarArg y b)
    (h : Apply S E f [a, b] V rd (.ok (r, V', rd'))) : LeanRepr.boxed V'.heap (g x y) r := by
  obtain ⟨w, V₂, rd₂, V₃, rd₃, hw, hrel, happ⟩ :=
    @apply_over1 α (β → γ) _ (LeanRepr.ofCode S) S E V rd f a [b] g x _ hf hx ha (by simp) h
  have hw : IsFun S V₂.heap w (g x) := hw
  have hw₃ : IsFun S V₃.heap w (g x) := by
    rcases hrel with he | hdec
    · rw [he]; exact hw
    · exact IsFun.of_sameShape
        (DropBy.sameShape_of_live hdec (Apply.closure_of_ok hw.not_isScalar happ)) hw
  exact apply1_scalar hw₃ hy hb happ

end LeanObjectModel
