/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.Closure

/-!
# Applications at every arity (milestone 5)

`lean_apply_n` beyond the saturated case of `apply1_correct`, for
tagged-scalar arguments (`ScalarArg`), whose representation reads no
heap. The closures' captures may be heap objects. A release keeps the
capture invariant (`ReleaseClosure.capture_of`) when the closure is not
multi-threaded and, when exclusive, unreferenced (`OwnsRef.noRefsTo`
gives this from the domains' sound counts), or when its captures are
tagged scalars, at any count; so the theorems whose application releases
the closure before its code runs (`applyUnder_correct`, `apply1_scalar`,
`apply1_erased`, `apply2_correct`, and `apply_over1` through
`lean_apply_m`) ask for one of these. `apply_over2_correct`
(`apply_oversat`, which releases after the call) asks neither: it starts
from the caller's entry state, which gives an exclusive closure's
unreferencedness, and the first call's summary gives the state the
returned closure is applied from, at any count. Every
theorem that asks an exclusive closure to be unreferenced also accepts
tagged-scalar captures instead. `apply2_of_release` and `applyUnder_of_live` cover
any count, given capture preservation or tagged-scalar captures:

- under-application (`fix_args`, which runs no code): `Apply.under`
  unfolds `Apply` to `FixArgs`; `FixArgs.result` finds the new closure,
  with the old fixed arguments followed by the new ones, in the heap
  after `f`'s release; `applyUnder_correct` shows that applying a closure
  representing `g : α → β → γ` (`IsFun2`) to one argument representing
  `x` returns a closure representing `g x` (`IsFun`), when what the
  captures reach is live and well-formed;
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
  `IsFun` without `Accepts1` and `ClosureRealizable`)
  and `apply_over2_correct` to two tagged-scalar arguments through
  `apply_oversat`, with the code's result representing `g x` as a
  function value (`LeanRepr.ofCode`). `apply_over2_correct` starts from
  the caller's entry state on the closure and both arguments: the first
  call's entry is the caller's with the block retired or the fixed
  arguments incremented, its legal run's summary (`CallPost.summary`)
  carries the returned closure, live, through the release after the
  call (`OverReturn`), and `apply1_callPost_of` then applies it at any
  count. Not covered: `lean_apply_m` (more than 16 arguments) and a heap
  second argument.

`IsFun2`'s saturated application is `apply2_correct`.
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile}

/-! ## Tagged-scalar arguments -/

/-- The word `w` is a tagged scalar that represents `x` in every heap
(a scalar type's boxed value, a small `Nat`, an erased argument). -/
def ScalarArg {α : Type} [LeanRepr α] (x : α) (w : Nat) : Prop :=
  IsScalar w ∧ ∀ H, LeanRepr.boxed H x w

/-- `lean_box(0)` represents every value of an erased type. -/
theorem scalarArg_erased {α : Type} (x : α) : @ScalarArg α (LeanRepr.erased α) x (box 0) :=
  ⟨box_isScalar 0, fun _ => rfl⟩

/-! ## Unfolding `Apply` by arm -/

/-- `ApplyAux` on a closure, by the arm `applyCase` picks. -/
theorem applyAux_closure {S : CodeSpecs} {E : RuntimeEnv A} {fuel f : Nat} {args : List Nat}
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
theorem Apply.under_iff {S : CodeSpecs} {E : RuntimeEnv A} {f : Nat} {args : List Nat} {V : AllocView}
    {rd : ByteReader} {out : Outcome (Nat × AllocView × ByteReader)} {hdr : ObjHdr} {fn ar : Nat}
    {fixed : List Nat} (ho : V.heap f = some (hdr, .closure fn ar fixed)) (hp : ¬ IsScalar f)
    (hargs : args ≠ []) (hlt : fixed.length + args.length < ar) :
    Apply S E f args V rd out ↔ FixArgs E f args V rd out := by
  have hcase : applyCase fixed.length ar args.length = .under := by simp [applyCase, hlt]
  unfold Apply
  rw [applyAux_closure ho hp, hcase]
  exact ⟨fun h => h.2, fun h => ⟨hargs, h⟩⟩

/-- A saturated application releases the closure, then calls its code. -/
theorem Apply.exact {S : CodeSpecs} {E : RuntimeEnv A} {f : Nat} {args : List Nat} {V : AllocView}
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
theorem Apply.over {S : CodeSpecs} {E : RuntimeEnv A} {f : Nat} {args : List Nat} {V : AllocView}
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
theorem Apply.over_one {S : CodeSpecs} {E : RuntimeEnv A} {f a : Nat} {rest : List Nat}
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
theorem Apply.scalar {S : CodeSpecs} {E : RuntimeEnv A} {f r : Nat} {args : List Nat} {V V' : AllocView}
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
theorem applyErased_satisfiable {S : CodeSpecs} {E : RuntimeEnv A} {f : Nat} {args : List Nat}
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
theorem FixArgs.result_of_live {E : RuntimeEnv A} {f r : Nat} {args : List Nat} {V V' : AllocView}
    {rd rd' : ByteReader} {hdr : ObjHdr} {fn ar : Nat} {fixed : List Nat}
    (ho : V.heap f = some (hdr, .closure fn ar fixed)) (h : FixArgs E f args V rd (.ok (r, V', rd'))) :
    IsObjPtr r ∧ r ≠ f ∧ ((V'.heap r).isSome →
      ∃ hdr', V'.heap r = some (hdr', .closure fn ar (fixed ++ args)) ∧ hdr'.tag = Layout.tagClosure ∧
        SameShape (V.addObj r (fixArgsObj fn ar (fixed ++ args))).heap V'.heap r) := by
  obtain ⟨hdr₁, fn₁, ar₁, fixed₁, ho₁, hfresh, rd₁, -, -, hrel⟩ := h
  rw [ho] at ho₁; cases ho₁
  obtain ⟨hn, -, ⟨hr0, hr8, hrb⟩, hap, -, -⟩ := hfresh
  have hrf : r ≠ f := by
    intro e
    have := hap f _ ho
    rw [← e] at this
    simp only [Obj.extent, Layout.closureObjsOff] at this hn; omega
  refine ⟨⟨hr0, hr8, by have _htl := A.top_le; (try simp only [addrSpace] at hrb); omega⟩, hrf, fun hlive => ?_⟩
  have hs := hrel.sameShape_of_live hrf hlive
  have hnew : (V.addObj r (fixArgsObj fn ar (fixed ++ args))).heap r =
      some (⟨1, objectCsSz, 0, Layout.tagClosure⟩, .closure fn ar (fixed ++ args)) := by
    simp [AllocView.addObj, LeanHeap.set, fixArgsObj]
  obtain ⟨hdr', ho', ht, -⟩ := hs.some hnew
  exact ⟨hdr', ho', ht, hs⟩

/-- `fix_args` of a closure that is not multi-threaded (not among its
own fixed arguments): the new closure is in the heap after the release. -/
theorem FixArgs.result {E : RuntimeEnv A} {f r : Nat} {args : List Nat} {V V' : AllocView}
    {rd rd' : ByteReader} {hdr : ObjHdr} {fn ar : Nat} {fixed : List Nat}
    (ho : V.heap f = some (hdr, .closure fn ar fixed)) (hpos : 0 ≤ hdr.rc) (hself : f ∉ fixed)
    (h : FixArgs E f args V rd (.ok (r, V', rd'))) :
    IsObjPtr r ∧ r ≠ f ∧
      ∃ hdr', V'.heap r = some (hdr', .closure fn ar (fixed ++ args)) ∧ hdr'.tag = Layout.tagClosure ∧
        SameShape (V.addObj r (fixArgsObj fn ar (fixed ++ args))).heap V'.heap r := by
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

/-- An entry state depends on its arguments only through their
references. -/
theorem EntryOK.of_argRefs {F : CallFrame} {G : Nat → Prop} {args args' : List Nat} {V : AllocView}
    {rd : ByteReader} (e : argRefs args = argRefs args') (h : EntryOK A F G args V rd) :
    EntryOK A F G args' V rd := by
  unfold EntryOK CallState.entry at *; rw [← e]; exact h

/-- What the captures of a realizable closure reach is apart from a
fresh block. -/
theorem ClosureRealizable.ne_fresh {E : RuntimeEnv A} {V : AllocView} {f r n : Nat} {hdr : ObjHdr}
    {fn ar : Nat} {fixed : List Nat} (ho : V.heap f = some (hdr, .closure fn ar fixed))
    (hreal : ClosureRealizable A V.heap f fixed) (hfr : V.FreshBlock E n r) :
    ∀ d, (∃ c ∈ fixed, Footprint V.heap c d) → d ≠ r := by
  obtain ⟨V₀, rd₀, hV₀, hlive⟩ := hreal.capture_live ho
  intro d hd e
  subst e
  obtain ⟨hsh, o₀, o, h0, hd'⟩ := hlive d hd
  have h8 := Obj.extent_ge (hV₀.1.objAt h0).2.1
  have hext := hsh.extent hd' h0
  obtain ⟨hn, -, -, hap, -, -⟩ := hfr
  have := hap d o hd'
  omega

/-- The closure `fix_args` builds from a realizable one, with
tagged-scalar new arguments, is realizable, when the release keeps the
shapes of what the old captures reach and of the new closure: the old
realization's capture graph with the new closure beside it, in the fresh
block. -/
theorem FixArgs.realizable {E : RuntimeEnv A} {f r : Nat} {args : List Nat} {V V' : AllocView}
    {rd rd' : ByteReader} {hdr : ObjHdr} {fn ar : Nat} {fixed : List Nat}
    (ho : V.heap f = some (hdr, .closure fn ar fixed)) (hreal : ClosureRealizable A V.heap f fixed)
    (hargs : ∀ c ∈ args, IsScalar c) (h : FixArgs E f args V rd (.ok (r, V', rd')))
    (hshr : SameShape (V.addObj r (fixArgsObj fn ar (fixed ++ args))).heap V'.heap r)
    (hcap : ∀ d, (∃ c ∈ fixed, Footprint V.heap c d) → SameShape V.heap V'.heap d) :
    ClosureRealizable A V'.heap r (fixed ++ args) := by
  classical
  obtain ⟨V₀, rd₀, hV₀, hlive⟩ := hreal.capture_live ho
  obtain ⟨hdr₁, fn₁, ar₁, fixed₁, ho₁, hfresh, rd₁, -, hobj, -⟩ := h
  rw [ho] at ho₁; cases ho₁
  have hne := hreal.ne_fresh ho hfresh
  obtain ⟨-, -, -, hap, -, -⟩ := hfresh
  let o := fixArgsObj fn ar (fixed ++ args)
  let P : Nat → Prop := fun d => ∃ c ∈ fixed, Footprint V.heap c d
  let Hn : LeanHeap := fun c => if c = r then some o else if P c then V₀.heap c else none
  let rdn : ByteReader := fun x => if r ≤ x ∧ x < r + o.extent then rd₁ x else rd₀ x
  have hHr : Hn r = some o := by simp [Hn]
  have hHP : ∀ d, P d → Hn d = V₀.heap d := fun d hd => by simp [Hn, hne d hd, hd]
  have hHn : ∀ c oc, Hn c = some oc → (c = r ∧ oc = o) ∨ (P c ∧ V₀.heap c = some oc) := by
    intro c oc hc
    by_cases hcr : c = r
    · subst hcr; rw [hHr] at hc; cases hc; exact .inl ⟨rfl, rfl⟩
    · by_cases hP : P c
      · exact .inr ⟨hP, (hHP c hP).symm.trans hc⟩
      · simp [Hn, hcr, hP] at hc
  -- an object of the capture graph is apart from the new closure's block
  have hapart : ∀ d od, P d → V₀.heap d = some od → r + o.extent ≤ d ∨ d + od.extent ≤ r := by
    intro d od hd h0
    obtain ⟨hsh, o₀, oV, h0', hV⟩ := hlive d hd
    rw [h0] at h0'; cases h0'
    rw [hsh.extent hV h0]
    exact hap d oV hV
  have hrefsP : ∀ d od, P d → V₀.heap d = some od → ∀ q ∈ od.2.refs, P q := by
    intro d od hd h0 q hq
    obtain ⟨hsh, o₀, oV, -, hV⟩ := hlive d hd
    obtain ⟨hdV, hV', -, -⟩ := SameShape.some (H := V₀.heap) (H' := V.heap) hsh.symm h0
    rw [hV] at hV'; cases hV'
    obtain ⟨c, hc, hcd⟩ := hd
    exact ⟨c, hc, .edge hcd hV hq⟩
  have hwf : (⟨Hn, [], []⟩ : AllocView).WF A rdn := by
    refine ⟨⟨fun c oc hc => ?_, fun c oc hc q hq => ?_, fun c d oc od hc hd hcd => ?_⟩,
      List.nodup_nil, (fun _ h => nomatch h), List.nodup_nil, (fun _ h => nomatch h),
      fun x b hb => ?_⟩
    · rcases hHn c oc hc with ⟨rfl, rfl⟩ | ⟨hP, h0⟩
      · exact hobj.frame fun x h1 h2 => by simp [rdn, h1, h2]
      · refine (hV₀.1.objAt h0).frame fun x h1 h2 => ?_
        have : ¬ (r ≤ x ∧ x < r + o.extent) := fun ⟨h3, h4⟩ => by
          rcases hapart c oc hP h0 with h5 | h5 <;> omega
        simp [rdn, this]
    · show (Hn q).isSome
      rcases hHn c oc hc with ⟨rfl, rfl⟩ | ⟨hP, h0⟩
      · have hq' : q ∈ fixed ∧ ¬ IsScalar q := by
          simp only [o, fixArgsObj, ObjBody.refs, ObjBody.fields, List.mem_filter, List.mem_append,
            decide_eq_false_iff_not, Bool.not_eq_true'] at hq
          rcases hq.1 with h | h
          · exact ⟨h, by simpa using hq.2⟩
          · exact absurd (hargs q h) (by simpa using hq.2)
        have hPq : P q := ⟨q, hq'.1, Reachable.root ⟨rfl, hq'.2⟩⟩
        obtain ⟨-, o₀, -, h0, -⟩ := hlive q hPq
        rw [hHP q hPq, h0]; rfl
      · have hPq := hrefsP c oc hP h0 q hq
        obtain ⟨-, o₀, -, h0', -⟩ := hlive q hPq
        rw [hHP q hPq, h0']; rfl
    · rcases hHn c oc hc with ⟨rfl, rfl⟩ | ⟨hPc, hc0⟩ <;>
        rcases hHn d od hd with ⟨rfl, rfl⟩ | ⟨hPd, hd0⟩
      · exact absurd rfl hcd
      · rcases hapart d od hPd hd0 with h | h
        · exact .inl h
        · exact .inr h
      · rcases hapart c oc hPc hc0 with h | h
        · exact .inr h
        · exact .inl h
      · exact hV₀.1.2.2 c d oc od hc0 hd0 hcd
    · have hr : r + o.extent ≤ A.top := hobj.1.2.2
      simp only [rdn] at hb
      split at hb
      · omega
      · exact hV₀.2.2.2.2.2 x b hb
  refine ⟨⟨Hn, [], []⟩, rdn, hwf, ?_, fun d ⟨c, hc, hd⟩ => ?_⟩
  · refine hshr.symm.trans ?_
    show _ = (Hn r).map _
    rw [hHr]; simp [AllocView.addObj, LeanHeap.set, o]
  · rcases List.mem_append.mp hc with hc | hc
    · have hd' : P d := ⟨c, hc, Footprint.of_sameShape (fun e he => hcap e ⟨c, hc, he⟩) hd⟩
      show SameShape V'.heap Hn d
      refine (hcap d hd').symm.trans ?_
      have := (hlive d hd').1
      show _ = (Hn d).map _
      rw [hHP d hd']; exact this
    · exact absurd hd (Footprint.not_of_isScalar (hargs c hc))

/-- `Accepts2` with a tagged-scalar first argument, fixed, is `Accepts1`
for the second, under the same capture invariant. -/
theorem CodeSpec.accepts1_of_accepts2 {α β : Type} [LeanRepr α] [LeanRepr β] {spec : CodeSpec}
    {fixed : List Nat} {Cap : LeanHeap → Prop} {x : α} {a : Nat}
    (h : spec.Accepts2 A (α := α) (β := β) fixed Cap) (hx : LeanRepr.Dom x) (ha : ScalarArg x a)
    (ha' : a < addrSpace) : spec.Accepts1 A (α := β) (fixed ++ [a]) Cap := by
  refine ⟨fun c hc => ?_, fun y bw V rd F hy hb hw hcap hentry => ?_⟩
  · rcases List.mem_append.mp hc with hc | hc
    · exact h.1 c hc
    · simp only [List.mem_singleton] at hc; subst hc; exact ha'
  have e : fixed ++ [a] ++ [bw] = fixed ++ [a, bw] := by simp
  rw [e] at hw hentry ⊢
  exact h.2 x y a bw V rd F hx hy (ha.2 _) hb hw hcap hentry

/-- `Computes2` with a tagged-scalar first argument representing `x`,
fixed, is `Computes1` for `g x`, under the same capture invariant. -/
theorem CodeSpec.computes1_of_computes2 {α β γ : Type} [LeanRepr α] [LeanRepr β] [LeanRepr γ]
    {spec : CodeSpec} {fixed : List Nat} {Cap : LeanHeap → Prop} {g : α → β → γ} {x : α} {a : Nat}
    (h : spec.Computes2 fixed Cap g) (hx : LeanRepr.Dom x) (ha : ScalarArg x a) :
    spec.Computes1 (fixed ++ [a]) Cap (g x) := by
  intro y bw V rd r V' rd' hy hb hcap hpost
  have e : fixed ++ [a] ++ [bw] = fixed ++ [a, bw] := by simp
  rw [e] at hpost
  exact h x y a bw V rd r V' rd' hx hy (ha.2 _) hb hcap hpost

/-- A capture invariant of some fixed arguments is one of more. -/
theorem CapturesLocal.append {fixed : List Nat} {Cap : LeanHeap → Prop} (h : CapturesLocal fixed Cap)
    (more : List Nat) : CapturesLocal (fixed ++ more) Cap :=
  fun H H' hsh => h H H' fun d ⟨c, hc, hd⟩ => hsh d ⟨c, List.mem_append_left _ hc, hd⟩

/-- Under-application represents the partially applied function:
`lean_apply_1(f, a)` on a closure, not multi-threaded, representing
`g : α → β → γ` (`IsFun2`, missing two arguments; when exclusive, no
object refers to it, which `OwnsRef.noRefsTo` gives from
`ApplyUnderPre`, or its captures are tagged scalars), and a tagged
scalar representing `x`, returns a fresh closure representing `g x`,
under the same capture invariant. What the captures reach is apart from
the fresh block, because it is in the closure's realization. -/
theorem applyUnder_correct {α β γ : Type} [LeanRepr α] [LeanRepr β] [LeanRepr γ] {S : CodeSpecs}
    {E : RuntimeEnv A} {V V' : AllocView} {rd rd' : ByteReader} {f a r : Nat} {g : α → β → γ} {x : α}
    (hf : IsFun2 A S V.heap f g) (hx : LeanRepr.Dom x) (ha : ScalarArg x a) (ha' : a < addrSpace)
    (hst : ∀ hdr fn ar fixed, V.heap f = some (hdr, .closure fn ar fixed) →
      0 ≤ hdr.rc ∧ ((hdr.rc = 1 → NoRefsTo V.heap f) ∨ ∀ c ∈ fixed, IsScalar c))
    (h : Apply1 S E f a V rd (.ok (r, V', rd'))) : IsFun A S V'.heap r (g x) := by
  obtain ⟨hp, hdr, fn, fixed, spec, Cap, ho, -, hs, hself, hloc, hcap, hacc, hreal, hcomp⟩ := hf
  obtain ⟨hpos, hno⟩ := hst _ _ _ _ ho
  have hfa := (Apply.under_iff ho hp.not_isScalar (by simp) (by simp)).mp h
  obtain ⟨hrp, hrf, hdr', ho', ht, hshr⟩ := FixArgs.result ho hpos hself hfa
  have hfa' := hfa
  obtain ⟨hdr₁, fn₁, ar₁, fixed₁, ho₁, hfresh, rd₁, -, -, hrel⟩ := hfa'
  rw [ho] at ho₁; cases ho₁
  have hne := hreal.ne_fresh ho hfresh
  have hfixr : r ∉ fixed := fun hm => hne r ⟨r, hm, Footprint.root hrp⟩ rfl
  have hra : r ∉ fixed ++ [a] := fun hm => by
    rcases List.mem_append.mp hm with hm | hm
    · exact hfixr hm
    · simp only [List.mem_singleton] at hm; subst hm; exact hrp.not_isScalar ha.1
  have hfA : (V.addObj r (fixArgsObj fn (fixed.length + 2) (fixed ++ [a]))).heap f =
      some (hdr, .closure fn (fixed.length + 2) fixed) := by
    simp [AllocView.addObj, LeanHeap.set, Ne.symm hrf, ho]
  -- every capture invariant survives the allocation and the release
  have hkeep : ∀ C : LeanHeap → Prop, CapturesLocal fixed C → C V.heap → C V'.heap := by
    intro Cap hloc hcap
    have hcapA : Cap (V.addObj r (fixArgsObj fn (fixed.length + 2) (fixed ++ [a]))).heap :=
      hloc _ _ (fun d hd => by simp [SameShape, AllocView.addObj, LeanHeap.set, hne d hd]) hcap
    rcases hno with hno | hsc
    · have hnoA : hdr.rc = 1 →
          NoRefsTo (V.addObj r (fixArgsObj fn (fixed.length + 2) (fixed ++ [a]))).heap f :=
        fun h1 c oc hc hm => by
          simp only [AllocView.addObj, LeanHeap.set] at hc
          split at hc
          · cases hc
            simp only [fixArgsObj, ObjBody.refs, ObjBody.fields, List.mem_filter, List.mem_append,
              List.mem_singleton] at hm
            rcases hm.1 with hm' | hm'
            · exact hself hm'
            · subst hm'; exact hp.not_isScalar ha.1
          · exact hno h1 c oc hc hm
      exact ReleaseClosure.capture hfA hpos hself hnoA hloc hcapA hrel
    · exact hloc _ _ (fun d ⟨c, hc, hd⟩ => absurd hd (Footprint.not_of_isScalar (hsc c hc))) hcap
  have hsh := hkeep _ (CapturesLocal.shapes fixed V.heap) fun _ _ => rfl
  have hreal' := FixArgs.realizable ho hreal (by simpa using ha.1) hfa hshr hsh
  have e : fixed.length + 2 = (fixed ++ [a]).length + 1 := by simp
  rw [e] at ho'
  exact ⟨hrp, hdr', fn, fixed ++ [a], spec, Cap, ho', ht, hs, hra, hloc.append [a],
    hkeep Cap hloc hcap, CodeSpec.accepts1_of_accepts2 hacc hx ha ha', hreal',
    CodeSpec.computes1_of_computes2 hcomp hx ha⟩

/-- Under-application of a closure whose captures are tagged scalars, of
any count, unless the release freed the new closure: `lean_apply_1(f,
a)` on a closure representing `g : α → β → γ` and a tagged scalar
representing `x` returns a closure representing `g x`. Its capture
invariant reads no heap (the captures' footprint is empty). -/
theorem applyUnder_of_live {α β γ : Type} [LeanRepr α] [LeanRepr β] [LeanRepr γ] {S : CodeSpecs}
    {E : RuntimeEnv A} {V V' : AllocView} {rd rd' : ByteReader} {f a r : Nat} {g : α → β → γ} {x : α}
    (hf : IsFun2 A S V.heap f g) (hx : LeanRepr.Dom x) (ha : ScalarArg x a) (ha' : a < addrSpace)
    (hsc : ∀ hdr fn ar fixed, V.heap f = some (hdr, .closure fn ar fixed) → ∀ c ∈ fixed, IsScalar c)
    (h : Apply1 S E f a V rd (.ok (r, V', rd'))) (hlive : (V'.heap r).isSome) :
    IsFun A S V'.heap r (g x) := by
  obtain ⟨hp, hdr, fn, fixed, spec, Cap, ho, -, hs, -, hloc, hcap, hacc, hreal, hcomp⟩ := hf
  have hsc := hsc _ _ _ _ ho
  have h := (Apply.under_iff ho hp.not_isScalar (by simp) (by simp)).mp h
  obtain ⟨hrp, -, himp⟩ := FixArgs.result_of_live ho h
  obtain ⟨hdr', ho', ht, hshr⟩ := himp hlive
  have hreal' := FixArgs.realizable ho hreal (by simpa using ha.1) h hshr
    (fun d ⟨c, hc, hd⟩ => absurd hd (Footprint.not_of_isScalar (hsc c hc)))
  have e : fixed.length + 2 = (fixed ++ [a]).length + 1 := by simp
  rw [e] at ho'
  have hra : r ∉ fixed ++ [a] := fun hm => by
    rcases List.mem_append.mp hm with hm | hm
    · exact hrp.not_isScalar (hsc r hm)
    · simp only [List.mem_singleton] at hm; subst hm; exact hrp.not_isScalar ha.1
  exact ⟨hrp, hdr', fn, fixed ++ [a], spec, Cap, ho', ht, hs, hra, hloc.append [a],
    hloc _ _ (fun d ⟨c, hc, hd⟩ => absurd hd (Footprint.not_of_isScalar (hsc c hc))) hcap,
    CodeSpec.accepts1_of_accepts2 hacc hx ha ha', hreal',
    CodeSpec.computes1_of_computes2 hcomp hx ha⟩

/-! ## Tagged-scalar and erased arguments -/

/-- `lean_apply_1(f, a)` on a closure representing `g` (not
multi-threaded and, when exclusive, unreferenced, or with tagged-scalar
captures at any count) and a tagged scalar representing `x` returns the
representation of `g x`: a tagged scalar's representation survives any
release, and the captures' invariant this one. -/
theorem apply1_scalar {α β : Type} [LeanRepr α] [LeanRepr β] {S : CodeSpecs} {E : RuntimeEnv A}
    {V V' : AllocView} {rd rd' : ByteReader} {f a r : Nat} {g : α → β} {x : α}
    (hf : IsFun A S V.heap f g) (hx : LeanRepr.Dom x) (ha : ScalarArg x a)
    (hst : ∀ hdr fn ar fixed, V.heap f = some (hdr, .closure fn ar fixed) →
      (0 ≤ hdr.rc ∧ (hdr.rc = 1 → NoRefsTo V.heap f)) ∨ ∀ c ∈ fixed, IsScalar c)
    (h : Apply1 S E f a V rd (.ok (r, V', rd'))) : LeanRepr.boxed V'.heap (g x) r := by
  obtain ⟨hdr, fn, fixed, spec, Cap, V₁, rd₁, ho, -, hself, hloc, hcap, -, hc, hrel, -, hpost⟩ :=
    apply1_cases hf h
  exact hc x a V₁ rd₁ r V' rd' hx (ha.2 _)
    (ReleaseClosure.capture_of ho hself (hst _ _ _ _ ho) hloc hcap hrel) hpost

/-- Applying a closure to an erased argument: `lean_apply_1(f,
lean_box(0))`, on a closure representing `g` (as for `apply1_scalar`) whose
parameter is erased (`LeanRepr.erased`), returns the representation of
`g x` for every `x`. -/
theorem apply1_erased {α β : Type} [LeanRepr β] {S : CodeSpecs} {E : RuntimeEnv A}
    {V V' : AllocView} {rd rd' : ByteReader} {f r : Nat} {g : α → β}
    (hf : @IsFun A α β (LeanRepr.erased α) _ S V.heap f g)
    (hst : ∀ hdr fn ar fixed, V.heap f = some (hdr, .closure fn ar fixed) →
      (0 ≤ hdr.rc ∧ (hdr.rc = 1 → NoRefsTo V.heap f)) ∨ ∀ c ∈ fixed, IsScalar c)
    (h : Apply1 S E f (box 0) V rd (.ok (r, V', rd'))) (x : α) : LeanRepr.boxed V'.heap (g x) r :=
  @apply1_scalar A α β (LeanRepr.erased α) _ S E V V' rd rd' f (box 0) r g x hf trivial
    (scalarArg_erased x) hst h

/-! ## Saturated application of two arguments -/

/-- `lean_apply_2(f, a, b)` on a closure representing `g : α → β → γ`,
of any count, and tagged scalars representing `x` and `y`: the closure
is released, and from any release that keeps the shapes of what the
captures reach (every release does when they are tagged scalars), the
result represents `g x y`. -/
theorem apply2_of_release {α β γ : Type} [LeanRepr α] [LeanRepr β] [LeanRepr γ] {S : CodeSpecs}
    {E : RuntimeEnv A} {V V' : AllocView} {rd rd' : ByteReader} {f a b r : Nat} {g : α → β → γ}
    {x : α} {y : β} (hf : IsFun2 A S V.heap f g) (hx : LeanRepr.Dom x) (hy : LeanRepr.Dom y)
    (ha : ScalarArg x a) (hb : ScalarArg y b) (h : Apply S E f [a, b] V rd (.ok (r, V', rd'))) :
    ∃ hdr fn fixed V₁ rd₁, V.heap f = some (hdr, .closure fn (fixed.length + 2) fixed) ∧
      ReleaseClosure f V rd V₁ rd₁ ∧
      ((∀ d, (∃ c ∈ fixed, Footprint V.heap c d) → SameShape V.heap V₁.heap d) →
        LeanRepr.boxed V'.heap (g x y) r) := by
  obtain ⟨hp, hdr, fn, fixed, spec, Cap, ho, -, hs, -, hloc, hcap, -, -, hcomp⟩ := hf
  obtain ⟨spec', hs', V₁, rd₁, hrel, -, hpost⟩ := Apply.exact ho hp.not_isScalar (by simp) h
  rw [hs] at hs'; cases hs'
  exact ⟨hdr, fn, fixed, V₁, rd₁, ho, hrel, fun hsh =>
    hcomp x y a b V₁ rd₁ r V' rd' hx hy (ha.2 _) (hb.2 _) (hloc _ _ hsh hcap) hpost⟩

/-- `lean_apply_2(f, a, b)` on a closure representing `g : α → β → γ`
(as for `apply1_scalar`) and tagged scalars
representing `x` and `y` returns the representation of `g x y`. -/
theorem apply2_correct {α β γ : Type} [LeanRepr α] [LeanRepr β] [LeanRepr γ] {S : CodeSpecs}
    {E : RuntimeEnv A} {V V' : AllocView} {rd rd' : ByteReader} {f a b r : Nat} {g : α → β → γ}
    {x : α} {y : β} (hf : IsFun2 A S V.heap f g) (hx : LeanRepr.Dom x) (hy : LeanRepr.Dom y)
    (ha : ScalarArg x a) (hb : ScalarArg y b)
    (hst : ∀ hdr fn ar fixed, V.heap f = some (hdr, .closure fn ar fixed) →
      (0 ≤ hdr.rc ∧ (hdr.rc = 1 → NoRefsTo V.heap f)) ∨ ∀ c ∈ fixed, IsScalar c)
    (h : Apply S E f [a, b] V rd (.ok (r, V', rd'))) :
    LeanRepr.boxed V'.heap (g x y) r := by
  obtain ⟨hp, hdr, fn, fixed, spec, Cap, ho, -, hs, hself, hloc, hcap, -, -, hcomp⟩ := hf
  obtain ⟨spec', hs', V₁, rd₁, hrel, -, hpost⟩ := Apply.exact ho hp.not_isScalar (by simp) h
  rw [hs] at hs'; cases hs'
  exact hcomp x y a b V₁ rd₁ r V' rd' hx hy (ha.2 _) (hb.2 _)
    (ReleaseClosure.capture_of ho hself (hst _ _ _ _ ho) hloc hcap hrel) hpost

/-! ## Over-application -/

/-- `IsFun` without `Accepts1` and `ClosureRealizable`: a closure missing one argument, not
among its fixed arguments, whose code computes `g` (`Computes1`) under
a local capture invariant that holds now. The over-application theorems
need only this, so they are stated with it: it is implied by `IsFun`
(`IsFun.computesAt`), whose code may allocate and end in a resource
failure (`CodeSpec.Progress`). -/
def ComputesAt {α β : Type} [LeanRepr α] [LeanRepr β] (S : CodeSpecs) (H : LeanHeap) (w : Nat)
    (g : α → β) : Prop :=
  IsObjPtr w ∧ ∃ hdr fn fixed spec, ∃ Cap : LeanHeap → Prop,
    H w = some (hdr, .closure fn (fixed.length + 1) fixed) ∧
    hdr.tag = Layout.tagClosure ∧ S fn = some spec ∧ w ∉ fixed ∧ CapturesLocal fixed Cap ∧
    Cap H ∧ spec.Computes1 fixed Cap g

theorem IsFun.computesAt {α β : Type} [LeanRepr α] [LeanRepr β] {S : CodeSpecs} {H : LeanHeap}
    {w : Nat} {g : α → β} (h : IsFun A S H w g) : ComputesAt S H w g := by
  obtain ⟨hp, hdr, fn, fixed, spec, Cap, ho, ht, hs, hself, hloc, hcap, -, -, hc⟩ := h
  exact ⟨hp, hdr, fn, fixed, spec, Cap, ho, ht, hs, hself, hloc, hcap, hc⟩

/-- The state from which an over-application calls a closure (when
exclusive, unreferenced) keeps its capture invariant: through
`lean_apply_m` it is the release's, for a closure that is not
multi-threaded or with tagged-scalar captures; an exclusive closure's
retirement erases only its object, which its captures do not reach; a
shared one's increments change only counts. -/
theorem OverCall.capture {releaseFirst : Bool} {f n : Nat} {hdr : ObjHdr} {fn ar : Nat}
    {fixed : List Nat} {V V₀ : AllocView} {rd rd₀ : ByteReader} {Cap : LeanHeap → Prop}
    (ho : V.heap f = some (hdr, .closure fn ar fixed))
    (hpos : releaseFirst = true → 0 ≤ hdr.rc ∨ ∀ c ∈ fixed, IsScalar c)
    (hself : f ∉ fixed) (hno : hdr.rc = 1 → NoRefsTo V.heap f) (hloc : CapturesLocal fixed Cap)
    (hcap : Cap V.heap) (h : OverCall releaseFirst f hdr fn ar fixed n V rd V₀ rd₀) : Cap V₀.heap := by
  unfold OverCall at h
  split at h
  · rename_i hrf
    refine ReleaseClosure.capture_of ho hself ?_ hloc hcap h
    rcases hpos hrf with hp | hsc
    · exact .inl ⟨hp, hno⟩
    · exact .inr hsc
  · split at h
    · rename_i h1
      obtain ⟨-, -, rfl, -⟩ := h
      refine hloc _ _ (fun d ⟨c, hc, hd⟩ => ?_) hcap
      have hdf : d ≠ f := Reachable.ne_of_noRefsTo (hno h1)
        (fun x hx => by rw [hx.1]; exact fun e => hself (e ▸ hc)) hd
      simp [SameShape, AllocView.retire, LeanHeap.erase, hdf]
    · exact hloc _ _ (fun d _ => IncEach.sameShape h d) hcap

/-- Over-application of a closure computing `g` (`ComputesAt`; when
exclusive, unreferenced, and, through `lean_apply_m`, which releases it
first, not multi-threaded or with tagged-scalar captures), with a tagged scalar
representing `x` first: the code is called from the state `OverCall`
gives and returns a word `w` representing `g x` in the heap it returns
(`Computes1`), and the application's result is that of applying `w` to
the rest, after `f`'s release (`OverReturn`). That release leaves the
heap as the code returned it (through `lean_apply_m`, which released `f`
before the call, or for an exclusive `f`, whose retired block is freed),
or drops a shared `f`. The call's outcome is exposed, so a caller can
use what it knows of it (an `ApplyOverPre`'s `Rest`, or the rules'
summary). -/
theorem apply_over1 {α δ : Type} [LeanRepr α] [LeanRepr δ] {S : CodeSpecs} {E : RuntimeEnv A}
    {V : AllocView} {rd : ByteReader} {f a : Nat} {rest : List Nat} {g : α → δ} {x : α}
    {out : Nat × AllocView × ByteReader}
    (hf : ComputesAt S V.heap f g) (hx : LeanRepr.Dom x) (ha : ScalarArg x a) (hrest : rest ≠ [])
    (hst : ∀ hdr fn ar fixed, V.heap f = some (hdr, .closure fn ar fixed) →
      (Layout.closureMaxArgs < rest.length + 1 → 0 ≤ hdr.rc ∨ ∀ c ∈ fixed, IsScalar c) ∧
        ((hdr.rc = 1 → NoRefsTo V.heap f) ∨ ∀ c ∈ fixed, IsScalar c))
    (h : Apply S E f (a :: rest) V rd (.ok out)) :
    ∃ (hdr : ObjHdr) (fn : Nat) (fixed : List Nat) (spec : CodeSpec) (n : Nat) (V₀ : AllocView)
      (rd₀ : ByteReader) (w : Nat) (V₂ : AllocView) (rd₂ : ByteReader) (V₃ : AllocView) (rd₃ : ByteReader),
      V.heap f = some (hdr, .closure fn (fixed.length + 1) fixed) ∧ S fn = some spec ∧
      OverCall (decide (Layout.closureMaxArgs < rest.length + 1)) f hdr fn (fixed.length + 1) fixed n
        V rd V₀ rd₀ ∧
      spec.Pre (fixed ++ [a]) V₀ rd₀ ∧ spec.Post (fixed ++ [a]) V₀ rd₀ (.ok (w, V₂, rd₂)) ∧
      OverReturn (decide (Layout.closureMaxArgs < rest.length + 1)) f hdr n rd₀ V₂ rd₂ V₃ rd₃ ∧
      LeanRepr.boxed V₂.heap (g x) w ∧
      (V₃.heap = V₂.heap ∨ DecRef f V₂ rd₂ (.ok (V₃, rd₃))) ∧ Apply S E w rest V₃ rd₃ (.ok out) := by
  obtain ⟨hp, hdr, fn, fixed, spec, Cap, ho, -, hs, hself, hloc, hcap, hcomp⟩ := hf
  obtain ⟨hpos, hno⟩ := hst _ _ _ _ ho
  obtain ⟨spec', hs', n, V₀, rd₀, hcall, hpre, hpost⟩ := Apply.over_one ho hp.not_isScalar hrest h
  have hcap₀ : Cap V₀.heap := by
    rcases hno with hno | hsc
    · exact OverCall.capture ho (fun h => hpos (of_decide_eq_true h)) hself hno hloc hcap hcall
    · exact hloc _ _ (fun d ⟨c, hc, hd⟩ => absurd hd (Footprint.not_of_isScalar (hsc c hc))) hcap
  rw [hs] at hs'; cases hs'
  rcases hpost with ⟨-, hab⟩ | ⟨w, V₂, rd₂, V₃, rd₃, hpost, hret, happ⟩
  · cases hab
  refine ⟨hdr, fn, fixed, spec, n, V₀, rd₀, w, V₂, rd₂, V₃, rd₃, ho, hs, hcall, hpre, hpost, hret,
    hcomp x a V₀ rd₀ w V₂ rd₂ hx (ha.2 _)
      hcap₀ hpost,
    ?_, happ⟩
  unfold OverReturn at hret
  split at hret
  · exact .inl (by rw [hret.1])
  · split at hret
    · obtain ⟨-, -, rfl, -⟩ := hret; exact .inl rfl
    · exact .inr hret

/-- A successful application of a non-scalar word starts from a live
closure. -/
theorem Apply.closure_of_ok {S : CodeSpecs} {E : RuntimeEnv A} {f : Nat} {args : List Nat}
    {V : AllocView} {rd : ByteReader} {out : Nat × AllocView × ByteReader} (hp : ¬ IsScalar f)
    (h : Apply S E f args V rd (.ok out)) : (V.heap f).isSome := by
  obtain ⟨-, h⟩ := h
  simp only [ApplyAux] at h
  rw [ite_eq_right_of_eq_false _ _ (eq_false hp)] at h
  obtain ⟨hdr, fn, ar, fixed, ho, -⟩ := h
  simp [ho]

/-- `apply_oversat`'s retirement of an exclusive closure keeps the
invariant: the closure's object is gone, its references are the call's
tokens, and its block is reserved by the frame, a block the frame did
not reserve before. -/
theorem CallInv.retire {F : CallFrame} {G : Nat → Prop} {V : AllocView} {rd : ByteReader}
    {held : Nat → Nat} {f n : Nat} {o : Obj} (hI : CallInv A F G ⟨V, rd, held, []⟩) (hh : 0 < held f)
    (ho : V.heap f = some o) (h1 : o.1.rc = 1) (hn : (f, n) ∈ V.blocks) :
    CallInv A ⟨F.ext, (f, n) :: F.reserved⟩ G
      ⟨V.retire f n, rd, fun q => held q - (if q = f then 1 else 0) + o.2.refs.count q, []⟩ ∧
      (f, n) ∉ F.reserved := by
  have hfree : FreeObject f V rd (.ok (V.freeObj f, rd)) := ⟨o, n, ho, hn, rfl, fun _ _ => rfl⟩
  have hI' := (CallStep.inv_free (s := ⟨V, rd, held, []⟩) hI hh ho h1 hfree).1
  obtain ⟨⟨o', ho', hle⟩, hobj, hpend, hok⟩ := hI.wf.2.2.2.2.1 _ hn
  rw [ho] at ho'; cases ho'
  have h8 := Obj.extent_ge (hI.wf.1.objAt ho).2.1
  have hap : (V.freeObj f).Apart f n := by
    refine ⟨fun c oc hc => ?_, hpend, fun b hb => ?_⟩
    · simp only [AllocView.freeObj, LeanHeap.erase] at hc
      split at hc
      · cases hc
      · exact hobj c oc hc ‹_›
    · simp only [AllocView.freeObj, List.mem_filter, decide_eq_true_eq] at hb
      rcases hI.wf.blocks_apart hn hb.1 (Ne.symm hb.2) with h | h
      · exact .inl h
      · exact .inr h
  have hwf : (V.retire f n).WF A rd :=
    hI'.wf.reserved (E := .anyRoom A) (n := n) (p := f) ⟨by omega, hok.2.2, hok, hap, rfl, fun _ _ => rfl⟩
  have hnot : (f, n) ∉ F.reserved := fun hm => by
    obtain ⟨-, -, hH, -⟩ := hI.wf.2.2.1 _ (hI.reserved _ hm).1
    rcases hH f o ho with h | h <;> simp at h <;> omega
  refine ⟨⟨hwf, hI'.sound, hI'.held_live, hI'.ext_live, hI'.globals, hI'.raw_nodup,
    (fun _ h => nomatch h), (fun _ h => nomatch h), fun b hb => ?_, hI'.storage⟩, hnot⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨List.mem_cons_self, List.not_mem_nil⟩
  · exact ⟨List.mem_cons_of_mem _ (hI'.reserved b hb).1, List.not_mem_nil⟩

/-- Over-application of two arguments to a closure missing one, whose
code returns a function value (`LeanRepr.ofCode`), from a caller's entry
state: `lean_apply_2(f, a, b)` (`apply_oversat`), on a closure
representing `g : α → β → γ` this way (`IsFun`, at any count) and tagged
scalars representing `x` and `y`, from a state that is an entry state of
a call on `f`, `a` and `b` (`EntryOK`: the caller's view consistent, its
counts sound with its references to `f` and the frame `F`, and what `f`
reaches in a drop's storage), returns a representation of `g x y`.

Everything between is derived, through the operation rules (decision
26 b′). The code is called from the state `OverCall` gives, which is an
entry state from the caller's frame with `f`'s reference kept by it (a
shared `f`) or `f`'s block reserved (an exclusive one, retired); the
code's return is that of a legal run (`CodeSpec.Legal`), so it holds
exactly the returned closure `w` with sound counts and the frame kept
(the rules' summary); `f`'s release after the call then frees the
retired block, or drops a shared `f`, which keeps what `w` reaches since
`w` is held; so the application of `w` to `b` starts from an entry state
of a call on `w` and `b` from the same frame, and `apply1_callPost_of`
gives its result. The returned closure may be exclusive, shared,
persistent or multi-threaded. -/
theorem apply_over2_correct {α β γ : Type} [LeanRepr α] [LeanRepr β] [LeanRepr γ] {S : CodeSpecs}
    {E : RuntimeEnv A} {F : CallFrame} {G : Nat → Prop} {V V' : AllocView} {rd rd' : ByteReader}
    {f a b r : Nat} {g : α → β → γ} {x : α} {y : β}
    (hf : @IsFun A α (β → γ) _ (LeanRepr.ofCode A S) S V.heap f g)
    (hx : LeanRepr.Dom x) (hy : LeanRepr.Dom y) (ha : ScalarArg x a) (hb : ScalarArg y b)
    (ha' : a < addrSpace) (hb' : b < addrSpace) (hentry : EntryOK A F G [f, a, b] V rd)
    (h : Apply S E f [a, b] V rd (.ok (r, V', rd'))) :
    LeanRepr.boxed V'.heap (g x y) r ∧
      ∃ (w : Nat) (V₃ : AllocView) (rd₃ : ByteReader), IsFun A S V₃.heap w (g x) ∧
        EntryOK A F (fun _ => False) [w, b] V₃ rd₃ ∧ Apply1 S E w b V₃ rd₃ (.ok (r, V', rd')) := by
  have hp := hf.1
  obtain ⟨-, hdr, fn, fixed, spec, Cap, ho, -, hs, hself, hloc, hcap, hacc, -, hcomp⟩ := hf
  have hI := hentry.no_globals
  have hhf : 0 < argRefs [f, a, b] f := argRefs_pos (by simp) hp.not_isScalar
  have hab : ∀ q, ¬ IsScalar q → q ≠ a ∧ q ≠ b := fun q hq =>
    ⟨fun e => hq (e ▸ ha.1), fun e => hq (e ▸ hb.1)⟩
  obtain ⟨spec', hs', n, V₀, rd₀, hcall, hpre, hpost⟩ :=
    Apply.over_one ho hp.not_isScalar (rest := [b]) (by simp) h
  rw [hs] at hs'; cases hs'
  rcases hpost with ⟨-, hab'⟩ | ⟨w, V₂, rd₂, V₃, rd₃, hpost, hret, happ⟩
  · cases hab'
  have hcf : decide (Layout.closureMaxArgs < [b].length + 1) = false := by
    simp [Layout.closureMaxArgs]
  rw [hcf] at hcall hret
  have hw₀ : ∀ c ∈ fixed ++ [a], c < addrSpace := fun c hc => by
    rcases List.mem_append.mp hc with hc | hc
    · exact hacc.1 c hc
    · simp only [List.mem_singleton] at hc; subst hc; exact ha'
  have hno : hdr.rc = 1 → NoRefsTo V.heap f := fun h1 => (hI.exclusive ho h1 hhf).2.2
  have hcap₀ : Cap V₀.heap :=
    OverCall.capture (releaseFirst := false) ho (fun h => absurd h (by decide)) hself hno hloc hcap hcall
  have hrel : ∀ q, argRefs [f, a, b] q - (if q = f then 1 else 0) +
      (ObjBody.closure fn (fixed.length + 1) fixed).refs.count q = argRefs (fixed ++ [a]) q := by
    intro q
    rw [argRefs_release hp.not_isScalar [a, b] q]
    exact congrFun (argRefs_congr fun q hq => by
      obtain ⟨h1, h2⟩ := hab q hq
      simp [List.count_append, Ne.symm h1, Ne.symm h2]) q
  have hwb : argRefs [w] = argRefs [w, b] := argRefs_congr fun q hq => by
    simp [List.count_cons, Ne.symm (hab q hq).2]
  unfold OverCall at hcall
  unfold OverReturn at hret
  simp only [Bool.false_eq_true, ite_false] at hcall hret
  -- the entry state of the first call, and the state after `f`'s release
  have key : ∃ F' : CallFrame, EntryOK A F' spec.globals (fixed ++ [a]) V₀ rd₀ ∧
      ∀ obs, CallPost (.anyRoom A) spec.globals spec.policy (fixed ++ [a]) V₀ rd₀ obs (.ok (w, V₂, rd₂)) →
        EntryOK A F (fun _ => False) [w, b] V₃ rd₃ ∧
          ∀ d, Footprint V₂.heap w d → SameShape V₂.heap V₃.heap d := by
    split at hcall
    · rename_i h1
      obtain ⟨hn, rfl, rfl, rfl⟩ := hcall
      obtain ⟨hI₀, hnot⟩ := CallInv.retire hI hhf ho h1 hn
      refine ⟨_, CallInv.of_held hrel hI₀, fun obs hobs => ?_⟩
      rw [ite_eq_left_of_eq_true _ _ (eq_true h1)] at hret
      obtain ⟨-, -, rfl, hw⟩ := hret
      have hE₂ := CallPost.entryOK_result (CallInv.of_held hrel hI₀) hobs
      exact ⟨CallInv.of_held (congrFun hwb) (CallInv.unreserve hE₂ hnot hw), fun _ _ => rfl⟩
    · rename_i h1
      have hI₁ := CallInv.incEach hI (ws := (ObjBody.closure fn (fixed.length + 1) fixed).refs)
        (fun c hc => ⟨hI.wf.1.2.1 f _ ho c hc, .edge (.root (.inl hhf)) ho hc⟩) hcall
      have hsplit : ∀ q, argRefs [f, a, b] q + (ObjBody.closure fn (fixed.length + 1) fixed).refs.count q =
          argRefs (fixed ++ [a]) q + single f q := fun q => by
        have := hrel q
        have : (if q = f then 1 else 0) ≤ argRefs [f, a, b] q := by
          split
          · subst_vars; exact hhf
          · exact Nat.zero_le _
        simp only [single]; omega
      have hS₀ : DropStorage V₀ (0 < single f ·) := fun c hc => hI₁.storage c (hc.mono_roots
        fun q hq => .inl (by
          simp only [single] at hq; split at hq
          · subst_vars; show 0 < argRefs [q, a, b] q + _; omega
          · omega))
      have hE₀ := (CallInv.of_held hsplit hI₁).frame_out
      refine ⟨_, hE₀, fun obs hobs => ?_⟩
      rw [ite_eq_right_of_eq_false _ _ (eq_false h1)] at hret
      have hE₂ := CallPost.entryOK_result hE₀ hobs
      have hS₂ := CallPost.keeps_dropStorage_of (R := (0 < single f ·))
        (fun q hq => by dsimp only; omega) hE₀ hobs hS₀
      have hI₂ := CallInv.frame_in hE₂ (fun _ h => h.elim) hS₂
      have hh₂ : 0 < argRefs [w] f + single f f := by simp
      have hI₃ := (CallStep.inv_drop (s := ⟨V₂, rd₂, fun q => argRefs [w] q + single f q, []⟩)
        hI₂ hh₂ hret).1
      refine ⟨CallInv.of_held (fun q => ?_) hI₃, fun d hd => CallInv.drop_keeps hI₂ hh₂ hret d
        (hd.mono_roots fun q ⟨hq, hns⟩ => ?_)⟩
      · show argRefs [w] q + single f q - (if q = f then 1 else 0) = argRefs [w, b] q
        rw [← congrFun hwb q]; simp [single]
      · show single f q < argRefs [w] q + single f q
        have := argRefs_pos (l := [w]) (q := q) (by simp [hq]) hns
        omega
  obtain ⟨F', hE₀, hafter⟩ := key
  obtain ⟨obs, hobs⟩ := (hacc.2 x a V₀ rd₀ F' hx (ha.2 _) hw₀ hcap₀ hE₀).2.1.callPost hpost
  obtain ⟨hE₃, hsh⟩ := hafter obs hobs
  have hw₂ : IsFun A S V₂.heap w (g x) := hcomp x a V₀ rd₀ w V₂ rd₂ hx (ha.2 _) hcap₀ hpost
  have hw₃ : IsFun A S V₃.heap w (g x) := IsFun.frame hsh hw₂
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hres⟩ :=
    apply1_callPost_of hw₃ hy (fun _ _ => hb.2 _) hb' hE₃ happ
  exact ⟨hres, w, V₃, rd₃, hw₃, hE₃, happ⟩

/-- The first call of an over-application through `apply_oversat` with
tagged-scalar arguments starts from an entry state: from the caller's
on `f`, `a` and `b`, `OverCall` retires an exclusive `f` (its block
reserved by the frame) or increments a shared one's fixed arguments
(its reference kept by the frame). -/
theorem OverCall.entryOK_oversat {F : CallFrame} {V V₀ : AllocView} {rd rd₀ : ByteReader}
    {f a b n fn : Nat} {hdr : ObjHdr} {fixed : List Nat}
    (hI : EntryOK A F (fun _ => False) [f, a, b] V rd) (hp : ¬ IsScalar f) (ha : IsScalar a)
    (hb : IsScalar b) (ho : V.heap f = some (hdr, .closure fn (fixed.length + 1) fixed))
    (hcall : OverCall false f hdr fn (fixed.length + 1) fixed n V rd V₀ rd₀) :
    ∃ F' : CallFrame, EntryOK A F' (fun _ => False) (fixed ++ [a]) V₀ rd₀ := by
  have hhf : 0 < argRefs [f, a, b] f := argRefs_pos (by simp) hp
  have hab : ∀ q, ¬ IsScalar q → q ≠ a ∧ q ≠ b := fun q hq =>
    ⟨fun e => hq (e ▸ ha), fun e => hq (e ▸ hb)⟩
  have hrel : ∀ q, argRefs [f, a, b] q - (if q = f then 1 else 0) +
      (ObjBody.closure fn (fixed.length + 1) fixed).refs.count q = argRefs (fixed ++ [a]) q := by
    intro q
    rw [argRefs_release hp [a, b] q]
    exact congrFun (argRefs_congr fun q hq => by
      obtain ⟨h1, h2⟩ := hab q hq
      simp [List.count_append, Ne.symm h1, Ne.symm h2]) q
  unfold OverCall at hcall
  simp only [Bool.false_eq_true, ite_false] at hcall
  split at hcall
  · rename_i h1
    obtain ⟨hn, rfl, rfl, rfl⟩ := hcall
    obtain ⟨hI₀, -⟩ := CallInv.retire hI hhf ho h1 hn
    exact ⟨_, CallInv.of_held hrel hI₀⟩
  · have hI₁ := CallInv.incEach hI (ws := (ObjBody.closure fn (fixed.length + 1) fixed).refs)
      (fun c hc => ⟨hI.wf.1.2.1 f _ ho c hc, .edge (.root (.inl hhf)) ho hc⟩) hcall
    have hsplit : ∀ q, argRefs [f, a, b] q + (ObjBody.closure fn (fixed.length + 1) fixed).refs.count q =
        argRefs (fixed ++ [a]) q + single f q := fun q => by
      have := hrel q
      have : (if q = f then 1 else 0) ≤ argRefs [f, a, b] q := by
        split
        · subst_vars; exact hhf
        · exact Nat.zero_le _
      simp only [single]; omega
    exact ⟨_, (CallInv.of_held hsplit hI₁).frame_out⟩

/-- **An over-application's first call returns** (decision 45):
`lean_apply_2(f, a, b)` through `apply_oversat`, on a closure
representing `g : α → β → γ` with a code returning a function value and
tagged scalars, from any caller state the binding's precondition `P`
admits: the code's execution from the state `OverCall` gives (the
retired or incremented closure, `OverCall.entryOK_oversat`) returns,
where the binding established room for the code's bound at every such
state (`RoomAfter` through `OverCallBound`, with the closure, its
header and its code's bound in each admitted state) and the allocator
serves it, and
the returned closure represents `g x`. -/
theorem apply_over2_first_returns {α β γ : Type} [LeanRepr α] [LeanRepr β] [LeanRepr γ]
    {S : CodeSpecs} {F : CallFrame} {G : Nat → Prop} {P : AllocView → ByteReader → Prop}
    {V V₀ : AllocView} {rd rd₀ : ByteReader} {f a b n : Nat} {g : α → β → γ} {x : α}
    {hdr : ObjHdr} {fn : Nat} {fixed : List Nat} {spec : CodeSpec} {obs : CallObs}
    {out : Outcome (Nat × AllocView × ByteReader)}
    (hf : @IsFun A α (β → γ) _ (LeanRepr.ofCode A S) S V.heap f g) (hx : LeanRepr.Dom x)
    (ha : ScalarArg x a) (hb : IsScalar b) (ha' : a < addrSpace) (hentry : EntryOK A F G [f, a, b] V rd)
    (hP : P V rd) (ho : V.heap f = some (hdr, .closure fn (fixed.length + 1) fixed))
    (hs : S fn = some spec)
    (hroom : RoomAfter A P (OverCallBound S f a))
    (hcall : OverCall false f hdr fn (fixed.length + 1) fixed n V rd V₀ rd₀)
    (hexec : spec.Exec (fixed ++ [a]) V₀ rd₀ obs out) {M : AllocRel}
    (hA : AllocServes A (CallState.entry (fixed ++ [a]) V₀ rd₀) spec.globals
      (spec.bound (fixed ++ [a]) V₀.heap) M)
    (hF : obs.Follows (CallState.entry (fixed ++ [a]) V₀ rd₀) M) :
    ∃ w V₂ rd₂, out = .ok (w, V₂, rd₂) ∧
      CallPost (.anyRoom A) spec.globals spec.policy (fixed ++ [a]) V₀ rd₀ obs (.ok (w, V₂, rd₂)) ∧
      IsFun A S V₂.heap w (g x) := by
  have hp := hf.1
  obtain ⟨-, hdr', fn', fixed', spec', Cap, ho', -, hs', hself, hloc, hcap, hacc, -, hcomp⟩ := hf
  rw [ho] at ho'
  simp only [Option.some.injEq, Prod.mk.injEq, ObjBody.closure.injEq] at ho'
  obtain ⟨rfl, rfl, -, rfl⟩ := ho'
  rw [hs] at hs'; cases hs'
  have hI := hentry.no_globals
  have hhf : 0 < argRefs [f, a, b] f := argRefs_pos (by simp) hp.not_isScalar
  have hno : hdr.rc = 1 → NoRefsTo V.heap f := fun h1 => (hI.exclusive ho h1 hhf).2.2
  have hcap₀ : Cap V₀.heap :=
    OverCall.capture (releaseFirst := false) ho (fun h => absurd h (by decide)) hself hno hloc hcap hcall
  obtain ⟨F', hE₀⟩ := OverCall.entryOK_oversat hI hp.not_isScalar ha.1 hb ho hcall
  have hw₀ : ∀ c ∈ fixed ++ [a], c < addrSpace := fun c hc => by
    rcases List.mem_append.mp hc with hc | hc
    · exact hacc.1 c hc
    · simp only [List.mem_singleton] at hc; subst hc; exact ha'
  obtain ⟨-, hL, hPr⟩ := hacc.2 x a V₀ rd₀ F' hx (ha.2 _) hw₀ hcap₀ hE₀
  obtain ⟨w, V₂, rd₂, rfl, hcp⟩ :=
    CodeSpec.returns hL hPr hexec hA hF (hroom V rd V₀ rd₀ _ hP ⟨hdr, fn, fixed, spec, n, ho, hs, hcall, rfl⟩)
  exact ⟨w, V₂, rd₂, rfl, hcp, hcomp x a V₀ rd₀ w V₂ rd₂ hx (ha.2 _) hcap₀ ⟨obs, hexec⟩⟩

end LeanObjectModel
