/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.Closure

/-!
# Applications at every arity (milestone 5)

`lean_apply_n` beyond the saturated case of `apply1_correct`: the
saturated application of one and two arguments (any arity is
`applyN_callPost_of_events`, `Closure.lean`), over-application of a closure
missing any number of arguments, and under-application (from a caller's
entry state, `applyUnderN`, `FixArgsEntry.lean`). The
closures' captures may be heap objects, and the closures may have any
count, multi-threaded included. The theorems that start from a
caller's entry state (`EntryOK` on the closure and the arguments) derive
capture preservation rather than assume it: a release keeps the shape
of everything the code's arguments reach (`ReleaseClosure.entryOK`), an
`apply_oversat` retirement erases only the unreferenced closure, and
increments change only counts. So their arguments may be heap objects,
represented in every heap that keeps the shapes of what they reach:
`apply1_scalar` and `apply1_erased` (tagged-scalar arguments, through
`apply1_callPost_of_events`), `apply2_correct` (two arguments, saturated),
`apply_overN_events` (over-application of a closure missing `ts.length`
arguments to `args ++ rest`, through `lean_apply_m`, which releases
first, or `apply_oversat`, which releases after the call; `apply_over1_events`
its one-argument case), `apply_over2_correct`
and `apply_over2_first_returns_events`. Without a caller's entry state,
`apply1_scalar_of_counts` asks that the closure not be multi-threaded
and, when exclusive, be unreferenced (`ReleaseClosure.capture_of`;
`OwnsRef.noRefsTo` gives this from the domains' sound counts), or that
its captures be tagged scalars; `apply_over1_computes` asks that an
exclusive closure be unreferenced (or its captures tagged scalars), and
not multi-threaded (or with tagged-scalar captures) only through
`lean_apply_m`; `applyUnder_correct` asks that it not be multi-threaded
whatever its captures, and, when exclusive, unreferenced or with
tagged-scalar captures; `apply2_of_release` and
`applyUnder_of_live` cover any count given capture preservation or
tagged-scalar captures:

- under-application (`fix_args`, which runs no code): `Apply.under`
  unfolds `Apply` to `FixArgs`; `FixArgs.result` finds the new closure,
  with the old fixed arguments followed by the new ones, in the heap
  after `f`'s release; `applyUnder_correct` shows that applying a closure
  representing `g : α → β → γ` (`IsFun2`) to one tagged-scalar argument
  representing `x` returns a closure representing `g x` (`IsFun`), when
  what the captures reach is live and well-formed;
- erased arguments and erased functions: `lean_box(0)` represents every
  value of an erased type (`LeanRepr.erased`, `scalarArg_erased`), so
  `apply1_scalar` gives `apply1_erased`; a tagged-scalar function drops its
  arguments and is its own result (`Apply.scalar`,
  `applyErased_satisfiable`);
- over-application, compositionally: `Apply.over` unfolds `Apply` to the
  call of the closure's code with the arguments it takes (from the state
  `OverCall` gives, within the code spec's `Pre`), and, after its return
  and `OverReturn`, the application of the result to the rest. The
  state `OverCall` gives is an entry state of the code's call from a
  frame holding the rest's references (`OverCall.entryOK`, either arm).
  `apply_overN_events` uses the effect contract (`CodeSpec.Legal`): the code's
  return is a legal run's, whose summary (`CallPost.summary`) carries the
  returned word and what the rest reaches through `f`'s release after
  the call, so the rest's application starts from an entry state from
  the caller's frame. `apply_over2_correct` applies it to two arguments
  through `apply_oversat`, the code's result a function value
  (`LeanRepr.ofCode`), and `apply1_callPost_of_events` the returned closure at
  any count. `apply_over1_computes` is the older statement from
  `ComputesAt`, with no entry state.

`IsFun2`'s saturated application is `apply2_correct`.
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile} {Γ : GlobalEnv}

/-! ## Tagged-scalar arguments -/

/-- The word `w` is a tagged scalar that represents `x` in every heap
(a scalar type's boxed value, a small `Nat`, an erased argument). -/
def ScalarArg {α : Type} [LeanRepr α] (x : α) (w : Nat) : Prop :=
  IsScalar w ∧ ∀ H, LeanRepr.boxed H x w

/-- `lean_box(0)` represents every value of an erased type. -/
theorem scalarArg_erased {α : Type} (x : α) : @ScalarArg α (LeanRepr.erased α) x (box 0) :=
  ⟨box_isScalar 0, fun _ => rfl⟩

/-! ## Unfolding `Apply` by arm -/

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
theorem CodeSpec.accepts1_of_accepts2 {E : RuntimeEnv A} {α β : Type} [LeanRepr α] [LeanRepr β] {spec : CodeSpec}
    {fixed : List Nat} {Cap : LeanHeap → Prop} {x : α} {a : Nat}
    (h : spec.Accepts2 E Γ (α := α) (β := β) fixed Cap) (hx : LeanRepr.Dom x) (ha : ScalarArg x a)
    (ha' : a < addrSpace) : spec.Accepts1 E Γ (α := β) (fixed ++ [a]) Cap := by
  refine ⟨fun c hc => ?_, h.2.1, fun y bw V rd F hy hb hw hcap hΓ hentry => ?_⟩
  · rcases List.mem_append.mp hc with hc | hc
    · exact h.1 c hc
    · simp only [List.mem_singleton] at hc; subst hc; exact ha'
  have e : fixed ++ [a] ++ [bw] = fixed ++ [a, bw] := by simp
  rw [e] at hw hentry ⊢
  exact h.2.2 x y a bw V rd F hx hy (ha.2 _) hb hw hcap hΓ hentry

/-- `Computes2` with a tagged-scalar first argument representing `x`,
fixed, is `Computes1` for `g x`, under the same capture invariant. -/
theorem CodeSpec.computes1_of_computes2 {α β γ : Type} [LeanRepr α] [LeanRepr β] [LeanRepr γ]
    {spec : CodeSpec} {fixed : List Nat} {Cap : LeanHeap → Prop} {g : α → β → γ} {x : α} {a : Nat}
    (h : spec.Computes2 Γ fixed Cap g) (hx : LeanRepr.Dom x) (ha : ScalarArg x a) :
    spec.Computes1 Γ (fixed ++ [a]) Cap (g x) := by
  intro y bw V rd r V' rd' hy hb hcap hΓ hpost
  have e : fixed ++ [a] ++ [bw] = fixed ++ [a, bw] := by simp
  rw [e] at hpost
  exact h x y a bw V rd r V' rd' hx hy (ha.2 _) hb hcap hΓ hpost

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
    (hf : IsFun2 E S Γ V.heap f g) (hx : LeanRepr.Dom x) (ha : ScalarArg x a) (ha' : a < addrSpace)
    (hst : ∀ hdr fn ar fixed, V.heap f = some (hdr, .closure fn ar fixed) →
      0 ≤ hdr.rc ∧ ((hdr.rc = 1 → NoRefsTo V.heap f) ∨ ∀ c ∈ fixed, IsScalar c))
    (h : Apply1 S E f a V rd (.ok (r, V', rd'))) : IsFun E S Γ V'.heap r (g x) := by
  obtain ⟨hp, hdr, fn, fixed, spec, Cap, hΓr, ho, -, hs, hself, hloc, hcap, hacc, hreal, hcomp⟩ := hf.unfold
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
  exact IsFun.fold ⟨hrp, hdr', fn, fixed ++ [a], spec, Cap, (hΓr.frame hsh).append_scalars (by simpa using ha.1),
    ho', ht, hs, hra, hloc.append [a], hkeep Cap hloc hcap, CodeSpec.accepts1_of_accepts2 hacc hx ha ha', hreal',
    CodeSpec.computes1_of_computes2 hcomp hx ha⟩

/-- Under-application of a closure whose captures are tagged scalars, of
any count, unless the release freed the new closure: `lean_apply_1(f,
a)` on a closure representing `g : α → β → γ` and a tagged scalar
representing `x` returns a closure representing `g x`. Its capture
invariant reads no heap (the captures' footprint is empty). -/
theorem applyUnder_of_live {α β γ : Type} [LeanRepr α] [LeanRepr β] [LeanRepr γ] {S : CodeSpecs}
    {E : RuntimeEnv A} {V V' : AllocView} {rd rd' : ByteReader} {f a r : Nat} {g : α → β → γ} {x : α}
    (hf : IsFun2 E S Γ V.heap f g) (hx : LeanRepr.Dom x) (ha : ScalarArg x a) (ha' : a < addrSpace)
    (hsc : ∀ hdr fn ar fixed, V.heap f = some (hdr, .closure fn ar fixed) → ∀ c ∈ fixed, IsScalar c)
    (h : Apply1 S E f a V rd (.ok (r, V', rd'))) (hlive : (V'.heap r).isSome) :
    IsFun E S Γ V'.heap r (g x) := by
  obtain ⟨hp, hdr, fn, fixed, spec, Cap, hΓr, ho, -, hs, -, hloc, hcap, hacc, hreal, hcomp⟩ := hf.unfold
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
  exact IsFun.fold ⟨hrp, hdr', fn, fixed ++ [a], spec, Cap,
    (hΓr.frame fun d ⟨c, hc, hd⟩ => absurd hd (Footprint.not_of_isScalar (hsc c hc))).append_scalars
      (by simpa using ha.1), ho', ht, hs, hra, hloc.append [a],
    hloc _ _ (fun d ⟨c, hc, hd⟩ => absurd hd (Footprint.not_of_isScalar (hsc c hc))) hcap,
    CodeSpec.accepts1_of_accepts2 hacc hx ha ha', hreal',
    CodeSpec.computes1_of_computes2 hcomp hx ha⟩

/-! ## Tagged-scalar and erased arguments -/

/-- `lean_apply_1(f, a)` on a closure representing `g`, at any count, and
a tagged scalar representing `x`, from a caller's entry state on both,
returns the representation of `g x` (`apply1_callPost_of_events`: the release
keeps what the captures reach, and a tagged scalar's representation
reads no heap). -/
theorem apply1_scalar {α β : Type} [LeanRepr α] [LeanRepr β] {S : CodeSpecs} {E : RuntimeEnv A}
    {F : CallFrame} {V V' : AllocView} {rd rd' : ByteReader} {f a r : Nat}
    {g : α → β} {x : α} (hf : IsFun E S Γ V.heap f g) (hx : LeanRepr.Dom x) (ha : ScalarArg x a)
    (ha' : a < addrSpace) (hentry : EntryOK A F Γ.roots [f, a] V rd) (hΓ : Γ.inv V.heap)
    (h : Apply1 S E f a V rd (.ok (r, V', rd'))) : LeanRepr.boxed V'.heap (g x) r := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hres⟩ :=
    apply1_callPost_of_events hf hx (fun _ _ => ha.2 _) ha' hentry hΓ h
  exact hres

/-- `lean_apply_1(f, a)` on a closure representing `g` (not
multi-threaded and, when exclusive, unreferenced, or with tagged-scalar
captures at any count) and a tagged scalar representing `x` returns the
representation of `g x`: a tagged scalar's representation survives any
release, and the captures' invariant this one, where the release
leaves the global environment's invariant holding (trivially, with no
globals). Without a caller's entry state; `apply1_scalar` asks for one
instead of the count condition and derives the invariant. -/
theorem apply1_scalar_of_counts {α β : Type} [LeanRepr α] [LeanRepr β] {S : CodeSpecs} {E : RuntimeEnv A}
    {V V' : AllocView} {rd rd' : ByteReader} {f a r : Nat} {g : α → β} {x : α}
    (hf : IsFun E S Γ V.heap f g) (hx : LeanRepr.Dom x) (ha : ScalarArg x a)
    (hst : ∀ hdr fn ar fixed, V.heap f = some (hdr, .closure fn ar fixed) →
      (0 ≤ hdr.rc ∧ (hdr.rc = 1 → NoRefsTo V.heap f)) ∨ ∀ c ∈ fixed, IsScalar c)
    (hΓ : ∀ V₁ rd₁, ReleaseClosure f V rd V₁ rd₁ → Γ.inv V₁.heap)
    (h : Apply1 S E f a V rd (.ok (r, V', rd'))) : LeanRepr.boxed V'.heap (g x) r := by
  obtain ⟨hdr, fn, fixed, spec, Cap, V₁, rd₁, ho, -, hself, hloc, hcap, -, hc, hrel, -, hpost⟩ :=
    apply1_cases hf h
  exact hc x a V₁ rd₁ r V' rd' hx (ha.2 _)
    (ReleaseClosure.capture_of ho hself (hst _ _ _ _ ho) hloc hcap hrel) (hΓ _ _ hrel) hpost

/-- Applying a closure to an erased argument: `lean_apply_1(f,
lean_box(0))`, on a closure representing `g` (as for `apply1_scalar`) whose
parameter is erased (`LeanRepr.erased`), returns the representation of
`g x` for every `x`. -/
theorem apply1_erased {α β : Type} [LeanRepr β] {S : CodeSpecs} {E : RuntimeEnv A}
    {F : CallFrame} {V V' : AllocView} {rd rd' : ByteReader} {f r : Nat} {g : α → β}
    (hf : @IsFun A E α β (LeanRepr.erased α) _ S Γ V.heap f g) (hentry : EntryOK A F Γ.roots [f, box 0] V rd)
    (hΓ : Γ.inv V.heap) (h : Apply1 S E f (box 0) V rd (.ok (r, V', rd'))) (x : α) :
    LeanRepr.boxed V'.heap (g x) r :=
  @apply1_scalar A Γ α β (LeanRepr.erased α) _ S E F V V' rd rd' f (box 0) r g x hf trivial
    (scalarArg_erased x) (by decide) hentry hΓ h

/-! ## Saturated application of two arguments -/

/-- `lean_apply_2(f, a, b)` on a closure representing `g : α → β → γ`,
of any count, and tagged scalars representing `x` and `y`: the closure
is released, and from any release that keeps the shapes of what the
captures reach (every release does when they are tagged scalars) and
leaves the global environment's invariant holding, the result
represents `g x y`. -/
theorem apply2_of_release {α β γ : Type} [LeanRepr α] [LeanRepr β] [LeanRepr γ] {S : CodeSpecs}
    {E : RuntimeEnv A} {V V' : AllocView} {rd rd' : ByteReader} {f a b r : Nat} {g : α → β → γ}
    {x : α} {y : β} (hf : IsFun2 E S Γ V.heap f g) (hx : LeanRepr.Dom x) (hy : LeanRepr.Dom y)
    (ha : ScalarArg x a) (hb : ScalarArg y b) (h : Apply S E f [a, b] V rd (.ok (r, V', rd'))) :
    ∃ hdr fn fixed V₁ rd₁, V.heap f = some (hdr, .closure fn (fixed.length + 2) fixed) ∧
      ReleaseClosure f V rd V₁ rd₁ ∧
      ((∀ d, (∃ c ∈ fixed, Footprint V.heap c d) → SameShape V.heap V₁.heap d) → Γ.inv V₁.heap →
        LeanRepr.boxed V'.heap (g x y) r) := by
  obtain ⟨hp, hdr, fn, fixed, spec, Cap, hΓr, ho, -, hs, -, hloc, hcap, -, -, hcomp⟩ := hf.unfold
  obtain ⟨spec', hs', V₁, rd₁, hrel, -, hpost⟩ := Apply.exact ho hp.not_isScalar (by simp) h
  rw [hs] at hs'; cases hs'
  exact ⟨hdr, fn, fixed, V₁, rd₁, ho, hrel, fun hsh hΓ =>
    hcomp x y a b V₁ rd₁ r V' rd' hx hy (ha.2 _) (hb.2 _) (hloc _ _ hsh hcap) hΓ hpost⟩

/-- `lean_apply_2(f, a, b)` on a closure representing `g : α → β → γ`
(`IsFun2`, at any count, its captures heap objects or tagged scalars),
with `a` and `b` representing `x` and `y` in every heap keeping the
shapes of what they reach, from a caller's entry state on the closure
and both (`EntryOK`), returns the representation of `g x y`: the
release keeps the shape of everything the code's arguments reach
(`ReleaseClosure.entryOK`), so the capture invariant and the
arguments' representations hold at the code's entry. This is the
result's correctness (`Computes2`) only: it does not check the
arguments' word widths or give the call's legal run (`Accepts2`'s
domain, which `apply1_callPost_events` uses for one argument). -/
theorem apply2_correct {α β γ : Type} [LeanRepr α] [LeanRepr β] [LeanRepr γ] {S : CodeSpecs}
    {E : RuntimeEnv A} {F : CallFrame} {V V' : AllocView} {rd rd' : ByteReader}
    {f a b r : Nat} {g : α → β → γ} {x : α} {y : β} (hf : IsFun2 E S Γ V.heap f g) (hx : LeanRepr.Dom x)
    (hy : LeanRepr.Dom y)
    (ha : ∀ H, (∀ d, Footprint V.heap a d → SameShape V.heap H d) → LeanRepr.boxed H x a)
    (hb : ∀ H, (∀ d, Footprint V.heap b d → SameShape V.heap H d) → LeanRepr.boxed H y b)
    (hentry : EntryOK A F Γ.roots [f, a, b] V rd) (hΓ : Γ.inv V.heap) (h : Apply S E f [a, b] V rd (.ok (r, V', rd'))) :
    LeanRepr.boxed V'.heap (g x y) r := by
  obtain ⟨hp, hdr, fn, fixed, spec, Cap, hΓr, ho, -, hs, -, hloc, hcap, -, -, hcomp⟩ := hf.unfold
  obtain ⟨spec', hs', V₁, rd₁, hrel, -, hpost⟩ := Apply.exact ho hp.not_isScalar (by simp) h
  rw [hs] at hs'; cases hs'
  obtain ⟨-, hsh⟩ := ReleaseClosure.entryOK hentry hp.not_isScalar ho hrel
  have hroots : ∀ c ∈ fixed ++ [a, b], ∀ d, Footprint V.heap c d →
      Reachable V.heap (fun q => 0 < argRefs (fixed ++ [a, b]) q) d := fun c hc d hd =>
    hd.mono_roots fun q ⟨hq, hns⟩ => argRefs_pos (hq ▸ hc) hns
  exact hcomp x y a b V₁ rd₁ r V' rd' hx hy (ha _ fun d hd => hsh d (hroots a (by simp) d hd))
    (hb _ fun d hd => hsh d (hroots b (by simp) d hd))
    (hloc _ _ (fun d ⟨c, hc, hd⟩ => hsh d (hroots c (List.mem_append_left _ hc) d hd)) hcap)
    (ReleaseClosure.globalsInv hentry hp.not_isScalar ho hrel hΓ) hpost

/-! ## Over-application -/

/-- `IsFun` without `Accepts1`, `ClosureRealizable` and the global
environment's realizability (`GlobalEnv.Realizable`): a closure missing
one argument, not among its fixed arguments, whose code computes `g`
(`Computes1`) under a local capture invariant that holds now, and under
the environment's invariant, which nothing here says any state has. So
`apply_over1_computes`, stated with it, makes its result conditional on
the invariant at the actual callee entry. It is implied by `IsFun`
(`IsFun.computesAt`), whose code may allocate and end in a resource
failure (`CodeSpec.Progress`). -/
def ComputesAt {α β : Type} [LeanRepr α] [LeanRepr β] (S : CodeSpecs) (Γ : GlobalEnv) (H : LeanHeap)
    (w : Nat) (g : α → β) : Prop :=
  IsObjPtr w ∧ ∃ hdr fn fixed spec, ∃ Cap : LeanHeap → Prop,
    H w = some (hdr, .closure fn (fixed.length + 1) fixed) ∧
    hdr.tag = Layout.tagClosure ∧ S fn = some spec ∧ w ∉ fixed ∧ CapturesLocal fixed Cap ∧
    Cap H ∧ spec.Computes1 Γ fixed Cap g

theorem IsFun.computesAt {E : RuntimeEnv A} {α β : Type} [LeanRepr α] [LeanRepr β] {S : CodeSpecs} {H : LeanHeap}
    {w : Nat} {g : α → β} (h : IsFun E S Γ H w g) : ComputesAt S Γ H w g := by
  obtain ⟨hp, hdr, fn, fixed, spec, Cap, hΓr, ho, ht, hs, hself, hloc, hcap, -, -, hc⟩ := h.unfold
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
the rest, after `f`'s release (`OverReturn`), where the global
environment's invariant holds at the call (trivially, with no globals;
`apply_over1_events` derives it from a caller's entry state). That release leaves the
heap as the code returned it (through `lean_apply_m`, which released `f`
before the call, or for an exclusive `f`, whose retired block is freed),
or drops a shared `f`. The call's outcome is exposed, so a caller can
use what it knows of it (an `ApplyOverPre`'s `Rest`, or the rules'
summary). -/
theorem apply_over1_computes {α δ : Type} [LeanRepr α] [LeanRepr δ] {S : CodeSpecs} {E : RuntimeEnv A}
    {V : AllocView} {rd : ByteReader} {f a : Nat} {rest : List Nat} {g : α → δ} {x : α}
    {out : Nat × AllocView × ByteReader}
    (hf : ComputesAt S Γ V.heap f g) (hx : LeanRepr.Dom x) (ha : ScalarArg x a) (hrest : rest ≠ [])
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
      (Γ.inv V₀.heap → LeanRepr.boxed V₂.heap (g x) w) ∧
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
    fun hΓ => hcomp x a V₀ rd₀ w V₂ rd₂ hx (ha.2 _) hcap₀ hΓ hpost,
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
    {held : Nat → Nat} {f n : Nat} {o : Obj} (hI : CallInv A F G ⟨V, rd, held, [], []⟩) (hh : 0 < held f)
    (ho : V.heap f = some o) (h1 : o.1.rc = 1) (hn : (f, n) ∈ V.blocks) :
    CallInv A ⟨F.ext, (f, n) :: F.reserved⟩ G
      ⟨V.retire f n, rd, fun q => held q - (if q = f then 1 else 0) + o.2.refs.count q, [], []⟩ ∧
      (f, n) ∉ F.reserved := by
  have hfree : FreeObject f V rd (.ok (V.freeObj f, rd)) := ⟨o, n, ho, hn, rfl, fun _ _ => rfl⟩
  have hI' := (CallStep.inv_free (s := ⟨V, rd, held, [], []⟩) hI hh ho h1 hfree).1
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
    (fun _ h => nomatch h), (fun _ h => nomatch h), fun b hb => ?_, hI'.storage, List.nodup_nil,
    (fun _ h => nomatch h), (fun _ h => nomatch h), fun _ _ h => nomatch h⟩, hnot⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨List.mem_cons_self, List.not_mem_nil⟩
  · exact ⟨List.mem_cons_of_mem _ (hI'.reserved b hb).1, List.not_mem_nil⟩

/-- The tokens of a call on two lists of words are those of each. -/
theorem argRefs_append (l₁ l₂ : List Nat) (q : Nat) :
    argRefs (l₁ ++ l₂) q = argRefs l₁ q + argRefs l₂ q := by
  simp only [argRefs, List.count_append]; split <;> rfl

/-- The tokens of an over-application's call: the caller's on `f`,
`args` and `rest`, less `f`'s, with the closure's fixed arguments', are
those of the code's call on the fixed arguments and `args`, and
`rest`'s. -/
theorem argRefs_overSplit {f fn ar : Nat} {fixed args rest : List Nat} (hf : ¬ IsScalar f) (q : Nat) :
    argRefs (f :: (args ++ rest)) q - (if q = f then 1 else 0) + (ObjBody.closure fn ar fixed).refs.count q =
      argRefs (fixed ++ args) q + argRefs rest q := by
  rw [argRefs_release hf (args ++ rest) q, ← List.append_assoc, argRefs_append]

/-- **The first call of an over-application starts from an entry
state** (either arm, heap arguments, a closure missing any number of
arguments): from the caller's entry state on `f`, the arguments `args`
the code takes and the rest `rest`, the state `OverCall` gives
(`lean_apply_m`'s release, or `apply_oversat`'s retirement of an
exclusive `f` or increments of a shared one's fixed arguments) is an
entry state of the code's call on the fixed arguments and `args`, from
a frame holding `rest`'s references, one per occurrence (and a shared
`f`'s reference, or an exclusive `f`'s retired block, reserved), with
the caller's globals, and it keeps the shape of everything the code's
arguments and `rest` reach. -/
theorem OverCall.entryOK {F : CallFrame} {G : Nat → Prop} {V V₀ : AllocView} {rd rd₀ : ByteReader}
    {rf : Bool} {f n fn ar : Nat} {args rest : List Nat} {hdr : ObjHdr} {fixed : List Nat}
    (hI : EntryOK A F G (f :: (args ++ rest)) V rd) (hp : ¬ IsScalar f) (hself : f ∉ fixed)
    (ho : V.heap f = some (hdr, .closure fn ar fixed))
    (hcall : OverCall rf f hdr fn ar fixed n V rd V₀ rd₀) :
    EntryOK A ⟨fun q => F.ext q + (argRefs rest q + if rf = false ∧ hdr.rc ≠ 1 then single f q else 0),
        if rf = false ∧ hdr.rc = 1 then (f, n) :: F.reserved else F.reserved⟩
      G (fixed ++ args) V₀ rd₀ ∧
      ∀ d, Reachable V.heap (fun q => 0 < argRefs (fixed ++ (args ++ rest)) q) d →
        SameShape V.heap V₀.heap d := by
  have hhf : 0 < argRefs (f :: (args ++ rest)) f := argRefs_pos (by simp) hp
  have hsplit := argRefs_overSplit (fn := fn) (ar := ar) (fixed := fixed) (args := args)
    (rest := rest) hp
  have hle : ∀ q, (if q = f then 1 else 0) ≤ argRefs (f :: (args ++ rest)) q := fun q => by
    split
    · subst_vars; exact hhf
    · exact Nat.zero_le _
  unfold OverCall at hcall
  split at hcall
  · rename_i hrf
    obtain ⟨hE₁, hsh⟩ := ReleaseClosure.entryOK hI hp ho hcall
    have e : (⟨fun q => F.ext q + (argRefs rest q + if rf = false ∧ hdr.rc ≠ 1 then single f q else 0),
        if rf = false ∧ hdr.rc = 1 then (f, n) :: F.reserved else F.reserved⟩ : CallFrame) =
        ⟨fun q => F.ext q + argRefs rest q, F.reserved⟩ := by simp [hrf]
    rw [e]
    exact ⟨CallInv.frame_out (e := argRefs rest) (CallInv.of_held (fun q => by
      show argRefs (fixed ++ (args ++ rest)) q = _
      rw [← List.append_assoc, argRefs_append]) hE₁), hsh⟩
  · rename_i hrf
    split at hcall
    · rename_i h1
      obtain ⟨hn, -, rfl, rfl⟩ := hcall
      obtain ⟨-, hheld, hno⟩ := hI.exclusive ho h1 hhf
      obtain ⟨hI₀, -⟩ := CallInv.retire hI hhf ho h1 hn
      have e : (⟨fun q => F.ext q + (argRefs rest q + if rf = false ∧ hdr.rc ≠ 1 then single f q else 0),
          if rf = false ∧ hdr.rc = 1 then (f, n) :: F.reserved else F.reserved⟩ : CallFrame) =
          ⟨fun q => F.ext q + argRefs rest q, (f, n) :: F.reserved⟩ := by simp [hrf, h1]
      rw [e]
      refine ⟨CallInv.frame_out (e := argRefs rest) (CallInv.of_held (fun q => by
        have := hsplit q; have := hle q
        show argRefs (f :: (args ++ rest)) q - (if q = f then 1 else 0) +
          (ObjBody.closure fn ar fixed).refs.count q = argRefs (fixed ++ args) q + argRefs rest q
        omega) hI₀), fun d hd => ?_⟩
      have h1' : argRefs (f :: (args ++ rest)) f = 1 := hheld
      have e2 := argRefs_append [f] (args ++ rest) f
      have e3 := argRefs_append fixed (args ++ rest) f
      have e4 : argRefs [f] f = 1 := by simp [argRefs, hp]
      have e5 : argRefs fixed f = 0 := by simp [argRefs, hp, List.count_eq_zero.mpr hself]
      simp only [List.singleton_append] at e2
      have hdf : d ≠ f := Reachable.ne_of_noRefsTo hno (fun q hq e => by
        have hq' : 0 < argRefs (fixed ++ (args ++ rest)) q := hq
        subst e; omega) hd
      simp [SameShape, AllocView.retire, LeanHeap.erase, hdf]
    · rename_i h1
      have hI₁ := CallInv.incEach hI (ws := (ObjBody.closure fn ar fixed).refs)
        (fun c hc => ⟨hI.wf.1.2.1 f _ ho c hc, .edge (.root (.inl hhf)) ho hc⟩) hcall
      have e : (⟨fun q => F.ext q + (argRefs rest q + if rf = false ∧ hdr.rc ≠ 1 then single f q else 0),
          if rf = false ∧ hdr.rc = 1 then (f, n) :: F.reserved else F.reserved⟩ : CallFrame) =
          ⟨fun q => F.ext q + (argRefs rest q + single f q), F.reserved⟩ := by simp [hrf, h1]
      rw [e]
      exact ⟨CallInv.frame_out (e := fun q => argRefs rest q + single f q)
        (CallInv.of_held (fun q => by
          have := hsplit q; have := hle q
          show _ = argRefs (fixed ++ args) q + (argRefs rest q + single f q)
          simp only [single]; split <;> simp_all <;> omega) hI₁),
        fun d _ => IncEach.sameShape hcall d⟩

/-- The state `OverCall` gives keeps the shape of what the caller's
references reach: a release keeps it (`ReleaseClosure.keeps_protected`),
an exclusive closure, retired, is not the caller's and nothing refers to
it, and increments change only counts. -/
theorem OverCall.keeps_protected {F : CallFrame} {G : Nat → Prop} {V V₀ : AllocView}
    {rd rd₀ : ByteReader} {rf : Bool} {f n fn ar : Nat} {args : List Nat} {hdr : ObjHdr}
    {fixed : List Nat} (hI : EntryOK A F G (f :: args) V rd) (hp : ¬ IsScalar f)
    (ho : V.heap f = some (hdr, .closure fn ar fixed))
    (hcall : OverCall rf f hdr fn ar fixed n V rd V₀ rd₀) :
    ∀ d, Protected F V.heap d → SameShape V.heap V₀.heap d := by
  have hhf : 0 < argRefs (f :: args) f := argRefs_pos (by simp) hp
  intro d hd
  unfold OverCall at hcall
  split at hcall
  · exact ReleaseClosure.keeps_protected hI hp ho hcall d hd
  · split at hcall
    · rename_i h1
      obtain ⟨-, -, rfl, -⟩ := hcall
      obtain ⟨hext, -, hno⟩ := hI.exclusive ho h1 hhf
      have hdf : d ≠ f := Reachable.ne_of_noRefsTo hno (fun q (hq : 0 < F.ext q) e => by
        subst e; omega) hd
      simp [SameShape, AllocView.retire, LeanHeap.erase, hdf]
    · exact IncEach.sameShape hcall d

/-- **The callee state of an over-application's first call is a
compatible entry**, either arm: from a caller's entry
state on the closure `f`, the arguments `args` its code takes and the
rest, with `Γ`'s globals and invariant, at which what `f`'s fixed
arguments reach has the shapes it has in `H`, and `args` are 64-bit and
represent `xs` in every heap keeping the shapes of what they reach, the
state `OverCall` gives is a `CallEntry`, from the frame
`OverCall.entryOK` gives. -/
theorem OverCall.callEntry {ts : List ReprTy} {xs : ReprTy.Args ts} {H : LeanHeap} {F : CallFrame}
    {V V₀ : AllocView} {rd rd₀ : ByteReader} {rf : Bool} {f n fn ar : Nat} {args rest : List Nat}
    {hdr : ObjHdr} {fixed : List Nat}
    (hI : EntryOK A F Γ.roots (f :: (args ++ rest)) V rd) (hp : ¬ IsScalar f) (hself : f ∉ fixed)
    (ho : V.heap f = some (hdr, .closure fn ar fixed))
    (hH : ∀ a, (∃ c ∈ fixed, Footprint H c a) → SameShape H V.heap a) (hΓ : Γ.inv V.heap)
    (hws : ∀ w ∈ args, w < addrSpace)
    (ha : ∀ H', (∀ d, (∃ c ∈ args, Footprint V.heap c d) → SameShape V.heap H' d) →
      ReprTy.ArgsBoxed H' ts xs args)
    (hcall : OverCall rf f hdr fn ar fixed n V rd V₀ rd₀) :
    ∃ F₀, CallEntry A Γ ts H fixed xs args V₀ rd₀ F₀ := by
  obtain ⟨hE₀, hsh₀⟩ := OverCall.entryOK hI hp hself ho hcall
  have hroot : ∀ c ∈ fixed ++ args, ∀ d, Footprint V.heap c d →
      Reachable V.heap (fun q => 0 < argRefs (fixed ++ (args ++ rest)) q) d := fun c hc d hd =>
    hd.mono_roots fun q ⟨hq, hns⟩ => argRefs_pos (by
      subst hq; rw [← List.append_assoc]; exact List.mem_append_left _ hc) hns
  refine ⟨_, hE₀, GlobalEnv.inv_of_protected hI.globals (OverCall.keeps_protected hI hp ho hcall) hΓ,
    fun w hw => ?_, fun a ⟨c, hc, hca⟩ => ?_,
    ha _ fun d ⟨c, hc, hd⟩ => hsh₀ d (hroot c (List.mem_append_right _ hc) d hd)⟩
  · rcases List.mem_append.mp hw with hw | hw
    · exact (hI.wf.1.objAt ho).2.1.2.2.2.2.2.1 w (by simp [ObjBody.fields, hw])
    · exact hws w hw
  · exact (hH a ⟨c, hc, hca⟩).trans (hsh₀ a (hroot c (List.mem_append_left _ hc) a
      (Footprint.sameShape_mono (fun d hd => hH d ⟨c, hc, hd⟩) hca)))

/-- **The callability bound covers an over-application's first call**
(the room a callable binding promises), either arm: for each tuple a binding promises
(`CallableOnN`, in the caller's heap), the bound `OverCallBound` gives
at any state `OverCall` reaches from a caller's entry state on the
closure, words representing the tuple and more is at most the promise's
`B`, as that state is a compatible entry (`OverCall.callEntry`). -/
theorem CallableOnN.overCallBound_le {ts : List ReprTy} {S : CodeSpecs} {H : LeanHeap} {f : Nat}
    {D : ReprTy.Args ts → Prop} {hdr : ObjHdr} {fn ar : Nat} {fixed : List Nat}
    (hc : CallableOnN A S Γ ts H f D) (hp : ¬ IsScalar f) (hself : f ∉ fixed)
    (ho : H f = some (hdr, .closure fn ar fixed)) {xs : ReprTy.Args ts} (hx : ReprTy.ArgsDom ts xs)
    (hD : D xs) :
    ∃ B : Nat, (∃ hdr fn fixed spec ws V rd F, H f = some (hdr, .closure fn (fixed.length + ts.length) fixed) ∧
        S fn = some spec ∧ CallEntry A Γ ts H fixed xs ws V rd F ∧ V.Room A B) ∧
      ∀ (rf : Bool) (F : CallFrame) (args rest : List Nat) (V V₀ : AllocView) (rd rd₀ : ByteReader) (B' : Nat),
        V.heap f = H f → (∀ a, (∃ c ∈ fixed, Footprint H c a) → SameShape H V.heap a) →
        EntryOK A F Γ.roots (f :: (args ++ rest)) V rd → Γ.inv V.heap → (∀ w ∈ args, w < addrSpace) →
        (∀ H', (∀ d, (∃ c ∈ args, Footprint V.heap c d) → SameShape V.heap H' d) →
          ReprTy.ArgsBoxed H' ts xs args) →
        OverCallBound rf S f args V rd V₀ rd₀ B' → B' ≤ B := by
  obtain ⟨B, hB, hroom⟩ := hc.bound hx hD
  refine ⟨B, hroom, fun rf F args rest V V₀ rd rd₀ B' hwv hH hentry hΓ hws ha
    ⟨hdr', fn', fixed', spec, n, ho', hs, hcall, hB'⟩ => ?_⟩
  rw [hwv, ho] at ho'
  simp only [Option.some.injEq, Prod.mk.injEq, ObjBody.closure.injEq] at ho'
  obtain ⟨rfl, rfl, rfl, rfl⟩ := ho'
  rw [hB']
  obtain ⟨F₀, hce⟩ := OverCall.callEntry (rest := rest) hentry hp hself (hwv.trans ho) hH hΓ hws ha hcall
  exact hB hdr fn _ fixed spec args V₀ rd₀ F₀ ho hs hce

/-- **An over-application's first call returns, at any arity** (under
the allocator premise; a failed mark aside), on the arm the runtime takes for `args ++ rest` (`lean_apply_m`
past `Layout.closureMaxArgs` arguments, `apply_oversat` otherwise, as
`applyCase` and `apply_overN_events` pick it): `lean_apply_n(f, args ++ rest)`
on a closure missing
exactly `ts.length` arguments and representing `g` (`IsFunN`), with
`args` representing `xs` in every heap keeping the shapes of what they
reach, from any caller state the binding's precondition `P` admits: the
code's execution from the state `OverCall` gives (`lean_apply_m`'s
release or `apply_oversat`'s retirement or increments, an entry state by
`OverCall.entryOK`) returns, where the binding established room for the
code's bound at every such state (`RoomAfter` through `OverCallBound`,
with the retired block or the shared closure in the view) and the
allocator serves it, or ends in a failed mark (`markFailed`: `new[]` refused a worklist growth request of one of the code's `lean_mark_mt`s, which `AllocServesE` does not promise; excluded under `new[]`'s premise, `apply_overN_first_returns_served`); a return's result represents `g`
applied to `xs`. The
continuation, the returned value applied to the rest, is another
application with its own return promise (`applyN_returns_on_events` or this,
again), from the state after `f`'s release; `apply_overN_events` recovers that
entry state from an application already known to succeed as a whole,
not from the first call's return alone. `rest` is nonempty, as in
`apply_overN_events`: with none, the runtime saturates instead. -/
theorem apply_overN_first_returns_events {E : RuntimeEnv A} {ts : List ReprTy} {δ : Type} [LeanRepr δ]
    {S : CodeSpecs} {F : CallFrame} {P : AllocView → ByteReader → Prop}
    {V V₀ : AllocView} {rd rd₀ : ByteReader} {f n : Nat} {args rest : List Nat} {g : ReprTy.Fun ts δ}
    {xs : ReprTy.Args ts} {hdr : ObjHdr} {fn : Nat} {fixed : List Nat} {spec : CodeSpec} {io : ICallObs}
    {out : Outcome (Nat × AllocView × ByteReader)}
    (hf : IsFunN E S Γ ts V.heap f g) (hx : ReprTy.ArgsDom ts xs)
    (ha : ∀ H, (∀ d, (∃ c ∈ args, Footprint V.heap c d) → SameShape V.heap H d) →
      ReprTy.ArgsBoxed H ts xs args)
    (ha' : ∀ w ∈ args, w < addrSpace) (_hrest : rest ≠ [])
    (hentry : EntryOK A F Γ.roots (f :: (args ++ rest)) V rd)
    (hΓ : Γ.inv V.heap) (hP : P V rd) (ho : V.heap f = some (hdr, .closure fn (fixed.length + ts.length) fixed))
    (hs : S fn = some spec) (hroom : RoomAfter A P
      (OverCallBound (decide (Layout.closureMaxArgs < (args ++ rest).length)) S f args))
    (hcall : OverCall (decide (Layout.closureMaxArgs < (args ++ rest).length)) f hdr fn (fixed.length + ts.length) fixed n V rd V₀ rd₀)
    (hexec : spec.Exec (fixed ++ args) V₀ rd₀ io out) {M : AllocRel}
    (hA : AllocServesE A (CallState.entry (fixed ++ args) V₀ rd₀) spec.globals
      (spec.bound (fixed ++ args) V₀.heap) M)
    (hF : io.Follows (CallState.entry (fixed ++ args) V₀ rd₀) M) :
    (∃ w V₂ rd₂, out = .ok (w, V₂, rd₂) ∧
      SCallPost E spec.globals spec.policy (fixed ++ args) V₀ rd₀ io (.ok (w, V₂, rd₂)) ∧
      LeanRepr.boxed V₂.heap (g.app xs) w) ∨
    ∃ w prior n V' rd', io.ending = some (.markFailed w prior n V' rd') := by
  have hp := hf.1.not_isScalar
  obtain ⟨-, -, hdr', fn', fixed', spec', Cap, -, ho', -, hs', hself, hloc, hcap, hacc, -, hcomp⟩ := hf
  rw [ho] at ho'
  simp only [Option.some.injEq, Prod.mk.injEq, ObjBody.closure.injEq] at ho'
  obtain ⟨rfl, rfl, -, rfl⟩ := ho'
  rw [hs] at hs'; cases hs'
  obtain ⟨F₀, hE₀, hΓ₀, hw₀, hsh₀, hax₀⟩ :=
    OverCall.callEntry (H := V.heap) (xs := xs) hentry hp hself ho (fun _ _ => rfl) hΓ ha' ha hcall
  have hcap₀ : Cap V₀.heap := hloc _ _ hsh₀ hcap
  obtain ⟨-, hL, hPr⟩ := hacc.2.2 xs args V₀ rd₀ F₀ hx hax₀ hw₀ hcap₀ hΓ₀ hE₀
  have hlen : args.length = ts.length := (ha V.heap fun _ _ => rfl).length
  have hbd : OverCallBound (decide (Layout.closureMaxArgs < (args ++ rest).length)) S f args V rd V₀ rd₀ (spec.bound (fixed ++ args) V₀.heap) := by
    refine ⟨hdr, fn, fixed, spec, n, ?_, hs, ?_, rfl⟩ <;> rw [hlen] <;> assumption
  rcases CodeSpec.returns_events hL hPr hexec hA hF (hroom V rd V₀ rd₀ _ hP hbd) with
    ⟨w, V₂, rd₂, rfl, hcp⟩ | hmf
  · exact .inl ⟨w, V₂, rd₂, rfl, hcp, hcomp xs args V₀ rd₀ w V₂ rd₂ hx hax₀ hcap₀ hΓ₀ ⟨io, hexec⟩⟩
  · exact .inr hmf

/-- **An over-application's first call returns, at any arity, under
both allocators' premises** (SPILLSERVE): `apply_overN_first_returns_events`
with `new[]` serving the code's bound at the state `OverCall` gives
(`NewServesE`) and the execution following it (`ICallObs.FollowsNew`):
a return, whose result represents `g` applied to `xs`. -/
theorem apply_overN_first_returns_served {E : RuntimeEnv A} {ts : List ReprTy} {δ : Type} [LeanRepr δ]
    {S : CodeSpecs} {F : CallFrame} {P : AllocView → ByteReader → Prop}
    {V V₀ : AllocView} {rd rd₀ : ByteReader} {f n : Nat} {args rest : List Nat} {g : ReprTy.Fun ts δ}
    {xs : ReprTy.Args ts} {hdr : ObjHdr} {fn : Nat} {fixed : List Nat} {spec : CodeSpec} {io : ICallObs}
    {out : Outcome (Nat × AllocView × ByteReader)}
    (hf : IsFunN E S Γ ts V.heap f g) (hx : ReprTy.ArgsDom ts xs)
    (ha : ∀ H, (∀ d, (∃ c ∈ args, Footprint V.heap c d) → SameShape V.heap H d) →
      ReprTy.ArgsBoxed H ts xs args)
    (ha' : ∀ w ∈ args, w < addrSpace) (_hrest : rest ≠ [])
    (hentry : EntryOK A F Γ.roots (f :: (args ++ rest)) V rd)
    (hΓ : Γ.inv V.heap) (hP : P V rd) (ho : V.heap f = some (hdr, .closure fn (fixed.length + ts.length) fixed))
    (hs : S fn = some spec) (hroom : RoomAfter A P
      (OverCallBound (decide (Layout.closureMaxArgs < (args ++ rest).length)) S f args))
    (hcall : OverCall (decide (Layout.closureMaxArgs < (args ++ rest).length)) f hdr fn (fixed.length + ts.length) fixed n V rd V₀ rd₀)
    (hexec : spec.Exec (fixed ++ args) V₀ rd₀ io out) {M : AllocRel}
    (hA : AllocServesE A (CallState.entry (fixed ++ args) V₀ rd₀) spec.globals
      (spec.bound (fixed ++ args) V₀.heap) M)
    (hF : io.Follows (CallState.entry (fixed ++ args) V₀ rd₀) M) {N : NewRel}
    (hN : NewServesE A (CallState.entry (fixed ++ args) V₀ rd₀) spec.globals
      (spec.bound (fixed ++ args) V₀.heap) M N)
    (hFN : io.FollowsNew N) :
    ∃ w V₂ rd₂, out = .ok (w, V₂, rd₂) ∧
      SCallPost E spec.globals spec.policy (fixed ++ args) V₀ rd₀ io (.ok (w, V₂, rd₂)) ∧
      LeanRepr.boxed V₂.heap (g.app xs) w := by
  have hp := hf.1.not_isScalar
  obtain ⟨-, -, hdr', fn', fixed', spec', Cap, -, ho', -, hs', hself, hloc, hcap, hacc, -, hcomp⟩ := hf
  rw [ho] at ho'
  simp only [Option.some.injEq, Prod.mk.injEq, ObjBody.closure.injEq] at ho'
  obtain ⟨rfl, rfl, -, rfl⟩ := ho'
  rw [hs] at hs'; cases hs'
  obtain ⟨F₀, hE₀, hΓ₀, hw₀, hsh₀, hax₀⟩ :=
    OverCall.callEntry (H := V.heap) (xs := xs) hentry hp hself ho (fun _ _ => rfl) hΓ ha' ha hcall
  have hcap₀ : Cap V₀.heap := hloc _ _ hsh₀ hcap
  obtain ⟨-, hL, hPr⟩ := hacc.2.2 xs args V₀ rd₀ F₀ hx hax₀ hw₀ hcap₀ hΓ₀ hE₀
  have hlen : args.length = ts.length := (ha V.heap fun _ _ => rfl).length
  have hbd : OverCallBound (decide (Layout.closureMaxArgs < (args ++ rest).length)) S f args V rd V₀ rd₀ (spec.bound (fixed ++ args) V₀.heap) := by
    refine ⟨hdr, fn, fixed, spec, n, ?_, hs, ?_, rfl⟩ <;> rw [hlen] <;> assumption
  obtain ⟨w, V₂, rd₂, rfl, hcp⟩ :=
    CodeSpec.returns_served hL hPr hexec hA hF (hroom V rd V₀ rd₀ _ hP hbd) hN hFN
  exact ⟨w, V₂, rd₂, rfl, hcp, hcomp xs args V₀ rd₀ w V₂ rd₂ hx hax₀ hcap₀ hΓ₀ ⟨io, hexec⟩⟩

/-- `apply_overN_first_returns_events` for an execution observed as operations
alone (`obs.toI`, `AllocServes`): it returns. -/
theorem apply_overN_first_returns {E : RuntimeEnv A} {ts : List ReprTy} {δ : Type} [LeanRepr δ]
    {S : CodeSpecs} {F : CallFrame} {P : AllocView → ByteReader → Prop}
    {V V₀ : AllocView} {rd rd₀ : ByteReader} {f n : Nat} {args rest : List Nat} {g : ReprTy.Fun ts δ}
    {xs : ReprTy.Args ts} {hdr : ObjHdr} {fn : Nat} {fixed : List Nat} {spec : CodeSpec} {obs : CallObs}
    {out : Outcome (Nat × AllocView × ByteReader)}
    (hf : IsFunN E S Γ ts V.heap f g) (hx : ReprTy.ArgsDom ts xs)
    (ha : ∀ H, (∀ d, (∃ c ∈ args, Footprint V.heap c d) → SameShape V.heap H d) →
      ReprTy.ArgsBoxed H ts xs args)
    (ha' : ∀ w ∈ args, w < addrSpace) (_hrest : rest ≠ [])
    (hentry : EntryOK A F Γ.roots (f :: (args ++ rest)) V rd)
    (hΓ : Γ.inv V.heap) (hP : P V rd) (ho : V.heap f = some (hdr, .closure fn (fixed.length + ts.length) fixed))
    (hs : S fn = some spec) (hroom : RoomAfter A P
      (OverCallBound (decide (Layout.closureMaxArgs < (args ++ rest).length)) S f args))
    (hcall : OverCall (decide (Layout.closureMaxArgs < (args ++ rest).length)) f hdr fn (fixed.length + ts.length) fixed n V rd V₀ rd₀)
    (hexec : spec.Exec (fixed ++ args) V₀ rd₀ obs.toI out) {M : AllocRel}
    (hA : AllocServes A (CallState.entry (fixed ++ args) V₀ rd₀) spec.globals
      (spec.bound (fixed ++ args) V₀.heap) M)
    (hF : obs.Follows (CallState.entry (fixed ++ args) V₀ rd₀) M) :
    ∃ w V₂ rd₂, out = .ok (w, V₂, rd₂) ∧
      CallPost E spec.globals spec.policy (fixed ++ args) V₀ rd₀ obs (.ok (w, V₂, rd₂)) ∧
      LeanRepr.boxed V₂.heap (g.app xs) w := by
  have hp := hf.1.not_isScalar
  obtain ⟨-, -, hdr', fn', fixed', spec', Cap, -, ho', -, hs', hself, hloc, hcap, hacc, -, hcomp⟩ := hf
  rw [ho] at ho'
  simp only [Option.some.injEq, Prod.mk.injEq, ObjBody.closure.injEq] at ho'
  obtain ⟨rfl, rfl, -, rfl⟩ := ho'
  rw [hs] at hs'; cases hs'
  obtain ⟨F₀, hE₀, hΓ₀, hw₀, hsh₀, hax₀⟩ :=
    OverCall.callEntry (H := V.heap) (xs := xs) hentry hp hself ho (fun _ _ => rfl) hΓ ha' ha hcall
  have hcap₀ : Cap V₀.heap := hloc _ _ hsh₀ hcap
  obtain ⟨-, hL, hPr⟩ := hacc.2.2 xs args V₀ rd₀ F₀ hx hax₀ hw₀ hcap₀ hΓ₀ hE₀
  have hlen : args.length = ts.length := (ha V.heap fun _ _ => rfl).length
  have hbd : OverCallBound (decide (Layout.closureMaxArgs < (args ++ rest).length)) S f args V rd V₀ rd₀ (spec.bound (fixed ++ args) V₀.heap) := by
    refine ⟨hdr, fn, fixed, spec, n, ?_, hs, ?_, rfl⟩ <;> rw [hlen] <;> assumption
  obtain ⟨w, V₂, rd₂, rfl, hcp⟩ := CodeSpec.returns hL hPr hexec hA hF (hroom V rd V₀ rd₀ _ hP hbd)
  exact ⟨w, V₂, rd₂, rfl, hcp, hcomp xs args V₀ rd₀ w V₂ rd₂ hx hax₀ hcap₀ hΓ₀ ⟨obs.toI, hexec⟩⟩

/-- **An over-application's first call returns** (under the allocator premise):
`lean_apply_2(f, a, b)` through `apply_oversat`, on a closure
representing `g : α → β → γ` with a code returning a function value,
`a` representing `x` in every heap keeping the shapes of what it reaches
(a heap object or a tagged scalar) and `b` any word the caller owns
(the first call does not receive it), from any caller state the
binding's precondition `P` admits: the code's execution from the state
`OverCall` gives (the retired or incremented closure, an entry state
by `OverCall.entryOK`) returns,
where the binding established room for the code's bound at every such
state (`RoomAfter` through `OverCallBound`, with the closure, its
header and its code's bound in each admitted state) and the allocator
serves it, or ends in a failed mark (`markFailed`: `new[]` refused a worklist growth request of one of the code's `lean_mark_mt`s, which `AllocServesE` does not promise; excluded under `new[]`'s premise, `apply_over2_first_returns_served`), and a returned closure represents `g x`. -/
theorem apply_over2_first_returns_events {E : RuntimeEnv A} {α β γ : Type} [LeanRepr α] [LeanRepr β] [LeanRepr γ]
    {S : CodeSpecs} {F : CallFrame} {P : AllocView → ByteReader → Prop}
    {V V₀ : AllocView} {rd rd₀ : ByteReader} {f a b n : Nat} {g : α → β → γ} {x : α}
    {hdr : ObjHdr} {fn : Nat} {fixed : List Nat} {spec : CodeSpec} {io : ICallObs}
    {out : Outcome (Nat × AllocView × ByteReader)}
    (hf : @IsFun A E α (β → γ) _ (LeanRepr.ofCode E S Γ) S Γ V.heap f g) (hx : LeanRepr.Dom x)
    (ha : ∀ H, (∀ d, Footprint V.heap a d → SameShape V.heap H d) → LeanRepr.boxed H x a)
    (ha' : a < addrSpace) (hentry : EntryOK A F Γ.roots [f, a, b] V rd) (hΓ : Γ.inv V.heap)
    (hP : P V rd) (ho : V.heap f = some (hdr, .closure fn (fixed.length + 1) fixed))
    (hs : S fn = some spec)
    (hroom : RoomAfter A P (OverCallBound false S f [a]))
    (hcall : OverCall false f hdr fn (fixed.length + 1) fixed n V rd V₀ rd₀)
    (hexec : spec.Exec (fixed ++ [a]) V₀ rd₀ io out) {M : AllocRel}
    (hA : AllocServesE A (CallState.entry (fixed ++ [a]) V₀ rd₀) spec.globals
      (spec.bound (fixed ++ [a]) V₀.heap) M)
    (hF : io.Follows (CallState.entry (fixed ++ [a]) V₀ rd₀) M) :
    (∃ w V₂ rd₂, out = .ok (w, V₂, rd₂) ∧
      SCallPost E spec.globals spec.policy (fixed ++ [a]) V₀ rd₀ io (.ok (w, V₂, rd₂)) ∧
      IsFun E S Γ V₂.heap w (g x)) ∨
    ∃ w prior n V' rd', io.ending = some (.markFailed w prior n V' rd') := by
  letI : LeanRepr (β → γ) := LeanRepr.ofCode E S Γ
  exact apply_overN_first_returns_events (ts := [ReprTy.of α]) (xs := (x, ())) (args := [a]) (rest := [b]) hf
    ⟨hx, trivial⟩ (fun H hH => ⟨a, [], rfl, ha H fun d hd => hH d ⟨a, List.mem_singleton_self a, hd⟩, rfl⟩)
    (fun w hw => by simp only [List.mem_singleton] at hw; subst hw; exact ha') (by simp) hentry hΓ hP ho hs
      hroom hcall hexec hA hF

/-- **An over-application's first call returns under both allocators'
premises** (SPILLSERVE): `apply_over2_first_returns_events` with `new[]`
serving the code's bound at the state `OverCall` gives (`NewServesE`)
and the execution following it (`ICallObs.FollowsNew`): a return, whose
closure represents `g x`. -/
theorem apply_over2_first_returns_served {E : RuntimeEnv A} {α β γ : Type} [LeanRepr α] [LeanRepr β] [LeanRepr γ]
    {S : CodeSpecs} {F : CallFrame} {P : AllocView → ByteReader → Prop}
    {V V₀ : AllocView} {rd rd₀ : ByteReader} {f a b n : Nat} {g : α → β → γ} {x : α}
    {hdr : ObjHdr} {fn : Nat} {fixed : List Nat} {spec : CodeSpec} {io : ICallObs}
    {out : Outcome (Nat × AllocView × ByteReader)}
    (hf : @IsFun A E α (β → γ) _ (LeanRepr.ofCode E S Γ) S Γ V.heap f g) (hx : LeanRepr.Dom x)
    (ha : ∀ H, (∀ d, Footprint V.heap a d → SameShape V.heap H d) → LeanRepr.boxed H x a)
    (ha' : a < addrSpace) (hentry : EntryOK A F Γ.roots [f, a, b] V rd) (hΓ : Γ.inv V.heap)
    (hP : P V rd) (ho : V.heap f = some (hdr, .closure fn (fixed.length + 1) fixed))
    (hs : S fn = some spec)
    (hroom : RoomAfter A P (OverCallBound false S f [a]))
    (hcall : OverCall false f hdr fn (fixed.length + 1) fixed n V rd V₀ rd₀)
    (hexec : spec.Exec (fixed ++ [a]) V₀ rd₀ io out) {M : AllocRel}
    (hA : AllocServesE A (CallState.entry (fixed ++ [a]) V₀ rd₀) spec.globals
      (spec.bound (fixed ++ [a]) V₀.heap) M)
    (hF : io.Follows (CallState.entry (fixed ++ [a]) V₀ rd₀) M) {N : NewRel}
    (hN : NewServesE A (CallState.entry (fixed ++ [a]) V₀ rd₀) spec.globals
      (spec.bound (fixed ++ [a]) V₀.heap) M N)
    (hFN : io.FollowsNew N) :
    ∃ w V₂ rd₂, out = .ok (w, V₂, rd₂) ∧
      SCallPost E spec.globals spec.policy (fixed ++ [a]) V₀ rd₀ io (.ok (w, V₂, rd₂)) ∧
      IsFun E S Γ V₂.heap w (g x) := by
  letI : LeanRepr (β → γ) := LeanRepr.ofCode E S Γ
  exact apply_overN_first_returns_served (ts := [ReprTy.of α]) (xs := (x, ())) (args := [a]) (rest := [b]) hf
    ⟨hx, trivial⟩ (fun H hH => ⟨a, [], rfl, ha H fun d hd => hH d ⟨a, List.mem_singleton_self a, hd⟩, rfl⟩)
    (fun w hw => by simp only [List.mem_singleton] at hw; subst hw; exact ha') (by simp) hentry hΓ hP ho hs
      hroom hcall hexec hA hF hN hFN

/-- `apply_over2_first_returns_events` for an execution observed as operations
alone (`obs.toI`, `AllocServes`): it returns. -/
theorem apply_over2_first_returns {E : RuntimeEnv A} {α β γ : Type} [LeanRepr α] [LeanRepr β] [LeanRepr γ]
    {S : CodeSpecs} {F : CallFrame} {P : AllocView → ByteReader → Prop}
    {V V₀ : AllocView} {rd rd₀ : ByteReader} {f a b n : Nat} {g : α → β → γ} {x : α}
    {hdr : ObjHdr} {fn : Nat} {fixed : List Nat} {spec : CodeSpec} {obs : CallObs}
    {out : Outcome (Nat × AllocView × ByteReader)}
    (hf : @IsFun A E α (β → γ) _ (LeanRepr.ofCode E S Γ) S Γ V.heap f g) (hx : LeanRepr.Dom x)
    (ha : ∀ H, (∀ d, Footprint V.heap a d → SameShape V.heap H d) → LeanRepr.boxed H x a)
    (ha' : a < addrSpace) (hentry : EntryOK A F Γ.roots [f, a, b] V rd) (hΓ : Γ.inv V.heap)
    (hP : P V rd) (ho : V.heap f = some (hdr, .closure fn (fixed.length + 1) fixed))
    (hs : S fn = some spec)
    (hroom : RoomAfter A P (OverCallBound false S f [a]))
    (hcall : OverCall false f hdr fn (fixed.length + 1) fixed n V rd V₀ rd₀)
    (hexec : spec.Exec (fixed ++ [a]) V₀ rd₀ obs.toI out) {M : AllocRel}
    (hA : AllocServes A (CallState.entry (fixed ++ [a]) V₀ rd₀) spec.globals
      (spec.bound (fixed ++ [a]) V₀.heap) M)
    (hF : obs.Follows (CallState.entry (fixed ++ [a]) V₀ rd₀) M) :
    ∃ w V₂ rd₂, out = .ok (w, V₂, rd₂) ∧
      CallPost E spec.globals spec.policy (fixed ++ [a]) V₀ rd₀ obs (.ok (w, V₂, rd₂)) ∧
      IsFun E S Γ V₂.heap w (g x) := by
  letI : LeanRepr (β → γ) := LeanRepr.ofCode E S Γ
  exact apply_overN_first_returns (ts := [ReprTy.of α]) (xs := (x, ())) (args := [a]) (rest := [b]) hf
    ⟨hx, trivial⟩ (fun H hH => ⟨a, [], rfl, ha H fun d hd => hH d ⟨a, List.mem_singleton_self a, hd⟩, rfl⟩)
    (fun w hw => by simp only [List.mem_singleton] at hw; subst hw; exact ha') (by simp) hentry hΓ hP ho hs
      hroom hcall hexec hA hF

/-! ## Over-application from a caller's entry state -/

/-- **Over-application from a caller's entry state, a closure missing
any number of arguments** (the operation rules, with the effect contract):
`lean_apply_n(f, args ++ rest)` (at any fuel of the model's `ApplyAux`;
`Apply` is one) on a closure missing exactly `ts.length` arguments and
representing `g` (`IsFunN`, at any count, its captures heap objects or
tagged scalars), with `args` representing the arguments `xs` in every
heap keeping the shapes of what they reach, and any further arguments
`rest`, from a caller's entry state on `f`, `args` and `rest`
(`EntryOK`), through `lean_apply_m` (more than 16 arguments: the
closure released before the call) or `apply_oversat` (released after
it). The code is called from an entry state whose frame holds `rest`'s
references (and a shared `f`'s, or an exclusive `f`'s retired block),
at which the capture invariant and the arguments' representation hold,
derived (`OverCall.entryOK`). Its return is that of a legal run, so the
summary gives the state after `f`'s release: an entry state of the
application of the returned `w` to `rest`, from the caller's frame, in
which what `rest` reaches has the shape it had in the caller's heap.
`w` represents `g` applied to `xs` in the heap the code returns, and its
footprint keeps its shape through the release. The remaining
application is `ApplyAux` with one less fuel. This is the model's
application: it is the runtime's only within the bounds `ApplyOverPre`
asks for, which this theorem does not check; the arguments' width it
asks (`ha'`), for the code's entry. -/
theorem apply_overN_events {ts : List ReprTy} {δ : Type} [LeanRepr δ] {S : CodeSpecs} {E : RuntimeEnv A}
    {F : CallFrame} {V : AllocView} {rd : ByteReader} {f fuel : Nat} {args rest : List Nat}
    {g : ReprTy.Fun ts δ} {xs : ReprTy.Args ts} {out : Nat × AllocView × ByteReader}
    (hf : IsFunN E S Γ ts V.heap f g) (hx : ReprTy.ArgsDom ts xs)
    (ha : ∀ H, (∀ d, (∃ c ∈ args, Footprint V.heap c d) → SameShape V.heap H d) →
      ReprTy.ArgsBoxed H ts xs args)
    (ha' : ∀ w ∈ args, w < addrSpace) (hrest : rest ≠ [])
    (hentry : EntryOK A F Γ.roots (f :: (args ++ rest)) V rd) (hΓ : Γ.inv V.heap)
    (h : ApplyAux S E (fuel + 1) f (args ++ rest) V rd (.ok out)) :
    ∃ (hdr : ObjHdr) (fn : Nat) (fixed : List Nat) (spec : CodeSpec) (n : Nat) (V₀ : AllocView)
      (rd₀ : ByteReader) (io : ICallObs) (w : Nat) (V₂ : AllocView) (rd₂ : ByteReader) (V₃ : AllocView)
      (rd₃ : ByteReader),
      V.heap f = some (hdr, .closure fn (fixed.length + ts.length) fixed) ∧ S fn = some spec ∧
      (∀ q, spec.globals q → Γ.roots q) ∧
      OverCall (decide (Layout.closureMaxArgs < (args ++ rest).length)) f hdr fn
        (fixed.length + ts.length) fixed n V rd V₀ rd₀ ∧
      EntryOK A ⟨fun q => F.ext q + (argRefs rest q +
          if decide (Layout.closureMaxArgs < (args ++ rest).length) = false ∧ hdr.rc ≠ 1 then single f q
          else 0),
        if decide (Layout.closureMaxArgs < (args ++ rest).length) = false ∧ hdr.rc = 1 then
          (f, n) :: F.reserved
        else F.reserved⟩ Γ.roots (fixed ++ args) V₀ rd₀ ∧
      spec.Exec (fixed ++ args) V₀ rd₀ io (.ok (w, V₂, rd₂)) ∧
      SCallPost E spec.globals spec.policy (fixed ++ args) V₀ rd₀ io (.ok (w, V₂, rd₂)) ∧
      OverReturn (decide (Layout.closureMaxArgs < (args ++ rest).length)) f hdr n rd₀ V₂ rd₂ V₃ rd₃ ∧
      LeanRepr.boxed V₂.heap (g.app xs) w ∧ (∀ d, Footprint V₂.heap w d → SameShape V₂.heap V₃.heap d) ∧
      EntryOK A F Γ.roots (w :: rest) V₃ rd₃ ∧ Γ.inv V₃.heap ∧
      (∀ d, Reachable V.heap (fun q => 0 < argRefs rest q) d → SameShape V.heap V₃.heap d) ∧
      ApplyAux S E fuel w rest V₃ rd₃ (.ok out) := by
  have hp := hf.1
  obtain ⟨-, -, hdr, fn, fixed, spec, Cap, hΓr, ho, -, hs, hself, hloc, hcap, hacc, -, hcomp⟩ := hf
  have hI := hentry
  have hpf := hp.not_isScalar
  have hhf : 0 < argRefs (f :: (args ++ rest)) f := argRefs_pos (by simp) hpf
  have hlen : args.length = ts.length := (ha V.heap fun _ _ => rfl).length
  have hrl : 0 < rest.length := List.length_pos_iff.mpr hrest
  have h := (applyAux_closure ho hpf).mp h
  have hcase : applyCase fixed.length (fixed.length + ts.length) (args ++ rest).length =
      .over (decide (Layout.closureMaxArgs < (args ++ rest).length)) := by
    simp only [applyCase, List.length_append, show ¬ fixed.length + (args.length + rest.length) <
      fixed.length + ts.length by omega, show ¬ fixed.length + (args.length + rest.length) =
      fixed.length + ts.length by omega, ↓reduceIte]
  rw [hcase] at h
  have htk : fixed.length + ts.length - fixed.length = args.length := by omega
  rw [htk, List.take_left, List.drop_left] at h
  obtain ⟨spec', hs', n, V₀, rd₀, hcall, -, hpost⟩ := h
  rw [hs] at hs'; cases hs'
  rcases hpost with ⟨-, hab'⟩ | ⟨w, V₂, rd₂, V₃, rd₃, hpost, hret, happ⟩
  · cases hab'
  have hsplit : ∀ q, argRefs (f :: (args ++ rest)) q - (if q = f then 1 else 0) +
      (ObjBody.closure fn (fixed.length + ts.length) fixed).refs.count q =
      argRefs (fixed ++ args) q + argRefs rest q := argRefs_overSplit hpf
  have hle : ∀ q, (if q = f then 1 else 0) ≤ argRefs (f :: (args ++ rest)) q := fun q => by
    split
    · subst_vars; exact hhf
    · exact Nat.zero_le _
  have hwr : ∀ q, argRefs (w :: rest) q = argRefs [w] q + argRefs rest q := fun q => by
    rw [show w :: rest = [w] ++ rest from rfl, argRefs_append]
  have hroots : ∀ q, 0 < argRefs (fixed ++ args) q + argRefs rest q →
      0 < argRefs (fixed ++ (args ++ rest)) q := fun q hq => by
    rw [(List.append_assoc fixed args rest).symm, argRefs_append]; exact hq
  -- the call's entry, the shapes it keeps, and the state after `f`'s release
  have key : ∃ F' : CallFrame, EntryOK A F' Γ.roots (fixed ++ args) V₀ rd₀ ∧
      (∀ q, 0 < argRefs rest q → 0 < F'.ext q) ∧
      (∀ d, Reachable V.heap (fun q => 0 < argRefs (fixed ++ (args ++ rest)) q) d →
        SameShape V.heap V₀.heap d) ∧
      ∀ io, SCallPost E spec.globals spec.policy (fixed ++ args) V₀ rd₀ io (.ok (w, V₂, rd₂)) →
        EntryOK A F Γ.roots (w :: rest) V₃ rd₃ ∧
          (∀ d, Reachable V₂.heap Γ.roots d → SameShape V₂.heap V₃.heap d) ∧
          (∀ d, Footprint V₂.heap w d → SameShape V₂.heap V₃.heap d) ∧
          (∀ d, Reachable V₂.heap (fun q => 0 < argRefs rest q) d → SameShape V₂.heap V₃.heap d) := by
    unfold OverCall at hcall
    unfold OverReturn at hret
    split at hcall
    · -- `lean_apply_m`: released before the call
      rename_i hrf
      rw [ite_eq_left_of_eq_true _ _ (eq_true hrf)] at hret
      obtain ⟨rfl, rfl⟩ := hret
      obtain ⟨hE₁, hsh⟩ := ReleaseClosure.entryOK hI hpf ho hcall
      have hE₀ := CallInv.frame_out (e := argRefs rest)
        (CallInv.of_held (fun q => by
          show argRefs (fixed ++ (args ++ rest)) q = _
          rw [(List.append_assoc fixed args rest).symm, argRefs_append]) hE₁)
      refine ⟨_, hE₀, fun q hq => by dsimp only; omega, hsh, fun io hobs => ?_⟩
      have hE₂ := SCallPost.entryOK_result_of hE₀ hacc.2.1 hobs
      have hS₂ := SCallPost.keeps_dropStorage_of (R := (0 < argRefs rest ·))
        (fun q hq => by dsimp only; omega) (hE₀.restrictGlobals hacc.2.1) hobs (fun c hc => hE₁.storage c
          (hc.mono_roots fun q hq => .inl (hroots q (by omega))))
      exact ⟨CallInv.of_held (fun q => (hwr q).symm) (CallInv.frame_in hE₂ hentry.globals hS₂),
        fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
    · rename_i hrf
      rw [ite_eq_right_of_eq_false _ _ (eq_false hrf)] at hret
      split at hcall
      · -- `apply_oversat`, an exclusive `f`: retired for the call
        rename_i h1
        obtain ⟨hn, rfl, rfl, rfl⟩ := hcall
        rw [ite_eq_left_of_eq_true _ _ (eq_true h1)] at hret
        obtain ⟨-, hheld, hno⟩ := hI.exclusive ho h1 hhf
        obtain ⟨hI₀, hnot⟩ := CallInv.retire hI hhf ho h1 hn
        have hI₀' := CallInv.frame_out (e := argRefs rest) (CallInv.of_held (fun q => by
          have := hsplit q; have := hle q
          show argRefs (f :: (args ++ rest)) q - (if q = f then 1 else 0) +
            (ObjBody.closure fn (fixed.length + ts.length) fixed).refs.count q = argRefs (fixed ++ args) q + argRefs rest q
          omega) hI₀)
        refine ⟨_, hI₀', fun q hq => by dsimp only; omega, fun d hd => ?_, fun io hobs => ?_⟩
        · have h1' : argRefs (f :: (args ++ rest)) f = 1 := hheld
          have e2 := argRefs_append [f] (args ++ rest) f
          have e3 := argRefs_append fixed (args ++ rest) f
          have e4 : argRefs [f] f = 1 := by simp [argRefs, hpf]
          have e5 : argRefs fixed f = 0 := by simp [argRefs, hpf, List.count_eq_zero.mpr hself]
          simp only [List.singleton_append] at e2
          have hdf : d ≠ f := Reachable.ne_of_noRefsTo hno (fun q hq e => by
            have hq' : 0 < argRefs (fixed ++ (args ++ rest)) q := hq
            subst e; omega) hd
          simp [SameShape, AllocView.retire, LeanHeap.erase, hdf]
        · obtain ⟨-, -, rfl, hw⟩ := hret
          have hE₂ := SCallPost.entryOK_result_of hI₀' hacc.2.1 hobs
          have hS₂ := SCallPost.keeps_dropStorage_of (R := (0 < argRefs rest ·))
            (fun q hq => by dsimp only; omega) (hI₀'.restrictGlobals hacc.2.1) hobs
            (fun c hc => hI₀.storage c (hc.mono_roots
              fun q hq => .inl (by
                have := hsplit q; have := hle q
                show 0 < argRefs (f :: (args ++ rest)) q - (if q = f then 1 else 0) +
                  (ObjBody.closure fn (fixed.length + ts.length) fixed).refs.count q
                omega)))
          have hI₃ := CallInv.frame_in hE₂ hentry.globals hS₂
          exact ⟨CallInv.of_held (fun q => (hwr q).symm) (CallInv.unreserve hI₃ hnot hw),
            fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
      · -- `apply_oversat`, a shared `f`: its fixed arguments incremented, its reference the frame's
        rename_i h1
        rw [ite_eq_right_of_eq_false _ _ (eq_false h1)] at hret
        have hI₁ := CallInv.incEach hI (ws := (ObjBody.closure fn (fixed.length + ts.length) fixed).refs)
          (fun c hc => ⟨hI.wf.1.2.1 f _ ho c hc, .edge (.root (.inl hhf)) ho hc⟩) hcall
        have hI₁' := CallInv.frame_out (e := fun q => argRefs rest q + single f q)
          (CallInv.of_held (fun q => by
            have := hsplit q; have := hle q
            show _ = argRefs (fixed ++ args) q + (argRefs rest q + single f q)
            simp only [single]; split <;> simp_all <;> omega) hI₁)
        refine ⟨_, hI₁', fun q hq => by dsimp only; omega, fun d _ => IncEach.sameShape hcall d,
          fun io hobs => ?_⟩
        have hE₂ := SCallPost.entryOK_result_of hI₁' hacc.2.1 hobs
        have hS₂ := SCallPost.keeps_dropStorage_of (R := fun q => 0 < argRefs rest q + single f q)
          (fun q hq => by dsimp only; omega) (hI₁'.restrictGlobals hacc.2.1) hobs
          (fun c hc => hI₁.storage c (hc.mono_roots
            fun q hq => .inl (by
              have := hsplit q; have := hle q
              show 0 < argRefs (f :: (args ++ rest)) q + (ObjBody.closure fn (fixed.length + ts.length) fixed).refs.count q
              by_cases hqf : q = f
              · subst hqf; omega
              · simp only [single, hqf, ite_false, Nat.add_zero] at hq; omega)))
        have hI₂ := CallInv.frame_in hE₂ hentry.globals hS₂
        have hh₂ : 0 < argRefs [w] f + (argRefs rest f + single f f) := by
          simp only [single, ite_true]; omega
        have hI₃ := (CallStep.inv_drop
          (s := ⟨V₂, rd₂, fun q => argRefs [w] q + (argRefs rest q + single f q), [], []⟩) hI₂ hh₂ hret).1
        have hkeep := CallInv.drop_keeps hI₂ hh₂ hret
        refine ⟨CallInv.of_held (fun q => ?_) hI₃,
          fun d hd => CallInv.drop_keeps_frame hI₂ hh₂ hret d (hd.mono_roots fun q hq => ?_),
          fun d hd => hkeep d (hd.mono_roots fun q hq => ?_),
          fun d hd => hkeep d (hd.mono_roots fun q hq => ?_)⟩
        · show argRefs [w] q + (argRefs rest q + single f q) - (if q = f then 1 else 0) = argRefs (w :: rest) q
          rw [hwr q]; simp only [single]; split <;> omega
        · have := hentry.globals q hq
          show single f q < F.ext q + (argRefs [w] q + (argRefs rest q + single f q))
          simp only [single]; split <;> omega
        · show single f q < argRefs [w] q + (argRefs rest q + single f q)
          have := argRefs_pos (l := [w]) (q := q) (by simp [hq.1]) hq.2
          omega
        · show single f q < argRefs [w] q + (argRefs rest q + single f q)
          have : 0 < argRefs rest q := hq
          omega
  obtain ⟨F', hE₀, hF', hsh₀, hafter⟩ := key
  have hroot : ∀ c ∈ fixed ++ args, ∀ d, Footprint V.heap c d →
      Reachable V.heap (fun q => 0 < argRefs (fixed ++ (args ++ rest)) q) d := fun c hc d hd =>
    hd.mono_roots fun q ⟨hq, hns⟩ => argRefs_pos (by
      subst hq; rw [← List.append_assoc]; exact List.mem_append_left _ hc) hns
  have hcap₀ : Cap V₀.heap :=
    hloc _ _ (fun d ⟨c, hc, hd⟩ => hsh₀ d (hroot c (List.mem_append_left _ hc) d hd)) hcap
  have hax₀ : ReprTy.ArgsBoxed V₀.heap ts xs args :=
    ha _ fun d ⟨c, hc, hd⟩ => hsh₀ d (hroot c (List.mem_append_right _ hc) d hd)
  have hw₀ : ∀ c ∈ fixed ++ args, c < addrSpace := fun c hc => by
    rcases List.mem_append.mp hc with hc | hc
    · exact hacc.1 c hc
    · exact ha' c hc
  have hΓ₀ : Γ.inv V₀.heap := GlobalEnv.inv_of_protected hentry.globals
    (OverCall.keeps_protected hentry hpf ho hcall) hΓ
  have hE₀' : EntryOK A F' spec.globals (fixed ++ args) V₀ rd₀ := hE₀.restrictGlobals hacc.2.1
  have hL := (hacc.2.2 xs args V₀ rd₀ F' hx hax₀ hw₀ hcap₀ hΓ₀ hE₀).2.1
  obtain ⟨io, hex⟩ := hpost
  have hobs := (hL io _ hex).1
  obtain ⟨hE₃, hgsh, hshw, hshr⟩ := hafter io hobs
  have hΓ₃ : Γ.inv V₃.heap :=
    Γ.inv_local _ _ hgsh (SCallPost.globalsInv hE₀' hE₀.globals hobs hΓ₀)
  have hrestV : ∀ d, Reachable V.heap (fun q => 0 < argRefs rest q) d →
      Reachable V.heap (fun q => 0 < argRefs (fixed ++ (args ++ rest)) q) d := fun d hd =>
    hd.mono_roots fun q hq => hroots q (by omega)
  have hsum := (hobs.summary hE₀').2.2.2.2.2.1
  refine ⟨hdr, fn, fixed, spec, n, V₀, rd₀, io, w, V₂, rd₂, V₃, rd₃, ho, hs, hacc.2.1, hcall,
    (OverCall.entryOK hI hpf hself ho hcall).1, hex, hobs, hret,
    hcomp xs args V₀ rd₀ w V₂ rd₂ hx hax₀ hcap₀ hΓ₀ ⟨io, hex⟩, hshw, hE₃, hΓ₃, fun d hd => ?_, happ⟩
  have hd₀ : Reachable V₀.heap (fun q => 0 < argRefs rest q) d :=
    Reachable.of_shape (fun c hc => hsh₀ c (hrestV c hc)) hd
  have hd₂ : Reachable V₂.heap (fun q => 0 < argRefs rest q) d :=
    Reachable.of_shape (fun c hc => hsum c (hc.mono_roots hF')) hd₀
  exact ((hsh₀ d (hrestV d hd)).trans (hsum d (hd₀.mono_roots hF'))).trans (hshr d hd₂)

/-- `apply_overN_events` for a table whose codes are observed as operations
alone (`CodeSpecs.OpsOnly`): its observation one of operations, a legal
run's (`CallPost`). Without `OpsOnly` it is false: a
code that marks its capture is observed with a mark event
(`apply_overN_marking_false`, tests). -/
theorem apply_overN {ts : List ReprTy} {δ : Type} [LeanRepr δ] {S : CodeSpecs} {E : RuntimeEnv A}
    {F : CallFrame} {V : AllocView} {rd : ByteReader} {f fuel : Nat} {args rest : List Nat}
    {g : ReprTy.Fun ts δ} {xs : ReprTy.Args ts} {out : Nat × AllocView × ByteReader}
    (hf : IsFunN E S Γ ts V.heap f g) (hx : ReprTy.ArgsDom ts xs)
    (ha : ∀ H, (∀ d, (∃ c ∈ args, Footprint V.heap c d) → SameShape V.heap H d) →
      ReprTy.ArgsBoxed H ts xs args)
    (ha' : ∀ w ∈ args, w < addrSpace) (hrest : rest ≠ [])
    (hentry : EntryOK A F Γ.roots (f :: (args ++ rest)) V rd) (hΓ : Γ.inv V.heap)
    (h : ApplyAux S E (fuel + 1) f (args ++ rest) V rd (.ok out))
    (hops : CodeSpecs.OpsOnly S) :
    ∃ (hdr : ObjHdr) (fn : Nat) (fixed : List Nat) (spec : CodeSpec) (n : Nat) (V₀ : AllocView)
      (rd₀ : ByteReader) (obs : CallObs) (w : Nat) (V₂ : AllocView) (rd₂ : ByteReader) (V₃ : AllocView)
      (rd₃ : ByteReader),
      V.heap f = some (hdr, .closure fn (fixed.length + ts.length) fixed) ∧ S fn = some spec ∧
      (∀ q, spec.globals q → Γ.roots q) ∧
      OverCall (decide (Layout.closureMaxArgs < (args ++ rest).length)) f hdr fn
        (fixed.length + ts.length) fixed n V rd V₀ rd₀ ∧
      EntryOK A ⟨fun q => F.ext q + (argRefs rest q +
          if decide (Layout.closureMaxArgs < (args ++ rest).length) = false ∧ hdr.rc ≠ 1 then single f q
          else 0),
        if decide (Layout.closureMaxArgs < (args ++ rest).length) = false ∧ hdr.rc = 1 then
          (f, n) :: F.reserved
        else F.reserved⟩ Γ.roots (fixed ++ args) V₀ rd₀ ∧
      spec.Exec (fixed ++ args) V₀ rd₀ obs.toI (.ok (w, V₂, rd₂)) ∧
      CallPost E spec.globals spec.policy (fixed ++ args) V₀ rd₀ obs (.ok (w, V₂, rd₂)) ∧
      OverReturn (decide (Layout.closureMaxArgs < (args ++ rest).length)) f hdr n rd₀ V₂ rd₂ V₃ rd₃ ∧
      LeanRepr.boxed V₂.heap (g.app xs) w ∧ (∀ d, Footprint V₂.heap w d → SameShape V₂.heap V₃.heap d) ∧
      EntryOK A F Γ.roots (w :: rest) V₃ rd₃ ∧ Γ.inv V₃.heap ∧
      (∀ d, Reachable V.heap (fun q => 0 < argRefs rest q) d → SameShape V.heap V₃.heap d) ∧
      ApplyAux S E fuel w rest V₃ rd₃ (.ok out) := by
  obtain ⟨hdr, fn, fixed, spec, n, V₀, rd₀, io, w, V₂, rd₂, V₃, rd₃, ho, hs, hgl, hcall, hE₀, hex,
      hpost, hret, hw, hwsh, hE₃, hΓ₃, hsh, happ⟩ := apply_overN_events hf hx ha ha' hrest hentry hΓ h
  obtain ⟨obs, rfl⟩ := hops fn spec hs _ _ _ _ _ hex
  exact ⟨hdr, fn, fixed, spec, n, V₀, rd₀, obs, w, V₂, rd₂, V₃, rd₃, ho, hs, hgl, hcall, hE₀, hex,
    hpost.callPost, hret, hw, hwsh, hE₃, hΓ₃, hsh, happ⟩

/-- **Over-application of one argument from a caller's entry state**
(the operation rules, with the effect contract): `lean_apply_n(f, a :: rest)`
on a closure missing one argument and representing `g` (`IsFun`, at any
count, its captures heap objects or tagged scalars), with `a`
representing `x` in every heap keeping the shapes of what it reaches
(a heap object or a tagged scalar) and any further arguments `rest`,
from a caller's entry state on `f`, `a` and `rest` (`EntryOK`), through
`lean_apply_m` (more than 16 arguments: the closure released before the
call) or `apply_oversat` (released after it). The code is called from
an entry state whose frame holds `rest`'s references (and a shared
`f`'s, or an exclusive `f`'s retired block), at which the capture
invariant and `a`'s representation hold, derived rather than assumed:
a release keeps the shape of what the code's arguments reach
(`ReleaseClosure.entryOK`), a retirement erases only the unreferenced
closure, and increments change only counts. Its return is that of a
legal run (`CodeSpec.Legal`; exposed, with the spec's execution it is,
the entry state, its frame, `OverCall` and `OverReturn`), so the
summary gives the state after
`f`'s release: an entry state of the application of the returned `w` to
`rest`, from the caller's frame, in which what `rest` reaches has the
shape it had in the caller's heap. `w` represents `g x` in the heap the
code returns, and its footprint keeps its shape through the release, so
it represents `g x` where `rest` is applied when `δ`'s representation
is local (`LeanRepr.Local`, or `IsFun.frame` for a function value, as
`apply_over2_correct` uses); a representation reading more than the
footprint's shapes may not survive the release. This is the model's
application (`Apply`): it is the runtime's only within the bounds
`ApplyOverPre` asks for, every argument a 64-bit word and
`m_num_fixed` plus the argument count below `2 ^ 32` (the runtime adds
them as C `unsigned`s), which this theorem does not check; `a`'s
width it asks (`ha'`), for the code's entry. -/
theorem apply_over1_events {α δ : Type} [LeanRepr α] [LeanRepr δ] {S : CodeSpecs} {E : RuntimeEnv A}
    {F : CallFrame} {V : AllocView} {rd : ByteReader} {f a : Nat} {rest : List Nat}
    {g : α → δ} {x : α} {out : Nat × AllocView × ByteReader}
    (hf : IsFun E S Γ V.heap f g) (hx : LeanRepr.Dom x)
    (ha : ∀ H, (∀ d, Footprint V.heap a d → SameShape V.heap H d) → LeanRepr.boxed H x a)
    (ha' : a < addrSpace) (hrest : rest ≠ []) (hentry : EntryOK A F Γ.roots (f :: a :: rest) V rd)
    (hΓ : Γ.inv V.heap) (h : Apply S E f (a :: rest) V rd (.ok out)) :
    ∃ (hdr : ObjHdr) (fn : Nat) (fixed : List Nat) (spec : CodeSpec) (n : Nat) (V₀ : AllocView)
      (rd₀ : ByteReader) (io : ICallObs) (w : Nat) (V₂ : AllocView) (rd₂ : ByteReader) (V₃ : AllocView)
      (rd₃ : ByteReader),
      V.heap f = some (hdr, .closure fn (fixed.length + 1) fixed) ∧ S fn = some spec ∧
      (∀ q, spec.globals q → Γ.roots q) ∧
      OverCall (decide (Layout.closureMaxArgs < rest.length + 1)) f hdr fn (fixed.length + 1) fixed n
        V rd V₀ rd₀ ∧
      EntryOK A ⟨fun q => F.ext q + (argRefs rest q +
          if decide (Layout.closureMaxArgs < rest.length + 1) = false ∧ hdr.rc ≠ 1 then single f q else 0),
        if decide (Layout.closureMaxArgs < rest.length + 1) = false ∧ hdr.rc = 1 then (f, n) :: F.reserved
        else F.reserved⟩ Γ.roots (fixed ++ [a]) V₀ rd₀ ∧
      spec.Exec (fixed ++ [a]) V₀ rd₀ io (.ok (w, V₂, rd₂)) ∧
      SCallPost E spec.globals spec.policy (fixed ++ [a]) V₀ rd₀ io (.ok (w, V₂, rd₂)) ∧
      OverReturn (decide (Layout.closureMaxArgs < rest.length + 1)) f hdr n rd₀ V₂ rd₂ V₃ rd₃ ∧
      LeanRepr.boxed V₂.heap (g x) w ∧ (∀ d, Footprint V₂.heap w d → SameShape V₂.heap V₃.heap d) ∧
      EntryOK A F Γ.roots (w :: rest) V₃ rd₃ ∧ Γ.inv V₃.heap ∧
      (∀ d, Reachable V.heap (fun q => 0 < argRefs rest q) d → SameShape V.heap V₃.heap d) ∧
      Apply S E w rest V₃ rd₃ (.ok out) := by
  obtain ⟨hdr, fn, fixed, spec, n, V₀, rd₀, io, w, V₂, rd₂, V₃, rd₃, ho, hs, hgl, hcall, hE₀, hex,
      hpost, hret, hw, hwsh, hE₃, hΓ₃, hsh, happ⟩ :=
    apply_overN_events (ts := [ReprTy.of α]) (xs := (x, ())) (args := [a]) hf ⟨hx, trivial⟩
      (fun H hH => ⟨a, [], rfl, ha H fun d hd => hH d ⟨a, List.mem_singleton_self a, hd⟩, rfl⟩)
      (fun w hw => by simp only [List.mem_singleton] at hw; subst hw; exact ha') hrest hentry hΓ h.2
  exact ⟨hdr, fn, fixed, spec, n, V₀, rd₀, io, w, V₂, rd₂, V₃, rd₃, ho, hs, hgl, hcall, hE₀, hex,
    hpost, hret, hw, hwsh, hE₃, hΓ₃, hsh, hrest, happ⟩

/-- `apply_over1_events` for a table whose codes are observed as operations
alone (`CodeSpecs.OpsOnly`): its observation one of operations, a legal
run's (`CallPost`). Without `OpsOnly` it is false: a
code that marks its capture is observed with a mark event
(`apply_over1_marking_false`, tests). -/
theorem apply_over1 {α δ : Type} [LeanRepr α] [LeanRepr δ] {S : CodeSpecs} {E : RuntimeEnv A}
    {F : CallFrame} {V : AllocView} {rd : ByteReader} {f a : Nat} {rest : List Nat}
    {g : α → δ} {x : α} {out : Nat × AllocView × ByteReader}
    (hf : IsFun E S Γ V.heap f g) (hx : LeanRepr.Dom x)
    (ha : ∀ H, (∀ d, Footprint V.heap a d → SameShape V.heap H d) → LeanRepr.boxed H x a)
    (ha' : a < addrSpace) (hrest : rest ≠ []) (hentry : EntryOK A F Γ.roots (f :: a :: rest) V rd)
    (hΓ : Γ.inv V.heap) (h : Apply S E f (a :: rest) V rd (.ok out))
    (hops : CodeSpecs.OpsOnly S) :
    ∃ (hdr : ObjHdr) (fn : Nat) (fixed : List Nat) (spec : CodeSpec) (n : Nat) (V₀ : AllocView)
      (rd₀ : ByteReader) (obs : CallObs) (w : Nat) (V₂ : AllocView) (rd₂ : ByteReader) (V₃ : AllocView)
      (rd₃ : ByteReader),
      V.heap f = some (hdr, .closure fn (fixed.length + 1) fixed) ∧ S fn = some spec ∧
      (∀ q, spec.globals q → Γ.roots q) ∧
      OverCall (decide (Layout.closureMaxArgs < rest.length + 1)) f hdr fn (fixed.length + 1) fixed n
        V rd V₀ rd₀ ∧
      EntryOK A ⟨fun q => F.ext q + (argRefs rest q +
          if decide (Layout.closureMaxArgs < rest.length + 1) = false ∧ hdr.rc ≠ 1 then single f q else 0),
        if decide (Layout.closureMaxArgs < rest.length + 1) = false ∧ hdr.rc = 1 then (f, n) :: F.reserved
        else F.reserved⟩ Γ.roots (fixed ++ [a]) V₀ rd₀ ∧
      spec.Exec (fixed ++ [a]) V₀ rd₀ obs.toI (.ok (w, V₂, rd₂)) ∧
      CallPost E spec.globals spec.policy (fixed ++ [a]) V₀ rd₀ obs (.ok (w, V₂, rd₂)) ∧
      OverReturn (decide (Layout.closureMaxArgs < rest.length + 1)) f hdr n rd₀ V₂ rd₂ V₃ rd₃ ∧
      LeanRepr.boxed V₂.heap (g x) w ∧ (∀ d, Footprint V₂.heap w d → SameShape V₂.heap V₃.heap d) ∧
      EntryOK A F Γ.roots (w :: rest) V₃ rd₃ ∧ Γ.inv V₃.heap ∧
      (∀ d, Reachable V.heap (fun q => 0 < argRefs rest q) d → SameShape V.heap V₃.heap d) ∧
      Apply S E w rest V₃ rd₃ (.ok out) := by
  obtain ⟨hdr, fn, fixed, spec, n, V₀, rd₀, io, w, V₂, rd₂, V₃, rd₃, ho, hs, hgl, hcall, hE₀, hex,
      hpost, hret, hw, hwsh, hE₃, hΓ₃, hsh, happ⟩ := apply_over1_events hf hx ha ha' hrest hentry hΓ h
  obtain ⟨obs, rfl⟩ := hops fn spec hs _ _ _ _ _ hex
  exact ⟨hdr, fn, fixed, spec, n, V₀, rd₀, obs, w, V₂, rd₂, V₃, rd₃, ho, hs, hgl, hcall, hE₀, hex,
    hpost.callPost, hret, hw, hwsh, hE₃, hΓ₃, hsh, happ⟩

/-- Over-application of two arguments to a closure missing one, whose
code returns a function value (`LeanRepr.ofCode`), from a caller's entry
state: `lean_apply_2(f, a, b)` (`apply_oversat`), on a closure
representing `g : α → β → γ` this way (`IsFun`, at any count), with `a`
and `b` representing `x` and `y` in every heap keeping the shapes of
what they reach (heap objects or tagged scalars), from an entry state of
a call on `f`, `a` and `b` (`EntryOK`), returns a representation of
`g x y`. `apply_over1_events` gives the first call's return, as a legal run,
and the state after `f`'s release, an entry state of the application of
the returned closure `w` to `b` from the caller's frame, at which what
`b` reaches has its shape in the caller's heap; `apply1_callPost_of_events`
gives the second application's result. The returned closure may be
exclusive, shared, persistent or multi-threaded. -/
theorem apply_over2_correct {α β γ : Type} [LeanRepr α] [LeanRepr β] [LeanRepr γ] {S : CodeSpecs}
    {E : RuntimeEnv A} {F : CallFrame} {V V' : AllocView} {rd rd' : ByteReader}
    {f a b r : Nat} {g : α → β → γ} {x : α} {y : β}
    (hf : @IsFun A E α (β → γ) _ (LeanRepr.ofCode E S Γ) S Γ V.heap f g)
    (hx : LeanRepr.Dom x) (hy : LeanRepr.Dom y)
    (ha : ∀ H, (∀ d, Footprint V.heap a d → SameShape V.heap H d) → LeanRepr.boxed H x a)
    (hb : ∀ H, (∀ d, Footprint V.heap b d → SameShape V.heap H d) → LeanRepr.boxed H y b)
    (ha' : a < addrSpace) (hb' : b < addrSpace) (hentry : EntryOK A F Γ.roots [f, a, b] V rd)
    (hΓ : Γ.inv V.heap) (h : Apply S E f [a, b] V rd (.ok (r, V', rd'))) :
    LeanRepr.boxed V'.heap (g x y) r ∧
      ∃ (w : Nat) (V₃ : AllocView) (rd₃ : ByteReader), IsFun E S Γ V₃.heap w (g x) ∧
        EntryOK A F Γ.roots [w, b] V₃ rd₃ ∧ Γ.inv V₃.heap ∧ Apply1 S E w b V₃ rd₃ (.ok (r, V', rd')) := by
  obtain ⟨-, -, -, -, -, -, -, -, w, V₂, -, V₃, rd₃, -, -, -, -, -, -, -, -, hw₂, hshw, hE₃, hΓ₃, hshr, happ⟩ :=
    @apply_over1_events A Γ α (β → γ) _ (LeanRepr.ofCode E S Γ) S E F V rd f a [b] g x _ hf hx ha ha' (by simp)
      hentry hΓ h
  have hw₃ : IsFun E S Γ V₃.heap w (g x) := IsFun.frame hshw hw₂
  have hbV : ∀ d, Footprint V.heap b d → SameShape V.heap V₃.heap d := fun d hd =>
    hshr d (hd.mono_roots fun q ⟨hq, hns⟩ => argRefs_pos (by simp [hq]) hns)
  have hb₃ : ∀ H, (∀ d, Footprint V₃.heap b d → SameShape V₃.heap H d) → LeanRepr.boxed H y b :=
    fun H hH => hb H fun d hd => (hbV d hd).trans (hH d (Footprint.sameShape_mono hbV hd))
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hres⟩ := apply1_callPost_of_events hw₃ hy hb₃ hb' hE₃ hΓ₃ happ
  exact ⟨hres, w, V₃, rd₃, hw₃, hE₃, hΓ₃, happ⟩

end LeanObjectModel
