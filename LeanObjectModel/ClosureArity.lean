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
`lean_apply_m`) ask for one of these. `apply_oversat` releases after the
call, so `apply_over2_correct` asks only that an exclusive first closure
be unreferenced or have tagged-scalar captures, and asks the same
disjunction as above of the returned closure at its application. Every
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
  `IsFun` without `Accepts1`)
  and `apply_over2_correct` to two arguments, with the code's result
  representing `g x` as a function value (`LeanRepr.ofCode`). The first
  call's code is assumed only to compute (`Computes1`); the closure it
  returns is an `IsFun`, with `Accepts1`. Neither theorem uses the
  code's effect contract (`CodeSpec.Legal`; `apply1_callPost` does), so
  `apply_over2_correct` concludes `g x y` only where `f`'s release after
  the call left alive what the returned closure reaches and that closure,
  at its application, is not multi-threaded (and, when exclusive,
  unreferenced) or has tagged-scalar captures at any count.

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

/-- `fix_args` of a closure that is not multi-threaded (not among its
own fixed arguments): the new closure is in the heap after the release. -/
theorem FixArgs.result {E : RuntimeEnv} {f r : Nat} {args : List Nat} {V V' : AllocView}
    {rd rd' : ByteReader} {hdr : ObjHdr} {fn ar : Nat} {fixed : List Nat}
    (ho : V.heap f = some (hdr, .closure fn ar fixed)) (hpos : 0 ≤ hdr.rc) (hself : f ∉ fixed)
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

/-- The references of a list of arguments with one word replaced by a
tagged scalar: the replaced word's are the difference. -/
theorem argRefs_replace_scalar (l m : List Nat) {aw a : Nat} (ha : IsScalar a) (q : Nat) :
    argRefs (l ++ aw :: m) q = argRefs [aw] q + argRefs (l ++ a :: m) q := by
  simp only [argRefs]
  by_cases hq : IsScalar q
  · simp [hq]
  · have haq : a ≠ q := fun e => hq (e ▸ ha)
    simp [hq, List.count_append, List.count_cons, haq]
    omega

/-- An entry state stays one when an argument word is replaced by a
tagged scalar, its references moving to the caller's frame. -/
theorem EntryOK.replace_scalar {F : CallFrame} {G : Nat → Prop} {l m : List Nat} {aw a : Nat}
    {V : AllocView} {rd : ByteReader} (h : EntryOK F G (l ++ aw :: m) V rd) (ha : IsScalar a) :
    EntryOK ⟨fun q => F.ext q + argRefs [aw] q, F.reserved⟩ G (l ++ a :: m) V rd := by
  have he := argRefs_replace_scalar l m (aw := aw) ha
  simp only [EntryOK, CallState.entry] at h ⊢
  obtain ⟨hwf, hS, hhl, hel, hg, hrn, hrp, hrk, hres, hst⟩ := h
  dsimp only at hwf hS hhl hel hrn hrp hrk hres hst ⊢
  refine ⟨hwf, ?_, fun q hq => hhl q (by dsimp only at hq; rw [he q]; omega), fun q hq => ?_,
    fun g hg' => by have := hg g hg'; dsimp only; omega, hrn, hrp, hrk, hres, ?_⟩
  · have : (fun q => F.ext q + argRefs [aw] q + argRefs (l ++ a :: m) q) =
        fun q => F.ext q + argRefs (l ++ aw :: m) q := funext fun q => by rw [he q]; omega
    rw [this]; exact hS
  · dsimp only at hq
    by_cases h0 : 0 < F.ext q
    · exact hel q h0
    · exact hhl q (by rw [he q]; omega)
  · intro c hc o hco hlog
    refine hst c (Reachable.mono_roots (fun x hx => ?_) hc) o hco hlog
    rcases hx with hx | hx
    · exact .inl (by dsimp only at hx; rw [he x]; omega)
    · exact .inr hx

/-- An entry state depends on its arguments only through their
references. -/
theorem EntryOK.of_argRefs {F : CallFrame} {G : Nat → Prop} {args args' : List Nat} {V : AllocView}
    {rd : ByteReader} (e : argRefs args = argRefs args') (h : EntryOK F G args V rd) :
    EntryOK F G args' V rd := by
  unfold EntryOK CallState.entry at *; rw [← e]; exact h

/-- `Inhabited2` with a tagged-scalar first argument, fixed, is
`Inhabited1` for the second. -/
theorem CodeSpec.inhabited1_of_inhabited2 {α β : Type} [LeanRepr α] [LeanRepr β] {spec : CodeSpec}
    {fixed : List Nat} {H : LeanHeap} {x : α} {a : Nat}
    (h : spec.Inhabited2 (α := α) (β := β) fixed H) (hx : LeanRepr.Dom x) (ha : ScalarArg x a)
    (ha' : a < addrSpace) : spec.Inhabited1 (α := β) (fixed ++ [a]) H := by
  intro y hy ⟨bw, V, rd, F, hb, hbw, hent⟩
  have e : argRefs [bw] = argRefs [a, bw] := by
    have := argRefs_replace_scalar [] [bw] (aw := bw) ha.1
    funext q; simp only [List.nil_append] at this
    have h0 := this q
    simp only [argRefs] at h0 ⊢
    by_cases hq : IsScalar q
    · simp [hq]
    · have haq : a ≠ q := fun e => hq (e ▸ ha.1)
      simp [hq, List.count_cons, haq]
  obtain ⟨aw', bw', V', rd', F', -, hb', hw', hsh, hent'⟩ :=
    h x y hx hy ⟨a, bw, V, rd, F, ha.2 _, hb, ha', hbw, hent.of_argRefs e⟩
  have e1 : fixed ++ [aw', bw'] = fixed ++ aw' :: [bw'] := rfl
  rw [e1] at hent'
  have e2 : fixed ++ [a] ++ [bw'] = fixed ++ a :: [bw'] := by simp
  refine ⟨bw', V', rd', _, hb', fun w hw => ?_, fun d ⟨c, hc, hd⟩ => ?_, e2 ▸ hent'.replace_scalar ha.1⟩
  · rcases List.mem_append.mp hw with hw | hw
    · rcases List.mem_append.mp hw with hw | hw
      · exact hw' w (List.mem_append_left _ hw)
      · simp only [List.mem_singleton] at hw; subst hw; exact ha'
    · simp only [List.mem_singleton] at hw; subst hw; exact hw' _ (by simp)
  · rcases List.mem_append.mp hc with hc | hc
    · exact hsh d ⟨c, hc, hd⟩
    · simp only [List.mem_singleton] at hc; subst hc
      exact absurd hd (Footprint.not_of_isScalar ha.1)

/-- `Accepts2` with a tagged-scalar first argument, fixed, is `Accepts1`
for the second, under the same capture invariant. -/
theorem CodeSpec.accepts1_of_accepts2 {α β : Type} [LeanRepr α] [LeanRepr β] {spec : CodeSpec}
    {fixed : List Nat} {Cap : LeanHeap → Prop} {x : α} {a : Nat}
    (h : spec.Accepts2 (α := α) (β := β) fixed Cap) (hx : LeanRepr.Dom x) (ha : ScalarArg x a)
    (ha' : a < addrSpace) : spec.Accepts1 (α := β) (fixed ++ [a]) Cap := by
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
object refers to it, which `OwnsRef.noRefsTo` gives from `ApplyUnderPre`)
whose captures reach only well-formed live objects (as in a consistent
heap, `Encodes`: the fresh block then holds none of them), and a tagged
scalar representing `x`, returns a fresh closure representing `g x`,
under the same capture invariant. -/
theorem applyUnder_correct {α β γ : Type} [LeanRepr α] [LeanRepr β] [LeanRepr γ] {S : CodeSpecs}
    {E : RuntimeEnv} {V V' : AllocView} {rd rd' : ByteReader} {f a r : Nat} {g : α → β → γ} {x : α}
    (hf : IsFun2 S V.heap f g) (hx : LeanRepr.Dom x) (ha : ScalarArg x a) (ha' : a < addrSpace)
    (hst : ∀ hdr fn ar fixed, V.heap f = some (hdr, .closure fn ar fixed) →
      0 ≤ hdr.rc ∧ ((hdr.rc = 1 → NoRefsTo V.heap f) ∨ ∀ c ∈ fixed, IsScalar c))
    (hreach : ∀ hdr fn ar fixed, V.heap f = some (hdr, .closure fn ar fixed) →
      ∀ d, (∃ c ∈ fixed, Footprint V.heap c d) → ∃ o, V.heap d = some o ∧ o.WF)
    (h : Apply1 S E f a V rd (.ok (r, V', rd'))) : IsFun S V'.heap r (g x) := by
  obtain ⟨hp, hdr, fn, fixed, spec, Cap, ho, -, hs, hself, hloc, hcap, hacc, hinh, hcomp⟩ := hf
  obtain ⟨hpos, hno⟩ := hst _ _ _ _ ho
  have hfa := (Apply.under_iff ho hp.not_isScalar (by simp) (by simp)).mp h
  obtain ⟨hrp, hrf, hdr', ho', ht⟩ := FixArgs.result ho hpos hself hfa
  obtain ⟨hdr₁, fn₁, ar₁, fixed₁, ho₁, hfresh, rd₁, -, -, hrel⟩ := hfa
  rw [ho] at ho₁; cases ho₁
  obtain ⟨-, -, -, hap, -, -⟩ := hfresh
  have hne : ∀ d o, V.heap d = some o → o.WF → d ≠ r := fun d o hd hwf e => by
    subst e
    have h1 := hap d o hd
    have h2 := Obj.extent_ge hwf
    have h3 : 0 < (fixArgsObj fn (fixed.length + 2) (fixed ++ [a])).extent := by
      simp only [fixArgsObj, Obj.extent, Layout.closureObjsOff]; omega
    omega
  have hfixr : r ∉ fixed := fun hm => by
    obtain ⟨o, hd, hwf⟩ := hreach _ _ _ _ ho r ⟨r, hm, Footprint.root hrp⟩
    exact hne r o hd hwf rfl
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
      hloc _ _ (fun d hd => by
        obtain ⟨o, hdd, hwf⟩ := hreach _ _ _ _ ho d hd
        simp [SameShape, AllocView.addObj, LeanHeap.set, hne d o hdd hwf]) hcap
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
  have e : fixed.length + 2 = (fixed ++ [a]).length + 1 := by simp
  rw [e] at ho'
  have hsh := hkeep _ (CapturesLocal.shapes fixed V.heap) fun _ _ => rfl
  refine ⟨hrp, hdr', fn, fixed ++ [a], spec, Cap, ho', ht, hs, hra, hloc.append [a],
    hkeep Cap hloc hcap, CodeSpec.accepts1_of_accepts2 hacc hx ha ha',
    (CodeSpec.inhabited1_of_inhabited2 hinh hx ha ha').frame fun d ⟨c, hc, hd⟩ => ?_,
    CodeSpec.computes1_of_computes2 hcomp hx ha⟩
  rcases List.mem_append.mp hc with hc | hc
  · exact hsh d ⟨c, hc, hd⟩
  · simp only [List.mem_singleton] at hc; subst hc
    exact absurd hd (Footprint.not_of_isScalar ha.1)

/-- Under-application of a closure whose captures are tagged scalars, of
any count, unless the release freed the new closure: `lean_apply_1(f,
a)` on a closure representing `g : α → β → γ` and a tagged scalar
representing `x` returns a closure representing `g x`. Its capture
invariant reads no heap (the captures' footprint is empty). -/
theorem applyUnder_of_live {α β γ : Type} [LeanRepr α] [LeanRepr β] [LeanRepr γ] {S : CodeSpecs}
    {E : RuntimeEnv} {V V' : AllocView} {rd rd' : ByteReader} {f a r : Nat} {g : α → β → γ} {x : α}
    (hf : IsFun2 S V.heap f g) (hx : LeanRepr.Dom x) (ha : ScalarArg x a) (ha' : a < addrSpace)
    (hsc : ∀ hdr fn ar fixed, V.heap f = some (hdr, .closure fn ar fixed) → ∀ c ∈ fixed, IsScalar c)
    (h : Apply1 S E f a V rd (.ok (r, V', rd'))) (hlive : (V'.heap r).isSome) :
    IsFun S V'.heap r (g x) := by
  obtain ⟨hp, hdr, fn, fixed, spec, Cap, ho, -, hs, -, hloc, hcap, hacc, hinh, hcomp⟩ := hf
  have hsc := hsc _ _ _ _ ho
  have h := (Apply.under_iff ho hp.not_isScalar (by simp) (by simp)).mp h
  obtain ⟨hrp, -, himp⟩ := FixArgs.result_of_live ho h
  obtain ⟨hdr', ho', ht⟩ := himp hlive
  have e : fixed.length + 2 = (fixed ++ [a]).length + 1 := by simp
  rw [e] at ho'
  have hra : r ∉ fixed ++ [a] := fun hm => by
    rcases List.mem_append.mp hm with hm | hm
    · exact hrp.not_isScalar (hsc r hm)
    · simp only [List.mem_singleton] at hm; subst hm; exact hrp.not_isScalar ha.1
  exact ⟨hrp, hdr', fn, fixed ++ [a], spec, Cap, ho', ht, hs, hra, hloc.append [a],
    hloc _ _ (fun d ⟨c, hc, hd⟩ => absurd hd (Footprint.not_of_isScalar (hsc c hc))) hcap,
    CodeSpec.accepts1_of_accepts2 hacc hx ha ha',
    (CodeSpec.inhabited1_of_inhabited2 hinh hx ha ha').frame (fun d ⟨c, hc, hd⟩ => by
      rcases List.mem_append.mp hc with hc | hc
      · exact absurd hd (Footprint.not_of_isScalar (hsc c hc))
      · simp only [List.mem_singleton] at hc; subst hc
        exact absurd hd (Footprint.not_of_isScalar ha.1)),
    CodeSpec.computes1_of_computes2 hcomp hx ha⟩

/-! ## Tagged-scalar and erased arguments -/

/-- `lean_apply_1(f, a)` on a closure representing `g` (not
multi-threaded and, when exclusive, unreferenced, or with tagged-scalar
captures at any count) and a tagged scalar representing `x` returns the
representation of `g x`: a tagged scalar's representation survives any
release, and the captures' invariant this one. -/
theorem apply1_scalar {α β : Type} [LeanRepr α] [LeanRepr β] {S : CodeSpecs} {E : RuntimeEnv}
    {V V' : AllocView} {rd rd' : ByteReader} {f a r : Nat} {g : α → β} {x : α}
    (hf : IsFun S V.heap f g) (hx : LeanRepr.Dom x) (ha : ScalarArg x a)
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
theorem apply1_erased {α β : Type} [LeanRepr β] {S : CodeSpecs} {E : RuntimeEnv}
    {V V' : AllocView} {rd rd' : ByteReader} {f r : Nat} {g : α → β}
    (hf : @IsFun α β (LeanRepr.erased α) _ S V.heap f g)
    (hst : ∀ hdr fn ar fixed, V.heap f = some (hdr, .closure fn ar fixed) →
      (0 ≤ hdr.rc ∧ (hdr.rc = 1 → NoRefsTo V.heap f)) ∨ ∀ c ∈ fixed, IsScalar c)
    (h : Apply1 S E f (box 0) V rd (.ok (r, V', rd'))) (x : α) : LeanRepr.boxed V'.heap (g x) r :=
  @apply1_scalar α β (LeanRepr.erased α) _ S E V V' rd rd' f (box 0) r g x hf trivial
    (scalarArg_erased x) hst h

/-! ## Saturated application of two arguments -/

/-- `lean_apply_2(f, a, b)` on a closure representing `g : α → β → γ`,
of any count, and tagged scalars representing `x` and `y`: the closure
is released, and from any release that keeps the shapes of what the
captures reach (every release does when they are tagged scalars), the
result represents `g x y`. -/
theorem apply2_of_release {α β γ : Type} [LeanRepr α] [LeanRepr β] [LeanRepr γ] {S : CodeSpecs}
    {E : RuntimeEnv} {V V' : AllocView} {rd rd' : ByteReader} {f a b r : Nat} {g : α → β → γ}
    {x : α} {y : β} (hf : IsFun2 S V.heap f g) (hx : LeanRepr.Dom x) (hy : LeanRepr.Dom y)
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
    {E : RuntimeEnv} {V V' : AllocView} {rd rd' : ByteReader} {f a b r : Nat} {g : α → β → γ}
    {x : α} {y : β} (hf : IsFun2 S V.heap f g) (hx : LeanRepr.Dom x) (hy : LeanRepr.Dom y)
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

/-- `IsFun` without `Accepts1`: a closure missing one argument, not
among its fixed arguments, whose code computes `g` (`Computes1`) under
a local capture invariant that holds now. The over-application theorems
need only this, so they are stated with it: it is implied by `IsFun`
(`IsFun.computesAt`), whose code may allocate and run out of memory
(`CodeSpec.Progress`). -/
def ComputesAt {α β : Type} [LeanRepr α] [LeanRepr β] (S : CodeSpecs) (H : LeanHeap) (w : Nat)
    (g : α → β) : Prop :=
  IsObjPtr w ∧ ∃ hdr fn fixed spec, ∃ Cap : LeanHeap → Prop,
    H w = some (hdr, .closure fn (fixed.length + 1) fixed) ∧
    hdr.tag = Layout.tagClosure ∧ S fn = some spec ∧ w ∉ fixed ∧ CapturesLocal fixed Cap ∧
    Cap H ∧ spec.Computes1 fixed Cap g

theorem IsFun.computesAt {α β : Type} [LeanRepr α] [LeanRepr β] {S : CodeSpecs} {H : LeanHeap}
    {w : Nat} {g : α → β} (h : IsFun S H w g) : ComputesAt S H w g := by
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
theorem apply_over1 {α δ : Type} [LeanRepr α] [LeanRepr δ] {S : CodeSpecs} {E : RuntimeEnv}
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
(`ComputesAt`; when exclusive, unreferenced: `apply_oversat` releases
it after the call, at any count) and tagged scalars representing `x`
and `y`: the code, called from the
state `OverCall` gives, returns a closure `w` representing `g x`, `f`'s
release follows (`OverReturn`), and the result is that of
`lean_apply_1(w, b)`; the call's outcome is exposed, as in
`apply_over1`. The result represents `g x y` when `f`'s release left
alive what `w` reaches, and `w`, at its application, is not
multi-threaded and, when exclusive, unreferenced, or has tagged-scalar
captures (at any count). Neither follows from
`ComputesAt`, which gives the code no effect contract (a shared `f` is
dropped after the call, which could free what the returned closure
reaches, and the code may leave the returned closure's count anything);
both are facts about the counts after the call, which a caller derives
from what it knows of the call's outcome. For an exclusive `f`, whose
retired block is freed, the release changes no object. -/
theorem apply_over2_correct {α β γ : Type} [LeanRepr α] [LeanRepr β] [LeanRepr γ] {S : CodeSpecs}
    {E : RuntimeEnv} {V V' : AllocView} {rd rd' : ByteReader} {f a b r : Nat} {g : α → β → γ}
    {x : α} {y : β} (hf : @ComputesAt α (β → γ) _ (LeanRepr.ofCode S) S V.heap f g)
    (hx : LeanRepr.Dom x) (hy : LeanRepr.Dom y) (ha : ScalarArg x a) (hb : ScalarArg y b)
    (hst : ∀ hdr fn ar fixed, V.heap f = some (hdr, .closure fn ar fixed) →
      (hdr.rc = 1 → NoRefsTo V.heap f) ∨ ∀ c ∈ fixed, IsScalar c)
    (h : Apply S E f [a, b] V rd (.ok (r, V', rd'))) :
    ∃ (hdr : ObjHdr) (fn : Nat) (fixed : List Nat) (spec : CodeSpec) (n : Nat) (V₀ : AllocView)
      (rd₀ : ByteReader) (w : Nat) (V₂ : AllocView) (rd₂ : ByteReader) (V₃ : AllocView) (rd₃ : ByteReader),
      V.heap f = some (hdr, .closure fn (fixed.length + 1) fixed) ∧ S fn = some spec ∧
      OverCall false f hdr fn (fixed.length + 1) fixed n V rd V₀ rd₀ ∧
      spec.Pre (fixed ++ [a]) V₀ rd₀ ∧ spec.Post (fixed ++ [a]) V₀ rd₀ (.ok (w, V₂, rd₂)) ∧
      OverReturn false f hdr n rd₀ V₂ rd₂ V₃ rd₃ ∧
      IsFun S V₂.heap w (g x) ∧
      (V₃.heap = V₂.heap ∨ DecRef f V₂ rd₂ (.ok (V₃, rd₃))) ∧
      Apply1 S E w b V₃ rd₃ (.ok (r, V', rd')) ∧
      ((∀ c, Footprint V₂.heap w c → (V₂.heap c).isSome → (V₃.heap c).isSome) →
        (∀ hdr fn ar fixed, V₃.heap w = some (hdr, .closure fn ar fixed) →
          (0 ≤ hdr.rc ∧ (hdr.rc = 1 → NoRefsTo V₃.heap w)) ∨ ∀ c ∈ fixed, IsScalar c) →
        LeanRepr.boxed V'.heap (g x y) r) := by
  obtain ⟨hdr, fn, fixed, spec, n, V₀, rd₀, w, V₂, rd₂, V₃, rd₃, ho, hs, hcall, hpre, hpost, hret, hw,
    hrel, happ⟩ := @apply_over1 α (β → γ) _ (LeanRepr.ofCode S) S E V rd f a [b] g x _ hf hx ha (by simp)
      (fun hdr fn ar fixed ho => ⟨fun h => absurd h (by simp [Layout.closureMaxArgs]), hst hdr fn ar fixed ho⟩) h
  have hw : IsFun S V₂.heap w (g x) := hw
  refine ⟨hdr, fn, fixed, spec, n, V₀, rd₀, w, V₂, rd₂, V₃, rd₃, ho, hs, hcall, hpre, hpost, hret, hw,
    hrel, happ, fun hkeep hst' => ?_⟩
  have hw₃ : IsFun S V₃.heap w (g x) := by
    rcases hrel with he | hdec
    · exact IsFun.frame (fun c _ => by simp [SameShape, he]) hw
    · refine IsFun.frame (fun c hc => ?_) hw
      cases h3 : V₃.heap c with
      | some o => exact DropBy.sameShape_of_live hdec (by simp [h3])
      | none =>
        cases h2 : V₂.heap c with
        | none => simp [SameShape, h2, h3]
        | some o => have := hkeep c hc (by simp [h2]); rw [h3] at this; cases this
  exact apply1_scalar hw₃ hy hb hst' happ

end LeanObjectModel
