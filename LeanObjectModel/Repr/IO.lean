/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.Repr.Objects

/-!
# `BaseIO`, `EIO` and `IO` at an `@[export]` or `@[extern]` boundary

In v4.38.0-rc1 (`Init/System/ST.lean`, `Init/System/IO.lean`):
- `BaseIO α` is `ST IO.RealWorld α`, that is `Void IO.RealWorld → ST.Out
  IO.RealWorld α`, where the structure `ST.Out σ α` has the fields `val :
  α` and `state : ST.Internal.Void σ`;
- `EIO ε α` is `EST ε IO.RealWorld α`, that is `Void IO.RealWorld →
  EST.Out ε IO.RealWorld α`, where `EST.Out ε σ α` has the constructors
  `ok : α → Void σ → _` and `error : ε → Void σ → _`; `IO α` is `EIO
  IO.Error α`.

The compiler gives `Void σ` the IR type `void`: a world parameter is in
the IR, but `EmitC` emits no C parameter for it, and a `Void` field has
no slot (`getCtorLayout`: a `void` field). So, at the C function of a
declared `@[export]` entry point or standard named `@[extern "sym"]`
entry point `f : A₁ → ⋯ → Aₙ → M α` with `M` one of `BaseIO`, `EIO ε`
and `IO`, whose type is closed and non-dependent: each `Aᵢ`, `ε` and
`α` is a closed type mentioning no parameter (the compiler lowers the
declared type, so a value parameter of a type parameter `β` is a
`lean_object *` whatever `β` is instantiated to, and a `BaseIO (if b
then UInt64 else UInt8)` result is boxed even when `b` is true; neither
is the instantiated type's `repr`), and no `Aᵢ` of IR type `void`
(`EmitC` drops every `void` parameter, so an explicit `ST.Internal.Void
σ` parameter has no C argument either; such signatures are out of
scope):
- **parameters**: those of `A₁ … Aₙ`, passed as at any entry point
  (each `Aᵢ`'s `repr`; an irrelevant one, `Own.erased`, as `lean_box(0)`
  by an `@[export]` and omitted by an `@[extern]`, `paramsWithoutErased`),
  and no world argument: `size_t f(size_t)` for `USize → BaseIO USize`,
  `lean_object *f()` for a nullary `IO α`, `uint64_t f()` for a nullary
  `BaseIO UInt64`. The ownership list (`List Own`) of such an entry point
  has an entry for each `Aᵢ` and none for the world, not even `erased`;
- **a `BaseIO α` result** is `α`'s `repr` (`BaseIOResult`): `ST.Out σ α`
  has one relevant field, so the compiler represents it as that field (a
  trivial structure, `hasTrivialImpureStructure?`), and a `BaseIO UInt64`
  entry point returns a `uint64_t`, a `BaseIO Nat` one a `lean_object *`;
- **an `EIO ε α` result** is a constructor object with one object field
  and no scalar area: tag 0 holding the returned value, boxed, for `ok`,
  tag 1 holding the thrown one for `error` (`EIOResult`; `lean_io_result_mk_ok`,
  `lean_io_result_mk_error`, `lean_io_result_is_ok`, `lean_io_result_is_error`,
  `lean_io_result_get_value` and `lean_io_result_get_error`,
  lean.h:3498-3522). Toolchains before the `ST.Out`/`EST.Out` split
  built `EStateM.Result`, with a second field for the world; rc1 has
  none. The tags are the reverse of `Except`'s (`Except.error` is tag 0),
  so an `EIO` result is never the `Except` of the same outcome
  (`eioResult_not_except`).

`IOResultOk` and `IOResultError` state an `IO α` result without
decoding the error. `IO.Error`'s representation, derived, is in
`LeanObjectModel.Repr.IOError`, with which `EIOResult` at `ε := IO.Error`
decodes it.

Scope, as for the derived representations (docs/TRUST.md): the declared
entry point, at a closed non-dependent type. Of the `@[extern]` forms, only a single
standard named symbol (`@[extern "sym"]`): `@[extern c "sym"]` keeps
erased parameters in its declaration but not at its calls, inline
externs are expanded from their templates, and ad-hoc ones have no
direct C call (`EmitC.emitFap` rejects them). The `_boxed` wrapper the
compiler generates (which takes the world as a `lean_object *`), and the
other entry points the optimizer generates, are out of scope. Ownership
is not stated here: an object result, an `EIO` result object included,
is owned by the caller (`lean_obj_res`), and the object field of an
`EIO` result object holds a reference to the value.
-/

@[expose] public section

namespace LeanObjectModel

/-- `ST.Out σ α` (the result of a `BaseIO α` or `ST σ α` action) is a
trivial structure: its `state` is `void`, so it is represented as its
`val`, unboxed and boxed alike. -/
instance {σ α : Type} [LeanRepr α] : LeanRepr (ST.Out σ α) where
  Dom o := LeanRepr.Dom o.val
  repr H o v := LeanRepr.repr H o.val v
  boxed H o w := LeanRepr.boxed H o.val w

/-- `w` is an `EIO` result object: a constructor with tag 0 (`ok`,
`lean_io_result_is_ok`) or tag 1 (`error`, `lean_io_result_is_error`),
the one object field `f` (`lean_ctor_get(r, 0)`) and no scalar area
(`lean_alloc_ctor(0, 1, 0)` and `lean_alloc_ctor(1, 1, 0)`,
lean.h:3513-3522). -/
def IsIOResult (H : LeanHeap) (w : Nat) (ok : Bool) (f : Nat) : Prop :=
  CtorAt H w (if ok then 0 else 1) [f]

/-- The word `w` represents the outcome `r` of an `EIO ε α` action:
`.ok a`, the action returned `a`; `.error e`, it threw `e`. The value is
boxed in the result object's field. -/
def IsEIOResult {ε α : Type} [LeanRepr ε] [LeanRepr α] (H : LeanHeap) (w : Nat) :
    Except ε α → Prop
  | .ok a => ∃ f, IsIOResult H w true f ∧ LeanRepr.boxed H a f
  | .error e => ∃ f, IsIOResult H w false f ∧ LeanRepr.boxed H e f

/-- `EST.Out ε σ α` (the result of an `EIO ε α`, `IO α` or `EST ε σ α`
action) is an `EIO` result object (`IsEIOResult`); the `void` state has
no field. -/
instance {ε σ α : Type} [LeanRepr ε] [LeanRepr α] : LeanRepr (EST.Out ε σ α) :=
  .ofBoxedR (fun o => match o with | .ok a _ => LeanRepr.Dom a | .error e _ => LeanRepr.Dom e)
    fun H o w => match o with
      | .ok a _ => IsEIOResult H w (.ok a : Except ε α)
      | .error e _ => IsEIOResult H w (.error e : Except ε α)

/-- The C result `v` of a `BaseIO α` entry point whose action returned
`a`: `α`'s representation. -/
def BaseIOResult {α : Type} [LeanRepr α] (H : LeanHeap) (a : α) (v : AbiVal) : Prop :=
  LeanRepr.repr H a v

/-- The C result `v` of an `EIO ε α` entry point whose action ended with
`r`: a `lean_object *`, an `EIO` result object. -/
def EIOResult {ε α : Type} [LeanRepr ε] [LeanRepr α] (H : LeanHeap) (r : Except ε α)
    (v : AbiVal) : Prop :=
  ∃ w, v = .obj w ∧ IsEIOResult H w r

/-- The C result `v` of an `IO α` (or any `EIO ε α`) entry point whose
action returned `a`. No representation of the error type is needed. -/
def IOResultOk {α : Type} [LeanRepr α] (H : LeanHeap) (a : α) (v : AbiVal) : Prop :=
  ∃ w f, v = .obj w ∧ IsIOResult H w true f ∧ LeanRepr.boxed H a f

/-- The C result `v` of an `IO α` (or any `EIO ε α`) entry point whose
action threw: an error result object, whose field (the thrown value) is
not decoded. -/
def IOResultError (H : LeanHeap) (v : AbiVal) : Prop :=
  ∃ w f, v = .obj w ∧ IsIOResult H w false f

/-! ## Facts -/

theorem baseIOResult_iff_out {σ α : Type} [LeanRepr α] {H : LeanHeap} {a : α} {v : AbiVal}
    (s : ST.Internal.Void σ) : BaseIOResult H a v ↔ LeanRepr.repr H (ST.Out.mk a s) v :=
  Iff.rfl

theorem eioResult_ok_iff_out {ε σ α : Type} [LeanRepr ε] [LeanRepr α] {H : LeanHeap} {a : α}
    {v : AbiVal} (s : ST.Internal.Void σ) :
    EIOResult H (.ok a : Except ε α) v ↔ LeanRepr.repr H (EST.Out.ok (ε := ε) a s) v :=
  Iff.rfl

theorem eioResult_error_iff_out {ε σ α : Type} [LeanRepr ε] [LeanRepr α] {H : LeanHeap} {e : ε}
    {v : AbiVal} (s : ST.Internal.Void σ) :
    EIOResult H (.error e : Except ε α) v ↔ LeanRepr.repr H (EST.Out.error (α := α) e s) v :=
  Iff.rfl

theorem eioResult_ok_iff {ε α : Type} [LeanRepr ε] [LeanRepr α] {H : LeanHeap} {a : α}
    {v : AbiVal} : EIOResult H (.ok a : Except ε α) v ↔ IOResultOk H a v :=
  ⟨fun ⟨w, hv, f, hr, hb⟩ => ⟨w, f, hv, hr, hb⟩, fun ⟨w, f, hv, hr, hb⟩ => ⟨w, hv, f, hr, hb⟩⟩

theorem EIOResult.error {ε α : Type} [LeanRepr ε] [LeanRepr α] {H : LeanHeap} {e : ε}
    {v : AbiVal} (h : EIOResult H (.error e : Except ε α) v) : IOResultError H v :=
  let ⟨w, hv, f, hr, _⟩ := h; ⟨w, f, hv, hr⟩

theorem IsIOResult.tag {H : LeanHeap} {w f : Nat} {ok : Bool} (h : IsIOResult H w ok f) :
    ∃ hdr b, H w = some (hdr, b) ∧ hdr.tag = if ok then 0 else 1 :=
  let ⟨_, hdr, hH, ht, _⟩ := h; ⟨hdr, _, hH, ht⟩

/-- A result object is `ok` or `error`, not both. -/
theorem IsIOResult.ok_unique {H : LeanHeap} {w f g : Nat} {ok ok' : Bool}
    (h : IsIOResult H w ok f) (h' : IsIOResult H w ok' g) : ok = ok' ∧ f = g := by
  obtain ⟨_, hdr, hH, ht, _⟩ := h
  obtain ⟨_, hdr', hH', ht', _⟩ := h'
  rw [hH] at hH'; cases hH'
  refine ⟨?_, rfl⟩
  cases ok <;> cases ok' <;> simp_all

theorem IOResultOk.not_error {α : Type} [LeanRepr α] {H : LeanHeap} {a : α} {v : AbiVal}
    (h : IOResultOk H a v) : ¬ IOResultError H v := by
  rintro ⟨w', g, hv', hr'⟩
  obtain ⟨w, f, hv, hr, -⟩ := h
  rw [hv] at hv'; cases hv'
  exact absurd (hr.ok_unique hr').1 (by decide)

/-- An `EIO` result is not the `Except` of the same outcome: the tags are
swapped. -/
theorem eioResult_not_except {ε α : Type} [LeanRepr ε] [LeanRepr α] {H : LeanHeap}
    {r : Except ε α} {v : AbiVal} (h : EIOResult H r v) : ¬ LeanRepr.repr H r v := by
  rintro ⟨w', hv', hx⟩
  obtain ⟨w, hv, hr⟩ := h
  rw [hv] at hv'; cases hv'
  match r, hr, hx with
  | .ok _, ⟨_, ⟨_, hdr, hH, ht, _⟩, _⟩, ⟨_, ⟨_, hdr', hH', ht', _⟩, _⟩ =>
    rw [hH] at hH'; cases hH'; simp_all
  | .error _, ⟨_, ⟨_, hdr, hH, ht, _⟩, _⟩, ⟨_, ⟨_, hdr', hH', ht', _⟩, _⟩ =>
    rw [hH] at hH'; cases hH'; simp_all

end LeanObjectModel
