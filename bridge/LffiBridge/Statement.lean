/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanFFICore.Repr
import LeanCFrontendEmbed
import LeanCFrontend.Check.WellTyped
import VerifiedCCSpec.Correctness
import VerifiedCCSpec.Frontend.Slice
import VerifiedCCSpec.C.CallSpec

/-!
# The milestone-1 statement: `LeanCImplements`

A draft of `c`'s statement layer (PLAN.md, *The statement*; milestone 1),
in the 3-argument shape `verified_extern`'s decoder reads (decision 18):

```
LeanCImplements units sym (LeanFnSpec.of sig f)
```

It is written as it will go into the `c` package once lean-verified-c-compiler
repins its frontend (lvcc #728); until then it lives in `bridge/`, which
builds against lvcc 00d3b2ff.

* `LeanTy`, `LeanSig`: the scalar ABI signatures of milestone 1 (`UInt8`,
  `UInt16`, `UInt32`, `UInt64`, `USize`, `Bool`, `Float`), each read
  through core's canonical scalar `LeanRepr` (`LeanTy.canon`).
* `LeanFnSpec`, `LeanFnSpec.of sig f` and `LeanFnSpec.toCSpec`: the
  specification of the Lean function `f` and the `C.CallSpec` it states.
* `LeanEnv area admitted`: the `C.EnvSpec` of a Lean caller.
* `LeanCImplements units sym spec`: every unit's slice intake rejects
  nothing, `sym` has one definition, every unit's frozen program is well
  typed, and for every admissible area the post-intake units implement
  `spec.toCSpec` at `sym` in `LeanEnv`.

## Interim deviations from PLAN.md (decision 18)

Each is tied to the upstream issue that removes it.

1. **The shape.** PLAN.md's `LeanCImplements units cfg area Inv sym s
   reuses others` is fixed at milestone 1's only values: `cfg` is the
   first exit's configuration (`Profile.base`, `Target.x86_64_linux`,
   `unitOpts`); `Inv` is `Mem.EnvClosed` (`C.CImplements`); `reuses` and
   `others` are empty. `area` is quantified inside the definition, which
   folds in `LeanCImplementsAll`, and the intake is a conjunct of it, which
   folds in `FrozenUnits.intake`; so is `WellTyped` of each frozen
   program, which folds in `FrozenUnits.typed`.
2. **The intake classification.** PLAN.md asks for the occurrence-keyed
   `systemFiles` intake. That intake is only in lvcc's untrusted `Driver`,
   and it needs the manifest, which an `Embed.Included` names but does
   not hold. Until lvcc moves it into its specification (lvcc #731), a
   header is a system header when its logical path is in the filename set
   `systemFiles` reads from the unit's record (see there).
3. **`LeanEnv.topLevel` is `True`.** `EnvSpec.topLevel` sees no memory, so
   it cannot yet restrict which symbols the caller calls (lvcc #237). For
   full-domain scalar types this loses nothing: `C.CImplements` already
   assumes `spec.pre` and `CallAdmits` of every call it covers.
   `admitted` is taken now, so that the signature does not change when
   the gate is added.
4. **`AreaAdmissible` is `True`.** The C-level proofs of milestone 1 use
   no property of the image area, and the footprint the area must cover
   is a machine-level notion (`Open.footprint`), which only the binder's
   `lvcc` level sees. A stronger `AreaAdmissible` only weakens the
   statement, so proofs of this one stay valid.
5. **Heaps.** `toCSpec` reads `Pre` and `Spec` at `LeanHeap.empty`: the
   scalar instances read no heap (`LeanRepr.HeapIndep`), and `DecodesC`,
   which relates a `C.Mem` to a `LeanHeap`, is milestone 2's.
6. **`ends`.** PLAN.md's `ends : List Event → ProcessEnd → Prop` is
   `ends : List C.Event → Prop` here, the shape of `C.CallSpec.ends`: the
   invocation's trace, whose last event is the process end.

One addition goes beyond decision 18: the statement asks that `sym` has
exactly one definition in the units (`Defined`). `C.CImplements` holds
vacuously of a symbol the units do not define, because `SymAddr` is one of
its premises, so without this conjunct a misspelt symbol would be
"implemented".
-/

namespace LeanFFI

open LeanCFrontend

/-! ## Signatures -/

/-- The ABI types of a milestone-1 signature: Lean's unboxed scalars. A
`Bool` is a `uint8_t`, a `USize` a `size_t` (64 bits on the target) and a
`Float` a `double`. -/
inductive LeanTy where
  | uint8
  | uint16
  | uint32
  | uint64
  | usize
  | bool
  | float
  deriving DecidableEq, Repr, Inhabited

namespace LeanTy

/-- The Lean type. -/
@[reducible] def type : LeanTy → Type
  | uint8 => UInt8
  | uint16 => UInt16
  | uint32 => UInt32
  | uint64 => UInt64
  | usize => USize
  | bool => Bool
  | float => Float

/-- **The canonical representation** of a type: core's built-in scalar
instance. It is a definition, not an instance, and `LeanFnSpec.of` takes
no instance argument, so a custom `LeanRepr` cannot enter a spec built by
`of` (PLAN.md, *`LeanFnSpec.of f`*). -/
@[reducible] def canon : (t : LeanTy) → LeanRepr t.type
  | uint8 => inferInstanceAs (LeanRepr UInt8)
  | uint16 => inferInstanceAs (LeanRepr UInt16)
  | uint32 => inferInstanceAs (LeanRepr UInt32)
  | uint64 => inferInstanceAs (LeanRepr UInt64)
  | usize => inferInstanceAs (LeanRepr USize)
  | bool => inferInstanceAs (LeanRepr Bool)
  | float => inferInstanceAs (LeanRepr Float)

/-- `t.repr H x v`: the ABI value `v` represents `x` (`canon`). -/
def repr (t : LeanTy) (H : LeanHeap) (x : t.type) (v : AbiVal) : Prop := @LeanRepr.repr t.type t.canon H x v

/-- `x` is in the canonical instance's domain. -/
def Dom (t : LeanTy) (x : t.type) : Prop := @LeanRepr.Dom t.type t.canon x

/-- Every milestone-1 type has the full domain: its instance represents
every Lean value. -/
theorem dom (t : LeanTy) (x : t.type) : t.Dom x := by cases t <;> trivial

/-- A tuple of Lean values of the types `ts`. -/
@[reducible] def Vals : List LeanTy → Type
  | [] => Unit
  | t :: ts => t.type × Vals ts

/-- A curried function of arguments of the types `ts`, with result `β`. -/
@[reducible] def Fn : List LeanTy → Type → Type
  | [], β => β
  | t :: ts, β => t.type → Fn ts β

/-- `f` applied to the tuple `xs`. -/
def Fn.apply : {ts : List LeanTy} → {β : Type} → Fn ts β → Vals ts → β
  | [], _, f, _ => f
  | _ :: _, _, f, xs => Fn.apply (f xs.1) xs.2

/-- The ABI values `vs` represent the tuple `xs`, one by one. -/
def ReprArgs (H : LeanHeap) : (ts : List LeanTy) → Vals ts → List AbiVal → Prop
  | [], _, [] => True
  | t :: ts, xs, v :: vs => t.repr H xs.1 v ∧ ReprArgs H ts xs.2 vs
  | _, _, _ => False

/-- Each value of `xs` is in its instance's domain. -/
def DomArgs : (ts : List LeanTy) → Vals ts → Prop
  | [], _ => True
  | t :: ts, xs => t.Dom xs.1 ∧ DomArgs ts xs.2

theorem domArgs : (ts : List LeanTy) → (xs : Vals ts) → DomArgs ts xs
  | [], _ => trivial
  | t :: ts, xs => ⟨t.dom xs.1, domArgs ts xs.2⟩

end LeanTy

/-- **A milestone-1 signature**: the C argument list after erasure and the
result, each an unboxed scalar (PLAN.md: a `LeanSig` is an explicit
input of `LeanFnSpec.of`, since this package does not read IR;
`verified_extern` checks it against the final IR signature). -/
structure LeanSig where
  args : List LeanTy
  res : LeanTy
  deriving DecidableEq, Repr

/-- The type of the Lean function a signature describes: `sig.args`
curried, to `sig.res`. `LeanSig.Fn ⟨[.uint64], .uint64⟩` is
`UInt64 → UInt64`. -/
@[reducible] def LeanSig.Fn (sig : LeanSig) : Type := LeanTy.Fn sig.args sig.res.type

/-- All arguments of the signature have the full domain. -/
def LeanSig.FullDom (sig : LeanSig) : Prop := ∀ xs : LeanTy.Vals sig.args, LeanTy.DomArgs sig.args xs

/-- Every milestone-1 signature has the full domain. -/
theorem LeanSig.fullDom (sig : LeanSig) : sig.FullDom := LeanTy.domArgs sig.args

/-! ## ABI values -/

/-- A core ABI value as lvcc's: integers by their width, floats as class
SSE, and an object pointer as a 64-bit integer. -/
def AbiVal.toC : AbiVal → VerifiedCC.C.AbiVal
  | .u8 v => .mk 8 v.toBitVec
  | .u16 v => .mk 16 v.toBitVec
  | .u32 v => .mk 32 v.toBitVec
  | .u64 v => .mk 64 v.toBitVec
  | .f32 b => .sse 32 b.toBitVec
  | .f64 b => .sse 64 b.toBitVec
  | .obj w => .mk 64 (BitVec.ofNat 64 w)

/-! ## Specifications -/

/-- **A Lean function specification** (PLAN.md, *The statement*), over
core's ABI values and heaps.
- `own`: how the arguments and the result are owned;
- `Pre vs H`: the arguments `vs`, in the entry heap `H`, are admitted;
- `Spec vs H r H'`: the result `r`, with the exit heap `H'`, is correct;
- `ends tr`: the process ends the call may make, given the invocation's
  trace `tr`, whose last event is the end (`C.CallSpec.ends`). -/
structure LeanFnSpec where
  own : List Own × Own
  Pre : List AbiVal → LeanHeap → Prop
  Spec : List AbiVal → LeanHeap → Option AbiVal → LeanHeap → Prop
  ends : List VerifiedCC.C.Event → Prop

namespace LeanFnSpec

/-- **The spec of the Lean function `f` at the signature `sig`**
(PLAN.md, *`LeanFnSpec.of f`*): every argument is a scalar; `Pre` holds
when each argument represents a Lean value in its instance's domain;
`Spec` says that the call returns a value, and that it represents `f`
applied to the represented arguments; no process end is permitted (a
scalar call allocates nothing, so there is no out-of-memory end). The
representations are the canonical ones (`LeanTy.canon`).

Its arguments are both explicit: `sig` at index 0 and `f` at index 1, so
`LeanFnSpec.of sig f` is `mkAppN (.const ``LeanFnSpec.of []) #[sig, f]`.
`verified_extern`'s decoder reads `f` as `getAppArgs[1]!`. -/
def of (sig : LeanSig) (f : sig.Fn) : LeanFnSpec where
  own := (sig.args.map fun _ => .scalar, .scalar)
  Pre vs H := ∃ xs, LeanTy.ReprArgs H sig.args xs vs ∧ LeanTy.DomArgs sig.args xs
  Spec vs H r H' := ∀ xs, LeanTy.ReprArgs H sig.args xs vs → LeanTy.DomArgs sig.args xs →
    ∃ v, r = some v ∧ sig.res.repr H' (LeanTy.Fn.apply f xs) v
  ends _ := False

/-- **The `C.CallSpec` a spec states.** `pre`: the entry's arguments are
the lvcc form of core ABI values that `Pre` admits; `post`: for every
such reading of the arguments, the result is the lvcc form of a result
that `Spec` accepts; `ends` is `s.ends` of the invocation's trace; no
trap is permitted. Heaps are `LeanHeap.empty` at milestone 1 (module
documentation, deviation 5). -/
def toCSpec (s : LeanFnSpec) : VerifiedCC.C.CallSpec where
  pre e := ∃ vs, e.args = vs.map AbiVal.toC ∧ s.Pre vs .empty
  post e r _ _ := ∀ vs, e.args = vs.map AbiVal.toC → s.Pre vs .empty →
    ∃ r', r = r'.map AbiVal.toC ∧ s.Spec vs .empty r' .empty
  ends _ tr := s.ends tr
  trap _ _ := False

/-! ### `toCSpec` of `of`, unfolded -/

theorem of_pre {sig : LeanSig} {f : sig.Fn} {e : VerifiedCC.C.CallEntry} :
    (of sig f).toCSpec.pre e ↔
      ∃ vs xs, e.args = vs.map AbiVal.toC ∧ LeanTy.ReprArgs .empty sig.args xs vs ∧ LeanTy.DomArgs sig.args xs := by
  simp only [toCSpec, of]
  constructor
  · rintro ⟨vs, h, xs, h₁, h₂⟩; exact ⟨vs, xs, h, h₁, h₂⟩
  · rintro ⟨vs, xs, h, h₁, h₂⟩; exact ⟨vs, h, xs, h₁, h₂⟩

/-- **The postcondition of `of`, from the decoded arguments**: it holds
when, for every reading of the arguments as represented Lean values `xs`
in the domain, the result is `some` of the lvcc form of a representation
of `f xs`. -/
theorem of_post {sig : LeanSig} {f : sig.Fn} {e : VerifiedCC.C.CallEntry} {r : Option VerifiedCC.C.AbiVal}
    {mf : VerifiedCC.C.Mem} {tr : List VerifiedCC.C.Event}
    (h : ∀ vs xs, e.args = vs.map AbiVal.toC → LeanTy.ReprArgs .empty sig.args xs vs → LeanTy.DomArgs sig.args xs →
      ∃ v, sig.res.repr .empty (LeanTy.Fn.apply f xs) v ∧ r = some v.toC) :
    (of sig f).toCSpec.post e r mf tr := by
  intro vs hargs ⟨xs, hr, hd⟩
  obtain ⟨v, hv, rfl⟩ := h vs xs hargs hr hd
  refine ⟨some v, rfl, fun xs' hr' _ => ⟨v, rfl, ?_⟩⟩
  -- The milestone-1 representations are functions of the ABI value, so
  -- `xs'` is `xs`.
  suffices hx : xs' = xs by rw [hx]; exact hv
  exact reprArgs_unique hr' hr
where
  /-- Two tuples represented by the same ABI values are equal: each
  milestone-1 representation is injective. -/
  reprArgs_unique : {ts : List LeanTy} → {xs ys : LeanTy.Vals ts} → {vs : List AbiVal} →
      LeanTy.ReprArgs .empty ts xs vs → LeanTy.ReprArgs .empty ts ys vs → xs = ys
    | [], _, _, [], _, _ => rfl
    | t :: _, xs, ys, _ :: _, ⟨hx, hxs⟩, ⟨hy, hys⟩ => by
      have h1 : xs.1 = ys.1 := repr_injective t hx hy
      have h2 := reprArgs_unique hxs hys
      cases xs; cases ys; simp only at h1 h2; rw [h1, h2]
  /-- Each milestone-1 representation is injective. -/
  repr_injective : (t : LeanTy) → {x y : t.type} → {v : AbiVal} → t.repr .empty x v → t.repr .empty y v → x = y
    | .uint8, _, _, _, hx, hy => by
      simp only [LeanTy.repr, LeanRepr.repr] at hx hy; rw [hx] at hy; exact AbiVal.u8.inj hy
    | .uint16, _, _, _, hx, hy => by
      simp only [LeanTy.repr, LeanRepr.repr] at hx hy; rw [hx] at hy; exact AbiVal.u16.inj hy
    | .uint32, _, _, _, hx, hy => by
      simp only [LeanTy.repr, LeanRepr.repr] at hx hy; rw [hx] at hy; exact AbiVal.u32.inj hy
    | .uint64, _, _, _, hx, hy => by
      simp only [LeanTy.repr, LeanRepr.repr] at hx hy; rw [hx] at hy; exact AbiVal.u64.inj hy
    | .usize, _, _, _, hx, hy => by
      simp only [LeanTy.repr, LeanRepr.repr] at hx hy; rw [hx] at hy
      have h := congrArg UInt64.toNat (AbiVal.u64.inj hy)
      simp at h
      exact USize.toNat_inj.mp h
    | .bool, x, y, _, hx, hy => by
      simp only [LeanTy.repr, LeanRepr.repr] at hx hy; rw [hx] at hy
      cases x <;> cases y <;> simp_all
    | .float, _, _, _, ⟨b, hb, hv⟩, ⟨b', hb', hv'⟩ => by
      rw [hv] at hv'; cases hv'; exact hb.symm.trans hb'

/-! ### Coverage -/

/-- **Coverage** (PLAN.md, *`LeanFnSpec.of f`*): every entry whose
arguments represent Lean values meets the precondition of `of`, for a
signature of full domain (`LeanSig.FullDom`; every milestone-1 signature
has it, `LeanSig.fullDom`). So `LeanCImplements` of `of sig f` covers
every call a Lean caller makes. -/
theorem of_covers {sig : LeanSig} (f : sig.Fn) (hfull : sig.FullDom) (xs : LeanTy.Vals sig.args)
    (vs : List AbiVal) (hr : LeanTy.ReprArgs .empty sig.args xs vs) (e : VerifiedCC.C.CallEntry)
    (he : e.args = vs.map AbiVal.toC) : (of sig f).toCSpec.pre e :=
  of_pre.mpr ⟨vs, xs, he, hr, hfull xs⟩

/-- The ABI values of the C type of `t`: the lvcc values a caller can
pass for it (`Bool`: any `uint8_t`). -/
def AbiShape : LeanTy → VerifiedCC.C.AbiVal → Prop
  | .uint8, a => ∃ w, a = .mk 8 w
  | .uint16, a => ∃ w, a = .mk 16 w
  | .uint32, a => ∃ w, a = .mk 32 w
  | .uint64, a | .usize, a => ∃ w, a = .mk 64 w
  | .bool, a => ∃ w, a = .mk 8 w
  | .float, a => ∃ w, a = .sse 64 w

/-- Every value of the C type of `t` represents some Lean value, except
for `Bool`, whose `uint8_t` values other than 0 and 1 represent nothing
(PLAN.md, milestone 1: such types check their representation in the
gate), and `USize`: Lean's logic leaves `System.Platform.numBits` open
(32 or 64), so only the words below `2 ^ numBits` provably represent a
`USize`, though on the 64-bit target that is every word. Every `double`
bit pattern, every NaN included, is a `Float`. -/
theorem abiShape_repr {t : LeanTy} (ht : t ≠ .bool ∧ t ≠ .usize) {a : VerifiedCC.C.AbiVal} (h : AbiShape t a) :
    ∃ x v, t.repr .empty x v ∧ a = v.toC := by
  cases t with
  | uint8 => obtain ⟨w, rfl⟩ := h; exact ⟨UInt8.ofBitVec w, _, rfl, rfl⟩
  | uint16 => obtain ⟨w, rfl⟩ := h; exact ⟨UInt16.ofBitVec w, _, rfl, rfl⟩
  | uint32 => obtain ⟨w, rfl⟩ := h; exact ⟨UInt32.ofBitVec w, _, rfl, rfl⟩
  | uint64 => obtain ⟨w, rfl⟩ := h; exact ⟨UInt64.ofBitVec w, _, rfl, rfl⟩
  | usize => exact absurd rfl ht.2
  | bool => exact absurd rfl ht.1
  | float => obtain ⟨w, rfl⟩ := h; exact ⟨Float.ofBits (UInt64.ofBitVec w), _, ⟨_, rfl, rfl⟩, rfl⟩

end LeanFnSpec

/-! ## The environment -/

/-- **The fallback contract**: the contract of every function the units
call. It forbids every callback (a `callIn` response during the call), and
is otherwise `Contract.any`. The compiler's own default, `Contract.any`,
allows callbacks, so `LeanEnv` uses this one instead (PLAN.md,
*Callbacks*). Milestone 1 registers no runtime contracts. -/
def noCallback : VerifiedCC.C.Contract where
  allowed _ _ _ _ e := match e with
    | .callIn .. => False
    | _ => True

set_option linter.unusedVariables false in
/-- **The environment of a Lean caller** (PLAN.md, *`LeanEnv`*), at
milestone 1: no runtime contracts, every external function under the
`noCallback` fallback, `asm` blocks under lvcc's default (the binder
rejects blocks that may touch memory unless their contract admits no
callback, PLAN.md, *Callbacks*), the image area `area`, and a top-level
caller that may call in anywhere (`True`, until lvcc #237: module
documentation, deviation 3). `admitted`, the admitted symbols and their
specs, is not read yet. -/
def LeanEnv (area : Nat → Prop) (admitted : List (String × LeanFnSpec)) : VerifiedCC.C.EnvSpec where
  contract _ := noCallback
  imageArea := area
  topLevel _ _ := True

/-! ## The units -/

/-- **The interim system-header classification** (module documentation,
deviation 2; until lvcc #731): the logical paths the record shows found
by an angle-bracket inclusion (`#include <…>`, `#include_next <…>`,
`#import <…>`), other than the primary file. Existence and resource
queries (`__has_include`, `#embed`) are no inclusion.

Its error is lenient in one direction only: a user header that a unit
includes with `<…>` through a user search root is taken as a system
header, so intake prunes its unused internal-linkage definitions instead
of rejecting them. A system header reached only by `"…"` is taken as a
user one, which can only add rejections. -/
def systemFiles (r : Pinned.Record) : List String :=
  r.events.toList.filterMap fun
    | .query (.find op _ false _ _ (some f)) =>
      if (op == "#include" || op == "#include_next" || op == "#import") && f != r.main then some f else none
    | _ => none

/-- The slice intake of a frozen unit: the post-intake program and the
rejections (`Slice.intake`, with `systemFiles`). -/
def intake (u : Embed.Included) : Ast.Program × Array VerifiedCC.Frontend.Slice.Rejection :=
  VerifiedCC.Frontend.Slice.intake (fun f => (systemFiles u.record).contains f) u.elaborated.program

/-- The first exit's compilation options of a unit. `srcOf` reads only
the profile. -/
def unitOpts (u : Embed.Included) : VerifiedCC.Compile.Opts :=
  { unitTag := u.record.main, profile := VerifiedCC.C.Profile.base, codeModel := .nonPic }

/-- The source link of the post-intake units, as the lvcc statements take
it (`VerifiedCC.Main.srcOf` at `Target.x86_64_linux`). -/
def linkOf (units : List Embed.Included) : VerifiedCC.C.Linked :=
  VerifiedCC.Main.srcOf Target.x86_64_linux (units.map fun u => (unitOpts u, (intake u).1))

set_option linter.unusedVariables false in
/-- **The admissible image areas** of the units: at milestone 1, every
area (module documentation, deviation 4). -/
def AreaAdmissible (units : List Embed.Included) (area : Nat → Prop) : Prop := True

/-- `sym` has exactly one definition in the link (lvcc's `SymAddr` asks
it of every call it covers). -/
def Defined (L : VerifiedCC.C.Linked) (sym : String) : Prop :=
  ∃ u d body, L.funDefs ⟨none, sym⟩ = [(u, d, body)]

/-! ## The statement -/

/-- **The units implement `spec` at `sym`, for a Lean caller.**
- every unit's slice intake rejects nothing (`intake`; PLAN.md's
  `FrozenUnits.intake`: a successful intake, not a pruned unit returned
  with rejections);
- `sym` has exactly one definition in the post-intake link;
- every unit's frozen program (before intake) is well typed, as the
  frontend's kernel-checkable checker proves it (`Check.WellTyped` at the
  first exit's target; PLAN.md's `FrozenUnits.typed`, required at both
  levels: an accepted AST need not describe valid C);
- for every admissible image area, the post-intake link implements
  `spec.toCSpec` at the external symbol `sym`, in `LeanEnv area [(sym,
  spec)]` (`C.CImplements`, under `Mem.EnvClosed`).

Exactly three explicit arguments and no implicit ones: `units` at index
0, `sym` (a string literal in bindings) at index 1, `spec` at index 2. -/
def LeanCImplements (units : List Embed.Included) (sym : String) (spec : LeanFnSpec) : Prop :=
  (∀ u ∈ units, (intake u).2 = #[]) ∧ Defined (linkOf units) sym ∧
    (∀ u ∈ units, Check.WellTyped Target.x86_64_linux u.elaborated.program) ∧
    ∀ area, AreaAdmissible units area →
      VerifiedCC.C.CImplements (linkOf units) (LeanEnv area [(sym, spec)]) ⟨none, sym⟩ spec.toCSpec

/-- **`LeanCImplements`, relative to an invariant `Inv`**: the same,
with `C.CImplementsFrom` under `Mem.EnvClosed ∧ Inv` for `C.CImplements`
(under `Mem.EnvClosed`): the call is covered from entries whose memory
after the call's operations also satisfies `Inv`, and it re-establishes
`Inv`. For a body that declares locals at lvcc 00d3b2ff, `Inv` must
give the locals room (`LffiBridge/BridgeInv.lean`). -/
def LeanCImplementsFrom (Inv : VerifiedCC.C.Mem → Prop) (units : List Embed.Included) (sym : String)
    (spec : LeanFnSpec) : Prop :=
  (∀ u ∈ units, (intake u).2 = #[]) ∧ Defined (linkOf units) sym ∧
    (∀ u ∈ units, Check.WellTyped Target.x86_64_linux u.elaborated.program) ∧
    ∀ area, AreaAdmissible units area →
      VerifiedCC.C.CImplementsFrom (linkOf units) (LeanEnv area [(sym, spec)]) (fun m => m.EnvClosed ∧ Inv m)
        ⟨none, sym⟩ spec.toCSpec

/-- Every milestone-1 type can be stated, `Float` included (which `c_exec`
cannot prove yet): `f` elaborates against `sig.Fn`. -/
example : Prop :=
  LeanCImplements [] "f" (LeanFnSpec.of ⟨[.uint8, .uint16, .uint32, .uint64, .usize, .bool, .float], .float⟩
    (fun (_ : UInt8) (_ : UInt16) (_ : UInt32) (_ : UInt64) (_ : USize) (_ : Bool) (x : Float) => x + 1))

end LeanFFI
