/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.ApplyI

/-!
# Other threads' steps inside an application's phases (milestone 5, A3d-3b)

A3d-3a's `ApplyAuxI` admits other threads' steps at four boundaries of
each round of `lean_apply_n` and inside its codes, and runs each runtime
phase as an uninterrupted batch (`ApplyPhaseB`). Here each phase is the
runtime's own sequence of atomic operations (`ApplyPrim`: a count's
increment or drop, an exclusive free, `apply_oversat`'s retirement and
its free, and `fix_args`'s allocator grant, the stores into its pending
block, one per C statement, and adoption), in the runtime's order
(`ApplyPhaseProg`), with
other threads' steps between any two of them (`ApplyPhaseS`, its log
`ApplyPhaseLog`). The application is A3d-3a's `ApplyAuxI` and `ApplyI`
with `ApplyPhaseS` as the phase relation, unchanged: this file adds the
phase relation and the run-level side for it, and edits no A3d-3a
definition.

Each operation stays one atomic step: another thread's step inside one
(inside a deletion cascade, or between a shared count's check and its
update) is OPSPLIT's, as for a code's operations (`IRun`). The run-level
side walks each phase operation by operation: the other threads' steps
before each operation realized from the state the previous one leaves
(`ApplyPhaseEnv`, the walk going on only while each state it reaches
is one the application's run reaches, `ApplyReady`), each operation's domain asked at the state it
actually starts from (`ApplyPrimDom`, through `ApplyPhaseDom`), and the
state after it named by the operation alone (`ApplyPrimPost`), relative
to the state it starts from, not to the phase's entry.
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile} {Ψ : RetPolicy}

/-! ## The phases as the runtime's operations -/

/-- **The call's own atomic operations an application's phases are made
of** (trusted: docs/TRUST.md), each one step of the existing granularity:
- `dec w`: `lean_dec_ref(w)` of an object (`Prim.decRef`, its deletion
  included);
- `inc w`: `lean_inc_ref(w)` of an object (`Prim.incRefN` of 1);
- `free f`: `lean_free_object(f)`, an exclusive closure's release;
- `retire f n`: `apply_oversat`'s exclusive closure `f`, of extent `n`,
  turned into a pending block the call holds (`AllocStep.retire`);
- `freeRetired f n rd₀`: that block freed after the call, its bytes
  those it was retired with (`rd₀`);
- `alloc r n`: `lean_alloc_object`'s grant of `n` bytes at `r`, a
  pending block (`AllocStep.alloc`), with `m_cs_sz` zeroed;
- `store r n p bs`: one C store into the pending block `(r, n)`, the
  bytes `bs` at `p` (`AllocStep.init`);
- `adopt r o`: that block published as the object `o`
  (`AllocStep.adopt`). -/
inductive ApplyPrim where
  | dec (w : Nat)
  | inc (w : Nat)
  | free (f : Nat)
  | retire (f n : Nat)
  | freeRetired (f n : Nat) (rd₀ : ByteReader)
  | alloc (r n : Nat)
  | store (r n p : Nat) (bs : List UInt8)
  | adopt (r : Nat) (o : Obj)

/-- **An operation's view and bytes** (trusted: docs/TRUST.md), from
`s` to `t`, as the existing contracts state it: `DecRef`; `IncRefN` of
1; `FreeObject`; for a retirement, the block recorded with the object's
extent, the object gone and its block pending (`AllocView.retire`), the
bytes kept (`OverCall`'s exclusive arm); `FreeRetired`; for a grant, a
fresh block (`AllocView.FreshBlock`) within mimalloc's largest request
(`mallocMax`: a larger one fails), pending, its bytes any but `m_cs_sz`,
which `lean_alloc_object` sets to 0 (object.cpp:366-373, `AllocObject`)
(`AllocStep.alloc`); for a store, inside a pending block, its bytes
written (`writeBytes`) and no other; for an adoption, the pending block of the
object's extent at an address with no object, its bytes encoding the
object (`ObjAt`, `ZeroPadded`), published (`AllocView.publish`), the
bytes kept. No other runtime semantics: a step only names a
contract's piece. -/
def ApplyPrimI (A : AddrProfile) (E : RuntimeEnv A) : ApplyPrim → ApplySnap → ApplySnap → Prop
  | .dec w, s, t => DecRef w s.1 s.2 (.ok t)
  | .inc w, s, t => IncRefN w 1 s.1 s.2 (.ok t)
  | .free f, s, t => FreeObject f s.1 s.2 (.ok t)
  | .retire f n, s, t => (f, n) ∈ s.1.blocks ∧ (∃ o, s.1.heap f = some o ∧ n = o.extent) ∧
      t = (s.1.retire f n, s.2)
  | .freeRetired f n rd₀, s, t => FreeRetired f n rd₀ s.1 s.2 t.1 t.2
  | .alloc r n, s, t => s.1.FreshBlock E n r ∧ n ≤ mallocMax ∧
      t.1 = { s.1 with pending := (r, n) :: s.1.pending } ∧ WritesOnly s.2 t.2 r n ∧
      BytesAt t.2 (r + Layout.offCsSz) (leBytes 2 objectCsSz)
  | .store r n p bs, s, t => (r, n) ∈ s.1.pending ∧ r ≤ p ∧ p + bs.length ≤ r + n ∧
      t = (s.1, writeBytes s.2 p bs)
  | .adopt r o, s, t => (r, o.extent) ∈ s.1.pending ∧ s.1.heap r = none ∧ ObjAt A s.2 r o ∧
      ZeroPadded s.2 r o ∧ t = (s.1.publish r o, s.2)

/-- The operations of the release of the closure `f`, read as `o`
(trusted: docs/TRUST.md; `ReleaseClosure`, in the runtime's order): an
exclusive one (a single-threaded count of 1) freed; otherwise `lean_inc`
of each of its object captures in slot order, a capture twice in the
slots incremented twice, then `lean_dec_ref(f)`. -/
def ApplyReleaseProg (f : Nat) (o : Obj) : List ApplyPrim :=
  if o.1.rc = 1 then [.free f] else o.2.refs.map .inc ++ [.dec f]

/-- **`lean_alloc_closure`'s stores after its grant** (trusted:
docs/TRUST.md), into the block `(r, n)`, one per C statement in order
(lean.h:999-1008): `lean_set_st_header`'s `m_rc` (1), `m_tag` and
`m_other` (lean.h:834-842, its `m_cs_sz` store only without mimalloc,
`lean_alloc_object` having zeroed it), then `m_fun`, `m_arity` and
`m_num_fixed`; the padding after `m_num_fixed` is not stored. -/
def fixArgsHdrProg (r n fn ar k : Nat) : List ApplyPrim :=
  [.store r n (r + Layout.offRc) (rcBytes 1),
    .store r n (r + Layout.offTag) [UInt8.ofNat Layout.tagClosure],
    .store r n (r + Layout.offOther) [UInt8.ofNat 0],
    .store r n (r + Layout.offFun) (leBytes 8 fn),
    .store r n (r + Layout.offArity) (leBytes 2 ar),
    .store r n (r + Layout.offNumFixed) (leBytes 2 k)]

/-- **`fix_args`'s loops over its slots** (trusted: docs/TRUST.md), into
the block `(r, n)` from the slot `i`: each word's store (`*target =
*source`, `*target = *as`), followed, when `inc` (the shared branch's
first loop), by its `lean_inc` if it is an object (apply.cpp:19-31). -/
def fixArgsSlotsProg (r n : Nat) (inc : Bool) : Nat → List Nat → List ApplyPrim
  | _, [] => []
  | i, w :: ws => .store r n (r + Layout.closureObjsOff + 8 * i) (leBytes 8 w) ::
      ((if inc ∧ ¬ IsScalar w then [ApplyPrim.inc w] else []) ++ fixArgsSlotsProg r n inc (i + 1) ws)

/-- **`fix_args`'s operations** (trusted: docs/TRUST.md), of `f`, read as
a closure of `fn`, `ar` and `fixed`, exclusive or not (`excl`), applied
to `args`, the fresh closure at `r` (apply.cpp:13-37): the grant
(`lean_alloc_closure`'s `lean_alloc_object`) and its header's stores
(`fixArgsHdrProg`); each fixed argument's store, followed in the shared
branch by its `lean_inc`; `lean_dec_ref(f)`, or for an exclusive `f`
`lean_free_object(f)`; each new argument's store; and the closure
published (its adoption, the block now `fixArgsObj`'s object). -/
def fixArgsProg (f r : Nat) (excl : Bool) (fn ar : Nat) (fixed args : List Nat) : List ApplyPrim :=
  .alloc r (fixArgsObj fn ar (fixed ++ args)).extent ::
    (fixArgsHdrProg r (fixArgsObj fn ar (fixed ++ args)).extent fn ar (fixed.length + args.length) ++
      fixArgsSlotsProg r (fixArgsObj fn ar (fixed ++ args)).extent (!excl) 0 fixed ++
      [if excl then ApplyPrim.free f else ApplyPrim.dec f] ++
      fixArgsSlotsProg r (fixArgsObj fn ar (fixed ++ args)).extent false fixed.length args ++
      [.adopt r (fixArgsObj fn ar (fixed ++ args))])

/-- **A phase's operations in the runtime's order** (trusted:
docs/TRUST.md), its branches decided from the view at the phase's start
(`s`) or, for an over-application, from the header recorded at its
dispatch (`m.hdr`, the view at the same start: `ApplyAuxI.over`); `none`
when the closure the phase reads is not there:
- the scalar arm: `lean_dec` of each argument in order, nothing for a
  tagged scalar;
- the saturated arm: the release of `f` (`ApplyReleaseProg`);
- `fix_args` returning `r`: `fixArgsProg`, one operation per C
  statement in the runtime's order; its abort (`underAbort`) is the
  grant's failure, no operation;
- `OverCall`: through `lean_apply_m` the release of `f`; through
  `apply_oversat` an exclusive `f` retired (its block of `m.n` bytes),
  a shared one's object captures incremented in slot order;
- `OverReturn`: nothing through `lean_apply_m`, through
  `apply_oversat` the retired block freed (from `m.bytes`) or a shared
  `f` dropped.
The runtime reads `f`'s count again inside a phase (`fix_args` after
its grant, `apply_exact`'s large-arity fallback); the decision is the
same at each read (`ApplyPhaseProg.decision_stable`, `ApplySRun.lean`),
so it is made once, here. -/
def ApplyPhaseProg : ApplyPhaseOp → ApplySnap → Option (List ApplyPrim)
  | .scalar args, _ => some ((args.filter fun w => ¬ IsScalar w).map .dec)
  | .exact f, s => match s.1.heap f with
    | some (hdr, .closure fn ar fixed) => some (ApplyReleaseProg f (hdr, .closure fn ar fixed))
    | _ => none
  | .under f args r, s => match s.1.heap f with
    | some (hdr, .closure fn ar fixed) =>
      some (fixArgsProg f r (decide (hdr.rc = 1)) fn ar fixed args)
    | _ => none
  | .underAbort _ _, _ => some []
  | .over f d m, _ =>
    if m.rf then some (ApplyReleaseProg f (m.hdr, .closure d.fn d.ar d.fixed))
    else if m.hdr.rc = 1 then some [.retire f m.n]
    else some ((ObjBody.closure d.fn d.ar d.fixed).refs.map .inc)
  | .cleanup f m, _ =>
    some (if m.rf then [] else if m.hdr.rc = 1 then [.freeRetired f m.n m.bytes] else [.dec f])

/-- **A phase's log** (trusted: docs/TRUST.md): for each of its
operations, in order, the other threads' steps before it (`ApplyGap`)
and the view and bytes after it. -/
abbrev ApplyPhaseLog := List (ApplyGap × ApplySnap)

/-- **Operations among other threads' steps** (trusted: docs/TRUST.md):
from `s`, each operation runs at the view and bytes the other threads'
steps before it leave (`ApplyGap.endAt`), its logged view and bytes its
outcome (`ApplyPrimI`), to `u`. -/
inductive ApplyStepsI (A : AddrProfile) (E : RuntimeEnv A) :
    List ApplyPrim → ApplySnap → ApplyPhaseLog → ApplySnap → Prop
  | nil (s : ApplySnap) : ApplyStepsI A E [] s [] s
  | cons {p : ApplyPrim} {ps : List ApplyPrim} {s t u : ApplySnap} {g : ApplyGap}
      {log : ApplyPhaseLog} :
      ApplyPrimI A E p (g.endAt s) t → ApplyStepsI A E ps t log u →
      ApplyStepsI A E (p :: ps) s ((g, t) :: log) u

/-- **The runtime's phases as their operations among other threads'
steps** (trusted: docs/TRUST.md), A3d-3a's `ApplyPhaseRel` with the log
`ApplyPhaseLog`: a phase's operations (`ApplyPhaseProg`, from its start
`s`) run in order with other threads' steps between them
(`ApplyStepsI`), none before the first (the steps before a phase are
its boundary's, `ApplyBlock.before`) and none after the last (the next
boundary's); a phase of no operation is its start, with an empty log.
`OverCall`'s saved bytes (`m.bytes`, which `OverReturn` frees from) are
its actual end's. `fix_args`'s abort is its grant's failure: no
operation and no log. -/
def ApplyPhaseS (A : AddrProfile) (E : RuntimeEnv A) : ApplyPhaseRel ApplyPhaseLog :=
  fun op s log out => match op with
  | .underAbort _ _ => out = .abort ∧ log = []
  | _ => ∃ ps t, ApplyPhaseProg op s = some ps ∧ out = .ok t ∧ (∀ e ∈ log.head?, e.1 = []) ∧
      ApplyStepsI A E ps s log t ∧ ∀ f d m, op = .over f d m → m.bytes = t.2

/-! ## Realizing a phase's operations as a run -/

/-- Which other threads' steps an application admits inside its phases
(trusted: docs/TRUST.md): before the phase `op`'s operation `k`,
counted from 0 (`k ≥ 1`: none before the first) (`fun _ _ es => es = []`:
none, the batch phases), as the walks read it through
`ApplyPhaseOp.policyView`. -/
abbrev ApplyStepPolicy := ApplyPhaseOp → Nat → ApplyGap → Prop

/-- **A phase as an inner policy sees it** (trusted: docs/TRUST.md): the
phase with `OverCall`'s saved record reduced to its decisions (`rf`, the
header): its bytes, the phase's own output at its actual end
(`ApplyPhaseS`), and its size, which only the exclusive arm's
retirement reads, erased, so that which steps are admitted inside a
phase depends on neither a record the walk only guesses (`ApplyDomS`
asks an over-application's walk for every saved record, the bytes
checked against the actual end only there) nor a field the execution
leaves free. -/
def ApplyPhaseOp.policyView : ApplyPhaseOp → ApplyPhaseOp
  | .over f d m => .over f d ⟨m.rf, m.hdr, 0, fun _ => none⟩
  | op => op

/-- **The state after an operation** (trusted: docs/TRUST.md), from the
caller's state `e` it runs at, to `u`, its view and bytes `t`: the
call's references, the threads' together (`held`), the ledger, the
token lists and the call's tokens changed as the operation's own step
changes them, and nothing else (the deletion list, deletions in
progress, markings, operations in flight and the caller's tokens
kept):
- a drop spends the call's reference, its ledger gaining its skips
  (`DropSkips`, on the heap it runs on);
- an increment gains one, its ledger its skips (`incEachList`);
- an exclusive free and a retirement trade the call's reference for the
  object's references, a retirement's block the call's new raw token;
- the retired block's free spends its token;
- a grant's block is the call's new raw token, the stores keep the
  tokens, and an adoption spends the block's token, the object's
  references moving into it, the call holding the one to it.
A token-list change re-forms the call's tokens as `OwnStepM.alloc`
asks: what was the call's or no one's, among the new lists. -/
def ApplyPrimPost : ApplyPrim → RunState → ApplySnap → RunState → Prop
  | .dec w, e, t, u => ∃ L₂, DropSkips e.g.V.heap t.1.heap w L₂ ∧
      u = ⟨⟨t.1, t.2, fun q => e.g.held q - single w q, e.g.L ++ L₂, e.g.D, e.g.dels, e.g.raw,
        e.g.resv, e.g.marks, e.g.pend⟩, fun q => e.mine q - single w q, e.mineTok, e.hfTok, e.callWin⟩
  | .inc w, e, t, u =>
      u = ⟨⟨t.1, t.2, fun q => e.g.held q + single w q, e.g.L ++ incEachList e.g.V.heap [w], e.g.D,
        e.g.dels, e.g.raw, e.g.resv, e.g.marks, e.g.pend⟩, fun q => e.mine q + single w q, e.mineTok,
        e.hfTok, e.callWin⟩
  | .free f, e, t, u => ∃ o, e.g.V.heap f = some o ∧
      u = ⟨⟨t.1, t.2, fun q => e.g.held q + o.2.refs.count q - single f q, e.g.L, e.g.D, e.g.dels,
        e.g.raw, e.g.resv, e.g.marks, e.g.pend⟩, fun q => e.mine q + o.2.refs.count q - single f q,
        e.mineTok, e.hfTok, e.callWin⟩
  | .retire f n, e, t, u => ∃ o, e.g.V.heap f = some o ∧
      u = ⟨⟨t.1, t.2, fun q => e.g.held q + o.2.refs.count q - single f q, e.g.L, e.g.D, e.g.dels,
        (f, n) :: e.g.raw, e.g.resv, e.g.marks, e.g.pend⟩, fun q => e.mine q + o.2.refs.count q - single f q,
        fun b => (e.mineTok b ∨ b ∉ e.g.raw ++ e.g.resv) ∧ b ∈ (f, n) :: e.g.raw ++ e.g.resv, e.hfTok, e.callWin⟩
  | .freeRetired f n _, e, t, u =>
      u = ⟨⟨t.1, t.2, e.g.held, e.g.L, e.g.D, e.g.dels, e.g.raw.erase (f, n), e.g.resv.erase (f, n),
        e.g.marks, e.g.pend⟩, e.mine,
        fun b => (e.mineTok b ∨ b ∉ e.g.raw ++ e.g.resv) ∧
          b ∈ e.g.raw.erase (f, n) ++ e.g.resv.erase (f, n), e.hfTok, e.callWin⟩
  | .alloc r n, e, t, u =>
      u = ⟨⟨t.1, t.2, e.g.held, e.g.L, e.g.D, e.g.dels, (r, n) :: e.g.raw, e.g.resv, e.g.marks,
        e.g.pend⟩, e.mine,
        fun b => (e.mineTok b ∨ b ∉ e.g.raw ++ e.g.resv) ∧ b ∈ (r, n) :: e.g.raw ++ e.g.resv, e.hfTok, e.callWin⟩
  | .store _ _ _ _, e, t, u =>
      u = ⟨{ e.g with V := t.1, rd := t.2 }, e.mine,
        fun b => (e.mineTok b ∨ b ∉ e.g.raw ++ e.g.resv) ∧ b ∈ e.g.raw ++ e.g.resv, e.hfTok, e.callWin⟩
  | .adopt r o, e, t, u =>
      u = ⟨⟨t.1, t.2, fun q => e.g.held q + single r q - o.2.refs.count q, e.g.L, e.g.D, e.g.dels,
        e.g.raw.erase (r, o.extent), e.g.resv, e.g.marks, e.g.pend⟩,
        fun q => e.mine q + single r q - o.2.refs.count q,
        fun b => (e.mineTok b ∨ b ∉ e.g.raw ++ e.g.resv) ∧ b ∈ e.g.raw.erase (r, o.extent) ++ e.g.resv,
        e.hfTok, e.callWin⟩

/-- **An operation's domain** (trusted: docs/TRUST.md), what it asks
that neither the discipline nor the layout gives, at the caller's state
`e` it actually starts from (after the other threads' steps before it),
given its outcome `t`, for the protected set `Q₀`:
- a drop: `DropDom` there (what it can exhaust allocator-backed,
  packable unless it is the dropped object, not a task; no
  single-threaded protected object touched);
- an increment: a protected object's count at most 0 there (not
  single-threaded, which the increment would change);
- an exclusive free: every ledger entry about `f` a `stale` one,
  `f` allocator-backed, not protected;
- a retirement: every ledger entry about `f` a `stale` one, not
  protected;
- the grant, the retired block's free, the stores and the adoption:
  nothing (that the grant's base is packable is asked of `fix_args`
  as a whole, on its success: `ApplyDomS`).
That the operation's own preconditions hold (the call holds what it
drops, a closure it holds reaches what it increments, the decision's
count) is derived from the walk, not asked. -/
def ApplyPrimDom (Q₀ : Nat → Prop) : ApplyPrim → RunState → ApplySnap → Prop
  | .dec w, e, _ => DropDom Q₀ e.g w
  | .inc w, e, _ => Q₀ w → ∀ o, e.g.V.heap w = some o → o.1.rc ≤ 0
  | .free f, e, _ => ∀ o, e.g.V.heap f = some o → StaleOnly e.g.L f ∧ AllocBacked e.g.V f o ∧ ¬ Q₀ f
  | .retire f _, e, _ => StaleOnly e.g.L f ∧ ¬ Q₀ f
  | .freeRetired _ _ _, _, _ => True
  | .alloc _ _, _, _ => True
  | .store _ _ _ _, _, _ => True
  | .adopt _ _, _, _ => True

/-- **A phase's operations realized** (trusted: docs/TRUST.md), from the
caller's state `u` at the phase's start, along its log: the other
threads' steps before each operation but the first admitted
(`Bi op.policyView k`) and realized as a run (`ApplyGapTrace`) from the state the
previous operation leaves, and each operation's end named by
`ApplyPrimPost` from the state it runs at, each asked only at a state
the application's run reaches (`ApplyReady`); `K` at the last
operation's end. A log of another length than the operations' is
`False` where the walk reaches the mismatch (past a state that is not
ready nothing more is asked; `ApplyPhaseS` asks the lengths match
regardless). At a write permission `Pw` (SC-2): the other threads' steps and
the discipline at `Pw`; `ApplyPhaseEnv` is the instance at `Pw = ⊥`. -/
def ApplyPhaseEnvP (A : AddrProfile) (Ψ : RetPolicy) (Q Pw : Nat → Prop) (hf : Nat → Nat)
    (Bi : ApplyStepPolicy) (op : ApplyPhaseOp) :
    Nat → List ApplyPrim → ApplyPhaseLog → RunState → (RunState → Prop) → Prop
  | _, [], [], u, K => K u
  | k, p :: ps, (g, t) :: log, u, K =>
    (if k = 0 then g = [] ∧ (ApplyReadyP A Q Pw hf u → ∀ u', ApplyPrimPost p u t u' → ApplyReadyP A Q Pw hf u' →
        ApplyPhaseEnvP A Ψ Q Pw hf Bi op (k + 1) ps log u' K)
      else Bi op.policyView k g ∧ ∃ e, ApplyGapTraceP A Ψ Q Pw hf u g e ∧ (ApplyReadyP A Q Pw hf e →
        ∀ u', ApplyPrimPost p e t u' → ApplyReadyP A Q Pw hf u' →
          ApplyPhaseEnvP A Ψ Q Pw hf Bi op (k + 1) ps log u' K))
  | _, _, _, _, _ => False

/-- `ApplyPhaseEnvP` with no slot of an object of `Q` written by the other
threads (`Pw = ⊥`). -/
abbrev ApplyPhaseEnv (A : AddrProfile) (Ψ : RetPolicy) (Q : Nat → Prop) (hf : Nat → Nat)
    (Bi : ApplyStepPolicy) (op : ApplyPhaseOp) :
    Nat → List ApplyPrim → ApplyPhaseLog → RunState → (RunState → Prop) → Prop :=
  ApplyPhaseEnvP A Ψ Q (fun _ => False) hf Bi op

/-- **A phase's domain** (trusted: docs/TRUST.md), from the caller's
state `u` at the phase's start: each operation's domain
(`ApplyPrimDom`) at every state it can start from, after every admitted
realization of the other threads' steps before it (none before the
first), for each of its outcomes there, and the rest from each state
it can leave; `K` at every end, a phase of no operation's at its start.
Each asked only at a state the application's run reaches
(`ApplyReady`). At a write permission `Pw` (SC-2): the other threads'
steps and the discipline at `Pw`; `ApplyPhaseDom` is the instance at
`Pw = ⊥`. -/
def ApplyPhaseDomP (A : AddrProfile) (Ψ : RetPolicy) (Q₀ Q Pw : Nat → Prop) (hf : Nat → Nat)
    (E : RuntimeEnv A) (Bi : ApplyStepPolicy) (op : ApplyPhaseOp) :
    Nat → List ApplyPrim → RunState → (RunState → Prop) → Prop
  | _, [], u, K => ApplyReadyP A Q Pw hf u → K u
  | k, p :: ps, u, K =>
    ∀ g e, (if k = 0 then g = [] else Bi op.policyView k g) → ApplyGapTraceP A Ψ Q Pw hf u g e →
      ApplyReadyP A Q Pw hf e →
      ∀ t, ApplyPrimI A E p (e.g.V, e.g.rd) t → ApplyPrimDom Q₀ p e t ∧
        ∀ u', ApplyPrimPost p e t u' → ApplyReadyP A Q Pw hf u' →
          ApplyPhaseDomP A Ψ Q₀ Q Pw hf E Bi op (k + 1) ps u' K

/-- `ApplyPhaseDomP` with no slot of an object of `Q` written by the other
threads (`Pw = ⊥`). -/
abbrev ApplyPhaseDom (A : AddrProfile) (Ψ : RetPolicy) (Q₀ Q : Nat → Prop) (hf : Nat → Nat)
    (E : RuntimeEnv A) (Bi : ApplyStepPolicy) (op : ApplyPhaseOp) :
    Nat → List ApplyPrim → RunState → (RunState → Prop) → Prop :=
  ApplyPhaseDomP A Ψ Q₀ Q (fun _ => False) hf E Bi op

/-- **The other threads' steps a transcript names, realized, inside the
phases too** (trusted: docs/TRUST.md): A3d-3a's `ApplyEnvSteps` for
`ApplyPhaseS`'s transcripts, each phase walked operation by operation
(`ApplyPhaseEnv`, the inner steps those `Bi` admits) from the state the
boundary before it leaves, the next boundary from the phase's actual
end; `OverReturn`, which has at most one operation and no inner step,
named by `OverExit` as in A3d-3a; for `fix_args`, that the policy admits
each of its inner steps, asked of the transcript itself (not only at the
states the walk reaches), where `ApplyDomS` asks the grant's packable
base. Each phase is walked where the call holds `f` and the arguments
at its dispatch, as `ApplyDomS` asks its arms (A3d-3a's `ApplyEnvSteps`
asks its scalar and `fix_args` continuations only at `ApplyEnd`).
`False` at the three abort constructors. At a write permission `Pw`
(SC-2): the other threads' steps, the discipline and the code's lift at
`Pw`; `ApplyEnvStepsS` is the instance at `Pw = ⊥`. -/
def ApplyEnvStepsSP (A : AddrProfile) (Ψ : RetPolicy) (Q₀ Q Pw : Nat → Prop) (hf : Nat → Nat)
    (B : ApplyBoundaryPolicy) (Bi : ApplyStepPolicy) :
    RunState → Nat → List Nat → ApplyObsI ApplyPhaseLog → Prop
  | σ, f, args, .scalar b after => ApplyGapTakeP A Ψ Q Pw hf B .dispatch b.before σ fun s =>
      ApplyReadyP A Q Pw hf s → (∀ q, argRefs (f :: args) q ≤ s.mine q) →
        ∀ ps, ApplyPhaseProg (.scalar args) (s.g.V, s.g.rd) = some ps →
        ApplyPhaseEnvP A Ψ Q Pw hf Bi (.scalar args) 0 ps b.log s fun u =>
          ApplyGapTakeP A Ψ Q Pw hf B .finish after u fun _ => True
  | σ, f, args, .under b r after => ApplyGapTakeP A Ψ Q Pw hf B .dispatch b.before σ fun s =>
      (∀ i (hi : i < b.log.length), 0 < i → Bi (.under f args r) i b.log[i].1) ∧
      (ApplyReadyP A Q Pw hf s → (∀ q, argRefs (f :: args) q ≤ s.mine q) →
        ∀ ps, ApplyPhaseProg (.under f args r) (s.g.V, s.g.rd) = some ps →
        ApplyPhaseEnvP A Ψ Q Pw hf Bi (.under f args r) 0 ps b.log s fun u =>
          ApplyGapTakeP A Ψ Q Pw hf B .finish after u fun _ => True)
  | σ, f, args, .exact b d enter io _ _ after => ApplyGapTakeP A Ψ Q Pw hf B .dispatch b.before σ fun s =>
      ApplyReadyP A Q Pw hf s → (∀ q, argRefs (f :: args) q ≤ s.mine q) →
        ∀ ps, ApplyPhaseProg (.exact f) (s.g.V, s.g.rd) = some ps →
        ApplyPhaseEnvP A Ψ Q Pw hf Bi (.exact f) 0 ps b.log s fun u =>
          ApplyGapTakeP A Ψ Q Pw hf B .enter enter u fun e => ApplyReadyP A Q Pw hf e →
            ApplyCodePathP A Ψ Q₀ Q Pw hf e (d.fixed ++ args) io fun w => ApplyReadyP A Q Pw hf w →
              ApplyGapTakeP A Ψ Q Pw hf B .finish after w fun _ => True
  | σ, f, args, .over b d m enter io g _ c rest =>
      ApplyGapTakeP A Ψ Q Pw hf B .dispatch b.before σ fun s =>
      ApplyReadyP A Q Pw hf s → (∀ q, argRefs (f :: args) q ≤ s.mine q) →
        ∀ ps, ApplyPhaseProg (.over f d m) (s.g.V, s.g.rd) = some ps →
        ApplyPhaseEnvP A Ψ Q Pw hf Bi (.over f d m) 0 ps b.log s fun u =>
          ApplyGapTakeP A Ψ Q Pw hf B .enter enter u fun e => ApplyReadyP A Q Pw hf e →
            ApplyCodePathP A Ψ Q₀ Q Pw hf e (d.fixed ++ args.take (d.ar - d.fixed.length)) io fun w =>
              ApplyReadyP A Q Pw hf w →
              ApplyGapTakeP A Ψ Q Pw hf B .cleanup c.before w fun x => ApplyReadyP A Q Pw hf x →
                ∀ u₃, OverExit m.rf f m.hdr m.n x c.stop.1 c.stop.2 u₃ →
                  ApplyEnvStepsSP A Ψ Q₀ Q Pw hf B Bi u₃ g (args.drop (d.ar - d.fixed.length)) rest
  | _, _, _, .underAbort _ _ => False
  | _, _, _, .exactAbort _ _ _ _ => False
  | _, _, _, .overAbort _ _ _ _ _ => False

/-- `ApplyEnvStepsSP` with no slot of an object of `Q` written by the other
threads (`Pw = ⊥`). -/
abbrev ApplyEnvStepsS (A : AddrProfile) (Ψ : RetPolicy) (Q₀ Q : Nat → Prop) (hf : Nat → Nat)
    (B : ApplyBoundaryPolicy) (Bi : ApplyStepPolicy) :
    RunState → Nat → List Nat → ApplyObsI ApplyPhaseLog → Prop :=
  ApplyEnvStepsSP A Ψ Q₀ Q (fun _ => False) hf B Bi

/-- **The domain of `lean_apply_n(f, args)` with other threads' steps
inside its phases** (trusted: docs/TRUST.md): A3d-3a's `ApplyDomI` with
each phase's domain asked operation by operation (`ApplyPhaseDom`, the
inner steps those `Bi` admits), at the state each operation actually
starts from, and what follows a phase at its actual end: the
continuation `P r u` after the steps before a round's return; a code's
contract among other threads (`ILiftsAt`) after the steps before its
entry; after the code, `ResumeDropOK` (for a shared closure through
`apply_oversat`) and the rest's domain at the state `OverReturn` leaves
(`OverExit`, `OverReturn` from the bytes at `OverCall`'s actual end), as
in A3d-3a. For an over-application through `apply_oversat` with a shared
closure, that a protected closure's count is at most 0 at its dispatch
(the drop after the call changes no single-threaded protected object),
as A3d-3a asks. For `fix_args`, that its grant's base is packable (the
deletion worklist's bound, which `AllocStep.alloc` asks), on a successful
`fix_args` from the dispatch, its inner steps those `Bi` admits and
realized along the walk from the dispatch (`ApplyPhaseEnvP`: the first
operation's gap empty, at any state; each later gap realized as a run of
other threads' steps (`ApplyGapTraceP`) from the state the previous
operation leaves, the walk going on past it and its operation only where
the trace's end and the operation's post-state are `ApplyReadyP`. So a
log with a gap no run takes, such as one taking the call's pending block
away and back, asks nothing where the walk reaches the gap at a ready
state; past a state that is not ready, such as one a free of an `f` the
discipline asks present (`Q f`) leaves, the later gaps go unchecked.
The policy's admission of each inner step, and `ApplyPhaseS` on the
whole log, are asked regardless): A3d-3a's `ApplyDomI`
asks it on `FixArgs`'s success. Its walk is asked at a packable base
alone: the call's own grant is `AllocStep.alloc`, which asks it, so
after a grant at another base no state is one the run reaches. Each arm is asked when the
call holds `f` and the arguments at its dispatch (`lean_apply_n` takes
them owned, as `ApplyAuxI.nestRun` asks of its start): A3d-3a's
`ApplyDomI` asks its scalar and `fix_args` continuations only at the end
`ApplyEnd` names, whose accounting needs them held. At a write
permission `Pw` (SC-2): the other threads' steps, the discipline and the
code's lift at `Pw`; `ApplyDomS` is the instance at `Pw = ⊥`. -/
def ApplyDomSP (A : AddrProfile) (Ψ : RetPolicy) (Q₀ Q Pw : Nat → Prop) (hf : Nat → Nat) (S : CodeSpecs)
    (E : RuntimeEnv A) (B : ApplyBoundaryPolicy) (Bi : ApplyStepPolicy) (P : Nat → RunState → Prop) :
    Nat → RunState → Nat → List Nat → Prop
  | 0, _, _, _ => True
  | fuel + 1, σ, f, args => ApplyGapCloseP A Ψ Q Pw hf B .dispatch σ fun s =>
    (∀ q, argRefs (f :: args) q ≤ s.mine q) →
    if IsScalar f then ∀ ps, ApplyPhaseProg (.scalar args) (s.g.V, s.g.rd) = some ps →
      ApplyPhaseDomP A Ψ Q₀ Q Pw hf E Bi (.scalar args) 0 ps s fun u => ApplyGapCloseP A Ψ Q Pw hf B .finish u (P f)
    else ∀ hdr fn ar fixed, s.g.V.heap f = some (hdr, .closure fn ar fixed) →
      match applyCase fixed.length ar args.length with
      | .under =>
        (∀ r log t, ApplyReadyP A Q Pw hf s → ApplyPhaseS A E (.under f args r) (s.g.V, s.g.rd) log (.ok t) →
          (∀ i (hi : i < log.length), 0 < i → Bi (.under f args r) i log[i].1) →
          (∀ ps, ApplyPhaseProg (.under f args r) (s.g.V, s.g.rd) = some ps →
            ApplyPhaseEnvP A Ψ Q Pw hf Bi (.under f args r) 0 ps log s fun _ => True) → Packable r) ∧
        ∀ r, Packable r → ∀ ps, ApplyPhaseProg (.under f args r) (s.g.V, s.g.rd) = some ps →
          ApplyPhaseDomP A Ψ Q₀ Q Pw hf E Bi (.under f args r) 0 ps s fun u =>
            ApplyGapCloseP A Ψ Q Pw hf B .finish u (P r)
      | .exact => ∀ ps, ApplyPhaseProg (.exact f) (s.g.V, s.g.rd) = some ps →
          ApplyPhaseDomP A Ψ Q₀ Q Pw hf E Bi (.exact f) 0 ps s fun s₁ =>
          ∀ spec, S fn = some spec →
          ApplyGapCloseP A Ψ Q Pw hf B .enter s₁ fun e =>
          ILiftsAtP A ((Q, hf) :: Ψ) Q₀ Q Pw (e.calleeHf hf (argRefs (fixed ++ args))) E
            (e.callee (argRefs (fixed ++ args))) spec (fixed ++ args) e.g.V e.g.rd fun g t =>
              ApplyGapCloseP A Ψ Q Pw hf B .finish (e.resume (argRefs (fixed ++ args)) t) (P g)
      | .over rf =>
        (rf = false → hdr.rc ≠ 1 → Q₀ f → hdr.rc ≤ 0) ∧
        ∀ m : ApplySaved, m.rf = rf → m.hdr = hdr → ∀ ps,
          ApplyPhaseProg (.over f ⟨fn, ar, fixed⟩ m) (s.g.V, s.g.rd) = some ps →
          ApplyPhaseDomP A Ψ Q₀ Q Pw hf E Bi (.over f ⟨fn, ar, fixed⟩ m) 0 ps s fun s₁ =>
          m.bytes = s₁.g.rd → ∀ spec, S fn = some spec →
          ApplyGapCloseP A Ψ Q Pw hf B .enter s₁ fun e =>
          ILiftsAtP A ((Q, hf) :: Ψ) Q₀ Q Pw (e.calleeHf hf (argRefs (fixed ++ args.take (ar - fixed.length)))) E
            (e.callee (argRefs (fixed ++ args.take (ar - fixed.length))))
            spec (fixed ++ args.take (ar - fixed.length)) e.g.V e.g.rd fun g t =>
              ApplyGapCloseP A Ψ Q Pw hf B .cleanup
                (e.resume (argRefs (fixed ++ args.take (ar - fixed.length))) t) fun w =>
                (rf = false → hdr.rc ≠ 1 → ResumeDropOK Q₀ w.g f) ∧
                ∀ V₃ rd₃, OverReturn rf f hdr m.n m.bytes w.g.V w.g.rd V₃ rd₃ →
                  ∀ σ₃, OverExit rf f hdr m.n w V₃ rd₃ σ₃ →
                    ApplyDomSP A Ψ Q₀ Q Pw hf S E B Bi P fuel σ₃ g (args.drop (ar - fixed.length))

/-- `ApplyDomSP` with no slot of an object of `Q` written by the other
threads (`Pw = ⊥`). -/
abbrev ApplyDomS (A : AddrProfile) (Ψ : RetPolicy) (Q₀ Q : Nat → Prop) (hf : Nat → Nat) (S : CodeSpecs)
    (E : RuntimeEnv A) (B : ApplyBoundaryPolicy) (Bi : ApplyStepPolicy) (P : Nat → RunState → Prop) :
    Nat → RunState → Nat → List Nat → Prop :=
  ApplyDomSP A Ψ Q₀ Q (fun _ => False) hf S E B Bi P

end LeanObjectModel
