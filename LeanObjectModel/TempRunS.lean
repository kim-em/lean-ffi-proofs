/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.BigTempSign
public import LeanObjectModel.DisciplineS

/-!
# A big-number call's temporaries over the split steps (OPSPLIT 3, part 3)

`TempRun` (`BigTempLive.lean`) labels a big-number call's temporary
references to an argument `a` in the whole-primitive model, where the
call's `lean_inc` of a shared count reads the current count. Here the
same labelled run over the split steps (`OwnStepS`, `OtherStepT`, the
trace a `GRunS.Seq` witness sequences), where the call's increment at a
multi-threaded count is its relaxed test (`lean_is_unstuck_mt`,
lean.h:686-688) and then, if it passed, its add (lean.h:733-739):
- `TempEv`, what a temporary step did (trusted, docs/TRUST.md): a retain
  that wrote or skipped (`inc`) or left an untracked count as it is
  (`noop`), a drop at the count it found (`dec`),
  with the entries each records (`tempEvEntry`, the retain's from its
  effect; `tempEvSkips`); an adapter to `TempRun`'s logs
  (`TempEv.toLog`, not trusted: a representative count of the effect)
  lets the window and boundary algebra be reused;
- `TempRunS`, the labelled run (trusted): `TempRun`'s arms over the split
  steps, a retain one of `incImm` (a whole primitive: a single-threaded
  count, which it writes, or a frozen one, where it skips), `incCheck`
  then `incLand` (the passed test, a `.staleCheck tid a` record, then
  its landing, `CheckedLand`, which writes: the call's next own step,
  `GRunS.Seq`'s `seqCheck`), or `incStale` (a failed test, its read
  possibly older than the current count, at a frozen count: `StaleSkip`,
  one `skippedInc`; the step does not establish an older read, a skip at
  the current frozen count being one too).

It is the run of a big-number call that runs no object-array writer, so
the call's own steps attribute it no writer (`OwnStepS` at `cw = ⊥`): no
writer phase of the call's parks a temporary or a holder. A writer, as
`cw` tracks it, is an edge writer's record (`PendingOp.writer`,
`GState.writers`: `GState.callPark`, `OwnStepS.check`'s access and the
writer arms, OwnStepS.lean:122-126, 195-233), opened only by
`PendStepX.start` for an `EdgeOp`, a fill or a shared-path copy
(RelySteps.lean:731-740). An in-place push or pop on an exclusive array
writes a slot but opens no record: a push is `UpdateAct.push`
(RelySteps.lean:6260-6263) and a pop an `UpdateAct.rewrite` of the array
(`InPlace`, CallRules.lean:187-194), each an `UpdateStep`, whose
`guard` (`Obj.UpdateGuard`: an array at `rc = 1`, RelySteps.lean:6170-6172)
makes it exclusive and whose `notQ` keeps it outside `Q`, taken as
`OwnStepS.update` (OwnStepS.lean:155-164), private to the call (`priv`:
neither `Accessible` to another thread nor `DelAccess`); a copy at
`rc = 1` (`lean_copy_expand_array`'s exclusive path, its slots moved) is
`PrimX.copyArray` (EnvStepX.lean:141-150), a whole primitive
(`OwnStepS.prim`), the restriction used here being `rc = 1`. The writers
are `lean_mk_array` (object.cpp:2402-2422) and `lean_copy_expand_array`'s
shared path (2439-2445), reached from `lean_array_push`'s shared path
(2465-2466) and `lean_ensure_exclusive_array`'s (lean.h:1168-1171, so
`lean_array_pop`'s, 1207-1208). Big numbers are byte arrays (`ByteArray`,
Lean's `Init.Data.Nat.BigRuntime`; `ByteArray.replicate` is the C
`lean_byte_array_replicate`, `Init/Data/ByteArray/Extra.lean:76`). The C
wrappers (object.cpp:1427-1544) call no writer. Those that call into
Lean (`lean_nat_big_eq`, `le`, `lt`, 1460-1475; `lean_cstr_to_nat` and
`lean_cstr_to_int`, 1455-1457, 1504-1506, which parse;
`lean_big_int_to_int`, `lean_big_int64_to_int`, 1508-1514; the
`lean_intN_of_big_int` conversions, 1526-1544) reach Lean code that
builds no object array but the parser's. The primitives written in Lean
(`Init/Data/Nat/Big/{Basic,Div,Int,Mul}.lean`, `BigRuntime.lean`,
v4.38.0-rc1) build object arrays only to print and parse, each array the
call's own: fresh (`lean_mk_empty_array_with_capacity`), threaded owned,
read borrowed. On the paths inside this run they are `chunksLoop`'s
pushes (Basic.lean:681-690) and `renderDecimal`'s pop (693-699), on
`toDecimal`'s short path (381), and the parser's: `ofDigitsDC`'s push of
its literal (Div.lean:424) and `parsePows`'s pushes (394-400). These
take the exclusive paths, in place or the exclusive copy (the release
toolchain's IR, v4.38.0-rc1 `.olean`: every `inc` of an array, or of the
loop state holding it, before a push or pop is undone first by freeing
an `rc = 1` parent; `chunksLoop`'s loop state is built fresh by `Prod.mk`
each iteration and its `ForInStep` wrapper dropped before the next, and
its final `Prod` dropped after the result's `inc`, so the branch for a
shared state, which increments the array, is never taken). One path runs
a writer, and is outside this run (STATUS: TEMPRUNS-WRITERS):
`lean_nat_big_to_decimal` (BigRuntime.lean:453-454, `natToDecimal`, 212)
of a number with `BigNat.n a ≥ decimalSplitDigits` (160 64-bit words,
Div.lean:348, 381) takes `toDecimal`'s split path (382-383), whose
`chunksRec` (369-377) ends in `chunksPadded`'s `Array.replicate`, a
`lean_mk_array` fill (Div.lean:359-362; `chunksPadded` has no other
caller). Its other arrays, `toDecimal`'s literal (382), `decimalPows`'s
pushes (351-356) and the `Array.append` after the fill, are exclusive
too. A call handing a temporary to `lean_mk_array` as its value
(object.cpp:2402, stored at 2413-2415) is outside it too (STATUS:
TEMPRUNS-PARK).

Proved, from a state of the ownership discipline and the sequencing
witness from no writer of the call's (`Q₀ = Q`, `P = ⊥`): `TempRun.inv`'s
statement (`TempRunS.inv`), the window (`TempRunS.bigTempLive`, through
the adapter), the boundary (`TempRunS.boundary`), composition
(`TempRunS.append`), and, for a protected argument (`Q a`), the history
premise (`TempRunS.history`) and, at a closed log (a `TempWord` with
`tempExcess = 0`), the residue's sign with no separate premise on the
history (`TempRunS.boundary_sign`). The history is not `TempRun`'s
(`IncSkipsFrozen`, `FrozenStays`): there every skipped increment finds a
frozen count, and every later step finds the never-freed band. Over the
split steps a logged skipped retain need not find a currently frozen count
(a stale skip, `StaleSkip`, reads a possibly older one), so the history
starts from the logged skip and asks only that every later drop skip
(`SkipsOrdered`), the band it finds coming from the ledger. The
skip stays in the ledger, and `GState.LedgerWF.bound` puts the count at
or below `LEAN_RC_STICKY_DROP`, while every step keeps it above
`LEAN_RC_STUCK_ST`: `Rely` for the legacy forms, and for a landing the
passes' guard (`IncAdjust.pass`, `CheckedLand.stuck_lt`). The sign
therefore holds of the model because `IncAdjust.pass`'s guard keeps
every landing above `LEAN_RC_STUCK_ST`. That the guard holds of the
runtime is the headroom premise (`IncAdjust.guard_of_headroom`,
HEADROOM-INV).

Only the call's retains are split. Its own drops stay whole (`dec`,
`dropStored`: the count a drop finds is the count it acts on), while in
the runtime `lean_dec_ref_cold` tests the never-freed band before its
`fetch_add` (object.cpp:469-476): a call's drop can pass at
`LEAN_RC_STICKY_DROP + 1`, another thread's retain lower the count to
`LEAN_RC_STICKY_DROP`, and the drop still write. The sign theorem is for
this model, the call's own drops atomic; splitting them, and restating or
extending the sign theorem for it, is OP3-5's (STATUS).
-/

@[expose] public section

namespace LeanObjectModel

/-- **What a temporary step on the argument did** (trusted,
docs/TRUST.md; OPSPLIT 3): a retain, which wrote a tracked count
(`inc false`), skipped at a frozen one (`inc true`, one `skippedInc`), or
left an untracked count as it is (`noop`: a persistent count, 0, or an
overflow-stuck one, `LEAN_RC_STUCK_ST` and below, which `lean_inc_ref_n`
does not write, lean.h:722-740, and the global invariant does not read,
`rawCount`), or a drop at the count it found (`dec rc`, current-count
release test). The retain's event is its effect, not the value its
relaxed test read (that is OP3-5's witness). -/
inductive TempEv where
  | inc (skipped : Bool)
  | noop
  | dec (rc : Int)
  deriving DecidableEq

/-- Whether an event is a retain (`true`) or a drop. -/
def TempEv.kind : TempEv → Bool
  | .inc _ => true
  | .noop => true
  | .dec _ => false

/-- **The event of a whole-primitive retain at the count `rc` it found**
(trusted, docs/TRUST.md; OPSPLIT 3): at a tracked count (`rawCount`) a
skip if `lean_inc_ref`'s one reference is not taken (`incSkipped rc 1`, a
frozen count), else a write; at an untracked one a `noop`. -/
def TempEv.ofInc (rc : Int) : TempEv :=
  if (rawCount rc).isSome then .inc (decide (incSkipped rc 1 = 1)) else .noop

/-- **The entries a temporary step on `a` records** (trusted,
docs/TRUST.md; OPSPLIT 3): a retain that skipped one `skippedInc a`, one
that wrote or left an untracked count none; a drop `tempEntry`'s at the
count it found. -/
def tempEvEntry (a : Nat) : TempEv → List InFlight
  | .inc b => if b then [.skippedInc a] else []
  | .noop => []
  | .dec rc => tempEntry a rc false

/-- The entries of a log of temporary steps on `a`. -/
def tempEvSkips (a : Nat) (log : List TempEv) : List InFlight :=
  log.flatMap (tempEvEntry a)

/-- `TempRun`'s log of an event (not trusted: a representative count of
the effect, `LEAN_RC_STICKY` for a skip and the count above it for a
write or a `noop`, whose accounting is a write's, `TempEv.toLog_noop`; a
drop's count its own), so that `TempRun`'s algebra applies. -/
def TempEv.toLog : TempEv → Bool × Int
  | .inc b => (true, if b then Layout.rcSticky else Layout.rcSticky + 1)
  | .noop => (true, Layout.rcSticky + 1)
  | .dec rc => (false, rc)

/-- **A big-number call's labelled run over the split steps**
(trusted, docs/TRUST.md; OPSPLIT 3): a trace `tr` of the call's own
steps (`OwnStepS`, no writer the call's) and the other threads'
(`OtherStepTAny`) from
`s₀`, built step by step, whose steps that are the call's temporary
references to `a` are labelled and logged with what each did
(`TempEv`). As `TempRun`, it is indexed by the call's holders `S`
(objects of its own in which it has stored temporaries) and the number
`n` of open temporaries it holds directly, and also by whether a
temporary retain's passed test is open (`k`: its landing to come).
`[]`, `0` and `false` at a call's start. From such a closed start the
flag pairs each landing with the call's own passed test: `incCheck`
opens the `.staleCheck tid a` record, the sequencing witness keeps it in
flight, and `incLand` consumes it. A fragment starting at `k₀ = true`
(and `done` there) asserts no record; its pairing relies on its entry
state or a preceding fragment's run (`TempRunS.append`). The run is a writer-free big-number call's (module docstring;
`lean_nat_big_to_decimal`'s split path is outside it, STATUS:
TEMPRUNS-WRITERS): its own
steps are `OwnStepS` ones attributing it no writer (`cw = ⊥`), so it
starts, advances and settles none and parks nothing (`OwnStepS.writer`,
`writerSettle` and `writerLand` need a writer of the call's), so the
call's references move only by what its steps consume and produce. A call
running an object-array writer, or handing it a temporary, is outside it. Its
sequencing is `GRunS.Seq`'s, from no writer of the call's (`W = []`), a
separate premise of the theorems.
- `incImm`: the call's `lean_inc` of `a` as a whole primitive
  (`EnvPrimX` producing one reference to `a`: a single-threaded count,
  written, a frozen one, skipped, or an untracked one, left as it is),
  logged by its effect at the count it found (`TempEv.ofInc`); the heap
  update and the ledger are the primitive's (`EnvPrimX.incOne`);
- `incCheck`: the call's passed relaxed test of `a` for a temporary
  retain (`PendStepX`, the record `.staleCheck tid a` opened), nothing
  else changed; the retain open;
- `incLand`: the open retain's add landing (`CheckedLand tid a 1`), which
  writes; one more held temporary, logged as a write;
- `incStale`: the call's failed test of `a`, its read possibly older than
  the current count, at a frozen count (`StaleSkip a 1`, which also admits
  a skip at the current frozen count), one `skippedInc a`; one more,
  logged as a skip;
- `dec`: `TempRun.dec`'s, logged with the count found: a whole drop, its
  never-freed test and its add one step (not split here: OP3-5);
- `own`: any other step of the call, no temporary retain open, that
  consumes no reference to `a` and leaves every holder as it is (no
  reference to it consumed or produced, its heap entry unchanged), as
  `TempRun.own`; it parks none (no writer of the call's);
- `env`: another thread's step;
- `store`, `retire`, `dropStored`: `TempRun`'s, no retain open; a
  store's new object, count, consumed and produced references, frame
  and ledger are the allocator's adoption's (`AllocStep.adopt_new`), the
  arm keeping only what is the temporary's: the object at a fresh `q`
  other than `a`, `k > 0` of its slots to `a`, and no holder consumed. -/
inductive TempRunS (A : AddrProfile) (Ψ : RetPolicy) (Q₀ Q P : Nat → Prop) (tid : Nat) (hf : Nat → Nat)
    (a : Nat) (s₀ : RunState) (S₀ : List Nat) (n₀ : Nat) (k₀ : Bool) :
    List RunStep → List TempEv → List Nat → Nat → Bool → RunState → Prop
  | done : TempRunS A Ψ Q₀ Q P tid hf a s₀ S₀ n₀ k₀ [] [] S₀ n₀ k₀ s₀
  | incImm {tr : List RunStep} {log : List TempEv} {S : List Nat} {n : Nat} {s s' : RunState}
      {c p : Nat → Nat} {o : Obj} :
      TempRunS A Ψ Q₀ Q P tid hf a s₀ S₀ n₀ k₀ tr log S n false s →
      OwnStepS A Ψ Q₀ Q tid (fun _ => False) hf c p s s' → EnvPrimX A c p s.g s'.g →
      (∀ q, c q = 0) → (∀ q, p q = single a q) → s.g.V.heap a = some o →
      TempRunS A Ψ Q₀ Q P tid hf a s₀ S₀ n₀ k₀ (tr ++ [⟨true, c, p, s'⟩])
        (log ++ [TempEv.ofInc o.1.rc]) S (n + 1) false s'
  | incCheck {tr : List RunStep} {log : List TempEv} {S : List Nat} {n : Nat} {s s' : RunState}
      {c p : Nat → Nat} :
      TempRunS A Ψ Q₀ Q P tid hf a s₀ S₀ n₀ k₀ tr log S n false s →
      OwnStepS A Ψ Q₀ Q tid (fun _ => False) hf c p s s' → PendStepX A c p s.g s'.g →
      s'.g.pend = .staleCheck tid a :: s.g.pend →
      TempRunS A Ψ Q₀ Q P tid hf a s₀ S₀ n₀ k₀ (tr ++ [⟨true, c, p, s'⟩]) log S n true s'
  | incLand {tr : List RunStep} {log : List TempEv} {S : List Nat} {n : Nat} {s s' : RunState}
      {c p : Nat → Nat} :
      TempRunS A Ψ Q₀ Q P tid hf a s₀ S₀ n₀ k₀ tr log S n true s →
      OwnStepS A Ψ Q₀ Q tid (fun _ => False) hf c p s s' → CheckedLand A tid a 1 s.g s'.g →
      (∀ q, c q = 0) → (∀ q, p q = single a q) →
      TempRunS A Ψ Q₀ Q P tid hf a s₀ S₀ n₀ k₀ (tr ++ [⟨true, c, p, s'⟩])
        (log ++ [.inc false]) S (n + 1) false s'
  | incStale {tr : List RunStep} {log : List TempEv} {S : List Nat} {n : Nat} {s s' : RunState}
      {c p : Nat → Nat} :
      TempRunS A Ψ Q₀ Q P tid hf a s₀ S₀ n₀ k₀ tr log S n false s →
      OwnStepS A Ψ Q₀ Q tid (fun _ => False) hf c p s s' → StaleSkip A a 1 s.g s'.g →
      (∀ q, c q = 0) → (∀ q, p q = single a q) →
      TempRunS A Ψ Q₀ Q P tid hf a s₀ S₀ n₀ k₀ (tr ++ [⟨true, c, p, s'⟩])
        (log ++ [.inc true]) S (n + 1) false s'
  | dec {tr : List RunStep} {log : List TempEv} {S : List Nat} {n : Nat} {s s' : RunState}
      {c p : Nat → Nat} {o : Obj} :
      TempRunS A Ψ Q₀ Q P tid hf a s₀ S₀ n₀ k₀ tr log S (n + 1) false s →
      OwnStepS A Ψ Q₀ Q tid (fun _ => False) hf c p s s' →
      (∀ q, c q = single a q) → (∀ q, p q = 0) →
      s.g.V.heap a = some o → (∃ rc', decRef o.1.rc = some rc' ∧ s'.g.V.heap = s.g.V.heap.setRc a rc') →
      s'.g.L = s.g.L ++ tempEntry a o.1.rc false →
      TempRunS A Ψ Q₀ Q P tid hf a s₀ S₀ n₀ k₀ (tr ++ [⟨true, c, p, s'⟩])
        (log ++ [.dec o.1.rc]) S n false s'
  | own {tr : List RunStep} {log : List TempEv} {S : List Nat} {n : Nat} {s s' : RunState}
      {c p : Nat → Nat} :
      TempRunS A Ψ Q₀ Q P tid hf a s₀ S₀ n₀ k₀ tr log S n false s →
      OwnStepS A Ψ Q₀ Q tid (fun _ => False) hf c p s s' → c a = 0 →
      (∀ q ∈ S, c q = 0 ∧ p q = 0 ∧ s'.g.V.heap q = s.g.V.heap q) →
      TempRunS A Ψ Q₀ Q P tid hf a s₀ S₀ n₀ k₀ (tr ++ [⟨true, c, p, s'⟩]) log S n false s'
  | env {tr : List RunStep} {log : List TempEv} {S : List Nat} {n : Nat} {k : Bool} {s s' : RunState}
      {c p : Nat → Nat} :
      TempRunS A Ψ Q₀ Q P tid hf a s₀ S₀ n₀ k₀ tr log S n k s →
      OtherStepTAny A Ψ Q P tid hf c p s s' →
      TempRunS A Ψ Q₀ Q P tid hf a s₀ S₀ n₀ k₀ (tr ++ [⟨false, c, p, s'⟩]) log S n k s'
  | store {tr : List RunStep} {log : List TempEv} {S : List Nat} {n k q : Nat} {s s' : RunState}
      {c p : Nat → Nat} {o' : Obj} :
      TempRunS A Ψ Q₀ Q P tid hf a s₀ S₀ n₀ k₀ tr log S (n + k) false s →
      OwnStepS A Ψ Q₀ Q tid (fun _ => False) hf c p s s' →
      AllocStep A c p s.g s'.g → q ≠ a →
      s.g.V.heap q = none → s'.g.V.heap q = some o' → o'.2.refs.count a = k → 0 < k →
      (∀ q' ∈ S, c q' = 0) →
      TempRunS A Ψ Q₀ Q P tid hf a s₀ S₀ n₀ k₀ (tr ++ [⟨true, c, p, s'⟩]) log (q :: S) n false s'
  | retire {tr : List RunStep} {log : List TempEv} {S : List Nat} {n q : Nat} {s s' : RunState}
      {c p : Nat → Nat} {o : Obj} :
      TempRunS A Ψ Q₀ Q P tid hf a s₀ S₀ n₀ k₀ tr log S n false s →
      OwnStepS A Ψ Q₀ Q tid (fun _ => False) hf c p s s' → q ∈ S →
      (∀ y, c y = single q y) → s.g.V.heap q = some o → s'.g.V.heap q = none →
      (∀ y, p y = o.2.refs.count y) → (∀ q' ∈ S, q' ≠ q → s'.g.V.heap q' = s.g.V.heap q') →
      TempRunS A Ψ Q₀ Q P tid hf a s₀ S₀ n₀ k₀ (tr ++ [⟨true, c, p, s'⟩]) log (S.erase q)
        (n + o.2.refs.count a) false s'
  | dropStored {tr : List RunStep} {log : List TempEv} {S : List Nat} {n q : Nat} {s s' : RunState}
      {c p : Nat → Nat} {o oa : Obj} :
      TempRunS A Ψ Q₀ Q P tid hf a s₀ S₀ n₀ k₀ tr log S n false s →
      OwnStepS A Ψ Q₀ Q tid (fun _ => False) hf c p s s' → q ∈ S →
      (∀ y, c y = single q y) → (∀ y, p y = 0) → s.g.V.heap q = some o → s'.g.V.heap q = none →
      0 < o.2.refs.count a →
      (∀ q' ∈ S, q' ≠ q → s'.g.V.heap q' = s.g.V.heap q') →
      s.g.V.heap a = some oa →
      (∃ oa' m, s'.g.V.heap a = some oa' ∧ decN oa.1.rc (o.2.refs.count a + m) = some oa'.1.rc) →
      (∃ L₂, s'.g.L = s.g.L ++ L₂ ∧
        ∀ y, (tempLogSkips a (decLog oa.1.rc (o.2.refs.count a))).count y ≤ L₂.count y) →
      TempRunS A Ψ Q₀ Q P tid hf a s₀ S₀ n₀ k₀ (tr ++ [⟨true, c, p, s'⟩])
        (log ++ (decLog oa.1.rc (o.2.refs.count a)).map fun e => .dec e.2) (S.erase q) n false s'

/-! ## The events and `TempRun`'s logs -/

theorem tempEvSkips_append (a : Nat) (l l' : List TempEv) :
    tempEvSkips a (l ++ l') = tempEvSkips a l ++ tempEvSkips a l' := by
  simp [tempEvSkips, List.flatMap_append]

theorem tempEvSkips_singleton (a : Nat) (e : TempEv) : tempEvSkips a [e] = tempEvEntry a e := by
  simp [tempEvSkips]

theorem incSkipped_sticky : incSkipped Layout.rcSticky 1 = 1 := by decide

theorem incSkipped_sticky_succ : incSkipped (Layout.rcSticky + 1) 1 = 0 := by decide

/-- The adapter keeps an event's entries. -/
theorem tempEntry_toLog (a : Nat) (e : TempEv) : tempEntry a e.toLog.2 e.toLog.1 = tempEvEntry a e := by
  cases e with
  | inc b =>
    cases b
    · simp only [TempEv.toLog, tempEvEntry, tempEntry, Bool.false_eq_true, ↓reduceIte,
        incSkipped_sticky_succ, List.replicate_zero]
    · simp only [TempEv.toLog, tempEvEntry, tempEntry, ↓reduceIte, incSkipped_sticky,
        List.replicate_one]
  | noop =>
    simp only [TempEv.toLog, tempEvEntry, tempEntry, ↓reduceIte, incSkipped_sticky_succ,
      List.replicate_zero]
  | dec rc => rfl

theorem tempLogSkips_toLog (a : Nat) (log : List TempEv) :
    tempLogSkips a (log.map TempEv.toLog) = tempEvSkips a log := by
  induction log with
  | nil => rfl
  | cons e log ih =>
    rw [List.map_cons, show e.toLog :: log.map TempEv.toLog = [e.toLog] ++ log.map TempEv.toLog from rfl,
      tempLogSkips_append, tempLogSkips_singleton, ih, tempEntry_toLog]
    rfl

theorem toLog_fst (log : List TempEv) : (log.map TempEv.toLog).map Prod.fst = log.map TempEv.kind := by
  induction log with
  | nil => rfl
  | cons e log ih => cases e <;> simp [TempEv.toLog, TempEv.kind, ih]

/-- A `noop`'s accounting is a write's: the same kind, entries and adapter
log. -/
theorem TempEv.toLog_noop (a : Nat) :
    TempEv.noop.kind = (TempEv.inc false).kind ∧ tempEvEntry a .noop = tempEvEntry a (.inc false) ∧
      TempEv.noop.toLog = (TempEv.inc false).toLog := ⟨rfl, rfl, rfl⟩

/-- A whole-primitive retain's event records no more than the primitive's
entries. -/
theorem tempEvEntry_ofInc_count_le (a : Nat) (rc : Int) (y : InFlight) :
    (tempEvEntry a (TempEv.ofInc rc)).count y ≤ (tempEntry a rc true).count y := by
  unfold TempEv.ofInc
  by_cases hr : (rawCount rc).isSome
  · by_cases e : incSkipped rc 1 = 1 <;> simp [hr, e, tempEvEntry, tempEntry]
  · simp [hr, tempEvEntry]

/-- A whole-primitive retain's event that skipped: one reference not taken. -/
theorem incSkipped_of_mem_ofInc {a : Nat} {rc : Int}
    (h : InFlight.skippedInc a ∈ tempEvEntry a (TempEv.ofInc rc)) : incSkipped rc 1 = 1 := by
  unfold TempEv.ofInc at h
  by_cases hr : (rawCount rc).isSome
  · by_cases e : incSkipped rc 1 = 1
    · exact e
    · simp [hr, e, tempEvEntry] at h
  · simp [hr, tempEvEntry] at h

theorem TempEv.ofInc_kind (rc : Int) : (TempEv.ofInc rc).kind = true := by
  unfold TempEv.ofInc; split <;> rfl

theorem TempEv.ofInc_ne_dec (rc rc' : Int) : TempEv.dec rc' ≠ TempEv.ofInc rc := by
  unfold TempEv.ofInc; split <;> exact fun e => by cases e

/-- The adapter on a drop's events: `decLog`. -/
theorem decLog_toLog (rc : Int) (k : Nat) :
    ((decLog rc k).map fun e => TempEv.dec e.2).map TempEv.toLog = decLog rc k := by
  simp [decLog, TempEv.toLog, Function.comp_def]

theorem tempEvSkips_decLog (a : Nat) (rc : Int) (k : Nat) :
    tempEvSkips a ((decLog rc k).map fun e => TempEv.dec e.2) = tempLogSkips a (decLog rc k) := by
  rw [← tempLogSkips_toLog, decLog_toLog]

theorem tempExcess_decEv (rc : Int) (k : Nat) :
    tempExcess (((decLog rc k).map fun e => TempEv.dec e.2).map TempEv.kind) = -(k : Int) := by
  rw [← toLog_fst, decLog_toLog, tempExcess_decLog]

/-- A step's entries keep the temporaries' skips (`tempLogSkips_count_le`). -/
theorem tempEvSkips_count_le {L L' : List InFlight} {log : List TempEv} {a : Nat}
    (hT : ∀ y, (tempEvSkips a log).count y ≤ L.count y)
    (hk : ∀ y, y.src = none → (∀ r b, y ≠ .edgeInc r b) → (∀ b, y ≠ .incPending b) →
      L.count y ≤ L'.count y) (y : InFlight) :
    (tempEvSkips a log).count y ≤ L'.count y := by
  rw [← tempLogSkips_toLog] at hT ⊢
  exact tempLogSkips_count_le hT hk y

/-! ## The sequencing witness split at a cut -/

/-- The writer index `GRunS.Seq` reaches after the trace `tr` from `W`
(`callW` after an own step, `keepW` after another's). -/
def GRunS.endW : List Nat → RunState → List RunStep → List Nat
  | W, _, [] => W
  | W, s, ⟨true, _, _, s'⟩ :: tr => GRunS.endW (s.g.callW W s'.g) s' tr
  | W, _, ⟨false, _, _, s'⟩ :: tr => GRunS.endW (s'.g.keepW W) s' tr

/-- The state after the trace `tr` from `s`. -/
def RunStep.last : RunState → List RunStep → RunState
  | s, [] => s
  | _, st :: tr => RunStep.last st.post tr

theorem RunStep.last_append (s : RunState) (tr : List RunStep) (st : RunStep) :
    RunStep.last s (tr ++ [st]) = st.post := by
  induction tr generalizing s with
  | nil => rfl
  | cons _ tr ih => exact ih _

theorem GRunS.endW_append (W : List Nat) (s : RunState) (tr₁ tr₂ : List RunStep) :
    GRunS.endW W s (tr₁ ++ tr₂) = GRunS.endW (GRunS.endW W s tr₁) (RunStep.last s tr₁) tr₂ := by
  induction tr₁ generalizing W s with
  | nil => rfl
  | cons st tr ih =>
    obtain ⟨own, c, p, s'⟩ := st
    cases own <;> exact ih _ _

/-- **`GRunS.Seq` splits at any cut**: a witness of `tr₁ ++ tr₂` is one of
`tr₁` and one of `tr₂` from where `tr₁` ends, at the index it reaches. -/
theorem GRunS.Seq.append_iff {A : AddrProfile} {Ψ : RetPolicy} {Q₀ Q P : Nat → Prop} {tid : Nat}
    {hf : Nat → Nat} {W : List Nat} {s : RunState} {tr₁ tr₂ : List RunStep} :
    GRunS.Seq A Ψ Q₀ Q P tid hf W s (tr₁ ++ tr₂) ↔
      GRunS.Seq A Ψ Q₀ Q P tid hf W s tr₁ ∧
        GRunS.Seq A Ψ Q₀ Q P tid hf (GRunS.endW W s tr₁) (RunStep.last s tr₁) tr₂ := by
  induction tr₁ generalizing W s with
  | nil => exact ⟨fun h => ⟨.done _ _, h⟩, fun h => h.2⟩
  | cons st tr ih =>
    obtain ⟨own, c, p, s₁⟩ := st
    cases own
    · constructor
      · intro h
        cases h with
        | env step rest => exact ⟨.env step (ih.mp rest).1, (ih.mp rest).2⟩
      · rintro ⟨h₁, h₂⟩
        cases h₁ with
        | env step rest => exact .env step (ih.mpr ⟨rest, h₂⟩)
    · constructor
      · intro h
        cases h with
        | own step h₁ h₂ h₃ rest => exact ⟨.own step h₁ h₂ h₃ (ih.mp rest).1, (ih.mp rest).2⟩
      · rintro ⟨h₁, h₂⟩
        cases h₁ with
        | own step a₁ a₂ a₃ rest => exact .own step a₁ a₂ a₃ (ih.mpr ⟨rest, h₂⟩)

/-! ## No window of the call's at any cut -/

/-- **No get window of the call's open at any cut** of the trace `tr` from
`s₀` (trusted, docs/TRUST.md; GETWIN-2: the premise of `TempRunS`'s
statements over `Discipline`): `RunState.callWin` is `none` at the start and after every
step. `TempRunS` admits the call's own gets (`OwnStepS.get`), and a cut
inside a `.call`-lent window is outside `Discipline`
(`DisciplineP.noCallLoan`), so those statements hold of the runs with no
window open. Every run the relation admitted before the get arm satisfies
it (`GRunS.Seq.noWin`: from `callWin = none`, with no own step a get), and
only those (`RunStep.NoWin.noGet`). -/
abbrev RunStep.NoWin (s₀ : RunState) (tr : List RunStep) : Prop :=
  s₀.callWin = none ∧ ∀ st ∈ tr, st.post.callWin = none

/-- **No own step of the trace is a get of the call's** (trusted,
docs/TRUST.md; GETWIN-2: the premise of `GRunS.Seq.noWin`): no own step of `tr` from `s` is an `OwnGet`
transition, at any writer attribution. -/
def RunStep.NoGet (A : AddrProfile) (Q : Nat → Prop) (tid : Nat) (hf : Nat → Nat) :
    RunState → List RunStep → Prop
  | _, [] => True
  | s, st :: tr => (st.own = true → ¬ ∃ x w cw, OwnGet A Q tid cw hf st.c st.p s st.post x w) ∧
      RunStep.NoGet A Q tid hf st.post tr

/-- A get of the call's is at or into a window: one of its ends has the
call's window open. -/
theorem OwnGet.not_noWin {A : AddrProfile} {Q : Nat → Prop} {tid : Nat} {cw : Nat → Prop}
    {hf c p : Nat → Nat} {s s' : RunState} {x w : Nat} (h : OwnGet A Q tid cw hf c p s s' x w)
    (hw : s.callWin = none) (hw' : s'.callWin = none) : False := by
  rcases h.phase with ⟨-, e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩
  · rw [hw'] at e; cases e
  · rw [hw] at e; cases e
  · rw [hw] at e; cases e

/-- **A sequenced run with no own get opens no window** (`RunStep.NoWin`):
from `callWin = none`, an own step that is no get leaves it `none`
(`OwnStepS.win`: a step at or into a window is the call's get), and another thread's keeps it (`OtherStepT.callWin`). So every run
the relation admitted before the get arm satisfies `RunStep.NoWin`. -/
theorem GRunS.Seq.noWin {A : AddrProfile} {Ψ : RetPolicy} {Q₀ Q P : Nat → Prop} {tid : Nat}
    {hf : Nat → Nat} {W : List Nat} {s : RunState} {tr : List RunStep}
    (h : GRunS.Seq A Ψ Q₀ Q P tid hf W s tr) (h0 : s.callWin = none)
    (hn : RunStep.NoGet A Q tid hf s tr) : RunStep.NoWin s tr := by
  induction h with
  | done => exact ⟨h0, fun _ h => by cases h⟩
  | @own W c p s s₁ tr step _ _ _ _ ih =>
    unfold RunStep.NoGet at hn
    have h1 : s₁.callWin = none := by
      cases e : s₁.callWin with
      | none => rfl
      | some y =>
        obtain ⟨x, w, hg⟩ := step.win (.inr (by rw [e]; rfl))
        exact (hn.1 rfl ⟨x, w, _, hg⟩).elim
    obtain ⟨-, hr⟩ := ih h1 hn.2
    refine ⟨h0, fun st hst => ?_⟩
    rcases List.mem_cons.mp hst with rfl | hst
    · exact h1
    · exact hr st hst
  | @env W c p s s₁ tr step _ ih =>
    unfold RunStep.NoGet at hn
    have h1 : s₁.callWin = none := step.callWin.trans h0
    obtain ⟨-, hr⟩ := ih h1 hn.2
    refine ⟨h0, fun st hst => ?_⟩
    rcases List.mem_cons.mp hst with rfl | hst
    · exact h1
    · exact hr st hst

/-- **A trace with no window open at any cut has no own get** (the converse
of `GRunS.Seq.noWin`, at a start with no window): a get of the call's has
a window at one end (`OwnGet.not_noWin`). So, for a sequenced run,
`RunStep.NoWin` holds exactly of the runs with no window at the start and
no own get. -/
theorem RunStep.NoWin.noGet {A : AddrProfile} {Q : Nat → Prop} {tid : Nat} {hf : Nat → Nat}
    {s : RunState} {tr : List RunStep} (h : RunStep.NoWin s tr) : RunStep.NoGet A Q tid hf s tr := by
  induction tr generalizing s with
  | nil => unfold RunStep.NoGet; trivial
  | cons st tr ih =>
    have h1 : st.post.callWin = none := h.2 st (by simp)
    unfold RunStep.NoGet
    exact ⟨fun _ ⟨_, _, _, hg⟩ => hg.not_noWin h.1 h1, ih ⟨h1, fun st' hs => h.2 st' (.tail _ hs)⟩⟩

/-- No window at any cut of a longer trace: none at the shorter one's, at
its last state, and after the step. -/
theorem RunStep.NoWin.split {s₀ s : RunState} {tr : List RunStep} {st : RunStep}
    (h : RunStep.NoWin s₀ (tr ++ [st])) (hl : RunStep.last s₀ tr = s) :
    RunStep.NoWin s₀ tr ∧ s.callWin = none ∧ st.post.callWin = none := by
  have h₁ : RunStep.NoWin s₀ tr := ⟨h.1, fun st' hs => h.2 st' (List.mem_append_left _ hs)⟩
  refine ⟨h₁, ?_, h.2 st (by simp)⟩
  subst hl
  rcases List.eq_nil_or_concat tr with rfl | ⟨tr', st', rfl⟩
  · exact h.1
  · rw [List.concat_eq_append, RunStep.last_append]; exact h₁.2 st' (by simp)

/-- No window at the last state of a trace with none at any cut. -/
theorem RunStep.NoWin.last {s₀ : RunState} {tr : List RunStep} (h : RunStep.NoWin s₀ tr) :
    (RunStep.last s₀ tr).callWin = none := by
  rcases List.eq_nil_or_concat tr with rfl | ⟨tr', st', rfl⟩
  · exact h.1
  · rw [List.concat_eq_append, RunStep.last_append]; exact h.2 st' (by simp)

/-! ## A step of the call's attributing it no writer -/

theorem List.count_map_ite_ne {α : Type} [DecidableEq α] {l : List α} {x y : α} (hx : x ∈ l)
    (hxy : y ≠ x) : (l.map fun e => if e = x then y else e).count x ≠ l.count x := by
  have h0 : (l.map fun e => if e = x then y else e).count x = 0 := by
    rw [List.count_eq_zero]
    intro hm
    obtain ⟨e, -, he⟩ := List.mem_map.mp hm
    by_cases h : e = x
    · simp only [h, ↓reduceIte] at he; exact hxy he
    · simp only [h, ↓reduceIte] at he
  rw [h0]; exact Nat.ne_of_lt (List.count_pos_iff.mpr hx)

variable {A : AddrProfile}

/-- A whole-primitive retain of one reference to `a` (the primitive is
`PrimX.incRefN` at `a`, `n = 1`): its heap update and its ledger. -/
theorem EnvPrimX.incOne {a : Nat} {c p : Nat → Nat} {s s' : GState} {o : Obj}
    (h : EnvPrimX A c p s s') (hc : ∀ q, c q = 0) (hp : ∀ q, p q = single a q)
    (ho : s.V.heap a = some o) :
    s'.V.heap = s.V.heap.setRc a (incRefN o.1.rc 1) ∧ s'.L = s.L ++ tempEntry a o.1.rc true := by
  obtain ⟨o', -, ho', -, -, -, -, hi, hL⟩ :=
    prim_incRefN (k := 1) (funext hc) (funext fun q => by rw [hp]; rfl) (Nat.le_refl 1) h.1.toPrim
  rw [ho] at ho'; cases ho'
  obtain ⟨o'', ho'', hV, -, -⟩ := hi
  rw [ho] at ho''; cases ho''
  refine ⟨by rw [hV], ?_⟩
  rw [hL]; simp [tempEntry]

/-- An allocator step that makes an object at a fresh `q` is the adoption
of it: a count of 1, its slots' references consumed, one to it produced,
every other address and the ledger as they were. -/
theorem AllocStep.adopt_new {c p : Nat → Nat} {s s' : GState} {q : Nat} {o' : Obj}
    (h : AllocStep A c p s s') (hq : s.V.heap q = none) (hq' : s'.V.heap q = some o') :
    o'.1.rc = 1 ∧ (∀ y, c y = o'.2.refs.count y) ∧ (∀ y, p y = single q y) ∧
      (∀ x, x ≠ q → s'.V.heap x = s.V.heap x) ∧ s'.L = s.L := by
  cases h with
  | alloc _ _ _ hV => rw [hV] at hq'; exact absurd (hq'.symm.trans hq) (by simp)
  | reserve _ _ hV => rw [hV] at hq'; exact absurd (hq'.symm.trans hq) (by simp)
  | init _ _ _ _ hV => rw [hV] at hq'; exact absurd (hq'.symm.trans hq) (by simp)
  | free _ _ hV => rw [hV] at hq'; exact absurd (hq'.symm.trans hq) (by simp)
  | @retire _ _ r _ _ _ _ _ _ _ hV =>
    rw [hV] at hq'
    by_cases e : q = r
    · subst e; simp [AllocView.retire, LeanHeap.erase] at hq'
    · simp [AllocView.retire, LeanHeap.erase, e, hq] at hq'
  | @adopt _ _ r o _ _ _ _ hrc _ hV _ _ hL =>
    rw [hV, AllocView.publish_heap] at hq' ⊢
    by_cases e : q = r
    · subst e
      simp only [LeanHeap.set, ↓reduceIte, Option.some.injEq] at hq'
      subst hq'
      refine ⟨hrc, fun _ => rfl, fun _ => rfl, fun x hx => ?_, hL⟩
      simp [LeanHeap.set, hx]
    · simp [LeanHeap.set, e, hq] at hq'

/-- A `PendStepX` step changes the operations in flight. -/
theorem PendStepX.pend_ne {c p : Nat → Nat} {g g' : GState} (h : PendStepX A c p g g') :
    ¬ ∀ op, g'.pend.count op = g.pend.count op := by
  intro hc
  have hl := (List.perm_iff_count.mpr hc).length_eq
  have hcons : ∀ {op : PendingOp}, g'.pend = op :: g.pend → False := fun e => by
    rw [e] at hl; simp at hl
  have herase : ∀ {op : PendingOp}, g'.pend = g.pend.erase op → op ∈ g.pend → False := fun e hm => by
    rw [e, List.length_erase_of_mem hm] at hl
    have := List.length_pos_of_mem hm; omega
  have hmap : ∀ {x y : PendingOp}, g'.pend = g.pend.map (fun e => if e = x then y else e) →
      x ∈ g.pend → y ≠ x → False := fun e hm hne => by
    rw [e] at hc; exact List.count_map_ite_ne hm hne (hc _)
  cases h
  all_goals first
    | exact hcons ‹_›
    | exact herase ‹_› ‹_›
    | exact hmap ‹_› ‹_› (by
        first
          | (intro e
             injection e with e'
             have := congrArg EdgeWriter.cursor e'
             simp [EdgeWriter.stored] at this)
          | simp)

/-- A passed test's record opened by a `PendStepX` step consumes and
produces nothing. -/
theorem PendStepX.check_cp {c p : Nat → Nat} {g g' : GState} {t a : Nat}
    (h : PendStepX A c p g g') (rec : g'.pend = .staleCheck t a :: g.pend) :
    c = (fun _ => 0) ∧ p = (fun _ => 0) := by
  have hl := congrArg List.length rec
  simp only [List.length_cons] at hl
  cases h
  case staleCheck => exact ⟨rfl, rfl⟩
  all_goals exfalso
  all_goals first
    | (simp_all only [List.cons.injEq, reduceCtorEq]; done)
    | (simp_all only; have e := congrArg List.length rec
       simp only [List.length_map, List.length_cons] at e; omega)
    | (simp_all only; have e := congrArg List.length rec
       simp only [List.length_erase, List.length_cons] at e; split at e <;> omega)

/-- No writer the call's after a step starting none. -/
theorem GState.callW_nil {g g' : GState} (h : ∀ w ∈ g'.writers, w.dst ∈ g.writers.map (·.dst)) :
    g.callW [] g' = [] := by
  unfold GState.callW
  rw [List.filter_eq_nil_iff]
  intro d hd
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hd
  simp [h w hw]

theorem GState.keepW_nil (g : GState) : g.keepW [] = [] := by
  unfold GState.keepW; simp

/-- **A holder stays one** across a step leaving its entry, the bodies
of the objects, its counts and the ledger's entries about it as they
were. -/
theorem Holder.frame {s s' : RunState} {q : Nat} (h : Holder s q)
    (hq : s'.g.V.heap q = s.g.V.heap q)
    (hb : ∀ y oy, s'.g.V.heap y = some oy → ∃ o, s.g.V.heap y = some o ∧ oy.2 = o.2)
    (hh : s'.g.held q = s.g.held q) (hm : s'.mine q = s.mine q)
    (hL : ∀ x, x.target = q ∨ x.src = some q → s'.g.L.count x = s.g.L.count x) : Holder s' q := by
  obtain ⟨⟨⟨o, ho, hrc⟩, hm1, hh1, hU0, hU1, hU2⟩, hst⟩ := h
  refine ⟨⟨⟨o, by rw [hq]; exact ho, hrc⟩, by rw [hm]; exact hm1, by rw [hh]; exact hh1,
    by show s'.g.held q - single q q = 0; rw [hh]; exact hU0, fun x hx hxq => ?_,
    fun y oy hy => ?_⟩, fun y => by rw [hL _ (.inr rfl)]; exact hst y⟩
  · have hc := hL x (.inl hxq)
    exact hU1 x (List.count_pos_iff.mp (hc ▸ List.count_pos_iff.mpr hx)) hxq
  · obtain ⟨o', ho', he⟩ := hb y oy hy
    rw [he, hU2 y o' ho', hL _ (.inl rfl)]

section NoWriter

variable {Ψ : RetPolicy} {Q₀ Q : Nat → Prop} {tid : Nat} {hf c p : Nat → Nat} {s s' : RunState}

/-- **The call's own step attributing it no writer, its get included**: the
forms of `OwnStepS.nil_cases`, or a get of the call's (`OwnStepS.get`). -/
theorem OwnStepS.nil_casesG (h : OwnStepS A Ψ Q₀ Q tid (fun _ => False) hf c p s s') :
    (∃ r r' : ByteReader, OwnStepM A Ψ Q₀ Q hf c p { s with g := { s.g with rd := r } }
        { s' with g := { s'.g with rd := r' } }) ∨
      (∃ a, s'.g = { s.g with pend := .staleCheck tid a :: s.g.pend } ∧ s'.mine = s.mine ∧
        s'.mineTok = s.mineTok ∧ s'.hfTok = s.hfTok ∧ c = (fun _ => 0) ∧ p = (fun _ => 0)) ∨
      (∃ a n, CheckedLand A tid a n s.g s'.g ∧ c = (fun _ => 0) ∧
        p = (fun q => if q = a then n else 0) ∧ s'.mine = (fun q => s.mine q + p q)) ∨
      (∃ a n, StaleSkip A a n s.g s'.g ∧ c = (fun _ => 0) ∧
        p = (fun q => if q = a then n else 0) ∧ s'.mine = (fun q => s.mine q + p q)) ∨
      (∃ x w, OwnGet A Q tid (fun _ => False) hf c p s s' x w) := by
  have leg : OwnStepM A Ψ Q₀ Q hf c p s s' → ∃ r r' : ByteReader,
      OwnStepM A Ψ Q₀ Q hf c p { s with g := { s.g with rd := r } }
        { s' with g := { s'.g with rd := r' } } := fun hm => ⟨s.g.rd, s'.g.rd, hm⟩
  cases h with
  | prim step stQ consumed mine access mineTok hfTok idle =>
    exact .inl <| leg (.prim step.envPrim stQ consumed mine access mineTok hfTok idle)
  | alloc step consumed mine others mineTok hfTok reads stQ marks idle pend =>
    by_cases hr : ∀ x o, s.g.V.heap x = none → s'.g.V.heap x = some o →
        ObjAt A s'.g.rd x o ∧ ZeroPadded s'.g.rd x o
    · exact .inl <| leg (.alloc step consumed mine others mineTok hfTok hr stQ marks idle pend)
    · obtain ⟨x₀, o₀, hx₀, hx₀', hn⟩ : ∃ x o, s.g.V.heap x = none ∧ s'.g.V.heap x = some o ∧
          ¬ (ObjAt A s'.g.rd x o ∧ ZeroPadded s'.g.rd x o) :=
        Classical.byContradiction fun hc => hr fun x o hx hx' =>
          Classical.byContradiction fun hno => hc ⟨x, o, hx, hx', hno⟩
      obtain ⟨_, rd₀, -, -, -, hobj, hzp⟩ := (reads x₀ o₀ hx₀ hx₀').resolve_left hn
      obtain ⟨-, hstep⟩ := step.withRd hx₀ hx₀'
      refine .inl ⟨rd₀, rd₀, .alloc (hstep rd₀) consumed mine
          (fun b hb hnm => ⟨(others b hb hnm).1, (others b hb hnm).2.1, fun _ _ _ => rfl⟩)
          mineTok hfTok
          (fun x o hx hx' => ?_) stQ marks idle pend⟩
      have hx₁ : s.g.V.heap x = none := hx
      have hx₁' : s'.g.V.heap x = some o := hx'
      have e := step.new_unique hx₀ hx₀' hx₁ hx₁'
      subst e
      rw [hx₀'] at hx₁'; cases hx₁'
      exact ⟨hobj, hzp⟩
  | update step own priv consumed mine mineTok hfTok idle keeps =>
    exact .inl <| leg (.update step own priv consumed mine mineTok hfTok idle keeps)
  | thunk obj write isThunk shared notQ notD noStale reach view consumedEq producedEq consumed
      consumedHeld mine held publish ledger D dels raw resv marks writes objAt stutter mineTok hfTok
      idle pend =>
    exact .inl <| leg (.thunk obj write isThunk shared notQ notD noStale reach view consumedEq producedEq
      consumed consumedHeld mine held publish ledger D dels raw resv marks writes objAt stutter mineTok
      hfTok idle pend)
  | refx h => exact .inl <| leg (.refx h)
  | walk step others calls one mine mineTok hfTok c0 p0 =>
    exact .inl <| leg (.walk step others calls one mine mineTok hfTok c0 p0)
  | @check a step rec _ mine mineTok hfTok _ =>
    exact .inr (.inl ⟨a, (step.check_frame rec).1, mine, mineTok, hfTok, step.check_cp rec⟩)
  | @land a n step hc hp _ mine _ _ _ =>
    subst hc hp; exact .inr (.inr (.inl ⟨a, n, step, rfl, rfl, mine⟩))
  | @staleSkip a n step hc hp _ mine _ _ _ =>
    subst hc hp; exact .inr (.inr (.inr (.inl ⟨a, n, step, rfl, rfl, mine⟩)))
  | writer step own =>
    exact absurd (fun op => Classical.byContradiction fun hne => by
      obtain ⟨_, -, hf⟩ := own op hne; exact hf) step.pend_ne
  | writerSettle _ own => exact own.elim
  | writerLand _ own => exact own.elim
  | get hg => exact .inr (.inr (.inr (.inr ⟨_, _, hg⟩)))

/-- **The call's own step attributing it no writer**: a legacy step
(`OwnStepM`) at some bytes on both sides (the bytes as the step leaves
them, or, for an adoption with the size word ahead, its encoded bytes on
both sides), a passed test's record opened, a checked landing or a stale
skip; no window of the call's open at either end (`RunStep.NoWin`), so
no get (`OwnStepS.nil_casesG` for the form with it). -/
theorem OwnStepS.nil_cases (h : OwnStepS A Ψ Q₀ Q tid (fun _ => False) hf c p s s')
    (hw : s.callWin = none) (hw' : s'.callWin = none) :
    (∃ r r' : ByteReader, OwnStepM A Ψ Q₀ Q hf c p { s with g := { s.g with rd := r } }
        { s' with g := { s'.g with rd := r' } }) ∨
      (∃ a, s'.g = { s.g with pend := .staleCheck tid a :: s.g.pend } ∧ s'.mine = s.mine ∧
        s'.mineTok = s.mineTok ∧ s'.hfTok = s.hfTok ∧ c = (fun _ => 0) ∧ p = (fun _ => 0)) ∨
      (∃ a n, CheckedLand A tid a n s.g s'.g ∧ c = (fun _ => 0) ∧
        p = (fun q => if q = a then n else 0) ∧ s'.mine = (fun q => s.mine q + p q)) ∨
      (∃ a n, StaleSkip A a n s.g s'.g ∧ c = (fun _ => 0) ∧
        p = (fun q => if q = a then n else 0) ∧ s'.mine = (fun q => s.mine q + p q)) := by
  rcases h.nil_casesG with h | h | h | h | ⟨_, _, hg⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))
  · exact (hg.not_noWin hw hw').elim

/-- The call's references after its own step attributing it no writer:
moved by what it consumed and produced. -/
theorem OwnStepS.nil_mine (h : OwnStepS A Ψ Q₀ Q tid (fun _ => False) hf c p s s') :
    s'.mine = fun q => s.mine q + p q - c q := by
  rcases h.nil_casesG with ⟨r, r', hm⟩ | ⟨_, -, hm, -, -, rfl, rfl⟩ | ⟨_, _, -, rfl, -, hm⟩ |
      ⟨_, _, -, rfl, -, hm⟩ | ⟨_, _, hg⟩
  · exact hm.mine_eq
  · rw [hm]; funext q; simp
  · rw [hm]; funext q; simp
  · rw [hm]; funext q; simp
  · rw [hg.mine, hg.hc]; funext q; simp

/-- What the call's own step attributing it no writer consumed it held. -/
theorem OwnStepS.nil_consumed (h : OwnStepS A Ψ Q₀ Q tid (fun _ => False) hf c p s s') :
    ∀ q, c q ≤ s.mine q := by
  rcases h.nil_casesG with ⟨r, r', hm⟩ | ⟨_, -, -, -, -, rfl, -⟩ | ⟨_, _, -, rfl, -⟩ |
      ⟨_, _, -, rfl, -⟩ | ⟨_, _, hg⟩
  · exact hm.consumed
  · exact fun _ => Nat.zero_le _
  · exact fun _ => Nat.zero_le _
  · exact fun _ => Nat.zero_le _
  · rw [hg.hc]; exact fun _ => Nat.zero_le _

/-- The call's own step attributing it no writer starts none. -/
theorem OwnStepS.nil_noStart (h : OwnStepS A Ψ Q₀ Q tid (fun _ => False) hf c p s s')
    (hinv : s.g.Inv) : ∀ w ∈ s'.g.writers, w.dst ∈ s.g.writers.map (·.dst) := by
  intro w hw
  suffices e : s'.g.writers = s.g.writers from List.mem_map_of_mem (e ▸ hw)
  rcases h.nil_casesG with ⟨r, r', hm⟩ | ⟨b, hg, -⟩ | ⟨b, n, hl, -⟩ | ⟨b, n, hl, -⟩ | ⟨_, _, hg⟩
  · unfold GState.writers
    rw [show s'.g.pend = s.g.pend from hm.pend_eq hinv]
  · rw [hg]; unfold GState.writers; exact List.filterMap_cons_none rfl
  · exact hl.writers
  · exact hl.writers
  · exact hg.writers

/-- The call's own step attributing it no writer keeps every ledger
entry that discounts no edge, at the call's window closed at one end
(`hw`): a get there opens or closes its window, keeping the ledger
(`PendStepX.open_inv`, `close_inv`); the other arms run with the window
closed (`OwnStepS.noWin_of_not_get`). -/
theorem OwnStepS.nil_count_le (h : OwnStepS A Ψ Q Q tid (fun _ => False) hf c p s s')
    (hw : s.callWin = none ∨ s'.callWin = none)
    (hinv : s.g.Inv) {y : InFlight} (hy : y.src = none) : s.g.L.count y ≤ s'.g.L.count y := by
  by_cases hg : ∃ x w, OwnGet A Q tid (fun _ => False) hf c p s s' x w
  · -- a get's opening or restore keeps the ledger; its advance has the
    -- window open at both ends
    obtain ⟨x, w, g⟩ := hg
    obtain ⟨cg, pg, hst⟩ := g.step
    rcases g.phase with ⟨-, -, -, l, e, -⟩ | ⟨e₁, e₂, -⟩ | ⟨-, -, -, l, hm, e, -⟩
    · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hL, -⟩ := hst.open_inv e
      exact Nat.le_of_eq (by rw [hL])
    · rcases hw with hw | hw
      · rw [hw] at e₁; cases e₁
      · rw [hw] at e₂; cases e₂
    · obtain ⟨-, -, -, -, -, -, -, -, hL, -⟩ := hst.close_inv hm e
      exact Nat.le_of_eq (by rw [hL])
  obtain ⟨hw, hw'⟩ := h.noWin_of_not_get fun x w g => hg ⟨x, w, g⟩
  rcases h.nil_cases hw hw' with ⟨r, r', hm⟩ | ⟨b, hg, -⟩ | ⟨b, n, hl, -⟩ | ⟨b, n, hl, -⟩
  · exact OwnStep.count_le hm hinv hy
  · exact Nat.le_of_eq (by rw [hg])
  · obtain ⟨-, -, -, -, -, -, -, -, hL, -⟩ := hl.facts
    exact Nat.le_of_eq (by rw [hL])
  · obtain ⟨-, -, -, -, -, -, -, hL, -⟩ := hl.facts
    rw [hL, List.count_append]; omega

/-- **The call's own step attributing it no writer keeps a holder it does
not touch** (`OwnStep.keepHolder`; a passed test's record, a checked
landing or a stale skip at another object leaves it as it was). No window of the call's open at either end (`GRunS.Seq.noWin`). -/
theorem OwnStepS.nil_keepHolderNoWin (h : OwnStepS A Ψ Q Q tid (fun _ => False) hf c p s s')
    (hw : s.callWin = none) (hw' : s'.callWin = none)
    (hd : Discipline Q hf s) {q : Nat} (hx : Holder s q) (hc : c q = 0) (hp : p q = 0)
    (hH : s'.g.V.heap q = s.g.V.heap q) : Holder s' q := by
  rcases h.nil_cases hw hw' with ⟨r, r', hm⟩ | ⟨b, hg, hmine, -, -, rfl, rfl⟩ | ⟨b, n, hl, rfl, rfl, hmine⟩ |
      ⟨b, n, hl, rfl, rfl, hmine⟩
  · exact OwnStep.keepHolder hm (DisciplineP.withRd hd r) hx hc
      hp hH
  · exact hx.frame (by rw [hg]) (fun y oy hy => ⟨oy, by rw [hg] at hy; exact hy, rfl⟩) (by rw [hg])
      (by rw [hmine]) (fun x _ => by rw [hg])
  · obtain ⟨hoth, hself, hheld, -, -, -, -, -, hL, -⟩ := hl.facts
    have hqb : q ≠ b := by
      rintro rfl
      obtain ⟨⟨⟨o, ho, hrc⟩, -⟩, -⟩ := hx
      have := (hself o ho).2.1
      omega
    refine hx.frame (hoth q hqb) (fun y oy hy => ?_) ?_ ?_ (fun x _ => by rw [hL])
    · obtain ⟨o, ho, he, -⟩ := hl.heap_back hy
      exact ⟨o, ho, he⟩
    · rw [hheld]; simp [hqb]
    · rw [hmine]; simp [hqb]
  · obtain ⟨hheap, hheld, -, -, -, -, -, hL, -⟩ := hl.facts
    simp only at hp
    refine hx.frame (by rw [hheap]) (fun y oy hy => ⟨oy, by rw [hheap] at hy; exact hy, rfl⟩)
      (by rw [hheld]; simp only; rw [hp, Nat.add_zero]) (by rw [hmine]; simp only; rw [hp, Nat.add_zero]) (fun x hx' => ?_)
    have h0 : (List.replicate n (InFlight.skippedInc b)).count x = 0 := by
      rw [List.count_eq_zero]
      intro hm
      rw [List.eq_of_mem_replicate hm] at hx'
      by_cases hqb : q = b
      · subst hqb
        simp only [↓reduceIte] at hp
        subst hp
        simp at hm
      · rcases hx' with h1 | h1
        · exact hqb h1.symm
        · cases h1
    rw [hL, List.count_append, h0, Nat.add_zero]

/-- **The call's own step attributing it no writer: an object it
allocates whose one reference it holds is a holder of its**
(`OwnStep.newHolder`: no other form allocates). No window of the call's open at either end (`GRunS.Seq.noWin`). -/
theorem OwnStepS.nil_newHolderNoWin (h : OwnStepS A Ψ Q Q tid (fun _ => False) hf c p s s')
    (hw : s.callWin = none) (hw' : s'.callWin = none)
    (hd : Discipline Q hf s) {q : Nat} {o' : Obj} (hq0 : s.g.V.heap q = none)
    (hq1 : s'.g.V.heap q = some o') (hrc : o'.1.rc = 1) (hp : p q = 1) : Holder s' q := by
  rcases h.nil_cases hw hw' with ⟨r, r', hm⟩ | ⟨b, hg, -⟩ | ⟨b, n, hl, -⟩ | ⟨b, n, hl, -⟩
  · exact OwnStep.newHolder hm (DisciplineP.withRd hd r) hq0 hq1
      hrc hp
  · rw [hg] at hq1
    change s.g.V.heap q = some o' at hq1
    rw [hq0] at hq1; cases hq1
  · rw [(hl.none_iff' q).mpr hq0] at hq1; cases hq1
  · rw [hl.heap_eq, hq0] at hq1; cases hq1

end NoWriter

/-- **Another thread's step at no writer of the call's keeps the call's
holders**, unchanged, **and every ledger entry that discounts no edge and
is no acquisition in flight** (`OtherStep.keepHolder`,
`OtherStep.count_le`, over `OtherStepT.legacy`'s forms; a writer's
partial landing writes an object at a negative count, never a holder). -/
theorem OtherStepT.nil_frame {Ψ : RetPolicy} {Q : Nat → Prop} {t : Nat} {cw : Nat → Prop}
    {hf c p : Nat → Nat} {s s' : RunState} (h : OtherStepT A Ψ Q (fun _ => False) t cw hf c p s s')
    (hd : Discipline Q hf s) :
    (∀ q, Holder s q → Holder s' q ∧ s'.g.V.heap q = s.g.V.heap q) ∧
      (∀ y : InFlight, y.src = none → (∀ r b, y ≠ .edgeInc r b) → (∀ b, y ≠ .incPending b) →
        s.g.L.count y ≤ s'.g.L.count y) := by
  have hwf : ∀ w ∈ s.g.writers, w.dst ∉ s.g.D ∧ ¬ s.g.Reserved w.dst := fun w hw =>
    ⟨(hd.pendingEdge.wf w hw).notD, (hd.pendingEdge.wf w hw).notReserved⟩
  rcases h.legacy hwf with hP | ⟨s₂, -, hP₁, hP₂, -⟩ | ⟨t', w, b, k, -, hl⟩
  · exact ⟨fun q hq => OtherStep.keepHolder hP hd hq, fun y hy he hi => OtherStep.count_le hP hd hy he hi⟩
  · have hd₂ := (OtherStep.discipline hP₁ hd).2.1
    refine ⟨fun q hq => ?_, fun y hy he hi =>
      Nat.le_trans (OtherStep.count_le hP₁ hd hy he hi) (OtherStep.count_le hP₂ hd₂ hy he hi)⟩
    obtain ⟨h1, e1⟩ := OtherStep.keepHolder hP₁ hd hq
    obtain ⟨h2, e2⟩ := OtherStep.keepHolder hP₂ hd₂ h1
    exact ⟨h2, e2.trans e1⟩
  · obtain ⟨hoth, hself, hheld, -⟩ := hl.facts
    refine ⟨fun q hq => ?_, fun y _ he _ => Nat.le_of_eq (hl.count_L (he _ _)).symm⟩
    have hqb : q ≠ b := by
      rintro rfl
      obtain ⟨⟨⟨o, ho, hrc⟩, -⟩, -⟩ := hq
      have := (hself o ho).2.1
      omega
    have e := hoth q hqb
    refine ⟨hq.frame e (fun y oy hy => ?_) (by rw [hheld]) (by rw [h.mine_eq])
      (fun x hx => hl.count_L ?_), e⟩
    · obtain ⟨o, ho, he, -⟩ := hl.heap_back hy
      exact ⟨o, ho, he⟩
    · rintro rfl
      rcases hx with hx | hx
      · exact hqb hx.symm
      · cases hx

/-! ## A multi-threaded count kept multi-threaded -/

/-- `a`'s count multi-threaded, above `LEAN_RC_STUCK_ST` (not trusted: a
proof device). -/
def GState.MtBand (g : GState) (a : Nat) : Prop :=
  ∃ o, g.V.heap a = some o ∧ Layout.rcStuckSt < o.1.rc ∧ o.1.rc < 0

/-- A move `Rely` allows keeps a protected count multi-threaded. -/
theorem GState.MtBand.rely {Q : Nat → Prop} {held : Nat → Nat} {g g' : GState} {a : Nat}
    (hb : g.MtBand a) (hq : Q a) (hr : Rely Q held g.V.heap g'.V.heap) (hlive : (g'.V.heap a).isSome) :
    g'.MtBand a := by
  obtain ⟨o, ho, h1, h2⟩ := hb
  obtain ⟨o', ho'⟩ := Option.isSome_iff_exists.mp hlive
  have hc := ((hr a hq).2 o o' ho ho').2
  unfold RelyCount at hc
  split at hc
  · exact ⟨o', ho', hc.1, hc.2.1⟩
  · next hn => exact absurd ⟨h1, h2⟩ hn

/-- **A checked landing leaves its count above `LEAN_RC_STUCK_ST`**: the
increment does (`mtMove_incRefN`), and so does each pass making a skip a
write, by its guard (`IncAdjust.pass`, `IncAdjusts.rc_bound`), the guard
the headroom premise justifies (`IncAdjust.guard_of_headroom`). -/
theorem CheckedLand.stuck_lt {t b n : Nat} {g g' : GState} (h : CheckedLand A t b n g g') {o' : Obj}
    (ho' : g'.V.heap b = some o') : Layout.rcStuckSt < o'.1.rc := by
  have hn := h.2.1
  obtain ⟨o, ho, h0, h1⟩ := h.2.2.2.1
  obtain ⟨s₂, ⟨g₁, hp, ha, -⟩, -, -, e⟩ := h.envStale
  subst e
  obtain ⟨o₁, -, ho₁, hi, -⟩ := CheckedLand.prim_inc rfl rfl hn hp.1
  rw [ho] at ho₁; cases ho₁
  obtain ⟨o₂, hb, hV, -⟩ := hi
  rw [ho] at hb; cases hb
  have hg : g₁.V.heap b = some ({ o.1 with rc := incRefN o.1.rc n }, o.2) := by
    rw [hV]; simp [LeanHeap.setRc, ho]
  obtain ⟨-, hm₁, -⟩ := mtMove_incRefN o.1.rc n h0
  have hb₁ : Layout.rcStuckSt < incRefN o.1.rc n := by
    rcases hm₁ with hm₁ | hm₁
    · rw [hm₁]; exact h1
    · exact hm₁
  rcases ha.rc_bound b hg ho' with rfl | ⟨-, -, hs, -⟩
  · exact hb₁
  · exact hs

/-- A checked landing keeps a count multi-threaded. -/
theorem CheckedLand.mtBand {t b n a : Nat} {g g' : GState} (h : CheckedLand A t b n g g')
    (hb : g.MtBand a) : g'.MtBand a := by
  obtain ⟨hoth, hself, -⟩ := h.facts
  obtain ⟨o, ho, h1, h2⟩ := hb
  by_cases e : a = b
  · subst e
    have hs := hself o ho
    exact ⟨_, hs.1, h.stuck_lt hs.1, by dsimp only; omega⟩
  · exact ⟨o, by rw [hoth a e]; exact ho, h1, h2⟩

section NoWriterBand

variable {Ψ : RetPolicy} {Q : Nat → Prop} {tid : Nat} {hf c p : Nat → Nat} {s s' : RunState}

/-- **The call's own step attributing it no writer writes no protected
count it finds single-threaded** (`OwnStep.stQ`), at the call's window
closed at one end (`hw`): a get there opens or closes its window, writing
only its ref's slot, which the call does not protect (`OwnGet.notQ`); the
other arms run with the window closed (`OwnStepS.noWin_of_not_get`). -/
theorem OwnStepS.nil_stQ (h : OwnStepS A Ψ Q Q tid (fun _ => False) hf c p s s')
    (hw : s.callWin = none ∨ s'.callWin = none) :
    ∀ x o, Q x → s.g.V.heap x = some o → 0 < o.1.rc → s'.g.V.heap x = s.g.V.heap x := by
  intro x o hx ho hpos
  by_cases hg : ∃ r w, OwnGet A Q tid (fun _ => False) hf c p s s' r w
  · -- a get's opening or restore writes only its receiver's slot, and the
    -- receiver is not protected (`OwnGet.notQ`); its advance has the window
    -- open at both ends
    obtain ⟨r, w, g⟩ := hg
    obtain ⟨cg, pg, hst⟩ := g.step
    have hxr : x ≠ r := fun e => g.notQ (e ▸ hx)
    rcases g.phase with ⟨-, -, -, l, e, -⟩ | ⟨e₁, e₂, -⟩ | ⟨-, -, -, l, hm, e, -⟩
    · obtain ⟨hh, size, -, -, -, -, -, -, -, -, hV, -⟩ := hst.open_inv e
      rw [hV]; simp [LeanHeap.set, hxr]
    · rcases hw with hw | hw
      · rw [hw] at e₁; cases e₁
      · rw [hw] at e₂; cases e₂
    · obtain ⟨hh, size, -, -, -, -, hV, -⟩ := hst.close_inv hm e
      rw [hV]; simp [LeanHeap.set, hxr]
  obtain ⟨hw, hw'⟩ := h.noWin_of_not_get fun r w g => hg ⟨r, w, g⟩
  rcases h.nil_cases hw hw' with ⟨r, r', hm⟩ | ⟨b, hg, -⟩ | ⟨b, n, hl, -⟩ | ⟨b, n, hl, -⟩
  · exact OwnStep.stQ hm x o hx ho hpos
  · rw [hg]
  · obtain ⟨hoth, hself, -⟩ := hl.facts
    by_cases e : x = b
    · subst e; have := (hself o ho).2.1; omega
    · exact hoth x e
  · rw [hl.heap_eq]

/-- **The call's own step attributing it no writer keeps a protected count
multi-threaded** (`Rely` for a legacy step, `CheckedLand.mtBand`, the heap
kept by a test or a stale skip). No window of the call's open at either end (`GRunS.Seq.noWin`). -/
theorem OwnStepS.nil_mtBandNoWin (h : OwnStepS A Ψ Q Q tid (fun _ => False) hf c p s s')
    (hw : s.callWin = none) (hw' : s'.callWin = none)
    (hd : Discipline Q hf s) {a : Nat} (hQ : Q a) (hb : s.g.MtBand a) : s'.g.MtBand a := by
  rcases h.nil_cases hw hw' with ⟨r, r', hm⟩ | ⟨b, hg, -⟩ | ⟨b, n, hl, -⟩ | ⟨b, n, hl, -⟩
  · obtain ⟨hr, hd', -⟩ :=
      OwnStep.discipline hm (DisciplineP.withRd hd r)
    exact hb.rely hQ hr (hd'.present a hQ)
  · rw [hg]; exact hb
  · exact hl.mtBand hb
  · obtain ⟨o, ho, h1, h2⟩ := hb
    exact ⟨o, by rw [hl.heap_eq]; exact ho, h1, h2⟩

end NoWriterBand

/-- **Another thread's step keeps a protected count multi-threaded**
(`Rely` for its legacy forms; a writer's partial landing is a checked
landing, `WriterLand`, then its slots' take, which keeps the view). -/
theorem OtherStepT.nil_mtBand {Ψ : RetPolicy} {Q : Nat → Prop} {t : Nat} {cw : Nat → Prop}
    {hf c p : Nat → Nat} {s s' : RunState} (h : OtherStepT A Ψ Q (fun _ => False) t cw hf c p s s')
    (hd : Discipline Q hf s) {a : Nat} (hQ : Q a) (hb : s.g.MtBand a) : s'.g.MtBand a := by
  have hwf : ∀ w ∈ s.g.writers, w.dst ∉ s.g.D ∧ ¬ s.g.Reserved w.dst := fun w hw =>
    ⟨(hd.pendingEdge.wf w hw).notD, (hd.pendingEdge.wf w hw).notReserved⟩
  rcases h.legacy hwf with hP | ⟨s₂, -, hP₁, hP₂, -⟩ | ⟨t', w, b, k, -, hl⟩
  · obtain ⟨hr, hd', -⟩ := OtherStep.discipline hP hd
    exact hb.rely hQ hr (hd'.present a hQ)
  · obtain ⟨hr₁, hd₂, -⟩ := OtherStep.discipline hP₁ hd
    obtain ⟨hr₂, hd', -⟩ := OtherStep.discipline hP₂ hd₂
    exact (hb.rely hQ hr₁ (hd₂.present a hQ)).rely hQ hr₂ (hd'.present a hQ)
  · obtain ⟨-, s₁, hcl, htake⟩ := hl
    obtain ⟨o, ho, h1, h2⟩ := hcl.mtBand hb
    exact ⟨o, by rw [htake.1]; exact ho, h1, h2⟩

/-! ## Along the run -/

section Run

variable {Ψ : RetPolicy} {Q₀ Q P : Nat → Prop} {tid : Nat} {hf : Nat → Nat} {a : Nat}
  {s₀ : RunState} {S₀ : List Nat} {n₀ : Nat} {k₀ : Bool}

/-- The run's trace ends at its state. -/
theorem TempRunS.last_eq {tr : List RunStep} {log : List TempEv} {S : List Nat} {n : Nat} {k : Bool}
    {s : RunState} (h : TempRunS A Ψ Q₀ Q P tid hf a s₀ S₀ n₀ k₀ tr log S n k s) :
    RunStep.last s₀ tr = s := by
  induction h <;> first | rfl | exact RunStep.last_append _ _ _

/-- **The sequencing witness at the call's own step attributing it no
writer, from no writer of the call's, over `DisciplineS`**: the discipline
after it, still no writer of the call's (`DisciplineS.ownStepS`). -/
theorem TempRunS.ownSeqS {tr : List RunStep} {c p : Nat → Nat} {s s' : RunState}
    (hseq : GRunS.Seq A Ψ Q Q (fun _ => False) tid hf [] s₀ (tr ++ [⟨true, c, p, s'⟩]))
    (hl : RunStep.last s₀ tr = s) (hW : GRunS.endW [] s₀ tr = [])
    (hs : OwnStepS A Ψ Q Q tid (fun _ => False) hf c p s s')
    (hd : DisciplineS Q (fun _ => False) hf [] s) :
    DisciplineS Q (fun _ => False) hf [] s' ∧ GRunS.endW [] s₀ (tr ++ [⟨true, c, p, s'⟩]) = [] := by
  obtain ⟨-, h₂⟩ := GRunS.Seq.append_iff.mp hseq
  rw [hW, hl] at h₂
  have hcw : s.g.callW [] s'.g = [] := GState.callW_nil (hs.nil_noStart hd.inv)
  refine ⟨?_, by rw [GRunS.endW_append, hW, hl]; exact hcw⟩
  cases h₂ with
  | own step _ _ _ _ =>
    have hdS := DisciplineS.ownStepS hd step (fun _ h => h) (fun _ h h' => absurd h h')
    rw [hcw] at hdS
    exact hdS

/-- The sequencing witness at the call's own step attributing it no
writer, from no writer of the call's, the call's window closed after it:
the discipline after it, still no writer of the call's
(`TempRunS.ownSeqS`). The start is a state of `DisciplineS`
(`DisciplineP.cases_win`): at a window open there on a ref with no record
the call's loan funds, the call's own step would be its get
(`OwnStepS.win`), which advances or closes a record its loan funds
(`OwnGet.phase`). So a get closing a window the call opened, funded, is
covered, its start a state of `Discipline` when no record is call-lent
(a `.persistent` lender). -/
theorem TempRunS.ownSeq {tr : List RunStep} {c p : Nat → Nat} {s s' : RunState}
    (hseq : GRunS.Seq A Ψ Q Q (fun _ => False) tid hf [] s₀ (tr ++ [⟨true, c, p, s'⟩]))
    (hl : RunStep.last s₀ tr = s) (hW : GRunS.endW [] s₀ tr = [])
    (hs : OwnStepS A Ψ Q Q tid (fun _ => False) hf c p s s')
    (hw' : s'.callWin = none) (hd : Discipline Q hf s) :
    Discipline Q hf s' ∧ GRunS.endW [] s₀ (tr ++ [⟨true, c, p, s'⟩]) = [] := by
  rcases DisciplineP.cases_win hd with hdS | ⟨x, hx, h0⟩
  · obtain ⟨h₁, h₂⟩ := TempRunS.ownSeqS hseq hl hW hs hdS
    exact ⟨(DisciplineS.iff_nil hw').mp h₁, h₂⟩
  · exfalso
    obtain ⟨-, h₂⟩ := GRunS.Seq.append_iff.mp hseq
    rw [hW, hl] at h₂
    cases h₂ with
    | own step _ _ _ _ =>
      obtain ⟨x', w, g⟩ := step.win (.inl (by simp [hx]))
      rcases g.phase with ⟨e, -⟩ | ⟨e, -, -, _, _, _, hm, -, -, hcl⟩ | ⟨e, -, -, _, hm, -, hcl⟩
      · rw [hx] at e; cases e
      · rw [hx] at e; cases e
        exact h0 _ _ _ hm hcl
      · rw [hx] at e; cases e
        exact h0 _ _ _ hm hcl

/-- **The sequencing witness at another thread's step, from no writer of
the call's, over `DisciplineS`**: the discipline after it
(`DisciplineS.otherStepT`), still no writer of the call's, the call's
references and window kept. -/
theorem TempRunS.envSeqS {tr : List RunStep} {c p : Nat → Nat} {s s' : RunState}
    (hseq : GRunS.Seq A Ψ Q Q (fun _ => False) tid hf [] s₀ (tr ++ [⟨false, c, p, s'⟩]))
    (hl : RunStep.last s₀ tr = s) (hW : GRunS.endW [] s₀ tr = [])
    (hd : DisciplineS Q (fun _ => False) hf [] s) :
    DisciplineS Q (fun _ => False) hf [] s' ∧ GRunS.endW [] s₀ (tr ++ [⟨false, c, p, s'⟩]) = [] ∧
      s'.mine = s.mine ∧ s'.callWin = s.callWin := by
  obtain ⟨-, h₂⟩ := GRunS.Seq.append_iff.mp hseq
  rw [hW, hl] at h₂
  cases h₂ with
  | env step _ =>
    have hdS := DisciplineS.otherStepT step hd
    rw [GState.keepW_nil] at hdS
    exact ⟨hdS, by rw [GRunS.endW_append, hW, hl]; exact GState.keepW_nil _, step.mine_eq,
      step.callWin⟩

/-- **A step of the other threads with the call's window closed at both
ends**: the same step (`OtherStepT` reads the window only in `callWin` and
`callWinRec`; not trusted, a field copy). -/
theorem OtherStepT.closeWin {Ψ : RetPolicy} {Q P : Nat → Prop} {t : Nat} {cw : Nat → Prop}
    {hf c p : Nat → Nat} {s s' : RunState} (h : OtherStepT A Ψ Q P t cw hf c p s s') :
    OtherStepT A Ψ Q P t cw hf c p { s with callWin := none } { s' with callWin := none } where
  step := h.step
  notCall := h.notCall
  notPending := h.notPending
  mine_eq := h.mine_eq
  access := h.access
  stores := h.stores
  notHeld := h.notHeld
  visibleGain := h.visibleGain
  mineTok_eq := h.mineTok_eq
  hfTok_eq := h.hfTok_eq
  tokens := h.tokens
  staleRule := h.staleRule
  reserved := h.reserved
  newReserved := h.newReserved
  writerFrame := h.writerFrame
  callMarks := h.callMarks
  pend_eq := h.pend_eq
  pendFrame := h.pendFrame
  callChecks := h.callChecks
  callWriters := h.callWriters
  checkAccess := h.checkAccess
  callWin := rfl
  callWinRec _ e := by cases e
  noCallLoan := h.noCallLoan

/-- **The sequencing witness at another thread's step, from no writer of
the call's**: the discipline after it (`DisciplineS.otherStepT`, at the
states with the call's window closed: the discipline reads no window,
`DisciplineP.setWin`, and the step is the same, `OtherStepT.closeWin`),
still no writer of the call's, the holders and the ledger's skips kept
(`OtherStepT.nil_frame`). -/
theorem TempRunS.envSeq {tr : List RunStep} {c p : Nat → Nat} {s s' : RunState}
    (hseq : GRunS.Seq A Ψ Q Q (fun _ => False) tid hf [] s₀ (tr ++ [⟨false, c, p, s'⟩]))
    (hl : RunStep.last s₀ tr = s) (hW : GRunS.endW [] s₀ tr = []) (hd : Discipline Q hf s) :
    Discipline Q hf s' ∧ GRunS.endW [] s₀ (tr ++ [⟨false, c, p, s'⟩]) = [] ∧
      (∀ q, Holder s q → Holder s' q ∧ s'.g.V.heap q = s.g.V.heap q) ∧
      (∀ y : InFlight, y.src = none → (∀ r b, y ≠ .edgeInc r b) → (∀ b, y ≠ .incPending b) →
        s.g.L.count y ≤ s'.g.L.count y) ∧ s'.mine = s.mine := by
  obtain ⟨-, h₂⟩ := GRunS.Seq.append_iff.mp hseq
  rw [hW, hl] at h₂
  cases h₂ with
  | env step _ =>
    have hdS := DisciplineS.otherStepT step.closeWin
      ((DisciplineS.iff_nil (s := { s with callWin := none }) rfl).mpr (hd.setWin none))
    rw [GState.keepW_nil] at hdS
    have hd' := ((DisciplineS.iff_nil (s := { s' with callWin := none }) rfl).mp hdS).setWin s'.callWin
    exact ⟨hd', by rw [GRunS.endW_append, hW, hl]; exact GState.keepW_nil _, (step.nil_frame hd).1,
      (step.nil_frame hd).2, step.mine_eq⟩

/-- **The call's references along a labelled run over the split steps**,
at any discipline or none: the call holds its open temporaries held
directly beside the references it held at the start, and the holders stay
other than `a` (`OwnStepS.nil_mine`, `nil_consumed`, which cover its get;
another thread's step keeps the call's references). -/
theorem TempRunS.mine_le {tr : List RunStep} {log : List TempEv} {S : List Nat}
    {n : Nat} {k : Bool} {s : RunState}
    (h : TempRunS A Ψ Q₀ Q P tid hf a s₀ S₀ n₀ k₀ tr log S n k s) (hS₀ : ∀ q ∈ S₀, q ≠ a) :
    s₀.mine a + n ≤ s.mine a + n₀ ∧ ∀ q ∈ S, q ≠ a := by
  induction h with
  | done => exact ⟨by omega, hS₀⟩
  | @incImm tr log S n s s' c p o _ hs _ hc hp _ ih =>
    obtain ⟨hm, hS⟩ := ih
    refine ⟨?_, hS⟩
    rw [hs.nil_mine]; simp only [hc, hp, single_self]; omega
  | @incCheck tr log S n s s' c p _ hs hx hrec ih =>
    obtain ⟨hm, hS⟩ := ih
    obtain ⟨rfl, rfl⟩ := hx.check_cp hrec
    exact ⟨by rw [hs.nil_mine]; simpa using hm, hS⟩
  | @incLand tr log S n s s' c p _ hs _ hc hp ih =>
    obtain ⟨hm, hS⟩ := ih
    refine ⟨?_, hS⟩
    rw [hs.nil_mine]; simp only [hc, hp, single_self]; omega
  | @incStale tr log S n s s' c p _ hs _ hc hp ih =>
    obtain ⟨hm, hS⟩ := ih
    refine ⟨?_, hS⟩
    rw [hs.nil_mine]; simp only [hc, hp, single_self]; omega
  | @dec tr log S n s s' c p o _ hs hc hp _ _ _ ih =>
    obtain ⟨hm, hS⟩ := ih
    have h1 := hs.nil_consumed a
    rw [hc, single_self] at h1
    refine ⟨?_, hS⟩
    rw [hs.nil_mine]; simp only [hc, hp, single_self]; omega
  | @own tr log S n s s' c p _ hs hca _ ih =>
    obtain ⟨hm, hS⟩ := ih
    refine ⟨?_, hS⟩
    rw [hs.nil_mine]; simp only [hca]; omega
  | @env tr log S n k s s' c p _ hs ih =>
    obtain ⟨hm, hS⟩ := ih
    obtain ⟨cw, hs⟩ := hs
    exact ⟨by rw [hs.mine_eq]; exact hm, hS⟩
  | @store tr log S n k q s s' c p o' _ hs hal hqa hq0 hq1 hk _ _ ih =>
    obtain ⟨hm, hS⟩ := ih
    obtain ⟨-, hc, hp, -, -⟩ := hal.adopt_new hq0 hq1
    have h1 := hs.nil_consumed a
    rw [hc, hk] at h1
    refine ⟨?_, fun q' hq' => ?_⟩
    · rw [hs.nil_mine]; simp only [hc, hp, hk, single_ne (Ne.symm hqa)]; omega
    · rcases List.mem_cons.mp hq' with rfl | hq'
      · exact hqa
      · exact hS q' hq'
  | @retire tr log S n q s s' c p o _ hs hqS hc _ _ hp _ ih =>
    obtain ⟨hm, hS⟩ := ih
    have hqa := hS q hqS
    refine ⟨?_, fun q' h' => hS q' (List.mem_of_mem_erase h')⟩
    rw [hs.nil_mine]; simp only [hc, hp, single_ne (Ne.symm hqa)]; omega
  | @dropStored tr log S n q s s' c p o oa _ hs hqS hc hp _ _ _ _ _ _ _ ih =>
    obtain ⟨hm, hS⟩ := ih
    have hqa := hS q hqS
    refine ⟨?_, fun q' h' => hS q' (List.mem_of_mem_erase h')⟩
    rw [hs.nil_mine]; simp only [hc, hp, single_ne (Ne.symm hqa)]; omega

/-- **Along a labelled run over the split steps, from a state of the
ownership discipline whose incoming holders are distinct holders other
than `a` (`hS₀`), sequenced from no writer of the call's** (the
statement of `TempRun.inv`, the events' entries for the counts' ones):
no writer of the call's at any cut, the discipline holds, the
temporaries' skips are entries of the ledger, the call holds its open
temporaries held directly beside the references it held at the start,
the open temporaries are those held directly and the holders' slots to
`a`, and the holders stay the call's. With no window of the call's open at any cut (`RunStep.NoWin`, which
every run without the call's get satisfies, `GRunS.Seq.noWin`); the
statement with the window closed at the end only: `TempRunS.invW`
(TempRunOnEmbed.lean). -/
theorem TempRunS.invWNoWin {tr : List RunStep} {log : List TempEv} {S : List Nat} {n : Nat} {k : Bool}
    {s : RunState} (h : TempRunS A Ψ Q Q (fun _ => False) tid hf a s₀ S₀ n₀ k₀ tr log S n k s)
    (hd : Discipline Q hf s₀) (hS₀ : S₀.Nodup ∧ ∀ q ∈ S₀, Holder s₀ q ∧ q ≠ a) :
    RunStep.NoWin s₀ tr → GRunS.Seq A Ψ Q Q (fun _ => False) tid hf [] s₀ tr →
    GRunS.endW [] s₀ tr = [] ∧ Discipline Q hf s ∧
      (∀ y, (tempEvSkips a log).count y ≤ s.g.L.count y) ∧
      s₀.mine a + n ≤ s.mine a + n₀ ∧
      tempExcess (log.map TempEv.kind) + n₀ + edgesFrom s₀.g.V.heap S₀ a =
        n + edgesFrom s.g.V.heap S a ∧
      S.Nodup ∧ ∀ q ∈ S, Holder s q ∧ q ≠ a := by
  induction h with
  | done => intro _ _; exact ⟨rfl, hd, by simp [tempEvSkips], by omega, by simp [tempExcess], hS₀⟩
  | @incImm tr log S n s s' c p o hr hs hx hc hp ho ih =>
    intro hnw hseq
    obtain ⟨hnw₁, hw, hw'⟩ := hnw.split hr.last_eq
    obtain ⟨hW, hd', hT, hm, hE, hN, hS⟩ := ih hnw₁ (GRunS.Seq.append_iff.mp hseq).1
    obtain ⟨hd'', hW'⟩ := TempRunS.ownSeq hseq hr.last_eq hW hs hw' hd'
    obtain ⟨hH, hL⟩ := hx.incOne hc hp ho
    have hkeep : ∀ q ∈ S, s'.g.V.heap q = s.g.V.heap q := fun q hq => by
      rw [hH]; simp [LeanHeap.setRc, (hS q hq).2]
    refine ⟨hW', hd'', fun y => ?_, ?_, ?_, hN, fun q hq => ⟨?_, (hS q hq).2⟩⟩
    · rw [tempEvSkips_append, tempEvSkips_singleton, hL, List.count_append, List.count_append]
      have := hT y
      have := tempEvEntry_ofInc_count_le a o.1.rc y
      omega
    · rw [hs.nil_mine]; simp only [hc, hp, single_self]; omega
    · rw [edgesFrom_of_eq hkeep, List.map_append, tempExcess_append]
      simp [tempExcess, TempEv.ofInc_kind] at hE ⊢; omega
    · exact hs.nil_keepHolderNoWin hw hw' hd' (hS q hq).1 (hc q) (by rw [hp, single_ne (hS q hq).2]) (hkeep q hq)
  | @incCheck tr log S n s s' c p hr hs hx hrec ih =>
    intro hnw hseq
    obtain ⟨hnw₁, hw, hw'⟩ := hnw.split hr.last_eq
    obtain ⟨hW, hd', hT, hm, hE, hN, hS⟩ := ih hnw₁ (GRunS.Seq.append_iff.mp hseq).1
    obtain ⟨hd'', hW'⟩ := TempRunS.ownSeq hseq hr.last_eq hW hs hw' hd'
    have hg := (hx.check_frame hrec).1
    obtain ⟨rfl, rfl⟩ := hx.check_cp hrec
    refine ⟨hW', hd'', fun y => by rw [hg]; exact hT y, by rw [hs.nil_mine]; simpa using hm,
      by rw [edgesFrom_of_eq (H := s.g.V.heap) (H' := s'.g.V.heap) fun q _ => by rw [hg]]; exact hE, hN,
      fun q hq => ⟨hs.nil_keepHolderNoWin hw hw' hd' (hS q hq).1 rfl rfl (by rw [hg]), (hS q hq).2⟩⟩
  | @incLand tr log S n s s' c p hr hs hl hc hp ih =>
    intro hnw hseq
    obtain ⟨hnw₁, hw, hw'⟩ := hnw.split hr.last_eq
    obtain ⟨hW, hd', hT, hm, hE, hN, hS⟩ := ih hnw₁ (GRunS.Seq.append_iff.mp hseq).1
    obtain ⟨hd'', hW'⟩ := TempRunS.ownSeq hseq hr.last_eq hW hs hw' hd'
    obtain ⟨hoth, -, -, -, -, -, -, -, hL, -⟩ := hl.facts
    have hkeep : ∀ q ∈ S, s'.g.V.heap q = s.g.V.heap q := fun q hq => hoth q (hS q hq).2
    refine ⟨hW', hd'', fun y => ?_, ?_, ?_, hN, fun q hq => ⟨?_, (hS q hq).2⟩⟩
    · rw [tempEvSkips_append, tempEvSkips_singleton, hL]
      simpa [tempEvEntry] using hT y
    · rw [hs.nil_mine]; simp only [hc, hp, single_self]; omega
    · rw [edgesFrom_of_eq hkeep, List.map_append, tempExcess_append]
      simp [tempExcess, TempEv.kind] at hE ⊢; omega
    · exact hs.nil_keepHolderNoWin hw hw' hd' (hS q hq).1 (hc q) (by rw [hp, single_ne (hS q hq).2]) (hkeep q hq)
  | @incStale tr log S n s s' c p hr hs hl hc hp ih =>
    intro hnw hseq
    obtain ⟨hnw₁, hw, hw'⟩ := hnw.split hr.last_eq
    obtain ⟨hW, hd', hT, hm, hE, hN, hS⟩ := ih hnw₁ (GRunS.Seq.append_iff.mp hseq).1
    obtain ⟨hd'', hW'⟩ := TempRunS.ownSeq hseq hr.last_eq hW hs hw' hd'
    obtain ⟨hheap, -, -, -, -, -, -, hL, -⟩ := hl.facts
    have hkeep : ∀ q ∈ S, s'.g.V.heap q = s.g.V.heap q := fun q _ => by rw [hheap]
    refine ⟨hW', hd'', fun y => ?_, ?_, ?_, hN, fun q hq => ⟨?_, (hS q hq).2⟩⟩
    · have e : tempEvEntry a (.inc true) = List.replicate 1 (.skippedInc a) := rfl
      rw [tempEvSkips_append, tempEvSkips_singleton, hL, e, List.count_append, List.count_append]
      have := hT y; omega
    · rw [hs.nil_mine]; simp only [hc, hp, single_self]; omega
    · rw [edgesFrom_of_eq hkeep, List.map_append, tempExcess_append]
      simp [tempExcess, TempEv.kind] at hE ⊢; omega
    · exact hs.nil_keepHolderNoWin hw hw' hd' (hS q hq).1 (hc q) (by rw [hp, single_ne (hS q hq).2]) (hkeep q hq)
  | @dec tr log S n s s' c p o hr hs hc hp _ hH hL ih =>
    intro hnw hseq
    obtain ⟨hnw₁, hw, hw'⟩ := hnw.split hr.last_eq
    obtain ⟨hW, hd', hT, hm, hE, hN, hS⟩ := ih hnw₁ (GRunS.Seq.append_iff.mp hseq).1
    obtain ⟨hd'', hW'⟩ := TempRunS.ownSeq hseq hr.last_eq hW hs hw' hd'
    have h1 := hs.nil_consumed a
    rw [hc, single_self] at h1
    obtain ⟨rc', -, hH⟩ := hH
    have hkeep : ∀ q ∈ S, s'.g.V.heap q = s.g.V.heap q := fun q hq => by
      rw [hH]; simp [LeanHeap.setRc, (hS q hq).2]
    refine ⟨hW', hd'', fun y => ?_, ?_, ?_, hN, fun q hq => ⟨?_, (hS q hq).2⟩⟩
    · have e : tempEvEntry a (.dec o.1.rc) = tempEntry a o.1.rc false := rfl
      rw [tempEvSkips_append, tempEvSkips_singleton, hL, e, List.count_append, List.count_append]
      have := hT y; omega
    · rw [hs.nil_mine]; simp only [hc, hp, single_self]; omega
    · rw [edgesFrom_of_eq hkeep, List.map_append, tempExcess_append]
      simp [tempExcess, TempEv.kind] at hE ⊢; omega
    · exact hs.nil_keepHolderNoWin hw hw' hd' (hS q hq).1 (by rw [hc, single_ne (hS q hq).2]) (hp q) (hkeep q hq)
  | @own tr log S n s s' c p hr hs hca hfr ih =>
    intro hnw hseq
    obtain ⟨hnw₁, hw, hw'⟩ := hnw.split hr.last_eq
    obtain ⟨hW, hd', hT, hm, hE, hN, hS⟩ := ih hnw₁ (GRunS.Seq.append_iff.mp hseq).1
    obtain ⟨hd'', hW'⟩ := TempRunS.ownSeq hseq hr.last_eq hW hs hw' hd'
    refine ⟨hW', hd'', tempEvSkips_count_le hT fun y hy _ _ => hs.nil_count_le (.inl hw) hd'.inv hy, ?_, ?_, hN,
      fun q hq => ⟨hs.nil_keepHolderNoWin hw hw' hd' (hS q hq).1 (hfr q hq).1 (hfr q hq).2.1 (hfr q hq).2.2,
        (hS q hq).2⟩⟩
    · rw [hs.nil_mine]; simp only [hca]; omega
    · rw [edgesFrom_of_eq fun q hq => (hfr q hq).2.2]; exact hE
  | @env tr log S n k s s' c p hr _ ih =>
    intro hnw hseq
    obtain ⟨hnw₁, -, -⟩ := hnw.split hr.last_eq
    obtain ⟨hW, hd', hT, hm, hE, hN, hS⟩ := ih hnw₁ (GRunS.Seq.append_iff.mp hseq).1
    obtain ⟨hd'', hW', hk, hcount, hmine⟩ := TempRunS.envSeq hseq hr.last_eq hW hd'
    refine ⟨hW', hd'', tempEvSkips_count_le hT hcount, by rw [hmine]; exact hm, ?_, hN,
      fun q hq => ⟨(hk q (hS q hq).1).1, (hS q hq).2⟩⟩
    rw [edgesFrom_of_eq fun q hq => (hk q (hS q hq).1).2]; exact hE
  | @store tr log S n k q s s' c p o' hr hs hal hqa hq0 hq1 hk _ hfr ih =>
    intro hnw hseq
    obtain ⟨hnw₁, hw, hw'⟩ := hnw.split hr.last_eq
    obtain ⟨hW, hd', hT, hm, hE, hN, hS⟩ := ih hnw₁ (GRunS.Seq.append_iff.mp hseq).1
    obtain ⟨hrc, hc, hp, hoff, -⟩ := hal.adopt_new hq0 hq1
    obtain ⟨hd'', hW'⟩ := TempRunS.ownSeq hseq hr.last_eq hW hs hw' hd'
    have h1 := hs.nil_consumed a
    rw [hc, hk] at h1
    have hqS : q ∉ S := fun hq => by
      have := (hS q hq).1.isSome; rw [hq0] at this; cases this
    have hne : ∀ q' ∈ S, q' ≠ q := fun q' hq' e => hqS (e ▸ hq')
    refine ⟨hW', hd'', tempEvSkips_count_le hT fun y hy _ _ => hs.nil_count_le (.inl hw) hd'.inv hy, ?_, ?_,
      List.nodup_cons.mpr ⟨hqS, hN⟩, fun q' hq' => ?_⟩
    · rw [hs.nil_mine]; simp only [hc, hp, hk, single_ne (Ne.symm hqa)]; omega
    · rw [edgesFrom_cons, hq1, edgesFrom_of_eq fun q' hq' => hoff q' (hne q' hq')]
      simp only [Option.map_some, Option.getD_some, hk]
      push_cast at hE ⊢; omega
    · rcases List.mem_cons.mp hq' with rfl | hq'
      · exact ⟨hs.nil_newHolderNoWin hw hw' hd' hq0 hq1 hrc (by rw [hp, single_self]), hqa⟩
      · exact ⟨hs.nil_keepHolderNoWin hw hw' hd' (hS q' hq').1 (hfr q' hq') (by rw [hp, single_ne (hne q' hq')])
          (hoff q' (hne q' hq')), (hS q' hq').2⟩
  | @retire tr log S n q s s' c p o hr hs hqS hc ho hq0 hp hfr ih =>
    intro hnw hseq
    obtain ⟨hnw₁, hw, hw'⟩ := hnw.split hr.last_eq
    obtain ⟨hW, hd', hT, hm, hE, hN, hS⟩ := ih hnw₁ (GRunS.Seq.append_iff.mp hseq).1
    obtain ⟨hd'', hW'⟩ := TempRunS.ownSeq hseq hr.last_eq hW hs hw' hd'
    have hqa := (hS q hqS).2
    have hmem : ∀ q', q' ∈ S.erase q → q' ∈ S ∧ q' ≠ q := fun q' h' =>
      ((List.Nodup.mem_erase_iff hN).mp h').symm
    have hkeep : ∀ q' ∈ S.erase q, s'.g.V.heap q' = s.g.V.heap q' := fun q' h' =>
      hfr q' (hmem q' h').1 (hmem q' h').2
    refine ⟨hW', hd'', tempEvSkips_count_le hT fun y hy _ _ => hs.nil_count_le (.inl hw) hd'.inv hy, ?_, ?_,
      hN.erase q, fun q' h' => ?_⟩
    · rw [hs.nil_mine]; simp only [hc, hp, single_ne (Ne.symm hqa)]; omega
    · rw [edgesFrom_of_eq hkeep]
      rw [edgesFrom_erase hqS ho] at hE
      push_cast at hE ⊢; omega
    · obtain ⟨h1, h2⟩ := hmem q' h'
      refine ⟨hs.nil_keepHolderNoWin hw hw' hd' (hS q' h1).1 (by rw [hc, single_ne h2]) ?_ (hkeep q' h'),
        (hS q' h1).2⟩
      rw [hp]; exact (hS q' h1).1.refs_zero ho (hS q hqS).1.2
  | @dropStored tr log S n q s s' c p o oa hr hs hqS hc hp ho hq0 _ hfr _ _ hL ih =>
    intro hnw hseq
    obtain ⟨hnw₁, hw, hw'⟩ := hnw.split hr.last_eq
    obtain ⟨hW, hd', hT, hm, hE, hN, hS⟩ := ih hnw₁ (GRunS.Seq.append_iff.mp hseq).1
    obtain ⟨hd'', hW'⟩ := TempRunS.ownSeq hseq hr.last_eq hW hs hw' hd'
    have hqa := (hS q hqS).2
    have hmem : ∀ q', q' ∈ S.erase q → q' ∈ S ∧ q' ≠ q := fun q' h' =>
      ((List.Nodup.mem_erase_iff hN).mp h').symm
    have hkeep : ∀ q' ∈ S.erase q, s'.g.V.heap q' = s.g.V.heap q' := fun q' h' =>
      hfr q' (hmem q' h').1 (hmem q' h').2
    obtain ⟨L₂, hL, hL₂⟩ := hL
    refine ⟨hW', hd'', fun y => ?_, ?_, ?_, hN.erase q, fun q' h' => ?_⟩
    · rw [tempEvSkips_append, tempEvSkips_decLog, hL, List.count_append, List.count_append]
      have := hT y; have := hL₂ y; omega
    · rw [hs.nil_mine]; simp only [hc, hp, single_ne (Ne.symm hqa)]; omega
    · rw [edgesFrom_of_eq hkeep, List.map_append, tempExcess_append, tempExcess_decEv]
      rw [edgesFrom_erase hqS ho] at hE
      push_cast at hE ⊢; omega
    · obtain ⟨h1, h2⟩ := hmem q' h'
      exact ⟨hs.nil_keepHolderNoWin hw hw' hd' (hS q' h1).1 (by rw [hc, single_ne h2]) (hp q') (hkeep q' h'),
        (hS q' h1).2⟩

/-- **`TempRun.inv` over the split steps** (`TempRunS.invWNoWin` without the
writer index). With no window of the call's open at any cut (`RunStep.NoWin`, which
every run without the call's get satisfies, `GRunS.Seq.noWin`); the
statement with the window closed at the end only: `TempRunS.inv`
(TempRunOnEmbed.lean). -/
theorem TempRunS.invNoWin {tr : List RunStep} {log : List TempEv} {S : List Nat} {n : Nat} {k : Bool}
    {s : RunState} (h : TempRunS A Ψ Q Q (fun _ => False) tid hf a s₀ S₀ n₀ k₀ tr log S n k s)
    (hseq : GRunS.Seq A Ψ Q Q (fun _ => False) tid hf [] s₀ tr) (hnw : RunStep.NoWin s₀ tr)
    (hd : Discipline Q hf s₀) (hS₀ : S₀.Nodup ∧ ∀ q ∈ S₀, Holder s₀ q ∧ q ≠ a) :
    Discipline Q hf s ∧ (∀ y, (tempEvSkips a log).count y ≤ s.g.L.count y) ∧
      s₀.mine a + n ≤ s.mine a + n₀ ∧
      tempExcess (log.map TempEv.kind) + n₀ + edgesFrom s₀.g.V.heap S₀ a =
        n + edgesFrom s.g.V.heap S a ∧
      S.Nodup ∧ ∀ q ∈ S, Holder s q ∧ q ≠ a :=
  (h.invWNoWin hd hS₀ hnw hseq).2

/-- **Labelled runs compose**, their traces and logs concatenated, the
holders, open temporaries and open retain at the first's end those at the
second's start (`TempRun.append`). -/
theorem TempRunS.append {tr tr' : List RunStep} {l l' : List TempEv} {S₁ S₂ : List Nat} {n₁ n₂ : Nat}
    {k₁ k₂ : Bool} {s₁ s₂ : RunState}
    (h₁ : TempRunS A Ψ Q₀ Q P tid hf a s₀ S₀ n₀ k₀ tr l S₁ n₁ k₁ s₁)
    (h₂ : TempRunS A Ψ Q₀ Q P tid hf a s₁ S₁ n₁ k₁ tr' l' S₂ n₂ k₂ s₂) :
    TempRunS A Ψ Q₀ Q P tid hf a s₀ S₀ n₀ k₀ (tr ++ tr') (l ++ l') S₂ n₂ k₂ s₂ := by
  induction h₂ with
  | done => simpa using h₁
  | incImm _ hs hx hc hp ho ih =>
    simp only [← List.append_assoc]; exact .incImm ih hs hx hc hp ho
  | incCheck _ hs hx hrec ih => simp only [← List.append_assoc]; exact .incCheck ih hs hx hrec
  | incLand _ hs hl hc hp ih => simp only [← List.append_assoc]; exact .incLand ih hs hl hc hp
  | incStale _ hs hl hc hp ih => simp only [← List.append_assoc]; exact .incStale ih hs hl hc hp
  | dec _ hs hc hp ho hH hL ih => simp only [← List.append_assoc]; exact .dec ih hs hc hp ho hH hL
  | own _ hs hca hfr ih => simp only [← List.append_assoc]; exact .own ih hs hca hfr
  | env _ hs ih => simp only [← List.append_assoc]; exact .env ih hs
  | store _ hs h1 h2 h3 h4 h5 h6 h7 ih =>
    simp only [← List.append_assoc]; exact .store ih hs h1 h2 h3 h4 h5 h6 h7
  | retire _ hs h1 h2 h3 h4 h5 h6 ih =>
    simp only [← List.append_assoc]; exact .retire ih hs h1 h2 h3 h4 h5 h6
  | dropStored _ hs h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 ih =>
    simp only [← List.append_assoc]; exact .dropStored ih hs h1 h2 h3 h4 h5 h6 h7 h8 h9 h10

/-- **The window assumption, derived from a labelled run over the split
steps** (`TempRun.bigTempLive`): from a state of the ownership discipline,
for an argument `a` the caller protects, a window of states each reached
by a labelled run from no holder, no open temporary and no open retain,
sequenced from no writer of the call's, its log a `TempWord`, is in
`BigTempLive` with the adapter's logs (`TempEv.toLog`, which keeps the
entries, `tempLogSkips_toLog`, and the kinds, `toLog_fst`). With no window of the call's open at any cut (`RunStep.NoWin`, which
every run without the call's get satisfies, `GRunS.Seq.noWin`); the
statement at any window: `TempRunS.bigTempLive` (TempRunOnEmbed.lean). -/
theorem TempRunS.bigTempLiveNoWin {win : List (RunState × List TempEv)}
    {S : RunState × List (Bool × Int) → List Nat}
    (hrun : ∀ p ∈ win, ∃ tr n k, TempRunS A Ψ Q Q (fun _ => False) tid hf a s₀ [] 0 false tr p.2
        (S (p.1, p.2.map TempEv.toLog)) n k p.1 ∧ GRunS.Seq A Ψ Q Q (fun _ => False) tid hf [] s₀ tr ∧
        RunStep.NoWin s₀ tr)
    (hd : Discipline Q hf s₀) (hQ : Q a) (hw : ∀ p ∈ win, TempWord (p.2.map TempEv.kind)) :
    BigTempLive a (win.map fun p => (p.1, p.2.map TempEv.toLog)) S := by
  intro p' hp'
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hp'
  obtain ⟨tr, n, k, hr, hseq, hnw⟩ := hrun p hp
  obtain ⟨hd', hT, hm, hE, hN, hS⟩ := hr.invNoWin hseq hnw hd ⟨List.nodup_nil, nofun⟩
  have hk := (hw p hp).excess_nonneg
  have hO : ownedEdgesFrom p.1.g.V.heap p.1.g.L (S (p.1, p.2.map TempEv.toLog)) a =
      edgesFrom p.1.g.V.heap (S (p.1, p.2.map TempEv.toLog)) a :=
    ownedEdgesFrom_eq fun b hb => (hS b hb).1.2 a
  simp only [edgesFrom, List.map_nil, List.sum_nil] at hE
  refine ⟨hd'.present a hQ, hd'.notDeleting a hQ, by rw [toLog_fst]; exact hw p hp,
    ⟨hN, fun q hq => (hS q hq).1.1, ?_, ?_⟩,
    by rw [tempLogSkips_toLog]; exact exists_perm_append_of_count_le hT⟩
  · dsimp only; rw [hO, toLog_fst]; unfold edgesFrom; omega
  · dsimp only; rw [hO, toLog_fst]; unfold edgesFrom; omega

/-- **At the end of a labelled run over the split steps**
(`TempRun.boundary`): the state's ledger is `L₀ ++ T` up to permutation
(`List.Perm`; another thread's entries may follow the temporaries'), `T`
the events' entries, and the invariant holds with `T` exactly when with its residue
(`BigTempLive.boundary`), from a closed start (no holder, no open
temporary, no open retain). The residue's sign at a closed log is
`TempRunS.boundary_sign`. With no window of the call's open at any cut (`RunStep.NoWin`, which
every run without the call's get satisfies, `GRunS.Seq.noWin`); the
statement at any window: `TempRunS.boundary` (TempRunOnEmbed.lean). -/
theorem TempRunS.boundaryNoWin {tr : List RunStep} {log : List TempEv} {S : List Nat} {n : Nat} {k : Bool}
    {s : RunState} (h : TempRunS A Ψ Q Q (fun _ => False) tid hf a s₀ [] 0 false tr log S n k s)
    (hseq : GRunS.Seq A Ψ Q Q (fun _ => False) tid hf [] s₀ tr) (hnw : RunStep.NoWin s₀ tr)
    (hd : Discipline Q hf s₀) (hQ : Q a) (hw : TempWord (log.map TempEv.kind)) :
    ∃ L₀, s.g.L.Perm (L₀ ++ tempEvSkips a log) ∧
      let i := (tempEvSkips a log).count (.skippedInc a)
      let d := (tempEvSkips a log).count (.skippedDrop a)
      let R := List.replicate (i - min i d) (InFlight.skippedInc a) ++
        List.replicate (d - min i d) (InFlight.skippedDrop a)
      (s.g.Inv ↔ GlobalInv s.g.V s.g.held (L₀ ++ R) s.g.D) ∧
      (∀ S, Headroom s.g.V.heap s.g.L s.g.D S → Headroom s.g.V.heap (L₀ ++ R) s.g.D S) ∧
      (∀ b, DropLedgerOK s.g.L s.g.V.heap b → DropLedgerOK (L₀ ++ R) s.g.V.heap b) ∧
      ledgerAt R a = (d : Int) - i := by
  have hq := TempRunS.bigTempLiveNoWin (win := [(s, log)]) (S := fun _ => S)
    (fun p hp => by
      rw [List.mem_singleton] at hp; subst hp; exact ⟨tr, n, k, h, hseq, hnw⟩) hd hQ
    (fun p hp => by rw [List.mem_singleton] at hp; subst hp; exact hw)
  obtain ⟨hd', -⟩ := h.invNoWin hseq hnw hd ⟨List.nodup_nil, nofun⟩
  obtain ⟨L₀, hL, hI, hH, hX, hR, -⟩ := hq.boundary (p := (s, log.map TempEv.toLog)) (by simp) (by
    show s.mine a ≤ s.g.held a
    have := hd'.held_ge a; omega)
  simp only [tempLogSkips_toLog] at hL hI hH hX hR
  exact ⟨L₀, hL, hI, hH, hX, hR⟩

/-! ## The residue's sign -/

/-- Every drop after a skipped increment records its skip (`SkipsOrdered`'s
second clause, on events; not trusted: a proof device). -/
def DropsSkip (a : Nat) (log : List TempEv) : Prop :=
  ∀ l₁ l₂, log = l₁ ++ l₂ → InFlight.skippedInc a ∈ tempEvSkips a l₁ →
    ∀ rc, TempEv.dec rc ∈ l₂ → InFlight.skippedDrop a ∈ tempEntry a rc false

theorem DropsSkip.nil (a : Nat) : DropsSkip a [] := fun l₁ l₂ e hs _ _ => by
  obtain ⟨rfl, -⟩ := List.append_eq_nil_iff.mp e.symm
  cases hs

theorem DropsSkip.single (a : Nat) (e : TempEv) : DropsSkip a [e] := fun l₁ l₂ eq hs rc hrc => by
  cases l₁ with
  | nil => cases hs
  | cons x l =>
    obtain ⟨-, h⟩ := List.cons_eq_cons.mp eq
    obtain ⟨-, rfl⟩ := List.append_eq_nil_iff.mp h.symm
    cases hrc

/-- Drops recording no skipped increment. -/
theorem DropsSkip.of_noInc {a : Nat} {l : List TempEv} (h : InFlight.skippedInc a ∉ tempEvSkips a l) :
    DropsSkip a l := fun l₁ l₂ e hs => by
  subst e
  exact absurd (by rw [tempEvSkips_append]; exact List.mem_append_left _ hs) h

theorem DropsSkip.append {a : Nat} {l l' : List TempEv} (h : DropsSkip a l) (h' : DropsSkip a l')
    (hx : InFlight.skippedInc a ∈ tempEvSkips a l → ∀ rc, TempEv.dec rc ∈ l' →
      InFlight.skippedDrop a ∈ tempEntry a rc false) :
    DropsSkip a (l ++ l') := fun l₁ l₂ e hs rc hrc => by
  rcases List.append_eq_append_iff.mp e with ⟨as, rfl, rfl⟩ | ⟨bs, rfl, rfl⟩
  · rw [tempEvSkips_append] at hs
    rcases List.mem_append.mp hs with hs | hs
    · exact hx hs rc (List.mem_append_right _ hrc)
    · exact h' as l₂ rfl hs rc hrc
  · rcases List.mem_append.mp hrc with hrc | hrc
    · exact h l₁ bs rfl hs rc hrc
    · exact hx (by rw [tempEvSkips_append]; exact List.mem_append_left _ hs) rc hrc

theorem skippedInc_not_mem_dec (a : Nat) (rc : Int) : InFlight.skippedInc a ∉ tempEvEntry a (.dec rc) :=
  fun hm => by have := tempEntry_mem hm; simp at this

theorem skippedInc_not_mem_decEv (a : Nat) (rc : Int) (k : Nat) :
    InFlight.skippedInc a ∉ tempEvSkips a ((decLog rc k).map fun e => TempEv.dec e.2) := fun hm => by
  obtain ⟨x, hx, hm⟩ := List.mem_flatMap.mp hm
  obtain ⟨e, -, rfl⟩ := List.mem_map.mp hx
  exact skippedInc_not_mem_dec a e.2 hm

/-- The history premise on the adapter's log, from the events'. -/
theorem SkipsOrdered.of_dropsSkip {a : Nat} {log : List TempEv} (h : DropsSkip a log) :
    SkipsOrdered a (log.map TempEv.toLog) := by
  refine ⟨fun e he hb => ?_, fun L₁ L₂ eq hs e he hb => ?_⟩
  · obtain ⟨x, -, rfl⟩ := List.mem_map.mp he
    cases x with
    | inc b => cases b <;> simp [TempEv.toLog, incSkipped_sticky, incSkipped_sticky_succ]
    | noop => simp [TempEv.toLog, incSkipped_sticky_succ]
    | dec rc => simp [TempEv.toLog] at hb
  · obtain ⟨l₁, l₂, rfl, rfl, rfl⟩ := List.map_eq_append_iff.mp eq
    rw [tempLogSkips_toLog] at hs
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
    cases x with
    | inc b => simp [TempEv.toLog] at hb
    | noop => simp [TempEv.toLog] at hb
    | dec rc => exact h l₁ l₂ rfl hs rc hx

/-- At a state of the discipline whose ledger has a skipped increment of
`a`, a multi-threaded count of `a` is in the never-freed band
(`GState.LedgerWF.bound`). -/
theorem Discipline.band_of_skip {Q : Nat → Prop} {hf : Nat → Nat} {s : RunState} {a : Nat}
    (hd : Discipline Q hf s) (hs : InFlight.skippedInc a ∈ s.g.L) {o : Obj}
    (ho : s.g.V.heap a = some o) (h1 : Layout.rcStuckSt < o.1.rc) (h2 : o.1.rc < 0) :
    NeverFreedBand o.1.rc := by
  rcases hd.ledgerWF.bound a o ho (.inl hs) with h0 | h0
  · omega
  · exact ⟨h1, by omega⟩

/-- **Along a labelled run over the split steps, from a state of the
ownership discipline whose incoming holders are distinct holders other
than `a` (`hS₀`), for a protected argument, the history premise
holds**: once a temporary increment has skipped, `a`'s count is
multi-threaded above `LEAN_RC_STUCK_ST` (a skip finds it so,
`StaleSkip.band`, or frozen; every step keeps it so: `Rely` for the legacy
forms, the passes' guard for a landing, `CheckedLand.stuck_lt`), and the
skip is in the ledger (`TempRunS.inv`), so the count is at most
`LEAN_RC_STICKY_DROP` (`GState.LedgerWF.bound`): every later drop finds
it in the never-freed band and records its skip. That the passes' guard
holds of the runtime is the headroom premise
(`IncAdjust.guard_of_headroom`). With no window of the call's open at any cut (`RunStep.NoWin`, which
every run without the call's get satisfies, `GRunS.Seq.noWin`); the
statement at any window: `TempRunS.history` (TempRunOnEmbed.lean). -/
theorem TempRunS.historyNoWin {tr : List RunStep} {log : List TempEv} {S : List Nat} {n : Nat} {k : Bool}
    {s : RunState} (h : TempRunS A Ψ Q Q (fun _ => False) tid hf a s₀ S₀ n₀ k₀ tr log S n k s)
    (hd : Discipline Q hf s₀) (hS₀ : S₀.Nodup ∧ ∀ q ∈ S₀, Holder s₀ q ∧ q ≠ a) (hQ : Q a) :
    RunStep.NoWin s₀ tr → GRunS.Seq A Ψ Q Q (fun _ => False) tid hf [] s₀ tr →
    DropsSkip a log ∧ (InFlight.skippedInc a ∈ tempEvSkips a log → s.g.MtBand a) := by
  -- a drop after a skip at a multi-threaded count records its skip
  have drop : ∀ {tr : List RunStep} {log : List TempEv} {S : List Nat} {n : Nat} {k : Bool}
      {s : RunState} {o : Obj}, TempRunS A Ψ Q Q (fun _ => False) tid hf a s₀ S₀ n₀ k₀ tr log S n k s →
      GRunS.Seq A Ψ Q Q (fun _ => False) tid hf [] s₀ tr → RunStep.NoWin s₀ tr →
      (InFlight.skippedInc a ∈ tempEvSkips a log → s.g.MtBand a) → s.g.V.heap a = some o →
      InFlight.skippedInc a ∈ tempEvSkips a log → NeverFreedBand o.1.rc := by
    intro tr log S n k s o hr hseq hnw hB ho hs
    obtain ⟨hd', hT, -⟩ := hr.invNoWin hseq hnw hd hS₀
    obtain ⟨o', ho', h1, h2⟩ := hB hs
    rw [ho] at ho'; cases ho'
    have hL : InFlight.skippedInc a ∈ s.g.L :=
      List.count_pos_iff.mp (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr hs) (hT _))
    exact hd'.band_of_skip hL ho h1 h2
  -- the steps keeping the band
  have keep : ∀ {log : List TempEv} {s s' : RunState}, (s.g.MtBand a → s'.g.MtBand a) →
      (InFlight.skippedInc a ∈ tempEvSkips a log → s.g.MtBand a) →
      InFlight.skippedInc a ∈ tempEvSkips a log → s'.g.MtBand a := fun hk hB hs => hk (hB hs)
  induction h with
  | done => intro _ _; exact ⟨DropsSkip.nil a, fun h => by cases h⟩
  | @incImm tr log S n s s' c p o hr hs hx hc hp ho ih =>
    intro hnw hseq
    obtain ⟨hH, -⟩ := hx.incOne hc hp ho
    have hseq₁ := (GRunS.Seq.append_iff.mp hseq).1
    obtain ⟨hnw₁, hw, hw'⟩ := hnw.split hr.last_eq
    obtain ⟨hD, hB⟩ := ih hnw₁ hseq₁
    have hd' := (hr.invNoWin hseq₁ hnw₁ hd hS₀).1
    refine ⟨hD.append (.single a _) fun _ _ hm =>
      absurd (List.mem_singleton.mp hm) (TempEv.ofInc_ne_dec _ _), fun hm => ?_⟩
    rw [tempEvSkips_append, List.mem_append] at hm
    rcases hm with hm | hm
    · exact hs.nil_mtBandNoWin hw hw' hd' hQ (hB hm)
    · -- the increment skipped: the count frozen, kept by the increment
      have hsk : incSkipped o.1.rc 1 = 1 :=
        incSkipped_of_mem_ofInc (by simpa [tempEvSkips] using hm)
      by_cases h0 : o.1.rc ≤ 0
      · obtain ⟨h1, h2⟩ := rcKind_frozen_iff.mp (incSkipped_frozen_of_nonpos h0 (by omega))
        have hneg : o.1.rc < 0 := by
          have : Layout.rcSticky < 0 := by decide
          omega
        obtain ⟨hn₁, hm₁, -⟩ := mtMove_incRefN o.1.rc 1 hneg
        refine ⟨({ o.1 with rc := incRefN o.1.rc 1 }, o.2), by rw [hH]; simp [LeanHeap.setRc, ho], ?_, hn₁⟩
        rcases hm₁ with hm₁ | hm₁
        · show Layout.rcStuckSt < incRefN o.1.rc 1
          rw [hm₁]; exact h1
        · exact hm₁
      · exfalso
        have e := hs.nil_stQ (.inl hw) a o hQ ho (by omega)
        rw [hH] at e
        simp only [LeanHeap.setRc, ↓reduceIte, ho, Option.map_some, Option.some.injEq] at e
        exact incRefN_one_ne_of_pos (by omega) (congrArg (fun o' : Obj => o'.1.rc) e)
  | @incCheck tr log S n s s' c p hr hs _ _ ih =>
    intro hnw hseq
    have hseq₁ := (GRunS.Seq.append_iff.mp hseq).1
    obtain ⟨hnw₁, hw, hw'⟩ := hnw.split hr.last_eq
    obtain ⟨hD, hB⟩ := ih hnw₁ hseq₁
    exact ⟨hD, keep (hs.nil_mtBandNoWin hw hw' (hr.invNoWin hseq₁ hnw₁ hd hS₀).1 hQ) hB⟩
  | @incLand tr log S n s s' c p hr hs _ _ _ ih =>
    intro hnw hseq
    have hseq₁ := (GRunS.Seq.append_iff.mp hseq).1
    obtain ⟨hnw₁, hw, hw'⟩ := hnw.split hr.last_eq
    obtain ⟨hD, hB⟩ := ih hnw₁ hseq₁
    refine ⟨hD.append (.single a _) fun _ _ hm => (by cases List.mem_singleton.mp hm), fun hm => ?_⟩
    rw [tempEvSkips_append, tempEvSkips_singleton] at hm
    have hm' : InFlight.skippedInc a ∈ tempEvSkips a log := by simpa [tempEvEntry] using hm
    exact hs.nil_mtBandNoWin hw hw' (hr.invNoWin hseq₁ hnw₁ hd hS₀).1 hQ (hB hm')
  | @incStale tr log S n s s' c p hr hs hl _ _ ih =>
    intro hnw hseq
    have hseq₁ := (GRunS.Seq.append_iff.mp hseq).1
    obtain ⟨hnw₁, -, -⟩ := hnw.split hr.last_eq
    obtain ⟨hD, -⟩ := ih hnw₁ hseq₁
    refine ⟨hD.append (.single a _) fun _ _ hm => (by cases List.mem_singleton.mp hm), fun _ => ?_⟩
    obtain ⟨o, ho, h1, h2⟩ := hl.band
    exact ⟨o, by rw [hl.heap_eq]; exact ho, h2, h1⟩
  | @dec tr log S n s s' c p o hr hs _ _ ho _ _ ih =>
    intro hnw hseq
    have hseq₁ := (GRunS.Seq.append_iff.mp hseq).1
    obtain ⟨hnw₁, hw, hw'⟩ := hnw.split hr.last_eq
    obtain ⟨hD, hB⟩ := ih hnw₁ hseq₁
    refine ⟨hD.append (.of_noInc (by rw [tempEvSkips_singleton]; exact skippedInc_not_mem_dec a _))
      fun hm rc hrc => ?_, fun hm => ?_⟩
    · cases List.mem_singleton.mp hrc
      rw [tempEntry_band a (drop hr hseq₁ hnw₁ hB ho hm)]; exact List.mem_singleton_self _
    · rw [tempEvSkips_append, tempEvSkips_singleton, List.mem_append] at hm
      rcases hm with hm | hm
      · exact hs.nil_mtBandNoWin hw hw' (hr.invNoWin hseq₁ hnw₁ hd hS₀).1 hQ (hB hm)
      · exact absurd hm (skippedInc_not_mem_dec a _)
  | @own tr log S n s s' c p hr hs _ _ ih =>
    intro hnw hseq
    have hseq₁ := (GRunS.Seq.append_iff.mp hseq).1
    obtain ⟨hnw₁, hw, hw'⟩ := hnw.split hr.last_eq
    obtain ⟨hD, hB⟩ := ih hnw₁ hseq₁
    exact ⟨hD, keep (hs.nil_mtBandNoWin hw hw' (hr.invNoWin hseq₁ hnw₁ hd hS₀).1 hQ) hB⟩
  | @env tr log S n k s s' c p hr hs ih =>
    intro hnw hseq
    have hseq₁ := (GRunS.Seq.append_iff.mp hseq).1
    obtain ⟨hnw₁, -, -⟩ := hnw.split hr.last_eq
    obtain ⟨hD, hB⟩ := ih hnw₁ hseq₁
    obtain ⟨cw, hs⟩ := hs
    exact ⟨hD, keep (hs.nil_mtBand (hr.invNoWin hseq₁ hnw₁ hd hS₀).1 hQ) hB⟩
  | @store tr log S n k q s s' c p o' hr hs _ _ _ _ _ _ _ ih =>
    intro hnw hseq
    have hseq₁ := (GRunS.Seq.append_iff.mp hseq).1
    obtain ⟨hnw₁, hw, hw'⟩ := hnw.split hr.last_eq
    obtain ⟨hD, hB⟩ := ih hnw₁ hseq₁
    exact ⟨hD, keep (hs.nil_mtBandNoWin hw hw' (hr.invNoWin hseq₁ hnw₁ hd hS₀).1 hQ) hB⟩
  | @retire tr log S n q s s' c p o hr hs _ _ _ _ _ _ ih =>
    intro hnw hseq
    have hseq₁ := (GRunS.Seq.append_iff.mp hseq).1
    obtain ⟨hnw₁, hw, hw'⟩ := hnw.split hr.last_eq
    obtain ⟨hD, hB⟩ := ih hnw₁ hseq₁
    exact ⟨hD, keep (hs.nil_mtBandNoWin hw hw' (hr.invNoWin hseq₁ hnw₁ hd hS₀).1 hQ) hB⟩
  | @dropStored tr log S n q s s' c p o oa hr hs _ _ _ _ _ _ _ hoa _ _ ih =>
    intro hnw hseq
    have hseq₁ := (GRunS.Seq.append_iff.mp hseq).1
    obtain ⟨hnw₁, hw, hw'⟩ := hnw.split hr.last_eq
    obtain ⟨hD, hB⟩ := ih hnw₁ hseq₁
    refine ⟨hD.append (.of_noInc (skippedInc_not_mem_decEv a _ _)) fun hm rc hrc => ?_, fun hm => ?_⟩
    · have hb := drop hr hseq₁ hnw₁ hB hoa hm
      obtain ⟨e, he, he'⟩ := List.mem_map.mp hrc
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp he
      cases he'
      simp only [decN_band hb, Option.getD_some]
      rw [tempEntry_band a hb]; exact List.mem_singleton_self _
    · rw [tempEvSkips_append, List.mem_append] at hm
      rcases hm with hm | hm
      · exact hs.nil_mtBandNoWin hw hw' (hr.invNoWin hseq₁ hnw₁ hd hS₀).1 hQ (hB hm)
      · exact absurd hm (skippedInc_not_mem_decEv a _ _)

/-- **At the boundary of a labelled run over the split steps the residue
is the leaked increments** (`TempRun.boundary_sign`): at a closed log
(a `TempWord` with `tempExcess = 0`; the open-retain flag is not
restricted, so a checked add may still be in flight), from a closed
start (no holder, no open temporary, no open retain) at a state of the
ownership discipline, for a
protected argument, sequenced from no writer of the call's, the skipped
increments are at most the skipped drops, so the residue is `d - i`
`skippedDrop`s and no `skippedInc`. No premise on the history: the run
supplies it (`TempRunS.history`). It holds of the model, whose landings
stay above `LEAN_RC_STUCK_ST` by the passes' guard (`IncAdjust.pass`);
that the guard holds of the runtime is the headroom premise
(`IncAdjust.guard_of_headroom`, HEADROOM-INV). With no window of the call's open at any cut (`RunStep.NoWin`, which
every run without the call's get satisfies, `GRunS.Seq.noWin`); the
statement at any window: `TempRunS.boundary_sign` (TempRunOnEmbed.lean). -/
theorem TempRunS.boundary_signNoWin {tr : List RunStep} {log : List TempEv} {S : List Nat} {n : Nat}
    {k : Bool} {s : RunState}
    (h : TempRunS A Ψ Q Q (fun _ => False) tid hf a s₀ [] 0 false tr log S n k s)
    (hseq : GRunS.Seq A Ψ Q Q (fun _ => False) tid hf [] s₀ tr) (hnw : RunStep.NoWin s₀ tr)
    (hd : Discipline Q hf s₀) (hQ : Q a) (hw : TempWord (log.map TempEv.kind))
    (h0 : tempExcess (log.map TempEv.kind) = 0) :
    SkipsOrdered a (log.map TempEv.toLog) ∧
    (tempEvSkips a log).count (.skippedInc a) ≤ (tempEvSkips a log).count (.skippedDrop a) ∧
    ∃ L₀, s.g.L.Perm (L₀ ++ tempEvSkips a log) ∧
      let i := (tempEvSkips a log).count (.skippedInc a)
      let d := (tempEvSkips a log).count (.skippedDrop a)
      (s.g.Inv ↔ GlobalInv s.g.V s.g.held (L₀ ++ List.replicate (d - i) (.skippedDrop a)) s.g.D) ∧
      ledgerAt (List.replicate (d - i) (InFlight.skippedDrop a)) a = (d : Int) - i := by
  have hSO := SkipsOrdered.of_dropsSkip (h.historyNoWin hd ⟨List.nodup_nil, nofun⟩ hQ hnw hseq).1
  have hle := tempLogSkips_sign a (by rw [toLog_fst]; exact hw) (by rw [toLog_fst]; exact h0) hSO
  rw [tempLogSkips_toLog] at hle
  refine ⟨hSO, hle, ?_⟩
  obtain ⟨L₀, hL, hInv, -, -, hR⟩ := h.boundaryNoWin hseq hnw hd hQ hw
  refine ⟨L₀, hL, ?_⟩
  simp only at hInv hR ⊢
  rw [Nat.min_eq_left hle, Nat.sub_self, List.replicate_zero, List.nil_append] at hInv hR
  exact ⟨hInv, hR⟩

end Run

end LeanObjectModel
