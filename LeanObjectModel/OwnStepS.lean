/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.OtherStepT

/-!
# A call's own steps with its checked increments split (OPSPLIT 3, part 2)

`OwnStepS tid cw` is `OwnStepM` (the call's own steps) with the call's checked
increments split at their relaxed tests as `EnvStepX` splits another
thread's, the call being thread `tid` and its edge writers those whose
destinations satisfy `cw`:
- `prim`: a whole primitive, `OwnStepM.prim` with the primitive an
  `EnvPrimX` one (no test and add at a shared, unfrozen count at once);
- `check`: the call's passed test, its record `.staleCheck tid a` opened,
  at an address the call reaches through fixed slots (`CallStableReach`:
  no shared ref's word, which another thread may swap before the add) or one of
  its writers reaches (a copy parks the source, which may hold the call's
  only way to an element);
- `land`: the call's add landing and retiring that record (`CheckedLand tid`),
  its `n` references the call's;
- `staleSkip`: the call's test failing at a stale frozen count, its batch
  skipped (`StaleSkip`), the references the call's;
- `writer`: a step of one of the call's edge writers (`PendStepX`'s
  `start`, `store`, `finish`), the references the writer parks
  (`EdgeWriter.parked`) moved out of the call's at its start and back at
  its finish (`callPark`), what it parks the call's (`consumed`: the
  call's references and those its writers park cover what the step
  consumes and what its writers park after it), a writer it starts on a
  destination outside the caller's protected objects (`fresh`: the start
  writes the destination's size word);
- `writerSettle`, `writerLand`: the call's writer's outstanding slots
  settled (`WriterSettle`, `WriterLand tid`), the references the slots'.
`update`, `thunk`, `refx` and `walk` are `OwnStepM`'s, premises copied
literally; `alloc` is `OwnStepM`'s with its `reads` widened for the
destination of the call's own split copy: an adopted empty array
(`.array cap []`) may be encoded with its size word already the size a
writer of it will fill (`lean_alloc_array` writes the final `m_size`
before the first element's store, lean.h:1047-1052), encoded but for
that word, as `PendStepX.start` reads it. Compiled code reaches
`lean_alloc_array` only at size 0 (`lean_mk_empty_array_with_capacity`,
lean.h:1105-1110), so `OwnStepM`'s whole primitives need no such form. No step of the call closes a passed test's record
without its add. That the call's own landing follows its check with only
other threads' steps between, and that its writers' steps come in the
runtime's order, is the run's (`GRunS`); which writers are the call's
(`cw`) is also the run's, from the call's own starts.

What a step does not pin down, over-approximations sound for the rely:
- a passed test (`PendStepX.staleCheck`, as `EnvStepX`'s) may find a
  current count at or below `LEAN_RC_STICKY`, as a relaxed read of an
  older, unfrozen count, whether or not this run had one for it to read
  (a fill's next chunk after its previous chunk froze the count, on the
  same thread, is one such: per-actor coherence is the OPSPLIT 3, part 5
  witness's);
- a record `.staleCheck tid a` carries neither its batch's size nor the
  writer it serves, so a step alone does not tell a slot's check from a
  direct one: the run pairs them (`GRunS.Seq`'s `seqSlot`: while one of
  the call's writers is in flight, the check lands in a writer);
- `CheckedLand` asks for the record in flight, not for a check earlier in
  the run: a run entered with a record of the call's in flight is the
  caller's account (`GRunS`'s entry).

The definitions are trusted (docs/TRUST.md); the lemmas are proved.
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile}

/-- A shared body's fixed slots: those out of which no other thread's
step loses an edge while the call holds the object (`ObjBody.stable`'s, a
thunk's closure slot dropped, and a ref's word dropped too: another
thread may swap a shared ref's word, `EnvStepP.write`, and an open get
window exchanges it, `PendStep.getOpen`). The slots kept may still gain
an edge: another thread may publish a shared thunk's value into its
value slot (`SlotWrite.thunkValue`). An unshared body keeps all its
slots (`LeanHeap.fixed`). -/
def ObjBody.fixed : ObjBody → ObjBody
  | .sealed .thunk size [v, _] => .sealed .thunk size [v, 0]
  | .sealed .ref size [_] => .sealed .ref size [0]
  | b => b

/-- The heap with each body's fixed slots alone: a shared object's
(`isUnshared` false) `ObjBody.fixed`, an unshared object's every slot (no
other thread writes an unshared object the call reaches; it is the call's
thread's alone, `DisciplineS.threadLocal`). What is kept across other
threads' steps is that no edge out of a fixed slot is lost, not that the
slots are unchanged (`OtherStepP.fixed_le`). -/
def LeanHeap.fixed (H : LeanHeap) : LeanHeap :=
  fun x => (H x).map fun o => (o.1, if isUnshared o.1.rc then o.2 else o.2.fixed)

/-- **What the call reaches through fixed slots** (trusted, docs/TRUST.md;
OPSPLIT 3): by owning edges (`OwnedReach`) of the bodies' fixed slots
(`LeanHeap.fixed`: no shared ref's word, no shared thunk's closure; an
unshared body's every slot), from an address of
which the call or its caller holds a reference, or from a persistent
object off the deletion list (`CallAccessible`'s roots). What the call
passes to `lean_inc_ref_n` it holds, or borrows from what it holds
through a constructor's field or a forced thunk's value, or through an
unshared ref's word (`lean_st_ref_get`'s single-threaded path, io.cpp:1548-1553,
reads the word and increments its target); a word read from a
shared ref comes with its own reference (a get window). No edge out of a
fixed slot is lost while other threads step, so the target of the call's
direct check stays the call's to land on. -/
abbrev CallStableReach (hf : Nat → Nat) (s : RunState) : Nat → Prop :=
  OwnedReach s.g.V.heap.fixed s.g.L (fun _ => True) fun r =>
    0 < s.mine r + hf r ∨ (∃ o, s.g.V.heap r = some o ∧ o.1.rc = 0) ∧ r ∉ s.g.D

/-- **The references the call's edge writers park** (trusted, docs/TRUST.md;
OPSPLIT 3): `EdgeWriter.parked` summed over the writers in flight whose
destinations are the call's (`cw`). -/
def GState.callPark (cw : Nat → Prop) [DecidablePred cw] (g : GState) (q : Nat) : Nat :=
  ((g.writers.filter fun w => decide (cw w.dst)).map fun w => w.parked q).sum

/-- **The call's own steps, its checked increments split** (trusted,
docs/TRUST.md; OPSPLIT 3): the module docstring. -/
inductive OwnStepS (A : AddrProfile) (Ψ : RetPolicy) (Q Qm : Nat → Prop) (tid : Nat) (cw : Nat → Prop)
    [DecidablePred cw] (hf c p : Nat → Nat) : RunState → RunState → Prop
  | prim {s s' : RunState} (step : EnvPrimX A c p s.g s'.g)
      (stQ : ∀ x o, Q x → s.g.V.heap x = some o → 0 < o.1.rc → s'.g.V.heap x = s.g.V.heap x)
      (consumed : ∀ q, c q ≤ s.mine q) (mine : s'.mine = fun q => s.mine q + p q - c q)
      (access : ∀ x, (s'.g.V.heap x ≠ s.g.V.heap x ∨ 0 < p x) →
        s.g.V.heap x = none ∨ CallAccessible hf s x)
      (mineTok : s'.mineTok = s.mineTok) (hfTok : s'.hfTok = s.hfTok) (idle : s.g.CallIdle) :
      OwnStepS A Ψ Q Qm tid cw hf c p s s'
  | alloc {s s' : RunState} (step : AllocStep A c p s.g s'.g)
      (consumed : ∀ q, c q ≤ s.mine q) (mine : s'.mine = fun q => s.mine q + p q - c q)
      (others : ∀ b, b ∈ s.g.raw ++ s.g.resv → ¬ s.mineTok b →
        (s'.g.raw ++ s'.g.resv).count b = (s.g.raw ++ s.g.resv).count b ∧
          s'.g.V.pending.count b = s.g.V.pending.count b ∧
          ∀ x, b.1 ≤ x → x < b.1 + b.2 → s'.g.rd x = s.g.rd x)
      (mineTok : s'.mineTok = fun b =>
        (s.mineTok b ∨ b ∉ s.g.raw ++ s.g.resv) ∧ b ∈ s'.g.raw ++ s'.g.resv)
      (hfTok : s'.hfTok = s.hfTok)
      (reads : ∀ x o, s.g.V.heap x = none → s'.g.V.heap x = some o →
        ObjAt A s'.g.rd x o ∧ ZeroPadded s'.g.rd x o ∨
          ∃ cap rd₀, o.2 = .array cap [] ∧ WritesOnly rd₀ s'.g.rd (x + Layout.offSize) 8 ∧
            ObjAt A rd₀ x o ∧ ZeroPadded rd₀ x o)
      (stQ : ∀ x o, Q x → s.g.V.heap x = some o → 0 < o.1.rc → s'.g.V.heap x = s.g.V.heap x)
      (marks : s'.g.marks = s.g.marks) (idle : s.g.CallIdle) (pend : s'.g.pend = s.g.pend) :
      OwnStepS A Ψ Q Qm tid cw hf c p s s'
  | update {s s' : RunState} {y : Nat} {o o' : Obj} (step : UpdateStep A Q c p s.g s'.g y o o')
      (own : c y < s.mine y ∨
        (∃ size w, (o.2 = .sealed .ref size w ∨ o.2 = .sealed .thunk size w) ∧ 0 < hf y) ∨
        (∃ size w, o.2 = .sealed .ref size w ∨ o.2 = .sealed .thunk size w) ∧
          ∃ z, z ≠ y ∧ CallAccessible hf s z ∧ s.g.OwnsEdge z y)
      (priv : ¬ Accessible hf s y ∧ ¬ DelAccess s y)
      (consumed : ∀ q, c q ≤ s.mine q) (mine : s'.mine = fun q => s.mine q + p q - c q)
      (mineTok : s'.mineTok = s.mineTok) (hfTok : s'.hfTok = s.hfTok) (idle : s.g.CallIdle)
      (keeps : UpdateKeeps y hf ((Qm, hf) :: Ψ) s.g s'.g) :
      OwnStepS A Ψ Q Qm tid cw hf c p s s'
  | thunk {s s' : RunState} {t : Nat} {o : Obj} {b : ObjBody} (obj : s.g.V.heap t = some o)
      (write : SlotWrite o.2 b) (isThunk : ∃ size w, o.2 = .sealed .thunk size w)
      (shared : isUnshared o.1.rc = false) (notQ : ¬ Q t) (notD : t ∉ s.g.D)
      (noStale : ∀ z, s.g.L.count (.stale t z) = 0) (reach : CallAccessible hf s t)
      (view : s'.g.V = { s.g.V with heap := s.g.V.heap.set t (o.1, b) })
      (consumedEq : ∀ y, c y = b.refs.count y) (producedEq : ∀ y, p y = o.2.refs.count y)
      (consumed : ∀ q, c q ≤ s.mine q) (consumedHeld : ∀ q, c q ≤ s.g.held q)
      (mine : s'.mine = fun q => s.mine q + p q - c q)
      (held : s'.g.held = fun q => s.g.held q + p q - c q)
      (publish : ∀ z x, 0 < c z → OwnedReach s.g.V.heap s.g.L (fun _ => True) (· = z) x →
        ∃ ox, s.g.V.heap x = some ox ∧ isUnshared ox.1.rc = false ∧ ¬ s.g.Marked x)
      (ledger : s'.g.L = s.g.L) (D : s'.g.D = s.g.D) (dels : s'.g.dels = s.g.dels)
      (raw : s'.g.raw = s.g.raw) (resv : s'.g.resv = s.g.resv) (marks : s'.g.marks = s.g.marks)
      (writes : WritesOnly s.g.rd s'.g.rd t o.extent)
      (objAt : ObjAt A s.g.rd t o → ObjAt A s'.g.rd t (o.1, b))
      (stutter : s'.g.rd = s.g.rd ∨ b ≠ o.2)
      (mineTok : s'.mineTok = s.mineTok) (hfTok : s'.hfTok = s.hfTok) (idle : s.g.CallIdle)
      (pend : s'.g.pend = s.g.pend) :
      OwnStepS A Ψ Q Qm tid cw hf c p s s'
  | refx {s s' : RunState} {x : Nat} {o : Obj} {b : ObjBody}
      (h : OwnRefx A Ψ Q Qm hf c p s s' x o b) :
      OwnStepS A Ψ Q Qm tid cw hf c p s s'
  | walk {s s' : RunState} (step : MarkSplit A Q s.g s'.g)
      (others : s'.g.marks.filter (fun r => !r.byCall) = s.g.marks.filter (fun r => !r.byCall))
      (calls : ∀ r ∈ s.g.marks ++ s'.g.marks, r.byCall = true →
        r.failed = false ∧ ∀ q, r.parked q ≤ s.mine q + hf q)
      (one : (s'.g.marks.filter (·.byCall)).length ≤ 1)
      (mine : s'.mine = s.mine) (mineTok : s'.mineTok = s.mineTok) (hfTok : s'.hfTok = s.hfTok)
      (c0 : c = fun _ => 0) (p0 : p = fun _ => 0) :
      OwnStepS A Ψ Q Qm tid cw hf c p s s'
  | check {s s' : RunState} {a : Nat} (step : PendStepX A c p s.g s'.g)
      (rec : s'.g.pend = .staleCheck tid a :: s.g.pend)
      (access : CallStableReach hf s a ∨ ∃ w ∈ s.g.writers, cw w.dst ∧ s.g.OpReach (.writer w) a)
      (mine : s'.mine = s.mine) (mineTok : s'.mineTok = s.mineTok) (hfTok : s'.hfTok = s.hfTok)
      (idle : s.g.CallIdle) :
      OwnStepS A Ψ Q Qm tid cw hf c p s s'
  | land {s s' : RunState} {a n : Nat} (step : CheckedLand A tid a n s.g s'.g)
      (hc : c = fun _ => 0) (hp : p = fun q => if q = a then n else 0)
      (access : CallAccessible hf s a) (mine : s'.mine = fun q => s.mine q + p q)
      (mineTok : s'.mineTok = s.mineTok) (hfTok : s'.hfTok = s.hfTok) (idle : s.g.CallIdle) :
      OwnStepS A Ψ Q Qm tid cw hf c p s s'
  | staleSkip {s s' : RunState} {a n : Nat} (step : StaleSkip A a n s.g s'.g)
      (hc : c = fun _ => 0) (hp : p = fun q => if q = a then n else 0)
      (access : CallAccessible hf s a) (mine : s'.mine = fun q => s.mine q + p q)
      (mineTok : s'.mineTok = s.mineTok) (hfTok : s'.hfTok = s.hfTok) (idle : s.g.CallIdle) :
      OwnStepS A Ψ Q Qm tid cw hf c p s s'
  | writer {s s' : RunState} (step : PendStepX A c p s.g s'.g)
      (own : ∀ op, s'.g.pend.count op ≠ s.g.pend.count op → ∃ w, op = .writer w ∧ cw w.dst)
      (consumed : ∀ q, c q + s'.g.callPark cw q ≤ s.mine q + s.g.callPark cw q + p q)
      (fresh : ∀ w ∈ s'.g.writers, w.dst ∉ s.g.writers.map (·.dst) → ¬ Q w.dst)
      (mine : s'.mine = fun q => s.mine q + s.g.callPark cw q + p q - c q - s'.g.callPark cw q)
      (access : ∀ x, (s'.g.V.heap x ≠ s.g.V.heap x ∨ 0 < p x) →
        s.g.V.heap x = none ∨ CallAccessible hf s x ∨
          ∃ w ∈ s.g.writers, cw w.dst ∧ s.g.OpReach (.writer w) x)
      (stQ : ∀ x o, Q x → s.g.V.heap x = some o → 0 < o.1.rc → s'.g.V.heap x = s.g.V.heap x)
      (mineTok : s'.mineTok = s.mineTok) (hfTok : s'.hfTok = s.hfTok) (idle : s.g.CallIdle) :
      OwnStepS A Ψ Q Qm tid cw hf c p s s'
  | writerSettle {s s' : RunState} {w : EdgeWriter} {a k : Nat} (step : WriterSettle A w a k s.g s'.g)
      (own : cw w.dst) (hc : c = fun _ => 0) (hp : p = fun _ => 0) (mine : s'.mine = s.mine)
      (stQ : ∀ x o, Q x → s.g.V.heap x = some o → 0 < o.1.rc → s'.g.V.heap x = s.g.V.heap x)
      (mineTok : s'.mineTok = s.mineTok) (hfTok : s'.hfTok = s.hfTok) (idle : s.g.CallIdle) :
      OwnStepS A Ψ Q Qm tid cw hf c p s s'
  | writerLand {s s' : RunState} {w : EdgeWriter} {a k : Nat} (step : WriterLand A tid w a k s.g s'.g)
      (own : cw w.dst) (hc : c = fun _ => 0) (hp : p = fun _ => 0) (mine : s'.mine = s.mine)
      (mineTok : s'.mineTok = s.mineTok) (hfTok : s'.hfTok = s.hfTok) (idle : s.g.CallIdle) :
      OwnStepS A Ψ Q Qm tid cw hf c p s s'

end LeanObjectModel
