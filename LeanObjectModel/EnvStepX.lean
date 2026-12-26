/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.CheckedLand

/-!
# Other threads' steps with every checked increment phased (OPSPLIT 3, part 2)

`EnvStepX` is `EnvStepP` (other threads' steps) with each checked
increment at a shared, unfrozen count (`LEAN_RC_STICKY < rc < 0`,
`GState.SharedLive`) split at its relaxed test (lean.h:686-688, 733) as the
runtime runs it. A direct or writer increment's test that passes opens a record
`PendingOp.staleCheck t a` (`PendStepX.staleCheck`, `PendStep.staleCheck`'s
premises), and the add it is always followed by lands and retires that
record in one step (`CheckedLand`, or `WriterLand` for an edge writer's
owed slots); a get window's and a lender-backed acquisition's are already
split in `PendStep` (`getCheck`/`getCommit`, `begin`/`commit`). A test
that fails opens no record: the increment is skipped at once, at a count
frozen now (`PrimX.incRefN`, `WriterSettle`) or at a stale frozen one
(`StaleSkip`). An increment at a count that is not shared (single-threaded,
stuck, persistent) has no relaxed test and stays one step, and so does a
zero-size one (`lean_inc_ref_n(a, 0)`: its passed test's `fetch_sub(0)` is
a read-modify-write leaving the count's bytes as they are, abstracted here
as one step that changes nothing).

Compared with `EnvStepP`:
- no step closes a record without its add (`PendStep.staleAbort` is not
  a step here; it survives only as the abort leg of the projections to the
  legacy relation, `CheckedLand.legacy` and `WriterLand.resolve`);
- no step tests and adds at a shared, unfrozen count at once: `PrimX`
  restricts `Prim.incRefN`, `Prim.copyArray` and `Prim.arrayEnsure`, and
  `PendStepX` restricts `PendStep.getInc` and leaves out
  `PendStep.resolve`. A non-exclusive copy is an edge writer's steps
  (`lean_copy_expand_array`, object.cpp: each slot stored, then its
  `lean_inc`), and a fill's `lean_inc_n(v, n - 1)` is settled a chunk at a
  time (`WriterSel`); an exclusive copy (`rc = 1`, the slots moved by
  `memcpy` and the source freed, no increment), and one with no element at
  a shared, unfrozen count, stay `Prim.copyArray` (`PrimX`);
- the steps other than increments are `EnvStepP`'s, their premises copied
  literally.

Over-approximations kept: a test may read any count the record's premises
admit, so a huge call's or a fill's next chunk may open a record at a count
its own previous chunk froze, where the runtime's test reads at least its
own write (C11 read-after-write coherence); per-actor coherence is the
actor-labelled witness's (OPSPLIT 3, part 5), not this relation's.

The merged relations are unchanged. The definitions here are trusted
(docs/TRUST.md); the lemmas are proved.
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile}

/-- `a`'s count is shared and unfrozen (`LEAN_RC_STICKY < rc < 0`): a relaxed
test of it now passes. -/
def GState.SharedLive (s : GState) (a : Nat) : Prop :=
  ∃ o, s.V.heap a = some o ∧ Layout.rcSticky < o.1.rc ∧ o.1.rc < 0

/-- **Another thread's whole primitive, its increments not split**
(trusted, docs/TRUST.md; OPSPLIT 3): `Prim`'s constructors, their premises
copied literally, but for the increment paths the runtime splits at a
relaxed test, which `EnvStepX` takes apart:
- `incRefN` of a positive amount at an unfrozen shared count
  (`LEAN_RC_STICKY < rc < 0`): its test and add are `PendStepX.staleCheck`
  and `CheckedLand`; of zero there one step that changes nothing (the
  runtime's passed test is followed by `fetch_sub(0)`, a read-modify-write
  leaving the bytes as they are, abstracted as a stutter); at any other count one step is
  the runtime's (a single-threaded add, a frozen count's test failing and
  skipping the whole batch, a huge one's first chunk's, a persistent
  object's no-op);
- `copyArray` and `arrayEnsure` but at an exclusive argument (`rc = 1`:
  `lean_copy_expand_array`'s slots moved and the source freed, or
  `ensure_exclusive` returning it in place, no element increment) or at
  one with no element at a shared, unfrozen count (each element increment
  then a single-threaded add, a frozen count's skip or a no-op, with no
  relaxed test to split): a copy with such an element is an edge writer's
  steps, its element increments one test each. That narrows one case: on
  an address profile wider than the packable range, a copy with such an
  element into a fresh block outside it (`Prim.copyArray`'s
  `AllocView.FreshBlock` checks the profile's bounds, the writer's
  allocation `AllocStep` asks `Packable`) is not a step here. -/
inductive PrimX (A : AddrProfile) : (Nat → Nat) → (Nat → Nat) → GState → AllocView → ByteReader → List InFlight → Prop
  | incRefN {s : GState} {a n : Nat} {o : Obj} {V' : AllocView} {rd' : ByteReader} :
      a ∉ s.D → s.V.heap a = some o → RcRange o.1.rc → CountWordAt A s.V s.rd a →
      IncCountApart s.V a → n < 2 ^ 64 →
      (n = 0 ∨ ¬ (Layout.rcSticky < o.1.rc ∧ o.1.rc < 0)) → IncRefN a n s.V s.rd (.ok (V', rd')) →
      PrimX A (fun _ => 0) (fun q => if q = a then n else 0) s V' rd'
        (s.L ++ List.replicate (incSkipped o.1.rc n) (.skippedInc a))
  | decRefLive {s : GState} {a : Nat} {o : Obj} {rc' : Int} {V' : AllocView} {rd' : ByteReader} :
      1 ≤ s.held a → s.V.heap a = some o → decRef o.1.rc = some rc' → CountWordAt A s.V s.rd a →
      DecRefLive a s.V s.rd (.ok (V', rd')) →
      PrimX A (single a) (fun _ => 0) s V' rd'
        (s.L ++ if (rawCount o.1.rc).isSome ∧ rc' = o.1.rc then [.skippedDrop a] else [])
  | decRef {s : GState} {own : Nat → Nat} {a : Nat} {V' : AllocView} {rd' : ByteReader}
      {L₂ : List InFlight} :
      DropPreGlobal A s.held own s.L s.D a s.V s.rd → DecRef a s.V s.rd (.ok (V', rd')) →
      (∀ x ∈ L₂, ∃ c oc, x = .skippedDrop c ∧ s.V.heap c = some oc ∧ (rawCount oc.1.rc).isSome) →
      DropSkips s.V.heap V'.heap a L₂ →
      PrimX A (single a) (fun _ => 0) s V' rd' (s.L ++ L₂)
  | decRefCold {s : GState} {own : Nat → Nat} {a : Nat} {V' : AllocView} {rd' : ByteReader}
      {L₂ : List InFlight} :
      DropPreGlobal A s.held own s.L s.D a s.V s.rd →
      (∀ o, s.V.heap a = some o → o.1.rc = 1 ∨ o.1.rc < 0) →
      DecRefCold a s.V s.rd (.ok (V', rd')) →
      (∀ x ∈ L₂, ∃ c oc, x = .skippedDrop c ∧ s.V.heap c = some oc ∧ (rawCount oc.1.rc).isSome) →
      DropSkips s.V.heap V'.heap a L₂ →
      PrimX A (single a) (fun _ => 0) s V' rd' (s.L ++ L₂)
  | freeObject {s : GState} {own : Nat → Nat} {p : Nat} {op : Obj} {V' : AllocView}
      {rd' : ByteReader} :
      FreeObjectPreGlobal A s.V s.held own s.L s.D p s.rd → s.V.heap p = some op →
      FreeObject p s.V s.rd (.ok (V', rd')) →
      PrimX A (single p) (fun q => op.2.refs.count q - s.L.count (.stale p q)) s V' rd'
        (s.L.filter fun x => x.src ≠ some p)
  | miFree {s : GState} {own : Nat → Nat} {p : Nat} {sz : Option Nat} {op : Obj} {V' : AllocView}
      {rd' : ByteReader} :
      MiFreePreGlobal A s.V s.held own s.L s.D p sz → s.V.heap p = some op →
      MiFree p s.V s.rd (.ok (V', rd')) →
      PrimX A (single p) (fun q => op.2.refs.count q - s.L.count (.stale p q)) s V' rd'
        (s.L.filter fun x => x.src ≠ some p)
  | copySarray {s : GState} {own : Nat → Nat} {E : RuntimeEnv A} {a cap r : Nat} {V' : AllocView}
      {rd' : ByteReader} {L₂ : List InFlight} :
      CopySarrayPreGlobal A s.held own s.L s.D a cap s.V s.rd →
      (∀ c o, s.V.heap c = some o → 8 ≤ o.extent) →
      CopySarray E a cap s.V s.rd (.ok (r, V', rd')) → (∀ x ∈ L₂, ∃ c, x = .skippedDrop c) →
      FreshDropSkips s.V.heap V'.heap a r L₂ →
      PrimX A (single a) (single r) s V' rd' (s.L ++ L₂)
  | copyString {s : GState} {own : Nat → Nat} {E : RuntimeEnv A} {a cap r : Nat} {V' : AllocView}
      {rd' : ByteReader} {L₂ : List InFlight} :
      CopyStringPreGlobal A s.held own s.L s.D a cap s.V s.rd →
      (∀ c o, s.V.heap c = some o → 8 ≤ o.extent) →
      CopyString E a cap s.V s.rd (.ok (r, V', rd')) → (∀ x ∈ L₂, ∃ c, x = .skippedDrop c) →
      FreshDropSkips s.V.heap V'.heap a r L₂ →
      PrimX A (single a) (single r) s V' rd' (s.L ++ L₂)
  | copyArray {s : GState} {own : Nat → Nat} {E : RuntimeEnv A} {a r : Nat} {expand : Bool}
      {V' : AllocView} {rd' : ByteReader} {L₂ : List InFlight} :
      CopyArrayPreGlobal A s.held own s.L s.D a expand s.V s.rd →
      (∀ o, s.V.heap a = some o → o.1.rc = 1 ∨ ∀ x ∈ o.2.elems, ¬ s.SharedLive x) →
      (∀ c o, s.V.heap c = some o → 8 ≤ o.extent) → (∀ c o, s.V.heap c = some o → RcRange o.1.rc) →
      CopyExpandArray E a expand s.V s.rd (.ok (r, V', rd')) →
      (∀ x ∈ L₂, ∃ c, x = .skippedInc c ∨ x = .skippedDrop c) →
      (∀ o, s.V.heap a = some o → o.1.rc = 1 → L₂ = []) →
      CopyArraySkips s.V.heap V'.heap a r L₂ →
      PrimX A (single a) (single r) s V' rd' (s.L ++ L₂)
  | sarrayEnsure {s : GState} {own : Nat → Nat} {E : RuntimeEnv A} {a r : Nat} {V' : AllocView}
      {rd' : ByteReader} {L₂ : List InFlight} :
      SarrayEnsureExclusivePreGlobal A s.held own s.L s.D a s.V s.rd →
      (∀ c o, s.V.heap c = some o → 8 ≤ o.extent) →
      SarrayEnsureExclusive E a s.V s.rd (.ok (r, V', rd')) → (∀ x ∈ L₂, ∃ c, x = .skippedDrop c) →
      (∀ o, s.V.heap a = some o → o.1.rc = 1 → L₂ = []) →
      EnsureSkips s.V.heap V'.heap a r L₂ →
      PrimX A (single a) (single r) s V' rd' (s.L ++ L₂)
  | stringEnsure {s : GState} {own : Nat → Nat} {E : RuntimeEnv A} {a r : Nat} {V' : AllocView}
      {rd' : ByteReader} {L₂ : List InFlight} :
      StringEnsureExclusivePreGlobal A s.held own s.L s.D a s.V s.rd →
      (∀ c o, s.V.heap c = some o → 8 ≤ o.extent) →
      StringEnsureExclusive E a s.V s.rd (.ok (r, V', rd')) → (∀ x ∈ L₂, ∃ c, x = .skippedDrop c) →
      (∀ o, s.V.heap a = some o → o.1.rc = 1 → L₂ = []) →
      EnsureSkips s.V.heap V'.heap a r L₂ →
      PrimX A (single a) (single r) s V' rd' (s.L ++ L₂)
  | arrayEnsure {s : GState} {own : Nat → Nat} {E : RuntimeEnv A} {a r : Nat} {V' : AllocView}
      {rd' : ByteReader} {L₂ : List InFlight} :
      ArrayEnsureExclusivePreGlobal A s.held own s.L s.D a s.V s.rd →
      (∀ o, s.V.heap a = some o → o.1.rc = 1 ∨ ∀ x ∈ o.2.elems, ¬ s.SharedLive x) →
      (∀ c o, s.V.heap c = some o → 8 ≤ o.extent) → (∀ c o, s.V.heap c = some o → RcRange o.1.rc) →
      ArrayEnsureExclusive E a s.V s.rd (.ok (r, V', rd')) →
      (∀ x ∈ L₂, ∃ c, x = .skippedInc c ∨ x = .skippedDrop c) →
      (∀ o, s.V.heap a = some o → o.1.rc = 1 → L₂ = []) →
      CopyArraySkips s.V.heap V'.heap a r L₂ →
      PrimX A (single a) (single r) s V' rd' (s.L ++ L₂)
  | scratch {s : GState} {rd' : ByteReader} :
      (∀ x, rd' x ≠ s.rd x → s.V.Apart x 1 ∧ x < A.top) →
      PrimX A (fun _ => 0) (fun _ => 0) s s.V rd' s.L

/-- A `PrimX` step is a `Prim` step. -/
theorem PrimX.toPrim {c p : Nat → Nat} {s : GState} {V' : AllocView} {rd' : ByteReader}
    {L' : List InFlight} (h : PrimX A c p s V' rd' L') : Prim A c p s V' rd' L' := by
  cases h with
  | incRefN h1 h2 h3 h4 h5 h6 _ h7 => exact .incRefN h1 h2 h3 h4 h5 h6 h7
  | decRefLive h1 h2 h3 h4 h5 => exact .decRefLive h1 h2 h3 h4 h5
  | decRef h1 h2 h3 h4 => exact .decRef h1 h2 h3 h4
  | decRefCold h1 h2 h3 h4 h5 => exact .decRefCold h1 h2 h3 h4 h5
  | freeObject h1 h2 h3 => exact .freeObject h1 h2 h3
  | miFree h1 h2 h3 => exact .miFree h1 h2 h3
  | copySarray h1 h2 h3 h4 h5 => exact .copySarray h1 h2 h3 h4 h5
  | copyString h1 h2 h3 h4 h5 => exact .copyString h1 h2 h3 h4 h5
  | copyArray h1 _ h2 h3 h4 h5 h6 h7 => exact .copyArray h1 h2 h3 h4 h5 h6 h7
  | sarrayEnsure h1 h2 h3 h4 h5 h6 => exact .sarrayEnsure h1 h2 h3 h4 h5 h6
  | stringEnsure h1 h2 h3 h4 h5 h6 => exact .stringEnsure h1 h2 h3 h4 h5 h6
  | arrayEnsure h1 _ h2 h3 h4 h5 h6 h7 => exact .arrayEnsure h1 h2 h3 h4 h5 h6 h7
  | scratch h1 => exact .scratch h1

/-- **Another thread's whole primitive as a step** (trusted, docs/TRUST.md;
OPSPLIT 3): `EnvPrim` with the primitive a `PrimX`. -/
def EnvPrimX (A : AddrProfile) (c p : Nat → Nat) (s s' : GState) : Prop :=
  PrimX A c p s s'.V s'.rd s'.L ∧ s'.held = (fun q => s.held q + p q - c q) ∧ s'.D = s.D ∧ s'.Inv ∧
    s'.dels = s.dels ∧ s'.raw = s.raw ∧ s'.resv = s.resv ∧ s'.marks = s.marks ∧ s'.pend = s.pend

theorem EnvPrimX.envPrim {c p : Nat → Nat} {s s' : GState} (h : EnvPrimX A c p s s') :
    EnvPrim A c p s s' :=
  ⟨h.1.toPrim, h.2⟩

/-- **An operation in flight's step, its increments split** (trusted,
docs/TRUST.md; OPSPLIT 3): `PendStep`'s constructors, their premises copied
literally, but three: `resolve` (a writer's outstanding increments at one
step; `WriterSettle` and `WriterLand` settle them a test at a time),
`staleAbort` (a passed test's record closed without its add, which the
runtime never does: a passed `lean_is_unstuck_mt` is always followed by the
`fetch_sub`, lean.h:733-739), and `getInc` restricted to a word whose count
is not shared and unfrozen (there a get's increment is `getCheck` and
`getCommit`, or `getSkip`). -/
inductive PendStepX (A : AddrProfile) : (Nat → Nat) → (Nat → Nat) → GState → GState → Prop
  | start {s s' : GState} {w : EdgeWriter} {h : ObjHdr} {cap : Nat} :
      w.cursor = 0 → w.out = [] → s.V.heap w.dst = some (h, .array cap []) →
      (∃ rd₀, WritesOnly rd₀ s.rd (w.dst + Layout.offSize) 8 ∧ ObjAt A rd₀ w.dst (h, .array cap [])) →
      h.rc = 1 → w.size ≤ cap → w.dst ∉ s.D →
      ¬ s.Reserved w.dst → s.held w.dst = 1 → (∀ z, s.L.count (.stale w.dst z) = 0) →
      (∀ x ∈ s.L, x.target = w.dst → x.src.isSome ∨ 0 ≤ x.weight) →
      (∀ w' ∈ s.writers, w'.dst ≠ w.dst) →
      (∀ src, w.op = .copy src → src ≠ w.dst ∧ src ∉ s.D ∧ (∀ z, s.L.count (.stale src z) = 0) ∧
        ∃ hs caps ys, s.V.heap src = some (hs, .array caps ys) ∧ ys.length = w.size ∧ hs.rc ≠ 1) →
      (∀ v, w.op = .fill v → ¬ IsScalar v → v ≠ w.dst ∧ v ∉ s.D ∧ (s.V.heap v).isSome) →
      s'.V = s.V → s'.held = s.held → s'.L = s.L → s'.D = s.D → s'.dels = s.dels →
      s'.raw = s.raw → s'.resv = s.resv → s'.marks = s.marks → s'.pend = .writer w :: s.pend →
      WritesOnly s.rd s'.rd (w.dst + Layout.offSize) 8 → WordAt s'.rd (w.dst + Layout.offSize) w.size →
      PendStepX A (fun _ => 0) (fun _ => 0) s s'
  | store {s s' : GState} {w : EdgeWriter} {h : ObjHdr} {cap : Nat} {xs : List Nat} {a : Nat} :
      .writer w ∈ s.pend → w.cursor < w.size → s.V.heap w.dst = some (h, .array cap xs) →
      xs.length = w.cursor →
      (∀ src, w.op = .copy src → w.out = [] ∧
        ∃ hs caps ys, s.V.heap src = some (hs, .array caps ys) ∧ ys[w.cursor]? = some a) →
      (∀ v, w.op = .fill v → a = v) →
      (¬ IsScalar a → a ∉ s.D ∧ (s.V.heap a).isSome) → (w.movesIn a → 1 ≤ s.held a) →
      s'.V = { s.V with heap := s.V.heap.set w.dst (h, .array cap (xs ++ [a])) } →
      s'.held = (fun q => s.held q - if w.movesIn a && q == a then 1 else 0) →
      s'.L = (if w.owes a then s.L ++ [.edgeInc w.dst a] else s.L) → s'.D = s.D →
      s'.dels = s.dels → s'.raw = s.raw → s'.resv = s.resv → s'.marks = s.marks →
      s'.pend = s.pend.map (fun op => if op = .writer w then .writer (w.stored a) else op) →
      WritesOnly s.rd s'.rd (w.dst + Layout.arrayDataOff + 8 * w.cursor) 8 →
      WordAt s'.rd (w.dst + Layout.arrayDataOff + 8 * w.cursor) a → w.dst ∉ s.D → h.rc = 1 →
      w.size ≤ cap → (w.owes a → ∃ y, (y = w.dst ∨ w.op = .copy y) ∧ s.OwnsEdge y a) →
      PendStepX A (fun q => if w.movesIn a && q == a then 1 else 0) (fun _ => 0) s s'
  | finish {s s' : GState} {w : EdgeWriter} {o : Obj} :
      .writer w ∈ s.pend → w.cursor = w.size → w.out = [] → s.V.heap w.dst = some o →
      ObjAt A s.rd w.dst o → s'.V = s.V → s'.rd = s.rd → s'.held = s.held → s'.L = s.L →
      s'.D = s.D → s'.dels = s.dels → s'.raw = s.raw → s'.resv = s.resv → s'.marks = s.marks →
      s'.pend = s.pend.erase (.writer w) →
      PendStepX A (fun _ => 0) (fun _ => 0) s s'
  | begin {s s' : GState} {a n : Nat} {l : Lender} {o : Obj} :
      1 ≤ n → n ≤ Layout.rcIncMax → l.OK s a → a ∉ s.D → s.V.heap a = some o →
      CountWordAt A s.V s.rd a → (Layout.rcStuckSt < o.1.rc ∧ o.1.rc < 0) →
      s'.V = s.V → s'.rd = s.rd → s'.held = (fun q => s.held q + if q = a then n else 0) →
      s'.L = s.L ++ List.replicate n (.incPending a) → s'.D = s.D → s'.dels = s.dels →
      s'.raw = s.raw → s'.resv = s.resv → s'.marks = s.marks →
      s'.pend = .acquire a n l :: s.pend → (∀ y ∈ l.nodes, s.NoClosureLender y) →
      (∀ y ∈ l.nodes, s.NoRefLender y) →
      PendStepX A (fun _ => 0) (fun q => if q = a then n else 0) s s'
  | commit {s s' : GState} {a n : Nat} {l : Lender} {o : Obj} {L₀ : List InFlight} :
      .acquire a n l ∈ s.pend → a ∉ s.D → s.V.heap a = some o → o.1.rc < 0 →
      Layout.rcStuckSt < o.1.rc - n → CountWordAt A s.V s.rd a → s.V.CountApart a →
      RcUpdate (fun rc => rc - n) a s.V s.rd s'.V s'.rd →
      s.L.Perm (L₀ ++ List.replicate n (.incPending a)) → s'.L = L₀ →
      s'.held = s.held → s'.D = s.D → s'.dels = s.dels → s'.raw = s.raw → s'.resv = s.resv →
      s'.marks = s.marks → s'.pend = s.pend.erase (.acquire a n l) →
      PendStepX A (fun _ => 0) (fun _ => 0) s s'
  | getOpen {s s' : GState} {x w : Nat} {h : ObjHdr} {size : Nat} {l : Lender} :
      s.V.heap x = some (h, .sealed .ref size [w]) → w ≠ 0 → isUnshared h.rc = false →
      x ∉ s.D → (l.WinOK s x ∧ (∀ y ∈ l.nodes, s.NoClosureLender y) ∧ x ∉ l.nodes ∧
        ∀ y ∈ l.nodes, s.NoRefLender y) →
      (∀ op ∈ s.pend, op.getWord? x = none) →
      (∀ op ∈ s.pend, x ∉ op.nodes) → (∀ z, s.L.count (.stale x z) = 0) →
      s'.V = { s.V with heap := s.V.heap.set x (h, .sealed .ref size [0]) } →
      s'.held = (fun q => s.held q + if q = w ∧ ¬ IsScalar w then 1 else 0) →
      s'.L = s.L → s'.D = s.D → s'.dels = s.dels → s'.raw = s.raw → s'.resv = s.resv →
      s'.marks = s.marks → s'.pend = .refGet x w .open l :: s.pend →
      WritesOnly s.rd s'.rd x (Obj.extent (h, .sealed .ref size [w])) →
      (ObjAt A s.rd x (h, .sealed .ref size [w]) → ObjAt A s'.rd x (h, .sealed .ref size [0])) →
      PendStepX A (fun _ => 0) (fun q => if q = w ∧ ¬ IsScalar w then 1 else 0) s s'
  | getInc {s s' : GState} {x w : Nat} {l : Lender} :
      .refGet x w .open l ∈ s.pend →
      (IsScalar w → s'.V = s.V ∧ s'.rd = s.rd ∧ s'.L = s.L) →
      (¬ IsScalar w → ∃ o, w ∉ s.D ∧ s.V.heap w = some o ∧ RcRange o.1.rc ∧
        CountWordAt A s.V s.rd w ∧ IncCountApart s.V w ∧ IncRefN w 1 s.V s.rd (.ok (s'.V, s'.rd)) ∧
        s'.L = s.L ++ List.replicate (incSkipped o.1.rc 1) (.skippedInc w) ∧
        ¬ (Layout.rcSticky < o.1.rc ∧ o.1.rc < 0)) →
      s'.held = (fun q => s.held q + if q = w ∧ ¬ IsScalar w then 1 else 0) →
      s'.D = s.D → s'.dels = s.dels → s'.raw = s.raw → s'.resv = s.resv → s'.marks = s.marks →
      s'.pend = s.pend.map (fun op => if op = .refGet x w .open l then .refGet x w .incd l else op) →
      PendStepX A (fun _ => 0) (fun q => if q = w ∧ ¬ IsScalar w then 1 else 0) s s'
  -- `getCheck`'s band (`LEAN_RC_STUCK_ST < rc < 0`) is wider than the runtime's
  -- test (`lean_is_unstuck_mt`, `LEAN_RC_STICKY < rc < 0` for the signed count,
  -- lean.h:686-688, 733) on purpose: the test's load, modelled as relaxed (a
  -- get's `inc` runs in the separately built runtime, `lean_st_ref_get`,
  -- io.cpp:1531-1545, its count accesses trusted with it, docs/TRUST.md, and
  -- its phases are `WinPhase`'s), may read an older, unfrozen value while
  -- the state's count is already frozen (`GetSplit.checkFrozen`,
  -- `check_old_fails`). Do not narrow it to the state's count. `getCommit`'s
  -- guard follows from `Headroom` at a checked window
  -- (`GState.checkedGet_guard`, GetCommitGuard.lean).
  | getCheck {s s' : GState} {x w : Nat} {l : Lender} {o : Obj} :
      .refGet x w .open l ∈ s.pend → ¬ IsScalar w → w ∉ s.D → s.V.heap w = some o →
      CountWordAt A s.V s.rd w → Layout.rcStuckSt < o.1.rc → o.1.rc < 0 →
      s'.V = s.V → s'.rd = s.rd → s'.held = (fun q => s.held q + if q = w then 1 else 0) →
      s'.L = s.L ++ [.incPending w] → s'.D = s.D → s'.dels = s.dels →
      s'.raw = s.raw → s'.resv = s.resv → s'.marks = s.marks →
      s'.pend = s.pend.map (fun op => if op = .refGet x w .open l then .refGet x w .checked l else op) →
      PendStepX A (fun _ => 0) (fun q => if q = w then 1 else 0) s s'
  | getCommit {s s' : GState} {x w : Nat} {l : Lender} {o : Obj} {L₀ : List InFlight} :
      .refGet x w .checked l ∈ s.pend → ¬ IsScalar w → w ∉ s.D → s.V.heap w = some o → o.1.rc < 0 →
      Layout.rcStuckSt < o.1.rc - 1 → CountWordAt A s.V s.rd w → s.V.CountApart w →
      RcUpdate (fun rc => rc - 1) w s.V s.rd s'.V s'.rd →
      s.L.Perm (L₀ ++ [.incPending w]) → s'.L = L₀ →
      s'.held = s.held → s'.D = s.D → s'.dels = s.dels → s'.raw = s.raw → s'.resv = s.resv →
      s'.marks = s.marks →
      s'.pend = s.pend.map (fun op => if op = .refGet x w .checked l then .refGet x w .incd l else op) →
      PendStepX A (fun _ => 0) (fun _ => 0) s s'
  | getSkip {s s' : GState} {x w : Nat} {l : Lender} {o : Obj} :
      .refGet x w .open l ∈ s.pend → ¬ IsScalar w → w ∉ s.D → s.V.heap w = some o → o.1.rc < 0 →
      o.1.rc + s.pendRel w ≤ Layout.rcStickyDrop →
      s'.V = s.V → s'.rd = s.rd → s'.held = (fun q => s.held q + if q = w then 1 else 0) →
      s'.L = s.L ++ [.skippedInc w] → s'.D = s.D → s'.dels = s.dels →
      s'.raw = s.raw → s'.resv = s.resv → s'.marks = s.marks →
      s'.pend = s.pend.map (fun op => if op = .refGet x w .open l then .refGet x w .incd l else op) →
      PendStepX A (fun _ => 0) (fun q => if q = w then 1 else 0) s s'
  | getClose {s s' : GState} {x w : Nat} {h : ObjHdr} {size : Nat} {l : Lender} :
      .refGet x w .incd l ∈ s.pend → s.V.heap x = some (h, .sealed .ref size [0]) → x ∉ s.D → w ≠ 0 →
      (¬ IsScalar w → w ∉ s.D ∧ (s.V.heap w).isSome ∧ 1 ≤ s.held w) →
      s'.V = { s.V with heap := s.V.heap.set x (h, .sealed .ref size [w]) } →
      s'.held = (fun q => s.held q - if q = w ∧ ¬ IsScalar w then 1 else 0) →
      s'.L = s.L → s'.D = s.D → s'.dels = s.dels → s'.raw = s.raw → s'.resv = s.resv →
      s'.marks = s.marks → s'.pend = s.pend.erase (.refGet x w .incd l) →
      WritesOnly s.rd s'.rd x (Obj.extent (h, .sealed .ref size [0])) →
      (ObjAt A s.rd x (h, .sealed .ref size [0]) → ObjAt A s'.rd x (h, .sealed .ref size [w])) →
      isUnshared h.rc = false →
      (¬ IsScalar w → ∃ ow, s.V.heap w = some ow ∧ isUnshared ow.1.rc = false ∧ ¬ s.Marked w) →
      PendStepX A (fun q => if q = w ∧ ¬ IsScalar w then 1 else 0) (fun _ => 0) s s'
  | relCheck {s s' : GState} {t a : Nat} {o : Obj} :
      t < threadBound → t ∉ s.releasers → a ∉ s.D → s.V.heap a = some o →
      CountWordAt A s.V s.rd a → Layout.rcStickyDrop < o.1.rc → o.1.rc < 0 →
      s'.V = s.V → s'.rd = s.rd → s'.held = s.held → s'.L = s.L → s'.D = s.D → s'.dels = s.dels →
      s'.raw = s.raw → s'.resv = s.resv → s'.marks = s.marks → s'.pend = .release t a :: s.pend →
      PendStepX A (fun _ => 0) (fun _ => 0) s s'
  | relCommit {s s' : GState} {t a : Nat} {o : Obj} :
      .release t a ∈ s.pend → 1 ≤ s.held a → a ∉ s.D → s.V.heap a = some o → Layout.rcStuckSt < o.1.rc →
      o.1.rc < -1 → CountWordAt A s.V s.rd a → s.V.CountApart a →
      RcUpdate (fun rc => rc + 1) a s.V s.rd s'.V s'.rd →
      s'.held = (fun q => s.held q - if q = a then 1 else 0) → s'.L = s.L → s'.D = s.D →
      s'.dels = s.dels → s'.raw = s.raw → s'.resv = s.resv → s'.marks = s.marks →
      s'.pend = s.pend.erase (.release t a) →
      PendStepX A (fun q => if q = a then 1 else 0) (fun _ => 0) s s'
  | relAbort {s s' : GState} {t a : Nat} :
      .release t a ∈ s.pend →
      (∀ o, s.V.heap a = some o → ¬ (Layout.rcStuckSt < o.1.rc ∧ o.1.rc < -1)) →
      s'.V = s.V → s'.rd = s.rd → s'.held = s.held → s'.L = s.L → s'.D = s.D → s'.dels = s.dels →
      s'.raw = s.raw → s'.resv = s.resv → s'.marks = s.marks → s'.pend = s.pend.erase (.release t a) →
      PendStepX A (fun _ => 0) (fun _ => 0) s s'
  | staleCheck {s s' : GState} {t a : Nat} {o : Obj} :
      t < threadBound → .staleCheck t a ∉ s.pend → a ∉ s.D → s.V.heap a = some o →
      CountWordAt A s.V s.rd a → Layout.rcStuckSt < o.1.rc → o.1.rc < 0 →
      s'.V = s.V → s'.rd = s.rd → s'.held = s.held → s'.L = s.L → s'.D = s.D → s'.dels = s.dels →
      s'.raw = s.raw → s'.resv = s.resv → s'.marks = s.marks → s'.pend = .staleCheck t a :: s.pend →
      PendStepX A (fun _ => 0) (fun _ => 0) s s'

/-- A `PendStepX` step is a `PendStep` step. -/
theorem PendStepX.toPendStep {c p : Nat → Nat} {s s' : GState} (h : PendStepX A c p s s') :
    PendStep A c p s s' := by
  cases h
  case getInc h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
    refine .getInc h1 h2 (fun hw => ?_) h4 h5 h6 h7 h8 h9 h10
    obtain ⟨o, a1, a2, a3, a4, a5, a6, a7, -⟩ := h3 hw
    exact ⟨o, a1, a2, a3, a4, a5, a6, a7⟩
  all_goals first
    | (apply PendStep.start <;> assumption) | (apply PendStep.store <;> assumption)
    | (apply PendStep.finish <;> assumption) | (apply PendStep.begin <;> assumption)
    | (apply PendStep.commit <;> assumption) | (apply PendStep.getOpen <;> assumption)
    | (apply PendStep.getInc <;> assumption) | (apply PendStep.getCheck <;> assumption)
    | (apply PendStep.getCommit <;> assumption) | (apply PendStep.getSkip <;> assumption)
    | (apply PendStep.getClose <;> assumption) | (apply PendStep.relCheck <;> assumption)
    | (apply PendStep.relCommit <;> assumption) | (apply PendStep.relAbort <;> assumption)
    | (apply PendStep.staleCheck <;> assumption)

/-- **A failed relaxed test at a stale frozen count** (trusted, docs/TRUST.md;
OPSPLIT 3): another thread's `lean_inc_ref_n(a, n)`, `1 ≤ n`, whose test
read a count at or below `LEAN_RC_STICKY` that has since moved (a release
raising it; the current count may be shared and unfrozen again), skipping
the whole batch (a huge call's first failed test ends its loop): the
increment read at the current count (`EnvPrim`, `Prim.incRefN`), then its
writes undone into stale skips (`IncAdjusts` with no operation in flight to
land, `P₀ = []`, so no pass: `IncAdjust.skip`'s bound), the ledger gaining
one `skippedInc a` per reference and nothing else, nothing else changed. -/
def StaleSkip (A : AddrProfile) (a n : Nat) (s s' : GState) : Prop :=
  1 ≤ n ∧ ∃ g₁ : GState, EnvPrim A (fun _ => 0) (fun q => if q = a then n else 0) s g₁ ∧
    IncAdjusts A s.V.heap s.L s.pendRel s.D PendingOp.staleCheck [] g₁.V g₁.rd g₁.L g₁.pend
      s'.V s'.rd s'.L s'.pend ∧
    s'.held = g₁.held ∧ s'.D = g₁.D ∧ s'.dels = g₁.dels ∧ s'.raw = g₁.raw ∧ s'.resv = g₁.resv ∧
    s'.marks = g₁.marks ∧ s'.L = s.L ++ List.replicate n (.skippedInc a)

/-- **The owed slots a writer settles at one test** (trusted, docs/TRUST.md;
OPSPLIT 3): the first `k` of its outstanding slots, `1 ≤ k`. A copy has at
most one (`PendStep.store` stores a copy's next slot only once `out = []`:
object.cpp's `lean_copy_expand_array` stores a slot and then `lean_inc`s
it): exactly one, settled alone (a record resumed with more is not settled
at all). A fill (`lean_mk_array`: every slot stored, then
`lean_inc_n(v, n - 1)`) settles once its stores are done, all of them or a
chunk of `LEAN_RC_INC_MAX` (`lean_inc_ref_huge_n`'s loop). -/
def WriterSel (w : EdgeWriter) (k : Nat) : Prop :=
  1 ≤ k ∧ k ≤ w.out.length ∧ (∀ src, w.op = .copy src → k = 1 ∧ w.out.length = 1) ∧
    (∀ v, w.op = .fill v → w.cursor = w.size ∧ (k = w.out.length ∨ k = Layout.rcIncMax))

/-- What a writer's settling step asks of the state before it: the writer in
flight, its selected slots (`WriterSel`) all holding `a`, and as many
`edgeInc w.dst a` entries in the ledger. -/
def WriterPre (s : GState) (w : EdgeWriter) (a k : Nat) : Prop :=
  .writer w ∈ s.pend ∧ WriterSel w k ∧ (∀ i ∈ w.out.take k, s.slotWord w.dst i = a) ∧
    k ≤ s.L.count (.edgeInc w.dst a)

/-- **The writer takes an increment's references** (trusted,
docs/TRUST.md; OPSPLIT 3): from `s`, an increment of `a` by `k` to `s₁`
(its `k` references produced to the thread), then handed to the writer's
selected slots: the thread's references those before the increment, the
`k` `edgeInc w.dst a` entries gone from the ledger, the slots no longer
outstanding (`out.drop k`), the rest as `s₁` leaves it. -/
def WriterTake (w : EdgeWriter) (a k : Nat) (s s₁ s' : GState) : Prop :=
  s'.V = s₁.V ∧ s'.rd = s₁.rd ∧ s'.held = s.held ∧
    s'.L = Nat.iterate (fun L : List InFlight => L.erase (.edgeInc w.dst a)) k s₁.L ∧
    s'.D = s₁.D ∧ s'.dels = s₁.dels ∧ s'.raw = s₁.raw ∧ s'.resv = s₁.resv ∧ s'.marks = s₁.marks ∧
    s'.pend = s₁.pend.map (fun op => if op = .writer w then .writer { w with out := w.out.drop k } else op)

/-- **A writer's outstanding slots settled without a record** (trusted,
docs/TRUST.md; OPSPLIT 3): all of them (`k = w.out.length`: a failed test
ends the loop), the increment of `a` by `k` either
- at the current count, not shared and unfrozen (`EnvPrim`,
  `Prim.incRefN`: a single-threaded add, or a skip at a frozen count); or
- a failed test at a stale frozen count (`StaleSkip`);
the references then the writer's (`WriterTake`). At a shared, unfrozen
count the slots are settled by checked landings (`WriterLand`). -/
def WriterSettle (A : AddrProfile) (w : EdgeWriter) (a k : Nat) (s s' : GState) : Prop :=
  WriterPre s w a k ∧ ∃ s₁ : GState,
    k = w.out.length ∧
    ((EnvPrim A (fun _ => 0) (fun q => if q = a then k else 0) s s₁ ∧ ¬ s.SharedLive a) ∨
      StaleSkip A a k s s₁) ∧
    WriterTake w a k s s₁ s'

/-- **A writer's checked landing** (trusted, docs/TRUST.md; OPSPLIT 3):
thread `t`'s passed test for the writer's selected slots, its record
`.staleCheck t a` in flight, the add landing and retiring it
(`CheckedLand t a k`, `k ≤ LEAN_RC_INC_MAX`), the references then the
writer's (`WriterTake`). Which test opened the record is not tracked (a
`.staleCheck t a` names no writer), so the landing may retire any check of
`t`'s on `a`, a direct increment's or another writer's, and `EnvStepX.land`
a writer's, though the runtime pairs each copy store with its own
increment (object.cpp:2440-2443): for the other threads a sound
over-approximation, admitting more of their behaviour, which only
strengthens what the call's proofs give (OP3-CHECK-ASSOC, STATUS.md). -/
def WriterLand (A : AddrProfile) (t : Nat) (w : EdgeWriter) (a k : Nat) (s s' : GState) : Prop :=
  WriterPre s w a k ∧ ∃ s₁ : GState, CheckedLand A t a k s s₁ ∧ WriterTake w a k s s₁ s'

/-- **The other threads' steps, every checked increment split at its test**
(trusted, docs/TRUST.md; OPSPLIT 3): `EnvStepP`'s steps but its increments,
with these in their place (the module docstring):
- `prim`: a whole primitive (`EnvPrimX`);
- `staleSkip`: a failed test at a stale frozen count (`StaleSkip`);
- `land`: a passed test's add landing, its record retired (`CheckedLand`);
- `writerSettle`, `writerLand`: an edge writer's owed slots settled at one
  test without a record (`WriterSettle`) or by a checked landing
  (`WriterLand`);
- `pending`: an operation in flight's step (`PendStepX`, a passed test's
  record opened by `PendStepX.staleCheck`), under `EnvStepP.pending`'s rule
  on get windows.
`assumed`, `write`, `del`, `alloc`, `slot`, `walk`, `update` and
`cleanup` are `EnvStepP`'s, premises copied literally; `mark` is
`EnvStepP`'s with one premise added: no passed test's record in flight
(`PendingOp.staleCheck`, of any thread) is on an object it marks. A
marking assumes quiescence (an accepted limitation, STATUS.md: documented
rather than stated as a hypothesis); this states it for the checks in
flight, each an add that must happen: a persistent marking would
otherwise write the count to 0, where the add cannot land (`CheckedLand`
asks for a count below 0). -/
inductive EnvStepX (A : AddrProfile) (Ψ : RetPolicy) (Q P : Nat → Prop) (hf : Nat → Nat) :
    (Nat → Nat) → (Nat → Nat) → GState → GState → Prop
  | prim {c p : Nat → Nat} {s s' : GState} : EnvPrimX A c p s s' → EnvStepX A Ψ Q P hf c p s s'
  | staleSkip {s s' : GState} {a n : Nat} : StaleSkip A a n s s' →
      EnvStepX A Ψ Q P hf (fun _ => 0) (fun q => if q = a then n else 0) s s'
  | land {s s' : GState} {t a n : Nat} : CheckedLand A t a n s s' →
      EnvStepX A Ψ Q P hf (fun _ => 0) (fun q => if q = a then n else 0) s s'
  | writerSettle {s s' : GState} {w : EdgeWriter} {a k : Nat} : WriterSettle A w a k s s' →
      EnvStepX A Ψ Q P hf (fun _ => 0) (fun _ => 0) s s'
  | writerLand {s s' : GState} {t : Nat} {w : EdgeWriter} {a k : Nat} : WriterLand A t w a k s s' →
      EnvStepX A Ψ Q P hf (fun _ => 0) (fun _ => 0) s s'
  | mark {M : List Nat} {s s' : GState} : EnvMark A M s s'.V s'.rd s'.L → s'.held = s.held →
      s'.D = s.D → (∀ x ∈ M, ¬ Q x) → (∀ m ∈ M, ∀ x, s.L.count (.stale m x) = 0) →
      s'.dels = s.dels → s'.raw = s.raw → s'.resv = s.resv → s'.marks = s.marks →
      (∀ m ∈ M, ∀ o, s.V.heap m = some o → ∀ b ∈ o.2.refs, ¬ s.Marked b) →
      (∀ t, ∀ m ∈ M, .staleCheck t m ∉ s.pend) → s'.pend = s.pend →
      EnvStepX A Ψ Q P hf (fun _ => 0) (fun _ => 0) s s'
  | assumed {c p own : Nat → Nat} {s s' : GState} : (∀ q, own q ≤ s.held q) →
      (∀ x, s'.V.heap x ≠ s.V.heap x → s.V.heap x = none ∨ GlobalExclusive s.V.heap s.held own s.L x) →
      s'.held = (fun q => s.held q + p q - c q) → (∀ q, c q ≤ s.held q) → (s.Inv → s'.Inv) →
      s'.L = s.L → s'.D = s.D → s'.dels = s.dels →
      (∀ x o', s.V.heap x = none → s'.V.heap x = some o' → s.V.Apart x o'.extent) →
      (∀ x o, s.V.heap x = some o → ∃ o', s'.V.heap x = some o') →
      s'.V.blocks = s.V.blocks → s'.V.pending = s.V.pending →
      (∀ x o o', s.V.heap x = some o → s'.V.heap x = some o' → o'.1.rc = o.1.rc) →
      (∀ x o', s.V.heap x = none → s'.V.heap x = some o' → o'.1.rc = 0 ∧
        ∀ z, 0 < o'.2.refs.count z →
          ∃ oz, s'.V.heap z = some oz ∧ isUnshared oz.1.rc = false ∧ z ∉ s.D ∧ ¬ s.Marked z) →
      (∀ R : Nat → Nat, (∀ q, R q + c q ≤ s.held q) →
        s.V.LaidOff A (fun a => a ∈ s.D ∨ ¬ s.Sees R a) s.rd →
        s'.V.LaidOff A (fun a => a ∈ s'.D ∨ ¬ s'.Sees R a) s'.rd) →
      (∀ b ∈ s.V.pending, ∀ x, b.1 ≤ x → x < b.1 + b.2 → s'.rd x = s.rd x) →
      s'.raw = s.raw → s'.resv = s.resv → s'.marks = s.marks → s'.pend = s.pend →
      EnvStepX A Ψ Q P hf c p s s'
  | write {c p : Nat → Nat} {s s' : GState} {x : Nat} {o : Obj} {b : ObjBody} :
      s.V.heap x = some o → SlotWrite o.2 b → x ∉ s.D → (Q x → P x) →
      (¬ LRetained hf s x ∨ ((∃ size w, o.2 = .sealed .thunk size w) ∧ isUnshared o.1.rc = false ∧
        ∀ y z, 0 < c y → OwnedReach s.V.heap s.L (fun _ => True) (· = y) z →
          ∃ oz, s.V.heap z = some oz ∧ isUnshared oz.1.rc = false ∧ ¬ s.Marked z) ∨
        RefSwapOK Ψ Q hf c s x o b) →
      s'.V = { s.V with heap := s.V.heap.set x (o.1, b) } →
      (∀ y, c y = b.refs.count y) → (∀ y, p y = o.2.refs.count y) →
      (∀ y, c y ≤ s.held y) → s'.held = (fun y => s.held y + p y - c y) →
      (∀ y, s.L.count (.stale x y) = 0) → s'.L = s.L → s'.D = s.D → s'.dels = s.dels →
      (isUnshared o.1.rc = false →
        ∀ y, 0 < c y → ∃ oy, s.V.heap y = some oy ∧ isUnshared oy.1.rc = false ∧ ¬ s.Marked y) →
      WritesOnly s.rd s'.rd x o.extent → (ObjAt A s.rd x o → ObjAt A s'.rd x (o.1, b)) →
      s'.raw = s.raw → s'.resv = s.resv → (s'.rd = s.rd ∨ b ≠ o.2) → s'.marks = s.marks →
      s'.pend = s.pend → ((∃ size v, o.2 = .sealed .ref size v) → ∀ op ∈ s.pend, op.getWord? x = none) →
      EnvStepX A Ψ Q P hf c p s s'
  | del {c : Nat → Nat} {s s' : GState} : DelStep A c s s' → s'.raw = s.raw → s'.resv = s.resv →
      s'.marks = s.marks.map (Marking.unmark s'.D) → s'.pend = s.pend →
      EnvStepX A Ψ Q P hf c (fun _ => 0) s s'
  | alloc {c p : Nat → Nat} {s s' : GState} : AllocStep A c p s s' → s'.marks = s.marks →
      s'.pend = s.pend → EnvStepX A Ψ Q P hf c p s s'
  | slot {c p : Nat → Nat} {s s' : GState} {y : Nat} {o o' : Obj} :
      s.V.heap y = some o → SlotAct y o s.L o' s'.L c p → y ∉ s.D → ¬ Q y → ¬ LRetained hf s y →
      o.SlotGuard → s'.V = { s.V with heap := s.V.heap.set y o' } →
      (∀ q, c q ≤ s.held q) → s'.held = (fun q => s.held q + p q - c q) →
      s'.D = s.D → s'.dels = s.dels →
      WritesOnly s.rd s'.rd y o.extent → (ObjAt A s.rd y o → ObjAt A s'.rd y o') →
      s'.raw = s.raw → s'.resv = s.resv → (s'.rd = s.rd ∨ o' ≠ o) → s'.marks = s.marks →
      s'.pend = s.pend → EnvStepX A Ψ Q P hf c p s s'
  | walk {s s' : GState} : MarkSplit A Q s s' → EnvStepX A Ψ Q P hf (fun _ => 0) (fun _ => 0) s s'
  | update {c p : Nat → Nat} {s s' : GState} {y : Nat} {o o' : Obj} :
      UpdateStep A Q c p s s' y o o' → UpdateKeeps y hf ((Q, hf) :: Ψ) s s' →
      EnvStepX A Ψ Q P hf c p s s'
  | cleanup {c : Nat → Nat} {s s' : GState} : MarkCleanup A c s s' → EnvStepX A Ψ Q P hf c (fun _ => 0) s s'
  | pending {c p : Nat → Nat} {s s' : GState} : PendStepX A c p s s' →
      (∀ x w b l, s'.pend.count (.refGet x w b l) ≠ s.pend.count (.refGet x w b l) → Q x → P x) →
      EnvStepX A Ψ Q P hf c p s s'

/-! ### Lemmas: a writer's settling step -/

section WriterLemmas

/-- A step that closes only a `staleCheck` record is one with no get
window's record changed. -/
theorem refGet_count_erase_staleCheck (P : List PendingOp) (t a x w : Nat) (b : WinPhase) (l : Lender) :
    (P.erase (.staleCheck t a)).count (.refGet x w b l) = P.count (.refGet x w b l) := by
  rw [List.count_erase]; simp


/-- `k` erasures of `e` (`WriterTake`'s ledger). -/
abbrev eraseN (e : InFlight) (k : Nat) (L : List InFlight) : List InFlight :=
  Nat.iterate (fun L : List InFlight => L.erase e) k L

theorem eraseN_succ (e : InFlight) (k : Nat) (L : List InFlight) :
    eraseN e (k + 1) L = (eraseN e k L).erase e := rfl

theorem eraseN_append {e : InFlight} {M : List InFlight} (hM : e ∉ M) :
    ∀ (k : Nat) (L : List InFlight), eraseN e k (L ++ M) = eraseN e k L ++ M
  | 0, _ => rfl
  | k + 1, L => by
    rw [eraseN_succ, eraseN_succ, eraseN_append hM k L, List.erase_append]
    split
    · rfl
    · rw [List.erase_of_not_mem hM, List.erase_of_not_mem ‹_›]

theorem count_eraseN {e x : InFlight} :
    ∀ (k : Nat) (L : List InFlight), (eraseN e k L).count x = L.count x - if e = x then k else 0
  | 0, L => by show L.count x = L.count x - _; simp
  | k + 1, L => by
    rw [eraseN_succ, List.count_erase, count_eraseN k L]
    by_cases h : e = x <;> simp [h] <;> omega

theorem eraseN_perm {e : InFlight} :
    ∀ (k : Nat) (L : List InFlight), k ≤ L.count e → L.Perm (eraseN e k L ++ List.replicate k e)
  | 0, L, _ => by show L.Perm (L ++ []); simp
  | k + 1, L, hk => by
    have ih := eraseN_perm (e := e) k L (by omega)
    have hc := count_eraseN (e := e) (x := e) k L
    simp only [↓reduceIte] at hc
    have hm : e ∈ eraseN e k L := List.count_pos_iff.mp (by rw [hc]; omega)
    rw [eraseN_succ, List.replicate_succ]
    refine ih.trans ?_
    refine ((List.perm_cons_erase hm).append_right _).trans ?_
    exact List.perm_middle.symm

theorem Perm.eraseN {e : InFlight} {L L' : List InFlight} (h : L.Perm L') :
    ∀ k, (eraseN e k L).Perm (eraseN e k L')
  | 0 => h
  | k + 1 => by rw [eraseN_succ, eraseN_succ]; exact (Perm.eraseN h k).erase e

/-- The operations in flight with writer `w`'s record replaced by `w'`'s. -/
abbrev mapWriter (w w' : EdgeWriter) (P : List PendingOp) : List PendingOp :=
  P.map (fun op => if op = .writer w then .writer w' else op)

theorem mapWriter_erase {w w' : EdgeWriter} {r : PendingOp} (hr : ∀ w₀, r ≠ .writer w₀) :
    ∀ P : List PendingOp, (mapWriter w w' P).erase r = mapWriter w w' (P.erase r)
  | [] => rfl
  | x :: P => by
    have ih := mapWriter_erase (w := w) (w' := w') hr P
    have hb : ((if x = .writer w then .writer w' else x) == r) = (x == r) := by
      by_cases hw : x = .writer w
      · subst hw
        simp only [↓reduceIte, beq_eq_false_iff_ne.mpr (fun e => hr w' e.symm),
          beq_eq_false_iff_ne.mpr (fun e => hr w e.symm)]
      · simp [hw]
    simp only [mapWriter, List.map_cons, List.erase_cons, hb] at ih ⊢
    split
    · rfl
    · rw [List.map_cons, ih]

/-- **A stale adjustment after a writer's step**: an adjustment's ledger and
operations in flight may be taken with `k` `edgeInc` entries gone and a
writer's record replaced, its records `rec t c` no writer's. -/
theorem IncAdjust.writerTake {H₀ : LeanHeap} {L₀ : List InFlight} {pr : Nat → Nat} {D : List Nat}
    {rec : Nat → Nat → PendingOp} {P₀ : List PendingOp} (hrec : ∀ t c w₀, rec t c ≠ .writer w₀)
    {e : InFlight} (he : ∀ c, e ≠ .skippedInc c) (k : Nat) (w w' : EdgeWriter)
    {V V' : AllocView} {rd rd' : ByteReader} {L L' : List InFlight} {P P' : List PendingOp}
    (h : IncAdjust A H₀ L₀ pr D rec P₀ V rd L P V' rd' L' P') :
    IncAdjust A H₀ L₀ pr D rec P₀ V rd (eraseN e k L) (mapWriter w w' P) V' rd' (eraseN e k L')
      (mapWriter w w' P') := by
  have hne : ∀ c, e ∉ [InFlight.skippedInc c] := fun c hm => he c (List.mem_singleton.mp hm)
  cases h with
  | pass h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
    rename_i c t o
    rw [← mapWriter_erase (hrec t c)]
    refine .pass h1 h2 h3 h4 h5 h6 ?_ ?_ h9 h10 h11
    · rw [count_eraseN]; simpa [he c] using h7
    · rw [← eraseN_append (hne c)]; exact Perm.eraseN h8 k
  | skip h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
    rename_i c _ _
    rw [eraseN_append (hne c)]
    exact .skip h1 h2 h3 h4 h5 h6 h7 h8 h9 h10

theorem IncAdjusts.writerTake {H₀ : LeanHeap} {L₀ : List InFlight} {pr : Nat → Nat} {D : List Nat}
    {rec : Nat → Nat → PendingOp} {P₀ : List PendingOp} (hrec : ∀ t c w₀, rec t c ≠ .writer w₀)
    {e : InFlight} (he : ∀ c, e ≠ .skippedInc c) (k : Nat) (w w' : EdgeWriter)
    {V V' : AllocView} {rd rd' : ByteReader} {L L' : List InFlight} {P P' : List PendingOp}
    (h : IncAdjusts A H₀ L₀ pr D rec P₀ V rd L P V' rd' L' P') :
    IncAdjusts A H₀ L₀ pr D rec P₀ V rd (eraseN e k L) (mapWriter w w' P) V' rd' (eraseN e k L')
      (mapWriter w w' P') := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact .tail ih (h.writerTake hrec he k w w')

/-- With no operation in flight to land (`P₀ = []`) adjustments are skips,
at any records and any operations in flight before. -/
theorem IncAdjusts.of_nil {H₀ : LeanHeap} {L₀ : List InFlight} {pr : Nat → Nat} {D : List Nat}
    {ρ ρ' : Type} [DecidableEq ρ] [DecidableEq ρ'] {rec : Nat → Nat → ρ} (rec' : Nat → Nat → ρ')
    (P₀' : List ρ') (Q : List ρ')
    {V V' : AllocView} {rd rd' : ByteReader} {L L' : List InFlight} {P P' : List ρ}
    (h : IncAdjusts A H₀ L₀ pr D rec [] V rd L P V' rd' L' P') :
    IncAdjusts A H₀ L₀ pr D rec' P₀' V rd L Q V' rd' L' Q := by
  induction h with
  | refl => exact .refl
  | tail _ h ih =>
    cases h with
    | pass _ _ _ _ _ _ _ _ _ h10 => exact absurd h10 List.not_mem_nil
    | skip h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 => exact .tail ih (.skip h1 h2 h3 h4 h5 h6 h7 h8 h9 h10)

/-- With no operation in flight to land the operations in flight are kept. -/
theorem IncAdjusts.pend_of_nil {H₀ : LeanHeap} {L₀ : List InFlight} {pr : Nat → Nat} {D : List Nat}
    {ρ : Type} [DecidableEq ρ] {rec : Nat → Nat → ρ}
    {V V' : AllocView} {rd rd' : ByteReader} {L L' : List InFlight} {P P' : List ρ}
    (h : IncAdjusts A H₀ L₀ pr D rec [] V rd L P V' rd' L' P') : P' = P := by
  induction h with
  | refl => rfl
  | tail _ h ih =>
    cases h with
    | pass _ _ _ _ _ _ _ _ _ h10 => exact absurd h10 List.not_mem_nil
    | skip => exact ih

theorem StaleSkip.pend {a n : Nat} {s s' : GState} (h : StaleSkip A a n s s') : s'.pend = s.pend := by
  obtain ⟨-, g₁, hp, ha, -⟩ := h
  rw [ha.pend_of_nil, hp.2.2.2.2.2.2.2.2]

/-- A stale skip is a legacy `EnvStale` step, with no pass. -/
theorem StaleSkip.envStale {a n : Nat} {s s' : GState} (h : StaleSkip A a n s s') :
    EnvStale A (fun _ => 0) (fun q => if q = a then n else 0) s s' := by
  obtain ⟨-, g₁, hp, ha, h3, h4, h5, h6, h7, h8, -⟩ := h
  have e := ha.pend_of_nil
  refine ⟨g₁, hp, ?_, h3, h4, h5, h6, h7, h8⟩
  rw [e]; exact ha.of_nil _ _ _

/-- The increment primitive `c = 0`, `p = k` at `a`, with all its premises. -/
theorem prim_incRefN {a k : Nat} {c p : Nat → Nat} {g : GState} {V' : AllocView} {rd' : ByteReader}
    {L' : List InFlight} (hc : c = fun _ => 0) (hp : p = fun q => if q = a then k else 0)
    (hk : 1 ≤ k) (h : Prim A c p g V' rd' L') :
    ∃ o, a ∉ g.D ∧ g.V.heap a = some o ∧ RcRange o.1.rc ∧ CountWordAt A g.V g.rd a ∧
      IncCountApart g.V a ∧ k < 2 ^ 64 ∧ IncRefN a k g.V g.rd (.ok (V', rd')) ∧
      L' = g.L ++ List.replicate (incSkipped o.1.rc k) (.skippedInc a) := by
  have hsg : ∀ x, single x ≠ fun _ => 0 := fun x e => by
    have := congrFun e x; simp at this
  cases h with
  | incRefN hD ho hR hW hA hlt hi =>
    rename_i a' n' o
    have e := congrFun hp a'
    by_cases ha : a' = a
    · subst ha
      have : n' = k := by simpa using e
      subst this; exact ⟨o, hD, ho, hR, hW, hA, hlt, hi, rfl⟩
    · have e' := congrFun hp a
      simp [Ne.symm ha] at e'; omega
  | scratch => have := congrFun hp a; simp at this; omega
  | decRefLive => exact absurd hc (hsg _)
  | decRef => exact absurd hc (hsg _)
  | decRefCold => exact absurd hc (hsg _)
  | freeObject => exact absurd hc (hsg _)
  | miFree => exact absurd hc (hsg _)
  | copySarray => exact absurd hc (hsg _)
  | copyString => exact absurd hc (hsg _)
  | copyArray => exact absurd hc (hsg _)
  | sarrayEnsure => exact absurd hc (hsg _)
  | stringEnsure => exact absurd hc (hsg _)
  | arrayEnsure => exact absurd hc (hsg _)

theorem count_mapWriter_refGet {w w' : EdgeWriter} (x v : Nat) (b : WinPhase) (l : Lender) :
    ∀ P : List PendingOp, (mapWriter w w' P).count (.refGet x v b l) = P.count (.refGet x v b l)
  | [] => rfl
  | y :: P => by
    have ih := count_mapWriter_refGet (w := w) (w' := w') x v b l P
    simp only [mapWriter, List.map_cons, List.count_cons] at ih ⊢
    rw [ih]
    by_cases hy : y = .writer w
    · subst hy; simp
    · simp [hy]

theorem staleCheck_ne_writer (t c : Nat) (w₀ : EdgeWriter) : PendingOp.staleCheck t c ≠ .writer w₀ :=
  fun e => by cases e

theorem edgeInc_ne_skippedInc (r a c : Nat) : InFlight.edgeInc r a ≠ .skippedInc c := fun e => by cases e

theorem edgeInc_not_mem_replicate (r a n c : Nat) :
    InFlight.edgeInc r a ∉ List.replicate n (.skippedInc c) := fun hm =>
  edgeInc_ne_skippedInc r a c (List.eq_of_mem_replicate hm)

/-- **A writer's whole settlement without a record is a legacy `resolve`**:
`k` all the outstanding slots, the legacy step's adjustments the stale
skips (none, at the current count). -/
theorem WriterSettle.resolve {w : EdgeWriter} {a k : Nat} {s s' : GState}
    (h : WriterSettle A w a k s s') :
    PendStep A (fun _ => 0) (fun _ => 0) s s' := by
  obtain ⟨⟨hw, hsel, hslot, hcnt⟩, s₁, hk, hinc, hV, hrd, hheld, hL, hD, hdels, hraw, hresv, hmarks, hpend⟩ := h
  subst hk
  change s'.L = eraseN (.edgeInc w.dst a) w.out.length s₁.L at hL
  have hne : w.out ≠ [] := fun e => by have := hsel.1; rw [e] at this; simp at this
  have hall : ∀ i ∈ w.out, s.slotWord w.dst i = a := fun i hi => hslot i (by simpa using hi)
  have hfill : ∀ v, w.op = .fill v → w.cursor = w.size := fun v hv => (hsel.2.2.2 v hv).1
  have hw' : ({ w with out := w.out.drop w.out.length } : EdgeWriter) = { w with out := [] } := by
    simp
  rw [hw'] at hpend
  have hperm := eraseN_perm (e := .edgeInc w.dst a) _ s.L hcnt
  rcases hinc with ⟨hp, -⟩ | hss
  · obtain ⟨o, hD', ho, hR, hW, hA, hlt, hi, hL₁⟩ := prim_incRefN rfl rfl hsel.1 hp.1
    obtain ⟨-, -, hD₁, -, hdels₁, hraw₁, hresv₁, hmarks₁, hpend₁⟩ := hp
    refine .resolve (t := 0) hw hne hall hfill hD' ho hR hW hA hlt hi hperm ?_ hheld
      (by rw [hD, hD₁]) (by rw [hdels, hdels₁]) (by rw [hraw, hraw₁]) (by rw [hresv, hresv₁])
      (by rw [hmarks, hmarks₁])
    rw [hV, hrd, hL, hpend, hpend₁, hL₁, eraseN_append (edgeInc_not_mem_replicate _ _ _ _)]
    exact .refl
  · obtain ⟨hk1, g₁, hp, ha, hh₁, hD₁, hdels₁, hraw₁, hresv₁, hmarks₁, -⟩ := hss
    obtain ⟨o, hD', ho, hR, hW, hA, hlt, hi, hL₁⟩ := prim_incRefN rfl rfl hk1 hp.1
    have hpg := hp.2.2.2.2.2.2.2.2
    have ha' := (ha.of_nil (fun _ c => PendingOp.staleCheck 0 c) s.pend s.pend).writerTake
      (fun t c w₀ => staleCheck_ne_writer 0 c w₀) (edgeInc_ne_skippedInc w.dst a) w.out.length w
      { w with out := [] }
    refine .resolve (t := 0) hw hne hall hfill hD' ho hR hW hA hlt hi hperm ?_ hheld
      (by rw [hD, hD₁, hp.2.2.1]) (by rw [hdels, hdels₁, hp.2.2.2.2.1])
      (by rw [hraw, hraw₁, hp.2.2.2.2.2.1]) (by rw [hresv, hresv₁, hp.2.2.2.2.2.2.1])
      (by rw [hmarks, hmarks₁, hp.2.2.2.2.2.2.2.1])
    rw [hV, hrd, hL, hpend, ha.pend_of_nil, hpg]
    rw [hL₁, eraseN_append (edgeInc_not_mem_replicate _ _ _ _)] at ha'
    exact ha'

/-- **A writer's whole checked landing is a legacy `resolve`**, its passes
thread `t`'s, and then, if no pass consumed the record, a `staleAbort`
closing it (as `CheckedLand.legacy`). -/
theorem WriterLand.resolve {t : Nat} {w : EdgeWriter} {a k : Nat} {s s' : GState}
    (h : WriterLand A t w a k s s') (hk : k = w.out.length) :
    ∃ s₃ : GState, PendStep A (fun _ => 0) (fun _ => 0) s s₃ ∧
      (∀ x v b l, s₃.pend.count (.refGet x v b l) = s.pend.count (.refGet x v b l)) ∧
      (s' = s₃ ∨ (PendStep A (fun _ => 0) (fun _ => 0) s₃ s' ∧ .staleCheck t a ∈ s₃.pend ∧
        s' = { s₃ with pend := s₃.pend.erase (.staleCheck t a) } ∧
        s₃.pend = mapWriter w { w with out := [] } s.pend)) := by
  obtain ⟨⟨hw, hsel, hslot, hcnt⟩, s₁, hcl, hV, hrd, hheld, hL, hD, hdels, hraw, hresv, hmarks, hpend⟩ := h
  subst hk
  change s'.L = eraseN (.edgeInc w.dst a) w.out.length s₁.L at hL
  have hne : w.out ≠ [] := fun e => by have := hsel.1; rw [e] at this; simp at this
  have hall : ∀ i ∈ w.out, s.slotWord w.dst i = a := fun i hi => hslot i (by simpa using hi)
  have hfill : ∀ v, w.op = .fill v → w.cursor = w.size := fun v hv => (hsel.2.2.2 v hv).1
  have hw' : ({ w with out := w.out.drop w.out.length } : EdgeWriter) = { w with out := [] } := by
    simp
  rw [hw'] at hpend
  have hperm := eraseN_perm (e := .edgeInc w.dst a) _ s.L hcnt
  obtain ⟨hc1, hk1, -, -, s₂, ⟨g₁, hp, ha, hh₂, hD₂, hdels₂, hraw₂, hresv₂, hmarks₂⟩, hP, hL₂, e⟩ := hcl
  subst e
  obtain ⟨o, hD', ho, hR, hW, hA, hlt, hi, hL₁⟩ := prim_incRefN rfl rfl hk1 hp.1
  have hpg := hp.2.2.2.2.2.2.2.2
  have ha' := ha.writerTake (fun _ c w₀ => staleCheck_ne_writer t c w₀) (edgeInc_ne_skippedInc w.dst a)
    w.out.length w { w with out := [] }
  simp only [id] at ha'
  rw [hL₁, hpg, eraseN_append (edgeInc_not_mem_replicate _ _ _ _)] at ha'
  let s₃ : GState := { s' with pend := mapWriter w { w with out := [] } s₂.pend }
  have hres : PendStep A (fun _ => 0) (fun _ => 0) s s₃ := by
    refine .resolve (t := t) hw hne hall hfill hD' ho hR hW hA hlt hi hperm ?_ hheld
      (by rw [hD, hD₂, hp.2.2.1]) (by rw [hdels, hdels₂, hp.2.2.2.2.1])
      (by rw [hraw, hraw₂, hp.2.2.2.2.2.1]) (by rw [hresv, hresv₂, hp.2.2.2.2.2.2.1])
      (by rw [hmarks, hmarks₂, hp.2.2.2.2.2.2.2.1])
    show IncAdjusts _ _ _ _ _ _ _ _ _ _ _ s'.V s'.rd s'.L _
    rw [hV, hrd, hL]
    exact ha'
  have hrm : PendingOp.staleCheck t a ∈ s.pend := List.count_pos_iff.mp (by omega)
  refine ⟨s₃, hres, fun x v b l => ?_, ?_⟩
  · show (mapWriter _ _ s₂.pend).count _ = _
    rw [count_mapWriter_refGet]
    rcases hP with hP | hP <;> rw [hP]
    exact refGet_count_erase_staleCheck _ _ _ _ _ _ _
  · have hpe : s'.pend = (mapWriter w { w with out := [] } s.pend).erase (.staleCheck t a) := by
      rw [hpend, mapWriter_erase (fun w₀ => staleCheck_ne_writer t a w₀)]
    rcases hP with hP | hP
    · have hm3 : PendingOp.staleCheck t a ∈ s₃.pend := by
        show _ ∈ mapWriter _ _ s₂.pend
        rw [hP]; exact List.mem_map.mpr ⟨_, hrm, by simp⟩
      refine .inr ⟨.staleAbort (t := t) (a := a) hm3 rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_, hm3, ?_, ?_⟩
      · show s'.pend = (mapWriter _ _ s₂.pend).erase _; rw [hP]; exact hpe
      · show s' = { s' with pend := (mapWriter _ _ s₂.pend).erase _ }
        rw [hP, ← hpe]
      · show mapWriter _ _ s₂.pend = _; rw [hP]
    · refine .inl ?_
      show s' = { s' with pend := mapWriter w { w with out := [] } s₂.pend }
      rw [hP, ← mapWriter_erase (fun w₀ => staleCheck_ne_writer t a w₀), ← hpe]

end WriterLemmas

/-! ### The projection to the legacy relation -/

/-- **A step of `EnvStepX` as steps of `EnvStepP`**: one step; or two, for
a checked landing whose adjustments kept its record, the second
`PendStep.staleAbort` closing the record (a direct one,
`CheckedLand.legacy`: the legacy `EnvStale` step first; a writer's whole
one, `WriterLand.resolve`: the legacy `PendStep.resolve` first, which also
updates the writer and its ledger); or, for a writer's checked landing of
part of its outstanding slots (a fill's chunk, `k` short of
`w.out.length`), none: the legacy `PendStep.resolve` settles all of them at
once, and a fill whose stores are done stores no more. -/
theorem EnvStepX.legacy {Ψ : RetPolicy} {Q P : Nat → Prop} {hf c p : Nat → Nat} {s s' : GState}
    (h : EnvStepX A Ψ Q P hf c p s s') :
    EnvStepP A Ψ Q P hf c p s s' ∨
      (∃ (s₂ : GState) (t a : Nat), EnvStepP A Ψ Q P hf c p s s₂ ∧ c = (fun _ => 0) ∧
        PendStep A (fun _ => 0) (fun _ => 0) s₂ s' ∧ .staleCheck t a ∈ s₂.pend ∧
        s' = { s₂ with pend := s₂.pend.erase (.staleCheck t a) } ∧
        ((s₂.pend = s.pend ∧ ∃ n, CheckedLand A t a n s s') ∨
          ∃ w, s₂.pend = mapWriter w { w with out := [] } s.pend ∧
            WriterLand A t w a w.out.length s s')) ∨
      (∃ t w a k, k < w.out.length ∧ WriterLand A t w a k s s') := by
  cases h with
  | prim h => exact .inl (.prim h.envPrim)
  | staleSkip h => exact .inl (.stale h.envStale)
  | @land _ _ t a n h =>
    have hm : PendingOp.staleCheck t a ∈ s.pend := List.count_pos_iff.mp (by rw [h.1]; omega)
    obtain ⟨s₂, hs, hP, -, e⟩ := h.envStale
    rcases hP with hP | hP
    · have h' := h
      rw [e] at h'
      subst e
      refine .inr (.inl ⟨s₂, t, a, .stale hs, rfl,
        .staleAbort (by rw [hP]; exact hm) rfl rfl rfl rfl rfl rfl rfl rfl rfl (by rw [hP]),
        by rw [hP]; exact hm, by rw [hP], .inl ⟨hP, n, h'⟩⟩)
    · rw [← hP] at e; subst e; exact .inl (.stale hs)
  | @writerSettle _ _ w a k h =>
    exact .inl (.pending h.resolve fun x v b l hne => absurd (by
      obtain ⟨-, s₁, -, hinc, -, -, -, -, -, -, -, -, -, hpend⟩ := h
      rw [hpend]
      rcases hinc with ⟨hp, -⟩ | hss
      · rw [count_mapWriter_refGet, hp.2.2.2.2.2.2.2.2]
      · rw [count_mapWriter_refGet, hss.pend]) hne)
  | @writerLand _ _ t w a k h =>
    by_cases hk : k = w.out.length
    · obtain ⟨s₃, hres, hcnt, e | ⟨hab, hm, e, hp3⟩⟩ := h.resolve hk
      · subst e; exact .inl (.pending hres fun x v b l hne => absurd (hcnt x v b l) hne)
      · subst hk
        exact .inr (.inl ⟨s₃, t, a, .pending hres fun x v b l hne => absurd (hcnt x v b l) hne, rfl,
          hab, hm, e, .inr ⟨w, hp3, h⟩⟩)
    · exact .inr (.inr ⟨t, w, a, k, Nat.lt_of_le_of_ne h.1.2.1.2.1 hk, h⟩)
  | mark h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 _ h11 => exact .inl (.mark h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11)
  | assumed h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 =>
    exact .inl (.assumed h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20)
  | write h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 =>
    exact .inl (.write h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23)
  | del h1 h2 h3 h4 h5 => exact .inl (.del h1 h2 h3 h4 h5)
  | alloc h1 h2 h3 => exact .inl (.alloc h1 h2 h3)
  | slot h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 =>
    exact .inl (.slot h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18)
  | walk h => exact .inl (.walk h)
  | update h1 h2 => exact .inl (.update h1 h2)
  | cleanup h => exact .inl (.cleanup h)
  | pending h1 h2 => exact .inl (.pending h1.toPendStep h2)

end LeanObjectModel
