/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.DropGlobal
public import LeanObjectModel.CopyFacts

/-!
# The frees', copies' and `ensure_exclusive`'s domains over the global invariant

`DropGlobal.lean` restates a drop's domain over `GlobalInv`. The other
milestone 4 domains that assume `RCSoundMT` are restated here the same
way, with the contracts (`FreeObject`, `MiFree`, `CopySarray`,
`CopyString`, `*EnsureExclusive`) unchanged:

- **Exclusivity** (`GlobalExclusive`). In the state at hand, `a` is an
  object at the single-threaded count 1, the invocation's reference is
  the only one any thread holds (`own a = 1`, `held a = 1`), and, that
  reference aside, `a` is `Unreferenced`: every ledger entry about it is
  a `stale` edge, and each object's edges to it are exactly its `stale`
  entries, slots whose drops are done. So its global count is 1 and no
  transfer is in flight on it. Under `GlobalInv`, a count of 1 does not
  give this by itself: a single-threaded count of 1 with an
  `incPending` entry balances two held references, one of them another
  thread's acquisition whose increment is pending
  (`tests/LeanObjectModelTests/GlobalDomains.lean`). It does, for an
  object the invocation owns a reference to (a borrowed one at count 1
  is its lender's), with the ledger condition `StaleOnly L a`: every
  entry about `a` is a `stale` edge (`GlobalInv.exclusive`).
- **The ledger condition is what makes `lean_is_exclusive` sound.**
  `lean_is_exclusive(o)` (lean.h:790-796) reads only `m_rc`: it is
  `m_rc == 1` on a single-threaded object and false on every other (a
  multi-threaded, persistent or overflowed count is never exclusive,
  whatever its value). It relies on the ownership discipline: a
  single-threaded object is reachable only from its owning thread
  (`lean_mark_mt` makes everything a shared object reaches
  multi-threaded before it is shared), so no other thread holds it or
  has a transfer in flight on it, and the owning thread, at a call
  boundary, has finished its own. `StaleOnly` says that of the ledger,
  which does not tie entries to threads. It is a separate premise on
  the other threads, like `DropLedgerOK`, which neither the runtime's
  test nor `GlobalInv` supplies (the pending-increment state of the
  tests passes the test and fails `StaleOnly`).
- **Exclusivity is a property of one state.** `GlobalInv` does not say
  which thread may start an acquisition (`GlobalCount.acquire` adds an
  `incPending` entry for any live object), and `held` does not count
  borrowed aliases. That no other thread acquires an exclusive object
  between `ensure_exclusive` and the end of an in-place update of it is
  the same ownership discipline (a single-threaded object is its
  owning thread's alone), not derived here. What is proved of the state:
  an exclusive object is reached by no value, held at another word,
  whose graph has no `stale` source (`GlobalExclusive.not_reachable`);
  and a write to a scalar array's bytes keeps `GlobalInv`, which counts
  references only (`GlobalInv.setSarray`).
- **Frees** (`FreeRightGlobal`, `FreeObjectPreGlobal`,
  `MiFreePreGlobal`): `FreeRight` with `GlobalInv` for `RCSoundMT` and
  `StaleOnly` on the freed object for its "no object refers to it" (a
  `stale` slot to it may outlive it, as `GlobalInv` allows), and one
  block recorded at it, valid (`AllocView.BlockOK`, so the free writes
  nothing else) and apart from every other block
  (`AllocView.SoleBlock`); `lean_free_object`'s domain also has the
  object encoded in the bytes (it reads the tag and size fields). The
  free keeps `GlobalInv`, the
  freed object's non-`stale` edges becoming the freeing invocation's
  references (`lean_free_object` leaves the fields to the caller) and
  its `stale` entries going with it (`FreeRightGlobal.freeObject`,
  `MiFreePreGlobal.miFree`); a value some thread still holds whose graph has
  no `stale` source is read after the free as before, from a consistent
  view (`FreeRightGlobal.valueAt`) or from its footprint alone
  (`FreeRightGlobal.valueAt_foot`). The raw-block arm of `MiFreePre` is not
  restated: the view does not record which thread a pending block
  belongs to, and `GlobalInv` reads no pending block
  (`GlobalInv.freePending`).
- **Copies** (`CopySarrayPreGlobal`, `CopyStringPreGlobal`): the copies'
  shape conditions, the argument encoded in the bytes (the copy reads
  its size and payload), with `DropPreGlobal` for `DropPre` (whose
  `DropFrees` makes each block the drop can free the only size
  recorded at its address and apart from every other block). The copy
  keeps `GlobalInv`, the argument's reference consumed and the copy's
  produced, the copy unchanged by the drop that ends the call and
  `GlobalExclusive` after it (`CopySarrayPreGlobal.copy`,
  `CopyStringPreGlobal.copy`); from a consistent view, the copy
  represents the argument's `ByteArray` or `String` and is read from the
  bytes after the call, and a value a thread still holds whose graph has no
  `stale` source is read after it as before
  (`CopySarrayPreGlobal.valueAt`, `CopyStringPreGlobal.valueAt`,
  `freshThenDropGlobal_valueAt`); and likewise from the footprint alone
  (`*.valueAt_foot`, `freshThenDropGlobal_valueAt_foot`).
- **`ensure_exclusive`** (`SarrayEnsureExclusivePreGlobal`,
  `StringEnsureExclusivePreGlobal`): a scalar array (a string) that is
  exclusive (`m_rc == 1`) with `StaleOnly` and its `m_rc` field holding
  the count at an object address (the only bytes `lean_is_exclusive`
  reads; the argument is returned as is, so its size and payload need not
  be initialized), else in the copy's domain.
  Either way the call keeps `GlobalInv` and its result is
  `GlobalExclusive` after it (`SarrayEnsureExclusivePreGlobal.facts`),
  and the values are as the copy's, from a consistent view or from the
  footprint alone (`*.valueAt`, `*.valueAt_foot`).
- The old domains are the empty-ledger case (`*.toFreeRight`,
  `*_nil`, `*.toCopySarrayPre`, ...): with nothing in flight and nothing
  being deleted, each gives the existing domain with `held` as `ext`, so
  every fact proved under it applies. No existing statement changes.

The whole-step facts about copies assume, besides the domain, that
every object of the heap has an extent of at least a header (every
well-formed one has, and so does a constructor still being filled):
the allocator's fresh block is apart from every object, and that must
put it off every object's address. That is not part of a domain.
Nothing is asked of what the dropped object reaches: the allocator may
hand out an address a `stale` edge still points to, but the fresh object
is then not one the drop touches (`DropTouches`), since an edge to it
from what the drop can exhaust would put its count word, at an object,
in the domain's `DropCountWords` (`DropCountWords.avoids`).

The value statements come in two forms. `*.valueAt` assumes a
consistent view of the whole heap before the call (`AllocView.WF`).
`*.valueAt_foot` assumes what `p ⇝[A; rd] x` says through a heap `H` of
the reading thread (`EncodesView A H (· = p) rd`: some reader encodes all
of `H`, the bytes holding its footprints from `p`), and that `H` has the
same shape as the heap before the call on what `p` reaches (`SameShape`:
tag, `m_other` and body, not `m_rc` or `m_cs_sz`; the thread's heap may
record counts other threads have since moved). So what `p` reaches in
the heap before the call is, up to `m_rc` and `m_cs_sz`, part of an
encodable heap; the rest of that heap need be neither encoded nor
closed, and the bytes need hold only the value's footprints and what
the call's domain asks of them (which includes bytes the runtime does
not read, `DropFrees`' encodings). The separation of
what the call writes from what the value reaches comes from the call's
domain (`BlockOK` and `SoleBlock` of a freed block, `FreshBlock` of a
fresh one, `DropPreGlobal.agree_body` of a drop). The copies' forms keep
the whole-step facts' assumptions above, which are of the abstract heap,
not of the bytes.

`lean_copy_expand_array_nonlinear` and `lean_ensure_exclusive_array`
are restated in `ArrayGlobal.lean`: the shared path's increments as one
step under `GlobalInv`, and its exclusive path's move of the elements
(`GlobalCount.copyStale` per element, then `GlobalCount.freeDirect`).
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile}

/-! ## Exclusivity -/

/-- Every ledger entry about `a` is a `stale` edge: no transfer to or
from `a` is in flight, and no lasting correction is about it. -/
def StaleOnly (L : List InFlight) (a : Nat) : Prop :=
  ∀ x ∈ L, x.target = a → x.src.isSome

theorem StaleOnly.nil (a : Nat) : StaleOnly [] a := fun _ h => by cases h

/-- The invocation holds the one reference to `a`, in the state at
hand: `a` is an object at the single-threaded count 1 (what
`lean_is_exclusive` tests); the invocation's reference is the only one
any thread holds (`own a = 1`, `held a = 1`); and, that reference
aside, `a` is `Unreferenced`: every entry about it is a `stale` edge,
and each object's edges to it are exactly its `stale` entries. Under
`GlobalInv` (whose `stale_le` bounds the `stale` entries by the edges)
its global count is then 1, and no transfer is in flight on it.

This is a property of one state. That no other thread starts an
acquisition of `a` before an update of it ends (through a borrowed
alias, which `held` does not count, or a `stale` slot) is the ownership
discipline, not stated here: a single-threaded object is its owning
thread's alone. -/
def GlobalExclusive (H : LeanHeap) (held own : Nat → Nat) (L : List InFlight) (a : Nat) : Prop :=
  (∃ o, H a = some o ∧ o.1.rc = 1) ∧ own a = 1 ∧ held a = 1 ∧
    Unreferenced H (fun c => held c - single a c) L a

section Exclusive

variable {V : AllocView} {H : LeanHeap} {held own : Nat → Nat} {L : List InFlight} {D : List Nat}
  {a : Nat}

/-- A single-threaded count of 1, with only `stale` entries about it and
a reference the invocation owns, is exclusive (`lean_is_exclusive`). -/
theorem GlobalCount.exclusive (h : GlobalCount H held L D) (hown : ∀ q, own q ≤ held q)
    (ha : 1 ≤ own a) (hL : StaleOnly L a) {o : Obj} (ho : H a = some o) (hrc : o.1.rc = 1) :
    GlobalExclusive H held own L a := by
  have hheld : 1 ≤ held a := Nat.le_trans ha (hown a)
  have haD := (h.held_live hheld).1
  have hst := h.stale_le
  obtain ⟨S, hS, hc, -⟩ := h
  have hcount := hc a o 1 ho haD (by rw [hrc]; decide)
  -- the `stale` entries lower the count by at most the edges
  have hL' : ∀ x ∈ L, x.target = a → ∃ c ∈ S, x = .stale c a := fun x hx hxa => by
    obtain ⟨c, rfl⟩ := InFlight.eq_stale hxa (hL x hx hxa)
    exact ⟨c, stale_mem_support hS (fun src => hst src a) hx, rfl⟩
  have hl := ledgerAt_stale hS.1 hL'
  have hle := sum_map_le (S := S) (f := fun c => L.count (.stale c a))
    (g := fun b => ((H b).map fun o => o.2.refs.count a).getD 0) (fun b _ => hst b a)
  have he : edgesFrom H S a = (S.map fun b => ((H b).map fun o => o.2.refs.count a).getD 0).sum :=
    rfl
  have h1 : held a = 1 := by omega
  have hU : Unreferenced H (fun c => held c - single a c) L a :=
    unreferenced_of_balance hS (fun src => hst src a) (by simp only [single_self]; omega) hL
      (by omega)
  have h2 := hown a
  exact ⟨⟨o, ho, hrc⟩, by omega, h1, hU⟩

theorem GlobalInv.exclusive (h : GlobalInv V held L D) (hown : ∀ q, own q ≤ held q)
    (ha : 1 ≤ own a) (hL : StaleOnly L a) {o : Obj} (ho : V.heap a = some o) (hrc : o.1.rc = 1) :
    GlobalExclusive V.heap held own L a :=
  h.1.exclusive hown ha hL ho hrc

/-- An exclusive object's only entries are `stale` edges. -/
theorem GlobalExclusive.staleOnly (h : GlobalExclusive H held own L a) : StaleOnly L a :=
  h.2.2.2.2.1

/-- With an empty ledger, nothing refers to an exclusive object. -/
theorem GlobalExclusive.no_refs_nil (h : GlobalExclusive H held own [] a) :
    ∀ c oc, H c = some oc → a ∉ oc.2.refs := fun c oc hc hm => by
  have := h.2.2.2.2.2 c oc hc
  simp only [List.count_nil] at this
  have := List.count_pos_iff.mpr hm; omega

/-- An exclusive object is reached by no value whose graph has no
`stale` source, held at another word: its only edges are `stale`. So,
in this state, no other value's graph contains it; that this lasts
through an update is the ownership discipline (`GlobalExclusive`). -/
theorem GlobalExclusive.not_reachable (h : GlobalExclusive H held own L a) {q : Nat} (hq : q ≠ a)
    (hst : ∀ y ∈ L, ∀ b, y.src = some b → ¬ Reachable H (· = q) b) :
    ¬ Reachable H (· = q) a := by
  intro hr
  cases hr with
  | root e => exact hq e.symm
  | @edge b _ ob hb hob hm =>
    have k := h.2.2.2.2.2 b ob hob
    have hpos := List.count_pos_iff.mpr hm
    rw [k] at hpos
    exact hst _ (List.count_pos_iff.mp hpos) b rfl hb

/-- A write to a scalar array's bytes and size (`lean_sarray_uset` and
friends, an in-place update of an exclusive one; nothing it refers to
changes) keeps the invariant. The invariant counts references only, so
this needs no exclusivity: exclusivity is what makes the write
invisible to other threads. -/
theorem GlobalInv.setSarray (h : GlobalInv V held L D) {hdr : ObjHdr} {cap : Nat}
    {data : List UInt8} (ha : V.heap a = some (hdr, .sarray cap data)) (cap' : Nat)
    (data' : List UInt8) :
    GlobalInv { V with heap := V.heap.set a (hdr, .sarray cap' data') } held L D := by
  refine ⟨h.1.setBody (op := (hdr, .sarray cap data)) ha (.sarray cap' data') (fun c => ?_)
    (fun c _ _ => ⟨by simp [ObjBody.refs, ObjBody.fields], rfl, fun x hx _ => .inl hx, fun _ => rfl⟩)
    (fun src c => ?_), h.2⟩
  · simp [ObjBody.refs, ObjBody.fields]
  · refine Nat.le_trans (h.1.stale_le src c) (refsCount_set_ge ha (fun c => ?_) src c)
    simp [ObjBody.refs, ObjBody.fields]

end Exclusive

/-! ## Frees -/

/-- The right to free the object at `p` over the global invariant
(`FreeRight` with `GlobalInv` for `RCSoundMT`): the invariant holds with
the threads' references `held`, the ledger `L` and the objects `D`
being deleted; the invocation's references `own` (those it may end) are
among `held`, one of them to `p`; every entry about `p` is a `stale`
edge (`StaleOnly`: no other thread has a transfer in flight on it, the
`lean_is_exclusive` premise); its storage is one allocator block of
`V`, the only block recorded at `p` (so the size the domain checks is
the one the free uses) and apart from every other block (so `p` is not
inside another allocation; `AllocView.SoleBlock`), and valid (`AllocView.BlockOK`: it holds the
object and is apart from every other object and pending block, so the
free, which may overwrite the whole block, writes nothing else, as
`DropFrees` says of a deletion's blocks); and its count is the
single-threaded 1 of that reference. Then the
invocation holds the one reference to `p` (`GlobalExclusive`), and every
edge to `p` is a `stale` one, which may outlive it. -/
def FreeRightGlobal (A : AddrProfile) (V : AllocView) (held own : Nat → Nat) (L : List InFlight) (D : List Nat)
    (p : Nat) : Prop :=
  GlobalInv V held L D ∧ (∀ q, own q ≤ held q) ∧ 1 ≤ own p ∧ StaleOnly L p ∧
    (∃ n, (p, n) ∈ V.blocks ∧ V.BlockOK A (p, n) ∧ V.SoleBlock p n) ∧
    ∃ o, V.heap p = some o ∧ o.1.rc = 1

/-- `lean_free_object(o)`'s domain over the global invariant: the right
to free, at a contracted kind whose block was allocated with the size
the free derives (`AllocBacked`), and the object encoded in the bytes
`rd` the free starts from (`ObjAt`: `lean_free_object` dispatches on the
stored tag and derives the size from the stored header and capacity). -/
def FreeObjectPreGlobal (A : AddrProfile) (V : AllocView) (held own : Nat → Nat) (L : List InFlight) (D : List Nat)
    (p : Nat) (rd : ByteReader) : Prop :=
  FreeRightGlobal A V held own L D p ∧
    ∃ o, V.heap p = some o ∧ FreeObjectKind o.2 ∧ AllocBacked V p o ∧ ObjAt A rd p o

/-- `mi_free(p)` and `mi_free_size(p, n)`'s domain over the global
invariant, for an object: the right to free it, for the sized form
allocated with that size, and no pending record at its address (so the
free is the object's, not a raw block's). (`MiFreePre`'s other arm, a pending raw block
the caller owns, is not restated: the view does not record which
thread a pending block belongs to, and the invariant reads no pending
block, `GlobalInv.freePending`.) -/
def MiFreePreGlobal (A : AddrProfile) (V : AllocView) (held own : Nat → Nat) (L : List InFlight) (D : List Nat)
    (p : Nat) (sz : Option Nat) : Prop :=
  FreeRightGlobal A V held own L D p ∧ (∀ m, sz = some m → (p, m) ∈ V.blocks) ∧
    ∀ q ∈ V.pending, q.1 ≠ p

section Frees

variable {V V' : AllocView} {rd rd' : ByteReader} {held own : Nat → Nat} {L : List InFlight}
  {D : List Nat} {p : Nat}

theorem FreeRightGlobal.exclusive (h : FreeRightGlobal A V held own L D p) :
    GlobalExclusive V.heap held own L p := by
  obtain ⟨hG, hown, hp, hL, -, _, ho, hrc⟩ := h
  exact hG.exclusive hown hp hL ho hrc

/-- With nothing being deleted and no entry lowering a tracked count,
the right to free over the global invariant is the right to free, with
`held` as `ext`; with an empty ledger, nothing refers to the object. -/
theorem FreeRightGlobal.toFreeRight (h : FreeRightGlobal A V held own L [] p)
    (hL : ∀ c o n, V.heap c = some o → (rcKind o.1.rc).logical = some n → 0 ≤ ledgerAt L c)
    (hno : ∀ c oc, V.heap c = some oc → p ∉ oc.2.refs) : FreeRight V held own p := by
  obtain ⟨hG, hown, hp, -, ⟨n, hn, -⟩, o, ho, hrc⟩ := h
  exact ⟨⟨hG.1.rcSoundMT hL, hown, hp⟩, ⟨n, hn⟩, o, ho, hrc, hno⟩

/-- The empty ledger: the right to free over the global invariant with
nothing in flight and nothing being deleted is `FreeRight`. -/
theorem FreeRightGlobal.toFreeRight_nil (h : FreeRightGlobal A V held own [] [] p) :
    FreeRight V held own p :=
  h.toFreeRight (fun _ _ _ _ _ => Int.le_refl _) h.exclusive.no_refs_nil

theorem FreeObjectPreGlobal.toFreeObjectPre_nil (h : FreeObjectPreGlobal A V held own [] [] p rd) :
    FreeObjectPre V held own p := by
  obtain ⟨hr, o, h1, h2, h3, -⟩ := h
  exact ⟨hr.toFreeRight_nil, o, h1, h2, h3⟩

theorem MiFreePreGlobal.toMiFreePre_nil {sz : Option Nat} (h : MiFreePreGlobal A V held own [] [] p sz) :
    MiFreePre V held own p sz :=
  .inr ⟨h.1.toFreeRight_nil, h.2.1⟩

/-- The free of a pending block changes nothing the invariant reads. -/
theorem GlobalInv.freePending (h : GlobalInv V held L D) (P : List (Nat × Nat)) :
    GlobalInv { V with pending := P } held L D := h

/-- The `stale` entries of an object's every edge. -/
theorem ledgerAt_map_stale (p : Nat) (l : List Nat) (c : Nat) :
    ledgerAt (l.map (InFlight.stale p)) c = -(l.count c : Int) := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.map_cons, ledgerAt_cons, ih, List.count_cons]
    simp only [InFlight.target, InFlight.weight, beq_iff_eq]
    by_cases hb : b = c
    · subst hb; simp; omega
    · simp [hb]

theorem count_map_stale (p : Nat) (l : List Nat) (src c : Nat) :
    (l.map (InFlight.stale p)).count (.stale src c) = if src = p then l.count c else 0 := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [List.map_cons, List.count_cons, ih, List.count_cons]
    by_cases hs : src = p
    · subst hs; by_cases hb : b = c
      · subst hb; simp
      · simp [hb]
    · simp [hs, Ne.symm hs]

/-- The free of an object at raw count 1 whose one reference the
freeing thread holds, every entry about it a `stale` edge
(`lean_free_object`, `mi_free` of an object): its edges that are not
`stale` become the freeing thread's references (the caller accounts for
the fields), its `stale` entries go with it, and its reference is
consumed. It is `GlobalCount.freeDirect` after each such edge has been
taken over. -/
theorem GlobalCount.freeOwned {H : LeanHeap} (h : GlobalCount H held L D) {op : Obj}
    (hp : H p = some op) (hrc : op.1.rc = 1) (hheld : held p = 1) (hL : StaleOnly L p)
    (hself : op.2.refs.count p = L.count (.stale p p)) :
    GlobalCount (H.erase p)
      (fun c => held c + (op.2.refs.count c - L.count (.stale p c)) - single p c)
      (L.filter fun x => x.src ≠ some p) D := by
  have hst := h.stale_le
  have hle : ∀ c, L.count (.stale p c) ≤ op.2.refs.count c := fun c => by
    have := hst p c; simpa [hp] using this
  let L₁ := L.filter (fun x => x.src ≠ some p) ++ op.2.refs.map (InFlight.stale p)
  let held₁ : Nat → Nat := fun c => held c + (op.2.refs.count c - L.count (.stale p c))
  have hcnt : ∀ src c, L₁.count (.stale src c) =
      if src = p then op.2.refs.count c else L.count (.stale src c) := fun src c => by
    simp only [L₁, List.count_append, count_map_stale]
    by_cases hs : src = p
    · subst hs
      simp only [ite_true]
      rw [List.count_eq_zero_of_not_mem fun hm => by simp [InFlight.src] at hm]; simp
    · simp only [hs, ite_false, Nat.add_zero]
      exact List.count_filter (by simp [InFlight.src, hs])
  have h₁ : GlobalCount H held₁ L₁ D := by
    refine h.ledger (fun c => ?_) (fun c hc hU => ?_) (fun src c => ?_)
    · simp only [L₁, held₁, ledgerAt_append, ledgerAt_filter_src, ledgerAt_map_stale]
      have := hle c; push_cast; omega
    · have hk : op.2.refs.count c = L.count (.stale p c) := hU.2.2 p op hp
      refine hU.of_ledger (by simp [held₁, hk]) (fun x hx _ => ?_) (fun src => ?_)
      · rcases List.mem_append.mp hx with hx | hx
        · exact .inl (List.mem_filter.mp hx).1
        · obtain ⟨b, -, rfl⟩ := List.mem_map.mp hx; exact .inr rfl
      · rw [hcnt]; split
        · next e => subst e; exact hk
        · rfl
    · rw [hcnt]; split
      · next e => subst e; simp [hp]
      · exact hst src c
  have hheld₁ : held₁ p = 1 := by simp [held₁, hself, hheld]
  have h₂ := h₁.freeDirect hp hrc hheld₁ (fun x hx hxp => by
      rcases List.mem_append.mp hx with hx | hx
      · exact hL x (List.mem_filter.mp hx).1 hxp
      · obtain ⟨b, -, rfl⟩ := List.mem_map.mp hx; rfl)
    (fun c => by rw [hcnt]; simp)
  have e : L₁.filter (fun x => x.src ≠ some p) = L.filter fun x => x.src ≠ some p := by
    have h0 : (op.2.refs.map (InFlight.stale p)).filter (fun x => x.src ≠ some p) = [] :=
      List.filter_eq_nil_iff.mpr fun x hx => by
        obtain ⟨b, -, rfl⟩ := List.mem_map.mp hx; simp [InFlight.src]
    simp only [L₁, List.filter_append, h0, List.append_nil, List.filter_filter, Bool.and_self]
  rw [e] at h₂
  exact h₂

/-- `lean_free_object` and the free of an object's block, with the right
to free over the global invariant, as one step: the invariant holds
after it, the object's non-`stale` edges now the freeing invocation's
references and its `stale` entries gone, its reference consumed; and
the object was held by no other thread, its global count 1. -/
theorem FreeRightGlobal.freeObject (h : FreeRightGlobal A V held own L D p)
    (hf : FreeObject p V rd (.ok (V', rd'))) :
    ∃ op, V.heap p = some op ∧ held p = 1 ∧ own p = 1 ∧
      GlobalInv V' (fun c => held c + (op.2.refs.count c - L.count (.stale p c)) - single p c)
        (L.filter fun x => x.src ≠ some p) D ∧
      ∀ q, own q + (op.2.refs.count q - L.count (.stale p q)) - single p q ≤
        held q + (op.2.refs.count q - L.count (.stale p q)) - single p q := by
  have hx := h.exclusive
  obtain ⟨hG, hown, -, hL, -, o, ho, hrc⟩ := h
  obtain ⟨o', n, ho', hn, rfl, -⟩ := hf
  rw [ho] at ho'; cases ho'
  have hpD : p ∉ D := (hG.1.held_live (by rw [hx.2.2.1]; exact Nat.le_refl _)).1
  refine ⟨o, ho, hx.2.2.1, hx.2.1, ⟨hG.1.freeOwned ho hrc hx.2.2.1 hL (hx.2.2.2.2.2 p o ho),
    fun c hc => ?_⟩,
    fun q => ?_⟩
  · obtain ⟨m, hm⟩ := hG.2 c hc
    have hcp : c ≠ p := fun e => hpD (e ▸ hc)
    exact ⟨m, List.mem_filter.mpr ⟨hm, by simp [hcp]⟩⟩
  · have := hown q
    by_cases hq : q = p
    · subst hq; simp only [single_self]; have := hx.2.1; omega
    · simp only [single_ne hq]; omega

theorem FreeObjectPreGlobal.freeObject (h : FreeObjectPreGlobal A V held own L D p rd)
    (hf : FreeObject p V rd (.ok (V', rd'))) :
    ∃ op, V.heap p = some op ∧ held p = 1 ∧ own p = 1 ∧
      GlobalInv V' (fun c => held c + (op.2.refs.count c - L.count (.stale p c)) - single p c)
        (L.filter fun x => x.src ≠ some p) D := by
  obtain ⟨op, h1, h2, h3, h4, -⟩ := h.1.freeObject hf
  exact ⟨op, h1, h2, h3, h4⟩

/-- `mi_free` and `mi_free_size` of an object, in their domain over the
global invariant: `FreeRightGlobal.freeObject`'s (no pending record is
at the address, so the outcome is the object's free). -/
theorem MiFreePreGlobal.miFree {sz : Option Nat} (h : MiFreePreGlobal A V held own L D p sz)
    (hf : MiFree p V rd (.ok (V', rd'))) :
    ∃ op, V.heap p = some op ∧ held p = 1 ∧
      GlobalInv V' (fun c => held c + (op.2.refs.count c - L.count (.stale p c)) - single p c)
        (L.filter fun x => x.src ≠ some p) D := by
  rcases hf with ⟨n, hn, -⟩ | hf
  · exact absurd rfl (h.2.2 _ hn)
  · obtain ⟨op, h1, h2, -, h4, -⟩ := h.1.freeObject hf
    exact ⟨op, h1, h2, h4⟩

/-- A value some thread holds at a word other than the freed object,
whose graph has no `stale` source, is read after the free as before
(`q ⇝[A; rd'] x`, through the heap before it) and holds in the heap after
it, from a consistent view: the freed object's only edges are `stale`
ones, so the value does not reach it, and its block is apart from every
other object. -/
theorem FreeRightGlobal.valueAt {α : Type} [LeanRepr α] [LeanRepr.Local α] (hV : V.WF A rd)
    (h : FreeRightGlobal A V held own L D p) (hf : FreeObject p V rd (.ok (V', rd'))) {x : α}
    {q : Nat} (hx : LeanRepr.boxed V.heap x q) (hq : q ≠ p)
    (hst : ∀ y ∈ L, ∀ b, y.src = some b → ¬ Reachable V.heap (· = q) b) :
    (q ⇝[A; rd'] x) ∧ LeanRepr.boxed V'.heap x q := by
  have hnr : ∀ c, Reachable V.heap (· = q) c → c ≠ p := fun c hc e =>
    h.exclusive.not_reachable hq hst (e ▸ hc)
  obtain ⟨o, n, ho, hn, rfl, hw⟩ := hf
  have hshape : ∀ c, c ≠ p → SameShape V.heap (V.heap.erase p) c := fun c hc => by
    unfold SameShape; simp [LeanHeap.erase, hc]
  refine ⟨⟨V.heap, (hV.1.toView).congr fun c oc hr hc s hs => ?_, hx⟩,
    LeanRepr.Local.frame (fun c hc => hshape c (hnr c hc.reachable)) hx⟩
  have hcp := hnr c (hr.reachable hV.1 (by simp [hc]))
  have hoa := hV.1.objAt hc
  refine BytesAt.agree (hoa.footAt s hs) (FootAt.of_agree_body hoa (fun y h1 h2 => hw y ?_) s hs)
  rcases (hV.2.2.2.2.1 _ hn).2.1 c oc hc hcp with h3 | h3 <;> simp only at h3 <;> omega

/-- `FreeRightGlobal.valueAt` from the footprint alone: the value read
through a heap `H` of the reading thread (`EncodesView A H (· = q) rd`)
of the same shape as the heap before the free on what `q` reaches, with no
consistent view of the whole heap (that heap need not be encoded or
closed). The free writes only the freed object's block, which the
domain pins (`SoleBlock`: the only size recorded at `p`) and keeps apart
from every other object (`BlockOK`). The view after the free is of the
same heap `H`. -/
theorem FreeRightGlobal.valueAt_foot {α : Type} [LeanRepr α] [LeanRepr.Local α]
    (h : FreeRightGlobal A V held own L D p) (hf : FreeObject p V rd (.ok (V', rd'))) {x : α}
    {q : Nat} {H : LeanHeap} (hE : EncodesView A H (· = q) rd) (hx : LeanRepr.boxed H x q)
    (hH : ∀ c, Reachable H (· = q) c → SameShape H V.heap c) (hq : q ≠ p)
    (hst : ∀ y ∈ L, ∀ b, y.src = some b → ¬ Reachable V.heap (· = q) b) :
    EncodesView A H (· = q) rd' ∧ (q ⇝[A; rd'] x) ∧ LeanRepr.boxed V'.heap x q := by
  have hnr : ∀ c, Reachable V.heap (· = q) c → c ≠ p := fun c hc e =>
    h.exclusive.not_reachable hq hst (e ▸ hc)
  obtain ⟨-, -, -, -, ⟨n₀, -, hok, hsole⟩, -⟩ := h
  obtain ⟨o, n, ho, hn, rfl, hw⟩ := hf
  obtain rfl := hsole.1 n hn
  obtain ⟨rd₀, hE₀⟩ := hE.encodes
  have hxV : LeanRepr.boxed V.heap x q :=
    LeanRepr.Local.frame (fun c hc => hH c hc.reachable) hx
  have hshape : ∀ c, c ≠ p → SameShape V.heap (V.heap.erase p) c := fun c hc => by
    unfold SameShape; simp [LeanHeap.erase, hc]
  have hE' := hE.of_agree_body fun c oc hr hc y h1 h2 => hw y (by
    have hR := hr.reachable hE₀ (by simp [hc])
    obtain ⟨oc', hcV, -, hext⟩ := (hH c hR).obj hc
    rcases hok.2.1 c oc' hcV (hnr c (hR.of_shape hH)) with h3 | h3 <;> simp only at h3 <;> omega)
  exact ⟨hE', ⟨_, hE', hx⟩,
    LeanRepr.Local.frame (fun c hc => hshape c (hnr c hc.reachable)) hxV⟩

end Frees

/-! ## A fresh object, then a drop: the copies' shape -/

/-- No object reachable from `a` has an edge to an address without an
object. A closed heap has this (`AllocView.WF`); a `stale` edge that
outlived its target, in what `a` reaches, breaks it. -/
def ReachClosed (H : LeanHeap) (a : Nat) : Prop :=
  ∀ c o, Reachable H (· = a) c → H c = some o → ∀ x ∈ o.2.refs, (H x).isSome

theorem LeanHeap.Closed.reachClosed {H : LeanHeap} (h : H.Closed) (a : Nat) : ReachClosed H a :=
  fun c o _ ho x hx => h c o ho x hx

/-- A heap of the same shape as a closed heap on what `p` reaches there is
closed on what `p` reaches. -/
theorem ReachClosed.of_shape {H H' : LeanHeap} {p : Nat} (hcl : H.Closed)
    (hH : ∀ c, Reachable H (· = p) c → SameShape H H' c) : ReachClosed H' p := by
  intro c oc hr hc x hx
  have hR := hr.to_shape hH
  have hs : SameShape H' H c := (hH c hR).symm
  obtain ⟨oc', hc', he, -⟩ := hs.obj hc
  have hx' : x ∈ oc'.2.refs := by simp only [ObjBody.refs] at hx ⊢; rw [he]; exact hx
  have hl := hcl c oc' hc' x hx'
  unfold LeanHeap.Live at hl
  show (H' x).isSome
  rw [(hH x (.edge hR hc' hx')).isSome]; exact hl

theorem rcBytes_length (rc : Int) : (rcBytes rc).length = 4 := by simp [rcBytes]

section Fresh

variable {H : LeanHeap} {held own : Nat → Nat} {L L₂ : List InFlight} {D : List Nat} {a r : Nat}
  {o : Obj} {V V' : AllocView} {rd rd₁ rd' : ByteReader}

/-- Nothing `a` reaches in `H` has an edge to `r`. A heap closed on what
`a` reaches, with no object at `r`, has this: what the value lemmas
need of a value read through an encoding heap, whose reach is closed
there (`reachable_set_fresh`). -/
theorem ReachClosed.avoids (hcl : ReachClosed H a) (hr : H r = none) :
    ∀ c oc, Reachable H (· = a) c → H c = some oc → r ∉ oc.2.refs := fun c oc hR hc hm => by
  have := hcl c oc hR hc r hm; rw [hr] at this; cases this

/-- From a root other than `r`, nothing it reaches having an edge to
`r`, what it reaches is not `r`. -/
theorem Reachable.ne_of_avoids (har : a ≠ r)
    (hav : ∀ c oc, Reachable H (· = a) c → H c = some oc → r ∉ oc.2.refs) {c : Nat}
    (h : Reachable H (· = a) c) : c ≠ r := by
  cases h with
  | root e => rw [e]; exact har
  | @edge b _ ob hb hob hm => intro e; subst e; exact hav b ob hb hob hm

/-- From a root other than a fresh address `r`, nothing it reaches
having an edge to `r`, the reach in the heap with an object at `r` is
the reach before. -/
theorem reachable_set_fresh (har : a ≠ r)
    (hav : ∀ c oc, Reachable H (· = a) c → H c = some oc → r ∉ oc.2.refs) {c : Nat}
    (h : Reachable (H.set r o) (· = a) c) : c ≠ r ∧ Reachable H (· = a) c := by
  induction h with
  | root e => subst e; exact ⟨har, .root rfl⟩
  | @edge b c ob _ hb hm ih =>
    obtain ⟨hbr, hR⟩ := ih
    have hb' : H b = some ob := by simpa [LeanHeap.set, hbr] using hb
    refine ⟨fun e => ?_, .edge hR hb' hm⟩
    subst e; exact hav b ob hR hb' hm

/-- Objects none at `r`, none with an edge to `r`, have no edge to `r`
in the heap with an object at `r`. -/
theorem edgesFrom_set_fresh {R : List Nat}
    (hR : ∀ b ∈ R, b ≠ r ∧ ∀ ob, H b = some ob → r ∉ ob.2.refs) : edgesFrom (H.set r o) R r = 0 := by
  rcases Nat.eq_zero_or_pos (edgesFrom (H.set r o) R r) with h0 | h0
  · exact h0
  · obtain ⟨b, hb, ob, hob, hm⟩ := edgesFrom_pos h0
    obtain ⟨hbr, hbR⟩ := hR b hb
    have hob' : H b = some ob := by simpa [LeanHeap.set, hbr] using hob
    exact absurd hm (hbR ob hob')

/-- What the drop of `a` touches has an object when its count words are
readable (`DropCountWords`), so nothing it can exhaust has an edge to an
address without an object in the view. -/
theorem DropCountWords.avoids {V : AllocView} {rd : ByteReader} (hcw : DropCountWords A H V rd a)
    (hr : V.heap r = none) : ∀ c oc, DropExhausts H a c → H c = some oc → r ∉ oc.2.refs :=
  fun c oc hc hoc hm => by
    obtain ⟨o', ho', -⟩ := hcw r (.inr ⟨c, oc, hc, hoc, hm⟩); rw [hr] at ho'; cases ho'

/-- The drop of `a` cannot exhaust the count of a fresh object at count
1 that nothing it can exhaust refers to; and what it can exhaust in the
heap with the fresh object it could before. -/
theorem dropExhausts_set_fresh (hrc : o.1.rc = 1) (har : a ≠ r)
    (hex : ∀ c oc, DropExhausts H a c → H c = some oc → r ∉ oc.2.refs) {c : Nat}
    (h : DropExhausts (H.set r o) a c) : c ≠ r ∧ DropExhausts H a c := by
  induction h with
  | @mk c oc n R hoc hn hR _ hle ih =>
    have hRr : ∀ b ∈ R, b ≠ r ∧ ∀ ob, H b = some ob → r ∉ ob.2.refs := fun b hb =>
      ⟨(ih b hb).1, fun ob hob => hex b ob (ih b hb).2 hob⟩
    have hedges : edgesFrom (H.set r o) R c = edgesFrom H R c :=
      edgesFrom_congr (fun b hb => by simp [LeanHeap.set, (hRr b hb).1]) c
    have hcr : c ≠ r := by
      intro e; subst e
      simp only [LeanHeap.set, ite_true, Option.some.injEq] at hoc; subst hoc
      rw [hrc] at hn
      have h1 : n = 1 := by
        have : (rcKind 1).logical = some 1 := by decide
        rw [this] at hn; exact (Option.some.inj hn).symm
      rw [edgesFrom_set_fresh hRr] at hle
      simp only [Ne.symm har, ite_false, Nat.add_zero] at hle
      omega
    exact ⟨hcr, .mk R (by simpa [LeanHeap.set, hcr] using hoc) hn hR (fun b hb => (ih b hb).2)
      (by rw [← hedges]; exact hle)⟩

/-- What the drop of `a` touches in the heap with a fresh object at
count 1 that nothing it can exhaust refers to it touched before. -/
theorem dropTouches_set_fresh (hrc : o.1.rc = 1) (har : a ≠ r)
    (hex : ∀ c oc, DropExhausts H a c → H c = some oc → r ∉ oc.2.refs) {c : Nat}
    (h : DropTouches (H.set r o) a c) : DropTouches H a c := by
  rcases h with e | ⟨b, ob, hb, hob, hm⟩
  · exact .inl e
  · obtain ⟨hbr, hb'⟩ := dropExhausts_set_fresh hrc har hex hb
    exact .inr ⟨b, ob, hb', by simpa [LeanHeap.set, hbr] using hob, hm⟩

/-- A count word apart from everything else stays so across the addition
of a fresh object, whose block is apart from every object, when every
object is at least a header long. -/
theorem AllocView.CountApart.addObj {E : RuntimeEnv A} {c : Nat} {oc : Obj} (h : V.CountApart c)
    (hoc : V.heap c = some oc) (hext : ∀ c o, V.heap c = some o → 8 ≤ o.extent)
    (hf : V.FreshBlock E o.extent r) : (V.addObj r o).CountApart c := by
  obtain ⟨hob, hpe, hbl⟩ := h
  obtain ⟨hn0, -, -, hap, -, -⟩ := hf
  have h8 := hext c oc hoc
  have hk := hap c oc hoc
  refine ⟨fun d od hd hne => ?_, hpe, fun b hb hne => ?_⟩
  · by_cases hdr : d = r
    · subst hdr
      simp only [AllocView.addObj, LeanHeap.set, ite_true, Option.some.injEq] at hd; subst hd; omega
    · simp only [AllocView.addObj, LeanHeap.set, hdr, ite_false] at hd; exact hob d od hd hne
  · rcases List.mem_cons.mp hb with rfl | hb
    · simp only; omega
    · exact hbl b hb hne

/-- A count word stays readable and writable across the addition of a
fresh object, whose block is apart from every object, when every object
is at least a header long. -/
theorem CountWordAt.addObj {E : RuntimeEnv A} {c : Nat} (h : CountWordAt A V rd c)
    (hext : ∀ c o, V.heap c = some o → 8 ≤ o.extent) (hf : V.FreshBlock E o.extent r)
    (hw : WritesOnly rd rd₁ r o.extent) : CountWordAt A (V.addObj r o) rd₁ c := by
  obtain ⟨oc, hoc, hok, hrr, hby, hx, hca⟩ := h
  have hf₀ := hf
  obtain ⟨hn0, -, -, hap, -, -⟩ := hf
  have h8 := hext c oc hoc
  have hk := hap c oc hoc
  have hcr : c ≠ r := fun e => by subst e; omega
  refine ⟨oc, by simp [AllocView.addObj, LeanHeap.set, hcr, hoc], hok, hrr, fun i hi => ?_, hx,
    fun hd => (hca hd).addObj hoc hext hf₀⟩
  rw [rcBytes_length] at hi
  rw [hw _ (by omega)]; exact hby i (by rw [rcBytes_length]; exact hi)

/-- A fresh block has no object at its address, when every object is at
least a header long (the block is apart from every object). -/
theorem AllocView.FreshBlock.heap_none {E : RuntimeEnv A} {n : Nat}
    (hext : ∀ c o, V.heap c = some o → 8 ≤ o.extent) (hf : V.FreshBlock E n r) :
    V.heap r = none := by
  obtain ⟨hn0, -, -, hap, -, -⟩ := hf
  cases hH : V.heap r with
  | none => rfl
  | some o' => have := hap r o' hH; have := hext r o' hH; omega

/-- The drop's domain survives the addition of a fresh object (`r`, a
fresh block, filled with `o` at count 1 and no references) that the
allocating thread holds: the invocation owns the fresh reference too.
Every object of the heap has an extent of at least a header (as every
well-formed one has, `Obj.extent_ge`; a constructor still being filled
has too). Nothing is asked of what `a` reaches: what the drop can
exhaust has no edge to `r`, which has no object, as the domain's
`DropCountWords` gives (`DropCountWords.avoids`). -/
theorem DropPreGlobal.addFresh {E : RuntimeEnv A} (h : DropPreGlobal A held own L D a V rd)
    (hext : ∀ c o, V.heap c = some o → 8 ≤ o.extent)
    (hf : V.FreshBlock E o.extent r) (hw : WritesOnly rd rd₁ r o.extent) (ho : ObjAt A rd₁ r o)
    (hrefs : o.2.refs = []) (hrc : o.1.rc = 1) :
    V.heap r = none ∧ a ≠ r ∧
      DropPreGlobal A (fun c => held c + single r c) (fun c => own c + single r c) L D a
        (V.addObj r o) rd₁ := by
  have hf₀ := hf
  obtain ⟨hn0, -, -, hap, hpap, hbap⟩ := hf
  have hrnone : V.heap r = none := hf₀.heap_none hext
  have har : a ≠ r := fun e => by
    obtain ⟨-, oa, hoa⟩ := h.live; rw [e, hrnone] at hoa; cases hoa
  have hset : ∀ c, c ≠ r → (V.addObj r o).heap c = V.heap c := fun c hc => by
    simp [AllocView.addObj, LeanHeap.set, hc]
  have hex := h.2.2.2.2.1.avoids hrnone
  have hexh := fun {c} (hc : DropExhausts (V.addObj r o).heap a c) =>
    dropExhausts_set_fresh hrc har hex hc
  -- an object of the heap is apart from the fresh block
  have hag : ∀ c oc, V.heap c = some oc → Agree rd rd₁ c oc.extent := fun c oc hc y h1 h2 =>
    hw y (by rcases hap c oc hc with h3 | h3 <;> omega)
  obtain ⟨⟨hG, hGb⟩, hown, ha, hLok, hcw, hfr⟩ := h
  refine ⟨hrnone, har, ⟨hG.alloc hrnone o hrefs (by rw [hrc]; decide), fun c hc => ?_⟩,
    fun q => Nat.add_le_add_right (hown q) _, by simp [single_ne har]; exact ha,
    fun x hx c hc => hLok x hx c (hexh hc).2,
    fun c hc => (hcw c (dropTouches_set_fresh hrc har hex hc)).addObj hext hf₀ hw,
    fun c hc oc hoc => ?_⟩
  · obtain ⟨n, hn⟩ := hGb c hc; exact ⟨n, List.mem_cons_of_mem _ hn⟩
  obtain ⟨hcr, hE⟩ := hexh hc
  rw [hset c hcr] at hoc
  obtain ⟨hoa, hab, hpk, hk, hbl⟩ := hfr c hE oc hoc
  refine ⟨hoa.frame (hag c oc hoc), hab.transfer rfl rfl fun n hn => List.mem_cons_of_mem _ hn,
    hpk, hk, fun n hb => ?_⟩
  have hb' : (c, n) ∈ V.blocks := by
    rcases List.mem_cons.mp hb with e | hb
    · cases e; exact absurd rfl hcr
    · exact hb
  obtain ⟨⟨⟨o₁, ho₁, hle₁⟩, hapart, hpend, hok⟩, hs1, hs2⟩ := hbl n hb'
  refine ⟨⟨⟨o₁, by rw [hset c hcr]; exact ho₁, hle₁⟩, fun d od hd hne => ?_, hpend, hok⟩,
    fun m hm => ?_, fun b hb₂ hne => ?_⟩
  · by_cases hdr : d = r
    · subst hdr
      simp only [AllocView.addObj, LeanHeap.set, ite_true, Option.some.injEq] at hd; subst hd
      rcases hbap _ hb' with h3 | h3 <;> simp only at h3 ⊢ <;> omega
    · rw [hset d hdr] at hd; exact hapart d od hd hne
  · -- the fresh block is at another address, apart from every block
    rcases List.mem_cons.mp hm with e | hm
    · cases e; exact absurd rfl hcr
    · exact hs1 m hm
  · rcases List.mem_cons.mp hb₂ with rfl | hb₂
    · rcases hbap _ hb' with h3 | h3 <;> simp only at h3 ⊢ <;> omega
    · exact hs2 b hb₂ hne

/-- A ledger of entries of weight `+1` corrects an object's count by
the number of its entries about it. -/
theorem ledgerAt_pos_eq_zero {L : List InFlight} (hw : ∀ x ∈ L, x.weight = 1) {c : Nat}
    (h : ledgerAt L c ≤ 0) : ∀ x ∈ L, x.target ≠ c := by
  induction L with
  | nil => intro x hx; cases hx
  | cons y L ih =>
    have hy := hw y List.mem_cons_self
    have hL : 0 ≤ ledgerAt L c := by
      clear ih h
      induction L with
      | nil => exact Int.le_refl _
      | cons z L ih =>
        rw [ledgerAt_cons]
        have := hw z (by simp)
        have := ih (fun x hx => hw x (by simp at hx ⊢; rcases hx with h | h <;> simp [h])) 
        split <;> omega
    rw [ledgerAt_cons] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · intro e; simp only [e, ite_true] at h; omega
    · refine ih (fun x hx => hw x (List.mem_cons_of_mem _ hx)) ?_ x hx
      split at h <;> omega

/-- An object at a single-threaded count of 1, held once, whose entries
in `L` are `stale` edges, has no entry of weight `+1` in `L₂`: its count
leaves no room for one. -/
theorem GlobalCount.staleOnly_append (h : GlobalCount H held (L ++ L₂) D) {c : Nat} {oc : Obj}
    (hc : H c = some oc) (hcD : c ∉ D) (hrc : oc.1.rc = 1) (hheld : held c = 1)
    (hL : StaleOnly L c) (hw : ∀ x ∈ L₂, x.weight = 1) : StaleOnly (L ++ L₂) c := by
  have hst := h.stale_le
  obtain ⟨S, hS, hcnt, -⟩ := h
  have k := hcnt c oc 1 hc hcD (by rw [hrc]; decide)
  have hL' : ∀ x ∈ L, x.target = c → ∃ d ∈ S, x = .stale d c := fun x hx hxa => by
    obtain ⟨d, rfl⟩ := InFlight.eq_stale hxa (hL x hx hxa)
    refine ⟨d, stale_mem_support hS (L := L ++ L₂) (fun src => hst src c) ?_, rfl⟩
    exact List.mem_append_left _ hx
  have hl := ledgerAt_stale hS.1 hL'
  have hle := sum_map_le (S := S) (f := fun d => L.count (.stale d c))
    (g := fun b => ((H b).map fun o => o.2.refs.count c).getD 0) (fun b _ => by
      have := hst b c; rw [List.count_append] at this; omega)
  have he : edgesFrom H S c = (S.map fun b => ((H b).map fun o => o.2.refs.count c).getD 0).sum :=
    rfl
  rw [ledgerAt_append] at k
  have h0 := ledgerAt_pos_eq_zero hw (c := c) (by omega)
  intro x hx hxc
  rcases List.mem_append.mp hx with hx | hx
  · exact hL x hx hxc
  · exact absurd hxc (h0 x hx)

/-- A fresh object without references at count 1, then the drop of a
reference the invocation owns, in the drop's domain over the global
invariant (the shape of the scalar-array and string copies), as one
step: the invariant holds after it, the dropped reference consumed and
the fresh one produced, the invocation owning it; the fresh object is
unchanged by the drop, and the invocation holds the one reference to it
(`GlobalExclusive`). Every object has an extent of at least a header
(as `DropPreGlobal.addFresh`). -/
theorem freshThenDropGlobal {E : RuntimeEnv A} (h : DropPreGlobal A held own L D a V rd)
    (hext : ∀ c o, V.heap c = some o → 8 ≤ o.extent)
    (hf : V.FreshBlock E o.extent r) (hw : WritesOnly rd rd₁ r o.extent) (ho : ObjAt A rd₁ r o)
    (hrefs : o.2.refs = []) (hrc : o.1.rc = 1)
    (hd : DecRef a (V.addObj r o) rd₁ (.ok (V', rd'))) :
    V.heap r = none ∧ a ≠ r ∧ ∃ L₂, (∀ x ∈ L₂, ∃ c, x = .skippedDrop c) ∧
      GlobalInv V' (fun c => held c + single r c - single a c) (L ++ L₂) D ∧
      (∀ q, own q + single r q - single a q ≤ held q + single r q - single a q) ∧
      V'.heap r = some o ∧
      GlobalExclusive V'.heap (fun c => held c + single r c - single a c)
        (fun c => own c + single r c - single a c) (L ++ L₂) r := by
  have hown₀ := h.2.1
  have hex := h.2.2.2.2.1.avoids (hf.heap_none hext)
  obtain ⟨hrnone, har, h₁⟩ := h.addFresh hext hf hw ho hrefs hrc
  have hUr := h.1.1.unref (.inr hrnone)
  obtain ⟨L₂, hL₂, hG, hown, -⟩ := h₁.decRef hd
  -- the fresh object survives the drop unchanged
  have h₀ : (V.addObj r o).heap r = some o := by simp [AllocView.addObj, LeanHeap.set]
  have hr' : V'.heap r = some o := by
    obtain ⟨oa, hoa, hm⟩ := hd
    split at hm
    · split at hm
      · obtain ⟨rfl, rfl⟩ := hm; exact h₀
      · obtain ⟨-, -, rfl, -, -⟩ := hm
        simp [AllocView.addObj, LeanHeap.setRc, LeanHeap.set, Ne.symm har]
    · obtain ⟨F, H', hD, rfl, -⟩ := hm
      have hrF : r ∉ F := fun hm =>
        (dropExhausts_set_fresh hrc har hex (hD.dropExhausts hm)).1 rfl
      obtain ⟨rc', hdec, h'⟩ := hD.survivors r o h₀ hrF
      have hF : ∀ b ∈ F, b ≠ r ∧ ∀ ob, V.heap b = some ob → r ∉ ob.2.refs := fun b hb =>
        let k := dropExhausts_set_fresh hrc har hex (hD.dropExhausts hb)
        ⟨k.1, fun ob hob => hex b ob k.2 hob⟩
      have h0 : edgesFrom (V.addObj r o).heap F r = 0 := edgesFrom_set_fresh hF
      rw [h0] at hdec; cases hdec
      simpa using h'
  have hheld : held r = 0 := hUr.1
  have hownr : own r = 0 := by have := hown₀ r; omega
  have hrD : r ∉ D := fun hm => by
    obtain ⟨_, e⟩ := h.1.1.deleting_live hm; rw [hrnone] at e; cases e
  have hsr : single a r = 0 := single_ne (Ne.symm har)
  have hstale : StaleOnly (L ++ L₂) r :=
    hG.1.staleOnly_append hr' hrD hrc (by simp [hheld, hsr]) hUr.2.1
      (fun x hx => by obtain ⟨c, _, rfl, -⟩ := hL₂ x hx; rfl)
  have hx := hG.exclusive (own := fun c => own c + single r c - single a c) hown
    (by simp [hownr, hsr]) hstale hr' hrc
  refine ⟨hrnone, har, L₂, fun x hx => let ⟨c, _, e, _⟩ := hL₂ x hx; ⟨c, e⟩, hG, hown, hr', hx⟩

/-- The values, from a consistent view: a value the fresh object
represents is read from the bytes after the drop and holds after it; and
a value some thread still holds after the drop at another word, whose
graph has no `stale` source, is read after the drop as before
(`p ⇝[A; rd'] x`, through the heap before it) and holds after it. -/
theorem freshThenDropGlobal_valueAt {E : RuntimeEnv A} {α : Type} [LeanRepr α] [LeanRepr.Local α]
    (hV : V.WF A rd) (h : DropPreGlobal A held own L D a V rd)
    (hf : V.FreshBlock E o.extent r) (hw : WritesOnly rd rd₁ r o.extent) (ho : ObjAt A rd₁ r o)
    (hrefs : o.2.refs = []) (hrc : o.1.rc = 1)
    (hd : DecRef a (V.addObj r o) rd₁ (.ok (V', rd'))) :
    (∀ x : α, LeanRepr.boxed (V.heap.set r o) x r → (r ⇝[A; rd'] x) ∧ LeanRepr.boxed V'.heap x r) ∧
    ∀ (x : α) (p : Nat), p ≠ r → LeanRepr.boxed V.heap x p →
      ((V.heap p).isSome → single a p < held p) →
      (∀ y ∈ L, ∀ b, y.src = some b → ¬ Reachable V.heap (· = p) b) →
      (p ⇝[A; rd'] x) ∧ LeanRepr.boxed V'.heap x p := by
  have hcl := hV.1.2.1
  have hext : ∀ c o, V.heap c = some o → 8 ≤ o.extent := fun c o hc => Obj.extent_ge (hV.1.objAt hc).2.1
  obtain ⟨hrnone, har, h₁⟩ :=
    h.addFresh hext hf hw ho hrefs hrc
  have hV₁ := (hV.addObj hf hw ho (by simp [hrefs])).1
  have hset : ∀ c, c ≠ r → (V.addObj r o).heap c = V.heap c := fun c hc => by
    simp [AllocView.addObj, LeanHeap.set, hc]
  have hst := h.1.1.stale_le
  refine ⟨fun x hx => h₁.valueAt hV₁ hd hx (fun _ => by simp [single_ne (Ne.symm har)])
    fun y hy b hb hR => ?_, fun x p hpr hx hp hstp => ?_⟩
  · -- the fresh object reaches only itself, and no `stale` entry is from it
    have hbr : b = r := by
      clear hb
      induction hR with
      | root e => exact e
      | @edge c d oc _ hc hm ih =>
        subst ih
        simp only [AllocView.addObj, LeanHeap.set, ite_true, Option.some.injEq] at hc
        subst hc; rw [hrefs] at hm; cases hm
    cases y with
    | stale src c =>
      simp only [InFlight.src, Option.some.injEq] at hb
      have k1 := List.count_pos_iff.mpr hy
      have k2 := hst src c
      have hsr : src = r := by subst hbr; first | exact hb | exact hb.symm
      rw [hsr, hrnone] at k2; simp only [Option.map_none, Option.getD_none] at k2; rw [hsr] at k1; omega
    | _ => simp [InFlight.src] at hb
  · have hnr : ∀ c, Reachable V.heap (· = p) c → c ≠ r := fun c hc => by
      cases hc with
      | root e => rw [e]; exact hpr
      | @edge b _ ob _ hb hm =>
        intro e; subst e
        have := hcl b ob hb _ hm; simp [LeanHeap.Live, hrnone] at this
    have hx' : LeanRepr.boxed (V.addObj r o).heap x p := LeanRepr.Local.frame (fun c hc => by
      unfold SameShape; rw [hset c (hnr c hc.reachable)]) hx
    refine h₁.valueAt hV₁ hd hx' (fun hl => ?_) fun y hy b hb hR => ?_
    · rw [hset p hpr] at hl
      have := hp hl; simp only [single_ne hpr]; omega
    · exact hstp y hy b hb (reachable_set_fresh hpr ((hcl.reachClosed p).avoids hrnone) hR).2

/-- `freshThenDropGlobal_valueAt` from the footprint alone, with no
consistent view of the whole heap: the fresh object's value is read
through the heap holding only it (it has no references); another value
through a heap `H` of the reading thread (`EncodesView A H (· = p) rd`)
of the same shape as the heap before the call on what `p` reaches (that heap
need not be encoded or closed). The fresh block is apart from every
object (`FreshBlock`), and the drop writes nothing of what survives it
past its count word (`DropPreGlobal.agree_body`). As `freshThenDropGlobal`, this assumes
every object at least a header long. -/
theorem freshThenDropGlobal_valueAt_foot {E : RuntimeEnv A} {α : Type} [LeanRepr α]
    [LeanRepr.Local α] (h : DropPreGlobal A held own L D a V rd)
    (hext : ∀ c o, V.heap c = some o → 8 ≤ o.extent)
    (hf : V.FreshBlock E o.extent r) (hw : WritesOnly rd rd₁ r o.extent) (ho : ObjAt A rd₁ r o)
    (hrefs : o.2.refs = []) (hrc : o.1.rc = 1)
    (hd : DecRef a (V.addObj r o) rd₁ (.ok (V', rd'))) :
    (∀ x : α, LeanRepr.boxed (V.heap.set r o) x r → (r ⇝[A; rd'] x) ∧ LeanRepr.boxed V'.heap x r) ∧
    ∀ (x : α) (p : Nat) (H : LeanHeap), p ≠ r → EncodesView A H (· = p) rd →
      LeanRepr.boxed H x p → (∀ c, Reachable H (· = p) c → SameShape H V.heap c) →
      ((V.heap p).isSome → single a p < held p) →
      (∀ y ∈ L, ∀ b, y.src = some b → ¬ Reachable V.heap (· = p) b) →
      EncodesView A H (· = p) rd' ∧ (p ⇝[A; rd'] x) ∧ LeanRepr.boxed V'.heap x p := by
  obtain ⟨hrnone, har, h₁⟩ := h.addFresh hext hf hw ho hrefs hrc
  have hset : ∀ c, c ≠ r → (V.addObj r o).heap c = V.heap c := fun c hc => by
    simp [AllocView.addObj, LeanHeap.set, hc]
  have hst := h.1.1.stale_le
  refine ⟨fun x hx => ?_, fun x p H hpr hE hx hH hp hstp => ?_⟩
  · -- the heap holding only the fresh object
    let Hr : LeanHeap := LeanHeap.empty.set r o
    have hHr : Hr r = some o := by simp [Hr, LeanHeap.set]
    have hEr : Encodes A Hr rd₁ := by
      refine ⟨fun c oc hc => ?_, fun c oc hc y hy => ?_, fun c d oc od hc hd' hne => ?_⟩
      · by_cases hcr : c = r
        · subst hcr; rw [hHr] at hc; cases hc; exact ho
        · simp [Hr, LeanHeap.set, hcr, LeanHeap.empty] at hc
      · by_cases hcr : c = r
        · subst hcr; rw [hHr] at hc; cases hc; rw [hrefs] at hy; cases hy
        · simp [Hr, LeanHeap.set, hcr, LeanHeap.empty] at hc
      · exfalso
        by_cases hcr : c = r
        · subst hcr
          by_cases hdr : d = c
          · exact hne hdr.symm
          · simp [Hr, LeanHeap.set, hdr, LeanHeap.empty] at hd'
        · simp [Hr, LeanHeap.set, hcr, LeanHeap.empty] at hc
    have hRr := fun {c} (hc : Reachable Hr (· = r) c) => hc.eq_of_leaf hHr hrefs
    have hxr : LeanRepr.boxed Hr x r := LeanRepr.Local.frame (fun c hc => by
      have := (hc.reachable).eq_of_leaf (by simp [LeanHeap.set] : (V.heap.set r o) r = some o) hrefs
      subst this; unfold SameShape; simp [Hr, LeanHeap.set]) hx
    refine (fun k => ⟨k.2.1, k.2.2⟩) (h₁.valueAt_foot hd hEr.toView hxr
      (fun c hc => by
        obtain rfl := hRr hc
        unfold SameShape; simp [Hr, AllocView.addObj, LeanHeap.set])
      (fun _ => by simp [single_ne (Ne.symm har)]) fun y hy b hb hR => ?_)
    -- the fresh object reaches only itself, and no `stale` entry is from it
    have hbr : b = r := hR.eq_of_leaf (by simp [AllocView.addObj, LeanHeap.set]) hrefs
    cases y with
    | stale src c =>
      simp only [InFlight.src, Option.some.injEq] at hb
      have k1 := List.count_pos_iff.mpr hy
      have k2 := hst src c
      have hsr : src = r := by subst hbr; first | exact hb | exact hb.symm
      rw [hsr, hrnone] at k2; simp only [Option.map_none, Option.getD_none] at k2; rw [hsr] at k1
      omega
    | _ => simp [InFlight.src] at hb
  · obtain ⟨rd₀, hE₀⟩ := hE.encodes
    have hclp : ReachClosed V.heap p := ReachClosed.of_shape hE₀.2.1 hH
    -- what `p` reaches is not at the fresh address
    have hnr : ∀ c, Reachable H (· = p) c → c ≠ r := fun c hc => by
      cases hc with
      | root e => rw [e]; exact hpr
      | @edge b _ ob hb' hb hm =>
        intro e; subst e
        have hl := hE₀.2.1 b ob hb _ hm
        unfold LeanHeap.Live at hl
        rw [← (hH _ (.edge hb' hb hm)).isSome, hrnone] at hl; cases hl
    -- the fresh write is apart from every object
    have hE₁ : EncodesView A H (· = p) rd₁ := hE.of_agree_body fun c oc hr hc y h1 h2 => hw y (by
      have hR := hr.reachable hE₀ (by simp [hc])
      obtain ⟨oc', hcV, -, hext⟩ := (hH c hR).obj hc
      rcases hf.2.2.2.1 c oc' hcV with h3 | h3 <;> omega)
    refine h₁.valueAt_foot hd hE₁ hx (fun c hc => by
        have k := hH c hc; unfold SameShape at k ⊢; rw [hset c (hnr c hc)]; exact k)
      (fun hl => ?_) fun y hy b hb hR => ?_
    · rw [hset p hpr] at hl
      have := hp hl; simp only [single_ne hpr]; omega
    · exact hstp y hy b hb (reachable_set_fresh hpr (hclp.avoids hrnone) hR).2

end Fresh

/-! ## The scalar-array and string copies -/

/-- `lean_copy_sarray_nonlinear(a, cap)`'s domain over the global
invariant (`CopySarrayPre` with `DropPreGlobal` for `DropPre`): `a` is a
live scalar array holding at most `cap` elements, within
`lean_alloc_sarray`'s checked arithmetic, encoded in the bytes `rd` the
call starts from (the copy reads its size and elements; a surviving
argument's body is not otherwise constrained by the drop's domain), and
the drop of `a` that ends the call is within its domain over the global
invariant (whose `DropFrees` makes each block it can free the only
size recorded at its address and apart from every other block). -/
def CopySarrayPreGlobal (A : AddrProfile) (held own : Nat → Nat) (L : List InFlight) (D : List Nat) (a cap : Nat)
    (V : AllocView) (rd : ByteReader) : Prop :=
  (∃ h cap0 data, V.heap a = some (h, .sarray cap0 data) ∧ ObjAt A rd a (h, .sarray cap0 data) ∧
    data.length / h.elemSize ≤ cap ∧ Layout.sarrayDataOff + h.elemSize * cap < 2 ^ 64) ∧
    DropPreGlobal A held own L D a V rd

/-- `lean_copy_string_nonlinear(s, cap)`'s domain over the global
invariant, likewise. -/
def CopyStringPreGlobal (A : AddrProfile) (held own : Nat → Nat) (L : List InFlight) (D : List Nat) (s cap : Nat)
    (V : AllocView) (rd : ByteReader) : Prop :=
  (∃ h cap0 len data, V.heap s = some (h, .string cap0 len data) ∧
    ObjAt A rd s (h, .string cap0 len data) ∧ data.length + 1 ≤ cap ∧
    Layout.stringDataOff + cap < 2 ^ 64) ∧ DropPreGlobal A held own L D s V rd

section Copies

variable {held own : Nat → Nat} {L : List InFlight} {D : List Nat} {a cap r : Nat}
  {V V' : AllocView} {rd rd' : ByteReader} {E : RuntimeEnv A}

theorem CopySarrayPreGlobal.toCopySarrayPre_nil (h : CopySarrayPreGlobal A held own [] [] a cap V rd) :
    CopySarrayPre held own a cap V := by
  obtain ⟨⟨hd, c0, d, ha, -, h1, h2⟩, hp⟩ := h
  exact ⟨⟨hd, c0, d, ha, h1, h2⟩, hp.toDropPre_nil⟩

theorem CopyStringPreGlobal.toCopyStringPre_nil (h : CopyStringPreGlobal A held own [] [] a cap V rd) :
    CopyStringPre held own a cap V := by
  obtain ⟨⟨hd, c0, n, d, ha, -, h1, h2⟩, hp⟩ := h
  exact ⟨⟨hd, c0, n, d, ha, h1, h2⟩, hp.toDropPre_nil⟩

/-- `lean_copy_sarray_nonlinear` in its domain over the global
invariant, as one step: the invariant holds after it, `a`'s reference
consumed and the copy's produced, owned by the invocation; the copy,
`a`'s elements at count 1, is unchanged by the drop that ends the call,
and the invocation holds the one reference to it. -/
theorem CopySarrayPreGlobal.copy (h : CopySarrayPreGlobal A held own L D a cap V rd)
    (hext : ∀ c o, V.heap c = some o → 8 ≤ o.extent)
    (hc : CopySarray E a cap V rd (.ok (r, V', rd'))) :
    ∃ hdr cap0 data, V.heap a = some (hdr, .sarray cap0 data) ∧ V.heap r = none ∧ a ≠ r ∧
      ∃ L₂, (∀ x ∈ L₂, ∃ c, x = .skippedDrop c) ∧
      GlobalInv V' (fun c => held c + single r c - single a c) (L ++ L₂) D ∧
      (∀ q, own q + single r q - single a q ≤ held q + single r q - single a q) ∧
      V'.heap r = some (copySarrayObj hdr cap data) ∧
      GlobalExclusive V'.heap (fun c => held c + single r c - single a c)
        (fun c => own c + single r c - single a c) (L ++ L₂) r := by
  obtain ⟨hdr, cap0, data, ha, hf, rd₁, hw, ho, hd⟩ := hc
  exact ⟨hdr, cap0, data, ha, freshThenDropGlobal h.2 hext hf hw ho
    (by simp [copySarrayObj, ObjBody.refs, ObjBody.fields]) rfl hd⟩

theorem CopyStringPreGlobal.copy (h : CopyStringPreGlobal A held own L D a cap V rd)
    (hext : ∀ c o, V.heap c = some o → 8 ≤ o.extent)
    (hc : CopyString E a cap V rd (.ok (r, V', rd'))) :
    ∃ hdr cap0 len data, V.heap a = some (hdr, .string cap0 len data) ∧ V.heap r = none ∧ a ≠ r ∧
      ∃ L₂, (∀ x ∈ L₂, ∃ c, x = .skippedDrop c) ∧
      GlobalInv V' (fun c => held c + single r c - single a c) (L ++ L₂) D ∧
      (∀ q, own q + single r q - single a q ≤ held q + single r q - single a q) ∧
      V'.heap r = some (copyStringObj hdr cap len data) ∧
      GlobalExclusive V'.heap (fun c => held c + single r c - single a c)
        (fun c => own c + single r c - single a c) (L ++ L₂) r := by
  obtain ⟨hdr, cap0, len, data, ha, hf, rd₁, hw, ho, hd⟩ := hc
  exact ⟨hdr, cap0, len, data, ha, freshThenDropGlobal h.2 hext hf hw ho
    (by simp [copyStringObj, ObjBody.refs, ObjBody.fields]) rfl hd⟩

/-- `lean_copy_sarray_nonlinear` from a consistent view, in its domain
over the global invariant: a `ByteArray` `a` represents, the copy
represents too, read from the bytes after the call; and a value some
thread still holds after the call, at another word, whose graph has no
`stale` source, is read after the call as before and holds after it. -/
theorem CopySarrayPreGlobal.valueAt (hV : V.WF A rd) (h : CopySarrayPreGlobal A held own L D a cap V rd)
    (hc : CopySarray E a cap V rd (.ok (r, V', rd'))) :
    (∀ x : ByteArray, IsByteArray V.heap a x → (r ⇝[A; rd'] x) ∧ IsByteArray V'.heap r x) ∧
    ∀ {α : Type} [LeanRepr α] [LeanRepr.Local α] (x : α) (p : Nat), p ≠ r →
      LeanRepr.boxed V.heap x p → ((V.heap p).isSome → single a p < held p) →
      (∀ y ∈ L, ∀ b, y.src = some b → ¬ Reachable V.heap (· = p) b) →
      (p ⇝[A; rd'] x) ∧ LeanRepr.boxed V'.heap x p := by
  obtain ⟨hdr, cap0, data, ha, hf, rd₁, hw, ho, hd⟩ := hc
  have hrefs : (copySarrayObj hdr cap data).2.refs = [] := by
    simp [copySarrayObj, ObjBody.refs, ObjBody.fields]
  refine ⟨fun x hx => ?_, fun x p hpr hx hp hst =>
    (freshThenDropGlobal_valueAt hV h.2 hf hw ho hrefs rfl hd).2 x p hpr hx hp hst⟩
  obtain ⟨hp, hdr₀, cap₀, ha₀, ht, he⟩ := hx
  rw [ha] at ha₀; cases ha₀
  have hok := ho.1
  have hpos := hf.1
  have hx₁ : LeanRepr.boxed (V.heap.set r (copySarrayObj hdr cap x.data.toList)) x r :=
    ⟨⟨hok.1, hok.2.1, by have := hok.2.2; have _htl := A.top_le; (try simp only [addrSpace] at this); omega⟩,
      (copySarrayObj hdr cap x.data.toList).1, cap, by simp [LeanHeap.set, copySarrayObj], rfl,
      by simpa [copySarrayObj, ObjHdr.elemSize] using he⟩
  exact (freshThenDropGlobal_valueAt hV h.2 hf hw ho hrefs rfl hd).1 x hx₁

/-- `lean_copy_string_nonlinear` from a consistent view, in its domain
over the global invariant: as `CopySarrayPreGlobal.valueAt`, for the
`String` the argument represents. -/
theorem CopyStringPreGlobal.valueAt (hV : V.WF A rd) (h : CopyStringPreGlobal A held own L D a cap V rd)
    (hc : CopyString E a cap V rd (.ok (r, V', rd'))) :
    (∀ x : String, IsString V.heap a x → (r ⇝[A; rd'] x) ∧ IsString V'.heap r x) ∧
    ∀ {α : Type} [LeanRepr α] [LeanRepr.Local α] (x : α) (p : Nat), p ≠ r →
      LeanRepr.boxed V.heap x p → ((V.heap p).isSome → single a p < held p) →
      (∀ y ∈ L, ∀ b, y.src = some b → ¬ Reachable V.heap (· = p) b) →
      (p ⇝[A; rd'] x) ∧ LeanRepr.boxed V'.heap x p := by
  obtain ⟨hdr, cap0, len, data, ha, hf, rd₁, hw, ho, hd⟩ := hc
  have hrefs : (copyStringObj hdr cap len data).2.refs = [] := by
    simp [copyStringObj, ObjBody.refs, ObjBody.fields]
  refine ⟨fun x hx => ?_, fun x p hpr hx hp hst =>
    (freshThenDropGlobal_valueAt hV h.2 hf hw ho hrefs rfl hd).2 x p hpr hx hp hst⟩
  obtain ⟨hp, hdr₀, cap₀, ha₀, ht⟩ := hx
  rw [ha] at ha₀; cases ha₀
  have hok := ho.1
  have hpos := hf.1
  have hx₁ : LeanRepr.boxed (V.heap.set r (copyStringObj hdr cap x.length x.toUTF8.data.toList)) x r :=
    ⟨⟨hok.1, hok.2.1, by have := hok.2.2; have _htl := A.top_le; (try simp only [addrSpace] at this); omega⟩,
      (copyStringObj hdr cap x.length x.toUTF8.data.toList).1, cap,
      by simp [LeanHeap.set, copyStringObj], rfl⟩
  exact (freshThenDropGlobal_valueAt hV h.2 hf hw ho hrefs rfl hd).1 x hx₁

/-- `CopySarrayPreGlobal.valueAt` from the footprint alone
(`freshThenDropGlobal_valueAt_foot`): another value is read through a
heap `H` of the reading thread of the same shape as the heap before the call on what it reaches, with no consistent view of the whole heap.
As `CopySarrayPreGlobal.copy`, every object is at least a header long. -/
theorem CopySarrayPreGlobal.valueAt_foot (h : CopySarrayPreGlobal A held own L D a cap V rd)
    (hext : ∀ c o, V.heap c = some o → 8 ≤ o.extent)
    (hc : CopySarray E a cap V rd (.ok (r, V', rd'))) :
    (∀ x : ByteArray, IsByteArray V.heap a x → (r ⇝[A; rd'] x) ∧ IsByteArray V'.heap r x) ∧
    ∀ {α : Type} [LeanRepr α] [LeanRepr.Local α] (x : α) (p : Nat) (H : LeanHeap), p ≠ r →
      EncodesView A H (· = p) rd → LeanRepr.boxed H x p →
      (∀ c, Reachable H (· = p) c → SameShape H V.heap c) → ((V.heap p).isSome → single a p < held p) →
      (∀ y ∈ L, ∀ b, y.src = some b → ¬ Reachable V.heap (· = p) b) →
      EncodesView A H (· = p) rd' ∧ (p ⇝[A; rd'] x) ∧ LeanRepr.boxed V'.heap x p := by
  obtain ⟨hdr, cap0, data, ha, hf, rd₁, hw, ho, hd⟩ := hc
  have hrefs : (copySarrayObj hdr cap data).2.refs = [] := by
    simp [copySarrayObj, ObjBody.refs, ObjBody.fields]
  have k := fun {α : Type} [LeanRepr α] [LeanRepr.Local α] =>
    freshThenDropGlobal_valueAt_foot (α := α) h.2 hext hf hw ho hrefs
      rfl hd
  refine ⟨fun x hx => ?_, fun x p H hpr hE hx hH hp hst => k.2 x p H hpr hE hx hH hp hst⟩
  obtain ⟨hp, hdr₀, cap₀, ha₀, ht, he⟩ := hx
  rw [ha] at ha₀; cases ha₀
  have hok := ho.1
  have hpos := hf.1
  have hx₁ : LeanRepr.boxed (V.heap.set r (copySarrayObj hdr cap x.data.toList)) x r :=
    ⟨⟨hok.1, hok.2.1, by have := hok.2.2; have := A.top_le; omega⟩,
      (copySarrayObj hdr cap x.data.toList).1, cap, by simp [LeanHeap.set, copySarrayObj], rfl,
      by simpa [copySarrayObj, ObjHdr.elemSize] using he⟩
  exact k.1 x hx₁

/-- `CopyStringPreGlobal.valueAt` from the footprint alone, as
`CopySarrayPreGlobal.valueAt_foot`. -/
theorem CopyStringPreGlobal.valueAt_foot (h : CopyStringPreGlobal A held own L D a cap V rd)
    (hext : ∀ c o, V.heap c = some o → 8 ≤ o.extent)
    (hc : CopyString E a cap V rd (.ok (r, V', rd'))) :
    (∀ x : String, IsString V.heap a x → (r ⇝[A; rd'] x) ∧ IsString V'.heap r x) ∧
    ∀ {α : Type} [LeanRepr α] [LeanRepr.Local α] (x : α) (p : Nat) (H : LeanHeap), p ≠ r →
      EncodesView A H (· = p) rd → LeanRepr.boxed H x p →
      (∀ c, Reachable H (· = p) c → SameShape H V.heap c) → ((V.heap p).isSome → single a p < held p) →
      (∀ y ∈ L, ∀ b, y.src = some b → ¬ Reachable V.heap (· = p) b) →
      EncodesView A H (· = p) rd' ∧ (p ⇝[A; rd'] x) ∧ LeanRepr.boxed V'.heap x p := by
  obtain ⟨hdr, cap0, len, data, ha, hf, rd₁, hw, ho, hd⟩ := hc
  have hrefs : (copyStringObj hdr cap len data).2.refs = [] := by
    simp [copyStringObj, ObjBody.refs, ObjBody.fields]
  have k := fun {α : Type} [LeanRepr α] [LeanRepr.Local α] =>
    freshThenDropGlobal_valueAt_foot (α := α) h.2 hext hf hw ho hrefs
      rfl hd
  refine ⟨fun x hx => ?_, fun x p H hpr hE hx hH hp hst => k.2 x p H hpr hE hx hH hp hst⟩
  obtain ⟨hp, hdr₀, cap₀, ha₀, ht⟩ := hx
  rw [ha] at ha₀; cases ha₀
  have hok := ho.1
  have hpos := hf.1
  have hx₁ : LeanRepr.boxed (V.heap.set r (copyStringObj hdr cap x.length x.toUTF8.data.toList)) x r :=
    ⟨⟨hok.1, hok.2.1, by have := hok.2.2; have := A.top_le; omega⟩,
      (copyStringObj hdr cap x.length x.toUTF8.data.toList).1, cap,
      by simp [LeanHeap.set, copyStringObj], rfl⟩
  exact k.1 x hx₁

end Copies

/-! ## `ensure_exclusive` -/

/-- `lean_sarray_ensure_exclusive(a)`'s domain over the global invariant
(`SarrayEnsureExclusivePre` with `GlobalInv` for `RCSoundMT`), split by
path: the invariant holds, the invocation owns its reference to `a` (the
result is that reference when `a` is exclusive), and `a` is a scalar
array. An `a` that `lean_is_exclusive` finds exclusive (`m_rc == 1`) is
returned with only its `m_rc` field read: that field, at an object
address, holds the count (`ObjAddrOK A a 8`, `BytesAt`), and `a` has only
`stale` entries in the ledger (`StaleOnly`, the premise that a
single-threaded object is its owning thread's alone), which makes it
`GlobalExclusive` (`GlobalInv.exclusive`); its size and payload need not
be initialized. Any other `a` is copied at its capacity, in that copy's
domain over the global invariant (which has `a` encoded in the bytes:
the copy reads its size and payload). -/
def SarrayEnsureExclusivePreGlobal (A : AddrProfile) (held own : Nat → Nat) (L : List InFlight) (D : List Nat)
    (a : Nat) (V : AllocView) (rd : ByteReader) : Prop :=
  GlobalInv V held L D ∧ (∀ q, own q ≤ held q) ∧ 1 ≤ own a ∧
    ∃ hdr cap data, V.heap a = some (hdr, .sarray cap data) ∧
      (hdr.rc = 1 → StaleOnly L a ∧ ObjAddrOK A a 8 ∧ BytesAt rd a (rcBytes hdr.rc)) ∧
      (hdr.rc ≠ 1 → CopySarrayPreGlobal A held own L D a cap V rd)

/-- `lean_string_ensure_exclusive(s)`'s domain over the global invariant,
likewise, for a string. -/
def StringEnsureExclusivePreGlobal (A : AddrProfile) (held own : Nat → Nat) (L : List InFlight) (D : List Nat)
    (s : Nat) (V : AllocView) (rd : ByteReader) : Prop :=
  GlobalInv V held L D ∧ (∀ q, own q ≤ held q) ∧ 1 ≤ own s ∧
    ∃ hdr cap len data, V.heap s = some (hdr, .string cap len data) ∧
      (hdr.rc = 1 → StaleOnly L s ∧ ObjAddrOK A s 8 ∧ BytesAt rd s (rcBytes hdr.rc)) ∧
      (hdr.rc ≠ 1 → CopyStringPreGlobal A held own L D s cap V rd)

section Exclusive

variable {held own : Nat → Nat} {L : List InFlight} {D : List Nat} {a r : Nat}
  {V V' : AllocView} {rd rd' : ByteReader} {E : RuntimeEnv A}

theorem SarrayEnsureExclusivePreGlobal.toSarrayEnsureExclusivePre_nil
    (h : SarrayEnsureExclusivePreGlobal A held own [] [] a V rd) : SarrayEnsureExclusivePre held own a V := by
  obtain ⟨hG, hown, ha, hdr, cap, data, ho, -, hc⟩ := h
  exact ⟨⟨hG.1.rcSoundMT_nil, hown, ha⟩, _, ho, fun hne => (hc hne).toCopySarrayPre_nil⟩

theorem StringEnsureExclusivePreGlobal.toStringEnsureExclusivePre_nil
    (h : StringEnsureExclusivePreGlobal A held own [] [] a V rd) : StringEnsureExclusivePre held own a V := by
  obtain ⟨hG, hown, ha, hdr, cap, len, data, ho, -, hc⟩ := h
  exact ⟨⟨hG.1.rcSoundMT_nil, hown, ha⟩, _, ho, fun hne => (hc hne).toCopyStringPre_nil⟩

theorem add_single_sub_single (f : Nat → Nat) (a : Nat) :
    (fun c => f c + single a c - single a c) = f := funext fun c => by omega

/-- The exclusive argument of `lean_sarray_ensure_exclusive` is
`GlobalExclusive`: the invocation's reference is the only one, and no
transfer is in flight on it. -/
theorem SarrayEnsureExclusivePreGlobal.exclusive (h : SarrayEnsureExclusivePreGlobal A held own L D a V rd)
    {o : Obj} (ho : V.heap a = some o) (hrc : o.1.rc = 1) : GlobalExclusive V.heap held own L a := by
  obtain ⟨hG, hown, ha, hdr, cap, data, ho', hx, -⟩ := h
  rw [ho] at ho'; cases ho'
  exact hG.exclusive hown ha (hx hrc).1 ho hrc

/-- `lean_sarray_ensure_exclusive` in its domain over the global
invariant, as one step: the invariant holds after it, `a`'s reference
replaced by the result's, the invocation owning it, and the invocation
holds the one reference to the result (`GlobalExclusive`: at count 1,
its global count 1, no transfer in flight on it, in the state after the
call). An exclusive `a` is returned as is, nothing changed; otherwise
the result is a fresh copy of `a`'s elements. Every object of the heap
has an extent of at least a header. -/
theorem SarrayEnsureExclusivePreGlobal.facts (h : SarrayEnsureExclusivePreGlobal A held own L D a V rd)
    (hext : ∀ c o, V.heap c = some o → 8 ≤ o.extent)
    (he : SarrayEnsureExclusive E a V rd (.ok (r, V', rd'))) :
    ∃ L₂, (∀ x ∈ L₂, ∃ c, x = .skippedDrop c) ∧
      GlobalInv V' (fun c => held c + single r c - single a c) (L ++ L₂) D ∧
      (∀ q, own q + single r q - single a q ≤ held q + single r q - single a q) ∧
      GlobalExclusive V'.heap (fun c => held c + single r c - single a c)
        (fun c => own c + single r c - single a c) (L ++ L₂) r ∧
      ∃ hdr cap data, V.heap a = some (hdr, .sarray cap data) ∧
        (hdr.rc = 1 → r = a ∧ V' = V ∧ rd' = rd ∧ L₂ = []) ∧
        (hdr.rc ≠ 1 → V.heap r = none ∧ V'.heap r = some (copySarrayObj hdr cap data)) := by
  obtain ⟨hG, hown, ha, hdr, cap, data, ho, hx, hc⟩ := h
  obtain ⟨o, ho', hm⟩ := he
  rw [ho] at ho'; cases ho'
  split at hm
  · next hrc =>
    cases hm
    refine ⟨[], (fun _ h => by cases h), ?_, ?_, ?_, hdr, cap, data, ho,
      fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun e => absurd hrc e⟩
    · simp only [List.append_nil, add_single_sub_single]; exact hG
    · intro q; have := hown q; omega
    · simp only [List.append_nil, add_single_sub_single]; exact hG.exclusive hown ha (hx hrc).1 ho hrc
  · next hrc =>
    obtain ⟨hdr', cap0, data', ha', hrn, -, L₂, hL₂, hG', hown', hr, hx'⟩ := (hc hrc).copy hext hm
    rw [ho] at ha'; cases ha'
    exact ⟨L₂, hL₂, hG', hown', hx', hdr, cap, data, ho, fun e => absurd e hrc, fun _ => ⟨hrn, hr⟩⟩

/-- `lean_string_ensure_exclusive`, as `SarrayEnsureExclusivePreGlobal.facts`. -/
theorem StringEnsureExclusivePreGlobal.facts (h : StringEnsureExclusivePreGlobal A held own L D a V rd)
    (hext : ∀ c o, V.heap c = some o → 8 ≤ o.extent)
    (he : StringEnsureExclusive E a V rd (.ok (r, V', rd'))) :
    ∃ L₂, (∀ x ∈ L₂, ∃ c, x = .skippedDrop c) ∧
      GlobalInv V' (fun c => held c + single r c - single a c) (L ++ L₂) D ∧
      (∀ q, own q + single r q - single a q ≤ held q + single r q - single a q) ∧
      GlobalExclusive V'.heap (fun c => held c + single r c - single a c)
        (fun c => own c + single r c - single a c) (L ++ L₂) r ∧
      ∃ hdr cap len data, V.heap a = some (hdr, .string cap len data) ∧
        (hdr.rc = 1 → r = a ∧ V' = V ∧ rd' = rd ∧ L₂ = []) ∧
        (hdr.rc ≠ 1 → V.heap r = none ∧ V'.heap r = some (copyStringObj hdr cap len data)) := by
  obtain ⟨hG, hown, ha, hdr, cap, len, data, ho, hx, hc⟩ := h
  obtain ⟨o, ho', hm⟩ := he
  rw [ho] at ho'; cases ho'
  split at hm
  · next hrc =>
    cases hm
    refine ⟨[], (fun _ h => by cases h), ?_, ?_, ?_, hdr, cap, len, data, ho,
      fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun e => absurd hrc e⟩
    · simp only [List.append_nil, add_single_sub_single]; exact hG
    · intro q; have := hown q; omega
    · simp only [List.append_nil, add_single_sub_single]; exact hG.exclusive hown ha (hx hrc).1 ho hrc
  · next hrc =>
    obtain ⟨hdr', cap0, len', data', ha', hrn, -, L₂, hL₂, hG', hown', hr, hx'⟩ :=
      (hc hrc).copy hext hm
    rw [ho] at ha'; cases ha'
    exact ⟨L₂, hL₂, hG', hown', hx', hdr, cap, len, data, ho, fun e => absurd e hrc,
      fun _ => ⟨hrn, hr⟩⟩

/-- `lean_sarray_ensure_exclusive` from a consistent view, in its domain
over the global invariant: the result represents the `ByteArray` `a`
represents, read from the bytes after the call; and a value some thread
still holds after the call, at another word, whose graph has no `stale`
source, is read after the call as before and holds after it. -/
theorem SarrayEnsureExclusivePreGlobal.valueAt (hV : V.WF A rd)
    (h : SarrayEnsureExclusivePreGlobal A held own L D a V rd)
    (he : SarrayEnsureExclusive E a V rd (.ok (r, V', rd'))) :
    (∀ x : ByteArray, IsByteArray V.heap a x → (r ⇝[A; rd'] x) ∧ IsByteArray V'.heap r x) ∧
    ∀ {α : Type} [LeanRepr α] [LeanRepr.Local α] (x : α) (p : Nat), p ≠ r →
      LeanRepr.boxed V.heap x p → ((V.heap p).isSome → single a p < held p) →
      (∀ y ∈ L, ∀ b, y.src = some b → ¬ Reachable V.heap (· = p) b) →
      (p ⇝[A; rd'] x) ∧ LeanRepr.boxed V'.heap x p := by
  obtain ⟨-, -, -, hdr, cap, data, ho, -, hc⟩ := h
  obtain ⟨o, ho', hm⟩ := he
  rw [ho] at ho'; cases ho'
  split at hm
  · cases hm
    exact ⟨fun x hx => ⟨⟨_, hV.1.toView, hx⟩, hx⟩, fun x _ _ hx _ _ => ⟨⟨_, hV.1.toView, hx⟩, hx⟩⟩
  · next hrc => exact (hc hrc).valueAt hV hm

/-- `lean_string_ensure_exclusive` from a consistent view, as
`SarrayEnsureExclusivePreGlobal.valueAt`, for a `String`. -/
theorem StringEnsureExclusivePreGlobal.valueAt (hV : V.WF A rd)
    (h : StringEnsureExclusivePreGlobal A held own L D a V rd)
    (he : StringEnsureExclusive E a V rd (.ok (r, V', rd'))) :
    (∀ x : String, IsString V.heap a x → (r ⇝[A; rd'] x) ∧ IsString V'.heap r x) ∧
    ∀ {α : Type} [LeanRepr α] [LeanRepr.Local α] (x : α) (p : Nat), p ≠ r →
      LeanRepr.boxed V.heap x p → ((V.heap p).isSome → single a p < held p) →
      (∀ y ∈ L, ∀ b, y.src = some b → ¬ Reachable V.heap (· = p) b) →
      (p ⇝[A; rd'] x) ∧ LeanRepr.boxed V'.heap x p := by
  obtain ⟨-, -, -, hdr, cap, len, data, ho, -, hc⟩ := h
  obtain ⟨o, ho', hm⟩ := he
  rw [ho] at ho'; cases ho'
  split at hm
  · cases hm
    exact ⟨fun x hx => ⟨⟨_, hV.1.toView, hx⟩, hx⟩, fun x _ _ hx _ _ => ⟨⟨_, hV.1.toView, hx⟩, hx⟩⟩
  · next hrc => exact (hc hrc).valueAt hV hm

/-- `SarrayEnsureExclusivePreGlobal.valueAt` from the footprint alone
(`CopySarrayPreGlobal.valueAt_foot` on the copy path): another value is
read through a heap `H` of the reading thread of the same shape as the heap
before the call on what it reaches, with no consistent view of the whole
heap; the argument's `ByteArray` is read from the result when the
argument's is read before the call (on the exclusive path the result is
the argument, unchanged, and the bytes are those before). As
`SarrayEnsureExclusivePreGlobal.facts`, every object is at least a
header long. -/
theorem SarrayEnsureExclusivePreGlobal.valueAt_foot
    (h : SarrayEnsureExclusivePreGlobal A held own L D a V rd)
    (hext : ∀ c o, V.heap c = some o → 8 ≤ o.extent)
    (he : SarrayEnsureExclusive E a V rd (.ok (r, V', rd'))) :
    (∀ x : ByteArray, IsByteArray V.heap a x → (a ⇝[A; rd] x) →
      (r ⇝[A; rd'] x) ∧ IsByteArray V'.heap r x) ∧
    ∀ {α : Type} [LeanRepr α] [LeanRepr.Local α] (x : α) (p : Nat) (H : LeanHeap), p ≠ r →
      EncodesView A H (· = p) rd → LeanRepr.boxed H x p →
      (∀ c, Reachable H (· = p) c → SameShape H V.heap c) → ((V.heap p).isSome → single a p < held p) →
      (∀ y ∈ L, ∀ b, y.src = some b → ¬ Reachable V.heap (· = p) b) →
      EncodesView A H (· = p) rd' ∧ (p ⇝[A; rd'] x) ∧ LeanRepr.boxed V'.heap x p := by
  obtain ⟨-, -, -, hdr, cap, data, ho, -, hc⟩ := h
  obtain ⟨o, ho', hm⟩ := he
  rw [ho] at ho'; cases ho'
  split at hm
  · cases hm
    exact ⟨fun x hx hv => ⟨hv, hx⟩, fun x _ _ _ hE hx hH _ _ =>
      ⟨hE, ⟨_, hE, hx⟩, LeanRepr.Local.frame (fun c hc =>
        hH c hc.reachable) hx⟩⟩
  · next hrc =>
    have k := (hc hrc).valueAt_foot hext hm
    exact ⟨fun x hx _ => k.1 x hx, k.2⟩

/-- `StringEnsureExclusivePreGlobal.valueAt` from the footprint alone, as
`SarrayEnsureExclusivePreGlobal.valueAt_foot`, for a `String`. -/
theorem StringEnsureExclusivePreGlobal.valueAt_foot
    (h : StringEnsureExclusivePreGlobal A held own L D a V rd)
    (hext : ∀ c o, V.heap c = some o → 8 ≤ o.extent)
    (he : StringEnsureExclusive E a V rd (.ok (r, V', rd'))) :
    (∀ x : String, IsString V.heap a x → (a ⇝[A; rd] x) → (r ⇝[A; rd'] x) ∧ IsString V'.heap r x) ∧
    ∀ {α : Type} [LeanRepr α] [LeanRepr.Local α] (x : α) (p : Nat) (H : LeanHeap), p ≠ r →
      EncodesView A H (· = p) rd → LeanRepr.boxed H x p →
      (∀ c, Reachable H (· = p) c → SameShape H V.heap c) → ((V.heap p).isSome → single a p < held p) →
      (∀ y ∈ L, ∀ b, y.src = some b → ¬ Reachable V.heap (· = p) b) →
      EncodesView A H (· = p) rd' ∧ (p ⇝[A; rd'] x) ∧ LeanRepr.boxed V'.heap x p := by
  obtain ⟨-, -, -, hdr, cap, len, data, ho, -, hc⟩ := h
  obtain ⟨o, ho', hm⟩ := he
  rw [ho] at ho'; cases ho'
  split at hm
  · cases hm
    exact ⟨fun x hx hv => ⟨hv, hx⟩, fun x _ _ _ hE hx hH _ _ =>
      ⟨hE, ⟨_, hE, hx⟩, LeanRepr.Local.frame (fun c hc =>
        hH c hc.reachable) hx⟩⟩
  · next hrc =>
    have k := (hc hrc).valueAt_foot hext hm
    exact ⟨fun x hx _ => k.1 x hx, k.2⟩

end Exclusive

end LeanObjectModel
