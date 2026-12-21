/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.GlobalInv
public import LeanObjectModel.FreeFacts
public import LeanObjectModel.PointsTo
public import LeanObjectModel.Mono

/-!
# A drop's domain over the global invariant

`DropPre` (`Runtime.lean`) states a drop's domain with `RCSoundMT`, a
whole-heap lower bound: each tracked count is at least its references.
A transfer in flight can leave a count behind its references, and then
the bound fails: another thread paused in a copy after writing an
element and before incrementing it, say
(`tests/LeanObjectModelTests/GlobalInv.lean`). A transfer that leaves
the count ahead, a release whose decrement is not yet committed, keeps
the bound. Here the domain is restated over `GlobalInv`, whose signed
ledger records transfers either way:

- `DropPreGlobal held own L D a V rd`: the global invariant holds with the
  threads' references `held`, the ledger `L` and the objects `D` being
  deleted; the dropping invocation's references `own` (those it may end,
  as in `OwnsRef`: not its callers', nor borrowed ones) are among
  `held`, one of them to `a`; and the drop is in the deletion worklist's
  domain (object.cpp:317-353 at v4.38.0-rc1), each check made where the
  worklist makes the access it guards (the whole-object encoding of
  what it frees is conservative: a scalar array is freed by its
  capacity, object.cpp:402-404, its payload not read):
  - where it can enqueue or free an object, one whose count it can
    exhaust (`DropExhausts`: a tracked count no greater than its
    references from objects whose counts the drop can exhaust and the
    dropped one, the worklist's count check closed over what it could
    free): no ledger entry is about the object but a `stale` edge, and
    none discounts an edge of it (`DropLedgerOK`); and it is encoded,
    header and whole body, in the bytes the drop starts from (the
    deletion walks the slots its header gives, so a fresh array still
    being filled is excluded), allocator-backed with its allocation
    size, at a packable address unless it is the root (only what the
    worklist enqueues is linked through its header), of a kind whose
    deletion is the
    worklist's (no task, no external object), and each of its blocks
    valid and the only size recorded at its address, apart from every
    other block (`DropFrees`);
  - where it reads, and may move, a count: the root's, and each
    reference of an object it can free (`DropTouches`), the count is in
    `m_rc`'s range and in its bytes, and, where the drop changes it (a
    tracked count), its word is the object's own storage, apart from
    every other object, pending block and block (`CountWordAt`,
    `DropCountWords`), so that a count write, a surviving root's
    included, changes nothing else; a persistent or sticky count is
    only read;
  - nothing of an object the drop only decrements but its count, and
    nothing of what such an object references: the worklist never
    visits a survivor's fields, so a pending transfer on a child the
    drop only decrements, or below a surviving object, is allowed, and
    a drop of one of two references to a task, which never deactivates
    it, is within the domain.
  `DropPreGlobalAt H` selects what the drop can free and touches on
  another heap `H`, the objects and bytes still read in `V` and `rd`: a
  shared array copy's final drop is made after the copy's increments,
  on which its domain is evaluated (`ArrayGlobal.lean`).
- Under it, a drop (`DecRef`, `DecRefCold` in its domain), as one step,
  keeps the global invariant, the dropped reference gone and each drop
  skipped at a sticky or frozen count a `skippedDrop` entry
  (`DropPreGlobal.decRef`); it frees only objects whose global count it
  takes to zero: no other thread holds one, every edge to one from a
  survivor is a `stale` one, and after the drop it is `Unreferenced`,
  its references, held, from the heap and in the ledger, summing to zero
  (`DropPreGlobal.decRef`, `DropPreGlobal.freed`); and a value some
  thread still holds, whose graph has no `stale` source, is read from
  the bytes after the drop as before, from a consistent view of the
  whole heap before the drop (`DropPreGlobal.valueAt`, which assumes
  `AllocView.WF`; a state in which some other thread's object has a
  `stale` slot to a freed object has none, so that statement does not
  cover it), and from its footprint alone (`DropPreGlobal.valueAt_foot`:
  the value read, as `p ⇝[rd] x` says, through a heap of the reading
  thread of the same shape as the drop's on what the value reaches, the
  drop's heap neither encoded nor closed, the bytes holding only the
  value's footprints and what the drop's domain asks of them (count
  words, and the encodings `DropFrees` asks of what it can free); the separation of what
  the drop writes comes from its domain, `DropPreGlobal.agree_body`).
- The sequential domain is the special case: with nothing being deleted
  and an empty ledger (or one that lowers no tracked count),
  `DropPreGlobal` gives `DropPre` with `held` as `ext`
  (`DropPreGlobal.toDropPre_nil`, `DropPreGlobal.toDropPre`), so every
  fact proved under `DropPre` applies. `DropPre` is the same worklist
  domain, its storage conditions on what the drop can exhaust; it asks
  nothing of the bytes, since a sequential drop's users have a
  consistent view, which has every count word and encoding
  (`AllocView.WF.dropCountWords`, `AllocView.WF.dropFrees`). Conversely, a `DropPre` state of a consistent view in which
  `ext` holds no reference to an address without an object is a
  `DropPreGlobal` state with nothing being deleted, whose holdings add
  to `ext` the slack `RCSoundMT` allows and whose ledger has only
  `skippedInc` entries, on sticky counts, which `RCSoundMT` does not
  read (`DropPre.toDropPreGlobal`). That direction is an accounting
  completion: it chooses holdings and a ledger that make the counts
  balance; it does not establish `DropPreGlobal` for an existing caller
  whose actual other threads hold other references or have other
  transfers in flight.

`DropLedgerOK` is a premise on the other threads (the ownership
discipline of `GlobalInv.lean`), which `GlobalCount` alone does not
imply: no other thread has an acquisition pending or skipped, a drop
pending, or a lasting correction on what the drop can free, and none
of those objects has an edge whose ownership is elsewhere. It is
stated over the objects the drop can exhaust, not over the deletions
`Deletion` admits: a ledger can make every deletion
impossible (a freed object with a `stale` slot to a child would have
its child's count exhausted twice), which a condition on the admitted
deletions would not exclude. `DropLedgerOK.deletion` gives what the
deletion needs of it.

The drop is one step, as `GlobalInv.decRef` takes it: the sequential
contract `DropBy`, uninterrupted. Its atomic steps are
`GlobalInv.lean`'s (`release`, `commitDec`, `commitDec_final`,
`releaseEdge`, `free`), whose commits need the headroom bound
(`Headroom.lean`); the whole-step statement needs no headroom, since
`DropBy` fixes the outcome of each check.

`AllocView.WF` is not a consequence: the global invariant lets a
`stale` edge outlive its target, so after a deletion the heap need not
be closed. `DropPreGlobal.valueAt` assumes a consistent view before the
drop, and reads the value through the heap before it;
`DropPreGlobal.valueAt_foot` assumes none, and reads the value through
the reading thread's heap, which may record counts other threads have
since moved (`SameShape`).
-/

@[expose] public section

namespace LeanObjectModel

/-! ## The domain -/

/-- No ledger entry is about an object whose count the drop of `a` can
exhaust (`DropExhausts`) but a `stale` edge, and no entry discounts an
edge of such an object. Entries about other objects, a pending
increment on a child whose count the drop cannot exhaust say, are
allowed. -/
def DropLedgerOK (L : List InFlight) (H : LeanHeap) (a : Nat) : Prop :=
  ∀ x ∈ L, ∀ c, DropExhausts H a c → (x.target = c → x.src.isSome) ∧ x.src ≠ some c

/-- An encoded object's `m_rc` field holds its count. -/
theorem ObjAt.rcBytes {rd : ByteReader} {c : Nat} {o : Obj} (h : ObjAt rd c o) :
    BytesAt rd c (LeanObjectModel.rcBytes o.1.rc) :=
  (BytesAt.append.mp (BytesAt.append.mp h.2.2.1).1).1

/-- Every allocator block of `V` recorded at `c` has size `n` (records
may repeat, but none at `c` is of another size; `AllocView.WF`'s
distinct addresses give a single record), and `(c, n)` is apart from
every block of `V` at another address. `AllocView.BlockOK`
separates a block from the other objects' extents, not from their
blocks, which may extend past them; a consistent view has both
conditions (`AllocView.WF.soleBlock`), but the global domains do not
assume one. -/
def AllocView.SoleBlock (V : AllocView) (c n : Nat) : Prop :=
  (∀ m, (c, m) ∈ V.blocks → m = n) ∧
    ∀ b ∈ V.blocks, b.1 ≠ c → c + n ≤ b.1 ∨ b.1 + b.2 ≤ c

/-- Blocks at distinct addresses, each valid (`AllocView.BlockOK`), are
each sole at their address and apart from one another. -/
theorem AllocView.soleBlock_of_blockOK {V : AllocView} (hnd : (V.blocks.map (·.1)).Nodup)
    (hok : ∀ b ∈ V.blocks, V.BlockOK b) {c n : Nat} (hb : (c, n) ∈ V.blocks) :
    V.SoleBlock c n := by
  refine ⟨fun m hm => ?_, fun b hb' hne => ?_⟩
  · have hp := List.pairwise_map.mp hnd
    have key : ∀ (l : List (Nat × Nat)), l.Pairwise (fun x y => x.1 ≠ y.1) →
        (c, m) ∈ l → (c, n) ∈ l → m = n := by
      intro l hl
      induction l with
      | nil => intro h; cases h
      | cons x l ih =>
        intro h1 h2
        rw [List.pairwise_cons] at hl
        rcases List.mem_cons.mp h1 with e1 | h1 <;> rcases List.mem_cons.mp h2 with e2 | h2
        · rw [← e1] at e2; cases e2; rfl
        · exact absurd (by rw [← e1]) (hl.1 _ h2)
        · exact absurd (by rw [← e2]) (hl.1 _ h1)
        · exact ih hl.2 h1 h2
    exact key _ hp hm hb
  · obtain ⟨⟨o, ho, -⟩, hap, -⟩ := hok _ hb
    obtain ⟨⟨o', ho', -⟩, hap', -⟩ := hok _ hb'
    have k := hap b.1 o' ho' hne
    have k' := hap' c o ho (Ne.symm hne)
    simp only at k k'
    omega

/-- A consistent view's blocks are each sole at their address. -/
theorem AllocView.WF.soleBlock {V : AllocView} {rd : ByteReader} (hV : V.WF rd) {c n : Nat}
    (hb : (c, n) ∈ V.blocks) : V.SoleBlock c n :=
  AllocView.soleBlock_of_blockOK hV.2.2.2.1 hV.2.2.2.2 hb

/-- The drop of `a` reads, and may move, the count of `c`: `c` is `a`,
whose count the drop reads and moves (`lean_dec_ref`, lean.h:749-754),
or a reference of an object whose count the drop can exhaust
(`DropExhausts`), which the worklist drops once it frees that object
(`dec`, object.cpp:340-353). The fields of an object the drop only
decrements are never read, so what it references is not touched. -/
def DropTouches (H : LeanHeap) (a c : Nat) : Prop :=
  c = a ∨ ∃ b ob, DropExhausts H a b ∧ H b = some ob ∧ c ∈ ob.2.refs

/-- The count word of `c` (`m_rc`, the bytes `c` to `c + 4`) is apart
from everything else of `V`: every other object's extent, every pending
block, and every allocator block recorded at another address. A write
of the count then changes no other object's bytes and no storage the
allocator or another thread holds. -/
def AllocView.CountApart (V : AllocView) (c : Nat) : Prop :=
  (∀ d od, V.heap d = some od → d ≠ c → c + 4 ≤ d ∨ d + od.extent ≤ c) ∧
  (∀ q ∈ V.pending, c + 4 ≤ q.1 ∨ q.1 + q.2 ≤ c) ∧
  ∀ b ∈ V.blocks, b.1 ≠ c → c + 4 ≤ b.1 ∨ b.1 + b.2 ≤ c

/-- The count of the object at `c` can be read, and written where a drop
changes it: `c` holds an object, at an object address with a header's
room and extending over a header at least (so the count word is the
object's own storage, whatever its body), whose count is in `m_rc`'s range (`RcRange`) and is what its
`m_rc` bytes in `rd` hold (so the count the runtime branches on is the
abstract one); and, when a drop of a reference to it changes the count
or frees it (`decRef`, lean.h:745-752, and the worklist's `dec`,
object.cpp:340-353, which agree on it: a tracked count), its count word
is its own storage, apart from everything else of `V`
(`AllocView.CountApart`). A persistent or sticky count is only read,
so its word need not be apart. Nothing else of the object is asked: a
surviving object's body need not be initialized. -/
def CountWordAt (V : AllocView) (rd : ByteReader) (c : Nat) : Prop :=
  ∃ o, V.heap c = some o ∧ ObjAddrOK c Layout.hdrSize ∧ RcRange o.1.rc ∧
    BytesAt rd c (rcBytes o.1.rc) ∧ Layout.hdrSize ≤ o.extent ∧
    (decRef o.1.rc ≠ some o.1.rc → V.CountApart c)

/-- An increment of the count of the object at `c` (`lean_inc_ref`,
lean.h:717-721, `incRefN` with `1`), where it changes the count, writes
only the count's own word, apart from everything else of `V`
(`AllocView.CountApart`); a persistent, frozen or stuck count is only
read. -/
def IncCountApart (V : AllocView) (c : Nat) : Prop :=
  ∀ o, V.heap c = some o → incRefN o.1.rc 1 ≠ o.1.rc → V.CountApart c

/-- Every count the drop of `a` touches (`DropTouches`, what the
drop can exhaust selected on `H`) can be read, and written where the
drop changes it
(`CountWordAt`, in `V` and `rd`): the root's, and each reference of
an object the drop can free. -/
def DropCountWords (H : LeanHeap) (V : AllocView) (rd : ByteReader) (a : Nat) : Prop :=
  ∀ c, DropTouches H a c → CountWordAt V rd c

/-- What the drop of `a` can free (`DropExhausts`, selected on `H`), in
`V` and `rd`: each such object is encoded, header and whole body, in
the bytes (`ObjAt`: the deletion reads a freed object's fields as the
runtime's header says, `lean_del_core` walking `m_size` slots of an
array, so an object whose abstract body lists fewer slots than its
bytes hold, a fresh array still being filled say, is not one the drop
may free); allocator-backed with its allocation size (`AllocBacked`),
at a packable address unless it is the root (`Packable`: the worklist
links what it enqueues through its header, object.cpp:329-332, and
`lean_dec_ref_cold` hands the root to `lean_del_core` directly,
object.cpp:478-483; for the others it is conservative, `set_next`
packing the previous head, so only an enqueued object a later one
links to needs it), and neither a task (whose deletion is not the
worklist's, as in `DropPre`) nor an external object (whose finalizer
the model does not describe; in `DropPre` `Encodes` excludes it); and
each of its blocks valid (`AllocView.BlockOK`: `DeletionBytes` lets the
deletion overwrite a freed object's whole block, so a block overlapping
another object would let its bytes change) and the only size recorded
at its address, apart from every other block (`AllocView.SoleBlock`: a
second, larger record would let the deletion write past the block the
runtime frees, and a block at another address overlapping it would have
its bytes changed). -/
def DropFrees (H : LeanHeap) (V : AllocView) (rd : ByteReader) (a : Nat) : Prop :=
  ∀ c, DropExhausts H a c → ∀ o, V.heap c = some o →
    ObjAt rd c o ∧ AllocBacked V c o ∧ (c ≠ a → Packable c) ∧
    (∀ size fs, o.2 ≠ .sealed .task size fs ∧ o.2 ≠ .sealed .external size fs) ∧
    ∀ n, (c, n) ∈ V.blocks → V.BlockOK (c, n) ∧ V.SoleBlock c n

/-- The domain of a drop of the reference to `a` over the global
invariant, what the drop can free and what it touches selected on the
heap `H` (the drop's own heap, `DropPreGlobal`, or the heap after a
copy's increments, on which a shared copy's final drop is made), the
objects and bytes read in `V` and `rd`: the invariant holds with the
threads' references `held`, the ledger `L` and the objects `D` being
deleted; the dropping invocation's references `own`, those it may end
(`OwnsRef`'s `own`: its owned arguments and the references calls
returned to it, not its callers' and not borrowed ones), are among
`held`, one of them to `a`; no entry of the ledger is about an object
whose count the drop can exhaust but a `stale` edge from an object
whose count it cannot (`DropLedgerOK`); every count the drop touches
can be read, and written where it changes (`DropCountWords`); and what it can free is
encoded, allocator-backed, packable unless it is the root, of a
supported kind and in valid, sole blocks (`DropFrees`). This is the deletion worklist's domain
(object.cpp:317-353): the checks on a freed object are made where the
worklist can enqueue or free one, those on a count wherever it reads
or moves one; an object the drop only decrements has only its count
checked, and what it references nothing. -/
def DropPreGlobalAt (H : LeanHeap) (held own : Nat → Nat) (L : List InFlight) (D : List Nat)
    (a : Nat) (V : AllocView) (rd : ByteReader) : Prop :=
  GlobalInv V held L D ∧ (∀ q, own q ≤ held q) ∧ 1 ≤ own a ∧ DropLedgerOK L H a ∧
    DropCountWords H V rd a ∧ DropFrees H V rd a

/-- The domain of a drop of the reference to `a` over the global
invariant (`DropPre` with `GlobalInv` for `RCSoundMT`):
`DropPreGlobalAt` on the drop's own heap. -/
def DropPreGlobal (held own : Nat → Nat) (L : List InFlight) (D : List Nat) (a : Nat)
    (V : AllocView) (rd : ByteReader) : Prop :=
  DropPreGlobalAt V.heap held own L D a V rd

/-! ## The ledger condition -/

/-- An empty ledger has no entry about what the drop can free. -/
theorem DropLedgerOK.nil (H : LeanHeap) (a : Nat) : DropLedgerOK [] H a :=
  fun _ hx => by cases hx

/-- A sufficient form: no entry other than a `stale` one is about an
object with a tracked count reachable from `a`, and no entry discounts
an edge of one. -/
theorem DropLedgerOK.of_reachable {L : List InFlight} {H : LeanHeap} {a : Nat}
    (h : ∀ x ∈ L, ∀ c o, Reachable H (· = a) c → H c = some o → (rcKind o.1.rc).logical.isSome →
      (x.target = c → x.src.isSome) ∧ x.src ≠ some c) :
    DropLedgerOK L H a := by
  rintro x hx c hc
  cases hc with
  | mk R ho hn _ _ _ => exact h x hx c _ (DropExhausts.reachable (.mk R ho hn ‹_› ‹_› ‹_›)) ho (by simp [hn])

/-- What a deletion needs of the ledger (`GlobalCount.deletion`): every
entry about an object it frees is a `stale` edge, and no entry
discounts an edge of an object it frees. -/
theorem DropLedgerOK.deletion {L : List InFlight} {H : LeanHeap} {a : Nat}
    (h : DropLedgerOK L H a) {F : List Nat} {H' : LeanHeap} (hD : Deletion H a F H') :
    ∀ x ∈ L, (x.target ∈ F → x.src.isSome) ∧ ∀ c ∈ F, x.src ≠ some c := fun x hx =>
  ⟨fun ht => (h x hx _ (hD.dropExhausts ht)).1 rfl, fun c hc => (h x hx c (hD.dropExhausts hc)).2⟩

/-! ## What the drop touches -/

/-- What the drop can exhaust it touches: the root, or a reference of
an object it can exhaust. -/
theorem DropExhausts.touches {H : LeanHeap} {a c : Nat} (h : DropExhausts H a c) :
    DropTouches H a c := by
  cases h with
  | @mk c o n R _ hn _ hR hle =>
    by_cases e : c = a
    · exact .inl e
    · simp only [e, ite_false, Nat.add_zero] at hle
      have hpos : 0 < n := by rcases rcKind_logical_iff.mp hn with h | h <;> omega
      obtain ⟨b, hb, ob, hob, hr⟩ := edgesFrom_pos (show 0 < edgesFrom H R c by omega)
      exact .inr ⟨b, ob, hR b hb, hob, hr⟩

/-- What the drop touches is reachable from the root. -/
theorem DropTouches.reachable {H : LeanHeap} {a c : Nat} (h : DropTouches H a c) :
    Reachable H (· = a) c := by
  rcases h with e | ⟨b, ob, hb, hob, hm⟩
  · exact .root e
  · exact .edge hb.reachable hob hm

/-- In a consistent view, every object's count word is apart from
everything else. -/
theorem AllocView.WF.countApart {V : AllocView} {rd : ByteReader} (hV : V.WF rd) {c : Nat}
    {o : Obj} (ho : V.heap c = some o) : V.CountApart c := by
  have hoa := hV.1.objAt ho
  have h8 := Obj.extent_ge hoa.2.1
  refine ⟨fun d od hod hne => ?_, fun q hq => ?_, fun b hb hne => ?_⟩
  · rcases hV.1.2.2 c d o od ho hod (Ne.symm hne) with h | h <;> omega
  · rcases (hV.2.2.1 q hq).2.2.1 c o ho with h | h <;> omega
  · rcases (hV.2.2.2.2 b hb).2.1 c o ho (Ne.symm hne) with h | h <;> omega

/-- In a consistent view, every object's count word can be read and
written. -/
theorem AllocView.WF.countWordAt {V : AllocView} {rd : ByteReader} (hV : V.WF rd) {c : Nat}
    {o : Obj} (ho : V.heap c = some o) : CountWordAt V rd c := by
  have hoa := hV.1.objAt ho
  have h8 := Obj.extent_ge hoa.2.1
  obtain ⟨h1, h2, h3⟩ := hoa.1
  exact ⟨o, ho, ⟨h1, h2, by simp only [Layout.hdrSize]; omega⟩, Obj.rcRange hoa.2.1, hoa.rcBytes,
    by simp only [Layout.hdrSize]; omega, fun _ => hV.countApart ho⟩

/-- In a consistent view, every object's increment writes only its count
word. -/
theorem AllocView.WF.incCountApart {V : AllocView} {rd : ByteReader} (hV : V.WF rd) (c : Nat) :
    IncCountApart V c := fun _ ho _ => hV.countApart ho

/-- In a consistent view, every count the drop of a live object touches
can be read and written. -/
theorem AllocView.WF.dropCountWords {V : AllocView} {rd : ByteReader} (hV : V.WF rd) {a : Nat}
    (ha : (V.heap a).isSome) : DropCountWords V.heap V rd a := fun c hc => by
  rcases hc with rfl | ⟨b, ob, -, hob, hm⟩
  · obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp ha; exact hV.countWordAt ho
  · obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp (hV.1.2.1 b ob hob c hm)
    exact hV.countWordAt ho

/-- An encoded object is not an external one (whose body the model does
not describe). -/
theorem ObjAt.not_external {rd : ByteReader} {c : Nat} {o : Obj} (h : ObjAt rd c o)
    (size : Nat) (fs : List Nat) : o.2 ≠ .sealed .external size fs := fun he => by
  have := h.2.2.2
  rw [show o = (o.1, o.2) from rfl, he] at this
  exact this

/-- In a consistent view, what the drop can free (selected on any heap)
is encoded, of a supported kind and in valid, sole blocks, when it has
`DropPre`'s storage conditions. -/
theorem AllocView.WF.dropFrees {V : AllocView} {rd : ByteReader} (hV : V.WF rd) {H : LeanHeap}
    {a : Nat} (hst : ∀ c, DropExhausts H a c → ∀ o, V.heap c = some o →
      AllocBacked V c o ∧ (c ≠ a → Packable c) ∧ ∀ size fs, o.2 ≠ .sealed .task size fs) :
    DropFrees H V rd a := fun c hc o ho =>
  let ⟨h1, h2, h3⟩ := hst c hc o ho
  ⟨hV.1.objAt ho, h1, h2, fun sz fs => ⟨h3 sz fs, (hV.1.objAt ho).not_external sz fs⟩,
    fun _ hb => ⟨hV.2.2.2.2 _ hb, hV.soleBlock hb⟩⟩

/-! ## Accessors -/

section Accessors

variable {held own : Nat → Nat} {L : List InFlight} {D : List Nat} {a : Nat} {V : AllocView}
  {rd : ByteReader}

theorem DropPreGlobalAt.held_pos {H : LeanHeap} (h : DropPreGlobalAt H held own L D a V rd) :
    1 ≤ held a :=
  Nat.le_trans h.2.2.1 (h.2.1 a)

/-- The dropped reference is to an allocated object not being deleted. -/
theorem DropPreGlobalAt.live {H : LeanHeap} (h : DropPreGlobalAt H held own L D a V rd) :
    a ∉ D ∧ ∃ o, V.heap a = some o :=
  h.1.1.held_live h.held_pos

theorem DropPreGlobal.held_pos (h : DropPreGlobal held own L D a V rd) : 1 ≤ held a :=
  DropPreGlobalAt.held_pos h

/-- The dropped reference is to an allocated object not being deleted. -/
theorem DropPreGlobal.live (h : DropPreGlobal held own L D a V rd) : a ∉ D ∧ ∃ o, V.heap a = some o :=
  DropPreGlobalAt.live h

/-- The root's count word can be read, and written where a drop changes
it. -/
theorem DropPreGlobalAt.countWord {H : LeanHeap} (h : DropPreGlobalAt H held own L D a V rd) :
    CountWordAt V rd a :=
  h.2.2.2.2.1 a (.inl rfl)

end Accessors

/-! ## The old domain as a special case -/

section Special

variable {held own : Nat → Nat} {L : List InFlight} {a : Nat} {V : AllocView}
  {rd : ByteReader}

/-- With nothing being deleted and no entry lowering a tracked count,
the domain over the global invariant is within `DropPre`, with the
threads' references as `ext`: every fact proved under `DropPre` applies. -/
theorem DropPreGlobal.toDropPre (h : DropPreGlobal held own L [] a V rd)
    (hL : ∀ c o n, V.heap c = some o → (rcKind o.1.rc).logical = some n → 0 ≤ ledgerAt L c) :
    DropPre held own a V := by
  obtain ⟨-, o, ho⟩ := h.live
  exact ⟨⟨h.1.1.rcSoundMT hL, h.2.1, h.2.2.1⟩, by simp [LeanHeap.Live, ho],
    fun c hc o ho => let ⟨_, h1, h2, h3, _⟩ := h.2.2.2.2.2 c hc o ho
      ⟨h1, h2, fun sz fs => (h3 sz fs).1⟩⟩

/-- The empty ledger: `DropPreGlobal` with nothing in flight and nothing
being deleted is within `DropPre`. -/
theorem DropPreGlobal.toDropPre_nil (h : DropPreGlobal held own [] [] a V rd) :
    DropPre held own a V :=
  h.toDropPre fun _ _ _ _ _ => Int.le_refl _

/-- Conversely, a `DropPre` state of a consistent view in which `ext`
holds no reference to an address without an object is a
`DropPreGlobal` state with nothing being deleted: its holdings are
`ext` plus the slack `RCSoundMT` allows (a count above its references,
as references some thread holds), and its ledger has only `skippedInc`
entries, on objects with an untracked raw count (a sticky count below
its references, which `RCSoundMT` does not read). This is an accounting
completion, chosen to make the counts balance, not the actual threads'
holdings and transfers: it shows the new domain is no narrower than the
old as a set of heaps, not that an existing caller's run meets it. -/
theorem DropPre.toDropPreGlobal {ext : Nat → Nat} (hV : V.WF rd)
    (h : DropPre ext own a V) (hdead : ∀ c, V.heap c = none → ext c = 0) :
    ∃ held L, (∀ c, ext c ≤ held c) ∧
      (∀ x ∈ L, ∃ c o, x = .skippedInc c ∧ V.heap c = some o ∧ (rcKind o.1.rc).logical = none) ∧
      DropPreGlobal held own L [] a V rd := by
  obtain ⟨⟨hS₀, hown, ha⟩, hlive, hreach⟩ := h
  obtain ⟨S, hS, hc⟩ := hS₀
  let H := V.heap
  let e : Nat → Nat := fun c => edgesFrom H S c + ext c
  let slack : Nat → Nat := fun c => match H c with
    | some o => match rawCount o.1.rc with
      | some n => n - e c
      | none => 0
    | none => 0
  let f : Nat → List InFlight := fun c => match H c with
    | some o => match rawCount o.1.rc with
      | some n => List.replicate (e c - n) (.skippedInc c)
      | none => []
    | none => []
  -- an entry is a `skippedInc` on an untracked count
  have hf : ∀ d, ∀ x ∈ f d, x.target = d ∧ ∃ o, x = .skippedInc d ∧ H d = some o ∧
      (rcKind o.1.rc).logical = none := fun d x hx => by
    simp only [f] at hx
    split at hx
    · next o ho =>
      split at hx
      · next n hn =>
        have hx' := List.eq_of_mem_replicate hx
        refine ⟨by rw [hx']; rfl, o, hx', ho, ?_⟩
        refine Option.eq_none_iff_forall_ne_some.mpr fun m hl => ?_
        · have h1 := hc d o m ho hl
          have hmn : m = n := Option.some.inj (by rw [← hn, rawCount_of_logical hl])
          rw [hmn] at h1
          have h2 : 0 < e d - n := by
            rcases Nat.eq_zero_or_pos (e d - n) with h0 | h0
            · rw [h0] at hx; cases hx
            · exact h0
          simp only [e, H] at h2; omega
      · cases hx
    · cases hx
  let L := S.flatMap f
  have hLx : ∀ x ∈ L, ∃ d, x ∈ f d := fun x hx => by
    obtain ⟨d, -, hx⟩ := List.mem_flatMap.mp hx; exact ⟨d, hx⟩
  have hLs : ∀ src c, L.count (.stale src c) = 0 := fun src c =>
    List.count_eq_zero_of_not_mem fun hm => by
      obtain ⟨d, hx⟩ := hLx _ hm
      obtain ⟨-, _, h1, -⟩ := hf d _ hx; cases h1
  have hledger : ∀ c, ledgerAt L c = if c ∈ S then ledgerAt (f c) c else 0 :=
    ledgerAt_flatMap hS.1 fun d x hx => (hf d x hx).1
  have hslack0 : ∀ c, H c = none → slack c = 0 := fun c hn => by simp only [slack, hn]
  have hLk : ∀ x ∈ L, ∃ c o, x = .skippedInc c ∧ H c = some o ∧ (rcKind o.1.rc).logical = none :=
    fun x hx => by
      obtain ⟨d, hx⟩ := hLx x hx
      obtain ⟨-, o, h1, h2, h3⟩ := hf d x hx
      exact ⟨d, o, h1, h2, h3⟩
  refine ⟨fun c => ext c + slack c, L, fun c => Nat.le_add_right _ _, hLk,
    ⟨⟨S, hS, fun c o n ho _ hn => ?_, List.nodup_nil, (fun _ h => by cases h),
      fun c hcn => ?_, (fun src c => by rw [hLs]; exact Nat.zero_le _)⟩, (fun _ h => by cases h)⟩,
    fun q => Nat.le_trans (hown q) (Nat.le_add_right _ _), ha,
    DropLedgerOK.of_reachable fun x hx c o _ ho hl => ?_,
    hV.dropCountWords hlive, hV.dropFrees hreach⟩
  · -- the count, corrected by its holdings and entries
    have hcS : c ∈ S := hS.2 c (by simp [ho])
    rw [hledger]; simp only [hcS, ↓reduceIte]
    simp only [f, slack, H, ho, hn]
    rw [ledgerAt_replicate]; simp only [InFlight.target, InFlight.weight, ite_true]
    simp only [e, H]; push_cast; omega
  · -- an address without an object is unreferenced
    have hnone : H c = none := hcn.resolve_left (by simp)
    refine ⟨by simp only [hdead c hnone, hslack0 c hnone], fun x hx ht => ?_, fun b ob hb => ?_⟩
    · obtain ⟨d, hxd⟩ := hLx x hx
      obtain ⟨h1, o, -, h2, -⟩ := hf d x hxd
      rw [ht] at h1; subst h1; rw [hnone] at h2; cases h2
    · rw [hLs, List.count_eq_zero]
      intro hm
      have := hV.1.2.1 b ob hb c hm
      simp [LeanHeap.Live, H, hnone] at this
  · -- no entry is about a tracked count, and none is `stale`
    obtain ⟨d, hxd⟩ := hLx x hx
    obtain ⟨h1, o', h2, h3, h4⟩ := hf d x hxd
    refine ⟨fun ht => ?_, by rw [h2]; simp [InFlight.src]⟩
    rw [h1] at ht; subst ht
    have h3' : V.heap d = some o' := h3
    rw [ho] at h3'; cases h3'; rw [h4] at hl; cases hl

end Special

/-! ## What a drop does under it -/

section Drop

variable {held own : Nat → Nat} {L : List InFlight} {D : List Nat} {a : Nat}
  {V V' : AllocView} {rd rd' : ByteReader}

/-- A deletion in the domain frees only objects whose global count it
takes to zero: each freed object is held by no thread but through the
dropped reference, every entry about it is a `stale` edge from a
surviving object, and each survivor's edges to it are exactly its
`stale` entries to it; its tracked count is at most its references from
the freed objects and the dropped one. -/
theorem DropPreGlobal.freed (h : DropPreGlobal held own L D a V rd) {F : List Nat} {H' : LeanHeap}
    (hD : Deletion V.heap a F H') {c : Nat} (hc : c ∈ F) :
    held c = single a c ∧
    (∀ x ∈ L, x.target = c → ∃ b, b ∉ F ∧ (V.heap b).isSome ∧ x = .stale b c) ∧
    (∀ b ob, V.heap b = some ob → b ∉ F → ob.2.refs.count c = L.count (.stale b c)) ∧
    ∃ o n, V.heap c = some o ∧ (rcKind o.1.rc).logical = some n ∧
      n ≤ edgesFrom V.heap F c + single a c := by
  have hLF := h.2.2.2.1.deletion hD
  obtain ⟨-, L₂, hL₂, -, hG⟩ := h.1.1.deletion hD h.held_pos hLF
  have hU := hG.unref (.inr (hD.freed c hc))
  have hL₂s : ∀ b, L₂.count (.stale b c) = 0 := fun b =>
    List.count_eq_zero_of_not_mem fun hm => by
      obtain ⟨_, _, e, -⟩ := hL₂ _ hm; cases e
  refine ⟨?_, fun x hx ht => ?_, fun b ob hb hbF => ?_, hD.count_le hc⟩
  · have h0 := hU.1
    have hpos := h.held_pos
    simp only at h0
    by_cases hca : c = a
    · subst hca; simp only [single_self] at h0 ⊢; omega
    · rw [single_ne hca] at h0 ⊢; omega
  · obtain ⟨b, rfl⟩ := InFlight.eq_stale ht ((hLF x hx).1 (ht ▸ hc))
    refine ⟨b, fun hb => (hLF _ hx).2 b hb rfl, ?_, rfl⟩
    have k1 := List.count_pos_iff.mpr hx
    have k2 := h.1.1.stale_le b c
    cases hH : V.heap b with
    | none => rw [hH] at k2; simp only [Option.map_none, Option.getD_none] at k2; omega
    | some _ => rfl
  · obtain ⟨rc', -, h'⟩ := hD.survivors b ob hb hbF
    have := hU.2.2 b _ h'
    rw [List.count_append, hL₂s, Nat.add_zero] at this
    exact this

/-- A drop in the domain (`lean_dec_ref`, `lean_dec`), as one step:
- it keeps the global invariant, the dropped reference gone from the
  threads' and from the dropping invocation's, and each drop skipped at a
  sticky or frozen count a `skippedDrop` entry;
- every object it frees was held by no thread but through the dropped
  reference, every surviving object's edges to it are `stale` entries,
  and after the drop its global count (its references from the heap,
  held, and its ledger entries) is zero. -/
theorem DropPreGlobal.decRef (h : DropPreGlobal held own L D a V rd)
    (hd : DecRef a V rd (.ok (V', rd'))) :
    ∃ L₂, (∀ x ∈ L₂, ∃ c oc, x = .skippedDrop c ∧ V.heap c = some oc ∧
        (rawCount oc.1.rc).isSome) ∧
      GlobalInv V' (fun c => held c - single a c) (L ++ L₂) D ∧
      (∀ q, own q - single a q ≤ held q - single a q) ∧
      ∀ c, (V.heap c).isSome → V'.heap c = none →
        held c = single a c ∧
        (∀ b ob, V.heap b = some ob → (V'.heap b).isSome → ob.2.refs.count c = L.count (.stale b c)) ∧
        ∀ S', Support V'.heap S' →
          (edgesFrom V'.heap S' c : Int) + (held c - single a c : Nat) + ledgerAt (L ++ L₂) c = 0 := by
  obtain ⟨L₂, hL₂, hG⟩ := h.1.decRef h.held_pos (fun _ _ hD => h.2.2.2.1.deletion hD) hd
  refine ⟨L₂, hL₂, hG, fun q => Nat.sub_le_sub_right (h.2.1 q) _, fun c hc hc' => ?_⟩
  have hzero : ∀ S', Support V'.heap S' →
      (edgesFrom V'.heap S' c : Int) + (held c - single a c : Nat) + ledgerAt (L ++ L₂) c = 0 :=
    fun S' hS' => (hG.1.unref (.inr hc')).balance hS' (hG.1.stale_le · c)
  obtain ⟨o, ho, hm⟩ := hd
  split at hm
  · -- no deletion: nothing is freed
    exfalso
    split at hm
    · obtain ⟨rfl, -⟩ := hm; rw [hc'] at hc; cases hc
    · obtain ⟨o₀, -, rfl, -, -⟩ := hm
      simp only [LeanHeap.setRc] at hc'
      split at hc'
      · next e => subst e; rw [ho] at hc'; cases hc'
      · rw [hc'] at hc; cases hc
  · obtain ⟨F, H', hD, rfl, -⟩ := hm
    have hcF : c ∈ F := Classical.byContradiction fun hcF => by
      obtain ⟨oc, hoc⟩ := Option.isSome_iff_exists.mp hc
      obtain ⟨rc', -, h'⟩ := hD.survivors c oc hoc hcF
      simp only at hc'; rw [hc'] at h'; cases h'
    obtain ⟨h1, -, h3, -⟩ := h.freed hD hcF
    refine ⟨h1, fun b ob hb hb' => h3 b ob hb fun hbF => ?_, hzero⟩
    simp only [hD.freed b hbF] at hb'; cases hb'

/-- `lean_dec_ref_cold` called directly, in its domain (the root
single-threaded at 1, or negative): `DropPreGlobal.decRef`'s invariant. -/
theorem DropPreGlobal.decRefCold (h : DropPreGlobal held own L D a V rd)
    (hroot : ∀ o, V.heap a = some o → o.1.rc = 1 ∨ o.1.rc < 0)
    (hd : DecRefCold a V rd (.ok (V', rd'))) :
    ∃ L₂, (∀ x ∈ L₂, ∃ c oc, x = .skippedDrop c ∧ V.heap c = some oc ∧
        (rawCount oc.1.rc).isSome) ∧
      GlobalInv V' (fun c => held c - single a c) (L ++ L₂) D ∧
      ∀ q, own q - single a q ≤ held q - single a q :=
  let ⟨L₂, h1, h2, h3, _⟩ := h.decRef (DecRefCold.toDecRef hroot hd)
  ⟨L₂, h1, h2, h3⟩

end Drop

/-! ## Survivors' values -/

/-- The objects reachable from `p` through stable edges are reachable
through references, in a heap whose objects are at object addresses. -/
theorem LeanHeap.Reaches.reachable {H : LeanHeap} {rd : ByteReader} (hE : Encodes H rd) {p c : Nat}
    (h : H.Reaches (· = p) c) (hc : (H c).isSome) : Reachable H (· = p) c := by
  induction h with
  | root h => exact .root h
  | @step a b o _ ha hb ih =>
    refine .edge (ih (by simp [ha])) ha ?_
    obtain ⟨ob, hob⟩ := Option.isSome_iff_exists.mp hc
    have hal := (hE.objAt hob).1.2.1
    have hns : ¬ IsScalar b := by simp only [IsScalar]; omega
    obtain ⟨hd, body⟩ := o
    cases body <;> simp_all [ObjBody.stableFields, ObjBody.refs, ObjBody.fields]

/-- A footprint is reachable from its root. -/
theorem Footprint.reachable {H : LeanHeap} {p c : Nat} (h : Footprint H p c) :
    Reachable H (· = p) c := by
  induction h with
  | root h => exact .root h.1
  | edge _ hb hr ih => exact .edge ih hb hr

/-- A view that agrees with `rd` from byte 4 of an object to its end
holds the object's footprint (which starts at byte 7). -/
theorem FootAt.of_agree_body {rd rd' : ByteReader} {c : Nat} {o : Obj} (hoa : ObjAt rd c o)
    (hag : ∀ x, c + 4 ≤ x → x < c + o.extent → rd' x = rd x) : FootAt rd' c o := by
  let rd'' : ByteReader := fun x => if x < c + 4 then rd x else rd' x
  have hoa'' : ObjAt rd'' c o := hoa.frame fun x h1 h2 => by
    simp only [rd'']; split
    · rfl
    · exact hag x (by omega) h2
  intro s hs i hi
  have h7 := Obj.footprint_ge o s hs
  have := hoa''.footAt s hs i hi
  simp only [rd'', Layout.offTag] at this h7
  simp only [show ¬ (c + s.1 + i < c + 4) by omega, ↓reduceIte] at this
  exact this

/-- A surviving object's footprint is unchanged by a deletion's bytes,
from a consistent view. -/
theorem Deletion.footAt_survivor {V : AllocView} {rd rd' : ByteReader} {F : List Nat}
    {H' : LeanHeap} (hV : V.WF rd) (hB : DeletionBytes V.blocks V.heap H' F rd rd')
    {c : Nat} {o : Obj} (hc : V.heap c = some o) (hcF : c ∉ F) : FootAt rd' c o := by
  have hE := hV.1
  refine FootAt.of_agree_body (hE.objAt hc) fun x h1 h2 =>
    hB.1 x (fun d hd od hod => ?_) (fun d hd n hn => ?_) (fun d od od' hod hod' _ => ?_)
  · have hdc : d ≠ c := fun e => hcF (e ▸ hd)
    rcases hE.2.2 c d o od hc hod (Ne.symm hdc) with h3 | h3 <;> omega
  · have hdc : c ≠ d := fun e => hcF (e ▸ hd)
    rcases (hV.2.2.2.2 _ hn).2.1 c o hc hdc with h3 | h3 <;> simp only at h3 <;> omega
  · by_cases hdc : d = c
    · subst hdc; omega
    · have := Obj.extent_ge (hE.objAt hod).2.1
      rcases hE.2.2 c d o od hc hod (Ne.symm hdc) with h3 | h3 <;> omega

section Values

variable {held own : Nat → Nat} {L : List InFlight} {D : List Nat} {a : Nat}
  {V V' : AllocView} {rd rd' : ByteReader}

/-- In the domain, a deletion frees nothing reachable from a word some
thread still holds after the drop (or a word with no object), when no
`stale` entry has its source among those objects. -/
theorem DropPreGlobal.reach_survives (h : DropPreGlobal held own L D a V rd) {F : List Nat}
    {H' : LeanHeap} (hD : Deletion V.heap a F H') {p : Nat}
    (hp : (V.heap p).isSome → single a p < held p)
    (hst : ∀ y ∈ L, ∀ b, y.src = some b → ¬ Reachable V.heap (· = p) b)
    {c : Nat} (hc : Reachable V.heap (· = p) c) : c ∉ F := by
  induction hc with
  | root e =>
    subst e; intro hcF
    obtain ⟨o, ho⟩ := hD.mem_live hcF
    have := hp (by simp [ho])
    rw [(h.freed hD hcF).1] at this; omega
  | @edge b c ob hb hob hr ih =>
    intro hcF
    have := (h.freed hD hcF).2.2.1 b ob hob ih
    have h1 : 0 < ob.2.refs.count c := List.count_pos_iff.mpr hr
    rw [this] at h1
    exact hst _ (List.count_pos_iff.mp h1) b rfl hb

/-- A value some thread still holds after the drop, whose graph has no
`stale` source, is read after the drop as before (`p ⇝[rd'] x`, through
the heap before it) and holds in the heap after it, from a consistent
view. A value not reached by a deletion keeps its bytes; a count update
writes only `m_rc`, which no footprint holds. -/
theorem DropPreGlobal.valueAt {α : Type} [LeanRepr α] [LeanRepr.Local α] (hV : V.WF rd)
    (h : DropPreGlobal held own L D a V rd) (hd : DecRef a V rd (.ok (V', rd'))) {x : α} {p : Nat}
    (hx : LeanRepr.boxed V.heap x p) (hp : (V.heap p).isSome → single a p < held p)
    (hst : ∀ y ∈ L, ∀ b, y.src = some b → ¬ Reachable V.heap (· = p) b) :
    (p ⇝[rd'] x) ∧ LeanRepr.boxed V'.heap x p := by
  obtain ⟨o, ho, hm⟩ := hd
  split at hm
  · next rc' hdec =>
    split at hm
    · obtain ⟨rfl, rfl⟩ := hm
      exact ⟨⟨_, hV.1.toView, hx⟩, hx⟩
    · have hr := Obj.rcRange (hV.1.objAt ho).2.1
      have hV' := hV.rcUpdate hm fun _ _ => decRef_range hr hdec
      obtain ⟨o₀, -, rfl, -, -⟩ := hm
      have hb : LeanRepr.boxed (V.heap.setRc a rc') x p := LeanRepr.Local.setRc hx
      exact ⟨⟨_, hV'.1.toView, hb⟩, hb⟩
  · obtain ⟨F, H', hD, rfl, hB⟩ := hm
    have hRF := fun c (hc : Reachable V.heap (· = p) c) => h.reach_survives hD hp hst hc
    have hshape : ∀ c, c ∉ F → SameShape V.heap H' c := fun c hcF => by
      unfold SameShape
      cases hH : V.heap c with
      | none => rw [hD.absent c hH]
      | some oc =>
        obtain ⟨rc', -, h'⟩ := hD.survivors c oc hH hcF
        rw [h']; rfl
    refine ⟨⟨V.heap, (hV.1.toView).congr fun c oc hr hc s hs => ?_, hx⟩,
      LeanRepr.Local.frame (fun c hc => hshape c (hRF c hc.reachable)) hx⟩
    have hcF := hRF c (hr.reachable hV.1 (by simp [hc]))
    exact BytesAt.agree ((hV.1.objAt hc).footAt s hs) (Deletion.footAt_survivor hV hB hc hcF s hs)

/-! ### From the footprint alone

The statements above assume a consistent view of the whole heap
(`AllocView.WF`). The ones below assume what `p ⇝[rd] x` says, through
a heap `H` of the reading thread: the footprints of the objects `p`
reaches through stable edges (`LeanHeap.Reaches`) are in the bytes, and
some reader encodes `H` (`EncodesView`); and that `H` has the drop's
heap's shape (`SameShape`) on every object `p` reaches through any
reference (`Reachable`, which also follows a thunk's closure or a task's
fields, whose bytes the view does not ask). The drop's
heap itself need be neither encoded nor closed (another thread's
`stale` edge may have outlived its target). The separation of what the
drop writes from the objects the value reaches comes from the drop's
domain: a count it changes has its word apart from every other object
(`CountWordAt`), and a block it frees is apart from every other object
(`DropFrees`). -/

/-- A view that agrees with `rd` from byte 4 of an object to its end
holds the object's footprint if `rd` does, for an object some reader
encodes (so its footprint lies within its extent). -/
theorem FootAt.of_agree_body' {rd₀ rd rd' : ByteReader} {c : Nat} {o : Obj} (hoa : ObjAt rd₀ c o)
    (hf : FootAt rd c o) (hag : ∀ x, c + 4 ≤ x → x < c + o.extent → rd' x = rd x) :
    FootAt rd' c o := by
  let m : ByteReader := fun x => if c + 4 ≤ x ∧ x < c + o.extent then rd₀ x else none
  have hm : FootAt m c o := FootAt.of_agree_body hoa fun x h1 h2 => by simp [m, h1, h2]
  intro s hs i hi
  have hmi := hm s hs i hi
  have hin : c + 4 ≤ c + s.1 + i ∧ c + s.1 + i < c + o.extent := by
    by_cases hn : c + 4 ≤ c + s.1 + i ∧ c + s.1 + i < c + o.extent
    · exact hn
    · simp only [m, hn, ite_false] at hmi; cases hmi
  rw [hag _ hin.1 hin.2]; exact hf s hs i hi

/-- A view of `H` from `p` stays one in a reader that agrees with it from
byte 4 to the end of each object reached from `p`. -/
theorem EncodesView.of_agree_body {H : LeanHeap} {p : Nat} {rd rd' : ByteReader}
    (hE : EncodesView H (· = p) rd)
    (hk : ∀ c oc, H.Reaches (· = p) c → H c = some oc →
      ∀ y, c + 4 ≤ y → y < c + oc.extent → rd' y = rd y) : EncodesView H (· = p) rd' := by
  obtain ⟨rd₀, hE₀⟩ := hE.encodes
  exact hE.congr fun c oc hr hc s hs =>
    BytesAt.agree (hE.footAt hr hc s hs)
      (FootAt.of_agree_body' (hE₀.objAt hc) (hE.footAt hr hc) (hk c oc hr hc) s hs)

/-- Two heaps of the same shape at `c` have objects there with the same
body and extent. -/
theorem SameShape.obj {H H' : LeanHeap} {c : Nat} (h : SameShape H H' c) {oc : Obj}
    (hc : H c = Option.some oc) :
    ∃ oc', H' c = Option.some oc' ∧ oc'.2 = oc.2 ∧ oc'.extent = oc.extent := by
  obtain ⟨hd, b⟩ := oc
  obtain ⟨hd', h1, -, h2⟩ := h.some hc
  refine ⟨_, h1, rfl, ?_⟩
  cases b <;> simp [Obj.extent, ObjHdr.elemSize, h2]

theorem SameShape.isSome {H H' : LeanHeap} {c : Nat} (h : SameShape H H' c) :
    (H' c).isSome = (H c).isSome := by
  unfold SameShape at h
  cases h1 : H c <;> cases h2 : H' c <;> simp_all

/-- What `H` reaches a heap of the same shape on what `H` reaches
reaches. -/
theorem Reachable.of_shape {H H' : LeanHeap} {p : Nat}
    (hH : ∀ c, Reachable H (· = p) c → SameShape H H' c) {c : Nat} (h : Reachable H (· = p) c) :
    Reachable H' (· = p) c := by
  induction h with
  | root e => exact .root e
  | @edge b d ob hr hb hm ih =>
    obtain ⟨ob', hb', he, -⟩ := (hH b hr).obj hb
    exact .edge ih hb' (by simp only [ObjBody.refs] at hm ⊢; rw [he]; exact hm)

/-- What a heap of the same shape as `H` on what `p` reaches in `H`
reaches, `H` reaches: the two reaches are the same. -/
theorem Reachable.to_shape {H H' : LeanHeap} {p : Nat}
    (hH : ∀ c, Reachable H (· = p) c → SameShape H H' c) {c : Nat} (h : Reachable H' (· = p) c) :
    Reachable H (· = p) c := by
  induction h with
  | root e => exact .root e
  | @edge b d ob _ hb hm ih =>
    have hs : SameShape H' H b := (hH b ih).symm
    obtain ⟨ob', hb', he, -⟩ := hs.obj hb
    exact .edge ih hb' (by simp only [ObjBody.refs] at hm ⊢; rw [he]; exact hm)

/-- A view of `H` from `p` stays one in a reader that agrees with it from
byte 4 to the end of each object reached from `p` in a heap `H'` of the
same shape on what `p` reaches (so with the same extents there). -/
theorem EncodesView.of_agree_shape {H H' : LeanHeap} {p : Nat} {rd rd' : ByteReader}
    (hE : EncodesView H (· = p) rd) (hH : ∀ c, Reachable H (· = p) c → SameShape H H' c)
    (hk : ∀ c oc, Reachable H' (· = p) c → H' c = some oc →
      ∀ y, c + 4 ≤ y → y < c + oc.extent → rd' y = rd y) : EncodesView H (· = p) rd' := by
  obtain ⟨rd₀, hE₀⟩ := hE.encodes
  refine hE.of_agree_body fun c oc hr hc y h1 h2 => ?_
  have hR := hr.reachable hE₀ (by simp [hc])
  obtain ⟨oc', hc', -, he⟩ := (hH c hR).obj hc
  exact hk c oc' (hR.of_shape hH) hc' y h1 (he ▸ h2)

/-- A heap some reader encodes, whose footprints from `roots` a view
holds, is viewed by it. -/
theorem Encodes.toView_of_footAt {H : LeanHeap} {roots : Nat → Prop} {rd view : ByteReader}
    (hE : Encodes H rd) (hf : ∀ c o, H.Reaches roots c → H c = some o → FootAt view c o) :
    EncodesView H roots view :=
  ⟨rd, hE, fun c o hr hc s hs => BytesAt.agree ((hE.objAt hc).footAt s hs) (hf c o hr hc s hs)⟩

/-- A view of `H` from `p` is one of `H` restricted to what `p` reaches. -/
theorem EncodesView.restrict {H : LeanHeap} {p : Nat} {view : ByteReader}
    (hE : EncodesView H (· = p) view) :
    ∃ H₀ : LeanHeap, EncodesView H₀ (· = p) view ∧
      (∀ c o, H₀ c = some o → Reachable H (· = p) c ∧ H c = some o) ∧
      (∀ c, Reachable H (· = p) c → H₀ c = H c) := by
  classical
  obtain ⟨rd₀, hE₀, hag⟩ := hE
  let H₀ : LeanHeap := fun c => if Reachable H (· = p) c then H c else none
  have hsub : ∀ c o, H₀ c = some o → Reachable H (· = p) c ∧ H c = some o := fun c o h => by
    by_cases hc : Reachable H (· = p) c
    · simp only [H₀, hc, ite_true] at h; exact ⟨hc, h⟩
    · simp only [H₀, hc, ite_false] at h; cases h
  have heq : ∀ c, Reachable H (· = p) c → H₀ c = H c := fun c hc => by simp [H₀, hc]
  have hreach : ∀ c, H₀.Reaches (· = p) c → H.Reaches (· = p) c := fun c h => by
    induction h with
    | root e => exact .root e
    | step _ hb hm ih => exact .step ih (hsub _ _ hb).2 hm
  refine ⟨H₀, ⟨rd₀, ⟨fun c o h => hE₀.objAt (hsub c o h).2, fun c o h x hx => ?_,
    fun c d oc od hc hd hne => hE₀.2.2 c d oc od (hsub c oc hc).2 (hsub d od hd).2 hne⟩,
    fun c o hr hc => hag c o (hreach c hr) (hsub c o hc).2⟩, hsub, heq⟩
  obtain ⟨hR, hc'⟩ := hsub c o h
  have hl := hE₀.2.1 c o hc' x hx
  show (H₀ x).isSome
  rw [heq x (.edge hR hc' hx)]; exact hl

theorem decN_of_fixed {rc : Int} (h : decRef rc = some rc) (k : Nat) : decN rc k = some rc := by
  induction k with
  | zero => rfl
  | succ k ih => simp [decN, ih, h]

/-- A drop in its domain writes nothing, from byte 4 to its end, of an
object that survives it: a count it changes has its word apart from
every other object (`CountWordAt`), and a block it frees is apart from
every other object (`DropFrees`). This reads no consistent view. -/
theorem DropPreGlobal.agree_body (h : DropPreGlobal held own L D a V rd)
    (hd : DecRef a V rd (.ok (V', rd'))) {c : Nat} {oc : Obj} (hc : V.heap c = some oc)
    (hs : (V'.heap c).isSome) : ∀ y, c + 4 ≤ y → y < c + oc.extent → rd' y = rd y := by
  intro y h1 h2
  -- the count word of a touched object whose count moves is apart from `c`
  have hcw : ∀ d od, DropTouches V.heap a d → V.heap d = some od →
      LeanObjectModel.decRef od.1.rc ≠ some od.1.rc →
      d ≠ c → y < d ∨ d + 4 ≤ y := by
    intro d od ht hod hne hdc
    obtain ⟨od', hod', -, -, -, -, hap⟩ := h.2.2.2.2.1 d ht
    rw [hod] at hod'; cases hod'
    rcases (hap hne).1 c oc hc (Ne.symm hdc) with h3 | h3 <;> omega
  obtain ⟨o, ho, hm⟩ := hd
  split at hm
  · next rc' hdec =>
    split at hm
    · obtain ⟨-, rfl⟩ := hm; rfl
    · next hne =>
      obtain ⟨o₀, ho₀, -, hw, -⟩ := hm
      rw [ho] at ho₀; cases ho₀
      refine hw y ?_
      by_cases hca : a = c
      · subst hca; omega
      · exact hcw a o (Or.inl rfl) ho (by rw [hdec]; exact fun e => hne (Option.some.inj e)) hca
  · obtain ⟨F, H', hD, rfl, hB⟩ := hm
    have hcF : c ∉ F := fun e => by simp [hD.freed c e] at hs
    refine hB.1 y (fun d hd od hod => ?_) (fun d hd n hn => ?_) (fun d od od' hod hod' hne => ?_)
    · have hdc : c ≠ d := fun e => hcF (e ▸ hd)
      obtain ⟨-, hab, -, -, hbl⟩ := h.2.2.2.2.2 d (hD.dropExhausts hd) od hod
      have hn : ∃ n, (d, n) ∈ V.blocks := by
        obtain ⟨hdr, b⟩ := od
        unfold AllocBacked at hab
        cases b <;> first | exact hab | exact ⟨_, hab⟩ | (split at hab <;> first | exact hab | exact ⟨_, hab⟩)
      obtain ⟨n, hn⟩ := hn
      obtain ⟨⟨o', ho', hle⟩, hap, -⟩ := (hbl n hn).1
      simp only at ho' hle hap
      rw [hod] at ho'; cases ho'
      rcases hap c oc hc hdc with h3 | h3 <;> omega
    · have hdc : c ≠ d := fun e => hcF (e ▸ hd)
      obtain ⟨od, hod⟩ := hD.mem_live hd
      obtain ⟨-, -, -, -, hbl⟩ := h.2.2.2.2.2 d (hD.dropExhausts hd) od hod
      rcases (hbl n hn).1.2.1 c oc hc hdc with h3 | h3 <;> simp only at h3 <;> omega
    · by_cases hdc : d = c
      · subst hdc; omega
      · have hdF : d ∉ F := fun e => by simp [hD.freed d e] at hod'
        obtain ⟨rc', hdec, h'⟩ := hD.survivors d od hod hdF
        rw [h'] at hod'; cases hod'
        have hpos : 0 < edgesFrom V.heap F d := by
          apply Nat.pos_of_ne_zero; intro e
          rw [e] at hdec; cases hdec; exact hne rfl
        obtain ⟨b, hb, ob, hob, hm⟩ := edgesFrom_pos hpos
        refine hcw d od (Or.inr ⟨b, ob, hD.dropExhausts hb, hob, hm⟩) hod (fun e => ?_) hdc
        rw [decN_of_fixed e] at hdec; cases hdec; exact hne rfl

/-- A value some thread still holds after the drop, whose graph has no
`stale` source, is read after the drop as before and holds in the heap
after it, from its footprint alone: `EncodesView H (· = p) rd` for a
heap `H` holding the value that agrees with the drop's heap on what `p`
reaches, as `p ⇝[rd] x` says with such a heap, with no consistent view
of the whole heap (the drop's heap need not be encoded or closed). The
view after the drop is of the same heap `H`. With `H` the drop's heap
and a consistent view, this is `DropPreGlobal.valueAt`. -/
theorem DropPreGlobal.valueAt_foot {α : Type} [LeanRepr α] [LeanRepr.Local α]
    (h : DropPreGlobal held own L D a V rd) (hd : DecRef a V rd (.ok (V', rd'))) {x : α} {p : Nat}
    {H : LeanHeap} (hE : EncodesView H (· = p) rd) (hx : LeanRepr.boxed H x p)
    (hH : ∀ c, Reachable H (· = p) c → SameShape H V.heap c)
    (hp : (V.heap p).isSome → single a p < held p)
    (hst : ∀ y ∈ L, ∀ b, y.src = some b → ¬ Reachable V.heap (· = p) b) :
    EncodesView H (· = p) rd' ∧ (p ⇝[rd'] x) ∧ LeanRepr.boxed V'.heap x p := by
  obtain ⟨rd₀, hE₀⟩ := hE.encodes
  have hxV : LeanRepr.boxed V.heap x p := LeanRepr.Local.frame (fun c hc => hH c hc.reachable) hx
  -- what `p` reaches survives the drop, and keeps its shape
  have hshape : ∀ c, Reachable V.heap (· = p) c → SameShape V.heap V'.heap c := by
    intro c hr
    obtain ⟨o, ho, hm⟩ := id hd
    unfold SameShape
    split at hm
    · split at hm
      · obtain ⟨rfl, -⟩ := hm; rfl
      · obtain ⟨o₀, -, rfl, -, -⟩ := hm
        by_cases hca : c = a
        · subst hca; simp only [LeanHeap.setRc, ite_true]; cases V.heap c <;> rfl
        · simp only [LeanHeap.setRc, hca, ite_false]
    · obtain ⟨F, H', hD, rfl, -⟩ := hm
      cases hc : V.heap c with
      | none => dsimp only; rw [hD.absent c hc]
      | some oc =>
        obtain ⟨rc', -, h'⟩ := hD.survivors c oc hc (h.reach_survives hD hp hst hr)
        dsimp only; rw [h']; rfl
  have hE' := hE.of_agree_body fun c oc hr hc => by
    have hR := hr.reachable hE₀ (by simp [hc])
    obtain ⟨oc', hcV, -, hext⟩ := (hH c hR).obj hc
    have hs := (hshape c (hR.of_shape hH)).isSome
    rw [hcV] at hs
    rw [← hext]
    exact h.agree_body hd hcV (by rw [hs]; rfl)
  exact ⟨hE', ⟨_, hE', hx⟩, LeanRepr.Local.frame (fun c hc => hshape c hc.reachable) hxV⟩

end Values

end LeanObjectModel
