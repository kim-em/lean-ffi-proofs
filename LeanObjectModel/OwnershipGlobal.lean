/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.GlobalDomains

/-!
# `Uniq.sole` and `exclusive_frame` over the global invariant

`Ownership.lean` proves the milestone 4 ownership lemmas under
`RCSound`: a unique object a caller holds a reference to has no other
reference (`Uniq.sole`), and a write to it preserves every
representation fact at another word (`exclusive_frame`). Here they are
restated over the global count invariant (`GlobalCount`, and
`GlobalInv` for a view), for states in which other threads may be
paused mid-transfer. They are theorems: no definition is added, and the
assertions (`Uniq`, `Ref`, `RightToMutate`, `Footprint`, `SameShape`,
`LeanRepr.Local`) are unchanged.

- **What changes.** Under `GlobalCount` a single-threaded count of 1 no
  longer bounds the edges to an object: an edge may be a `stale` slot,
  a pointer copied or moved without a count (`lean_copy_expand_array`'s
  exclusive path, between moving the elements and freeing the old
  array) or one whose drop is done, discounted by its `stale` entry. So
  the conclusion "nothing in the heap refers to `p`" (`NoRefsTo`)
  becomes "every edge to `p` is a `stale` one": each object's edges to
  `p` are exactly its `stale` entries to `p` (`Uniq.sole_global`). With
  an empty ledger that is `NoRefsTo` again (`Uniq.sole_global_nil`).
- **`StaleOnly` is a premise.** A count of 1 is not exclusivity under
  `GlobalCount` alone: with another thread's acquisition pending (an
  `incPending` entry) it balances two held references
  (`tests/LeanObjectModelTests/GlobalDomains.lean`, `racing`). Both
  lemmas take `StaleOnly L p`, every entry about `p` a `stale` edge, as
  `GlobalInv.exclusive` does: the premise on the other threads behind
  `lean_is_exclusive`'s soundness (`GlobalDomains.lean`), not derived.
- **The frame excludes the `stale` sources.** A `stale` slot to `p` in
  an object a fact at `w` reads puts `p` in that fact's footprint, and
  a write to `p` can change what the fact reads (the old array, still
  in the heap, whose slot now points to the moved element). So
  `exclusive_frame_global` asks, besides the old hypotheses, that no
  object with a `stale` entry to `p` be in `w`'s footprint. This is the
  premise the global domains' value facts take ("a value whose graph
  has no `stale` source"), narrowed to the entries about `p`.
- **One state.** Like `GlobalExclusive`, both are about one state and
  the heap a write of `p` makes from it, compared by shape: they prove
  neither that the write keeps `GlobalInv` (`GlobalInv.setSarray` does,
  for a scalar array's bytes) nor anything about other threads. That no
  other thread acquires or reads `p` from the exclusivity test to the
  end of the update, every store of it included, is the ownership
  discipline (`GlobalExclusive`'s docstring), not stated here.
- **What "only reference" means.** `held` counts owning references, not
  borrowed aliases, and a `stale` slot is a physical pointer that owns
  nothing. So the conclusion is that the reference held is the only
  owning one and every edge to `p` in the heap is `stale`, not that no
  other pointer to `p` exists.
-/

@[expose] public section

namespace LeanObjectModel

section

variable {V : AllocView} {H H' : LeanHeap} {held own : Nat → Nat} {L : List InFlight}
  {D : List Nat} {p w : Nat}

/-! ## `Uniq.sole` -/

/-- `Uniq.sole` over the global count invariant: a unique object some
thread holds a reference to (`held` counts every thread's references, as
`ext` does in `RCSoundMT`), with every ledger entry about it a `stale`
edge, has no other owning reference: that reference is the only owning
one held (`held` does not count borrowed aliases), and each object's
edges to it are exactly its `stale` entries, slots whose transfers are
done, so every edge to it in the heap is `stale`. -/
theorem GlobalCount.uniq_sole (h : GlobalCount H held L D) (hu : Uniq H p) (hr : Ref held p)
    (hL : StaleOnly L p) :
    held p = 1 ∧ ∀ c oc, H c = some oc → oc.2.refs.count p = L.count (.stale c p) := by
  obtain ⟨o, ho, h1⟩ := hu
  have hE := h.exclusive (own := held) (fun _ => Nat.le_refl _) hr hL ho h1
  exact ⟨hE.2.2.1, hE.2.2.2.2.2⟩

/-- `Uniq.sole` over the global invariant (`GlobalCount.uniq_sole`). -/
theorem Uniq.sole_global (hG : GlobalInv V held L D) (hu : Uniq V.heap p) (hr : Ref held p)
    (hL : StaleOnly L p) :
    held p = 1 ∧ ∀ c oc, V.heap c = some oc → oc.2.refs.count p = L.count (.stale c p) :=
  hG.1.uniq_sole hu hr hL

/-- Every edge to a unique held object has a `stale` entry: an object
that refers to it has a `stale` entry to it in the ledger. -/
theorem GlobalCount.uniq_refs_stale (h : GlobalCount H held L D) (hu : Uniq H p)
    (hr : Ref held p) (hL : StaleOnly L p) {c : Nat} {oc : Obj} (hc : H c = some oc)
    (hm : p ∈ oc.2.refs) : InFlight.stale c p ∈ L := by
  have hpos := List.count_pos_iff.mpr hm
  rw [(h.uniq_sole hu hr hL).2 c oc hc] at hpos
  exact List.count_pos_iff.mp hpos

/-- The empty ledger: with nothing in flight, `Uniq.sole_global` is
`Uniq.sole`'s conclusion, nothing in the heap referring to `p`. -/
theorem Uniq.sole_global_nil (hG : GlobalInv V held [] D) (hu : Uniq V.heap p)
    (hr : Ref held p) : held p = 1 ∧ NoRefsTo V.heap p := by
  refine ⟨(hG.1.uniq_sole hu hr (StaleOnly.nil p)).1, fun c oc hc hm => ?_⟩
  have := hG.1.uniq_refs_stale hu hr (StaleOnly.nil p) hc hm
  cases this

/-! ## `exclusive_frame` -/

/-- An exclusive object is in the footprint of no other word whose
footprint holds no object with a `stale` entry to it: its only edges are
`stale` ones. (`GlobalExclusive.not_reachable` excludes every `stale`
source; this excludes only those whose entries are about `a`.) -/
theorem GlobalExclusive.not_footprint {a : Nat} (h : GlobalExclusive H held own L a) (hw : w ≠ a)
    (hst : ∀ b, InFlight.stale b a ∈ L → ¬ Footprint H w b) : ¬ Footprint H w a := by
  intro hf
  cases hf with
  | root e => exact hw e.1.symm
  | @edge b _ ob hb hob hm =>
    have hpos := List.count_pos_iff.mpr hm
    rw [h.2.2.2.2.2 b ob hob] at hpos
    exact hst b (List.count_pos_iff.mp hpos) hb

/-- `exclusive_frame` for an object exclusive in the global sense: a
write that keeps the shape of every object but `p` preserves every
representation fact at another word `w` none of whose footprint's
objects has a `stale` entry to `p`. -/
theorem GlobalExclusive.frame {α : Type} [LeanRepr α] [LeanRepr.Local α] {x : α}
    (h : GlobalExclusive H held own L p) (hw : w ≠ p)
    (hst : ∀ b, InFlight.stale b p ∈ L → ¬ Footprint H w b)
    (hH' : ∀ a, a ≠ p → SameShape H H' a) (hx : LeanRepr.boxed H x w) :
    LeanRepr.boxed H' x w :=
  LeanRepr.Local.frame (fun a ha => hH' a fun e => h.not_footprint hw hst (e ▸ ha)) hx

/-- `exclusive_frame` over the global count invariant: a write that
changes only the object at `p` (its count, payload or body) preserves
every representation fact at another word `w`, given `uniq p`, the
right to mutate `p` (the call holds it as an owned argument, among the
threads' references `held`), every ledger entry about `p` a `stale`
edge (`StaleOnly`, the `lean_is_exclusive` premise), and no object in
`w`'s footprint with a `stale` entry to `p`. Then the call's reference
is the only owning one, every edge to `p` is `stale`, and no fact at
`w` reads `p`. -/
theorem GlobalCount.exclusive_frame {α : Type} [LeanRepr α] [LeanRepr.Local α]
    {ownL : List Own} {args : List AbiVal} {x : α} (h : GlobalCount H held L D) (hu : Uniq H p)
    (hown : RightToMutate ownL args p) (hext : ∀ q, ownedRefs ownL args q ≤ held q)
    (hL : StaleOnly L p) (hw : w ≠ p) (hst : ∀ b, InFlight.stale b p ∈ L → ¬ Footprint H w b)
    (hH' : ∀ a, a ≠ p → SameShape H H' a) (hx : LeanRepr.boxed H x w) :
    LeanRepr.boxed H' x w := by
  obtain ⟨o, ho, h1⟩ := hu
  exact (h.exclusive hext hown hL ho h1).frame hw hst hH' hx

/-- `exclusive_frame` over the global invariant
(`GlobalCount.exclusive_frame`). -/
theorem exclusive_frame_global {α : Type} [LeanRepr α] [LeanRepr.Local α]
    {ownL : List Own} {args : List AbiVal} {x : α} (hG : GlobalInv V held L D)
    (hu : Uniq V.heap p) (hown : RightToMutate ownL args p)
    (hext : ∀ q, ownedRefs ownL args q ≤ held q) (hL : StaleOnly L p) (hw : w ≠ p)
    (hst : ∀ b, InFlight.stale b p ∈ L → ¬ Footprint V.heap w b)
    (hH' : ∀ a, a ≠ p → SameShape V.heap H' a) (hx : LeanRepr.boxed V.heap x w) :
    LeanRepr.boxed H' x w :=
  hG.1.exclusive_frame hu hown hext hL hw hst hH' hx

/-- `exclusive_frame_global` for a borrowed argument: under `BorrowKept`,
a word passed borrowed to the call is not the exclusive `p`
(`BorrowedArg.ne_of_uniq`), so its facts survive the write. -/
theorem exclusive_frame_global_borrowed {α : Type} [LeanRepr α] [LeanRepr.Local α]
    {ownL : List Own} {args : List AbiVal} {x : α} (hG : GlobalInv V held L D)
    (hu : Uniq V.heap p) (hown : RightToMutate ownL args p)
    (hext : ∀ q, ownedRefs ownL args q ≤ held q) (hL : StaleOnly L p)
    (hk : BorrowKept V.heap ownL args) (hb : BorrowedArg ownL args w)
    (hst : ∀ b, InFlight.stale b p ∈ L → ¬ Footprint V.heap w b)
    (hH' : ∀ a, a ≠ p → SameShape V.heap H' a) (hx : LeanRepr.boxed V.heap x w) :
    LeanRepr.boxed H' x w :=
  exclusive_frame_global hG hu hown hext hL (hb.ne_of_uniq hu hk hown) hst hH' hx

/-- The empty ledger: with nothing in flight, `exclusive_frame_global`
asks only `exclusive_frame`'s hypotheses, with `GlobalInv` for
`RCSound`. -/
theorem exclusive_frame_global_nil {α : Type} [LeanRepr α] [LeanRepr.Local α]
    {ownL : List Own} {args : List AbiVal} {x : α} (hG : GlobalInv V held [] D)
    (hu : Uniq V.heap p) (hown : RightToMutate ownL args p)
    (hext : ∀ q, ownedRefs ownL args q ≤ held q) (hw : w ≠ p)
    (hH' : ∀ a, a ≠ p → SameShape V.heap H' a) (hx : LeanRepr.boxed V.heap x w) :
    LeanRepr.boxed H' x w :=
  exclusive_frame_global hG hu hown hext (StaleOnly.nil p) hw (fun _ hb => by cases hb) hH' hx

end

end LeanObjectModel
