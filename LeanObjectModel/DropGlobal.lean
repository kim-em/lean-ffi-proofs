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
whole-heap bound that assumes no reference is in flight between threads
on the objects it bounds; it fails while another thread is paused
mid-transfer (`tests/LeanObjectModelTests/GlobalInv.lean`). Here the
domain is restated over `GlobalInv`, whose signed ledger records such
transfers:

- `DropPreGlobal held own L D a V`: the global invariant holds with the
  threads' references `held`, the ledger `L` and the objects `D` being
  deleted; the dropping thread's references `own` are among `held`, one
  of them to `a`; no ledger entry stands in the way of the deletion the
  drop can make (`DropLedgerOK`: every entry about an object it can free
  is a `stale` edge, and none discounts an edge of such an object); and
  `DropPre`'s storage conditions on what the drop can free.
- Under it, a drop (`DecRef`, `DecRefCold` in its domain), as one step,
  keeps the global invariant, the dropped reference gone and each drop
  skipped at a sticky or frozen count a `skippedDrop` entry
  (`DropPreGlobal.decRef`); it frees only objects whose global count it
  takes to zero: no other thread holds one, every edge to one from a
  survivor is a `stale` one, and after the drop it is `Unreferenced`
  with its references, held, from the heap and in the ledger, summing to
  zero (`DropPreGlobal.decRef_freed`, `DropPreGlobal.freed`); and a value
  some thread still holds whose graph has no `stale` source is read from
  the bytes after the drop as before, from a consistent view
  (`DropPreGlobal.valueAt`).
- The old domain is the special case: with nothing being deleted and an
  empty ledger (or one that lowers no tracked count), `DropPreGlobal`
  gives `DropPre` (`DropPreGlobal.toDropPre_nil`,
  `DropPreGlobal.toDropPre`), so every fact proved under `DropPre`
  applies; and every `DropPre` state of a consistent view, with no
  reference held to an address without an object, is a `DropPreGlobal`
  state whose ledger holds only `ghost` entries (the slack `RCSoundMT`
  allows) and `skippedInc` entries (on sticky counts, which `RCSoundMT`
  does not read), none about an object the drop can free
  (`DropPre.toDropPreGlobal`).

`DropLedgerOK` quantifies over the deletions the contract admits;
`DropLedgerOK.of_reachable` gives it from the objects with a tracked
count reachable from the root, and `DropLedgerOK.nil` for an empty
ledger. It is a premise on the other threads (the ownership discipline
of `GlobalInv.lean`): an acquisition pending or skipped on an object
the drop frees, or a `stale` edge of a freed object, is not a state the
runtime reaches when the dropping thread holds the last counted
reference, and `GlobalCount` alone does not exclude it.

The drop is one step, as `GlobalInv.decRef` takes it: the sequential
contract `DropBy`, uninterrupted. Its atomic steps are
`GlobalInv.lean`'s (`release`, `commitDec`, `commitDec_final`,
`releaseEdge`, `free`), whose commits need the headroom bound
(`Headroom.lean`); the whole-step statement needs no headroom, since
`DropBy` fixes the outcome of each check.

`AllocView.WF` is not a consequence: the global invariant lets a
`stale` edge outlive its target, so after a deletion the heap need not
be closed. The value statement assumes a consistent view before the
drop, and reads the value through the heap before it.
-/

@[expose] public section

namespace LeanObjectModel

/-! ## The domain -/

/-- No ledger entry stands in the way of a deletion the drop of `a` can
make: every entry about an object it frees is a `stale` edge, and no
entry discounts an edge of an object it frees. -/
def DropLedgerOK (L : List InFlight) (H : LeanHeap) (a : Nat) : Prop :=
  ∀ F H', Deletion H a F H' → ∀ x ∈ L, (x.target ∈ F → x.src.isSome) ∧ ∀ c ∈ F, x.src ≠ some c

/-- The domain of a drop of the reference to `a` over the global
invariant (`DropPre` with `GlobalInv` for `RCSoundMT`): the invariant
holds with the threads' references `held`, the ledger `L` and the
objects `D` being deleted; the dropping thread's references `own` are
among `held` (its portion: borrowed references are in neither), one of
them to `a`; no entry of the ledger stands in the way of the deletion
(`DropLedgerOK`); and, as in `DropPre`, every object the drop can free,
an object reachable from `a` with a tracked count, is allocator-backed
with its allocation size, at a packable address, and not a task. -/
def DropPreGlobal (held own : Nat → Nat) (L : List InFlight) (D : List Nat) (a : Nat)
    (V : AllocView) : Prop :=
  GlobalInv V held L D ∧ (∀ q, own q ≤ held q) ∧ 1 ≤ own a ∧ DropLedgerOK L V.heap a ∧
  ∀ c, Reachable V.heap (· = a) c → ∀ o, V.heap c = some o → (rcKind o.1.rc).logical.isSome →
    AllocBacked V c o ∧ Packable c ∧ ∀ size fs, o.2 ≠ .sealed .task size fs

/-! ## The ledger condition -/

/-- An empty ledger stands in the way of nothing. -/
theorem DropLedgerOK.nil (H : LeanHeap) (a : Nat) : DropLedgerOK [] H a :=
  fun _ _ _ _ hx => by cases hx

/-- `DropLedgerOK` from the objects the drop can free: no entry other
than a `stale` one is about an object with a tracked count reachable
from `a`, and no entry discounts an edge of one. -/
theorem DropLedgerOK.of_reachable {L : List InFlight} {H : LeanHeap} {a : Nat}
    (h : ∀ x ∈ L, ∀ c o, Reachable H (· = a) c → H c = some o → (rcKind o.1.rc).logical.isSome →
      (x.target = c → x.src.isSome) ∧ x.src ≠ some c) :
    DropLedgerOK L H a := by
  intro F H' hD x hx
  refine ⟨fun ht => ?_, fun c hc => ?_⟩
  · obtain ⟨o, n, ho, hn, -⟩ := hD.count_le ht
    exact (h x hx _ o (hD.reachable ht) ho (by simp [hn])).1 rfl
  · obtain ⟨o, n, ho, hn, -⟩ := hD.count_le hc
    exact (h x hx c o (hD.reachable hc) ho (by simp [hn])).2

/-! ## Accessors -/

section Accessors

variable {held own : Nat → Nat} {L : List InFlight} {D : List Nat} {a : Nat} {V : AllocView}

theorem DropPreGlobal.held_pos (h : DropPreGlobal held own L D a V) : 1 ≤ held a :=
  Nat.le_trans h.2.2.1 (h.2.1 a)

/-- The dropped reference is to an allocated object not being deleted. -/
theorem DropPreGlobal.live (h : DropPreGlobal held own L D a V) : a ∉ D ∧ ∃ o, V.heap a = some o :=
  h.1.1.held_live h.held_pos

end Accessors

/-! ## The old domain as a special case -/

section Special

variable {held own : Nat → Nat} {L : List InFlight} {a : Nat} {V : AllocView}

/-- With nothing being deleted and no entry lowering a tracked count,
the domain over the global invariant is within `DropPre`, with the
threads' references as `ext`: every fact proved under `DropPre` applies. -/
theorem DropPreGlobal.toDropPre (h : DropPreGlobal held own L [] a V)
    (hL : ∀ c o n, V.heap c = some o → (rcKind o.1.rc).logical = some n → 0 ≤ ledgerAt L c) :
    DropPre held own a V := by
  obtain ⟨-, o, ho⟩ := h.live
  exact ⟨⟨h.1.1.rcSoundMT hL, h.2.1, h.2.2.1⟩, by simp [LeanHeap.Live, ho], h.2.2.2.2⟩

/-- The empty ledger: `DropPreGlobal` with nothing in flight and nothing
being deleted is within `DropPre`. -/
theorem DropPreGlobal.toDropPre_nil (h : DropPreGlobal held own [] [] a V) :
    DropPre held own a V :=
  h.toDropPre fun _ _ _ _ _ => Int.le_refl _

/-- Conversely, a `DropPre` state of a consistent view in which no
reference is held to an address without an object is a `DropPreGlobal`
state with nothing being deleted, whose ledger has only `ghost` entries
(the slack `RCSoundMT` allows a count above its references) and
`skippedInc` entries (a sticky count below its references, which
`RCSoundMT` does not read), none about an object the drop can free.
Existing users of `DropPre` lose nothing: they meet the new domain. -/
theorem DropPre.toDropPreGlobal {ext : Nat → Nat} {rd : ByteReader} (hV : V.WF rd)
    (h : DropPre ext own a V) (hdead : ∀ c, V.heap c = none → ext c = 0) :
    ∃ L, (∀ x ∈ L, (∃ c, x = .ghost c) ∨ ∃ c, x = .skippedInc c) ∧
      (∀ F H', Deletion V.heap a F H' → ∀ x ∈ L, x.target ∉ F) ∧
      DropPreGlobal ext own L [] a V := by
  obtain ⟨⟨hS₀, hown, ha⟩, -, hreach⟩ := h
  obtain ⟨S, hS, hc⟩ := hS₀
  let H := V.heap
  let e : Nat → Nat := fun c => edgesFrom H S c + ext c
  let f : Nat → List InFlight := fun c => match H c with
    | some o => match rawCount o.1.rc with
      | some n => if e c ≤ n then List.replicate (n - e c) (.ghost c)
          else List.replicate (e c - n) (.skippedInc c)
      | none => []
    | none => []
  have hf : ∀ d, ∀ x ∈ f d, x.target = d ∧ ((∃ c, x = .ghost c) ∨ ∃ c, x = .skippedInc c) :=
    fun d x hx => by
      simp only [f] at hx
      split at hx
      · split at hx
        · split at hx
          · rw [List.eq_of_mem_replicate hx]; exact ⟨rfl, .inl ⟨d, rfl⟩⟩
          · rw [List.eq_of_mem_replicate hx]; exact ⟨rfl, .inr ⟨d, rfl⟩⟩
        · cases hx
      · cases hx
  have hfn : ∀ d, H d = none → f d = [] := fun d hd => by simp only [f, hd]
  let L := S.flatMap f
  have hLx : ∀ x ∈ L, ∃ d, x ∈ f d := fun x hx => by
    obtain ⟨d, -, hx⟩ := List.mem_flatMap.mp hx; exact ⟨d, hx⟩
  have hLt : ∀ x ∈ L, (H x.target).isSome := fun x hx => by
    obtain ⟨d, hx⟩ := hLx x hx
    rw [(hf d x hx).1]
    cases hd : H d with
    | none => rw [hfn d hd] at hx; cases hx
    | some _ => rfl
  have hLs : ∀ src c, L.count (.stale src c) = 0 := fun src c =>
    List.count_eq_zero_of_not_mem fun hm => by
      obtain ⟨d, hx⟩ := hLx _ hm
      rcases (hf d _ hx).2 with ⟨_, h1⟩ | ⟨_, h1⟩ <;> cases h1
  have hledger : ∀ c, ledgerAt L c = if c ∈ S then ledgerAt (f c) c else 0 :=
    ledgerAt_flatMap hS.1 fun d x hx => (hf d x hx).1
  -- an object the drop can free has no entry
  have hfree : ∀ F H', Deletion H a F H' → ∀ c ∈ F, f c = [] := fun F H' hD c hcF => by
    have hRS : RCSoundMT V.heap ext := ⟨S, hS, hc⟩
    have hB : RCBalanced V.heap H' (single a) (fun _ => 0) :=
      Deletion.rcBalanced hV.1 hRS (Nat.le_trans ha (hown a)) hD
    obtain ⟨S₀, S₀', hS₀, -, -, hfr, -⟩ := hB
    obtain ⟨o, ho⟩ := hD.mem_live hcF
    obtain ⟨-, hlog, -⟩ := hfr c o ho (hD.freed c hcF)
    rw [edgesFrom_support hS₀ hS] at hlog
    have hle := hc c o _ ho hlog
    have hsa : single a c ≤ ext c := by
      by_cases hca : c = a
      · subst hca; simp only [single_self]; exact Nat.le_trans ha (hown c)
      · rw [single_ne hca]; exact Nat.zero_le _
    have hraw := rawCount_of_logical hlog
    simp only [f, ho, hraw]
    have he : e c = edgesFrom V.heap S c + ext c := rfl
    have hext : ext c = single a c := by omega
    simp only [he, hext, Nat.le_refl, ↓reduceIte, Nat.sub_self, List.replicate_zero]
  have hnotF : ∀ F H', Deletion H a F H' → ∀ x ∈ L, x.target ∉ F := fun F H' hD x hx ht => by
    obtain ⟨d, hxd⟩ := hLx x hx
    rw [(hf d x hxd).1] at ht
    rw [hfree F H' hD d ht] at hxd; cases hxd
  refine ⟨L, fun x hx => by obtain ⟨d, hx⟩ := hLx x hx; exact (hf d x hx).2, hnotF,
    ⟨⟨S, hS, fun c o n ho _ hn => ?_, List.nodup_nil, (fun _ h => by cases h),
      fun c hcn => ?_, (fun src c => by rw [hLs]; exact Nat.zero_le _)⟩, (fun _ h => by cases h)⟩,
    hown, ha, fun F H' hD x hx => ⟨fun ht => absurd ht (hnotF F H' hD x hx), fun c _ hs => ?_⟩,
    hreach⟩
  · -- the count, corrected by its entries
    have hcS : c ∈ S := hS.2 c (by simp [ho])
    rw [hledger]; simp only [hcS, ↓reduceIte]
    simp only [f, H, ho, hn]
    split
    · rw [ledgerAt_replicate]; simp only [InFlight.target, InFlight.weight, ite_true]
      simp only [e, H] at *; push_cast; omega
    · rw [ledgerAt_replicate]; simp only [InFlight.target, InFlight.weight, ite_true]
      simp only [e, H] at *; push_cast; omega
  · -- an address without an object is unreferenced
    have hnone : H c = none := hcn.resolve_left (by simp)
    refine ⟨hdead c hnone, fun x hx ht => ?_, fun b ob hb => ?_⟩
    · have := hLt x hx; rw [ht, hnone] at this; cases this
    · rw [hLs, List.count_eq_zero]
      intro hm
      have := hV.1.2.1 b ob hb c hm
      simp [LeanHeap.Live, H, hnone] at this
  · -- no entry is `stale`
    obtain ⟨d, hxd⟩ := hLx x hx
    rcases (hf d x hxd).2 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [InFlight.src] at hs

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
theorem DropPreGlobal.freed (h : DropPreGlobal held own L D a V) {F : List Nat} {H' : LeanHeap}
    (hD : Deletion V.heap a F H') {c : Nat} (hc : c ∈ F) :
    held c = single a c ∧
    (∀ x ∈ L, x.target = c → ∃ b, b ∉ F ∧ (V.heap b).isSome ∧ x = .stale b c) ∧
    (∀ b ob, V.heap b = some ob → b ∉ F → ob.2.refs.count c = L.count (.stale b c)) ∧
    ∃ o n, V.heap c = some o ∧ (rcKind o.1.rc).logical = some n ∧
      n ≤ edgesFrom V.heap F c + single a c := by
  have hLF := h.2.2.2.1 F H' hD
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
  threads' and from the dropping thread's, and each drop skipped at a
  sticky or frozen count a `skippedDrop` entry;
- every object it frees was held by no thread but through the dropped
  reference, every surviving object's edges to it are `stale` entries,
  and after the drop its global count (its references from the heap,
  held, and its ledger entries) is zero. -/
theorem DropPreGlobal.decRef (h : DropPreGlobal held own L D a V)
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
  obtain ⟨L₂, hL₂, hG⟩ := h.1.decRef h.held_pos h.2.2.2.1 hd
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
theorem DropPreGlobal.decRefCold (h : DropPreGlobal held own L D a V)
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
theorem DropPreGlobal.reach_survives (h : DropPreGlobal held own L D a V) {F : List Nat}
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
    (h : DropPreGlobal held own L D a V) (hd : DecRef a V rd (.ok (V', rd'))) {x : α} {p : Nat}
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

end Values

end LeanObjectModel
