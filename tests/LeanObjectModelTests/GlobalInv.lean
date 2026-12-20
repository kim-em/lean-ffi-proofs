/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel

/-!
# The concurrent global invariant on small heaps

Non-vacuity of `GlobalCount`, with transfers in flight and a deletion in
progress, and runs of its step lemmas from such states back to
`RCSoundMT`. `globalCount_of_check` reduces `GlobalCount` of a finite
heap to a decidable check.
-/

namespace LeanObjectModelTests.GlobalInv

open LeanObjectModel

/-- References held by the threads, listed per address. -/
def heldOf (hl : List (Nat × Nat)) : Nat → Nat := fun a => (hl.lookup a).getD 0

theorem lookup_isSome_mem {β : Type} {l : List (Nat × β)} {a : Nat} (h : (l.lookup a).isSome) :
    a ∈ l.map (·.1) := by
  induction l with
  | nil => simp at h
  | cons p l ih =>
    obtain ⟨b, v⟩ := p
    simp only [List.lookup] at h
    by_cases hab : a = b
    · simp [hab]
    · have : (a == b) = false := by simpa using hab
      rw [this] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem mem_of_lookup {β : Type} {l : List (Nat × β)} {a : Nat} {v : β} (h : l.lookup a = some v) :
    (a, v) ∈ l := by
  induction l with
  | nil => simp at h
  | cons p l ih =>
    obtain ⟨b, w⟩ := p
    simp only [List.lookup] at h
    by_cases hab : a = b
    · subst hab; simp at h; simp [h]
    · have : (a == b) = false := by simpa using hab
      rw [this] at h
      exact List.mem_cons_of_mem _ (ih h)

/-- What `Unreferenced` asks of an address of a finite heap. -/
def UnrefCheck (l : List (Nat × Obj)) (hl : List (Nat × Nat)) (L : List InFlight) (a : Nat) : Prop :=
  heldOf hl a = 0 ∧ (∀ x ∈ L, x.target = a → x.src.isSome) ∧
    ∀ p ∈ l, p.2.2.refs.count a = L.count (.stale p.1 a)

/-- What `GlobalCount` asks of a finite heap, as a decidable check:
`Unreferenced` is checked at the addresses being deleted or mentioned
(by an edge or an entry) without an object; at every other address
without one it holds when no thread holds it. -/
def Check (l : List (Nat × Obj)) (hl : List (Nat × Nat)) (L : List InFlight) (D : List Nat) : Prop :=
  (l.map (·.1)).Nodup ∧ D.Nodup ∧
  (∀ p ∈ l, p.1 ∉ D → (rawCount p.2.1.rc).all fun (n : Nat) => decide ((n : Int) =
    edgesFrom (.ofList l) (l.map (·.1)) p.1 + heldOf hl p.1 + ledgerAt L p.1)) ∧
  (∀ a ∈ D, (LeanHeap.ofList l a).isSome) ∧
  (∀ a ∈ D ++ L.map InFlight.target ++ l.flatMap (fun p => p.2.2.refs),
    a ∈ D ∨ LeanHeap.ofList l a = none → UnrefCheck l hl L a) ∧
  (∀ q ∈ hl, q.2 ≠ 0 → (LeanHeap.ofList l q.1).isSome) ∧
  (∀ x ∈ L, ∀ src ∈ x.src.toList, L.count (.stale src x.target) ≤
    ((LeanHeap.ofList l src).map fun o => o.2.refs.count x.target).getD 0)

instance (l : List (Nat × Obj)) (hl : List (Nat × Nat)) (L : List InFlight) (D : List Nat) :
    Decidable (Check l hl L D) := by
  unfold Check UnrefCheck; exact inferInstance

theorem globalCount_of_check {l : List (Nat × Obj)} {hl : List (Nat × Nat)} {L : List InFlight}
    {D : List Nat} (h : Check l hl L D) : GlobalCount (.ofList l) (heldOf hl) L D := by
  obtain ⟨hnd, hD, hc, hdel, hU, hheld, hst⟩ := h
  refine ⟨l.map (·.1), ⟨hnd, fun a ha => lookup_isSome_mem ha⟩, fun a o n ha haD hn => ?_, hD,
    hdel, fun a ha => ?_, fun src a => ?_⟩
  · have := hc (a, o) (mem_of_lookup ha) haD
    simp only [hn, Option.all_some, decide_eq_true_eq] at this; exact this
  · by_cases hm : a ∈ D ++ L.map InFlight.target ++ l.flatMap (fun p => p.2.2.refs)
    · obtain ⟨h0, hs, hr⟩ := hU a hm ha
      exact ⟨h0, hs, fun c oc hc => hr (c, oc) (mem_of_lookup hc)⟩
    · simp only [List.mem_append, List.mem_map, List.mem_flatMap, not_or, not_exists,
        not_and] at hm
      obtain ⟨⟨haD, hat⟩, har⟩ := hm
      have hnone : LeanHeap.ofList l a = none := ha.resolve_left haD
      refine ⟨?_, fun x hx hxa => absurd hxa (hat x hx), fun c oc hc => ?_⟩
      · cases hq : hl.lookup a with
        | none => simp [heldOf, hq]
        | some v =>
          simp only [heldOf, hq, Option.getD_some]
          refine Classical.byContradiction fun hv => ?_
          have := hheld (a, v) (mem_of_lookup hq) hv
          rw [hnone] at this; cases this
      · rw [List.count_eq_zero_of_not_mem (har (c, oc) (mem_of_lookup hc)),
          List.count_eq_zero_of_not_mem fun hm => hat _ hm rfl]
  · by_cases hm : InFlight.stale src a ∈ L
    · exact hst _ hm src (by simp [InFlight.src])
    · rw [List.count_eq_zero_of_not_mem hm]; exact Nat.zero_le _

/-! ## A transfer in flight -/

/-- `lean_copy_expand_array` of a shared array `A` (at `0x200`, count 2,
both references held) paused after writing its element `c` (at `0x300`,
multi-threaded with count 1, the one reference from `A`) into the fresh
result `R` (at `0x100`), before the increment: `A` is not exclusive, so
the elements are copied with increments. -/
def l₁ : List (Nat × Obj) :=
  [(0x100, (⟨1, 0, 0, Layout.tagArray⟩, .array 1 [0x300])),
    (0x200, (⟨2, 0, 0, Layout.tagArray⟩, .array 1 [0x300])),
    (0x300, (⟨-1, 8, 0, 0⟩, .ctor [] []))]

def hl₁ : List (Nat × Nat) := [(0x100, 1), (0x200, 2)]

/-- The paused state satisfies the invariant, with an `incPending` entry. -/
theorem paused : GlobalCount (.ofList l₁) (heldOf hl₁) [.incPending 0x300] [] :=
  globalCount_of_check (by decide)

/-- Without the entry it does not: the count is behind the edges. -/
example : ¬ GlobalCount (.ofList l₁) (heldOf hl₁) [] [] := by
  rintro ⟨S, hS, hc, -⟩
  have := hc 0x300 _ 1 rfl (by simp) (by decide)
  rw [edgesFrom_support hS ⟨by decide, fun a ha => lookup_isSome_mem (l := l₁) ha⟩] at this
  revert this; decide

/-- Nor does `RCSoundMT`, which assumes no transfer in flight. -/
example : ¬ RCSoundMT (.ofList l₁) (heldOf hl₁) := by
  rintro ⟨S, hS, hb⟩
  have := hb 0x300 _ 1 rfl (by decide)
  rw [edgesFrom_support hS ⟨by decide, fun a ha => lookup_isSome_mem (l := l₁) ha⟩] at this
  revert this; decide

/-- Once the atomic add commits (`GlobalCount.commitInc`, `-1` to `-2`),
the ledger is empty and the counts are sound again. -/
example : RCSoundMT ((LeanHeap.ofList l₁).setRc 0x300 (-2)) (heldOf hl₁) := by
  have h : GlobalCount (.ofList l₁) (heldOf hl₁) ([] ++ List.replicate 1 (.incPending 0x300)) [] :=
    paused
  have hr : rawCount (-2) = some 2 := by decide
  exact (h.commitInc (o := (⟨-1, 8, 0, 0⟩, .ctor [] [])) rfl (m := 1) (by decide)
    (fun m' h' => by rw [hr] at h'; cases h'; rfl)).rcSoundMT_nil

/-- The exclusive path of the same copy: `A` (count 1, held once) has had
its element copied into `R` without a count (`GlobalCount.copyStale`);
then `lean_dealloc` frees `A` directly (`GlobalCount.freeDirect`), and
the counts are sound. -/
def l₁' : List (Nat × Obj) :=
  [(0x100, (⟨1, 0, 0, Layout.tagArray⟩, .array 1 [0x300])),
    (0x200, (⟨1, 0, 0, Layout.tagArray⟩, .array 1 [0x300])),
    (0x300, (⟨-1, 8, 0, 0⟩, .ctor [] []))]

theorem copied : GlobalCount (.ofList l₁') (heldOf [(0x100, 1), (0x200, 1)])
    [.stale 0x200 0x300] [] :=
  globalCount_of_check (by decide)

example : RCSoundMT ((LeanHeap.ofList l₁').erase 0x200)
    (fun c => heldOf [(0x100, 1), (0x200, 1)] c - if c = 0x200 then 1 else 0) := by
  have h := copied.freeDirect (p := 0x200) (op := (⟨1, 0, 0, Layout.tagArray⟩, .array 1 [0x300]))
    rfl (by decide) (by decide) (by decide) (fun c => by
      have hr : (ObjBody.array 1 [0x300]).refs = [0x300] := by decide
      show List.count (InFlight.stale 0x200 c) [.stale 0x200 0x300] =
        List.count c (ObjBody.array 1 [0x300]).refs
      rw [hr]
      by_cases hc : c = 0x300
      · subst hc; decide
      · simp [Ne.symm hc])
  have e : ([InFlight.stale 0x200 0x300].filter fun x => x.src ≠ some 0x200) = [] := by decide
  rw [e] at h
  exact h.rcSoundMT_nil

/-! ## A deletion in progress -/

/-- The object `P` (at `0x100`) is being deleted: its last reference is
gone and it is the worklist's sole node (`set_next(P, nullptr)` zeroes
`m_rc` and `m_cs_sz`). Its child `c` (at `0x300`,
single-threaded with count 2) is also referenced by `Q` (at `0x200`),
which a thread holds. -/
def l₂ : List (Nat × Obj) :=
  [(0x100, (⟨0, 0, 1, 0⟩, .ctor [0x300] [])), (0x200, (⟨1, 16, 1, 0⟩, .ctor [0x300] [])),
    (0x300, (⟨2, 8, 0, 0⟩, .ctor [] []))]

def hl₂ : List (Nat × Nat) := [(0x200, 1)]

theorem deleting : GlobalCount (.ofList l₂) (heldOf hl₂) [] [0x100] :=
  globalCount_of_check (by decide)

/-- An object a thread holds cannot be in deletion. -/
example : ¬ GlobalCount (.ofList l₂) (heldOf hl₂) [] [0x100, 0x200] := fun h => by
  have := h.held_deleting (a := 0x200) (by simp)
  revert this; decide

/-- Nor can one whose count is made up by a negative entry: Codex's
edgeless object, held once, with a `skippedInc` entry netting it to 0. -/
example : ¬ GlobalCount (.ofList [(0x100, (⟨1, 8, 0, 0⟩, .ctor [] []))]) (heldOf [(0x100, 1)])
    [.skippedInc 0x100] [0x100] := fun h => by
  have := h.held_deleting (a := 0x100) (by simp)
  revert this; decide

/-- `lean_del_core` drops `P`'s child, `c`'s decrement commits, and `P`
is freed: nothing is being deleted, the ledger is empty, and the counts
are sound. -/
example : RCSoundMT ((((LeanHeap.ofList l₂)).setRc 0x300 1).erase 0x100) (heldOf hl₂) := by
  -- the drop of the edge `P → c`: `stale`, with the decrement pending
  have h₁ := deleting.releaseEdge (p := 0x100) (c := 0x300)
    (op := (⟨0, 0, 1, 0⟩, .ctor [0x300] [])) rfl (by decide) (.decPending 0x300) rfl rfl rfl
  -- the decrement commits: 2 → 1
  have h₂ := h₁.commitDec (o := (⟨2, 8, 0, 0⟩, .ctor [] [])) (r := 1) (m := 1) rfl
    (by decide) (by decide)
  -- `P` is freed, its stale edge with it
  have h₃ := h₂.free (p := 0x100) (op := (⟨0, 0, 1, 0⟩, .ctor [0x300] [])) (by simp) rfl
    (fun c => by
      have hr : (ObjBody.ctor [0x300] []).refs = [0x300] := by decide
      show List.count (InFlight.stale 0x100 c) [.stale 0x100 0x300] =
        List.count c (ObjBody.ctor [0x300] []).refs
      rw [hr]
      by_cases hc : c = 0x300
      · subst hc; decide
      · simp [Ne.symm hc])
  have e₃ : ([InFlight.stale 0x100 0x300].filter fun x => x.src ≠ some 0x100) = [] := by decide
  have e₄ : [0x100].erase 0x100 = [] := rfl
  rw [e₃, e₄] at h₃
  exact h₃.rcSoundMT_nil

/-! ## A stale edge outliving its target -/

/-- Two threads delete parents `P₁` and `P₂` of a multi-threaded child.
The second has dropped the child to 0 and freed it, and `P₂`; the first
has dropped its edge (now `stale`) and not yet freed `P₁` (at `0x100`).
The child's address `0x300` has no object; the edge to it is discounted
by its `stale` entry. -/
theorem outlived : GlobalCount (.ofList [(0x100, (⟨0, 0, 1, 0⟩, .ctor [0x300] []))])
    (heldOf []) [.stale 0x100 0x300] [0x100] :=
  globalCount_of_check (by decide)

/-- The child's address is reused by a fresh allocation, the `stale`
edge still pointing to it (`GlobalCount.alloc`). -/
example : GlobalCount ((LeanHeap.ofList [(0x100, (⟨0, 0, 1, 0⟩, .ctor [0x300] []))]).set 0x300
    (⟨1, 8, 0, 0⟩, .ctor [] [])) (fun c => heldOf [] c + if c = 0x300 then 1 else 0)
    [.stale 0x100 0x300] [0x100] :=
  outlived.alloc rfl _ (by decide) (by decide)

/-- A live constructor a thread holds (at `0x100`), in
`lean_ctor_release`: it has dropped its multi-threaded child (at
`0x300`), which another thread's drop then freed, and not yet cleared
the slot, which still holds the edge (`stale`). -/
theorem releasing : GlobalCount (.ofList [(0x100, (⟨1, 16, 1, 0⟩, .ctor [0x300] []))])
    (heldOf [(0x100, 1)]) [.stale 0x100 0x300] [] :=
  globalCount_of_check (by decide)

/-- The slot is overwritten with `lean_box(0)` (`GlobalCount.unlinkStale`):
the edge and its entry go together, and the counts are sound. -/
example : RCSoundMT ((LeanHeap.ofList [(0x100, (⟨1, 16, 1, 0⟩, .ctor [0x300] []))]).set 0x100
    (⟨1, 16, 1, 0⟩, .ctor [1] [])) (heldOf [(0x100, 1)]) :=
  (releasing.unlinkStale (op := (⟨1, 16, 1, 0⟩, .ctor [0x300] [])) rfl (.ctor [1] []) fun c => by
    have h1 : (ObjBody.ctor [1] []).refs = [] := by decide
    have h2 : (ObjBody.ctor [0x300] []).refs = [0x300] := by decide
    show List.count c (ObjBody.ctor [1] []).refs + _ =
      List.count c (ObjBody.ctor [0x300] []).refs
    rw [h1, h2]
    by_cases hc : c = 0x300
    · subst hc; decide
    · simp [hc, Ne.symm hc]).rcSoundMT_nil

/-! ## A drop skipped at a sticky count -/

/-- A multi-threaded object at `LEAN_RC_STICKY_DROP`, in the sticky-drop
band, after a drop that wrote nothing: the count is one ahead of the
references the threads hold, a `skippedDrop` entry. -/
def l₃ : List (Nat × Obj) := [(0x100, (⟨Layout.rcStickyDrop, 8, 0, 0⟩, .ctor [] []))]

example : GlobalCount (.ofList l₃) (heldOf [(0x100, Int.toNat (-Layout.rcStickyDrop) - 1)])
    [.skippedDrop 0x100] [] :=
  globalCount_of_check (by decide)

end LeanObjectModelTests.GlobalInv
