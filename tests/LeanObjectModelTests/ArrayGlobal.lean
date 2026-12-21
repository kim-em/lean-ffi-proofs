/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.GlobalInv

/-!
# The array copy's and `lean_ensure_exclusive_array`'s domains over the global invariant

Non-vacuity of `CopyArrayPreGlobal` and `ArrayEnsureExclusivePreGlobal`,
on one heap: the invocation holds a multi-threaded `Array` `A` (count 1,
the copy's shared path) and a single-threaded exclusive `Array` `B` (the
exclusive path), each with one element; another thread is paused
mid-copy (`lean_copy_expand_array` between writing `c` into its fresh
result and incrementing it, `GlobalInv`'s tests' `paused` state), so
`c`'s count is behind its references. `RCSoundMT` fails, so the old
domains (`CopyExpandArrayPre`, `ArrayEnsureExclusivePre`) reject the
state; the new ones accept it, and `B` is exclusive in the global sense.

The whole-step facts (`CopyArrayPreGlobal.copy`,
`ArrayEnsureExclusivePreGlobal.facts`) apply to this state: should
either call return, the invariant holds after it with the paused
thread's transfer still in the ledger, and the result is exclusive.
(No run of the calls is built here: the outcome is a hypothesis.)
The step lemmas' hypotheses hold there too: the invocation's own copy of
`A` writing its element before incrementing it (`GlobalCount.publishFresh`,
a second `incPending` entry beside the paused thread's), the increment
settling it (`GlobalCount.commitEach`), and the exclusive path's move of
`B`'s element (`GlobalCount.moveFresh`).
-/

namespace LeanObjectModelTests.ArrayGlobal

open LeanObjectModel LeanObjectModelTests.GlobalInv

/-- A one-element array at the count `rc`. -/
def arr (rc : Int) (e : Nat) : Obj := (⟨rc, 0, 0, Layout.tagArray⟩, .array 1 [e])

/-- A constructor with no fields at the count `rc`. -/
def leaf (rc : Int) : Obj := (⟨rc, 8, 0, 0⟩, .ctor [] [])

/-- `A` (`0x500`) multi-threaded at `-1` with its element `0x800`, `B`
(`0x700`) single-threaded at 1 with its element `0x900`; the paused
copy's fresh result (`0x100`), shared source (`0x200`) and element `c`
(`0x300`), `c` at `-1`: its edges from the source and from the fresh
result, whose increment is pending. -/
def l : List (Nat × Obj) :=
  [(0x500, arr (-1) 0x800), (0x700, arr 1 0x900), (0x800, leaf (-1)), (0x900, leaf 1),
    (0x100, (⟨1, 0, 0, Layout.tagArray⟩, .array 1 [0x300])),
    (0x200, (⟨2, 0, 0, Layout.tagArray⟩, .array 1 [0x300])),
    (0x300, leaf (-1))]

/-- The invocation holds `A` and `B`; the copying thread holds its fresh
result and the source array twice. -/
def hl : List (Nat × Nat) := [(0x500, 1), (0x700, 1), (0x100, 1), (0x200, 2)]

/-- The invocation's references (those it may end). -/
def own : Nat → Nat := heldOf [(0x500, 1), (0x700, 1)]

/-- The transfer in flight: the paused copy's element increment. -/
def L : List InFlight := [.incPending 0x300]

/-- The view: every object has its block, the paused copy's fresh
result (allocated before its element is written) included. -/
def V : AllocView := ⟨.ofList l, [], [(0x500, 32), (0x700, 32), (0x800, 8), (0x900, 8),
  (0x100, 32), (0x200, 32), (0x300, 8)]⟩

theorem heap_A : V.heap 0x500 = some (arr (-1) 0x800) := rfl

theorem heap_B : V.heap 0x700 = some (arr 1 0x900) := rfl

theorem heap_e : V.heap 0x800 = some (leaf (-1)) := rfl

theorem heap_f : V.heap 0x900 = some (leaf 1) := rfl

theorem inv : GlobalInv V (heldOf hl) L [] :=
  ⟨globalCount_of_check (by decide), fun _ h => by cases h⟩

/-- `RCSoundMT` fails: the copied element's count is behind its edges. -/
theorem not_rcSoundMT : ¬ RCSoundMT V.heap (heldOf hl) := by
  rintro ⟨S, hS, hb⟩
  have := hb 0x300 _ 1 rfl (by decide)
  rw [edgesFrom_support hS ⟨by decide, fun a ha => lookup_isSome_mem (l := l) ha⟩] at this
  revert this; decide

theorem own_le (q : Nat) : own q ≤ heldOf hl q := by
  simp only [own, heldOf, hl, List.lookup]
  by_cases h1 : q = 0x500
  · subst h1; decide
  · by_cases h2 : q = 0x700
    · subst h2; decide
    · simp [beq_false_of_ne h1, beq_false_of_ne h2]

theorem noSrc (a : Nat) : ∀ x ∈ L, x.src ≠ some a := by simp [L, InFlight.src]

theorem staleOnly {a : Nat} (ha : a ≠ 0x300) : StaleOnly L a := fun x hx hxa => by
  simp only [L, List.mem_singleton] at hx; subst hx
  exact absurd hxa.symm (by simpa [InFlight.target] using ha)

/-- Some bytes encode the heap, and the view's blocks are its objects'. -/
theorem wf : ∃ rd, V.WF rd := by
  obtain ⟨rd, h⟩ := (encodes_ofList_exists (l := l) (by decide)).mpr (by decide)
  refine ⟨rd, h, List.nodup_nil, by simp [V], by decide, fun b hb => ?_⟩
  have key : ∀ b ∈ V.blocks, ((LeanHeap.ofList l b.1).any fun o => decide (o.extent ≤ b.2)) ∧
      (∀ p ∈ l, p.1 ≠ b.1 → b.1 + b.2 ≤ p.1 ∨ p.1 + p.2.extent ≤ b.1) ∧ ObjAddrOK b.1 b.2 := by
    decide
  obtain ⟨k1, k2, k3⟩ := key b hb
  unfold AllocView.BlockOK
  refine ⟨?_, fun c oc hc hne => k2 (c, oc) (mem_of_lookup hc) hne, fun q hq => ?_, k3⟩
  · cases hH : LeanHeap.ofList l b.1 with
    | none => rw [hH] at k1; cases k1
    | some o => rw [hH] at k1; exact ⟨o, hH, by simpa using k1⟩
  · simp [V] at hq

/-- The objects of `l` are aligned and pairwise disjoint. -/
theorem layout : ∀ p ∈ l, ObjAddrOK p.1 p.2.extent ∧
    ∀ q ∈ l, p.1 ≠ q.1 → p.1 + p.2.extent ≤ q.1 ∨ q.1 + q.2.extent ≤ p.1 := by
  decide

/-- What a drop of `A` or `B` reaches: the array and its element. -/
theorem reach {p q : Nat} (hp : p = 0x500 ∧ q = 0x800 ∨ p = 0x700 ∧ q = 0x900) {c : Nat}
    (h : Reachable V.heap (· = p) c) : c = p ∨ c = q := by
  induction h with
  | root h => exact .inl h
  | edge _ ho hb ih =>
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases ih with rfl | rfl <;>
      (first | rw [heap_A] at ho | rw [heap_B] at ho | rw [heap_e] at ho | rw [heap_f] at ho) <;>
      cases ho <;> simp_all [arr, leaf, ObjBody.refs, ObjBody.fields, IsScalar]

/-- The drop that ends the copy of `A` or `B` is in its domain over the
global invariant, from bytes encoding the heap. -/
theorem dropPre {rd : ByteReader} (hV : V.WF rd) {p q : Nat}
    (hp : p = 0x500 ∧ q = 0x800 ∨ p = 0x700 ∧ q = 0x900) :
    DropPreGlobal (heldOf hl) own L [] p V rd := by
  refine ⟨inv, own_le, by rcases hp with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide, fun x hx c hc => ?_,
    fun c o _ ho => ?_, fun c o _ ho => hV.1.objAt ho, fun c o _ ho => (hV.1.objAt ho).rcBytes,
    fun c n _ hb => hV.2.2.2.2 _ hb, fun c n _ hb => hV.soleBlock hb, fun c hc o ho _ => ?_⟩
  · simp only [L, List.mem_singleton] at hx; subst hx
    refine ⟨fun ht => ?_, by simp [InFlight.src]⟩
    simp only [InFlight.target] at ht; subst ht
    rcases reach hp hc.reachable with h | h <;> rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      revert h <;> decide
  · obtain ⟨k1, k2⟩ := layout (c, o) (mem_of_lookup ho)
    exact ⟨k1, fun d od _ hod hne => k2 (d, od) (mem_of_lookup hod) hne⟩
  · have hr := reach hp hc
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hr with rfl | rfl
    · rw [heap_A] at ho; cases ho
      exact ⟨show (0x500, 32) ∈ V.blocks by simp [V], by unfold Packable; decide,
        fun _ _ => by simp [arr]⟩
    · rw [heap_e] at ho; cases ho
      exact ⟨show ∃ n, (0x800, n) ∈ V.blocks from ⟨8, by simp [V]⟩, by unfold Packable; decide,
        fun _ _ => by simp [leaf]⟩
    · rw [heap_B] at ho; cases ho
      exact ⟨show (0x700, 32) ∈ V.blocks by simp [V], by unfold Packable; decide,
        fun _ _ => by simp [arr]⟩
    · rw [heap_f] at ho; cases ho
      exact ⟨show ∃ n, (0x900, n) ∈ V.blocks from ⟨8, by simp [V]⟩, by unfold Packable; decide,
        fun _ _ => by simp [leaf]⟩

/-- The copy of `A` (shared) and of `B` (exclusive) are in the copy's
domain over the global invariant: `A` with the drop's domain after the
increments, `B` with its own block. -/
theorem copyPre {rd : ByteReader} (hV : V.WF rd) {p q : Nat}
    (hp : p = 0x500 ∧ q = 0x800 ∨ p = 0x700 ∧ q = 0x900) :
    CopyArrayPreGlobal (heldOf hl) own L [] p false V rd := by
  have hd := (dropPre hV hp).at_incEach (fun _ _ hc => Obj.rcRange (hV.1.objAt hc).2.1)
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨inv, own_le, by decide, _, _, _, heap_A, hV.1.objAt heap_A, by decide, noSrc _,
      fun h => absurd h (by decide), fun _ => ⟨fun c hc => ⟨by simp, ?_⟩, hd _⟩⟩
    simp [ObjBody.refs, ObjBody.fields, IsScalar] at hc; subst hc; exact ⟨_, rfl, by unfold RcRange; decide, fun d od hd hne =>
      (layout (0x800, leaf (-1)) (by decide)).2 (d, od) (mem_of_lookup hd) (Ne.symm hne)⟩
  · have hb : (0x700, 32) ∈ V.blocks := by simp [V]
    exact ⟨inv, own_le, by decide, _, _, _, heap_B, hV.1.objAt heap_B, by decide, noSrc _,
      fun _ => ⟨staleOnly (by decide), hb, hV.2.2.2.2 _ hb, hV.soleBlock hb⟩,
      fun h => absurd rfl h⟩

/-! ## The copy -/

/-- The copies of `A` and `B` are outside `CopyExpandArrayPre`, -/
example : ¬ CopyExpandArrayPre (heldOf hl) own 0x500 false V ∧
    ¬ CopyExpandArrayPre (heldOf hl) own 0x700 false V :=
  ⟨fun h => not_rcSoundMT h.2.1.1, fun h => not_rcSoundMT h.2.1.1⟩

/-- and inside its restatement over the global invariant, where `B`, on
the exclusive path, is exclusive in the global sense, nothing in the
ledger from it. -/
example : ∃ rd, CopyArrayPreGlobal (heldOf hl) own L [] 0x500 false V rd ∧
    CopyArrayPreGlobal (heldOf hl) own L [] 0x700 false V rd ∧
    GlobalExclusive V.heap (heldOf hl) own L 0x700 := by
  obtain ⟨rd, hV⟩ := wf
  have hB := copyPre hV (.inr ⟨rfl, rfl⟩)
  exact ⟨rd, copyPre hV (.inl ⟨rfl, rfl⟩), hB, (hB.exclusive heap_B rfl).1⟩

/-- The whole-step fact applies to this state: should the copy of `A`
(shared) or `B` (exclusive) return, the invariant holds after it, the
paused thread's transfer still in the ledger, and the result is
exclusive. -/
example {rd rd' : ByteReader} {E : RuntimeEnv} {r : Nat} {V' : AllocView} (hV : V.WF rd)
    {p q : Nat} (hp : p = 0x500 ∧ q = 0x800 ∨ p = 0x700 ∧ q = 0x900)
    (hc : CopyExpandArray E p false V rd (.ok (r, V', rd'))) :
    ∃ L₂, GlobalInv V' (fun c => heldOf hl c + single r c - single p c) (L ++ L₂) [] ∧
      GlobalExclusive V'.heap (fun c => heldOf hl c + single r c - single p c)
        (fun c => own c + single r c - single p c) (L ++ L₂) r := by
  obtain ⟨-, -, -, -, -, -, L₂, -, -, hG, -, -, hx⟩ := (copyPre hV hp).copy
    (fun _ _ hc => Obj.extent_ge (hV.1.objAt hc).2.1) (fun _ _ hc => Obj.rcRange (hV.1.objAt hc).2.1)
    (fun _ _ _ => hV.1.2.1.reachClosed p) hc
  exact ⟨L₂, hG, hx⟩

/-! ## `lean_ensure_exclusive_array` -/

/-- `lean_ensure_exclusive_array` of `A` (the copy path) and of `B` (`B`
returned as is) are outside `ArrayEnsureExclusivePre`, -/
example : ¬ ArrayEnsureExclusivePre (heldOf hl) own 0x500 V ∧
    ¬ ArrayEnsureExclusivePre (heldOf hl) own 0x700 V :=
  ⟨fun h => not_rcSoundMT h.1.1, fun h => not_rcSoundMT h.1.1⟩

theorem ensurePre {rd : ByteReader} (hV : V.WF rd) :
    ArrayEnsureExclusivePreGlobal (heldOf hl) own L [] 0x500 V rd ∧
      ArrayEnsureExclusivePreGlobal (heldOf hl) own L [] 0x700 V rd :=
  ⟨⟨inv, own_le, by decide, _, _, _, heap_A,
    fun h => absurd h (by decide), fun _ => copyPre hV (.inl ⟨rfl, rfl⟩)⟩,
   ⟨inv, own_le, by decide, _, _, _, heap_B,
      fun _ => ⟨staleOnly (by decide), by decide, (hV.1.objAt heap_B).rcBytes⟩,
      fun h => absurd rfl h⟩⟩

/-- and inside its restatement over the global invariant. -/
example : ∃ rd, ArrayEnsureExclusivePreGlobal (heldOf hl) own L [] 0x500 V rd ∧
    ArrayEnsureExclusivePreGlobal (heldOf hl) own L [] 0x700 V rd ∧
    GlobalExclusive V.heap (heldOf hl) own L 0x700 := by
  obtain ⟨rd, hV⟩ := wf
  exact ⟨rd, (ensurePre hV).1, (ensurePre hV).2, (ensurePre hV).2.exclusive heap_B rfl⟩

/-- The whole-step fact applies: should `lean_ensure_exclusive_array`
of `A` (copied) or `B` (returned as is) return, the invariant holds
after it, the paused transfer still in the ledger, and the result is
exclusive. -/
example {rd rd' : ByteReader} {E : RuntimeEnv} {p r : Nat} {V' : AllocView} (hV : V.WF rd)
    (hp : p = 0x500 ∨ p = 0x700) (he : ArrayEnsureExclusive E p V rd (.ok (r, V', rd'))) :
    ∃ L₂, GlobalInv V' (fun c => heldOf hl c + single r c - single p c) (L ++ L₂) [] ∧
      GlobalExclusive V'.heap (fun c => heldOf hl c + single r c - single p c)
        (fun c => own c + single r c - single p c) (L ++ L₂) r := by
  have h : ArrayEnsureExclusivePreGlobal (heldOf hl) own L [] p V rd := by
    rcases hp with rfl | rfl
    · exact (ensurePre hV).1
    · exact (ensurePre hV).2
  obtain ⟨L₂, -, hG, -, hx, -⟩ := h.facts
    (fun _ _ hc => Obj.extent_ge (hV.1.objAt hc).2.1) (fun _ _ hc => Obj.rcRange (hV.1.objAt hc).2.1)
    (fun _ _ _ => hV.1.2.1.reachClosed p) he
  exact ⟨L₂, hG, hx⟩

/-! ## The steps, with the other thread paused -/

/-- The invocation's copy of `A` into a fresh `0xA00` writes `A`'s element
before incrementing it: a second "edge written, awaiting increment"
entry, beside the paused thread's; the increment settles it, the paused
thread's still in the ledger. -/
example : GlobalCount (V.heap.set 0xA00 (arr 1 0x800)) (fun c => heldOf hl c + single 0xA00 c)
      ([.incPending 0x800] ++ L) [] ∧
    ∃ L₃, (∀ x ∈ L₃, ∃ c o, x = .skippedInc c ∧
        (V.heap.set 0xA00 (arr 1 0x800)).incEach [0x800] c = some o ∧
        (rcKind o.1.rc).logical = none) ∧
      GlobalCount ((V.heap.set 0xA00 (arr 1 0x800)).incEach [0x800])
        (fun c => heldOf hl c + single 0xA00 c) (L ++ L₃) [] := by
  have h₁ := inv.1.publishFresh (r := 0xA00) rfl (arr 1 0x800) rfl fun w hw => by
    simp [arr, ObjBody.refs, ObjBody.fields, IsScalar] at hw; subst hw
    exact ⟨by simp, rfl⟩
  refine ⟨h₁, h₁.commitEach fun w hw => ?_⟩
  simp [arr, ObjBody.refs, ObjBody.fields, IsScalar] at hw; subst hw
  exact ⟨by simp, leaf (-1), rfl, by decide, by decide⟩

/-- The exclusive path's move of `B`'s element into a fresh `0xA00` and
the free of `B`, as one step, with the paused thread's transfer still in
the ledger. -/
example : GlobalCount ((V.heap.set 0xA00 (arr 1 0x900)).erase 0x700)
    (fun c => heldOf hl c + single 0xA00 c - single 0x700 c) L [] :=
  inv.1.moveFresh heap_B rfl (by decide) (staleOnly (by decide))
    (fun x hx => by simp only [L, List.mem_singleton] at hx; subst hx; simp [InFlight.src]) rfl
    (arr 1 0x900) rfl rfl

/-! ## A pending acquisition of an element: the drop after the increments -/

/-- `A₂` (`0x500`), multi-threaded at `-1`, with its element `0x800` at
`-1`: another thread holds `0x800` and has not made its acquisition's
increment (`incPending`), so `0x800`'s count covers only `A₂`'s edge. A
drop of `A₂` before the copy could exhaust `0x800`, so the drop's domain
read on the heap before the copy rejects the entry; the copy first
increments `0x800` to `-2`, and the drop after it cannot exhaust it. -/
def l₂ : List (Nat × Obj) := [(0x500, arr (-1) 0x800), (0x800, leaf (-1))]

def hl₂ : List (Nat × Nat) := [(0x500, 1), (0x800, 1)]

def own₂ : Nat → Nat := heldOf [(0x500, 1)]

def L₂ : List InFlight := [.incPending 0x800]

def V₂ : AllocView := ⟨.ofList l₂, [], [(0x500, 32), (0x800, 8)]⟩

theorem inv₂ : GlobalInv V₂ (heldOf hl₂) L₂ [] :=
  ⟨globalCount_of_check (by decide), fun _ h => by cases h⟩

theorem own_le₂ (q : Nat) : own₂ q ≤ heldOf hl₂ q := by
  simp only [own₂, heldOf, hl₂, List.lookup]
  by_cases h1 : q = 0x500
  · subst h1; decide
  · by_cases h2 : q = 0x800
    · subst h2; decide
    · simp [beq_false_of_ne h1, beq_false_of_ne h2]

/-- Before the copy, the drop of `A₂` can exhaust `0x800`, -/
theorem exhausts₂ : DropExhausts V₂.heap 0x500 0x800 :=
  .mk (n := 1) [0x500] rfl rfl (by decide)
    (fun b hb => by
      simp only [List.mem_singleton] at hb; subst hb
      exact .mk (n := 1) [] rfl rfl List.nodup_nil (fun _ h => by cases h) (by decide))
    (by decide)

/-- so `A₂`'s copy is outside the domain that reads the drop's ledger
condition before the increments: -/
example (rd : ByteReader) : ¬ DropPreGlobal (heldOf hl₂) own₂ L₂ [] 0x500 V₂ rd := fun h => by
  have := (h.2.2.2.1 _ (List.mem_singleton_self _) 0x800 exhausts₂).1 rfl
  simp [InFlight.src] at this

/-- After the increments, the only object the drop of `A₂` can exhaust
is `A₂`. -/
theorem exhausts_eq₂ {c : Nat} (h : DropExhausts (V₂.heap.incEach [0x800]) 0x500 c) :
    c = 0x500 := by
  induction h with
  | @mk c o n R ho hn hR _ hle ih =>
    by_cases e : c = 0x500
    · exact e
    have key : ∀ p ∈ l₂, p.1 ≠ 0x500 → ((V₂.heap.incEach [0x800]) p.1).all fun o =>
        (rcKind o.1.rc).logical.all fun n =>
          edgesFrom (V₂.heap.incEach [0x800]) [0x500] p.1 + single 0x500 p.1 < n := by decide
    obtain ⟨o₁, ho₁, -⟩ := LeanHeap.incEach_some ho
    have k := key (c, o₁) (mem_of_lookup ho₁) e
    simp only [ho, Option.all_some, hn] at k
    have hlt : edgesFrom (V₂.heap.incEach [0x800]) [0x500] c + single 0x500 c < n := by simpa using k
    have := edgesFrom_le_of_sub (H := V₂.heap.incEach [0x800]) (S := [0x500]) hR (by decide)
      (fun b hb => by simp [ih b hb]) c
    omega

theorem reach₂ {c : Nat} (h : Reachable V₂.heap (· = 0x500) c) : c = 0x500 ∨ c = 0x800 := by
  induction h with
  | root h => exact .inl h
  | edge _ ho hb ih =>
    rcases ih with rfl | rfl
    · have e : V₂.heap 0x500 = some (arr (-1) 0x800) := rfl
      rw [e] at ho; cases ho
      simp [arr, ObjBody.refs, ObjBody.fields, IsScalar] at hb; exact .inr hb
    · have e : V₂.heap 0x800 = some (leaf (-1)) := rfl
      rw [e] at ho; cases ho
      simp [leaf, ObjBody.refs, ObjBody.fields] at hb

theorem wf₂ : ∃ rd, V₂.WF rd := by
  obtain ⟨rd, h⟩ := (encodes_ofList_exists (l := l₂) (by decide)).mpr (by decide)
  refine ⟨rd, h, List.nodup_nil, by simp [V₂], by decide, fun b hb => ?_⟩
  have key : ∀ b ∈ V₂.blocks, ((LeanHeap.ofList l₂ b.1).any fun o => decide (o.extent ≤ b.2)) ∧
      (∀ p ∈ l₂, p.1 ≠ b.1 → b.1 + b.2 ≤ p.1 ∨ p.1 + p.2.extent ≤ b.1) ∧ ObjAddrOK b.1 b.2 := by
    decide
  obtain ⟨k1, k2, k3⟩ := key b hb
  unfold AllocView.BlockOK
  refine ⟨?_, fun c oc hc hne => k2 (c, oc) (mem_of_lookup hc) hne, fun q hq => ?_, k3⟩
  · cases hH : LeanHeap.ofList l₂ b.1 with
    | none => rw [hH] at k1; cases k1
    | some o => rw [hH] at k1; exact ⟨o, hH, by simpa using k1⟩
  · simp [V₂] at hq

theorem layout₂ : ∀ p ∈ l₂, ObjAddrOK p.1 p.2.extent ∧
    ∀ q ∈ l₂, p.1 ≠ q.1 → p.1 + p.2.extent ≤ q.1 ∨ q.1 + q.2.extent ≤ p.1 := by
  decide

/-- and inside `CopyArrayPreGlobal`, which reads it after them. -/
theorem copyPre₂ {rd : ByteReader} (hV : V₂.WF rd) :
    CopyArrayPreGlobal (heldOf hl₂) own₂ L₂ [] 0x500 false V₂ rd := by
  have hA : V₂.heap 0x500 = some (arr (-1) 0x800) := rfl
  refine ⟨inv₂, own_le₂, by decide, _, _, _, hA, hV.1.objAt hA, by decide,
    by simp [L₂, InFlight.src], fun h => absurd h (by decide), fun _ => ⟨fun c hc => ⟨by simp, ?_⟩, ?_⟩⟩
  · simp [ObjBody.refs, ObjBody.fields, IsScalar] at hc; subst hc; exact ⟨_, rfl, by unfold RcRange; decide, fun d od hd hne =>
      (layout₂ (0x800, leaf (-1)) (by decide)).2 (d, od) (mem_of_lookup hd) (Ne.symm hne)⟩
  have hci : (ObjBody.array 1 [0x800]).refs = [0x800] := rfl
  rw [hci]
  refine ⟨inv₂, own_le₂, by decide, fun x hx c hc => ?_, fun c o _ ho => ?_,
    fun c o _ ho => hV.1.objAt ho, fun c o _ ho => (hV.1.objAt ho).rcBytes,
    fun c n _ hb => hV.2.2.2.2 _ hb, fun c n _ hb => hV.soleBlock hb, fun c hc o ho _ => ?_⟩
  · simp only [L₂, List.mem_singleton] at hx; subst hx
    have := exhausts_eq₂ hc; subst this
    exact ⟨fun ht => by simp [InFlight.target] at ht, by simp [InFlight.src]⟩
  · obtain ⟨k1, k2⟩ := layout₂ (c, o) (mem_of_lookup ho)
    exact ⟨k1, fun d od _ hod hne => k2 (d, od) (mem_of_lookup hod) hne⟩
  · rcases reach₂ hc with rfl | rfl
    · rw [hA] at ho; cases ho
      exact ⟨show (0x500, 32) ∈ V₂.blocks by simp [V₂], by unfold Packable; decide,
        fun _ _ => by simp [arr]⟩
    · have e : V₂.heap 0x800 = some (leaf (-1)) := rfl
      rw [e] at ho; cases ho
      exact ⟨show ∃ n, (0x800, n) ∈ V₂.blocks from ⟨8, by simp [V₂]⟩, by unfold Packable; decide,
        fun _ _ => by simp [leaf]⟩

example : ∃ rd, CopyArrayPreGlobal (heldOf hl₂) own₂ L₂ [] 0x500 false V₂ rd :=
  let ⟨rd, hV⟩ := wf₂; ⟨rd, copyPre₂ hV⟩

/-- The whole-step fact applies to it: should the copy of `A₂` return,
the invariant holds after it, the other thread's pending acquisition
still in the ledger, and the result is exclusive. -/
example {rd rd' : ByteReader} {E : RuntimeEnv} {r : Nat} {V' : AllocView} (hV : V₂.WF rd)
    (hc : CopyExpandArray E 0x500 false V₂ rd (.ok (r, V', rd'))) :
    ∃ L', GlobalInv V' (fun c => heldOf hl₂ c + single r c - single 0x500 c) (L₂ ++ L') [] ∧
      GlobalExclusive V'.heap (fun c => heldOf hl₂ c + single r c - single 0x500 c)
        (fun c => own₂ c + single r c - single 0x500 c) (L₂ ++ L') r := by
  obtain ⟨-, -, -, -, -, -, L', -, -, hG, -, -, hx⟩ := (copyPre₂ hV).copy
    (fun _ _ hc => Obj.extent_ge (hV.1.objAt hc).2.1) (fun _ _ hc => Obj.rcRange (hV.1.objAt hc).2.1)
    (fun _ _ _ => hV.1.2.1.reachClosed 0x500) hc
  exact ⟨L', hG, hx⟩

/-! ## The exclusive path asks nothing of what the array reaches -/

/-- `B₃` (`0x500`), single-threaded at 1, with its element `0x800`
multi-threaded at `-1`: another thread holds `0x800` and has not made its
acquisition's increment (`incPending`), and `0x800` has no allocator
block recorded (a block of another allocator, say). The exclusive path
moves `B₃`'s element to the copy with no count and frees `B₃` alone, so
neither the pending entry nor the element's storage matters to it. -/
def l₃ : List (Nat × Obj) := [(0x500, arr 1 0x800), (0x800, leaf (-1))]

def hl₃ : List (Nat × Nat) := [(0x500, 1), (0x800, 1)]

def own₃ : Nat → Nat := heldOf [(0x500, 1)]

def L₃ : List InFlight := [.incPending 0x800]

def V₃ : AllocView := ⟨.ofList l₃, [], [(0x500, 32)]⟩

theorem inv₃ : GlobalInv V₃ (heldOf hl₃) L₃ [] :=
  ⟨globalCount_of_check (by decide), fun _ h => by cases h⟩

theorem own_le₃ (q : Nat) : own₃ q ≤ heldOf hl₃ q := by
  simp only [own₃, heldOf, hl₃, List.lookup]
  by_cases h1 : q = 0x500
  · subst h1; decide
  · by_cases h2 : q = 0x800
    · subst h2; decide
    · simp [beq_false_of_ne h1, beq_false_of_ne h2]

theorem wf₃ : ∃ rd, V₃.WF rd := by
  obtain ⟨rd, h⟩ := (encodes_ofList_exists (l := l₃) (by decide)).mpr (by decide)
  refine ⟨rd, h, List.nodup_nil, by simp [V₃], by decide, fun b hb => ?_⟩
  have key : ∀ b ∈ V₃.blocks, ((LeanHeap.ofList l₃ b.1).any fun o => decide (o.extent ≤ b.2)) ∧
      (∀ p ∈ l₃, p.1 ≠ b.1 → b.1 + b.2 ≤ p.1 ∨ p.1 + p.2.extent ≤ b.1) ∧ ObjAddrOK b.1 b.2 := by
    decide
  obtain ⟨k1, k2, k3⟩ := key b hb
  unfold AllocView.BlockOK
  refine ⟨?_, fun c oc hc hne => k2 (c, oc) (mem_of_lookup hc) hne, fun q hq => ?_, k3⟩
  · cases hH : LeanHeap.ofList l₃ b.1 with
    | none => rw [hH] at k1; cases k1
    | some o => rw [hH] at k1; exact ⟨o, hH, by simpa using k1⟩
  · simp [V₃] at hq

/-- A drop of `B₃` could exhaust `0x800` (`B₃` at 1, `0x800`'s logical
count its one edge from `B₃`), -/
theorem exhausts₃ : DropExhausts V₃.heap 0x500 0x800 :=
  .mk (n := 1) [0x500] rfl rfl (by decide)
    (fun b hb => by
      simp only [List.mem_singleton] at hb; subst hb
      exact .mk (n := 1) [] rfl rfl List.nodup_nil (fun _ h => by cases h) (by decide))
    (by decide)

/-- so the drop's domain, which the exclusive path asked before it was
split by path, rejects the pending entry on `0x800` (and would ask
`0x800` to be allocator-backed), -/
example (rd : ByteReader) : ¬ DropPreGlobal (heldOf hl₃) own₃ L₃ [] 0x500 V₃ rd := fun h => by
  have := (h.2.2.2.1 _ (List.mem_singleton_self _) 0x800 exhausts₃).1 rfl
  simp [InFlight.src] at this

/-- while the copy's domain accepts the call: `B₃` is `GlobalExclusive`,
with its own block. -/
theorem copyPre₃ {rd : ByteReader} (hV : V₃.WF rd) :
    CopyArrayPreGlobal (heldOf hl₃) own₃ L₃ [] 0x500 false V₃ rd := by
  have hA : V₃.heap 0x500 = some (arr 1 0x800) := rfl
  have hb : (0x500, 32) ∈ V₃.blocks := by simp [V₃]
  refine ⟨inv₃, own_le₃, by decide, _, _, _, hA, hV.1.objAt hA, by decide,
    by simp [L₃, InFlight.src], fun _ => ⟨fun x hx hxa => ?_, hb, hV.2.2.2.2 _ hb, hV.soleBlock hb⟩,
    fun h => absurd rfl h⟩
  simp only [L₃, List.mem_singleton] at hx; subst hx; simp [InFlight.target] at hxa

/-- The whole-step fact applies: should the copy of `B₃` return, the
invariant holds after it with the other thread's pending acquisition
unchanged in the ledger (no entry added), and the result is exclusive. -/
example {rd rd' : ByteReader} {E : RuntimeEnv} {r : Nat} {V' : AllocView} (hV : V₃.WF rd)
    (hc : CopyExpandArray E 0x500 false V₃ rd (.ok (r, V', rd'))) :
    GlobalInv V' (fun c => heldOf hl₃ c + single r c - single 0x500 c) L₃ [] ∧
      GlobalExclusive V'.heap (fun c => heldOf hl₃ c + single r c - single 0x500 c)
        (fun c => own₃ c + single r c - single 0x500 c) L₃ r := by
  obtain ⟨hdr, cap, elems, ha, -, -, L', -, hL', hG, -, -, hx⟩ := (copyPre₃ hV).copy
    (fun _ _ hc => Obj.extent_ge (hV.1.objAt hc).2.1) (fun _ _ hc => Obj.rcRange (hV.1.objAt hc).2.1)
    (fun _ _ _ => hV.1.2.1.reachClosed 0x500) hc
  have : hdr.rc = 1 := by
    have e : V₃.heap 0x500 = some (arr 1 0x800) := rfl
    rw [e] at ha; cases ha; rfl
  rw [hL' this, List.append_nil] at hG hx
  exact ⟨hG, hx⟩

/-! ## The shared path's drop: what it can free, after the increments -/

/-- A three-byte `ByteArray` at the count `rc`. -/
def sarr (rc : Int) : Obj := (⟨rc, 0, 1, Layout.tagScalarArray⟩, .sarray 3 [1, 2, 3])

/-- `A₄` (`0x500`), multi-threaded at `-1`, with its element `0x800`, a
multi-threaded `ByteArray` at `-1` whose one reference is `A₄`'s edge. -/
def l₄ : List (Nat × Obj) := [(0x500, arr (-1) 0x800), (0x800, sarr (-1))]

def hl₄ : List (Nat × Nat) := [(0x500, 1)]

/-- The view: `A₄`'s block, and two records at the element, one of its
extent and one too short for it (so no block check of the element, valid
or sole, holds). -/
def V₄ : AllocView := ⟨.ofList l₄, [], [(0x500, 32), (0x800, 27), (0x800, 16)]⟩

/-- A consistent view of the same heap, its blocks the objects' own: the
heap facts the whole-step theorem assumes. -/
def V₄w : AllocView := ⟨.ofList l₄, [], [(0x500, 32), (0x800, 27)]⟩

/-- The bytes: the heap's, but the element's first payload byte
unreadable (not yet written, say). The copy increments the element to
`-2` before dropping `A₄`, so the drop does not free it and the runtime
never reads its payload. -/
def rd₄ : ByteReader := fun x => if x = 0x818 then none else readerOf l₄ x

theorem inv₄ : GlobalInv V₄ (heldOf hl₄) [] [] :=
  ⟨globalCount_of_check (by decide), fun _ h => by cases h⟩

theorem wf₄ : ∃ rd, V₄w.WF rd := by
  obtain ⟨rd, h⟩ := (encodes_ofList_exists (l := l₄) (by decide)).mpr (by decide)
  refine ⟨rd, h, List.nodup_nil, by simp [V₄w], by decide, fun b hb => ?_⟩
  have key : ∀ b ∈ V₄w.blocks, ((LeanHeap.ofList l₄ b.1).any fun o => decide (o.extent ≤ b.2)) ∧
      (∀ p ∈ l₄, p.1 ≠ b.1 → b.1 + b.2 ≤ p.1 ∨ p.1 + p.2.extent ≤ b.1) ∧ ObjAddrOK b.1 b.2 := by
    decide
  obtain ⟨k1, k2, k3⟩ := key b hb
  unfold AllocView.BlockOK
  refine ⟨?_, fun c oc hc hne => k2 (c, oc) (mem_of_lookup hc) hne, fun q hq => ?_, k3⟩
  · cases hH : LeanHeap.ofList l₄ b.1 with
    | none => rw [hH] at k1; cases k1
    | some o => rw [hH] at k1; exact ⟨o, hH, by simpa using k1⟩
  · simp [V₄w] at hq

/-- Before the copy, the drop of `A₄` can exhaust its element, -/
theorem exhausts₄ : DropExhausts V₄.heap 0x500 0x800 :=
  .mk (n := 1) [0x500] rfl rfl (by decide)
    (fun b hb => by
      simp only [List.mem_singleton] at hb; subst hb
      exact .mk (n := 1) [] rfl rfl List.nodup_nil (fun _ h => by cases h) (by decide))
    (by decide)

/-- so the condition on what the drop can free read before the
increments asks the element's whole encoding, which `rd₄` lacks: -/
example : ¬ DropBodies rd₄ V₄.heap 0x500 := fun h => by
  have := h 0x800 _ exhausts₄ rfl
  revert this; decide

/-- and the block checks read before the increments ask the element's
records to be valid and sole, which they are not: -/
example : ¬ DropBlocks V₄ 0x500 ∧ ¬ DropBlocksSole V₄ 0x500 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := (h 0x800 16 exhausts₄ (by simp [V₄])).1
    obtain ⟨o, ho, hle⟩ := this
    have e : V₄.heap 0x800 = some (sarr (-1)) := rfl
    rw [e] at ho; cases ho; revert hle; decide
  · have := (h 0x800 27 exhausts₄ (by simp [V₄])).1 16 (by simp [V₄])
    omega

/-- After the increments, the only object the drop of `A₄` can exhaust
is `A₄`. -/
theorem exhausts_eq₄ {c : Nat} (h : DropExhausts (V₄.heap.incEach [0x800]) 0x500 c) :
    c = 0x500 := by
  induction h with
  | @mk c o n R ho hn hR _ hle ih =>
    by_cases e : c = 0x500
    · exact e
    have key : ∀ p ∈ l₄, p.1 ≠ 0x500 → ((V₄.heap.incEach [0x800]) p.1).all fun o =>
        (rcKind o.1.rc).logical.all fun n =>
          edgesFrom (V₄.heap.incEach [0x800]) [0x500] p.1 + single 0x500 p.1 < n := by decide
    obtain ⟨o₁, ho₁, -⟩ := LeanHeap.incEach_some ho
    have k := key (c, o₁) (mem_of_lookup ho₁) e
    simp only [ho, Option.all_some, hn] at k
    have hlt : edgesFrom (V₄.heap.incEach [0x800]) [0x500] c + single 0x500 c < n := by simpa using k
    have := edgesFrom_le_of_sub (H := V₄.heap.incEach [0x800]) (S := [0x500]) hR (by decide)
      (fun b hb => by simp [ih b hb]) c
    omega

theorem reach₄ {c : Nat} (h : Reachable V₄.heap (· = 0x500) c) : c = 0x500 ∨ c = 0x800 := by
  induction h with
  | root h => exact .inl h
  | edge _ ho hb ih =>
    rcases ih with rfl | rfl
    · have e : V₄.heap 0x500 = some (arr (-1) 0x800) := rfl
      rw [e] at ho; cases ho
      simp [arr, ObjBody.refs, ObjBody.fields, IsScalar] at hb; exact .inr hb
    · have e : V₄.heap 0x800 = some (sarr (-1)) := rfl
      rw [e] at ho; cases ho
      simp [sarr, ObjBody.refs, ObjBody.fields] at hb

theorem layout₄ : ∀ p ∈ l₄, ObjAddrOK p.1 p.2.extent ∧
    ∀ q ∈ l₄, p.1 ≠ q.1 → p.1 + p.2.extent ≤ q.1 ∨ q.1 + q.2.extent ≤ p.1 := by
  decide

/-- The copy's domain, which reads what the drop can free after the
increments, accepts the call from `rd₄`. -/
theorem copyPre₄ {rd : ByteReader} (hV : V₄w.WF rd) :
    CopyArrayPreGlobal (heldOf hl₄) (heldOf hl₄) [] [] 0x500 false V₄ rd₄ := by
  have hA : V₄.heap 0x500 = some (arr (-1) 0x800) := rfl
  have hci : (ObjBody.array 1 [0x800]).refs = [0x800] := rfl
  refine ⟨inv₄, fun _ => Nat.le_refl _, by decide, _, _, _, hA,
    (by decide : ObjAt rd₄ 0x500 (arr (-1) 0x800)), by decide, by simp, fun h => absurd h (by decide), fun _ => ⟨fun c hc => ⟨by simp, ?_⟩, ?_⟩⟩
  · simp [ObjBody.refs, ObjBody.fields, IsScalar] at hc; subst hc; exact ⟨_, rfl, by unfold RcRange; decide, fun d od hd hne =>
      (layout₄ (0x800, sarr (-1)) (by decide)).2 (d, od) (mem_of_lookup hd) (Ne.symm hne)⟩
  rw [hci]
  refine ⟨inv₄, fun _ => Nat.le_refl _, by decide, fun x hx => by simp at hx, fun c o _ ho => ?_,
    fun c o hc ho => ?_, fun c o hc ho => ?_, fun c n hc hb => ?_, fun c n hc hb => ?_,
    fun c hc o ho _ => ?_⟩
  · obtain ⟨k1, k2⟩ := layout₄ (c, o) (mem_of_lookup ho)
    exact ⟨k1, fun d od _ hod hne => k2 (d, od) (mem_of_lookup hod) hne⟩
  · have := exhausts_eq₄ hc; subst this
    rw [hA] at ho; cases ho; decide
  · rcases reach₄ hc with rfl | rfl
    · rw [hA] at ho; cases ho; decide
    · have e : V₄.heap 0x800 = some (sarr (-1)) := rfl
      rw [e] at ho; cases ho; decide
  · -- only the source's block: the element is not one the drop can free after the increments
    have := exhausts_eq₄ hc; subst this
    have hn : n = 32 := by simp [V₄] at hb; exact hb
    subst hn; exact hV.2.2.2.2 (0x500, 32) (by simp [V₄w])
  · have := exhausts_eq₄ hc; subst this
    have hn : n = 32 := by simp [V₄] at hb; exact hb
    subst hn
    refine ⟨fun m hm => by simp [V₄] at hm; exact hm, fun b hb hne => ?_⟩
    simp only [V₄, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl <;> simp_all
  · rcases reach₄ hc with rfl | rfl
    · rw [hA] at ho; cases ho
      exact ⟨show (0x500, 32) ∈ V₄.blocks by simp [V₄], by unfold Packable; decide,
        fun _ _ => by simp [arr]⟩
    · have e : V₄.heap 0x800 = some (sarr (-1)) := rfl
      rw [e] at ho; cases ho
      exact ⟨show (0x800, 27) ∈ V₄.blocks by simp [V₄], by unfold Packable; decide,
        fun _ _ => by simp [sarr]⟩

example : CopyArrayPreGlobal (heldOf hl₄) (heldOf hl₄) [] [] 0x500 false V₄ rd₄ :=
  let ⟨_, hV⟩ := wf₄; copyPre₄ hV

/-- An element whose abstract count is outside `m_rc`'s range (`2 ^ 31`,
whose bytes are `INT_MIN`'s, so `DropCounts` alone would not tell them
apart) is rejected: the model's increment would not be the runtime's.
(The state fails other conjuncts too; the proof goes through the range
conjunct alone, so it pins that conjunct's presence and form.) -/
example (rd : ByteReader) : ¬ CopyArrayPreGlobal (heldOf hl₄) (heldOf hl₄) [] [] 0x500 false
    ⟨.ofList [(0x500, arr (-1) 0x800), (0x800, leaf (2 ^ 31))], [], []⟩ rd := by
  rintro ⟨-, -, -, hdr, cap, elems, ha, -, -, -, -, hsh⟩
  have e : (LeanHeap.ofList [(0x500, arr (-1) 0x800), (0x800, leaf (2 ^ 31))]) 0x500 =
    some (arr (-1) 0x800) := rfl
  have h₀ := Option.some.inj (e.symm.trans ha)
  simp only [arr, Prod.mk.injEq] at h₀
  obtain ⟨rfl, h₁⟩ := h₀
  cases h₁
  obtain ⟨hl, -⟩ := hsh (by decide)
  obtain ⟨-, oc, hoc, hr, -⟩ := hl 0x800 (by decide)
  cases hoc
  revert hr; unfold RcRange; decide

/-- The whole-step fact applies from `rd₄`: should the copy of `A₄`
return, the invariant holds after it and the result is exclusive. (The
heap facts the theorem assumes are those of a consistent view of the
same heap, from other bytes.) -/
example {rd rd' : ByteReader} {E : RuntimeEnv} {r : Nat} {V' : AllocView} (hV : V₄w.WF rd)
    (hc : CopyExpandArray E 0x500 false V₄ rd₄ (.ok (r, V', rd'))) :
    ∃ L', GlobalInv V' (fun c => heldOf hl₄ c + single r c - single 0x500 c) ([] ++ L') [] ∧
      GlobalExclusive V'.heap (fun c => heldOf hl₄ c + single r c - single 0x500 c)
        (fun c => heldOf hl₄ c + single r c - single 0x500 c) ([] ++ L') r := by
  obtain ⟨-, -, -, -, -, -, L', -, -, hG, -, -, hx⟩ := (copyPre₄ hV).copy
    (fun _ _ hc => Obj.extent_ge (hV.1.objAt hc).2.1) (fun _ _ hc => Obj.rcRange (hV.1.objAt hc).2.1)
    (fun _ _ _ => hV.1.2.1.reachClosed 0x500) hc
  exact ⟨L', hG, hx⟩

/-- An element whose extent overlaps an object the array does not reach
(`0x804`, outside the drop's graph, so `DropLayout` does not compare
them) is rejected: `lean_inc`'s write of the element's `m_rc` would
change that object's bytes, which `IncEach` keeps. (The proof goes
through the separation conjunct alone.) -/
example (rd : ByteReader) : ¬ CopyArrayPreGlobal (heldOf hl₄) (heldOf hl₄) [] [] 0x500 false
    ⟨.ofList [(0x500, arr (-1) 0x800), (0x800, leaf (-1)), (0x804, leaf 1)], [], []⟩ rd := by
  rintro ⟨-, -, -, hdr, cap, elems, ha, -, -, -, -, hsh⟩
  have e : (LeanHeap.ofList [(0x500, arr (-1) 0x800), (0x800, leaf (-1)), (0x804, leaf 1)]) 0x500 =
    some (arr (-1) 0x800) := rfl
  have h₀ := Option.some.inj (e.symm.trans ha)
  simp only [arr, Prod.mk.injEq] at h₀
  obtain ⟨rfl, h₁⟩ := h₀
  cases h₁
  obtain ⟨hl, -⟩ := hsh (by decide)
  obtain ⟨-, oc, hoc, -, hsep⟩ := hl 0x800 (by decide)
  cases hoc
  have := hsep 0x804 (leaf 1) rfl (by decide)
  revert this; decide

end LeanObjectModelTests.ArrayGlobal
