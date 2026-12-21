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
Further heaps pin what the split admits and rejects: an element another
thread is acquiring (shared path, `A₂`; exclusive path, `B₃`, whose
element also has no block), an element whose payload is unreadable and
whose block records are invalid (`A₄`), an exclusive source whose
`m_cs_sz` and `m_tag` bytes are unreadable (`rd₃`), an element count out
of range, an element count word overlapping an unreached object, and a
surviving source whose count word overlaps an unreached object (`S`,
rejected by the copy's domain and by the standalone drop's). For the
relaxed exclusive copy (`B₃` from `rd₃`) and the relaxed shared copy
(`A₄` from `rd₄`) a run of the modelled call is built (`run₃`, `run₄`)
and the whole-step facts applied to it.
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

/-- A count word of a heap given as a list apart from everything else,
from decidable checks over the list. -/
theorem countApart_ofList {l : List (Nat × Obj)} {pend blocks : List (Nat × Nat)} {c : Nat}
    (hobj : ∀ p ∈ l, p.1 ≠ c → c + 4 ≤ p.1 ∨ p.1 + p.2.extent ≤ c)
    (hpe : ∀ q ∈ pend, c + 4 ≤ q.1 ∨ q.1 + q.2 ≤ c)
    (hbl : ∀ b ∈ blocks, b.1 ≠ c → c + 4 ≤ b.1 ∨ b.1 + b.2 ≤ c) :
    AllocView.CountApart ⟨.ofList l, pend, blocks⟩ c :=
  ⟨fun d od hd hne => hobj (d, od) (mem_of_lookup hd) hne, hpe, hbl⟩

/-- A count word of a heap given as a list, from decidable checks over
the list. -/
theorem countWordAt_ofList {l : List (Nat × Obj)} {pend blocks : List (Nat × Nat)}
    {rd : ByteReader} {c : Nat} {o : Obj} (hc : LeanHeap.ofList l c = some o)
    (hok : ObjAddrOK c Layout.hdrSize) (hr : RcRange o.1.rc) (hb : BytesAt rd c (rcBytes o.1.rc))
    (hx : Layout.hdrSize ≤ o.extent)
    (hobj : ∀ p ∈ l, p.1 ≠ c → c + 4 ≤ p.1 ∨ p.1 + p.2.extent ≤ c)
    (hpe : ∀ q ∈ pend, c + 4 ≤ q.1 ∨ q.1 + q.2 ≤ c)
    (hbl : ∀ b ∈ blocks, b.1 ≠ c → c + 4 ≤ b.1 ∨ b.1 + b.2 ≤ c) :
    CountWordAt ⟨.ofList l, pend, blocks⟩ rd c :=
  ⟨o, hc, hok, hr, hb, hx, fun _ => countApart_ofList hobj hpe hbl⟩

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

/-- A standalone drop of `A` or `B` is in its domain over the global
invariant, from bytes encoding the heap: the pre-copy domain from which
`A`'s copy's post-increment drop domain is established (`at_incEach`);
`B`'s copy is exclusive and drops nothing. -/
theorem dropPre {rd : ByteReader} (hV : V.WF rd) {p q : Nat}
    (hp : p = 0x500 ∧ q = 0x800 ∨ p = 0x700 ∧ q = 0x900) :
    DropPreGlobal (heldOf hl) own L [] p V rd := by
  refine ⟨inv, own_le, by rcases hp with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide, fun x hx c hc => ?_,
    hV.dropCountWords (by rcases hp with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl),
    hV.dropFrees fun c hc o ho => ?_⟩
  · simp only [L, List.mem_singleton] at hx; subst hx
    refine ⟨fun ht => ?_, by simp [InFlight.src]⟩
    simp only [InFlight.target] at ht; subst ht
    rcases reach hp hc.reachable with h | h <;> rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      revert h <;> decide
  · have hr := reach hp hc.reachable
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
  · refine ⟨inv, own_le, by decide, _, _, _, heap_A, (hV.1.objAt heap_A).arraySourceAt,
      by decide, noSrc _, fun h => absurd h (by decide), fun _ => ⟨fun c hc => ⟨by simp, ?_⟩, hd _⟩⟩
    simp [ObjBody.refs, ObjBody.fields, IsScalar] at hc; subst hc
    exact ⟨hV.countWordAt heap_e, hV.incCountApart _⟩
  · have hb : (0x700, 32) ∈ V.blocks := by simp [V]
    exact ⟨inv, own_le, by decide, _, _, _, heap_B, (hV.1.objAt heap_B).arraySourceAt, by decide,
      noSrc _,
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
    (fun _ _ _ => CopyExpandArray.avoids_of_closed (fun _ _ hc => Obj.extent_ge (hV.1.objAt hc).2.1)
      (hV.1.2.1.reachClosed p) hc) hc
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
    (ArrayEnsureExclusive.avoids_of_closed (fun _ _ hc => Obj.extent_ge (hV.1.objAt hc).2.1)
      (fun _ _ _ => hV.1.2.1.reachClosed p) he) he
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
    have hle' : n ≤ edgesFrom (V₂.heap.incEach [0x800]) R c + single 0x500 c := hle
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
  have hrange : ∀ c o, V₂.heap c = some o → RcRange o.1.rc := fun _ _ hc =>
    Obj.rcRange (hV.1.objAt hc).2.1
  refine ⟨inv₂, own_le₂, by decide, _, _, _, hA, (hV.1.objAt hA).arraySourceAt, by decide,
    by simp [L₂, InFlight.src], fun h => absurd h (by decide), fun _ => ⟨fun c hc => ⟨by simp, ?_⟩, ?_⟩⟩
  · simp [ObjBody.refs, ObjBody.fields, IsScalar] at hc; subst hc
    exact ⟨hV.countWordAt (c := 0x800) rfl, hV.incCountApart _⟩
  have hci : (ObjBody.array 1 [0x800]).refs = [0x800] := rfl
  rw [hci]
  refine ⟨inv₂, own_le₂, by decide, fun x hx c hc => ?_,
    fun c hc => hV.dropCountWords rfl c (hc.of_incEach hrange), hV.dropFrees fun c hc o ho => ?_⟩
  · simp only [L₂, List.mem_singleton] at hx; subst hx
    have := exhausts_eq₂ hc; subst this
    exact ⟨fun ht => by simp [InFlight.target] at ht, by simp [InFlight.src]⟩
  · obtain rfl := exhausts_eq₂ hc
    rw [hA] at ho; cases ho
    exact ⟨show (0x500, 32) ∈ V₂.blocks by simp [V₂], by unfold Packable; decide,
      fun _ _ => by simp [arr]⟩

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
    (fun _ _ _ => CopyExpandArray.avoids_of_closed (fun _ _ hc => Obj.extent_ge (hV.1.objAt hc).2.1)
      (hV.1.2.1.reachClosed 0x500) hc) hc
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
  refine ⟨inv₃, own_le₃, by decide, _, _, _, hA, (hV.1.objAt hA).arraySourceAt, by decide,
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
    (fun _ _ _ => CopyExpandArray.avoids_of_closed (fun _ _ hc => Obj.extent_ge (hV.1.objAt hc).2.1)
      (hV.1.2.1.reachClosed 0x500) hc) hc
  have : hdr.rc = 1 := by
    have e : V₃.heap 0x500 = some (arr 1 0x800) := rfl
    rw [e] at ha; cases ha; rfl
  rw [hL' this, List.append_nil] at hG hx
  exact ⟨hG, hx⟩

/-! ## A run of the exclusive copy from the fields it reads -/

/-- `B₃`'s bytes with only what the exclusive copy reads on the
supported profile: `m_cs_sz` (bytes 4-5) and `m_tag` (byte 7)
unreadable, `m_other` (byte 6) holding other bits than `B₃`'s beside
the same (clear) linearity mark, and nothing of the element `0x800`. -/
def rd₃ : ByteReader := fun x =>
  if x = 0x504 ∨ x = 0x505 ∨ x = 0x507 ∨ (0x800 ≤ x ∧ x < 0x808) then none
  else if x = 0x506 then some 0x05 else readerOf l₃ x

/-- `B₃` is not encoded in `rd₃` (its header is not all there), -/
example : ¬ ObjAt rd₃ 0x500 (arr 1 0x800) := by decide

/-- but the fields the copy reads are, -/
theorem source₃ : ArraySourceAt rd₃ 0x500 (arr 1 0x800) :=
  ⟨by decide, by decide, by decide, ⟨0x05, rfl, by decide⟩, by decide⟩

/-- A byte 6 whose linearity mark (its top bit) disagrees with `B₃`'s
unmarked header is not the source's: the copy would build a marked
result. -/
example : ¬ ArraySourceAt (fun x => if x = 0x506 then some 0x85 else rd₃ x) 0x500 (arr 1 0x800) := by
  rintro ⟨-, -, -, ⟨v, hv, hm⟩, -⟩
  simp only [show (0x500 : Nat) + Layout.offOther = 0x506 by decide, ite_true,
    Option.some.injEq] at hv
  subst hv
  revert hm; decide

/-- so the copy's domain accepts the call from `rd₃`. -/
theorem copyPre₃' {rd : ByteReader} (hV : V₃.WF rd) :
    CopyArrayPreGlobal (heldOf hl₃) own₃ L₃ [] 0x500 false V₃ rd₃ := by
  have hA : V₃.heap 0x500 = some (arr 1 0x800) := rfl
  have hb : (0x500, 32) ∈ V₃.blocks := by simp [V₃]
  refine ⟨inv₃, own_le₃, by decide, _, _, _, hA, source₃, by decide,
    by simp [L₃, InFlight.src], fun _ => ⟨fun x hx hxa => ?_, hb, hV.2.2.2.2 _ hb, hV.soleBlock hb⟩,
    fun h => absurd rfl h⟩
  simp only [L₃, List.mem_singleton] at hx; subst hx; simp [InFlight.target] at hxa

/-- The copy: `B₃`'s header and element in a fresh array at `0xa00`. -/
def o₃ : Obj := copyArrayObj (arr 1 0x800).1 (expandCap 1 false) [0x800]

/-- The bytes after the copy is written: the copy at `0xa00`, `rd₃`
elsewhere. -/
def rd₃₁ : ByteReader := fun x =>
  if 0xa00 ≤ x ∧ x < 0xa20 then readerOf [(0xa00, o₃)] x else rd₃ x

/-- An allocator that hands out any block. -/
def anyFresh : RuntimeEnv := ⟨fun _ _ => True⟩

/-- A run of the exclusive path in the model: the copy written into a
fresh block at `0xa00`, then `B₃`'s block freed (its bytes left as they
were), -/
theorem run₃ : CopyExpandArray anyFresh 0x500 false V₃ rd₃
    (.ok (0xa00, (V₃.addObj 0xa00 o₃).freeObj 0x500, rd₃₁)) := by
  refine ⟨(arr 1 0x800).1, 1, [0x800], rfl, ?_⟩
  refine ⟨⟨by decide, trivial, by decide, fun c oc hc => ?_, fun q hq => by simp [V₃] at hq,
    fun b hb => ?_⟩, rd₃₁, fun x hx => ?_, by decide, ?_⟩
  · have hm := mem_of_lookup hc
    simp only [l₃, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with e | e <;> cases e <;> decide
  · simp only [V₃, List.mem_singleton] at hb; subst hb; decide
  · have hx' : ¬ (0xa00 ≤ x ∧ x < 0xa20) := by
      have : (copyArrayObj (arr 1 0x800).1 (expandCap 1 false) [0x800]).extent = 32 := by decide
      rw [this] at hx; omega
    simp only [rd₃₁, hx', ite_false]
  · exact ⟨rfl, fun _ _ => rfl⟩

/-- and its facts: the invariant holds after it, the other thread's
pending acquisition unchanged in the ledger, and the copy is exclusive.
(The whole-step theorem's heap facts are those of a consistent view of
the same heap, from other bytes.) -/
example {rd : ByteReader} (hV : V₃.WF rd) :
    GlobalInv ((V₃.addObj 0xa00 o₃).freeObj 0x500)
        (fun c => heldOf hl₃ c + single 0xa00 c - single 0x500 c) L₃ [] ∧
      GlobalExclusive ((V₃.addObj 0xa00 o₃).freeObj 0x500).heap
        (fun c => heldOf hl₃ c + single 0xa00 c - single 0x500 c)
        (fun c => own₃ c + single 0xa00 c - single 0x500 c) L₃ 0xa00 := by
  obtain ⟨hdr, cap, elems, ha, -, -, L', -, hL', hG, -, -, hx⟩ := (copyPre₃' hV).copy
    (fun _ _ hc => Obj.extent_ge (hV.1.objAt hc).2.1) (fun _ _ hc => Obj.rcRange (hV.1.objAt hc).2.1)
    (fun _ _ _ => CopyExpandArray.avoids_of_closed (fun _ _ hc => Obj.extent_ge (hV.1.objAt hc).2.1)
      (hV.1.2.1.reachClosed 0x500) run₃) run₃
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

/-- so the conditions on what the drop can free read before the
increments ask the element's whole encoding, which `rd₄` lacks, and its
records to be valid and sole, which they are not: -/
example : ¬ (∀ o, V₄.heap 0x800 = some o → ObjAt rd₄ 0x800 o) ∧
    ¬ DropFrees V₄.heap V₄ rd₄ 0x500 := by
  have e : V₄.heap 0x800 = some (sarr (-1)) := rfl
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := h _ e
    revert this; decide
  · obtain ⟨-, -, -, -, hbl⟩ := h 0x800 exhausts₄ _ e
    have := (hbl 16 (by simp [V₄])).1.1
    obtain ⟨o, ho, hle⟩ := this
    rw [e] at ho; cases ho; revert hle; decide

/-- (and each of the two records' checks fails on its own: the shorter
does not hold the element, and the longer is not the only size recorded
there) -/
example : ¬ V₄.BlockOK (0x800, 16) ∧ ¬ V₄.SoleBlock 0x800 27 := by
  have e : V₄.heap 0x800 = some (sarr (-1)) := rfl
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨o, ho, hle⟩ := h.1
    rw [e] at ho; cases ho; revert hle; decide
  · have := h.1 16 (by simp [V₄])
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
    have hle' : n ≤ edgesFrom (V₄.heap.incEach [0x800]) R c + single 0x500 c := hle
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

/-- The element's count word, readable from `rd₄` and apart from
everything else of `V₄`. -/
theorem countWord₄ : CountWordAt V₄ rd₄ 0x800 :=
  countWordAt_ofList rfl (by decide) (by unfold RcRange; decide) (by decide) (by decide) (by decide)
    (by simp) (by decide)

/-- The copy's domain, which reads what the drop can free and touches
after the increments, accepts the call from `rd₄`: the drop frees `A₄`
alone, and touches the element's count, not its payload or its
records. -/
theorem copyPre₄ : CopyArrayPreGlobal (heldOf hl₄) (heldOf hl₄) [] [] 0x500 false V₄ rd₄ := by
  have hA : V₄.heap 0x500 = some (arr (-1) 0x800) := rfl
  have hci : (ObjBody.array 1 [0x800]).refs = [0x800] := rfl
  refine ⟨inv₄, fun _ => Nat.le_refl _, by decide, _, _, _, hA,
    (by decide : ObjAt rd₄ 0x500 (arr (-1) 0x800)).arraySourceAt, by decide, by simp,
    fun h => absurd h (by decide), fun _ => ⟨fun c hc => ⟨by simp, ?_⟩, ?_⟩⟩
  · simp [ObjBody.refs, ObjBody.fields, IsScalar] at hc; subst hc
    exact ⟨countWord₄, fun _ _ _ => countApart_ofList (by decide) (by simp) (by decide)⟩
  rw [hci]
  refine ⟨inv₄, fun _ => Nat.le_refl _, by decide, fun x hx => by simp at hx,
    fun c hc => ?_, fun c hc o ho => ?_⟩
  · -- touched: `A₄` and its element
    rcases hc with rfl | ⟨b, ob, hb, hob, hm⟩
    · exact countWordAt_ofList rfl (by decide) (by unfold RcRange; decide) (by decide) (by decide)
        (by decide) (by simp) (by decide)
    · obtain rfl := exhausts_eq₄ hb
      obtain ⟨o₁, ho₁, rfl⟩ := LeanHeap.incEach_some hob
      rw [hA] at ho₁; cases ho₁
      simp [arr, ObjBody.refs, ObjBody.fields, IsScalar] at hm; subst hm; exact countWord₄
  · -- what the drop frees: `A₄` alone, with its one block
    obtain rfl := exhausts_eq₄ hc
    rw [hA] at ho; cases ho
    refine ⟨by decide, show (0x500, 32) ∈ V₄.blocks by simp [V₄], by unfold Packable; decide,
      fun _ _ => by simp [arr], fun n hb => ?_⟩
    have hn : n = 32 := by simp [V₄] at hb; exact hb
    subst hn
    refine ⟨⟨⟨_, hA, by decide⟩, fun d od hd hne => ?_, fun q hq => by simp [V₄] at hq,
      by decide⟩, fun m hm => by simp [V₄] at hm; exact hm, fun b hb hne => ?_⟩
    · have hm := mem_of_lookup hd
      simp only [l₄, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with e | e <;> cases e
      · exact absurd rfl hne
      · simp only; decide
    · simp only [V₄, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl <;> simp_all

example : CopyArrayPreGlobal (heldOf hl₄) (heldOf hl₄) [] [] 0x500 false V₄ rd₄ := copyPre₄

/-! ## A run of the shared copy from `rd₄` -/

/-- The copy of `A₄`: its header and element in a fresh array at
`0xa00`. -/
def o₄ : Obj := copyArrayObj (arr (-1) 0x800).1 (expandCap 1 false) [0x800]

/-- The bytes after the copy is written: the copy at `0xa00`, `rd₄`
elsewhere. -/
def rd₄₁ : ByteReader := fun x =>
  if 0xa00 ≤ x ∧ x < 0xa20 then readerOf [(0xa00, o₄)] x else rd₄ x

/-- The view after the element's increment (`-1` to `-2`). -/
def incHeap₄ : LeanHeap := fun c =>
  ((V₄.addObj 0xa00 o₄).heap c).map fun o => ({ o.1 with rc := incIter o.1.rc ([0x800].count c) }, o.2)

def V₄₂ : AllocView := { (V₄.addObj 0xa00 o₄) with heap := incHeap₄ }

/-- The bytes after the increment: the element's `m_rc` holds `-2`. -/
def rd₄₂ : ByteReader := fun x =>
  if 0x800 ≤ x ∧ x < 0x804 then (rcBytes (-2))[x - 0x800]? else rd₄₁ x

theorem V₄₂_heap_e : V₄₂.heap 0x800 = some ({ (sarr (-1)).1 with rc := -2 }, (sarr (-1)).2) := rfl

theorem V₄₂_heap_A : V₄₂.heap 0x500 = some (arr (-1) 0x800) := rfl

theorem inc₄ : IncEach (ObjBody.array 1 [0x800]).refs (V₄.addObj 0xa00 o₄) rd₄₁ V₄₂ rd₄₂ := by
  have hrefs : (ObjBody.array 1 [0x800]).refs = [0x800] := rfl
  rw [hrefs]
  refine ⟨rfl, fun x hx => ?_, fun c o hc hne => ?_⟩
  · have k := hx 0x800 (sarr (-1)) rfl (by decide)
    simp only [rd₄₂]; split
    · omega
    · rfl
  · by_cases h : c = 0x800
    · subst h
      have e : (V₄.addObj 0xa00 o₄).heap 0x800 = some (sarr (-1)) := rfl
      rw [e] at hc; cases hc; decide
    · simp only [List.count_singleton, beq_iff_eq, Ne.symm h, ite_false, incIter] at hne
      exact absurd rfl hne

/-- The heap after the drop of `A₄`: `A₄` freed, the element back at `-1`. -/
def H₄' : LeanHeap := fun c =>
  if c = 0x500 then none else if c = 0x800 then some (sarr (-1)) else V₄₂.heap c

theorem del₄ : Deletion V₄₂.heap 0x500 [0x500] H₄' where
  nodup := by decide
  head := rfl
  lifo := ⟨1, by decide⟩
  order := by
    intro i hi
    simp only [List.length_singleton, Nat.lt_one_iff] at hi; subst hi
    refine ⟨_, V₄₂_heap_A, ?_⟩
    simp [edgesFrom]
    decide
  freed := by
    intro c hc
    simp only [List.mem_singleton] at hc; subst hc; rfl
  survivors := by
    intro c o hc hcF
    have hc5 : c ≠ 0x500 := fun e => hcF (by simp [e])
    by_cases h8 : c = 0x800
    · subst h8; rw [V₄₂_heap_e] at hc; cases hc; exact ⟨-1, by decide, rfl⟩
    · have he : edgesFrom V₄₂.heap [0x500] c = 0 := by
        simp [edgesFrom, V₄₂_heap_A, arr, ObjBody.refs, ObjBody.fields, IsScalar, Ne.symm h8]
      exact ⟨o.1.rc, by rw [he]; rfl, by simp [H₄', hc5, h8, hc]⟩
  absent := by
    intro c hc
    simp only [H₄']
    split
    · rfl
    · split
      · next h8 => subst h8; rw [V₄₂_heap_e] at hc; cases hc
      · exact hc

/-- The bytes after the drop: the element's `m_rc` holds `-1` again. -/
def rd₄' : ByteReader := fun x =>
  if 0x800 ≤ x ∧ x < 0x804 then (rcBytes (-1))[x - 0x800]? else rd₄₂ x

/-- The view after the drop. -/
def V₄' : AllocView := { V₄₂ with heap := H₄', blocks := V₄₂.blocks.filter fun b => b.1 ∉ [0x500] }

theorem bytes₄ : DeletionBytes V₄₂.blocks V₄₂.heap H₄' [0x500] rd₄₂ rd₄' := by
  have changed : ∀ c o o', V₄₂.heap c = some o → H₄' c = some o' → o'.1.rc ≠ o.1.rc →
      c = 0x800 ∧ o' = sarr (-1) := by
    intro c o o' hc hc' hne
    by_cases h5 : c = 0x500
    · subst h5; cases hc'
    · by_cases h8 : c = 0x800
      · subst h8; cases hc'; exact ⟨rfl, rfl⟩
      · simp only [H₄', h5, h8, ite_false] at hc'; rw [hc] at hc'; cases hc'; exact absurd rfl hne
  refine ⟨fun x _ _ hrc => ?_, fun c o o' hc hc' hne => ?_⟩
  · have k := hrc 0x800 _ (sarr (-1)) V₄₂_heap_e rfl (by decide)
    simp only [rd₄']; split
    · omega
    · rfl
  · obtain ⟨rfl, rfl⟩ := changed c o o' hc hc' hne
    decide

/-- A run of the shared path in the model, from `rd₄` (the element's
payload unreadable): the copy written into a fresh block at `0xa00`,
the element incremented, then `A₄` dropped, which frees `A₄` and takes
the element back to `-1`; its payload is never read. -/
theorem run₄ : CopyExpandArray anyFresh 0x500 false V₄ rd₄ (.ok (0xa00, V₄', rd₄')) := by
  refine ⟨(arr (-1) 0x800).1, 1, [0x800], rfl, ?_⟩
  refine ⟨⟨by decide, trivial, by decide, fun c oc hc => ?_, fun q hq => by simp [V₄] at hq,
    fun b hb => ?_⟩, rd₄₁, fun x hx => ?_, by decide, ?_⟩
  · have hm := mem_of_lookup hc
    simp only [l₄, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with e | e <;> cases e <;> decide
  · simp only [V₄, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl <;> decide
  · have hx' : ¬ (0xa00 ≤ x ∧ x < 0xa20) := by
      have : (copyArrayObj (arr (-1) 0x800).1 (expandCap 1 false) [0x800]).extent = 32 := by decide
      rw [this] at hx; omega
    simp only [rd₄₁, hx', ite_false]
  · exact ⟨V₄₂, rd₄₂, inc₄, _, V₄₂_heap_A, [0x500], H₄', del₄, rfl, bytes₄⟩

/-- and its facts, from `rd₄`: the invariant holds after it and the copy
is exclusive. (The whole-step theorem's heap facts are those of a
consistent view of the same heap, from other bytes.) -/
example {rd : ByteReader} (hV : V₄w.WF rd) :
    ∃ L', GlobalInv V₄' (fun c => heldOf hl₄ c + single 0xa00 c - single 0x500 c) ([] ++ L') [] ∧
      GlobalExclusive V₄'.heap (fun c => heldOf hl₄ c + single 0xa00 c - single 0x500 c)
        (fun c => heldOf hl₄ c + single 0xa00 c - single 0x500 c) ([] ++ L') 0xa00 := by
  obtain ⟨-, -, -, -, -, -, L', -, -, hG, -, -, hx⟩ := copyPre₄.copy
    (fun _ _ hc => Obj.extent_ge (hV.1.objAt hc).2.1) (fun _ _ hc => Obj.rcRange (hV.1.objAt hc).2.1)
    (fun _ _ _ => CopyExpandArray.avoids_of_closed (fun _ _ hc => Obj.extent_ge (hV.1.objAt hc).2.1)
      (hV.1.2.1.reachClosed 0x500) run₄) run₄
  exact ⟨L', hG, hx⟩

/-- An element whose abstract count is outside `m_rc`'s range (`2 ^ 31`,
whose bytes are `INT_MIN`'s, so the count's bytes alone would not tell
them apart) is rejected: the model's increment would not be the
runtime's. (The state fails other conjuncts too; the proof goes through
the range conjunct alone, so it pins that conjunct's presence and
form.) -/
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
  obtain ⟨-, ⟨oc, hoc, -, hr, -⟩, -⟩ := hl 0x800 (by decide)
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
  obtain ⟨-, -, -, -, -, -, L', -, -, hG, -, -, hx⟩ := copyPre₄.copy
    (fun _ _ hc => Obj.extent_ge (hV.1.objAt hc).2.1) (fun _ _ hc => Obj.rcRange (hV.1.objAt hc).2.1)
    (fun _ _ _ => CopyExpandArray.avoids_of_closed (fun _ _ hc => Obj.extent_ge (hV.1.objAt hc).2.1)
      (hV.1.2.1.reachClosed 0x500) hc) hc
  exact ⟨L', hG, hx⟩

/-- A constructor of 16 bytes (one scalar word), at count 1. -/
def pad : Obj := (⟨1, 16, 0, 0⟩, .ctor [] (leBytes 8 0))

/-- An element whose count word overlaps an object the array does not
reach (`pad`, at `0x7f8`, outside the drop's graph) is rejected:
`lean_inc`'s write of the element's `m_rc` would change that object's
bytes, which `IncEach` keeps. The element's count is
`LEAN_RC_STICKY_DROP`, in the band where increments still write but
drops do not, so the drop's check on it (`CountWordAt`) admits the
overlap (below), and the proof goes through the increment's
(`IncCountApart`). The state fails other conjuncts too (the source has
no block, and the empty ledger does not balance the counts): this pins
that conjunct's presence and form, not that it is the only reason. -/
example (rd : ByteReader) : ¬ CopyArrayPreGlobal (heldOf hl₄) (heldOf hl₄) [] [] 0x500 false
    ⟨.ofList [(0x500, arr (-1) 0x800), (0x800, leaf Layout.rcStickyDrop), (0x7f8, pad)], [], []⟩ rd := by
  rintro ⟨-, -, -, hdr, cap, elems, ha, -, -, -, -, hsh⟩
  have e : (LeanHeap.ofList [(0x500, arr (-1) 0x800), (0x800, leaf Layout.rcStickyDrop), (0x7f8, pad)]) 0x500 =
    some (arr (-1) 0x800) := rfl
  have h₀ := Option.some.inj (e.symm.trans ha)
  simp only [arr, Prod.mk.injEq] at h₀
  obtain ⟨rfl, h₁⟩ := h₀
  cases h₁
  obtain ⟨hl, -⟩ := hsh (by decide)
  obtain ⟨-, -, hinc⟩ := hl 0x800 (by decide)
  obtain ⟨hsep, -, -⟩ := hinc (leaf Layout.rcStickyDrop) rfl (by decide)
  have := hsep 0x7f8 pad rfl (by decide)
  revert this; decide

/-- The element's count word there, which a drop only reads, is
readable without separation. -/
example (rd : ByteReader) (hb : BytesAt rd 0x800 (rcBytes Layout.rcStickyDrop)) :
    CountWordAt ⟨.ofList [(0x500, arr (-1) 0x800), (0x800, leaf Layout.rcStickyDrop),
      (0x7f8, pad)], [], []⟩ rd 0x800 :=
  ⟨_, rfl, by decide, by unfold RcRange; decide, hb, by decide, fun h => absurd (by decide) h⟩

/-! ## The surviving source's count write -/

/-- `S` (`0x500`), a shared single-threaded `Array` at count 2 with no
object element (its one slot a tagged scalar), and an object the array
does not reach (`pad`, at `0x4f8`) whose last bytes overlap `S`'s count
word. The copy of `S` takes the shared path: it increments nothing,
and its drop of `S` only decrements `S`'s count, writing `m_rc` at
`0x500`, which would change `pad`'s bytes. `pad` has no block record,
so only the count word's separation from other objects rejects it. -/
def l₅ : List (Nat × Obj) := [(0x500, (⟨2, 0, 0, Layout.tagArray⟩, .array 1 [1])), (0x4f8, pad)]

def V₅ : AllocView := ⟨.ofList l₅, [], [(0x500, 32)]⟩

/-- The copy's domain rejects it, through the drop's count word of the
root (`DropPreGlobalAt.countWord`), -/
example (held own : Nat → Nat) (L : List InFlight) (rd : ByteReader) :
    ¬ CopyArrayPreGlobal held own L [] 0x500 false V₅ rd := by
  rintro ⟨-, -, -, hdr, cap, elems, ha, -, -, -, -, hsh⟩
  have e : V₅.heap 0x500 = some (⟨2, 0, 0, Layout.tagArray⟩, .array 1 [1]) := rfl
  have h₀ := Option.some.inj (e.symm.trans ha)
  simp only [Prod.mk.injEq] at h₀
  obtain ⟨rfl, h₁⟩ := h₀
  cases h₁
  obtain ⟨o, ho, -, -, -, -, hca⟩ := (hsh (by decide)).2.countWord
  rw [e] at ho; cases ho
  obtain ⟨hsep, -, -⟩ := hca (by decide)
  have := hsep 0x4f8 pad rfl (by decide)
  revert this; decide

/-- and so does the standalone drop's domain: a drop that only moves a
count must not write another object's bytes. -/
example (held own : Nat → Nat) (L : List InFlight) (rd : ByteReader) :
    ¬ DropPreGlobal held own L [] 0x500 V₅ rd := fun h => by
  obtain ⟨o, ho, -, -, -, -, hca⟩ := DropPreGlobalAt.countWord h
  have e : V₅.heap 0x500 = some (⟨2, 0, 0, Layout.tagArray⟩, .array 1 [1]) := rfl
  rw [e] at ho; cases ho
  obtain ⟨hsep, -, -⟩ := hca (by decide)
  have := hsep 0x4f8 pad rfl (by decide)
  revert this; decide

/-- A persistent count (`m_rc == 0`) is only read by a drop (`decRef`
leaves it): the same overlap at count 0 leaves its count word readable
(`CountWordAt`), with no separation asked. -/
example (rd : ByteReader) (hb : BytesAt rd 0x500 (rcBytes 0)) :
    CountWordAt ⟨.ofList [(0x500, (⟨0, 0, 0, Layout.tagArray⟩, .array 1 [1])), (0x4f8, pad)], [],
      [(0x500, 32)]⟩ rd 0x500 :=
  ⟨_, rfl, by decide, by unfold RcRange; decide, hb, by decide, fun h => absurd rfl h⟩

/-! ## A dangling `stale` edge below a shared source

The shared path's whole-step facts ask only that nothing the source
reaches has an edge to the fresh block's address, not that what it
reaches is closed: a `stale` edge to an address the allocator does not
hand out is allowed. -/

/-- A constructor at the count `rc` with one object field, to `f`. -/
def ctor₁ (rc : Int) (f : Nat) : Obj := (⟨rc, 16, 1, 0⟩, .ctor [f] [])

/-- `A₆` (`0x500`), multi-threaded at `-1`, with its element `0x800`, a
multi-threaded constructor at `-1` whose field is a `stale` edge to
`0x300`, where no object is (freed by a completed final drop, say,
that left this slot in place, recorded by the ledger's `stale` entry). -/
def l₆ : List (Nat × Obj) := [(0x500, arr (-1) 0x800), (0x800, ctor₁ (-1) 0x300)]

def hl₆ : List (Nat × Nat) := [(0x500, 1)]

def L₆ : List InFlight := [.stale 0x800 0x300]

def V₆ : AllocView := ⟨.ofList l₆, [], [(0x500, 32), (0x800, 16)]⟩

def rd₆ : ByteReader := readerOf l₆

theorem inv₆ : GlobalInv V₆ (heldOf hl₆) L₆ [] :=
  ⟨globalCount_of_check (by decide), fun _ h => by cases h⟩

theorem heap₆ : ∀ c o, V₆.heap c = some o → 8 ≤ o.extent ∧ RcRange o.1.rc := fun c o hc => by
  have key : ∀ p ∈ l₆, 8 ≤ p.2.extent ∧ RcRange p.2.1.rc := by unfold RcRange; decide
  exact key (c, o) (mem_of_lookup hc)

/-- What `A₆` reaches is not closed: `0x800`'s field has no object, -/
example : ¬ ReachClosed V₆.heap 0x500 := fun h => by
  have := h 0x800 (ctor₁ (-1) 0x300) (.edge (.root rfl) rfl (by decide)) rfl 0x300 (by decide)
  revert this; decide

theorem reach₆ {c : Nat} (h : Reachable V₆.heap (· = 0x500) c) :
    c = 0x500 ∨ c = 0x800 ∨ c = 0x300 := by
  induction h with
  | root h => exact .inl h
  | edge _ ho hb ih =>
    rcases ih with rfl | rfl | rfl
    · have e : V₆.heap 0x500 = some (arr (-1) 0x800) := rfl
      rw [e] at ho; cases ho
      simp [arr, ObjBody.refs, ObjBody.fields, IsScalar] at hb; exact .inr (.inl hb)
    · have e : V₆.heap 0x800 = some (ctor₁ (-1) 0x300) := rfl
      rw [e] at ho; cases ho
      simp [ctor₁, ObjBody.refs, ObjBody.fields] at hb; exact .inr (.inr hb.1)
    · have e : V₆.heap 0x300 = none := rfl
      rw [e] at ho; cases ho

/-- but nothing it reaches has an edge to an address without an object
other than `0x300`. -/
theorem avoids₆ {r : Nat} (hr₀ : V₆.heap r = none) (hr : r ≠ 0x300) :
    ∀ c oc, Reachable V₆.heap (· = 0x500) c → V₆.heap c = some oc → r ∉ oc.2.refs :=
  fun c oc hR hc hm => by
    rcases reach₆ hR with rfl | rfl | rfl
    · have e : V₆.heap 0x500 = some (arr (-1) 0x800) := rfl
      rw [e] at hc; cases hc
      simp [arr, ObjBody.refs, ObjBody.fields, IsScalar] at hm; subst hm
      exact absurd hr₀ (by decide)
    · have e : V₆.heap 0x800 = some (ctor₁ (-1) 0x300) := rfl
      rw [e] at hc; cases hc
      simp [ctor₁, ObjBody.refs, ObjBody.fields] at hm; exact hr hm.1
    · have e : V₆.heap 0x300 = none := rfl
      rw [e] at hc; cases hc

/-- After the increments, the only object the drop of `A₆` can exhaust
is `A₆`. -/
theorem exhausts_eq₆ {c : Nat} (h : DropExhausts (V₆.heap.incEach [0x800]) 0x500 c) :
    c = 0x500 := by
  induction h with
  | @mk c o n R ho hn hR _ hle ih =>
    by_cases e : c = 0x500
    · exact e
    have key : ∀ p ∈ l₆, p.1 ≠ 0x500 → ((V₆.heap.incEach [0x800]) p.1).all fun o =>
        (rcKind o.1.rc).logical.all fun n =>
          edgesFrom (V₆.heap.incEach [0x800]) [0x500] p.1 + single 0x500 p.1 < n := by decide
    obtain ⟨o₁, ho₁, -⟩ := LeanHeap.incEach_some ho
    have k := key (c, o₁) (mem_of_lookup ho₁) e
    simp only [ho, Option.all_some, hn] at k
    have hlt : edgesFrom (V₆.heap.incEach [0x800]) [0x500] c + single 0x500 c < n := by simpa using k
    have hle' : n ≤ edgesFrom (V₆.heap.incEach [0x800]) R c + single 0x500 c := hle
    have := edgesFrom_le_of_sub (H := V₆.heap.incEach [0x800]) (S := [0x500]) hR (by decide)
      (fun b hb => by simp [ih b hb]) c
    omega

theorem countWord₆ : CountWordAt V₆ rd₆ 0x800 :=
  countWordAt_ofList rfl (by decide) (by unfold RcRange; decide) (by decide) (by decide) (by decide)
    (by simp) (by decide)

/-- The copy of `A₆` is in the shared path's domain: -/
theorem copyPre₆ : CopyArrayPreGlobal (heldOf hl₆) (heldOf hl₆) L₆ [] 0x500 false V₆ rd₆ := by
  have hA : V₆.heap 0x500 = some (arr (-1) 0x800) := rfl
  have hci : (ObjBody.array 1 [0x800]).refs = [0x800] := rfl
  refine ⟨inv₆, fun _ => Nat.le_refl _, by decide, _, _, _, hA,
    (by decide : ObjAt rd₆ 0x500 (arr (-1) 0x800)).arraySourceAt, by decide,
    by simp [L₆, InFlight.src], fun h => absurd h (by decide),
    fun _ => ⟨fun c hc => ⟨by simp, ?_⟩, ?_⟩⟩
  · simp [ObjBody.refs, ObjBody.fields, IsScalar] at hc; subst hc
    exact ⟨countWord₆, fun _ _ _ => countApart_ofList (by decide) (by simp) (by decide)⟩
  rw [hci]
  refine ⟨inv₆, fun _ => Nat.le_refl _, by decide, fun x hx c hc => ?_,
    fun c hc => ?_, fun c hc o ho => ?_⟩
  · simp only [L₆, List.mem_singleton] at hx; subst hx
    obtain rfl := exhausts_eq₆ hc
    exact ⟨fun ht => by simp [InFlight.target] at ht, by simp [InFlight.src]⟩
  · rcases hc with rfl | ⟨b, ob, hb, hob, hm⟩
    · exact countWordAt_ofList rfl (by decide) (by unfold RcRange; decide) (by decide) (by decide)
        (by decide) (by simp) (by decide)
    · obtain rfl := exhausts_eq₆ hb
      obtain ⟨o₁, ho₁, rfl⟩ := LeanHeap.incEach_some hob
      rw [hA] at ho₁; cases ho₁
      simp [arr, ObjBody.refs, ObjBody.fields, IsScalar] at hm; subst hm; exact countWord₆
  · obtain rfl := exhausts_eq₆ hc
    rw [hA] at ho; cases ho
    refine ⟨by decide, show (0x500, 32) ∈ V₆.blocks by simp [V₆], by unfold Packable; decide,
      fun _ _ => by simp [arr], fun n hb => ?_⟩
    have hn : n = 32 := by simp [V₆] at hb; exact hb
    subst hn
    refine ⟨⟨⟨_, hA, by decide⟩, fun d od hd hne => ?_, fun q hq => by simp [V₆] at hq,
      by decide⟩, fun m hm => by simp [V₆] at hm; exact hm, fun b hb hne => ?_⟩
    · have hm := mem_of_lookup hd
      simp only [l₆, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with e | e <;> cases e
      · exact absurd rfl hne
      · simp only; decide
    · simp only [V₆, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl <;> simp_all

/-- An allocator that does not hand out `0x300`. -/
def avoid₆ : RuntimeEnv := ⟨fun p _ => p ≠ 0x300⟩

/-- and the whole-step fact applies to any successful run of it
with that allocator (one that returns a copy, not an abort), though what `A₆` reaches is not closed: the invariant holds
after it, the `stale` entry still in the ledger, and the result is
exclusive. -/
theorem copy₆ {rd' : ByteReader} {r : Nat} {V' : AllocView}
    (hc : CopyExpandArray avoid₆ 0x500 false V₆ rd₆ (.ok (r, V', rd'))) :
    ∃ L', GlobalInv V' (fun c => heldOf hl₆ c + single r c - single 0x500 c) (L₆ ++ L') [] ∧
      GlobalExclusive V'.heap (fun c => heldOf hl₆ c + single r c - single 0x500 c)
        (fun c => heldOf hl₆ c + single r c - single 0x500 c) (L₆ ++ L') r := by
  obtain ⟨_, _, _, -, hf, -⟩ := id hc
  have hr₀ : V₆.heap r = none := by
    cases hH : V₆.heap r with
    | none => rfl
    | some o' => have := hf.2.2.2.1 r o' hH; have := (heap₆ r o' hH).1; have := hf.1; omega
  obtain ⟨-, -, -, -, -, -, L', -, -, hG, -, -, hx⟩ := copyPre₆.copy
    (fun c o hc => (heap₆ c o hc).1) (fun c o hc => (heap₆ c o hc).2)
    (fun _ _ _ => avoids₆ hr₀ hf.2.1) hc
  exact ⟨L', hG, hx⟩

/-! ## A run of the shared copy from `rd₆` -/

/-- The copy of `A₆`: its header and element in a fresh array at
`0xa00`. -/
def o₆ : Obj := copyArrayObj (arr (-1) 0x800).1 (expandCap 1 false) [0x800]

/-- The bytes after the copy is written: the copy at `0xa00`, `rd₆`
elsewhere. -/
def rd₆₁ : ByteReader := fun x =>
  if 0xa00 ≤ x ∧ x < 0xa20 then readerOf [(0xa00, o₆)] x else rd₆ x

/-- The view after the element's increment (`-1` to `-2`). -/
def incHeap₆ : LeanHeap := fun c =>
  ((V₆.addObj 0xa00 o₆).heap c).map fun o => ({ o.1 with rc := incIter o.1.rc ([0x800].count c) }, o.2)

def V₆₂ : AllocView := { (V₆.addObj 0xa00 o₆) with heap := incHeap₆ }

/-- The bytes after the increment: the element's `m_rc` holds `-2`. -/
def rd₆₂ : ByteReader := fun x =>
  if 0x800 ≤ x ∧ x < 0x804 then (rcBytes (-2))[x - 0x800]? else rd₆₁ x

theorem V₆₂_heap_e : V₆₂.heap 0x800 = some ({ (ctor₁ (-1) 0x300).1 with rc := -2 }, (ctor₁ (-1) 0x300).2) := rfl

theorem V₆₂_heap_A : V₆₂.heap 0x500 = some (arr (-1) 0x800) := rfl

theorem inc₆ : IncEach (ObjBody.array 1 [0x800]).refs (V₆.addObj 0xa00 o₆) rd₆₁ V₆₂ rd₆₂ := by
  have hrefs : (ObjBody.array 1 [0x800]).refs = [0x800] := rfl
  rw [hrefs]
  refine ⟨rfl, fun x hx => ?_, fun c o hc hne => ?_⟩
  · have k := hx 0x800 (ctor₁ (-1) 0x300) rfl (by decide)
    simp only [rd₆₂]; split
    · omega
    · rfl
  · by_cases h : c = 0x800
    · subst h
      have e : (V₆.addObj 0xa00 o₆).heap 0x800 = some (ctor₁ (-1) 0x300) := rfl
      rw [e] at hc; cases hc; decide
    · simp only [List.count_singleton, beq_iff_eq, Ne.symm h, ite_false, incIter] at hne
      exact absurd rfl hne

/-- The heap after the drop of `A₆`: `A₆` freed, the element back at `-1`. -/
def H₆' : LeanHeap := fun c =>
  if c = 0x500 then none else if c = 0x800 then some (ctor₁ (-1) 0x300) else V₆₂.heap c

theorem del₆ : Deletion V₆₂.heap 0x500 [0x500] H₆' where
  nodup := by decide
  head := rfl
  lifo := ⟨1, by decide⟩
  order := by
    intro i hi
    simp only [List.length_singleton, Nat.lt_one_iff] at hi; subst hi
    refine ⟨_, V₆₂_heap_A, ?_⟩
    simp [edgesFrom]
    decide
  freed := by
    intro c hc
    simp only [List.mem_singleton] at hc; subst hc; rfl
  survivors := by
    intro c o hc hcF
    have hc5 : c ≠ 0x500 := fun e => hcF (by simp [e])
    by_cases h8 : c = 0x800
    · subst h8; rw [V₆₂_heap_e] at hc; cases hc; exact ⟨-1, by decide, rfl⟩
    · have he : edgesFrom V₆₂.heap [0x500] c = 0 := by
        simp [edgesFrom, V₆₂_heap_A, arr, ObjBody.refs, ObjBody.fields, IsScalar, Ne.symm h8]
      exact ⟨o.1.rc, by rw [he]; rfl, by simp [H₆', hc5, h8, hc]⟩
  absent := by
    intro c hc
    simp only [H₆']
    split
    · rfl
    · split
      · next h8 => subst h8; rw [V₆₂_heap_e] at hc; cases hc
      · exact hc

/-- The bytes after the drop: the element's `m_rc` holds `-1` again. -/
def rd₆' : ByteReader := fun x =>
  if 0x800 ≤ x ∧ x < 0x804 then (rcBytes (-1))[x - 0x800]? else rd₆₂ x

/-- The view after the drop. -/
def V₆' : AllocView := { V₆₂ with heap := H₆', blocks := V₆₂.blocks.filter fun b => b.1 ∉ [0x500] }

theorem bytes₆ : DeletionBytes V₆₂.blocks V₆₂.heap H₆' [0x500] rd₆₂ rd₆' := by
  have changed : ∀ c o o', V₆₂.heap c = some o → H₆' c = some o' → o'.1.rc ≠ o.1.rc →
      c = 0x800 ∧ o' = ctor₁ (-1) 0x300 := by
    intro c o o' hc hc' hne
    by_cases h5 : c = 0x500
    · subst h5; cases hc'
    · by_cases h8 : c = 0x800
      · subst h8; cases hc'; exact ⟨rfl, rfl⟩
      · simp only [H₆', h5, h8, ite_false] at hc'; rw [hc] at hc'; cases hc'; exact absurd rfl hne
  refine ⟨fun x _ _ hrc => ?_, fun c o o' hc hc' hne => ?_⟩
  · have k := hrc 0x800 _ (ctor₁ (-1) 0x300) V₆₂_heap_e rfl (by decide)
    simp only [rd₆']; split
    · omega
    · rfl
  · obtain ⟨rfl, rfl⟩ := changed c o o' hc hc' hne
    decide

/-- A run of the shared path in the model, from `rd₆` (what the source reaches not
closed): the copy written into a fresh block at `0xa00`,
the element incremented, then `A₆` dropped, which frees `A₆` and takes
the element back to `-1`. -/
theorem run₆ : CopyExpandArray avoid₆ 0x500 false V₆ rd₆ (.ok (0xa00, V₆', rd₆')) := by
  refine ⟨(arr (-1) 0x800).1, 1, [0x800], rfl, ?_⟩
  refine ⟨⟨by decide, show (0xa00 : Nat) ≠ 0x300 by decide, by decide, fun c oc hc => ?_, fun q hq => by simp [V₆] at hq,
    fun b hb => ?_⟩, rd₆₁, fun x hx => ?_, by decide, ?_⟩
  · have hm := mem_of_lookup hc
    simp only [l₆, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with e | e <;> cases e <;> decide
  · simp only [V₆, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> decide
  · have hx' : ¬ (0xa00 ≤ x ∧ x < 0xa20) := by
      have : (copyArrayObj (arr (-1) 0x800).1 (expandCap 1 false) [0x800]).extent = 32 := by decide
      rw [this] at hx; omega
    simp only [rd₆₁, hx', ite_false]
  · exact ⟨V₆₂, rd₆₂, inc₆, _, V₆₂_heap_A, [0x500], H₆', del₆, rfl, bytes₆⟩

/-- and the whole-step fact for it. -/
example : ∃ L', GlobalInv V₆' (fun c => heldOf hl₆ c + single 0xa00 c - single 0x500 c) (L₆ ++ L') [] ∧
      GlobalExclusive V₆'.heap (fun c => heldOf hl₆ c + single 0xa00 c - single 0x500 c)
        (fun c => heldOf hl₆ c + single 0xa00 c - single 0x500 c) (L₆ ++ L') 0xa00 :=
  copy₆ run₆

/-! ## The value statements from the footprint alone generalize those from a consistent view

From a consistent view, the heap before the call is its own reader's
heap, read from the bytes before the call (`AllocView.WF`'s encoding),
and every object is at least a header long with its count in range, the
heap closed: `CopyArrayPreGlobal.valueAt_foot` and
`ArrayEnsureExclusivePreGlobal.valueAt_foot` give `CopyArrayPreGlobal.valueAt`
and `ArrayEnsureExclusivePreGlobal.valueAt`. -/

section Foot

variable {held own : Nat → Nat} {L : List InFlight} {D : List Nat} {a r : Nat} {expand : Bool}
  {V V' : AllocView} {rd rd' : ByteReader} {E : RuntimeEnv}

example {α : Type} [LeanRepr α] [LeanRepr.Local α] (hV : V.WF rd)
    (h : CopyArrayPreGlobal held own L D a expand V rd)
    (hc : CopyExpandArray E a expand V rd (.ok (r, V', rd'))) :
    (∀ xs : Array α, IsArray V.heap a xs →
      (∀ y ∈ L, ∀ b, y.src = some b → ¬ Reachable V.heap (· = a) b) →
      (r ⇝[rd'] xs) ∧ IsArray V'.heap r xs) ∧
    ∀ {β : Type} [LeanRepr β] [LeanRepr.Local β] (x : β) (p : Nat), p ≠ r →
      LeanRepr.boxed V.heap x p → ((V.heap p).isSome → single a p < held p) →
      (∀ y ∈ L, ∀ b, y.src = some b → ¬ Reachable V.heap (· = p) b) →
      (p ⇝[rd'] x) ∧ LeanRepr.boxed V'.heap x p := by
  have k := h.valueAt_foot (α := α) (fun c o hc => Obj.extent_ge (hV.1.objAt hc).2.1)
    (fun c o hc => Obj.rcRange (hV.1.objAt hc).2.1)
    (fun _ _ _ => CopyExpandArray.avoids_of_closed (fun c o hc => Obj.extent_ge (hV.1.objAt hc).2.1) (hV.1.2.1.reachClosed a) hc) hc
  exact ⟨fun xs hx hsta => k.1 xs V.heap hV.1.toView hx (fun _ _ => rfl) hsta,
    fun x p hpr hx hp hst => (k.2 x p V.heap hpr hV.1.toView hx (fun _ _ => rfl) hp hst).2⟩

example {α : Type} [LeanRepr α] [LeanRepr.Local α] (hV : V.WF rd)
    (h : ArrayEnsureExclusivePreGlobal held own L D a V rd)
    (he : ArrayEnsureExclusive E a V rd (.ok (r, V', rd'))) :
    (∀ xs : Array α, IsArray V.heap a xs →
      (∀ y ∈ L, ∀ b, y.src = some b → ¬ Reachable V.heap (· = a) b) →
      (r ⇝[rd'] xs) ∧ IsArray V'.heap r xs) ∧
    ∀ {β : Type} [LeanRepr β] [LeanRepr.Local β] (x : β) (p : Nat), p ≠ r →
      LeanRepr.boxed V.heap x p → ((V.heap p).isSome → single a p < held p) →
      (∀ y ∈ L, ∀ b, y.src = some b → ¬ Reachable V.heap (· = p) b) →
      (p ⇝[rd'] x) ∧ LeanRepr.boxed V'.heap x p := by
  have k := h.valueAt_foot (α := α) (fun c o hc => Obj.extent_ge (hV.1.objAt hc).2.1)
    (fun c o hc => Obj.rcRange (hV.1.objAt hc).2.1)
    (ArrayEnsureExclusive.avoids_of_closed (fun c o hc => Obj.extent_ge (hV.1.objAt hc).2.1) (fun _ _ _ => hV.1.2.1.reachClosed a) he) he
  exact ⟨fun xs hx hsta => k.1 xs V.heap hV.1.toView hx (fun _ _ => rfl) hsta,
    fun x p hpr hx hp hst => (k.2 x p V.heap hpr hV.1.toView hx (fun _ _ => rfl) hp hst).2⟩

end Foot

end LeanObjectModelTests.ArrayGlobal
