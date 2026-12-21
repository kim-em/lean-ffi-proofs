/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.GlobalInv

/-!
# The frees', copies' and `ensure_exclusive`'s domains over the global invariant

Non-vacuity of `FreeRightGlobal`, `CopySarrayPreGlobal` and
`SarrayEnsureExclusivePreGlobal`, on one heap: the invocation holds a
constructor `Q` to free, a multi-threaded `ByteArray` `A` (the
multi-threaded case of `xorInto`, which takes the copy path) and a
single-threaded exclusive `ByteArray` `B`; another thread is paused
mid-copy (`lean_copy_expand_array` between writing `c` into its fresh
result and incrementing it, `GlobalInv`'s tests' `paused` state), so
`c`'s count is behind its references. `RCSoundMT` fails, so each old
domain (`FreeRight`, `CopySarrayPre`, `SarrayEnsureExclusivePre`)
rejects the state; the new ones accept it, and `B` is exclusive in the
global sense.

And the reason for `StaleOnly`: a single-threaded count of 1 under
`GlobalInv` alone can hide a second reference, another thread's
acquisition whose increment is pending; `B` there is not
`GlobalExclusive`.
-/

namespace LeanObjectModelTests.GlobalDomains

open LeanObjectModel LeanObjectModelTests.GlobalInv

/-- A three-byte `ByteArray` at the count `rc`. -/
def bytes (rc : Int) : Obj := (⟨rc, 0, 1, Layout.tagScalarArray⟩, .sarray 3 [1, 2, 3])

/-- The constructor `Q` (at `0x600`), with no fields. -/
def Q : Obj := (⟨1, 8, 0, 0⟩, .ctor [] [])

/-- `A` (`0x500`) multi-threaded at `-1`, `B` (`0x700`) single-threaded
at 1, `Q`; the paused copy's fresh result (`0x100`), shared source
(`0x200`) and element `c` (`0x300`), `c` at `-2`: its edges from the
source and from the fresh result, whose increment is pending, and one
held reference less than that. -/
def l : List (Nat × Obj) :=
  [(0x500, bytes (-1)), (0x700, bytes 1), (0x600, Q),
    (0x100, (⟨1, 0, 0, Layout.tagArray⟩, .array 1 [0x300])),
    (0x200, (⟨2, 0, 0, Layout.tagArray⟩, .array 1 [0x300])),
    (0x300, (⟨-1, 8, 0, 0⟩, .ctor [] []))]

/-- The invocation holds `A`, `B` and `Q`; the copying thread holds its
fresh result and the source array twice. -/
def hl : List (Nat × Nat) := [(0x500, 1), (0x700, 1), (0x600, 1), (0x100, 1), (0x200, 2)]

/-- The invocation's references (those it may end). -/
def own : Nat → Nat := heldOf [(0x500, 1), (0x700, 1), (0x600, 1)]

/-- The transfer in flight: the copied element's increment. -/
def L : List InFlight := [.incPending 0x300]

def V : AllocView := ⟨.ofList l, [], [(0x500, 27), (0x700, 27), (0x600, 8)]⟩

theorem heap_A : V.heap 0x500 = some (bytes (-1)) := rfl

theorem heap_B : V.heap 0x700 = some (bytes 1) := rfl

theorem heap_Q : V.heap 0x600 = some Q := rfl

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
    · by_cases h3 : q = 0x600
      · subst h3; decide
      · simp [beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3]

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

/-! ## Frees -/

/-- The free of `Q` is outside `FreeRight`, -/
example : ¬ FreeRight V (heldOf hl) own 0x600 := fun h => not_rcSoundMT h.1.1

/-- and inside its restatement over the global invariant, from bytes
encoding the heap. -/
theorem freeRight {rd : ByteReader} (hV : V.WF rd) : FreeObjectPreGlobal V (heldOf hl) own L [] 0x600 rd :=
  ⟨⟨inv, own_le, by decide, staleOnly (by decide),
    ⟨8, by simp [V], hV.2.2.2.2 _ (by simp [V]), hV.soleBlock (by simp [V])⟩,
    Q, heap_Q, rfl⟩,
    Q, heap_Q, trivial, ⟨8, by simp [V]⟩, hV.1.objAt heap_Q⟩

/-- The invocation holds the one reference to `Q`, and its free keeps
the invariant, the copy's transfer still in the ledger. -/
example : GlobalExclusive V.heap (heldOf hl) own L 0x600 ∧
    GlobalInv (V.freeObj 0x600) (fun c => heldOf hl c - single 0x600 c)
      (L.filter fun x => x.src ≠ some 0x600) [] := by
  obtain ⟨rd, hV⟩ := wf
  refine ⟨(freeRight hV).1.exclusive, ?_⟩
  have hG := inv.1.freeOwned (op := Q) heap_Q rfl (by decide) (staleOnly (by decide)) rfl
  refine ⟨?_, fun _ h => by cases h⟩
  have e : (fun c => heldOf hl c + (Q.2.refs.count c - L.count (.stale 0x600 c)) - single 0x600 c) =
      fun c => heldOf hl c - single 0x600 c := funext fun c => by simp [Q, ObjBody.refs, ObjBody.fields]
  rw [e] at hG; exact hG

/-! ## The copy and `ensure_exclusive` -/

/-- What a drop of `A` reaches: `A` alone. -/
theorem reach_A {c : Nat} (h : Reachable V.heap (· = 0x500) c) : c = 0x500 := by
  induction h with
  | root h => exact h
  | edge _ ho hb ih =>
    subst ih; rw [heap_A] at ho; cases ho
    simp [bytes, ObjBody.refs, ObjBody.fields] at hb

/-- The objects of `l` are aligned and pairwise disjoint. -/
theorem layout : ∀ p ∈ l, ObjAddrOK p.1 p.2.extent ∧
    ∀ q ∈ l, p.1 ≠ q.1 → p.1 + p.2.extent ≤ q.1 ∨ q.1 + q.2.extent ≤ p.1 := by
  decide

/-- The drop of `A` that ends its copy is in its domain over the global
invariant, from bytes encoding the heap. -/
theorem dropPre {rd : ByteReader} (hV : V.WF rd) : DropPreGlobal (heldOf hl) own L [] 0x500 V rd := by
  refine ⟨inv, own_le, by decide, fun x hx c hc => ?_, fun c o _ ho => ?_,
    fun c o _ ho => hV.1.objAt ho, fun c o _ ho => (hV.1.objAt ho).rcBytes,
    fun c n _ hb => hV.2.2.2.2 _ hb, fun c n _ hb => hV.soleBlock hb, fun c hc o ho _ => ?_⟩
  · simp only [L, List.mem_singleton] at hx; subst hx
    refine ⟨fun ht => ?_, by simp [InFlight.src]⟩
    simp only [InFlight.target] at ht; subst ht
    exact absurd (reach_A hc.reachable) (by decide)
  · obtain ⟨k1, k2⟩ := layout (c, o) (LeanObjectModelTests.GlobalInv.mem_of_lookup ho)
    exact ⟨k1, fun d od _ hod hne => k2 (d, od) (LeanObjectModelTests.GlobalInv.mem_of_lookup hod) hne⟩
  · obtain rfl := reach_A hc
    rw [heap_A] at ho; cases ho
    exact ⟨by simp [AllocBacked, V, bytes, Obj.extent, Layout.sarrayDataOff, ObjHdr.elemSize,
      Layout.linearMarkMask], by unfold Packable; decide, fun _ _ => by simp [bytes]⟩

/-- The copy of `A` is outside `CopySarrayPre`, -/
example : ¬ CopySarrayPre (heldOf hl) own 0x500 3 V := fun h => not_rcSoundMT h.2.1.1

/-- and inside its restatement over the global invariant. -/
theorem copyPre {rd : ByteReader} (hV : V.WF rd) : CopySarrayPreGlobal (heldOf hl) own L [] 0x500 3 V rd :=
  ⟨⟨_, _, _, heap_A, hV.1.objAt heap_A, by decide, by decide⟩, dropPre hV⟩

/-- `lean_sarray_ensure_exclusive` of `A` (the copy path) and of `B`
(`B` returned as is) are outside `SarrayEnsureExclusivePre`, -/
example : ¬ SarrayEnsureExclusivePre (heldOf hl) own 0x500 V ∧
    ¬ SarrayEnsureExclusivePre (heldOf hl) own 0x700 V :=
  ⟨fun h => not_rcSoundMT h.1.1, fun h => not_rcSoundMT h.1.1⟩

/-- and inside its restatement over the global invariant, where `B` is
exclusive in the global sense: the invocation's reference is the only
one, with no transfer in flight on it. -/
example : ∃ rd, SarrayEnsureExclusivePreGlobal (heldOf hl) own L [] 0x500 V rd ∧
    SarrayEnsureExclusivePreGlobal (heldOf hl) own L [] 0x700 V rd ∧
    GlobalExclusive V.heap (heldOf hl) own L 0x700 := by
  obtain ⟨rd, hV⟩ := wf
  have hB : SarrayEnsureExclusivePreGlobal (heldOf hl) own L [] 0x700 V rd :=
    ⟨inv, own_le, by decide, _, _, _, heap_B,
      fun _ => ⟨staleOnly (by decide), by decide, (hV.1.objAt heap_B).rcBytes⟩,
      fun h => absurd rfl h⟩
  exact ⟨rd, ⟨inv, own_le, by decide, _, _, _, heap_A, fun h => absurd h (by decide),
    fun _ => copyPre hV⟩, hB, hB.exclusive heap_B rfl⟩

/-! ## Why `StaleOnly`: a count of 1 is not exclusivity under `GlobalInv` alone -/

/-- `B` at a single-threaded count of 1, held twice: by the invocation,
and by another thread whose acquisition is in flight, its increment
pending. The counts balance. -/
theorem racing : GlobalCount (.ofList [(0x700, bytes 1)]) (heldOf [(0x700, 2)])
    [.incPending 0x700] [] :=
  globalCount_of_check (by decide)

/-- The invocation owns a reference to `B`, whose count is 1, yet `B` is
not exclusive: another thread holds it, and an in-place update would
race with that thread's reads. `StaleOnly` rules this ledger out. -/
example : (LeanHeap.ofList [(0x700, bytes 1)]) 0x700 = some (bytes 1) ∧ (bytes 1).1.rc = 1 ∧
    1 ≤ heldOf [(0x700, 1)] 0x700 ∧
    ¬ GlobalExclusive (.ofList [(0x700, bytes 1)]) (heldOf [(0x700, 2)]) (heldOf [(0x700, 1)])
      [.incPending 0x700] 0x700 ∧
    ¬ StaleOnly [.incPending 0x700] 0x700 :=
  ⟨rfl, rfl, by decide, fun h => by have := h.2.2.1; revert this; decide,
    fun h => by have := h _ List.mem_cons_self rfl; simp [InFlight.src] at this⟩

/-! ## `ensure_exclusive` at count 1 reads only the count -/

/-- `rd` with the byte at `k` unreadable. -/
def blank (rd : ByteReader) (k : Nat) : ByteReader := fun x => if x = k then none else rd x

/-- `B`'s first payload byte unreadable (not yet written, say): `B` is no
longer encoded in the bytes, which the domain asked before it was split
by path, -/
example (rd : ByteReader) : ¬ ObjAt (blank rd 0x718) 0x700 (bytes 1) := fun h => by
  have := h.2.2.2.2.2 0 (by decide)
  simp [blank, Layout.sarrayDataOff] at this

/-- `rd` with only the four bytes of the count at `a` readable. -/
def countOnly (rd : ByteReader) (a : Nat) : ByteReader := fun x =>
  if a ≤ x ∧ x < a + 4 then rd x else none

/-- but `lean_sarray_ensure_exclusive` of `B`, which reads only `B`'s
`m_rc`, is in its domain over the global invariant, from bytes holding
nothing but that count, -/
example : ∃ rd, SarrayEnsureExclusivePreGlobal (heldOf hl) own L [] 0x700 V (countOnly rd 0x700) := by
  obtain ⟨rd, hV⟩ := wf
  have hb := (hV.1.objAt heap_B).rcBytes
  refine ⟨rd, inv, own_le, by decide, _, _, _, heap_B,
    fun _ => ⟨staleOnly (by decide), by decide, fun i hi => ?_⟩, fun h => absurd rfl h⟩
  have hi4 : i < 4 := by simpa [rcBytes_length] using hi
  have hin : 0x700 ≤ 0x700 + i ∧ 0x700 + i < 0x700 + 4 := ⟨by omega, by omega⟩
  simp only [countOnly, hin, and_self, ite_true]; exact hb i hi

/-- and outside it from bytes without the count: the count is read. -/
example : ¬ SarrayEnsureExclusivePreGlobal (heldOf hl) own L [] 0x700 V (fun _ => none) := by
  rintro ⟨-, -, -, hdr, cap, data, ho, hx, -⟩
  rw [heap_B] at ho; cases ho
  have := (hx rfl).2.2 0 (by decide)
  simp at this

/-- A string at 0x700, single-threaded at 1, held once. -/
def str : Obj := (⟨1, 0, 0, Layout.tagString⟩, .string 8 2 [104, 105])

theorem str_objAt : ObjAt (readerOf [(0x700, str)]) 0x700 str := by decide

/-- Bytes with only its count readable do not encode it, -/
example : ¬ ObjAt (countOnly (readerOf [(0x700, str)]) 0x700) 0x700 str := by decide

def strV : AllocView := ⟨.ofList [(0x700, str)], [], [(0x700, 40)]⟩

/-- but `lean_string_ensure_exclusive` of it is in its domain over the
global invariant, -/
example : StringEnsureExclusivePreGlobal (heldOf [(0x700, 1)]) (heldOf [(0x700, 1)]) [] []
    0x700 strV (countOnly (readerOf [(0x700, str)]) 0x700) :=
  ⟨⟨globalCount_of_check (by decide), fun _ h => by cases h⟩, fun _ => Nat.le_refl _, by decide,
    _, _, _, _, rfl, fun _ => ⟨StaleOnly.nil _, by decide, by decide⟩, fun h => absurd rfl h⟩

/-- and outside it from bytes holding another count (2) where `m_rc` is. -/
example : ¬ StringEnsureExclusivePreGlobal (heldOf [(0x700, 1)]) (heldOf [(0x700, 1)]) [] []
    0x700 strV (readerOf [(0x700, ((⟨2, 0, 0, Layout.tagString⟩, .string 8 2 [104, 105]) : Obj))]) := by
  rintro ⟨-, -, -, hdr, cap, len, data, ho, hx, -⟩
  have h₀ := Option.some.inj ((rfl : strV.heap 0x700 = some str).symm.trans ho)
  simp only [str, Prod.mk.injEq] at h₀
  obtain ⟨rfl, h₁⟩ := h₀
  cases h₁
  have := (hx rfl).2.2
  revert this; decide

end LeanObjectModelTests.GlobalDomains
