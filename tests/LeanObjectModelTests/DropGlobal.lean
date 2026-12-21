/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.GlobalInv

/-!
# A drop's domain over the global invariant, on a small heap

Non-vacuity of `DropPreGlobal` and of its facts: a thread drops its
reference to a constructor `P`, whose children are a shared `UInt64`
box, which the thread still holds, and an object `c` that another
thread, paused mid-transfer, is copying (`lean_copy_expand_array`
between writing `c` into its fresh result and incrementing it, the
state `GlobalInv`'s tests call `paused`). The pending increment is
about `c`, which the drop reaches but whose count it cannot exhaust:
the source array still holds a reference to it. `RCSoundMT` fails
there, so `DropPre` does not hold; `DropPreGlobal` does. The drop frees
`P` and decrements the box and `c`; the global invariant holds after
it, with the transfer still in its ledger, `P` is unreferenced, and the
box's value is read from the bytes after the drop.
-/

namespace LeanObjectModelTests.DropGlobal

open LeanObjectModel LeanObjectModelTests.GlobalInv

/-- The address profile these tests are stated at: `aarch64_va48`, whose
top (`2 ^ 48`) is the bound the tests were written against. -/
private abbrev A : AddrProfile := .aarch64_va48

/-- A box of `7`, with the count `rc`. -/
def box (rc : Int) : Obj := (⟨rc, 16, 0, 0⟩, .ctor [] (leBytes 8 7))

/-- The copied object `c` (at `0x300`), multi-threaded at `rc`. -/
def cobj (rc : Int) : Obj := (⟨rc, 8, 0, 0⟩, .ctor [] [])

/-- The constructor `P` (at `0x400`), whose fields are the box (at
`0x40`) and `c`. -/
def P : Obj := (⟨1, 24, 2, 0⟩, .ctor [0x40, 0x300] [])

/-- `P`; the box at count 2 (the edge from `P` and a thread's
reference); the copy's fresh result (`0x100`) and shared source array
(`0x200`), each with `c` as its element; and `c` at `-2`, counting its
edges from `P` and the source, the fresh result's not yet. -/
def l : List (Nat × Obj) :=
  [(0x400, P), (0x40, box 2),
    (0x100, (⟨1, 0, 0, Layout.tagArray⟩, .array 1 [0x300])),
    (0x200, (⟨2, 0, 0, Layout.tagArray⟩, .array 1 [0x300])),
    (0x300, cobj (-2))]

/-- The dropping thread holds `P` and the box; the copying thread holds
its fresh result and the source array twice. -/
def hl : List (Nat × Nat) := [(0x400, 1), (0x40, 1), (0x100, 1), (0x200, 2)]

/-- The dropping invocation's references (those it may end). -/
def own : Nat → Nat := heldOf [(0x400, 1), (0x40, 1)]

/-- The transfer in flight: the copied element's increment. -/
def L : List InFlight := [.incPending 0x300]

def V : AllocView := ⟨.ofList l, [], [(0x400, 24), (0x40, 16), (0x300, 8)]⟩

theorem heap_P : V.heap 0x400 = some P := rfl

theorem heap_box : V.heap 0x40 = some (box 2) := rfl

theorem heap_c : V.heap 0x300 = some (cobj (-2)) := rfl

theorem inv : GlobalInv V (heldOf hl) L [] :=
  ⟨globalCount_of_check (by decide), fun _ h => by cases h⟩

/-- `RCSoundMT` fails, the copied element's count behind its edges, so
the drop is outside `DropPre`. -/
example : ¬ DropPre (heldOf hl) own 0x400 V := by
  rintro ⟨⟨⟨S, hS, hb⟩, -⟩, -⟩
  have := hb 0x300 _ 2 rfl (by decide)
  rw [edgesFrom_support hS ⟨by decide, fun a ha => lookup_isSome_mem (l := l) ha⟩] at this
  revert this; decide

/-- What the drop can reach: `P`, the box and `c`. -/
theorem reach {c : Nat} (h : Reachable V.heap (· = 0x400) c) :
    c = 0x400 ∨ c = 0x40 ∨ c = 0x300 := by
  induction h with
  | root h => exact .inl h
  | edge _ ho hb ih =>
    rcases ih with rfl | rfl | rfl
    · rw [heap_P] at ho; cases ho
      simp [P, ObjBody.refs, ObjBody.fields, IsScalar] at hb
      exact .inr hb
    · rw [heap_box] at ho; cases ho
      simp [box, ObjBody.refs, ObjBody.fields] at hb
    · rw [heap_c] at ho; cases ho
      simp [cobj, ObjBody.refs, ObjBody.fields] at hb

theorem own_le (q : Nat) : own q ≤ heldOf hl q := by
  simp only [own, heldOf, hl, List.lookup]
  by_cases h1 : q = 0x400
  · subst h1; decide
  · by_cases h2 : q = 0x40
    · subst h2; decide
    · have e1 : (q == 0x400) = false := beq_false_of_ne h1
      have e2 : (q == 0x40) = false := beq_false_of_ne h2
      simp [e1, e2]

/-- The only object whose count the drop can exhaust is `P`: the box
and `c` each have a second counted reference, from a thread or from the
source array, so `P`'s edge alone does not exhaust them. -/
theorem exhausts_eq {c : Nat} (h : DropExhausts V.heap 0x400 c) : c = 0x400 := by
  induction h with
  | @mk c o n R ho hn hR _ hle ih =>
    by_cases e : c = 0x400
    · exact e
    have key : ∀ p ∈ l, p.1 ≠ 0x400 → (rcKind p.2.1.rc).logical.all
        fun n => edgesFrom V.heap [0x400] p.1 + single 0x400 p.1 < n := by decide
    have k := key (c, o) (mem_of_lookup ho) e
    rw [hn] at k
    have hlt : edgesFrom V.heap [0x400] c + single 0x400 c < n := by simpa using k
    have hle' : n ≤ edgesFrom V.heap R c + single 0x400 c := hle
    have := edgesFrom_le_of_sub (H := V.heap) (S := [0x400]) hR (by decide)
      (fun b hb => by simp [ih b hb]) c
    omega

theorem not_exhausts : ¬ DropExhausts V.heap 0x400 0x300 := fun h => by
  have := exhausts_eq h; omega

/-- The objects of `l` are aligned and pairwise disjoint. -/
theorem layout : ∀ p ∈ l, ObjAddrOK A p.1 p.2.extent ∧
    ∀ q ∈ l, p.1 ≠ q.1 → p.1 + p.2.extent ≤ q.1 ∨ q.1 + q.2.extent ≤ p.1 := by
  decide

/-- The drop is in the domain over the global invariant, from bytes
encoding the heap. -/
theorem pre {rd : ByteReader} (hV : V.WF A rd) : DropPreGlobal A (heldOf hl) own L [] 0x400 V rd := by
  refine ⟨inv, own_le, by decide, fun x hx c hc => ?_, hV.dropCountWords rfl,
    hV.dropFrees fun c hc o ho => ?_⟩
  · simp only [L, List.mem_singleton] at hx; subst hx
    refine ⟨fun ht => ?_, by simp [InFlight.src]⟩
    simp only [InFlight.target] at ht; subst ht
    exact absurd hc not_exhausts
  · -- what the drop can free is `P` alone
    obtain rfl := exhausts_eq hc
    rw [heap_P] at ho; cases ho
    exact ⟨⟨24, by simp [V]⟩, by unfold Packable; decide, fun _ _ => by simp [P]⟩

/-- Some bytes encode the heap, and the view's blocks are its objects'. -/
theorem wf : ∃ rd, V.WF A rd := by
  obtain ⟨rd, h, hW⟩ := HeapListOK.encodes_within (A := A) (l := l) (by decide) (by decide)
  refine ⟨rd, h, List.nodup_nil, by simp [V], by decide, fun b hb => ?_, hW⟩
  have key : ∀ b ∈ V.blocks, ((LeanHeap.ofList l b.1).any fun o => decide (o.extent ≤ b.2)) ∧
      (∀ p ∈ l, p.1 ≠ b.1 → b.1 + b.2 ≤ p.1 ∨ p.1 + p.2.extent ≤ b.1) ∧ ObjAddrOK A b.1 b.2 := by
    decide
  obtain ⟨k1, k2, k3⟩ := key b hb
  unfold AllocView.BlockOK
  refine ⟨?_, fun c oc hc hne => k2 (c, oc) (mem_of_lookup hc) hne, fun q hq => ?_, k3⟩
  · cases hH : LeanHeap.ofList l b.1 with
    | none => rw [hH] at k1; cases k1
    | some o => rw [hH] at k1; exact ⟨o, hH, by simpa using k1⟩
  · simp [V] at hq

/-- The heap after the drop: `P` freed, the box at count 1, `c` at `-1`
(the paused copy of `GlobalInv`'s tests, `l₁`). -/
def l' : List (Nat × Obj) := (0x40, box 1) :: l₁

def H' : LeanHeap := .ofList l'

theorem H'_eq {c : Nat} (h1 : c ≠ 0x400) (h2 : c ≠ 0x40) (h3 : c ≠ 0x300) :
    H' c = V.heap c := by
  have e1 : (c == 0x400) = false := beq_false_of_ne h1
  have e2 : (c == 0x40) = false := beq_false_of_ne h2
  have e3 : (c == 0x300) = false := beq_false_of_ne h3
  simp only [H', V, LeanHeap.ofList, l', l, l₁, List.lookup, e1, e2, e3]

theorem del : Deletion V.heap 0x400 [0x400] H' where
  nodup := by decide
  head := rfl
  lifo := ⟨1, by decide⟩
  order := by
    intro i hi
    simp only [List.length_singleton, Nat.lt_one_iff] at hi; subst hi
    refine ⟨P, rfl, ?_⟩
    simp [edgesFrom]
    decide
  freed := by
    intro c hc
    simp only [List.mem_singleton] at hc; subst hc; rfl
  survivors := by
    intro c o hc hcF
    have hm := mem_of_lookup hc
    simp only [l, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp at hcF
    all_goals exact ⟨_, by decide, rfl⟩
  absent := by
    intro c hc
    by_cases h1 : c = 0x400
    · subst h1; rw [heap_P] at hc; cases hc
    · by_cases h2 : c = 0x40
      · subst h2; rw [heap_box] at hc; cases hc
      · by_cases h3 : c = 0x300
        · subst h3; rw [heap_c] at hc; cases hc
        · rw [H'_eq h1 h2 h3, hc]

/-- The bytes after the drop: the box's `m_rc` holds 1, `c`'s `-1`. -/
def rd' (rd : ByteReader) : ByteReader := fun x =>
  if 0x40 ≤ x ∧ x < 0x44 then (rcBytes 1)[x - 0x40]?
  else if 0x300 ≤ x ∧ x < 0x304 then (rcBytes (-1))[x - 0x300]? else rd x

theorem bytes (rd : ByteReader) : DeletionBytes V.blocks V.heap H' [0x400] rd (rd' rd) := by
  have changed : ∀ c o o', V.heap c = some o → H' c = some o' → o'.1.rc ≠ o.1.rc →
      (c = 0x40 ∧ o' = box 1) ∨ (c = 0x300 ∧ o' = cobj (-1)) := by
    intro c o o' hc hc' hne
    by_cases h1 : c = 0x400
    · subst h1; cases hc'
    · by_cases h2 : c = 0x40
      · subst h2; cases hc'; exact .inl ⟨rfl, rfl⟩
      · by_cases h3 : c = 0x300
        · subst h3; cases hc'; exact .inr ⟨rfl, rfl⟩
        · rw [H'_eq h1 h2 h3, hc] at hc'; cases hc'; exact absurd rfl hne
  refine ⟨fun x _ _ hrc => ?_, fun c o o' hc hc' hne => ?_⟩
  · have k1 := hrc 0x40 (box 2) (box 1) rfl rfl (by decide)
    have k2 := hrc 0x300 (cobj (-2)) (cobj (-1)) rfl rfl (by decide)
    simp only [rd']
    split
    · omega
    · split
      · omega
      · rfl
  · rcases changed c o o' hc hc' hne with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · intro i hi
      have hi' : i < 4 := by simpa [rcBytes, leBytes] using hi
      simp only [rd', show 0x40 ≤ 0x40 + i ∧ 0x40 + i < 0x44 by omega, and_self, ↓reduceIte,
        Nat.add_sub_cancel_left]
      exact List.getElem?_eq_getElem hi
    · intro i hi
      have hi' : i < 4 := by simpa [rcBytes, leBytes] using hi
      simp only [rd', show ¬ (0x40 ≤ 0x300 + i ∧ 0x300 + i < 0x44) by omega,
        show 0x300 ≤ 0x300 + i ∧ 0x300 + i < 0x304 by omega, and_self, ↓reduceIte,
        Nat.add_sub_cancel_left]
      exact List.getElem?_eq_getElem hi

/-- The view after the drop. -/
def V' : AllocView := { V with heap := H', blocks := V.blocks.filter fun b => b.1 ∉ [0x400] }

theorem drop (rd : ByteReader) : DecRef 0x400 V rd (.ok (V', rd' rd)) :=
  ⟨P, rfl, ⟨[0x400], H', del, rfl, bytes rd⟩⟩

theorem boxed₀ : LeanRepr.boxed V.heap (7 : UInt64) 0x40 :=
  ⟨by decide, (box 2).1, rfl, rfl, rfl⟩

/-- The facts apply: the global invariant holds after the drop, the
transfer still in its ledger; `P` was held only through the dropped
reference, and its global count after the drop is zero; and the box,
which the thread still holds, is read as `7` from the bytes after the
drop, which wrote its count. -/
example : ∃ rd, V.WF A rd ∧ DecRef 0x400 V rd (.ok (V', rd' rd)) ∧
    (∃ L₂, GlobalInv V' (fun c => heldOf hl c - single 0x400 c) (L ++ L₂) []) ∧
    heldOf hl 0x400 = single 0x400 0x400 ∧
    (∀ S', Support V'.heap S' → ∃ L₂, (edgesFrom V'.heap S' 0x400 : Int) +
      (heldOf hl 0x400 - single 0x400 0x400 : Nat) + ledgerAt (L ++ L₂) 0x400 = 0) ∧
    ValueAt A (rd' rd) 0x40 (7 : UInt64) ∧ LeanRepr.boxed V'.heap (7 : UInt64) 0x40 := by
  obtain ⟨rd, hV⟩ := wf
  obtain ⟨L₂, -, hG, -, hfr⟩ := (pre hV).decRef (drop rd)
  obtain ⟨h1, -, h3⟩ := hfr 0x400 (by simp [heap_P]) rfl
  obtain ⟨hv, hb⟩ := (pre hV).valueAt hV (drop rd) boxed₀ (by decide)
    (fun y hy b hs => by simp only [L, List.mem_singleton] at hy; subst hy; cases hs)
  exact ⟨rd, hV, drop rd, ⟨L₂, hG⟩, h1, fun S' hS' => ⟨L₂, h3 S' hS'⟩, hv, hb⟩

/-- The state after the drop, computed directly: `P` gone, the box at
count 1 held once, `c` at `-1`, the copy still paused, its transfer the
only entry. Once its increment commits, the counts are sound again. -/
example : GlobalCount H' (heldOf [(0x40, 1), (0x100, 1), (0x200, 2)]) L [] ∧
    RCSoundMT (H'.setRc 0x300 (-2)) (heldOf [(0x40, 1), (0x100, 1), (0x200, 2)]) := by
  have h : GlobalCount H' (heldOf [(0x40, 1), (0x100, 1), (0x200, 2)])
      ([] ++ List.replicate 1 (.incPending 0x300)) [] :=
    globalCount_of_check (by decide)
  have hr : rawCount (-2) = some 2 := by decide
  exact ⟨h, (h.commitInc (o := cobj (-1)) rfl (m := 1) (by decide)
    (fun m' h' => by rw [hr] at h'; cases h'; rfl)).rcSoundMT_nil⟩

/-- A constructor whose one field is the box. -/
def P₀ : Obj := (⟨1, 16, 1, 0⟩, .ctor [0x40] [])

/-- The dropping thread's state alone, `P₀` and the box with nothing in
flight. -/
def V₀ : AllocView := ⟨.ofList [(0x400, P₀), (0x40, box 2)], [], [(0x400, 16), (0x40, 16)]⟩

/-- Some bytes encode it, and its blocks are its objects'. -/
theorem wf₀ : ∃ rd, V₀.WF A rd := by
  obtain ⟨rd, h, hW⟩ :=
    HeapListOK.encodes_within (A := A) (l := [(0x400, P₀), (0x40, box 2)]) (by decide) (by decide)
  refine ⟨rd, h, List.nodup_nil, by simp [V₀], by decide, fun b hb => ?_, hW⟩
  have key : ∀ b ∈ V₀.blocks,
      ((LeanHeap.ofList [(0x400, P₀), (0x40, box 2)] b.1).any fun o => decide (o.extent ≤ b.2)) ∧
      (∀ p ∈ [(0x400, P₀), (0x40, box 2)], p.1 ≠ b.1 →
        b.1 + b.2 ≤ p.1 ∨ p.1 + p.2.extent ≤ b.1) ∧ ObjAddrOK A b.1 b.2 := by
    decide
  obtain ⟨k1, k2, k3⟩ := key b hb
  unfold AllocView.BlockOK
  refine ⟨?_, fun c oc hc hne => k2 (c, oc) (mem_of_lookup hc) hne, fun q hq => ?_, k3⟩
  · cases hH : LeanHeap.ofList [(0x400, P₀), (0x40, box 2)] b.1 with
    | none => rw [hH] at k1; cases k1
    | some o => rw [hH] at k1; exact ⟨o, hH, by simpa using k1⟩
  · simp [V₀] at hq

/-- `DropPreGlobal` with an empty ledger gives `DropPre`. -/
example : DropPre (heldOf [(0x400, 1), (0x40, 1)]) own 0x400 V₀ := by
  obtain ⟨rd, hV⟩ := wf₀
  apply DropPreGlobal.toDropPre_nil (rd := rd)
  refine ⟨⟨globalCount_of_check (by decide), fun _ h => by cases h⟩, fun q => Nat.le_refl _,
    by decide, DropLedgerOK.nil _ _, hV.dropCountWords rfl, hV.dropFrees fun c hc o ho => ?_⟩
  have hc' : c = 0x400 ∨ c = 0x40 := by
    have hR := hc.reachable
    clear ho hc
    induction hR with
    | root h => exact .inl h
    | edge _ ho' hb ih =>
      rcases ih with rfl | rfl
      · have : V₀.heap 0x400 = some P₀ := rfl
        rw [this] at ho'; cases ho'
        simp [P₀, ObjBody.refs, ObjBody.fields, IsScalar] at hb
        exact .inr hb
      · have : V₀.heap 0x40 = some (box 2) := rfl
        rw [this] at ho'; cases ho'
        simp [box, ObjBody.refs, ObjBody.fields] at hb
  rcases hc' with rfl | rfl <;> cases ho <;>
    exact ⟨⟨16, by simp [V₀]⟩, by unfold Packable; decide, fun _ _ => by simp [P₀, box]⟩

/-! ## From the footprint alone

The drop above, from bytes that encode only what the drop reads and the
box's footprint: `P`, the box and `c`'s count word. The copy's arrays at
`0x100` and `0x200` are not in them, so they encode no consistent view
of the heap (`AllocView.WF`). The thread reads the box through its own
heap, holding only the box at a count it last saw, 5: its count has
moved since, but not its shape. `DropPreGlobal.valueAt_foot` still reads
the box after the drop. -/

/-- The bytes `rd` restricted to `P`, the box and `c`'s count word. -/
def rdF (rd : ByteReader) : ByteReader := fun x =>
  if (0x400 ≤ x ∧ x < 0x418) ∨ (0x40 ≤ x ∧ x < 0x50) ∨ (0x300 ≤ x ∧ x < 0x304) then rd x
  else none

theorem rdF_eq {rd : ByteReader} {x : Nat}
    (h : (0x400 ≤ x ∧ x < 0x418) ∨ (0x40 ≤ x ∧ x < 0x50) ∨ (0x300 ≤ x ∧ x < 0x304)) :
    rdF rd x = rd x := by
  simp only [rdF, h, ite_true]

/-- The restricted bytes encode no consistent view: the source array's
header is not in them. -/
theorem rdF_not_wf (rd : ByteReader) : ¬ V.WF A (rdF rd) := fun h => by
  have k := (h.1.objAt (show V.heap 0x100 = some (⟨1, 0, 0, Layout.tagArray⟩, .array 1 [0x300])
    from rfl)).2.2.1 0 (by simp [hdrBytes, rcBytes, leBytes])
  simp only [rdF] at k
  split at k
  · omega
  · cases k

/-- The drop is in its domain from the restricted bytes. -/
theorem preF {rd : ByteReader} (hV : V.WF A rd) :
    DropPreGlobal A (heldOf hl) own L [] 0x400 V (rdF rd) := by
  have hp := pre hV
  refine ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, fun c hc => ?_, fun c hc o ho => ?_⟩
  · have hc' : c = 0x400 ∨ c = 0x40 ∨ c = 0x300 := by
      rcases hc with rfl | ⟨b, ob, hb, hob, hm⟩
      · exact .inl rfl
      · obtain rfl := exhausts_eq hb
        rw [heap_P] at hob; cases hob
        simp [P, ObjBody.refs, ObjBody.fields, IsScalar] at hm
        exact .inr hm
    obtain ⟨o, ho, h1, h2, h3, h4, h5⟩ := hp.2.2.2.2.1 c hc
    refine ⟨o, ho, h1, h2, Agree.bytesAt (fun x hx1 hx2 => rdF_eq ?_) h3, h4, h5⟩
    rw [rcBytes_length] at hx2
    omega
  · obtain rfl := exhausts_eq hc
    obtain ⟨hoa, rest⟩ := hp.2.2.2.2.2 _ hc o ho
    rw [heap_P] at ho; cases ho
    have he : P.extent = 24 := by decide
    exact ⟨hoa.frame fun x h1 h2 => rdF_eq (by rw [he] at h2; omega), rest⟩

/-- The reading thread's heap: the box, at the count it last saw. -/
def Ht : LeanHeap := .ofList [(0x40, box 5)]

/-- The box is read after the drop, through the thread's heap, from bytes
that encode no consistent view. -/
example : ∃ rd, ¬ V.WF A rd ∧ DropPreGlobal A (heldOf hl) own L [] 0x400 V rd ∧
    EncodesView A Ht (· = 0x40) rd ∧ ∃ rd'', DecRef 0x400 V rd (.ok (V', rd'')) ∧
    EncodesView A Ht (· = 0x40) rd'' ∧ ValueAt A rd'' 0x40 (7 : UInt64) ∧
    LeanRepr.boxed V'.heap (7 : UInt64) 0x40 := by
  obtain ⟨rd, hV⟩ := wf
  have hF := preF hV
  have hHt : Ht 0x40 = some (box 5) := rfl
  have hEt : EncodesView A Ht (· = 0x40) (rdF rd) := by
    obtain ⟨rdt, hEt⟩ := (encodes_ofList_exists (A := A) (l := [(0x40, box 5)]) (by decide)).mpr (by decide)
    refine hEt.toView_of_footAt fun c oc _ hc => ?_
    have hm := mem_of_lookup hc
    simp only [List.mem_singleton, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    have hoa := hV.1.objAt heap_box
    have k : FootAt (rdF rd) 0x40 (box 2) := FootAt.of_agree_body' hoa hoa.footAt
      fun y h1 h2 => rdF_eq (by have : (box 2).extent = 16 := (by decide); omega)
    exact k
  have hxt : LeanRepr.boxed Ht (7 : UInt64) 0x40 := ⟨by decide, (box 5).1, rfl, rfl, rfl⟩
  have hH : ∀ c, Reachable Ht (· = 0x40) c → SameShape Ht V.heap c := fun c hc => by
    obtain rfl := hc.eq_of_leaf hHt rfl
    unfold SameShape; rw [hHt, heap_box]; rfl
  obtain ⟨hE', hv, hb⟩ := hF.valueAt_foot (drop (rdF rd)) hEt hxt hH (by decide)
    (fun y hy b hs => by simp only [L, List.mem_singleton] at hy; subst hy; cases hs)
  exact ⟨rdF rd, rdF_not_wf rd, hF, hEt, rd' (rdF rd), drop (rdF rd), hE', hv, hb⟩

end LeanObjectModelTests.DropGlobal
