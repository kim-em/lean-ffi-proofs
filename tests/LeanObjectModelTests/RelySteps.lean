/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.GlobalInv

/-!
# A call among another thread's drop, on a small heap

Non-vacuity of `GRun.call` and `GRun.valueAt` with a drop by another
thread between the call's entry and its return. A shared `UInt64` box
`B` (at `0x40`, multi-threaded, count `-3`) is referenced by the call,
by its caller (whose reference protects it) and by a constructor `P`
(at `0x400`) that another thread holds. Between the call's entry and
its own step, the other thread drops `P`: the drop frees `P` and
decrements `B` to `-2` (`lean_dec_ref`, the deletion
included, in `DropPreGlobal`). The call then takes its own step, an
increment of `B` (`lean_inc_ref`), and returns. The ownership
discipline holds at entry (`discipline₀`: the caller's reference retains
the box); every step is in its domain over the global invariant and
obeys its step's rules (the other thread's drop consumes and changes
only what it reaches, through `P`), the run is a `GRun`, and the
theorems apply with no premise about the states after the steps: the
discipline and the global invariant at the end, the call's references
its entry ones plus the one it acquired, the relaxed frame condition on
the box, and a safely published reader sees `7`.

A negative test: from a state of the discipline in which the caller
alone holds the box, another thread's drop of it, which would free the
box and is no `Rely` step (`freeing_not_rely`), is rejected by
`OtherStep`'s consumption rule (`drop_caller_rejected`).
-/

namespace LeanObjectModelTests.RelySteps

open LeanObjectModel LeanObjectModelTests.GlobalInv

/-- The address profile these tests are stated at, as the other unit
tests' (`aarch64_va48`). -/
private abbrev A : AddrProfile := .aarch64_va48

/-- The box of `7`, with the count `rc`. -/
def box (rc : Int) : Obj := (⟨rc, 16, 0, 0⟩, .ctor [] (leBytes 8 7))

/-- The constructor `P`, whose one field is the box. -/
def P : Obj := (⟨1, 16, 1, 0⟩, .ctor [0x40] [])

def l₀ : List (Nat × Obj) := [(0x400, P), (0x40, box (-3))]

/-- At entry: `P`, held by the other thread, and the box, counting its
edge from `P`, the call's reference and its caller's. -/
def V₀ : AllocView := ⟨.ofList l₀, [], [(0x400, 16), (0x40, 16)]⟩

/-- The threads' references: the other thread's to `P`, the call's and
its caller's to the box. -/
def held₀ : Nat → Nat := heldOf [(0x400, 1), (0x40, 2)]

/-- The call's references. -/
def mine : Nat → Nat := heldOf [(0x40, 1)]

/-- The caller's reference, which protects the box. -/
def caller : Nat → Nat := heldOf [(0x40, 1)]

theorem wf₀ : ∃ rd, V₀.WF A rd := by
  obtain ⟨rd, h, hW⟩ := HeapListOK.encodes_within (A := A) (l := l₀) (by decide) (by decide)
  refine ⟨rd, h, List.nodup_nil, by simp [V₀], by decide, fun b hb => ?_, hW⟩
  have key : ∀ b ∈ V₀.blocks, ((LeanHeap.ofList l₀ b.1).any fun o => decide (o.extent ≤ b.2)) ∧
      (∀ p ∈ l₀, p.1 ≠ b.1 → b.1 + b.2 ≤ p.1 ∨ p.1 + p.2.extent ≤ b.1) ∧ ObjAddrOK A b.1 b.2 := by
    decide
  obtain ⟨k1, k2, k3⟩ := key b hb
  unfold AllocView.BlockOK
  refine ⟨?_, fun c oc hc hne => k2 (c, oc) (mem_of_lookup hc) hne, fun q hq => ?_, k3⟩
  · cases hH : LeanHeap.ofList l₀ b.1 with
    | none => rw [hH] at k1; cases k1
    | some o => rw [hH] at k1; exact ⟨o, hH, by simpa using k1⟩
  · simp [V₀] at hq

/-- What the drop of `P` can exhaust: `P` alone (the box has the call's
reference besides `P`'s edge). -/
theorem exhausts_eq {c : Nat} (h : DropExhausts V₀.heap 0x400 c) : c = 0x400 := by
  induction h with
  | @mk c o n R ho hn hR _ hle ih =>
    by_cases e : c = 0x400
    · exact e
    have key : ∀ p ∈ l₀, p.1 ≠ 0x400 → (rcKind p.2.1.rc).logical.all
        fun n => edgesFrom V₀.heap [0x400] p.1 + single 0x400 p.1 < n := by decide
    have k := key (c, o) (mem_of_lookup ho) e
    rw [hn] at k
    have hlt : edgesFrom V₀.heap [0x400] c + single 0x400 c < n := by simpa using k
    have hle' : n ≤ edgesFrom V₀.heap R c + single 0x400 c := hle
    have := edgesFrom_le_of_sub (H := V₀.heap) (S := [0x400]) hR (by decide)
      (fun b hb => by simp [ih b hb]) c
    omega

/-- The other thread's references (those it may end). -/
def other : Nat → Nat := heldOf [(0x400, 1)]

theorem other_le (q : Nat) : other q ≤ held₀ q := by
  simp only [other, held₀, heldOf, List.lookup]
  by_cases h1 : q = 0x400
  · subst h1; decide
  · have e1 : (q == 0x400) = false := beq_false_of_ne h1
    by_cases h2 : q = 0x40
    · subst h2; decide
    · have e2 : (q == 0x40) = false := beq_false_of_ne h2
      simp [e1, e2]

theorem pre {rd : ByteReader} (hV : V₀.WF A rd) : DropPreGlobal A held₀ other [] [] 0x400 V₀ rd := by
  refine ⟨⟨globalCount_of_check (by decide), fun _ h => by cases h⟩, other_le, by decide,
    DropLedgerOK.nil _ _, hV.dropCountWords rfl, hV.dropFrees fun c hc o ho => ?_⟩
  obtain rfl := exhausts_eq hc
  cases ho
  exact ⟨⟨16, by simp [V₀]⟩, by unfold Packable; decide, fun _ _ => by simp [P]⟩

/-- After the drop: the box at `-2`, `P` freed. -/
def l₁ : List (Nat × Obj) := [(0x40, box (-2))]

def H₁ : LeanHeap := .ofList l₁

theorem del : Deletion V₀.heap 0x400 [0x400] H₁ where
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
    simp only [l₀, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp at hcF
    · exact ⟨_, by decide, rfl⟩
  absent := by
    intro c hc
    by_cases h1 : c = 0x400
    · subst h1; cases hc
    · by_cases h2 : c = 0x40
      · subst h2; cases hc
      · have e1 : (c == 0x400) = false := beq_false_of_ne h1
        have e2 : (c == 0x40) = false := beq_false_of_ne h2
        simp [H₁, LeanHeap.ofList, l₁, List.lookup, e2]

/-- The bytes with the box's `m_rc` holding `rc`. -/
def setRcBytes (rd : ByteReader) (rc : Int) : ByteReader := fun x =>
  if 0x40 ≤ x ∧ x < 0x44 then (rcBytes rc)[x - 0x40]? else rd x

theorem setRcBytes_at (rd : ByteReader) (rc : Int) : BytesAt (setRcBytes rd rc) 0x40 (rcBytes rc) := by
  intro i hi
  have hi' : i < 4 := by simpa [rcBytes, leBytes] using hi
  simp only [setRcBytes, show 0x40 ≤ 0x40 + i ∧ 0x40 + i < 0x44 by omega, and_self, ↓reduceIte,
    Nat.add_sub_cancel_left]
  exact List.getElem?_eq_getElem hi

theorem setRcBytes_writes (rd : ByteReader) (rc : Int) : WritesOnly rd (setRcBytes rd rc) 0x40 4 := by
  intro x hx
  simp only [setRcBytes]
  split
  · omega
  · rfl

theorem bytes (rd : ByteReader) : DeletionBytes V₀.blocks V₀.heap H₁ [0x400] rd (setRcBytes rd (-2)) := by
  have changed : ∀ c o o', V₀.heap c = some o → H₁ c = some o' → o'.1.rc ≠ o.1.rc →
      c = 0x40 ∧ o' = box (-2) := by
    intro c o o' hc hc' hne
    by_cases h2 : c = 0x40
    · subst h2; cases hc'; exact ⟨rfl, rfl⟩
    · have e2 : (c == 0x40) = false := beq_false_of_ne h2
      simp [H₁, LeanHeap.ofList, l₁, List.lookup, e2] at hc'
  refine ⟨fun x _ _ hrc => ?_, fun c o o' hc hc' hne => ?_⟩
  · have k := hrc 0x40 (box (-3)) (box (-2)) rfl rfl (by decide)
    exact setRcBytes_writes rd (-2) x (by omega)
  · obtain ⟨rfl, rfl⟩ := changed c o o' hc hc' hne
    exact setRcBytes_at rd (-2)

def V₁ : AllocView := { V₀ with heap := H₁, blocks := V₀.blocks.filter fun b => b.1 ∉ [0x400] }

theorem drop (rd : ByteReader) : DecRef 0x400 V₀ rd (.ok (V₁, setRcBytes rd (-2))) :=
  ⟨P, rfl, ⟨[0x400], H₁, del, rfl, bytes rd⟩⟩

/-- The threads' references after the drop: the call's and its caller's. -/
theorem held₁ : (fun q => held₀ q + (fun _ => 0) q - single 0x400 q) = heldOf [(0x40, 2)] := by
  funext q
  simp only [held₀, heldOf, List.lookup, Nat.add_zero]
  by_cases h1 : q = 0x400
  · subst h1; decide
  · have e1 : (q == 0x400) = false := beq_false_of_ne h1
    simp [e1, single_ne h1]

/-- The heap after the call's increment: the box at `-3` again. -/
def H₂ : LeanHeap := .ofList [(0x40, box (-3))]

theorem setRc₁ : H₁.setRc 0x40 (incRefN (box (-2)).1.rc 1) = H₂ := by
  have e : incRefN (box (-2)).1.rc 1 = -3 := by decide
  rw [e]
  funext a
  by_cases h : a = 0x40
  · subst h; simp [LeanHeap.setRc, H₁, H₂, LeanHeap.ofList, l₁, box]
  · have hb : (a == 0x40) = false := beq_false_of_ne h
    simp [LeanHeap.setRc, H₁, H₂, LeanHeap.ofList, l₁, h, List.lookup, hb]

def V₂ : AllocView := { V₁ with heap := H₂ }

theorem inc (rd : ByteReader) : IncRefN 0x40 1 V₁ (setRcBytes rd (-2))
    (.ok (V₂, setRcBytes (setRcBytes rd (-2)) (-3))) := by
  refine ⟨box (-2), rfl, ?_, setRcBytes_writes _ _, ?_⟩
  · simp only [V₂]; rw [← setRc₁]; rfl
  · have e : incRefN (box (-2)).1.rc 1 = -3 := by decide
    show BytesAt _ _ (rcBytes (incRefN (box (-2)).1.rc 1))
    rw [e]; exact setRcBytes_at _ _

theorem held₂ : (fun q => heldOf [(0x40, 2)] q + (fun q => if q = 0x40 then 1 else 0) q - 0) =
    heldOf [(0x40, 3)] := by
  funext q
  simp only [heldOf, List.lookup, Nat.sub_zero]
  by_cases h : q = 0x40
  · subst h; decide
  · have e : (q == 0x40) = false := beq_false_of_ne h
    simp [e, h]

/-- The call's protected objects: the box's footprint at entry. -/
abbrev Q : Nat → Prop := Footprint V₀.heap 0x40

theorem footprint {a : Nat} (h : Q a) : a = 0x40 := by
  induction h with
  | root h => exact h.1
  | edge _ ho hb ih =>
    subst ih
    cases ho
    simp [box, ObjBody.refs, ObjBody.fields] at hb

theorem H₁_only (a : Nat) (h : (H₁ a).isSome) : a = 0x40 := by
  by_cases e : a = 0x40
  · exact e
  · have hb : (a == 0x40) = false := beq_false_of_ne e
    simp [H₁, LeanHeap.ofList, l₁, List.lookup, hb] at h

theorem H₂_only (a : Nat) (h : (H₂ a).isSome) : a = 0x40 := by
  by_cases e : a = 0x40
  · exact e
  · have hb : (a == 0x40) = false := beq_false_of_ne e
    simp [H₂, LeanHeap.ofList, List.lookup, hb] at h

/-- The run's states: entry, after the other thread's drop, after the
call's increment. -/
def s₀ (rd : ByteReader) : RunState := ⟨⟨V₀, rd, held₀, [], []⟩, mine⟩

def s₁ (rd : ByteReader) : RunState :=
  ⟨⟨V₁, setRcBytes rd (-2), fun q => held₀ q + (fun _ => 0) q - single 0x400 q, [], []⟩, mine⟩

def s₂ (rd : ByteReader) : RunState :=
  ⟨⟨V₂, setRcBytes (setRcBytes rd (-2)) (-3),
    fun q => (s₁ rd).g.held q + (fun q => if q = 0x40 then 1 else 0) q - (fun _ => 0) q, [], []⟩,
    fun q => mine q + (fun q => if q = 0x40 then 1 else 0) q - (fun _ => 0) q⟩

theorem s₁_held (rd : ByteReader) : (s₁ rd).g.held = heldOf [(0x40, 2)] := held₁

theorem s₂_held (rd : ByteReader) : (s₂ rd).g.held = heldOf [(0x40, 3)] := by
  show (fun q => (s₁ rd).g.held q + (fun q => if q = 0x40 then 1 else 0) q - (fun _ => 0) q) = _
  rw [s₁_held]; exact held₂

/-- The drop's skip ledger is empty: it frees `P`, and the box's count is
a tracked one, so no decrement is skipped. -/
theorem skips : DropSkips V₀.heap V₁.heap 0x400 [] := by
  refine .inr ⟨[0x400], del, by simp, fun c => ?_⟩
  simp only [List.count_nil, deletionSkipped]
  by_cases h1 : c = 0x400
  · subst h1; decide
  by_cases h2 : c = 0x40
  · subst h2; decide
  · have e1 : (c == 0x400) = false := beq_false_of_ne h1
    have e2 : (c == 0x40) = false := beq_false_of_ne h2
    simp [V₀, l₀, LeanHeap.ofList, List.lookup, e1, e2]

/-- The other thread's drop, between the call's entry and its step: an
`EnvPrim` step consuming the other thread's reference to `P`, which
changes only what that thread reaches (`P`, and the box through `P`'s
owning edge) and stores nothing. -/
theorem envStep {rd : ByteReader} (hV : V₀.WF A rd) :
    OtherStep A Q caller (single 0x400) (fun _ => 0) (s₀ rd) (s₁ rd) := by
  have hP : V₀.heap 0x400 = some P := rfl
  have hroot : (s₀ rd).mine 0x400 + caller 0x400 < (s₀ rd).g.held 0x400 := by
    show mine 0x400 + caller 0x400 < held₀ 0x400; decide
  refine ⟨.prim ⟨.decRef (L₂ := []) (pre hV) (drop rd) (by simp) skips, rfl, rfl, ?_⟩,
    fun q => ?_, rfl, fun x hx => .inr ?_, fun x o' y hx hy => ?_, fun x o ho hrc hx => ?_⟩
  · show GlobalInv V₁ (s₁ rd).g.held [] []
    rw [s₁_held]
    exact ⟨globalCount_of_check (l := l₁) (by decide), fun _ h => by cases h⟩
  · simp only [s₀, mine, caller, held₀, heldOf, List.lookup, List.count_nil, Nat.add_zero]
    by_cases h1 : q = 0x400
    · subst h1; decide
    · have e1 : (q == 0x400) = false := beq_false_of_ne h1
      by_cases h2 : q = 0x40
      · subst h2; decide
      · have e2 : (q == 0x40) = false := beq_false_of_ne h2
        simp [e1, e2, single_ne h1]
  · -- the drop changes only `P`, which the other thread holds, and the box `P` owns an edge to
    by_cases h1 : x = 0x400
    · subst h1; exact .root hroot
    by_cases h2 : x = 0x40
    · subst h2
      exact .edge (.root hroot) hP (by simp [s₀, P, ObjBody.refs, ObjBody.fields, IsScalar]) trivial
    · have e1 : (x == 0x400) = false := beq_false_of_ne h1
      have e2 : (x == 0x40) = false := beq_false_of_ne h2
      exact absurd (by simp [s₀, s₁, V₀, V₁, H₁, l₀, l₁, LeanHeap.ofList, List.lookup, e1, e2])
        (hx.resolve_right (Nat.lt_irrefl 0))
  · -- after the drop only the box is allocated, and it holds no reference
    obtain rfl := H₁_only x (by rw [show H₁ x = some o' from hx]; rfl)
    cases hx
    simp [box, ObjBody.refs, ObjBody.fields] at hy
  · -- the only single-threaded object it changes is `P`, which the call and its caller do not hold
    by_cases h1 : x = 0x400
    · subst h1; show mine 0x400 + caller 0x400 = 0; decide
    by_cases h2 : x = 0x40
    · subst h2; cases ho; exact absurd hrc (by decide)
    · have e1 : (x == 0x400) = false := beq_false_of_ne h1
      have e2 : (x == 0x40) = false := beq_false_of_ne h2
      simp [s₀, V₀, l₀, LeanHeap.ofList, List.lookup, e1, e2] at ho

/-- The box's count word after the drop is its own storage. -/
theorem apart₁ : V₁.CountApart 0x40 := by
  refine ⟨fun d od hd hne => absurd (H₁_only d (by rw [show H₁ d = some od from hd]; rfl)) hne, fun q hq => ?_,
    fun b hb hne => ?_⟩
  · simp [V₁, V₀] at hq
  · simp [V₁, V₀] at hb; subst hb; exact absurd rfl hne

theorem countWord (rd : ByteReader) : CountWordAt A V₁ (setRcBytes rd (-2)) 0x40 :=
  ⟨box (-2), rfl, by decide, by simp [RcRange, box, Layout.intMin, Layout.intMax],
    setRcBytes_at rd (-2), by decide, fun _ => apart₁⟩

theorem incApart : IncCountApart V₁ 0x40 := fun _ _ _ => apart₁

/-- The call's own step: the increment of the box, in its domain. It
records no skipped increment, and changes no single-threaded object of
`Q` (the box is multi-threaded). -/
theorem ownStep (rd : ByteReader) :
    OwnStep A Q (fun _ => 0) (fun q => if q = 0x40 then 1 else 0) (s₁ rd) (s₂ rd) := by
  have hL : (s₁ rd).g.L ++ List.replicate (incSkipped (box (-2)).1.rc 1) (.skippedInc 0x40) = [] :=
    show ([] : List InFlight) ++ _ = [] by decide
  refine ⟨⟨?_, rfl, rfl, ?_⟩, fun c o hc ho h => ?_, fun q => Nat.zero_le _, rfl⟩
  · have hp := Prim.incRefN (s := (s₁ rd).g) (fun h => by cases h) rfl
      (by simp [RcRange, box, Layout.intMin, Layout.intMax]) (countWord rd) incApart (by decide) (inc rd)
    rw [hL] at hp
    exact hp
  · show GlobalInv V₂ (s₂ rd).g.held [] []
    rw [s₂_held]
    exact ⟨globalCount_of_check (l := [(0x40, box (-3))]) (by decide), fun _ h => by cases h⟩
  · obtain rfl := footprint hc; cases ho; exact absurd h (by decide)

/-- The run: the other thread's drop, the call's increment, the return. -/
theorem run {rd : ByteReader} (hV : V₀.WF A rd) :
    GRun (OwnStep A Q) (OtherStep A Q caller) (fun q => (fun _ => 0) q + (fun _ => 0) q)
      (fun q => (fun q => if q = 0x40 then 1 else 0) q + (fun _ => 0) q) (s₀ rd) (s₂ rd) :=
  .env (envStep hV) (.own (ownStep rd) (.done _))

/-- The ownership discipline at the call's entry: the global invariant;
the call's and the caller's references to the box among the threads',
nothing pending; the box allocated, multi-threaded, and retained by the
caller's reference; no single-threaded object in `Q`. -/
theorem discipline₀ (rd : ByteReader) : Discipline Q caller (s₀ rd) where
  inv := show GlobalInv V₀ (heldOf [(0x400, 1), (0x40, 2)]) [] [] from
    ⟨globalCount_of_check (l := l₀) (by decide), fun _ h => by cases h⟩
  committed q := by
    simp only [s₀, mine, caller, held₀, heldOf, List.lookup, List.count_nil, Nat.add_zero]
    by_cases h1 : q = 0x400
    · subst h1; decide
    · have e1 : (q == 0x400) = false := beq_false_of_ne h1
      by_cases h2 : q = 0x40
      · subst h2; decide
      · have e2 : (q == 0x40) = false := beq_false_of_ne h2
        simp [e1, e2]
  present a ha := by obtain rfl := footprint ha; rfl
  skipped _ _ _ _ h := by cases h
  retained a o ha _ _ := by obtain rfl := footprint ha; exact .root ⟨ha, by decide⟩
  owned a o ha ho h := by obtain rfl := footprint ha; cases ho; exact absurd h (by decide)

/-- A reader holding the box's tag byte and payload. -/
def view : ByteReader := fun x =>
  if x = 0x47 then some 0 else if 0x48 ≤ x ∧ x < 0x50 then (leBytes 8 7)[x - 0x48]? else none

theorem footOf₂ : H₂.footOf 0x40 = H₂ := by
  funext a
  unfold LeanHeap.footOf
  by_cases h : a = 0x40
  · subst h
    have hf : Footprint H₂ 0x40 0x40 := Reachable.root ⟨rfl, by decide⟩
    simp [hf]
  · have : H₂ a = none := by
      cases hH : H₂ a with
      | none => rfl
      | some o => exact absurd (H₂_only a (by rw [hH]; rfl)) h
    split <;> simp [this]

theorem published : SafelyPublished A H₂ 0x40 view := by
  unfold SafelyPublished; rw [footOf₂]
  exact EncodesViewList.toView (S := [0x40]) (by decide) (by decide) fun _ h => .inl (by simp [h])

theorem boxed₀ : LeanRepr.boxed V₀.heap (7 : UInt64) 0x40 :=
  ⟨by decide, (box (-3)).1, rfl, rfl, rfl⟩

/-- The theorems apply, with the other thread's drop between the call's
entry and its return, from the discipline at entry and with no premise
about the states after the steps: the discipline and the global
invariant at the end; the call's references are its entry one plus the
one it acquired, and among the threads'; the run is a `Rely` step on the
box; and the box still reads `7`, multi-threaded with the call's
reference. -/
example : ∃ rd, Discipline Q caller (s₂ rd) ∧ GlobalInv V₂ (heldOf [(0x40, 3)]) [] [] ∧
    (s₂ rd).mine 0x40 = 2 ∧ (∀ q, (s₂ rd).mine q + caller q ≤ (s₂ rd).g.held q) ∧
    Rely Q caller V₀.heap H₂ ∧ ValueAt A view 0x40 (7 : UInt64) ∧ (box (-3)).1.rc < 0 ∧
    (box (-3)).1.rc ≠ 1 := by
  obtain ⟨rd, hV⟩ := wf₀
  obtain ⟨hd, hI, hle, -, hr⟩ := (run hV).call (discipline₀ rd)
  obtain ⟨hv, -, hk⟩ := (run hV).valueAt (discipline₀ rd) (fun _ h => h) boxed₀ published
  have hI' : GlobalInv V₂ (heldOf [(0x40, 3)]) [] [] := by
    have : GlobalInv V₂ (s₂ rd).g.held [] [] := hI
    rwa [s₂_held] at this
  have hm : (s₂ rd).mine 0x40 = 2 := by simp [s₂, mine, heldOf]
  obtain ⟨k1, k2, -⟩ := hk (by decide) _ _ rfl rfl (by decide) (by decide)
  exact ⟨rd, hd, hI', hm, hle, hr, hv, k1, k2⟩

/-! ## A step the rules reject

The caller alone holds the box (its count `-1`), the call none. Another
thread's drop of it would be the final one and free the box, which
`Rely` forbids; the state is one of the discipline, and the step's
consumption rule rejects any step of another thread that consumes the
caller's reference. -/

def lNeg : List (Nat × Obj) := [(0x40, box (-1))]

/-- The caller's reference to the box, and nothing else. -/
def sNeg (rd : ByteReader) : RunState :=
  ⟨⟨⟨.ofList lNeg, [], [(0x40, 16)]⟩, rd, heldOf [(0x40, 1)], [], []⟩, fun _ => 0⟩

theorem lNeg_only (a : Nat) (h : (LeanHeap.ofList lNeg a).isSome) : a = 0x40 := by
  by_cases e : a = 0x40
  · exact e
  · have hb : (a == 0x40) = false := beq_false_of_ne e
    simp [LeanHeap.ofList, lNeg, List.lookup, hb] at h

/-- The state is one of the discipline: the caller retains the box. -/
theorem disciplineNeg (rd : ByteReader) : Discipline Q caller (sNeg rd) where
  inv := show GlobalInv ⟨.ofList lNeg, [], [(0x40, 16)]⟩ (heldOf [(0x40, 1)]) [] [] from
    ⟨globalCount_of_check (l := lNeg) (by decide), fun _ h => by cases h⟩
  committed q := by
    simp only [sNeg, caller, heldOf, List.lookup, List.count_nil, Nat.add_zero, Nat.zero_add]
    by_cases h : q = 0x40
    · subst h; decide
    · have e : (q == 0x40) = false := beq_false_of_ne h
      simp [e]
  present a ha := by obtain rfl := footprint ha; rfl
  skipped _ _ _ _ h := by cases h
  retained a o ha _ _ := by obtain rfl := footprint ha; exact .root ⟨ha, by decide⟩
  owned a o ha ho h := by obtain rfl := footprint ha; cases ho; exact absurd h (by decide)

/-- Freeing the box is not a `Rely` step for the caller. -/
theorem freeing_not_rely (rd : ByteReader) {H' : LeanHeap} (h : H' 0x40 = none) :
    ¬ Rely Q caller (sNeg rd).g.V.heap H' := by
  intro hr
  have hs := (hr 0x40 (Reachable.root ⟨rfl, by decide⟩)).1
  unfold SameShape at hs
  rw [h] at hs
  cases hs

/-- No step of another thread consumes the caller's reference: the
drop that would free the box is not an `OtherStep`. -/
theorem drop_caller_rejected (rd : ByteReader) {p : Nat → Nat} {s' : RunState} :
    ¬ OtherStep A Q caller (single 0x40) p (sNeg rd) s' := by
  intro h
  have := h.2.1 0x40
  simp [sNeg, caller, heldOf, List.lookup] at this

/-! ## Skipped increments are of untracked counts (`Prim.skipsUntracked`) -/

/-- The call's own increment records no skip, which `Prim.skipsUntracked`
derives rather than assumes. -/
example (rd : ByteReader) : SkipsUntracked (s₁ rd).g.L (s₂ rd).g.L (s₂ rd).g.V.heap :=
  (ownStep rd).1.1.skipsUntracked

/-- `incRefN_le_stickyDrop`'s hypothesis is satisfiable: `lean_inc_ref` of
a frozen count (`LEAN_RC_STICKY`) skips its increment, and leaves the
count there. -/
example : 0 < incSkipped Layout.rcSticky 1 ∧ incRefN Layout.rcSticky 1 ≤ Layout.rcStickyDrop :=
  have h : 0 < incSkipped Layout.rcSticky 1 := by decide
  ⟨h, incRefN_le_stickyDrop (by simp [RcRange, Layout.rcSticky, Layout.intMin, Layout.intMax]) h⟩

/-- An unstuck multi-threaded count's increment skips nothing. -/
example : incSkipped (-3) 1 = 0 := by decide

end LeanObjectModelTests.RelySteps
