/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.GlobalInv
import LeanObjectModelTests.ArrayGlobal
import LeanObjectModelTests.Mark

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

Regression tests for the discipline's scope: a state with another
thread's array copy paused (an edge's increment pending, `Paused`) is in
it, and a third thread's drop of the element there meets the consumption
rules; a multi-threaded object retained through an object outside `Q`
(`Retain`); an object on the deletion worklist is not protected
(`Deleting`); a store of a persistent object no thread holds meets the
store rule (`Persistent`); another thread's `lean_mark_mt` with a
sticky reset, its ledger's correction, and the discipline's clause on
corrections of `Q` (`Reset`); another thread's `Ref.set` (`lean_st_ref_swap`) on a
persistent global ref unrelated to the protected box, an
`EnvStepP.write` and a `Rely` step, its publication premise, and a
same-pointer swap's per-slot transfers (`RefSet`); the slot lifecycles,
and a pending task outside the invariant; and the call's own steps
reaching only what it holds (`OwnReach`).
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
def s₀ (rd : ByteReader) : RunState := ⟨⟨V₀, rd, held₀, [], [], [], [], [], [], []⟩, mine,
    fun _ => False, fun _ => False, none⟩

def s₁ (rd : ByteReader) : RunState :=
  ⟨⟨V₁, setRcBytes rd (-2), fun q => held₀ q + (fun _ => 0) q - single 0x400 q, [], [], [], [], [], [], []⟩, mine,
      fun _ => False, fun _ => False, none⟩

def s₂ (rd : ByteReader) : RunState :=
  ⟨⟨V₂, setRcBytes (setRcBytes rd (-2)) (-3),
    fun q => (s₁ rd).g.held q + (fun q => if q = 0x40 then 1 else 0) q - (fun _ => 0) q, [], [], [], [], [], [], []⟩,
    fun q => mine q + (fun q => if q = 0x40 then 1 else 0) q - (fun _ => 0) q,
        fun _ => False, fun _ => False, none⟩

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
    OtherStep A [] Q caller (single 0x400) (fun _ => 0) (s₀ rd) (s₁ rd) := by
  have hP : V₀.heap 0x400 = some P := rfl
  have hroot : (s₀ rd).mine 0x400 + caller 0x400 < (s₀ rd).g.held 0x400 := by
    show mine 0x400 + caller 0x400 < held₀ 0x400; decide
  refine ⟨.prim ⟨.decRef (L₂ := []) (pre hV) (drop rd) (by simp) skips, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl⟩,
    RunState.notCall_of_nil rfl rfl fun q => ?_, RunState.notPending_of_nil rfl rfl fun q => ?_, rfl,
    fun x hx => .inr (.inl (Accessible.other_of_nil rfl rfl (fun _ => rfl) ?_)), fun x o' y hx hy => ?_,
    fun x o ho hrc hx => ?_, fun x o o' y ho ho' hlt _ _ => absurd hlt (by
      rw [Prim.no_gain (.decRef (L₂ := []) (pre hV) (drop rd) (by simp) skips) ho ho' y]
      exact Nat.lt_irrefl _), rfl, rfl, (fun _ h => by rcases h with h | h <;> cases h),
      OtherStep.staleRule_of fun _ _ _ _ => rfl,
    fun _ h => absurd h (GState.not_reserved_nil rfl _), fun _ h => absurd h (GState.not_reserved_nil rfl _),
    fun _ hw _ => absurd hw (by rw [GState.writers_nil rfl]; exact List.not_mem_nil), rfl, .inl rfl, GState.PendKept.of_nil rfl, fun _ _ => rfl⟩
  · show GlobalInv V₁ (s₁ rd).g.held [] []
    rw [s₁_held]
    exact ⟨globalCount_of_check (l := l₁) (by decide), fun _ h => by cases h⟩
  · simp only [s₀, mine, caller, held₀, heldOf, List.lookup]
    by_cases h1 : q = 0x400
    · subst h1; decide
    · have e1 : (q == 0x400) = false := beq_false_of_ne h1
      by_cases h2 : q = 0x40
      · subst h2; decide
      · have e2 : (q == 0x40) = false := beq_false_of_ne h2
        simp [e1, e2, single_ne h1]
  · simp only [s₀, mine, caller, held₀, heldOf, List.lookup]
    by_cases h1 : q = 0x400
    · subst h1; decide
    · have e1 : (q == 0x400) = false := beq_false_of_ne h1
      by_cases h2 : q = 0x40
      · subst h2; decide
      · have e2 : (q == 0x40) = false := beq_false_of_ne h2
        simp [e1, e2, single_ne h1]
  · -- the drop changes only `P`, which the other thread holds, and the box `P` owns an edge to
    by_cases h1 : x = 0x400
    · subst h1; exact .root (.inl hroot)
    by_cases h2 : x = 0x40
    · subst h2
      exact .edge (.root (.inl hroot)) hP (by simp [s₀, P, ObjBody.refs, ObjBody.fields, IsScalar]) trivial
    · have e1 : (x == 0x400) = false := beq_false_of_ne h1
      have e2 : (x == 0x40) = false := beq_false_of_ne h2
      exact absurd (by simp [s₀, s₁, V₀, V₁, H₁, l₀, l₁, LeanHeap.ofList, List.lookup, e1, e2])
        ((hx.resolve_right (Nat.lt_irrefl 0)).heap_of_absent
          (by simp [s₀, V₀, l₀, LeanHeap.ofList, List.lookup, e1, e2]))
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
theorem envPrim₂ (rd : ByteReader) :
    EnvPrim A (fun _ => 0) (fun q => if q = 0x40 then 1 else 0) (s₁ rd).g (s₂ rd).g := by
  have hL : (s₁ rd).g.L ++ List.replicate (incSkipped (box (-2)).1.rc 1) (.skippedInc 0x40) = [] :=
    show ([] : List InFlight) ++ _ = [] by decide
  refine ⟨?_, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl⟩
  · have hp := Prim.incRefN (s := (s₁ rd).g) (fun h => by cases h) rfl
      (by simp [RcRange, box, Layout.intMin, Layout.intMax]) (countWord rd) incApart (by decide) (inc rd)
    rw [hL] at hp
    exact hp
  · show GlobalInv V₂ (s₂ rd).g.held [] []
    rw [s₂_held]
    exact ⟨globalCount_of_check (l := [(0x40, box (-3))]) (by decide), fun _ h => by cases h⟩

theorem ownStep (rd : ByteReader) :
    OwnStep A [] Q caller (fun _ => 0) (fun q => if q = 0x40 then 1 else 0) (s₁ rd) (s₂ rd) := by
  refine .prim (envPrim₂ rd) (fun c o hc ho h => ?_) (fun q => Nat.zero_le _) rfl (fun x hx => ?_)
    rfl rfl (GState.callIdle_nil rfl)
  · obtain rfl := footprint hc; cases ho; exact absurd h (by decide)
  · -- it changes and acquires only the box, which the call holds
    have hx' : x = 0x40 := by
      rcases hx with hx | hx
      · by_cases h₁ : (H₁ x).isSome
        · exact H₁_only x h₁
        · have h₂ : (H₂ x).isSome := by
            cases e : H₂ x with
            | none =>
              exact absurd (show H₂ x = H₁ x by rw [e]; cases e' : H₁ x <;> simp_all) hx
            | some _ => rfl
          exact H₂_only x h₂
      · by_cases e : x = 0x40
        · exact e
        · simp [e] at hx
    subst hx'
    exact .inr (.root (.inl (show 0 < mine 0x40 + caller 0x40 by decide)))

/-- The increment as a primitive step of the call's (`OwnPrimStep`, its
operand the box, which the call holds), and the run of it alone
accounted with no invariant asked (`TRun.accounting_prim`). -/
example (rd : ByteReader) : ∃ tr c p d,
    ARun (OwnStep A [] Q caller) (fun _ _ _ _ => False) tr c p d (s₁ rd) (s₂ rd) := by
  have h : OwnPrimStep A Q caller (fun _ => 0) (fun q => if q = 0x40 then 1 else 0)
      (s₁ rd) (s₂ rd) := by
    refine ⟨envPrim₂ rd, fun c o hc ho h => ?_, fun q => Nat.zero_le _, rfl, fun _ x hx => ?_,
      rfl, rfl, GState.callIdle_nil rfl⟩
    · obtain rfl := footprint hc; cases ho; exact absurd h (by decide)
    · have : x = 0x40 := Classical.byContradiction fun e => by simp [e] at hx
      subst this; exact .root (.inl (show 0 < mine 0x40 + caller 0x40 by decide))
  obtain ⟨d, hd⟩ := (TRun.own (env := fun _ _ _ _ => False) h (.done _)).accounting_prim
  exact ⟨_, _, _, d, hd⟩

/-- The run: the other thread's drop, the call's increment, the return. -/
theorem run {rd : ByteReader} (hV : V₀.WF A rd) :
    GRun (OwnStep A [] Q caller) (OtherStep A [] Q caller) (fun q => (fun _ => 0) q + (fun _ => 0) q)
      (fun q => (fun q => if q = 0x40 then 1 else 0) q + (fun _ => 0) q) (s₀ rd) (s₂ rd) :=
  .env (envStep hV) (.own (ownStep rd) (.done _))

/-- The ownership discipline at the call's entry: the global invariant;
the call's and the caller's references to the box among the threads',
nothing pending; the box allocated, multi-threaded, and retained by the
caller's reference; no single-threaded object in `Q`. -/
theorem discipline₀ (rd : ByteReader) : Discipline Q caller (s₀ rd) where
  noCallLoan _ h := by cases h
  inv := show GlobalInv V₀ (heldOf [(0x400, 1), (0x40, 2)]) [] [] from
    ⟨globalCount_of_check (l := l₀) (by decide), fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => by
    simp only [s₀, mine, caller, held₀, heldOf, List.lookup]
    by_cases h1 : q = 0x400
    · subst h1; decide
    · have e1 : (q == 0x400) = false := beq_false_of_ne h1
      by_cases h2 : q = 0x40
      · subst h2; decide
      · have e2 : (q == 0x40) = false := beq_false_of_ne h2
        simp [e1, e2]
  committed := RunState.committed_of_nil rfl fun q => by
    simp only [s₀, mine, caller, held₀, heldOf, List.lookup]
    by_cases h1 : q = 0x400
    · subst h1; decide
    · have e1 : (q == 0x400) = false := beq_false_of_ne h1
      by_cases h2 : q = 0x40
      · subst h2; decide
      · have e2 : (q == 0x40) = false := beq_false_of_ne h2
        simp [e1, e2]
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList l₀
  present a ha := by obtain rfl := footprint ha; rfl
  notDeleting _ _ h := by cases h
  retained a o ha _ _ := by obtain rfl := footprint ha; exact .root (by decide)
  owned a o ha ho h := by obtain rfl := footprint ha; cases ho; exact absurd h (by decide)
  staleSource _ _ h := absurd h (by simp [s₀])
  deletions := .empty rfl rfl
  tokens := ⟨fun _ h => (by cases h), fun _ h => (by rcases h with h | h <;> cases h)⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  pendingEdge := .of_nil (by simp [s₀]) fun _ _ => by simp [s₀]
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne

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
  ⟨⟨⟨.ofList lNeg, [], [(0x40, 16)]⟩, rd, heldOf [(0x40, 1)], [], [], [], [], [], [], []⟩, fun _ => 0,
      fun _ => False, fun _ => False, none⟩

theorem lNeg_only (a : Nat) (h : (LeanHeap.ofList lNeg a).isSome) : a = 0x40 := by
  by_cases e : a = 0x40
  · exact e
  · have hb : (a == 0x40) = false := beq_false_of_ne e
    simp [LeanHeap.ofList, lNeg, List.lookup, hb] at h

/-- The state is one of the discipline: the caller retains the box. -/
theorem disciplineNeg (rd : ByteReader) : Discipline Q caller (sNeg rd) where
  noCallLoan _ h := by cases h
  inv := show GlobalInv ⟨.ofList lNeg, [], [(0x40, 16)]⟩ (heldOf [(0x40, 1)]) [] [] from
    ⟨globalCount_of_check (l := lNeg) (by decide), fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => by
    simp only [sNeg, caller, heldOf, List.lookup, Nat.zero_add]
    by_cases h : q = 0x40
    · subst h; decide
    · have e : (q == 0x40) = false := beq_false_of_ne h
      simp [e]
  committed := RunState.committed_of_nil rfl fun q => by
    simp only [sNeg, caller, heldOf, List.lookup, Nat.zero_add]
    by_cases h : q = 0x40
    · subst h; decide
    · have e : (q == 0x40) = false := beq_false_of_ne h
      simp [e]
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList lNeg
  present a ha := by obtain rfl := footprint ha; rfl
  notDeleting _ _ h := by cases h
  retained a o ha _ _ := by obtain rfl := footprint ha; exact .root (by decide)
  owned a o ha ho h := by obtain rfl := footprint ha; cases ho; exact absurd h (by decide)
  staleSource _ _ h := absurd h (by simp [sNeg])
  deletions := .empty rfl rfl
  tokens := ⟨fun _ h => (by cases h), fun _ h => (by rcases h with h | h <;> cases h)⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  pendingEdge := .of_nil (by simp [sNeg]) fun _ _ => by simp [sNeg]
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne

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
    ¬ OtherStep A [] Q caller (single 0x40) p (sNeg rd) s' := by
  intro h
  have := h.notCall 0x40
  simp [sNeg, caller, heldOf, List.lookup, GState.markHeld] at this
  omega

/-! ## A paused array copy elsewhere (a pending increment on an edge)

`ArrayGlobal.lean`'s heap: another thread is paused mid-copy, its fresh
result's (`0x100`) edge to the element `0x300` written and its increment
pending, with no thread holding `0x300`. The call holds the
single-threaded `B` (`0x700`), its caller the multi-threaded `A`
(`0x500`), protecting `A`'s element `0x800`. The pending increment is no
held reference but the fresh result's edge's, so the ledger attributes it
to that edge (`edgeInc 0x100 0x300`, the fresh result private to the
copier, `Discipline.pendingEdge`), and the state is in the discipline.
Left unattributed (`ArrayGlobal.L`, `incPending 0x300`: a held
reference's acquisition in progress), the discipline's committedness
rejects it: no thread holds the reference it would be. The caller
retains `0x800` through `A`, which is outside `Q`. -/

namespace Paused

open LeanObjectModelTests.ArrayGlobal (arr leaf)

/-- The caller's reference, to `A`. -/
def hf : Nat → Nat := heldOf [(0x500, 1)]

/-- The call's reference, to `B`. -/
def mine : Nat → Nat := heldOf [(0x700, 1)]

/-- The caller protects `A`'s element. -/
abbrev Q : Nat → Prop := (· = 0x800)

/-- The copy's pending increment, attributed to the fresh result's edge. -/
def L : List InFlight := [.edgeInc 0x100 0x300]

/-- The copier's record: copying `0x200` into its fresh `0x100` (one slot,
stored, its increment outstanding), parking its references to both. -/
def W : EdgeWriter := ⟨0x100, .copy 0x200, 1, 1, [0]⟩

/-- The operations in flight: the copier's. -/
def P : List PendingOp := [.writer W]

def s : RunState := ⟨⟨ArrayGlobal.V, fun _ => none, heldOf ArrayGlobal.hl, L, [], [], [], [], [], P⟩, mine,
    fun _ => False, fun _ => False, none⟩

theorem inv : GlobalInv ArrayGlobal.V (heldOf ArrayGlobal.hl) L [] :=
  ⟨globalCount_of_check (l := ArrayGlobal.l) (hl := ArrayGlobal.hl) (L := L) (by decide),
    fun _ h => by cases h⟩

/-- Nothing refers to the fresh result, the copier's private object. -/
theorem fresh_not_visible {l : List (Nat × Obj)} {held : Nat → Nat} {mine' : Nat → Nat}
    (hl : ∀ p ∈ l, p.2.2.refs.count 0x100 = 0)
    (h1 : (LeanHeap.ofList l) 0x100 = some (⟨1, 0, 0, Layout.tagArray⟩, .array 1 [0x300]))
    (hm : mine' 0x100 + hf 0x100 = 0) {V : AllocView} (hV : V.heap = LeanHeap.ofList l)
    {rd : ByteReader} {L' : List InFlight} {pe : List PendingOp} {mt ht : Nat × Nat → Prop} {cw : Option Nat} :
    ¬ Visible hf ⟨⟨V, rd, held, L', [], [], [], [], [], pe⟩, mine', mt, ht, cw⟩ 0x100 := by
  intro h
  cases h with
  | root h =>
    rcases h with h | ⟨⟨o, ho, h2, -⟩, -⟩
    · simp only at h; omega
    · simp only [hV] at ho; rw [h1] at ho; cases ho; exact absurd h2 (by decide)
  | edge _ hy hlt _ =>
    simp only [hV] at hy
    rw [hl _ (mem_of_lookup hy)] at hlt; exact absurd hlt (Nat.not_lt_zero _)

/-- The copier's record is the ledger's `edgeInc` entry's, and well formed:
its fresh result holds the stored slot, one reference, no edge to it. -/
theorem pendingEdges {l : List (Nat × Obj)} {held : Nat → Nat} {mine' : Nat → Nat}
    (hl : ∀ p ∈ l, p.2.2.refs.count 0x100 = 0)
    (h1 : (LeanHeap.ofList l) 0x100 = some (⟨1, 0, 0, Layout.tagArray⟩, .array 1 [0x300]))
    (h2 : (LeanHeap.ofList l) 0x200 = some (⟨2, 0, 0, Layout.tagArray⟩, .array 1 [0x300]))
    (hm : mine' 0x100 + hf 0x100 = 0) (hh : held 0x100 = 1) {V : AllocView}
    (hV : V.heap = LeanHeap.ofList l) {rd : ByteReader} :
    PendingEdgesWF hf ⟨⟨V, rd, held, L, [], [], [], [], [], P⟩, mine', fun _ => False, fun _ => False, none⟩ := by
  have hsw : ∀ k, k < 1 → GState.slotWord ⟨V, rd, held, L, [], [], [], [], [], P⟩ 0x100 k = 0x300 := by
    intro k hk
    obtain rfl : k = 0 := by omega
    simp [GState.slotWord, hV, h1, ObjBody.elems]
  have hw : GState.writers ⟨V, rd, held, L, [], [], [], [], [], P⟩ = [W] := rfl
  refine ⟨fun r a => ?_, by rw [hw]; decide, fun w hw' => ?_, fun w hw' => ?_⟩
  · simp only [GState.writerEntries, hw, W, List.flatMap_cons, List.flatMap_nil, List.map_cons,
      List.map_nil, List.append_nil, hsw 0 (by decide)]
    rfl
  · rw [hw, List.mem_singleton] at hw'
    subst hw'
    refine ⟨⟨_, 1, [0x300], by simp only [hV]; exact h1, rfl, by decide, by decide⟩, List.not_mem_nil,
      GState.not_reserved_nil rfl _, fun z => by simp [L], by decide,
      fun k hk => by
        simp only [W, List.mem_singleton] at hk
        subst hk; exact ⟨by decide, by show ¬ IsScalar (GState.slotWord _ 0x100 0); rw [hsw 0 (by decide)]; decide⟩,
      hh, fun o ho => by
        change V.heap 0x100 = some o at ho
        rw [hV, h1] at ho; cases ho; rfl,
      (by decide : ∀ x ∈ L, x.target = 0x100 → x.src.isSome ∨ 0 ≤ x.weight),
      fun y hy => by
        cases hy
        exact ⟨by simp only [hV, h2]; rfl, fun z => by simp [L]⟩,
      (fun v h => nomatch h), fun k hk => ?_⟩
    simp only [W, List.mem_singleton] at hk
    subst hk
    refine ⟨0x200, .inr rfl, _, by simp only [hV]; exact h2, ?_⟩
    show L.count _ + L.count _ < List.count (GState.slotWord _ 0x100 0) [0x300]
    rw [hsw 0 (by decide)]
    simp [L]
  · rw [hw, List.mem_singleton] at hw'
    subst hw'
    exact fresh_not_visible hl h1 hm hV

/-- The committedness with the copier's parked references (`W.parked`). -/
theorem committed_of {held : Nat → Nat} {s : RunState} (hm : s.g.marks = []) (hp : s.g.pend = P)
    (hL : s.g.L = L) (hmine : s.mine = mine) (hh : s.g.held = held)
    (h : ∀ q, mine q + hf q + W.parked q ≤ held q) (q : Nat) :
    s.mine q + hf q + s.g.markHeld q + s.g.pendHeld q + s.g.L.count (.incPending q) ≤ s.g.held q := by
  have hpq : s.g.pendHeld q = W.parked q := by simp [GState.pendHeld, hp, P, PendingOp.parked]
  rw [GState.markHeld_nil hm, hpq, hL, hmine, hh,
    show L.count (.incPending q) = 0 by simp [L]]
  have := h q; omega

/-- The copier's record, an edge writer, has no acquisition, and its source,
its lender, is an array off the deletion list. -/
theorem pendWF_of {s : RunState} (hp : s.g.pend = P) (hL : s.g.L = L)
    (h2 : s.g.V.heap 0x200 = some (⟨2, 0, 0, Layout.tagArray⟩, .array 1 [0x300])) (hD : s.g.D = [])
    (hdl : s.g.dels = [] := by rfl) (hmk : s.g.marks = [] := by rfl) :
    s.g.PendingWF :=
  ⟨fun a => by simp [hL, L, GState.pendAcq, hp, P, PendingOp.acquires],
    fun op h => by
      rw [hp, P, List.mem_singleton] at h; subst h
      intro y hy
      simp only [EdgeWriter.nodes, W, List.mem_singleton] at hy
      subst hy
      exact ⟨by rw [hD]; exact List.not_mem_nil, _, _, _, h2⟩,
    by rw [GState.releasers, hp, hdl, hmk]; exact List.nodup_nil, by rw [hdl]; exact fun _ h => (nomatch h),
    by rw [hmk]; exact fun _ h => nomatch h⟩

/-- The references held cover the call's, the caller's and the copier's
parked ones, given the copier's fresh result `0x100` one and its source
`0x200` two. -/
theorem held_pend {held : Nat → Nat} (h1 : held 0x100 = 1) (h2 : 1 ≤ held 0x200)
    (h5 : 1 ≤ held 0x500) (h7 : 1 ≤ held 0x700) (q : Nat) : mine q + hf q + W.parked q ≤ held q := by
  simp only [mine, hf, heldOf, List.lookup, W, EdgeWriter.parked]
  by_cases a : q = 0x100
  · subst a; simp; omega
  by_cases b : q = 0x200
  · subst b; simp; omega
  by_cases c : q = 0x500
  · subst c; simp; omega
  by_cases d : q = 0x700
  · subst d; simp; omega
  simp [a, b, beq_false_of_ne c, beq_false_of_ne d]

theorem held_ge (q : Nat) : mine q + hf q ≤ heldOf ArrayGlobal.hl q := by
  simp only [mine, hf, heldOf, ArrayGlobal.hl, List.lookup]
  by_cases h1 : q = 0x500
  · subst h1; decide
  · by_cases h2 : q = 0x700
    · subst h2; decide
    · simp [beq_false_of_ne h1, beq_false_of_ne h2]

theorem discipline : Discipline Q hf s where
  noCallLoan _ h := by cases h with | head => rfl | tail _ h => cases h
  inv := inv
  markHeld_le := RunState.markHeld_le_of_nil rfl Paused.held_ge
  committed := committed_of rfl rfl rfl rfl rfl (held_pend rfl (by decide) (by decide) (by decide))
  pendWF := pendWF_of rfl rfl rfl rfl
  pendPublic := GState.pendPublic_of_marks
  ledgerWF := GState.ledgerWF_of_clean rfl
  winNotQ _ _ _ _ h := by simp [s, P] at h
  sharedClosed := GState.sharedClosed_of_ofList _
  present a ha := by subst ha; rfl
  notDeleting _ _ h := by cases h
  retained a o ha _ _ := by
    subst ha
    exact .edge (.root (by decide)) (LeanHeap.stable_eq_some ArrayGlobal.heap_A) (by decide) trivial
  owned a o ha ho h := by subst ha; cases ho; exact absurd h (by decide)
  staleSource _ _ h := absurd h (by simp [s, L])
  deletions := .empty rfl rfl
  tokens := ⟨fun _ h => (by cases h), fun _ h => (by rcases h with h | h <;> cases h)⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  pendingEdge := pendingEdges (by decide) rfl rfl (by decide) rfl rfl
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne

/-- Unattributed, as a held reference's acquisition in progress
(`ArrayGlobal.L`), the pending increment fails the committedness, at the
element: no thread holds the reference. -/
example : ¬ ∀ q, s.mine q + hf q + ArrayGlobal.L.count (.incPending q) ≤ s.g.held q :=
  fun h => absurd (h 0x300) (by decide)

/-- The earlier `Retained`, with roots and paths inside `Q`, did not
reach `0x800`: the caller holds no reference to it. -/
example : ¬ OwnedReach s.g.V.heap s.g.L Q (fun r => Q r ∧ 1 ≤ hf r) 0x800 := by
  suffices ∀ x, ¬ OwnedReach s.g.V.heap s.g.L Q (fun r => Q r ∧ 1 ≤ hf r) x from this _
  intro x h
  induction h with
  | root h => obtain ⟨rfl, h⟩ := h; exact absurd h (by decide)
  | edge _ _ _ _ ih => exact ih

/-! A third thread holds the element `0x300` too (its count `-2`), and
drops that reference: the consumption rules admit the drop, the pending
increment being the fresh result's edge's, not a held reference's; were
it unattributed (`incPending`), they would reject it. -/

def lv : List (Nat × Obj) :=
  [(0x500, arr (-1) 0x800), (0x700, arr 1 0x900), (0x800, leaf (-1)), (0x900, leaf 1),
    (0x100, (⟨1, 0, 0, Layout.tagArray⟩, .array 1 [0x300])),
    (0x200, (⟨2, 0, 0, Layout.tagArray⟩, .array 1 [0x300])),
    (0x300, leaf (-2))]

def hlv : List (Nat × Nat) := [(0x500, 1), (0x700, 1), (0x100, 1), (0x200, 2), (0x300, 1)]

def sv : RunState :=
  ⟨⟨⟨.ofList lv, [], ArrayGlobal.V.blocks⟩, fun _ => none, heldOf hlv, L, [], [], [], [], [], P⟩, mine,
      fun _ => False, fun _ => False, none⟩

theorem held_ge_v (q : Nat) : mine q + hf q ≤ heldOf hlv q := by
  simp only [mine, hf, heldOf, hlv, List.lookup]
  by_cases h1 : q = 0x500
  · subst h1; decide
  · by_cases h2 : q = 0x700
    · subst h2; decide
    · simp [beq_false_of_ne h1, beq_false_of_ne h2]

theorem discipline_v : Discipline Q hf sv where
  noCallLoan _ h := by cases h with | head => rfl | tail _ h => cases h
  inv := ⟨globalCount_of_check (l := lv) (hl := hlv) (by decide), fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl held_ge_v
  committed := committed_of rfl rfl rfl rfl rfl (held_pend rfl (by decide) (by decide) (by decide))
  pendWF := pendWF_of rfl rfl rfl rfl
  pendPublic := GState.pendPublic_of_marks
  ledgerWF := GState.ledgerWF_of_clean rfl
  winNotQ _ _ _ _ h := by simp [sv, P] at h
  sharedClosed := GState.sharedClosed_of_ofList lv
  present a ha := by subst ha; rfl
  notDeleting _ _ h := by cases h
  retained a o ha _ _ := by
    subst ha
    exact .edge (.root (by decide))
      (LeanHeap.stable_eq_some (rfl : sv.g.V.heap 0x500 = some (arr (-1) 0x800))) (by decide)
      trivial
  owned a o ha ho h := by subst ha; cases ho; exact absurd h (by decide)
  staleSource _ _ h := absurd h (by simp [sv, L])
  deletions := .empty rfl rfl
  tokens := ⟨fun _ h => (by cases h), fun _ h => (by rcases h with h | h <;> cases h)⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  pendingEdge := pendingEdges (by decide) rfl rfl (by decide) rfl rfl
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne

/-- The third thread's drop of its reference to `0x300` meets both
consumption rules of `OtherStep`. -/
example : ∀ q, single 0x300 q + sv.mine q + hf q + sv.g.L.count (.incPending q) ≤
      sv.g.held q := by
  intro q
  show single 0x300 q + mine q + hf q + L.count (.incPending q) ≤ heldOf hlv q
  rw [show L.count (.incPending q) = 0 from rfl, Nat.add_zero]
  simp only [single, mine, hf, heldOf, hlv, List.lookup]
  by_cases h1 : q = 0x500
  · subst h1; decide
  · by_cases h2 : q = 0x700
    · subst h2; decide
    · by_cases h3 : q = 0x300
      · subst h3; decide
      · simp [beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3, h3]

/-- With the increment unattributed (`ArrayGlobal.L`), the consumption
rule rejects it: the third thread's reference would be the one whose
acquisition is in progress. -/
example : ¬ (single 0x300 0x300 + sv.mine 0x300 + hf 0x300 +
    ArrayGlobal.L.count (.incPending 0x300) ≤ sv.g.held 0x300) := by decide

end Paused

/-! ## Retained through an object outside `Q`

The caller holds a single-threaded constructor `P` (count 1), whose field
is the sole reference to the multi-threaded box (count `-1`); the caller
protects the box alone. The caller's reference retains it through `P`,
which is not in `Q` (a call may then `lean_inc` `P`: an `OwnStep` changes
no single-threaded object of `Q`, and `P` is not one). -/

namespace Retain

def l : List (Nat × Obj) := [(0x400, P), (0x40, box (-1))]

def hf : Nat → Nat := heldOf [(0x400, 1)]

abbrev Q : Nat → Prop := (· = 0x40)

def s : RunState :=
  ⟨⟨⟨.ofList l, [], [(0x400, 16), (0x40, 16)]⟩, fun _ => none, heldOf [(0x400, 1)], [], [], [], [], [], [], []⟩,
    fun _ => 0, fun _ => False, fun _ => False, none⟩

theorem discipline : Discipline Q hf s where
  noCallLoan _ h := by cases h
  inv := ⟨globalCount_of_check (l := l) (hl := [(0x400, 1)]) (by decide), fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => by
    show 0 + heldOf [(0x400, 1)] q ≤ heldOf [(0x400, 1)] q
    omega
  committed := RunState.committed_of_nil rfl fun q => by
    show 0 + heldOf [(0x400, 1)] q ≤ heldOf [(0x400, 1)] q
    omega
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList l
  present a ha := by subst ha; rfl
  notDeleting _ _ h := by cases h
  retained a o ha _ _ := by
    subst ha
    exact .edge (.root (by decide)) (LeanHeap.stable_eq_some (rfl : s.g.V.heap 0x400 = some P))
      (by decide) trivial
  owned a o ha ho h := by subst ha; cases ho; exact absurd h (by decide)
  staleSource _ _ h := absurd h (by simp [s])
  deletions := .empty rfl rfl
  tokens := ⟨fun _ h => (by cases h), fun _ h => (by rcases h with h | h <;> cases h)⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  pendingEdge := .of_nil (by simp [s]) fun _ _ => by simp [s]
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne

/-- The earlier `Retained`, with roots and paths inside `Q`, did not
reach the box. -/
example : ¬ OwnedReach s.g.V.heap s.g.L Q (fun r => Q r ∧ 1 ≤ hf r) 0x40 := by
  suffices ∀ x, ¬ OwnedReach s.g.V.heap s.g.L Q (fun r => Q r ∧ 1 ≤ hf r) x from this _
  intro x h
  induction h with
  | root h => obtain ⟨rfl, h⟩ := h; exact absurd h (by decide)
  | edge _ _ _ _ ih => exact ih

end Retain

/-! ## An object being deleted is not protected

An empty array on the deletion worklist (count 0, nothing referencing
it): a state of the global invariant, whose next drop step frees the
array. Protecting it is rejected (`notDeleting`); the earlier discipline
accepted it, its other clauses holding vacuously. -/

namespace Deleting

def l : List (Nat × Obj) := [(0x40, (⟨0, 0, 0, Layout.tagArray⟩, .array 0 []))]

def s : RunState := ⟨⟨⟨.ofList l, [], [(0x40, 16)]⟩, fun _ => none, heldOf [], [], [0x40], [], [], [], [], []⟩, fun _ => 0,
    fun _ => False, fun _ => False, none⟩

theorem inv : s.g.Inv := ⟨globalCount_of_check (l := l) (hl := []) (D := [0x40]) (by decide),
  fun a h => by
    obtain rfl : a = 0x40 := List.mem_singleton.mp h
    exact ⟨16, List.mem_singleton_self _⟩⟩

example : ¬ Discipline (· = 0x40) (fun _ => 0) s :=
  fun h => h.notDeleting 0x40 rfl (List.mem_singleton_self _)

end Deleting

/-! ## Persistent objects are every thread's

A persistent box (count 0) that no thread holds a reference to, reached
only through the globals, and another thread's single-threaded
constructor with a scalar field. The other thread stores the box into
its constructor's field: the store rule admits it, the persistent box a
root of `Accessible`; from the references held alone the box is not
reachable. -/

namespace Persistent

def T₀ : Obj := (⟨1, 16, 1, 0⟩, .ctor [1] [])

def T₁ : Obj := (⟨1, 16, 1, 0⟩, .ctor [0x40] [])

def l : List (Nat × Obj) := [(0x400, T₀), (0x40, box 0)]

def s : RunState :=
  ⟨⟨⟨.ofList l, [], [(0x400, 16), (0x40, 16)]⟩, fun _ => none, heldOf [(0x400, 1)], [], [], [], [], [], [], []⟩,
    fun _ => 0, fun _ => False, fun _ => False, none⟩

theorem inv : s.g.Inv :=
  ⟨globalCount_of_check (l := l) (hl := [(0x400, 1)]) (by decide), fun _ h => by cases h⟩

/-- The heap after the store. -/
def H' : LeanHeap := .ofList [(0x400, T₁), (0x40, box 0)]

/-- The store rule of `OtherStep` holds of the store. -/
theorem store : ∀ x o' y, H' x = some o' →
    ((s.g.V.heap x).map fun o => o.2.refs.count y).getD 0 < o'.2.refs.count y →
    s.g.V.heap y = none ∨ Accessible (fun _ => 0) s y := by
  intro x o' y hx hy
  by_cases hy0 : y = 0x40
  · subst hy0; exact .inr (.root (.inr ⟨⟨box 0, rfl, rfl⟩, fun h => by cases h⟩))
  · by_cases h1 : x = 0x400
    · subst h1; cases hx
      have e : s.g.V.heap 0x400 = some T₀ := rfl
      rw [e] at hy
      simp [T₀, T₁, ObjBody.refs, ObjBody.fields, IsScalar] at hy
      exact absurd hy hy0
    · by_cases h2 : x = 0x40
      · subst h2; cases hx; simp [box, ObjBody.refs, ObjBody.fields] at hy
      · simp [H', LeanHeap.ofList, List.lookup, beq_false_of_ne h1, beq_false_of_ne h2] at hx

/-- From the references held alone (the earlier roots), only the
constructor is reachable. -/
example : ¬ OwnedReach s.g.V.heap s.g.L (fun _ => True)
    (fun r => s.mine r + 0 < s.g.held r) 0x40 := by
  have key : ∀ x, OwnedReach s.g.V.heap s.g.L (fun _ => True)
      (fun r => s.mine r + 0 < s.g.held r) x → x = 0x400 := by
    intro x h
    induction h with
    | @root r hr =>
      by_cases h1 : r = 0x400
      · exact h1
      · simp [s, heldOf, List.lookup, beq_false_of_ne h1] at hr
    | @edge y x o _ ho hlt _ ih =>
      subst ih; cases ho
      simp [T₀, ObjBody.refs, ObjBody.fields, IsScalar] at hlt
  exact fun h => absurd (key _ h) (by decide)

end Persistent

/-! ## `lean_mark_mt`'s resets in the ledger

Another thread's `lean_mark_mt` of a lone object held `INT_MAX` times
(`Mark.lean`'s tests): the reset freezes its count at `LEAN_RC_STICKY`,
behind its references, and the ledger after the step gains a negative
correction. The step is an `EnvMark` whose ledger is the one before with
the corrections (`markResetLedger`), the invariant holds after it
(`EnvMark.inv`), and the ledger is the same over another support
(`EnvMark.ledger_perm`). A later call that protects the frozen object is
in the discipline (`ledgerWF`: its count is untracked); a tracked count
with a negative correction is rejected, since the other threads could
drop it to zero while the caller holds a reference. -/

namespace Reset

open LeanObjectModelTests.Mark (lr Vr quietR supportR markSetR)

def hl : List (Nat × Nat) := [(0x100, 0x7fffffff)]

def g (rd : ByteReader) : GState := ⟨Vr Layout.intMax, rd, heldOf hl, [], [], [], [], [], [], []⟩

/-- The view after the marking. -/
def V' : AllocView := { Vr Layout.intMax with heap := (Vr Layout.intMax).heap.markRc [0x100] markMtRc }

theorem wfR : ∃ rd, (Vr Layout.intMax).WF A rd := by
  obtain ⟨rd, hE, hW⟩ := HeapListOK.encodes_within (A := A) (l := lr Layout.intMax) (by simp [lr])
    (by decide)
  exact ⟨rd, hE, List.nodup_nil, by simp [Vr, AllocView.ofHeap], by simp [Vr, AllocView.ofHeap],
    by simp [Vr, AllocView.ofHeap], hW⟩

/-- The marking, over any support of the heap. -/
theorem envMark {rd : ByteReader} (hV : (Vr Layout.intMax).WF A rd) {S : List Nat}
    (hS : Support (Vr Layout.intMax).heap S) :
    ∃ rd', EnvMark A [0x100] (g rd) V' rd'
      ([] ++ markResetLedger (Vr Layout.intMax).heap S (heldOf hl) [] [0x100]) := by
  obtain ⟨rd', hw⟩ := markWrites_exists (Vr Layout.intMax) rd markMtRc (M := [0x100]) (by decide)
  have hu : isUnshared Layout.intMax = true := by decide
  refine ⟨rd', .markMt (w := 0x100) hV.laid.laidOff ⟨.inr rfl, fun M _ c _ o ho sz fs => ?_⟩ (fun M _ => quietR _ M) hS
    (markSetR hu) (MarkMt.of_ok ⟨_, markSetR hu, hw⟩)⟩
  have h1 := mem_of_lookup (l := lr Layout.intMax) ho
  simp only [lr, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1
  obtain ⟨-, rfl⟩ := h1; simp

/-- The corrections: one, negative. -/
theorem ledger (S : List Nat) (hS : Support (Vr Layout.intMax).heap S) :
    markResetLedger (Vr Layout.intMax).heap S (heldOf hl) [] [0x100] = [.reset 0x100 (-0x0fffffff)] := by
  have e : markResetLedger (Vr Layout.intMax).heap S (heldOf hl) [] [0x100] =
      markResetLedger (Vr Layout.intMax).heap [0x100] (heldOf hl) [] [0x100] := by
    unfold markResetLedger resetGap
    simp only [edgesFrom_support hS (supportR _)]
  rw [e]
  exact markResetLedger_single rfl (by decide) (by decide) (by decide)

/-- The invariant after the marking, with its correction. -/
theorem inv' {rd : ByteReader} (hV : (Vr Layout.intMax).WF A rd) :
    GlobalInv V' (heldOf hl) [.reset 0x100 (-0x0fffffff)] [] := by
  obtain ⟨rd', h⟩ := envMark hV (supportR _)
  have := h.inv (show GlobalInv (Vr Layout.intMax) (heldOf hl) [] [] from
    ⟨globalCount_of_check (l := lr Layout.intMax) (hl := hl) (by decide), fun _ h => by cases h⟩)
  rwa [List.nil_append, ledger _ (supportR _)] at this

/-- Over another support, the same ledger up to order. -/
example {rd : ByteReader} (hV : (Vr Layout.intMax).WF A rd) : ∃ rd₁ rd₂ L₁ L₂,
    EnvMark A [0x100] (g rd) V' rd₁ L₁ ∧ EnvMark A [0x100] (g rd) V' rd₂ L₂ ∧ L₁.Perm L₂ := by
  have hS₂ : Support (Vr Layout.intMax).heap [0x100, 0x200] :=
    ⟨by decide, fun a ha => List.mem_cons.mpr (.inl (List.mem_singleton.mp ((supportR _).2 a ha)))⟩
  obtain ⟨rd₁, h₁⟩ := envMark hV (supportR _)
  obtain ⟨rd₂, h₂⟩ := envMark hV hS₂
  exact ⟨rd₁, rd₂, _, _, h₁, h₂, h₁.ledger_perm h₂ rfl⟩

/-- The marked object, frozen. -/
theorem frozen {o : Obj} (ho : V'.heap 0x100 = some o) : o.1.rc = Layout.rcSticky := by
  have ho' : (Vr Layout.intMax).heap.markRc [0x100] markMtRc 0x100 = some o := ho
  obtain ⟨o₀, h0, -, -, -, -, hrc⟩ := LeanHeap.markRc_some ho'
  cases h0
  rw [hrc]; decide

/-- A later call whose caller holds one of the references and protects
the frozen object: in the discipline. -/
theorem discipline {rd : ByteReader} (hV : (Vr Layout.intMax).WF A rd) :
    Discipline (· = 0x100) (heldOf [(0x100, 1)])
      ⟨⟨V', rd, heldOf hl, [.reset 0x100 (-0x0fffffff)], [], [], [], [], [], []⟩, fun _ => 0,
          fun _ => False, fun _ => False, none⟩ where
  inv := inv' hV
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => by
    show 0 + heldOf [(0x100, 1)] q ≤ heldOf hl q
    simp only [heldOf, hl, List.lookup]
    by_cases h : q = 0x100
    · subst h; decide
    · simp [beq_false_of_ne h]
  committed := RunState.committed_of_nil rfl fun q => by
    show 0 + heldOf [(0x100, 1)] q ≤ heldOf hl q
    simp only [heldOf, hl, List.lookup]
    by_cases h : q = 0x100
    · subst h; decide
    · simp [beq_false_of_ne h]
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := ⟨fun a o ho hu => by
    rcases hu with hx | ⟨d, -, hx⟩
    · simp at hx
    · simp only [List.mem_singleton, InFlight.reset.injEq] at hx
      obtain ⟨rfl, -⟩ := hx
      rw [frozen ho, GState.pendRel_nil rfl]; decide,
    fun a d hx => by
      simp only [List.mem_singleton, InFlight.reset.injEq] at hx
      obtain ⟨-, rfl⟩ := hx; decide⟩
  sharedClosed y oy x hy _ _ _ hlt := by
    -- the one object has no references
    obtain ⟨o₀, h0, hb, -⟩ := LeanHeap.markRc_some
      (show (Vr Layout.intMax).heap.markRc [0x100] markMtRc y = some oy from hy)
    have h1 := mem_of_lookup (l := lr Layout.intMax) h0
    simp only [lr, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1
    obtain ⟨-, rfl⟩ := h1
    rw [hb] at hlt; simp [ObjBody.refs, ObjBody.fields] at hlt
  threadLocal x o _ ho hu := by
    -- the one object is frozen, so shared
    obtain ⟨o₀, h0, -⟩ := LeanHeap.markRc_some
      (show (Vr Layout.intMax).heap.markRc [0x100] markMtRc x = some o from ho)
    have h1 := mem_of_lookup (l := lr Layout.intMax) h0
    simp only [lr, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1
    obtain ⟨rfl, -⟩ := h1
    rw [frozen ho] at hu; exact absurd hu (by decide)
  present a ha := by subst ha; rfl
  notDeleting _ _ h := by cases h
  retained a o ha _ _ := by subst ha; exact .root (by decide)
  owned a o ha ho h := by subst ha; rw [frozen ho] at h; exact absurd h (by decide)
  staleSource _ _ h := absurd h (by simp)
  deletions := .empty rfl rfl
  tokens := ⟨fun _ h => (by cases h), fun _ h => (by rcases h with h | h <;> cases h)⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  pendingEdge := .of_nil (by simp) fun _ _ => by simp
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne

/-- A tracked count (`-2`) with a negative correction: a state of the
invariant (two references counted of three held), outside the
discipline for a caller holding one. -/
def lt : List (Nat × Obj) := [(0x40, box (-2))]

def st : RunState :=
  ⟨⟨⟨.ofList lt, [], [(0x40, 16)]⟩, fun _ => none, heldOf [(0x40, 3)], [.reset 0x40 (-1)], [], [], [], [], [], []⟩,
    fun _ => 0, fun _ => False, fun _ => False, none⟩

theorem inv_t : st.g.Inv :=
  ⟨globalCount_of_check (l := lt) (hl := [(0x40, 3)]) (L := [.reset 0x40 (-1)]) (by decide),
    fun _ h => by cases h⟩

/-- **The state is outside the discipline, whatever is protected**
(`Discipline.ledgerWF`): the negative correction is of an object at a
tracked count, which no step leaves; the ledger's well-formedness is
about every object. -/
example : ¬ Discipline (· = 0x40) (heldOf [(0x40, 1)]) st := fun h =>
  absurd (h.ledgerWF.undercount 0x40 (box (-2)) rfl (.inr ⟨-1, by decide, List.mem_singleton_self _⟩))
    (by decide)

example : ¬ Discipline (fun _ => False) (fun _ => 0) st := fun h =>
  absurd (h.ledgerWF.undercount 0x40 (box (-2)) rfl (.inr ⟨-1, by decide, List.mem_singleton_self _⟩))
    (by decide)

/-- A skipped increment of an object at a tracked count (`-2`, two references
counted of three held): a state of the invariant, outside the discipline
protecting nothing (`lean_inc_ref_n` skips only at a frozen count). -/
def sSkip : RunState :=
  ⟨⟨⟨.ofList lt, [], [(0x40, 16)]⟩, fun _ => none, heldOf [(0x40, 3)], [.skippedInc 0x40], [], [], [], [],
    [], []⟩, fun _ => 0, fun _ => False, fun _ => False, none⟩

theorem inv_skip : sSkip.g.Inv :=
  ⟨globalCount_of_check (l := lt) (hl := [(0x40, 3)]) (L := [.skippedInc 0x40]) (by decide),
    fun _ h => by cases h⟩

example : ¬ Discipline (fun _ => False) (fun _ => 0) sSkip := fun h =>
  absurd (h.ledgerWF.undercount 0x40 (box (-2)) rfl (.inl (List.mem_singleton_self _))) (by decide)

/-- A `reset` of weight 0 (which no marking records, `markResetLedger`): a state
of the invariant, the box's count its two references, outside the discipline
(`Discipline.ledgerWF`'s `resetNonzero`). -/
def sZero : RunState :=
  ⟨⟨⟨.ofList lt, [], [(0x40, 16)]⟩, fun _ => none, heldOf [(0x40, 2)], [.reset 0x40 0], [], [], [], [],
    [], []⟩, fun _ => 0, fun _ => False, fun _ => False, none⟩

theorem inv_zero : sZero.g.Inv :=
  ⟨globalCount_of_check (l := lt) (hl := [(0x40, 2)]) (L := [.reset 0x40 0]) (by decide),
    fun _ h => by cases h⟩

example : ¬ Discipline (fun _ => False) (fun _ => 0) sZero := fun h =>
  h.ledgerWF.resetNonzero 0x40 0 (List.mem_singleton_self _) rfl

/-- The view after a later quiescent `lean_mark_persistent` of the frozen
object: its count rewritten to 0, the ledger kept. -/
def Vp : AllocView := { V' with heap := V'.heap.markRc [0x100] fun _ => 0 }

/-- **An undercounted object made persistent keeps `ledgerWF`**: the frozen
object's negative correction survives `lean_mark_persistent`, now of a count
of 0, which has no logical count, so the state after is still well formed
(`GState.LedgerWF.step`, the write moving an untracked count only down,
`LeanHeap.markRc_keepsDown`). This is why `ledgerWF` asks no logical
count rather than a frozen one. -/
theorem persistent_ledgerWF {rd : ByteReader} (hV : (Vr Layout.intMax).WF A rd) :
    (⟨Vp, rd, heldOf hl, [.reset 0x100 (-0x0fffffff)], [], [], [], [], [], []⟩ : GState).LedgerWF ∧
      ∀ o, Vp.heap 0x100 = some o → o.1.rc = 0 := by
  refine ⟨GState.LedgerWF.step (g := ⟨V', rd, heldOf hl, [.reset 0x100 (-0x0fffffff)], [], [], [], [], [], []⟩)
    (discipline hV).ledgerWF (inv' hV).1
    (.of_down (LeanHeap.markRc_keepsDown fun _ _ => ⟨fun _ => rfl, .inr (.inr rfl)⟩)
      fun _ _ _ _ => Nat.le_refl _)
    (SkipsUntracked.refl _ _) (NewResetsUntracked.refl _ _)
    fun a => by rw [GState.pendRel_nil rfl]; exact Nat.zero_le _, fun o ho => ?_⟩
  obtain ⟨o₀, -, -, -, -, -, hrc⟩ := LeanHeap.markRc_some (show V'.heap.markRc [0x100] (fun _ => 0) 0x100 = some o from ho)
  rw [hrc]; simp

end Reset

/-! ## A skipped increment survives `lean_mark_persistent`

An object frozen at `LEAN_RC_STICKY` (raw count `0x70000000`) whose
holders hold one reference more than the count says: another thread's
`lean_inc` skipped at the frozen count (`skippedInc`). A quiescent
`lean_mark_persistent` (`EnvStepP.mark`, `EnvMark.markPersistent`)
rewrites the count to 0 and keeps the ledger, so the `skippedInc` entry
survives at a persistent count. That state is still `LedgerWF`
(`EnvStep.ledgerWF`), because 0 has no logical count. This is why
`ledgerWF` asks for no logical count rather than a frozen one. -/

namespace PersistSkip

open LeanObjectModelTests.Mark (lr Vr quietR supportR)

def hl : List (Nat × Nat) := [(0x100, 0x70000001)]

def L : List InFlight := [.skippedInc 0x100]

def g (rd : ByteReader) : GState := ⟨Vr Layout.rcSticky, rd, heldOf hl, L, [], [], [], [], [], []⟩

/-- The view after the marking. -/
def V' : AllocView := { Vr Layout.rcSticky with heap := (Vr Layout.rcSticky).heap.markRc [0x100] fun _ => 0 }

def g' (rd' : ByteReader) : GState := ⟨V', rd', heldOf hl, L, [], [], [], [], [], []⟩

theorem wf : ∃ rd, (Vr Layout.rcSticky).WF A rd := by
  obtain ⟨rd, hE, hW⟩ := HeapListOK.encodes_within (A := A) (l := lr Layout.rcSticky) (by simp [lr])
    (by decide)
  exact ⟨rd, hE, List.nodup_nil, by simp [Vr, AllocView.ofHeap], by simp [Vr, AllocView.ofHeap],
    by simp [Vr, AllocView.ofHeap], hW⟩

/-- The invariant before: the skip accounts for the one reference the frozen
count does not include. -/
theorem inv (rd : ByteReader) : (g rd).Inv :=
  ⟨globalCount_of_check (l := lr Layout.rcSticky) (hl := hl) (L := L) (D := []) (by decide), fun _ h => by cases h⟩

theorem markSet : MarkSet hasRc (Vr Layout.rcSticky).heap 0x100 [0x100] where
  nodup := by decide
  sound := fun c hc => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact .root rfl (by decide)
  root := fun _ _ _ => by simp
  closed := fun c hc o ho b hb => by
    have h1 := mem_of_lookup (l := lr Layout.rcSticky) ho
    simp only [lr, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1
    obtain ⟨-, rfl⟩ := h1
    simp [ObjBody.refs, ObjBody.fields] at hb

/-- The marking, another thread's step. -/
theorem step {rd : ByteReader} (hV : (Vr Layout.rcSticky).WF A rd) :
    ∃ rd', EnvStep A [] (fun _ => False) (fun _ => 0) (fun _ => 0) (fun _ => 0) (g rd) (g' rd') := by
  obtain ⟨rd', hw⟩ := markWrites_exists (Vr Layout.rcSticky) rd (fun _ => 0) (M := [0x100]) (by decide)
  have hm : EnvMark A [0x100] (g rd) V' rd' L :=
    .markPersistent (w := 0x100) hV.laid.laidOff ⟨.inr rfl, fun M _ c _ o ho sz fs => by
        have h1 := mem_of_lookup (l := lr Layout.rcSticky) ho
        simp only [lr, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1
        obtain ⟨-, rfl⟩ := h1; simp⟩
      (fun M _ => ⟨quietR _ M, fun c _ => by simp [g, L]⟩) markSet
      (MarkPersistent.of_ok ⟨_, markSet, hw⟩) (fun c _ => GState.pendRel_nil rfl c)
  exact ⟨rd', .mark (s' := g' rd') hm rfl rfl (fun _ _ h => h) (fun _ _ _ => by simp [g, L]) rfl rfl rfl rfl
    (fun _ _ _ _ _ _ => GState.not_marked_nil rfl _) rfl⟩

/-- Before the marking: the skip is of a frozen count, which has no logical count. -/
theorem ledgerWF₀ (rd : ByteReader) : (g rd).LedgerWF := by
  refine ⟨fun a o ho _ => ?_, fun a d h => by simp [g, L] at h⟩
  have h1 := mem_of_lookup (l := lr Layout.rcSticky) ho
  simp only [lr, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1
  obtain ⟨-, rfl⟩ := h1
  rw [GState.pendRel_nil rfl]; decide

/-- **After it: the skip kept, the count 0, and the ledger well formed**
(`EnvStep.ledgerWF`). -/
example : ∃ rd' : ByteReader, InFlight.skippedInc 0x100 ∈ (g' rd').L ∧
    (∀ o, (g' rd').V.heap 0x100 = some o → o.1.rc = 0) ∧ (g' rd').LedgerWF ∧
    Undercounts (g' rd').L 0x100 := by
  obtain ⟨rd, hV⟩ := wf
  obtain ⟨rd', hs⟩ := step hV
  refine ⟨rd', List.mem_singleton_self _, fun o ho => ?_,
    hs.ledgerWF (inv rd) (.empty rfl rfl) (ledgerWF₀ rd) (GState.PendingWF.nil rfl), .inl (List.mem_singleton_self _)⟩
  obtain ⟨o₀, -, -, -, -, -, hrc⟩ :=
    LeanHeap.markRc_some (show (Vr Layout.rcSticky).heap.markRc [0x100] (fun _ => 0) 0x100 = some o from ho)
  rw [hrc]; simp

/-- **The same history in the discipline, the object protected**: a call
whose caller's frame holds one of the references and protects the object,
after the marking. The two `Q`-scoped fields the discipline had
(`skipped`, `undercount`: a protected object's skipped increments and
negative corrections at a frozen count) rejected this reachable state, a
persistent object with an inherited skip; `ledgerWF` admits it (0 has no
logical count), and nothing else of the discipline asks more of it
(`retained` and `owned` are vacuous at count 0). -/
theorem discipline {rd : ByteReader} (hV : (Vr Layout.rcSticky).WF A rd) :
    ∃ rd', Discipline (· = 0x100) (heldOf [(0x100, 1)])
      ⟨g' rd', fun _ => 0, fun _ => False, fun _ => False, none⟩ := by
  obtain ⟨rd', hs⟩ := step hV
  have h0 : ∀ o, V'.heap 0x100 = some o → o.1.rc = 0 := fun o ho => by
    obtain ⟨o₀, -, -, -, -, -, hrc⟩ :=
      LeanHeap.markRc_some (show (Vr Layout.rcSticky).heap.markRc [0x100] (fun _ => 0) 0x100 = some o from ho)
    rw [hrc]; simp
  have hle : ∀ q, 0 + heldOf [(0x100, 1)] q ≤ heldOf hl q := fun q => by
    simp only [heldOf, hl, List.lookup]
    by_cases h : q = 0x100
    · subst h; decide
    · simp [beq_false_of_ne h]
  exact ⟨rd', {
    noCallLoan := fun _ h => by cases h
    inv := hs.inv (inv rd) (.empty rfl rfl)
    markHeld_le := RunState.markHeld_le_of_nil rfl hle
    committed := RunState.committed_of_nil rfl hle
    pendWF := GState.PendingWF.nil
    pendPublic := GState.pendPublic_nil
    ledgerWF := hs.ledgerWF (inv rd) (.empty rfl rfl) (ledgerWF₀ rd) (GState.PendingWF.nil rfl)
    sharedClosed := hs.sharedClosed (inv rd) (.empty rfl rfl)
      (fun _ h => absurd h (GState.not_marked_nil rfl _))
      (GState.sharedClosed_of_ofList (lr Layout.rcSticky))
    threadLocal := fun x o _ ho hu => by
      -- the one object is persistent, so shared
      obtain ⟨o₀, h0', -⟩ := LeanHeap.markRc_some
        (show (Vr Layout.rcSticky).heap.markRc [0x100] (fun _ => 0) x = some o from ho)
      have h1 := mem_of_lookup (l := lr Layout.rcSticky) h0'
      simp only [lr, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1
      obtain ⟨rfl, -⟩ := h1
      rw [h0 o ho] at hu; exact absurd hu (by decide)
    present := fun a ha => by subst ha; rfl
    notDeleting := fun _ _ h => by cases h
    retained := fun a o ha ho h => by subst ha; rw [h0 o ho] at h; exact absurd h (by decide)
    owned := fun a o ha ho h => by subst ha; rw [h0 o ho] at h; exact absurd h (by decide)
    staleSource := fun _ _ h => absurd h (by simp [g', L])
    deletions := .empty rfl rfl
    tokens := ⟨fun _ h => (by cases h), fun _ h => (by rcases h with h | h <;> cases h)⟩
    reserved := fun _ h => absurd h (GState.not_reserved_nil rfl _)
    marked := fun _ h => absurd h List.not_mem_nil
    reservedLive := fun _ h => absurd h (GState.not_reserved_nil rfl _)
    disjoint := List.nodup_nil
    reservedPrivate := fun _ h => absurd h (GState.not_reserved_nil rfl _)
    markedShared := fun _ h => absurd h (GState.not_marked_nil rfl _)
    pendingEdge := .of_nil (by simp [g', L]) fun _ _ => by simp [g', L]
    markedHidden := fun _ h => absurd h (GState.not_marked_nil rfl _)
    callParked := (GState.callIdle_nil rfl).callParked_le _
    callMark := (GState.callIdle_nil rfl).callMark
    callOne := (GState.callIdle_nil rfl).callOne }⟩

/-- **Protecting the persistent object through `Discipline.protect`**: from
the discipline protecting nothing at the same post-state, `protect` adds the
object, now persistent with its inherited skip, asking only that the frame
holds it and that it is shared (count 0: not unshared). -/
example {rd : ByteReader} (hV : (Vr Layout.rcSticky).WF A rd) :
    ∃ rd', Discipline (fun a => False ∨ a = 0x100) (heldOf [(0x100, 1)])
      ⟨g' rd', fun _ => 0, fun _ => False, fun _ => False, none⟩ := by
  obtain ⟨rd', hd⟩ := discipline hV
  refine ⟨rd', (hd.mono (Q₀ := fun _ => False) fun _ h => h.elim).protect (by decide)
    (GState.callIdle_nil rfl) fun o ho => ?_⟩
  obtain ⟨o₀, -, -, -, -, -, hrc⟩ :=
    LeanHeap.markRc_some (show (Vr Layout.rcSticky).heap.markRc [0x100] (fun _ => 0) 0x100 = some o from ho)
  rw [hrc]; simp; decide

end PersistSkip

/-! ## Another thread's `Ref.set` on an unrelated shared ref

The caller holds a multi-threaded box `b` (`0x40`, count `-1`) and
protects it. A persistent global `IO.Ref` `g` (`0x100`, count 0) holds a
tagged scalar; another thread owns a multi-threaded object `v` (`0x80`)
and runs `Ref.set g v` (`lean_st_ref_swap(g, v)`, the old scalar
discarded): `g`'s slot becomes `v`, the thread's
reference to `v` stored (consumed). That is an `EnvStepP.write` obeying
`OtherStep`'s rules (`g` is reached through the globals, `v` from the
thread's reference), and the step is a `Rely` step on `b`. -/

namespace RefSet

def g₀ : Obj := (⟨0, 16, 0, Layout.tagRef⟩, .sealed .ref 16 [1])

def g₁ : Obj := (⟨0, 16, 0, Layout.tagRef⟩, .sealed .ref 16 [0x80])

def l : List (Nat × Obj) := [(0x40, box (-1)), (0x80, box (-1)), (0x100, g₀)]

def hl : List (Nat × Nat) := [(0x40, 1), (0x80, 1)]

def hf : Nat → Nat := heldOf [(0x40, 1)]

abbrev Q : Nat → Prop := (· = 0x40)

def V₀ : AllocView := ⟨.ofList l, [], [(0x40, 16), (0x80, 16), (0x100, 16)]⟩

def s : RunState := ⟨⟨V₀, fun _ => none, heldOf hl, [], [], [], [], [], [], []⟩, fun _ => 0,
    fun _ => False, fun _ => False, none⟩

/-- The references the write stores (`v`) and releases (none). -/
def c : Nat → Nat := fun y => g₁.2.refs.count y

def p : Nat → Nat := fun y => g₀.2.refs.count y

def s' : RunState :=
  ⟨⟨{ V₀ with heap := V₀.heap.set 0x100 (g₀.1, g₁.2) }, fun _ => none,
    fun y => heldOf hl y + p y - c y, [], [], [], [], [], [], []⟩, fun _ => 0,
        fun _ => False, fun _ => False, none⟩

theorem c_eq (y : Nat) : c y = if y = 0x80 then 1 else 0 := by
  by_cases h : y = 0x80
  · subst h; decide
  · simp only [h, ↓reduceIte]
    show List.count y [0x80] = 0
    simp [Ne.symm h]

theorem p_eq (y : Nat) : p y = 0 := by
  simp [p, g₀, ObjBody.refs, IsScalar]

theorem hf_eq (y : Nat) : hf y = if y = 0x40 then 1 else 0 := by
  by_cases h : y = 0x40
  · subst h; decide
  · simp [hf, heldOf, List.lookup, beq_false_of_ne h, h]

theorem held_eq (y : Nat) : heldOf hl y = (if y = 0x40 then 1 else 0) + if y = 0x80 then 1 else 0 := by
  by_cases h1 : y = 0x40
  · subst h1; decide
  · by_cases h2 : y = 0x80
    · subst h2; decide
    · simp [heldOf, hl, List.lookup, beq_false_of_ne h1, beq_false_of_ne h2, h1, h2]

/-- What the caller retains: the box alone (it holds no reference). -/
theorem retained_only {x : Nat} (h : Retained hf s.g x) : x = 0x40 := by
  induction h with
  | @root r hr =>
    rw [hf_eq] at hr
    by_cases e : r = 0x40
    · exact e
    · simp [e] at hr
  | edge _ ho hlt _ ih =>
    subst ih; cases ho
    simp [box, ObjBody.refs, ObjBody.fields] at hlt

theorem heap_ne {x : Nat} (h : s'.g.V.heap x ≠ s.g.V.heap x) : x = 0x100 :=
  Classical.byContradiction fun hx => h (by
    show (if x = 0x100 then _ else _) = _
    exact ite_eq_right_iff.mpr fun h => absurd h hx)

theorem discipline : Discipline Q hf s where
  noCallLoan _ h := by cases h
  inv := ⟨globalCount_of_check (l := l) (hl := hl) (by decide), fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => by
    show 0 + hf q ≤ heldOf hl q
    rw [hf_eq, held_eq]; split <;> omega
  committed := RunState.committed_of_nil rfl fun q => by
    show 0 + hf q ≤ heldOf hl q
    rw [hf_eq, held_eq]; split <;> omega
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList l
  present a ha := by subst ha; rfl
  notDeleting _ _ h := by cases h
  retained a o ha _ _ := by subst ha; exact .root (by decide)
  owned a o ha ho h := by subst ha; cases ho; exact absurd h (by decide)
  staleSource _ _ h := absurd h (by simp [s])
  deletions := .empty rfl rfl
  tokens := ⟨fun _ h => (by cases h), fun _ h => (by rcases h with h | h <;> cases h)⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  pendingEdge := .of_nil (by simp [s]) fun _ _ => by simp [s]
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne

theorem step : OtherStep A [] Q hf c p s s' := by
  have hv : s.g.V.heap 0x100 = some g₀ := rfl
  refine ⟨.write (x := 0x100) (o := g₀) (b := g₁.2) hv .ref
      (fun h => by cases h) (by decide) (.inl fun h => absurd (retained_only (LRetained.retained_of_nil h rfl)) (by decide)) rfl
      (fun _ => rfl) (fun _ => rfl) (fun y => ?_) rfl (fun y => rfl) rfl rfl rfl
      (fun _ y hy => ?_) (fun _ _ => rfl)
      (fun h => nomatch h.2.2.1 0 (by simp [hdrBytes_length])) rfl rfl (.inr (by decide)) rfl rfl (fun _ _ h => by cases h),
    fun q => ?_, fun q => ?_, rfl, fun x hx => ?_, fun x o' y hx hy => ?_,
    fun x o ho hrc hx => ?_, fun x o o' y ho ho' hlt hu _ => ?_, rfl, rfl, (fun _ h => by rcases h with h | h <;> cases h),
      OtherStep.staleRule_of fun _ _ _ _ => rfl,
    fun _ h => absurd h (GState.not_reserved_nil rfl _), fun _ h => absurd h (GState.not_reserved_nil rfl _),
    fun _ hw _ => absurd hw (by rw [GState.writers_nil rfl]; exact List.not_mem_nil), rfl, .inl rfl, GState.PendKept.of_nil rfl, fun _ _ => rfl⟩
  · show c y ≤ heldOf hl y
    rw [c_eq, held_eq]; split <;> omega
  · -- the stored `v` is multi-threaded already
    rw [c_eq] at hy
    by_cases e : y = 0x80
    · subst e; exact ⟨box (-1), rfl, by decide, GState.not_marked_nil rfl _⟩
    · simp [e] at hy
  · show c q + 0 + hf q ≤ heldOf hl q
    rw [c_eq, hf_eq, held_eq]; split <;> split <;> omega
  · show c q + 0 + hf q + 0 + 0 + 0 ≤ heldOf hl q
    rw [c_eq, hf_eq, held_eq]; split <;> split <;> omega
  · -- only `g` changes, a persistent global, which every thread reaches
    rcases hx with hx | hx
    · obtain rfl := heap_ne (hx.heap_of_rd rfl)
      exact .inr (.inl (.root (.inr ⟨⟨g₀, rfl, rfl⟩, fun h => by cases h⟩)))
    · rw [p_eq] at hx; exact absurd hx (Nat.lt_irrefl 0)
  · -- the one reference gained is `g`'s to `v`, which the thread holds
    by_cases e : x = 0x100
    · subst e
      cases hx
      by_cases ey : y = 0x80
      · subst ey; exact .inr (.inl (.root (.inl (by decide))))
      · simp [s, V₀, l, g₀, g₁, LeanHeap.ofList, List.lookup, ObjBody.refs, ObjBody.fields,
          IsScalar, Ne.symm ey] at hy
    · have : s'.g.V.heap x = s.g.V.heap x := by
        show (if x = 0x100 then _ else _) = _
        exact ite_eq_right_iff.mpr fun h => absurd h e
      rw [this] at hx; rw [hx] at hy
      simp at hy
  · obtain rfl := heap_ne (hx.heap_of_rd rfl)
    cases ho; exact absurd hrc (by decide)
  · -- the one object written, `g`, is persistent: shared
    by_cases e : x = 0x100
    · subst e; cases ho; exact absurd hu (by decide)
    · have : s'.g.V.heap x = s.g.V.heap x := by
        show (if x = 0x100 then _ else _) = _
        exact ite_eq_right_iff.mpr fun h => absurd h e
      rw [this, ho] at ho'; cases ho'; exact absurd hlt (Nat.lt_irrefl _)

/-- The relaxed frame condition holds on the box across the write. -/
example : Rely Q hf s.g.V.heap s'.g.V.heap := (step.discipline discipline).1

/-- Publication: had `v` been single-threaded (count 1), unmarked, its
store into the shared `g` would break the write's premise
(`lean_st_ref_swap` marks it first). -/
example : ¬ (isUnshared g₀.1.rc = false →
    ∀ y, 0 < c y → ∃ oy, LeanHeap.ofList [(0x40, box (-1)), (0x80, box 1), (0x100, g₀)] y = some oy ∧
      isUnshared oy.1.rc = false) :=
  fun h => by
    obtain ⟨oy, hy, hr⟩ := h (by decide) 0x80 (by rw [c_eq]; decide)
    cases hy; exact absurd hr (by decide)

/-- A stuck single-threaded ref (`LEAN_RC_STUCK_ST`) takes the atomic
path (its count is negative) though it is unshared: `RefSwapOK`'s count
conjunct (`rc ≤ 0`) admits it, and its stored word is published as any
other's (the atomic put and swap mark it first, `mark_mt`, a stuck
receiver included). -/
example : isUnshared Layout.rcStuckSt = true ∧ Layout.rcStuckSt < 0 := by decide

/-- So a ref at the stuck count meets `RefSwapOK` whenever its other
clauses hold: the count conjunct (`rc ≤ 0`) admits it, where the guard
before OWN-TAKEPUT (`isUnshared o.1.rc = false`) did not. -/
example {Ψ : RetPolicy} {Q : Nat → Prop} {hf c : Nat → Nat} {g : GState} {x : Nat} {o : Obj}
    {b : ObjBody} (hr : ∃ size w, o.2 = .sealed .ref size w) (hrc : o.1.rc = Layout.rcStuckSt)
    (hrest : (∀ y z, 0 < c y → OwnedReach g.V.heap g.L (fun _ => True) (· = y) z →
        ∃ oz, g.V.heap z = some oz ∧ isUnshared oz.1.rc = false ∧ ¬ g.Marked z) ∧
      RetPolicy.Keeps ((Q, hf) :: Ψ) g { g with V := { g.V with heap := g.V.heap.set x (o.1, b) } } ∧
      (b ≠ o.2 → ∀ op ∈ g.pend, x ∉ op.nodes)) :
    RefSwapOK Ψ Q hf c g x o b ∧ isUnshared o.1.rc = true :=
  ⟨⟨hr, by rw [hrc]; decide, hrest⟩, by rw [hrc]; decide⟩

/-! A same-pointer swap: `g` already holds `v`, and the writer, holding a
second reference to `v`, swaps `v` in. The transfers are per slot: the
writer's reference is consumed and the slot's returned (`c = p`, one
each), the holdings unchanged; the invariant follows. -/

def gv : Obj := (⟨0, 16, 0, Layout.tagRef⟩, .sealed .ref 16 [0x80])

def lw : List (Nat × Obj) := [(0x40, box (-1)), (0x80, box (-2)), (0x100, gv)]

def sw : GState := ⟨⟨.ofList lw, [], [(0x40, 16), (0x80, 16), (0x100, 16)]⟩, fun _ => none,
  heldOf hl, [], [], [], [], [], [], []⟩

def cw : Nat → Nat := fun y => gv.2.refs.count y

def sw' : GState :=
  ⟨{ sw.V with heap := sw.V.heap.set 0x100 (gv.1, gv.2) }, fun _ => none,
    fun y => heldOf hl y + cw y - cw y, [], [], [], [], [], [], []⟩

theorem cw_eq (y : Nat) : cw y = if y = 0x80 then 1 else 0 := by
  by_cases h : y = 0x80
  · subst h; decide
  · simp only [h, ↓reduceIte]
    show List.count y [0x80] = 0
    simp [Ne.symm h]

theorem retained_only_w {x : Nat} (h : Retained hf sw x) : x = 0x40 := by
  induction h with
  | @root r hr =>
    rw [hf_eq] at hr
    by_cases e : r = 0x40
    · exact e
    · simp [e] at hr
  | edge _ ho hlt _ ih =>
    subst ih; cases ho
    simp [box, ObjBody.refs, ObjBody.fields] at hlt

theorem swap : EnvStep A [] Q hf cw cw sw sw' :=
  .write (x := 0x100) (o := gv) (b := gv.2) rfl .ref (fun h => by cases h) (by decide)
    (.inl fun h => absurd (retained_only_w (LRetained.retained_of_nil h rfl)) (by decide)) rfl (fun _ => rfl) (fun _ => rfl)
    (fun y => by
      show cw y ≤ heldOf hl y
      rw [cw_eq, held_eq]; split <;> omega)
    rfl (fun _ => rfl) rfl rfl rfl (fun _ y hy => by
      rw [cw_eq] at hy
      by_cases e : y = 0x80
      · subst e; exact ⟨box (-2), rfl, by decide, GState.not_marked_nil rfl _⟩
      · simp [e] at hy) (fun _ _ => rfl) (fun h => h) rfl rfl (.inl rfl) rfl rfl (fun _ _ h => by cases h)

example : sw'.Inv ∧ sw'.held = sw.held ∧ cw 0x80 = 1 :=
  ⟨swap.inv ⟨globalCount_of_check (l := lw) (hl := hl) (by decide), fun _ h => by cases h⟩
      (.empty rfl rfl),
    funext fun y => Nat.add_sub_cancel (n := heldOf hl y) (m := cw y), by decide⟩

/-! A check of `write`'s byte premise (Codex, PR #103). A same-word write
leaves the heap as it is rfl rfl, so neither of `OtherStep`'s rules on what a
step changes (`access`, `notHeld`) sees it; had it been free to change
other bytes of the object's storage, another thread could rewrite the
bytes of an object only the call reaches. Here the same-pointer swap
above with a byte changed at `0x10F`, within `g`'s storage (`WritesOnly`
allows it), fails the byte premise (`s'.rd = s.rd ∨ b ≠ o.2`). This
checks the premise alone: `g` is persistent, so reached by every thread,
and `ObjAt` over the empty reader asks nothing. -/

def rdX : ByteReader := fun x => if x = 0x10F then some 0 else none

example : WritesOnly (fun _ => none) rdX 0x100 gv.extent ∧
    ¬ (rdX = (fun _ => none) ∨ gv.2 ≠ gv.2) := by
  have he : gv.extent = 16 := by decide
  refine ⟨fun x hx => ?_, fun h => ?_⟩
  · simp only [rdX]; split
    · omega
    · rfl
  · rcases h with h | h
    · have := congrFun h 0x10F; simp [rdX] at this
    · exact h rfl

end RefSet

/-! ## Another thread's `Ref.set` on a ref the caller retains (`RefSwapOK`)

As `RefSet`, but `g` (`0x100`) is a multi-threaded ref the caller holds
through its frame (`hf`), and another thread holds a second reference
to it: the caller retains `g`, so the step is not `EnvStepP.write`'s
first case (`¬ Retained`). The frame retains the protected box directly,
so the exchange keeps what it retains and is `RefSwapOK`, and the step
keeps the discipline (`OtherStep.discipline`). Whether a swap that takes
out a path to the box is `RefSwapOK` depends on whether another path
retains it (`OnlyPath`, `TwoPaths` below). -/

namespace RefSwapRetained

open RefSet (g₁ c c_eq p p_eq)

def g₀ : Obj := (⟨-2, 16, 0, Layout.tagRef⟩, .sealed .ref 16 [1])

def l : List (Nat × Obj) := [(0x40, box (-1)), (0x80, box (-1)), (0x100, g₀)]

def hl : List (Nat × Nat) := [(0x40, 1), (0x80, 1), (0x100, 2)]

def hf : Nat → Nat := heldOf [(0x40, 1), (0x100, 1)]

abbrev Q : Nat → Prop := (· = 0x40)

def V₀ : AllocView := ⟨.ofList l, [], [(0x40, 16), (0x80, 16), (0x100, 16)]⟩

def s : RunState := ⟨⟨V₀, fun _ => none, heldOf hl, [], [], [], [], [], [], []⟩, fun _ => 0,
    fun _ => False, fun _ => False, none⟩

def s' : RunState :=
  ⟨⟨{ V₀ with heap := V₀.heap.set 0x100 (g₀.1, g₁.2) }, fun _ => none,
    fun y => heldOf hl y + p y - c y, [], [], [], [], [], [], []⟩, fun _ => 0,
        fun _ => False, fun _ => False, none⟩

theorem hf_eq (y : Nat) : hf y = (if y = 0x40 then 1 else 0) + if y = 0x100 then 1 else 0 := by
  by_cases h1 : y = 0x40
  · subst h1; decide
  · by_cases h2 : y = 0x100
    · subst h2; decide
    · simp [hf, heldOf, List.lookup, beq_false_of_ne h1, beq_false_of_ne h2, h1, h2]

theorem held_eq (y : Nat) : heldOf hl y =
    (if y = 0x40 then 1 else 0) + (if y = 0x80 then 1 else 0) + if y = 0x100 then 2 else 0 := by
  by_cases h1 : y = 0x40
  · subst h1; decide
  · by_cases h2 : y = 0x80
    · subst h2; decide
    · by_cases h3 : y = 0x100
      · subst h3; decide
      · simp [heldOf, hl, List.lookup, beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3,
          h1, h2, h3]

/-- The caller retains `g`: the first case of `EnvStepP.write` is closed. -/
theorem retained : Retained hf s.g 0x100 := .root (by decide)

theorem heap_ne {x : Nat} (h : s'.g.V.heap x ≠ s.g.V.heap x) : x = 0x100 :=
  Classical.byContradiction fun hx => h (by
    show (if x = 0x100 then _ else _) = _
    exact ite_eq_right_iff.mpr fun h => absurd h hx)

theorem discipline : Discipline Q hf s where
  noCallLoan _ h := by cases h
  inv := ⟨globalCount_of_check (l := l) (hl := hl) (by decide), fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => by
    show 0 + hf q ≤ heldOf hl q
    rw [hf_eq, held_eq]; (repeat' split) <;> omega
  committed := RunState.committed_of_nil rfl fun q => by
    show 0 + hf q ≤ heldOf hl q
    rw [hf_eq, held_eq]; (repeat' split) <;> omega
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList l
  present a ha := by subst ha; rfl
  notDeleting _ _ h := by cases h
  retained a o ha _ _ := by subst ha; exact .root (by decide)
  owned a o ha ho h := by subst ha; cases ho; exact absurd h (by decide)
  staleSource _ _ h := absurd h (by simp [s])
  deletions := .empty rfl rfl
  tokens := ⟨fun _ h => (by cases h), fun _ h => (by rcases h with h | h <;> cases h)⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  pendingEdge := .of_nil (by simp [s]) fun _ _ => by simp [s]
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne

/-- What `v` reaches is itself: a box has no fields. -/
theorem reach_v {z : Nat} (h : OwnedReach s.g.V.heap s.g.L (fun _ => True) (· = 0x80) z) :
    z = 0x80 := by
  induction h with
  | root h => exact h
  | edge _ ho hlt _ ih => subst ih; cases ho; simp [box, ObjBody.refs, ObjBody.fields] at hlt

/-- The exchange is one the caller can live with: the old word is a scalar. -/
theorem swapOK : RefSwapOK [] Q hf c s.g 0x100 g₀ g₁.2 :=
  ⟨⟨16, [1], rfl⟩, by decide,
    fun y z hy hz => by
      rw [c_eq] at hy
      by_cases e : y = 0x80
      · subst e; obtain rfl := reach_v hz
        exact ⟨box (-1), rfl, by decide, GState.not_marked_nil rfl _⟩
      · simp [e] at hy,
    fun P R hm a oa hP _ _ _ => by
      simp only [List.mem_singleton, Prod.mk.injEq] at hm; obtain ⟨rfl, rfl⟩ := hm
      subst hP; exact .root (by decide),
    fun _ op h => nomatch h⟩

theorem step : OtherStep A [] Q hf c p s s' := by
  have hv : s.g.V.heap 0x100 = some g₀ := rfl
  refine ⟨.write (x := 0x100) (o := g₀) (b := g₁.2) hv .ref
      (fun h => by cases h) (by decide) (.inr (.inr swapOK)) rfl
      (fun _ => rfl) (fun _ => rfl) (fun y => ?_) rfl (fun y => rfl) rfl rfl rfl
      (fun _ y hy => ?_) (fun _ _ => rfl)
      (fun h => nomatch h.2.2.1 0 (by simp [hdrBytes_length])) rfl rfl (.inr (by decide)) rfl rfl (fun _ _ h => by cases h),
    fun q => ?_, fun q => ?_, rfl, fun x hx => ?_, fun x o' y hx hy => ?_,
    fun x o ho hrc hx => ?_, fun x o o' y ho ho' hlt hu _ => ?_, rfl, rfl, (fun _ h => by rcases h with h | h <;> cases h),
      OtherStep.staleRule_of fun _ _ _ _ => rfl,
    fun _ h => absurd h (GState.not_reserved_nil rfl _), fun _ h => absurd h (GState.not_reserved_nil rfl _),
    fun _ hw _ => absurd hw (by rw [GState.writers_nil rfl]; exact List.not_mem_nil), rfl, .inl rfl, GState.PendKept.of_nil rfl, fun _ _ => rfl⟩
  · show c y ≤ heldOf hl y
    rw [c_eq, held_eq]; (repeat' split) <;> omega
  · -- the stored `v` is multi-threaded already
    rw [c_eq] at hy
    by_cases e : y = 0x80
    · subst e; exact ⟨box (-1), rfl, by decide, GState.not_marked_nil rfl _⟩
    · simp [e] at hy
  · show c q + 0 + hf q ≤ heldOf hl q
    rw [c_eq, hf_eq, held_eq]; (repeat' split) <;> omega
  · show c q + 0 + hf q + 0 + 0 + 0 ≤ heldOf hl q
    rw [c_eq, hf_eq, held_eq]; (repeat' split) <;> omega
  · -- only `g` changes, which the writer holds a reference to
    rcases hx with hx | hx
    · obtain rfl := heap_ne (hx.heap_of_rd rfl)
      exact .inr (.inl (.root (.inl (by decide))))
    · rw [p_eq] at hx; exact absurd hx (Nat.lt_irrefl 0)
  · -- the one reference gained is `g`'s to `v`, which the thread holds
    by_cases e : x = 0x100
    · subst e
      cases hx
      by_cases ey : y = 0x80
      · subst ey; exact .inr (.inl (.root (.inl (by decide))))
      · simp [s, V₀, l, g₀, g₁, LeanHeap.ofList, List.lookup, ObjBody.refs, ObjBody.fields,
          IsScalar, Ne.symm ey] at hy
    · have : s'.g.V.heap x = s.g.V.heap x := by
        show (if x = 0x100 then _ else _) = _
        exact ite_eq_right_iff.mpr fun h => absurd h e
      rw [this] at hx; rw [hx] at hy
      simp at hy
  · obtain rfl := heap_ne (hx.heap_of_rd rfl)
    cases ho; exact absurd hrc (by decide)
  · -- the one object written, `g`, is multi-threaded: shared
    by_cases e : x = 0x100
    · subst e; cases ho; exact absurd hu (by decide)
    · have : s'.g.V.heap x = s.g.V.heap x := by
        show (if x = 0x100 then _ else _) = _
        exact ite_eq_right_iff.mpr fun h => absurd h e
      rw [this, ho] at ho'; cases ho'; exact absurd hlt (Nat.lt_irrefl _)

/-- **The swap keeps the discipline**, though the caller retains `g`. -/
example : Rely Q hf s.g.V.heap s'.g.V.heap ∧ Discipline Q hf s' :=
  ⟨(step.discipline discipline).1, (step.discipline discipline).2.1⟩

/-! ### What the rule tells apart, from states of the discipline

`g` holds the protected box (`0x40`, multi-threaded) and the caller's
frame holds `g`. In `OnlyPath` the slot is the caller's only path to the
box: swapping it out would leave the box unretained, and it is not
`RefSwapOK`. In `TwoPaths` the frame holds the box directly too: the
swap takes the slot's path out, but the box stays retained, and it is
`RefSwapOK` (each level's retention kept, `RetPolicy.Keeps`). -/
namespace OnlyPath

def gb : Obj := (⟨-2, 16, 0, Layout.tagRef⟩, .sealed .ref 16 [0x40])

def l : List (Nat × Obj) := [(0x40, box (-1)), (0x80, box (-1)), (0x100, gb)]

def hl : List (Nat × Nat) := [(0x80, 1), (0x100, 2)]

def hf : Nat → Nat := heldOf [(0x100, 1)]

def s : RunState :=
  ⟨⟨⟨.ofList l, [], [(0x40, 16), (0x80, 16), (0x100, 16)]⟩, fun _ => none, heldOf hl, [], [], [], [], [],
    [], []⟩, fun _ => 0, fun _ => False, fun _ => False, none⟩

theorem hf_le (q : Nat) : 0 + hf q ≤ heldOf hl q := by
  by_cases h1 : q = 0x40
  · subst h1; decide
  · by_cases h2 : q = 0x100
    · subst h2; decide
    · have : hf q = 0 := by simp [hf, heldOf, List.lookup, beq_false_of_ne h2]
      omega

/-- The box is retained through `g`'s slot. -/
theorem through_g : StableReach hf s.g 0x40 :=
  .edge (y := 0x100) (.root (by decide)) (LeanHeap.stable_eq_some rfl) (by decide) trivial

theorem discipline : Discipline Q hf s where
  noCallLoan _ h := by cases h
  inv := ⟨globalCount_of_check (l := l) (hl := hl) (by decide), fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl hf_le
  committed := RunState.committed_of_nil rfl hf_le
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList l
  present a ha := by subst ha; rfl
  notDeleting _ _ h := by cases h
  retained a o ha _ _ := by subst ha; exact through_g
  owned a o ha ho h := by subst ha; cases ho; exact absurd h (by decide)
  staleSource _ _ h := absurd h (by simp [s])
  deletions := .empty rfl rfl
  tokens := ⟨fun _ h => (by cases h), fun _ h => (by rcases h with h | h <;> cases h)⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  pendingEdge := .of_nil (by simp [s]) fun _ _ => by simp [s]
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne

/-- What the frame reaches after the swap: `g`, and `v` through its slot. -/
theorem post_reach {z : Nat}
    (h : StableReach hf { s.g with V := { s.g.V with heap := s.g.V.heap.set 0x100 (gb.1, g₁.2) } } z) :
    z = 0x100 ∨ z = 0x80 := by
  replace h := h.phys_of_nil rfl
  induction h with
  | @root r hr =>
    left; by_cases e : r = 0x100
    · exact e
    · simp [hf, heldOf, List.lookup, beq_false_of_ne e] at hr
  | @edge y z o hy ho hlt _ ih =>
    rcases ih with rfl | rfl
    · simp [LeanHeap.stable, LeanHeap.set] at ho; subst ho
      right
      by_cases e : z = 0x80
      · exact e
      · simp [ObjBody.stable, g₁, ObjBody.refs, IsScalar, Ne.symm e] at hlt
    · simp [LeanHeap.stable, LeanHeap.set, s, l, LeanHeap.ofList, List.lookup] at ho; subst ho
      simp [ObjBody.stable, box, ObjBody.refs, ObjBody.fields] at hlt

/-- Swapping `v` in for the box is not `RefSwapOK`: the box would be unretained. -/
theorem not_ok : ¬ RefSwapOK [] Q hf c s.g 0x100 gb g₁.2 := fun h => by
  rcases post_reach (h.2.2.2.1 Q hf (List.mem_cons_self ..) 0x40 _ rfl rfl (by decide) through_g) with
    e | e <;> cases e

end OnlyPath


namespace TwoPaths

def gb : Obj := (⟨-2, 16, 0, Layout.tagRef⟩, .sealed .ref 16 [0x40])

def l : List (Nat × Obj) := [(0x40, box (-2)), (0x80, box (-1)), (0x100, gb)]

def hl : List (Nat × Nat) := [(0x40, 1), (0x80, 1), (0x100, 2)]

def hf : Nat → Nat := heldOf [(0x40, 1), (0x100, 1)]

def s : RunState :=
  ⟨⟨⟨.ofList l, [], [(0x40, 16), (0x80, 16), (0x100, 16)]⟩, fun _ => none, heldOf hl, [], [], [], [], [],
    [], []⟩, fun _ => 0, fun _ => False, fun _ => False, none⟩

theorem hf_le (q : Nat) : 0 + hf q ≤ heldOf hl q := by
  by_cases h1 : q = 0x40
  · subst h1; decide
  · by_cases h2 : q = 0x100
    · subst h2; decide
    · have : hf q = 0 := by simp [hf, heldOf, List.lookup, beq_false_of_ne h1, beq_false_of_ne h2]
      omega

/-- The box is retained through `g`'s slot. -/
theorem through_g : StableReach hf s.g 0x40 :=
  .edge (y := 0x100) (.root (by decide)) (LeanHeap.stable_eq_some rfl) (by decide) trivial

theorem discipline : Discipline Q hf s where
  noCallLoan _ h := by cases h
  inv := ⟨globalCount_of_check (l := l) (hl := hl) (by decide), fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl hf_le
  committed := RunState.committed_of_nil rfl hf_le
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList l
  present a ha := by subst ha; rfl
  notDeleting _ _ h := by cases h
  retained a o ha _ _ := by subst ha; exact through_g
  owned a o ha ho h := by subst ha; cases ho; exact absurd h (by decide)
  staleSource _ _ h := absurd h (by simp [s])
  deletions := .empty rfl rfl
  tokens := ⟨fun _ h => (by cases h), fun _ h => (by rcases h with h | h <;> cases h)⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  pendingEdge := .of_nil (by simp [s]) fun _ _ => by simp [s]
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne

/-- **Swapping `v` in for the box is `RefSwapOK`**: the frame retains the
box directly, so the slot's path is not needed. -/
theorem ok : RefSwapOK [] Q hf c s.g 0x100 gb g₁.2 :=
  ⟨⟨16, [0x40], rfl⟩, by decide,
    fun y z hy hz => by
      rw [c_eq] at hy
      by_cases e : y = 0x80
      · subst e
        have : z = 0x80 := by
          induction hz with
          | root h => exact h
          | edge _ ho hlt _ ih => subst ih; cases ho; simp [box, ObjBody.refs, ObjBody.fields] at hlt
        subst this; exact ⟨box (-1), rfl, by decide, GState.not_marked_nil rfl _⟩
      · simp [e] at hy,
    fun P R hm a oa hP _ _ _ => by
      simp only [List.mem_singleton, Prod.mk.injEq] at hm; obtain ⟨rfl, rfl⟩ := hm
      subst hP; exact .root (by decide),
    fun _ op h => nomatch h⟩

/-- The callee's frame, nested in a caller whose frame holds `g` alone
and who keeps its own reference to the box (`calleeHf` adds the
references the caller keeps): the callee's frame is `hf`, the caller's
`hfc`. -/
def hfc : Nat → Nat := heldOf [(0x100, 1)]

/-- What the caller's frame reaches after the swap: `g`, and `v` through its slot. -/
theorem post_reach_c {z : Nat}
    (h : StableReach hfc { s.g with V := { s.g.V with heap := s.g.V.heap.set 0x100 (gb.1, g₁.2) } } z) :
    z = 0x100 ∨ z = 0x80 := by
  replace h := h.phys_of_nil rfl
  induction h with
  | @root r hr =>
    left; by_cases e : r = 0x100
    · exact e
    · simp [hfc, heldOf, List.lookup, beq_false_of_ne e] at hr
  | @edge y z o hy ho hlt _ ih =>
    rcases ih with rfl | rfl
    · simp [LeanHeap.stable, LeanHeap.set] at ho; subst ho
      right
      by_cases e : z = 0x80
      · exact e
      · simp [ObjBody.stable, g₁, ObjBody.refs, IsScalar, Ne.symm e] at hlt
    · simp [LeanHeap.stable, LeanHeap.set, s, l, LeanHeap.ofList, List.lookup] at ho; subst ho
      simp [ObjBody.stable, box, ObjBody.refs, ObjBody.fields] at hlt

/-- **Why each level is asked**: in the callee, whose frame retains the
box directly, the swap is `RefSwapOK` at the top level (`ok`), but not
with the caller's level `(Q, hfc)` consed on, as a callee's run nested
in that caller has it (`OtherStep.resume`): the caller's frame retains
the box only through `g`'s slot. -/
theorem not_ok_nested : ¬ RefSwapOK [(Q, hfc)] Q hf c s.g 0x100 gb g₁.2 := fun h => by
  have hc : StableReach hfc s.g 0x40 :=
    .edge (y := 0x100) (.root (by decide)) (LeanHeap.stable_eq_some rfl) (by decide) trivial
  rcases post_reach_c (h.2.2.2.1 Q hfc (.tail _ (List.mem_singleton_self _)) 0x40 _ rfl rfl
    (by decide) hc) with e | e <;> cases e

end TwoPaths

end RefSwapRetained

/-! ## Another thread's `Ref.set` on a persistent ref the caller retains (PREF)

`RefSwapRetained` with `g` persistent (count 0, a module initializer's
global ref, `lean_mark_persistent`): `ref_maybe_mt` sends a persistent
ref down the atomic path, and the exchange is `EnvStepP.write`'s third
case (`RefSwapOK`, whose count clause, `isUnshared` false, admits a
persistent ref) as for a multi-threaded one. -/

namespace RefSwapRetainedPersistent

open RefSet (g₁ c c_eq p p_eq)

def g₀ : Obj := (⟨0, 16, 0, Layout.tagRef⟩, .sealed .ref 16 [1])

def l : List (Nat × Obj) := [(0x40, box (-1)), (0x80, box (-1)), (0x100, g₀)]

def hl : List (Nat × Nat) := [(0x40, 1), (0x80, 1), (0x100, 2)]

def hf : Nat → Nat := heldOf [(0x40, 1), (0x100, 1)]

abbrev Q : Nat → Prop := (· = 0x40)

def V₀ : AllocView := ⟨.ofList l, [], [(0x40, 16), (0x80, 16), (0x100, 16)]⟩

def s : RunState := ⟨⟨V₀, fun _ => none, heldOf hl, [], [], [], [], [], [], []⟩, fun _ => 0,
    fun _ => False, fun _ => False, none⟩

def s' : RunState :=
  ⟨⟨{ V₀ with heap := V₀.heap.set 0x100 (g₀.1, g₁.2) }, fun _ => none,
    fun y => heldOf hl y + p y - c y, [], [], [], [], [], [], []⟩, fun _ => 0,
        fun _ => False, fun _ => False, none⟩

theorem hf_eq (y : Nat) : hf y = (if y = 0x40 then 1 else 0) + if y = 0x100 then 1 else 0 := by
  by_cases h1 : y = 0x40
  · subst h1; decide
  · by_cases h2 : y = 0x100
    · subst h2; decide
    · simp [hf, heldOf, List.lookup, beq_false_of_ne h1, beq_false_of_ne h2, h1, h2]

theorem held_eq (y : Nat) : heldOf hl y =
    (if y = 0x40 then 1 else 0) + (if y = 0x80 then 1 else 0) + if y = 0x100 then 2 else 0 := by
  by_cases h1 : y = 0x40
  · subst h1; decide
  · by_cases h2 : y = 0x80
    · subst h2; decide
    · by_cases h3 : y = 0x100
      · subst h3; decide
      · simp [heldOf, hl, List.lookup, beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3,
          h1, h2, h3]

/-- The caller retains `g`: the first case of `EnvStepP.write` is closed. -/
theorem retained : Retained hf s.g 0x100 := .root (by decide)

theorem heap_ne {x : Nat} (h : s'.g.V.heap x ≠ s.g.V.heap x) : x = 0x100 :=
  Classical.byContradiction fun hx => h (by
    show (if x = 0x100 then _ else _) = _
    exact ite_eq_right_iff.mpr fun h => absurd h hx)

theorem discipline : Discipline Q hf s where
  noCallLoan _ h := by cases h
  inv := ⟨globalCount_of_check (l := l) (hl := hl) (by decide), fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => by
    show 0 + hf q ≤ heldOf hl q
    rw [hf_eq, held_eq]; (repeat' split) <;> omega
  committed := RunState.committed_of_nil rfl fun q => by
    show 0 + hf q ≤ heldOf hl q
    rw [hf_eq, held_eq]; (repeat' split) <;> omega
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList l
  present a ha := by subst ha; rfl
  notDeleting _ _ h := by cases h
  retained a o ha _ _ := by subst ha; exact .root (by decide)
  owned a o ha ho h := by subst ha; cases ho; exact absurd h (by decide)
  staleSource _ _ h := absurd h (by simp [s])
  deletions := .empty rfl rfl
  tokens := ⟨fun _ h => (by cases h), fun _ h => (by rcases h with h | h <;> cases h)⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  pendingEdge := .of_nil (by simp [s]) fun _ _ => by simp [s]
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne

/-- What `v` reaches is itself: a box has no fields. -/
theorem reach_v {z : Nat} (h : OwnedReach s.g.V.heap s.g.L (fun _ => True) (· = 0x80) z) :
    z = 0x80 := by
  induction h with
  | root h => exact h
  | edge _ ho hlt _ ih => subst ih; cases ho; simp [box, ObjBody.refs, ObjBody.fields] at hlt

/-- The exchange is one the caller can live with: the old word is a scalar. -/
theorem swapOK : RefSwapOK [] Q hf c s.g 0x100 g₀ g₁.2 :=
  ⟨⟨16, [1], rfl⟩, by decide,
    fun y z hy hz => by
      rw [c_eq] at hy
      by_cases e : y = 0x80
      · subst e; obtain rfl := reach_v hz
        exact ⟨box (-1), rfl, by decide, GState.not_marked_nil rfl _⟩
      · simp [e] at hy,
    fun P R hm a oa hP _ _ _ => by
      simp only [List.mem_singleton, Prod.mk.injEq] at hm; obtain ⟨rfl, rfl⟩ := hm
      subst hP; exact .root (by decide),
    fun _ op h => nomatch h⟩

theorem step : OtherStep A [] Q hf c p s s' := by
  have hv : s.g.V.heap 0x100 = some g₀ := rfl
  refine ⟨.write (x := 0x100) (o := g₀) (b := g₁.2) hv .ref
      (fun h => by cases h) (by decide) (.inr (.inr swapOK)) rfl
      (fun _ => rfl) (fun _ => rfl) (fun y => ?_) rfl (fun y => rfl) rfl rfl rfl
      (fun _ y hy => ?_) (fun _ _ => rfl)
      (fun h => nomatch h.2.2.1 0 (by simp [hdrBytes_length])) rfl rfl (.inr (by decide)) rfl rfl (fun _ _ h => by cases h),
    fun q => ?_, fun q => ?_, rfl, fun x hx => ?_, fun x o' y hx hy => ?_,
    fun x o ho hrc hx => ?_, fun x o o' y ho ho' hlt hu _ => ?_, rfl, rfl, (fun _ h => by rcases h with h | h <;> cases h),
      OtherStep.staleRule_of fun _ _ _ _ => rfl,
    fun _ h => absurd h (GState.not_reserved_nil rfl _), fun _ h => absurd h (GState.not_reserved_nil rfl _),
    fun _ hw _ => absurd hw (by rw [GState.writers_nil rfl]; exact List.not_mem_nil), rfl, .inl rfl, GState.PendKept.of_nil rfl, fun _ _ => rfl⟩
  · show c y ≤ heldOf hl y
    rw [c_eq, held_eq]; (repeat' split) <;> omega
  · -- the stored `v` is multi-threaded already
    rw [c_eq] at hy
    by_cases e : y = 0x80
    · subst e; exact ⟨box (-1), rfl, by decide, GState.not_marked_nil rfl _⟩
    · simp [e] at hy
  · show c q + 0 + hf q ≤ heldOf hl q
    rw [c_eq, hf_eq, held_eq]; (repeat' split) <;> omega
  · show c q + 0 + hf q + 0 + 0 + 0 ≤ heldOf hl q
    rw [c_eq, hf_eq, held_eq]; (repeat' split) <;> omega
  · -- only `g` changes, which the writer holds a reference to
    rcases hx with hx | hx
    · obtain rfl := heap_ne (hx.heap_of_rd rfl)
      exact .inr (.inl (.root (.inl (by decide))))
    · rw [p_eq] at hx; exact absurd hx (Nat.lt_irrefl 0)
  · -- the one reference gained is `g`'s to `v`, which the thread holds
    by_cases e : x = 0x100
    · subst e
      cases hx
      by_cases ey : y = 0x80
      · subst ey; exact .inr (.inl (.root (.inl (by decide))))
      · simp [s, V₀, l, g₀, g₁, LeanHeap.ofList, List.lookup, ObjBody.refs, ObjBody.fields,
          IsScalar, Ne.symm ey] at hy
    · have : s'.g.V.heap x = s.g.V.heap x := by
        show (if x = 0x100 then _ else _) = _
        exact ite_eq_right_iff.mpr fun h => absurd h e
      rw [this] at hx; rw [hx] at hy
      simp at hy
  · obtain rfl := heap_ne (hx.heap_of_rd rfl)
    cases ho; exact absurd hrc (by decide)
  · -- the one object written, `g`, is persistent: shared
    by_cases e : x = 0x100
    · subst e; cases ho; exact absurd hu (by decide)
    · have : s'.g.V.heap x = s.g.V.heap x := by
        show (if x = 0x100 then _ else _) = _
        exact ite_eq_right_iff.mpr fun h => absurd h e
      rw [this, ho] at ho'; cases ho'; exact absurd hlt (Nat.lt_irrefl _)

/-- **The swap of the persistent `g` keeps the discipline**, though the
caller retains `g`. -/
example : Rely Q hf s.g.V.heap s'.g.V.heap ∧ Discipline Q hf s' :=
  ⟨(step.discipline discipline).1, (step.discipline discipline).2.1⟩

end RefSwapRetainedPersistent

/-! ## Slot lifecycles and pending tasks

A ref's slot may be replaced by anything; a thunk's closure is claimed
once and its value set once; a task's result is never rewritten. A
pending task (its `m_value` null) is not a state of the global
invariant: the task's slot is a mandatory edge, to address 0. -/

example : SlotWrite (.sealed .ref 16 [1]) (.sealed .ref 16 [0x80]) := .ref

example : SlotWrite (.sealed .thunk 24 [0, 0x80]) (.sealed .thunk 24 [0, 0]) := .thunkClaim (by decide)

example : SlotWrite (.sealed .thunk 24 [0, 0]) (.sealed .thunk 24 [0x80, 0]) := .thunkValue (by decide)

example : ¬ SlotWrite (.sealed .task 24 [1]) (.sealed .task 24 [3]) := fun h => by cases h

example : ¬ SlotWrite (.sealed .thunk 24 [1, 0]) (.sealed .thunk 24 [3, 0]) := fun h => by cases h

example : ¬ SlotWrite (.sealed .thunk 24 [0, 0x80]) (.sealed .thunk 24 [0x90, 0]) := fun h => by
  cases h

example : ¬ GlobalCount (.ofList [(0x100, (⟨1, 24, 0, Layout.tagTask⟩, .sealed .task 24 [0]))])
    (heldOf [(0x100, 1)]) [] [] := fun h =>
  absurd ((h.unref (a := 0) (.inr rfl)).2.2 0x100 _ rfl) (by decide)

/-! ## The call's own steps reach only what it holds

The caller holds the box; another thread alone holds a single-threaded
leaf at `0x80`, which nothing references. No `OwnStep` acquires the
leaf (an increment of it, `p = single 0x80`): the call does not reach
it. -/

namespace OwnReach

def leafSt : Obj := (⟨1, 8, 0, 0⟩, .ctor [] [])

def l : List (Nat × Obj) := [(0x40, box (-1)), (0x80, leafSt)]

def s : RunState :=
  ⟨⟨⟨.ofList l, [], [(0x40, 16), (0x80, 8)]⟩, fun _ => none, heldOf [(0x40, 1), (0x80, 1)], [], [], [], [], [], [], []⟩,
    fun _ => 0, fun _ => False, fun _ => False, none⟩

theorem reach_only {x : Nat} (h : CallAccessible (heldOf [(0x40, 1)]) s x) : x = 0x40 := by
  induction h with
  | @root r hr =>
    rcases hr with hr | ⟨⟨o, ho, h0⟩, -⟩
    · by_cases e : r = 0x40
      · exact e
      · simp [s, heldOf, List.lookup, beq_false_of_ne e] at hr
    · by_cases e1 : r = 0x40
      · exact e1
      · by_cases e2 : r = 0x80
        · subst e2; cases ho; exact absurd h0 (by decide)
        · simp [s, l, LeanHeap.ofList, List.lookup, beq_false_of_ne e1, beq_false_of_ne e2] at ho
  | edge _ ho hlt _ ih =>
    subst ih; cases ho
    simp [box, ObjBody.refs, ObjBody.fields] at hlt

example {c : Nat → Nat} {s' : RunState} :
    ¬ OwnStep A [] (· = 0x40) (heldOf [(0x40, 1)]) c (single 0x80) s s' := fun h => by
  cases h with
  | walk _ _ _ _ _ _ _ _ p0 =>
    have := congrFun p0 0x80; rw [single_self] at this; cases this
  | prim _ _ _ _ hac =>
    rcases hac 0x80 (.inr (by decide)) with h0 | ha
    · cases h0
    · exact absurd (reach_only ha) (by decide)
  | alloc ha hcm =>
    rcases ha.produced (x := 0x80) (by decide) with h0 | ⟨a, -, hc, -⟩
    · cases h0
    · have := hcm a; rw [hc, single_self] at this; exact absurd this (by simp [s])
  | @update y o o' hu =>
    -- an update produces a reference its object held: neither object holds one
    have h1 := hu.act.produced (z := 0x80) (by decide)
    have ho := hu.obj
    by_cases e1 : y = 0x40
    · subst e1; simp [s, l, LeanHeap.ofList, List.lookup] at ho; subst ho
      simp [box, ObjBody.refs, ObjBody.fields] at h1
    · by_cases e2 : y = 0x80
      · subst e2; simp [s, l, LeanHeap.ofList, List.lookup] at ho; subst ho
        simp [leafSt, ObjBody.refs, ObjBody.fields] at h1
      · simp [s, l, LeanHeap.ofList, List.lookup, beq_false_of_ne e1, beq_false_of_ne e2] at ho
  | @thunk y o b obj _ isThunk =>
    -- a thunk's write needs a thunk: neither object is one
    obtain ⟨size, w, hth⟩ := isThunk
    by_cases e1 : y = 0x40
    · subst e1; simp [s, l, LeanHeap.ofList, List.lookup] at obj; subst obj
      simp [box] at hth
    · by_cases e2 : y = 0x80
      · subst e2; simp [s, l, LeanHeap.ofList, List.lookup] at obj; subst obj
        simp [leafSt] at hth
      · simp [s, l, LeanHeap.ofList, List.lookup, beq_false_of_ne e1, beq_false_of_ne e2] at obj
  | @refx y o b hrefx =>
    obtain ⟨obj, _, ok, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hrefx
    -- a ref's exchange needs a ref: neither object is one
    obtain ⟨size, w, hth⟩ := ok.1
    by_cases e1 : y = 0x40
    · subst e1; simp [s, l, LeanHeap.ofList, List.lookup] at obj; subst obj
      simp [box] at hth
    · by_cases e2 : y = 0x80
      · subst e2; simp [s, l, LeanHeap.ofList, List.lookup] at obj; subst obj
        simp [leafSt] at hth
      · simp [s, l, LeanHeap.ofList, List.lookup, beq_false_of_ne e1, beq_false_of_ne e2] at obj

end OwnReach

/-! ## Skipped increments are of untracked counts (`Prim.skipsUntracked`) -/

/-- The call's own increment records no skip, which `Prim.skipsUntracked`
derives rather than assumes. -/
example (rd : ByteReader) : SkipsUntracked (s₁ rd).g.L (s₂ rd).g.L (s₂ rd).g.V.heap :=
  (envPrim₂ rd).1.skipsUntracked

/-- `incRefN_le_stickyDrop`'s hypothesis is satisfiable: `lean_inc_ref` of
a frozen count (`LEAN_RC_STICKY`) skips its increment, and leaves the
count there. -/
example : 0 < incSkipped Layout.rcSticky 1 ∧ incRefN Layout.rcSticky 1 ≤ Layout.rcStickyDrop :=
  have h : 0 < incSkipped Layout.rcSticky 1 := by decide
  ⟨h, incRefN_le_stickyDrop (by simp [RcRange, Layout.rcSticky, Layout.intMin, Layout.intMax]) h⟩

/-- An unstuck multi-threaded count's increment skips nothing. -/
example : incSkipped (-3) 1 = 0 := by decide

/-! ## A deletion paused across the call's step

The drop test's scenario, with the other thread's deletion of `P` taken
a step at a time (`DelStep`) and the call's increment of the box between
the drop of `P`'s field and `P`'s free: the drop of the last reference
to `P` starts its deletion (`start`: `P` single-threaded at 1, so no
byte is written), the drop of its field takes the box from `-3` to `-2`
(`scanLive`, `P`'s edge `stale`), the call increments the box, the
deletion frees `P` (`free`) and ends (`finish`). Each deletion step is
an `OtherStep` by `DelStep.otherStep` (the box, which the drop of the
field changes, is reached from `P`, being deleted: `DelAccess`), and
`GRun.call` gives the discipline at the end, with the deletions' shape
at each step (`EnvStep.shape`), and the `Rely` step on the box: its
count moved by the deletion and the call, never freed. -/

namespace PausedDeletion

open LeanObjectModelTests.RelySteps (P box V₀ held₀ mine caller Q footprint setRcBytes
  setRcBytes_at setRcBytes_writes wf₀ s₀ discipline₀)

/-- The threads' references once the other thread's drop of `P` begins. -/
def held₁ : Nat → Nat := fun q => held₀ q - single 0x400 q

/-- After the drop of `P`'s field: the box at `-2`, `P` still allocated. -/
def W₂ : AllocView := { V₀ with heap := V₀.heap.setRc 0x40 ((fun _ => (-2 : Int)) (box (-3)).1.rc) }

/-- After the call's increment: the box at `-3`. -/
def W₃ : AllocView := { W₂ with heap := W₂.heap.setRc 0x40 ((fun rc => incRefN rc 1) (box (-2)).1.rc) }

/-- After `P`'s free. -/
def W₄ : AllocView := W₃.freeObj 0x400

def held₃ : Nat → Nat := fun q => held₁ q + (fun q => if q = 0x40 then 1 else 0) q - (fun _ => 0) q

def mine₃ : Nat → Nat := fun q => mine q + (fun q => if q = 0x40 then 1 else 0) q - (fun _ => 0) q

def L₃ : List InFlight := [.stale 0x400 0x40] ++ List.replicate (incSkipped (box (-2)).1.rc 1) (.skippedInc 0x40)

def t₁ (rd : ByteReader) : RunState := ⟨⟨V₀, rd, held₁, [], [0x400], [⟨some (0x400, 0), [], none⟩], [], [], [], []⟩, mine,
    fun _ => False, fun _ => False, none⟩

def t₂ (rd : ByteReader) : RunState :=
  ⟨⟨W₂, setRcBytes rd (-2), held₁, [.stale 0x400 0x40], [0x400], [⟨some (0x400, 1), [], none⟩], [], [], [], []⟩, mine,
      fun _ => False, fun _ => False, none⟩

def t₃ (rd : ByteReader) : RunState :=
  ⟨⟨W₃, setRcBytes (setRcBytes rd (-2)) (-3), held₃, L₃, [0x400], [⟨some (0x400, 1), [], none⟩], [], [], [], []⟩, mine₃,
      fun _ => False, fun _ => False, none⟩

def t₄ (rd : ByteReader) : RunState :=
  ⟨⟨W₄, setRcBytes (setRcBytes rd (-2)) (-3), held₃, [], [], [⟨none, [], none⟩], [], [], [], []⟩, mine₃,
      fun _ => False, fun _ => False, none⟩

def t₅ (rd : ByteReader) : RunState :=
  ⟨⟨W₄, setRcBytes (setRcBytes rd (-2)) (-3), held₃, [], [], [], [], [], [], []⟩, mine₃,
      fun _ => False, fun _ => False, none⟩

/-- Every view of the run holds `P` and the box, or less. -/
theorem heap_only {x : Nat} {o : Obj} {H : LeanHeap} (hH : H = V₀.heap ∨ H = W₂.heap ∨ H = W₃.heap ∨ H = W₄.heap)
    (ho : H x = some o) : (x = 0x400 ∧ o = P) ∨ (x = 0x40 ∧ o.1.rc < 0 ∧ isUnshared o.1.rc = false) := by
  by_cases e1 : x = 0x400
  · subst e1
    left; refine ⟨rfl, ?_⟩
    rcases hH with rfl | rfl | rfl | rfl <;> first | (cases ho; rfl) | simp [W₄, AllocView.freeObj, LeanHeap.erase] at ho
  by_cases e2 : x = 0x40
  · subst e2; right; refine ⟨rfl, ?_⟩
    rcases hH with rfl | rfl | rfl | rfl <;> cases ho <;> decide
  · have b1 : (x == 0x400) = false := beq_false_of_ne e1
    have b2 : (x == 0x40) = false := beq_false_of_ne e2
    rcases hH with rfl | rfl | rfl | rfl <;>
      simp [W₄, W₃, W₂, V₀, AllocView.freeObj, LeanHeap.erase, LeanHeap.setRc,
        LeanObjectModelTests.RelySteps.l₀, LeanHeap.ofList, List.lookup, b1, b2, e1, e2] at ho

/-- The call and its caller hold no single-threaded object: `P` is the
other thread's. -/
theorem no_st {H : LeanHeap} (hH : H = V₀.heap ∨ H = W₂.heap ∨ H = W₃.heap ∨ H = W₄.heap)
    {m : Nat → Nat} (hm : m 0x400 = 0) (x : Nat) (o : Obj) (ho : H x = some o)
    (hpos : isUnshared o.1.rc = true) : m x + caller x = 0 := by
  rcases heap_only hH ho with ⟨rfl, -⟩ | ⟨-, -, hsh⟩
  · rw [hm]; decide
  · rw [hpos] at hsh; cases hsh

theorem held₁_eq (q : Nat) : held₁ q = heldOf [(0x40, 2)] q := by
  simp only [held₁, held₀, heldOf, List.lookup]
  by_cases h1 : q = 0x400
  · subst h1; decide
  · have e1 : (q == 0x400) = false := beq_false_of_ne h1
    simp [e1, single_ne h1]

theorem le₁ (q : Nat) : 0 + mine q + caller q ≤ held₁ q := by
  rw [held₁_eq]; simp only [mine, caller, heldOf, List.lookup]
  by_cases h : q = 0x40
  · subst h; decide
  · have e : (q == 0x40) = false := beq_false_of_ne h
    simp [e]

theorem le₃ (q : Nat) : 0 + mine₃ q + caller q ≤ held₃ q := by
  have := le₁ q
  simp only [mine₃, held₃]; omega

theorem start (rd : ByteReader) (hV : V₀.WF A rd) : DelStep A (single 0x400) (s₀ rd).g (t₁ rd).g :=
  .start (a := 0x400) (o := P) rfl (fun h => by cases h) (fun _ _ => ⟨nofun, nofun⟩) (by decide)
    (show held₀ 0x400 = 1 by decide) (fun _ h => by cases h) (fun _ => rfl) (hV.countWordAt rfl)
    ⟨16, List.mem_cons_self⟩ rfl
    (fun _ _ => rfl) (fun h => absurd rfl h) (fun _ => rfl) rfl rfl rfl rfl rfl

theorem upd₂ (rd : ByteReader) :
    RcUpdate (fun _ => (-2 : Int)) 0x40 V₀ rd W₂ (setRcBytes rd (-2)) :=
  ⟨box (-3), rfl, rfl, setRcBytes_writes rd (-2), setRcBytes_at rd (-2)⟩

theorem scan (rd : ByteReader) (hV : V₀.WF A rd) : DelStep A (fun _ => 0) (t₁ rd).g (t₂ rd).g :=
  .scanLive (i := 0) (a := 0x400) (k := 0) (w := 0x40) (o := P) (ow := box (-3)) (rc' := -2)
    rfl rfl rfl (by decide) ((hV.1.objAt rfl).delScanRead 0) rfl (hV.countWordAt rfl) (by decide) (upd₂ rd)
    rfl rfl (show [InFlight.stale 0x400 0x40] = ([] ++ if (rawCount (box (-3)).1.rc).isSome ∧
      (-2 : Int) = (box (-3)).1.rc then [.skippedDrop 0x40] else []) ++ [.stale 0x400 0x40] by decide) rfl rfl

theorem wf₂ {rd : ByteReader} (hV : V₀.WF A rd) : W₂.WF A (setRcBytes rd (-2)) :=
  hV.rcUpdate (upd₂ rd) fun _ _ => by decide

theorem inc₃ (rd : ByteReader) :
    IncRefN 0x40 1 W₂ (setRcBytes rd (-2)) (.ok (W₃, setRcBytes (setRcBytes rd (-2)) (-3))) := by
  refine ⟨box (-2), rfl, rfl, setRcBytes_writes _ _, ?_⟩
  have e : incRefN (box (-2)).1.rc 1 = -3 := by decide
  show BytesAt _ _ (rcBytes (incRefN (box (-2)).1.rc 1))
  rw [e]; exact setRcBytes_at _ _

theorem wf₃ {rd : ByteReader} (hV : V₀.WF A rd) : W₃.WF A (setRcBytes (setRcBytes rd (-2)) (-3)) :=
  (wf₂ hV).rcUpdate (f := fun rc => incRefN rc 1) (inc₃ rd) fun _ hr => incRefN_range 1 hr

theorem prim₃ {rd : ByteReader} (hV : V₀.WF A rd) :
    Prim A (fun _ => 0) (fun q => if q = 0x40 then 1 else 0) (t₂ rd).g W₃
      (setRcBytes (setRcBytes rd (-2)) (-3)) L₃ :=
  .incRefN (o := box (-2)) (show (0x40 : Nat) ∉ [0x400] by decide) rfl
    (by simp [RcRange, box, Layout.intMin, Layout.intMax]) ((wf₂ hV).countWordAt rfl)
    ((wf₂ hV).incCountApart 0x40) (by decide) (inc₃ rd)

theorem free (rd : ByteReader) (hV : V₀.WF A rd) : DelStep A (fun _ => 0) (t₃ rd).g (t₄ rd).g :=
  .free (i := 0) (a := 0x400) (k := 1) (o := P) rfl rfl rfl rfl (((wf₃ hV).1.objAt rfl).delFreeRead 1)
    ⟨16, List.mem_cons_self⟩ ⟨P, 16, rfl, List.mem_cons_self, rfl, fun _ _ => rfl⟩ rfl
    (show ([] : List Nat) = [0x400].erase 0x400 by decide)
    (show ([] : List InFlight) = L₃.filter (fun x => x.src ≠ some 0x400) by decide) rfl rfl

theorem finish (rd : ByteReader) : DelStep A (fun _ => 0) (t₄ rd).g (t₅ rd).g :=
  .finish (i := 0) rfl rfl rfl rfl rfl rfl rfl rfl

theorem inv₂ {rd : ByteReader} (hV : V₀.WF A rd) : (t₂ rd).g.Inv :=
  (scan rd hV).inv ((start rd hV).inv (discipline₀ rd).inv (.empty rfl rfl))
    ((start rd hV).shape (discipline₀ rd).inv (.empty rfl rfl))

theorem inv₃ {rd : ByteReader} (hV : V₀.WF A rd) : (t₃ rd).g.Inv := by
  obtain ⟨o, ho, hG⟩ := (inv₂ hV).incRefN (show (0x40 : Nat) ∉ [0x400] by decide)
    (fun o h => by cases h; simp [RcRange, Layout.intMin, Layout.intMax]) (inc₃ rd)
  cases ho
  have e : held₃ = fun c => held₁ c + if c = 0x40 then 1 else 0 := funext fun q => by simp [held₃]
  show GlobalInv W₃ held₃ L₃ [0x400]
  rw [e]; exact hG

theorem envPrim₃ {rd : ByteReader} (hV : V₀.WF A rd) :
    EnvPrim A (fun _ => 0) (fun q => if q = 0x40 then 1 else 0) (t₂ rd).g (t₃ rd).g :=
  ⟨prim₃ hV, rfl, rfl, inv₃ hV, rfl, rfl, rfl, rfl, rfl⟩

theorem ownStep {rd : ByteReader} (hV : V₀.WF A rd) :
    OwnStep A [] Q caller (fun _ => 0) (fun q => if q = 0x40 then 1 else 0) (t₂ rd) (t₃ rd) := by
  refine .prim (envPrim₃ hV) (fun c o hc ho h => ?_) (fun q => Nat.zero_le _) rfl
    (fun x hx => ?_) rfl rfl (GState.callIdle_nil rfl)
  · obtain rfl := footprint hc; cases ho; exact absurd h (by decide)
  · have hx' : x = 0x40 := by
      rcases hx with hx | hx
      · refine Classical.byContradiction fun e => hx ?_
        show W₂.heap.setRc 0x40 _ x = W₂.heap x
        simp [LeanHeap.setRc, e]
      · by_cases e : x = 0x40
        · exact e
        · simp [e] at hx
    subst hx'
    exact .inr (.root (.inl (show 0 < mine 0x40 + caller 0x40 by decide)))

theorem run {rd : ByteReader} (hV : V₀.WF A rd) :
    GRun (OwnStep A [] Q caller) (OtherStep A [] Q caller) (fun q => (fun _ => 0) q + (fun _ => 0) q)
      (fun q => (fun q => if q = 0x40 then 1 else 0) q + (fun _ => 0) q) (s₀ rd) (t₅ rd) := by
  have hinv₀ := (discipline₀ rd).inv
  have hsh₀ : (s₀ rd).g.DelShape := .empty rfl rfl
  have hinv₁ := (start rd hV).inv hinv₀ hsh₀
  have hsh₁ := (start rd hV).shape hinv₀ hsh₀
  have hsh₂ := (scan rd hV).shape hinv₁ hsh₁
  have hsh₃ := (EnvStepP.prim (Ψ := []) (P := fun _ => False) (Q := Q) (hf := caller) (envPrim₃ hV)).shape (Ψ := []) (inv₂ hV) hsh₂
  have hinv₄ := (free rd hV).inv (inv₃ hV) hsh₃
  have hsh₄ := (free rd hV).shape (inv₃ hV) hsh₃
  have hl₀ : (s₀ rd).g.V.LaidOff A (fun _ => True) (s₀ rd).g.rd := hV.laid.laidOff
  have hl₁ := (start rd hV).laid hl₀
  have hl₂ := (scan rd hV).laid hl₁
  have hl₃ := (envPrim₃ hV).1.laid hl₂
  have hl₄ := (free rd hV).laid hl₃
  refine .env ((start rd hV).otherStep hinv₀ hsh₀ hl₀ (RunState.consumed_of_nil rfl fun q => ?_) (RunState.pending_of_nil rfl fun q => ?_) rfl
    (fun x o ho hpos _ => no_st (.inl rfl) (show mine 0x400 = 0 by decide) x o ho hpos)
    rfl rfl rfl rfl (fun _ h => by rcases h with h | h <;> cases h) rfl
    (fun _ h => absurd h (GState.not_reserved_nil rfl _)) (fun _ h => absurd h (GState.not_reserved_nil rfl _))
    (.of_nil rfl fun _ _ => by simp [s₀])
    (discipline₀ rd).callDone) ?_
  · have := le₁ q
    simp only [s₀, held₁] at this ⊢
    by_cases e : q = 0x400
    · subst e; decide
    · rw [single_ne e] at this ⊢; omega
  · have := le₁ q
    simp only [s₀, held₁] at this ⊢
    by_cases e : q = 0x400
    · subst e; decide
    · rw [single_ne e] at this ⊢; omega
  refine .env ((scan rd hV).otherStep hinv₁ hsh₁ hl₁ (RunState.consumed_of_nil rfl fun q => le₁ q) (RunState.pending_of_nil rfl fun q => le₁ q) rfl
    (fun x o ho hpos _ => no_st (.inl rfl) (show mine 0x400 = 0 by decide) x o ho hpos)
    rfl rfl rfl rfl (fun _ h => by rcases h with h | h <;> cases h) rfl
    (fun _ h => absurd h (GState.not_reserved_nil rfl _)) (fun _ h => absurd h (GState.not_reserved_nil rfl _))
    (.of_nil rfl fun _ _ => by simp [t₁])
    (fun _ h => absurd h (by simp [t₁]))) ?_
  refine .own (ownStep hV) ?_
  refine .env ((free rd hV).otherStep (inv₃ hV) hsh₃ hl₃ (RunState.consumed_of_nil rfl fun q => le₃ q) (RunState.pending_of_nil rfl fun q => le₃ q) rfl
    (fun x o ho hpos _ => no_st (.inr (.inr (.inl rfl))) (show mine₃ 0x400 = 0 by decide) x o ho hpos)
    rfl rfl rfl rfl (fun _ h => by rcases h with h | h <;> cases h) rfl
    (fun _ h => absurd h (GState.not_reserved_nil rfl _)) (fun _ h => absurd h (GState.not_reserved_nil rfl _))
    (.of_nil rfl fun _ _ => List.count_eq_zero.mpr (by simp [t₃, L₃]))
    (fun _ h => absurd h (by simp [t₃, L₃]))) ?_
  refine .env ((finish rd).otherStep hinv₄ hsh₄ hl₄ (RunState.consumed_of_nil rfl fun q => le₃ q) (RunState.pending_of_nil rfl fun q => le₃ q) rfl
    (fun x o ho hpos _ => no_st (.inr (.inr (.inr rfl))) (show mine₃ 0x400 = 0 by decide) x o ho hpos)
    rfl rfl rfl rfl (fun _ h => by rcases h with h | h <;> cases h) rfl
    (fun _ h => absurd h (GState.not_reserved_nil rfl _)) (fun _ h => absurd h (GState.not_reserved_nil rfl _))
    (.of_nil rfl fun _ _ => by simp [t₄])
    (fun _ h => absurd h (by simp [t₄]))) (.done _)

/-- The theorems apply with the deletion paused across the call's step:
the discipline at the end, the box's `Rely` step from the entry's heap
to the end's (`P` freed, the box at `-3`), and the call's two
references. -/
example : ∃ rd, Discipline Q caller (t₅ rd) ∧ Rely Q caller V₀.heap W₄.heap ∧
    (t₅ rd).mine 0x40 = 2 ∧ W₄.heap 0x400 = none ∧ W₄.heap 0x40 = some (box (-3)) := by
  obtain ⟨rd, hV⟩ := wf₀
  obtain ⟨hd, -, -, -, hr⟩ := (run hV).call (discipline₀ rd)
  exact ⟨rd, hd, hr, show mine₃ 0x40 = 2 by decide, by simp [W₄, AllocView.freeObj, LeanHeap.erase],
    rfl⟩

end PausedDeletion

/-! ## A deletion that pushes and pops

Non-vacuity of the worklist's steps: another thread drops its one
reference to a constructor `P'` (at `0x400`) whose one field `C` (at
`0x80`, single-threaded at 1, no fields) has no other reference. The
deletion starts (`start`); the drop of the field exhausts `C`, which is
pushed (`scanFinal`: its null link written over its header's low six
bytes, `LinkAt`); `P'` is freed (`free`, its reads through the link
write, `DelFreeRead.link`'s frame); `C` is popped through its link (`pop`)
and freed (`free`); and the deletion ends (`finish`). Each is an
`OtherStep` (`DelStep.otherStep`), and the run is a `GRun` from a state
of the discipline, with nothing protected, to one with nothing
allocated and no deletion in progress. -/

namespace PushPop

def P' : Obj := (⟨1, 16, 1, 0⟩, .ctor [0x80] [])

def C : Obj := (⟨1, 8, 0, 0⟩, .ctor [] [])

def l : List (Nat × Obj) := [(0x400, P'), (0x80, C)]

def V : AllocView := ⟨.ofList l, [], [(0x400, 16), (0x80, 8)]⟩

def held : Nat → Nat := heldOf [(0x400, 1)]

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

/-- The bytes with `C`'s link null. -/
def setLink (rd : ByteReader) : ByteReader := fun x =>
  if 0x80 ≤ x ∧ x < 0x86 then (leBytes 6 0)[x - 0x80]? else rd x

theorem setLink_at (rd : ByteReader) : LinkAt (setLink rd) 0x80 0 := by
  intro i hi
  have hi' : i < 6 := by simpa using hi
  simp only [setLink, show 0x80 ≤ 0x80 + i ∧ 0x80 + i < 0x86 by omega, and_self, ↓reduceIte,
    Nat.add_sub_cancel_left]
  exact List.getElem?_eq_getElem hi

theorem setLink_writes (rd : ByteReader) : WritesOnly rd (setLink rd) 0x80 6 := by
  intro x hx
  simp only [setLink]
  split
  · omega
  · rfl

def held₁ : Nat → Nat := fun q => held q - single 0x400 q

def V₁ : AllocView := V.freeObj 0x400

def V₂ : AllocView := V₁.freeObj 0x80

def u₀ (rd : ByteReader) : RunState := ⟨⟨V, rd, held, [], [], [], [], [], [], []⟩, fun _ => 0,
    fun _ => False, fun _ => False, none⟩

def u₁ (rd : ByteReader) : RunState :=
  ⟨⟨V, rd, held₁, [], [0x400], [⟨some (0x400, 0), [], none⟩], [], [], [], []⟩, fun _ => 0,
      fun _ => False, fun _ => False, none⟩

def u₂ (rd : ByteReader) : RunState :=
  ⟨⟨V, setLink rd, held₁, [.stale 0x400 0x80], [0x80, 0x400], [⟨some (0x400, 1), [0x80], none⟩], [], [], [], []⟩,
    fun _ => 0, fun _ => False, fun _ => False, none⟩

def u₃ (rd : ByteReader) : RunState :=
  ⟨⟨V₁, setLink rd, held₁, [], [0x80], [⟨none, [0x80], none⟩], [], [], [], []⟩, fun _ => 0,
      fun _ => False, fun _ => False, none⟩

def u₄ (rd : ByteReader) : RunState :=
  ⟨⟨V₁, setLink rd, held₁, [], [0x80], [⟨some (0x80, 0), [], none⟩], [], [], [], []⟩, fun _ => 0,
      fun _ => False, fun _ => False, none⟩

def u₅ (rd : ByteReader) : RunState := ⟨⟨V₂, setLink rd, held₁, [], [], [⟨none, [], none⟩], [], [], [], []⟩, fun _ => 0,
    fun _ => False, fun _ => False, none⟩

def u₆ (rd : ByteReader) : RunState := ⟨⟨V₂, setLink rd, held₁, [], [], [], [], [], [], []⟩, fun _ => 0,
    fun _ => False, fun _ => False, none⟩

theorem start (rd : ByteReader) (hV : V.WF A rd) : DelStep A (single 0x400) (u₀ rd).g (u₁ rd).g :=
  .start (a := 0x400) (o := P') rfl (fun h => by cases h) (fun _ _ => ⟨nofun, nofun⟩) (by decide)
    (show held 0x400 = 1 by decide) (fun _ h => by cases h) (fun _ => rfl) (hV.countWordAt rfl)
    ⟨16, List.mem_cons_self⟩ rfl (fun _ _ => rfl) (fun h => absurd rfl h) (fun _ => rfl) rfl rfl rfl
    rfl rfl

/-- `C`'s top header bytes, which `set_next` and `get_next` read. -/
theorem high {rd : ByteReader} (hV : V.WF A rd) : ∀ j < 2, (rd (0x80 + Layout.offOther + j)).isSome :=
  fun j hj => by
    have := (hV.1.objAt (show V.heap 0x80 = some C from rfl)).topBytes j (by simpa using hj)
    rw [this]; rfl

theorem highLink {rd : ByteReader} (hV : V.WF A rd) :
    ∀ j < 2, (setLink rd (0x80 + Layout.offOther + j)).isSome := fun j hj => by
  have h := high hV j hj
  simp only [Layout.offOther] at h ⊢
  unfold setLink; rw [ite_eq_right_of_eq_false _ _ (eq_false (show ¬ (128 ≤ 128 + 6 + j ∧ 128 + 6 + j < 134) by omega))]; exact h

theorem push (rd : ByteReader) (hV : V.WF A rd) : DelStep A (fun _ => 0) (u₁ rd).g (u₂ rd).g :=
  .scanFinal (i := 0) (a := 0x400) (k := 0) (w := 0x80) (o := P') (ow := C) rfl rfl rfl
    (by decide) ((hV.1.objAt rfl).delScanRead 0) rfl (hV.countWordAt rfl) (by decide)
    (show held₁ 0x80 = 0 by decide) (fun _ h => by cases h) (fun _ => rfl)
    (fun _ _ => ⟨nofun, nofun⟩) ⟨8, List.mem_cons_of_mem _ List.mem_cons_self⟩
    (by unfold Packable; decide) rfl (setLink_writes rd) (setLink_at rd) rfl rfl rfl rfl (high hV) rfl

theorem freeP (rd : ByteReader) (hV : V.WF A rd) : DelStep A (fun _ => 0) (u₂ rd).g (u₃ rd).g :=
  .free (i := 0) (a := 0x400) (k := 1) (o := P') rfl rfl rfl rfl
    (((hV.1.objAt rfl).frame fun x h1 _ => setLink_writes rd x (.inr (by omega))).delFreeRead 1)
    ⟨16, List.mem_cons_self⟩ ⟨P', 16, rfl, List.mem_cons_self, rfl, fun _ _ => rfl⟩ rfl
    (show [0x80] = [0x80, 0x400].erase 0x400 by decide)
    (show ([] : List InFlight) = [InFlight.stale 0x400 0x80].filter (fun x => x.src ≠ some 0x400)
      by decide) rfl rfl

theorem pop (rd : ByteReader) (hV : V.WF A rd) : DelStep A (fun _ => 0) (u₃ rd).g (u₄ rd).g :=
  .pop (i := 0) (t := 0x80) (rest := []) rfl rfl rfl (setLink_at rd) rfl rfl rfl rfl rfl rfl
    (highLink hV) rfl

theorem freeC (rd : ByteReader) (hV : V.WF A rd) : DelStep A (fun _ => 0) (u₄ rd).g (u₅ rd).g :=
  .free (i := 0) (a := 0x80) (k := 0) (o := C) rfl rfl rfl rfl
    (((hV.1.objAt (show V.heap 0x80 = some C from rfl)).delFreeRead 0).link (setLink_writes rd))
    ⟨8, show (0x80, 8) ∈ V₁.blocks by decide⟩
    ⟨C, 8, rfl, show (0x80, 8) ∈ V₁.blocks by decide, rfl, fun _ _ => rfl⟩ rfl
    (show ([] : List Nat) = [0x80].erase 0x80 by decide) rfl rfl rfl

theorem finish (rd : ByteReader) : DelStep A (fun _ => 0) (u₅ rd).g (u₆ rd).g :=
  .finish (i := 0) rfl rfl rfl rfl rfl rfl rfl rfl

theorem discipline (rd : ByteReader) : Discipline (fun _ => False) (fun _ => 0) (u₀ rd) where
  noCallLoan _ h := by cases h
  inv := show GlobalInv V held [] [] from
    ⟨globalCount_of_check (l := l) (hl := [(0x400, 1)]) (by decide), fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun _ => Nat.zero_le _
  committed := RunState.committed_of_nil rfl fun _ => Nat.zero_le _
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList l
  present _ h := h.elim
  notDeleting _ h := h.elim
  retained _ _ h := h.elim
  owned _ _ h := h.elim
  staleSource _ _ h := absurd h (by simp [u₀])
  deletions := .empty rfl rfl
  tokens := ⟨fun _ h => (by cases h), fun _ h => (by rcases h with h | h <;> cases h)⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  pendingEdge := .of_nil (by simp [u₀]) fun _ _ => by simp [u₀]
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne

theorem run {rd : ByteReader} (hV : V.WF A rd) :
    GRun (OwnStep A [] (fun _ => False) (fun _ => 0)) (OtherStep A [] (fun _ => False) (fun _ => 0))
      (fun _ => 0) (fun _ => 0) (u₀ rd) (u₆ rd) := by
  have hinv₀ := (discipline rd).inv
  have hsh₀ : (u₀ rd).g.DelShape := .empty rfl rfl
  have hinv₁ := (start rd hV).inv hinv₀ hsh₀
  have hsh₁ := (start rd hV).shape hinv₀ hsh₀
  have hinv₂ := (push rd hV).inv hinv₁ hsh₁
  have hsh₂ := (push rd hV).shape hinv₁ hsh₁
  have hinv₃ := (freeP rd hV).inv hinv₂ hsh₂
  have hsh₃ := (freeP rd hV).shape hinv₂ hsh₂
  have hinv₄ := (pop rd hV).inv hinv₃ hsh₃
  have hsh₄ := (pop rd hV).shape hinv₃ hsh₃
  have hinv₅ := (freeC rd hV).inv hinv₄ hsh₄
  have hsh₅ := (freeC rd hV).shape hinv₄ hsh₄
  have hl₀ : (u₀ rd).g.V.LaidOff A (fun _ => True) (u₀ rd).g.rd := hV.laid.laidOff
  have hl₁ := (start rd hV).laid hl₀
  have hl₂ := (push rd hV).laid hl₁
  have hl₃ := (freeP rd hV).laid hl₂
  have hl₄ := (pop rd hV).laid hl₃
  have hl₅ := (freeC rd hV).laid hl₄
  have adm : ∀ {c : Nat → Nat} {s s' : RunState} {X : Nat → Prop}, DelStep A c s.g s'.g → s.g.Inv →
      s.g.DelShape → s.g.V.LaidOff A X s.g.rd → (∀ q, c q ≤ s.g.held q) → s.mine = (fun _ => 0) → s'.mine = s.mine →
      s'.g.raw = s.g.raw → s'.g.resv = s.g.resv → s'.mineTok = s.mineTok → s'.hfTok = s.hfTok →
      (∀ b, ¬ (s.mineTok b ∨ s.hfTok b)) → s'.g.marks = s.g.marks → s.g.marks = [] →
      (∀ r a, s.g.L.count (.edgeInc r a) = 0) → s.g.pend = [] →
      (∀ q, s.g.L.count (.incPending q) = 0) → s'.g.pend = s.g.pend →
      OtherStep A [] (fun _ => False) (fun _ => 0) c (fun _ => 0) s s' :=
    fun h hinv hsh hl hc hm hm' hraw hresv hmt hht h0 hmk hnil hL hp0 hi0 hpd => h.otherStep hinv hsh hl
      (RunState.consumed_of_nil hnil fun q => by rw [hm]; exact hc q)
      (RunState.pending_of_nil hnil (fun q => by rw [hm]; exact hc q) hp0 hi0) hm' (fun x _ _ _ _ => by rw [hm]) hraw hresv hmt hht
      (fun b hb => absurd hb (h0 b)) (by rw [hmk, hnil]; rfl) (fun _ h => absurd h (GState.not_reserved_nil hnil _))
      (fun _ h => absurd h (GState.not_reserved_nil hnil _))
      (.of_nil hp0 hL)
      (fun _ h => absurd h (by rw [hnil]; exact List.not_mem_nil)) hpd (GState.PendKept.of_nil hp0)
  refine .env (adm (start rd hV) hinv₀ hsh₀ hl₀ (start rd hV).consumed_le rfl rfl rfl rfl rfl rfl
    (fun _ h => by rcases h with h | h <;> cases h) rfl rfl (fun _ _ => by simp [u₀]) rfl (fun _ => rfl) rfl) ?_
  refine .env (adm (push rd hV) hinv₁ hsh₁ hl₁ (fun _ => Nat.zero_le _) rfl rfl rfl rfl rfl rfl
    (fun _ h => by rcases h with h | h <;> cases h) rfl rfl (fun _ _ => by simp [u₁]) rfl (fun _ => rfl) rfl) ?_
  refine .env (adm (freeP rd hV) hinv₂ hsh₂ hl₂ (fun _ => Nat.zero_le _) rfl rfl rfl rfl rfl rfl
    (fun _ h => by rcases h with h | h <;> cases h) rfl rfl (fun _ _ => by simp [u₂]) rfl (fun _ => rfl) rfl) ?_
  refine .env (adm (pop rd hV) hinv₃ hsh₃ hl₃ (fun _ => Nat.zero_le _) rfl rfl rfl rfl rfl rfl
    (fun _ h => by rcases h with h | h <;> cases h) rfl rfl (fun _ _ => by simp [u₃]) rfl (fun _ => rfl) rfl) ?_
  refine .env (adm (freeC rd hV) hinv₄ hsh₄ hl₄ (fun _ => Nat.zero_le _) rfl rfl rfl rfl rfl rfl
    (fun _ h => by rcases h with h | h <;> cases h) rfl rfl (fun _ _ => by simp [u₄]) rfl (fun _ => rfl) rfl) ?_
  exact .env (adm (finish rd) hinv₅ hsh₅ hl₅ (fun _ => Nat.zero_le _) rfl rfl rfl rfl rfl rfl
    (fun _ h => by rcases h with h | h <;> cases h) rfl rfl (fun _ _ => by simp [u₅]) rfl (fun _ => rfl) rfl) (.done _)

/-- The run ends in the discipline, with both objects freed and no
deletion in progress. -/
example : ∃ rd, Discipline (fun _ => False) (fun _ => 0) (u₆ rd) ∧ (u₆ rd).g.V.heap 0x400 = none ∧
    (u₆ rd).g.V.heap 0x80 = none ∧ (u₆ rd).g.D = [] ∧ (u₆ rd).g.dels = [] := by
  obtain ⟨rd, hV⟩ := wf
  exact ⟨rd, ((run hV).call (discipline rd)).1, show V₂.heap 0x400 = none by decide,
    show V₂.heap 0x80 = none by decide, rfl, rfl⟩

/-- A free reads only the size its free uses: `P'`'s free, its field
dropped, holds with the field's slot unreadable (`lean_free_small_object`
reads nothing, and the loop does not reread a dropped slot). -/
example (rd : ByteReader) : DelFreeRead (fun x => if x = 0x408 then none else rd x) 0x400 P' 1 :=
  ⟨by decide, fun h => absurd h (by decide), trivial⟩

end PushPop

/-! ## Another thread's allocation lifecycle

Non-vacuity of `AllocStep` (`EnvStepP.alloc`): from an empty heap,
another thread allocates a block (`mi_malloc`, its storage token in
`raw`), initializes its bytes, adopts the object `C` there (the
thread's one reference to it), reserves a zero-byte block (`resv`) and
frees it. Each step is an `OtherStep` (`AllocStep.otherStep`), the run a
`GRun`, and `GRun.call` gives the discipline at the end, with `C`
published, held once and allocator-backed, and no storage token left. -/

namespace AllocLifecycle

def C : Obj := (⟨1, 8, 0, 0⟩, .ctor [] [])

def V : AllocView := ⟨.ofList [], [], []⟩

def V₁ : AllocView := { V with pending := (0x40, 8) :: V.pending }

def V₃ : AllocView := V₁.publish 0x40 C

def V₄ : AllocView := { V₃ with pending := (0x80, miMallocExtent 0) :: V₃.pending }

def V₅ : AllocView := { V₄ with pending := V₄.pending.erase (0x80, miMallocExtent 0) }

def held₃ : Nat → Nat := fun q => heldOf [] q + single 0x40 q - C.2.refs.count q

def a₀ (rd : ByteReader) : RunState := ⟨⟨V, rd, heldOf [], [], [], [], [], [], [], []⟩, fun _ => 0,
    fun _ => False, fun _ => False, none⟩

def a₁ (rd : ByteReader) : RunState :=
  ⟨⟨V₁, rd, heldOf [], [], [], [], [(0x40, 8)], [], [], []⟩, fun _ => 0, fun _ => False, fun _ => False, none⟩

def a₃ (rd : ByteReader) : RunState :=
  ⟨⟨V₃, rd, held₃, [], [], [], [(0x40, 8)].erase (0x40, C.extent), [], [], []⟩, fun _ => 0,
      fun _ => False, fun _ => False, none⟩

def a₄ (rd : ByteReader) : RunState :=
  ⟨⟨V₄, rd, held₃, [], [], [], [], [(0x80, miMallocExtent 0)], [], []⟩, fun _ => 0,
      fun _ => False, fun _ => False, none⟩

def a₅ (rd : ByteReader) : RunState :=
  ⟨⟨V₅, rd, held₃, [], [], [], [].erase (0x80, miMallocExtent 0),
    [(0x80, miMallocExtent 0)].erase (0x80, miMallocExtent 0), [], []⟩, fun _ => 0,
        fun _ => False, fun _ => False, none⟩

theorem discipline (rd : ByteReader) : Discipline (fun _ => False) (fun _ => 0) (a₀ rd) where
  noCallLoan _ h := by cases h
  inv := show GlobalInv V (heldOf []) [] [] from
    ⟨globalCount_of_check (l := []) (hl := []) (by decide), fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun _ => Nat.zero_le _
  committed := RunState.committed_of_nil rfl fun _ => Nat.zero_le _
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList _
  present _ h := h.elim
  notDeleting _ h := h.elim
  retained _ _ h := h.elim
  owned _ _ h := h.elim
  staleSource _ _ h := absurd h (by simp [a₀])
  deletions := .empty rfl rfl
  tokens := ⟨fun _ h => (by cases h), fun _ h => (by rcases h with h | h <;> cases h)⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  pendingEdge := .of_nil (by simp [a₀]) fun _ _ => by simp [a₀]
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne

theorem alloc (rd : ByteReader) : AllocStep A (fun _ => 0) (fun _ => 0) (a₀ rd).g (a₁ rd).g :=
  .alloc (p := 0x40) (n := 8) (by decide) (by decide)
    ⟨fun a o h => by simp [a₀, V, LeanHeap.ofList] at h, by simp [a₀, V], by simp [a₀, V]⟩
    rfl (fun _ _ => rfl) rfl rfl rfl rfl rfl rfl (by unfold Packable; decide) (by decide)

theorem init (rd : ByteReader) : AllocStep A (fun _ => 0) (fun _ => 0) (a₁ rd).g (a₁ rd).g :=
  .init (p := 0x40) (n := 8) (q := 0x40) (m := 8) (by simp [a₁]) (by simp [a₁, V₁]) (Nat.le_refl _)
    (Nat.le_refl _) rfl (fun _ _ => rfl) rfl rfl rfl rfl rfl rfl

theorem adopt (rd : ByteReader) :
    AllocStep A (fun q => C.2.refs.count q) (single 0x40) (a₁ rd).g (a₃ rd).g :=
  .adopt (p := 0x40) (o := C) (by simp [a₁, C, Obj.extent]; decide)
    (by simp [a₁, V₁, C]; decide) rfl (by decide) rfl
    (fun _ => by simp [C, ObjBody.refs, ObjBody.fields]) rfl rfl rfl rfl rfl rfl rfl rfl trivial

theorem reserve (rd : ByteReader) : AllocStep A (fun _ => 0) (fun _ => 0) (a₃ rd).g (a₄ rd).g := by
  refine .reserve (p := 0x80) (by decide)
    ⟨fun a o h => ?_, by simp only [a₃]; decide, by simp only [a₃]; decide⟩
    rfl (fun _ _ => rfl) rfl rfl rfl rfl (by simp only [a₃, a₄]; decide) rfl
  simp only [a₃, V₃, AllocView.publish] at h
  split at h
  · rename_i e; subst e; cases h; exact .inr (by decide)
  · simp [V₁, V, LeanHeap.ofList] at h

theorem free (rd : ByteReader) : AllocStep A (fun _ => 0) (fun _ => 0) (a₄ rd).g (a₅ rd).g :=
  .free (p := 0x80) (n := miMallocExtent 0) (.inr (by simp only [a₄]; decide))
    (by simp only [a₄]; decide) rfl (fun _ _ => rfl)
    rfl rfl rfl rfl rfl rfl

/-- The lifecycle, every step another thread's. -/
theorem run (rd : ByteReader) :
    GRun (OwnStep A [] (fun _ => False) (fun _ => 0)) (OtherStep A [] (fun _ => False) (fun _ => 0))
      (fun _ => 0) (fun _ => 0) (a₀ rd) (a₅ rd) := by
  have hz : ∀ {s s' : RunState}, AllocStep A (fun _ => 0) (fun _ => 0) s.g s'.g → s.g.Inv →
      s'.g.rd = s.g.rd → s.mine = (fun _ => 0) → s'.mine = s.mine → s.mineTok = (fun _ => False) →
      s.hfTok = (fun _ => False) → s'.mineTok = s.mineTok → s'.hfTok = s.hfTok →
      s'.g.marks = s.g.marks → s.g.marks = [] → (∀ r a, s.g.L.count (.edgeInc r a) = 0) →
      s.g.pend = [] → (∀ q, s.g.L.count (.incPending q) = 0) → s'.g.pend = s.g.pend →
      OtherStep A [] (fun _ => False) (fun _ => 0) (fun _ => 0) (fun _ => 0) s s' :=
    fun h hinv hrd h0 hm hmt hht hmt' hht' hmk hnil hL hp0 hi0 hpd => h.otherStep hinv
      (GState.not_byteChanged hrd) (RunState.consumed_of_nil hnil fun _ => by rw [h0]; exact Nat.zero_le _)
      (RunState.pending_of_nil hnil (fun _ => by rw [h0]; exact Nat.zero_le _) hp0 hi0) hm hmt' hht' (fun b hb => by
        rw [hmt, hht] at hb; rcases hb with h | h <;> cases h) hmk
      (fun _ h => absurd h (GState.not_reserved_nil hnil _)) (fun _ h => absurd h (GState.not_reserved_nil hnil _))
      (.of_nil hp0 hL) hpd (GState.PendKept.of_nil hp0)
  have hinv₀ := (discipline rd).inv
  have hinv₁ := (alloc rd).inv hinv₀
  have hinv₃ := (adopt rd).inv hinv₁
  have hinv₄ := (reserve rd).inv hinv₃
  have hadopt : OtherStep A [] (fun _ => False) (fun _ => 0) (fun q => C.2.refs.count q)
      (single 0x40) (a₁ rd) (a₃ rd) :=
    (adopt rd).otherStep hinv₁ (GState.not_byteChanged rfl)
      (RunState.consumed_of_nil rfl fun _ => by simp [a₁, C, ObjBody.refs, ObjBody.fields])
      (RunState.pending_of_nil rfl fun _ => by simp [a₁, C, ObjBody.refs, ObjBody.fields]) rfl rfl rfl (fun _ h => by rcases h with h | h <;> cases h) rfl
      (fun _ h => absurd h (GState.not_reserved_nil rfl _)) (fun _ h => absurd h (GState.not_reserved_nil rfl _))
      (.of_nil rfl fun _ _ => by simp [a₁])
  exact .env (hz (alloc rd) hinv₀ rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ _ => by simp [a₀]) rfl (fun _ => rfl) rfl)
    (.env (hz (init rd) hinv₁ rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ _ => by simp [a₁]) rfl (fun _ => rfl) rfl)
    (.env hadopt (.env (hz (reserve rd) hinv₃ rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ _ => by simp [a₃]) rfl (fun _ => rfl) rfl)
    (.env (hz (free rd) hinv₄ rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ _ => by simp [a₄]) rfl (fun _ => rfl) rfl) (.done _)))))

/-- The run ends in the discipline, with `C` published at `0x40`, held
once, allocator-backed, and no block pending or storage token left. -/
example (rd : ByteReader) : Discipline (fun _ => False) (fun _ => 0) (a₅ rd) ∧
    (a₅ rd).g.V.heap 0x40 = some C ∧ (a₅ rd).g.held 0x40 = 1 ∧
    (0x40, 8) ∈ (a₅ rd).g.V.blocks ∧ (a₅ rd).g.V.pending = [] ∧ (a₅ rd).g.raw = [] ∧
    (a₅ rd).g.resv = [] :=
  ⟨((run rd).call (discipline rd)).1, by simp [a₅, V₅, V₄, V₃, AllocView.publish],
    by simp only [a₅]; decide, by simp only [a₅]; decide, by simp only [a₅]; decide,
    by simp only [a₅]; decide, by simp only [a₅]; decide⟩

/-- An adoption needs the thread's storage token: with no block
allocated, no allocator step publishes `C`. -/
example (rd : ByteReader) (c p : Nat → Nat) :
    ¬ AllocStep A c p (a₀ rd).g ⟨V₃, rd, held₃, [], [], [], [], [], [], []⟩ := by
  intro h
  have hC : V₃.heap 0x40 = some C := by simp [V₃, AllocView.publish]
  have hn : V.heap 0x40 = none := rfl
  cases h with
  | alloc _ _ _ hV => have := congrArg (fun V => V.heap 0x40) hV; simp [a₀, hC, hn] at this
  | reserve _ _ hV => have := congrArg (fun V => V.heap 0x40) hV; simp [a₀, hC, hn] at this
  | init _ _ _ _ hV => have := congrArg (fun V => V.heap 0x40) hV; simp [a₀, hC, hn] at this
  | free _ _ hV => have := congrArg (fun V => V.heap 0x40) hV; simp [a₀, hC, hn] at this
  | adopt hraw => simp [a₀] at hraw
  | retire ho => simp [a₀, V, LeanHeap.ofList] at ho

/-- Bytes that lay out the empty view. -/
theorem wf : ∃ rd, V.WF A rd := by
  obtain ⟨rd, h, hW⟩ := HeapListOK.encodes_within (A := A) (l := []) (by decide) (by decide)
  exact ⟨rd, h, List.nodup_nil, by simp [V], by decide, fun b hb => by simp [V] at hb, hW⟩

/-- The tokens stay well formed along the lifecycle (`GRun.tokens`), from
bytes laying out the empty view. -/
example : ∃ rd, (a₅ rd).g.TokensOK := by
  obtain ⟨rd, hV⟩ := wf
  exact ⟨rd, (run rd).tokens (discipline rd) hV.laid.laidOff
    ⟨List.nodup_nil, (fun _ h => nomatch h), (fun _ h => nomatch h), fun _ h => nomatch h⟩⟩

/-- A block that is both a raw block and a reservation has ill-formed
tokens (Codex's round 1 state), which `GRun.tokens` rules out. -/
example (rd : ByteReader) :
    ¬ GState.TokensOK ⟨⟨.ofList [], [(0x40, 8)], []⟩, rd, heldOf [], [], [], [], [(0x40, 8)],
      [(0x40, 8)], [], []⟩ := fun h => by
  have := h.1; simp at this


/-! ### The caller's pending block, kept

The caller has a pending block at `0x100`, its own raw storage (a raw
token the run state names the caller's, `hfTok`). Another thread
allocates a block at `0x40`, writes a byte there, and frees it. Along
the run the caller's block stays the caller's token, pending, and its
bytes as they were (`GRun.pendingBytes`). -/

def Vc : AllocView := ⟨.ofList [], [(0x100, 8)], []⟩

def Vc₁ : AllocView := { Vc with pending := (0x40, 8) :: Vc.pending }

def Vc₂ : AllocView := { Vc₁ with pending := Vc₁.pending.erase (0x40, 8) }

/-- A byte written at `0x40`. -/
def poke (rd : ByteReader) : ByteReader := fun x => if x = 0x40 then some 7 else rd x

/-- The caller's token. -/
def callerTok (b : Nat × Nat) : Prop := b = (0x100, 8)

def c₀ (rd : ByteReader) : RunState :=
  ⟨⟨Vc, rd, heldOf [], [], [], [], [(0x100, 8)], [], [], []⟩, fun _ => 0, fun _ => False, callerTok, none⟩

def c₁ (rd : ByteReader) : RunState :=
  ⟨⟨Vc₁, rd, heldOf [], [], [], [], [(0x40, 8), (0x100, 8)], [], [], []⟩, fun _ => 0, fun _ => False,
    callerTok, none⟩

def c₁w (rd : ByteReader) : RunState :=
  ⟨⟨Vc₁, poke rd, heldOf [], [], [], [], [(0x40, 8), (0x100, 8)], [], [], []⟩, fun _ => 0,
    fun _ => False, callerTok, none⟩

def c₂ (rd : ByteReader) : RunState :=
  ⟨⟨Vc₂, poke rd, heldOf [], [], [], [], [(0x40, 8), (0x100, 8)].erase (0x40, 8),
    [].erase (0x40, 8), [], []⟩, fun _ => 0, fun _ => False, callerTok, none⟩

theorem disciplineC (rd : ByteReader) : Discipline (fun _ => False) (fun _ => 0) (c₀ rd) where
  noCallLoan _ h := by cases h
  inv := show GlobalInv Vc (heldOf []) [] [] from
    ⟨globalCount_of_check (l := []) (hl := []) (by decide), fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun _ => Nat.zero_le _
  committed := RunState.committed_of_nil rfl fun _ => Nat.zero_le _
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList _
  present _ h := h.elim
  notDeleting _ h := h.elim
  retained _ _ h := h.elim
  owned _ _ h := h.elim
  staleSource _ _ h := absurd h (by simp [c₀])
  deletions := .empty rfl rfl
  tokens := ⟨fun _ h => (by cases h), fun _ h => by
    rcases h with h | h
    · cases h
    · cases h; simp only [c₀]; decide⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  pendingEdge := .of_nil (by simp [c₀]) fun _ _ => by simp [c₀]
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne

theorem poke_writes (rd : ByteReader) : WritesOnly rd (poke rd) 0x40 8 := fun x hx => by
  simp only [poke]; split
  · omega
  · rfl

/-- The other thread's steps keep the caller's token, a raw block, and
its bytes. -/
theorem keepsC {s s' : RunState} (hm : s.mineTok = fun _ => False) (hh : s.hfTok = callerTok)
    (hr : (s'.g.raw ++ s'.g.resv).count (0x100, 8) = (s.g.raw ++ s.g.resv).count (0x100, 8))
    (hp : s'.g.V.pending.count (0x100, 8) = s.g.V.pending.count (0x100, 8))
    (hb : ∀ x, 0x100 ≤ x → x < 0x108 → s'.g.rd x = s.g.rd x) :
    ∀ b, s.mineTok b ∨ s.hfTok b →
      (s'.g.raw ++ s'.g.resv).count b = (s.g.raw ++ s.g.resv).count b ∧
        s'.g.V.pending.count b = s.g.V.pending.count b ∧
        ∀ x, b.1 ≤ x → x < b.1 + b.2 → s'.g.rd x = s.g.rd x := by
  intro b h
  rw [hm, hh] at h
  rcases h with h | h
  · cases h
  · cases h; exact ⟨hr, hp, hb⟩

theorem runC (rd : ByteReader) :
    GRun (OwnStep A [] (fun _ => False) (fun _ => 0)) (OtherStep A [] (fun _ => False) (fun _ => 0))
      (fun _ => 0) (fun _ => 0) (c₀ rd) (c₂ rd) := by
  have hz : ∀ {s s' : RunState}, AllocStep A (fun _ => 0) (fun _ => 0) s.g s'.g → s.g.Inv →
      (∀ x, s.g.V.heap x = none) → s.mine = (fun _ => 0) → s'.mine = s.mine → s.mineTok = (fun _ => False) →
      s.hfTok = callerTok → s'.mineTok = s.mineTok → s'.hfTok = s.hfTok →
      (s'.g.raw ++ s'.g.resv).count (0x100, 8) = (s.g.raw ++ s.g.resv).count (0x100, 8) →
      s'.g.V.pending.count (0x100, 8) = s.g.V.pending.count (0x100, 8) →
      (∀ x, 0x100 ≤ x → x < 0x108 → s'.g.rd x = s.g.rd x) →
      s'.g.marks = s.g.marks → s.g.marks = [] → (∀ r a, s.g.L.count (.edgeInc r a) = 0) →
      s.g.pend = [] → (∀ q, s.g.L.count (.incPending q) = 0) → s'.g.pend = s.g.pend →
      OtherStep A [] (fun _ => False) (fun _ => 0) (fun _ => 0) (fun _ => 0) s s' :=
    fun h hinv hnone h0 hm hmt hht hmt' hht' hr hp hb hmk hnil hL hp0 hi0 hpd =>
      h.otherStep hinv (fun x hx => by have := hx.present; rw [hnone x] at this; cases this) (RunState.consumed_of_nil hnil fun _ => by rw [h0]; exact Nat.zero_le _)
        (RunState.pending_of_nil hnil (fun _ => by rw [h0]; exact Nat.zero_le _) hp0 hi0) hm hmt' hht'
        (keepsC hmt hht hr hp hb) hmk (fun _ h => absurd h (GState.not_reserved_nil hnil _))
        (fun _ h => absurd h (GState.not_reserved_nil hnil _))
        (.of_nil hp0 hL) hpd (GState.PendKept.of_nil hp0)
  have h₁ : AllocStep A (fun _ => 0) (fun _ => 0) (c₀ rd).g (c₁ rd).g :=
    .alloc (p := 0x40) (n := 8) (by decide) (by decide)
      ⟨fun a o h => by simp [c₀, Vc, LeanHeap.ofList] at h, by simp only [c₀]; decide,
        by simp only [c₀]; decide⟩
      rfl (fun _ _ => rfl) rfl rfl rfl rfl rfl rfl (by unfold Packable; decide) (by decide)
  have hw : AllocStep A (fun _ => 0) (fun _ => 0) (c₁ rd).g (c₁w rd).g :=
    .init (p := 0x40) (n := 8) (q := 0x40) (m := 8) (by simp only [c₁]; decide)
      (by simp only [c₁]; decide) (Nat.le_refl _) (Nat.le_refl _) rfl (poke_writes rd)
      rfl rfl rfl rfl rfl rfl
  have h₂ : AllocStep A (fun _ => 0) (fun _ => 0) (c₁w rd).g (c₂ rd).g :=
    .free (p := 0x40) (n := 8) (.inl (by simp only [c₁w]; decide)) (by simp only [c₁w]; decide)
      rfl (fun _ _ => rfl) rfl rfl rfl rfl rfl rfl
  have hpoke : ∀ x, 0x100 ≤ x → x < 0x108 → poke rd x = rd x := fun x hx _ => by
    simp only [poke]; split
    · omega
    · rfl
  have hinv₀ := (disciplineC rd).inv
  have hinv₁ := h₁.inv hinv₀
  have hinv₂ := hw.inv hinv₁
  exact .env (hz h₁ hinv₀ (fun _ => rfl) rfl rfl rfl rfl rfl rfl (by simp only [c₀, c₁]; decide)
      (by simp only [c₀, c₁, Vc₁, Vc]; decide) (fun _ _ _ => rfl) rfl rfl (fun _ _ => by simp [c₀]) rfl (fun _ => rfl) rfl)
    (.env (hz hw hinv₁ (fun _ => rfl) rfl rfl rfl rfl rfl rfl (by simp only [c₁, c₁w])
      (by simp only [c₁, c₁w]) hpoke rfl rfl (fun _ _ => by simp [c₁]) rfl (fun _ => rfl) rfl)
    (.env (hz h₂ hinv₂ (fun _ => rfl) rfl rfl rfl rfl rfl rfl (by simp only [c₁w, c₂]; decide)
      (by simp only [c₁w, c₂, Vc₂, Vc₁, Vc]; decide) (fun _ _ _ => rfl) rfl rfl (fun _ _ => by simp [c₁w]) rfl (fun _ => rfl) rfl) (.done _)))

/-- Bytes that lay out the view with the caller's pending block. -/
theorem wfC : ∃ rd, Vc.WF A rd := by
  obtain ⟨rd, h, hW⟩ := HeapListOK.encodes_within (A := A) (l := []) (by decide) (by decide)
  refine ⟨rd, h, by decide, fun b hb => ?_, by decide, fun b hb => by simp [Vc] at hb, hW⟩
  simp only [Vc, List.mem_singleton] at hb; subst hb
  refine ⟨by decide, by decide, fun a o h => by simp [Vc, LeanHeap.ofList] at h, fun c hc hne => ?_⟩
  simp only [Vc, List.mem_singleton] at hc; exact absurd hc hne

/-- The caller's block filled with `0xAB`. -/
def seed (rd : ByteReader) : ByteReader :=
  fun x => if 0x100 ≤ x ∧ x < 0x108 then some 0xAB else rd x

theorem seed_writes (rd : ByteReader) : WritesOnly rd (seed rd) 0x100 8 := fun x hx => by
  simp only [seed]; split
  · omega
  · rfl

/-- The caller's block, filled with `0xAB`, stays the caller's token,
pending, and filled, across the other thread's allocation, write and
free. -/
example : ∃ rd, (c₂ rd).hfTok (0x100, 8) ∧ (0x100, 8) ∈ (c₂ rd).g.raw ++ (c₂ rd).g.resv ∧
    (0x100, 8) ∈ (c₂ rd).g.V.pending ∧
    ∀ x, 0x100 ≤ x → x < 0x108 → (c₂ rd).g.rd x = some 0xAB := by
  obtain ⟨rd, hV⟩ := wfC
  have hL : (c₀ (seed rd)).Laid A (fun _ => 0) :=
    hV.laid.laidOff.writePending (p := 0x100) (n := 8) (by simp [c₀, Vc]) (Nat.le_refl _)
      (Nat.le_refl _) (seed_writes rd)
  obtain ⟨h1, h2, h3, h4⟩ := (runC (seed rd)).pendingBytes (disciplineC (seed rd)) hL
    (by simp only [c₀, Vc, GState.TokensOK]; decide) (b := (0x100, 8)) rfl
  refine ⟨seed rd, h1, h2, h3, fun x hx hx' => ?_⟩
  rw [h4 x hx hx']; simp only [c₀, seed]; split
  · rfl
  · omega

/-- Another thread's step that frees the caller's token is not an
`OtherStep`: the other threads use no token of the call's or the
caller's (`OtherStep.tokens`). -/
example (rd : ByteReader) {c p : Nat → Nat} {s' : RunState} (hr : s'.g.raw = [])
    (hv : s'.g.resv = []) : ¬ OtherStep A [] (fun _ => False) (fun _ => 0) c p (c₀ rd) s' := fun h => by
  have := (h.tokens (0x100, 8) (.inr rfl)).1
  rw [hr, hv] at this; simp [c₀] at this

/-- Nor is a step that spends one of two records of the caller's token
(a block listed both raw and reserved, which `GState.TokensOK` rules
out, the raw record spent by an adoption): `OtherStep.tokens` keeps the
records by count, so a duplicate left behind does not admit it. -/
example {c p : Nat → Nat} {s s' : RunState} {b : Nat × Nat} (hh : s.hfTok b)
    (hr : s.g.raw = [b]) (hv : s.g.resv = [b]) (hr' : s'.g.raw = []) (hv' : s'.g.resv = [b]) :
    ¬ OtherStep A [] (fun _ => False) (fun _ => 0) c p s s' := fun h => by
  have := (h.tokens b (.inr hh)).1
  rw [hr, hv, hr', hv'] at this; simp at this

/-! ### The call's own allocation

Non-vacuity of `OwnStepM.alloc`: the call itself allocates the block at
`0x40` (its token now the call's, `mineTok`), initializes it, and adopts
`C` there, the one reference to it the call's (`mine`). Each step is an
`OwnStep` (`OwnStepM.alloc`), the run a `GRun` of the call's steps, and
`GRun.call` gives the discipline after each, with the token partition
(`Discipline.tokens`, `OwnStepM.tokens_part`). -/

def o₁ (rd : ByteReader) : RunState :=
  ⟨(a₁ rd).g, fun _ => 0,
    fun b => ((a₀ rd).mineTok b ∨ b ∉ (a₀ rd).g.raw ++ (a₀ rd).g.resv) ∧
      b ∈ (a₁ rd).g.raw ++ (a₁ rd).g.resv, fun _ => False, none⟩

def o₂ (rd : ByteReader) : RunState :=
  ⟨(a₁ rd).g, fun _ => 0,
    fun b => ((o₁ rd).mineTok b ∨ b ∉ (a₁ rd).g.raw ++ (a₁ rd).g.resv) ∧
      b ∈ (a₁ rd).g.raw ++ (a₁ rd).g.resv, fun _ => False, none⟩

def o₃ (rd : ByteReader) : RunState :=
  ⟨(a₃ rd).g, fun q => 0 + single 0x40 q - C.2.refs.count q,
    fun b => ((o₂ rd).mineTok b ∨ b ∉ (a₁ rd).g.raw ++ (a₁ rd).g.resv) ∧
      b ∈ (a₃ rd).g.raw ++ (a₃ rd).g.resv, fun _ => False, none⟩

/-- The call's allocation: the new block its token. -/
theorem ownAlloc (rd : ByteReader) :
    OwnStep A [] (fun _ => False) (fun _ => 0) (fun _ => 0) (fun _ => 0) (a₀ rd) (o₁ rd) :=
  .alloc (alloc rd) (fun _ => Nat.zero_le _) rfl (fun _ hb => by simp [a₀] at hb) rfl rfl
    (fun _ _ _ h => by simp [o₁, a₁, V₁, V, LeanHeap.ofList] at h) (fun _ _ h => h.elim) rfl (GState.callIdle_nil rfl) rfl

/-- The call's initialization of its block. -/
theorem ownInit (rd : ByteReader) :
    OwnStep A [] (fun _ => False) (fun _ => 0) (fun _ => 0) (fun _ => 0) (o₁ rd) (o₂ rd) :=
  .alloc (init rd) (fun _ => Nat.zero_le _) rfl
    (fun _ hb hn => absurd ⟨.inr (by simp [a₀]), hb⟩ hn) rfl rfl
    (fun _ _ _ h => by simp [o₂, a₁, V₁, V, LeanHeap.ofList] at h) (fun _ _ h => h.elim) rfl (GState.callIdle_nil rfl) rfl

/-- The call's adoption of `C` in its block, from bytes laying it out. -/
theorem ownAdopt {rd : ByteReader} (hC : ObjAt A rd 0x40 C) :
    OwnStep A [] (fun _ => False) (fun _ => 0) (fun q => C.2.refs.count q) (single 0x40)
      (o₂ rd) (o₃ rd) := by
  refine .alloc (adopt rd) (fun _ => by simp [C, ObjBody.refs, ObjBody.fields]) rfl
    (fun _ hb hn => absurd ⟨.inl ⟨.inr (by simp [a₀]), hb⟩, hb⟩ hn) rfl rfl
    (fun x o _ h => ?_) (fun _ _ h => h.elim) rfl (GState.callIdle_nil rfl) rfl
  simp only [o₃, a₃, V₃, AllocView.publish] at h
  split at h
  · rename_i e; subst e; cases h
    refine ⟨hC, fun objs sc hc x h₁ h₂ => ?_⟩
    simp only [C, ObjBody.ctor.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    have e : C.extent = 8 := by decide
    have e' : Layout.ctorObjsOff = 8 := by decide
    rw [e] at h₂; rw [e'] at h₁; simp at h₁; omega
  · simp [V₁, V, LeanHeap.ofList] at h

theorem ownRun {rd : ByteReader} (hC : ObjAt A rd 0x40 C) :
    ∃ c p, GRun (OwnStep A [] (fun _ => False) (fun _ => 0)) (OtherStep A [] (fun _ => False) (fun _ => 0))
      c p (a₀ rd) (o₃ rd) :=
  ⟨_, _, .own (ownAlloc rd) (.own (ownInit rd) (.own (ownAdopt hC) (.done _)))⟩

/-- After its allocation the state is in the discipline, the block the
call's token and not the caller's; after the adoption `C` is published
at `0x40`, the call's one reference, and the token spent. -/
example : ∃ rd, Discipline (fun _ => False) (fun _ => 0) (o₁ rd) ∧ (o₁ rd).mineTok (0x40, 8) ∧
    ¬ (o₁ rd).hfTok (0x40, 8) ∧ Discipline (fun _ => False) (fun _ => 0) (o₃ rd) ∧
    (o₃ rd).g.V.heap 0x40 = some C ∧ (o₃ rd).mine 0x40 = 1 ∧ ∀ b, ¬ (o₃ rd).mineTok b := by
  obtain ⟨rd, hE, -⟩ := HeapListOK.encodes_within (A := A) (l := [(0x40, C)]) (by decide) (by decide)
  have hC : ObjAt A rd 0x40 C := hE.objAt (by simp [LeanHeap.ofList])
  obtain ⟨_, _, hr⟩ := ownRun hC
  refine ⟨rd, ((GRun.own (ownAlloc rd) (.done _)).call (Ψ := []) (discipline rd)).1,
    ⟨.inr (by simp [a₀]), by simp [a₁]⟩, fun h => h, (hr.call (discipline rd)).1,
    by simp [o₃, a₃, V₃, AllocView.publish], by simp [o₃, C, ObjBody.refs, ObjBody.fields],
    fun b h => ?_⟩
  have := h.2
  simp only [a₃, List.append_nil] at this
  rw [show C.extent = 8 by decide, List.erase_cons_head] at this
  cases this

/-- The call's adoption is accounted (`OwnStepM.accounting`), its new
object's absent ledger entries derived from the global invariant before
it, and its facts give the reference it produces held after it
(`OwnStepM.facts_or`). -/
example : ∃ rd d, OwnStepAccounted (o₂ rd).g.V.heap (o₂ rd).g.L (o₃ rd).g.V.heap (o₃ rd).g.L
      (fun q => C.2.refs.count q) (single 0x40) d ∧ (o₃ rd).g.held 0x40 = 1 := by
  obtain ⟨rd, hE, -⟩ := HeapListOK.encodes_within (A := A) (l := [(0x40, C)]) (by decide) (by decide)
  have hC : ObjAt A rd 0x40 C := hE.objAt (by simp [LeanHeap.ofList])
  have hinv := ((GRun.own (ownAlloc rd) (.own (ownInit rd) (.done _))).call (Ψ := []) (discipline rd)).1.inv
  obtain ⟨d, hd⟩ := (ownAdopt hC).accounting hinv
  refine ⟨rd, d, hd, ?_⟩
  rw [(ownAdopt hC).held_eq hinv]
  simp [o₂, a₁, C, ObjBody.refs, ObjBody.fields]; rfl

/-- The call's own allocation run is accounted from the discipline at its
start, with no premise on its steps (`GRun.accounting_discipline`). -/
example : ∃ rd tr c p d, ARun (OwnStep A [] (fun _ => False) (fun _ => 0))
    (OtherStep A [] (fun _ => False) (fun _ => 0)) tr c p d (a₀ rd) (o₃ rd) := by
  obtain ⟨rd, hE, -⟩ := HeapListOK.encodes_within (A := A) (l := [(0x40, C)]) (by decide) (by decide)
  obtain ⟨c, p, hr⟩ := ownRun (hE.objAt (by simp [LeanHeap.ofList]))
  obtain ⟨tr, d, hd⟩ := hr.accounting_discipline (discipline rd)
  exact ⟨rd, tr, c, p, d, hd⟩

end AllocLifecycle

/-! ## Another thread's slot completion on a stale source (`EnvStepP.slot`)

The caller holds a multi-threaded box `b` (at `0x40`) and protects it.
Another thread holds a single-threaded constructor `y` (at `0x100`)
whose one field is a single-threaded leaf `z` (at `0x80`), and runs
`lean_ctor_release` on it: `lean_dec(objs[0]); objs[0] = lean_box(0)`.
The edge is given up first (`SlotAct.giveUp`): the thread takes `z`'s
reference and the edge stays as a `stale` entry, so `y` is a stale
source, one the call does not see. Then the slot is overwritten
(`SlotAct.store`), and the entry goes with it. A reuse of `y` at another
constructor of the same shape retags it (`SlotAct.layout`). Each step is
an `OtherStep` from a state of the discipline, so the discipline holds
throughout and the intermediate state really has a stale source. In the
runtime the child is dropped between the two; a store over the dangling
word that drop leaves runs from a state built directly as the one after
it (`storeDangling`; the drop itself, a freeing `Prim`, whose count read
needs a laid-out reader, is chained in `RelyAccess.lean`'s
`SlotReleaseRun`). An
array swap (`lean_array_uswap`) is a `copy` and then a `store`. A store
over an edge whose `stale` entry is missing is not a `SlotAct`
(`SlotAct.balance`). -/

namespace SlotRelease

def Z : Obj := (⟨1, 8, 0, 0⟩, .ctor [] [])

def Y : Obj := (⟨1, 16, 1, 0⟩, .ctor [0x80] [])

def Y₂ : Obj := (Y.1, .ctor ([0x80].set 0 1) [])

def Y₃ : Obj := ({ Y₂.1 with tag := 1 }, .ctor ([0x80].set 0 1) [])

def l : List (Nat × Obj) := [(0x40, box (-1)), (0x80, Z), (0x100, Y)]

def hl : List (Nat × Nat) := [(0x40, 1), (0x100, 1)]

def hf : Nat → Nat := heldOf [(0x40, 1)]

abbrev Q : Nat → Prop := (· = 0x40)

def V₀ : AllocView := ⟨.ofList l, [], [(0x40, 16), (0x80, 8), (0x100, 16)]⟩

def s₀ : RunState := ⟨⟨V₀, fun _ => none, heldOf hl, [], [], [], [], [], [], []⟩, fun _ => 0,
  fun _ => False, fun _ => False, none⟩

def V₁ : AllocView := { V₀ with heap := V₀.heap.set 0x100 Y }

def held₁ : Nat → Nat := fun q => heldOf hl q + single 0x80 q - (fun _ => 0) q

def s₁ : RunState :=
  ⟨⟨V₁, fun _ => none, held₁, [.stale 0x100 0x80], [], [], [], [], [], []⟩, fun _ => 0,
  fun _ => False, fun _ => False, none⟩

def V₂ : AllocView := { V₁ with heap := V₁.heap.set 0x100 Y₂ }

def held₂ : Nat → Nat := fun q => held₁ q + (fun _ => 0) q - (fun _ => 0) q

def s₂ : RunState := ⟨⟨V₂, fun _ => none, held₂, [], [], [], [], [], [], []⟩, fun _ => 0,
  fun _ => False, fun _ => False, none⟩

def V₃ : AllocView := { V₂ with heap := V₂.heap.set 0x100 Y₃ }

def held₃ : Nat → Nat := fun q => held₂ q + (fun _ => 0) q - (fun _ => 0) q

def s₃ : RunState := ⟨⟨V₃, fun _ => none, held₃, [], [], [], [], [], [], []⟩, fun _ => 0,
  fun _ => False, fun _ => False, none⟩

theorem hf_eq (y : Nat) : hf y = if y = 0x40 then 1 else 0 := by
  by_cases h : y = 0x40
  · subst h; decide
  · simp [hf, heldOf, List.lookup, beq_false_of_ne h, h]

theorem held_eq (y : Nat) :
    heldOf hl y = (if y = 0x40 then 1 else 0) + if y = 0x100 then 1 else 0 := by
  by_cases h1 : y = 0x40
  · subst h1; decide
  · by_cases h2 : y = 0x100
    · subst h2; decide
    · simp [heldOf, hl, List.lookup, beq_false_of_ne h1, beq_false_of_ne h2, h1, h2]

theorem hf_le (q : Nat) : hf q ≤ heldOf hl q := by
  rw [hf_eq, held_eq]; split <;> omega

/-- Where the heap differs from `V₀`'s: at `y` alone. -/
theorem heap_off {H : LeanHeap} {o : Obj} {x : Nat} (hH : H = V₀.heap.set 0x100 o)
    (hx : x ≠ 0x100) : H x = V₀.heap x := by
  subst hH; show (if x = 0x100 then _ else _) = _
  exact ite_eq_right_iff.mpr fun h => absurd h hx

/-- The heaps of the runs: the box, `z` or nothing at `0x80` (before
and after its drop), and `y` single-threaded. -/
structure Shape (H : LeanHeap) : Prop where
  at40 : H 0x40 = some (box (-1))
  at80 : H 0x80 = none ∨ H 0x80 = some Z
  at100 : ∃ o, H 0x100 = some o ∧ 0 < o.1.rc
  off : ∀ x, x ≠ 0x40 → x ≠ 0x80 → x ≠ 0x100 → H x = none

theorem Shape.set {H : LeanHeap} {o : Obj} (h : Shape H) (ho : 0 < o.1.rc) :
    Shape (H.set 0x100 o) where
  at40 := by simp [LeanHeap.set, h.at40]
  at80 := by simp only [LeanHeap.set]; exact h.at80
  at100 := ⟨o, by simp [LeanHeap.set], ho⟩
  off x h1 h2 h3 := by simp only [LeanHeap.set, h3, ↓reduceIte]; exact h.off x h1 h2 h3

theorem shape₀ : Shape V₀.heap where
  at40 := rfl
  at80 := .inr rfl
  at100 := ⟨Y, rfl, by decide⟩
  off x h1 h2 h3 := by
    simp [V₀, l, LeanHeap.ofList, List.lookup, beq_false_of_ne h1, beq_false_of_ne h2,
      beq_false_of_ne h3]

/-- The objects of such a heap that are multi-threaded or the caller
holds: the box alone. -/
theorem box_only {H : LeanHeap} {r : Nat} (hS : Shape H)
    (h : (∃ o₁, H r = some o₁ ∧ isUnshared o₁.1.rc = false) ∨ 0 < hf r) : r = 0x40 := by
  by_cases e₁ : r = 0x40
  · exact e₁
  rcases h with ⟨o₁, h₁, hu⟩ | h
  · by_cases e₂ : r = 0x80
    · subst e₂
      rcases hS.at80 with h0 | h0 <;> rw [h0] at h₁ <;> cases h₁
      exact absurd hu (by decide)
    · by_cases e₃ : r = 0x100
      · subst e₃
        obtain ⟨o, h0, ho⟩ := hS.at100
        rw [h0] at h₁; cases h₁; simp [isUnshared] at hu; omega
      · rw [hS.off r e₁ e₂ e₃] at h₁; cases h₁
  · rw [hf_eq] at h; simp [e₁] at h

/-- The box has no fields. -/
theorem box_refs {H : LeanHeap} {o₁ : Obj} {x : Nat} (hS : Shape H)
    (h : H 0x40 = some o₁) : o₁.2.refs.count x = 0 := by
  rw [hS.at40] at h; cases h; simp [box, ObjBody.refs, ObjBody.fields]

/-- What the call may see, in each state of the runs: the box alone. -/
theorem visible_only {s : RunState} (hS : Shape s.g.V.heap) (hm : s.mine = fun _ => 0) {x : Nat}
    (h : Visible hf s x) : x = 0x40 := by
  induction h with
  | @root r hr =>
    rw [hm] at hr
    rcases hr with hr | ⟨⟨o₁, h₁, hu, -⟩, -⟩
    · exact box_only hS (.inr (by simpa using hr))
    · exact box_only hS (.inl ⟨o₁, h₁, hu⟩)
  | edge _ h₁ hlt _ ih => subst ih; rw [box_refs hS h₁] at hlt; omega

/-- What the caller retains, in each state of the runs: the box alone. -/
theorem retained_only {g : GState} (hS : Shape g.V.heap) {x : Nat} (h : Retained hf g x) :
    x = 0x40 := by
  induction h with
  | @root r hr => exact box_only hS (.inr hr)
  | edge _ h₁ hlt _ ih => subst ih; rw [box_refs hS h₁] at hlt; omega

theorem shape₁ : Shape s₁.g.V.heap := shape₀.set (o := Y) (by decide)

theorem shape₂ : Shape s₂.g.V.heap := shape₁.set (o := Y₂) (by decide)

theorem V₀_set : V₀.heap = V₀.heap.set 0x100 Y := funext fun x => by
  by_cases e : x = 0x100
  · subst e; rfl
  · exact (heap_off rfl e).symm

theorem discipline₀ : Discipline Q hf s₀ where
  noCallLoan _ h := by cases h
  inv := ⟨globalCount_of_check (l := l) (hl := hl) (by decide), fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => by show 0 + hf q ≤ heldOf hl q; have := hf_le q; omega
  committed := RunState.committed_of_nil rfl fun q => by show 0 + hf q ≤ heldOf hl q; have := hf_le q; omega
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList l
  present a ha := by subst ha; rfl
  notDeleting _ _ h := by cases h
  retained a o ha _ _ := by subst ha; exact .root (by decide)
  owned a o ha ho h := by subst ha; cases ho; exact absurd h (by decide)
  staleSource _ _ h := absurd h (by simp [s₀])
  deletions := .empty rfl rfl
  tokens := ⟨fun _ h => (by cases h), fun _ h => (by rcases h with h | h <;> cases h)⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  pendingEdge := .of_nil (by simp [s₀]) fun _ _ => by simp [s₀]
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne

/-- The stale entries change only at `y`. -/
theorem stale_at {L L' : List InFlight} {y z : Nat}
    (hL : ∀ y' z', y' ≠ 0x100 → L'.count (.stale y' z') = L.count (.stale y' z'))
    (h : L'.count (.stale y z) ≠ L.count (.stale y z)) : y = 0x100 :=
  Classical.byContradiction fun e => h (hL y z e)

/-- The give-up: the thread takes the reference to `z`, the edge kept as
a `stale` entry. -/
theorem giveUp : OtherStep A [] Q hf (fun _ => 0) (single 0x80) s₀ s₁ := by
  have hY : s₀.g.V.heap 0x100 = some Y := rfl
  have hsame : ∀ x, s₁.g.V.heap x = s₀.g.V.heap x := fun x => congrFun V₀_set.symm x
  refine ⟨.slot (y := 0x100) hY (.giveUp (by decide)) (by decide) (by decide)
      (fun h => absurd (retained_only shape₀ (LRetained.retained_of_nil h rfl)) (by decide))
      (show (1 : Int) = 1 from rfl) rfl
      (fun _ => Nat.zero_le _) rfl rfl rfl (fun _ _ => rfl) id rfl rfl (.inl rfl) rfl rfl,
    fun q => ?_, fun q => ?_, rfl, fun x hx => ?_, fun x o' y hx hy => ?_,
    fun x o _ _ hx => absurd (hsame x) (hx.heap_of_rd rfl), fun x o o' y ho ho' hlt _ _ => ?_,
    rfl, rfl, (fun _ h => by rcases h with h | h <;> cases h), fun y z _ _ hne => ?_,
    fun _ h => absurd h (GState.not_reserved_nil rfl _), fun _ h => absurd h (GState.not_reserved_nil rfl _),
    fun _ hw _ => absurd hw (by rw [GState.writers_nil rfl]; exact List.not_mem_nil), rfl, .inl rfl, GState.PendKept.of_nil rfl, fun _ _ => rfl⟩
  · show 0 + 0 + hf q ≤ heldOf hl q; have := hf_le q; omega
  · refine Nat.le_trans ?_ (Nat.le_add_right _ _); show 0 + 0 + hf q ≤ heldOf hl q; have := hf_le q; omega
  · rcases hx with hx | hx
    · exact absurd (hsame x) (hx.heap_of_rd rfl)
    · by_cases e : x = 0x80
      · subst e; exact .inr (.inl (.edge (.root (.inl (by decide))) hY (by decide) trivial))
      · rw [single_ne e] at hx; omega
  · rw [hsame] at hx; rw [hx] at hy; exact absurd hy (Nat.lt_irrefl _)
  · rw [hsame, ho] at ho'; cases ho'; exact absurd hlt (Nat.lt_irrefl _)
  · obtain rfl := stale_at (L := []) (L' := [.stale 0x100 0x80])
      (fun y' z' e => by simp [Ne.symm e]) hne
    exact ⟨.root (.inl (by decide)),
      fun h => absurd (visible_only shape₀ rfl h) (by decide)⟩

theorem discipline₁ : Discipline Q hf s₁ := (giveUp.discipline discipline₀).2.1

/-- Between the give-up and the store, `y` is a stale source the call
does not see, and the thread holds the reference to `z`. -/
example : s₁.g.L.count (.stale 0x100 0x80) = 1 ∧ ¬ Visible hf s₁ 0x100 ∧ s₁.g.held 0x80 = 1 :=
  ⟨by decide, fun h => absurd (visible_only shape₁ rfl h)
    (by decide), by decide⟩

/-- The store of `lean_box(0)` over the given-up slot: the `stale` entry
goes with it, and no reference moves. -/
theorem store : OtherStep A [] Q hf (fun _ => 0) (fun _ => 0) s₁ s₂ := by
  have hY : s₁.g.V.heap 0x100 = some Y := rfl
  have hoff : ∀ x, x ≠ 0x100 → s₂.g.V.heap x = s₁.g.V.heap x := fun x e => by
    show (if x = 0x100 then _ else _) = _
    exact ite_eq_right_iff.mpr fun h => absurd h e
  have hA : SlotAct 0x100 Y s₁.g.L Y₂ s₂.g.L (fun _ => 0) (fun _ => 0) :=
    SlotAct.store (y := 0x100) (o := Y) (L := s₁.g.L) (u := 0x80) (v := 1)
      (b' := .ctor ([0x80].set 0 1) []) (.ctor (i := 0) rfl) fun _ => List.mem_cons_self
  refine ⟨.slot (y := 0x100) (o' := Y₂) hY hA
      (by decide) (by decide) (fun h => absurd (retained_only shape₁ (LRetained.retained_of_nil h rfl)) (by decide))
      (show (1 : Int) = 1 from rfl) rfl (fun _ => Nat.zero_le _) rfl rfl rfl (fun _ _ => rfl)
      (fun h => nomatch h.2.2.1 0 (by simp [hdrBytes_length])) rfl rfl (.inl rfl) rfl rfl,
    fun q => ?_, fun q => ?_, rfl, fun x hx => ?_, fun x o' y hx hy => ?_,
    fun x o _ _ hx => ?_, fun x o o' y ho ho' hlt _ _ => ?_,
    rfl, rfl, (fun _ h => by rcases h with h | h <;> cases h), fun y z _ _ hne => ?_,
    fun _ h => absurd h (GState.not_reserved_nil rfl _), fun _ h => absurd h (GState.not_reserved_nil rfl _),
    fun _ hw _ => absurd hw (by rw [GState.writers_nil rfl]; exact List.not_mem_nil), rfl, .inl rfl, GState.PendKept.of_nil rfl, fun _ _ => rfl⟩
  · show 0 + 0 + hf q ≤ held₁ q
    have := hf_le q; simp only [held₁]; omega
  · show 0 + 0 + hf q ≤ held₁ q
    have := hf_le q; simp only [held₁]; omega
  · rcases hx with hx | hx
    · obtain rfl : x = 0x100 := Classical.byContradiction fun e => GState.Changed.heap_of_rd hx rfl (hoff x e)
      exact .inr (.inl (.root (.inl (by decide))))
    · exact absurd hx (Nat.lt_irrefl 0)
  · by_cases e : x = 0x100
    · subst e; cases hx; simp [Y₂, ObjBody.refs, ObjBody.fields, IsScalar] at hy
    · rw [hoff x e] at hx; rw [hx] at hy; exact absurd hy (Nat.lt_irrefl _)
  · obtain rfl : x = 0x100 := Classical.byContradiction fun e => GState.Changed.heap_of_rd hx rfl (hoff x e)
    decide
  · by_cases e : x = 0x100
    · subst e; cases ho'; simp [Y₂, ObjBody.refs, ObjBody.fields, IsScalar] at hlt
    · rw [hoff x e, ho] at ho'; cases ho'; exact absurd hlt (Nat.lt_irrefl _)
  · obtain rfl := stale_at (L := [.stale 0x100 0x80]) (L' := [])
      (fun y' z' e => by simp [Ne.symm e]) hne
    exact ⟨.root (.inl (by decide)),
      fun h => absurd (visible_only shape₁ rfl h)
        (by decide)⟩

theorem discipline₂ : Discipline Q hf s₂ := (store.discipline discipline₁).2.1

/-- A reuse of `y` at another constructor of the same shape: the retag
(`lean_ctor_set_tag`), a modelled step keeping every reference and
`stale` entry. -/
theorem retag : OtherStep A [] Q hf (fun _ => 0) (fun _ => 0) s₂ s₃ := by
  have hY : s₂.g.V.heap 0x100 = some Y₂ := rfl
  have hoff : ∀ x, x ≠ 0x100 → s₃.g.V.heap x = s₂.g.V.heap x := fun x e => by
    show (if x = 0x100 then _ else _) = _
    exact ite_eq_right_iff.mpr fun h => absurd h e
  refine ⟨.slot (y := 0x100) (o' := Y₃) hY (.layout rfl (by decide) rfl) (by decide) (by decide)
      (fun h => absurd (retained_only shape₂ (LRetained.retained_of_nil h rfl)) (by decide))
      (show (1 : Int) = 1 from rfl) rfl (fun _ => Nat.zero_le _) rfl rfl rfl (fun _ _ => rfl)
      (fun h => nomatch h.2.2.1 0 (by simp [hdrBytes_length])) rfl rfl (.inl rfl) rfl rfl,
    fun q => ?_, fun q => ?_, rfl, fun x hx => ?_, fun x o' y hx hy => ?_,
    fun x o _ _ hx => ?_, fun x o o' y ho ho' hlt _ _ => ?_,
    rfl, rfl, (fun _ h => by rcases h with h | h <;> cases h), OtherStep.staleRule_of fun _ _ _ _ => rfl,
    fun _ h => absurd h (GState.not_reserved_nil rfl _), fun _ h => absurd h (GState.not_reserved_nil rfl _),
    fun _ hw _ => absurd hw (by rw [GState.writers_nil rfl]; exact List.not_mem_nil), rfl, .inl rfl, GState.PendKept.of_nil rfl, fun _ _ => rfl⟩
  · show 0 + 0 + hf q ≤ held₂ q
    have := hf_le q; simp only [held₂, held₁]; omega
  · show 0 + 0 + hf q ≤ held₂ q
    have := hf_le q; simp only [held₂, held₁]; omega
  · rcases hx with hx | hx
    · obtain rfl : x = 0x100 := Classical.byContradiction fun e => GState.Changed.heap_of_rd hx rfl (hoff x e)
      exact .inr (.inl (.root (.inl (by decide))))
    · exact absurd hx (Nat.lt_irrefl 0)
  · by_cases e : x = 0x100
    · subst e; cases hx; simp [Y₃, ObjBody.refs, ObjBody.fields, IsScalar] at hy
    · rw [hoff x e] at hx; rw [hx] at hy; exact absurd hy (Nat.lt_irrefl _)
  · obtain rfl : x = 0x100 := Classical.byContradiction fun e => GState.Changed.heap_of_rd hx rfl (hoff x e)
    decide
  · by_cases e : x = 0x100
    · subst e; cases ho'; simp [Y₃, ObjBody.refs, ObjBody.fields, IsScalar] at hlt
    · rw [hoff x e, ho] at ho'; cases ho'; exact absurd hlt (Nat.lt_irrefl _)

/-- After the run the discipline still holds, `y` is retagged with no
reference left, and the thread holds the reference to `z`, ready to
drop it. -/
example : Discipline Q hf s₃ ∧ s₃.g.V.heap 0x100 = some Y₃ ∧ Y₃.1.tag = 1 ∧ s₃.g.held 0x80 = 1 :=
  ⟨(retag.discipline discipline₂).2.1, rfl, rfl, by decide⟩

/-! `lean_ctor_release` drops the child between the give-up and the store:
`z`, at count 1, is freed by the thread's reference (a freeing drop, a
`Prim`, as in `RelyAccess.lean`'s `NestedDrop`). The state after it,
`t₄`, built directly here rather than reached by that drop, has the
`stale` word dangling: `y`'s slot still points at the freed
`z`. It is in the discipline, and the store completing the release is an
`OtherStep` from it. -/

def l₄ : List (Nat × Obj) := [(0x40, box (-1)), (0x100, Y)]

def V₄ : AllocView := ⟨.ofList l₄, [], [(0x40, 16), (0x100, 16)]⟩

def t₄ : RunState := ⟨⟨V₄, fun _ => none, heldOf hl, [.stale 0x100 0x80], [], [], [], [], [], []⟩, fun _ => 0,
  fun _ => False, fun _ => False, none⟩

def V₅ : AllocView := { V₄ with heap := V₄.heap.set 0x100 Y₂ }

def held₅ : Nat → Nat := fun q => heldOf hl q + (fun _ => 0) q - (fun _ => 0) q

def t₅ : RunState := ⟨⟨V₅, fun _ => none, held₅, [], [], [], [], [], [], []⟩, fun _ => 0,
  fun _ => False, fun _ => False, none⟩

theorem shape₄ : Shape t₄.g.V.heap where
  at40 := rfl
  at80 := .inl rfl
  at100 := ⟨Y, rfl, by decide⟩
  off x h1 _ h3 := by
    simp [t₄, V₄, l₄, LeanHeap.ofList, List.lookup, beq_false_of_ne h1, beq_false_of_ne h3]

theorem discipline₄ : Discipline Q hf t₄ where
  noCallLoan _ h := by cases h
  inv := ⟨globalCount_of_check (l := l₄) (hl := hl) (by decide), fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => by show 0 + hf q ≤ heldOf hl q; have := hf_le q; omega
  committed := RunState.committed_of_nil rfl fun q => by show 0 + hf q ≤ heldOf hl q; have := hf_le q; omega
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList l₄
  present a ha := by subst ha; rfl
  notDeleting _ _ h := by cases h
  retained a o ha _ _ := by subst ha; exact .root (by decide)
  owned a o ha ho h := by subst ha; cases ho; exact absurd h (by decide)
  staleSource y x h := by
    have := List.count_pos_iff.mp h
    simp only [t₄, List.mem_singleton, InFlight.stale.injEq] at this
    obtain ⟨rfl, -⟩ := this
    exact .inr fun hv => absurd (visible_only shape₄ rfl hv) (by decide)
  deletions := .empty rfl rfl
  tokens := ⟨fun _ h => (by cases h), fun _ h => (by rcases h with h | h <;> cases h)⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  pendingEdge := .of_nil (by simp [t₄]) fun _ _ => by simp [t₄]
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne

/-- The store of `lean_box(0)` over the dangling word. -/
theorem storeDangling : OtherStep A [] Q hf (fun _ => 0) (fun _ => 0) t₄ t₅ := by
  have hY : t₄.g.V.heap 0x100 = some Y := rfl
  have hoff : ∀ x, x ≠ 0x100 → t₅.g.V.heap x = t₄.g.V.heap x := fun x e => by
    show (if x = 0x100 then _ else _) = _
    exact ite_eq_right_iff.mpr fun h => absurd h e
  have hA : SlotAct 0x100 Y t₄.g.L Y₂ t₅.g.L (fun _ => 0) (fun _ => 0) :=
    SlotAct.store (y := 0x100) (o := Y) (L := t₄.g.L) (u := 0x80) (v := 1)
      (b' := .ctor ([0x80].set 0 1) []) (.ctor (i := 0) rfl) fun _ => List.mem_cons_self
  refine ⟨.slot (y := 0x100) (o' := Y₂) hY hA
      (by decide) (by decide) (fun h => absurd (retained_only shape₄ (LRetained.retained_of_nil h rfl)) (by decide))
      (show (1 : Int) = 1 from rfl) rfl (fun _ => Nat.zero_le _) rfl rfl rfl (fun _ _ => rfl)
      (fun h => nomatch h.2.2.1 0 (by simp [hdrBytes_length])) rfl rfl (.inl rfl) rfl rfl,
    fun q => ?_, fun q => ?_, rfl, fun x hx => ?_, fun x o' y hx hy => ?_,
    fun x o _ _ hx => ?_, fun x o o' y ho ho' hlt _ _ => ?_,
    rfl, rfl, (fun _ h => by rcases h with h | h <;> cases h), fun y z _ _ hne => ?_,
    fun _ h => absurd h (GState.not_reserved_nil rfl _), fun _ h => absurd h (GState.not_reserved_nil rfl _),
    fun _ hw _ => absurd hw (by rw [GState.writers_nil rfl]; exact List.not_mem_nil), rfl, .inl rfl, GState.PendKept.of_nil rfl, fun _ _ => rfl⟩
  · show 0 + 0 + hf q ≤ heldOf hl q
    have := hf_le q; omega
  · refine Nat.le_trans ?_ (Nat.le_add_right _ _); show 0 + 0 + hf q ≤ heldOf hl q
    have := hf_le q; omega
  · rcases hx with hx | hx
    · obtain rfl : x = 0x100 := Classical.byContradiction fun e => GState.Changed.heap_of_rd hx rfl (hoff x e)
      exact .inr (.inl (.root (.inl (by decide))))
    · exact absurd hx (Nat.lt_irrefl 0)
  · by_cases e : x = 0x100
    · subst e; cases hx; simp [Y₂, ObjBody.refs, ObjBody.fields, IsScalar] at hy
    · rw [hoff x e] at hx; rw [hx] at hy; exact absurd hy (Nat.lt_irrefl _)
  · obtain rfl : x = 0x100 := Classical.byContradiction fun e => GState.Changed.heap_of_rd hx rfl (hoff x e)
    decide
  · by_cases e : x = 0x100
    · subst e; cases ho'; simp [Y₂, ObjBody.refs, ObjBody.fields, IsScalar] at hlt
    · rw [hoff x e, ho] at ho'; cases ho'; exact absurd hlt (Nat.lt_irrefl _)
  · obtain rfl := stale_at (L := [.stale 0x100 0x80]) (L' := [])
      (fun y' z' e => by simp [Ne.symm e]) hne
    exact ⟨.root (.inl (by decide)), fun h => absurd (visible_only shape₄ rfl h) (by decide)⟩

/-- After the release, `y` holds `lean_box(0)`, `z` is gone, and the
discipline holds. -/
example : Discipline Q hf t₅ ∧ t₅.g.V.heap 0x100 = some Y₂ ∧ t₅.g.V.heap 0x80 = none ∧
    t₅.g.L = [] :=
  ⟨(storeDangling.discipline discipline₄).2.1, rfl, rfl, rfl⟩

/-- No slot action takes `y`'s edge to `z` out of the object without the
thread taking `z`'s reference: the edge's reference cannot vanish. -/
example {L' : List InFlight} {c p : Nat → Nat} (h : SlotAct 0x100 Y [] Y₂ L' c p)
    (hp : p 0x80 = 0) : False := by
  have := h.balance 0x80
  have h1 : Y.2.refs.count 0x80 = 1 := by decide
  have h2 : Y₂.2.refs.count 0x80 = 0 := by decide
  have h3 : ([] : List InFlight).count (.stale 0x100 0x80) = 0 := rfl
  omega

/-- `lean_array_uswap`: the first store copies `it[j]` over `it[i]`, the
thread taking `it[i]`'s reference and the extra edge kept as a `stale`
entry; the second store puts the saved reference in `it[j]`. The two
together move no reference. -/
example : SlotAct 0x200 (⟨1, 32, 0, Layout.tagArray⟩, .array 2 [0x90, 0x80]) []
      (⟨1, 32, 0, Layout.tagArray⟩, .array 2 [0x80, 0x80]) [.stale 0x200 0x80]
      (fun _ => 0) (single 0x90) ∧
    SlotAct 0x200 (⟨1, 32, 0, Layout.tagArray⟩, .array 2 [0x80, 0x80]) [.stale 0x200 0x80]
      (⟨1, 32, 0, Layout.tagArray⟩, .array 2 [0x80, 0x90]) [] (single 0x90) (fun _ => 0) :=
  ⟨.copy (u := 0x90) (w := 0x80) rfl (.array (i := 0) rfl) (by decide) (fun _ => by decide),
    .store (u := 0x80) (v := 0x90) (.array (i := 1) rfl) fun _ => List.mem_cons_self⟩

/-- The count guard: no in-place slot operation on a constructor that is
not exclusive (`lean_ctor_release` follows a successful reset), on a
stuck ref (`ref_maybe_mt` sends it to the atomic path), or on a task. -/
example : ¬ Obj.SlotGuard (⟨2, 16, 1, 0⟩, .ctor [0x80] []) :=
  fun h => by have h' : (2 : Int) = 1 := h; exact absurd h' (by decide)

example : ¬ Obj.SlotGuard (⟨Layout.rcStuckSt, 16, 0, Layout.tagRef⟩, .sealed .ref 16 [0x80]) :=
  fun h => by have h' : 0 < Layout.rcStuckSt := h; exact absurd h' (by decide)

example : ¬ Obj.SlotGuard (⟨1, 24, 0, Layout.tagTask⟩, .sealed .task 24 [0]) := fun h => h

end SlotRelease

/-- **A whole-object rewrite** (`UpdateAct.rewrite`, `CallStep.write`'s
change): a constructor retagged with both object fields replaced at once,
`[0x100, 0x200]` to `[0x200, 0x200]`, which no single `store` or `layout`
is. The thread gives one reference to `0x200` and takes back the one to
`0x100`. -/
example : ∃ c p, UpdateAct ((⟨1, 24, 2, 0⟩ : ObjHdr), .ctor [0x100, 0x200] [])
    ((⟨1, 24, 2, 1⟩ : ObjHdr), .ctor [0x200, 0x200] []) c p ∧
    c 0x200 = 1 ∧ p 0x100 = 1 ∧ c 0x100 = 0 ∧ p 0x200 = 0 :=
  ⟨_, _, .rewrite ⟨rfl, rfl, rfl⟩ rfl rfl (by decide) (fun _ _ _ _ _ _ h => nomatch h), by decide, by decide, by decide, by decide⟩

/-- **A free-only reservation at `2^48`** (`AllocStep.reserve`, on
`aarch64_va52`): a block mimalloc's zero-size request may grant there,
as `CallStep.reserve` admits, though the deletion worklist cannot link
an object there (`Packable`; an object may sit at `2^48` on this
profile, as `CallLift.lean`'s `pV_wf` lays one out): the reservation is
free-only, never an object, so never enters that worklist. -/
example (s : GState) (hap : s.V.Apart (2 ^ 48) (miMallocExtent 0)) :
    ¬ Packable (2 ^ 48) ∧ AllocStep .aarch64_va52 (fun _ => 0) (fun _ => 0) s
      { s with V := { s.V with pending := (2 ^ 48, miMallocExtent 0) :: s.V.pending },
               resv := (2 ^ 48, miMallocExtent 0) :: s.resv } :=
  ⟨by unfold Packable; decide,
    .reserve (by decide) hap rfl (fun _ _ => rfl) rfl rfl rfl rfl rfl rfl⟩
/-! ## A pending increment needs a lender

Another thread's increment of a box the call holds, still pending (the
reference counted in `held`, its `incPending` entry correcting the
count), with no record of what the thread acquires it from. Nothing is
protected, so the earlier discipline, whose commitment asked only of
protected objects, admitted the state; and so does every field of the
present one but `pendWF` (`Hazard.admitted`). It is a real hazard: the
call's drop of its reference exhausts the box (`DropLedgerOK` fails), so
the box would be freed with the increment outstanding. `pendWF` rejects
it: the pending increment has no operation in flight. The same increment
recorded as one, the thread acquiring from a reference of its own to the
box (a `parked` lender, `Lender.parked`), is admitted, and the call's drop
then exhausts nothing. -/

namespace Hazard

def l : List (Nat × Obj) := [(0x40, box (-1))]

def s : RunState :=
  ⟨⟨⟨.ofList l, [], [(0x40, 16)]⟩, fun _ => none, heldOf [(0x40, 2)], [.incPending 0x40], [], [], [],
    [], [], []⟩, heldOf [(0x40, 1)], fun _ => False, fun _ => False, none⟩

theorem inv : s.g.Inv :=
  ⟨globalCount_of_check (l := l) (hl := [(0x40, 2)]) (L := [.incPending 0x40]) (by decide),
    fun _ h => by cases h⟩

theorem bound (q : Nat) : heldOf [(0x40, 1)] q + 1 ≤ heldOf [(0x40, 2)] q ∨
    heldOf [(0x40, 1)] q = 0 ∧ heldOf [(0x40, 2)] q = 0 := by
  by_cases e : q = 0x40
  · subst e; decide
  · right; simp [heldOf, List.lookup, beq_false_of_ne e]

/-- Every field of the discipline but `pendWF` holds. -/
theorem admitted (hw : s.g.PendingWF) : Discipline (fun _ => False) (fun _ => 0) s where
  noCallLoan _ h := by cases h
  inv := inv
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => by
    show heldOf [(0x40, 1)] q + 0 ≤ heldOf [(0x40, 2)] q
    have := bound q; omega
  committed q := by
    show heldOf [(0x40, 1)] q + 0 + 0 + 0 + List.count (InFlight.incPending q) [InFlight.incPending 0x40] ≤
      heldOf [(0x40, 2)] q
    by_cases e : q = 0x40
    · subst e; decide
    · simp [heldOf, List.lookup, beq_false_of_ne e, Ne.symm e]
  pendWF := hw
  pendPublic := GState.pendPublic_of_marks
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList _
  present _ h := h.elim
  notDeleting _ h := h.elim
  retained _ _ h := h.elim
  owned _ _ h := h.elim
  staleSource _ _ h := absurd h (by simp [s])
  deletions := .empty rfl rfl
  tokens := ⟨fun _ h => h.elim, fun _ h => by rcases h with h | h <;> exact h.elim⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  pendingEdge := .of_nil (by simp [s]) fun _ _ => by simp [s]
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne

/-- The call's drop of its reference exhausts the box, -/
theorem exhausts : DropExhausts s.g.V.heap 0x40 0x40 :=
  .mk (o := box (-1)) (n := 1) [] rfl (by decide) List.nodup_nil (fun _ h => by cases h) (by decide)

/-- so the drop's ledger condition fails at the pending increment, -/
theorem not_dropLedgerOK : ¬ DropLedgerOK s.g.L s.g.V.heap 0x40 := fun h =>
  absurd ((h _ List.mem_cons_self 0x40 exhausts).1 rfl) (by simp [InFlight.src])

/-- and the state is outside the discipline: the increment has no
operation in flight. -/
theorem not_pendWF : ¬ s.g.PendingWF := fun h =>
  absurd (h.ledger 0x40) (by simp [s, GState.pendAcq])

example : ¬ Discipline (fun _ => False) (fun _ => 0) s := fun h => not_pendWF h.pendWF

/-- The increment recorded, the thread acquiring from its own reference
to the box: its parked reference keeps the box's count above the call's. -/
def s' : RunState :=
  ⟨⟨⟨.ofList [(0x40, box (-2))], [], [(0x40, 16)]⟩, fun _ => none, heldOf [(0x40, 3)],
    [.incPending 0x40], [], [], [], [], [], [.acquire 0x40 1 (.parked 0x40)]⟩, heldOf [(0x40, 1)],
    fun _ => False, fun _ => False, none⟩

theorem disc' : Discipline (fun _ => False) (fun _ => 0) s' where
  noCallLoan _ h := by cases h with | head => rfl | tail _ h => cases h
  inv := ⟨globalCount_of_check (l := [(0x40, box (-2))]) (hl := [(0x40, 3)]) (L := [.incPending 0x40])
    (by decide), fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => by
    show heldOf [(0x40, 1)] q + 0 ≤ heldOf [(0x40, 3)] q
    by_cases e : q = 0x40
    · subst e; decide
    · simp [heldOf, List.lookup, beq_false_of_ne e]
  committed q := by
    by_cases e : q = 0x40
    · subst e; decide
    · simp [s', GState.markHeld, GState.pendHeld, PendingOp.parked, Lender.parkedAt, heldOf,
        List.lookup, beq_false_of_ne e, e, Ne.symm e]
  pendWF := ⟨fun a => by
      by_cases e : a = 0x40
      · subst e; decide
      · simp [s', GState.pendAcq, PendingOp.acquires, e, Ne.symm e],
    fun op hop => by simp only [s', List.mem_singleton] at hop; subst hop; exact ⟨by decide, rfl, (fun _ h => nomatch h), fun _ h => nomatch h⟩,
    List.nodup_nil, fun _ h => (nomatch h), fun _ h => nomatch h⟩
  pendPublic := GState.pendPublic_of_marks
  ledgerWF := GState.ledgerWF_of_clean rfl
  winNotQ _ _ _ _ h := by simp [s'] at h
  sharedClosed := GState.sharedClosed_of_ofList _
  present _ h := h.elim
  notDeleting _ h := h.elim
  retained _ _ h := h.elim
  owned _ _ h := h.elim
  staleSource _ _ h := absurd h (by simp [s'])
  deletions := .empty rfl rfl
  tokens := ⟨fun _ h => h.elim, fun _ h => by rcases h with h | h <;> exact h.elim⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  pendingEdge := .of_noWriters (by simp [s', GState.writers, PendingOp.writer?]) fun _ _ => by simp [s']
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne

/-- With the lender recorded, the call's drop exhausts nothing: the box is
at 2, the call holding one reference. -/
example : ¬ DropExhausts s'.g.V.heap 0x40 0x40 := fun h =>
  disc'.noSrcless_of_exhausts (show 1 ≤ s'.mine 0x40 by decide) h _
    List.mem_cons_self rfl |>.elim (by simp [InFlight.src]) (by intro h; cases h)

/-- Another thread's `mi_malloc` of a fresh block, the acquisition still in
flight. -/
def s'a : RunState :=
  ⟨{ s'.g with V := { s'.g.V with pending := [(0x100, 16)] }, raw := [(0x100, 16)] },
    heldOf [(0x40, 1)], fun _ => False, fun _ => False, none⟩

/-- The allocation is another thread's step (`AllocStep.otherStep`) with an
operation in flight: its `pendFrame` is the acquisition record's, whose lender,
the parked reference, hangs from no object. -/
example : OtherStep A [] (fun _ => False) (fun _ => 0) (fun _ => 0) (fun _ => 0) s' s'a := by
  have hal : AllocStep A (fun _ => 0) (fun _ => 0) s'.g s'a.g :=
    .alloc (p := 0x100) (n := 16) (by decide) (by decide)
      ⟨fun a o h => by
          by_cases e : a = 0x40
          · subst e; simp [s', LeanHeap.ofList] at h; subst h; decide
          · simp [s', LeanHeap.ofList, List.lookup, beq_false_of_ne e] at h,
        by simp [s'], by simp [s']⟩
      rfl (fun _ _ => rfl) rfl rfl rfl rfl rfl rfl (by unfold Packable; decide) (by decide)
  refine hal.otherStep disc'.inv (GState.not_byteChanged rfl) (fun q => ?_) (fun q => ?_) rfl rfl rfl
    (fun b hb => by rcases hb with h | h <;> exact h.elim) rfl
    (fun _ h => absurd h (GState.not_reserved_nil rfl _))
    (fun _ h => absurd h (GState.not_reserved_nil rfl _)) disc'.pendingEdge rfl
    (fun op hop y hy => by
      simp only [s', List.mem_singleton] at hop; subst hop; cases hy)
  · have := disc'.markHeld_le q; omega
  · have := disc'.committed q; omega

/-- The call's references are its argument's. -/
theorem s'_mine : s'.mine = argRefs [0x40] := funext fun q => by
  by_cases e : q = 0x40
  · subst e; decide
  · have : List.count q [0x40] = 0 := List.count_eq_zero.mpr (by simp [e])
    simp [s', heldOf, argRefs, List.lookup, beq_false_of_ne e, this]

/-- **The ledger premise at the call's entry, from the discipline**
(`Discipline.callReads`): the pending increment is about the box the
call reads, kept by its parked lender's reference: the threads'
references outside the call (two) and the ledger's entry (`-1`) balance
to one (`Kept.root`). -/
example : CallReads (fun _ => False) (fun q => s'.g.held q - s'.mine q) s'.g.L s'.g.D
    (CallState.entry [0x40] s'.g.V s'.g.rd) :=
  disc'.callReads s'_mine (fun _ h => h.elim)

example : keptBalance (fun q => s'.g.held q - s'.mine q) s'.g.L 0x40 = 1 := by decide

/-- **At a lifted state whose call holds what its anchor's did not**
(`Discipline.callReads_lift`): `s'` is the lift of the call's state
holding the box's reference over an anchor where the call held none
and the threads two (`RunState.eq_lift`), so the lifted call's
references are not the anchor's; the discipline at `s'` gives the
premise at the anchor's base, which is `s'`'s. -/
def κ₀' : RunState := ⟨{ s'.g with held := heldOf [(0x40, 2)] }, fun _ => 0, fun _ => False,
  fun _ => False, none⟩

theorem s'_lift : s' = κ₀'.lift [] (CallState.entry [0x40] s'.g.V s'.g.rd) :=
  RunState.eq_lift rfl rfl (fun q => by
      by_cases e : q = 0x40
      · subst e; decide
      · have : List.count q [0x40] = 0 := List.count_eq_zero.mpr (by simp [e])
        simp [s', κ₀', CallState.entry, heldOf, argRefs, List.lookup, beq_false_of_ne e, this])
    (List.append_nil _).symm rfl rfl rfl rfl rfl rfl (fun q => congrFun s'_mine q)
    (fun _ => by simp [s', CallState.entry]) rfl rfl

example : CallReads (fun _ => False) (fun q => κ₀'.g.held q - κ₀'.mine q) κ₀'.g.L κ₀'.g.D
    (CallState.entry [0x40] s'.g.V s'.g.rd) :=
  Discipline.callReads_lift (by rw [← s'_lift]; exact disc') (fun _ h => h.elim)

/-- The anchor's base is the lifted state's. -/
example : (fun q => κ₀'.g.held q - κ₀'.mine q) 0x40 = s'.g.held 0x40 - s'.mine 0x40 := by decide

/-! A batched acquisition (`lean_inc_ref_n(a, 2)`, before the two
destination slots are written): one lender for both pending references,
parked once. -/

def s₂ : RunState :=
  ⟨⟨⟨.ofList [(0x40, box (-2))], [], [(0x40, 16)]⟩, fun _ => none, heldOf [(0x40, 4)],
    [.incPending 0x40, .incPending 0x40], [], [], [], [], [], [.acquire 0x40 2 (.parked 0x40)]⟩,
    heldOf [(0x40, 1)], fun _ => False, fun _ => False, none⟩

example : s₂.g.Inv :=
  ⟨globalCount_of_check (l := [(0x40, box (-2))]) (hl := [(0x40, 4)])
    (L := [.incPending 0x40, .incPending 0x40]) (by decide), fun _ h => by cases h⟩

example : s₂.g.PendingWF :=
  ⟨fun a => by
      by_cases e : a = 0x40
      · subst e; decide
      · simp [s₂, GState.pendAcq, PendingOp.acquires, e, Ne.symm e],
    fun op hop => by simp only [s₂, List.mem_singleton] at hop; subst hop; exact ⟨by decide, rfl, (fun _ h => nomatch h), fun _ h => nomatch h⟩,
    List.nodup_nil, fun _ h => (nomatch h), fun _ h => nomatch h⟩

example (q : Nat) : s₂.mine q + 0 + s₂.g.markHeld q + s₂.g.pendHeld q +
    s₂.g.L.count (.incPending q) ≤ s₂.g.held q := by
  by_cases e : q = 0x40
  · subst e; decide
  · simp [s₂, GState.markHeld, GState.pendHeld, PendingOp.parked, Lender.parkedAt, heldOf,
      List.lookup, beq_false_of_ne e, e, Ne.symm e]

/-- One record per pending reference would park the one lender twice,
beyond the thread's references. -/
example : ¬ (s₂.mine 0x40 + 0 + 0 + ([PendingOp.acquire 0x40 1 (.parked 0x40),
    .acquire 0x40 1 (.parked 0x40)].map fun op => op.parked 0x40).sum +
    s₂.g.L.count (.incPending 0x40) ≤ s₂.g.held 0x40) := by decide

theorem disc₂ : Discipline (fun _ => False) (fun _ => 0) s₂ where
  noCallLoan _ h := by cases h with | head => rfl | tail _ h => cases h
  inv := ⟨globalCount_of_check (l := [(0x40, box (-2))]) (hl := [(0x40, 4)])
    (L := [.incPending 0x40, .incPending 0x40]) (by decide), fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => by
    show heldOf [(0x40, 1)] q + 0 ≤ heldOf [(0x40, 4)] q
    by_cases e : q = 0x40
    · subst e; decide
    · simp [heldOf, List.lookup, beq_false_of_ne e]
  committed q := by
    by_cases e : q = 0x40
    · subst e; decide
    · simp [s₂, GState.markHeld, GState.pendHeld, PendingOp.parked, Lender.parkedAt, heldOf,
        List.lookup, beq_false_of_ne e, e, Ne.symm e]
  pendWF := ⟨fun a => by
      by_cases e : a = 0x40
      · subst e; decide
      · simp [s₂, GState.pendAcq, PendingOp.acquires, e, Ne.symm e],
    fun op hop => by simp only [s₂, List.mem_singleton] at hop; subst hop; exact ⟨by decide, rfl, (fun _ h => nomatch h), fun _ h => nomatch h⟩,
    List.nodup_nil, fun _ h => (nomatch h), fun _ h => nomatch h⟩
  pendPublic := GState.pendPublic_of_marks
  ledgerWF := GState.ledgerWF_of_clean rfl
  winNotQ _ _ _ _ h := by simp [s₂] at h
  sharedClosed := GState.sharedClosed_of_ofList _
  present _ h := h.elim
  notDeleting _ h := h.elim
  retained _ _ h := h.elim
  owned _ _ h := h.elim
  staleSource _ _ h := absurd h (by simp [s₂])
  deletions := .empty rfl rfl
  tokens := ⟨fun _ h => h.elim, fun _ h => by rcases h with h | h <;> exact h.elim⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  pendingEdge := .of_noWriters (by simp [s₂, GState.writers, PendingOp.writer?]) fun _ _ => by simp [s₂]
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne

/-- **At a lift with a nonempty suffix** (`Discipline.callReads_lift`):
`s₂` is the lift, with one of its two pending increments as the suffix
`K` (synthetic: the lemma asks nothing of `K`, which a run's skips fill),
of the call's state over an anchor whose ledger holds the other, the
call holding nothing there; the premise is concluded on the anchor's
ledger alone, whose entry is kept by the box's balance there. -/
def κ₂ : RunState :=
  ⟨{ s₂.g with held := heldOf [(0x40, 3)], L := [.incPending 0x40] }, fun _ => 0, fun _ => False,
    fun _ => False, none⟩

theorem s₂_mine : s₂.mine = argRefs [0x40] := funext fun q => by
  by_cases e : q = 0x40
  · subst e; decide
  · have : List.count q [0x40] = 0 := List.count_eq_zero.mpr (by simp [e])
    simp [s₂, heldOf, argRefs, List.lookup, beq_false_of_ne e, this]

theorem s₂_lift : s₂ = κ₂.lift [.incPending 0x40] (CallState.entry [0x40] s₂.g.V s₂.g.rd) :=
  RunState.eq_lift rfl rfl (fun q => by
      by_cases e : q = 0x40
      · subst e; decide
      · have : List.count q [0x40] = 0 := List.count_eq_zero.mpr (by simp [e])
        simp [s₂, κ₂, CallState.entry, heldOf, argRefs, List.lookup, beq_false_of_ne e, this])
    rfl rfl rfl rfl rfl rfl rfl (fun q => congrFun s₂_mine q)
    (fun _ => by simp [s₂, CallState.entry]) rfl rfl

theorem s₂_reads : CallReads (fun _ => False) (fun q => κ₂.g.held q - κ₂.mine q) κ₂.g.L κ₂.g.D
    (CallState.entry [0x40] s₂.g.V s₂.g.rd) :=
  Discipline.callReads_lift (by rw [← s₂_lift]; exact disc₂) (fun _ h => h.elim)

/-- The anchor's ledger is one entry, the lift's two; the entry's target
is kept, its balance on the anchor's ledger two. -/
example : κ₂.g.L.length = 1 ∧ s₂.g.L.length = 2 ∧
    keptBalance (fun q => κ₂.g.held q - κ₂.mine q) κ₂.g.L 0x40 = 2 := by decide

/-! A lender chain from a persistent root: a persistent thunk (`0x100`),
forced, its result (`0x200`, multi-threaded, as the forcing stores it,
held by no thread) having a field to the box, which another thread
acquires holding no reference to either (`lean_thunk_get` of a borrowed
persistent thunk, then `lean_inc` of the result's field). -/

def gP : GState :=
  ⟨⟨.ofList [(0x100, (⟨0, 24, 0, Layout.tagThunk⟩, .sealed .thunk 24 [0x200, 0])), (0x200, (⟨-1, 16, 1, 0⟩, .ctor [0x40] [])),
      (0x40, box (-1))], [], [(0x100, 32), (0x200, 16), (0x40, 16)]⟩, fun _ => none,
    heldOf [(0x40, 1)], [.incPending 0x40], [], [], [], [], [],
    [.acquire 0x40 1 (.persistent [0x100, 0x200])]⟩

/-- Its objects are well formed (`Obj.WF`: the result's header sized for
its one field, the thunk's as a forced thunk's). -/
example : Obj.WF (⟨0, 24, 0, Layout.tagThunk⟩, .sealed .thunk 24 [0x200, 0]) ∧
    Obj.WF (⟨-1, 16, 1, 0⟩, .ctor [0x40] []) ∧ Obj.WF (box (-1)) := by decide

example : gP.Inv :=
  ⟨globalCount_of_check (l := [(0x100, (⟨0, 24, 0, Layout.tagThunk⟩, .sealed .thunk 24 [0x200, 0])),
      (0x200, (⟨-1, 16, 1, 0⟩, .ctor [0x40] [])), (0x40, box (-1))]) (hl := [(0x40, 1)])
    (L := [.incPending 0x40]) (by decide), fun _ h => by cases h⟩

example : gP.PendingWF :=
  ⟨fun a => by
      by_cases e : a = 0x40
      · subst e; decide
      · simp [gP, GState.pendAcq, PendingOp.acquires, e, Ne.symm e],
    (fun op hop => by
      simp only [gP, List.mem_singleton] at hop; subst hop
      refine ⟨by decide, ⟨⟨by simp, fun _ _ => List.not_mem_nil, fun k y x h1 h2 => ?_, 0x200, rfl, _, rfl,
        by decide⟩, 0x100, _, rfl, rfl, rfl⟩, fun y hy o size v cl ho hb => ?_,
        fun y hy o size w ho hb => ?_⟩
      · cases k with
        | zero => simp at h1 h2; subst h1; subst h2; exact ⟨_, rfl, by decide⟩
        | succ k => simp at h2
      · -- the thunk is forced (`m_closure` null), the result a constructor
        simp only [Lender.nodes, List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl
        · rw [show gP.V.heap 0x100 = some (⟨0, 24, 0, Layout.tagThunk⟩, .sealed .thunk 24 [0x200, 0])
            from rfl] at ho
          cases ho; cases hb; rfl
        · rw [show gP.V.heap 0x200 = some (⟨-1, 16, 1, 0⟩, .ctor [0x40] []) from rfl] at ho
          cases ho; cases hb
      · simp only [Lender.nodes, List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl
        · rw [show gP.V.heap 0x100 = some (⟨0, 24, 0, Layout.tagThunk⟩, .sealed .thunk 24 [0x200, 0])
            from rfl] at ho
          cases ho; cases hb
        · rw [show gP.V.heap 0x200 = some (⟨-1, 16, 1, 0⟩, .ctor [0x40] []) from rfl] at ho
          cases ho; cases hb),
    List.nodup_nil, fun _ h => (nomatch h), fun _ h => nomatch h⟩

end Hazard

end LeanObjectModelTests.RelySteps
