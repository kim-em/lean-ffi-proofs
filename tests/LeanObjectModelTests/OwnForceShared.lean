/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.GlobalInv

/-!
# Another thread forcing a shared thunk the caller holds, on a small heap

Non-vacuity and guards of `OwnForceShared.lean` and of the thunk rules of
`EnvStep.write` and `Discipline.retained`, on one heap: a multi-threaded
unforced thunk `T` (`0x40`, count `-2`: one reference the caller's frame's,
one another thread's), its closure `F` (`0x80`, multi-threaded, the
thunk's edge), a multi-threaded constructor `P` (`0x200`) the caller
holds, and its field `M` (`0x300`, multi-threaded), which the caller
protects (`Q`):
- the discipline at the start, `M` retained through `P`'s field, a
  stable slot (`StableReach`);
- another thread's claim of `T` (`SlotWrite.thunkClaim`), an
  `OtherStep` though the caller retains `T` (T3), into a state of the
  discipline;
- its publication of `lean_box(0)` (`SlotWrite.thunkValue`), an
  `OtherStep`; the two as another thread's run, and the publication as a
  waiter's run from the claimed thunk (`ThunkForceShared.waiterRun`),
  which reads the published value, and its `Outcome.waiter`;
- `F`, which the caller retains only through `T`'s closure slot, is
  `Retained` but not `StableReach`;
- the guards on a protected thunk (`Discipline.protect`): no other
  thread's step claims it, nor publishes it once claimed, and a waiter's
  run on it keeps it unforced (`ThunkForceShared.protected_unforced`).
-/

namespace LeanObjectModelTests.OwnForceShared

open LeanObjectModel LeanObjectModelTests LeanObjectModelTests.GlobalInv

private abbrev A : AddrProfile := .aarch64_va48

namespace Waiter

def tHdr : ObjHdr := ⟨-2, 24, 0, Layout.tagThunk⟩

/-- The unforced thunk, its closure `F`. -/
def T₀ : Obj := (tHdr, .sealed .thunk 24 [0, 0x80])

/-- The thunk claimed: both slots null. -/
def T₁ : Obj := (tHdr, .sealed .thunk 24 [0, 0])

/-- The thunk forced to `lean_box(0)`. -/
def T₂ : Obj := (tHdr, .sealed .thunk 24 [box 0, 0])

def F : Obj := (⟨-1, 0, 0, Layout.tagClosure⟩, .closure 0x1000 1 [])

def P : Obj := (⟨-1, 16, 1, 0⟩, .ctor [0x300] [])

def M : Obj := (⟨-1, 8, 0, 0⟩, .ctor [] [])

def l : List (Nat × Obj) := [(0x40, T₀), (0x80, F), (0x200, P), (0x300, M)]

/-- The threads' references: two to `T` (the caller's frame's, another
thread's), one to `P` (the caller's frame's). -/
def hl : List (Nat × Nat) := [(0x40, 2), (0x200, 1)]

def hf : Nat → Nat := heldOf [(0x40, 1), (0x200, 1)]

abbrev Q : Nat → Prop := (· = 0x300)

def V₀ : AllocView := ⟨.ofList l, [], [(0x40, 24), (0x80, 24), (0x200, 16), (0x300, 8)]⟩

def s₀ : RunState := ⟨⟨V₀, fun _ => none, heldOf hl, [], [], [], [], [], [], []⟩, fun _ => 0,
    fun _ => False, fun _ => False⟩

theorem hf_eq (y : Nat) : hf y = (if y = 0x40 then 1 else 0) + if y = 0x200 then 1 else 0 := by
  by_cases h1 : y = 0x40
  · subst h1; decide
  · by_cases h2 : y = 0x200
    · subst h2; decide
    · simp [hf, heldOf, List.lookup, beq_false_of_ne h1, beq_false_of_ne h2, h1, h2]

theorem held_eq (y : Nat) : heldOf hl y = (if y = 0x40 then 2 else 0) + if y = 0x200 then 1 else 0 := by
  by_cases h1 : y = 0x40
  · subst h1; decide
  · by_cases h2 : y = 0x200
    · subst h2; decide
    · simp [hl, heldOf, List.lookup, beq_false_of_ne h1, beq_false_of_ne h2, h1, h2]

/-- `M` is retained through `P`'s field, a stable slot. -/
theorem M_stable : StableReach hf s₀.g 0x300 :=
  .edge (y := 0x200) (.root (by decide)) (LeanHeap.stable_eq_some (rfl : s₀.g.V.heap 0x200 = some P))
    (by decide) trivial

/-- **The discipline at the start**: `M` protected, its `retained` field
through `P`'s field (`StableReach`). -/
theorem disc₀ : Discipline Q hf s₀ where
  inv := ⟨globalCount_of_check (l := l) (hl := hl) (by decide), fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => by
    show 0 + hf q ≤ heldOf hl q
    rw [hf_eq, held_eq]; split <;> split <;> omega
  committed := RunState.committed_of_nil rfl fun q => by
    show 0 + hf q ≤ heldOf hl q
    rw [hf_eq, held_eq]; split <;> split <;> omega
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  present a ha := by subst ha; rfl
  notDeleting _ _ h := by cases h
  skipped _ _ _ _ h := by cases h
  undercount _ _ _ _ _ h := by cases h
  retained a o ha _ _ := by subst ha; exact M_stable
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
  pendingEdge := .of_nil rfl fun _ _ => by simp [s₀]
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne

/-! ## Another thread's claim of `T` -/

/-- The claim's transfers: it stores nothing and takes the closure's
reference out of the thunk. -/
def c₁ : Nat → Nat := fun y => T₁.2.refs.count y

def p₁ : Nat → Nat := fun y => T₀.2.refs.count y

theorem c₁_eq (y : Nat) : c₁ y = 0 := by simp [c₁, T₁, ObjBody.refs]

theorem p₁_eq (y : Nat) : p₁ y = if y = 0x80 then 1 else 0 := by
  by_cases h : y = 0x80
  · subst h; decide
  · simp only [h, ↓reduceIte]
    show List.count y (ObjBody.sealed .thunk 24 [0, 0x80]).refs = 0
    simp [ObjBody.refs, IsScalar, Ne.symm h]

def held₁ : Nat → Nat := fun y => heldOf hl y + p₁ y - c₁ y

def V₁ : AllocView := { V₀ with heap := V₀.heap.set 0x40 (tHdr, T₁.2) }

def s₁ : RunState := ⟨⟨V₁, fun _ => none, held₁, [], [], [], [], [], [], []⟩, fun _ => 0,
    fun _ => False, fun _ => False⟩

theorem V₁_ne {x : Nat} (hx : x ≠ 0x40) : V₁.heap x = V₀.heap x := by
  show (if x = 0x40 then _ else _) = _
  exact ite_eq_right_iff.mpr fun h => absurd h hx

theorem V₁_ne' {x : Nat} (h : s₁.g.V.heap x ≠ s₀.g.V.heap x) : x = 0x40 :=
  Classical.byContradiction fun hx => h (V₁_ne hx)

/-- **Another thread claims `T`, which the caller retains** (T3): the
atomic exchange of `m_closure` with null, an `EnvStep.write` of a shared
thunk outside `Q` that the caller holds (`Retained`, by `EnvStep.write`'s
thunk disjunct), the closure's reference passing to the thread, as an
`OtherStep`. -/
theorem step₁ : OtherStep A [] Q hf c₁ p₁ s₀ s₁ := by
  have hv : s₀.g.V.heap 0x40 = some T₀ := rfl
  refine ⟨.write (x := 0x40) (o := T₀) (b := T₁.2) hv (.thunkClaim (by decide))
      (fun h => by cases h) (by decide) (.inr (.inl ⟨⟨24, [0, 0x80], rfl⟩, by decide,
        fun _ _ hy _ => absurd hy (by rw [c₁_eq]; exact Nat.lt_irrefl 0)⟩)) rfl
      (fun _ => rfl) (fun _ => rfl) (fun y => ?_) rfl (fun y => rfl) rfl rfl rfl
      (fun _ y hy => absurd hy (by rw [c₁_eq]; exact Nat.lt_irrefl 0)) (fun _ _ => rfl)
      (fun h => nomatch h.2.2.1 0 (by simp [hdrBytes_length])) rfl rfl (.inr (by decide)) rfl rfl,
    fun q => ?_, RunState.notPending_of_nil rfl rfl fun q => ?_, rfl, fun x hx => ?_, fun x o' y hx hy => ?_,
    fun x o ho hrc hx => ?_, fun x o o' y ho ho' hlt hu _ => ?_, rfl, rfl,
    (fun _ h => by rcases h with h | h <;> cases h), OtherStep.staleRule_of fun _ _ _ _ => rfl,
    fun _ h => absurd h (GState.not_reserved_nil rfl _), fun _ h => absurd h (GState.not_reserved_nil rfl _),
    fun _ hw _ => absurd hw (by rw [GState.writers_nil rfl]; exact List.not_mem_nil), rfl, .inl rfl,
    GState.PendKept.of_nil rfl⟩
  · rw [c₁_eq]; exact Nat.zero_le _
  · show c₁ q + 0 + hf q ≤ heldOf hl q
    rw [c₁_eq, hf_eq, held_eq]; split <;> split <;> omega
  · show c₁ q + 0 + hf q ≤ heldOf hl q
    rw [c₁_eq, hf_eq, held_eq]; split <;> split <;> omega
  · -- the thunk changes, which the other thread holds; the closure it
    -- gains a reference to hangs from it
    rcases hx with hx | hx
    · obtain rfl := V₁_ne' (hx.heap_of_rd rfl)
      exact .inr (.inl (.root (.inl (by decide))))
    · rw [p₁_eq] at hx
      by_cases e : x = 0x80
      · subst e
        exact .inr (.inl (.edge (.root (.inl (show 0 + hf 0x40 + (0 + 0) + 0 < heldOf hl 0x40 by decide)))
          hv (by decide) trivial))
      · simp [e] at hx
  · -- no slot gains a reference
    by_cases e : x = 0x40
    · subst e; cases hx
      exact absurd hy (by simp [T₁, ObjBody.refs])
    · rw [show s₁.g.V.heap x = s₀.g.V.heap x from V₁_ne e] at hx
      rw [hx] at hy; simp at hy
  · obtain rfl := V₁_ne' (hx.heap_of_rd rfl)
    cases ho; exact absurd hrc (by decide)
  · by_cases e : x = 0x40
    · subst e; cases ho; exact absurd hu (by decide)
    · rw [show s₁.g.V.heap x = s₀.g.V.heap x from V₁_ne e, ho] at ho'; cases ho'
      exact absurd hlt (Nat.lt_irrefl _)

/-- The thunk the claim writes is one the caller retains, its own
reference a root. -/
example : Retained hf s₀.g 0x40 := .root (by decide)

/-- After the claim, a state of the discipline. -/
theorem disc₁ : Discipline Q hf s₁ := (step₁.discipline disc₀).2.1

/-! ## Its publication of `lean_box(0)` -/

def c₂ : Nat → Nat := fun y => T₂.2.refs.count y

def p₂ : Nat → Nat := fun y => T₁.2.refs.count y

theorem c₂_eq (y : Nat) : c₂ y = 0 := by
  simp [c₂, T₂, ObjBody.refs, box_isScalar]

theorem p₂_eq (y : Nat) : p₂ y = 0 := by simp [p₂, T₁, ObjBody.refs]

def V₂ : AllocView := { V₁ with heap := V₁.heap.set 0x40 (tHdr, T₂.2) }

def s₂ : RunState := ⟨⟨V₂, fun _ => none, fun y => held₁ y + p₂ y - c₂ y, [], [], [], [], [], [], []⟩,
    fun _ => 0, fun _ => False, fun _ => False⟩

theorem V₂_ne {x : Nat} (hx : x ≠ 0x40) : V₂.heap x = V₁.heap x := by
  show (if x = 0x40 then _ else _) = _
  exact ite_eq_right_iff.mpr fun h => absurd h hx

theorem held₁_eq (y : Nat) : held₁ y = heldOf hl y + if y = 0x80 then 1 else 0 := by
  simp only [held₁, c₁_eq, p₁_eq, Nat.sub_zero]

/-- **The thread's publication of `lean_box(0)`**: the store of
`m_value` into the claimed thunk, an `EnvStep.write` of a shared thunk
the caller retains, as an `OtherStep`; the scalar stores no reference. -/
theorem step₂ : OtherStep A [] Q hf c₂ p₂ s₁ s₂ := by
  have hv : s₁.g.V.heap 0x40 = some (tHdr, T₁.2) := rfl
  refine ⟨.write (x := 0x40) (o := (tHdr, T₁.2)) (b := T₂.2) hv (.thunkValue (by decide))
      (fun h => by cases h) (by decide) (.inr (.inl ⟨⟨24, [0, 0], rfl⟩, by decide,
        fun _ _ hy _ => absurd hy (by rw [c₂_eq]; exact Nat.lt_irrefl 0)⟩)) rfl
      (fun _ => rfl) (fun _ => rfl) (fun y => ?_) rfl (fun y => rfl) rfl rfl rfl
      (fun _ y hy => absurd hy (by rw [c₂_eq]; exact Nat.lt_irrefl 0)) (fun _ _ => rfl)
      (fun h => nomatch h.2.2.1 0 (by simp [hdrBytes_length])) rfl rfl (.inr (by decide)) rfl rfl,
    fun q => ?_, RunState.notPending_of_nil rfl rfl fun q => ?_, rfl, fun x hx => ?_, fun x o' y hx hy => ?_,
    fun x o ho hrc hx => ?_, fun x o o' y ho ho' hlt hu _ => ?_, rfl, rfl,
    (fun _ h => by rcases h with h | h <;> cases h), OtherStep.staleRule_of fun _ _ _ _ => rfl,
    fun _ h => absurd h (GState.not_reserved_nil rfl _), fun _ h => absurd h (GState.not_reserved_nil rfl _),
    fun _ hw _ => absurd hw (by rw [GState.writers_nil rfl]; exact List.not_mem_nil), rfl, .inl rfl,
    GState.PendKept.of_nil rfl⟩
  · rw [c₂_eq]; exact Nat.zero_le _
  · show c₂ q + 0 + hf q ≤ held₁ q
    rw [c₂_eq, hf_eq, held₁_eq, held_eq]; split <;> split <;> split <;> omega
  · show c₂ q + 0 + hf q ≤ held₁ q
    rw [c₂_eq, hf_eq, held₁_eq, held_eq]; split <;> split <;> split <;> omega
  · rcases hx with hx | hx
    · have e : x = 0x40 := Classical.byContradiction fun e => hx.heap_of_rd rfl (V₂_ne e)
      subst e
      exact .inr (.inl (.root (.inl (show 0 + hf 0x40 + 0 < held₁ 0x40 by
        rw [hf_eq, held₁_eq, held_eq]; simp))))
    · rw [p₂_eq] at hx; exact absurd hx (Nat.lt_irrefl 0)
  · by_cases e : x = 0x40
    · subst e; cases hx
      exact absurd hy (by simp [T₂, ObjBody.refs, box_isScalar])
    · rw [show s₂.g.V.heap x = s₁.g.V.heap x from V₂_ne e] at hx
      rw [hx] at hy; simp at hy
  · have e : x = 0x40 := Classical.byContradiction fun e => hx.heap_of_rd rfl (V₂_ne e)
    subst e
    cases ho; exact absurd hrc (by decide)
  · by_cases e : x = 0x40
    · subst e; cases ho; exact absurd hu (by decide)
    · rw [show s₂.g.V.heap x = s₁.g.V.heap x from V₂_ne e, ho] at ho'; cases ho'
      exact absurd hlt (Nat.lt_irrefl _)

/-- The waiter's run: the other threads' steps alone, the claim then the
publication. -/
theorem waitRun : ∃ c p, GRun (fun _ _ _ _ => False) (OtherStep A [] Q hf) c p s₀ s₂ :=
  ⟨_, _, .env step₁ (.env step₂ (.done _))⟩

theorem s₂_T : s₂.g.V.heap 0x40 = some (tHdr, .sealed .thunk 24 [box 0, 0]) := rfl

/-- **A waiter reads the published value** (`ThunkForceShared.waiterRun`):
the thunk, unprotected and retained by the caller, its closure taken by
another thread (`s₁`), then published by it; the waiter, whose exchange
read a null closure, reads `lean_box(0)` (`ThunkGet`), holding what it
held, the discipline kept, and the run is a forcing's outcome
(`Outcome.waiter`, from the shared thunk with its closure taken, which
the caller's frame keeps alive). -/
example (S : CodeSpecs) (E : RuntimeEnv A) : s₂.mine = s₁.mine ∧ Discipline Q hf s₂ ∧
    ThunkGet 0x40 s₂.g.V s₂.g.rd (.ok (box 0, s₂.g.V, s₂.g.rd)) ∧
    ThunkForceShared.Outcome A [] Q hf S E 0x40 (box 0) s₁ s₂ := by
  have h : GRun (fun _ _ _ _ => False) (OtherStep A [] Q hf) c₂ p₂ s₁ s₂ := .env step₂ (.done _)
  obtain ⟨hm, hd, hg⟩ := ThunkForceShared.waiterRun disc₁ h s₂_T (by decide)
  exact ⟨hm, hd, hg, ThunkForceShared.Outcome.waiter (w := 0) rfl (by decide) h s₂_T (by decide)
    (.inl (by decide))⟩

/-! ## Retention through a closure slot is not stable -/

/-- What the caller retains through stable slots: its two roots and
`M`, through `P`'s field; not the closure, which hangs from `T`'s
closure slot alone. -/
theorem stable_only {x : Nat} (h : StableReach hf s₀.g x) : x = 0x40 ∨ x = 0x200 ∨ x = 0x300 := by
  induction h with
  | @root r hr =>
    rw [hf_eq] at hr
    by_cases e1 : r = 0x40
    · exact .inl e1
    · by_cases e2 : r = 0x200
      · exact .inr (.inl e2)
      · simp [e1, e2] at hr
  | @edge y x o _ ho hlt _ ih =>
    have hm : x ∈ o.2.refs := List.count_pos_iff.mp (Nat.lt_of_le_of_lt (Nat.zero_le _) hlt)
    rcases ih with rfl | rfl | rfl
    · rw [LeanHeap.stable_eq_some (rfl : s₀.g.V.heap 0x40 = some T₀)] at ho; cases ho
      simp [T₀, ObjBody.stable, ObjBody.refs] at hm
    · rw [LeanHeap.stable_eq_some (rfl : s₀.g.V.heap 0x200 = some P)] at ho; cases ho
      simp [P, ObjBody.stable, ObjBody.refs, ObjBody.fields] at hm
      exact .inr (.inr hm.1)
    · rw [LeanHeap.stable_eq_some (rfl : s₀.g.V.heap 0x300 = some M)] at ho; cases ho
      simp [M, ObjBody.stable, ObjBody.refs, ObjBody.fields] at hm

/-- **`StableReach` does not retain through a thunk's closure slot**: the
closure `F`, reached from the caller's `T` through its closure slot
alone, is `Retained` but not `StableReach` (another thread may claim `T`
at any step, `step₁`, taking that path away). -/
example : Retained hf s₀.g 0x80 ∧ ¬ StableReach hf s₀.g 0x80 :=
  ⟨.edge (.root (by decide)) (rfl : s₀.g.V.heap 0x40 = some T₀) (by decide) trivial,
    fun h => by rcases stable_only h with h | h | h <;> exact absurd h (by decide)⟩

/-! ## A protected thunk -/

/-- `T` protected beside `M` (`Discipline.protect`): the caller's frame
holds it, its count shared. -/
theorem discP₀ : Discipline (fun a => Q a ∨ a = 0x40) hf s₀ :=
  disc₀.protect (by decide) (GState.callIdle_nil rfl) (fun _ _ h => absurd h (by decide))
    (fun _ _ _ h => absurd h (by simp [s₀])) fun o ho => by cases ho; decide

/-- **No other thread claims a protected thunk** (`EnvStep.write`'s
`¬ Q`, through `Rely`): with `T` protected, no `OtherStep` leaves it
claimed; in particular `step₁` is no `OtherStep` of that `Q`. -/
theorem not_claim {c p : Nat → Nat} {s' : RunState} (h : OtherStep A [] (fun a => Q a ∨ a = 0x40) hf c p s₀ s')
    (h' : s'.g.V.heap 0x40 = some T₁) : False := by
  obtain ⟨hR, -, -⟩ := h.discipline discP₀
  obtain ⟨hdr', h'', -, -⟩ := (hR 0x40 (.inr rfl)).1.some (rfl : s₀.g.V.heap 0x40 = some T₀)
  rw [h'] at h''; cases h''

example : ¬ OtherStep A [] (fun a => Q a ∨ a = 0x40) hf c₁ p₁ s₀ s₁ := fun h => not_claim h rfl

/-- `T` protected at the claimed state. -/
theorem discP₁ : Discipline (fun a => Q a ∨ a = 0x40) hf s₁ :=
  disc₁.protect (by decide) (GState.callIdle_nil rfl) (fun _ _ h => absurd h (by decide))
    (fun _ _ _ h => absurd h (by simp [s₁])) fun o ho => by cases ho; decide

/-- **No other thread publishes a protected claimed thunk**: with `T`
protected at the claimed state, `step₂` is no `OtherStep`. -/
example : ¬ OtherStep A [] (fun a => Q a ∨ a = 0x40) hf c₂ p₂ s₁ s₂ := fun h => by
  obtain ⟨hR, -, -⟩ := h.discipline discP₁
  obtain ⟨hdr', h'', -, -⟩ := (hR 0x40 (.inr rfl)).1.some (rfl : s₁.g.V.heap 0x40 = some (tHdr, T₁.2))
  cases h''

/-- **A waiter on a protected thunk never sees its publication**
(`ThunkForceShared.protected_unforced`): every run of the other threads'
steps alone from the claimed state leaves `T` unforced, so none ends at
a published value. -/
example {c p : Nat → Nat} {σ' : RunState}
    (h : GRun (fun _ _ _ _ => False) (OtherStep A [] (fun a => Q a ∨ a = 0x40) hf) c p s₁ σ') {r : Nat}
    {hdr : ObjHdr} (hr : r ≠ 0) : σ'.g.V.heap 0x40 ≠ some (hdr, .sealed .thunk 24 [r, 0]) := by
  obtain ⟨hdr', h'⟩ := ThunkForceShared.protected_unforced h discP₁ (.inr rfl)
    (rfl : s₁.g.V.heap 0x40 = some (tHdr, .sealed .thunk 24 [0, 0]))
  intro e; rw [e] at h'; cases h'; exact hr rfl

end Waiter

end LeanObjectModelTests.OwnForceShared
