/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.EnvStepP

/-!
# A lent object until its publication, then shared (SC-2P)

Non-vacuity of `GRun.callMutP` and `TRun.lentUntilPublished`, on
`GetWindow.lean`'s multi-threaded ref `g` (`0x100`) holding a box, its
caller's frame holding one reference to it (`hf`), `g` lent to the call
(`Q \ Q₀`) and in the run index `P`:

- `LentRef`: what a lent shared ref with a non-null word keeps along
  `LentStep`s; a get window's null slot (`g0`) is none, so no `LentRun`
  (`not_lentRun`) and no `LentStep` reaches it from `gb`;
- `Window`, `EnvStepP.lean`'s `NonVacuousWindow`: another thread, holding
  `g`, opens a window on it; `GRun.callMutP` relates `g` by a `SharedRun`
  of a lent object, and by no `LentRun`. The opening keeps no body of
  `g`, which `TRun.lentUntilPublished` asks of the steps before the
  publication: publication alone does not exclude such a write;
- `Published`: the call holds `g` and a shared thunk `T` (`0x200`) it
  has claimed, which another thread also holds; the call publishes `g`
  into `T` (`OwnStepM.thunk`, `OwnStepPublishes`), and the other thread,
  borrowing `g` from `T`'s value (`Lender.slot [T]`), opens a window on
  it, a `SharedWrite` (`OtherStepP` at `P`, no `OtherStep` at `P = ⊥`).
  `TRun.lentUntilPublished` splits `g`'s run at the publication: a
  `LentRun` to it, a `SharedRun` of a lent object from it, which no
  `LentRun` relates.
-/

namespace LeanObjectModelTests.LentPublished

open LeanObjectModel LeanObjectModelTests LeanObjectModelTests.GlobalInv
open LeanObjectModelTests.RelySteps LeanObjectModelTests.GetWindow

private abbrev A : AddrProfile := .aarch64_va48

/-! ## What a lent shared ref keeps along `LentStep`s -/

/-- A shared ref at a count above `LEAN_RC_STUCK_ST`, of size 16, its word
not null. -/
def LentRef (o : Obj) : Prop :=
  Layout.rcStuckSt < o.1.rc ∧ o.1.rc < 0 ∧ ∃ v, o.2 = .sealed .ref 16 [v] ∧ v ≠ 0

/-- A `LentStep` keeps `LentRef`: the count moves as `RelyCount` allows
(the single-threaded branches excluded), an update asks a ref at a
positive count (`Obj.UpdateGuard`), a slot write of a ref keeps its word
not null (`SlotWriteKind`), and a lent mark an unshared object. -/
theorem LentRef.step {held : Nat} {o o' : Obj} (hj : LentRef o) (h : LentStep held o o') :
    LentRef o' := by
  obtain ⟨h1, h2, v, hb, hv⟩ := hj
  rcases h with (⟨e2, -, -, -, hc⟩ | ⟨hg, -, -⟩ | ⟨e, -, hk, -⟩) | ⟨hu, -, -⟩
  · have hrc : Layout.rcStuckSt < o'.1.rc ∧ o'.1.rc < 0 := by
      rcases hc with ⟨hp, -⟩ | hc
      · omega
      · unfold RelyCount at hc
        split at hc
        · exact ⟨hc.1, hc.2.1⟩
        · rename_i hn; exact absurd ⟨h1, h2⟩ hn
    exact ⟨hrc.1, hrc.2, v, by rw [e2, hb], hv⟩
  · unfold Obj.UpdateGuard at hg; rw [hb] at hg; simp only at hg; omega
  · rcases hk with ⟨size, w, hw⟩ | ⟨size, v₁, v', hb1, hb2, -, hv'⟩
    · rw [hb] at hw; cases hw
    · rw [hb] at hb1; cases hb1
      rw [e]; exact ⟨h1, h2, v', hb2, hv'⟩
  · simp only [isUnshared, Bool.or_eq_true, decide_eq_true_eq] at hu; omega

theorem LentRef.run {held : Nat} {o o' : Obj} (h : LentRun held o o') (hj : LentRef o) :
    LentRef o' := by
  induction h with
  | refl => exact hj
  | step hs _ ih => exact ih (hj.step hs)

/-- **No `LentRun` takes `g`'s slot**: from `gb`, the ref holding the box,
no `LentRun` reaches `g0`, its slot null (a get window's). -/
theorem not_lentRun (held : Nat) : ¬ LentRun held gb g0 := fun h => by
  obtain ⟨-, -, v, hb, hv⟩ := LentRef.run h ⟨by decide, by decide, 0x40, rfl, by decide⟩
  cases hb; exact hv rfl

theorem not_lentStep (held : Nat) : ¬ LentStep held gb g0 := fun h =>
  not_lentRun held (.step h (.refl _))

/-! ## The premise before the publication: a window opened by a holder -/

namespace Window

open LeanObjectModelTests.EnvStepP.NonVacuousWindow

/-- The call's own steps protect the box; `g` is lent. -/
abbrev Q₀ : Nat → Prop := (· = 0x40)

theorem hQ₀ : ∀ a, Q₀ a → Q₂ a := fun _ h => .inr h

theorem hM : ∀ a, Q₂ a → ¬ Q₀ a → 0 < hf a := fun a ha h0 => by
  rcases ha with rfl | rfl
  · decide
  · exact absurd rfl h0

/-- The other thread's opening, alone, as a run of the call among other threads. -/
theorem run : GRun (OwnStepM A [] Q₀ Q₂ hf) (OtherStepP A [] Q₂ P₂ hf) (fun _ => 0) (fun _ => 0)
    σD τD :=
  .env otherDP (.done τD)

/-- The opening keeps no body of `g`: `TRun.lentUntilPublished`'s premise
on the other threads' steps before the publication fails on it. -/
theorem not_kept :
    ¬ ∀ o o', σD.g.V.heap 0x100 = some o → τD.g.V.heap 0x100 = some o' → o'.2 = o.2 :=
  fun h => absurd (h gb g0 rfl rfl) (by decide)

/-- **The opening relates `g` by a `SharedRun`, by no `LentRun`**: its
change of `g` is a `SharedWrite` (`OtherStepP.frame`), no `LentStep`;
across the run `GRun.callMutP` relates `g` by a `SharedRun` of a lent
object, which no `LentRun` is. -/
example : SharedWrite gb g0 ∧ ¬ LentStep (hf 0x100) gb g0 ∧
    ∃ o o', σD.g.V.heap 0x100 = some o ∧ τD.g.V.heap 0x100 = some o' ∧
      SharedRun true (hf 0x100) o o' ∧ ¬ LentRun (hf 0x100) o o' := by
  have hsw : SharedWrite gb g0 :=
    (((otherDP.frame discDP).1 0x100 gb g0 (.inl rfl) rfl rfl).resolve_left
      fun ⟨e, _⟩ => absurd (congrArg Prod.snd e) (by decide)).2
  obtain ⟨-, -, -, -, -, -, h7, -⟩ := run.callMutP discDP hQ₀ hM
  obtain ⟨o, o', ho, ho', hr⟩ := h7 0x100 (.inl rfl) (by decide) rfl
  rw [show σD.g.V.heap 0x100 = some gb from rfl] at ho; cases ho
  rw [show τD.g.V.heap 0x100 = some g0 from rfl] at ho'; cases ho'
  exact ⟨hsw, not_lentStep _, gb, g0, rfl, rfl, hr, not_lentRun _⟩

end Window

/-! ## A publication, then a window opened through it -/

namespace Published

/-- The thunk's header: multi-threaded, the call's reference and another
thread's. -/
def tH : ObjHdr := ⟨-2, 24, 0, Layout.tagThunk⟩

/-- The thunk the call has claimed: both slots null. -/
def T₀ : Obj := (tH, .sealed .thunk 24 [0, 0])

/-- The thunk with `g` published as its value. -/
def T₁ : Obj := (tH, .sealed .thunk 24 [0x100, 0])

def l : List (Nat × Obj) := [(0x40, box (-1)), (0x100, gb), (0x200, T₀)]

/-- The threads' references: two to `g` (the call's, its caller's frame's),
two to `T` (the call's, another thread's). -/
def hl : List (Nat × Nat) := [(0x100, 2), (0x200, 2)]

/-- The call's references: one to `g`, one to `T`. -/
def mine₀ : Nat → Nat := heldOf [(0x100, 1), (0x200, 1)]

/-- `g` protected, lent to the call (none of its own steps' `Q₀`), and in
the run index. -/
abbrev Q : Nat → Prop := (· = 0x100)

abbrev Q₀ : Nat → Prop := fun _ => False

def V₀ : AllocView := ⟨.ofList l, [], [(0x40, 16), (0x100, 16), (0x200, 24)]⟩

def σ₀ : RunState := ⟨⟨V₀, fun _ => none, heldOf hl, [], [], [], [], [], [], []⟩, mine₀,
    fun _ => False, fun _ => False⟩

theorem mine₀_eq (q : Nat) : mine₀ q = (if q = 0x100 then 1 else 0) + if q = 0x200 then 1 else 0 := by
  by_cases h1 : q = 0x100
  · subst h1; decide
  · by_cases h2 : q = 0x200
    · subst h2; decide
    · simp [mine₀, heldOf, List.lookup, beq_false_of_ne h1, beq_false_of_ne h2, h1, h2]

theorem held₀_eq (q : Nat) : heldOf hl q = (if q = 0x100 then 2 else 0) + if q = 0x200 then 2 else 0 := by
  by_cases h1 : q = 0x100
  · subst h1; decide
  · by_cases h2 : q = 0x200
    · subst h2; decide
    · simp [hl, heldOf, List.lookup, beq_false_of_ne h1, beq_false_of_ne h2, h1, h2]

/-- **The discipline at the start**, at the run index `Q`. -/
theorem disc₀ : DisciplineP Q Q hf σ₀ where
  winNotQ _ _ _ _ h := by simp [σ₀] at h
  inv := ⟨globalCount_of_check (l := l) (hl := hl) (by decide), fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => by
    show mine₀ q + hf q ≤ heldOf hl q
    rw [mine₀_eq, hf_eq, held₀_eq]; split <;> split <;> omega
  committed := RunState.committed_of_nil rfl fun q => by
    show mine₀ q + hf q ≤ heldOf hl q
    rw [mine₀_eq, hf_eq, held₀_eq]; split <;> split <;> omega
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList l
  present a ha := by subst ha; rfl
  notDeleting _ _ h := by cases h
  retained a o ha _ _ := by subst ha; exact .root (by decide)
  owned a o ha ho h := by subst ha; cases ho; exact absurd h (by decide)
  staleSource _ _ h := absurd h (by simp [σ₀])
  deletions := .empty rfl rfl
  tokens := ⟨fun _ h => (by cases h), fun _ h => (by rcases h with h | h <;> cases h)⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  pendingEdge := .of_nil rfl fun _ _ => by simp [σ₀]
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne

theorem hQ₀ : ∀ a, Q₀ a → Q a := fun _ h => h.elim

theorem hM : ∀ a, Q a → ¬ Q₀ a → 0 < hf a := fun a ha _ => by subst ha; decide

/-! ### The call publishes `g` into `T` -/

/-- The publication's transfers: it stores the call's reference to `g`,
and takes nothing out. -/
def c₁ : Nat → Nat := fun y => T₁.2.refs.count y

def p₁ : Nat → Nat := fun y => T₀.2.refs.count y

theorem c₁_eq (y : Nat) : c₁ y = if y = 0x100 then 1 else 0 := by
  by_cases h : y = 0x100
  · subst h; decide
  · simp only [h, ↓reduceIte]
    show List.count y (ObjBody.sealed .thunk 24 [0x100, 0]).refs = 0
    simp [ObjBody.refs, IsScalar, Ne.symm h]

theorem p₁_eq (y : Nat) : p₁ y = 0 := by simp [p₁, T₀, ObjBody.refs]

def V₁ : AllocView := { V₀ with heap := V₀.heap.set 0x200 (tH, T₁.2) }

def σ₁ : RunState := ⟨⟨V₁, fun _ => none, fun q => heldOf hl q + p₁ q - c₁ q, [], [], [], [], [], [],
    []⟩, fun q => mine₀ q + p₁ q - c₁ q, fun _ => False, fun _ => False⟩

/-- What `g` reaches by owning edges: itself and the box. -/
theorem reach_g {x : Nat} (h : OwnedReach V₀.heap [] (fun _ => True) (· = 0x100) x) :
    x = 0x100 ∨ x = 0x40 := by
  induction h with
  | root h => exact .inl h
  | edge _ hy hlt _ ih =>
    rcases ih with rfl | rfl
    · rw [show V₀.heap 0x100 = some gb from rfl] at hy; cases hy
      rw [show gb.2.refs = [0x40] by decide] at hlt
      simp only [List.count_singleton] at hlt
      exact .inr (by split at hlt <;> first | omega | (rename_i h; exact (beq_iff_eq.mp h).symm))
    · rw [show V₀.heap 0x40 = some (box (-1)) from rfl] at hy; cases hy
      rw [show (box (-1)).2.refs = [] by decide] at hlt
      simp at hlt

/-- What the publication stores reaches only shared, unmarked objects. -/
theorem publish : ∀ z x, 0 < c₁ z → OwnedReach σ₀.g.V.heap σ₀.g.L (fun _ => True) (· = z) x →
    ∃ ox, σ₀.g.V.heap x = some ox ∧ isUnshared ox.1.rc = false ∧ ¬ σ₀.g.Marked x := by
  intro z x hz hr
  have e : z = 0x100 := by rw [c₁_eq] at hz; split at hz <;> first | assumption | omega
  subst e
  rcases reach_g hr with rfl | rfl
  · exact ⟨gb, rfl, by decide, GState.not_marked_nil rfl _⟩
  · exact ⟨box (-1), rfl, by decide, GState.not_marked_nil rfl _⟩

/-- **The call publishes `g` into the shared thunk** (`OwnStepM.thunk`):
it writes the claimed thunk's value slot with its reference to `g`. -/
theorem pub : OwnStepM A [] Q₀ Q hf c₁ p₁ σ₀ σ₁ :=
  .thunk (t := 0x200) (o := T₀) (b := T₁.2) rfl (.thunkValue (by decide)) ⟨24, _, rfl⟩
    (by decide) id List.not_mem_nil (fun _ => rfl) (.root (.inl (by decide))) rfl
    (fun _ => rfl) (fun _ => rfl)
    (fun q => by show c₁ q ≤ mine₀ q; rw [c₁_eq, mine₀_eq]; split <;> split <;> omega)
    (fun q => by show c₁ q ≤ heldOf hl q; rw [c₁_eq, held₀_eq]; split <;> split <;> omega)
    rfl rfl publish rfl rfl rfl rfl rfl rfl (fun _ _ => rfl)
    (fun h => nomatch h.2.2.1 0 (by simp [hdrBytes_length])) (.inl rfl) rfl rfl
    (GState.callIdle_nil rfl) rfl

/-- The publication is one of `g`, by a shared thunk's write (`OwnStepPublishes`). -/
theorem hpub : OwnStepPublishes Q₀ hf c₁ σ₀ σ₁ 0x100 :=
  ⟨0x100, 0x200, T₀, T₁.2, by decide,
    { obj := rfl
      write := .thunkValue (by decide)
      kind := .inl ⟨24, _, rfl⟩
      shared := by decide
      notQ := id
      notD := List.not_mem_nil
      noStale := fun _ => rfl
      reach := .root (.inl (by decide))
      heap := rfl
      consumedEq := fun _ => rfl
      publish := publish
      ledger := rfl }, .root rfl⟩

theorem disc₁ : DisciplineP Q Q hf σ₁ := (pub.discipline_mut hQ₀ hM disc₀).2.1

theorem mine₁_eq (q : Nat) : σ₁.mine q = if q = 0x200 then 1 else 0 := by
  show mine₀ q + p₁ q - c₁ q = _
  rw [mine₀_eq, p₁_eq, c₁_eq]; split <;> split <;> omega

theorem held₁_eq (q : Nat) :
    σ₁.g.held q = (if q = 0x100 then 1 else 0) + if q = 0x200 then 2 else 0 := by
  show heldOf hl q + p₁ q - c₁ q = _
  rw [held₀_eq, p₁_eq, c₁_eq]; split <;> split <;> omega

/-! ### Another thread opens a window on `g`, borrowed from `T` -/

/-- The window open: `g`'s slot null, the box's reference parked by the
window, its lender `T`'s value slot. -/
def V₂ : AllocView := { V₁ with heap := V₁.heap.set 0x100 g0 }

def p₂ : Nat → Nat := fun q => if q = 0x40 ∧ ¬ IsScalar 0x40 then 1 else 0

def σ₂ : RunState := ⟨⟨V₂, fun _ => none, fun q => σ₁.g.held q + p₂ q, [], [], [], [], [], [],
    [.refGet 0x100 0x40 false (.slot [0x200])]⟩, σ₁.mine, fun _ => False, fun _ => False⟩

theorem V₂_ne {x : Nat} (e : x ≠ 0x100) : σ₂.g.V.heap x = σ₁.g.V.heap x := by
  show (if x = 0x100 then _ else _) = _
  exact ite_eq_right_iff.mpr fun h => absurd h e

theorem V₂_ne' {x : Nat} (h : σ₂.g.V.heap x ≠ σ₁.g.V.heap x) : x = 0x100 :=
  Classical.byContradiction fun e => h (V₂_ne e)

theorem pendHeld₂_eq (q : Nat) :
    σ₂.g.pendHeld q = (if q = 0x200 then 1 else 0) + if q = 0x40 then 1 else 0 := by
  by_cases e₁ : q = 0x200
  · subst e₁; decide
  · by_cases e₂ : q = 0x40
    · subst e₂; decide
    · simp [σ₂, GState.pendHeld, PendingOp.parked, Lender.parkedAt, e₁, e₂]

theorem winHeld₂_eq (q : Nat) : σ₂.g.winHeld q = if q = 0x40 then 1 else 0 := by
  by_cases e : q = 0x40
  · subst e; decide
  · simp [σ₂, GState.winHeld, PendingOp.winParked, e]

/-- The opening, its lender `T`'s value slot: `T` claimed and published,
no closure in it (`GState.NoClosureLender`). -/
theorem openStep : PendStep A (fun _ => 0) p₂ σ₁.g σ₂.g := by
  refine PendStep.getOpen (x := 0x100) (w := 0x40) (h := gHdr) (size := 16) (l := .slot [0x200])
    rfl (by decide) (by decide) List.not_mem_nil
    ⟨.inl ⟨by simp, by simp [σ₁], fun k y x h1 h2 => ?_, 0x200, rfl, (tH, T₁.2), rfl, by decide⟩,
      fun y hy => ?_, by decide⟩
    (fun _ h => by cases h) (fun _ h => by cases h) (fun _ => rfl) rfl rfl rfl rfl rfl rfl rfl rfl
    rfl (fun _ _ => rfl) (fun h => nomatch h.2.2.1 0 (by simp [hdrBytes_length]))
  · cases k with
    | zero => simp at h2
    | succ k => simp at h1
  · simp only [Lender.nodes, List.mem_singleton] at hy; subst hy
    intro o size v cl ho hb
    rw [show σ₁.g.V.heap 0x200 = some (tH, T₁.2) from rfl] at ho; cases ho; cases hb; rfl

/-- **The opening is another thread's step at the run index** (`OtherStepP`,
its `EnvStepP.pending`, the window on `g` of `Q ∩ P`): it changes `g`
alone, which the other thread reaches through `T`, and produces the
box's reference the window parks. -/
theorem other : OtherStepP A [] Q Q hf (fun _ => 0) p₂ σ₁ σ₂ := by
  refine ⟨.pending openStep (fun _ _ _ _ _ h => h), RunState.notCall_of_nil rfl rfl fun q => ?_,
    fun q => ?_, rfl, fun x hx => ?_,
    fun x o' y hx hy => ?_, fun x o ho hu hne => ?_, fun x o o' y ho ho' hlt _ _ => ?_, rfl, rfl,
    (fun _ h => by rcases h with h | h <;> cases h), fun _ _ _ _ hne => absurd rfl hne,
    fun _ h => absurd h (GState.not_reserved_nil rfl _),
    fun _ h => absurd h (GState.not_reserved_nil rfl _),
    fun _ hw _ => absurd hw (by simp [σ₁, GState.writers]), rfl, .inr openStep,
    fun _ h => absurd h (by simp [σ₁])⟩
  · show 0 + σ₁.mine q + hf q ≤ σ₁.g.held q
    rw [mine₁_eq, hf_eq, held₁_eq]; split <;> split <;> omega
  · rw [GState.markHeld_nil rfl]
    show 0 + σ₁.mine q + hf q + 0 + σ₂.g.pendHeld q + σ₁.g.L.count (.incPending q) ≤
      σ₁.g.held q + min (p₂ q) (σ₂.g.winHeld q - σ₁.g.winHeld q)
    rw [mine₁_eq, hf_eq, held₁_eq, pendHeld₂_eq, winHeld₂_eq]
    by_cases e₁ : q = 0x100
    · subst e₁; decide
    · by_cases e₂ : q = 0x200
      · subst e₂; decide
      · by_cases e₃ : q = 0x40
        · subst e₃; decide
        · simp [σ₁, p₂, e₁, e₂, e₃]
  · have hx' : x = 0x100 ∨ x = 0x40 := by
      rcases hx with hx | hx
      · exact .inl (V₂_ne' (hx.heap_of_rd rfl))
      · by_cases e : x = 0x40
        · exact .inr e
        · simp [p₂, e] at hx
    rcases hx' with rfl | rfl
    · exact .inr (.inl (.edge (y := 0x200) (.root (.inl (by decide))) rfl (by decide) trivial))
    · exact .inr (.inl (.edge (y := 0x100)
        (.edge (y := 0x200) (.root (.inl (by decide))) rfl (by decide) trivial) rfl (by decide)
        trivial))
  · by_cases e : x = 0x100
    · subst e; cases hx; simp [g0, ObjBody.refs] at hy
    · rw [V₂_ne e] at hx; rw [hx] at hy
      exact absurd hy (Nat.lt_irrefl _)
  · obtain rfl : x = 0x100 := V₂_ne' (hne.heap_of_rd rfl)
    cases ho; exact absurd hu (by decide)
  · by_cases e : x = 0x100
    · subst e; cases ho'; simp [g0, ObjBody.refs] at hlt
    · rw [V₂_ne e, ho] at ho'; cases ho'
      exact absurd hlt (Nat.lt_irrefl _)

/-- **At `P = ⊥` the opening is no other thread's step**: the frame would
keep `g`'s body. -/
theorem not_other : ¬ OtherStep A [] Q hf (fun _ => 0) p₂ σ₁ σ₂ := fun h => by
  have d : Discipline Q hf σ₁ := { disc₁ with winNotQ := fun _ _ _ _ h => by simp [σ₁] at h }
  have := ((h.frame d).1 0x100 gb g0 rfl rfl rfl).1
  exact absurd (congrArg Prod.snd this) (by decide)

/-- **`g` is lent until the call publishes it, then shared**
(`TRun.lentUntilPublished`, cut at the publication, no other thread's
step before it): a `LentRun` up to it, `g` shared there, the
publication a `LentStep` of it, and a `SharedRun` of a lent object from
it to the window, which no `LentRun` relates. -/
example : LentRun (hf 0x100) gb gb ∧ LentStep (hf 0x100) gb gb ∧ isUnshared gb.1.rc = false ∧
    SharedRun true (hf 0x100) gb g0 ∧ ¬ LentRun (hf 0x100) gb g0 := by
  obtain ⟨o, om, op, ou, ho, hom, hop, hou, hr, hst, hsh, hsr⟩ :=
    TRun.lentUntilPublished (st := ⟨true, c₁, p₁, σ₁⟩) (.done σ₀) pub hpub
      (.env other (.done σ₂)) disc₀ hQ₀ hM rfl id rfl
  rw [show σ₀.g.V.heap 0x100 = some gb from rfl] at ho; cases ho
  rw [show σ₀.g.V.heap 0x100 = some gb from rfl] at hom; cases hom
  rw [show σ₁.g.V.heap 0x100 = some gb from rfl] at hop; cases hop
  rw [show σ₂.g.V.heap 0x100 = some g0 from rfl] at hou; cases hou
  exact ⟨hr, hst, hsh, hsr, not_lentRun _⟩

end Published

end LeanObjectModelTests.LentPublished
