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

- `LentRef'`: what a lent shared ref keeps along `LentStep`s, and
  `LentRef`, with its word not null, along those to a non-null word; the
  call's own take of `g`'s word (`lentStep_take`, `lentRun_take`) is a
  `LentStep` to `g0`, the same body as a get window's null slot, so no
  body test excludes the window's null from a `LentRun`;
- `Window`, `EnvStepP.lean`'s `NonVacuousWindow`: another thread, holding
  `g`, opens a window on it; `GRun.callMutP` relates `g` by a `SharedRun`
  of a lent object, a `LentRun` (`SharedRun.lentRun`). The opening keeps no body of
  `g`, which `TRun.lentUntilPublished` asks of the steps before the
  publication: publication alone does not exclude such a write;
- `Published`: the call holds `g` and a shared thunk `T` (`0x200`) it
  has claimed, which another thread also holds; the call publishes `g`
  into `T` (`OwnStepM.thunk`, `OwnStepPublishes`), and the other thread,
  borrowing `g` from `T`'s value (`Lender.slot [T]`), opens a window on
  it, a `SharedWrite` (`OtherStepP` at `P`, no `OtherStep` at `P = ⊥`).
  `TRun.lentUntilPublished` splits `g`'s run at the publication: a
  `LentRun` to it, a `SharedRun` of a lent object from it, a `LentRun`
  too;
- `Counted`: the call increments `g` (`lean_inc`, its own step) and then
  publishes it; `TRun.lentUntilPublished_trace` cuts at a state other
  than the entry's, `g`'s count changed and its body kept;
- `SharedProtected`: another thread's `Ref.set` of a ref the call's own
  steps protect (`Q₀ ∩ P`): `GRun.callMutP`'s `SharedRun false`, a body
  change no `Rely` step makes, the non-vacuity of the `SharedRun` beside
  `Rely` (a lent object's is a `LentRun`).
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

/-- A shared ref at a count above `LEAN_RC_STUCK_ST`, of size 16, its word
any (`LentRef` but for its word's not being null). -/
def LentRef' (o : Obj) : Prop :=
  Layout.rcStuckSt < o.1.rc ∧ o.1.rc < 0 ∧ ∃ v, o.2 = .sealed .ref 16 [v]

theorem LentRef.toLentRef' {o : Obj} (h : LentRef o) : LentRef' o :=
  let ⟨h1, h2, v, hb, _⟩ := h; ⟨h1, h2, v, hb⟩

/-- A `LentStep` keeps `LentRef'`: the count moves as `RelyCount` allows
(the single-threaded branches excluded), an update asks a ref at a
positive count (`Obj.UpdateGuard`), a slot write of a ref keeps its
shape and size (`SlotWriteKind`; its new word may be null, a take), and a
lent mark an unshared object. -/
theorem LentRef'.step {held : Nat} {o o' : Obj} (hj : LentRef' o) (h : LentStep held o o') :
    LentRef' o' := by
  obtain ⟨h1, h2, v, hb⟩ := hj
  rcases h with (⟨e2, -, -, -, hc⟩ | ⟨hg, -, -⟩ | ⟨e, -, hk, -⟩) | ⟨hu, -, -⟩
  · have hrc : Layout.rcStuckSt < o'.1.rc ∧ o'.1.rc < 0 := by
      rcases hc with ⟨hp, -⟩ | hc
      · omega
      · unfold RelyCount at hc
        split at hc
        · exact ⟨hc.1, hc.2.1⟩
        · rename_i hn; exact absurd ⟨h1, h2⟩ hn
    exact ⟨hrc.1, hrc.2, v, by rw [e2, hb]⟩
  · unfold Obj.UpdateGuard at hg; rw [hb] at hg; simp only at hg; omega
  · rcases hk with ⟨size, w, hw⟩ | ⟨size, v₁, v', hb1, hb2, -⟩
    · rw [hb] at hw; cases hw
    · rw [hb] at hb1; cases hb1
      rw [e]; exact ⟨h1, h2, v', hb2⟩
  · simp only [isUnshared, Bool.or_eq_true, decide_eq_true_eq] at hu; omega

theorem LentRef'.run {held : Nat} {o o' : Obj} (h : LentRun held o o') (hj : LentRef' o) :
    LentRef' o' := by
  induction h with
  | refl => exact hj
  | step hs _ ih => exact ih (hj.step hs)

/-- A `LentStep` to a ref whose word is not null keeps `LentRef`
(`LentRef'.step`). Before OWN-TAKEPUT `InPlaceStep`'s slot write of a
ref asked both words not null, so this held of every `LentStep`; a take
is a slot write too now (`LentRef.step_take`). -/
theorem LentRef.step {held : Nat} {o o' : Obj} (hj : LentRef o) (h : LentStep held o o')
    (hnz : ∀ v', o'.2 = .sealed .ref 16 [v'] → v' ≠ 0) : LentRef o' :=
  let ⟨h1, h2, v', hb'⟩ := hj.toLentRef'.step h; ⟨h1, h2, v', hb', hnz v' hb'⟩

/-- A `LentRun` to a ref whose word is not null keeps `LentRef`
(`LentRef'.run`); its words between may be null (a take, then a put). -/
theorem LentRef.run {held : Nat} {o o' : Obj} (h : LentRun held o o') (hj : LentRef o)
    (hnz : ∀ v', o'.2 = .sealed .ref 16 [v'] → v' ≠ 0) : LentRef o' :=
  let ⟨h1, h2, v', hb'⟩ := hj.toLentRef'.run h; ⟨h1, h2, v', hb', hnz v' hb'⟩

theorem gb_lentRef : LentRef gb := ⟨by decide, by decide, 0x40, rfl, by decide⟩

/-- **The call's own take of `g`'s word is a `LentStep`**: from `gb`, the
ref holding the box, to `g0`, its slot null, `InPlaceStep`'s slot write
(`SlotWriteKind`'s words not both null, `RefSwapWords`; `g` on the
atomic path, `SlotWriteGuard`). Taking from a borrowed ref is legal Lean
(`lean_st_ref_take`), so a lent ref's word may be null after a lent step;
the same body as a get window's null slot, which no body test can tell
from it. -/
theorem lentStep_take (held : Nat) : LentStep held gb g0 :=
  .inl (.inr (.inr ⟨rfl, .ref, .inr ⟨16, 0x40, 0, rfl, rfl, .inl (by decide)⟩,
    ⟨fun _ => by decide, fun ⟨_, _, h⟩ => nomatch h⟩⟩))

theorem lentRun_take (held : Nat) : LentRun held gb g0 :=
  .step (o₁ := g0) (lentStep_take held) (.refl _)

theorem g0_not_lentRef : ¬ LentRef g0 := fun ⟨_, _, v, hv, hn⟩ => by
  cases hv; exact hn rfl

/-- `LentRef.step` without its premise on the new word is false: the take
(`lentStep_take`). -/
theorem LentRef.step_take :
    ¬ ∀ (held : Nat) (o o' : Obj), LentRef o → LentStep held o o' → LentRef o' := fun h =>
  g0_not_lentRef (h 0 gb g0 gb_lentRef (lentStep_take 0))

/-- `LentRef.run` without its premise on the last word is false. -/
theorem LentRef.run_take :
    ¬ ∀ (held : Nat) (o o' : Obj), LentRun held o o' → LentRef o → LentRef o' := fun h =>
  g0_not_lentRef (h 0 gb g0 (lentRun_take 0) gb_lentRef)

/-- No `LentRun` from a `LentRef` to a null slot, the claim before
OWN-TAKEPUT, is false: the take (`lentRun_take`). -/
theorem not_lentRun_of_take :
    ¬ ∀ (held : Nat) (o o' : Obj), LentRef o → o'.2 = .sealed .ref 16 [0] → ¬ LentRun held o o' :=
  fun h => h 0 gb g0 gb_lentRef rfl (lentRun_take 0)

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

/-- **The opening relates `g` by a `SharedRun`, which is a `LentRun`**:
its change of `g` is a `SharedWrite` (`OtherStepP.frame`), and so an
`InPlaceStep` (`SharedWrite.inPlaceStep`), the call's own take's write
(`lentStep_take`); across the run `GRun.callMutP` relates `g` by a
`SharedRun` of a lent object, a `LentRun` (`SharedRun.lentRun`). Before
OWN-TAKEPUT a `SharedRun` of a lent object differed from a `LentRun` only
in a null exchange, which this example showed; OWN-TAKEPUT admits it of
the call (`lean_st_ref_take` of a borrowed ref is legal Lean). -/
example : SharedWrite gb g0 ∧ InPlaceStep (hf 0x100) gb g0 ∧
    ∃ o o', σD.g.V.heap 0x100 = some o ∧ τD.g.V.heap 0x100 = some o' ∧
      SharedRun true (hf 0x100) o o' ∧ LentRun (hf 0x100) o o' := by
  have hsw : SharedWrite gb g0 :=
    (((otherDP.frame discDP).1 0x100 gb g0 (.inl rfl) rfl rfl).resolve_left
      fun ⟨e, _⟩ => absurd (congrArg Prod.snd e) (by decide)).2
  obtain ⟨-, -, -, -, -, -, h7, -⟩ := run.callMutP discDP hQ₀ hM
  obtain ⟨o, o', ho, ho', hr⟩ := h7 0x100 (.inl rfl) (by decide) rfl
  rw [show σD.g.V.heap 0x100 = some gb from rfl] at ho; cases ho
  rw [show τD.g.V.heap 0x100 = some g0 from rfl] at ho'; cases ho'
  exact ⟨hsw, SharedWrite.inPlaceStep hsw, gb, g0, rfl, rfl, hr, SharedRun.lentRun hr⟩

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
    fun _ => False, fun _ => False, none⟩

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
  noCallLoan _ h := by cases h <;> first | rfl | (rename_i h'; cases h')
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
    []⟩, fun q => mine₀ q + p₁ q - c₁ q, fun _ => False, fun _ => False, none⟩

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
      guard := ⟨(fun ⟨_, _, h⟩ => nomatch h), fun _ => by decide⟩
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
    [.refGet 0x100 0x40 .open (.slot [0x200])]⟩, σ₁.mine, fun _ => False, fun _ => False, none⟩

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
      fun y hy => ?_, by decide, fun y hy => ?_⟩
    (fun _ h => by cases h) (fun _ h => by cases h) (fun _ => rfl) rfl rfl rfl rfl rfl rfl rfl rfl
    rfl (fun _ _ => rfl) (fun h => nomatch h.2.2.1 0 (by simp [hdrBytes_length]))
  · cases k with
    | zero => simp at h2
    | succ k => simp at h1
  · simp only [Lender.nodes, List.mem_singleton] at hy; subst hy
    intro o size v cl ho hb
    rw [show σ₁.g.V.heap 0x200 = some (tH, T₁.2) from rfl] at ho; cases ho; cases hb; rfl
  · simp only [Lender.nodes, List.mem_singleton] at hy; subst hy
    intro o size w ho hb
    rw [show σ₁.g.V.heap 0x200 = some (tH, T₁.2) from rfl] at ho; cases ho; cases hb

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
    fun _ hw _ => absurd hw (by simp [σ₁, GState.writers]), rfl, .inr (.inl openStep),
    fun _ h => absurd h (by simp [σ₁]), fun op hl => by cases op with | refGet x y b l => (cases l <;> simp [PendingOp.callLent] at hl; simp [σ₁, σ₂]) | _ => simp [PendingOp.callLent] at hl⟩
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

/-! ### The split, along a traced run with a step before the publication -/

/-- Another thread's step that changes nothing (`EnvStepP.assumed` of no
object), before the publication. -/
theorem stutter : OtherStepP A [] Q Q hf (fun _ => 0) (fun _ => 0) σ₀ σ₀ := by
  refine ⟨.assumed (own := fun _ => 0) (fun _ => Nat.zero_le _) (fun _ h => absurd rfl h)
      (funext fun _ => by simp) (fun _ => Nat.zero_le _) id rfl rfl rfl
      (fun _ _ h h' => by rw [h] at h'; cases h') (fun _ o h => ⟨o, h⟩) rfl rfl
      (fun _ _ _ h h' => by rw [h] at h'; cases h'; rfl) (fun _ _ h h' => by rw [h] at h'; cases h')
      (fun _ _ h => h) (fun _ _ _ _ _ => rfl) rfl rfl rfl rfl,
    RunState.notCall_of_nil rfl rfl fun q => ?_, RunState.notPending_of_nil rfl rfl fun q => ?_, rfl,
    fun x hx => ?_, fun x o' y hx hy => ?_, fun x o _ _ hne => absurd rfl (hne.heap_of_rd rfl),
    fun x o o' y ho ho' hlt _ _ => ?_, rfl, rfl,
    (fun _ h => by rcases h with h | h <;> cases h), fun _ _ _ _ hne => absurd rfl hne,
    fun _ h => absurd h (GState.not_reserved_nil rfl _),
    fun _ h => absurd h (GState.not_reserved_nil rfl _),
    fun _ hw _ => absurd hw (by simp [σ₀, GState.writers]), rfl, .inl rfl,
    GState.PendKept.of_nil rfl, fun _ _ => rfl⟩
  · show 0 + mine₀ q + hf q ≤ heldOf hl q
    rw [mine₀_eq, hf_eq, held₀_eq]; split <;> split <;> omega
  · show 0 + mine₀ q + hf q ≤ heldOf hl q
    rw [mine₀_eq, hf_eq, held₀_eq]; split <;> split <;> omega
  · rcases hx with hx | hx
    · exact absurd rfl (hx.heap_of_rd rfl)
    · exact absurd hx (Nat.lt_irrefl 0)
  · rw [hx] at hy; exact absurd hy (Nat.lt_irrefl _)
  · rw [ho] at ho'; cases ho'; exact absurd hlt (Nat.lt_irrefl _)

/-- The other threads reach only `T`, which another thread holds: `g` is
the call's and its caller's. -/
theorem accessible₀ {x : Nat} (h : Accessible hf σ₀ x) : x = 0x200 := by
  induction h with
  | root h =>
    rename_i r
    rcases h with h | ⟨⟨o, ho, h0⟩, -⟩
    · have h' : mine₀ r + hf r < heldOf hl r := h
      rw [mine₀_eq, hf_eq, held₀_eq] at h'
      by_cases e₁ : r = 0x100
      · subst e₁; exact absurd h' (by decide)
      · by_cases e₂ : r = 0x200
        · exact e₂
        · simp [e₁, e₂] at h'
    · have hm := mem_of_lookup (l := l) ho
      simp only [l, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact absurd h0 (by decide)
  | edge _ hy hlt _ ih =>
    subst ih
    rw [show σ₀.g.V.heap 0x200 = some T₀ from rfl] at hy; cases hy
    rw [show T₀.2.refs = [] by decide] at hlt; simp at hlt

theorem unreached₀ : ¬ Accessible hf σ₀ 0x100 ∧ ¬ DelAccess σ₀ 0x100 :=
  ⟨fun h => absurd (accessible₀ h) (by decide), fun h => by
    have key : ∀ x, DelAccess σ₀ x → False := fun x h => by
      induction h with
      | root h => cases h
      | edge _ _ _ _ ih => exact ih
    exact key _ h⟩

/-- **`g` is lent until the call publishes it, then shared**
(`TRun.lentUntilPublished_unreached`, the cut after another thread's
step, at which the other threads reach no `g`): a `LentRun` up to the
publication, `g` shared there, the publication a `LentStep` of it, and a
`SharedRun` of a lent object from it to the window, a `LentRun`
(`SharedRun.lentRun`). -/
example : LentRun (hf 0x100) gb gb ∧ LentStep (hf 0x100) gb gb ∧ isUnshared gb.1.rc = false ∧
    SharedRun true (hf 0x100) gb g0 ∧ LentRun (hf 0x100) gb g0 := by
  obtain ⟨o, om, op, ou, ho, hom, hop, hou, hr, hst, hsh, hsr⟩ :=
    TRun.lentUntilPublished_unreached (st := ⟨true, c₁, p₁, σ₁⟩)
      (.env ⟨stutter, unreached₀⟩ (.done σ₀)) pub hpub (.env other (.done σ₂)) disc₀ hQ₀ hM rfl id rfl
  rw [show σ₀.g.V.heap 0x100 = some gb from rfl] at ho; cases ho
  rw [show σ₀.g.V.heap 0x100 = some gb from rfl] at hom; cases hom
  rw [show σ₁.g.V.heap 0x100 = some gb from rfl] at hop; cases hop
  rw [show σ₂.g.V.heap 0x100 = some g0 from rfl] at hou; cases hou
  exact ⟨hr, hst, hsh, hsr, SharedRun.lentRun hsr⟩

/-- The whole run as a traced run, `[stutter, publication, opening]`. -/
theorem trun : TRun (OwnStepM A [] Q₀ Q hf) (OtherStepP A [] Q Q hf)
    ([⟨false, fun _ => 0, fun _ => 0, σ₀⟩] ++ ⟨true, c₁, p₁, σ₁⟩ :: [⟨false, fun _ => 0, p₂, σ₂⟩])
    (fun q => c₁ q + 0) (fun q => p₁ q + 0) σ₀ σ₂ :=
  .env stutter (.own pub (.env other (.done σ₂)))

/-- The same split from the traced run, at the position of the
publication (`TRun.lentUntilPublished_trace`): the state at the cut is
the prefix's last, `g` related by a `LentRun` up to it, the publication
a `LentStep` of it, a `SharedRun` from it to the window. -/
example : ((σ₀ :: [σ₀]).getLast (List.cons_ne_nil _ _)).g.V.heap 0x100 = some gb ∧
    LentRun (hf 0x100) gb gb ∧ LentStep (hf 0x100) gb gb ∧ isUnshared gb.1.rc = false ∧
    SharedRun true (hf 0x100) gb g0 ∧ LentRun (hf 0x100) gb g0 := by
  obtain ⟨o, om, op, ou, ho, hom, hop, hou, hr, hst, hsh, hsr⟩ :=
    TRun.lentUntilPublished_trace trun rfl hpub
      (fun i hi _ o o' ho ho' => by
        obtain rfl : i = 0 := by simpa using hi
        obtain rfl := Option.some.inj (ho.symm.trans ho'); rfl)
      disc₀ hQ₀ hM rfl id rfl
  rw [show σ₀.g.V.heap 0x100 = some gb from rfl] at ho; cases ho
  have hom' := hom
  rw [show ((σ₀ :: ([⟨false, fun _ => 0, fun _ => 0, σ₀⟩] : List RunStep).map RunStep.post).getLast
      (List.cons_ne_nil _ _)).g.V.heap 0x100 = some gb from rfl] at hom; cases hom
  rw [show σ₁.g.V.heap 0x100 = some gb from rfl] at hop; cases hop
  rw [show σ₂.g.V.heap 0x100 = some g0 from rfl] at hou; cases hou
  exact ⟨hom', hr, hst, hsh, hsr, SharedRun.lentRun hsr⟩

end Published

/-! ## A window opened before a publication of the same ref

The premise of `TRun.lentUntilPublished` on the steps before the cut, on
a run that publishes the lent ref: the call, the caller's frame and
another thread each hold `g` (`0x100`, count 3), the call and the other
thread the claimed thunk `T`. The other thread opens a window on `g`
(`Lender.parked g`), then the call publishes `g` into `T`
(`OwnStepPublishes`: its write of `T`'s value consumes its reference to
`g`, which reaches no object with its slot null). The cut at the
publication is one of the call's own steps, its prefix the opening, which
keeps no body of `g`, while `GRun.callMutP` relates it by a `SharedRun`
of a lent object. -/

namespace WindowFirst

open Published (tH T₀ T₁ c₁ p₁ c₁_eq p₁_eq hQ₀ hM)

abbrev Q : Nat → Prop := Published.Q

abbrev Q₀ : Nat → Prop := Published.Q₀

def gH : ObjHdr := ⟨-3, 16, 0, Layout.tagRef⟩

def ga : Obj := (gH, .sealed .ref 16 [0x40])

def ga0 : Obj := (gH, .sealed .ref 16 [0])

def l : List (Nat × Obj) := [(0x40, box (-1)), (0x100, ga), (0x200, T₀)]

/-- The threads' references: three to `g` (the call's, its caller's frame's,
another thread's), two to `T` (the call's, the other thread's). -/
def hl : List (Nat × Nat) := [(0x100, 3), (0x200, 2)]

def V₀ : AllocView := ⟨.ofList l, [], [(0x40, 16), (0x100, 16), (0x200, 24)]⟩

def σ₀ : RunState := ⟨⟨V₀, fun _ => none, heldOf hl, [], [], [], [], [], [], []⟩, Published.mine₀,
    fun _ => False, fun _ => False, none⟩

theorem held₀_eq (q : Nat) : heldOf hl q = (if q = 0x100 then 3 else 0) + if q = 0x200 then 2 else 0 := by
  by_cases h1 : q = 0x100
  · subst h1; decide
  · by_cases h2 : q = 0x200
    · subst h2; decide
    · simp [hl, heldOf, List.lookup, beq_false_of_ne h1, beq_false_of_ne h2, h1, h2]

theorem disc₀ : DisciplineP Q Q hf σ₀ where
  noCallLoan _ h := by cases h <;> first | rfl | (rename_i h'; cases h')
  winNotQ _ _ _ _ h := by simp [σ₀] at h
  inv := ⟨globalCount_of_check (l := l) (hl := hl) (by decide), fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => by
    show Published.mine₀ q + hf q ≤ heldOf hl q
    rw [Published.mine₀_eq, hf_eq, held₀_eq]; split <;> split <;> omega
  committed := RunState.committed_of_nil rfl fun q => by
    show Published.mine₀ q + hf q ≤ heldOf hl q
    rw [Published.mine₀_eq, hf_eq, held₀_eq]; split <;> split <;> omega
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

/-! ### The other thread opens a window on `g`, holding it -/

def p₁' : Nat → Nat := fun q => if q = 0x40 ∧ ¬ IsScalar 0x40 then 1 else 0

def V₁ : AllocView := { V₀ with heap := V₀.heap.set 0x100 ga0 }

def σ₁ : RunState := ⟨⟨V₁, fun _ => none, fun q => heldOf hl q + p₁' q, [], [], [], [], [], [],
    [.refGet 0x100 0x40 .open (.parked 0x100)]⟩, Published.mine₀,
        fun _ => False, fun _ => False, none⟩

theorem V₁_ne {x : Nat} (e : x ≠ 0x100) : σ₁.g.V.heap x = σ₀.g.V.heap x := by
  show (if x = 0x100 then _ else _) = _
  exact ite_eq_right_iff.mpr fun h => absurd h e

theorem V₁_ne' {x : Nat} (h : σ₁.g.V.heap x ≠ σ₀.g.V.heap x) : x = 0x100 :=
  Classical.byContradiction fun e => h (V₁_ne e)

theorem pendHeld₁_eq (q : Nat) :
    σ₁.g.pendHeld q = (if q = 0x100 then 1 else 0) + if q = 0x40 then 1 else 0 := by
  by_cases e₁ : q = 0x100
  · subst e₁; decide
  · by_cases e₂ : q = 0x40
    · subst e₂; decide
    · simp [σ₁, GState.pendHeld, PendingOp.parked, Lender.parkedAt, e₁, e₂]

theorem winHeld₁_eq (q : Nat) : σ₁.g.winHeld q = if q = 0x40 then 1 else 0 := by
  by_cases e : q = 0x40
  · subst e; decide
  · simp [σ₁, GState.winHeld, PendingOp.winParked, e]

theorem openStep : PendStep A (fun _ => 0) p₁' σ₀.g σ₁.g :=
  PendStep.getOpen (x := 0x100) (w := 0x40) (h := gH) (size := 16) (l := .parked 0x100)
    rfl (by decide) (by decide) List.not_mem_nil ⟨.inl rfl, (fun _ h => by cases h), List.not_mem_nil, fun _ h => by cases h⟩
    (fun _ h => by cases h) (fun _ h => by cases h) (fun _ => rfl) rfl rfl rfl rfl rfl rfl rfl rfl
    rfl (fun _ _ => rfl) (fun h => nomatch h.2.2.1 0 (by simp [hdrBytes_length]))

theorem other : OtherStepP A [] Q Q hf (fun _ => 0) p₁' σ₀ σ₁ := by
  refine ⟨.pending openStep (fun _ _ _ _ _ h => h), RunState.notCall_of_nil rfl rfl fun q => ?_,
    fun q => ?_, rfl, fun x hx => ?_,
    fun x o' y hx hy => ?_, fun x o ho hu hne => ?_, fun x o o' y ho ho' hlt _ _ => ?_, rfl, rfl,
    (fun _ h => by rcases h with h | h <;> cases h), fun _ _ _ _ hne => absurd rfl hne,
    fun _ h => absurd h (GState.not_reserved_nil rfl _),
    fun _ h => absurd h (GState.not_reserved_nil rfl _),
    fun _ hw _ => absurd hw (by simp [σ₀, GState.writers]), rfl, .inr (.inl openStep),
    fun _ h => absurd h (by simp [σ₀]), fun op hl => by cases op with | refGet x y b l => (cases l <;> simp [PendingOp.callLent] at hl; simp [σ₀, σ₁]) | _ => simp [PendingOp.callLent] at hl⟩
  · show 0 + Published.mine₀ q + hf q ≤ heldOf hl q
    rw [Published.mine₀_eq, hf_eq, held₀_eq]; split <;> split <;> omega
  · rw [GState.markHeld_nil rfl]
    show 0 + Published.mine₀ q + hf q + 0 + σ₁.g.pendHeld q + σ₀.g.L.count (.incPending q) ≤
      heldOf hl q + min (p₁' q) (σ₁.g.winHeld q - σ₀.g.winHeld q)
    rw [Published.mine₀_eq, hf_eq, held₀_eq, pendHeld₁_eq, winHeld₁_eq]
    by_cases e₁ : q = 0x100
    · subst e₁; decide
    · by_cases e₂ : q = 0x200
      · subst e₂; decide
      · by_cases e₃ : q = 0x40
        · subst e₃; decide
        · simp [σ₀, p₁', e₁, e₂, e₃]
  · have hx' : x = 0x100 ∨ x = 0x40 := by
      rcases hx with hx | hx
      · exact .inl (V₁_ne' (hx.heap_of_rd rfl))
      · by_cases e : x = 0x40
        · exact .inr e
        · simp [p₁', e] at hx
    rcases hx' with rfl | rfl
    · exact .inr (.inl (.root (.inl (by decide))))
    · exact .inr (.inl (.edge (y := 0x100) (.root (.inl (by decide))) rfl (by decide) trivial))
  · by_cases e : x = 0x100
    · subst e; cases hx; simp [ga0, ObjBody.refs] at hy
    · rw [V₁_ne e] at hx; rw [hx] at hy
      exact absurd hy (Nat.lt_irrefl _)
  · obtain rfl : x = 0x100 := V₁_ne' (hne.heap_of_rd rfl)
    cases ho; exact absurd hu (by decide)
  · by_cases e : x = 0x100
    · subst e; cases ho'; simp [ga0, ObjBody.refs] at hlt
    · rw [V₁_ne e, ho] at ho'; cases ho'
      exact absurd hlt (Nat.lt_irrefl _)

/-! ### Then the call publishes `g` into `T` -/

def V₂ : AllocView := { V₁ with heap := V₁.heap.set 0x200 (tH, T₁.2) }

def σ₂ : RunState := ⟨⟨V₂, fun _ => none, fun q => σ₁.g.held q + p₁ q - c₁ q, [], [], [], [], [], [],
    σ₁.g.pend⟩, fun q => σ₁.mine q + p₁ q - c₁ q, fun _ => False, fun _ => False, none⟩

/-- What `g`, its slot null, reaches by owning edges: itself. -/
theorem reach_g {x : Nat} (h : OwnedReach σ₁.g.V.heap σ₁.g.L (fun _ => True) (· = 0x100) x) :
    x = 0x100 := by
  induction h with
  | root h => exact h
  | edge _ hy hlt _ ih =>
    subst ih
    rw [show σ₁.g.V.heap 0x100 = some ga0 from rfl] at hy; cases hy
    rw [show ga0.2.refs = [] by decide] at hlt; simp at hlt

theorem publish : ∀ z x, 0 < c₁ z → OwnedReach σ₁.g.V.heap σ₁.g.L (fun _ => True) (· = z) x →
    ∃ ox, σ₁.g.V.heap x = some ox ∧ isUnshared ox.1.rc = false ∧ ¬ σ₁.g.Marked x := by
  intro z x hz hr
  have e : z = 0x100 := by rw [c₁_eq] at hz; split at hz <;> first | assumption | omega
  subst e
  obtain rfl := reach_g hr
  exact ⟨ga0, rfl, by decide, GState.not_marked_nil rfl _⟩

theorem pub : OwnStepM A [] Q₀ Q hf c₁ p₁ σ₁ σ₂ :=
  .thunk (t := 0x200) (o := T₀) (b := T₁.2) rfl (.thunkValue (by decide)) ⟨24, _, rfl⟩
    (by decide) id List.not_mem_nil (fun _ => rfl) (.root (.inl (by decide))) rfl
    (fun _ => rfl) (fun _ => rfl)
    (fun q => by show c₁ q ≤ Published.mine₀ q; rw [c₁_eq, Published.mine₀_eq]; split <;> split <;> omega)
    (fun q => by
      show c₁ q ≤ heldOf hl q + p₁' q; rw [c₁_eq, held₀_eq]; split <;> split <;> omega)
    rfl rfl publish rfl rfl rfl rfl rfl rfl (fun _ _ => rfl)
    (fun h => nomatch h.2.2.1 0 (by simp [hdrBytes_length])) (.inl rfl) rfl rfl
    (GState.callIdle_nil rfl) rfl

theorem hpub : OwnStepPublishes Q₀ hf c₁ σ₁ σ₂ 0x100 :=
  ⟨0x100, 0x200, T₀, T₁.2, by decide,
    { obj := rfl
      write := .thunkValue (by decide)
      kind := .inl ⟨24, _, rfl⟩
      guard := ⟨(fun ⟨_, _, h⟩ => nomatch h), fun _ => by decide⟩
      notQ := id
      notD := List.not_mem_nil
      noStale := fun _ => rfl
      reach := .root (.inl (by decide))
      heap := rfl
      consumedEq := fun _ => rfl
      publish := publish
      ledger := rfl }, .root rfl⟩

/-- **A window before the publication**: on the run `[opening,
publication]`, the cut at the publication is one of the call's own steps
publishing `g`; its prefix, the opening, keeps no body of `g`; across the
whole run `GRun.callMutP`
relates `g` by a `SharedRun` of a lent object. -/
example : TRun (OwnStepM A [] Q₀ Q hf) (OtherStepP A [] Q Q hf)
      ([⟨false, fun _ => 0, p₁', σ₁⟩] ++ ⟨true, c₁, p₁, σ₂⟩ :: []) (fun q => c₁ q + 0)
      (fun q => p₁ q + 0) σ₀ σ₂ ∧
    OwnStepPublishes Q₀ hf c₁ σ₁ σ₂ 0x100 ∧
    σ₀.g.V.heap 0x100 = some ga ∧ σ₁.g.V.heap 0x100 = some ga0 ∧ ga0.2 ≠ ga.2 ∧
    ∃ o', σ₂.g.V.heap 0x100 = some o' ∧ SharedRun true (hf 0x100) ga o' ∧
      LentRun (hf 0x100) ga o' := by
  have hrun : TRun (OwnStepM A [] Q₀ Q hf) (OtherStepP A [] Q Q hf)
      ([⟨false, fun _ => 0, p₁', σ₁⟩] ++ ⟨true, c₁, p₁, σ₂⟩ :: []) (fun q => c₁ q + 0)
      (fun q => p₁ q + 0) σ₀ σ₂ :=
    .env other (.own pub (.done σ₂))
  obtain ⟨-, -, -, -, -, -, h7, -⟩ := hrun.grun.callMutP disc₀ hQ₀ hM
  obtain ⟨o, o', ho, ho', hr⟩ := h7 0x100 rfl id rfl
  rw [show σ₀.g.V.heap 0x100 = some ga from rfl] at ho; cases ho
  exact ⟨hrun, hpub, rfl, rfl, by decide, o', ho', hr, SharedRun.lentRun hr⟩

/-- The trace devices of `TRun.lentUntilPublished_trace` at a cut state
distinct from the entry: `TRun.cut` at the publication returns the own
step from the opening's post `σ₁` (`g`'s slot null), not from `σ₀`, and
`TRun.restrictEnv` pairs the opening with its own pre- and post-states. -/
example : OwnStepM A [] Q₀ Q hf c₁ p₁ σ₁ σ₂ ∧ σ₁.g.V.heap 0x100 ≠ σ₀.g.V.heap 0x100 ∧
    TRun (OwnStepM A [] Q₀ Q hf)
      (fun c p v v' => OtherStepP A [] Q Q hf c p v v' ∧ v = σ₀ ∧ v' = σ₁)
      ([⟨false, fun _ => 0, p₁', σ₁⟩] ++ ⟨true, c₁, p₁, σ₂⟩ :: []) (fun q => c₁ q + 0)
      (fun q => p₁ q + 0) σ₀ σ₂ := by
  have hrun : TRun (OwnStepM A [] Q₀ Q hf) (OtherStepP A [] Q Q hf)
      ([⟨false, fun _ => 0, p₁', σ₁⟩] ++ ⟨true, c₁, p₁, σ₂⟩ :: []) (fun q => c₁ q + 0)
      (fun q => p₁ q + 0) σ₀ σ₂ :=
    .env other (.own pub (.done σ₂))
  obtain ⟨-, -, -, -, -, hst, -⟩ := hrun.cut rfl
  refine ⟨hst, by decide, hrun.restrictEnv fun i hi ho => ?_⟩
  match i, hi, ho with
  | 0, _, _ => exact ⟨rfl, rfl⟩
  | 1, _, ho => exact Bool.noConfusion ho

end WindowFirst

/-! ## A publication after the call's own increment of the ref

`TRun.lentUntilPublished_trace` at a cut state that differs from the
entry: the call first increments `g`'s count (`lean_inc`, its own
primitive step), so at the publication `g` is `ga`, `gb` with one more
reference and its body kept; the cut returns that object, not the
entry's. -/

namespace Counted

open Published (tH T₀ T₁ hl mine₀ mine₀_eq held₀_eq c₁ p₁ c₁_eq p₁_eq hQ₀ hM)
open WindowFirst (gH ga)

abbrev Q : Nat → Prop := Published.Q

abbrev Q₀ : Nat → Prop := Published.Q₀

/-- The bytes with `g`'s `m_rc` holding `rc`, nothing else readable. -/
def rdAt (rc : Int) : ByteReader := fun x =>
  if 0x100 ≤ x ∧ x < 0x104 then (rcBytes rc)[x - 0x100]? else none

theorem rdAt_at (rc : Int) : BytesAt (rdAt rc) 0x100 (rcBytes rc) := by
  intro i hi
  have hi' : i < 4 := by simpa [rcBytes, leBytes] using hi
  simp only [rdAt, show 0x100 ≤ 0x100 + i ∧ 0x100 + i < 0x104 by omega, and_self, ↓reduceIte,
    Nat.add_sub_cancel_left]
  exact List.getElem?_eq_getElem hi

theorem rdAt_writes (rc rc' : Int) : WritesOnly (rdAt rc) (rdAt rc') 0x100 4 := by
  intro x hx
  simp only [rdAt]
  split
  · omega
  · rfl

def V₀ : AllocView := Published.V₀

def σ₀ : RunState := ⟨⟨V₀, rdAt (-2), heldOf hl, [], [], [], [], [], [], []⟩, mine₀,
    fun _ => False, fun _ => False, none⟩

/-- **The discipline at the start**, as `Published`'s (the bytes aside). -/
theorem disc₀ : DisciplineP Q Q hf σ₀ where
  noCallLoan _ h := by cases h <;> first | rfl | (rename_i h'; cases h')
  winNotQ _ _ _ _ h := by simp [σ₀] at h
  inv := ⟨globalCount_of_check (l := Published.l) (hl := hl) (by decide), fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => by
    show mine₀ q + hf q ≤ heldOf hl q
    rw [mine₀_eq, hf_eq, held₀_eq]; split <;> split <;> omega
  committed := RunState.committed_of_nil rfl fun q => by
    show mine₀ q + hf q ≤ heldOf hl q
    rw [mine₀_eq, hf_eq, held₀_eq]; split <;> split <;> omega
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList Published.l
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

/-! ### The call increments `g` -/

/-- The increment's produced reference. -/
def pi : Nat → Nat := fun q => if q = 0x100 then 1 else 0

def l₁ : List (Nat × Obj) := [(0x40, box (-1)), (0x100, ga), (0x200, T₀)]

def hl₁ : List (Nat × Nat) := [(0x100, 3), (0x200, 2)]

def V₁ : AllocView := ⟨.ofList l₁, [], [(0x40, 16), (0x100, 16), (0x200, 24)]⟩

def σ₁ : RunState := ⟨⟨V₁, rdAt (incRefN gb.1.rc 1), heldOf hl₁, [], [], [], [], [], [], []⟩,
    heldOf [(0x100, 2), (0x200, 1)], fun _ => False, fun _ => False, none⟩

theorem setRc₀ : V₀.heap.setRc 0x100 (incRefN gb.1.rc 1) = V₁.heap := by
  funext a
  by_cases h1 : a = 0x100
  · subst h1; decide
  · simp only [LeanHeap.setRc, h1, ↓reduceIte]
    by_cases h2 : a = 0x40
    · subst h2; rfl
    · by_cases h3 : a = 0x200
      · subst h3; rfl
      · simp [V₀, V₁, Published.V₀, Published.l, l₁, LeanHeap.ofList, List.lookup,
          beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3]

theorem V₁_ne {x : Nat} (e : x ≠ 0x100) : σ₁.g.V.heap x = σ₀.g.V.heap x := by
  show V₁.heap x = V₀.heap x
  rw [← setRc₀]; simp [LeanHeap.setRc, e]

theorem held₁_eq : heldOf hl₁ = fun q => heldOf hl q + pi q - (fun _ => 0) q := by
  funext q
  rw [held₀_eq]
  by_cases h1 : q = 0x100
  · subst h1; decide
  · by_cases h2 : q = 0x200
    · subst h2; decide
    · simp [hl₁, heldOf, List.lookup, pi, beq_false_of_ne h1, beq_false_of_ne h2, h1, h2]

theorem mine₁_eq : heldOf [(0x100, 2), (0x200, 1)] = fun q => mine₀ q + pi q - (fun _ => 0) q := by
  funext q
  rw [mine₀_eq]
  by_cases h1 : q = 0x100
  · subst h1; decide
  · by_cases h2 : q = 0x200
    · subst h2; decide
    · simp [heldOf, List.lookup, pi, beq_false_of_ne h1, beq_false_of_ne h2, h1, h2]

/-- `g`'s count word, apart from everything else of `V₀`. -/
theorem apart : V₀.CountApart 0x100 :=
  ⟨fun d od hd hne => (by
      have hm := mem_of_lookup hd
      revert hne; revert hm
      generalize od = od'
      intro hm
      simp only [Published.l, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide),
    fun q hq => by simp [V₀, Published.V₀] at hq,
    fun b hb hne => by
      simp only [V₀, Published.V₀, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl
      · decide
      · exact absurd rfl hne
      · decide⟩

theorem countWord : CountWordAt A V₀ (rdAt (-2)) 0x100 :=
  ⟨gb, rfl, by decide, by unfold RcRange; decide, rdAt_at (-2), by decide, fun _ => apart⟩

theorem incN : IncRefN 0x100 1 V₀ (rdAt (-2)) (.ok (V₁, rdAt (incRefN gb.1.rc 1))) :=
  ⟨gb, rfl, by
    show V₁ = { V₀ with heap := V₀.heap.setRc 0x100 (incRefN gb.1.rc 1) }
    rw [setRc₀]; rfl, rdAt_writes _ _, rdAt_at _⟩

theorem envPrim : EnvPrim A (fun _ => 0) pi σ₀.g σ₁.g := by
  have hL : σ₀.g.L ++ List.replicate (incSkipped gb.1.rc 1) (.skippedInc 0x100) = [] := by decide
  refine ⟨?_, held₁_eq, rfl, ?_, rfl, rfl, rfl, rfl, rfl⟩
  · have hp := Prim.incRefN (A := A) (s := σ₀.g) List.not_mem_nil rfl (by unfold RcRange; decide)
      countWord (fun _ _ _ => apart) (by decide) incN
    rw [hL] at hp
    exact hp
  · exact ⟨globalCount_of_check (l := l₁) (hl := hl₁) (by decide), fun _ h => by cases h⟩

/-- **The call's increment of `g`** (`OwnStepM.prim`): `g`'s count from
`-2` to `-3`, its body kept. -/
theorem incStep : OwnStepM A [] Q₀ Q hf (fun _ => 0) pi σ₀ σ₁ :=
  .prim envPrim (fun _ _ h => h.elim) (fun _ => Nat.zero_le _) mine₁_eq (fun x hx => by
      have e : x = 0x100 := by
        rcases hx with hx | hx
        · exact Classical.byContradiction fun e => hx (V₁_ne e)
        · simp only [pi] at hx; split at hx <;> first | assumption | omega
      subst e
      exact .inr (.root (.inl (show 0 < mine₀ 0x100 + hf 0x100 by decide))))
    rfl rfl (GState.callIdle_nil rfl)

theorem disc₁ : DisciplineP Q Q hf σ₁ := (incStep.discipline_mut hQ₀ hM disc₀).2.1

/-! ### Then the call publishes `g` into `T` -/

def V₂ : AllocView := { V₁ with heap := V₁.heap.set 0x200 (tH, T₁.2) }

def σ₂ : RunState := ⟨⟨V₂, rdAt (incRefN gb.1.rc 1), fun q => heldOf hl₁ q + p₁ q - c₁ q, [], [], [],
    [], [], [], []⟩, fun q => heldOf [(0x100, 2), (0x200, 1)] q + p₁ q - c₁ q, fun _ => False,
    fun _ => False, none⟩

theorem mine₁_val (q : Nat) : σ₁.mine q = (if q = 0x100 then 2 else 0) + if q = 0x200 then 1 else 0 := by
  by_cases h1 : q = 0x100
  · subst h1; decide
  · by_cases h2 : q = 0x200
    · subst h2; decide
    · simp [σ₁, heldOf, List.lookup, beq_false_of_ne h1, beq_false_of_ne h2, h1, h2]

theorem held₁_val (q : Nat) : σ₁.g.held q = (if q = 0x100 then 3 else 0) + if q = 0x200 then 2 else 0 := by
  by_cases h1 : q = 0x100
  · subst h1; decide
  · by_cases h2 : q = 0x200
    · subst h2; decide
    · simp [σ₁, hl₁, heldOf, List.lookup, beq_false_of_ne h1, beq_false_of_ne h2, h1, h2]

/-- What `g` reaches by owning edges: itself and the box. -/
theorem reach_g {x : Nat} (h : OwnedReach σ₁.g.V.heap [] (fun _ => True) (· = 0x100) x) :
    x = 0x100 ∨ x = 0x40 := by
  induction h with
  | root h => exact .inl h
  | edge _ hy hlt _ ih =>
    rcases ih with rfl | rfl
    · rw [show σ₁.g.V.heap 0x100 = some ga from rfl] at hy; cases hy
      rw [show ga.2.refs = [0x40] by decide] at hlt
      simp only [List.count_singleton] at hlt
      exact .inr (by split at hlt <;> first | omega | (rename_i h; exact (beq_iff_eq.mp h).symm))
    · rw [show σ₁.g.V.heap 0x40 = some (box (-1)) from rfl] at hy; cases hy
      rw [show (box (-1)).2.refs = [] by decide] at hlt
      simp at hlt

theorem publish : ∀ z x, 0 < c₁ z → OwnedReach σ₁.g.V.heap σ₁.g.L (fun _ => True) (· = z) x →
    ∃ ox, σ₁.g.V.heap x = some ox ∧ isUnshared ox.1.rc = false ∧ ¬ σ₁.g.Marked x := by
  intro z x hz hr
  have e : z = 0x100 := by rw [c₁_eq] at hz; split at hz <;> first | assumption | omega
  subst e
  rcases reach_g hr with rfl | rfl
  · exact ⟨ga, rfl, by decide, GState.not_marked_nil rfl _⟩
  · exact ⟨box (-1), rfl, by decide, GState.not_marked_nil rfl _⟩

theorem pub : OwnStepM A [] Q₀ Q hf c₁ p₁ σ₁ σ₂ :=
  .thunk (t := 0x200) (o := T₀) (b := T₁.2) rfl (.thunkValue (by decide)) ⟨24, _, rfl⟩
    (by decide) id List.not_mem_nil (fun _ => rfl) (.root (.inl (by decide))) rfl
    (fun _ => rfl) (fun _ => rfl)
    (fun q => by show c₁ q ≤ σ₁.mine q; rw [c₁_eq, mine₁_val]; split <;> split <;> omega)
    (fun q => by show c₁ q ≤ σ₁.g.held q; rw [c₁_eq, held₁_val]; split <;> split <;> omega)
    rfl rfl publish rfl rfl rfl rfl rfl rfl (fun _ _ => rfl)
    (fun h => nomatch h.2.2.1 0 (by simp [hdrBytes_length])) (.inl rfl) rfl rfl
    (GState.callIdle_nil rfl) rfl

theorem hpub : OwnStepPublishes Q₀ hf c₁ σ₁ σ₂ 0x100 :=
  ⟨0x100, 0x200, T₀, T₁.2, by decide,
    { obj := rfl
      write := .thunkValue (by decide)
      kind := .inl ⟨24, _, rfl⟩
      guard := ⟨(fun ⟨_, _, h⟩ => nomatch h), fun _ => by decide⟩
      notQ := id
      notD := List.not_mem_nil
      noStale := fun _ => rfl
      reach := .root (.inl (by decide))
      heap := rfl
      consumedEq := fun _ => rfl
      publish := publish
      ledger := rfl }, .root rfl⟩

/-- The run: the call's increment of `g`, then its publication. -/
theorem trun : TRun (OwnStepM A [] Q₀ Q hf) (OtherStepP A [] Q Q hf)
    ([⟨true, fun _ => 0, pi, σ₁⟩] ++ ⟨true, c₁, p₁, σ₂⟩ :: [])
    (fun q => 0 + (c₁ q + 0)) (fun q => pi q + (p₁ q + 0)) σ₀ σ₂ :=
  .own incStep (.own pub (.done σ₂))

/-- **`TRun.lentUntilPublished_trace` at a cut state distinct from the
entry**: at the publication `g` is `ga`, not the entry's `gb`, the two
differing in the count alone; `g` is related by a `LentRun` from `gb`
to `ga`, the publication is a `LentStep` of `ga`, shared, and a
`SharedRun` follows it. -/
example : ∃ om op ou, ((σ₀ :: ([⟨true, fun _ => 0, pi, σ₁⟩] : List RunStep).map RunStep.post).getLast
      (List.cons_ne_nil _ _)).g.V.heap 0x100 = some om ∧
    om = ga ∧ om ≠ gb ∧ om.2 = gb.2 ∧
    LentRun (hf 0x100) gb om ∧ LentStep (hf 0x100) om op ∧ isUnshared om.1.rc = false ∧
    SharedRun true (hf 0x100) op ou := by
  obtain ⟨o, om, op, ou, ho, hom, hop, hou, hr, hst, hsh, hsr⟩ :=
    TRun.lentUntilPublished_trace trun rfl hpub
      (fun i hi ho => by
        match i, hi, ho with
        | 0, _, ho => exact Bool.noConfusion ho)
      disc₀ hQ₀ hM rfl id rfl
  rw [show σ₀.g.V.heap 0x100 = some gb from rfl] at ho; cases ho
  have hom' := hom
  rw [show ((σ₀ :: ([⟨true, fun _ => 0, pi, σ₁⟩] : List RunStep).map RunStep.post).getLast
      (List.cons_ne_nil _ _)).g.V.heap 0x100 = some ga from rfl] at hom; cases hom
  exact ⟨ga, op, ou, hom', rfl, by decide, rfl, hr, hst, hsh, hsr⟩

end Counted

/-! ## Another thread's ordinary exchange of the lent ref, a lent step

`EnvStepP.lean`'s `NonVacuousRef`: another thread exchanges the scalar
`g` (`0x100`) holds for a box, a `SharedWrite` of `g`, in `Q₃ ∩ P₃`.
Lent to the call (`Q₀ = ∅`), its non-null word for another is a `LentStep`
(`InPlaceStep`'s slot write): `TRun.lentWhileKept`, the core of
`TRun.lentUntilPublished_of`, relates `g` by a `LentRun` across the
exchange, which changes its body, a step no body-keeping premise admits. -/

namespace Exchange

open LeanObjectModelTests.EnvStepP.NonVacuousRef (Q₃ P₃ disc₃ step₃)

theorem hM : ∀ a, Q₃ a → ¬ (fun _ => False) a → 0 < RefSwapRetained.hf a := fun a ha _ => by
  rcases ha with rfl | rfl <;> decide

example : LentRun (RefSwapRetained.hf 0x100) RefSwapRetained.g₀ (RefSwapRetained.g₀.1, RefSet.g₁.2) ∧
    RefSet.g₁.2 ≠ RefSwapRetained.g₀.2 := by
  obtain ⟨-, o, o', ho, ho', hr⟩ := TRun.lentWhileKept (A := A) (Q₀ := fun _ => False) (x := 0x100)
    (R := fun _ _ v v' => v = RefSwapRetained.s ∧ v' = RefSwapRetained.s')
    (.env ⟨step₃, rfl, rfl⟩ (.done _)) (disc₃.monoP fun _ h => h.elim) (fun _ h => h.elim) hM
    (.inr rfl) id (fun _ _ _ _ _ hr _ o o' ho ho' => by
      obtain ⟨rfl, rfl⟩ := hr
      rw [show RefSwapRetained.s.g.V.heap 0x100 = some RefSwapRetained.g₀ from rfl] at ho; cases ho
      rw [show RefSwapRetained.s'.g.V.heap 0x100 = some (RefSwapRetained.g₀.1, RefSet.g₁.2)
        from rfl] at ho'; cases ho'
      exact .inl (.inr (.inr ⟨rfl, .ref, .inr ⟨16, 1, 0x80, rfl, rfl, .inl (by decide)⟩,
        ⟨fun _ => by decide, fun ⟨_, _, h⟩ => nomatch h⟩⟩)))
  rw [show RefSwapRetained.s.g.V.heap 0x100 = some RefSwapRetained.g₀ from rfl] at ho; cases ho
  rw [show RefSwapRetained.s'.g.V.heap 0x100 = some (RefSwapRetained.g₀.1, RefSet.g₁.2)
    from rfl] at ho'; cases ho'
  exact ⟨hr, by decide⟩

end Exchange

/-! ## Another thread's write of a ref the call's own steps protect

The non-vacuity of `GRun.callMutP`'s `SharedRun` (OWN-TAKEPUT): of a lent
object it is a `LentRun` (`SharedRun.lentRun`), but of one the call's own
steps protect (`Q₀ ∩ P`) it is more than its `Rely` steps. On
`EnvStepP.lean`'s `NonVacuousRef`, another thread's `Ref.set` of `g`
(`0x100`, in `Q₃ ∩ P₃`), its scalar for a box, with `g` protected by the
call's own steps (`Q₀ = Q₃`): `GRun.callMutP` relates `g` by a
`SharedRun false`, which changes `g`'s body, a change no `Rely` step
makes. -/

namespace SharedProtected

open LeanObjectModelTests.EnvStepP.NonVacuousRef (Q₃ P₃ disc₃ step₃)

theorem hrun : GRun (OwnStepM A [] Q₃ Q₃ RefSwapRetained.hf)
    (OtherStepP A [] Q₃ P₃ RefSwapRetained.hf) (fun _ => 0) (fun _ => 0)
    RefSwapRetained.s RefSwapRetained.s' :=
  .env step₃ (.done _)

example : ∃ o o', RefSwapRetained.s.g.V.heap 0x100 = some o ∧
    RefSwapRetained.s'.g.V.heap 0x100 = some o' ∧
    SharedRun false (RefSwapRetained.hf 0x100) o o' ∧ o'.2 ≠ o.2 ∧
    ¬ Rely (· = 0x100) RefSwapRetained.hf RefSwapRetained.s.g.V.heap RefSwapRetained.s'.g.V.heap := by
  obtain ⟨-, -, -, -, -, -, -, h8⟩ := hrun.callMutP (disc₃.monoP fun _ h => h.elim)
    (fun _ h => h) (fun _ h h' => absurd h h')
  obtain ⟨o, o', ho, ho', hr⟩ := h8 0x100 (.inr rfl) rfl
  rw [show RefSwapRetained.s.g.V.heap 0x100 = some RefSwapRetained.g₀ from rfl] at ho; cases ho
  rw [show RefSwapRetained.s'.g.V.heap 0x100 = some (RefSwapRetained.g₀.1, RefSet.g₁.2)
    from rfl] at ho'; cases ho'
  refine ⟨_, _, rfl, rfl, hr, by decide, fun h => ?_⟩
  obtain ⟨hsh, -⟩ := h 0x100 rfl
  unfold SameShape at hsh
  rw [show RefSwapRetained.s.g.V.heap 0x100 = some RefSwapRetained.g₀ from rfl,
    show RefSwapRetained.s'.g.V.heap 0x100 = some (RefSwapRetained.g₀.1, RefSet.g₁.2) from rfl] at hsh
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hsh
  exact absurd hsh.2.2 (by decide)

end SharedProtected

end LeanObjectModelTests.LentPublished
