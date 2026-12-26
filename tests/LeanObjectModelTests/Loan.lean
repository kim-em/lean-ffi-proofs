/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.GlobalInv
import LeanObjectModelTests.RelySteps

/-!
# An owned array lent to a call and pushed in place

Non-vacuity of `TRun.loan`. The caller moves its one reference to an
exclusive array `X` (`0x100`, capacity 2, empty) into the call, with a
reference to a single-threaded box `Bx` (`0x40`): `lean_array_push`'s
arguments, both owned. A third thread holds a box `E` (`0x300`) alone.
The call protects nothing (`Q` empty, no frame).

- The loan is live at entry (`loan₀`): the call holds `X`'s reference,
  and no other thread reaches it.
- The run: the third thread rewrites `E`'s scalars in place (an
  `OtherStep`), then the call pushes the box onto `X` in place
  (`OwnStepM.update` of `UpdateAct.push`), the box's reference moving
  from the call (`mine`) into the new slot.
- `TRun.loan` follows the loan along the trace: live at both states,
  unchanged by the other thread's step, the push an `InPlaceStep`, and
  never stopped (`loan_live`).
-/

namespace LeanObjectModelTests.Loan

open LeanObjectModel LeanObjectModelTests.GlobalInv

private abbrev A : AddrProfile := .aarch64_va48

/-- The pushed box, single-threaded, the call's one reference. -/
def Bx : Obj := (⟨1, 16, 0, 0⟩, .ctor [] (leBytes 8 7))

/-- The array, exclusive, capacity 2, holding `xs`. -/
def X (xs : List Nat) : Obj := (⟨1, 0, 0, Layout.tagArray⟩, .array 2 xs)

/-- The third thread's box of `v`. -/
def E (v : Nat) : Obj := (⟨1, 16, 0, 0⟩, .ctor [] (leBytes 8 v))

def l₀ : List (Nat × Obj) := [(0x40, Bx), (0x100, X []), (0x300, E 7)]
def l₁ : List (Nat × Obj) := [(0x40, Bx), (0x100, X []), (0x300, E 9)]
def l₂ : List (Nat × Obj) := [(0x40, Bx), (0x100, X [0x40]), (0x300, E 9)]

theorem enc₀ : EncodesList A l₀ (readerOf l₀) := by decide
theorem enc₂ : EncodesList A l₂ (readerOf l₂) := by decide

/-- The threads' references: the call's to the box and the array, the
third thread's to its box; after the push, the box's is in the slot. -/
def hl₀ : List (Nat × Nat) := [(0x40, 1), (0x100, 1), (0x300, 1)]
def hl₂ : List (Nat × Nat) := [(0x100, 1), (0x300, 1)]

def hf : Nat → Nat := fun _ => 0
abbrev Q : Nat → Prop := fun _ => False

def blocks : List (Nat × Nat) := [(0x40, 16), (0x100, 40), (0x300, 16)]

def V₀ : AllocView := ⟨.ofList l₀, [], blocks⟩
def V₁ : AllocView := { V₀ with heap := V₀.heap.set 0x300 (E 9) }
def V₂ : AllocView := { V₁ with heap := V₁.heap.set 0x100 (X [0x40]) }

def g₀ : GState := ⟨V₀, readerOf l₀, heldOf hl₀, [], [], [], [], [], [], []⟩

def s₀ : RunState := ⟨g₀, heldOf [(0x40, 1), (0x100, 1)], fun _ => False, fun _ => False, none⟩
def s₁ : RunState := ⟨{ g₀ with V := V₁, rd := readerOf l₁ }, heldOf [(0x40, 1), (0x100, 1)],
  fun _ => False, fun _ => False, none⟩
def s₂ : RunState := ⟨{ g₀ with V := V₂, rd := readerOf l₂, held := heldOf hl₂ },
  heldOf [(0x100, 1)], fun _ => False, fun _ => False, none⟩

/-! ## What the threads reach -/

theorem set_ne {H : LeanHeap} {x y : Nat} {o : Obj} (h : x ≠ y) : H.set y o x = H x :=
  ite_eq_right_iff.mpr fun e => absurd e h

theorem off₁ {x : Nat} (hx : x ≠ 0x300) : V₁.heap x = V₀.heap x := set_ne hx

theorem off₂ {x : Nat} (hx : x ≠ 0x100) : V₂.heap x = V₁.heap x := set_ne hx

theorem lookup3 {β : Type} (a b c : Nat) (x y z : β) {q : Nat} (ha : q ≠ a) (hb : q ≠ b)
    (hc : q ≠ c) : [(a, x), (b, y), (c, z)].lookup q = none := by
  simp [List.lookup, beq_false_of_ne ha, beq_false_of_ne hb, beq_false_of_ne hc]

/-- The objects of each state: the box, the array, the third thread's box. -/
theorem heap_cases {s : RunState} (hs : s = s₀ ∨ s = s₁ ∨ s = s₂) {r : Nat} {o : Obj}
    (ho : s.g.V.heap r = some o) :
    (r = 0x40 ∧ o = Bx) ∨ (r = 0x100 ∧ (o = X [] ∨ o = X [0x40])) ∨
      (r = 0x300 ∧ (o = E 7 ∨ o = E 9)) := by
  by_cases e1 : r = 0x40
  · subst e1; rcases hs with rfl | rfl | rfl <;> cases ho <;> exact .inl ⟨rfl, rfl⟩
  by_cases e2 : r = 0x100
  · subst e2; rcases hs with rfl | rfl | rfl <;> cases ho
    · exact .inr (.inl ⟨rfl, .inl rfl⟩)
    · exact .inr (.inl ⟨rfl, .inl rfl⟩)
    · exact .inr (.inl ⟨rfl, .inr rfl⟩)
  by_cases e3 : r = 0x300
  · subst e3; rcases hs with rfl | rfl | rfl <;> cases ho
    · exact .inr (.inr ⟨rfl, .inl rfl⟩)
    · exact .inr (.inr ⟨rfl, .inr rfl⟩)
    · exact .inr (.inr ⟨rfl, .inr rfl⟩)
  have h0 : V₀.heap r = none := lookup3 _ _ _ _ _ _ e1 e2 e3
  rcases hs with rfl | rfl | rfl
  · rw [show s₀.g.V.heap r = V₀.heap r from rfl, h0] at ho; cases ho
  · rw [show s₁.g.V.heap r = V₀.heap r from off₁ e3, h0] at ho; cases ho
  · rw [show s₂.g.V.heap r = V₀.heap r from (off₂ e2).trans (off₁ e3), h0] at ho; cases ho

/-- The threads hold references beyond the call's to the third thread's
box alone. -/
theorem held_le {s : RunState} (hs : s = s₀ ∨ s = s₁ ∨ s = s₂) {r : Nat} (hr : r ≠ 0x300) :
    s.g.held r ≤ s.mine r := by
  by_cases e1 : r = 0x40
  · subst e1; rcases hs with rfl | rfl | rfl <;> decide
  by_cases e2 : r = 0x100
  · subst e2; rcases hs with rfl | rfl | rfl <;> decide
  rcases hs with rfl | rfl | rfl <;>
    simp [s₀, s₁, s₂, g₀, heldOf, hl₀, hl₂, List.lookup, beq_false_of_ne e1, beq_false_of_ne e2,
      beq_false_of_ne hr]

/-- What the other threads reach is the third thread's box. -/
theorem accessible_only {s : RunState} (hs : s = s₀ ∨ s = s₁ ∨ s = s₂) {x : Nat}
    (h : Accessible hf s x) : x = 0x300 := by
  induction h with
  | @root r hr =>
    rcases hr with hr | ⟨⟨o, ho, h0⟩, -⟩
    · exact Classical.byContradiction fun e => by
        have := held_le hs e; simp only [hf] at hr; omega
    · rcases heap_cases hs ho with ⟨-, rfl⟩ | ⟨-, rfl | rfl⟩ | ⟨-, rfl | rfl⟩ <;> cases h0
  | @edge y z o _ ho hlt _ ih =>
    subst ih
    rcases heap_cases hs ho with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, rfl | rfl⟩
    · cases h
    · cases h
    all_goals simp [E, ObjBody.refs, ObjBody.fields] at hlt

theorem not_delAccess {s : RunState} (hs : s = s₀ ∨ s = s₁ ∨ s = s₂) {x : Nat} :
    ¬ DelAccess s x := by
  intro h
  induction h with
  | root hr => rcases hs with rfl | rfl | rfl <;> cases hr
  | edge _ _ _ _ ih => exact ih

/-! ## The entry -/

theorem inv₀ : s₀.g.Inv :=
  ⟨globalCount_of_check (l := l₀) (hl := hl₀) (L := []) (by decide), fun _ h => by cases h⟩

theorem mine_le (q : Nat) : s₀.mine q ≤ heldOf hl₀ q := by
  by_cases e1 : q = 0x40
  · subst e1; decide
  by_cases e2 : q = 0x100
  · subst e2; decide
  simp [s₀, heldOf, List.lookup, beq_false_of_ne e1, beq_false_of_ne e2]

theorem discipline₀ : Discipline Q hf s₀ where
  noCallLoan _ h := by cases h <;> first | rfl | (rename_i h'; cases h')
  inv := inv₀
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => mine_le q
  committed := RunState.committed_of_nil rfl fun q => mine_le q
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList _
  present _ h := h.elim
  notDeleting _ h := h.elim
  retained _ _ h := h.elim
  owned _ _ h := h.elim
  staleSource _ _ h := by simp [s₀, g₀] at h
  deletions := .empty rfl rfl
  tokens := ⟨fun _ h => h.elim, fun _ h => by rcases h with h | h <;> exact h.elim⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  pendingEdge := .of_nil (by simp [s₀, g₀]) fun _ _ => by simp [s₀, g₀]
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne

/-- **The loan at entry**: the call holds the array's reference, and no
other thread reaches it. -/
theorem loan₀ : LoanLive hf s₀ 0x100 (X []) :=
  ⟨rfl, by decide, fun h => absurd (accessible_only (.inl rfl) h) (by decide),
    not_delAccess (.inl rfl), GState.not_reserved_nil rfl _⟩

/-! ## The run -/


theorem writes₁ : WritesOnly (readerOf l₀) (readerOf l₁) 0x300 (E 7).extent := by
  intro x hx
  have h7 : (E 7).encode.length = 16 := by decide
  have h9 : (E 9).encode.length = 16 := by decide
  have hb : Bx.encode.length = 16 := by decide
  have ha : (X []).encode.length = 24 := by decide
  have he : (E 7).extent = 16 := by decide
  rw [he] at hx
  have hn : ¬ (0x300 ≤ x ∧ x < 0x300 + 16) := by omega
  simp only [readerOf, l₀, l₁, List.find?_cons, h7, h9, hb, ha, hn, decide_false]

/-- The third thread's in-place update of its box. -/
theorem upd₁ : UpdateStep A Q (fun _ => 0) (fun _ => 0) s₀.g s₁.g 0x300 (E 7) (E 9) where
  obj := rfl
  act := .layout (objs := []) (sc := leBytes 8 7) (tag := 0) rfl (by decide) (by decide)
  guard := by simp [Obj.UpdateGuard, E]
  notQ := id
  notD := List.not_mem_nil
  noStale _ := rfl
  consumed_le _ := Nat.zero_le _
  recv := .inl (by decide)
  view := rfl
  held := funext fun _ => by simp [s₀, s₁, g₀]
  ledger := rfl
  D := rfl
  dels := rfl
  raw := rfl
  resv := rfl
  marks := rfl
  pend := rfl
  writes := writes₁
  objAt _ := by decide
  padded _ objs sc h x h1 h2 := by
    simp only [E, ObjBody.ctor.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    have he : (E 9).extent = 16 := by decide
    have hl : (leBytes 8 9).length = 8 := by decide
    simp only [he, hl, List.length_nil, Layout.ctorObjsOff] at h1 h2; omega

/-- The update changes only its box (`GState.Changed`): its heap entry
and its bytes, which are its own storage. -/
theorem changed₁ {x : Nat} (hx : s₀.g.Changed s₁.g x) : x = 0x300 :=
  hx.elim (fun h => Classical.byContradiction fun e => h (off₁ e)) fun hb =>
    hb.eq_of_writes writes₁ fun z o hz e => by
      have hm := mem_of_lookup (l := l₀) hz
      simp only [l₀, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> first | decide | exact absurd rfl e

/-- The third thread's update is another thread's step: it changes only
its own box, which it alone holds. -/
theorem step₁ {Ψ : RetPolicy} : OtherStep A Ψ Q hf (fun _ => 0) (fun _ => 0) s₀ s₁ := by
  refine ⟨.update upd₁ (upd₁.updateKeeps_of_keepQ rfl (UpdateAct.keepQ_of_refs upd₁.act fun _ hu => absurd hu (Nat.lt_irrefl 0))), RunState.notCall_of_nil rfl rfl fun q => ?_,
    RunState.notPending_of_nil rfl rfl fun q => ?_, rfl, fun x hx => ?_,
    fun x o' y hx hy => ?_, fun x o ho _ hne => ?_, fun x o o' y ho ho' hlt _ _ => ?_, rfl, rfl,
    (fun _ h => by rcases h with h | h <;> exact h.elim), fun _ _ _ _ hne => absurd rfl hne,
    fun _ h => absurd h (GState.not_reserved_nil rfl _),
    fun _ h => absurd h (GState.not_reserved_nil rfl _), fun _ hw _ => absurd hw (by rw [GState.writers_nil rfl]; exact List.not_mem_nil), rfl,
    .inl rfl, GState.PendKept.of_nil rfl, fun _ _ => rfl⟩
  · show 0 + s₀.mine q + 0 ≤ heldOf hl₀ q; have := mine_le q; omega
  · show 0 + s₀.mine q + 0 ≤ heldOf hl₀ q; have := mine_le q; omega
  · rcases hx with hx | hx
    · obtain rfl : x = 0x300 := changed₁ hx
      exact .inr (.inl (.root (.inl (by decide))))
    · exact absurd hx (Nat.lt_irrefl 0)
  · by_cases e : x = 0x300
    · subst e; cases hx; simp [E, ObjBody.refs, ObjBody.fields] at hy
    · rw [show s₁.g.V.heap x = s₀.g.V.heap x from off₁ e] at hx; rw [hx] at hy
      exact absurd hy (Nat.lt_irrefl _)
  · obtain rfl : x = 0x300 := changed₁ hne
    decide
  · by_cases e : x = 0x300
    · subst e; cases ho'; simp [E, ObjBody.refs, ObjBody.fields] at hlt
    · rw [show s₁.g.V.heap x = s₀.g.V.heap x from off₁ e, ho] at ho'; cases ho'
      exact absurd hlt (Nat.lt_irrefl _)

/-- The push: the box's reference, the thread's, appended. -/
theorem actPush : UpdateAct (X []) (X [0x40]) (single 0x40) (fun _ => 0) := by
  have h := UpdateAct.push (o := X []) (v := 0x40) rfl (by decide)
  simpa [X, ObjBody.refWord, IsScalar] using h

theorem writes₂ : WritesOnly (readerOf l₁) (readerOf l₂) 0x100 (X []).extent := by
  intro x hx
  have h9 : (E 9).encode.length = 16 := by decide
  have hb : Bx.encode.length = 16 := by decide
  have ha : (X []).encode.length = 24 := by decide
  have ha' : (X [0x40]).encode.length = 32 := by decide
  have he : (X []).extent = 40 := by decide
  rw [he] at hx
  have hn : ¬ (0x100 ≤ x ∧ x < 0x100 + 24) := by omega
  have hn' : ¬ (0x100 ≤ x ∧ x < 0x100 + 32) := by omega
  simp only [readerOf, l₁, l₂, List.find?_cons, h9, hb, ha, ha', hn, hn', decide_false]

theorem held₂ : heldOf hl₂ = fun q => heldOf hl₀ q + 0 - single 0x40 q := funext fun q => by
  by_cases e1 : q = 0x40
  · subst e1; decide
  by_cases e2 : q = 0x100
  · subst e2; decide
  by_cases e3 : q = 0x300
  · subst e3; decide
  simp [heldOf, hl₀, hl₂, single, List.lookup, beq_false_of_ne e1, beq_false_of_ne e2,
    beq_false_of_ne e3, e1]

theorem mine₂ : s₂.mine = fun q => s₁.mine q + 0 - single 0x40 q := funext fun q => by
  by_cases e1 : q = 0x40
  · subst e1; decide
  by_cases e2 : q = 0x100
  · subst e2; decide
  simp [s₁, s₂, heldOf, single, List.lookup, beq_false_of_ne e1, beq_false_of_ne e2, e1]

/-- The call's in-place push onto the array it holds. -/
theorem upd₂ : UpdateStep A Q (single 0x40) (fun _ => 0) s₁.g s₂.g 0x100 (X []) (X [0x40]) where
  obj := rfl
  act := actPush
  guard := by simp [Obj.UpdateGuard, X]
  notQ := id
  notD := List.not_mem_nil
  noStale _ := rfl
  consumed_le q := by
    show single 0x40 q ≤ heldOf hl₀ q
    by_cases e : q = 0x40
    · subst e; decide
    · simp [single, e]
  recv := .inl (by decide)
  view := rfl
  held := held₂
  ledger := rfl
  D := rfl
  dels := rfl
  raw := rfl
  resv := rfl
  marks := rfl
  pend := rfl
  writes := writes₂
  objAt _ := enc₂.1 (0x100, X [0x40]) (by simp [l₂])
  padded _ _ _ h := nomatch h

theorem own₂ {Ψ : RetPolicy} : OwnStep A Ψ Q hf (single 0x40) (fun _ => 0) s₁ s₂ :=
  .update upd₂ (.inl (by decide))
    ⟨fun h => absurd (accessible_only (.inr (.inl rfl)) h) (by decide), not_delAccess (.inr (.inl rfl))⟩
    (fun q => by
      by_cases e : q = 0x40
      · subst e; decide
      · simp [single, e])
    mine₂ rfl rfl (GState.callIdle_nil rfl)
    (upd₂.updateKeeps_of_keepQ rfl (UpdateAct.keepQ_of_refs upd₂.act fun _ hu => absurd hu (Nat.lt_irrefl 0)))

def tr : List RunStep := [⟨false, fun _ => 0, fun _ => 0, s₁⟩, ⟨true, single 0x40, fun _ => 0, s₂⟩]

theorem run {Ψ : RetPolicy} : TRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) tr
    (fun q => single 0x40 q + (fun _ => 0) q) (fun q => (fun _ => 0) q + (fun _ => 0) q) s₀ s₂ :=
  .env step₁ (.own own₂ (.done _))

/-- The loan after the push: the call still holds the array, now holding
the box's reference in its new slot, the call's no longer. -/
theorem loan₂ : LoanLive hf s₂ 0x100 (X [0x40]) :=
  ⟨rfl, by decide, fun h => absurd (accessible_only (.inr (.inr rfl)) h) (by decide),
    not_delAccess (.inr (.inr rfl)), GState.not_reserved_nil rfl _⟩

example : s₂.mine 0x40 = 0 ∧ (X [0x40]).2.refs.count 0x40 = 1 := by decide

/-- **The loan along the run** (`TRun.loan`): live at both states, the
other thread's step leaving the array as it was, the push an
`InPlaceStep`; not stopped, since it is live at the end. -/
theorem loan_live : ∃ o₁ o₂, LoanLive hf s₁ 0x100 o₁ ∧ o₁ = X [] ∧ LoanLive hf s₂ 0x100 o₂ ∧
    InPlaceStep 0 o₁ o₂ ∧ o₂ = X [0x40] := by
  have ht := run.loan (Ψ := []) discipline₀ (fun _ h => h) (fun _ h => h.elim) loan₀
  rcases ht with _ | ⟨hl₁, -, -, ht⟩ | ⟨h, -⟩
  · rename_i o₁
    rcases ht with _ | ⟨hl₂, hs₂, -, -⟩ | ⟨-, hstop⟩
    · rename_i o₂
      have e₁ : o₁ = X [] := by have := hl₁.1; cases this; rfl
      have e₂ : o₂ = X [0x40] := by have := hl₂.1; cases this; rfl
      exact ⟨o₁, o₂, hl₁, e₁, hl₂, hs₂, e₂⟩
    · exact absurd loan₂ (hstop _)
  · exact absurd h (by decide)

/-- **A self-push is no update**: pushing the array onto itself would
spend its one reference twice, as the receiver and as the element
(`UpdateStep.recv`); aliased, `lean_array_push`'s two owned arguments
put the count at 2, outside the in-place path. -/
theorem not_self_push {g' : GState} :
    ¬ UpdateStep A Q (single 0x100) (fun _ => 0) s₁.g g' 0x100 (X []) (X [0x100]) := fun h => by
  rcases h.recv with h | ⟨⟨_, _, e | e⟩, -⟩
  · exact absurd h (by decide)
  · cases e
  · cases e

/-- The box's reference is the call's at entry, a loan too, -/
theorem loanB₀ : LoanLive hf s₀ 0x40 Bx :=
  ⟨rfl, by decide, fun h => absurd (accessible_only (.inl rfl) h) (by decide),
    not_delAccess (.inl rfl), GState.not_reserved_nil rfl _⟩

/-- **which the push ends** (`TRun.loan`'s `stop`): live and unchanged
across the other thread's step, then stopped at the call's own step,
which moves the box's last reference of the call's into the array's
slot (the box is not freed). -/
theorem loanB_stops : LoanLive hf s₁ 0x40 Bx ∧ ∀ o, ¬ LoanLive hf s₂ 0x40 o := by
  have ht := run.loan (Ψ := []) discipline₀ (fun _ h => h) (fun _ h => h.elim) loanB₀
  have hstop : ∀ o, ¬ LoanLive hf s₂ 0x40 o := fun o h => absurd h.2.1 (by decide)
  rcases ht with _ | ⟨hl₁, -, heq, ht⟩ | ⟨h, -⟩
  · rename_i o₁
    obtain rfl := heq rfl
    exact ⟨hl₁, hstop⟩
  · exact absurd h (by decide)

example : s₂.g.V.heap 0x40 = some Bx := rfl

end LeanObjectModelTests.Loan
