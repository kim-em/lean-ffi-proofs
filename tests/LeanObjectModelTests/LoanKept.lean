/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.GlobalInv
import LeanObjectModelTests.RelySteps

/-!
# A caller that keeps a reference over a nested call keeps its loan

Non-vacuity of `TRun.nestKept`, on `Loan.lean`'s run changed in one
respect: the box `Bx` (`0x40`) has two references, both the caller's.
The caller (`σ`, no frame of its own) passes one of them and its one
reference to the array `X` (`0x100`) to a callee (`a`), keeping the
other box reference over the call; the callee's frame (`hf`) is that
kept reference. The callee's run: a third thread's in-place update of
its own box `E` (`0x300`), then the callee's in-place push of the box
onto the array, moving the reference it was passed into the new slot.

- At the callee's frame the box's loan ends at the push: the callee
  holds no reference to it after it (`callee_box_stops`).
- At the caller's frame it does not: the caller still holds the
  reference it kept, and no thread but the call's reaches the box
  (`TRun.nestKept`, `caller_box_live`); the two frames differ here, the
  case `LoanTrace.resume_iff` excludes.
-/

namespace LeanObjectModelTests.LoanKept

open LeanObjectModel LeanObjectModelTests.GlobalInv

private abbrev A : AddrProfile := .aarch64_va48

/-- The pushed box, single-threaded, two references, both the caller's. -/
def Bx : Obj := (⟨2, 16, 0, 0⟩, .ctor [] (leBytes 8 7))

/-- The array, exclusive, capacity 2, holding `xs`. -/
def X (xs : List Nat) : Obj := (⟨1, 0, 0, Layout.tagArray⟩, .array 2 xs)

/-- The third thread's box of `v`. -/
def E (v : Nat) : Obj := (⟨1, 16, 0, 0⟩, .ctor [] (leBytes 8 v))

def l₀ : List (Nat × Obj) := [(0x40, Bx), (0x100, X []), (0x300, E 7)]
def l₁ : List (Nat × Obj) := [(0x40, Bx), (0x100, X []), (0x300, E 9)]
def l₂ : List (Nat × Obj) := [(0x40, Bx), (0x100, X [0x40]), (0x300, E 9)]

theorem enc₀ : EncodesList A l₀ (readerOf l₀) := by decide
theorem enc₂ : EncodesList A l₂ (readerOf l₂) := by decide

/-- The threads' references: the caller's two to the box (one passed to
the callee, one kept) and the callee's to the array, the third thread's
to its box; after the push, the passed box reference is in the slot and
the kept one still held. -/
def hl₀ : List (Nat × Nat) := [(0x40, 2), (0x100, 1), (0x300, 1)]
def hl₂ : List (Nat × Nat) := [(0x40, 1), (0x100, 1), (0x300, 1)]

/-- The callee's frame: the box reference the caller keeps. -/
def hf : Nat → Nat := heldOf [(0x40, 1)]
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

/-- The threads hold references beyond the call's and its frame's to the
third thread's box alone. -/
theorem held_le {s : RunState} (hs : s = s₀ ∨ s = s₁ ∨ s = s₂) {r : Nat} (hr : r ≠ 0x300) :
    s.g.held r ≤ s.mine r + hf r := by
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
        have := held_le hs e; omega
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

theorem mine_le (q : Nat) : s₀.mine q + hf q ≤ heldOf hl₀ q := by
  by_cases e1 : q = 0x40
  · subst e1; decide
  by_cases e2 : q = 0x100
  · subst e2; decide
  simp [s₀, hf, heldOf, List.lookup, beq_false_of_ne e1, beq_false_of_ne e2]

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
  · show 0 + s₀.mine q + hf q ≤ heldOf hl₀ q; have := mine_le q; omega
  · show 0 + s₀.mine q + hf q ≤ heldOf hl₀ q; have := mine_le q; omega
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


/-! ## The callee's loan of the box -/

/-- The callee holds the box reference it was passed at entry: a loan
at its frame, -/
theorem loanB₀ : LoanLive hf s₀ 0x40 Bx :=
  ⟨rfl, by decide, fun h => absurd (accessible_only (.inl rfl) h) (by decide),
    not_delAccess (.inl rfl), GState.not_reserved_nil rfl _⟩

/-- **which the push ends at the callee's frame** (`TRun.loanOutcome`'s
second case): the callee holds no reference to the box after it. -/
theorem callee_box_stops : ∃ (pre tail : List RunStep) (st : RunStep), tr = pre ++ st :: tail ∧
    st.own = true ∧ st.post.mine 0x40 = 0 ∧ ∀ ob, ¬ LoanLive hf st.post 0x40 ob := by
  rcases run.loanOutcome (Ψ := []) discipline₀ (fun _ h => h) (fun _ h => h.elim) loanB₀ with
    ⟨-, o', hl', -⟩ | ⟨pre, tail, st, -, -, u, om, e, -, hown, -, hlu, hip, ho, hm, hno⟩
  · exact absurd hl'.2.1 (by decide)
  · have hst : st ∈ tr := by rw [e]; exact List.mem_append_right _ List.mem_cons_self
    have hpost : st.post = s₁ ∨ st.post = s₂ := by
      simp only [tr, List.mem_cons, List.not_mem_nil, or_false] at hst
      rcases hst with rfl | rfl
      · exact .inl rfl
      · exact .inr rfl
    have hnp := hlu.not_published hip (by decide)
    refine ⟨pre, tail, st, e, ho, ?_, hno⟩
    rcases hm with hm | hr | hp
    · exact hm
    · rcases hpost with h | h <;> rw [h] at hr <;> exact (GState.not_reserved_nil rfl _ hr).elim
    · exact (hnp (hp.published hown.consumed)).elim

/-! ## The caller -/

/-- The caller: both box references and the array's, no frame of its own. -/
def σ : RunState := ⟨g₀, heldOf [(0x40, 2), (0x100, 1)], fun _ => False, fun _ => False, none⟩

/-- What it passes: one box reference and the array's. -/
def a : Nat → Nat := heldOf [(0x40, 1), (0x100, 1)]

def hf₀ : Nat → Nat := fun _ => 0

theorem ha (q : Nat) : a q ≤ σ.mine q := by
  by_cases e1 : q = 0x40
  · subst e1; decide
  by_cases e2 : q = 0x100
  · subst e2; decide
  simp [a, σ, heldOf, List.lookup, beq_false_of_ne e1, beq_false_of_ne e2]

/-- The callee's entry is `s₀`, -/
theorem callee_eq : σ.callee a = s₀ := by
  simp only [RunState.callee, σ, s₀, a, RunState.mk.injEq, true_and, and_true]
  funext b; simp

/-- and its frame the kept box reference. -/
theorem calleeHf_eq : σ.calleeHf hf₀ a = hf := by
  funext q
  simp only [RunState.calleeHf, hf₀, Nat.zero_add]
  by_cases e1 : q = 0x40
  · subst e1; decide
  by_cases e2 : q = 0x100
  · subst e2; decide
  simp [a, σ, hf, heldOf, List.lookup, beq_false_of_ne e1, beq_false_of_ne e2]

theorem σ_mine_le (q : Nat) : σ.mine q + hf₀ q ≤ heldOf hl₀ q := by
  by_cases e1 : q = 0x40
  · subst e1; decide
  by_cases e2 : q = 0x100
  · subst e2; decide
  simp [σ, hf₀, heldOf, List.lookup, beq_false_of_ne e1, beq_false_of_ne e2]

theorem disciplineσ : Discipline Q hf₀ σ where
  noCallLoan _ h := by cases h <;> first | rfl | (rename_i h'; cases h')
  inv := inv₀
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => σ_mine_le q
  committed := RunState.committed_of_nil rfl fun q => σ_mine_le q
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList _
  present _ h := h.elim
  notDeleting _ h := h.elim
  retained _ _ h := h.elim
  owned _ _ h := h.elim
  staleSource _ _ h := by simp [σ, g₀] at h
  deletions := .empty rfl rfl
  tokens := ⟨fun _ h => h.elim, fun _ h => by rcases h with h | h <;> exact h.elim⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  pendingEdge := .of_nil (by simp [σ, g₀]) fun _ _ => by simp [σ, g₀]
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne

/-- The caller's loan of the box at entry, the callee's seen through
`resume` (`LoanLive.resume`): the caller holds both references, and no
other thread reaches the box. -/
theorem loanσ : LoanLive hf₀ σ 0x40 Bx := by
  have h := LoanLive.resume (σ := σ) (a := a) (hf := hf₀) (t := s₀) (by rw [calleeHf_eq]; exact loanB₀)
  rwa [← callee_eq, RunState.resume_callee ha] at h

theorem runCallee : TRun (OwnStep A [(Q, hf₀)] Q (σ.calleeHf hf₀ a)) (OtherStep A [(Q, hf₀)] Q (σ.calleeHf hf₀ a)) tr
    (fun q => single 0x40 q + (fun _ => 0) q) (fun q => (fun _ => 0) q + (fun _ => 0) q)
    (σ.callee a) s₂ := by
  rw [callee_eq, calleeHf_eq]; exact run

/-- **The caller keeps its loan through the nested call**
(`TRun.nestKept`): it kept one of the box's two references (`a 0x40 <
σ.mine 0x40`), so the box's loan is live at every state of the nested
run seen from the caller and at the callee's end, where the callee's
own loan has ended (`callee_box_stops`): the frames differ. -/
theorem caller_box_live :
    (∀ st ∈ tr, ∃ ob, LoanLive hf₀ (σ.resume a st.post) 0x40 ob) ∧
      ∃ o', LoanLive hf₀ (σ.resume a s₂) 0x40 o' ∧ InPlaceRun 0 Bx o' := by
  refine TRun.nestKept disciplineσ ha (GState.callIdle_nil rfl)
    (fun _ h => h) (fun _ h => h.elim) runCallee loanσ (by decide) (by decide) fun st hst _ => ?_
  simp only [tr, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact GState.not_reserved_nil rfl _

/-- The caller holds the kept reference at the callee's end; the callee
holds none. -/
example : (σ.resume a s₂).mine 0x40 = 1 ∧ s₂.mine 0x40 = 0 := by decide

end LeanObjectModelTests.LoanKept
