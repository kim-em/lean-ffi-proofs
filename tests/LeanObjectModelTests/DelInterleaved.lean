/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.OwnDelSeq
import LeanObjectModelTests.DelRecord

/-!
# Tests for `DelInterleaved`

- **The record's invariant at the starts a run takes** (`recordJ_full`):
  `OwnDelSeq`'s run from entry (`seqFull`: no deletion in progress, the
  call holding `Y`), the call's test of `Y` (`OwnRel.check`), another
  thread's start and free of `X` at the release phase (`OtherStepT`), the
  call's split start at `Y`, its free, then the other threads' edits
  during the deletion. `SeqRD.recordJ_at` gives `RecordJ` at its end from
  the global invariant and the deletions' shape at the one split start the
  run takes, the cut after the other thread's free (`inv₃`, `shape₃`),
  which differs from the cut after the test; at every other own edge no
  `OwnDelStart` leaves, its pre-state having no release of the call's in
  flight (`hstartFull`).
- **The record's invariant on an open record** (`recordJ_open`):
  `SeqRD.recordJ_at` on `DelRecord`'s run to its open child release and
  the other thread's drop after it, the premise from its per-cut form
  (`SeqRD.recordJ_at_premise`).
- **The final drop's child inside a deletion** (`Final`): a state in the
  discipline (`Final.disc`) with a deletion at a constructor's second
  field, its first field's slot stale, the child `W` there
  multi-threaded at count 1, and the queued `Z` after it; the bytes
  follow a pop history, `P` popped with its link naming `Z` and `Z`'s
  null (`Final.setLinkZ_at_P`, `Final.setLinkZ_at`).
  `DisciplineS.final_unref` gives `W` no thread's
  reference and the stale entry at it a source (`Final.unref`, the entry
  there); `DisciplineS.finalMT_noStale` gives `W` no stale slot
  (`Final.noStale`); `RunState.Laid.packable_head` at the laid-out state
  (`Final.laid`) gives `Z` packable (`Final.packable`).
- **What the deletion frees** (`task_not_delKind`, `external_not_delKind`):
  a completed task and an external object are no `DelKind` body, so no
  `start`, `finalST`, `finalMT` or `free` deletes one; a thunk is.
-/

namespace LeanObjectModelTests.DelInterleaved

open LeanObjectModel
open LeanObjectModelTests.OwnDelSeq
open LeanObjectModelTests.GlobalInv (heldOf mem_of_lookup globalCount_of_check)
open LeanObjectModelTests.RelySteps (box)

private abbrev A : AddrProfile := .aarch64_va48

/-! ## The record's invariant along `OwnDelSeq`'s run from entry -/

/-- `X` freed: `Y`, `Z` and `W`. -/
theorem heap₁ : V₁.heap = LeanHeap.ofList [(0x40, box (-1)), (0x80, box 1), (0x100, box 0)] := by
  funext c
  by_cases e1 : c = 0x400
  · subst e1; rfl
  have b1 : (c == 0x400) = false := beq_false_of_ne e1
  simp [V₁, V₀, AllocView.freeObj, LeanHeap.erase, lS, LeanHeap.ofList, List.lookup, e1, b1]

theorem held₂_eq : held₂ = heldOf [(0x40, 1), (0x80, 1), (0x100, 1)] := by
  funext q
  simp only [held₂, held₀, heldOf, List.lookup, single]
  by_cases h1 : q = 0x400
  · subst h1; decide
  by_cases h2 : q = 0x40
  · subst h2; decide
  by_cases h3 : q = 0x80
  · subst h3; decide
  by_cases h4 : q = 0x100
  · subst h4; decide
  have b1 : (q == 0x400) = false := beq_false_of_ne h1
  have b2 : (q == 0x40) = false := beq_false_of_ne h2
  have b3 : (q == 0x80) = false := beq_false_of_ne h3
  have b4 : (q == 0x100) = false := beq_false_of_ne h4
  simp [b1, b2, b3, b4, h1]

/-- The counts balance at the cut after `X`'s free. -/
theorem inv₃ (rd : ByteReader) : (σ₃ rd).g.Inv := by
  refine ⟨?_, fun a h => by cases h⟩
  show GlobalCount V₁.heap held₂ [] []
  rw [heap₁, held₂_eq]
  exact globalCount_of_check (by decide)

/-- The deletions' shape there: one empty run, nothing being deleted. -/
theorem shape₃ (rd : ByteReader) : (σ₃ rd).g.DelShape where
  perm := by simp [σ₃, e, DelRun.nodes]
  active r hr a k ha := by
    simp only [σ₃, List.mem_singleton] at hr; subst hr; cases ha
  queued r hr t ht := by
    simp only [σ₃, List.mem_singleton] at hr; subst hr; cases ht
  kind a h := by simp [σ₃] at h
  packed r hr t ht := by
    simp only [σ₃, List.mem_singleton] at hr; subst hr; cases ht

/-- `seqFull`'s trace. -/
def trFull (rd : ByteReader) : List RunStep :=
  [⟨true, fun _ => 0, fun _ => 0, σ₁ rd⟩, ⟨false, single 0x400, fun _ => 0, σ₂ rd⟩,
    ⟨false, fun _ => 0, fun _ => 0, σ₃ rd⟩] ++
  [⟨true, single 0x40, fun _ => 0, σ₄ rd⟩, ⟨true, fun _ => 0, fun _ => 0, σ₅ rd⟩,
    ⟨false, fun _ => 0, fun _ => 0, σ₆ rd⟩,
    ⟨false, fun _ => 0, fun q => if q = 0x100 then 1 else 0, σ₇ rd⟩,
    ⟨false, single 0x80, fun _ => 0, σ₈ rd⟩, ⟨false, fun _ => 0, fun _ => 0, σ₉ rd⟩,
    ⟨false, fun _ => 0, fun _ => 0, σ₁₀ rd⟩]

/-- **`SeqRD.recordJ_at`'s premise along the run**: the one split start
the run takes leaves the cut after `X`'s free, where the invariant and the
shape hold; from the entry and from every cut after the start no
`OwnDelStart` leaves (no release of the call's in flight); the other two
edges before the start are the other thread's. -/
theorem hstartFull (rd : ByteReader) :
    ∀ (pre post : List RunStep) (a : Nat) (c p : Nat → Nat) (u₁ : RunState),
      trFull rd = pre ++ ⟨true, c, p, u₁⟩ :: post →
      OwnDelStart A tid a c p (RunStep.last (σ₀ rd) pre) u₁ →
      (RunStep.last (σ₀ rd) pre).g.Inv ∧ (RunStep.last (σ₀ rd) pre).g.DelShape := by
  intro pre post a c p u₁ e hs
  have hrec : PendingOp.release tid a ∈ (RunStep.last (σ₀ rd) pre).g.pend := by
    cases hs with | start h => exact h
  rcases pre with _ | ⟨st₁, _ | ⟨st₂, _ | ⟨st₃, pre⟩⟩⟩
  · simp [RunStep.last, σ₀] at hrec
  · simp [trFull] at e
  · simp [trFull] at e
  · simp only [trFull, List.cons_append, List.nil_append, List.cons.injEq] at e
    obtain ⟨rfl, rfl, rfl, e⟩ := e
    rcases pre with _ | ⟨st₄, pre⟩
    · exact ⟨inv₃ rd, shape₃ rd⟩
    · exfalso
      simp only [List.cons_append, List.cons.injEq] at e
      obtain ⟨rfl, e⟩ := e
      change PendingOp.release tid a ∈ (RunStep.last (σ₄ rd) pre).g.pend at hrec
      have hm := RunStep.last_mem_cuts (σ₄ rd) pre (⟨true, c, p, u₁⟩ :: post)
      rw [← e] at hm
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h | h | h | h | h | h <;> rw [h] at hrec <;>
        simp [σ₄, σ₅, σ₆, σ₇, σ₈, σ₉, σ₁₀] at hrec

/-- **The record's invariant at the end of the run from entry**
(`SeqRD.recordJ_at`, from `hstartFull`). -/
theorem recordJ_full {Ψ : RetPolicy} {Q₀ Q P : Nat → Prop} (rd : ByteReader) (hV : V₀.WF A rd) :
    RecordJ tid (.del 0x40 0) (σ₁₀ rd).g :=
  (seqFull (Ψ := Ψ) (Q₀ := Q₀) (Q := Q) (P := P) rd hV).recordJ_at (fun _ _ e => by cases e)
    (hstartFull rd)

/-- The run's witness exists: a reader encoding the entry's view. -/
example : ∃ rd, V₀.WF A rd := wf₀

/-! ## A disciplined state inside a deletion: the final drop of a child -/

namespace Final

/-- The object being deleted, at `0x40`, its two fields both `W`. Its
ghost count is the one its push exhausted, `1`: the steps of a deletion
keep the view (`DelStepAt` at `.finalST` and `.pop`), only its bytes change. -/
def P : Obj := (⟨1, 24, 2, 0⟩, .ctor [0x80, 0x80] [])

/-- The heap: `P`; `W`; `Z`, queued, at its exhausted count `1`. -/
def l : List (Nat × Obj) := [(0x40, P), (0x80, box (-1)), (0x100, box 1)]

/-- `P`'s first field dropped: its slot stale. -/
def L : List InFlight := [.stale 0x40 0x80]

def V : AllocView := ⟨.ofList l, [], [(0x40, 24), (0x80, 16), (0x100, 16)]⟩

/-- The worklist's links (`LinkAt`, the first six bytes of a queued
object, as `DelStep.pop` reads them). The history: an earlier root,
freed, queued `Z` then `P`; the pop of `P` read its link, `Z`, which
`lean_del_core`'s `pop_back` leaves in place; `Z`, the last queued, links
to null. -/
def setLinkZ (rd : ByteReader) : ByteReader := fun x =>
  if 0x100 ≤ x ∧ x < 0x106 then (leBytes 6 0)[x - 0x100]?
  else if 0x40 ≤ x ∧ x < 0x46 then (leBytes 6 0x100)[x - 0x40]? else rd x

theorem setLinkZ_at (rd : ByteReader) : LinkAt (setLinkZ rd) 0x100 0 := by
  intro i hi
  have hi' : i < 6 := by simpa using hi
  simp only [setLinkZ, show 0x100 ≤ 0x100 + i ∧ 0x100 + i < 0x106 by omega, and_self, ↓reduceIte,
    Nat.add_sub_cancel_left]
  exact List.getElem?_eq_getElem hi

theorem setLinkZ_at_P (rd : ByteReader) : LinkAt (setLinkZ rd) 0x40 0x100 := by
  intro i hi
  have hi' : i < 6 := by simpa using hi
  simp only [setLinkZ, show ¬ (0x100 ≤ 0x40 + i ∧ 0x40 + i < 0x106) by omega,
    show 0x40 ≤ 0x40 + i ∧ 0x40 + i < 0x46 by omega, and_self, ↓reduceIte,
    Nat.add_sub_cancel_left]
  exact List.getElem?_eq_getElem hi

theorem setLinkZ_writes (rd : ByteReader) : WritesOnly rd (setLinkZ rd) 0x40 0xC6 := by
  intro x hx
  simp only [setLinkZ]
  split
  · omega
  · split
    · omega
    · rfl

/-- Outside the two links the bytes are `rd`'s. -/
theorem setLinkZ_off (rd : ByteReader) {x : Nat} (h : ¬ (0x100 ≤ x ∧ x < 0x106))
    (h' : ¬ (0x40 ≤ x ∧ x < 0x46)) : setLinkZ rd x = rd x := by
  simp only [setLinkZ, h, h', ↓reduceIte]

/-- The deletion at `P`'s second field, `Z` (at `0x100`) queued after it,
the worklist's last object, its link null; `W` (at `0x80`)
multi-threaded at count 1, its one reference `P`'s second field. -/
def sf (rd : ByteReader) : RunState :=
  ⟨⟨V, setLinkZ rd, heldOf [], L, [0x40, 0x100], [⟨some (0x40, 1), [0x100], none⟩], [], [], [], []⟩,
    fun _ => 0, fun _ => False, fun _ => False, none⟩

theorem shape (rd : ByteReader) : (sf rd).g.DelShape where
  perm := by simp [sf, DelRun.nodes]
  active r hr a k ha := by
    simp only [sf, List.mem_singleton] at hr; subst hr; cases ha
    refine ⟨P, rfl, by decide, fun x => ?_⟩
    show L.count (.stale 0x40 x) = ([0x80, 0x80].take 1).count x
    by_cases e : x = 0x80
    · subst e; decide
    · simp [L, Ne.symm e]
  queued r hr t ht x := by
    simp only [sf, List.mem_singleton] at hr; subst hr
    simp only [List.mem_singleton] at ht; subst ht
    show L.count (.stale 0x100 x) = 0
    simp [L]
  kind a ha o ho := by
    simp only [sf, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> cases ho <;> exact fun _ _ => ⟨nofun, nofun⟩
  packed r hr t ht := by
    simp only [sf, List.mem_singleton] at hr; subst hr; cases ht

/-- **The state in the discipline**, at no writer of the call's. -/
theorem disc₀ (rd : ByteReader) : Discipline (fun _ => False) (fun _ => 0) (sf rd) where
  noCallLoan _ h := by cases h <;> first | rfl | (rename_i h'; cases h')
  inv := ⟨globalCount_of_check (l := l) (hl := []) (L := L) (D := [0x40, 0x100]) (by decide),
    fun a h => by
      change a ∈ [0x40, 0x100] at h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact ⟨24, by simp [sf, V]⟩
      · exact ⟨16, by simp [sf, V]⟩⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun _ => Nat.zero_le _
  committed := RunState.committed_of_nil rfl fun _ => Nat.zero_le _
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList l
  threadLocal := (RunState.threadLocal_of_ofList (s := sf fun _ => none) (hf := fun _ => 0) l).of_eq
  present _ h := h.elim
  notDeleting _ h := h.elim
  retained _ _ h := h.elim
  owned _ _ h := h.elim
  deletions := shape rd
  staleSource y x h := by
    have := List.count_pos_iff.mp h
    simp only [sf, L, List.mem_singleton, InFlight.stale.injEq] at this
    obtain ⟨rfl, -⟩ := this
    exact .inl (by simp [sf])
  tokens := ⟨fun _ h => (by cases h), fun _ h => (by rcases h with h | h <;> cases h)⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  pendingEdge := .of_nil (by simp [sf, L]) fun _ _ => by simp [sf, L]
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne

theorem disc (rd : ByteReader) : DisciplineS (fun _ => False) (fun _ => False) (fun _ => 0) [] (sf rd) :=
  (DisciplineS.iff_nil rfl).mpr (disc₀ rd)

/-- **The child of a final drop is unreferenced elsewhere**
(`DisciplineS.final_unref`): `W`, `P`'s field at the run's index, at
count 1, is held by no thread, and the one in-flight entry at it, `P`'s
stale first slot, has a source. -/
theorem unref (rd : ByteReader) :
    (sf rd).g.held 0x80 = 0 ∧ ∀ x ∈ (sf rd).g.L, x.target = 0x80 → x.src.isSome :=
  (disc rd).final_unref (i := 0) (a := 0x40) (k := 1) (o := P) (ow := box (-1)) rfl rfl rfl rfl
    rfl (by decide)

/-- The entry the second conjunct covers is there: not vacuous. -/
example (rd : ByteReader) : ∃ x ∈ (sf rd).g.L, x.target = 0x80 := ⟨_, List.mem_singleton_self _, rfl⟩

/-- **No stale slot of `W`'s** (`DisciplineS.finalMT_noStale`). -/
theorem noStale (rd : ByteReader) : ∀ x, (sf rd).g.L.count (.stale 0x80 x) = 0 :=
  (disc rd).finalMT_noStale (ow := box (-1)) rfl rfl (by simp [sf])
    (GState.not_marked_nil rfl _)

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

/-- The state is laid out: every object off the deletion list encoded
(here `W`), the queued `Z`'s first bytes its link. -/
theorem laid (rd : ByteReader) (hV : V.WF A rd) : (sf rd).Laid A (fun _ => 0) := by
  obtain ⟨⟨h1, h2, h3⟩, r1, r2, r3, r4, hw⟩ := (hV.laid.laidOff :
    V.LaidOff A (fun a => a ∈ (sf rd).g.D ∨ ¬ Visible (fun _ => 0) (sf rd) a) rd)
  refine ⟨⟨fun a o ha hX => ?_, h2, h3⟩, r1, r2, r3, r4,
    hw.of_agree (setLinkZ_writes rd) (by decide)⟩
  have hne : a ≠ 0x100 := fun e => hX (.inl (by subst e; simp [sf]))
  have hne' : a ≠ 0x40 := fun e => hX (.inl (by subst e; simp [sf]))
  have key : ∀ p ∈ l, p.1 ≠ 0x100 → p.1 ≠ 0x40 → 0x46 ≤ p.1 ∧ p.1 + p.2.extent ≤ 0x100 := by
    decide
  have hk := key (a, o) (mem_of_lookup ha) hne hne'
  simp only at hk
  exact (h1 a o ha hX).frame fun x h1 h2 => setLinkZ_off rd (by omega) (by omega)

/-- The worklist's last object reads as its end, as `pop` asks; the
popped `P` still names it. -/
example (rd : ByteReader) : LinkAt (sf rd).g.rd 0x100 0 ∧ LinkAt (sf rd).g.rd 0x40 0x100 :=
  ⟨setLinkZ_at rd, setLinkZ_at_P rd⟩

/-- **The worklist's head is packable** (`RunState.Laid.packable_head`),
at the laid-out state. -/
theorem packable (rd : ByteReader) (hV : V.WF A rd) : Packable 0x100 :=
  RunState.Laid.packable_head (s := sf rd) (hf := fun _ => 0) (laid rd hV) (by decide)
    (disc₀ rd).inv (shape rd) (r := ⟨some (0x40, 1), [0x100], none⟩) (List.mem_singleton_self _)

end Final

/-! ## The edge-local form on an open record -/

/-- **`SeqRD.recordJ_at` on a run whose end has the record open**
(`DelRecord`'s `prefixP`, the premise from its per-cut form by
`SeqRD.recordJ_at_premise`). -/
theorem recordJ_open (rd : ByteReader) (hV : OwnDelRun.Va.WF A rd) :
    RecordJ OwnDelRun.tid (.del 0x400 0) (DelRecord.p₅ rd) :=
  (DelRecord.prefixP (Ψ := []) (Q₀ := fun _ => False) (Q := fun _ => False) (P := fun _ => False)
    rd hV).recordJ_at (fun _ _ e => by cases e) (SeqRD.recordJ_at_premise (DelRecord.hstartP rd))

/-! ## What the deletion frees: the model restriction -/

/-- A completed task with one value is excluded (DEL-TASK-DEACTIVATE's restriction). -/
theorem task_not_delKind : ¬ DelKind (.sealed .task 24 [0x40]) :=
  DelKind.not_task 24 [0x40]

/-- An external object is excluded (out of scope, PLAN.md). -/
theorem external_not_delKind : ¬ DelKind (.sealed .external 24 []) :=
  DelKind.not_external 24 []

/-- A thunk is a `DelKind` body: the restriction is to the two kinds. -/
theorem thunk_delKind : DelKind (.sealed .thunk 24 [0x40, 0]) :=
  fun _ _ => ⟨by simp, by simp⟩

end LeanObjectModelTests.DelInterleaved
