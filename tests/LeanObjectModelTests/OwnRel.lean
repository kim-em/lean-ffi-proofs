/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.GetSplit

/-!
# Tests for `OwnRel` (OPSPLIT 3, OP3-5 S1b)

The box at `0x40` of `GetSplit`'s views, multi-threaded, the call holding
one reference of three (`st`, `g`):
- **A check, then a landing at a moved count** (`check₄`, `commit₃`,
  `check₄_index`): the call's test reads `-4` (`OwnRel.check` at
  `rcT = -4`), moving its reference into the record (`check₄_mine`,
  `check₄_callRel`); another thread's retain then moves the count to `-3`
  (here a state, the edge itself is S1b′'s); the landing adds one at `-3`,
  to `-2`, spending the record's reference (`commit₃_held`,
  `commit₃_callRel`). The check's index keeps the count it read, `-4`.
- **No check without a reference of the call's** (`no_check_unowned`):
  the call holding none of the box, no `OwnRel.check` on it.
- **No landing without the record** (`no_commit`, `no_final`): from a
  state with no release in flight, no `commit` or `final` on the box.
- **A check beside the call's open increment check** (`check_stale`,
  `stale_rejected`): the release check is available (`OwnRel.check`), but
  it fails `GRunS.Seq`'s `seqCheck` guard: the increment check's count is
  not lowered.
- **An edge opening the call's release breaks `RelFrame`**
  (`frame_rejected`).
- **The final landing** (`final_ok`, `final_no_rec`): a leaf box at `-1`
  whose one reference is the call's record, in the drop's domain with the
  record's unit as the drop's reference (`preF`), freed by
  `lean_dec_ref_cold` (`coldF`): the step erases the record, lowers `held`
  by one and leaves `mine` as it is; the same state without the record
  has no `final` step.
-/

namespace LeanObjectModelTests.OwnRel

open LeanObjectModel LeanObjectModelTests LeanObjectModelTests.GlobalInv
open LeanObjectModelTests.GetSplit (Vw rdR countWord_Vw apart_Vw setRc_Vw gx gx_extent)
open LeanObjectModelTests.RelySteps (setRcBytes setRcBytes_at setRcBytes_writes)

private abbrev A : AddrProfile := .aarch64_va48

abbrev hf : Nat → Nat := fun _ => 0

/-- The box at `rc`, three references held, the operations `pend` in
flight. -/
def g (rc : Int) (pend : List PendingOp) : GState :=
  ⟨Vw rc gx, rdR rc, heldOf [(0x40, 3)], [], [], [], [], [], [], pend⟩

/-- A state with the call holding `m`. -/
def st (g : GState) (m : Nat → Nat) : RunState := ⟨g, m, fun _ => False, fun _ => False⟩

/-- The call's one reference to the box. -/
def m₀ : Nat → Nat := heldOf [(0x40, 1)]

/-- The call's references after its check: none. -/
def m₁ : Nat → Nat := fun q => m₀ q - single 0x40 q

theorem word (rc : Int) (h : RcRange rc) : CountWordAt A (g rc []).V (g rc []).rd 0x40 :=
  countWord_Vw rc gx gx_extent h

/-! ## A check, then a landing at a moved count -/

/-- **The call's check at `-4`.** -/
theorem check₄ : OwnRel A 0 hf [] (.check 0x40 (-4)) (fun _ => 0) (fun _ => 0) (st (g (-4) []) m₀)
    ⟨{ g (-4) [] with pend := [.release 0 0x40] }, m₁, fun _ => False, fun _ => False⟩ :=
  OwnRel.check_avail (o := RelySteps.box (-4)) (by decide) (by simp [GState.releasers, g])
    List.not_mem_nil rfl (word (-4) (by unfold RcRange; decide)) (by decide) (by decide)
    (by decide) (.root (.inl (by simp [st, m₀, heldOf]))) (GState.callIdle_nil rfl)
    (fun w hw => by simp [GState.writers, g] at hw)

/-- The check's index is the count it read. -/
theorem check₄_index : (RelAct.check 0x40 (-4)) ≠ .check 0x40 (-3) := by decide

theorem check₄_mine : m₁ 0x40 + 1 = m₀ 0x40 := (OwnRel.check_mine check₄).1

theorem check₄_callRel :
    callRel 0 { g (-4) [] with pend := [.release 0 0x40] } 0x40 = callRel 0 (g (-4) []) 0x40 + 1 :=
  OwnRel.check_callRel check₄ 0x40

/-- The landing's count update, `-3` to `-2`. -/
theorem upd₃ : RcUpdate (fun rc => rc + 1) 0x40 (Vw (-3) gx) (rdR (-3)) (Vw (-2) gx)
    (setRcBytes (rdR (-3)) (-2)) :=
  ⟨RelySteps.box (-3), rfl, by
      show Vw (-2) gx = { Vw (-3) gx with
        heap := (Vw (-3) gx).heap.setRc 0x40 ((RelySteps.box (-3)).1.rc + 1) }
      rw [show (RelySteps.box (-3)).1.rc + 1 = -2 by decide, setRc_Vw]; rfl,
    setRcBytes_writes _ _, by
      show BytesAt _ _ (rcBytes ((RelySteps.box (-3)).1.rc + 1))
      rw [show (RelySteps.box (-3)).1.rc + 1 = -2 by decide]
      exact setRcBytes_at _ _⟩

/-- **The landing at `-3`**, after another thread's retain moved the count
from the `-4` the check read. -/
theorem commit₃ : OwnRel A 0 hf [] (.commit 0x40) (single 0x40) (fun _ => 0)
    (st (g (-3) [.release 0 0x40]) m₁)
    ⟨{ g (-3) [.release 0 0x40] with V := Vw (-2) gx, rd := setRcBytes (rdR (-3)) (-2),
        held := fun q => heldOf [(0x40, 3)] q - single 0x40 q, pend := [] },
      m₁, fun _ => False, fun _ => False⟩ :=
  OwnRel.commit_avail (o := RelySteps.box (-3)) (List.mem_singleton_self _) (by decide)
    List.not_mem_nil rfl (by decide) (by decide) (word (-3) (by unfold RcRange; decide))
    (apart_Vw _ _ gx_extent) upd₃ (GState.callIdle_nil rfl)

theorem commit₃_held : heldOf [(0x40, 3)] 0x40 - single 0x40 0x40 + 1 = heldOf [(0x40, 3)] 0x40 :=
  (OwnRel.commit_held commit₃).1

theorem commit₃_callRel : callRel 0 (g (-3) []) 0x40 + 1 = callRel 0 (g (-3) [.release 0 0x40]) 0x40 :=
  OwnRel.commit_callRel commit₃ 0x40

/-! ## Rejections -/

/-- **No check without a reference of the call's.** -/
theorem no_check_unowned {rcT : Int} {c p : Nat → Nat} {s₁ : RunState} :
    ¬ OwnRel A 0 hf [] (.check 0x40 rcT) c p (st (g (-4) []) (fun _ => 0)) s₁ := fun h => by
  have := h.check_mine_pos
  simp [st] at this

/-- **No nonfinal landing without the record.** -/
theorem no_commit {c p : Nat → Nat} {s₁ : RunState} :
    ¬ OwnRel A 0 hf [] (.commit 0x40) c p (st (g (-3) []) m₀) s₁ := fun h => by
  have := h.commit_rec
  simp [st, g] at this

/-- **No final landing without the record.** -/
theorem no_final {c p : Nat → Nat} {s₁ : RunState} :
    ¬ OwnRel A 0 hf [] (.final 0x40) c p (st (g (-1) []) m₀) s₁ := fun h => by
  have := h.final_rec
  simp [st, g] at this

/-- The call's check beside its open increment check of the box. -/
theorem check_stale : OwnRel A 0 hf [] (.check 0x40 (-4)) (fun _ => 0) (fun _ => 0)
    (st (g (-4) [.staleCheck 0 0x40]) m₀)
    ⟨{ g (-4) [.staleCheck 0 0x40] with pend := [.release 0 0x40, .staleCheck 0 0x40] }, m₁,
      fun _ => False, fun _ => False⟩ :=
  OwnRel.check_avail (o := RelySteps.box (-4)) (by decide)
    (by simp [GState.releasers, g, PendingOp.releaser?]) List.not_mem_nil rfl
    (countWord_Vw (-4) gx gx_extent (by unfold RcRange; decide)) (by decide) (by decide)
    (by decide) (.root (.inl (by simp [st, m₀, heldOf]))) (GState.callIdle_nil rfl)
    (fun w hw => by simp [GState.writers, g, PendingOp.writer?] at hw)

/-- **That check fails `seqCheck`**: the increment check's count stays. -/
theorem stale_rejected :
    ¬ ∀ a, 0 < (st (g (-4) [.staleCheck 0 0x40]) m₀).g.pend.count (.staleCheck 0 a) →
      ({ g (-4) [.staleCheck 0 0x40] with pend := [.release 0 0x40, .staleCheck 0 0x40] } :
          GState).pend.count (.staleCheck 0 a) <
        (st (g (-4) [.staleCheck 0 0x40]) m₀).g.pend.count (.staleCheck 0 a) :=
  check_stale.not_seqCheck (b := 0x40) (by simp [st, g])

/-- **An edge opening the call's release breaks `RelFrame`.** -/
theorem frame_rejected :
    ¬ RelFrame 0 (st (g (-4) []) m₀)
      ⟨{ g (-4) [] with pend := [.release 0 0x40] }, m₁, fun _ => False, fun _ => False⟩ :=
  RelFrame.not_open rfl

/-! ## The final landing -/

namespace Final

/-- A leaf box at `-1`. -/
def lF : List (Nat × Obj) := [(0x40, RelySteps.box (-1))]

def VF : AllocView := ⟨.ofList lF, [], [(0x40, 16)]⟩

/-- Its one reference, the call's record's. -/
def heldF : Nat → Nat := heldOf [(0x40, 1)]

theorem wfF : ∃ rd, VF.WF A rd := by
  obtain ⟨rd, h, hW⟩ := HeapListOK.encodes_within (A := A) (l := lF) (by decide) (by decide)
  refine ⟨rd, h, List.nodup_nil, by simp [VF], by decide, fun b hb => ?_, hW⟩
  have key : ∀ b ∈ VF.blocks, ((LeanHeap.ofList lF b.1).any fun o => decide (o.extent ≤ b.2)) ∧
      (∀ p ∈ lF, p.1 ≠ b.1 → b.1 + b.2 ≤ p.1 ∨ p.1 + p.2.extent ≤ b.1) ∧ ObjAddrOK A b.1 b.2 := by
    decide
  obtain ⟨k1, k2, k3⟩ := key b hb
  unfold AllocView.BlockOK
  refine ⟨?_, fun c oc hc hne => k2 (c, oc) (mem_of_lookup hc) hne, fun q hq => ?_, k3⟩
  · cases hH : LeanHeap.ofList lF b.1 with
    | none => rw [hH] at k1; cases k1
    | some o => rw [hH] at k1; exact ⟨o, hH, by simpa using k1⟩
  · simp [VF] at hq

theorem own_le (q : Nat) : single 0x40 q ≤ heldF q := by
  simp only [single, heldF, heldOf, List.lookup]
  by_cases h : q = 0x40
  · subst h; decide
  · have e : (q == 0x40) = false := beq_false_of_ne h
    simp [e, h]

/-- What the drop can exhaust: the box alone. -/
theorem exhausts_eq {c : Nat} (h : DropExhausts VF.heap 0x40 c) : c = 0x40 := by
  cases h with
  | @mk c _ _ _ ho _ _ _ _ =>
    by_cases e : c = 0x40
    · exact e
    · have hm := mem_of_lookup ho
      simp only [lF, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      exact absurd hm.1 e

theorem preF {rd : ByteReader} (hV : VF.WF A rd) : DropPreGlobal A heldF (single 0x40) [] [] 0x40 VF rd := by
  refine ⟨⟨globalCount_of_check (by decide), fun _ h => by cases h⟩, own_le, by decide,
    DropLedgerOK.nil _ _, hV.dropCountWords rfl, hV.dropFrees fun c hc o ho => ?_⟩
  obtain rfl := exhausts_eq hc
  cases ho
  exact ⟨⟨16, by simp [VF]⟩, by unfold Packable; decide, fun _ _ => by simp [RelySteps.box]⟩

/-- After the drop: nothing. -/
def HF : LeanHeap := .ofList []

theorem delF : Deletion VF.heap 0x40 [0x40] HF where
  nodup := by decide
  head := rfl
  lifo := ⟨1, by decide⟩
  order := by
    intro i hi
    simp only [List.length_singleton, Nat.lt_one_iff] at hi; subst hi
    refine ⟨RelySteps.box (-1), rfl, ?_⟩
    simp [edgesFrom]
    decide
  freed := by
    intro c _
    rfl
  survivors := by
    intro c o hc hcF
    have hm := mem_of_lookup hc
    simp only [lF, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    exact absurd (List.mem_singleton.mpr hm.1) hcF
  absent := fun _ _ => rfl

def VF' : AllocView := { VF with heap := HF, blocks := VF.blocks.filter fun b => b.1 ∉ [0x40] }

theorem bytesF (rd : ByteReader) : DeletionBytes VF.blocks VF.heap HF [0x40] rd rd :=
  ⟨fun _ _ _ _ => rfl, fun _ _ _ _ hc' _ => by simp [HF, LeanHeap.ofList] at hc'⟩

theorem coldF (rd : ByteReader) : DecRefCold 0x40 VF rd (.ok (VF', rd)) :=
  ⟨RelySteps.box (-1), rfl, ⟨[0x40], HF, delF, rfl, bytesF rd⟩⟩

/-- The call's record in flight, the call holding nothing. -/
def sF (rd : ByteReader) (pend : List PendingOp) : RunState :=
  ⟨⟨VF, rd, heldF, [], [], [], [], [], [], pend⟩, fun _ => 0, fun _ => False, fun _ => False⟩

/-- **The final landing**: the record erased, `held` one lower, `mine` as
it is, the box freed. -/
theorem final_ok : ∃ rd, VF.WF A rd ∧ ∃ L₂, OwnRel A 0 hf [] (.final 0x40) (single 0x40) (fun _ => 0)
    (sF rd [.release 0 0x40])
    ⟨{ (sF rd [.release 0 0x40]).g with V := VF', rd := rd, held := fun q => heldF q - single 0x40 q,
        L := [] ++ L₂, pend := [] }, fun _ => 0, fun _ => False, fun _ => False⟩ := by
  obtain ⟨rd, hV⟩ := wfF
  exact ⟨rd, hV, OwnRel.final_avail (o := RelySteps.box (-1)) (List.mem_singleton_self _) rfl
    (by decide) (preF hV) (coldF rd) (GState.callIdle_nil rfl)⟩

/-- **Without the record, no final landing**, the domain and the outcome
as they are. -/
theorem final_no_rec {rd : ByteReader} {c p : Nat → Nat} {s₁ : RunState} :
    ¬ OwnRel A 0 hf [] (.final 0x40) c p (sF rd []) s₁ := fun h => by
  have := h.final_rec
  simp [sF] at this

end Final

end LeanObjectModelTests.OwnRel
