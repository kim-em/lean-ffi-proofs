/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.SplitRuns
import LeanObjectModelTests.ArrayGlobal
import LeanObjectModelTests.OwnApply

/-!
# OP3-2: the writer rules on concrete states

Tests of the OP3-2 trusted definitions (`OwnStepS`'s check and writer
arms, `GRunS.Seq`, `GState.callW`, `GState.keepW`, `GState.callPark`,
`OtherStepT`, `PrimX`) on concrete states. `SplitRuns.lean` already has
the selection tests (`sel_copy_two`: a copy's two outstanding slots are not
selected), the call-writer rejection of an env finish
(`CallWriters.finish_call_rejected`) and the attribution facts
(`Attribution.callW_reuse`, `Attribution.keep_finish`); this file reuses
their fixtures.
-/

namespace LeanObjectModelTests.OP3Writers

open LeanObjectModel

private abbrev A : AddrProfile := .aarch64_va48

/-! ## Two slots settled at once are rejected -/

section TwoSlots

open LeanObjectModelTests.SplitRuns

/-- A copy writer with two outstanding slots settles neither by a
settling step nor by a checked landing: `WriterPre` selects through
`WriterSel`, which takes a copy's one slot alone. -/
example (g g' : GState) (a k t : Nat) :
    ¬ WriterSettle A (wc [0, 1]) a k g g' ∧ ¬ WriterLand A t (wc [0, 1]) a k g g' :=
  ⟨fun h => sel_copy_two k h.1.2.1, fun h => sel_copy_two k h.1.2.1⟩

end TwoSlots

/-! ## An exclusive `copyArray` at `rc = 1` is a whole primitive -/

section Exclusive

open LeanObjectModelTests.ArrayGlobal
open LeanObjectModelTests.GlobalInv (heldOf mem_of_lookup)

/-- `ArrayGlobal`'s `B₃` (rc 1, its element shared at `-1`) as a state. -/
def g₃ : GState := ⟨V₃, rd₃, heldOf hl₃, L₃, [], [], [], [], [], []⟩

/-- The element is shared and live, -/
example : g₃.SharedLive 0x800 := ⟨_, rfl, by decide, by decide⟩

/-- yet the exclusive copy is a `PrimX` copy: its source's count is `1`,
so the elements' counts are not read (`lean_copy_expand_array`'s
exclusive path moves them). -/
theorem copyX_exclusive :
    PrimX A (single 0x500) (single 0xa00) g₃ ((V₃.addObj 0xa00 o₃).freeObj 0x500) rd₃₁
      (L₃ ++ []) := by
  obtain ⟨rd, hV⟩ := wf₃
  exact .copyArray (s := g₃) (own := own₃) (copyPre₃' hV)
    (fun o h => by
      have e : g₃.V.heap 0x500 = some (arr 1 0x800) := rfl
      rw [e] at h; cases h; exact .inl rfl)
    (fun c oc hc => by
      have hm := mem_of_lookup hc
      simp only [l₃, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with e | e <;> cases e <;> decide)
    (fun c oc hc => by
      have hm := mem_of_lookup hc
      simp only [l₃, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with e | e <;> cases e <;> (unfold RcRange; decide))
    run₃ (by simp) (fun _ _ _ => rfl) ⟨_, rfl, fun _ => rfl, fun h => absurd rfl h⟩

end Exclusive

/-! ## An env step on the call's writer: an `OtherStepP`, not an `OtherStepT` -/

section CallWriter

open LeanObjectModelTests.PendingEdge (hf hf_le hl Q gR gF sR finish_step)
open LeanObjectModelTests.GlobalInv (heldOf)
open LeanObjectModelTests.SplitRuns (sF finish_env finish_call_rejected)

/-- A step keeping the view, the ledger and an empty deletion list keeps the
lenders' objects. -/
theorem pendKept_same {g g' : GState} (hV : g'.V = g.V) (hD : g'.D = []) (hL : g'.L = g.L) :
    g.PendKept g' := fun _ _ _ _ o ho =>
  ⟨⟨o, by rw [hV]; exact ho, rfl, id, fun _ => id⟩, by rw [hD]; exact List.not_mem_nil,
    fun _ => by rw [hL]⟩

/-- **The copier's finish is another thread's step** under `OtherStepP`'s
rules, which do not know whose writer it is: the view and ledger are
unchanged, the record is the step's own (`PendStep.finish`). -/
theorem finish_otherP {Ψ : RetPolicy} :
    OtherStepP A Ψ Q (fun _ => False) hf (fun _ => 0) (fun _ => 0) sR sF where
  step := finish_env
  noCallLoan := fun op hl => by cases op with | refGet x y b l => (cases l <;> simp [PendingOp.callLent] at hl; simp [sF, sR, gF, gR]) | _ => simp [PendingOp.callLent] at hl
  notCall := RunState.notCall_of_nil rfl rfl fun q => by
    show 0 + 0 + hf q ≤ heldOf hl q; have := hf_le q; omega
  notPending q := by
    rw [GState.markHeld_nil rfl]
    have e1 : sF.g.pendHeld q = 0 := by simp [GState.pendHeld, sF, gF]
    have e2 : sR.g.L.count (.incPending q) = 0 := by
      simp only [sR, gR, List.nil_append, List.count_replicate]; simp
    rw [e1, e2]
    show 0 + 0 + hf q + 0 + 0 + 0 ≤ heldOf hl q + _
    have := hf_le q; omega
  mine_eq := rfl
  access x hx := by
    rcases hx with hx | hx
    · exact absurd hx (GState.not_changed rfl rfl x)
    · exact absurd hx (Nat.lt_irrefl 0)
  stores x o' y hx hlt := by
    change sR.g.V.heap x = some o' at hx
    rw [hx] at hlt; exact absurd hlt (Nat.lt_irrefl _)
  notHeld x _ _ _ hne := absurd hne (GState.not_changed rfl rfl x)
  visibleGain x o o' y ho ho' hlt _ _ := by
    change sR.g.V.heap x = some o' at ho'
    rw [ho] at ho'; cases ho'; exact absurd hlt (Nat.lt_irrefl _)
  mineTok_eq := rfl
  hfTok_eq := rfl
  tokens _ h := by rcases h with h | h <;> exact h.elim
  staleRule _ _ _ _ hne := absurd rfl hne
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  newReserved _ h := absurd h (GState.not_reserved_nil rfl _)
  writerFrame _ _ hw := by simp [GState.writers, sF, gF] at hw
  callMarks := rfl
  pend_eq := .inr (.inl finish_step)
  pendFrame := pendKept_same rfl rfl rfl

/-- **With the destination the call's, the same step is no `OtherStepT`
step** (`OtherStepT.callWriters`, `SplitRuns.finish_call_rejected`): the
call's writers are finished by the call alone. -/
example {Ψ : RetPolicy} :
    OtherStepP A Ψ Q (fun _ => False) hf (fun _ => 0) (fun _ => 0) sR sF ∧
      ∀ t c p, ¬ OtherStepT A Ψ Q (fun _ => False) t (· = 0x100) hf c p sR sF :=
  ⟨finish_otherP, fun _ _ _ => finish_call_rejected⟩

end CallWriter

/-! ## A check's target: a stable path, or a slot a call writer is ready to test -/

section Check

open LeanObjectModelTests.PendingEdge (l g₀ s₀ W P SA countWord₀ W₀ gS₀)
open LeanObjectModelTests.GlobalInv (heldOf mem_of_lookup)

/-- `PendingEdge`'s state, the call's thread `1`'s passed test on the box
recorded. -/
def sK : RunState := ⟨{ g₀ with pend := .staleCheck 1 0x40 :: P }, fun _ => 0, fun _ => False,
  fun _ => False, none⟩

/-- The test's record: the box at `-2`, shared and unfrozen. -/
theorem check_step : PendStepX A (fun _ => 0) (fun _ => 0) s₀.g sK.g :=
  .staleCheck (o := RelySteps.box (-2)) (by decide) (by decide) List.not_mem_nil rfl countWord₀
    (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- The call holds nothing and no object is persistent: no stable path. -/
theorem not_stable (x : Nat) : ¬ CallStableReach (fun _ => 0) s₀ x := fun h => by
  induction h with
  | root hr =>
    rename_i r
    rcases hr with hr | ⟨⟨o, ho, h0⟩, -⟩
    · exact absurd hr (Nat.lt_irrefl 0)
    · have hm := mem_of_lookup ho
      simp only [l, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with e | e | e | e | e <;> cases e <;> revert h0 <;> decide
  | edge _ _ _ _ ih => exact ih

/-- The copier reaches the box: its source `SA`, which it parks, holds it
(a contrast: the rules ask for a slot ready to test, `EdgeWriter.CheckReady`). -/
theorem copier_reach : g₀.OpReach (.writer W) 0x40 :=
  .edge (y := 0x500) (o := SA) (.root (.inl (by decide))) rfl (by decide) trivial

/-- **With the copier the call's, the check is the call's step**: its target
held by the call writer's outstanding slot `0` (and reached through no fixed
slot, `not_stable`). -/
theorem check_accepted {Ψ : RetPolicy} {Q Qm : Nat → Prop} :
    OwnStepS A Ψ Q Qm 1 (· = 0x100) (fun _ => 0) (fun _ => 0) (fun _ => 0) s₀ sK :=
  .check check_step rfl (.inr ⟨W, List.mem_singleton_self _, rfl,
    ⟨⟨0, List.mem_singleton_self _, by decide⟩, fun _ h => by cases h⟩⟩) rfl rfl rfl
    (GState.callIdle_nil rfl) rfl rfl

/-- **With the copier another thread's, the target is reached by neither**:
no stable path and no call writer, so the check's access premise fails, -/
theorem check_access_rejected :
    ¬ (((∀ w ∈ s₀.g.writers, ¬ (fun _ => False) w.dst) ∧ CallStableReach (fun _ => 0) s₀ 0x40) ∨
      ∃ w ∈ s₀.g.writers, (fun _ => False) w.dst ∧ w.CheckReady s₀.g 0x40) := by
  rintro (⟨-, h⟩ | ⟨_, _, h, _⟩)
  · exact not_stable _ h
  · exact h

/-- **Before its store, the call's copier owes no slot to test**
(`OwnStepS.check`'s writer access): at `PendingEdge.gS₀` the copier `W₀` has
stored nothing, so a check of the box is no writer check of the call's,
though the copier reaches the box through the source it parks
(`early_reach`): a copy stores each slot before its element's increment
(object.cpp:2440-2443). -/
theorem early_reach : gS₀.OpReach (.writer W₀) 0x40 :=
  .edge (y := 0x500) (o := SA) (.root (.inl (by decide))) rfl (by decide) trivial

theorem early_not_ready : ∀ w ∈ gS₀.writers, ¬ w.CheckReady gS₀ 0x40 := by
  rintro w hw ⟨⟨k, hk, -⟩, -⟩
  have e : w = W₀ := by simpa [GState.writers, gS₀, PendingOp.writer?] using hw
  subst e; exact absurd hk List.not_mem_nil

theorem early_check_unowed : ¬ ∃ w ∈ gS₀.writers, (· = 0x100) w.dst ∧ w.CheckReady gS₀ 0x40 :=
  fun ⟨w, hw, _, hr⟩ => early_not_ready w hw hr

/-- **nor, the copier another thread's, an env check** (`OtherStepT.checkAccess`'s
writer disjunct), which the transitive reach (`early_reach`) would admit. -/
theorem early_env_unready :
    ¬ ∃ w ∈ gS₀.writers, ¬ (fun _ => False) w.dst ∧ w.CheckReady gS₀ 0x40 :=
  fun ⟨w, hw, _, hr⟩ => early_not_ready w hw hr

/-- **The parked source itself is no target of the copier's test**: the copier
reaches it (a root, `src_reach`), but no slot holds it (`src_not_ready`). -/
theorem src_reach : g₀.OpReach (.writer W) 0x500 := .root (.inl (by decide))

theorem src_not_ready : ¬ W.CheckReady g₀ 0x500 := by
  rintro ⟨⟨k, hk, he⟩, -⟩
  simp only [W, List.mem_singleton] at hk
  subst hk; revert he; decide

/-- The call holding `0x300` itself, reached through fixed slots. -/
def s₀C : RunState := { s₀ with mine := heldOf [(0x300, 1)] }

theorem copy_direct_reach : CallStableReach (fun _ => 0) s₀C 0x300 := .root (.inl (by decide))

/-- **A direct check of the call's while its copier is in flight is no own
check** (`OwnStepS.check`): the call's thread is inside the copy loop, so
the direct disjunct is closed though the call reaches `0x300` through fixed
slots (`copy_direct_reach`), and no slot holds it. -/
theorem copy_direct_rejected :
    ¬ (((∀ w ∈ s₀C.g.writers, ¬ (· = 0x100) w.dst) ∧ CallStableReach (fun _ => 0) s₀C 0x300) ∨
      ∃ w ∈ s₀C.g.writers, (· = 0x100) w.dst ∧ w.CheckReady s₀C.g 0x300) := by
  rintro (⟨h, -⟩ | ⟨w, hw, -, ⟨k, hk, he⟩, -⟩)
  · exact h W (List.mem_singleton_self _) rfl
  · have e : w = W := by simpa [GState.writers, s₀C, s₀, g₀, P, PendingOp.writer?] using hw
    subst e
    simp only [W, List.mem_singleton] at hk
    subst hk; revert he; decide

/-- **Through a shared ref in the parked source**: another thread's copier
whose source's slot is a shared ref to the box reaches the box
(`refsrc_reach`, through the ref's word), but its test is on the ref, the
slot's word, not the box (`refsrc_not_ready`): reading the box from the ref
is a get window (io.cpp:1531-1545). -/
def srcR : Obj := (⟨-1, 0, 0, Layout.tagArray⟩, .array 1 [0x200])
def dstR : Obj := (⟨1, 0, 0, Layout.tagArray⟩, .array 1 [0x200])
def lX : List (Nat × Obj) :=
  [(0x100, dstR), (0x200, SplitRuns.refO 0x40), (0x40, RelySteps.box (-1)), (0x500, srcR)]
def WX : EdgeWriter := ⟨0x100, .copy 0x500, 1, 1, [0]⟩
def gX : GState :=
  ⟨⟨.ofList lX, [], []⟩, fun _ => none, fun _ => 0, [], [], [], [], [], [], [.writer WX]⟩

theorem refsrc_reach : gX.OpReach (.writer WX) 0x40 :=
  .edge (y := 0x200) (o := SplitRuns.refO 0x40)
    (.edge (y := 0x500) (o := srcR) (.root (.inl (by decide))) rfl (by decide) trivial)
    rfl (by decide) trivial

theorem refsrc_not_ready : ¬ WX.CheckReady gX 0x40 := by
  rintro ⟨⟨k, hk, he⟩, -⟩
  simp only [WX, List.mem_singleton] at hk
  subst hk; revert he; decide

/-- **With the copier another thread's, its check meets `OtherStepT.checkAccess`**:
the opened record's target is the box, which the copier's owed slot `0` holds
(`EdgeWriter.CheckReady`), a writer whose destination is not the call's.
So the rule admits a real copier's element increment. -/
theorem env_check_access : ∀ t' a,
    s₀.g.pend.count (.staleCheck t' a) < sK.g.pend.count (.staleCheck t' a) →
    OtherStableReach (fun _ => 0) s₀ a ∨
      ∃ w ∈ s₀.g.writers, ¬ (fun _ => False) w.dst ∧ w.CheckReady s₀.g a := fun t' a h => by
  have e : PendingOp.staleCheck t' a = .staleCheck 1 0x40 := Classical.byContradiction fun hne => by
    have hb : (PendingOp.staleCheck 1 0x40 == PendingOp.staleCheck t' a) = false :=
      beq_false_of_ne (Ne.symm hne)
    have hc : sK.g.pend.count (.staleCheck t' a) = s₀.g.pend.count (.staleCheck t' a) := by
      show (PendingOp.staleCheck 1 0x40 :: P).count _ = P.count _
      rw [List.count_cons, hb]; simp
    omega
  cases e
  exact .inr ⟨W, List.mem_singleton_self _, fun h => h,
    ⟨⟨0, List.mem_singleton_self _, by decide⟩, fun _ h => by cases h⟩⟩

/-- and the record is no writer arm's either (`OwnStepS.writer`'s `own`: the
records it changes are call writers'). -/
theorem writer_own_rejected : ¬ ∀ op, sK.g.pend.count op ≠ s₀.g.pend.count op →
    ∃ w, op = .writer w ∧ (fun _ => False) w.dst := fun h => by
  obtain ⟨_, e, -⟩ := h (.staleCheck 1 0x40) (by decide)
  cases e

/-- **So the recorded check is no own step at all** with the copier another
thread's: every arm but `check`, `land` and the writer arms keeps the
operations in flight; `check`'s access fails, `land` retires a record not in
flight, the writer arms need a call writer. -/
theorem check_rejected {Ψ : RetPolicy} {Q Qm : Nat → Prop} {c p : Nat → Nat} :
    ¬ OwnStepS A Ψ Q Qm 1 (fun _ => False) (fun _ => 0) c p s₀ sK := fun h => by
  have hne : sK.g.pend ≠ s₀.g.pend := by decide
  cases h with
  | prim step => exact hne step.2.2.2.2.2.2.2.2
  | alloc =>
    rename_i hp _ _
    exact hne hp
  | update step => exact hne step.pend
  | thunk =>
    rename_i hp _ _
    exact hne hp
  | refx h => exact hne h.pend
  | walk step => exact hne step.pend_eq
  | @check a step rec access =>
    have ha : a = 0x40 := by
      have e : PendingOp.staleCheck 1 0x40 :: P = .staleCheck 1 a :: P := rec
      injection e with e₁; injection e₁ with _ e₂; exact e₂.symm
    subst ha
    exact check_access_rejected access
  | land step =>
    have h1 := step.1
    revert h1; simp [s₀, g₀, P]
  | staleSkip step => exact hne step.pend
  | writer step own => exact writer_own_rejected own
  | writerSettle step own => exact own
  | writerLand step own => exact own
  | get h => rcases h.phase with ⟨-, e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ <;> cases e

end Check

/-! ## Conservation through the call's own fill writer

`lean_mk_array(n, v)` at `n = 1` by the call: its fresh array `0x100`
(`PendingEdge.R₀`) and the fill argument `0x300` both the call's (another
thread holds the empty shared array `0x500`, the source of the reuse run's
copier below). The start parks them (`mine` down, `callPark` up), the store
moves the argument in (`held` and `callPark` down by one at `0x300`, `mine`
unchanged) and the finish returns the array to the call. The steps are
stated for any attribution `cw` that is the destination's, as the reuse
run's `GRunS.Seq` gives it. -/

section Conserve

open LeanObjectModelTests.PendingEdge (R₀)
open LeanObjectModelTests.ArrayGlobal (leaf)
open LeanObjectModelTests.GlobalInv (heldOf mem_of_lookup)

/-- The array filled. -/
def DF : Obj := (R₀.1, .array 1 [0x300])

/-- Another thread's empty shared array (capacity 1: the old copier's
destination, at capacity 1, a non-expanding copy of it). -/
def SE : Obj := (⟨-1, 0, 0, Layout.tagArray⟩, .array 1 [])

def lE : List (Nat × Obj) := [(0x100, R₀), (0x300, leaf 1), (0x500, SE)]

def lF : List (Nat × Obj) := [(0x100, DF), (0x300, leaf 1), (0x500, SE)]

def hlE : List (Nat × Nat) := [(0x100, 1), (0x300, 1), (0x500, 1)]

/-- The call's references: the array and the argument. -/
def mineE : Nat → Nat := heldOf [(0x100, 1), (0x300, 1)]

def VE : AllocView := ⟨.ofList lE, [], [(0x100, 32), (0x300, 8), (0x500, 32)]⟩

/-- The fill writer: one slot, the pointer `0x300`. -/
def Wf : EdgeWriter := ⟨0x100, .fill 0x300, 1, 0, []⟩

/-- After the start: the size word written. -/
def rdE₁ : ByteReader := fun x => if 0x108 ≤ x ∧ x < 0x110 then readerOf lF x else readerOf lE x

def gE₀ : GState := ⟨VE, readerOf lE, heldOf hlE, [], [], [], [], [], [], []⟩

def gE₁ : GState := { gE₀ with rd := rdE₁, pend := [.writer Wf] }

def gE₂ : GState :=
  { gE₁ with V := { VE with heap := VE.heap.set 0x100 (R₀.1, .array 1 ([] ++ [0x300])) },
             rd := readerOf lF,
             held := fun q => heldOf hlE q - if Wf.movesIn 0x300 && q == 0x300 then 1 else 0,
             pend := [.writer (Wf.stored 0x300)] }

def gE₃ : GState := { gE₂ with pend := [] }

/-- The fresh array and the filled one differ in the size word and the
slot alone. -/
theorem lF_lE {x : Nat} (h1 : ¬ (0x108 ≤ x ∧ x < 0x110)) (h2 : x < 0x118 ∨ 0x120 ≤ x) :
    readerOf lF x = readerOf lE x := by
  by_cases hx : 0x100 ≤ x ∧ x < 0x120
  · have key : ∀ k < 32, ¬ (8 ≤ k ∧ k < 16) → (k < 24 ∨ 32 ≤ k) →
        readerOf lF (0x100 + k) = readerOf lE (0x100 + k) := by decide
    have e : x = 0x100 + (x - 0x100) := by omega
    rw [e]; exact key _ (by omega) (by omega) (by omega)
  · have hR : R₀.encode.length = 24 := by decide
    have hD : DF.encode.length = 32 := by decide
    have hn : ¬ (0x100 ≤ x ∧ x < 0x100 + 32) := by omega
    have hn' : ¬ (0x100 ≤ x ∧ x < 0x100 + 24) := by omega
    simp only [readerOf, lF, lE, List.find?_cons, hR, hD, hn, hn', decide_false]

theorem start_f : PendStepX A (fun _ => 0) (fun _ => 0) gE₀ gE₁ :=
  .start (w := Wf) (h := R₀.1) (cap := 1) rfl rfl rfl
    ⟨readerOf lE, fun _ _ => rfl, by decide⟩ rfl (by decide) List.not_mem_nil
    (fun h => GState.not_reserved_nil rfl _ h) rfl (fun _ => rfl) (fun _ h => nomatch h)
    (fun _ h => nomatch h) (fun _ h => nomatch h)
    (fun v hv _ => by cases hv; exact ⟨by decide, List.not_mem_nil, rfl⟩)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (fun x hx => by
      show rdE₁ x = readerOf lE x
      unfold rdE₁
      rw [ite_eq_right (by simp only [Layout.offSize, Wf] at hx; omega)])
    (by decide)

theorem store_f : PendStepX A (fun q => if Wf.movesIn 0x300 && q == 0x300 then 1 else 0) (fun _ => 0)
    gE₁ gE₂ :=
  .store (w := Wf) (h := R₀.1) (cap := 1) (xs := []) (a := 0x300) (List.mem_singleton_self _)
    (by decide) rfl rfl (fun _ e => by cases e) (fun _ e => by cases e; rfl)
    (fun _ => ⟨List.not_mem_nil, rfl⟩) (fun _ => by decide) rfl rfl (by decide) rfl rfl rfl rfl rfl
    (by decide)
    (fun x hx => by
      simp only [Wf, Layout.arrayDataOff] at hx
      show readerOf lF x = rdE₁ x
      unfold rdE₁
      by_cases h : 0x108 ≤ x ∧ x < 0x110
      · rw [ite_eq_left h]
      · rw [ite_eq_right h]; exact lF_lE h (by omega))
    (by decide) List.not_mem_nil rfl (by decide) (fun h => absurd h (by decide))

theorem finish_f : PendStepX A (fun _ => 0) (fun _ => 0) gE₂ gE₃ :=
  .finish (w := Wf.stored 0x300) (o := DF) (List.mem_singleton_self _) rfl rfl rfl (by decide)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide)

/-- The call's references at each state: both objects, then (parked)
none, none, then the array. -/
def sE₀ : RunState := ⟨gE₀, mineE, fun _ => False, fun _ => False, none⟩
def sE₁ : RunState := ⟨gE₁, fun _ => 0, fun _ => False, fun _ => False, none⟩
def sE₂ : RunState := ⟨gE₂, fun _ => 0, fun _ => False, fun _ => False, none⟩
def sE₃ : RunState := ⟨gE₃, heldOf [(0x100, 1)], fun _ => False, fun _ => False, none⟩

variable {cw : Nat → Prop} [DecidablePred cw]

/-- The call writer's parked references at each state. -/
theorem park₀ (q : Nat) : gE₀.callPark cw q = 0 := by
  simp [GState.callPark, GState.writers, gE₀]

theorem park₁ (hcw : ∀ d, cw d ↔ d = 0x100) (q : Nat) :
    gE₁.callPark cw q = (if q = 0x100 then 1 else 0) + if q = 0x300 then 1 else 0 := by
  simp [GState.callPark, GState.writers, gE₁, PendingOp.writer?, Wf, EdgeWriter.parked, IsScalar, hcw]

theorem park₂ (hcw : ∀ d, cw d ↔ d = 0x100) (q : Nat) :
    gE₂.callPark cw q = if q = 0x100 then 1 else 0 := by
  simp [GState.callPark, GState.writers, gE₂, gE₁, PendingOp.writer?, Wf, EdgeWriter.parked,
    EdgeWriter.stored, EdgeWriter.owes, EdgeWriter.movesIn, IsScalar, hcw]

theorem park₃ (q : Nat) : gE₃.callPark cw q = 0 := by
  simp [GState.callPark, GState.writers, gE₃]

theorem mineE_eq (q : Nat) : mineE q = (if q = 0x100 then 1 else 0) + if q = 0x300 then 1 else 0 := by
  by_cases a : q = 0x100
  · subst a; decide
  by_cases b : q = 0x300
  · subst b; decide
  simp [mineE, heldOf, List.lookup, beq_false_of_ne a, beq_false_of_ne b, a, b]

omit [DecidablePred cw] in
/-- A step changing only records of writers at `0x100` is the call writer's. -/
theorem own_of (hcw : ∀ d, cw d ↔ d = 0x100) {l l' : List PendingOp}
    (h : ∀ op ∈ l ++ l', ∃ w, op = .writer w ∧ w.dst = 0x100) :
    ∀ op, l'.count op ≠ l.count op → ∃ w, op = .writer w ∧ cw w.dst := by
  intro op hne
  by_cases hm : op ∈ l ++ l'
  · obtain ⟨w, e, hd⟩ := h op hm
    exact ⟨w, e, (hcw _).2 hd⟩
  · simp only [List.mem_append, not_or] at hm
    rw [List.count_eq_zero_of_not_mem hm.1, List.count_eq_zero_of_not_mem hm.2] at hne
    exact absurd rfl hne

/-- **The start**: `mine` gives the parked references to `callPark`. -/
theorem own_start {Ψ : RetPolicy} {Qm : Nat → Prop} (hcw : ∀ d, cw d ↔ d = 0x100) :
    OwnStepS A Ψ (fun _ => False) Qm 1 cw (fun _ => 0) (fun _ => 0) (fun _ => 0) sE₀ sE₁ :=
  .writer start_f (own_of hcw fun op hop => by
      simp only [sE₀, sE₁, gE₀, gE₁, List.nil_append, List.mem_singleton] at hop
      exact ⟨_, hop, rfl⟩)
    (fun q => by
      show 0 + gE₁.callPark _ q ≤ mineE q + gE₀.callPark _ q + 0
      rw [park₁ hcw, park₀, mineE_eq]; omega)
    (fun _ _ _ h => h)
    (fun w _ hw _ _ _ => by
      obtain rfl : w = Wf := by simpa [sE₁, gE₁] using hw
      exact ⟨R₀.1, rfl, rfl⟩)
    (funext fun q => by
      show 0 = mineE q + gE₀.callPark _ q + 0 - 0 - gE₁.callPark _ q
      rw [park₁ hcw, park₀, mineE_eq]; omega)
    (fun _ h => by
      rcases h with h | h
      · exact absurd rfl h
      · exact absurd h (Nat.lt_irrefl 0))
    (fun _ _ h => h.elim) rfl rfl (GState.callIdle_nil rfl) rfl rfl

/-- **The store**: the argument's reference moves into the slot. `held`
and `callPark` drop by one at `0x300`; `mine` stays. -/
theorem own_store {Ψ : RetPolicy} {Qm : Nat → Prop} (hcw : ∀ d, cw d ↔ d = 0x100) :
    OwnStepS A Ψ (fun _ => False) Qm 1 cw (fun _ => 0)
      (fun q => if Wf.movesIn 0x300 && q == 0x300 then 1 else 0) (fun _ => 0) sE₁ sE₂ :=
  .writer store_f (own_of hcw fun op hop => by
      simp only [sE₁, sE₂, gE₁, gE₂, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at hop
      rcases hop with rfl | rfl
      · exact ⟨_, rfl, rfl⟩
      · exact ⟨_, rfl, rfl⟩)
    (fun q => by
      show (if Wf.movesIn 0x300 && q == 0x300 then 1 else 0) + gE₂.callPark _ q ≤
        0 + gE₁.callPark _ q + 0
      rw [park₁ hcw, park₂ hcw]
      by_cases a : q = 0x300
      · subst a; decide
      · have : (q == 0x300) = false := beq_false_of_ne a
        simp only [this, Bool.and_false, Bool.false_eq_true, ite_false, a]; split <;> omega)
    (fun _ _ _ h => h)
    (fun w _ hw _ hc _ => by
      obtain rfl : w = Wf.stored 0x300 := by simpa [sE₂, gE₂] using hw
      exact absurd hc (by decide))
    (funext fun q => by
      show 0 = 0 + gE₁.callPark _ q + 0 - (if Wf.movesIn 0x300 && q == 0x300 then 1 else 0) -
        gE₂.callPark _ q
      rw [park₁ hcw, park₂ hcw]
      by_cases a : q = 0x300
      · subst a; decide
      · have : (q == 0x300) = false := beq_false_of_ne a
        simp only [this, Bool.and_false, Bool.false_eq_true, ite_false, a]; split <;> omega)
    (fun x h => by
      rcases h with h | h
      · by_cases e : x = 0x100
        · subst e
          exact .inr (.inr ⟨Wf, List.mem_singleton_self _, (hcw _).2 rfl, .root (.inl (by decide))⟩)
        · exact absurd (by simp [sE₂, gE₂, sE₁, gE₁, gE₀, LeanHeap.set, e]) h
      · exact absurd h (Nat.lt_irrefl 0))
    (fun _ _ h => h.elim) rfl rfl (GState.callIdle_nil rfl) rfl rfl

/-- **The finish**: the array back to the call. -/
theorem own_finish {Ψ : RetPolicy} {Qm : Nat → Prop} (hcw : ∀ d, cw d ↔ d = 0x100) :
    OwnStepS A Ψ (fun _ => False) Qm 1 cw (fun _ => 0) (fun _ => 0) (fun _ => 0) sE₂ sE₃ :=
  .writer finish_f (own_of hcw fun op hop => by
      simp only [sE₂, sE₃, gE₂, gE₃, List.append_nil, List.mem_singleton] at hop
      exact ⟨_, hop, rfl⟩)
    (fun q => by
      show 0 + gE₃.callPark _ q ≤ 0 + gE₂.callPark _ q + 0
      rw [park₂ hcw, park₃]; omega)
    (fun _ h => by simp [GState.writers, sE₃, gE₃] at h)
    (fun _ _ hw => by simp [sE₃, gE₃] at hw)
    (funext fun q => by
      show heldOf [(0x100, 1)] q = 0 + gE₂.callPark _ q + 0 - 0 - gE₃.callPark _ q
      rw [park₂ hcw, park₃]
      by_cases a : q = 0x100
      · subst a; decide
      · simp [heldOf, a])
    (fun _ h => by
      rcases h with h | h
      · exact absurd rfl h
      · exact absurd h (Nat.lt_irrefl 0))
    (fun _ _ h => h.elim) rfl rfl (GState.callIdle_nil rfl) rfl rfl

/-- **`mine + callPark` is conserved** as the writer arm's `mine` formula
gives it: across the start and the finish exactly; across the store it
drops by the one reference the slot takes (`c`), at `0x300`, where `held`
drops too, `mine` itself unchanged. -/
example (hcw : ∀ d, cw d ↔ d = 0x100) :
    (∀ q, sE₁.mine q + gE₁.callPark cw q = sE₀.mine q + gE₀.callPark cw q) ∧
    (∀ q, sE₂.mine q = sE₁.mine q) ∧
    gE₂.callPark cw 0x300 + 1 = gE₁.callPark cw 0x300 ∧
    gE₂.held 0x300 + 1 = gE₁.held 0x300 ∧
    (∀ q, q ≠ 0x300 → gE₂.callPark cw q = gE₁.callPark cw q ∧ gE₂.held q = gE₁.held q) ∧
    (∀ q, sE₃.mine q + gE₃.callPark cw q = sE₂.mine q + gE₂.callPark cw q) := by
  refine ⟨fun q => ?_, fun _ => rfl, by rw [park₁ hcw, park₂ hcw]; decide, by decide,
    fun q hq => ?_, fun q => ?_⟩
  · show 0 + _ = mineE q + _
    rw [park₁ hcw, park₀, mineE_eq]; omega
  · rw [park₁ hcw, park₂ hcw]
    have : (q == 0x300) = false := beq_false_of_ne hq
    refine ⟨by simp [hq], ?_⟩
    show heldOf hlE q - (if Wf.movesIn 0x300 && q == 0x300 then 1 else 0) = heldOf hlE q
    simp [this]
  · show heldOf [(0x100, 1)] q + _ = 0 + _
    rw [park₂ hcw, park₃]
    by_cases a : q = 0x100
    · subst a; decide
    · simp [heldOf, a]

end Conserve

/-! ## When a writer's test can happen (`EdgeWriter.CheckReady`)

`lean_mk_array(n, v)` stores all `n` slots and then increments `v` once
(object.cpp:2410-2420): a fill's check is ready at its last store
(`fill_ready`, and at a later chunk, `fill_chunk_ready`), not before
(`fill_early_not_ready`), where neither of `OwnStepS.check`'s disjuncts
admits it even with `v` reached through fixed slots (`fill_early_rejected`);
a fill of one owes nothing (`fill_one_not_ready`). A fill starts on an empty
array of exactly its size (`lean_alloc_array(sz, sz)`): another thread's at a
larger capacity is a `PendStepX.start` step (`start_wide`, the documented
widening of the rely), the call's is not (`own_wide_rejected`). -/

section Ready

open LeanObjectModelTests.PendingEdge (R₀)
open LeanObjectModelTests.GlobalInv (heldOf)
open LeanObjectModelTests.ArrayGlobal (leaf)

/-- A fill of three at `0x100` of the shared box `0x40`, `n` slots stored. -/
def fillO (n : Nat) : Obj := (⟨1, 0, 0, Layout.tagArray⟩, .array 3 (List.replicate n 0x40))

/-- After two stores (slot 0 took the argument's reference; slot 1 owed), -/
def WF₂ : EdgeWriter := ⟨0x100, .fill 0x40, 3, 2, [1]⟩
/-- and after three. -/
def WF₃ : EdgeWriter := ⟨0x100, .fill 0x40, 3, 3, [1, 2]⟩

def gF (n : Nat) (w : EdgeWriter) : GState :=
  ⟨⟨.ofList [(0x100, fillO n), (0x40, RelySteps.box (-2))], [], []⟩, fun _ => none,
    heldOf [(0x40, 1), (0x100, 1)], [], [], [], [], [], [], [.writer w]⟩

theorem fill_ready : WF₃.CheckReady (gF 3 WF₃) 0x40 :=
  ⟨⟨1, by decide, by decide⟩, fun _ _ => rfl⟩

/-- `CheckReady` with the writer's owed slots partly settled (a fill of three
settles both at once; a fill above `LEAN_RC_INC_MAX + 1` slots settles in
chunks, each tested at the full cursor). -/
theorem fill_chunk_ready :
    ({ WF₃ with out := [2] } : EdgeWriter).CheckReady (gF 3 { WF₃ with out := [2] }) 0x40 :=
  ⟨⟨2, by decide, by decide⟩, fun _ _ => rfl⟩

theorem fill_early_not_ready : ¬ WF₂.CheckReady (gF 2 WF₂) 0x40 :=
  fun h => absurd (h.2 0x40 rfl) (by decide)

/-- The call holding the box itself. -/
def sF₂ : RunState := ⟨gF 2 WF₂, heldOf [(0x40, 1)], fun _ => False, fun _ => False, none⟩

theorem fill_v_stable : CallStableReach (fun _ => 0) sF₂ 0x40 := .root (.inl (by decide))

/-- **A fill's check after two stores of three is no own check**: the
direct disjunct is closed while the call's fill is in flight, though the
call reaches `v` through fixed slots (`fill_v_stable`), and the fill is not
ready. -/
theorem fill_early_rejected :
    ¬ (((∀ w ∈ sF₂.g.writers, ¬ (· = 0x100) w.dst) ∧ CallStableReach (fun _ => 0) sF₂ 0x40) ∨
      ∃ w ∈ sF₂.g.writers, (· = 0x100) w.dst ∧ w.CheckReady sF₂.g 0x40) := by
  rintro (⟨h, -⟩ | ⟨w, hw, -, hr⟩)
  · exact h WF₂ (List.mem_singleton_self _) rfl
  · have e : w = WF₂ := by simpa [GState.writers, sF₂, gF, PendingOp.writer?] using hw
    subst e; exact fill_early_not_ready hr

/-- and its check after the third store is (`OwnStepS.check`'s writer disjunct). -/
theorem fill_access :
    ∃ w ∈ (gF 3 WF₃).writers, (· = 0x100) w.dst ∧ w.CheckReady (gF 3 WF₃) 0x40 :=
  ⟨WF₃, List.mem_singleton_self _, rfl, fill_ready⟩

/-- **A fill of one owes nothing**: its one slot takes the argument's
reference (`lean_mk_array` at `sz = 1` increments nothing). -/
theorem fill_one_not_ready : ¬ (Wf.stored 0x300).CheckReady gE₂ 0x300 := by
  rintro ⟨⟨k, hk, -⟩, -⟩
  have : (Wf.stored 0x300).out = [] := by decide
  rw [this] at hk; exact absurd hk List.not_mem_nil

/-- The fill's start on an empty array of capacity 2. -/
def R₂ : Obj := (R₀.1, .array 2 [])
def lW : List (Nat × Obj) := [(0x100, R₂), (0x300, leaf 1), (0x500, SE)]
def lW₁ : List (Nat × Obj) := [(0x100, (R₀.1, .array 2 [0x300])), (0x300, leaf 1), (0x500, SE)]
def VW : AllocView := ⟨.ofList lW, [], [(0x100, 32), (0x300, 8), (0x500, 32)]⟩
def rdW : ByteReader := fun x => if 0x108 ≤ x ∧ x < 0x110 then readerOf lW₁ x else readerOf lW x
def gW₀ : GState := ⟨VW, readerOf lW, heldOf hlE, [], [], [], [], [], [], []⟩
def gW₁ : GState := { gW₀ with rd := rdW, pend := [.writer Wf] }

/-- **Another thread's fill at a larger capacity is a `PendStepX.start` step** (its
`w.size ≤ cap`; the rely's documented widening, docs/TRUST.md), -/
theorem start_wide : PendStepX A (fun _ => 0) (fun _ => 0) gW₀ gW₁ :=
  .start (w := Wf) (h := R₀.1) (cap := 2) rfl rfl rfl
    ⟨readerOf lW, fun _ _ => rfl, by decide⟩ rfl (by decide) List.not_mem_nil
    (fun h => GState.not_reserved_nil rfl _ h) rfl (fun _ => rfl) (fun _ h => nomatch h)
    (fun _ h => nomatch h) (fun _ h => nomatch h)
    (fun v hv _ => by cases hv; exact ⟨by decide, List.not_mem_nil, rfl⟩)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (fun x hx => by
      show rdW x = readerOf lW x
      unfold rdW
      rw [ite_eq_right (by simp only [Layout.offSize, Wf] at hx; omega)])
    (by decide)

/-- **the call's is not** (`OwnStepS.writer`'s `fillCap`): `lean_mk_array`
allocates exactly the fill's size. -/
theorem own_wide_rejected :
    ¬ ∀ w v, .writer w ∈ gW₁.pend → .writer w ∉ gW₀.pend → w.cursor = 0 →
      w.op = .fill v → ∃ h, h.other = 0 ∧ gW₀.V.heap w.dst = some (h, .array w.size []) := fun h => by
  obtain ⟨_, -, e⟩ := h Wf 0x300 (List.mem_singleton_self _) List.not_mem_nil rfl rfl
  have e' : LeanHeap.ofList lW 0x100 = some R₂ := rfl
  change LeanHeap.ofList lW 0x100 = _ at e
  rw [e'] at e
  simp [R₂, Wf] at e

/-! ### The fill of three, step by step

`lean_mk_array(3, v)` by the call, `v` the shared, unfrozen box `0x40`
(`-1`): its writer's start on the fresh array (`WA0`: the array's
reference and `v`'s parked), three stores (`own_storeA0`, `own_storeA1`, `own_storeA2`; the first moves
`v`'s reference into slot 0, the others owe an increment each), the test
of `v` once every slot is stored (`own_checkA`, `OwnStepS.check` through
`EdgeWriter.CheckReady`), and its add landing in the writer, both owed
slots at once (`own_landA`, `OwnStepS.writerLand`): the tightened rules
admit the runtime's run end to end, from its start at the fill's exact
capacity (`own_startA`, `OwnStepS.writer`'s `fillCap`) to its finish
(`own_finishA`). -/

open LeanObjectModelTests.GlobalInv (globalCount_of_check)
open LeanObjectModelTests.RelySteps (setRcBytes setRcBytes_writes setRcBytes_at)

def WA0 : EdgeWriter := ⟨0x100, .fill 0x40, 3, 0, []⟩
def WA1 : EdgeWriter := ⟨0x100, .fill 0x40, 3, 1, []⟩
def WA2 : EdgeWriter := ⟨0x100, .fill 0x40, 3, 2, [1]⟩

theorem WA3_eq : WF₃ = WA2.stored 0x40 := by decide

def lA (n : Nat) : List (Nat × Obj) := [(0x40, RelySteps.box (-1)), (0x100, fillO n)]

/-- The bytes after the start (its size word 3 written) with `n` slots stored. -/
def rdA (n : Nat) : ByteReader := fun x =>
  if 0x118 + 8 * n ≤ x ∧ x < 0x130 then none else readerOf (lA 3) x

def VA0 : AllocView := ⟨.ofList (lA 0), [], [(0x40, 16), (0x100, 48)]⟩

def hA0 : Nat → Nat := heldOf [(0x40, 1), (0x100, 1)]

def gA0 : GState := ⟨VA0, rdA 0, hA0, [], [], [], [], [], [], [.writer WA0]⟩
def gA1 : GState :=
  ⟨{ VA0 with heap := VA0.heap.set 0x100 ((fillO 0).1, .array 3 (List.replicate 0 0x40 ++ [0x40])) },
    rdA 1, fun q => hA0 q - if WA0.movesIn 0x40 && q == 0x40 then 1 else 0, [], [], [], [], [], [],
    [.writer WA1]⟩
def gA2 : GState :=
  ⟨{ gA1.V with heap := gA1.V.heap.set 0x100 ((fillO 0).1, .array 3 (List.replicate 1 0x40 ++ [0x40])) },
    rdA 2, fun q => gA1.held q - if WA1.movesIn 0x40 && q == 0x40 then 1 else 0,
    [.edgeInc 0x100 0x40], [], [], [], [], [], [.writer WA2]⟩
def gA3 : GState :=
  ⟨{ gA2.V with heap := gA2.V.heap.set 0x100 ((fillO 0).1, .array 3 (List.replicate 2 0x40 ++ [0x40])) },
    rdA 3, fun q => gA2.held q - if WA2.movesIn 0x40 && q == 0x40 then 1 else 0,
    [.edgeInc 0x100 0x40, .edgeInc 0x100 0x40], [], [], [], [], [], [.writer WF₃]⟩

theorem rdA_frame (n : Nat) :
    WritesOnly (rdA n) (rdA (n + 1)) (0x100 + Layout.arrayDataOff + 8 * n) 8 := fun x hx => by
  simp only [Layout.arrayDataOff] at hx
  unfold rdA
  by_cases h1 : 0x118 + 8 * (n + 1) ≤ x ∧ x < 0x130 <;>
    by_cases h2 : 0x118 + 8 * n ≤ x ∧ x < 0x130 <;> simp only [h1, h2, ↓reduceIte] <;>
    first | rfl | (exfalso; omega)

theorem storeA0 : PendStepX A (fun q => if WA0.movesIn 0x40 && q == 0x40 then 1 else 0) (fun _ => 0)
    gA0 gA1 :=
  .store (w := WA0) (h := (fillO 0).1) (cap := 3) (xs := List.replicate 0 0x40) (a := 0x40)
    (List.mem_singleton_self _) (by decide) rfl (by decide) (fun _ e => by cases e)
    (fun _ e => by cases e; rfl) (fun _ => ⟨List.not_mem_nil, rfl⟩) (fun _ => by decide) rfl rfl
    (by decide) rfl rfl rfl rfl rfl (by decide) (rdA_frame 0) (by decide) List.not_mem_nil rfl
    (by decide) (fun h => absurd h (by decide))

theorem storeA1 : PendStepX A (fun q => if WA1.movesIn 0x40 && q == 0x40 then 1 else 0) (fun _ => 0)
    gA1 gA2 :=
  .store (w := WA1) (h := (fillO 0).1) (cap := 3) (xs := List.replicate 1 0x40) (a := 0x40)
    (List.mem_singleton_self _) (by decide) rfl (by decide) (fun _ e => by cases e)
    (fun _ e => by cases e; rfl) (fun _ => ⟨List.not_mem_nil, rfl⟩) (fun h => absurd h (by decide))
    rfl rfl (by decide) rfl rfl rfl rfl rfl (by decide) (rdA_frame 1) (by decide) List.not_mem_nil
    rfl (by decide) (fun _ => ⟨0x100, .inl rfl, _, rfl, by decide⟩)

theorem storeA2 : PendStepX A (fun q => if WA2.movesIn 0x40 && q == 0x40 then 1 else 0) (fun _ => 0)
    gA2 gA3 :=
  .store (w := WA2) (h := (fillO 0).1) (cap := 3) (xs := List.replicate 2 0x40) (a := 0x40)
    (List.mem_singleton_self _) (by decide) rfl (by decide) (fun _ e => by cases e)
    (fun _ e => by cases e; rfl) (fun _ => ⟨List.not_mem_nil, rfl⟩) (fun h => absurd h (by decide))
    rfl rfl (by decide) rfl rfl rfl rfl rfl (by decide) (rdA_frame 2) (by decide) List.not_mem_nil
    rfl (by decide) (fun _ => ⟨0x100, .inl rfl, _, rfl, by decide⟩)

/-- The call writer's parked references: the array's and, before the first
store, `v`'s. -/
theorem parkA {g : GState} {w : EdgeWriter} (hp : g.pend = [.writer w]) (hd : w.dst = 0x100) (q : Nat) :
    g.callPark (· = 0x100) q = w.parked q := by
  simp [GState.callPark, GState.writers, hp, PendingOp.writer?, hd]

theorem pkA0 (q : Nat) : WA0.parked q = (if q = 0x100 then 1 else 0) + if q = 0x40 then 1 else 0 := by
  by_cases a : q = 0x100
  · subst a; decide
  by_cases b : q = 0x40
  · subst b; decide
  simp [WA0, EdgeWriter.parked, a, b]

theorem pkA {w : EdgeWriter} (hw : w = WA1 ∨ w = WA2 ∨ w = WF₃) (q : Nat) :
    w.parked q = if q = 0x100 then 1 else 0 := by
  rcases hw with rfl | rfl | rfl <;> by_cases a : q = 0x100 <;>
    simp [WA1, WA2, WF₃, EdgeWriter.parked, a]

def rA (g : GState) : RunState := ⟨g, fun _ => 0, fun _ => False, fun _ => False, none⟩

/-- Before the start: the call holds the fresh empty array (capacity 3,
unmarked, its size word 0) and `v`. -/
def rdAS : ByteReader := fun x => if 0x108 ≤ x ∧ x < 0x110 then readerOf (lA 0) x else rdA 0 x

def gAS : GState := ⟨VA0, rdAS, hA0, [], [], [], [], [], [], []⟩

theorem startA : PendStepX A (fun _ => 0) (fun _ => 0) gAS gA0 :=
  .start (w := WA0) (h := (fillO 0).1) (cap := 3) rfl rfl rfl ⟨rdAS, fun _ _ => rfl, by decide⟩ rfl
    (by decide) List.not_mem_nil (fun h => GState.not_reserved_nil rfl _ h) rfl (fun _ => rfl)
    (fun _ h => nomatch h) (fun _ h => nomatch h) (fun _ h => nomatch h)
    (fun v hv _ => by cases hv; exact ⟨by decide, List.not_mem_nil, rfl⟩)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (fun x hx => by
      show rdA 0 x = rdAS x
      unfold rdAS
      rw [ite_eq_right (by simp only [Layout.offSize, WA0] at hx; omega)])
    (by decide)

theorem hA0_eq (q : Nat) : hA0 q = (if q = 0x100 then 1 else 0) + if q = 0x40 then 1 else 0 := by
  by_cases a : q = 0x100
  · subst a; decide
  by_cases b : q = 0x40
  · subst b; decide
  simp [hA0, heldOf, List.lookup, beq_false_of_ne a, beq_false_of_ne b, a, b]

theorem parkAS (q : Nat) : gAS.callPark (· = 0x100) q = 0 := by
  simp [GState.callPark, GState.writers, gAS]

/-- **The start, at the fill's exact capacity** (`OwnStepS.writer`'s
`fillCap` used: capacity 3, unmarked): the array's and `v`'s references
parked. -/
theorem own_startA {Ψ : RetPolicy} {Qm : Nat → Prop} :
    OwnStepS A Ψ (fun _ => False) Qm 1 (· = 0x100) (fun _ => 0) (fun _ => 0) (fun _ => 0)
      ⟨gAS, hA0, fun _ => False, fun _ => False, none⟩ (rA gA0) :=
  .writer startA (own_of (cw := (· = 0x100)) (fun _ => Iff.rfl) fun op hop => by
      simp only [rA, gAS, gA0, List.nil_append, List.mem_singleton] at hop
      exact ⟨_, hop, rfl⟩)
    (fun q => by
      show 0 + gA0.callPark (· = 0x100) q ≤ hA0 q + gAS.callPark (· = 0x100) q + 0
      rw [parkA (g := gA0) rfl rfl, parkAS, pkA0, hA0_eq]; omega)
    (fun _ _ _ h => h)
    (fun w _ hw _ _ _ => by
      obtain rfl : w = WA0 := by simpa [rA, gA0] using hw
      exact ⟨(fillO 0).1, rfl, rfl⟩)
    (funext fun q => by
      show 0 = hA0 q + gAS.callPark (· = 0x100) q + 0 - 0 - gA0.callPark (· = 0x100) q
      rw [parkA (g := gA0) rfl rfl, parkAS, pkA0, hA0_eq]; omega)
    (fun _ h => by
      rcases h with h | h
      · exact absurd rfl h
      · exact absurd h (Nat.lt_irrefl 0))
    (fun _ _ h => h.elim) rfl rfl (GState.callIdle_nil rfl) rfl rfl

theorem own_storeA0 {Ψ : RetPolicy} {Qm : Nat → Prop} :
    OwnStepS A Ψ (fun _ => False) Qm 1 (· = 0x100) (fun _ => 0)
      (fun q => if WA0.movesIn 0x40 && q == 0x40 then 1 else 0) (fun _ => 0) (rA gA0) (rA gA1) :=
  .writer storeA0 (own_of (cw := (· = 0x100)) (fun _ => Iff.rfl) fun op hop => by
      simp only [rA, gA0, gA1, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false] at hop
      rcases hop with rfl | rfl
      · exact ⟨_, rfl, rfl⟩
      · exact ⟨_, rfl, rfl⟩)
    (fun q => by
      show (if WA0.movesIn 0x40 && q == 0x40 then 1 else 0) + gA1.callPark (· = 0x100) q ≤
        0 + gA0.callPark (· = 0x100) q + 0
      rw [parkA (g := gA1) rfl rfl, parkA (g := gA0) rfl rfl, pkA (.inl rfl), pkA0]
      by_cases a : q = 0x40
      · subst a; decide
      · have : (q == 0x40) = false := beq_false_of_ne a
        simp only [this, Bool.and_false, Bool.false_eq_true, ↓reduceIte, a]; split <;> omega)
    (fun _ _ _ h => h)
    (fun w _ hw _ hc _ => by
      obtain rfl : w = WA1 := by simpa [rA, gA1] using hw
      exact absurd hc (by decide))
    (funext fun q => by
      show 0 = 0 + gA0.callPark (· = 0x100) q + 0 - (if WA0.movesIn 0x40 && q == 0x40 then 1 else 0) -
        gA1.callPark (· = 0x100) q
      rw [parkA (g := gA1) rfl rfl, parkA (g := gA0) rfl rfl, pkA (.inl rfl), pkA0]
      by_cases a : q = 0x40
      · subst a; decide
      · have : (q == 0x40) = false := beq_false_of_ne a
        simp only [this, Bool.and_false, Bool.false_eq_true, ↓reduceIte, a]; split <;> omega)
    (fun x h => by
      rcases h with h | h
      · by_cases e : x = 0x100
        · subst e
          exact .inr (.inr ⟨WA0, List.mem_singleton_self _, rfl, .root (.inl (by decide))⟩)
        · exact absurd (by simp [rA, gA1, gA0, LeanHeap.set, e]) h
      · exact absurd h (Nat.lt_irrefl 0))
    (fun _ _ h => h.elim) rfl rfl (GState.callIdle_nil rfl) rfl rfl

theorem not_moves {w : EdgeWriter} (hw : w = WA1 ∨ w = WA2) : w.movesIn 0x40 = false := by
  rcases hw with rfl | rfl <;> decide

theorem own_storeA1 {Ψ : RetPolicy} {Qm : Nat → Prop} :
    OwnStepS A Ψ (fun _ => False) Qm 1 (· = 0x100) (fun _ => 0)
      (fun q => if WA1.movesIn 0x40 && q == 0x40 then 1 else 0) (fun _ => 0) (rA gA1) (rA gA2) :=
  .writer storeA1 (own_of (cw := (· = 0x100)) (fun _ => Iff.rfl) fun op hop => by
      simp only [rA, gA1, gA2, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false] at hop
      rcases hop with rfl | rfl
      · exact ⟨_, rfl, rfl⟩
      · exact ⟨_, rfl, rfl⟩)
    (fun q => by
      show (if WA1.movesIn 0x40 && q == 0x40 then 1 else 0) + gA2.callPark (· = 0x100) q ≤
        0 + gA1.callPark (· = 0x100) q + 0
      rw [parkA (g := gA2) rfl rfl, parkA (g := gA1) rfl rfl, pkA (.inr (.inl rfl)), pkA (.inl rfl),
        not_moves (.inl rfl)]
      simp)
    (fun _ _ _ h => h)
    (fun w _ hw _ hc _ => by
      obtain rfl : w = WA2 := by simpa [rA, gA2] using hw
      exact absurd hc (by decide))
    (funext fun q => by
      show 0 = 0 + gA1.callPark (· = 0x100) q + 0 - (if WA1.movesIn 0x40 && q == 0x40 then 1 else 0) -
        gA2.callPark (· = 0x100) q
      rw [parkA (g := gA2) rfl rfl, parkA (g := gA1) rfl rfl, pkA (.inr (.inl rfl)), pkA (.inl rfl),
        not_moves (.inl rfl)]
      simp)
    (fun x h => by
      rcases h with h | h
      · by_cases e : x = 0x100
        · subst e
          exact .inr (.inr ⟨WA1, List.mem_singleton_self _, rfl, .root (.inl (by decide))⟩)
        · exact absurd (by simp [rA, gA2, gA1, LeanHeap.set, e]) h
      · exact absurd h (Nat.lt_irrefl 0))
    (fun _ _ h => h.elim) rfl rfl (GState.callIdle_nil rfl) rfl rfl

theorem own_storeA2 {Ψ : RetPolicy} {Qm : Nat → Prop} :
    OwnStepS A Ψ (fun _ => False) Qm 1 (· = 0x100) (fun _ => 0)
      (fun q => if WA2.movesIn 0x40 && q == 0x40 then 1 else 0) (fun _ => 0) (rA gA2) (rA gA3) :=
  .writer storeA2 (own_of (cw := (· = 0x100)) (fun _ => Iff.rfl) fun op hop => by
      simp only [rA, gA2, gA3, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false] at hop
      rcases hop with rfl | rfl
      · exact ⟨_, rfl, rfl⟩
      · exact ⟨_, rfl, rfl⟩)
    (fun q => by
      show (if WA2.movesIn 0x40 && q == 0x40 then 1 else 0) + gA3.callPark (· = 0x100) q ≤
        0 + gA2.callPark (· = 0x100) q + 0
      rw [parkA (g := gA3) rfl rfl, parkA (g := gA2) rfl rfl, pkA (.inr (.inr rfl)),
        pkA (.inr (.inl rfl)), not_moves (.inr rfl)]
      simp)
    (fun _ _ _ h => h)
    (fun w _ hw _ hc _ => by
      obtain rfl : w = WF₃ := by simpa [rA, gA3] using hw
      exact absurd hc (by decide))
    (funext fun q => by
      show 0 = 0 + gA2.callPark (· = 0x100) q + 0 - (if WA2.movesIn 0x40 && q == 0x40 then 1 else 0) -
        gA3.callPark (· = 0x100) q
      rw [parkA (g := gA3) rfl rfl, parkA (g := gA2) rfl rfl, pkA (.inr (.inr rfl)),
        pkA (.inr (.inl rfl)), not_moves (.inr rfl)]
      simp)
    (fun x h => by
      rcases h with h | h
      · by_cases e : x = 0x100
        · subst e
          exact .inr (.inr ⟨WA2, List.mem_singleton_self _, rfl, .root (.inl (by decide))⟩)
        · exact absurd (by simp [rA, gA3, gA2, LeanHeap.set, e]) h
      · exact absurd h (Nat.lt_irrefl 0))
    (fun _ _ h => h.elim) rfl rfl (GState.callIdle_nil rfl) rfl rfl

/-- After the stores: the box, and the array with its three slots. -/
theorem heapA3 : gA3.V.heap = LeanHeap.ofList (lA 3) := funext fun a => by
  by_cases e : a = 0x100
  · subst e; decide
  · simp [gA3, gA2, gA1, VA0, LeanHeap.set, LeanHeap.ofList, lA, List.lookup, e, beq_false_of_ne e]

theorem heldA3 : gA3.held = heldOf [(0x100, 1)] := funext fun q => by
  show hA0 q - (if WA0.movesIn 0x40 && q == 0x40 then 1 else 0) -
    (if WA1.movesIn 0x40 && q == 0x40 then 1 else 0) - (if WA2.movesIn 0x40 && q == 0x40 then 1 else 0) =
    heldOf [(0x100, 1)] q
  rw [not_moves (.inl rfl), not_moves (.inr rfl)]
  by_cases a : q = 0x40
  · subst a; decide
  · by_cases b : q = 0x100
    · subst b; decide
    · simp [hA0, heldOf, List.lookup, beq_false_of_ne a, beq_false_of_ne b]

theorem apartA : gA3.V.CountApart 0x40 := by
  refine ⟨fun d od hd hne => ?_, fun q hq => by simp [gA3, gA2, gA1, VA0] at hq, fun b hb hne => ?_⟩
  · rw [heapA3] at hd
    by_cases e : d = 0x100
    · subst e; exact .inl (by decide)
    · simp [LeanHeap.ofList, lA, List.lookup, beq_false_of_ne hne, beq_false_of_ne e] at hd
  · have hb' : b ∈ [(0x40, 16), (0x100, 48)] := hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb'
    rcases hb' with rfl | rfl
    · exact absurd rfl hne
    · exact .inl (by decide)

theorem countWordA : CountWordAt A gA3.V gA3.rd 0x40 :=
  ⟨RelySteps.box (-1), by rw [heapA3]; rfl, by decide, by unfold RcRange; decide, by decide,
    by decide, fun _ => apartA⟩

/-- The test of `v` once every slot is stored, its record opened. -/
def gAC : GState := { gA3 with pend := [.staleCheck 1 0x40, .writer WF₃] }

theorem checkA : PendStepX A (fun _ => 0) (fun _ => 0) gA3 gAC :=
  .staleCheck (o := RelySteps.box (-1)) (by decide) (by decide) List.not_mem_nil
    (by rw [heapA3]; rfl) countWordA (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem own_checkA {Ψ : RetPolicy} {Qm : Nat → Prop} :
    OwnStepS A Ψ (fun _ => False) Qm 1 (· = 0x100) (fun _ => 0) (fun _ => 0) (fun _ => 0)
      (rA gA3) (rA gAC) :=
  .check checkA rfl (.inr ⟨WF₃, List.mem_singleton_self _, rfl,
    ⟨⟨1, by decide, by decide⟩, fun _ _ => rfl⟩⟩) rfl rfl rfl (GState.callIdle_nil rfl) rfl rfl

/-- The add of 2, both owed slots: the box at `-3`, the references the thread's
until the writer takes them. -/
def gB : GState :=
  ⟨{ gA3.V with heap := gA3.V.heap.setRc 0x40 (incRefN (RelySteps.box (-1)).1.rc 2) },
    setRcBytes (rdA 3) (incRefN (RelySteps.box (-1)).1.rc 2),
    fun q => gA3.held q + (if q = 0x40 then 2 else 0) - 0,
    gAC.L ++ List.replicate (incSkipped (RelySteps.box (-1)).1.rc 2) (.skippedInc 0x40),
    [], [], [], [], [], gAC.pend⟩

def lB : List (Nat × Obj) := [(0x40, RelySteps.box (-3)), (0x100, fillO 3)]

theorem heapB : gB.V.heap = LeanHeap.ofList lB := funext fun a => by
  show gA3.V.heap.setRc 0x40 (incRefN (RelySteps.box (-1)).1.rc 2) a = _
  rw [heapA3, show incRefN (RelySteps.box (-1)).1.rc 2 = -3 by decide]
  by_cases e : a = 0x40
  · subst e; simp [LeanHeap.setRc, LeanHeap.ofList, lA, lB]; rfl
  · simp [LeanHeap.setRc, LeanHeap.ofList, lA, lB, List.lookup, e, beq_false_of_ne e]

theorem heldB : gB.held = heldOf [(0x100, 1), (0x40, 2)] := funext fun q => by
  show gA3.held q + (if q = 0x40 then 2 else 0) - 0 = _
  rw [heldA3]
  by_cases a : q = 0x40
  · subst a; decide
  · by_cases b : q = 0x100
    · subst b; decide
    · simp [heldOf, List.lookup, a, beq_false_of_ne a, beq_false_of_ne b]

theorem primA : EnvPrim A (fun _ => 0) (fun q => if q = 0x40 then 2 else 0) gAC gB :=
  ⟨.incRefN (o := RelySteps.box (-1)) List.not_mem_nil (by rw [show gAC.V = gA3.V from rfl, heapA3]; rfl)
      (by unfold RcRange; decide) countWordA (fun _ _ _ => apartA) (by decide)
      ⟨RelySteps.box (-1), by rw [show gAC.V = gA3.V from rfl, heapA3]; rfl, rfl,
        setRcBytes_writes _ _, setRcBytes_at _ _⟩,
    rfl, rfl,
    ⟨by rw [heapB, heldB]; exact globalCount_of_check (l := lB) (hl := [(0x100, 1), (0x40, 2)]) (by decide),
      fun _ h => by cases h⟩,
    rfl, rfl, rfl, rfl, rfl⟩

/-- The landing, its record retired, and the writer's slots settled. -/
def gB₁ : GState := { gB with pend := gAC.pend.erase (.staleCheck 1 0x40) }

def gAL : GState :=
  { gB with held := gAC.held, L := [], pend := [.writer { WF₃ with out := [] }] }

theorem landA : WriterLand A 1 WF₃ 0x40 2 gAC gAL :=
  ⟨⟨by decide,
      (by
        unfold WriterSel
        exact ⟨by decide, by decide, (fun _ e => by cases e), (fun _ e => by cases e; exact ⟨rfl, .inl rfl⟩)⟩),
      by decide, by decide⟩,
    gB₁,
    ⟨by decide, by decide, by decide,
      ⟨RelySteps.box (-1), by rw [show gAC.V = gA3.V from rfl, heapA3]; rfl, by decide, by decide⟩,
      gB, ⟨gB, primA, .refl, rfl, rfl, rfl, rfl, rfl, rfl⟩, .inl rfl, by decide, rfl⟩,
    ⟨rfl, rfl, rfl, by decide, rfl, rfl, rfl, rfl, rfl, by decide⟩⟩

theorem own_landA {Ψ : RetPolicy} {Qm : Nat → Prop} :
    OwnStepS A Ψ (fun _ => False) Qm 1 (· = 0x100) (fun _ => 0) (fun _ => 0) (fun _ => 0)
      (rA gAC) (rA gAL) :=
  .writerLand landA rfl rfl rfl rfl rfl rfl (GState.callIdle_nil rfl) rfl rfl

/-- The finish: the array back to the call (`v`'s references in its slots). -/
def gAF : GState := { gAL with pend := [] }

theorem finishA : PendStepX A (fun _ => 0) (fun _ => 0) gAL gAF :=
  .finish (w := { WF₃ with out := [] }) (o := fillO 3) (List.mem_singleton_self _) rfl rfl
    (by rw [show gAL.V = gB.V from rfl, heapB]; rfl) (by decide)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide)

theorem pkAL (q : Nat) : ({ WF₃ with out := [] } : EdgeWriter).parked q = if q = 0x100 then 1 else 0 := by
  by_cases a : q = 0x100 <;> simp [WF₃, EdgeWriter.parked, a]

theorem own_finishA {Ψ : RetPolicy} {Qm : Nat → Prop} :
    OwnStepS A Ψ (fun _ => False) Qm 1 (· = 0x100) (fun _ => 0) (fun _ => 0) (fun _ => 0)
      (rA gAL) ⟨gAF, heldOf [(0x100, 1)], fun _ => False, fun _ => False, none⟩ :=
  .writer finishA (own_of (cw := (· = 0x100)) (fun _ => Iff.rfl) fun op hop => by
      simp only [rA, gAL, gAF, List.append_nil, List.mem_singleton] at hop
      exact ⟨_, hop, rfl⟩)
    (fun q => by
      show 0 + gAF.callPark (· = 0x100) q ≤ 0 + gAL.callPark (· = 0x100) q + 0
      rw [parkA (g := gAL) rfl rfl]
      simp [GState.callPark, GState.writers, gAF])
    (fun _ h => by simp [GState.writers, gAF] at h)
    (fun _ _ hw => by simp [gAF] at hw)
    (funext fun q => by
      show heldOf [(0x100, 1)] q = 0 + gAL.callPark (· = 0x100) q + 0 - 0 - gAF.callPark (· = 0x100) q
      rw [parkA (g := gAL) rfl rfl, pkAL]
      have : gAF.callPark (· = 0x100) q = 0 := by simp [GState.callPark, GState.writers, gAF]
      rw [this]
      by_cases a : q = 0x100
      · subst a; decide
      · simp [heldOf, a])
    (fun _ h => by
      rcases h with h | h
      · exact absurd rfl h
      · exact absurd h (Nat.lt_irrefl 0))
    (fun _ _ h => h.elim) rfl rfl (GState.callIdle_nil rfl) rfl rfl

/-- **The fill of three is admitted end to end**: its start at the fill's
exact capacity, its three stores, its test once every slot is stored, its
add landing in the writer, and its finish. -/
theorem fill_run {Ψ : RetPolicy} {Qm : Nat → Prop} :
    OwnStepS A Ψ (fun _ => False) Qm 1 (· = 0x100) (fun _ => 0) (fun _ => 0) (fun _ => 0)
      ⟨gAS, hA0, fun _ => False, fun _ => False, none⟩ (rA gA0) ∧
    OwnStepS A Ψ (fun _ => False) Qm 1 (· = 0x100) (fun _ => 0)
      (fun q => if WA0.movesIn 0x40 && q == 0x40 then 1 else 0) (fun _ => 0) (rA gA0) (rA gA1) ∧
    OwnStepS A Ψ (fun _ => False) Qm 1 (· = 0x100) (fun _ => 0)
      (fun q => if WA1.movesIn 0x40 && q == 0x40 then 1 else 0) (fun _ => 0) (rA gA1) (rA gA2) ∧
    OwnStepS A Ψ (fun _ => False) Qm 1 (· = 0x100) (fun _ => 0)
      (fun q => if WA2.movesIn 0x40 && q == 0x40 then 1 else 0) (fun _ => 0) (rA gA2) (rA gA3) ∧
    OwnStepS A Ψ (fun _ => False) Qm 1 (· = 0x100) (fun _ => 0) (fun _ => 0) (fun _ => 0)
      (rA gA3) (rA gAC) ∧
    OwnStepS A Ψ (fun _ => False) Qm 1 (· = 0x100) (fun _ => 0) (fun _ => 0) (fun _ => 0)
      (rA gAC) (rA gAL) ∧
    OwnStepS A Ψ (fun _ => False) Qm 1 (· = 0x100) (fun _ => 0) (fun _ => 0) (fun _ => 0)
      (rA gAL) ⟨gAF, heldOf [(0x100, 1)], fun _ => False, fun _ => False, none⟩ :=
  ⟨own_startA, own_storeA0, own_storeA1, own_storeA2, own_checkA, own_landA, own_finishA⟩

end Ready

/-! ## A reuse run: another thread's copier, then the call's writer at its address

A `GRunS.Seq` from the call's entry (no writers of its own, `W = []`):
1. env: another thread's copier at `0x100` (an empty copy of `SE`) finishes;
2. env: that thread frees the array (`AllocStep.retire`, then `free`);
3. own: the call allocates the same block and adopts a fresh empty array
   there (`AllocStep.alloc`, `adopt`): the state of the conservation tests;
4. own: the call's fill writer starts, stores and finishes at `0x100`.
`callW`/`keepW` at each step: `[]` through the other thread's steps and the
call's allocation, `[0x100]` from the call's start (the address had no
writer before it), `[0x100]` after its store, `[]` after its finish. -/

section Reuse

open LeanObjectModelTests.PendingEdge (R₀)
open LeanObjectModelTests.GlobalInv (heldOf mem_of_lookup globalCount_of_check)
open LeanObjectModelTests.ArrayGlobal (leaf)

/-- The other thread's copier: `SE`'s no elements, done. -/
def Wo : EdgeWriter := ⟨0x100, .copy 0x500, 0, 0, []⟩

/-- The call holds only the fill argument until it adopts the array. -/
def mineV : Nat → Nat := heldOf [(0x300, 1)]

def gU₀ : GState := { gE₀ with pend := [.writer Wo] }

def gU₂ : GState :=
  { gE₀ with V := VE.retire 0x100 R₀.extent,
             held := fun q => heldOf hlE q + R₀.2.refs.count q - single 0x100 q,
             raw := [(0x100, R₀.extent)] }

def gU₃ : GState :=
  { gU₂ with V := { gU₂.V with pending := gU₂.V.pending.erase (0x100, R₀.extent) },
             raw := gU₂.raw.erase (0x100, R₀.extent) }

def gU₄ : GState :=
  { gU₃ with V := { gU₃.V with pending := (0x100, 32) :: gU₃.V.pending },
             raw := (0x100, 32) :: gU₃.raw }

def sU₀ : RunState := ⟨gU₀, mineV, fun _ => False, fun _ => False, none⟩
def sU₁ : RunState := ⟨gE₀, mineV, fun _ => False, fun _ => False, none⟩
def sU₂ : RunState := ⟨gU₂, mineV, fun _ => False, fun _ => False, none⟩
def sU₃ : RunState := ⟨gU₃, mineV, fun _ => False, fun _ => False, none⟩
/-- The allocated block is the call's token. -/
def sU₄ : RunState :=
  ⟨gU₄, mineV, fun b => (sU₃.mineTok b ∨ b ∉ gU₃.raw ++ gU₃.resv) ∧ b ∈ gU₄.raw ++ gU₄.resv,
    fun _ => False, none⟩

theorem R₀_refs (q : Nat) : R₀.2.refs.count q = 0 := by
  rw [show R₀.2.refs = [] by decide]; rfl

theorem not_changed_heap {g g' : GState} (hH : g'.V.heap = g.V.heap) (hrd : g'.rd = g.rd) (x : Nat) :
    ¬ g.Changed g' x := fun h =>
  h.elim (fun e => e (by rw [hH])) fun ⟨_, _, hne⟩ => hne fun _ _ _ => by rw [hrd]

/-- The other threads' steps with the call's marks, operations and ledger
empty after them consume none of its records. -/
theorem notPending_nil {c p hf : Nat → Nat} {s s' : RunState} (hm : s'.g.marks = [])
    (hp : s'.g.pend = []) (hL : s.g.L = []) (h : ∀ q, c q + s.mine q + hf q ≤ s.g.held q) (q : Nat) :
    c q + s.mine q + hf q + s'.g.markHeld q + s'.g.pendHeld q + s.g.L.count (.incPending q) ≤
      s.g.held q + min (p q + (s.g.L.count (.incPending q) - s'.g.L.count (.incPending q)))
        (s'.g.winHeld q - s.g.winHeld q) := by
  rw [GState.markHeld_nil hm]
  have e : s'.g.pendHeld q = 0 := by simp [GState.pendHeld, hp]
  rw [e, hL, List.count_nil]
  have := h q; omega

theorem held_mineV (q : Nat) : mineV q + single 0x100 q ≤ heldOf hlE q := by
  by_cases a : q = 0x100
  · subst a; decide
  by_cases b : q = 0x300
  · subst b; decide
  simp [mineV, heldOf, List.lookup, single, beq_false_of_ne b, a]

theorem keepW_nil (g : GState) : g.keepW [] = [] := by simp [GState.keepW]

theorem callW_nil_of {g g' : GState} (h : g'.writers = []) (W : List Nat) : g.callW W g' = [] := by
  simp [GState.callW, h]

/-! ### The other thread's steps -/

theorem finishU : PendStepX A (fun _ => 0) (fun _ => 0) gU₀ gE₀ :=
  .finish (w := Wo) (o := R₀) (List.mem_singleton_self _) rfl rfl rfl (by decide)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide)

/-- **The copier's finish** at `0x100`, with no writer of the call's. -/
theorem env_finish {Ψ : RetPolicy} {Q P : Nat → Prop} :
    OtherStepT A Ψ Q P 1 (· ∈ ([] : List Nat)) (fun _ => 0) (fun _ => 0) (fun _ => 0) sU₀ sU₁ where
  step := .pending finishU fun x w b l h => (h (by
    rw [show sU₁.g.pend = [] from rfl, show sU₀.g.pend = [.writer Wo] from rfl]; simp)).elim
  notCall := RunState.notCall_of_nil rfl rfl fun q => by
    have := held_mineV q; show 0 + mineV q + 0 ≤ heldOf hlE q; omega
  notPending := notPending_nil rfl rfl rfl fun q => by
    have := held_mineV q; show 0 + mineV q + 0 ≤ heldOf hlE q; omega
  mine_eq := rfl
  access x hx := by
    rcases hx with hx | hx
    · exact absurd hx (GState.not_changed rfl rfl x)
    · exact absurd hx (Nat.lt_irrefl 0)
  stores x o' y hx hlt := by
    change sU₀.g.V.heap x = some o' at hx
    rw [hx] at hlt; exact absurd hlt (Nat.lt_irrefl _)
  notHeld x _ _ _ hne := absurd hne (GState.not_changed rfl rfl x)
  visibleGain x o o' y ho ho' hlt _ _ := by
    change sU₀.g.V.heap x = some o' at ho'
    rw [ho] at ho'; cases ho'; exact absurd hlt (Nat.lt_irrefl _)
  mineTok_eq := rfl
  hfTok_eq := rfl
  tokens _ h := by rcases h with h | h <;> exact h.elim
  staleRule _ _ _ _ hne := absurd rfl hne
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  newReserved _ h := absurd h (GState.not_reserved_nil rfl _)
  writerFrame _ _ hw := by simp [GState.writers, sU₁, gE₀] at hw
  callMarks := rfl
  pend_eq := .inr (.inl (.inl finishU))
  pendFrame := fun _ _ _ _ o ho => ⟨⟨o, ho, rfl, id, fun _ => id⟩, List.not_mem_nil, fun _ => rfl⟩
  callChecks _ := by simp [sU₀, sU₁, gU₀, gE₀]
  callWriters _ h := absurd h List.not_mem_nil
  checkAccess _ _ h := by simp [sU₀, sU₁, gU₀, gE₀] at h
  callWin := rfl
  callWinRec _ h := by simp [sU₀, gU₀, gE₀] at h
  noCallLoan op hl := by cases op <;> simp [PendingOp.callLent, sU₀, sU₁, gU₀, gE₀] at hl ⊢

theorem heapU₂ {x : Nat} (hx : x ≠ 0x100) : gU₂.V.heap x = gE₀.V.heap x := by
  simp [gU₂, gE₀, AllocView.retire, LeanHeap.erase, hx]

theorem retireU : AllocStep A (single 0x100) (fun q => R₀.2.refs.count q) gE₀ gU₂ :=
  .retire (p := 0x100) (o := R₀) rfl rfl (by decide) (by decide) (StaleOnly.nil _)
    (fun _ h => nomatch h) rfl rfl rfl rfl rfl rfl rfl rfl (by decide)

/-- **The other thread retires its array**: its one reference consumed, the
block now raw. -/
theorem env_retire {Ψ : RetPolicy} {Q P : Nat → Prop} :
    OtherStepT A Ψ Q P 1 (· ∈ ([] : List Nat)) (fun _ => 0) (single 0x100)
      (fun q => R₀.2.refs.count q) sU₁ sU₂ where
  step := .alloc retireU rfl rfl
  notCall := RunState.notCall_of_nil rfl rfl fun q => by
    have := held_mineV q; show single 0x100 q + mineV q + 0 ≤ heldOf hlE q; omega
  notPending := notPending_nil rfl rfl rfl fun q => by
    have := held_mineV q; show single 0x100 q + mineV q + 0 ≤ heldOf hlE q; omega
  mine_eq := rfl
  access x hx := by
    rcases hx with hx | hx
    · by_cases e : x = 0x100
      · subst e; exact .inr (.inl (.root (.inl (by decide))))
      · exact absurd hx fun h => h.elim (fun h' => h' (heapU₂ e))
          fun ⟨_, _, hne⟩ => hne fun _ _ _ => rfl
    · exact absurd hx (by rw [R₀_refs]; exact Nat.lt_irrefl 0)
  stores x o' y hx hlt := by
    by_cases e : x = 0x100
    · subst e; simp [sU₂, gU₂, AllocView.retire, LeanHeap.erase] at hx
    · change gU₂.V.heap x = some o' at hx
      rw [heapU₂ e] at hx
      change ((gE₀.V.heap x).map _).getD 0 < _ at hlt
      rw [hx] at hlt; exact absurd hlt (Nat.lt_irrefl _)
  notHeld x _ _ _ hne := by
    by_cases e : x = 0x100
    · subst e; decide
    · exact absurd hne fun h => h.elim (fun h' => h' (heapU₂ e))
        fun ⟨_, _, hne⟩ => hne fun _ _ _ => rfl
  visibleGain x o o' y ho ho' hlt _ _ := by
    by_cases e : x = 0x100
    · subst e; simp [sU₂, gU₂, AllocView.retire, LeanHeap.erase] at ho'
    · change gU₂.V.heap x = some o' at ho'
      rw [heapU₂ e] at ho'
      change gE₀.V.heap x = some o at ho
      rw [ho] at ho'; cases ho'; exact absurd hlt (Nat.lt_irrefl _)
  mineTok_eq := rfl
  hfTok_eq := rfl
  tokens _ h := by rcases h with h | h <;> exact h.elim
  staleRule _ _ _ _ hne := absurd rfl hne
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  newReserved _ h := absurd h (GState.not_reserved_nil rfl _)
  writerFrame _ hw _ := by simp [GState.writers, sU₁, gE₀] at hw
  callMarks := rfl
  pend_eq := .inl rfl
  pendFrame := GState.PendKept.of_nil rfl
  callChecks _ := rfl
  callWriters _ _ := rfl
  checkAccess _ _ h := absurd h (Nat.lt_irrefl _)
  callWin := rfl
  callWinRec _ _ _ _ := rfl
  noCallLoan _ _ := rfl

theorem freeU : AllocStep A (fun _ => 0) (fun _ => 0) gU₂ gU₃ :=
  .free (p := 0x100) (n := R₀.extent) (.inl (by decide)) (by decide) rfl (fun _ _ => rfl)
    rfl rfl rfl rfl rfl rfl

/-- **and frees the block.** -/
theorem env_free {Ψ : RetPolicy} {Q P : Nat → Prop} :
    OtherStepT A Ψ Q P 1 (· ∈ ([] : List Nat)) (fun _ => 0) (fun _ => 0) (fun _ => 0) sU₂ sU₃ where
  step := .alloc freeU rfl rfl
  notCall := RunState.notCall_of_nil rfl rfl fun q => by
    have := held_mineV q
    show 0 + mineV q + 0 ≤ heldOf hlE q + R₀.2.refs.count q - single 0x100 q
    rw [R₀_refs]; omega
  notPending := notPending_nil rfl rfl rfl fun q => by
    have := held_mineV q
    show 0 + mineV q + 0 ≤ heldOf hlE q + R₀.2.refs.count q - single 0x100 q
    rw [R₀_refs]; omega
  mine_eq := rfl
  access x hx := by
    rcases hx with hx | hx
    · exact absurd hx (not_changed_heap rfl rfl x)
    · exact absurd hx (Nat.lt_irrefl 0)
  stores x o' y hx hlt := by
    change sU₂.g.V.heap x = some o' at hx
    rw [hx] at hlt; exact absurd hlt (Nat.lt_irrefl _)
  notHeld x _ _ _ hne := absurd hne (not_changed_heap rfl rfl x)
  visibleGain x o o' y ho ho' hlt _ _ := by
    change sU₂.g.V.heap x = some o' at ho'
    rw [ho] at ho'; cases ho'; exact absurd hlt (Nat.lt_irrefl _)
  mineTok_eq := rfl
  hfTok_eq := rfl
  tokens _ h := by rcases h with h | h <;> exact h.elim
  staleRule _ _ _ _ hne := absurd rfl hne
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  newReserved _ h := absurd h (GState.not_reserved_nil rfl _)
  writerFrame _ hw _ := by simp [GState.writers, sU₂, gU₂, gE₀] at hw
  callMarks := rfl
  pend_eq := .inl rfl
  pendFrame := GState.PendKept.of_nil rfl
  callChecks _ := rfl
  callWriters _ _ := rfl
  checkAccess _ _ h := absurd h (Nat.lt_irrefl _)
  callWin := rfl
  callWinRec _ _ _ _ := rfl
  noCallLoan _ _ := rfl

/-! ### The call's allocation -/

theorem allocU : AllocStep A (fun _ => 0) (fun _ => 0) gU₃ gU₄ :=
  .alloc (p := 0x100) (n := 32) (by decide) (by decide)
    ⟨fun a o h => by
        change (if a = 0x100 then none else LeanHeap.ofList lE a) = some o at h
        split at h
        · cases h
        · rename_i ha
          exact (by decide : ∀ p ∈ lE, p.1 ≠ 0x100 → 0x100 + 32 ≤ p.1 ∨ p.1 + p.2.extent ≤ 0x100)
            _ (mem_of_lookup h) ha,
      fun b hb => by simp [gU₃, gU₂, gE₀, VE, AllocView.retire] at hb,
      fun b hb => (by decide : ∀ b ∈ gU₃.V.blocks, 0x100 + 32 ≤ b.1 ∨ b.1 + b.2 ≤ 0x100) b hb⟩
    rfl (fun _ _ => rfl) rfl rfl rfl rfl rfl rfl (by unfold Packable; decide) (by decide)

/-- **The call's allocation of the freed block**: the block its token. -/
theorem own_alloc {Ψ : RetPolicy} {Qm : Nat → Prop} {cw : Nat → Prop} [DecidablePred cw] :
    OwnStepS A Ψ (fun _ => False) Qm 1 cw (fun _ => 0) (fun _ => 0) (fun _ => 0) sU₃ sU₄ :=
  .alloc allocU (fun _ => Nat.zero_le _) (funext fun _ => rfl)
    (fun b hb => absurd hb (by
      rw [show sU₃.g.raw ++ sU₃.g.resv = [] by decide]; exact List.not_mem_nil)) rfl rfl
    (fun x o h h' => by
      change gU₃.V.heap x = some o at h'
      change gU₃.V.heap x = none at h
      rw [h] at h'; cases h')
    (fun _ _ h => h.elim) rfl (GState.callIdle_nil rfl) rfl rfl rfl

theorem publishU : gE₀.V = gU₄.V.publish 0x100 R₀ := by
  show VE = AllocView.publish _ _ _
  unfold AllocView.publish
  have hH : VE.heap = fun a => if a = 0x100 then some R₀ else gU₄.V.heap a := by
    funext a
    by_cases e : a = 0x100
    · subst e; rfl
    · simp [gU₄, gU₃, gU₂, gE₀, AllocView.retire, LeanHeap.erase, e]
  rw [← hH]
  rfl

theorem adoptU : AllocStep A (fun q => R₀.2.refs.count q) (single 0x100) gU₄ gE₀ :=
  .adopt (p := 0x100) (o := R₀) (by decide) (by decide) (by decide) (by decide) rfl
    (fun q => by rw [R₀_refs]; exact Nat.zero_le _) publishU rfl
    (funext fun q => by
      show heldOf hlE q = heldOf hlE q + R₀.2.refs.count q - single 0x100 q + single 0x100 q -
        R₀.2.refs.count q
      have := held_mineV q
      rw [R₀_refs]; omega)
    rfl rfl rfl (by decide) rfl
    (show R₀.1.csSz = objectCsSz ∧ (R₀.1.other = 0 ∨ R₀.1.other = Layout.linearMarkMask) from
      ⟨rfl, .inl rfl⟩)

/-- **and its adoption of a fresh empty array there**: the conservation
tests' first state, the call holding the array and the argument. -/
theorem own_adopt {Ψ : RetPolicy} {Qm : Nat → Prop} {cw : Nat → Prop} [DecidablePred cw] :
    OwnStepS A Ψ (fun _ => False) Qm 1 cw (fun _ => 0) (fun q => R₀.2.refs.count q) (single 0x100)
      sU₄ sE₀ :=
  .alloc adoptU (fun q => by rw [R₀_refs]; exact Nat.zero_le _)
    (funext fun q => by
      show mineE q = mineV q + single 0x100 q - R₀.2.refs.count q
      rw [R₀_refs, mineE_eq]
      by_cases a : q = 0x100
      · subst a; decide
      by_cases b : q = 0x300
      · subst b; decide
      simp [mineV, heldOf, List.lookup, single, beq_false_of_ne b, a, b])
    (fun b hb hn => absurd ⟨.inr (by simp [gU₃, gU₂, gE₀]), hb⟩ hn)
    (funext fun b => propext ⟨False.elim, fun h => by simp [sE₀, gE₀] at h⟩) rfl
    (fun x o h h' => by
      by_cases e : x = 0x100
      · subst e
        change LeanHeap.ofList lE 0x100 = some o at h'
        cases h'
        exact .inl ⟨by decide, ZeroPadded.of_not_ctor fun _ _ h => by cases h⟩
      · change LeanHeap.ofList lE x = some o at h'
        change gU₄.V.heap x = none at h
        rw [show gU₄.V.heap x = LeanHeap.ofList lE x by
          simp [gU₄, gU₃, gU₂, gE₀, VE, AllocView.retire, LeanHeap.erase, e]] at h
        rw [h] at h'; cases h')
    (fun _ _ h => h.elim) rfl (GState.callIdle_nil rfl) rfl rfl rfl

/-! ### The adoption with its size word already written

`lean_alloc_array` writes the final `m_size` before the first element's
store (lean.h:1047-1052), so right after it the fresh array's bytes hold
the size its fill will reach, here 1 (`rdE₁`, the bytes after the fill's
start). `OwnStepS.alloc` adopts it there by its widened `reads`
(`own_adopt_sized`), which the legacy form rejects (`not_objAt_sized`);
the projection makes it a split step (`adopt_sized_split`), and the
discipline is carried across it (`discipline_sized`, through
`DisciplineS.withRd`). -/

def sU₄S : RunState := { sU₄ with g := { sU₄.g with rd := rdE₁ } }
def sE₀S : RunState := { sE₀ with g := { sE₀.g with rd := rdE₁ } }

/-- At those bytes the empty array is not encoded: its size word reads 1. -/
theorem not_objAt_sized : ¬ ObjAt A rdE₁ 0x100 R₀ := by decide

theorem adoptU_sized : AllocStep A (fun q => R₀.2.refs.count q) (single 0x100) sU₄S.g sE₀S.g :=
  (adoptU.withRd (x := 0x100) (by decide) rfl).2 rdE₁

theorem writesOnly_sized : WritesOnly (readerOf lE) rdE₁ (0x100 + Layout.offSize) 8 := fun x hx => by
  unfold rdE₁
  rw [ite_eq_right (by simp only [Layout.offSize] at hx; omega)]

/-- **The adoption at the runtime's bytes** (`OwnStepS.alloc`, the ghost
disjunct of `reads`). -/
theorem own_adopt_sized {Ψ : RetPolicy} {Qm : Nat → Prop} {cw : Nat → Prop} [DecidablePred cw] :
    OwnStepS A Ψ (fun _ => False) Qm 1 cw (fun _ => 0) (fun q => R₀.2.refs.count q) (single 0x100)
      sU₄S sE₀S :=
  .alloc adoptU_sized (fun q => by rw [R₀_refs]; exact Nat.zero_le _)
    (funext fun q => by
      show mineE q = mineV q + single 0x100 q - R₀.2.refs.count q
      rw [R₀_refs, mineE_eq]
      by_cases a : q = 0x100
      · subst a; decide
      by_cases b : q = 0x300
      · subst b; decide
      simp [mineV, heldOf, List.lookup, single, beq_false_of_ne b, a, b])
    (fun b hb hn => absurd ⟨.inr (by simp [gU₃, gU₂, gE₀]), hb⟩ hn)
    (funext fun b => propext ⟨False.elim, fun h => by simp [sE₀S, sE₀, gE₀] at h⟩) rfl
    (fun x o h h' => by
      by_cases e : x = 0x100
      · subst e
        change LeanHeap.ofList lE 0x100 = some o at h'
        cases h'
        exact .inr ⟨1, readerOf lE, rfl, ⟨1, Nat.le_refl _, by decide⟩, writesOnly_sized, by decide,
          ZeroPadded.of_not_ctor fun _ _ h => by cases h⟩
      · change LeanHeap.ofList lE x = some o at h'
        change gU₄.V.heap x = none at h
        rw [show gU₄.V.heap x = LeanHeap.ofList lE x by
          simp [gU₄, gU₃, gU₂, gE₀, VE, AllocView.retire, LeanHeap.erase, e]] at h
        rw [h] at h'; cases h')
    (fun _ _ h => h.elim) rfl (GState.callIdle_nil rfl) rfl rfl rfl

/-- **Its image in the projection is the new split step**: an adoption of an
empty array not encoded at the step's bytes. -/
theorem adopt_sized_split :
    OwnStepS.Split A 1 (fun q => R₀.2.refs.count q) (single 0x100) sU₄S sE₀S :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨adoptU_sized, 0x100, R₀, 1, by decide, rfl, rfl,
    ⟨1, Nat.le_refl _, by decide⟩, fun h => not_objAt_sized h.1⟩))))))

/-- **The discipline carried across it**: from the state before at any
bytes (`DisciplineS.withRd`) to the state after. -/
theorem discipline_sized {Ψ : RetPolicy} {P : Nat → Prop} {W : List Nat}
    (hd : DisciplineS (fun _ => False) P (fun _ => 0) W sU₄) :
    DisciplineS (fun _ => False) P (fun _ => 0) (sU₄S.g.callW W sE₀S.g) sE₀S :=
  DisciplineS.ownStepS (A := A) (Ψ := Ψ) (Q₀ := fun _ => False) (tid := 1) (hd.withRd rdE₁)
    own_adopt_sized (fun _ h => h) (fun _ h => h.elim)

/-! ### The discipline at concrete states

`DisciplineS` holds: at no writer of the call's it is `DisciplineP`
(`DisciplineS.iff_nil`), so a merged concrete `Discipline` is one
(`OwnApply.rdisc`, `rdiscS`); at the reuse run's state before the
adoption, the discipline holds outright (`discU₄`), so the discipline
across the sized adoption holds unconditionally (`discipline_sized_nil`);
and the call's fill writer's start from the state after it gives a state
of `DisciplineS` with a writer of the call's in flight (`disc_writer`,
`DisciplineS.ownStart`). -/

/-- **A merged discipline is one at no writer of the call's.** -/
theorem rdiscS : DisciplineS OwnApply.rQ (fun _ => False) OwnApply.rhf [] OwnApply.rs :=
  (DisciplineS.iff_nil rfl).mpr OwnApply.rdisc

/-- The heap before the adoption: the fill argument and the other thread's
empty array, the freed block's address empty. -/
def lU : List (Nat × Obj) := [(0x300, leaf 1), (0x500, SE)]

def hlU : List (Nat × Nat) := [(0x300, 1), (0x500, 1)]

theorem heapU₄ : gU₄.V.heap = LeanHeap.ofList lU := funext fun a => by
  show (if a = 0x100 then none else LeanHeap.ofList lE a) = LeanHeap.ofList lU a
  by_cases e : a = 0x100
  · subst e; decide
  · simp only [e, ↓reduceIte]
    simp [LeanHeap.ofList, lE, lU, List.lookup, beq_false_of_ne e]

theorem heldU₄ : gU₄.held = heldOf hlU := funext fun q => by
  show heldOf hlE q + R₀.2.refs.count q - single 0x100 q = heldOf hlU q
  rw [R₀_refs]
  by_cases a : q = 0x100
  · subst a; decide
  · simp [heldOf, hlE, hlU, List.lookup, single, a, beq_false_of_ne a]

theorem mineV_le (q : Nat) : mineV q + 0 ≤ gU₄.held q := by
  have := held_mineV q
  show mineV q + 0 ≤ heldOf hlE q + R₀.2.refs.count q - single 0x100 q
  rw [R₀_refs]; omega

/-- **The discipline before the adoption**: the call holds the fill
argument `0x300`, unshared and reached by no other thread; the other
thread holds the shared empty array; the freed block is the call's token. -/
theorem discU₄ : Discipline (fun _ => False) (fun _ => 0) sU₄ where
  noCallLoan _ h := by cases h <;> first | rfl | (rename_i h'; cases h')
  inv := show GlobalInv gU₄.V gU₄.held [] [] from
    ⟨by rw [heapU₄, heldU₄]; exact globalCount_of_check (l := lU) (by decide), fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl mineV_le
  committed := RunState.committed_of_nil rfl mineV_le
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList lU heapU₄
  threadLocal := RunState.threadLocal_of_ofList lU heapU₄
  present _ h := h.elim
  notDeleting _ h := h.elim
  retained _ _ h := h.elim
  owned _ _ h := h.elim
  staleSource _ _ h := absurd h (by simp [sU₄, gU₄, gU₃, gU₂, gE₀])
  pendingEdge := .of_nil rfl fun _ _ => by simp [sU₄, gU₄, gU₃, gU₂, gE₀]
  deletions := .empty rfl rfl
  tokens := ⟨fun _ _ h => h, fun _ h => by
    rcases h with h | h
    · exact h.2
    · exact h.elim⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne

/-- **The discipline across the sized adoption, unconditionally**: from
`discU₄` at no writer of the call's. -/
theorem discipline_sized_nil :
    DisciplineS (fun _ => False) (fun _ => False) (fun _ => 0) [] sE₀S := by
  have h := discipline_sized (Ψ := []) ((DisciplineS.iff_nil rfl).mpr discU₄)
  rwa [callW_nil_of (g := sU₄S.g) (g' := sE₀S.g) rfl []] at h

theorem parkedWf (q : Nat) : Wf.parked q = (if q = 0x100 then 1 else 0) + if q = 0x300 then 1 else 0 := by
  by_cases a : q = 0x100
  · subst a; decide
  by_cases b : q = 0x300
  · subst b; decide
  simp [Wf, EdgeWriter.parked, a, b]

/-- **A state of `DisciplineS` with a writer of the call's in flight**: the
fill writer `Wf` started (`start_f`) from the state after the adoption
(its bytes those before the size write, `DisciplineS.withRd`), its
destination indexed. -/
theorem disc_writer :
    DisciplineS (fun _ => False) (fun _ => False) (fun _ => 0) [0x100] sE₁ :=
  DisciplineS.ownStart (A := A) (w := Wf) (h := R₀.1) (cap := 1)
    (discipline_sized_nil.withRd (readerOf lE)) start_f rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl (by decide) List.not_mem_nil (GState.not_reserved_nil rfl _) rfl
    (fun _ => rfl) (fun _ h => nomatch h)
    (fun _ h => absurd h (by rw [GState.writers_nil rfl]; exact List.not_mem_nil)) (fun _ h => by cases h)
    (funext fun q => by
      show 0 = mineE q - Wf.parked q
      rw [parkedWf, mineE_eq]; omega)
    (fun q => by
      show Wf.parked q ≤ mineE q
      rw [parkedWf, mineE_eq]; omega)
    rfl rfl (GState.callIdle_nil rfl) rfl rfl

/-! ### The run -/

/-- The attribution along the run. -/
theorem keep_finishU : gE₀.keepW [] = [] := keepW_nil _
theorem callW_alloc : gU₃.callW [] gU₄ = [] := callW_nil_of rfl _
theorem callW_adopt : gU₄.callW [] gE₀ = [] := callW_nil_of rfl _
/-- **The call's start at the reused address is the call's**: the finished
copier left no writer there. -/
theorem callW_start : gE₀.callW [] gE₁ = [0x100] := by decide
theorem callW_store : gE₁.callW [0x100] gE₂ = [0x100] := by decide
theorem callW_finish : gE₂.callW [0x100] gE₃ = [] := by decide

/-- Before the call's start the address had the other thread's copier: its
destination was no call's then (`W = []`), and is the call's after. -/
example : (0x100 : Nat) ∉ ([] : List Nat) ∧ Wo.dst ∈ gU₀.writers.map (·.dst) ∧
    0x100 ∉ gE₀.writers.map (·.dst) := by decide

/-- `keepW` and `callW` with a call writer and another thread's writer in
flight together (the run above has at most one writer at a time): an env step
starting a writer at `0x600` keeps the call's `0x100` and not the new one; an
own step starting it attributes both to the call. -/
def Wx : EdgeWriter := { Wo with dst := 0x600 }

example : ({ gE₁ with pend := [.writer Wx, .writer Wf] } : GState).keepW [0x100] = [0x100] := by
  decide

example : gE₁.callW [0x100] ({ gE₁ with pend := [.writer Wx, .writer Wf] } : GState) =
    [0x600, 0x100] := by decide

/-- Another thread's writer in flight before the step is never the call's,
in either rule. -/
example : ({ gE₁ with pend := [.writer Wx, .writer Wf] } : GState).callW [0x100]
      ({ gE₁ with pend := [.writer Wx, .writer (Wf.stored 0x300)] } : GState) = [0x100] ∧
    ({ gE₁ with pend := [.writer Wx] } : GState).keepW [0x100] = [] := by decide

theorem noCheck (g : GState) (h : ∀ op ∈ g.pend, op.isStale = false) (a : Nat) :
    ¬ 0 < g.pend.count (.staleCheck 1 a) := by
  rw [Nat.not_lt, Nat.le_zero, List.count_eq_zero]
  intro hm; have := h _ hm; simp [PendingOp.isStale] at this

/-- **The reuse run**: the other thread's copier finishes and frees its
array, the call allocates the block, adopts a fresh array, and starts,
stores and finishes its own fill writer at the reused address. -/
theorem reuse_run {Ψ : RetPolicy} {Qm P : Nat → Prop} :
    GRunS.Seq A Ψ (fun _ => False) Qm P 1 (fun _ => 0) [] sU₀
      [⟨false, fun _ => 0, fun _ => 0, sU₁⟩,
       ⟨false, single 0x100, fun q => R₀.2.refs.count q, sU₂⟩,
       ⟨false, fun _ => 0, fun _ => 0, sU₃⟩,
       ⟨true, fun _ => 0, fun _ => 0, sU₄⟩,
       ⟨true, fun q => R₀.2.refs.count q, single 0x100, sE₀⟩,
       ⟨true, fun _ => 0, fun _ => 0, sE₁⟩,
       ⟨true, fun q => if Wf.movesIn 0x300 && q == 0x300 then 1 else 0, fun _ => 0, sE₂⟩,
       ⟨true, fun _ => 0, fun _ => 0, sE₃⟩] := by
  refine .env env_finish ?_
  rw [show sU₁.g.keepW [] = [] from keep_finishU]
  refine .env env_retire ?_
  rw [show sU₂.g.keepW [] = [] from keepW_nil _]
  refine .env env_free ?_
  rw [show sU₃.g.keepW [] = [] from keepW_nil _]
  refine .own own_alloc (fun a h => absurd h (noCheck _ (by simp [sU₃, gU₃, gU₂, gE₀]) a))
    (fun ⟨_, hw, _⟩ => by simp [GState.writers, sU₃, gU₃, gU₂, gE₀] at hw)
    (fun ⟨_, hw, _⟩ => by simp [GState.writers, sU₃, gU₃, gU₂, gE₀] at hw) ?_
  rw [show sU₃.g.callW [] sU₄.g = [] from callW_alloc]
  refine .own own_adopt (fun a h => absurd h (noCheck _ (by simp [sU₄, gU₄, gU₃, gU₂, gE₀]) a))
    (fun ⟨_, hw, _⟩ => by simp [GState.writers, sU₄, gU₄, gU₃, gU₂, gE₀] at hw)
    (fun ⟨_, hw, _⟩ => by simp [GState.writers, sU₄, gU₄, gU₃, gU₂, gE₀] at hw) ?_
  rw [show sU₄.g.callW [] sE₀.g = [] from callW_adopt]
  refine .own (own_start fun d => by rw [show sE₀.g.callW [] sE₁.g = [0x100] from callW_start]; simp)
    (fun a h => absurd h (noCheck _ (by simp [sE₀, gE₀]) a))
    (fun ⟨_, hw, _⟩ => by simp [GState.writers, sE₀, gE₀] at hw)
    (fun ⟨_, hw, _⟩ => by simp [GState.writers, sE₀, gE₀] at hw) ?_
  rw [show sE₀.g.callW [] sE₁.g = [0x100] from callW_start]
  refine .own (own_store fun d => by rw [show sE₁.g.callW [0x100] sE₂.g = [0x100] from callW_store]; simp)
    (fun a h => absurd h (noCheck _ (by simp [sE₁, gE₁, PendingOp.isStale]) a))
    (fun _ => by decide)
    (fun _ ⟨a, h⟩ => absurd h (noCheck _ (by simp [sE₁, gE₁, PendingOp.isStale]) a)) ?_
  rw [show sE₁.g.callW [0x100] sE₂.g = [0x100] from callW_store]
  refine .own (own_finish fun d => by rw [show sE₂.g.callW [0x100] sE₃.g = [] from callW_finish]; simp)
    (fun a h => absurd h (noCheck _ (by simp [sE₂, gE₂, gE₁, PendingOp.isStale]) a))
    (fun _ => by decide)
    (fun _ ⟨a, h⟩ => absurd h (noCheck _ (by simp [sE₂, gE₂, gE₁, PendingOp.isStale]) a)) ?_
  rw [show sE₂.g.callW [0x100] sE₃.g = [] from callW_finish]
  exact .done _ _

/-! ### A sized adoption tied to its writer (`GRunS.SeqT`)

`GRunS.SeqT` asks that after the call adopts an empty array with its
size word ahead at `n` (`GState.AdoptsAhead`), its next own step start a
writer there of size `n` (`GRunS.AdoptTie`). The sized adoption
(`own_adopt_sized`) followed by the fill's start at size 1 is a `SeqT`
run (`seqT_sized_run`), as it is with another thread's step between them
(`seqT_sized_env`), and a run's prefix may end between them
(`seqT_sized_prefix`); an own step after it starting no writer there
breaks the tie (`seqT_sized_no_start`), and so does a start of another
size: the call's copy of the other thread's empty array (size 0) after the
adoption with its word at 1 is an `OwnStepS` run and a `GRunS.Seq` one,
but not a `SeqT` one (`seqT_wrong_size`). The plain adoption, its word 0,
is no sized adoption (`adopts_ahead_unsized`). -/

theorem hlE_eq (q : Nat) :
    heldOf hlE q = (if q = 0x100 then 1 else 0) + (if q = 0x300 then 1 else 0) +
      if q = 0x500 then 1 else 0 := by
  by_cases a : q = 0x100
  · subst a; decide
  by_cases b : q = 0x300
  · subst b; decide
  by_cases d : q = 0x500
  · subst d; decide
  simp [heldOf, hlE, List.lookup, beq_false_of_ne a, beq_false_of_ne b, beq_false_of_ne d, a, b, d]

theorem mineV_eq (q : Nat) : mineV q = if q = 0x300 then 1 else 0 := by
  by_cases b : q = 0x300
  · subst b; decide
  simp [mineV, heldOf, List.lookup, beq_false_of_ne b, b]

/-- The fill's start from the sized adoption's bytes: its size word
already written, the start writes it again. -/
theorem start_fS : PendStepX A (fun _ => 0) (fun _ => 0) sE₀S.g gE₁ :=
  .start (w := Wf) (h := R₀.1) (cap := 1) rfl rfl rfl
    ⟨readerOf lE, writesOnly_sized, by decide⟩ rfl (by decide) List.not_mem_nil
    (fun h => GState.not_reserved_nil rfl _ h) rfl (fun _ => rfl) (fun _ h => nomatch h)
    (fun _ h => nomatch h) (fun _ h => nomatch h)
    (fun v hv _ => by cases hv; exact ⟨by decide, List.not_mem_nil, rfl⟩)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ _ => rfl) (by decide)

/-- **The call's start after the sized adoption**, as `own_start`. -/
theorem own_startS {cw : Nat → Prop} [DecidablePred cw] {Ψ : RetPolicy} {Qm : Nat → Prop} (hcw : ∀ d, cw d ↔ d = 0x100) :
    OwnStepS A Ψ (fun _ => False) Qm 1 cw (fun _ => 0) (fun _ => 0) (fun _ => 0) sE₀S sE₁ :=
  .writer start_fS (own_of hcw fun op hop => by
      simp only [sE₀S, sE₀, sE₁, gE₀, gE₁, List.nil_append, List.mem_singleton] at hop
      exact ⟨_, hop, rfl⟩)
    (fun q => by
      show 0 + gE₁.callPark _ q ≤ mineE q + gE₀.callPark _ q + 0
      rw [park₁ hcw, park₀, mineE_eq]; omega)
    (fun _ _ _ h => h)
    (fun w _ hw _ _ _ => by
      obtain rfl : w = Wf := by simpa [sE₁, gE₁] using hw
      exact ⟨R₀.1, rfl, rfl⟩)
    (funext fun q => by
      show 0 = mineE q + gE₀.callPark _ q + 0 - 0 - gE₁.callPark _ q
      rw [park₁ hcw, park₀, mineE_eq]; omega)
    (fun _ h => by
      rcases h with h | h
      · exact absurd rfl h
      · exact absurd h (Nat.lt_irrefl 0))
    (fun _ _ h => h.elim) rfl rfl (GState.callIdle_nil rfl) rfl rfl

/-- An adoption between the states of the call's allocation is at `0x100`. -/
theorem adopt_x {g g' : GState} {x n : Nat} (h0 : g.V.heap = gU₄.V.heap) (h1 : g'.V.heap = gE₀.V.heap)
    (h : g.AdoptsAhead g' x n) : x = 0x100 := by
  by_cases e : x = 0x100
  · exact e
  obtain ⟨hn, ⟨_, _, hs, -⟩, -⟩ := h
  rw [h0, show gU₄.V.heap x = LeanHeap.ofList lE x by
    simp [gU₄, gU₃, gU₂, gE₀, VE, AllocView.retire, LeanHeap.erase, e]] at hn
  rw [h1] at hs
  change LeanHeap.ofList lE x = some _ at hs
  rw [hn] at hs; cases hs

/-- **The sized adoption is one**, at `0x100` with its word at 1. -/
theorem adoptsS : sU₄S.g.AdoptsAhead sE₀S.g 0x100 1 :=
  ⟨by show gU₄.V.heap 0x100 = none; rw [heapU₄]; decide, ⟨R₀.1, 1, rfl, Nat.le_refl _⟩,
    Nat.one_pos, by decide, by decide⟩

/-- and the only one. -/
theorem adoptsS_eq {x n : Nat} (h : sU₄S.g.AdoptsAhead sE₀S.g x n) : x = 0x100 ∧ n = 1 := by
  obtain rfl := adopt_x (g := sU₄S.g) (g' := sE₀S.g) rfl rfl h
  exact ⟨rfl, h.unique adoptsS⟩

/-- **The plain adoption is no sized adoption**: its word reads 0. -/
theorem adopts_ahead_unsized (x n : Nat) : ¬ sU₄.g.AdoptsAhead sE₀.g x n := fun h => by
  obtain rfl := adopt_x (g := sU₄.g) (g' := sE₀.g) rfl rfl h
  have := WordAt.unique h.2.2.2.2 (show WordAt sE₀.g.rd (0x100 + Layout.offSize) 0 by decide)
    h.2.2.2.1 (by decide)
  exact absurd this (Nat.pos_iff_ne_zero.mp h.2.2.1)

/-- The tie's obligation after the sized adoption, met by the fill's start. -/
theorem tie_start :
    0x100 ∉ sE₀S.g.writers.map (·.dst) ∧
      ∃ w ∈ sE₁.g.writers, w.dst = 0x100 ∧ w.cursor = 0 ∧ w.size = 1 :=
  ⟨by simp [GState.writers, sE₀S, sE₀, gE₀], Wf, by simp [GState.writers, sE₁, gE₁, PendingOp.writer?],
    rfl, rfl, rfl⟩

/-- No writer is in flight after the sized adoption. -/
theorem writers_sE₀ : sE₀S.g.writers = [] := by simp [GState.writers, sE₀S, sE₀, gE₀]

/-- **The fill's start is sized**: its size word already reads 1. -/
theorem startsS : sE₀S.g.StartsSized sE₁.g := fun w hw _ => by
  obtain rfl : w = Wf := by simpa [GState.writers, sE₁, gE₁, PendingOp.writer?] using hw
  decide

/-- The trace of the sized adoption and the fill's start. -/
def trS : List RunStep :=
  [⟨true, fun q => R₀.2.refs.count q, single 0x100, sE₀S⟩, ⟨true, fun _ => 0, fun _ => 0, sE₁⟩]

/-- **The sized adoption, then the start, is a `SeqT` run.** -/
theorem seqT_sized_run {Ψ : RetPolicy} {Qm P : Nat → Prop} :
    GRunS.SeqT A Ψ (fun _ => False) Qm P 1 (fun _ => 0) [] sU₄S trS := by
  refine ⟨?_, .own (fun x n h => ?_) (.of_nil writers_sE₀)
    (.own (fun _ _ h => absurd rfl h.heap_ne) startsS trivial)⟩
  · refine .own own_adopt_sized (fun a h => absurd h (noCheck _ (by simp [sU₄S, sU₄, gU₄, gU₃, gU₂, gE₀]) a))
      (fun ⟨_, hw, _⟩ => by simp [GState.writers, sU₄S, sU₄, gU₄, gU₃, gU₂, gE₀] at hw)
      (fun ⟨_, hw, _⟩ => by simp [GState.writers, sU₄S, sU₄, gU₄, gU₃, gU₂, gE₀] at hw) ?_
    rw [show sU₄S.g.callW [] sE₀S.g = [] from callW_nil_of rfl _]
    refine .own (own_startS fun d => by
        rw [show sE₀S.g.callW [] sE₁.g = [0x100] by decide]; simp)
      (fun a h => absurd h (noCheck _ (by simp [sE₀S, sE₀, gE₀]) a))
      (fun ⟨_, hw, _⟩ => by simp [GState.writers, sE₀S, sE₀, gE₀] at hw)
      (fun ⟨_, hw, _⟩ => by simp [GState.writers, sE₀S, sE₀, gE₀] at hw) (.done _ _)
  · obtain ⟨rfl, rfl⟩ := adoptsS_eq h
    exact tie_start

/-- **A run's prefix may end between the adoption and the start.** -/
theorem seqT_sized_prefix {Ψ : RetPolicy} {Qm P : Nat → Prop} :
    GRunS.SeqT A Ψ (fun _ => False) Qm P 1 (fun _ => 0) [] sU₄S
      [⟨true, fun q => R₀.2.refs.count q, single 0x100, sE₀S⟩] :=
  ⟨.own own_adopt_sized (fun a h => absurd h (noCheck _ (by simp [sU₄S, sU₄, gU₄, gU₃, gU₂, gE₀]) a))
      (fun ⟨_, hw, _⟩ => by simp [GState.writers, sU₄S, sU₄, gU₄, gU₃, gU₂, gE₀] at hw)
      (fun ⟨_, hw, _⟩ => by simp [GState.writers, sU₄S, sU₄, gU₄, gU₃, gU₂, gE₀] at hw) (.done _ _),
    .own (fun _ _ _ => trivial) (.of_nil writers_sE₀) trivial⟩

/-- **An own step after the sized adoption starting no writer at its
address breaks the tie**, whatever the step and the rest of the run. -/
theorem seqT_sized_no_start {Ψ : RetPolicy} {Qm P : Nat → Prop} {c p : Nat → Nat}
    (st : RunStep) (tr : List RunStep) (hown : st.own = true)
    (hw : ∀ w ∈ st.post.g.writers, w.dst ≠ 0x100) :
    ¬ GRunS.SeqT A Ψ (fun _ => False) Qm P 1 (fun _ => 0) [] sU₄S (⟨true, c, p, sE₀S⟩ :: st :: tr) :=
  fun ⟨_, tie⟩ => by
    obtain ⟨b, c', p', s'⟩ := st
    cases hown
    have h : 0x100 ∉ sE₀S.g.writers.map (·.dst) ∧
        ∃ w ∈ s'.g.writers, w.dst = 0x100 ∧ w.cursor = 0 ∧ w.size = 1 :=
      ((GRunS.AdoptTie.cons_iff.mp tie).1 rfl).1 0x100 1 adoptsS
    obtain ⟨-, w, hw', hd, -⟩ := h
    exact hw w hw' hd

/-- **Another thread's step that changes nothing**, between the
adoption and the start (`EnvStepX.assumed` at no reference). -/
theorem stutterE {Ψ : RetPolicy} {Q P : Nat → Prop} :
    EnvStepX A Ψ Q P (fun _ => 0) (fun _ => 0) (fun _ => 0) sE₀S.g sE₀S.g :=
  .assumed (own := fun _ => 0) (fun _ => Nat.zero_le _) (fun _ h => absurd rfl h) rfl
    (fun _ => Nat.zero_le _) id rfl rfl rfl (fun _ _ h h' => by rw [h] at h'; cases h')
    (fun _ o h => ⟨o, h⟩) rfl rfl (fun _ _ _ h h' => by rw [h] at h'; cases h'; rfl)
    (fun _ _ h h' => by rw [h] at h'; cases h') (fun _ _ h => h) (fun _ _ _ _ _ => rfl)
    rfl rfl rfl rfl

theorem mineE_le (q : Nat) : 0 + mineE q + 0 ≤ heldOf hlE q := by
  rw [mineE_eq, hlE_eq]; omega

theorem env_stutter {Ψ : RetPolicy} {Q P : Nat → Prop} :
    OtherStepT A Ψ Q P 1 (· ∈ ([] : List Nat)) (fun _ => 0) (fun _ => 0) (fun _ => 0) sE₀S sE₀S where
  step := stutterE
  notCall := RunState.notCall_of_nil rfl rfl mineE_le
  notPending := notPending_nil rfl rfl rfl mineE_le
  mine_eq := rfl
  access x hx := by
    rcases hx with hx | hx
    · exact absurd hx (not_changed_heap rfl rfl x)
    · exact absurd hx (Nat.lt_irrefl 0)
  stores x o' y hx hlt := by
    rw [hx] at hlt; exact absurd hlt (Nat.lt_irrefl _)
  notHeld x _ _ _ hne := absurd hne (not_changed_heap rfl rfl x)
  visibleGain x o o' y ho ho' hlt _ _ := by
    rw [ho] at ho'; cases ho'; exact absurd hlt (Nat.lt_irrefl _)
  mineTok_eq := rfl
  hfTok_eq := rfl
  tokens _ h := by rcases h with h | h <;> exact h.elim
  staleRule _ _ _ _ hne := absurd rfl hne
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  newReserved _ h := absurd h (GState.not_reserved_nil rfl _)
  writerFrame _ hw _ := by simp [GState.writers, sE₀S, sE₀, gE₀] at hw
  callMarks := rfl
  pend_eq := .inl rfl
  pendFrame := GState.PendKept.of_nil rfl
  callChecks _ := rfl
  callWriters _ _ := rfl
  checkAccess _ _ h := absurd h (Nat.lt_irrefl _)
  callWin := rfl
  callWinRec _ _ _ _ := rfl
  noCallLoan _ _ := rfl

/-- **The tie across another thread's step**: the sized adoption, a step
of another thread, then the start, is a `SeqT` run (`RunStep.NextOwn`
skips the other thread's step). -/
theorem seqT_sized_env {Ψ : RetPolicy} {Qm P : Nat → Prop} :
    GRunS.SeqT A Ψ (fun _ => False) Qm P 1 (fun _ => 0) [] sU₄S
      [⟨true, fun q => R₀.2.refs.count q, single 0x100, sE₀S⟩, ⟨false, fun _ => 0, fun _ => 0, sE₀S⟩,
       ⟨true, fun _ => 0, fun _ => 0, sE₁⟩] := by
  refine ⟨?_, .own (fun x n h => ?_) (.of_nil writers_sE₀)
    (.env (.own (fun _ _ h => absurd rfl h.heap_ne) startsS trivial))⟩
  · refine .own own_adopt_sized (fun a h => absurd h (noCheck _ (by simp [sU₄S, sU₄, gU₄, gU₃, gU₂, gE₀]) a))
      (fun ⟨_, hw, _⟩ => by simp [GState.writers, sU₄S, sU₄, gU₄, gU₃, gU₂, gE₀] at hw)
      (fun ⟨_, hw, _⟩ => by simp [GState.writers, sU₄S, sU₄, gU₄, gU₃, gU₂, gE₀] at hw) ?_
    rw [show sU₄S.g.callW [] sE₀S.g = [] from callW_nil_of rfl _]
    refine .env env_stutter ?_
    rw [show sE₀S.g.keepW [] = [] from keepW_nil _]
    exact .own (own_startS fun d => by
        rw [show sE₀S.g.callW [] sE₁.g = [0x100] by decide]; simp)
      (fun a h => absurd h (noCheck _ (by simp [sE₀S, sE₀, gE₀]) a))
      (fun ⟨_, hw, _⟩ => by simp [GState.writers, sE₀S, sE₀, gE₀] at hw)
      (fun ⟨_, hw, _⟩ => by simp [GState.writers, sE₀S, sE₀, gE₀] at hw) (.done _ _)
  · obtain ⟨rfl, rfl⟩ := adoptsS_eq h
    exact tie_start

/-! #### The wrong size

The call also holds the other thread's empty shared array `0x500` (`SE`,
capacity 1), and after the sized adoption (its word at 1) starts a copy of
it, of size 0 (`Wo`), into the adopted array: `lean_copy_expand_array` of
an empty array allocates `lean_alloc_array(0, 1)`, whose word is 0, so the
runtime has no such run. Each step is an `OwnStepS` one and the run a
`GRunS.Seq` one; the tie rejects it. -/

def mineVC : Nat → Nat := heldOf [(0x300, 1), (0x500, 1)]

theorem mineVC_eq (q : Nat) : mineVC q = (if q = 0x300 then 1 else 0) + if q = 0x500 then 1 else 0 := by
  by_cases b : q = 0x300
  · subst b; decide
  by_cases d : q = 0x500
  · subst d; decide
  simp [mineVC, heldOf, List.lookup, beq_false_of_ne b, beq_false_of_ne d, b, d]

def sU₄C : RunState := { sU₄S with mine := mineVC }
def sE₀C : RunState := { sE₀S with mine := heldOf hlE }

/-- **The sized adoption, the call holding `0x500` too.** -/
theorem own_adopt_C {Ψ : RetPolicy} {Qm : Nat → Prop} {cw : Nat → Prop} [DecidablePred cw] :
    OwnStepS A Ψ (fun _ => False) Qm 1 cw (fun _ => 0) (fun q => R₀.2.refs.count q) (single 0x100)
      sU₄C sE₀C :=
  .alloc adoptU_sized (fun q => by rw [R₀_refs]; exact Nat.zero_le _)
    (funext fun q => by
      show heldOf hlE q = mineVC q + single 0x100 q - R₀.2.refs.count q
      rw [R₀_refs, hlE_eq, mineVC_eq]; simp only [single]; omega)
    (fun b hb hn => absurd ⟨.inr (by simp [gU₃, gU₂, gE₀]), hb⟩ hn)
    (funext fun b => propext ⟨False.elim, fun h => by simp [sE₀C, sE₀S, sE₀, gE₀] at h⟩) rfl
    (fun x o h h' => by
      by_cases e : x = 0x100
      · subst e
        change LeanHeap.ofList lE 0x100 = some o at h'
        cases h'
        exact .inr ⟨1, readerOf lE, rfl, ⟨1, Nat.le_refl _, by decide⟩, writesOnly_sized, by decide,
          ZeroPadded.of_not_ctor fun _ _ h => by cases h⟩
      · change LeanHeap.ofList lE x = some o at h'
        change gU₄.V.heap x = none at h
        rw [show gU₄.V.heap x = LeanHeap.ofList lE x by
          simp [gU₄, gU₃, gU₂, gE₀, VE, AllocView.retire, LeanHeap.erase, e]] at h
        rw [h] at h'; cases h')
    (fun _ _ h => h.elim) rfl (GState.callIdle_nil rfl) rfl rfl rfl

/-- The copy's start, size 0, from the sized adoption's bytes: it writes
the word back to 0. -/
theorem start_o : PendStepX A (fun _ => 0) (fun _ => 0) sE₀C.g gU₀ :=
  .start (w := Wo) (h := R₀.1) (cap := 1) rfl rfl rfl
    ⟨readerOf lE, writesOnly_sized, by decide⟩ rfl (by decide) List.not_mem_nil
    (fun h => GState.not_reserved_nil rfl _ h) rfl (fun _ => rfl) (fun _ h => nomatch h)
    (fun _ h => nomatch h)
    (fun _ e => by cases e; exact ⟨by decide, List.not_mem_nil, fun _ => rfl, SE.1, 1, [], rfl, rfl, by decide⟩)
    (fun _ hv => by cases hv)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (fun x hx => by
      show readerOf lE x = rdE₁ x
      unfold rdE₁
      rw [ite_eq_right (by simp only [Layout.offSize, Wo] at hx; omega)])
    (by decide)

theorem parkU₀ {cw : Nat → Prop} [DecidablePred cw] (hcw : ∀ d, cw d ↔ d = 0x100) (q : Nat) :
    gU₀.callPark cw q = (if q = 0x100 then 1 else 0) + if q = 0x500 then 1 else 0 := by
  simp [GState.callPark, GState.writers, gU₀, PendingOp.writer?, Wo, EdgeWriter.parked, hcw]

/-- **The copy's start, the call's step**: it parks the destination and
the source. -/
theorem own_start_o {cw : Nat → Prop} [DecidablePred cw] {Ψ : RetPolicy} {Qm : Nat → Prop} (hcw : ∀ d, cw d ↔ d = 0x100) :
    OwnStepS A Ψ (fun _ => False) Qm 1 cw (fun _ => 0) (fun _ => 0) (fun _ => 0) sE₀C sU₀ :=
  .writer start_o (own_of hcw fun op hop => by
      simp only [sE₀C, sE₀S, sE₀, sU₀, gE₀, gU₀, List.nil_append, List.mem_singleton] at hop
      exact ⟨_, hop, rfl⟩)
    (fun q => by
      show 0 + gU₀.callPark _ q ≤ heldOf hlE q + gE₀.callPark _ q + 0
      rw [parkU₀ hcw, park₀, hlE_eq]; omega)
    (fun _ _ _ h => h)
    (fun w v hw _ _ hv => by
      obtain rfl : w = Wo := by simpa [sU₀, gU₀] using hw
      cases hv)
    (funext fun q => by
      show mineV q = heldOf hlE q + gE₀.callPark _ q + 0 - 0 - gU₀.callPark _ q
      rw [parkU₀ hcw, park₀, hlE_eq, mineV_eq]; omega)
    (fun _ h => by
      rcases h with h | h
      · exact absurd rfl h
      · exact absurd h (Nat.lt_irrefl 0))
    (fun _ _ h => h.elim) rfl rfl (GState.callIdle_nil rfl) rfl rfl

/-- The trace of the sized adoption and the copy's start at size 0. -/
def trC : List RunStep :=
  [⟨true, fun q => R₀.2.refs.count q, single 0x100, sE₀C⟩, ⟨true, fun _ => 0, fun _ => 0, sU₀⟩]

/-- **The wrong size: a `GRunS.Seq` run, not a `SeqT` one.** -/
theorem seqT_wrong_size {Ψ : RetPolicy} {Qm P : Nat → Prop} :
    GRunS.Seq A Ψ (fun _ => False) Qm P 1 (fun _ => 0) [] sU₄C trC ∧
      ¬ GRunS.SeqT A Ψ (fun _ => False) Qm P 1 (fun _ => 0) [] sU₄C trC := by
  refine ⟨?_, fun ⟨_, tie⟩ => ?_⟩
  · refine .own own_adopt_C (fun a h => absurd h (noCheck _ (by simp [sU₄C, sU₄S, sU₄, gU₄, gU₃, gU₂, gE₀]) a))
      (fun ⟨_, hw, _⟩ => by simp [GState.writers, sU₄C, sU₄S, sU₄, gU₄, gU₃, gU₂, gE₀] at hw)
      (fun ⟨_, hw, _⟩ => by simp [GState.writers, sU₄C, sU₄S, sU₄, gU₄, gU₃, gU₂, gE₀] at hw) ?_
    rw [show sU₄C.g.callW [] sE₀C.g = [] from callW_nil_of rfl _]
    exact .own (own_start_o fun d => by
        rw [show sE₀C.g.callW [] sU₀.g = [0x100] by decide]; simp)
      (fun a h => absurd h (noCheck _ (by simp [sE₀C, sE₀S, sE₀, gE₀]) a))
      (fun ⟨_, hw, _⟩ => by simp [GState.writers, sE₀C, sE₀S, sE₀, gE₀] at hw)
      (fun ⟨_, hw, _⟩ => by simp [GState.writers, sE₀C, sE₀S, sE₀, gE₀] at hw) (.done _ _)
  · have h : 0x100 ∉ sE₀C.g.writers.map (·.dst) ∧
        ∃ w ∈ sU₀.g.writers, w.dst = 0x100 ∧ w.cursor = 0 ∧ w.size = 1 :=
      ((GRunS.AdoptTie.cons_iff.mp tie).1 rfl).1 0x100 1 adoptsS
    obtain ⟨-, w, hw, -, -, hs⟩ := h
    obtain rfl : w = Wo := by simpa [GState.writers, sU₀, gU₀, PendingOp.writer?] using hw
    exact absurd hs (by decide)

/-- **The wrong size, from after the adoption**: the trace of the copy's
start alone, from the sized adoption's state, is a `GRunS.Seq` run but
not a `SeqT` one: no adoption is in it, and the start of size 0 finds the
word at 1 (`GState.StartsSized`, checked at every size). -/
theorem seqT_wrong_size_suffix {Ψ : RetPolicy} {Qm P : Nat → Prop} :
    GRunS.Seq A Ψ (fun _ => False) Qm P 1 (fun _ => 0) [] sE₀C [⟨true, fun _ => 0, fun _ => 0, sU₀⟩] ∧
      ¬ GRunS.SeqT A Ψ (fun _ => False) Qm P 1 (fun _ => 0) [] sE₀C
        [⟨true, fun _ => 0, fun _ => 0, sU₀⟩] := by
  refine ⟨?_, fun ⟨_, tie⟩ => ?_⟩
  · exact .own (own_start_o fun d => by
        rw [show sE₀C.g.callW [] sU₀.g = [0x100] by decide]; simp)
      (fun a h => absurd h (noCheck _ (by simp [sE₀C, sE₀S, sE₀, gE₀]) a))
      (fun ⟨_, hw, _⟩ => by simp [GState.writers, sE₀C, sE₀S, sE₀, gE₀] at hw)
      (fun ⟨_, hw, _⟩ => by simp [GState.writers, sE₀C, sE₀S, sE₀, gE₀] at hw) (.done _ _)
  · have hs := ((GRunS.AdoptTie.cons_iff.mp tie).1 rfl).2 Wo
      (by simp [GState.writers, sU₀, gU₀, PendingOp.writer?])
      (by simp [GState.writers, sE₀C, sE₀S, sE₀, gE₀])
    have := WordAt.unique hs adoptsS.2.2.2.2 (by decide) (by decide)
    exact absurd this (by decide)

/-! #### The copy of an empty array, faithfully

`lean_copy_expand_array` of the empty array `SE` allocates
`lean_alloc_array(0, 1)` (object.cpp:2425-2430), its word 0: the call
adopts it encoded (`adoptU`, the word 0) and starts the copy of size 0
there (`Wo`). The run is a `SeqT` one: the encoded adoption adopts nothing
ahead (`adopts_ahead_unsized`), and the start of size 0 finds the word at
0 (`GState.StartsSized`, at size 0). -/

def sU₄H : RunState := { sU₄ with mine := mineVC }
def sE₀H : RunState := { sE₀ with mine := heldOf hlE }

/-- **The encoded adoption, the call holding `0x500` too.** -/
theorem own_adopt_H {Ψ : RetPolicy} {Qm : Nat → Prop} {cw : Nat → Prop} [DecidablePred cw] :
    OwnStepS A Ψ (fun _ => False) Qm 1 cw (fun _ => 0) (fun q => R₀.2.refs.count q) (single 0x100)
      sU₄H sE₀H :=
  .alloc adoptU (fun q => by rw [R₀_refs]; exact Nat.zero_le _)
    (funext fun q => by
      show heldOf hlE q = mineVC q + single 0x100 q - R₀.2.refs.count q
      rw [R₀_refs, hlE_eq, mineVC_eq]; simp only [single]; omega)
    (fun b hb hn => absurd ⟨.inr (by simp [gU₃, gU₂, gE₀]), hb⟩ hn)
    (funext fun b => propext ⟨False.elim, fun h => by simp [sE₀H, sE₀, gE₀] at h⟩) rfl
    (fun x o h h' => by
      by_cases e : x = 0x100
      · subst e
        change LeanHeap.ofList lE 0x100 = some o at h'
        cases h'
        exact .inl ⟨by decide, ZeroPadded.of_not_ctor fun _ _ h => by cases h⟩
      · change LeanHeap.ofList lE x = some o at h'
        change gU₄.V.heap x = none at h
        rw [show gU₄.V.heap x = LeanHeap.ofList lE x by
          simp [gU₄, gU₃, gU₂, gE₀, VE, AllocView.retire, LeanHeap.erase, e]] at h
        rw [h] at h'; cases h')
    (fun _ _ h => h.elim) rfl (GState.callIdle_nil rfl) rfl rfl rfl

/-- The copy's start, size 0, from the encoded adoption's bytes, its word
0. -/
theorem start_o₀ : PendStepX A (fun _ => 0) (fun _ => 0) gE₀ gU₀ :=
  .start (w := Wo) (h := R₀.1) (cap := 1) rfl rfl rfl
    ⟨readerOf lE, fun _ _ => rfl, by decide⟩ rfl (by decide) List.not_mem_nil
    (fun h => GState.not_reserved_nil rfl _ h) rfl (fun _ => rfl) (fun _ h => nomatch h)
    (fun _ h => nomatch h)
    (fun _ e => by cases e; exact ⟨by decide, List.not_mem_nil, fun _ => rfl, SE.1, 1, [], rfl, rfl, by decide⟩)
    (fun _ hv => by cases hv)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (fun _ _ => rfl)
    (by decide)

/-- **The copy's start from the encoded adoption, the call's step.** -/
theorem own_start_o₀ {cw : Nat → Prop} [DecidablePred cw] {Ψ : RetPolicy} {Qm : Nat → Prop} (hcw : ∀ d, cw d ↔ d = 0x100) :
    OwnStepS A Ψ (fun _ => False) Qm 1 cw (fun _ => 0) (fun _ => 0) (fun _ => 0) sE₀H sU₀ :=
  .writer start_o₀ (own_of hcw fun op hop => by
      simp only [sE₀H, sE₀, sU₀, gE₀, gU₀, List.nil_append, List.mem_singleton] at hop
      exact ⟨_, hop, rfl⟩)
    (fun q => by
      show 0 + gU₀.callPark _ q ≤ heldOf hlE q + gE₀.callPark _ q + 0
      rw [parkU₀ hcw, park₀, hlE_eq]; omega)
    (fun _ _ _ h => h)
    (fun w v hw _ _ hv => by
      obtain rfl : w = Wo := by simpa [sU₀, gU₀] using hw
      cases hv)
    (funext fun q => by
      show mineV q = heldOf hlE q + gE₀.callPark _ q + 0 - 0 - gU₀.callPark _ q
      rw [parkU₀ hcw, park₀, hlE_eq, mineV_eq]; omega)
    (fun _ h => by
      rcases h with h | h
      · exact absurd rfl h
      · exact absurd h (Nat.lt_irrefl 0))
    (fun _ _ h => h.elim) rfl rfl (GState.callIdle_nil rfl) rfl rfl

/-- The start of size 0 finds the word at 0. -/
theorem startsO : sE₀H.g.StartsSized sU₀.g := fun w hw _ => by
  obtain rfl : w = Wo := by simpa [GState.writers, sU₀, gU₀, PendingOp.writer?] using hw
  decide

/-- The trace of the encoded adoption and the copy's start at size 0. -/
def trO : List RunStep :=
  [⟨true, fun q => R₀.2.refs.count q, single 0x100, sE₀H⟩, ⟨true, fun _ => 0, fun _ => 0, sU₀⟩]

/-- **The copy of an empty array is a `SeqT` run**: a writer of size 0
starts at the word 0, the unguarded `GState.StartsSized` admitting the
runtime's size-0 path. -/
theorem seqT_empty_copy {Ψ : RetPolicy} {Qm P : Nat → Prop} :
    GRunS.SeqT A Ψ (fun _ => False) Qm P 1 (fun _ => 0) [] sU₄H trO := by
  refine ⟨?_, .own (fun x n h => absurd h (adopts_ahead_unsized x n))
    (.of_nil (by simp [GState.writers, sE₀H, sE₀, gE₀]))
    (.own (fun _ _ h => absurd rfl h.heap_ne) startsO trivial)⟩
  refine .own own_adopt_H (fun a h => absurd h (noCheck _ (by simp [sU₄H, sU₄, gU₄, gU₃, gU₂, gE₀]) a))
    (fun ⟨_, hw, _⟩ => by simp [GState.writers, sU₄H, sU₄, gU₄, gU₃, gU₂, gE₀] at hw)
    (fun ⟨_, hw, _⟩ => by simp [GState.writers, sU₄H, sU₄, gU₄, gU₃, gU₂, gE₀] at hw) ?_
  rw [show sU₄H.g.callW [] sE₀H.g = [] from callW_nil_of rfl _]
  exact .own (own_start_o₀ fun d => by
      rw [show sE₀H.g.callW [] sU₀.g = [0x100] by decide]; simp)
    (fun a h => absurd h (noCheck _ (by simp [sE₀H, sE₀, gE₀]) a))
    (fun ⟨_, hw, _⟩ => by simp [GState.writers, sE₀H, sE₀, gE₀] at hw)
    (fun ⟨_, hw, _⟩ => by simp [GState.writers, sE₀H, sE₀, gE₀] at hw) (.done _ _)

/-! #### The lookahead from another thread's step's state

`RunStep.NextOwn` asks its predicate of the state the call's next own
step starts from, the last other thread's step's post-state: here `sE₁`
(a writer in flight), not the state before it, `sE₀` (none). -/

theorem nextOwn_post :
    RunStep.NextOwn (fun t _ => t.g.writers = [Wf]) sE₀
      [⟨false, fun _ => 0, fun _ => 0, sE₁⟩, ⟨true, fun _ => 0, fun _ => 0, sE₂⟩] := by
  show sE₁.g.writers = [Wf]
  decide

theorem nextOwn_not_pre :
    ¬ RunStep.NextOwn (fun t _ => t.g.writers = []) sE₀
      [⟨false, fun _ => 0, fun _ => 0, sE₁⟩, ⟨true, fun _ => 0, fun _ => 0, sE₂⟩] := fun h => by
  have h' : sE₁.g.writers = [] := h
  exact absurd h' (by decide)

/-! #### The reuse run, faithfully

The reuse run's fill starts from the encoded adoption, its word 0, the
start writing the word (`reuse_run`): a `GRunS.Seq` run, not a `SeqT` one
(`reuse_not_seqT`), since `lean_mk_array`'s array is born with its size
(`lean_alloc_array(1, 1)`, object.cpp:2410, lean.h:1050). With the call's
allocation writing the size word into the raw block and the adoption
taking it ahead (`own_adopt_sized`), the same run is a `SeqT` one
(`reuse_run_sized`). -/

/-- The trace of the reuse run. -/
def trU : List RunStep :=
  [⟨false, fun _ => 0, fun _ => 0, sU₁⟩,
   ⟨false, single 0x100, fun q => R₀.2.refs.count q, sU₂⟩,
   ⟨false, fun _ => 0, fun _ => 0, sU₃⟩,
   ⟨true, fun _ => 0, fun _ => 0, sU₄⟩,
   ⟨true, fun q => R₀.2.refs.count q, single 0x100, sE₀⟩,
   ⟨true, fun _ => 0, fun _ => 0, sE₁⟩,
   ⟨true, fun q => if Wf.movesIn 0x300 && q == 0x300 then 1 else 0, fun _ => 0, sE₂⟩,
   ⟨true, fun _ => 0, fun _ => 0, sE₃⟩]

/-- **The reuse run is a `Seq` run, not a `SeqT` one**: its fill of size
1 starts at a size word of 0. -/
theorem reuse_not_seqT {Ψ : RetPolicy} {Qm P : Nat → Prop} :
    GRunS.Seq A Ψ (fun _ => False) Qm P 1 (fun _ => 0) [] sU₀ trU ∧
      ¬ GRunS.SeqT A Ψ (fun _ => False) Qm P 1 (fun _ => 0) [] sU₀ trU := by
  refine ⟨reuse_run, fun ⟨_, tie⟩ => ?_⟩
  have h₅ := (GRunS.AdoptTie.cons_iff.mp (GRunS.AdoptTie.cons_iff.mp (GRunS.AdoptTie.cons_iff.mp
    (GRunS.AdoptTie.cons_iff.mp (GRunS.AdoptTie.cons_iff.mp tie).2).2).2).2).2
  have hs := ((GRunS.AdoptTie.cons_iff.mp h₅).1 rfl).2 Wf
    (by simp [GState.writers, sE₁, gE₁, PendingOp.writer?]) (by simp [GState.writers, sE₀, gE₀])
  have := WordAt.unique hs (show WordAt sE₀.g.rd (0x100 + Layout.offSize) 0 by decide)
    (by decide) (by decide)
  exact absurd this (by decide)

/-- The call's allocation writing the size word into the raw block. -/
theorem allocUS : AllocStep A (fun _ => 0) (fun _ => 0) gU₃ sU₄S.g :=
  .alloc (p := 0x100) (n := 32) (by decide) (by decide)
    ⟨fun a o h => by
        change (if a = 0x100 then none else LeanHeap.ofList lE a) = some o at h
        split at h
        · cases h
        · rename_i ha
          exact (by decide : ∀ p ∈ lE, p.1 ≠ 0x100 → 0x100 + 32 ≤ p.1 ∨ p.1 + p.2.extent ≤ 0x100)
            _ (mem_of_lookup h) ha,
      fun b hb => by simp [gU₃, gU₂, gE₀, VE, AllocView.retire] at hb,
      fun b hb => (by decide : ∀ b ∈ gU₃.V.blocks, 0x100 + 32 ≤ b.1 ∨ b.1 + b.2 ≤ 0x100) b hb⟩
    rfl
    (fun x hx => by
      show rdE₁ x = readerOf lE x
      unfold rdE₁
      rw [ite_eq_right (by omega)])
    rfl rfl rfl rfl rfl rfl (by unfold Packable; decide) (by decide)

/-- **The call's allocation, its size word written.** -/
theorem own_allocS {Ψ : RetPolicy} {Qm : Nat → Prop} {cw : Nat → Prop} [DecidablePred cw] :
    OwnStepS A Ψ (fun _ => False) Qm 1 cw (fun _ => 0) (fun _ => 0) (fun _ => 0) sU₃ sU₄S :=
  .alloc allocUS (fun _ => Nat.zero_le _) (funext fun _ => rfl)
    (fun b hb => absurd hb (by
      rw [show sU₃.g.raw ++ sU₃.g.resv = [] by decide]; exact List.not_mem_nil)) rfl rfl
    (fun x o h h' => by
      change gU₃.V.heap x = some o at h'
      change gU₃.V.heap x = none at h
      rw [h] at h'; cases h')
    (fun _ _ h => h.elim) rfl (GState.callIdle_nil rfl) rfl rfl rfl

/-- No adoption at the store: the array's body gains its slot. -/
theorem store_no_adopt (x n : Nat) : ¬ sE₁.g.AdoptsAhead sE₂.g x n := fun h => by
  obtain ⟨h0, ⟨_, _, h1, -⟩, -⟩ := h
  change (if x = 0x100 then some (R₀.1, ObjBody.array 1 ([] ++ [0x300])) else VE.heap x) = _ at h1
  change VE.heap x = none at h0
  split at h1
  · simp at h1
  · rw [h0] at h1; cases h1

/-- **The reuse run, its size word written at the allocation, is a
`SeqT` run.** -/
theorem reuse_run_sized {Ψ : RetPolicy} {Qm P : Nat → Prop} :
    GRunS.SeqT A Ψ (fun _ => False) Qm P 1 (fun _ => 0) [] sU₀
      [⟨false, fun _ => 0, fun _ => 0, sU₁⟩,
       ⟨false, single 0x100, fun q => R₀.2.refs.count q, sU₂⟩,
       ⟨false, fun _ => 0, fun _ => 0, sU₃⟩,
       ⟨true, fun _ => 0, fun _ => 0, sU₄S⟩,
       ⟨true, fun q => R₀.2.refs.count q, single 0x100, sE₀S⟩,
       ⟨true, fun _ => 0, fun _ => 0, sE₁⟩,
       ⟨true, fun q => if Wf.movesIn 0x300 && q == 0x300 then 1 else 0, fun _ => 0, sE₂⟩,
       ⟨true, fun _ => 0, fun _ => 0, sE₃⟩] := by
  refine ⟨?_, .env (.env (.env (.own (fun _ _ h => absurd rfl h.heap_ne)
    (.of_nil (by simp [GState.writers, sU₄S, sU₄, gU₄, gU₃, gU₂, gE₀]))
    (.own (fun x n h => ?_) (.of_nil writers_sE₀)
    (.own (fun _ _ h => absurd rfl h.heap_ne) startsS
    (.own (fun x n h => absurd h (store_no_adopt x n)) (.of_dst (by decide))
    (.own (fun _ _ h => absurd rfl h.heap_ne) (.of_nil rfl) trivial)))))))⟩
  · refine .env env_finish ?_
    rw [show sU₁.g.keepW [] = [] from keep_finishU]
    refine .env env_retire ?_
    rw [show sU₂.g.keepW [] = [] from keepW_nil _]
    refine .env env_free ?_
    rw [show sU₃.g.keepW [] = [] from keepW_nil _]
    refine .own own_allocS (fun a h => absurd h (noCheck _ (by simp [sU₃, gU₃, gU₂, gE₀]) a))
      (fun ⟨_, hw, _⟩ => by simp [GState.writers, sU₃, gU₃, gU₂, gE₀] at hw)
      (fun ⟨_, hw, _⟩ => by simp [GState.writers, sU₃, gU₃, gU₂, gE₀] at hw) ?_
    rw [show sU₃.g.callW [] sU₄S.g = [] from callW_nil_of rfl _]
    refine .own own_adopt_sized (fun a h => absurd h (noCheck _ (by simp [sU₄S, sU₄, gU₄, gU₃, gU₂, gE₀]) a))
      (fun ⟨_, hw, _⟩ => by simp [GState.writers, sU₄S, sU₄, gU₄, gU₃, gU₂, gE₀] at hw)
      (fun ⟨_, hw, _⟩ => by simp [GState.writers, sU₄S, sU₄, gU₄, gU₃, gU₂, gE₀] at hw) ?_
    rw [show sU₄S.g.callW [] sE₀S.g = [] from callW_nil_of rfl _]
    refine .own (own_startS fun d => by
        rw [show sE₀S.g.callW [] sE₁.g = [0x100] by decide]; simp)
      (fun a h => absurd h (noCheck _ (by simp [sE₀S, sE₀, gE₀]) a))
      (fun ⟨_, hw, _⟩ => by simp [GState.writers, sE₀S, sE₀, gE₀] at hw)
      (fun ⟨_, hw, _⟩ => by simp [GState.writers, sE₀S, sE₀, gE₀] at hw) ?_
    rw [show sE₀S.g.callW [] sE₁.g = [0x100] by decide]
    refine .own (own_store fun d => by rw [show sE₁.g.callW [0x100] sE₂.g = [0x100] from callW_store]; simp)
      (fun a h => absurd h (noCheck _ (by simp [sE₁, gE₁, PendingOp.isStale]) a))
      (fun _ => by decide)
      (fun _ ⟨a, h⟩ => absurd h (noCheck _ (by simp [sE₁, gE₁, PendingOp.isStale]) a)) ?_
    rw [show sE₁.g.callW [0x100] sE₂.g = [0x100] from callW_store]
    refine .own (own_finish fun d => by rw [show sE₂.g.callW [0x100] sE₃.g = [] from callW_finish]; simp)
      (fun a h => absurd h (noCheck _ (by simp [sE₂, gE₂, gE₁, PendingOp.isStale]) a))
      (fun _ => by decide)
      (fun _ ⟨a, h⟩ => absurd h (noCheck _ (by simp [sE₂, gE₂, gE₁, PendingOp.isStale]) a)) ?_
    exact .done _ _
  · obtain ⟨rfl, rfl⟩ := adoptsS_eq h
    exact tie_start

end Reuse

end LeanObjectModelTests.OP3Writers
