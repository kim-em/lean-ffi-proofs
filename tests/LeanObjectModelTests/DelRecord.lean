/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.OwnDelRun

/-!
# Tests for `DelRecord`: the call's open child release along an interleaved run

`OwnDelRun`'s multi-threaded deletion of the shared root `R`, as a `SeqRD`
run (`prefixP`) from the call's open release (`m₀`): the call's start
(`OwnDelStart`), its skips at the persistent and the frozen child, its test
at the child `0xC0` at `LEAN_RC_STICKY_DROP + 1` opening the record; then,
the record open, another thread's drop of the child (`PrimX.decRefLive`,
an `OtherStepT` step, `envDrop`, at a `keep` edit, `edgeP`), taking its
count to `LEAN_RC_STICKY_DROP + 2`.
- **Reached** (`recordJ_p₅`): `SeqRD.recordJ` gives `RecordJ` at the cut
  after the other thread's step, from the global invariant and the empty
  deletions' shape at the start's pre-state alone (`hstartP`); the open
  record there is at the active slot, on its child, in band (`rec_p₅`,
  `band_p₅`).
- **Excluded at that cut** (`noAbort_p₅`, `noFree_p₅`, `noPop_p₅`): no
  merged `scanAbort`, and no `free` or `pop` with the record open
  (`RecordOKAt.noAbort`, `noFreeOpen`, `noPopOpen`).
- **No marking of the child** (`no_mark_child`, `no_persistent_child`):
  with the record open, a marking step marking the child has no instance
  (`RecordOKAt.notMarked`), and `lean_mark_persistent`'s quiescence premise
  fails at it (`DelRun.blocksPersistent`): the record is a release of it in
  flight (`pendRel_p₅`).
- **A split increment between the test and the commit** (`prefixQ₁`,
  `prefixQ₂`, `prefixQ₃`): from the record's opening, another thread's
  increment of the child split at its relaxed test, its passed test
  (`PendStepX.staleCheck`, `envChk`) then its add's landing retiring its
  record (`CheckedLand`, `envLand`), both `OtherStepT` steps at `keep`
  edits, then the call's commit. `RecordOKAt` holds after each half
  (`rec_q₁`, `rec_m₅`), the count at `LEAN_RC_STICKY_DROP` after the
  landing, in band (`band_m₅`); no merged `scanAbort` at either
  (`noAbort_q₁`, `noAbort_m₅`). After the commit `RecordJ` holds with the
  record closed (`recordJ_m₆`, `closed_m₆`). The landing is `EnvStepX.legacy`'s case of
  an `EnvStepP` step followed by a pending step.
-/

namespace LeanObjectModelTests.DelRecord

open LeanObjectModel LeanObjectModelTests.GlobalInv
open LeanObjectModelTests.RelySteps (box)
open LeanObjectModelTests.OwnDelRun

private abbrev A : AddrProfile := .aarch64_va48

/-! ## The other thread's drop of the child, the record open -/

/-- The child's count after the drop: `LEAN_RC_STICKY_DROP + 2`. -/
abbrev SD2 : Int := Layout.rcStickyDrop + 2

/-- The threads' references after the drop: one fewer to the child. -/
def hP : List (Nat × Nat) := [(0x80, RD), (0xC0, RD - 2), (0x100, 1)]

def Vp : AllocView := VM (-1) SD2 (-2)

def rdP (rd : ByteReader) : ByteReader := wr (rd₁ rd) 0xC0 (rcBytes SD2)

/-- After the other thread's drop: the record still open. -/
def p₅ (rd : ByteReader) : GState := { m₄ rd with V := Vp, rd := rdP rd, held := heldOf hP }

theorem single_le_hA (q : Nat) : single 0xC0 q ≤ heldOf hA q := by
  by_cases h : q = 0xC0
  · subst h; decide
  · simp [single, h]

theorem held_drop (q : Nat) : heldOf hP q = heldOf hA q + (fun _ => 0) q - single 0xC0 q := by
  by_cases h : q = 0xC0
  · subst h; decide
  · have hb : (q == 0xC0) = false := beq_false_of_ne h
    simp [heldOf, hA, hP, List.lookup, single, h, hb]

/-- A move of the child's count changes its heap entry alone. -/
theorem heapM_ne_C0 (r : Int) {x : Nat} (e : x ≠ 0xC0) : (VM (-1) r (-2)).heap x = Va.heap x := by
  show HM (-1) r (-2) x = HM (-1) SD1 (-2) x
  rw [← setRc_2 (-1) SD1 (-2) r]; simp [LeanHeap.setRc, e]

/-- Every object but the child is apart from the child's count word. -/
theorem apart_C0 : ∀ z o, Va.heap z = some o → z ≠ 0xC0 → 0xC0 + 4 ≤ z ∨ z + o.extent ≤ 0xC0 := by
  intro z o hz e
  have key : ∀ p ∈ lM (-1) SD1 (-2), p.1 ≠ 0xC0 → 0xC0 + 4 ≤ p.1 ∨ p.1 + p.2.extent ≤ 0xC0 := by
    decide
  exact key (z, o) (mem_of_lookup hz) e

/-- A move of the child's count, its word rewritten, changes the child
alone. -/
theorem changed_C0 {g g' : GState} {r : Int} (hV : g.V = Va) (hV' : g'.V = VM (-1) r (-2))
    (hrd : g'.rd = wr g.rd 0xC0 (rcBytes r)) {x : Nat} (hx : g.Changed g' x) : x = 0xC0 := by
  rcases hx with hne | hb
  · exact Classical.byContradiction fun e => hne (by rw [hV, hV']; exact heapM_ne_C0 r e)
  · exact hb.eq_of_writes (by rw [hrd]; exact wr_rc _ _ _) (by rw [hV]; exact apart_C0)

/-- A move of the child's count keeps every body. -/
theorem heapM_back {g g' : GState} {r : Int} (hV : g.V = Va) (hV' : g'.V = VM (-1) r (-2)) {x : Nat}
    {o' : Obj} (hx : g'.V.heap x = some o') : ∃ o, g.V.heap x = some o ∧ o'.2 = o.2 := by
  rw [hV'] at hx; rw [hV]
  by_cases e : x = 0xC0
  · subst e
    have h₀ : (VM (-1) r (-2)).heap 0xC0 = some (box r) := rfl
    rw [h₀] at hx; cases hx
    exact ⟨box SD1, rfl, rfl⟩
  · rw [heapM_ne_C0 r e] at hx; exact ⟨o', hx, rfl⟩

/-- **The child is the other threads'**: they hold references to it that
no one parks or awaits, so it is reached through references they use
(`OtherAccessible`), and through fixed slots (`OtherStableReach`). -/
theorem otherC0 {s : RunState} (hm : s.mine 0xC0 = 0) (hp : s.g.parkedHeld 0xC0 = 0)
    (hi : s.g.L.count (.incPending 0xC0) = 0) (hh : 0 < s.g.held 0xC0) :
    OtherAccessible (fun _ => 0) s 0xC0 ∧ OtherStableReach (fun _ => 0) s 0xC0 := by
  have h : s.mine 0xC0 + (fun _ => 0) 0xC0 + s.g.parkedHeld 0xC0 + s.g.L.count (.incPending 0xC0) <
      s.g.held 0xC0 := by
    rw [hm, hp, hi]; exact hh
  exact ⟨.root (.inl h), .root (.inl h)⟩

/-- No reference consumed, nothing parked after, no increment pending:
`OtherStepT`'s `notPending`. -/
theorem notPend0 {s s' : RunState} {p : Nat → Nat} (hm : s.mine = fun _ => 0)
    (h1 : ∀ q, s'.g.markHeld q = 0) (h2 : ∀ q, s'.g.pendHeld q = 0)
    (h3 : ∀ q, s.g.L.count (.incPending q) = 0) (q : Nat) :
    (fun _ => 0) q + s.mine q + (fun _ => 0) q + s'.g.markHeld q + s'.g.pendHeld q +
        s.g.L.count (.incPending q) ≤
      s.g.held q + min (p q + (s.g.L.count (.incPending q) - s'.g.L.count (.incPending q)))
        (s'.g.winHeld q - s.g.winHeld q) := by
  simp only [hm, h1 q, h2 q, h3 q]; omega

/-- After the drop: the global invariant (the count equation at the
child, one reference fewer, one higher). -/
theorem invP (rd : ByteReader) : (p₅ rd).Inv :=
  ⟨globalCount_of_check (l := lM (-1) SD2 (-2)) (hl := hP) (L := L₂) (D := [0x400]) (by decide),
    fun c hc => by
      simp only [p₅, m₄, List.mem_singleton] at hc; subst hc; exact ⟨40, List.mem_cons_self⟩⟩

/-- The child is the other threads' at the record's opening. -/
theorem acc_m₄ (rd : ByteReader) :
    OtherAccessible (fun _ => 0) (σ (m₄ rd)) 0xC0 ∧ OtherStableReach (fun _ => 0) (σ (m₄ rd)) 0xC0 :=
  otherC0 rfl (by simp [σ, m₄, GState.parkedHeld, GState.markHeld_nil, GState.pendHeld])
    (List.count_eq_zero.mpr (by simp [σ, m₄, L₂])) (show 0 < heldOf hA 0xC0 by decide)

section
variable {rd : ByteReader} (hV : Va.WF A rd)
include hV

/-- **Another thread drops the child**, the record open: `PrimX.decRefLive`
at `LEAN_RC_STICKY_DROP + 1`, to `LEAN_RC_STICKY_DROP + 2`. -/
theorem dropStep {Ψ : RetPolicy} {Q P : Nat → Prop} :
    EnvStepX A Ψ Q P (fun _ => 0) (single 0xC0) (fun _ => 0) (m₄ rd) (p₅ rd) := by
  have hD : DecRefLive 0xC0 Va (rd₁ rd) (.ok (Vp, rdP rd)) :=
    ⟨box SD1, SD2, rfl, by decide, rcUpd (o := box SD1) rfl rfl
      (by show VM (-1) SD2 (-2) = (⟨(HM (-1) SD1 (-2)).setRc 0xC0 SD2, [], blocksM⟩ : AllocView)
          rw [setRc_2]; rfl)⟩
  have hp := PrimX.decRefLive (A := A) (s := m₄ rd) (a := 0xC0) (o := box SD1) (rc' := SD2)
    (show 1 ≤ heldOf hA 0xC0 by decide) rfl (by decide) (cwM ((hW₁ hV).countWordAt rfl) (by decide)) hD
  have hL : ((m₄ rd).L ++ if (rawCount (box SD1).1.rc).isSome ∧ SD2 = (box SD1).1.rc then
      [InFlight.skippedDrop 0xC0] else []) = L₂ := by
    show L₂ ++ _ = L₂; decide
  rw [hL] at hp
  exact .prim ⟨hp, funext held_drop, rfl, invP rd, rfl, rfl, rfl, rfl, rfl⟩

/-- **The drop as another thread's step** (`OtherStepT`): the reference it
spends is one the other threads hold, the child the only object it
changes, reached through their references. -/
theorem envDrop {Ψ : RetPolicy} {Q P : Nat → Prop} {cw : Nat → Prop} :
    OtherStepT A Ψ Q P tid cw (fun _ => 0) (single 0xC0) (fun _ => 0) (σ (m₄ rd)) (σ (p₅ rd)) where
  step := dropStep hV
  notCall q := by
    rw [GState.markHeld_nil rfl]
    have := single_le_hA q
    show single 0xC0 q + 0 + 0 + 0 ≤ heldOf hA q
    omega
  notPending q := by
    rw [GState.markHeld_nil rfl]
    have h1 : (σ (p₅ rd)).g.pendHeld q = 0 := by simp [σ, p₅, m₄, GState.pendHeld]
    have h2 : (σ (p₅ rd)).g.winHeld q = 0 := by simp [σ, p₅, m₄, GState.winHeld]
    have h2' : (σ (m₄ rd)).g.winHeld q = 0 := by simp [σ, m₄, GState.winHeld]
    have h3 : (σ (m₄ rd)).g.L.count (.incPending q) = 0 :=
      List.count_eq_zero.mpr (by simp [σ, m₄, L₂])
    have h3' : (σ (p₅ rd)).g.L.count (.incPending q) = 0 :=
      List.count_eq_zero.mpr (by simp [σ, p₅, m₄, L₂])
    rw [h1, h2, h2', h3, h3']
    have := single_le_hA q
    show single 0xC0 q + 0 + 0 + 0 + 0 + 0 ≤ heldOf hA q + min (0 + (0 - 0)) (0 - 0)
    omega
  mine_eq := rfl
  access x hx := by
    rcases hx with hx | hx
    · obtain rfl := changed_C0 (r := SD2) rfl rfl rfl hx
      exact .inr (.inl (acc_m₄ rd).1)
    · exact absurd hx (Nat.lt_irrefl 0)
  stores x o' y hx hlt := by
    obtain ⟨o, ho, hb⟩ := heapM_back (g := (σ (m₄ rd)).g) (g' := (σ (p₅ rd)).g) (r := SD2) rfl rfl hx
    rw [ho] at hlt
    simp [hb] at hlt
  notHeld _ _ _ _ _ := rfl
  visibleGain x o o' y ho ho' hlt _ _ := by
    obtain ⟨o₁, h₁, hb⟩ := heapM_back (g := (σ (m₄ rd)).g) (g' := (σ (p₅ rd)).g) (r := SD2) rfl rfl ho'
    rw [ho] at h₁; cases h₁
    rw [hb] at hlt
    exact absurd hlt (Nat.lt_irrefl _)
  mineTok_eq := rfl
  hfTok_eq := rfl
  tokens _ h := by rcases h with h | h <;> exact h.elim
  staleRule _ _ _ _ hne := absurd rfl hne
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  newReserved _ h := absurd h (GState.not_reserved_nil rfl _)
  writerFrame _ hw _ := by simp [GState.writers, σ, m₄] at hw
  callMarks := rfl
  pend_eq := .inl rfl
  pendFrame := GState.PendKept.of_nil rfl
  callChecks _ := rfl
  callWriters _ _ := rfl
  checkAccess _ _ h := by simp [σ, m₄, p₅] at h
  callWin := rfl
  callWinRec _ _ _ _ := rfl
  noCallLoan _ _ := rfl

end

/-- The drop leaves the call's releases alone: the operations in flight,
the deletion list and the markings as they were. -/
theorem frameP (rd : ByteReader) : RelFrame tid (σ (m₄ rd)) (σ (p₅ rd)) := fun _ => ⟨rfl, rfl, rfl⟩

/-- The drop is a `keep` edit, the cursor kept at `0`. -/
theorem edgeP (rd : ByteReader) : EnvE_RDAt tid .keep (.del 0x400 0) (σ (m₄ rd)) (σ (p₅ rd)) (.del 0x400 0) :=
  ⟨0x400, 0, 0, rfl, rfl, frameP rd, rfl, rfl⟩

/-! ## The sequenced run and the invariant at its cut -/

/-- The call's own steps to its open record: the start, two skips and the
test. -/
def tr₄ (rd : ByteReader) : List RunStep :=
  [⟨true, single 0x400, fun _ => 0, σ (m₁ rd)⟩, ⟨true, fun _ => 0, fun _ => 0, σ (m₂ rd)⟩,
    ⟨true, fun _ => 0, fun _ => 0, σ (m₃ rd)⟩, ⟨true, fun _ => 0, fun _ => 0, σ (m₄ rd)⟩]

/-- The trace: the call's steps to its record, then the other thread's
drop of the child. -/
def trP (rd : ByteReader) : List RunStep := tr₄ rd ++ [⟨false, single 0xC0, fun _ => 0, σ (p₅ rd)⟩]

section Run

variable {Ψ : RetPolicy} {Q₀ Q P : Nat → Prop}

/-- **The call's steps to its open record, then any `SeqRD` run from
there** (`SeqRD`): from the call's open release of `R` at `-1`, its
deletion's start, the skips at the persistent and the frozen child, and the
test at the child at `LEAN_RC_STICKY_DROP + 1` (the record opened). -/
theorem ownTo₄ {rd : ByteReader} (hV : Va.WF A rd) {tl : List RunStep} {φₑ : PhaseRD}
    (h : SeqRD A Ψ Q₀ Q P tid (fun _ => 0) [] (.del 0x400 0) (σ (m₄ rd)) tl φₑ) :
    SeqRD A Ψ Q₀ Q P tid (fun _ => 0) [] (.base (.rel 0x400 (-1) false)) (σ (m₀ rd)) (tr₄ rd ++ tl)
      φₑ :=
  .own (.inr (.inl ⟨0x400, -1, false, rfl, rfl, ownStartM hV⟩)) (fun _ h => by simp [σ, m₀] at h)
    (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ, m₀, PendingOp.writer?] at hw)
    (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ, m₀, PendingOp.writer?] at hw) <|
  .own (.inr (.inr (.inl ⟨0x400, 0, _, rfl, rfl, rfl, rfl, loopM rfl rfl rfl (skipP hV) rfl rfl rfl rfl⟩)))
    (fun _ h => by simp [σ, m₁] at h) (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ, m₁] at hw)
    (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ, m₁] at hw) <|
  .own (.inr (.inr (.inl ⟨0x400, 0, _, rfl, rfl, rfl, rfl, loopM rfl rfl rfl (skipF hV) rfl rfl rfl rfl⟩)))
    (fun _ h => by simp [σ, m₂] at h) (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ, m₂] at hw)
    (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ, m₂] at hw) <|
  .own (.inr (.inr (.inl ⟨0x400, 0, _, rfl, rfl, rfl, rfl, loopM rfl rfl rfl (checkS hV) rfl rfl rfl rfl⟩)))
    (fun _ h => by simp [σ, m₃] at h) (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ, m₃] at hw)
    (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ, m₃] at hw) h

/-- **The sequenced run, interleaved** (`SeqRD`): the call's steps to its
open record, then the other thread's drop of the child (an `OtherStepT`
step at a `keep` edit). -/
theorem prefixP (rd : ByteReader) (hV : Va.WF A rd) :
    SeqRD A Ψ Q₀ Q P tid (fun _ => 0) [] (.base (.rel 0x400 (-1) false)) (σ (m₀ rd)) (trP rd)
      (.del 0x400 0) :=
  ownTo₄ hV (.env (envDrop hV) (.inr ⟨_, edgeP rd⟩) (.done _ _ _))

end Run

/-- Before the start: the global invariant. -/
theorem inv₀ (rd : ByteReader) : (m₀ rd).Inv :=
  ⟨globalCount_of_check (l := lM (-1) SD1 (-2)) (hl := (0x400, 1) :: hA) (L := []) (D := [])
    (by decide), fun _ h => by cases h⟩

/-- **The premise at a run's one start**: the global invariant and the
(empty) deletions' shape where the deletion starts; past it no cut has a
pending-operation release of the call's (`.release tid a` in `pend`,
which `OwnDelStart` asks), so no start can leave one. The call's child
release, open from `m₄`, is a deletion run's record, not such an
operation. -/
theorem hstartOf (rd : ByteReader) {tl : List RunStep}
    (htl : ∀ st ∈ tl, ∀ a, PendingOp.release tid a ∉ st.post.g.pend) :
    ∀ u ∈ σ (m₀ rd) :: (tr₄ rd ++ tl).map RunStep.post, ∀ a c p u₁, OwnDelStart A tid a c p u u₁ →
      u.g.Inv ∧ u.g.DelShape := by
  intro u hu a c p u₁ hs
  simp only [tr₄, List.cons_append, List.nil_append, List.map_cons, List.mem_cons] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | hu
  · exact ⟨inv₀ rd, .empty rfl rfl⟩
  all_goals (cases hs with | start rec => ?_)
  all_goals first
    | (simp [σ, m₁, m₂, m₃, m₄] at rec; done)
    | (obtain ⟨st, hst, rfl⟩ := List.mem_map.mp hu; exact absurd rec (htl st hst a))

theorem hstartP (rd : ByteReader) :
    ∀ u ∈ σ (m₀ rd) :: (trP rd).map RunStep.post, ∀ a c p u₁, OwnDelStart A tid a c p u u₁ →
      u.g.Inv ∧ u.g.DelShape :=
  hstartOf rd fun st hst a => by
    simp only [List.mem_singleton] at hst; subst hst; simp [σ, p₅, m₄]

/-- **`RecordJ` is reached at the interleaved cut** (`SeqRD.recordJ_base`):
after the other thread's drop of the child, with the record open. -/
theorem recordJ_p₅ (rd : ByteReader) (hV : Va.WF A rd) : RecordJ tid (.del 0x400 0) (p₅ rd) :=
  (prefixP (Ψ := []) (Q₀ := fun _ => False) (Q := fun _ => False) (P := fun _ => False) rd hV).recordJ_base
    (hstartP rd)

/-- The open record at the cut is `RecordOKAt`'s. -/
theorem rec_p₅ (rd : ByteReader) (hV : Va.WF A rd) : RecordOKAt tid 0 (p₅ rd) :=
  (recordJ_p₅ rd hV 0x400 0 rfl).2.2.2

/-- **The record open at the cut is at the active slot, on its child, in
band**, as `rec_p₅` gives it: `R` active at slot `2`, its child `0xC0`
at `LEAN_RC_STICKY_DROP + 2`. -/
theorem band_p₅ (rd : ByteReader) (hV : Va.WF A rd) :
    ∃ b k ob, some ((0x400 : Nat), (2 : Nat)) = some (b, k) ∧ (p₅ rd).V.heap b = some ob ∧
      (delRefs ob.2)[k]? = some 0xC0 ∧ (p₅ rd).MtBand 0xC0 :=
  ((rec_p₅ rd hV) _ rfl tid 0xC0 rfl).2

/-- The count there is the drop's. -/
example : Vp.heap 0xC0 = some (box SD2) := rfl

/-- Non-vacuous: such a reader exists. -/
example : ∃ rd, Va.WF A rd := wfM

/-! ## What the open record excludes at the cut -/

/-- **No merged `scanAbort` at the cut**: its premise fails at the child. -/
theorem noAbort_p₅ (rd : ByteReader) (hV : Va.WF A rd) :
    ¬ ∀ ow, (p₅ rd).V.heap 0xC0 = some ow → ¬ (Layout.rcStuckSt < ow.1.rc ∧ ow.1.rc < 0) :=
  (rec_p₅ rd hV).noAbort (r := ⟨some (0x400, 2), [], some (tid, 0xC0)⟩) rfl rfl

/-- **No merged `free` at the cut with the record open**: the active slot
is not the end. -/
theorem noFree_p₅ (rd : ByteReader) (hV : Va.WF A rd) : (2 : Nat) ≠ (delRefs (R (-1)).2).length :=
  (rec_p₅ rd hV).noFreeOpen (r := ⟨some (0x400, 2), [], some (tid, 0xC0)⟩) rfl rfl rfl rfl

/-- **No merged `pop` at the cut with the record open**: an object is active. -/
theorem noPop_p₅ (rd : ByteReader) (hV : Va.WF A rd) :
    (⟨some (0x400, 2), [], some (tid, 0xC0)⟩ : DelRun).active ≠ none :=
  (rec_p₅ rd hV).noPopOpen rfl rfl

/-- The record is a release in flight of the child. -/
theorem pendRel_p₅ (rd : ByteReader) : (p₅ rd).pendRel 0xC0 = 1 := by
  simp [GState.pendRel, p₅, m₄, DelRun.releases]

/-- **No marking step marks the child with the record open**
(`RecordOKAt.notMarked`): neither `lean_mark_mt` nor
`lean_mark_persistent`. -/
theorem no_mark_child (rd : ByteReader) (hV : Va.WF A rd) {M : List Nat} (hM : 0xC0 ∈ M)
    {V' : AllocView} {rd' : ByteReader} {L' : List InFlight} : ¬ EnvMark A M (p₅ rd) V' rd' L' :=
  fun hm => (rec_p₅ rd hV).notMarked (r := ⟨some (0x400, 2), [], some (tid, 0xC0)⟩) rfl rfl hm hM

/-- **`lean_mark_persistent`'s quiescence premise fails at the child**
with the record open (`DelRun.blocksPersistent`). -/
theorem no_persistent_child (rd : ByteReader) {M : List Nat} (hM : 0xC0 ∈ M) :
    ¬ ∀ c ∈ M, (p₅ rd).pendRel c = 0 :=
  fun hz => DelRun.blocksPersistent (g := p₅ rd) (i := 0)
    (r := ⟨some (0x400, 2), [], some (tid, 0xC0)⟩) rfl rfl hz hM

/-! ## Another thread's split increment of the child, the record open

From the call's open record (`m₄`), another thread `tO`'s increment of the
child, split at its relaxed test (`lean_inc_ref_n`, lean.h:733-739): its
test passes at `LEAN_RC_STICKY_DROP + 1`, its record `.staleCheck tO 0xC0`
opened (`PendStepX.staleCheck`, `chkStep`, `envChk`), then its add lands
and retires the record (`CheckedLand`, `landStep`, `envLand`), the count at
`LEAN_RC_STICKY_DROP` (`OwnDelRun`'s `m₅`); then the call's commit
(`OwnDelRun`'s `commitS`). The landing is `EnvStepX.legacy`'s case of an
`EnvStepP` step followed by a pending step, which the drop above does not
reach. -/

/-- The other thread. -/
abbrev tO : Nat := 3

/-- The other thread's test passed, its record in flight. -/
def q₁ (rd : ByteReader) : GState := { m₄ rd with pend := [.staleCheck tO 0xC0] }

/-- The child is the other threads' with the test's record in flight. -/
theorem acc_q₁ (rd : ByteReader) :
    OtherAccessible (fun _ => 0) (σ (q₁ rd)) 0xC0 ∧ OtherStableReach (fun _ => 0) (σ (q₁ rd)) 0xC0 :=
  otherC0 rfl (by simp [σ, q₁, m₄, GState.parkedHeld, GState.markHeld_nil, GState.pendHeld, PendingOp.parked])
    (List.count_eq_zero.mpr (by simp [σ, q₁, m₄, L₂])) (show 0 < heldOf hA 0xC0 by decide)

section
variable {rd : ByteReader} (hV : Va.WF A rd)
include hV

/-- **The other thread's test passes** (`PendStepX.staleCheck`): at
`LEAN_RC_STICKY_DROP + 1`, shared and unfrozen; its record opened, nothing
else changed. -/
theorem chkStep : PendStepX A (fun _ => 0) (fun _ => 0) (m₄ rd) (q₁ rd) :=
  .staleCheck (t := tO) (a := 0xC0) (o := box SD1) (by decide) List.not_mem_nil (by mdec) rfl
    (cwM ((hW₁ hV).countWordAt rfl) (by mdec)) (by mdec) (by mdec)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- **Its add lands** (`CheckedLand`): the increment at the current count,
to `LEAN_RC_STICKY_DROP`, the record retired. -/
theorem landStep : CheckedLand A tO 0xC0 1 (q₁ rd) (m₅ rd) :=
  ⟨by simp [q₁], Nat.le_refl _, by decide, ⟨box SD1, rfl, by decide, by decide⟩,
    { m₅ rd with pend := [.staleCheck tO 0xC0] },
    ⟨_, incPrim hV [.staleCheck tO 0xC0], .refl, rfl, rfl, rfl, rfl, rfl, rfl⟩, .inl rfl, rfl,
    by show m₅ rd = { m₅ rd with pend := [PendingOp.staleCheck tO 0xC0].erase (.staleCheck tO 0xC0) }
       rw [List.erase_cons_head]; rfl⟩

/-- **The test as another thread's step** (`OtherStepT`): it changes no
object, and its check is on the child, which the other threads hold. -/
theorem envChk {Ψ : RetPolicy} {Q P : Nat → Prop} {cw : Nat → Prop} :
    OtherStepT A Ψ Q P tid cw (fun _ => 0) (fun _ => 0) (fun _ => 0) (σ (m₄ rd)) (σ (q₁ rd)) where
  step := .pending (chkStep hV) fun _ _ _ _ h _ => by simp [σ, q₁, m₄] at h
  notCall := RunState.notCall_of_nil rfl rfl fun q => by simp [σ]
  notPending := notPend0 rfl (GState.markHeld_nil rfl)
    (fun q => by simp [σ, q₁, GState.pendHeld, PendingOp.parked])
    (fun q => List.count_eq_zero.mpr (by simp [σ, m₄, L₂]))
  mine_eq := rfl
  access x hx := by
    rcases hx with hx | hx
    · exact absurd hx (GState.not_changed rfl rfl x)
    · exact absurd hx (Nat.lt_irrefl 0)
  stores x o' y hx hlt := by
    change (σ (m₄ rd)).g.V.heap x = some o' at hx
    rw [hx] at hlt; exact absurd hlt (Nat.lt_irrefl _)
  notHeld _ _ _ _ _ := rfl
  visibleGain x o o' y ho ho' hlt _ _ := by
    change (σ (m₄ rd)).g.V.heap x = some o' at ho'
    rw [ho] at ho'; cases ho'; exact absurd hlt (Nat.lt_irrefl _)
  mineTok_eq := rfl
  hfTok_eq := rfl
  tokens _ h := by rcases h with h | h <;> exact h.elim
  staleRule _ _ _ _ hne := absurd rfl hne
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  newReserved _ h := absurd h (GState.not_reserved_nil rfl _)
  writerFrame _ hw _ := by simp [GState.writers, σ, m₄] at hw
  callMarks := rfl
  pend_eq := .inr (.inl (.inl (chkStep hV)))
  pendFrame := GState.PendKept.of_nil rfl
  callChecks _ := List.count_eq_zero.mpr (by simp [σ, q₁, m₄, tid, tO])
  callWriters _ _ := by simp [σ, q₁, m₄]
  checkAccess t' a h := by
    have e : a = 0xC0 := by
      by_cases e : a = 0xC0
      · exact e
      · have hne : PendingOp.staleCheck tO 0xC0 ≠ .staleCheck t' a := fun h' => by
          cases h'; exact e rfl
        simp [σ, q₁, m₄, hne] at h
    subst e
    exact .inl (acc_m₄ rd).2
  callWin := rfl
  callWinRec _ h := by simp [σ, m₄, tid] at h
  noCallLoan op hl := by cases op <;> simp [PendingOp.callLent, σ, q₁, m₄, tid, tO] at hl ⊢

/-- **The landing as another thread's step** (`OtherStepT`): it changes
the child alone, which the other threads hold, and retires its own check. -/
theorem envLand {Ψ : RetPolicy} {Q P : Nat → Prop} {cw : Nat → Prop} :
    OtherStepT A Ψ Q P tid cw (fun _ => 0) (fun _ => 0) (fun q => if q = 0xC0 then 1 else 0)
      (σ (q₁ rd)) (σ (m₅ rd)) where
  step := .land (landStep hV)
  notCall := RunState.notCall_of_nil rfl rfl fun q => by simp [σ]
  notPending := notPend0 rfl (GState.markHeld_nil rfl)
    (fun q => by simp [σ, m₅, GState.pendHeld])
    (fun q => List.count_eq_zero.mpr (by simp [σ, q₁, m₄, L₂]))
  mine_eq := rfl
  access x hx := by
    have e : x = 0xC0 := by
      rcases hx with hx | hx
      · exact changed_C0 (r := SD) rfl rfl rfl hx
      · exact Classical.byContradiction fun e => by simp [e] at hx
    subst e
    exact .inr (.inl (acc_q₁ rd).1)
  stores x o' y hx hlt := by
    obtain ⟨o, ho, hb⟩ := heapM_back (g := (σ (q₁ rd)).g) (g' := (σ (m₅ rd)).g) (r := SD) rfl rfl hx
    rw [ho] at hlt
    simp [hb] at hlt
  notHeld _ _ _ _ _ := rfl
  visibleGain x o o' y ho ho' hlt _ _ := by
    obtain ⟨o₁, h₁, hb⟩ := heapM_back (g := (σ (q₁ rd)).g) (g' := (σ (m₅ rd)).g) (r := SD) rfl rfl ho'
    rw [ho] at h₁; cases h₁
    rw [hb] at hlt
    exact absurd hlt (Nat.lt_irrefl _)
  mineTok_eq := rfl
  hfTok_eq := rfl
  tokens _ h := by rcases h with h | h <;> exact h.elim
  staleRule _ _ _ _ hne := absurd rfl hne
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  newReserved _ h := absurd h (GState.not_reserved_nil rfl _)
  writerFrame _ hw _ := by simp [GState.writers, σ, q₁, m₄, PendingOp.writer?] at hw
  callMarks := rfl
  pend_eq := .inr (.inr ⟨tO, 0xC0, 1, landStep hV⟩)
  pendFrame op hop y hy := by
    simp only [σ, q₁, List.mem_singleton] at hop; subst hop
    simp [PendingOp.keptAt, PendingOp.nodes] at hy
  callChecks _ := (List.count_eq_zero.mpr (by simp [σ, q₁, tid, tO])).symm
  callWriters _ _ := by simp [σ, q₁, m₄, m₅]
  checkAccess _ _ h := by simp [σ, m₅] at h
  callWin := rfl
  callWinRec _ h := by simp [σ, q₁, m₄, tid, tO] at h
  noCallLoan op hl := by cases op <;> simp [PendingOp.callLent, σ, q₁, m₄, m₅, tid, tO] at hl ⊢

end

/-- Both halves leave the call's releases alone and are `keep` edits, the
cursor kept at `0`. -/
theorem edgeChk (rd : ByteReader) :
    EnvE_RDAt tid .keep (.del 0x400 0) (σ (m₄ rd)) (σ (q₁ rd)) (.del 0x400 0) :=
  ⟨0x400, 0, 0, rfl, rfl, fun _ => ⟨by simp [σ, q₁, m₄], rfl, rfl⟩, rfl, rfl⟩

theorem edgeLand (rd : ByteReader) :
    EnvE_RDAt tid .keep (.del 0x400 0) (σ (q₁ rd)) (σ (m₅ rd)) (.del 0x400 0) :=
  ⟨0x400, 0, 0, rfl, rfl, fun _ => ⟨by simp [σ, q₁, m₄, m₅], rfl, rfl⟩, rfl, rfl⟩

/-- The split increment's steps and the call's commit after them. -/
def stChk (rd : ByteReader) : RunStep := ⟨false, fun _ => 0, fun _ => 0, σ (q₁ rd)⟩
def stLand (rd : ByteReader) : RunStep :=
  ⟨false, fun _ => 0, fun q => if q = 0xC0 then 1 else 0, σ (m₅ rd)⟩
def stCommit (rd : ByteReader) : RunStep := ⟨true, fun _ => 0, fun _ => 0, σ (m₆ rd)⟩

/-- The traces: the call's steps to its record, then the test; the
landing; the call's commit. -/
def trQ₁ (rd : ByteReader) : List RunStep := tr₄ rd ++ [stChk rd]
def trQ₂ (rd : ByteReader) : List RunStep := tr₄ rd ++ [stChk rd, stLand rd]
def trQ₃ (rd : ByteReader) : List RunStep := tr₄ rd ++ [stChk rd, stLand rd, stCommit rd]

section Run
variable {Ψ : RetPolicy} {Q₀ Q P : Nat → Prop}

/-- The call's commit after the landing, as a `SeqRD` step. -/
theorem tlCommit {rd : ByteReader} (hV : Va.WF A rd) :
    SeqRD A Ψ Q₀ Q P tid (fun _ => 0) [] (.del 0x400 0) (σ (m₅ rd)) [stCommit rd] (.del 0x400 0) :=
  .own (.inr (.inr (.inl ⟨0x400, 0, _, rfl, rfl, rfl, rfl, loopM rfl rfl rfl (commitS hV) rfl rfl rfl rfl⟩)))
    (fun _ h => by simp [σ, m₅] at h) (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ, m₅] at hw)
    (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ, m₅] at hw) (.done _ _ _)

/-- The landing, then any `SeqRD` run from its cut. -/
theorem tlLand {rd : ByteReader} (hV : Va.WF A rd) {tl : List RunStep} {φₑ : PhaseRD}
    (h : SeqRD A Ψ Q₀ Q P tid (fun _ => 0) [] (.del 0x400 0) (σ (m₅ rd)) tl φₑ) :
    SeqRD A Ψ Q₀ Q P tid (fun _ => 0) [] (.del 0x400 0) (σ (q₁ rd)) (stLand rd :: tl) φₑ :=
  .env (envLand hV) (.inr ⟨_, edgeLand rd⟩) h

/-- The test, then any `SeqRD` run from its cut. -/
theorem tlChk {rd : ByteReader} (hV : Va.WF A rd) {tl : List RunStep} {φₑ : PhaseRD}
    (h : SeqRD A Ψ Q₀ Q P tid (fun _ => 0) [] (.del 0x400 0) (σ (q₁ rd)) tl φₑ) :
    SeqRD A Ψ Q₀ Q P tid (fun _ => 0) [] (.del 0x400 0) (σ (m₄ rd)) (stChk rd :: tl) φₑ :=
  .env (envChk hV) (.inr ⟨_, edgeChk rd⟩) h

/-- **The run to the passed test** (`SeqRD`). -/
theorem prefixQ₁ (rd : ByteReader) (hV : Va.WF A rd) :
    SeqRD A Ψ Q₀ Q P tid (fun _ => 0) [] (.base (.rel 0x400 (-1) false)) (σ (m₀ rd)) (trQ₁ rd)
      (.del 0x400 0) :=
  ownTo₄ hV (tlChk hV (.done _ _ _))

/-- **The run to the landing** (`SeqRD`). -/
theorem prefixQ₂ (rd : ByteReader) (hV : Va.WF A rd) :
    SeqRD A Ψ Q₀ Q P tid (fun _ => 0) [] (.base (.rel 0x400 (-1) false)) (σ (m₀ rd)) (trQ₂ rd)
      (.del 0x400 0) :=
  ownTo₄ hV (tlChk hV (tlLand hV (.done _ _ _)))

/-- **The run on to the call's commit** (`SeqRD`): the split increment
between the call's test and its add. -/
theorem prefixQ₃ (rd : ByteReader) (hV : Va.WF A rd) :
    SeqRD A Ψ Q₀ Q P tid (fun _ => 0) [] (.base (.rel 0x400 (-1) false)) (σ (m₀ rd)) (trQ₃ rd)
      (.del 0x400 0) :=
  ownTo₄ hV (tlChk hV (tlLand hV (tlCommit hV)))

end Run

/-- No cut after the call's start has a pending-operation release of the
call's. -/
theorem noRel_Q (rd : ByteReader) :
    ∀ st ∈ [stChk rd, stLand rd, stCommit rd], ∀ a, PendingOp.release tid a ∉ st.post.g.pend := by
  intro st hst a
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl <;> simp [stChk, stLand, stCommit, σ, q₁, m₄, m₅, m₆]

/-- **`RecordOKAt` after the test** (`SeqRD.recordJ_base`): the record
open, the other thread's check in flight. -/
theorem rec_q₁ (rd : ByteReader) (hV : Va.WF A rd) : RecordOKAt tid 0 (q₁ rd) :=
  ((prefixQ₁ (Ψ := []) (Q₀ := fun _ => False) (Q := fun _ => False) (P := fun _ => False) rd
    hV).recordJ_base (hstartOf rd fun st hst => noRel_Q rd st (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hst ⊢; simp [hst]))
    0x400 0 rfl).2.2.2

/-- **`RecordOKAt` after the landing**: the count at
`LEAN_RC_STICKY_DROP`, still in band. -/
theorem rec_m₅ (rd : ByteReader) (hV : Va.WF A rd) : RecordOKAt tid 0 (m₅ rd) :=
  ((prefixQ₂ (Ψ := []) (Q₀ := fun _ => False) (Q := fun _ => False) (P := fun _ => False) rd
    hV).recordJ_base (hstartOf rd fun st hst => noRel_Q rd st (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hst ⊢
      rcases hst with h | h <;> simp [h]))
    0x400 0 rfl).2.2.2

/-- The open record after the landing: at the active slot, on its child,
at `LEAN_RC_STICKY_DROP`, in band. -/
theorem band_m₅ (rd : ByteReader) (hV : Va.WF A rd) :
    ∃ b k ob, some ((0x400 : Nat), (2 : Nat)) = some (b, k) ∧ (m₅ rd).V.heap b = some ob ∧
      (delRefs ob.2)[k]? = some 0xC0 ∧ (m₅ rd).MtBand 0xC0 :=
  ((rec_m₅ rd hV) _ rfl tid 0xC0 rfl).2

/-- **`RecordJ` after the call's commit**: the record closed, the slot
advanced, the global invariant and the deletions' shape at the cut. -/
theorem recordJ_m₆ (rd : ByteReader) (hV : Va.WF A rd) : RecordJ tid (.del 0x400 0) (m₆ rd) :=
  (prefixQ₃ (Ψ := []) (Q₀ := fun _ => False) (Q := fun _ => False) (P := fun _ => False) rd
    hV).recordJ_base (hstartOf rd (noRel_Q rd))

/-- The run at the cursor after the commit has its record closed. -/
theorem closed_m₆ (rd : ByteReader) (hV : Va.WF A rd) :
    ∃ r, (m₆ rd).dels[0]? = some r ∧ r.rel = none ∧ r.active = some (0x400, 3) := by
  obtain ⟨-, -, ⟨r, hr⟩, -⟩ := recordJ_m₆ rd hV 0x400 0 rfl
  have e : (m₆ rd).dels[0]? = some ⟨some (0x400, 3), [], none⟩ := rfl
  rw [e] at hr; cases hr
  exact ⟨_, rfl, rfl, rfl⟩

/-- No merged `scanAbort` after either half. -/
theorem noAbort_q₁ (rd : ByteReader) (hV : Va.WF A rd) :
    ¬ ∀ ow, (q₁ rd).V.heap 0xC0 = some ow → ¬ (Layout.rcStuckSt < ow.1.rc ∧ ow.1.rc < 0) :=
  (rec_q₁ rd hV).noAbort (r := ⟨some (0x400, 2), [], some (tid, 0xC0)⟩) rfl rfl

theorem noAbort_m₅ (rd : ByteReader) (hV : Va.WF A rd) :
    ¬ ∀ ow, (m₅ rd).V.heap 0xC0 = some ow → ¬ (Layout.rcStuckSt < ow.1.rc ∧ ow.1.rc < 0) :=
  (rec_m₅ rd hV).noAbort (r := ⟨some (0x400, 2), [], some (tid, 0xC0)⟩) rfl rfl

end LeanObjectModelTests.DelRecord
