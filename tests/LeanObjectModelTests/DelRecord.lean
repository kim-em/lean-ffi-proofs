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
def p₅ (rd : ByteReader) : GState :=
  ⟨Vp, rdP rd, heldOf hP, L₂, [0x400], [⟨some (0x400, 2), [], some (tid, 0xC0)⟩], [], [], [], []⟩

theorem single_le_hA (q : Nat) : single 0xC0 q ≤ heldOf hA q := by
  by_cases h : q = 0xC0
  · subst h; decide
  · simp [single, h]

theorem held_drop (q : Nat) : heldOf hP q = heldOf hA q + (fun _ => 0) q - single 0xC0 q := by
  by_cases h : q = 0xC0
  · subst h; decide
  · have hb : (q == 0xC0) = false := beq_false_of_ne h
    simp [heldOf, hA, hP, List.lookup, single, h, hb]

/-- The drop changes the child's heap entry alone. -/
theorem heap_ne_C0 {x : Nat} (e : x ≠ 0xC0) : Vp.heap x = Va.heap x := by
  show HM (-1) SD2 (-2) x = HM (-1) SD1 (-2) x
  rw [← setRc_2 (-1) SD1 (-2) SD2]; simp [LeanHeap.setRc, e]

/-- Every object but the child is apart from the child's count word. -/
theorem apart_C0 : ∀ z o, Va.heap z = some o → z ≠ 0xC0 → 0xC0 + 4 ≤ z ∨ z + o.extent ≤ 0xC0 := by
  intro z o hz e
  have key : ∀ p ∈ lM (-1) SD1 (-2), p.1 ≠ 0xC0 → 0xC0 + 4 ≤ p.1 ∨ p.1 + p.2.extent ≤ 0xC0 := by
    decide
  exact key (z, o) (mem_of_lookup hz) e

/-- The drop changes the child alone. -/
theorem changed_C0 {rd : ByteReader} {x : Nat} (hx : (σ (m₄ rd)).g.Changed (σ (p₅ rd)).g x) :
    x = 0xC0 := by
  rcases hx with hne | hb
  · exact Classical.byContradiction fun e => hne (heap_ne_C0 e)
  · exact hb.eq_of_writes (wr_rc _ _ _) apart_C0

/-- The drop keeps every body. -/
theorem heap_back_P {rd : ByteReader} {x : Nat} {o' : Obj} (hx : (σ (p₅ rd)).g.V.heap x = some o') :
    ∃ o, (σ (m₄ rd)).g.V.heap x = some o ∧ o'.2 = o.2 := by
  change Vp.heap x = some o' at hx
  show ∃ o, Va.heap x = some o ∧ o'.2 = o.2
  by_cases e : x = 0xC0
  · subst e
    have h₀ : Vp.heap 0xC0 = some (box SD2) := rfl
    rw [h₀] at hx; cases hx
    exact ⟨box SD1, rfl, rfl⟩
  · rw [heap_ne_C0 e] at hx; exact ⟨o', hx, rfl⟩

/-- After the drop: the global invariant (the count equation at the
child, one reference fewer, one higher). -/
theorem invP (rd : ByteReader) : (p₅ rd).Inv :=
  ⟨globalCount_of_check (l := lM (-1) SD2 (-2)) (hl := hP) (L := L₂) (D := [0x400]) (by decide),
    fun c hc => by
      simp only [p₅, List.mem_singleton] at hc; subst hc; exact ⟨40, List.mem_cons_self⟩⟩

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
    have h1 : (σ (p₅ rd)).g.pendHeld q = 0 := by simp [σ, p₅, GState.pendHeld]
    have h2 : (σ (p₅ rd)).g.winHeld q = 0 := by simp [σ, p₅, GState.winHeld]
    have h2' : (σ (m₄ rd)).g.winHeld q = 0 := by simp [σ, m₄, GState.winHeld]
    have h3 : (σ (m₄ rd)).g.L.count (.incPending q) = 0 :=
      List.count_eq_zero.mpr (by simp [σ, m₄, L₂])
    have h3' : (σ (p₅ rd)).g.L.count (.incPending q) = 0 :=
      List.count_eq_zero.mpr (by simp [σ, p₅, L₂])
    rw [h1, h2, h2', h3, h3']
    have := single_le_hA q
    show single 0xC0 q + 0 + 0 + 0 + 0 + 0 ≤ heldOf hA q + min (0 + (0 - 0)) (0 - 0)
    omega
  mine_eq := rfl
  access x hx := by
    rcases hx with hx | hx
    · obtain rfl := changed_C0 hx
      refine .inr (.inl (.root (.inl ?_)))
      have hp : (σ (m₄ rd)).g.parkedHeld 0xC0 = 0 := by
        simp [σ, m₄, GState.parkedHeld, GState.markHeld_nil, GState.pendHeld]
      have hi : (σ (m₄ rd)).g.L.count (.incPending 0xC0) = 0 :=
        List.count_eq_zero.mpr (by simp [σ, m₄, L₂])
      rw [hp, hi]
      show 0 + 0 + 0 + 0 < heldOf hA 0xC0
      decide
    · exact absurd hx (Nat.lt_irrefl 0)
  stores x o' y hx hlt := by
    obtain ⟨o, ho, hb⟩ := heap_back_P hx
    rw [ho] at hlt
    simp [hb] at hlt
  notHeld _ _ _ _ _ := rfl
  visibleGain x o o' y ho ho' hlt _ _ := by
    obtain ⟨o₁, h₁, hb⟩ := heap_back_P ho'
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

end

/-- The drop leaves the call's releases alone: the operations in flight,
the deletion list and the markings as they were. -/
theorem frameP (rd : ByteReader) : RelFrame tid (σ (m₄ rd)) (σ (p₅ rd)) := fun _ => ⟨rfl, rfl, rfl⟩

/-- The drop is a `keep` edit, the cursor kept at `0`. -/
theorem edgeP (rd : ByteReader) : EnvE_RDAt tid .keep (.del 0x400 0) (σ (m₄ rd)) (σ (p₅ rd)) (.del 0x400 0) :=
  ⟨0x400, 0, 0, rfl, rfl, frameP rd, rfl, rfl⟩

/-! ## The sequenced run and the invariant at its cut -/

section Run

variable {Ψ : RetPolicy} {Q₀ Q P : Nat → Prop}

/-- The trace: the call's start, two skips and its test, then the other
thread's drop of the child. -/
def trP (rd : ByteReader) : List RunStep :=
  [⟨true, single 0x400, fun _ => 0, σ (m₁ rd)⟩, ⟨true, fun _ => 0, fun _ => 0, σ (m₂ rd)⟩,
    ⟨true, fun _ => 0, fun _ => 0, σ (m₃ rd)⟩, ⟨true, fun _ => 0, fun _ => 0, σ (m₄ rd)⟩,
    ⟨false, single 0xC0, fun _ => 0, σ (p₅ rd)⟩]

/-- **The sequenced run, interleaved** (`SeqRD`): from the call's open
release of `R` at `-1`, its deletion's start, the skips at the persistent
and the frozen child, the test at the child at `LEAN_RC_STICKY_DROP + 1`
(the record opened), then the other thread's drop of the child (an
`OtherStepT` step at a `keep` edit). -/
theorem prefixP (rd : ByteReader) (hV : Va.WF A rd) :
    SeqRD A Ψ Q₀ Q P tid (fun _ => 0) [] (.base (.rel 0x400 (-1) false)) (σ (m₀ rd)) (trP rd)
      (.del 0x400 0) :=
  .own (.inr (.inl ⟨0x400, -1, false, rfl, rfl, ownStartM hV⟩)) (fun _ h => by simp [σ, m₀] at h)
    (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ, m₀, PendingOp.writer?] at hw)
    (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ, m₀, PendingOp.writer?] at hw) <|
  .own (.inr (.inr (.inl ⟨0x400, 0, _, rfl, rfl, rfl, rfl, (runMT hV).2.1⟩)))
    (fun _ h => by simp [σ, m₁] at h) (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ, m₁] at hw)
    (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ, m₁] at hw) <|
  .own (.inr (.inr (.inl ⟨0x400, 0, _, rfl, rfl, rfl, rfl, (runMT hV).2.2.1⟩)))
    (fun _ h => by simp [σ, m₂] at h) (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ, m₂] at hw)
    (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ, m₂] at hw) <|
  .own (.inr (.inr (.inl ⟨0x400, 0, _, rfl, rfl, rfl, rfl, (runMT hV).2.2.2.1⟩)))
    (fun _ h => by simp [σ, m₃] at h) (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ, m₃] at hw)
    (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ, m₃] at hw) <|
  .env (envDrop hV) (.inr ⟨_, edgeP rd⟩) <|
  .done _ _ _

end Run

/-- Before the start: the global invariant. -/
theorem inv₀ (rd : ByteReader) : (m₀ rd).Inv :=
  ⟨globalCount_of_check (l := lM (-1) SD1 (-2)) (hl := (0x400, 1) :: hA) (L := []) (D := [])
    (by decide), fun _ h => by cases h⟩

/-- **The premise at the run's one start**: the global invariant and the
(empty) deletions' shape where the deletion starts; no other cut has a
release of the call's open, so no start leaves it. -/
theorem hstartP (rd : ByteReader) :
    ∀ u ∈ σ (m₀ rd) :: (trP rd).map RunStep.post, ∀ a c p u₁, OwnDelStart A tid a c p u u₁ →
      u.g.Inv ∧ u.g.DelShape := by
  intro u hu a c p u₁ hs
  simp only [trP, List.map, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨inv₀ rd, .empty rfl rfl⟩
  all_goals (cases hs with | start rec => simp [σ, m₁, m₂, m₃, m₄, p₅] at rec)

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
  simp [GState.pendRel, p₅, DelRun.releases]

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

end LeanObjectModelTests.DelRecord
