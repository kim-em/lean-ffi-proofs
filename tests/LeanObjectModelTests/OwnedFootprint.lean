/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.GlobalFrame
import LeanObjectModelTests.RelyRC

/-!
# The owned footprint: a `stale` edge, and a call that writes among other threads

- **A `stale` edge's target is in the physical footprint and not in the
  owned one, and that matters**: `CallGlobal.lean`'s fixture, where the
  caller holds the object at 0x100 whose one slot, to the identity
  closure at 0x40, is `stale` on the ledger. The closure is in the
  physical footprint of 0x100 and not in its owned footprint (which is
  0x100 alone), so the footprint is not clean. The application of the
  closure frees it while keeping the global frame: the frame keeps the
  shapes of the owned footprint (`GlobalFrame.sameShape_ownedFootprint`)
  and not of the physical one, so the call's step is no `Rely` step on
  the physical footprint, `Interleaved.valueAt_rc`'s premise.
- **Non-vacuity of `Interleaved.valueAt_owned`**: a run in which another
  thread's RC step (an `EnvRC` step on the owned footprint of the string
  at 0x100) precedes the call's own step, the forcing of a thunk that
  frees the closure only the thunk reaches (`GlobalFrame.lean`'s
  fixture, not a read-only call); the string the caller holds apart
  keeps its representation, and its value is read at the end through a
  reader encoding the cut-down heap.
- **Non-vacuity of `GRun.valueAt_owned`**: the same run over run states,
  the forcing a `FrameSeg` framed over the state's own ledger.
- **The ledger carried across a change** (`GRun.sameShape_owned`): from
  a state of the global invariant with the `stale` edge, a synthetic
  step (not a modelled `EnvStep`) gives another thread a reference (the
  invariant holding after it, on the new holdings and ledger), and the
  application is framed over that state's own holdings and ledger, its
  return a state of the invariant; the entry owned footprint keeps its shapes and gains no
  `stale` entry, while the closure is freed.
- **An owned read where the protection sets differ**: a parent with a
  `stale` slot (not clean, the slot's target outside the protected
  owned footprint, asked no protection by the other thread's committed
  drop, and freed by the call) and a clean field, the shared box, read as
  `7` (`Interleaved.valueAt_owned_field`; and over run states, without
  the free, `GRun.valueAt_on`).
- **A count the call moves inside the owned footprint, among an actual
  commit**: the call increments the single-threaded constructor it holds
  (in the owned footprint, so its step is no `Rely` step on it), while
  another thread commits a pending drop of the shared box the
  constructor owns; the box is read as `7` at the end
  (`Interleaved.valueAt_owned_field`).
-/

namespace LeanObjectModelTests.OwnedFootprint

open LeanObjectModel LeanObjectModelTests LeanObjectModelTests.GlobalInv
open LeanObjectModelTests.CallGlobal LeanObjectModelTests.GlobalFrame

private abbrev A : AddrProfile := .aarch64_va48

/-! ## A `stale` edge -/

/-- The closure at 0x40 is in the physical footprint of 0x100. -/
theorem st_foot_40 : Footprint stView.heap 0x100 0x40 :=
  .edge (Reachable.root ⟨rfl, by decide⟩) (o := stOther) rfl (by decide)

/-- The owned footprint of 0x100 is 0x100 alone: its slot is `stale`. -/
theorem st_owned {y : Nat} (h : OwnedFootprint stView.heap stL 0x100 y) : y = 0x100 := by
  induction h with
  | root h => exact h.1
  | @edge y x o _ ho hlt _ ih =>
    subst ih
    rcases stView_heap ho with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, rfl⟩
    · cases h
    · cases h
    · by_cases hx : x = 0x40
      · subst hx; exact absurd hlt (by decide)
      · have h0 : stOther.2.refs.count x = 0 := List.count_eq_zero.mpr (by
          rw [show stOther.2.refs = [0x40] by decide]; simpa using hx)
        rw [h0] at hlt; exact absurd hlt (Nat.not_lt_zero _)

/-- The application's frame (`GlobalFrame.lean`'s test). -/
theorem st_frame (E : RuntimeEnv A) :
    GlobalFrame stExt stL [] stView (readerOf stEnc) (stView.freeObj 0x40) (readerOf stEnc) := by
  have hR : CallReads (fun _ => False) (fun _ => False) stL
      (CallState.entry [0x40, 0x200] stView (readerOf stEnc)) := fun x hx c hc => by
    simp only [stL, List.mem_singleton] at hx; subst hx
    rcases st_reads hc with rfl | rfl
    · exact ⟨by decide, fun _ _ _ _ => .inl rfl⟩
    · exact ⟨by decide, fun h => absurd h (by decide)⟩
  exact Apply.globalFrame (Q := fun _ => False) idSpecs_legalLaid
    (RuntimeEnv.packable_of_le E (by decide)) idSpecs_globals (fun _ h => h.elim) (fun _ h => h.elim)
    (fun w hw => by simp only [List.mem_singleton] at hw; subst hw; decide) st_readsLaid st_inv
    (UntrackedSkips.nil _) stView_rcRange hR (st_apply E (readerOf stEnc))

/-- **The `stale` edge's target is outside the owned footprint and inside
the physical one, and that matters**: the footprint of 0x100 is not
clean; the application frees the closure while its frame keeps the
shapes of the owned footprint of 0x100, but not those of its physical
footprint; so the application is no `Rely` step on the physical
footprint (for any count bound), which `Interleaved.valueAt_rc` would
ask of it. This tests the owned shape frame only: 0x100's own footprint
is not clean, so no value at 0x100 is read through it (a clean field of
a parent with a `stale` edge is read below). -/
example (E : RuntimeEnv A) :
    Footprint stView.heap 0x100 0x40 ∧ ¬ OwnedFootprint stView.heap stL 0x100 0x40 ∧
    ¬ FootClean stView.heap stL 0x100 ∧
    (∀ a, OwnedFootprint stView.heap stL 0x100 a → SameShape stView.heap (stView.freeObj 0x40).heap a) ∧
    ¬ (∀ a, Footprint stView.heap 0x100 a → SameShape stView.heap (stView.freeObj 0x40).heap a) ∧
    ∀ hc : Nat → Nat, ¬ Rely (Footprint stView.heap 0x100) hc stView.heap (stView.freeObj 0x40).heap := by
  have hfree : ¬ SameShape stView.heap (stView.freeObj 0x40).heap 0x40 := by
    simp only [SameShape, AllocView.freeObj, LeanHeap.erase]; decide
  refine ⟨st_foot_40, fun h => absurd (st_owned h) (by decide), fun hc => ?_,
    (st_frame E).sameShape_ownedFootprint (by decide) (fun _ _ _ => Nat.le_refl _) (fun _ _ => rfl),
    fun h => hfree (h _ st_foot_40), fun hc h => hfree (h _ st_foot_40).1⟩
  exact absurd (st_owned (Footprint.ownedFootprint hc st_foot_40)) (by decide)

/-! ## A call that writes, among other threads -/

/-- The owned footprint of the string at 0x100 is itself. -/
theorem kt_owned {y : Nat} (h : OwnedFootprint ktView.heap [] 0x100 y) : y = 0x100 :=
  kt_footprint h.footprint

/-- The forcing, as a step on heaps. -/
def ktOwn (H₁ H₂ : LeanHeap) : Prop := H₁ = ktView.heap ∧ H₂ = ktForced.heap

/-- The forcing's frame (`GlobalFrame.lean`'s test). -/
theorem kt_forceFrame (E : RuntimeEnv A) : ∃ rd',
    HeapFrame (GlobalProtectedOff 0xC0 ktExt [] ktView.heap) ktResv ktView (readerOf ktList)
      ktForced rd' := by
  obtain ⟨rd', hf⟩ := kt_force E (readerOf ktList)
  have hW : (CallState.entry [] ktView (readerOf ktList)).ReadsLaid A (· = 0xC0) ktResv :=
    CallState.ReadsLaid.of_laid (resv := ktResv) ktView_wf.laid kt_storage
      (fun _ h => by cases h) fun b hb => ⟨hb, List.not_mem_nil, List.not_mem_nil⟩
  have hC : CallGlobal ktExt [] [] (CallState.entry [] ktView (readerOf ktList)) [] :=
    CallGlobal.entry_laid hW (kt_inv.congr_held fun q => by
      show ktExt q = ktExt q + argRefs [] q; rw [argRefs_nil, Nat.add_zero])
      (UntrackedSkips.nil _) (rcRange_of_wf ktView_wf)
  exact ⟨rd', ThunkForce.globalFrame (Q := fun _ => False) constSpecs_legalLaid
    (RuntimeEnv.packable_of_le E (by decide))
    (fun fn spec h q hq => (constSpecs_globals fn spec h q hq).elim)
    (fun g hg => by subst hg; decide) (fun _ h => h.elim) hW rfl hC (fun _ h => nomatch h) hf⟩

/-- The owned footprint of the string is inside what the forcing keeps. -/
theorem kt_inOff {a : Nat} (ha : OwnedFootprint ktView.heap [] 0x100 a) :
    GlobalProtectedOff 0xC0 ktExt [] ktView.heap a :=
  OwnedFootprint.globalProtectedOff (by decide) (fun y hy => by rw [kt_owned hy]; decide)
    (fun _ _ _ => Nat.le_refl _) ha

theorem kt_ownShape (E : RuntimeEnv A) :
    ∀ H₁ H₂, (∀ a, OwnedFootprint ktView.heap [] 0x100 a → SameShape ktView.heap H₁ a) →
      ktOwn H₁ H₂ → ∀ a, OwnedFootprint ktView.heap [] 0x100 a → SameShape H₁ H₂ a := by
  rintro H₁ H₂ hsh ⟨rfl, rfl⟩
  obtain ⟨rd', hframe⟩ := kt_forceFrame E
  exact hframe.sameShape_ownedFootprintOff (L := []) (by decide)
    (fun y hy => by rw [kt_owned hy]; decide) (fun _ _ _ => Nat.le_refl _) hsh

/-- Another thread's RC step that writes no count (a check, say), with
the caller's references protecting the owned footprint of 0x100. -/
theorem kt_env : EnvRC (OwnedFootprint ktView.heap [] 0x100) ktExt ktView.heap ktView.heap := by
  refine ⟨ktExt, [], [], kt_inv.1, fun a o ho _ hrc _ => ?_, fun a o ha ho => ?_, .noWrite⟩
  · rcases ktView_heap ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact absurd hrc (by decide)
  · obtain rfl := kt_owned ha
    refine ⟨List.not_mem_nil, .inr ⟨[0x40, 0x80, 0xC0, 0x100], ⟨by decide, fun b hb => ?_⟩, ?_⟩⟩
    · obtain ⟨o, hb⟩ := Option.isSome_iff_exists.mp hb
      rcases ktView_heap hb with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
    · simp only [acquiring, edgeIncTo, staleTo, resetDown, resetUp, List.count_nil, List.filter_nil,
        List.length_nil, List.map_nil, List.sum_nil]
      have : ktExt 0x100 = 1 := by decide
      omega

/-- The run: the other thread's step, then the call's forcing. -/
theorem kt_run (_E : RuntimeEnv A) :
    Interleaved ktOwn (EnvRC (OwnedFootprint ktView.heap [] 0x100) ktExt) ktView.heap ktForced.heap :=
  .env kt_env (.own ⟨rfl, rfl⟩ (.done _))

theorem ktForced_100 : ktForced.heap 0x100 = some (strObj 1) := by
  simp [AllocView.setThunk, AllocView.freeObj, LeanHeap.erase, LeanHeap.set, ktView,
    LeanHeap.ofList, ktList, ctList]; rfl

theorem ktForced_footprint {y : Nat} (h : Footprint ktForced.heap 0x100 y) : y = 0x100 := by
  induction h with
  | root h => exact h.1
  | edge _ ho hm ih =>
    subst ih
    rw [ktForced_100] at ho; cases ho
    simp [strObj, ObjBody.refs, ObjBody.fields] at hm

/-- The cut-down heap at the end is the string alone. -/
theorem ktForced_footOf : ktForced.heap.footOf 0x100 = LeanHeap.ofList [(0x100, strObj 1)] := by
  funext a
  by_cases ha : Footprint ktForced.heap 0x100 a
  · obtain rfl := ktForced_footprint ha
    simp only [LeanHeap.footOf, ha, ite_true, ktForced_100]; rfl
  · have : (a == 0x100) = false := by
      simpa using fun e => ha (by subst e; exact Reachable.root ⟨rfl, by decide⟩)
    simp [LeanHeap.footOf, ha, LeanHeap.ofList, List.lookup, this]

theorem kt_pub : SafelyPublished A ktForced.heap 0x100 (readerOf [(0x100, strObj 1)]) := by
  refine .of_encodes ?_
  rw [ktForced_footOf]
  exact encodes_readerOf (by decide) (by decide)

theorem kt_boxed : LeanRepr.boxed ktView.heap "" 0x100 :=
  ⟨by decide, ⟨1, 0, 0, Layout.tagString⟩, 1, by decide, rfl⟩

/-- **`Interleaved.valueAt_owned` applies to a call that writes**: among
another thread's RC step, the forcing frees the closure at 0x80; the
string at 0x100, whose footprint is clean, keeps its representation
and is read as `""` at the end. -/
example (E : RuntimeEnv A) :
    ValueAt A (readerOf [(0x100, strObj 1)]) 0x100 "" ∧ LeanRepr.boxed ktForced.heap "" 0x100 ∧
    ktView.heap 0x80 = some ctClosure ∧ ktForced.heap 0x80 = none := by
  obtain ⟨hv, hb⟩ := (kt_run E).valueAt_owned (kt_ownShape E)
    (FootClean.of_noStale fun _ _ _ => rfl) kt_boxed kt_pub
  exact ⟨hv, hb, rfl, by simp [AllocView.setThunk, AllocView.freeObj, LeanHeap.erase, LeanHeap.set]⟩

/-! ## Over run states, with the ledger carried -/

/-- The run state at entry: the forcing fixture's view, holdings and
(empty) ledger. -/
def ks₀ : RunState := ⟨{ V := ktView, rd := readerOf ktList, held := ktExt, L := [], D := [] }, fun _ => 0,
    fun _ => False, fun _ => False⟩

/-- Another thread's RC step on the run state: an `EnvRC` step on the
owned footprint of 0x100, keeping the ledger. -/
def ktEnvS (_ _ : Nat → Nat) (s s' : RunState) : Prop :=
  EnvRC (OwnedFootprint ktView.heap [] 0x100) ktExt s.g.V.heap s'.g.V.heap ∧ s'.g.L = s.g.L

/-- **`GRun.valueAt_owned` applies**: a run of the other thread's step,
then the forcing as a `FrameSeg` over the run state's ledger, reads the
string the caller keeps. -/
example (E : RuntimeEnv A) : ∃ rd' : ByteReader,
    GRun (FrameSeg 0x100) ktEnvS (fun _ => 0 + 0) (fun _ => 0 + 0) ks₀
      ⟨{ V := ktForced, rd := rd', held := ktExt, L := [], D := [] }, fun _ => 0,
          fun _ => False, fun _ => False⟩ ∧
    ValueAt A (readerOf [(0x100, strObj 1)]) 0x100 "" ∧ LeanRepr.boxed ktForced.heap "" 0x100 := by
  obtain ⟨rd', hframe⟩ := kt_forceFrame E
  have hseg : FrameSeg 0x100 (fun _ => 0) (fun _ => 0) ks₀ ⟨{ V := ktForced, rd := rd', held := ktExt, L := [], D := [] }, fun _ => 0,
      fun _ => False, fun _ => False⟩ :=
    .force (ext := ktExt) (resv := ktResv) (t := 0xC0) (fun _ ha => kt_inOff ha) hframe
      fun _ _ => Nat.le_refl _
  have hrun : GRun (FrameSeg 0x100) ktEnvS (fun _ => 0 + 0) (fun _ => 0 + 0) ks₀
      ⟨{ V := ktForced, rd := rd', held := ktExt, L := [], D := [] }, fun _ => 0,
          fun _ => False, fun _ => False⟩ :=
    .env (c := fun _ => 0) (p := fun _ => 0) (s₁ := ks₀) ⟨kt_env, rfl⟩ (.own hseg (.done _))
  refine ⟨rd', hrun, ?_⟩
  exact hrun.valueAt_owned (fun _ _ _ _ _ _ he => ⟨fun a ha => (he.1.rely a ha).1,
      fun y x _ => Nat.le_of_eq (by rw [he.2])⟩) (FootClean.of_noStale fun _ _ _ => rfl) kt_boxed kt_pub

/-! ## Over run states, the ledger changing between segments -/

/-- After another thread acquires a reference to the object at 0x100
(its count unchanged, the increment pending): what the references
outside the call hold, and the ledger. -/
def stExt₁ : Nat → Nat := heldOf [(0x100, 2)]

def stL₁ : List InFlight := stL ++ [.incPending 0x100]

theorem stL₁_stale (y x : Nat) : stL₁.count (.stale y x) = stL.count (.stale y x) := by
  simp [stL₁, List.count_append]

def stHeld : Nat → Nat := fun q => stExt q + argRefs [0x40, 0x200] q
def stHeld₁ : Nat → Nat := fun q => stExt₁ q + argRefs [0x40, 0x200] q

theorem stHeld₁_eq : heldOf [(0x40, 1), (0x100, 2), (0x200, 1)] = stHeld₁ :=
  funext fun q => by
    by_cases h : q = 0x40
    · subst h; decide
    · by_cases h' : q = 0x100
      · subst h'; decide
      · by_cases h'' : q = 0x200
        · subst h''; decide
        · have hb : (q == 0x40) = false := by simpa using h
          have hb' : (q == 0x100) = false := by simpa using h'
          have hb'' : (q == 0x200) = false := by simpa using h''
          have hm : q ∉ [0x40, 0x200] := by simp [h, h'']
          by_cases hs : IsScalar q
          · simp [stHeld₁, heldOf, argRefs, stExt₁, List.lookup, hb, hb', hb'', hs]
          · simp [stHeld₁, heldOf, argRefs, stExt₁, List.lookup, hb, hb', hb'', hs,
              List.count_eq_zero_of_not_mem hm]

/-- The acquisition keeps the global invariant: the object at 0x100 has
count 1, two references held and one increment pending. -/
theorem st_inv₁ : GlobalInv stView stHeld₁ (stL₁ ++ []) [] := by
  rw [← stHeld₁_eq, List.append_nil]
  exact ⟨globalCount_of_check (l := stList) (by decide), fun _ h => nomatch h⟩

/-- The application's frame from the state after the acquisition, over
its own holdings and ledger. -/
theorem st_frame₁ (E : RuntimeEnv A) :
    GlobalFrame stExt₁ stL₁ [] stView (readerOf stEnc) (stView.freeObj 0x40) (readerOf stEnc) := by
  have hR : CallReads (fun _ => False) (fun _ => False) stL₁
      (CallState.entry [0x40, 0x200] stView (readerOf stEnc)) := fun x hx c hc => by
    simp only [stL₁, stL, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> rcases st_reads hc with rfl | rfl
    · exact ⟨by decide, fun _ _ _ _ => .inl rfl⟩
    · exact ⟨by decide, fun h => absurd h (by decide)⟩
    · exact ⟨by decide, fun h => absurd h (by decide)⟩
    · exact ⟨by decide, fun h => absurd h (by decide)⟩
  exact Apply.globalFrame (Q := fun _ => False) idSpecs_legalLaid
    (RuntimeEnv.packable_of_le E (by decide)) idSpecs_globals (fun _ h => h.elim) (fun _ h => h.elim)
    (fun w hw => by simp only [List.mem_singleton] at hw; subst hw; decide) st_readsLaid st_inv₁
    (UntrackedSkips.nil _) stView_rcRange hR (st_apply E (readerOf stEnc))

def ss₀ : RunState := ⟨{ V := stView, rd := readerOf stEnc, held := stHeld, L := stL, D := [] }, fun _ => 0,
    fun _ => False, fun _ => False⟩
def ss₁ : RunState := ⟨{ V := stView, rd := readerOf stEnc, held := stHeld₁, L := stL₁, D := [] }, fun _ => 0,
    fun _ => False, fun _ => False⟩
/-- The holdings at the application's return: the references outside,
and the result, the string at 0x200. -/
def stHeld₂ : Nat → Nat := heldOf [(0x100, 2), (0x200, 1)]

def ss₂ : RunState :=
  ⟨{ V := stView.freeObj 0x40, rd := readerOf stEnc, held := stHeld₂, L := stL₁, D := [] }, fun _ => 0,
      fun _ => False, fun _ => False⟩

theorem stFreed_heap : (stView.freeObj 0x40).heap = .ofList [(0x200, strObj 1), (0x100, stOther)] := by
  funext a
  by_cases h : a = 0x40
  · subst h; simp [AllocView.freeObj, LeanHeap.erase, LeanHeap.ofList, List.lookup]
  · have hb : (a == 0x40) = false := beq_false_of_ne h
    simp [AllocView.freeObj, LeanHeap.erase, h, stView, stViewB, stList, stEnc, LeanHeap.ofList,
      List.lookup, hb]

/-- The return state is one of the invariant: the closure freed, its
`stale` slot in the object at 0x100 outliving it. -/
theorem st_inv₂ : GlobalInv ss₂.g.V ss₂.g.held (ss₂.g.L ++ []) ss₂.g.D := by
  show GlobalCount (stView.freeObj 0x40).heap stHeld₂ (stL₁ ++ []) [] ∧ _
  rw [stFreed_heap, List.append_nil]
  exact ⟨globalCount_of_check (by decide), fun _ h => nomatch h⟩

/-- A synthetic step of another thread: it leaves the heap and changes
the ledger only off its `stale` entries. It is not a modelled `EnvStep`
(no modelled step adds a pending increment here); it shows that a
ledger change between two states of the invariant (an acquisition's,
held and pending) is carried. -/
def stEnvS (_ _ : Nat → Nat) (s s' : RunState) : Prop :=
  s'.g.V.heap = s.g.V.heap ∧ ∀ y x, s'.g.L.count (.stale y x) = s.g.L.count (.stale y x)

/-- **The ledger carried across a change**: from a state of the global
invariant whose ledger has a `stale` entry, a synthetic step gives
another thread a reference to the object at 0x100 (held, its increment
pending: the invariant holds after it, with the new holdings and
ledger); the
application is then framed over that state's own holdings and ledger
(`Apply.globalFrame` at it, `FrameSeg.frame`); the run keeps the shapes
of the entry owned footprint of 0x100 and adds no `stale` entry about
its edges, while the closure the `stale` edge points to is freed, and
the return state, with the result held, is one of the invariant. -/
example (E : RuntimeEnv A) : ∃ c p, GRun (FrameSeg 0x100) stEnvS c p ss₀ ss₂ ∧
    GlobalInv ss₀.g.V ss₀.g.held (ss₀.g.L ++ []) ss₀.g.D ∧
    GlobalInv ss₁.g.V ss₁.g.held (ss₁.g.L ++ []) ss₁.g.D ∧
    GlobalInv ss₂.g.V ss₂.g.held (ss₂.g.L ++ []) ss₂.g.D ∧ ss₁.g.L ≠ ss₀.g.L ∧
    (∀ a, OwnedFootprint stView.heap stL 0x100 a → SameShape stView.heap (stView.freeObj 0x40).heap a) ∧
    (∀ y x, OwnedFootprint stView.heap stL 0x100 y → stL₁.count (.stale y x) ≤ stL.count (.stale y x)) ∧
    ¬ SameShape stView.heap (stView.freeObj 0x40).heap 0x40 := by
  have hseg : FrameSeg 0x100 (fun _ => 0) (fun _ => 0) ss₁ ss₂ :=
    .frame (ext := stExt₁) (resv := []) (fun _ => by decide) (st_frame₁ E) fun _ _ => Nat.le_refl _
  have hrun : GRun (FrameSeg 0x100) stEnvS (fun _ => 0 + 0) (fun _ => 0 + 0) ss₀ ss₂ :=
    .env (c := fun _ => 0) (p := fun _ => 0) (s₁ := ss₁) ⟨rfl, stL₁_stale⟩ (.own hseg (.done _))
  obtain ⟨h1, h2⟩ := hrun.sameShape_owned (w := 0x100)
    (fun _ _ _ _ _ _ he => ⟨fun a _ => by unfold SameShape; rw [he.1], fun y x _ => Nat.le_of_eq (he.2 y x)⟩)
  refine ⟨_, _, hrun, st_inv, st_inv₁, st_inv₂, by decide, h1, h2, ?_⟩
  simp only [SameShape, AllocView.freeObj, LeanHeap.erase]; decide

/-! ## A clean field of a parent with a `stale` edge -/

/-- A single-threaded constructor at 0x80 with two fields: the shared box
at 0x40, and an object at 0xC0 whose slot is `stale`. -/
def dpar : Obj := (⟨1, 24, 2, 0⟩, .ctor [0x40, 0xC0] [])

def dl (rb : Int) : List (Nat × Obj) := [(0x80, dpar), (0x40, RelyRC.box rb), (0xC0, RelyRC.box 1)]

abbrev D₀ : LeanHeap := .ofList (dl (-3))

/-- The call's references: the parent. -/
def dhc : Nat → Nat := heldOf [(0x80, 1)]

/-- The ledger at entry: the box's pending drop, and the parent's slot to
0xC0 `stale` (its reference is elsewhere). -/
def dL : List InFlight := [.decPending 0x40, .stale 0x80 0xC0]

theorem mem_dl {rb : Int} {a : Nat} {o : Obj} (h : LeanHeap.ofList (dl rb) a = some o) :
    (a = 0x80 ∧ o = dpar) ∨ (a = 0x40 ∧ o = RelyRC.box rb) ∨ (a = 0xC0 ∧ o = RelyRC.box 1) := by
  simp only [dl, LeanHeap.ofList, List.lookup] at h
  split at h
  · next he => cases h; exact .inl ⟨by simpa using he, rfl⟩
  · split at h
    · next he => cases h; exact .inr (.inl ⟨by simpa using he, rfl⟩)
    · split at h
      · next he => cases h; exact .inr (.inr ⟨by simpa using he, rfl⟩)
      · cases h

theorem setRc_dl40 (rb r : Int) : (LeanHeap.ofList (dl rb)).setRc 0x40 r = .ofList (dl r) := by
  funext a
  by_cases h : a = 0x40
  · subst h; rfl
  · have hb : (a == 0x40) = false := beq_false_of_ne h
    simp only [LeanHeap.setRc, h, ite_false, LeanHeap.ofList, dl, List.lookup, hb]

/-- The protected set: the parent's owned footprint, the parent and the
box, not 0xC0. -/
abbrev DQ : Nat → Prop := OwnedFootprint D₀ dL 0x80

theorem dq {rb : Int} {y : Nat} (h : OwnedFootprint (.ofList (dl rb)) dL 0x80 y) : y = 0x80 ∨ y = 0x40 := by
  induction h with
  | root h => exact .inl h.1
  | @edge y x o _ ho hlt _ ih =>
    rcases ih with rfl | rfl
    · rcases mem_dl ho with ⟨-, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · by_cases hx : x = 0xC0
        · subst hx; exact absurd hlt (by decide)
        · by_cases hx' : x = 0x40
          · exact .inr hx'
          · have h0 : dpar.2.refs.count x = 0 := List.count_eq_zero.mpr (by
              rw [show dpar.2.refs = [0x40, 0xC0] by decide]; simp [hx, hx'])
            rw [h0] at hlt; exact absurd hlt (Nat.not_lt_zero _)
      · cases h
      · cases h
    · rcases mem_dl ho with ⟨h, -⟩ | ⟨-, rfl⟩ | ⟨h, -⟩
      · cases h
      · have h0 : (RelyRC.box rb).2.refs.count x = 0 := List.count_eq_zero.mpr (by
          rw [show (RelyRC.box rb).2.refs = [] by rfl]; simp)
        rw [h0] at hlt; exact absurd hlt (Nat.not_lt_zero _)
      · cases h

theorem dq_40 : DQ 0x40 :=
  OwnedReach.edge (OwnedReach.root ⟨rfl, by decide⟩) (o := dpar) rfl (by decide) trivial

/-- Another thread's pending drop of the box commits: protection is asked
of the parent and the box alone. -/
theorem d_env : EnvRC DQ dhc D₀ (.ofList (dl (-2))) := by
  refine ⟨heldOf [(0x80, 1), (0x40, 1), (0xC0, 1)], dL, [], globalCount_of_check (by decide),
    fun a o ho _ hrc hst => ?_, fun a o ha ho => ?_, ?_⟩
  · rcases mem_dl ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd hrc (by decide)
    · exact ⟨by decide, fun h => by revert h; decide⟩
    · exact absurd hrc (by decide)
  · refine ⟨List.not_mem_nil, .inr ⟨[0x80, 0x40, 0xC0], ⟨by decide, fun b hb => ?_⟩, ?_⟩⟩
    · obtain ⟨o, hb⟩ := Option.isSome_iff_exists.mp hb
      rcases mem_dl hb with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
    · rcases dq ha with rfl | rfl <;> decide
  · have e : (RelyRC.box (-3)).1.rc + 1 = -2 := by decide
    rw [← setRc_dl40 (-3) (-2), ← e]
    exact .commitDec (H := LeanHeap.ofList (dl (-3))) (a := 0x40) (L₀ := [.stale 0x80 0xC0])
      (o := RelyRC.box (-3)) (.refl _) rfl (by decide) (by decide)

/-- The call's own step frees what the `stale` slot points to (written
as an erasure: the shapes of the owned footprint are what matters). -/
def dOwn (H₁ H₂ : LeanHeap) : Prop := H₂ = H₁.erase 0xC0

abbrev D₂ : LeanHeap := (LeanHeap.ofList (dl (-2))).erase 0xC0

theorem d_run : Interleaved dOwn (EnvRC DQ dhc) D₀ D₂ := .env d_env (.own rfl (.done _))

theorem d2_footOf : D₂.footOf 0x40 = .ofList (RelyRC.l (-2)) := by
  funext a
  unfold LeanHeap.footOf
  by_cases h : a = 0x40
  · subst h
    have hf : Footprint D₂ 0x40 0x40 := Reachable.root ⟨rfl, by decide⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true hf)]; rfl
  · have hn : ¬ Footprint D₂ 0x40 a := fun hf => by
      have : ∀ y, Footprint D₂ 0x40 y → y = 0x40 := fun y hy => by
        induction hy with
        | root h => exact h.1
        | @edge b c o _ ho hm ih =>
          subst ih
          have ho' : LeanHeap.ofList (dl (-2)) 0x40 = some o := by
            simpa [LeanHeap.erase] using ho
          rcases mem_dl ho' with ⟨h, -⟩ | ⟨-, rfl⟩ | ⟨h, -⟩
          · cases h
          · simp [RelyRC.box, ObjBody.refs, ObjBody.fields] at hm
          · cases h
      exact h (this a hf)
    have hb : (a == 0x40) = false := beq_false_of_ne h
    rw [ite_eq_right_of_eq_false _ _ (eq_false hn)]; simp [LeanHeap.ofList, RelyRC.l, List.lookup, hb]

/-- **An owned read where the protection sets differ**: the parent at
0x80 has a `stale` slot to 0xC0, so its footprint is not clean, and
0xC0 is in its physical footprint but not in the protected owned one;
the other thread's RC step asks no protection of 0xC0, and the call's
own step frees it (no frame on the physical footprint holds). The box,
a clean field the parent owns, is read as `7` at the end. -/
example : Footprint D₀ 0x80 0xC0 ∧ ¬ DQ 0xC0 ∧ ¬ FootClean D₀ dL 0x80 ∧ D₂ 0xC0 = none ∧
    ValueAt A RelyRC.view 0x40 (7 : UInt64) ∧ LeanRepr.boxed D₂ (7 : UInt64) 0x40 := by
  have hfc : Footprint D₀ 0x80 0xC0 :=
    .edge (Reachable.root ⟨rfl, by decide⟩) (o := dpar) rfl (by decide)
  have hnq : ¬ DQ 0xC0 := fun h => by rcases dq h with h | h <;> exact absurd h (by decide)
  have hpub : SafelyPublished A D₂ 0x40 RelyRC.view := by
    unfold SafelyPublished; rw [d2_footOf]
    exact EncodesViewList.toView (S := [0x40]) (by decide) (by decide) fun _ h => .inl (by simp [h])
  have hx : LeanRepr.boxed D₀ (7 : UInt64) 0x40 := ⟨by decide, (RelyRC.box (-3)).1, rfl, rfl, rfl⟩
  obtain ⟨hv, hb⟩ := d_run.valueAt_owned_field
    (fun H₁ H₂ _ e a ha => by
      rw [e]; unfold SameShape LeanHeap.erase
      have : a ≠ 0xC0 := fun h => hnq (h ▸ ha)
      simp [this])
    (fun _ => dq_40) (FootClean.of_noStale fun y hy x => by
      have : y = 0x40 := by
        induction hy with
        | root h => exact h.1
        | edge _ ho hm ih =>
          subst ih
          rcases mem_dl ho with ⟨h, -⟩ | ⟨-, rfl⟩ | ⟨h, -⟩
          · cases h
          · simp [RelyRC.box, ObjBody.refs, ObjBody.fields] at hm
          · cases h
      subst this; simp [dL]) hx hpub
  exact ⟨hfc, hnq, fun hc => hnq (Footprint.ownedFootprint hc hfc), by simp [LeanHeap.erase], hv, hb⟩

/-- The dirty parent's run over run states: another thread's committed
drop of the box as a step keeping the `stale` entries. -/
def dEnvS (_ _ : Nat → Nat) (s s' : RunState) : Prop :=
  EnvRC DQ dhc s.g.V.heap s'.g.V.heap ∧ ∀ y x, s'.g.L.count (.stale y x) = s.g.L.count (.stale y x)

/-- All the threads' references: the call's to the parent, another
thread's to the box, and the one the `stale` slot's reference went to. -/
def dHeld : Nat → Nat := heldOf [(0x80, 1), (0x40, 1), (0xC0, 1)]

abbrev ds₀ : RunState := ⟨{ V := ⟨D₀, [], []⟩, rd := fun _ => none, held := dHeld, L := dL, D := [] }, fun _ => 0,
    fun _ => False, fun _ => False⟩
abbrev ds₁ : RunState :=
  ⟨{ V := ⟨.ofList (dl (-2)), [], []⟩, rd := fun _ => none, held := dHeld, L := [.stale 0x80 0xC0], D := [] },
    fun _ => 0, fun _ => False, fun _ => False⟩

theorem ds_inv : GlobalInv ds₀.g.V ds₀.g.held (ds₀.g.L ++ []) ds₀.g.D ∧
    GlobalInv ds₁.g.V ds₁.g.held (ds₁.g.L ++ []) ds₁.g.D :=
  ⟨⟨globalCount_of_check (by decide), fun _ h => nomatch h⟩,
    ⟨globalCount_of_check (by decide), fun _ h => nomatch h⟩⟩

theorem d1_footOf : (LeanHeap.ofList (dl (-2))).footOf 0x40 = .ofList (RelyRC.l (-2)) := by
  funext a
  unfold LeanHeap.footOf
  by_cases h : a = 0x40
  · subst h
    have hf : Footprint (.ofList (dl (-2))) 0x40 0x40 := Reachable.root ⟨rfl, by decide⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true hf)]; rfl
  · have hn : ¬ Footprint (.ofList (dl (-2))) 0x40 a := fun hf => by
      have : ∀ y, Footprint (.ofList (dl (-2))) 0x40 y → y = 0x40 := fun y hy => by
        induction hy with
        | root h => exact h.1
        | edge _ ho hm ih =>
          subst ih
          rcases mem_dl ho with ⟨h, -⟩ | ⟨-, rfl⟩ | ⟨h, -⟩
          · cases h
          · simp [RelyRC.box, ObjBody.refs, ObjBody.fields] at hm
          · cases h
      exact h (this a hf)
    have hb : (a == 0x40) = false := beq_false_of_ne h
    rw [ite_eq_right_of_eq_false _ _ (eq_false hn)]; simp [LeanHeap.ofList, RelyRC.l, List.lookup, hb]

/-- **`GRun.valueAt_on` with a dirty parent**: the protected set is the
owned footprint of the parent at 0x80, whose footprint is not clean; the
box, whose physical footprint is inside it, is read as `7` after the
other thread's committed drop, both states of the invariant on all the
threads' holdings. (No framed segment here: the free of the `stale`
slot's target is in the heap-level test above.) -/
example : GlobalInv ds₀.g.V ds₀.g.held (ds₀.g.L ++ []) ds₀.g.D ∧
    GlobalInv ds₁.g.V ds₁.g.held (ds₁.g.L ++ []) ds₁.g.D ∧ ¬ FootClean ds₀.g.V.heap ds₀.g.L 0x80 ∧
    ValueAt A RelyRC.view 0x40 (7 : UInt64) ∧ LeanRepr.boxed ds₁.g.V.heap (7 : UInt64) 0x40 := by
  have hfc : Footprint D₀ 0x80 0xC0 :=
    .edge (Reachable.root ⟨rfl, by decide⟩) (o := dpar) rfl (by decide)
  have hnq : ¬ DQ 0xC0 := fun h => by rcases dq h with h | h <;> exact absurd h (by decide)
  have hrun : GRun (FrameSeg 0x80) dEnvS (fun _ => 0) (fun _ => 0) ds₀ ds₁ :=
    .env (c := fun _ => 0) (p := fun _ => 0) (s₁ := ds₁) ⟨d_env, fun y x => by simp [dL, List.count_cons]⟩
      (.done _)
  have hpub : SafelyPublished A ds₁.g.V.heap 0x40 RelyRC.view := by
    unfold SafelyPublished; show EncodesView A ((LeanHeap.ofList (dl (-2))).footOf 0x40) _ _
    rw [d1_footOf]
    exact EncodesViewList.toView (S := [0x40]) (by decide) (by decide) fun _ h => .inl (by simp [h])
  have hx : LeanRepr.boxed ds₀.g.V.heap (7 : UInt64) 0x40 := ⟨by decide, (RelyRC.box (-3)).1, rfl, rfl, rfl⟩
  obtain ⟨hv, hb⟩ := hrun.valueAt_on (u := 0x40)
    (fun _ _ _ _ _ _ he => ⟨fun a ha => (he.1.rely a ha).1, fun y x _ => Nat.le_of_eq (he.2 y x)⟩)
    (fun a ha => by
      have : a = 0x40 := by
        induction ha with
        | root h => exact h.1
        | edge _ ho hm ih =>
          subst ih
          rcases mem_dl (rb := -3) (show LeanHeap.ofList (dl (-3)) 0x40 = some _ from ho) with ⟨h, -⟩ | ⟨-, rfl⟩ | ⟨h, -⟩
          · cases h
          · simp [RelyRC.box, ObjBody.refs, ObjBody.fields] at hm
          · cases h
      subst this; exact dq_40) hx hpub
  exact ⟨ds_inv.1, ds_inv.2, fun hc => hnq (Footprint.ownedFootprint hc hfc), hv, hb⟩

/-! ## A count the call moves inside the owned footprint, among a commit -/

/-- A single-threaded constructor at 0x80 whose one field is the shared
box of `7` at 0x40 (`RelyRC.lean`'s test). -/
def par (rc : Int) : Obj := (⟨rc, 16, 1, 0⟩, .ctor [0x40] [])

def pl (rp rb : Int) : List (Nat × Obj) := [(0x80, par rp), (0x40, RelyRC.box rb)]

/-- At entry: the call holds the constructor; the box has the
constructor's edge, another thread's reference, and a pending drop. -/
abbrev P₀ : LeanHeap := .ofList (pl 1 (-3))

/-- The call's references: the constructor. -/
def phc : Nat → Nat := heldOf [(0x80, 1)]

theorem mem_pl {rp rb : Int} {a : Nat} {o : Obj} (h : LeanHeap.ofList (pl rp rb) a = some o) :
    (a = 0x80 ∧ o = par rp) ∨ (a = 0x40 ∧ o = RelyRC.box rb) := by
  simp only [pl, LeanHeap.ofList, List.lookup] at h
  split at h
  · next he => cases h; exact .inl ⟨by simpa using he, rfl⟩
  · split at h
    · next he => cases h; exact .inr ⟨by simpa using he, rfl⟩
    · cases h

theorem setRc_pl40 (rp rb r : Int) : (LeanHeap.ofList (pl rp rb)).setRc 0x40 r = .ofList (pl rp r) := by
  funext a
  by_cases h : a = 0x40
  · subst h; rfl
  · have hb : (a == 0x40) = false := beq_false_of_ne h
    simp only [LeanHeap.setRc, h, ite_false, LeanHeap.ofList, pl, List.lookup, hb]

theorem setRc_pl80 (rp rb r : Int) : (LeanHeap.ofList (pl rp rb)).setRc 0x80 r = .ofList (pl r rb) := by
  funext a
  by_cases h : a = 0x80
  · subst h; rfl
  · have hb : (a == 0x80) = false := beq_false_of_ne h
    simp only [LeanHeap.setRc, h, ite_false, LeanHeap.ofList, pl, List.lookup, hb]

theorem pl_footprint {rp rb : Int} {y : Nat} (h : Footprint (.ofList (pl rp rb)) 0x80 y) :
    y = 0x80 ∨ y = 0x40 := by
  induction h with
  | root h => exact .inl h.1
  | edge _ ho hm ih =>
    rcases mem_pl ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [par, ObjBody.refs, ObjBody.fields] at hm; exact .inr hm.1
    · simp [RelyRC.box, ObjBody.refs, ObjBody.fields] at hm

/-- The protected set: the owned footprint of the constructor, which
holds the box through an owning edge. -/
abbrev PQ : Nat → Prop := OwnedFootprint P₀ [] 0x80

theorem pq_40 : PQ 0x40 :=
  OwnedReach.edge (OwnedReach.root ⟨rfl, by decide⟩) (o := par 1) rfl (by decide) trivial

/-- Another thread's pending drop of the box commits: `-3` becomes `-2`. -/
theorem p_env : EnvRC PQ phc P₀ (.ofList (pl 1 (-2))) := by
  refine ⟨heldOf [(0x80, 1), (0x40, 1)], [.decPending 0x40], [], globalCount_of_check (by decide),
    fun a o ho _ hrc hst => ?_, fun a o ha ho => ?_, ?_⟩
  · rcases mem_pl ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd hrc (by decide)
    · exact ⟨by decide, fun h => by revert h; decide⟩
  · refine ⟨List.not_mem_nil, .inr ⟨[0x80, 0x40], ⟨by decide, fun b hb => ?_⟩, ?_⟩⟩
    · obtain ⟨o, hb⟩ := Option.isSome_iff_exists.mp hb
      rcases mem_pl hb with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
    · rcases pl_footprint ha.footprint with rfl | rfl <;> decide
  · have e : (RelyRC.box (-3)).1.rc + 1 = -2 := by decide
    rw [← setRc_pl40 1 (-3) (-2), ← e]
    exact .commitDec (H := LeanHeap.ofList (pl 1 (-3))) (a := 0x40) (L₀ := []) (o := RelyRC.box (-3))
      (.refl _) rfl (by decide) (by decide)

/-- The call's own step: it increments the single-threaded constructor
it holds (`lean_inc_ref`), `1` becoming `2`. -/
def pOwn (H₁ H₂ : LeanHeap) : Prop := H₂ = H₁.setRc 0x80 2

theorem p_run : Interleaved pOwn (EnvRC PQ phc) P₀ (.ofList (pl 2 (-2))) :=
  .env p_env (.own (setRc_pl80 1 (-2) 2).symm (.done _))

theorem pl40_footOf : (LeanHeap.ofList (pl 2 (-2))).footOf 0x40 = .ofList (RelyRC.l (-2)) := by
  funext a
  unfold LeanHeap.footOf
  by_cases h : a = 0x40
  · subst h
    have hf : Footprint (.ofList (pl 2 (-2))) 0x40 0x40 := Reachable.root ⟨rfl, by decide⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true hf)]; rfl
  · have hn : ¬ Footprint (.ofList (pl 2 (-2))) 0x40 a := fun hf => by
      have : ∀ y, Footprint (.ofList (pl 2 (-2))) 0x40 y → y = 0x40 := fun y hy => by
        induction hy with
        | root h => exact h.1
        | edge _ ho hm ih =>
          subst ih
          rcases mem_pl ho with ⟨h, -⟩ | ⟨-, rfl⟩
          · cases h
          · simp [RelyRC.box, ObjBody.refs, ObjBody.fields] at hm
      exact h (this a hf)
    have hb : (a == 0x40) = false := beq_false_of_ne h
    rw [ite_eq_right_of_eq_false _ _ (eq_false hn)]; simp [LeanHeap.ofList, RelyRC.l, List.lookup, hb]

/-- **A call that writes inside the protected set, among an actual RC
commit**: the call's own step moves the count of the constructor it
holds, which is in the owned footprint, so it is no `Rely` step on the
protected set, yet keeps its shapes; another thread commits a pending
drop of the box; the box, a field the constructor owns, is read as `7`
at the end. This exercises preservation on the larger protected set, a
count moved inside it; the read itself, of the box alone, is one
`Interleaved.valueAt_rc` could also give, on the box's footprint. -/
example : ¬ Rely PQ phc (.ofList (pl 1 (-2))) (.ofList (pl 2 (-2))) ∧
    ValueAt A RelyRC.view 0x40 (7 : UInt64) ∧ LeanRepr.boxed (.ofList (pl 2 (-2))) (7 : UInt64) 0x40 := by
  refine ⟨fun h => ?_, ?_⟩
  · have := ((h 0x80 (OwnedReach.root ⟨rfl, by decide⟩)).2 (par 1) (par 2) rfl rfl).2
    revert this; unfold RelyCount; decide
  · have hpub : SafelyPublished A (.ofList (pl 2 (-2))) 0x40 RelyRC.view := by
      unfold SafelyPublished; rw [pl40_footOf]
      exact EncodesViewList.toView (S := [0x40]) (by decide) (by decide) fun _ h => .inl (by simp [h])
    exact p_run.valueAt_owned_field
      (fun H₁ H₂ _ e a _ => by rw [e]; exact setRc_sameShape H₁ 0x80 2 a)
      (fun _ => pq_40) (FootClean.of_noStale fun _ _ _ => rfl)
      ⟨by decide, (RelyRC.box (-3)).1, rfl, rfl, rfl⟩ hpub

end LeanObjectModelTests.OwnedFootprint
