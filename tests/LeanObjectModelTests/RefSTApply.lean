/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.RefST
import LeanObjectModelTests.ApplyRefSet

/-!
# Applying the ref-exchange contract (REFST-APPLY-1)

The cut frame (`ProtectedCut`, `GlobalProtectedCut`, `StepFrameCut`,
`HeapFrameCut`) and the exchange-admitting contracts (`SCallPostX`,
`CodeSpec.LegalX`, `CodeSpecs.LegalX`) on `RefST.lean`'s and
`ApplyRefSet.lean`'s fixtures:

- test 1: a sequential application of an exchanging code
  (`Apply.entryOKX`, `Apply.wfX`);
- test 3, the run-layer half: the fixed-entry cut induction
  (`IRun.globalFrame_cutFrom`) over a ref one callee allocates and the
  next exchanges, outside the entry's cut set;
- test 4: a ref only an exchanged slot reaches is outside the cut part,
  and may be freed; test 5: kept by a root too, it is kept;
- test 6: where the full frame fails at an exchanged ref, the cut frame
  holds, and the bytes it lets change are the ref's slot (and the global
  cut frame likewise);
- test 7: `NeedGlobal`'s swap then drop, which
  `SCallPostX.globalFrame_reads_cut` and `SCallPostX.globalFrame_reads`
  need `RefSwapKeepsKept` to exclude;
- test 8: `SCallPostX.globalsInv_cut`'s locality premise is needed;
- test 9: `RefSwapKeepsKept`'s sufficient conditions;
- test 10: a nested exchanging callee (`SCallPostX.nest`);
- test 11: `SCallPostX.keeps_repr_cut`'s footprint premise is needed;
- `SCallPostX.keeps_repr_global_cut`'s owning coverage is needed: a
  footprint meeting no exchanged ref, through a `stale` edge, loses what
  the call frees.
-/

namespace LeanObjectModelTests.RefSTApply

open LeanObjectModel LeanObjectModelTests.GlobalInv
open LeanObjectModelTests.RefST

private abbrev A : AddrProfile := .aarch64_va48

/-! ## The sequential cut frame (`SwapSeqST`, `NeedFrame`) -/

namespace SeqCut

open LeanObjectModelTests.MarkEvent.SwapLiftST
open LeanObjectModelTests.MarkEvent.SwapLift (mine₀ G)
open LeanObjectModelTests.RelySteps.RefSet (g₁)
open SwapSeqST
open NeedFrame (F)

abbrev io : ICallObs := ⟨[.refSwap .swap 0x100 t], none⟩

/-- The cut: the one ref the code exchanges. -/
abbrev X : Nat → Prop := (· = 0x100)

/-- **The code's execution meets the contract with exchanges**
(`CodeSpec.LegalI.legalX`). -/
theorem post (E : RuntimeEnv A) :
    SCallPostX E G swapSpecST.policy [0x80] V₀ (readerOf lS) io (.ok (1, t.view, t.bytes)) :=
  ((legalI E).legalX io (.ok (1, t.view, t.bytes)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩).1

theorem entry : EntryOK A F G [0x80] V₀ (readerOf lS) := by
  have h := NeedFrame.inv; rw [← entry_eq] at h; exact h

theorem refs_io : CallEvent.refs io.events = [0x100] := by simp [CallEvent.refs]

theorem hX : ∀ x ∈ CallEvent.refs io.events, X x := by
  rw [refs_io]; intro x hx; simpa using hx

/-- **Slot bytes excluded** (test 6): `g` is the caller's and exchanged,
so in the cut (`ProtectedCut ∩ X`); the cut frame keeps what
`SCallPostX.summary_cut` gives, the full frame fails (`NeedFrame`), and
the byte at `g + 8`, its slot's, changes. -/
theorem slot_excluded (E : RuntimeEnv A) :
    ProtectedCut X F V₀.heap 0x100 ∧ X 0x100 ∧
      (∀ x, ProtByteCut X F V₀ x → t.bytes x = readerOf lS x) ∧
      ¬ StepFrame F cs t ∧ t.bytes 0x108 ≠ readerOf lS 0x108 := by
  have hs := (post E).summary_cut entry hX
  exact ⟨.root (by decide), rfl, hs.2.2.2.2.2.2.2.1, NeedFrame.not_frame, by decide⟩

/-- **A nested exchanging callee** (test 10, `SCallPostX.nest`): the
code called from a state holding its argument is a sequential run there,
with its exchange. -/
theorem nest (E : RuntimeEnv A) :
    IRun E G cs (io.events.map (CallEvent.lift (fun q => cs.held q - argRefs [0x80] q) cs.raw cs.resv))
        ⟨t.view, t.bytes, fun q => cs.held q - argRefs [0x80] q + resultRefs 1 q, cs.raw, cs.resv⟩ ∧
      CallEvent.SeqX cs
        (io.events.map (CallEvent.lift (fun q => cs.held q - argRefs [0x80] q) cs.raw cs.resv)) := by
  have hp := post E
  have hV : cs.view = V₀ := rfl
  have hb : cs.bytes = readerOf lS := rfl
  rw [← hV, ← hb] at hp
  exact hp.nest (fun _ h => h) (fun q => by rw [← entry_eq]; exact Nat.le_refl _)

/-- The caller of test 10, holding more: besides the argument `0x80`, a
reference to `0x300` and a raw block of its own at `0x2000`. -/
def csR : CallState := ⟨V₀, readerOf lS, fun q => argRefs [0x80] q + single 0x300 q, [(0x2000, 16)], []⟩

/-- **The callee's events from a caller holding more** (test 10,
`CallEvent.lift`): the nested run of `nest`, from `csR`. Each of the
callee's states seen from the caller (`CallState.lift`, inside
`CallEvent.lift`) has the caller's reference to `0x300` and its raw block
alongside the callee's own, and the run ends with both. This tests the
lift's bookkeeping only: `V₀` has no object at `0x300` and no pending
block at `0x2000`, so `csR` is not a caller meeting `CallInv`. -/
theorem nest_rest (E : RuntimeEnv A) :
    IRun E G csR (io.events.map (CallEvent.lift (fun q => csR.held q - argRefs [0x80] q) csR.raw csR.resv))
        ⟨t.view, t.bytes, fun q => csR.held q - argRefs [0x80] q + resultRefs 1 q, csR.raw, csR.resv⟩ ∧
      ∀ e ∈ io.events.map (CallEvent.lift (fun q => csR.held q - argRefs [0x80] q) csR.raw csR.resv),
        ∃ k x t', e = .refSwap k x t' ∧ 1 ≤ t'.held 0x300 ∧ (0x2000, 16) ∈ t'.raw := by
  refine ⟨((post E).nest (s := csR) (fun _ h => h) fun q => Nat.le_add_right _ _).1, ?_⟩
  intro e he
  simp only [List.map_cons, List.map_nil, List.mem_singleton] at he
  subst he
  refine ⟨_, _, _, rfl, ?_, ?_⟩
  · simp only [CallState.lift, csR, single, argRefs]; decide
  · simp [CallState.lift, csR]

/-! ### The footprint premise of `keeps_repr_cut` is needed (test 11) -/

/-- A value held in a ref's slot. -/
structure InSlot where
  v : Nat

/-- `w` is a ref whose slot holds `x.v`: the instance reads `w`'s own
body, in its footprint. -/
instance : LeanRepr InSlot where
  repr _ _ _ := False
  boxed H x w := ¬ IsScalar w ∧ ∃ hd size, H w = some (hd, .sealed .ref size [x.v])

instance : LeanRepr.Local InSlot where
  frame {H H' x w} hfp hx := by
    obtain ⟨hns, hd, size, hw⟩ := hx
    obtain ⟨hd', hw', -, -⟩ := (hfp w (Reachable.root ⟨rfl, hns⟩)).some hw
    exact ⟨hns, hd', size, hw'⟩

/-- **`SCallPostX.keeps_repr_cut`'s footprint premise is needed**: every
other premise holds for `g`'s slot word `1` (the caller holds `g`), `g` is
in its own footprint and exchanged, and the representation is lost. -/
theorem keeps_repr_needs_footprint (E : RuntimeEnv A) :
    EntryOK A F G [0x80] V₀ (readerOf lS) ∧
      SCallPostX E G swapSpecST.policy [0x80] V₀ (readerOf lS) io (.ok (1, t.view, t.bytes)) ∧
      (¬ IsScalar 0x100 → 0 < F.ext 0x100) ∧
      LeanRepr.boxed V₀.heap (⟨1⟩ : InSlot) 0x100 ∧
      Footprint V₀.heap 0x100 0x100 ∧ 0x100 ∈ CallEvent.refs io.events ∧
      ¬ LeanRepr.boxed t.view.heap (⟨1⟩ : InSlot) 0x100 := by
  refine ⟨entry, post E, fun _ => by decide, ⟨by decide, gS.1, 16, rfl⟩,
    Reachable.root ⟨rfl, by decide⟩, by rw [refs_io]; simp, ?_⟩
  rintro ⟨-, hd, size, h⟩
  simp [t, LeanHeap.set, g₁] at h

/-! ### `globalsInv_cut` needs its locality premise (test 8) -/

/-- The globals: `g`, whose slot holds `1`. The invariant reads `g`'s own
body, so it is local in the merged sense (`inv_local`) but not across an
exchange of `g`, which changes only `g`'s slot. -/
def Γ : GlobalEnv where
  roots := (· = 0x100)
  inv H := ∃ hd, H 0x100 = some (hd, .sealed .ref 16 [1])
  inv_local _ _ hsh := fun ⟨_, h⟩ => by
    obtain ⟨hd', h', -, -⟩ := (hsh 0x100 (.root rfl)).some h
    exact ⟨hd', h'⟩

/-- **`SCallPostX.globalsInv_cut`'s locality premise is needed**: every
other premise holds, the invariant holds at entry and fails at the end,
and so the locality across the cut fails for it. -/
theorem globalsInv_needs_local (E : RuntimeEnv A) :
    EntryOK A F G [0x80] V₀ (readerOf lS) ∧ (∀ g, Γ.roots g → 0 < F.ext g) ∧
      SCallPostX E G swapSpecST.policy [0x80] V₀ (readerOf lS) io (.ok (1, t.view, t.bytes)) ∧
      (∀ x ∈ CallEvent.refs io.events, X x) ∧ Γ.inv V₀.heap ∧ ¬ Γ.inv t.view.heap ∧
      ¬ (∀ H H', (∀ a, ReachOff H X Γ.roots a → ¬ X a → SameShape H H' a) →
        (∀ a, ReachOff H X Γ.roots a → X a → RefShape H H' a) → Γ.inv H → Γ.inv H') := by
  have hG : ∀ g, Γ.roots g → 0 < F.ext g := fun g (hg : g = 0x100) => by subst hg; decide
  have h₀ : Γ.inv V₀.heap := ⟨gS.1, rfl⟩
  have hnot : ¬ Γ.inv t.view.heap := fun ⟨_, h⟩ => by simp [t, LeanHeap.set, g₁] at h
  obtain ⟨-, -, -, -, -, hsh, href, -⟩ := (post E).summary_cut entry hX
  exact ⟨entry, hG, post E, hX, h₀, hnot, fun hloc => hnot (hloc _ _
    (fun a ha hn => hsh a (ha.mono_roots hG) hn) (fun a ha hx => href a (ha.mono_roots hG) hx) h₀)⟩

end SeqCut

/-! ## A sequential application of an exchanging code (test 1)

`ApplyRefSet.lean`'s `refSetSpec` (`fun g v => g.set v`, whose one
execution exchanges the multi-threaded ref `g`) is legal with exchanges
admitted (`CodeSpec.LegalI.legalX`), so its table is
(`CodeSpecs.LegalX`). Its application `lean_apply_2(f, g, v)` as a
sequential `Apply` (the shared `f` released, then the code's execution):
the entry invariant at the result and the view's well-formedness follow
(`Apply.entryOKX`, `Apply.wfX`), whatever ref the code exchanges. -/

namespace ApplyX

open LeanObjectModelTests.ApplyRefSet

/-- The table is legal with exchanges admitted. -/
theorem legalX (E : RuntimeEnv A) : CodeSpecs.LegalX E rSpecs := by
  intro fn spec h F args V rd _ _ _
  simp only [rSpecs] at h
  split at h
  · cases h; exact (rLegal E args V rd).legalX
  · cases h

theorem hSG : ∀ fn spec, rSpecs fn = some spec → ∀ q, spec.globals q → (fun _ => False) q := by
  intro fn spec h q hq
  simp only [rSpecs] at h
  split at h
  · cases h; exact hq
  · cases h

/-- **The sequential application**: `f` (shared) released by
`lean_dec_ref`, then the code's execution `rIo`. -/
theorem applyRS (E : RuntimeEnv A) : Apply rSpecs E 0x180 rxs V₀ rd₀ (.ok (box 0, V₄, rd₄)) := by
  refine ⟨by simp [rxs], ?_⟩
  have ho : V₀.heap 0x180 = some ((fO (-2)).1, .closure 0x5000 2 []) := rfl
  have hc : applyCase ([] : List Nat).length 2 rxs.length = .exact := by decide
  show ApplyAux rSpecs E (2 + 1) 0x180 rxs V₀ rd₀ _
  rw [applyAux_closure ho (by decide), hc]
  refine ⟨refSetSpec, rfl, V₁, rd₁, ⟨(fO (-2)).1, 0x5000, 2, [], ho, ?_⟩, trivial,
    ⟨rIo, show rxs = rxs ∧ V₁ = V₁ ∧ rd₁ = rd₁ ∧ rIo = rIo ∧ _ = _ from ⟨rfl, rfl, rfl, rfl, rfl⟩⟩⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide))]
  exact ⟨V₀, rd₀, by rw [show (ObjBody.closure 0x5000 2 []).refs = [] by decide]; exact IncEach.nil _ _,
    decf⟩

/-- The caller's frame: the other thread's references to `w`, `g`, `f`. -/
def F₁ : CallFrame := ⟨heldOf [(0x40, 1), (0x100, 1), (0x180, 1)], []⟩

theorem storage : DropStorage V₀ (fun q => 0 < argRefs (0x180 :: rxs) q ∨ (fun _ => False) q) :=
  fun c _ o ho _ => by
    rcases rH_some ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨⟨8, by decide⟩, by unfold Packable; decide⟩
    · exact ⟨⟨8, by decide⟩, by unfold Packable; decide⟩
    · exact ⟨⟨16, by decide⟩, by unfold Packable; decide⟩
    · exact ⟨by show (0x180, (fO (-2)).extent) ∈ V₀.blocks; decide, by unfold Packable; decide⟩

/-- **The application's entry invariant** (`EntryOK`): the counts are the
call's arguments and the other thread's references. -/
theorem entry : EntryOK A F₁ (fun _ => False) (0x180 :: rxs) V₀ rd₀ :=
  entryOK_of rwf
    (RCChecks.rcSoundMT_of_B (RCChecks.support_ofList (l := rl (-2) (-1) (-2) (-2) 0x40) (by decide))
      (by decide))
    (fun a ha _ => by
      simp only [rxs, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl <;> rfl)
    (fun q hq => by
      by_cases h1 : q = 0x40
      · subst h1; rfl
      · by_cases h2 : q = 0x100
        · subst h2; rfl
        · by_cases h3 : q = 0x180
          · subst h3; rfl
          · simp [F₁, heldOf, List.lookup, beq_false_of_ne h1, beq_false_of_ne h2,
              beq_false_of_ne h3] at hq)
    (fun _ h => h.elim) (fun _ h => nomatch h) storage

/-- **`Apply.entryOKX` and `Apply.wfX` on the exchanging code** (test 1). -/
theorem entryOKX (E : RuntimeEnv A) :
    EntryOK A F₁ (fun _ => False) [box 0] V₄ rd₄ ∧ V₄.WF A rd₄ :=
  have hpk : E.Packable := E.packable_of_le (by decide)
  have hargs : ∀ w ∈ rxs, w < addrSpace := by decide
  ⟨Apply.entryOKX (legalX E) hSG hpk hargs entry (applyRS E),
    Apply.wfX (legalX E) hSG hpk hargs entry (applyRS E)⟩

end ApplyX

/-! ## The global cut frame (`NeedGlobal`) -/

namespace GlobalCut

open NeedGlobal

abbrev X : Nat → Prop := (· = 0x100)

/-- **The cut frame where the full frame fails** (`IRun.globalFrame_cut`
on `NeedGlobal`'s run, with no premise on the exchanged ref): every
premise of `IRun.globalFrameX` but the exclusion holds, the full frame
fails (`NeedGlobal.not_frame`), and the cut frame holds. -/
theorem frame_cut {E : RuntimeEnv A} :
    GlobalFrameCut X (ext 1) L [] (s 1).view (s 1).bytes (t 1).view (t 1).bytes ∧
      ¬ GlobalFrame (ext 1) L [] (s 1).view (s 1).bytes (t 1).view (t 1).bytes :=
  ⟨((run (E := E) 1 (.inl rfl)).globalFrame_cut (fun _ h => h) (seqX 1)
      (fun x hx => by simpa [CallEvent.refs] using hx) (ledgerOK 1) (callGlobal 1 (.inl rfl))
      (UntrackedResets.nil _) (readsLaid 1 (.inl rfl))).1, not_frame 1⟩

end GlobalCut

/-! ## `NeedGlobal` with the drop after the swap (test 7, the cut frame)

`NeedGlobal`'s call at `n = 1`, now as a whole sequential execution
with its exchange (`SCallPostX`): `Ref.set x 1` swaps `1` into the
persistent `x` and drops the displaced `c`, returning `box 0`. The swap
cuts `c`'s keeping (`RefSwapKeepsKept` fails), and the drop frees `c`,
which the references outside still reach as a root: with every other
premise of `SCallPostX.globalFrame_reads_cut`, its conclusion fails. -/

namespace PostSwapDrop

open LeanObjectModelTests.RelySteps (box)
open NeedGlobal

abbrev X : Nat → Prop := (· = 0x100)

/-- After the drop of `c`: freed, its block with it. -/
def uV : AllocView :=
  { (t 1).view with
    heap := (t 1).view.heap.erase 0x40
    blocks := (t 1).view.blocks.filter fun b => b.1 ∉ [0x40] }

def u : CallState :=
  ⟨uV, (t 1).bytes, fun q => (t 1).held q - if q = 0x40 then 1 else 0, [], []⟩

abbrev io : ICallObs := ⟨[.refSwap .swap 0x100 (t 1), .own u], none⟩

/-- `c`'s deletion at the multi-threaded count 1. -/
theorem delc : Deletion (t 1).view.heap 0x40 [0x40] ((t 1).view.heap.erase 0x40) where
  nodup := by decide
  head := rfl
  lifo := ⟨1, by decide⟩
  order := by
    intro i hi
    simp only [List.length_singleton, Nat.lt_one_iff] at hi; subst hi
    exact ⟨_, rfl, by decide +revert⟩
  freed c hc := by simp at hc; subst hc; rfl
  survivors c o hc hcF := by
    rcases t_heap hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd (List.mem_singleton_self _) hcF
    · exact ⟨0, by decide, by decide⟩
  absent c hc := by
    show (if c = 0x40 then none else (t 1).view.heap c) = none
    split
    · rfl
    · exact hc

theorem decc : DecRef 0x40 (t 1).view (t 1).bytes (.ok (u.view, (t 1).bytes)) :=
  ⟨box (-((1 : Nat) : Int)), rfl, by
    rw [show decRef (box (-((1 : Nat) : Int))).1.rc = none by decide]
    refine ⟨[0x40], _, delc, rfl, fun x _ _ _ => rfl, fun c o o' hc hc' hne => ?_⟩
    have hc'' : (t 1).view.heap c = some o' := by
      have : c ≠ 0x40 := by rintro rfl; cases hc'
      simpa [LeanHeap.erase, this] using hc'
    rw [hc] at hc''; cases hc''; exact absurd rfl hne⟩

theorem taskFree : TaskFree (t 1).view.heap 0x40 := fun _ _ o ho _ => by
  rcases t_heap ho with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> intro _ _ e <;> cases e

theorem entry_eq : CallState.entry [] (V 1) (readerOf (l 1)) = s 1 := by
  simp only [CallState.entry, s]
  congr 1
  funext q; exact argRefs_nil q

theorem run {E : RuntimeEnv A} : IRun E G (CallState.entry [] (V 1) (readerOf (l 1))) io.events u := by
  rw [entry_eq]
  exact .refSwap (effect 1 (.inl rfl)) (.own (.drop (by decide) taskFree decc) (.nil _))

theorem u_held : u.held = resultRefs (box 0) := funext fun q => by
  show (0 + xP.2.refs.count q - (ObjBody.sealed .ref 16 [1]).refs.count q) -
      (if q = 0x40 then 1 else 0) = resultRefs (box 0) q
  rw [show xP.2.refs = [0x40] by decide, show (ObjBody.sealed .ref 16 [1]).refs = [] by decide]
  have h0 : resultRefs (box 0) q = 0 := by simp [resultRefs, box_isScalar 0]
  rw [h0]
  by_cases h : q = 0x40
  · subst h; decide
  · simp [h, Ne.symm h]

/-- **The execution meets the contract with exchanges** (`SCallPostX`). -/
theorem post (E : RuntimeEnv A) (P : CallPolicy) :
    SCallPostX E G P [] (V 1) (readerOf (l 1)) io (.ok (box 0, u.view, u.bytes)) :=
  ⟨⟨by decide, rfl, u, run, rfl, rfl, u_held, rfl, rfl⟩,
    by rw [entry_eq]; exact ⟨trivial, fun _ h => nomatch h⟩⟩

/-- **`SCallPostX.globalFrame_reads_cut`'s `RefSwapKeepsKept` premise is
needed** (test 7, the cut frame): every other premise holds, the
premise fails, and so does the cut frame, at `c`'s deletion. -/
theorem reads_cut_needs_keeps (E : RuntimeEnv A) (P : CallPolicy) :
    (∀ g, G g → 0 < ext 1 g) ∧ (∀ q, B 1 q ≤ ext 1 q) ∧
      CallReads G (B 1) L [] (CallState.entry [] (V 1) (readerOf (l 1))) ∧
      CallGlobal (ext 1) L [] (CallState.entry [] (V 1) (readerOf (l 1))) [] ∧
      (CallState.entry [] (V 1) (readerOf (l 1))).ReadsLaid A G [] ∧
      SCallPostX E G P [] (V 1) (readerOf (l 1)) io (.ok (box 0, u.view, u.bytes)) ∧
      (∀ x ∈ CallEvent.refs io.events, X x) ∧
      ¬ CallEvent.SwapsAll (RefSwapKeepsKept (B 1) L [])
        (CallState.entry [] (V 1) (readerOf (l 1))) io.events ∧
      ¬ GlobalFrameCut X (ext 1) L [] (V 1) (readerOf (l 1)) u.view u.bytes := by
  rw [entry_eq]
  refine ⟨hG 1, hB 1, reads_s 1 (.inl rfl), by simpa using callGlobal 1 (.inl rfl), readsLaid 1 (.inl rfl),
    post E P, fun x hx => by simpa [CallEvent.refs] using hx, fun ⟨h, _⟩ => ?_, fun h => ?_⟩
  · exact not_kept_t (h (.incPending 0x40) (List.mem_singleton_self _) rfl _ rfl (by decide)
      (kept_s 1 (.inl rfl)))
  · have := h.shape 0x40 (.root (by decide)) (by decide)
    simp [SameShape, u, uV, t, NeedGlobal.V, LeanHeap.erase, LeanHeap.ofList, l,
      List.lookup] at this

/-! ### The full frame (test 7's second regression)

The same swap and drop, the call now given `x`'s token as its argument
(`Ref.set x 1` with `x` passed owned): the references outside hold only
`c`, so the exchanged `x` is not the caller's (`¬ GlobalProtected`), and
the code consumes `x`'s token (a drop of the persistent `x`, which
changes nothing) before returning `box 0`. `c` stays an exterior root,
and its deletion falsifies `SCallPostX.globalFrame_reads` with every
premise but `RefSwapKeepsKept`. -/

/-- The references outside: the other thread's to `c`. -/
def extF : Nat → Nat := heldOf [(0x40, 1)]

abbrev G₀ : Nat → Prop := fun _ => False

/-- After the swap, the call holding `x`'s token and `x`'s reference to `c`. -/
def tF : CallState :=
  ⟨{ V 1 with heap := (V 1).heap.set 0x100 xP' }, readerOf (l' 1),
    fun q => argRefs [0x100] q + xP.2.refs.count q - (ObjBody.sealed .ref 16 [1]).refs.count q,
    [], []⟩

/-- After the drop of `c`. -/
def uF₁ : CallState := ⟨u.view, (t 1).bytes, fun q => tF.held q - if q = 0x40 then 1 else 0, [], []⟩

/-- After the drop of `x`'s token. -/
def uF₂ : CallState := ⟨u.view, (t 1).bytes, fun q => uF₁.held q - if q = 0x100 then 1 else 0, [], []⟩

abbrev ioF : ICallObs := ⟨[.refSwap .swap 0x100 tF, .own uF₁, .own uF₂], none⟩

theorem effectF : RefSwapEffect A G₀ .swap (CallState.entry [0x100] (V 1) (readerOf (l 1))) 0x100 tF :=
  ⟨xP, 16, 0x40, 1, readerOf (l' 1), .root (.inl (by decide)), rfl, rfl, ⟨by decide, by decide⟩,
    .inl ⟨by decide, .inr (.inl (by decide))⟩,
    fun q => by simp [show ObjBody.refs (.sealed .ref 16 [1]) = [] by decide],
    writes 1 (.inl rfl), by decide, rfl⟩

theorem taskFreeX : TaskFree u.view.heap 0x100 := fun c _ o ho _ => by
  simp only [u, uV, LeanHeap.erase] at ho
  split at ho
  · cases ho
  · rcases t_heap ho with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> intro _ _ e <;> cases e

/-- The drop of the persistent `x` changes nothing. -/
theorem decx : DecRef 0x100 u.view (t 1).bytes (.ok (u.view, (t 1).bytes)) :=
  ⟨xP', by simp [u, uV, t, LeanHeap.erase, LeanHeap.set], by
    rw [show decRef xP'.1.rc = some 0 by decide]
    exact (ite_eq_left_of_eq_true _ _ (eq_true (by decide : (0 : Int) = xP'.1.rc))).mpr ⟨rfl, rfl⟩⟩

theorem uF₂_held : uF₂.held = resultRefs (box 0) := funext fun q => by
  show (argRefs [0x100] q + xP.2.refs.count q - (ObjBody.sealed .ref 16 [1]).refs.count q -
      (if q = 0x40 then 1 else 0)) - (if q = 0x100 then 1 else 0) = resultRefs (box 0) q
  rw [show xP.2.refs = [0x40] by decide, show (ObjBody.sealed .ref 16 [1]).refs = [] by decide]
  have h0 : resultRefs (box 0) q = 0 := by simp [resultRefs, box_isScalar 0]
  rw [h0]
  by_cases h1 : q = 0x40
  · subst h1; decide
  · by_cases h2 : q = 0x100
    · subst h2; decide
    · simp [argRefs, h1, h2, Ne.symm h1, Ne.symm h2]

theorem postF (E : RuntimeEnv A) (P : CallPolicy) :
    SCallPostX E G₀ P [0x100] (V 1) (readerOf (l 1)) ioF (.ok (box 0, u.view, (t 1).bytes)) :=
  ⟨⟨by decide, rfl, uF₂,
      .refSwap effectF (.own (.drop (by decide) taskFree decc)
        (.own (.drop (by decide) taskFreeX decx) (.nil _))),
      rfl, rfl, uF₂_held, rfl, rfl⟩,
    ⟨trivial, fun _ h => nomatch h⟩⟩

theorem callGlobalF : CallGlobal extF L [] (CallState.entry [0x100] (V 1) (readerOf (l 1))) [] where
  inv := by
    have hh : (fun q => extF q + (CallState.entry [0x100] (V 1) (readerOf (l 1))).held q) =
        heldOf [(0x40, 1), (0x100, 1)] :=
      funext fun q => by
        show extF q + argRefs [0x100] q = _
        by_cases h1 : q = 0x40
        · subst h1; decide
        · by_cases h2 : q = 0x100
          · subst h2; decide
          · simp [extF, heldOf, List.lookup, argRefs, beq_false_of_ne h1, beq_false_of_ne h2,
              Ne.symm h2]
    rw [hh]
    exact ⟨globalCount_of_check (l := l 1) (by decide), fun _ h => nomatch h⟩
  skips := UntrackedSkips.nil _
  objs c o ho := by
    rcases V_heap ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨by unfold RcRange; decide, by decide⟩
    · exact ⟨by unfold RcRange; decide, by decide⟩
  raw_pending _ h := nomatch h
  raw_pos _ h := nomatch h
  raw_free _ h := nomatch h
  raw_nodup := List.nodup_nil
  resv_pending _ h := nomatch h
  resv_nodup := List.nodup_nil
  resv_raw _ h := nomatch h

theorem readsF : CallReads G₀ (B 1) L [] (CallState.entry [0x100] (V 1) (readerOf (l 1))) where
  cleanSource e he _ _ := by
    simp only [L, List.mem_singleton] at he; subst he
    exact ⟨by simp [InFlight.src], fun _ h => by cases h⟩
  edgeBacked _ _ h := by simp [L] at h
  target e he c _ hc o _ _ := by
    simp only [L, List.mem_singleton] at he; subst he
    simp only [InFlight.target] at hc; subst hc
    exact .inr (kept_s 1 (.inl rfl))

theorem storageF : DropStorage (V 1) (fun q => 0 < argRefs [0x100] q ∨ G₀ q) :=
  fun c _ o ho hl => by
    rcases V_heap ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨⟨16, by simp [V]⟩, by unfold Packable; decide⟩
    · exact absurd hl (by decide)

theorem readsLaidF : (CallState.entry [0x100] (V 1) (readerOf (l 1))).ReadsLaid A G₀ [] :=
  CallState.ReadsLaid.of_laid (wf 1 (.inl rfl)).laid storageF (fun _ h => nomatch h)
    (fun _ h => nomatch h)

theorem not_protected_x : ¬ GlobalProtected extF L (V 1).heap 0x100 := fun h => by
  cases h with
  | root h => exact absurd h (by decide)
  | edge _ ho hlt _ =>
    rcases V_heap ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact absurd hlt (by decide)

/-- **`SCallPostX.globalFrame_reads`'s `RefSwapKeepsKept` premise is
needed** (test 7, the full frame): every other premise holds, the
exchanged `x` not the caller's, and the frame fails at `c`'s deletion. -/
theorem reads_needs_keeps (E : RuntimeEnv A) (P : CallPolicy) :
    (∀ g, G₀ g → 0 < extF g) ∧ (∀ q, B 1 q ≤ extF q) ∧
      CallReads G₀ (B 1) L [] (CallState.entry [0x100] (V 1) (readerOf (l 1))) ∧
      CallGlobal extF L [] (CallState.entry [0x100] (V 1) (readerOf (l 1))) [] ∧
      (CallState.entry [0x100] (V 1) (readerOf (l 1))).ReadsLaid A G₀ [] ∧
      SCallPostX E G₀ P [0x100] (V 1) (readerOf (l 1)) ioF (.ok (box 0, u.view, (t 1).bytes)) ∧
      (∀ x ∈ CallEvent.refs ioF.events, ¬ GlobalProtected extF L (V 1).heap x) ∧
      ¬ CallEvent.SwapsAll (RefSwapKeepsKept (B 1) L [])
        (CallState.entry [0x100] (V 1) (readerOf (l 1))) ioF.events ∧
      ¬ GlobalFrame extF L [] (V 1) (readerOf (l 1)) u.view (t 1).bytes := by
  refine ⟨fun _ h => h.elim, fun q => Nat.le_refl _, readsF, callGlobalF, readsLaidF, postF E P,
    fun x hx => ?_, fun ⟨h, _⟩ => ?_, fun h => ?_⟩
  · have : x = 0x100 := by simpa [CallEvent.refs] using hx
    subst this; exact not_protected_x
  · exact not_kept_t (h (.incPending 0x40) (List.mem_singleton_self _) rfl _ rfl (by decide)
      (kept_s 1 (.inl rfl)))
  · have := h.shape 0x40 (.root (by decide))
    simp [SameShape, u, uV, t, NeedGlobal.V, LeanHeap.erase, LeanHeap.ofList, l,
      List.lookup] at this

end PostSwapDrop

/-! ## The fixed-entry cut induction (test 3, the run-layer half)

The application's cut set is the entry view's refs (`IsRefAt`), fixed
through its calls. A later callee can exchange a ref an earlier one
allocated, which is not one of them. Here the caller, at the entry view
`V₀` (a box `c` at `0x40`, held by two references outside), calls two
callees in turn, each a sequential call with exchanges nested in the
caller's run (`SCallPostX.nest`):

1. `allocRef`: `lean_alloc_object`, the bytes of a single-threaded ref
   holding the scalar `1` written into its block, and its publication at
   a fresh `p`, returned to the caller;
2. `swapRef`: called with `p`, `lean_st_ref_swap` of the scalar `3` into
   it, returning `p`.

The second exchanges `p`, which the cut `IsRefAt V₀.heap` misses (so the
`X ⊇ refs` form, `IRun.globalFrame_cut`, does not apply with it). The
fixed-entry form (`IRun.globalFrame_cutFrom`) carries the entry's slice
through the first run and then the second, from the frame the first
leaves. As in `CallRules.lean`'s allocating callee, the block's
freshness in the environment (`AllocView.FreshBlock`) is a hypothesis on
`E`, not a witness of either run. -/

namespace CutFrom

open LeanObjectModelTests.MarkEvent.SwapLiftST (gS)

/-- `RelySteps`'s box object (`box` here is `lean_box`). -/
abbrev bx : Int → Obj := LeanObjectModelTests.RelySteps.box

abbrev G : Nat → Prop := fun _ => False

def l₀ : List (Nat × Obj) := [(0x40, bx (-2))]

def V₀ : AllocView := ⟨.ofList l₀, [], [(0x40, 16)]⟩

def rd₀ : ByteReader := readerOf l₀

def ext : Nat → Nat := heldOf [(0x40, 2)]

/-- The caller, holding nothing. -/
def s₀ : CallState := ⟨V₀, rd₀, fun _ => 0, [], []⟩

/-- The cut: the entry view's refs (none). -/
abbrev Xc : Nat → Prop := IsRefAt V₀.heap

/-- The entry's slice: what the references outside reach at `V₀`
without passing the cut. -/
abbrev P₀ : Nat → Prop := GlobalProtectedCut Xc ext [] V₀.heap

theorem V₀_heap {c : Nat} {o : Obj} (h : V₀.heap c = some o) : c = 0x40 ∧ o = bx (-2) := by
  simp only [V₀, l₀, LeanHeap.ofList, List.lookup] at h
  split at h
  · next he => cases h; exact ⟨by simpa using he, rfl⟩
  · cases h

theorem wf₀ : V₀.WF A rd₀ := by
  have hok : HeapListOK A l₀ := by decide
  refine ⟨encodes_readerOf (by decide) hok, List.nodup_nil,
    (fun _ h => nomatch h), by decide, fun b hb => ?_, hok.readerOf_within⟩
  simp only [V₀, List.mem_cons, List.not_mem_nil, or_false] at hb
  subst hb
  refine ⟨⟨_, rfl, by decide⟩, fun c oc hc hne => ?_, (fun _ h => nomatch h), by decide⟩
  obtain ⟨rfl, rfl⟩ := V₀_heap hc
  exact absurd rfl hne

theorem storage₀ : DropStorage V₀ (fun q => 0 < s₀.held q ∨ G q) := fun c _ o ho _ => by
  obtain ⟨rfl, rfl⟩ := V₀_heap ho
  exact ⟨⟨16, by simp [V₀]⟩, by unfold Packable; decide⟩

theorem readsLaid₀ : s₀.ReadsLaid A G [] :=
  CallState.ReadsLaid.of_laid wf₀.laid storage₀ (fun _ h => nomatch h) (fun _ h => nomatch h)

/-- **The caller's state over the global invariant**: `c`'s count is its
two references outside. -/
theorem callGlobal₀ : CallGlobal ext ([] ++ []) [] s₀ [] where
  inv := by
    have hh : (fun q => ext q + s₀.held q) = heldOf [(0x40, 2)] := funext fun _ => rfl
    rw [hh]
    exact ⟨globalCount_of_check (l := l₀) (by decide), fun _ h => nomatch h⟩
  skips := UntrackedSkips.nil _
  objs c o ho := by
    obtain ⟨rfl, rfl⟩ := V₀_heap ho
    exact ⟨by unfold RcRange; decide, by decide⟩
  raw_pending _ h := nomatch h
  raw_pos _ h := nomatch h
  raw_free _ h := nomatch h
  raw_nodup := List.nodup_nil
  resv_pending _ h := nomatch h
  resv_nodup := List.nodup_nil
  resv_raw _ h := nomatch h

/-! ### The callees -/

/-- The ref with its word exchanged for `3`. -/
def gS3 : Obj := (gS.1, .sealed .ref 16 [3])

theorem gS_extent : gS.extent = 16 := by decide

theorem gS_refs : gS.2.refs = [] := by decide

theorem refs3 : (ObjBody.sealed .ref 16 [3]).refs = [] := by decide

/-- The view with the block at `p` granted. -/
def Va (V : AllocView) (p : Nat) : AllocView := { V with pending := (p, 16) :: V.pending }

/-- The observation of `allocRef`: the allocation, the write of the
ref's bytes, the publication. -/
def allocRefObs (V : AllocView) (rd : ByteReader) (p : Nat) : CallObs :=
  ⟨[⟨Va V p, rd, argRefs [box 0], [(p, 16)], []⟩,
    ⟨Va V p, writeBytes rd p gS.encode, argRefs [box 0], [(p, 16)], []⟩,
    ⟨(Va V p).publish p gS, writeBytes rd p gS.encode,
      fun q => argRefs [box 0] q - gS.2.refs.count q + if q = p then 1 else 0,
      [(p, 16)].erase (p, gS.extent), []⟩], none⟩

theorem argRefs_box : argRefs [box 0] = fun _ => 0 := by
  funext q; simp only [argRefs]; split
  · rfl
  · next h => exact List.count_eq_zero.mpr fun hm => h ((List.mem_singleton.mp hm) ▸ box_isScalar 0)

/-- **`allocRef` meets the sequential contract**, from a view with a
fresh block at a packable `p`. -/
theorem allocRef_callPost (E : RuntimeEnv A) (P : CallPolicy) (V : AllocView) (rd : ByteReader)
    {p : Nat} (hfresh : V.FreshBlock E 16 p) (hpk : Packable p) (hu : p + 16 ≤ A.top) :
    CallPost E G P [box 0] V rd (allocRefObs V rd p)
      (.ok (p, (Va V p).publish p gS, writeBytes rd p gS.encode)) := by
  obtain ⟨hn, hE, hok, hap⟩ := hfresh
  have hpns : ¬ IsScalar p := fun h => by
    simp only [IsScalar] at h; have := hok.2.1; omega
  refine ⟨by unfold Packable at hpk; unfold addrSpace; omega, rfl, _,
    .step (.alloc hpk hu (by decide) ⟨hn, hE, hok, hap, rfl, fun _ _ => rfl⟩) <|
    .step (.init (p := p) (n := 16) (q := p) (m := gS.encode.length) List.mem_cons_self
      (Nat.le_refl _) (by rw [show gS.encode.length = 16 by decide]; exact Nat.le_refl _)
      (writeBytes_writesOnly rd p _)) <|
    .step (.publish (p := p) (o := gS) (by rw [gS_extent]; exact List.mem_cons_self)
      (ObjAt.of_encode (by rw [gS_extent]; exact hok) (by decide) (by decide)
        (writeBytes_bytesAt _ _ _)) rfl ⟨rfl, rfl, by decide⟩ (fun _ _ h => by cases h)
        (by simp [gS]) (by rw [gS_refs]; simp)) <| .refl _, rfl, rfl, ?_, ?_⟩
  · funext q
    simp only [argRefs_box, gS_refs, List.count_nil, Nat.sub_zero, Nat.zero_add, resultRefs]
    by_cases hq : q = p
    · subst hq; simp [hpns]
    · simp [hq]
  · simp [gS_extent]

/-- The end of `swapRef` on `p`: the word `3` in place of `1`. -/
def swapEnd (V : AllocView) (rd : ByteReader) (p : Nat) : CallState :=
  ⟨{ V with heap := V.heap.set p gS3 }, writeBytes rd p gS3.encode,
    fun q => argRefs [p] q + gS.2.refs.count q - (ObjBody.sealed .ref 16 [3]).refs.count q, [], []⟩

abbrev swapObs (V : AllocView) (rd : ByteReader) (p : Nat) : ICallObs :=
  ⟨[.refSwap .swap p (swapEnd V rd p)], none⟩

/-- `lean_st_ref_swap(p, 3)` on the single-threaded path. -/
theorem swap_effect {V : AllocView} {rd : ByteReader} {p : Nat} (hp : V.heap p = some gS)
    (hok : ObjAddrOK A p 16) (hpns : ¬ IsScalar p) :
    RefSwapEffect A G .swap (CallState.entry [p] V rd) p (swapEnd V rd p) :=
  ⟨gS, 16, 1, 3, writeBytes rd p gS3.encode,
    .root (.inl (show 0 < argRefs [p] p by rw [argRefs_singleton]; simp [resultRefs, hpns])),
    hp, rfl, ⟨by decide, by decide⟩, .inr (by decide), fun q => by rw [refs3]; exact Nat.zero_le _,
    by have := writeBytes_writesOnly rd p gS3.encode
       rwa [show gS3.encode.length = gS.extent by decide] at this,
    ObjAt.of_encode (o := gS3) (by rw [show gS3.extent = 16 by decide]; exact hok) (by decide)
      (by decide) (writeBytes_bytesAt _ _ _),
    rfl⟩

/-- **`swapRef` meets the contract with exchanges**: its one event the
exchange, returning `p`. -/
theorem swapRef_post (E : RuntimeEnv A) (P : CallPolicy) {V : AllocView} {rd : ByteReader} {p : Nat}
    (hp : V.heap p = some gS) (hok : ObjAddrOK A p 16) (hpns : ¬ IsScalar p) (hpA : p < addrSpace) :
    SCallPostX E G P [p] V rd (swapObs V rd p)
      (.ok (p, (swapEnd V rd p).view, (swapEnd V rd p).bytes)) :=
  ⟨⟨hpA, rfl, swapEnd V rd p, .refSwap (swap_effect hp hok hpns) (.nil _), rfl, rfl,
      funext fun q => by
        show argRefs [p] q + gS.2.refs.count q - (ObjBody.sealed .ref 16 [3]).refs.count q = _
        rw [gS_refs, refs3, argRefs_singleton]; simp,
      rfl, rfl⟩,
    ⟨trivial, fun _ h => nomatch h⟩⟩

/-! ### The caller's run -/

/-- The ledger condition at an empty ledger and no deletion: every
operation's and exchange's. -/
def NoMark : List CallEvent → Prop
  | [] => True
  | .own _ :: evs => NoMark evs
  | .refSwap _ _ _ :: evs => NoMark evs
  | _ => False

theorem stepLedgerOK_nil (s t : CallState) : StepLedgerOK G [] [] s t :=
  ⟨fun _ _ _ _ _ => List.not_mem_nil, fun _ _ _ _ _ hx => (nomatch hx),
    fun _ _ _ _ _ _ => ⟨StaleOnly.nil _, fun _ h => nomatch h⟩⟩

theorem ledgerOK_nil : ∀ (s : CallState) (evs : List CallEvent), NoMark evs →
    EventLedgerOK G [] [] s evs
  | _, [], _ => trivial
  | s, .own t :: evs, h => ⟨stepLedgerOK_nil s t, ledgerOK_nil t evs h⟩
  | _, .refSwap _ _ t :: evs, h => ⟨List.not_mem_nil, fun _ h => (nomatch h), ledgerOK_nil t evs h⟩
  | _, .env _ _ :: _, h => h.elim
  | _, .mark _ _ _ _ :: _, h => h.elim

theorem not_ref_p {p : Nat} (hap : V₀.Apart p 16) : ¬ Xc p := fun ⟨_, _, _, h⟩ => by
  obtain ⟨rfl, -⟩ := V₀_heap h
  have := hap.1 0x40 (bx (-2)) rfl
  have : (bx (-2)).extent = 16 := by decide
  omega

/-- **The fixed-entry cut induction over a ref a callee allocated**: the
caller's run is `allocRef`'s nested run, then `swapRef`'s on its result
`p`; `p` is a ref after the first, exchanged by the second, and not in
the entry's cut set `IsRefAt V₀.heap` (so `IRun.globalFrame_cut` does not
apply with it); the entry's slice is framed to the end. -/
theorem frame_from (E : RuntimeEnv A) (P : CallPolicy) {p : Nat} (hfresh : V₀.FreshBlock E 16 p)
    (hpk : Packable p) (hu : p + 16 ≤ A.top) :
    ∃ evs₁ s₁ evs₂ t, IRun E G s₀ evs₁ s₁ ∧ IRun E G s₁ evs₂ t ∧
      IsRefAt s₁.view.heap p ∧ p ∈ CallEvent.refs evs₂ ∧ ¬ Xc p ∧
      ¬ (∀ x ∈ CallEvent.refs evs₂, Xc x) ∧
      HeapFrameCut Xc P₀ [] V₀ rd₀ s₁.view s₁.bytes ∧
      HeapFrameCut Xc P₀ [] V₀ rd₀ t.view t.bytes := by
  have hok := hfresh.2.2.1
  have hap := hfresh.2.2.2
  have hpns : ¬ IsScalar p := fun h => by
    simp only [IsScalar] at h; have := hok.2.1; omega
  have hpA : p < addrSpace := by unfold Packable at hpk; unfold addrSpace; omega
  -- The first callee, nested.
  have h₁ := ((allocRef_callPost E P V₀ rd₀ hfresh hpk hu).sCallPost).sCallPostX
  obtain ⟨hr₁, hq₁⟩ := SCallPostX.nest (s := s₀) (fun _ h => h)
    (fun q => by rw [argRefs_box]; exact Nat.zero_le _) h₁
  -- The second, from the state the first returns.
  have hV₁ : ((Va V₀ p).publish p gS).heap p = some gS := by simp [AllocView.publish]
  have h₂ := swapRef_post E P (rd := writeBytes rd₀ p gS.encode) hV₁ hok hpns hpA
  obtain ⟨hr₂, hq₂⟩ := SCallPostX.nest
    (s := ⟨(Va V₀ p).publish p gS, writeBytes rd₀ p gS.encode,
      fun q => s₀.held q - argRefs [box 0] q + resultRefs p q, s₀.raw, s₀.resv⟩)
    (fun _ h => h) (fun q => by
      show argRefs [p] q ≤ 0 - argRefs [box 0] q + resultRefs p q
      rw [Nat.zero_sub, Nat.zero_add, argRefs_singleton]; exact Nat.le_refl _) h₂
  have hprot : ∀ H, (∀ c, P₀ c → ¬ Xc c → SameShape V₀.heap H c) →
      ∀ c, P₀ c → GlobalProtected ext [] H c := fun H hsh c hc =>
    GlobalProtectedCut.protected_of_shape (ext₀ := ext) (L₀ := []) (fun _ h => h) (fun _ _ => rfl)
      (fun c hc hn => hsh c hc hn) hc
  -- The slice through the first run.
  have hf₁ := (hr₁.globalFrame_cutFrom (R := G) (ext := ext) (L := []) (D := []) (resv := [])
    (fun _ h => h) (fun _ h => h) hprot (fun _ _ h => h) hq₁
    (ledgerOK_nil _ _ (by simp [NoMark, allocRefObs, CallObs.toI, CallEvent.lift]))
    callGlobal₀
    (UntrackedResets.nil _) readsLaid₀ (HeapFrameCut.refl _ _ _ _ _)).1
  obtain ⟨R₂, K₂, -, hC₁, hU₁⟩ := hr₁.callGlobalX (ext := ext) (L := []) (D := []) hq₁
    (ledgerOK_nil _ _ (by simp [NoMark, allocRefObs, CallObs.toI, CallEvent.lift]))
    callGlobal₀ (UntrackedResets.nil _)
  have hl₁ := hr₁.readsLaidX (R := G) (ext := ext) (L := []) (D := []) (resv := []) (fun _ h => h)
    hq₁
    (ledgerOK_nil _ _ (by simp [NoMark, allocRefObs, CallObs.toI, CallEvent.lift]))
    callGlobal₀ (UntrackedResets.nil _) readsLaid₀
  -- Then through the second, from the frame the first leaves.
  have hf₂ := (hr₂.globalFrame_cutFrom (R := G) (ext := ext) (L := []) (D := []) (resv := [])
    (fun _ h => h) (fun _ h => h) hprot (fun _ _ h => h) hq₂
    (ledgerOK_nil _ _ (by simp [NoMark, CallEvent.lift]))
    hC₁ hU₁ hl₁
    hf₁).1
  refine ⟨_, _, _, _, hr₁, hr₂, ⟨gS.1, 16, 1, hV₁⟩, ?_, not_ref_p hap,
    fun h => not_ref_p hap (h p ?_), hf₁, hf₂⟩ <;> simp [CallEvent.refs, CallEvent.lift]

end CutFrom

/-! ## `PutFullST` with a ref taken out (tests 4 and 5)

`RefST.lean`'s `PutFullST` run, with the object in `g`'s slot a ref
`x₂` (count 1, its own slot null) in place of a box: `Ref.take g`
takes `x₂` out, the call's drop frees it, and `Ref.put g v` stores `v`. -/

namespace PutRefST

open LeanObjectModelTests.RelySteps (box)
open LeanObjectModelTests.MarkEvent.SwapLift (mine₀ G)
open TakePutST (gN)
open PutFullST (gW refs_v)

/-- `x₂`, a ref, single-threaded at count 1, its slot null. -/
def xR : Obj := (⟨1, 16, 0, Layout.tagRef⟩, .sealed .ref 16 [0])

/-- `x₂` at `0x40` (count 1, held only by `g`'s slot), `v` at `0x80`, `g`
at `0x100`. -/
def lW : List (Nat × Obj) := [(0x40, xR), (0x80, box (-1)), (0x100, gW)]

def lK : List (Nat × Obj) := [(0x40, xR), (0x80, box (-1)), (0x100, gN)]

/-- After the put: `x₂`'s bytes stale (its block freed), `g` holding `v`. -/
def lP : List (Nat × Obj) := [(0x40, xR), (0x80, box (-1)), (0x100, (gN.1, .sealed .ref 16 [0x80]))]

def VW : AllocView := ⟨.ofList lW, [], [(0x40, 16), (0x80, 16), (0x100, 16)]⟩

/-- The call holds `v`; `g` is a global. -/
def sW : CallState := ⟨VW, readerOf lW, mine₀, [], []⟩

/-- After `Ref.take g`: the slot null, the call holding `x₂`. -/
def t₁ : CallState :=
  ⟨{ VW with heap := VW.heap.set 0x100 gN }, readerOf lK,
    fun q => mine₀ q + gW.2.refs.count q - (ObjBody.sealed .ref 16 [0]).refs.count q, [], []⟩

/-- `x₂` freed. -/
def V₂ : AllocView :=
  { t₁.view with heap := t₁.view.heap.erase 0x40, blocks := t₁.view.blocks.filter fun b => b.1 ∉ [0x40] }

/-- After the call's drop of `x₂`. -/
def t₂ : CallState := ⟨V₂, t₁.bytes, fun q => t₁.held q - if q = 0x40 then 1 else 0, [], []⟩

/-- After `Ref.put g v` into the null slot. -/
def t₃ : CallState :=
  ⟨{ V₂ with heap := V₂.heap.set 0x100 (gN.1, .sealed .ref 16 [0x80]) }, readerOf lP,
    fun q => t₂.held q + gN.2.refs.count q - (ObjBody.sealed .ref 16 [0x80]).refs.count q, [], []⟩

theorem H₁_some {c : Nat} {o : Obj} (h : t₁.view.heap c = some o) :
    (c = 0x40 ∧ o = xR) ∨ (c = 0x80 ∧ o = box (-1)) ∨ (c = 0x100 ∧ o = gN) := by
  simp only [t₁, LeanHeap.set] at h
  split at h
  · next he => cases h; exact .inr (.inr ⟨he, rfl⟩)
  · next hne =>
    simp only [VW, lW, LeanHeap.ofList, List.lookup] at h
    split at h
    · next he => cases h; exact .inl ⟨by simpa using he, rfl⟩
    · split at h
      · next he => cases h; exact .inr (.inl ⟨by simpa using he, rfl⟩)
      · split at h
        · next he => exact absurd (by simpa using he) hne
        · cases h

theorem writesK : WritesOnly (readerOf lW) (readerOf lK) 0x100 gW.extent := fun x hx => by
  have e1 : gW.encode.length = 16 := by decide
  have e2 : gN.encode.length = 16 := by decide
  have e3 : gW.extent = 16 := rfl
  show readerOf lK x = readerOf lW x
  rcases hx with hx | hx
  · have h : ¬ 256 ≤ x := by omega
    simp [readerOf, lW, lK, List.find?, h]
  · have h1 : ¬ x < 256 + gW.encode.length := by omega
    have h2 : ¬ x < 256 + gN.encode.length := by omega
    simp [readerOf, lW, lK, List.find?, h1, h2]

theorem writesP : WritesOnly (readerOf lK) (readerOf lP) 0x100 gN.extent := fun x hx => by
  have e1 : gN.encode.length = 16 := by decide
  have e2 : (Obj.encode (gN.1, .sealed .ref 16 [0x80])).length = 16 := by decide
  have e3 : gN.extent = 16 := rfl
  show readerOf lP x = readerOf lK x
  rcases hx with hx | hx
  · have h : ¬ 256 ≤ x := by omega
    simp [readerOf, lK, lP, List.find?, h]
  · have h1 : ¬ x < 256 + gN.encode.length := by omega
    have h2 : ¬ x < 256 + (Obj.encode (gN.1, .sealed .ref 16 [0x80])).length := by omega
    simp [readerOf, lK, lP, List.find?, h1, h2]

/-- The take of `x₂`, on the single-threaded path: the call gains `g`'s
reference to `x₂`. -/
theorem effK : RefSwapEffect A G .take sW 0x100 t₁ :=
  ⟨gW, 16, 0x40, 0, readerOf lK, .root (.inr rfl), rfl, rfl, ⟨by decide, rfl⟩, .inr (by decide),
    fun q => by simp [show ObjBody.refs (.sealed .ref 16 [0]) = [] by decide],
    writesK, by decide, rfl⟩

/-- `x₂`'s deletion at count 1: nothing else changes (`x₂`'s slot is null,
and nothing else refers to it). -/
theorem delw : Deletion t₁.view.heap 0x40 [0x40] (t₁.view.heap.erase 0x40) where
  nodup := by decide
  head := rfl
  lifo := ⟨1, by decide⟩
  order := by
    intro i hi
    simp only [List.length_singleton, Nat.lt_one_iff] at hi; subst hi
    exact ⟨xR, rfl, by decide +revert⟩
  freed c hc := by simp at hc; subst hc; rfl
  survivors c o hc hcF := by
    rcases H₁_some hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd (List.mem_singleton_self _) hcF
    · exact ⟨-1, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
  absent c hc := by
    show (if c = 0x40 then none else t₁.view.heap c) = none
    split
    · rfl
    · exact hc

/-- The call's drop of `x₂` frees it (`lean_dec_ref` at count 1). -/
theorem decw : DecRef 0x40 t₁.view t₁.bytes (.ok (V₂, t₁.bytes)) :=
  ⟨xR, rfl, by
    rw [show decRef (xR).1.rc = none by decide]
    refine ⟨[0x40], _, delw, rfl, fun x _ _ _ => rfl, fun c o o' hc hc' hne => ?_⟩
    have hc'' : t₁.view.heap c = some o' := by
      have : c ≠ 0x40 := by rintro rfl; cases hc'
      simpa [LeanHeap.erase, this] using hc'
    rw [hc] at hc''; cases hc''; exact absurd rfl hne⟩

theorem taskFree : TaskFree t₁.view.heap 0x40 := fun _ _ o ho _ => by
  rcases H₁_some ho with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> intro _ _ e <;> cases e

/-- The put of `v` into the null slot, on the single-threaded path. -/
theorem effP : RefSwapEffect A G .put t₂ 0x100 t₃ :=
  ⟨gN, 16, 0, 0x80, readerOf lP, .root (.inr rfl), rfl, rfl, ⟨rfl, by decide⟩, .inr (by decide),
    fun q => by
      rw [refs_v]
      by_cases h : q = 0x80
      · subst h; decide
      · rw [List.count_eq_zero.mpr (by simpa using h)]; exact Nat.zero_le _,
    writesP, by decide, rfl⟩

/-- **The projection is a run of the contract** (`IRun`): the take, the
call's freeing drop (`CallStep.drop`), the put. -/
theorem run {E : RuntimeEnv A} :
    IRun E G sW [.refSwap .take 0x100 t₁, .own t₂, .refSwap .put 0x100 t₃] t₃ :=
  .refSwap effK (.own (.drop (by decide) taskFree decw) (.refSwap effP (.nil _)))

/-- **It is a sequential execution with its exchanges** (`CallEvent.SeqX`). -/
theorem seqX : CallEvent.SeqX sW [.refSwap .take 0x100 t₁, .own t₂, .refSwap .put 0x100 t₃] := trivial

/-- **Its end is the full-slot put's**: `x₂` freed (its object and its
block), `g` holding `v`, and the call holding nothing. -/
theorem end_eq : t₃.view.heap 0x40 = none ∧ (0x40, 16) ∉ t₃.view.blocks ∧
    t₃.view.heap 0x100 = some (gW.1, .sealed .ref 16 [0x80]) ∧ ∀ q, t₃.held q = 0 := by
  refine ⟨rfl, by decide, rfl, fun q => ?_⟩
  show mine₀ q + gW.2.refs.count q - (ObjBody.sealed .ref 16 [0]).refs.count q -
      (if q = 0x40 then 1 else 0) + gN.2.refs.count q - (ObjBody.sealed .ref 16 [0x80]).refs.count q = 0
  rw [refs_v, show gW.2.refs = [0x40] by decide, show gN.2.refs = [] by decide,
    show ObjBody.refs (.sealed .ref 16 [0]) = [] by decide]
  unfold mine₀
  by_cases h1 : q = 0x40
  · subst h1; decide
  · by_cases h2 : q = 0x80
    · subst h2; decide
    · simp [h1, h2, Ne.symm h1, Ne.symm h2]

theorem VW_heap {c : Nat} {o : Obj} (h : VW.heap c = some o) :
    (c = 0x40 ∧ o = xR) ∨ (c = 0x80 ∧ o = box (-1)) ∨ (c = 0x100 ∧ o = gW) := by
  simp only [VW, lW, LeanHeap.ofList, List.lookup] at h
  split at h
  · next he => cases h; exact .inl ⟨by simpa using he, rfl⟩
  · split at h
    · next he => cases h; exact .inr (.inl ⟨by simpa using he, rfl⟩)
    · split at h
      · next he => cases h; exact .inr (.inr ⟨by simpa using he, rfl⟩)
      · cases h

theorem wfW : VW.WF A (readerOf lW) := by
  have hok : HeapListOK A lW := by decide
  refine ⟨encodes_readerOf (by decide) hok, List.nodup_nil, (fun _ h => nomatch h), by decide,
    fun b hb => ?_, hok.readerOf_within⟩
  simp only [VW, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl <;>
  · refine ⟨⟨_, rfl, by decide⟩, fun c oc hc hne => ?_, (fun _ h => nomatch h), by decide⟩
    rcases VW_heap hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    first | exact absurd rfl hne | decide

end PutRefST

/-! ## Scoping: what only an exchanged slot reaches may be freed (test 4)

`PutRefST`'s run, from a state meeting the call's invariant: `Ref.take`
of `g` (the caller's, at `0x100`) takes out the ref `x₂` (`0x40`, count
1, held only by `g`'s slot), the call drops and frees `x₂`, and
`Ref.put` stores `v`. `x₂` was the caller's at entry (`Protected`,
through `g`'s slot) but is not reached without passing the cut `{g}`
(`ProtectedCut`), so the cut frame, which holds, says nothing of it. -/

namespace Scoping

open LeanObjectModelTests.MarkEvent.SwapLift (mine₀ G)
open PutRefST
open PutFullST (gW)

/-- The caller's frame: `g`'s variable. -/
def F : CallFrame := ⟨heldOf [(0x100, 1)], []⟩

abbrev X : Nat → Prop := (· = 0x100)

theorem argRefs_eq : argRefs [0x80] = mine₀ := funext fun q => by
  unfold argRefs mine₀
  by_cases h : q = 0x80
  · subst h; decide
  · have : ([0x80] : List Nat).count q = 0 := List.count_eq_zero.mpr (by simpa using h)
    simp [h, this]

theorem entry_eq : CallState.entry [0x80] VW (readerOf lW) = sW := by
  simp [CallState.entry, sW, argRefs_eq]

theorem storage : DropStorage VW (fun q => 0 < argRefs [0x80] q ∨ G q) := fun c _ o ho _ => by
  rcases VW_heap ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  exact ⟨⟨16, by decide⟩, by unfold Packable; decide⟩

/-- **The call's invariant at its entry** (`CallInv`). -/
theorem inv : CallInv A F G sW :=
  entry_eq ▸ entryOK_of wfW
    (RCChecks.rcSoundMT_of_B (RCChecks.support_ofList (l := lW) (by decide)) (by decide))
    (fun a ha _ => by simp at ha; subst ha; rfl)
    (fun q hq => by
      by_cases h2 : q = 0x100
      · subst h2; rfl
      · simp [F, heldOf, List.lookup, beq_false_of_ne h2] at hq)
    (fun g hg => by subst hg; decide) (fun _ h => nomatch h) storage

/-- `x₂` is the caller's at entry, through `g`'s slot. -/
theorem protected_w : Protected F VW.heap 0x40 :=
  .edge (.root (by decide)) (rfl : VW.heap 0x100 = some gW) (by decide)

/-- `x₂` is not reached without passing `g`: no root, and the only edge
to it is `g`'s. -/
theorem not_cut_w : ¬ ProtectedCut X F VW.heap 0x40 := fun h => by
  cases h with
  | root h => exact absurd h (by decide)
  | edge _ hn ho hm =>
    rcases VW_heap ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd hm (by decide)
    · exact absurd hm (by decide)
    · exact hn rfl

/-- **Scoping** (test 4): the ref `x₂`, the caller's at entry but outside
the cut part, is freed by the run (its object and its block), and the
cut frame holds over it (`IRun.seqSummary_cut`). -/
theorem scoping {E : RuntimeEnv A} :
    VW.heap 0x40 = some xR ∧ Protected F VW.heap 0x40 ∧ ¬ ProtectedCut X F VW.heap 0x40 ∧
      t₃.view.heap 0x40 = none ∧ (0x40, 16) ∉ t₃.view.blocks ∧ StepFrameCut X F sW t₃ :=
  ⟨rfl, protected_w, not_cut_w, end_eq.1, end_eq.2.1,
    (IRun.seqSummary_cut (E := E) inv run seqX fun x hx => by
      simpa [CallEvent.refs] using hx).2.1⟩

end Scoping

/-! ## The companion: the same object kept by a root (test 5)

As in the scoping test, `Ref.take` of the caller's `g` takes out the ref
`x₂`, the call drops it and `Ref.put` stores `v`; but here the caller
also holds `x₂` (count 2). `x₂` is then in the cut part (a root), the
call's drop does not free it, and the cut frame keeps its shape. -/

namespace Companion

open LeanObjectModelTests.RelySteps (box)

/-- The ref `x₂` (its slot null) at count 2. -/
def xR₂ : Obj := (⟨2, 16, 0, Layout.tagRef⟩, .sealed .ref 16 [0])
open LeanObjectModelTests.MarkEvent.SwapLift (mine₀ G)
open PutFullST (gW refs_v)
open Scoping (X argRefs_eq)

/-- The caller's frame: `g`'s variable and a reference to `x₂`. -/
def F : CallFrame := ⟨heldOf [(0x40, 1), (0x100, 1)], []⟩

/-- `x₂` at count 2 (`g`'s slot and the caller's frame), `v`, `g`. -/
def lW : List (Nat × Obj) := [(0x40, xR₂), (0x80, box (-1)), (0x100, gW)]

def VW : AllocView := ⟨.ofList lW, [], [(0x40, 16), (0x80, 16), (0x100, 16)]⟩

def sW : CallState := ⟨VW, readerOf lW, mine₀, [], []⟩

/-- `g`'s slot emptied. -/
def gE : Obj := (gW.1, .sealed .ref 16 [0])

/-- `g` holding `v`. -/
def gV : Obj := (gW.1, .sealed .ref 16 [0x80])

/-- After `Ref.take g`: the call holding `x₂`. -/
def t₁ : CallState :=
  ⟨{ VW with heap := VW.heap.set 0x100 gE }, writeBytes (readerOf lW) 0x100 gE.encode,
    fun q => mine₀ q + gW.2.refs.count q - (ObjBody.sealed .ref 16 [0]).refs.count q, [], []⟩

/-- After the call's drop of `x₂`, to count 1. -/
def t₂ : CallState :=
  ⟨{ t₁.view with heap := t₁.view.heap.setRc 0x40 1 }, writeBytes t₁.bytes 0x40 (rcBytes 1),
    fun q => t₁.held q - if q = 0x40 then 1 else 0, [], []⟩

/-- After `Ref.put g v`. -/
def t₃ : CallState :=
  ⟨{ t₂.view with heap := t₂.view.heap.set 0x100 gV }, writeBytes t₂.bytes 0x100 gV.encode,
    fun q => t₂.held q + gE.2.refs.count q - (ObjBody.sealed .ref 16 [0x80]).refs.count q, [], []⟩

theorem VW_heap {c : Nat} {o : Obj} (h : VW.heap c = some o) :
    (c = 0x40 ∧ o = xR₂) ∨ (c = 0x80 ∧ o = box (-1)) ∨ (c = 0x100 ∧ o = gW) := by
  simp only [VW, lW, LeanHeap.ofList, List.lookup] at h
  split at h
  · next he => cases h; exact .inl ⟨by simpa using he, rfl⟩
  · split at h
    · next he => cases h; exact .inr (.inl ⟨by simpa using he, rfl⟩)
    · split at h
      · next he => cases h; exact .inr (.inr ⟨by simpa using he, rfl⟩)
      · cases h

theorem H₁_some {c : Nat} {o : Obj} (h : t₁.view.heap c = some o) :
    (c = 0x40 ∧ o = xR₂) ∨ (c = 0x80 ∧ o = box (-1)) ∨ (c = 0x100 ∧ o = gE) := by
  simp only [t₁, LeanHeap.set] at h
  split at h
  · next he => cases h; exact .inr (.inr ⟨he, rfl⟩)
  · next hne =>
    rcases VW_heap h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, -⟩
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr (.inl ⟨rfl, rfl⟩)
    · exact absurd rfl hne

theorem wfW : VW.WF A (readerOf lW) := by
  have hok : HeapListOK A lW := by decide
  refine ⟨encodes_readerOf (by decide) hok, List.nodup_nil, (fun _ h => nomatch h), by decide,
    fun b hb => ?_, hok.readerOf_within⟩
  simp only [VW, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl <;>
  · refine ⟨⟨_, rfl, by decide⟩, fun c oc hc hne => ?_, (fun _ h => nomatch h), by decide⟩
    rcases VW_heap hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    first | exact absurd rfl hne | decide

theorem entry_eq : CallState.entry [0x80] VW (readerOf lW) = sW := by
  simp [CallState.entry, sW, argRefs_eq]

theorem storage : DropStorage VW (fun q => 0 < argRefs [0x80] q ∨ G q) := fun c _ o ho _ => by
  rcases VW_heap ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  exact ⟨⟨16, by decide⟩, by unfold Packable; decide⟩

/-- **The call's invariant at its entry** (`CallInv`). -/
theorem inv : CallInv A F G sW :=
  entry_eq ▸ entryOK_of wfW
    (RCChecks.rcSoundMT_of_B (RCChecks.support_ofList (l := lW) (by decide)) (by decide))
    (fun a ha _ => by simp at ha; subst ha; rfl)
    (fun q hq => by
      by_cases h1 : q = 0x40
      · subst h1; rfl
      · by_cases h2 : q = 0x100
        · subst h2; rfl
        · simp [F, heldOf, List.lookup, beq_false_of_ne h1, beq_false_of_ne h2] at hq)
    (fun g hg => by subst hg; decide) (fun _ h => nomatch h) storage

theorem effK : RefSwapEffect A G .take sW 0x100 t₁ :=
  ⟨gW, 16, 0x40, 0, writeBytes (readerOf lW) 0x100 gE.encode, .root (.inr rfl), rfl, rfl,
    ⟨by decide, rfl⟩, .inr (by decide),
    fun q => by simp [show ObjBody.refs (.sealed .ref 16 [0]) = [] by decide],
    by have := writeBytes_writesOnly (readerOf lW) 0x100 gE.encode
       rwa [show gE.encode.length = gW.extent by decide] at this,
    ObjAt.of_encode (o := gE) (by decide) (by decide) (by decide) (writeBytes_bytesAt _ _ _), rfl⟩

theorem taskFree : TaskFree t₁.view.heap 0x40 := fun _ _ o ho _ => by
  rcases H₁_some ho with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> intro _ _ e <;> cases e

/-- The call's drop of `x₂`, from 2 to 1. -/
theorem decw : DecRef 0x40 t₁.view t₁.bytes (.ok (t₂.view, t₂.bytes)) :=
  ⟨xR₂, rfl, by
    rw [show decRef (xR₂).1.rc = some 1 by decide]
    exact (iteF (by decide)).mpr ⟨xR₂, rfl, rfl, fun x hx =>
      writeBytes_writesOnly t₁.bytes 0x40 (rcBytes 1) x (by simpa [rcBytes] using hx),
      writeBytes_bytesAt _ _ _⟩⟩

theorem effP : RefSwapEffect A G .put t₂ 0x100 t₃ :=
  ⟨gE, 16, 0, 0x80, writeBytes t₂.bytes 0x100 gV.encode, .root (.inr rfl),
    by simp [t₂, t₁, LeanHeap.setRc, LeanHeap.set], rfl, ⟨rfl, by decide⟩, .inr (by decide),
    fun q => by
      rw [refs_v]
      by_cases h : q = 0x80
      · subst h; decide
      · rw [List.count_eq_zero.mpr (by simpa using h)]; exact Nat.zero_le _,
    by have := writeBytes_writesOnly t₂.bytes 0x100 gV.encode
       rwa [show gV.encode.length = gE.extent by decide] at this,
    ObjAt.of_encode (o := gV) (by decide) (by decide) (by decide) (writeBytes_bytesAt _ _ _), rfl⟩

theorem run {E : RuntimeEnv A} :
    IRun E G sW [.refSwap .take 0x100 t₁, .own t₂, .refSwap .put 0x100 t₃] t₃ :=
  .refSwap effK (.own (.drop (by decide) taskFree decw) (.refSwap effP (.nil _)))

/-- **The companion** (test 5): the ref `x₂` is in the cut part (the
caller's root), survives the run, and the cut frame keeps its shape. -/
theorem companion {E : RuntimeEnv A} :
    VW.heap 0x40 = some xR₂ ∧ ProtectedCut X F VW.heap 0x40 ∧ (t₃.view.heap 0x40).isSome ∧
      SameShape VW.heap t₃.view.heap 0x40 := by
  have hf := (IRun.seqSummary_cut (E := E) inv run trivial fun x hx => by
    simpa [CallEvent.refs] using hx).2.1
  have hc : ProtectedCut X F VW.heap 0x40 := .root (by decide)
  exact ⟨rfl, hc, by simp [t₃, t₂, t₁, LeanHeap.setRc, LeanHeap.set, VW, lW, LeanHeap.ofList],
    hf.shape 0x40 hc (by decide)⟩

end Companion

/-! ## Avoiding the exchanged refs is not enough over the global invariant

`SCallPostX.keeps_repr_global_cut` asks the footprint to be in the
caller's owning cut part (`GlobalProtectedCut`), not only off the
exchanged refs: the footprint follows the heap's edges, the cut part
only owning ones. Here `PutFullST`'s heap, with `g` at `0x100` held
outside the call and its edge to the box `w` at `0x40` `stale` (its
reference passed to the call): the call drops `w`, which frees it, and
exchanges nothing. `g`'s footprint, which holds `w`, meets no exchanged
ref, every other premise holds, and the representation reading `w`
through `g`'s slot is lost. -/

namespace StaleFoot

open LeanObjectModelTests.MarkEvent.SwapLift (G)
open PutFullST (wB gW lW VW VW_heap wfW)

/-- A ref whose slot holds the object at `a`. -/
structure SlotObj where
  a : Nat

/-- `w` is a ref whose slot holds `x.a`, an object: the instance reads
`w`'s body and the object its slot points to, both in its footprint. -/
instance : LeanRepr SlotObj where
  repr _ _ _ := False
  boxed H x w := ¬ IsScalar w ∧
    (∃ hd size, H w = some (hd, .sealed .ref size [x.a]) ∧ x.a ∈ (ObjBody.sealed .ref size [x.a]).refs) ∧
    (H x.a).isSome

instance : LeanRepr.Local SlotObj where
  frame {H H' x w} hfp hx := by
    obtain ⟨hns, ⟨hd, size, hw, hm⟩, ha⟩ := hx
    have hfw : Footprint H w w := Reachable.root ⟨rfl, hns⟩
    obtain ⟨hd', hw', -, -⟩ := (hfp w hfw).some hw
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp ha
    obtain ⟨hd'', ho', -, -⟩ := (hfp x.a (Reachable.edge hfw hw hm)).some
      (show H x.a = some (o.1, o.2) from ho)
    exact ⟨hns, ⟨hd', size, hw', hm⟩, by rw [ho']; rfl⟩

/-- The references outside the call: `v` and `g`. -/
def sExt : Nat → Nat := heldOf [(0x80, 1), (0x100, 1)]

/-- `g`'s edge to `w` is `stale`: its reference is the call's. -/
def sL : List InFlight := [.stale 0x100 0x40]

abbrev s₀ : CallState := CallState.entry [0x40] VW (readerOf lW)

/-- After the drop of `w`: freed, its block with it. -/
def uV : AllocView :=
  { VW with heap := VW.heap.erase 0x40, blocks := VW.blocks.filter fun b => b.1 ∉ [0x40] }

def u : CallState := ⟨uV, readerOf lW, fun q => argRefs [0x40] q - if q = 0x40 then 1 else 0, [], []⟩

abbrev io : ICallObs := ⟨[.own u], none⟩

theorem held_pos {a : Nat} (h : 0 < s₀.held a) : a = 0x40 := by
  have h : 0 < argRefs [0x40] a := h
  by_cases hs : IsScalar a
  · simp [argRefs, hs] at h
  · simp only [argRefs, hs, ite_false] at h
    simpa using List.count_pos_iff.mp h

/-- What `w` reaches is `w`: it has no field. -/
theorem reach_w {c : Nat} (h : Reachable VW.heap (· = 0x40) c) : c = 0x40 := by
  induction h with
  | root h => exact h
  | edge _ ho hm ih =>
    subst ih
    rcases VW_heap ho with ⟨-, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · rw [show wB.2.refs = [] by decide] at hm; cases hm
    · exact absurd h (by decide)
    · exact absurd h (by decide)

/-- `w`'s deletion at count 1: `g` keeps its (now dangling) edge. -/
theorem delw : Deletion VW.heap 0x40 [0x40] (VW.heap.erase 0x40) where
  nodup := by decide
  head := rfl
  lifo := ⟨1, by decide⟩
  order := by
    intro i hi
    simp only [List.length_singleton, Nat.lt_one_iff] at hi; subst hi
    exact ⟨wB, rfl, by decide +revert⟩
  freed c hc := by simp at hc; subst hc; rfl
  survivors c o hc hcF := by
    rcases VW_heap hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd (List.mem_singleton_self _) hcF
    · exact ⟨-1, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
  absent c hc := by
    show (if c = 0x40 then none else VW.heap c) = none
    split
    · rfl
    · exact hc

theorem decw : DecRef 0x40 VW (readerOf lW) (.ok (uV, readerOf lW)) :=
  ⟨wB, rfl, by
    rw [show decRef (wB).1.rc = none by decide]
    refine ⟨[0x40], _, delw, rfl, fun x _ _ _ => rfl, fun c o o' hc hc' hne => ?_⟩
    have hc'' : VW.heap c = some o' := by
      have : c ≠ 0x40 := by rintro rfl; cases hc'
      simpa [LeanHeap.erase, this] using hc'
    rw [hc] at hc''; cases hc''; exact absurd rfl hne⟩

theorem taskFree : TaskFree VW.heap 0x40 := fun _ _ o ho _ => by
  rcases VW_heap ho with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> intro _ _ e <;> cases e

theorem run {E : RuntimeEnv A} : IRun E G s₀ io.events u :=
  .own (.drop (by decide) taskFree decw) (.nil _)

theorem u_held : u.held = resultRefs (box 0) := funext fun q => by
  show argRefs [0x40] q - (if q = 0x40 then 1 else 0) = resultRefs (box 0) q
  have h0 : resultRefs (box 0) q = 0 := by simp [resultRefs, box_isScalar 0]
  rw [h0]
  by_cases h : q = 0x40
  · subst h; decide
  · by_cases hs : IsScalar q
    · simp [argRefs, hs]
    · simp [argRefs, hs, h, Ne.symm h]

/-- **The execution meets the contract with exchanges** (`SCallPostX`),
with none. -/
theorem post (E : RuntimeEnv A) (P : CallPolicy) :
    SCallPostX E G P [0x40] VW (readerOf lW) io (.ok (box 0, u.view, u.bytes)) :=
  ⟨⟨by decide, rfl, u, run, rfl, rfl, u_held, rfl, rfl⟩, ⟨trivial, fun _ h => nomatch h⟩⟩

/-- **The drop meets its ledger conditions** (`EventLedgerOK`): what it
frees is `w`, about which the ledger has only the `stale` edge, from `g`,
which it does not exhaust. -/
theorem ledgerOK : EventLedgerOK G sL [] s₀ io.events := by
  refine ⟨⟨fun _ _ _ _ _ => List.not_mem_nil, fun a ha _ _ => ?_, fun a o ha _ _ _ => ?_⟩, trivial⟩
  · obtain rfl := held_pos ha
    intro x hx c hE
    simp only [sL, List.mem_singleton] at hx; subst hx
    refine ⟨fun _ => rfl, ?_⟩
    rw [reach_w hE.reachable]; decide
  · obtain rfl := held_pos ha
    refine ⟨fun x hx _ => ?_, fun x hx => ?_⟩ <;>
    · simp only [sL, List.mem_singleton] at hx; subst hx; decide

theorem callGlobal : CallGlobal sExt sL [] s₀ [] where
  inv := by
    have hh : (fun q => sExt q + s₀.held q) = heldOf [(0x40, 1), (0x80, 1), (0x100, 1)] :=
      funext fun q => by
        show sExt q + argRefs [0x40] q = _
        by_cases h1 : q = 0x40
        · subst h1; decide
        · by_cases h2 : q = 0x80
          · subst h2; decide
          · by_cases h3 : q = 0x100
            · subst h3; decide
            · by_cases hs : IsScalar q
              · simp [sExt, heldOf, List.lookup, argRefs, hs, beq_false_of_ne h1,
                  beq_false_of_ne h2, beq_false_of_ne h3]
              · simp [sExt, heldOf, List.lookup, argRefs, hs, beq_false_of_ne h1,
                  beq_false_of_ne h2, beq_false_of_ne h3, Ne.symm h1]
    rw [hh]
    exact ⟨globalCount_of_check (l := lW) (by decide), fun _ h => nomatch h⟩
  skips := UntrackedSkips.nil _
  objs c o ho := by
    rcases VW_heap ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    exact ⟨by unfold RcRange; decide, by decide⟩
  raw_pending _ h := nomatch h
  raw_pos _ h := nomatch h
  raw_free _ h := nomatch h
  raw_nodup := List.nodup_nil
  resv_pending _ h := nomatch h
  resv_nodup := List.nodup_nil
  resv_raw _ h := nomatch h

theorem storage : DropStorage VW (fun q => 0 < argRefs [0x40] q ∨ G q) := fun c _ o ho _ => by
  rcases VW_heap ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  exact ⟨⟨16, by decide⟩, by unfold Packable; decide⟩

theorem readsLaid : s₀.ReadsLaid A G [] :=
  CallState.ReadsLaid.of_laid wfW.laid storage (fun _ h => nomatch h) (fun _ h => nomatch h)

/-- `w` is not in the owning cut part: no root holds it, and `g`'s one
edge to it is `stale`. -/
theorem not_cut_w : ¬ GlobalProtectedCut (· ∈ CallEvent.refs io.events) sExt sL VW.heap 0x40 :=
  fun h => by
    cases h with
    | root h => exact absurd h (by decide)
    | edge _ _ ho hlt _ =>
      rcases VW_heap ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact absurd hlt (by decide)

/-- **`SCallPostX.keeps_repr_global_cut`'s owning coverage is needed**:
every other premise holds, `g`'s footprint meets no exchanged ref (there
is none) but holds `w`, outside the owning cut part, and the
representation of `g` is lost. -/
theorem keeps_repr_needs_owning (E : RuntimeEnv A) (P : CallPolicy) :
    EventLedgerOK G sL [] s₀ io.events ∧ CallGlobal sExt sL [] s₀ [] ∧ s₀.ReadsLaid A G [] ∧
      SCallPostX E G P [0x40] VW (readerOf lW) io (.ok (box 0, u.view, u.bytes)) ∧
      LeanRepr.boxed VW.heap (⟨0x40⟩ : SlotObj) 0x100 ∧
      (∀ a, Footprint VW.heap 0x100 a → a ∉ CallEvent.refs io.events) ∧
      Footprint VW.heap 0x100 0x40 ∧
      ¬ GlobalProtectedCut (· ∈ CallEvent.refs io.events) sExt sL VW.heap 0x40 ∧
      ¬ LeanRepr.boxed u.view.heap (⟨0x40⟩ : SlotObj) 0x100 := by
  refine ⟨ledgerOK, callGlobal, readsLaid, post E P, ⟨by decide, ⟨gW.1, 16, rfl, by decide⟩, rfl⟩,
    fun a _ h => by simp [CallEvent.refs] at h,
    .edge (Reachable.root ⟨rfl, by decide⟩) (o := gW) rfl (by decide), not_cut_w, ?_⟩
  rintro ⟨-, -, h⟩
  have : u.view.heap 0x40 = none := by simp [u, uV, LeanHeap.erase]
  rw [this] at h; cases h

end StaleFoot

/-! ## The device's sufficient conditions (test 9)

An exchange out of a slot holding no reference keeps every kept object
kept (`RefSwapEffect.keepsKept_of_nil`), at any ledger: here
`TakePutST`'s put into the slot its take emptied, and a target the
premise is about that is kept. -/

namespace Devices

open LeanObjectModelTests.MarkEvent.SwapLift (G)
open LeanObjectModelTests.MarkEvent.SwapLiftST (gS)
open TakePutST

theorem put_empty (B : Nat → Nat) (L : List InFlight) :
    RefSwapKeepsKept B L [] tK .put 0x100 tP :=
  effP.keepsKept_of_nil fun o ho => by
    have : tK.view.heap 0x100 = some gN := by simp [tK, LeanHeap.set]
    rw [this] at ho; cases ho; decide

/-- The references outside the call: two to the box at `0x40`. -/
def Bk : Nat → Nat := heldOf [(0x40, 2)]

/-- One of them acquired, its increment pending. -/
def Lk : List InFlight := [.incPending 0x40]

/-- **The put keeps a kept target kept**, the premise met: the box at
`0x40`, at the multi-threaded count 1, is the two references outside the
call less the pending increment (`Bk`, `Lk`), so its balance is 1 and
it is kept at the put's start (a funded root); the device gives that it
is kept at its end. -/
theorem put_kept :
    tK.view.heap 0x40 = some (LeanObjectModelTests.RelySteps.box (-1)) ∧
      rawCount (LeanObjectModelTests.RelySteps.box (-1)).1.rc = some 1 ∧
      (Bk 0x40 : Int) + ledgerAt Lk 0x40 = 1 ∧
      Kept Bk Lk [] tK.view.heap 0x40 ∧ Kept Bk Lk [] tP.view.heap 0x40 := by
  have h40 : tK.view.heap 0x40 = some (LeanObjectModelTests.RelySteps.box (-1)) := rfl
  have hk : Kept Bk Lk [] tK.view.heap 0x40 := .root List.not_mem_nil (by decide)
  exact ⟨h40, by decide, by decide, hk,
    put_empty Bk Lk (.incPending 0x40) (List.mem_singleton_self _) rfl _ h40 (by decide) hk⟩

/-- **A scalar-for-scalar swap** (`CutFrom.swap_effect`, `1` out, `3`
in) keeps every kept object kept, at a ledger with a pending increment. -/
theorem swap_scalars (B : Nat → Nat) {V : AllocView} {rd : ByteReader} {p : Nat}
    (hp : V.heap p = some gS) (hok : ObjAddrOK A p 16) (hpns : ¬ IsScalar p) :
    RefSwapKeepsKept B [.incPending 0x40] [] (CallState.entry [p] V rd) .swap p
      (CutFrom.swapEnd V rd p) :=
  (CutFrom.swap_effect hp hok hpns).keepsKept_of_nil fun o ho => by
    have h' : (CallState.entry [p] V rd).view.heap p = some gS := hp
    rw [h'] at ho; cases ho; exact CutFrom.gS_refs

end Devices

end LeanObjectModelTests.RefSTApply
