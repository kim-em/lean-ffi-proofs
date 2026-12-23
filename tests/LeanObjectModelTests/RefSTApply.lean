/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.RefST

/-!
# Applying the ref-exchange contract (REFST-APPLY-1)

The cut frame (`ProtectedCut`, `GlobalProtectedCut`, `StepFrameCut`,
`HeapFrameCut`) and the exchange-admitting contracts (`SCallPostX`,
`CodeSpec.LegalX`) on `RefST.lean`'s fixtures:

- where the full frame fails at an exchanged ref, the cut frame holds,
  and the bytes it lets change are the exchanged ref's slot;
- a nested exchanging callee (`SCallPostX.nest`);
- the footprint premise of `SCallPostX.keeps_repr_cut` is needed;
- the fixed-entry cut induction (`IRun.globalFrame_cutFrom`) over a
  receiver the entry's cut set does not hold.
-/

namespace LeanObjectModelTests.RefSTApply

open LeanObjectModel LeanObjectModelTests.GlobalInv LeanObjectModelTests.Mark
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

end SeqCut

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

/-! ## The fixed-entry cut induction (test 3, the run-layer half)

The application's cut set is the entry view's refs (`IsRefAt`), fixed
through its calls. A later callee can exchange a ref that is not one of
them: here the entry view `V₀` has only `NeedGlobal`'s box `c` (at
`0x40`); the ref `x` (`0x100`) is allocated after it (the frame from
`V₀` to the run's start, `pre`), and `NeedGlobal`'s run exchanges `x`.
The `X ⊇ refs` form (`IRun.globalFrame_cut`) does not apply to the cut
`IsRefAt V₀.heap`, which misses `x`; the fixed-entry form
(`IRun.globalFrame_cutFrom`) carries the entry's slice through the run. -/

namespace CutFrom

open LeanObjectModelTests.RelySteps (box)
open NeedGlobal

def l₀ : List (Nat × Obj) := [(0x40, box (-2))]

def V₀ : AllocView := ⟨.ofList l₀, [], [(0x40, 16)]⟩

def ext₀ : Nat → Nat := heldOf [(0x40, 2)]

/-- The cut: the entry view's refs (none). -/
abbrev Xc : Nat → Prop := IsRefAt V₀.heap

/-- The entry's slice: what the references outside reach at `V₀`
without passing the cut. -/
abbrev P₀ : Nat → Prop := GlobalProtectedCut Xc ext₀ L V₀.heap

theorem V₀_heap {c : Nat} {o : Obj} (h : V₀.heap c = some o) : c = 0x40 ∧ o = box (-2) := by
  simp only [V₀, l₀, LeanHeap.ofList, List.lookup] at h
  split at h
  · next he => cases h; exact ⟨by simpa using he, rfl⟩
  · cases h

theorem P₀_eq {c : Nat} (h : P₀ c) : c = 0x40 := by
  induction h with
  | root h =>
    next a =>
    by_cases hc : a = 0x40
    · exact hc
    · simp [ext₀, heldOf, List.lookup, beq_false_of_ne hc] at h
  | edge _ _ ho hlt _ ih =>
    obtain ⟨-, rfl⟩ := V₀_heap ho
    have : (box (-2)).2.refs = [] := by decide
    rw [this] at hlt; simp at hlt

theorem not_ref_x : ¬ Xc 0x100 := fun ⟨_, _, _, h⟩ => by
  simp [V₀, l₀, LeanHeap.ofList, List.lookup] at h

/-- **The frame from the entry view to the run's start**: `c` kept, `x`
allocated. -/
theorem pre : HeapFrameCut Xc P₀ [] V₀ (readerOf l₀) (s 2).view (s 2).bytes where
  shape c hc _ := by
    obtain rfl := P₀_eq hc
    simp [SameShape, s, V₀, NeedGlobal.V, l₀, NeedGlobal.l, LeanHeap.ofList, List.lookup]
  refShape c hc _ := .inl (by
    obtain rfl := P₀_eq hc
    simp [SameShape, s, V₀, NeedGlobal.V, l₀, NeedGlobal.l, LeanHeap.ofList, List.lookup])
  bytes x hx := by
    rcases hx with ⟨_, hb, -⟩ | ⟨c, o, hc, ho, hx⟩
    · cases hb
    · obtain ⟨rfl, rfl⟩ := V₀_heap ho
      have e : (box (-2)).encode.length = 16 := by decide
      have ex : (box (-2)).extent = 16 := by decide
      have hr : (0x40 ≤ x ∧ x < 0x40 + 16) := by
        rcases hx with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩ <;> exact ⟨by omega, by omega⟩
      show readerOf (NeedGlobal.l 2) x = readerOf l₀ x
      simp [readerOf, NeedGlobal.l, l₀, e, hr.1, hr.2]
  blocks c n hc hn := by
    simp only [V₀, List.mem_singleton] at hn
    simp [s, NeedGlobal.V, hn]
  tracked c o' hc ho' _ := by
    obtain rfl := P₀_eq hc
    exact ⟨box (-2), rfl, by
      have : (s 2).view.heap 0x40 = some (box (-((2 : Nat) : Int))) := rfl
      rw [this] at ho'; cases ho'; decide⟩

/-- **The fixed-entry cut induction over a receiver outside the entry's
cut set**: the run exchanges `x`, which the cut `IsRefAt V₀.heap` misses
(so `IRun.globalFrame_cut` does not apply to it), and the entry's slice
is framed to the run's end. -/
theorem frame_from {E : RuntimeEnv A} :
    0x100 ∈ CallEvent.refs (evs 2) ∧ ¬ Xc 0x100 ∧
      HeapFrameCut Xc P₀ [] V₀ (readerOf l₀) (t 2).view (t 2).bytes := by
  refine ⟨by simp [CallEvent.refs], not_ref_x, ?_⟩
  refine ((run (E := E) 2 (.inr rfl)).globalFrame_cutFrom (fun _ h => h) (fun _ h => h)
    (fun H hsh c hc => GlobalProtectedCut.protected_of_shape (ext₀ := ext₀) (L₀ := L) ?_
      (fun _ _ => rfl) (fun c hc hn => hsh c hc hn) hc)
    (fun _ _ h => h) (seqX 2) (ledgerOK 2) (callGlobal 2 (.inr rfl)) (UntrackedResets.nil _)
    (readsLaid 2 (.inr rfl)) pre).1
  intro q hq
  by_cases h1 : q = 0x40
  · subst h1; decide
  · simp [ext₀, heldOf, List.lookup, beq_false_of_ne h1] at hq

end CutFrom

/-! ## The device's sufficient conditions (test 9)

An exchange out of a slot holding no reference keeps every kept object
kept (`RefSwapEffect.keepsKept_of_nil`), at any ledger: here
`TakePutST`'s put into the slot its take emptied, at a ledger with a
pending increment of the box it puts. -/

namespace Devices

open LeanObjectModelTests.MarkEvent.SwapLift (G)
open TakePutST

theorem put_empty (B : Nat → Nat) :
    RefSwapKeepsKept B [.incPending 0x80] [] tK .put 0x100 tP :=
  effP.keepsKept_of_nil fun o ho => by
    have : tK.view.heap 0x100 = some gN := by simp [tK, LeanHeap.set]
    rw [this] at ho; cases ho; decide

end Devices

end LeanObjectModelTests.RefSTApply
