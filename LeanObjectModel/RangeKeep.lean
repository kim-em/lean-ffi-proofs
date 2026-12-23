/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.ApplyGlobal
public import LeanObjectModel.RelySteps
public import LeanObjectModel.StaleInc

/-!
# Every count in range, kept by the other threads' steps (IRUN-BUILD-1)

`LiftAt`'s and `LiftAtLe`'s `ranges` ask every count of the heap a
32-bit one (`RcRange`). The call's operations keep it (`CallGlobal`'s
`objs`); this file proves the other threads' steps do
(`OtherStepP.ranges`), arm by arm of `EnvStepP`: every count primitive
leaves a 32-bit count (`incRefN_range`, `decRef_range`,
`decRefCold_range`, `markMtRc_range`), a deletion's survivors are
dropped by `decN` (`decN_range`), a fresh object starts at count 1 or 0,
a body write keeps its header, and a split decrement, a release's commit
or a stale test's adjustment moves a multi-threaded count within
`(LEAN_RC_STUCK_ST, 0)` (`rcRange_band`). Nothing here is trusted.
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile} {Ψ : RetPolicy}

/-- Every count of the heap a 32-bit one (not trusted: a proof device). -/
def HeapRanges (H : LeanHeap) : Prop := ∀ c o, H c = some o → RcRange o.1.rc

/-- A multi-threaded count above `LEAN_RC_STUCK_ST` is a 32-bit one. -/
theorem rcRange_band {r : Int} (h1 : Layout.rcStuckSt < r) (h2 : r < 0) : RcRange r := by
  simp only [RcRange, Layout.rcStuckSt, Layout.intMin, Layout.intMax, Layout.rcIncMax] at *; omega

theorem rcRange_zero : RcRange 0 := ⟨by decide, by decide⟩

theorem rcRange_one : RcRange 1 := ⟨by decide, by decide⟩

set_option linter.unusedSimpArgs false in
/-- `lean_dec_ref_cold`'s count stays a 32-bit one. -/
theorem decRefCold_range {rc rc' : Int} (h : RcRange rc) (hd : decRefCold rc = some rc') : RcRange rc' := by
  unfold decRefCold at hd
  simp only [RcRange, Layout.intMin, Layout.intMax, Layout.rcStickyDrop] at *
  by_cases h2 : rc = 1
  · simp [h2] at hd
  by_cases h3 : 0 ≤ rc ∨ rc ≤ -1610612736
  · simp [h2, h3] at hd; omega
  by_cases h4 : rc = -1
  · simp [h4] at hd
  · simp [h2, h3, h4] at hd; omega

namespace HeapRanges

theorem setRc {H : LeanHeap} {a : Nat} {r : Int} (hr : HeapRanges H) (hrc : RcRange r) :
    HeapRanges (H.setRc a r) := fun c o hc => by
  simp only [LeanHeap.setRc] at hc
  split at hc
  · obtain ⟨o₀, -, rfl⟩ := Option.map_eq_some_iff.mp hc
    exact hrc
  · exact hr c o hc

theorem set {H : LeanHeap} {a : Nat} {o' : Obj} (hr : HeapRanges H) (ha : RcRange o'.1.rc) :
    HeapRanges (H.set a o') :=
  LeanHeap.set_rcRange hr ha

theorem erase {H : LeanHeap} {a : Nat} (hr : HeapRanges H) : HeapRanges (H.erase a) :=
  LeanHeap.erase_rcRange hr

theorem markRc {H : LeanHeap} {M : List Nat} {f : Int → Int} (hr : HeapRanges H)
    (hf : ∀ rc, RcRange rc → RcRange (f rc)) : HeapRanges (H.markRc M f) := fun c o hc => by
  obtain ⟨o₀, h0, -, -, -, -, hrc⟩ := LeanHeap.markRc_some hc
  rw [hrc]
  split
  · exact hf _ (hr c o₀ h0)
  · exact hr c o₀ h0

end HeapRanges

/-- A count update to a 32-bit count keeps every count one. -/
theorem RcUpdate.ranges {f : Int → Int} {a : Nat} {V V' : AllocView} {rd rd' : ByteReader}
    (hu : RcUpdate f a V rd V' rd') (hr : HeapRanges V.heap)
    (hf : ∀ o, V.heap a = some o → RcRange (f o.1.rc)) : HeapRanges V'.heap := by
  obtain ⟨o, ho, rfl, -, -⟩ := hu
  exact hr.setRc (hf o ho)

/-- A drop whose count primitive keeps 32-bit counts keeps every count
one: the root's update, or the deletion's survivors at `decN` of theirs. -/
theorem DropBy.ranges {f : Int → Option Int} {a : Nat} {V V' : AllocView} {rd rd' : ByteReader}
    (hf : ∀ rc rc', RcRange rc → f rc = some rc' → RcRange rc')
    (h : DropBy f a V rd (.ok (V', rd'))) (hr : HeapRanges V.heap) : HeapRanges V'.heap := by
  obtain ⟨o, ho, hm⟩ := h
  split at hm
  · next rc' hdec =>
    split at hm
    · obtain ⟨rfl, -⟩ := hm; exact hr
    · exact RcUpdate.ranges hm hr fun o' ho' => by
        rw [ho] at ho'; cases ho'; exact hf _ _ (hr a o ho) hdec
  · obtain ⟨F, H', hD, rfl, -⟩ := hm
    intro c o' hc
    cases hc0 : V.heap c with
    | none => have := hD.absent c hc0; simp only at hc; rw [this] at hc; cases hc
    | some o₀ =>
      by_cases hcF : c ∈ F
      · have := hD.freed c hcF; simp only at hc; rw [this] at hc; cases hc
      · obtain ⟨rc', hrc, he⟩ := hD.survivors c o₀ hc0 hcF
        simp only at hc; rw [he] at hc; cases hc
        exact decN_range (hr c o₀ hc0) hrc

theorem DecRef.ranges {a : Nat} {V V' : AllocView} {rd rd' : ByteReader}
    (h : DecRef a V rd (.ok (V', rd'))) (hr : HeapRanges V.heap) : HeapRanges V'.heap :=
  DropBy.ranges (fun _ _ h hd => decRef_range h hd) h hr

theorem DecRefCold.ranges {a : Nat} {V V' : AllocView} {rd rd' : ByteReader}
    (h : DecRefCold a V rd (.ok (V', rd'))) (hr : HeapRanges V.heap) : HeapRanges V'.heap :=
  DropBy.ranges (fun _ _ h hd => decRefCold_range h hd) h hr

theorem IncRefN.ranges {a n : Nat} {V V' : AllocView} {rd rd' : ByteReader}
    (h : IncRefN a n V rd (.ok (V', rd'))) (hr : HeapRanges V.heap) : HeapRanges V'.heap :=
  RcUpdate.ranges (f := fun rc => incRefN rc n) h hr fun o ho => incRefN_range n (hr _ o ho)

theorem FreeObject.ranges {p : Nat} {V V' : AllocView} {rd rd' : ByteReader}
    (h : FreeObject p V rd (.ok (V', rd'))) (hr : HeapRanges V.heap) : HeapRanges V'.heap := by
  obtain ⟨_, _, -, -, rfl, -⟩ := h
  exact hr.erase

/-- A copy's fresh object, at count 1, beside a heap of 32-bit counts. -/
theorem HeapRanges.addObj {V : AllocView} {r : Nat} {o : Obj} (hr : HeapRanges V.heap) (h1 : o.1.rc = 1) :
    HeapRanges (V.addObj r o).heap :=
  hr.set (by rw [h1]; exact rcRange_one)

theorem CopySarray.ranges {E : RuntimeEnv A} {a cap r : Nat} {V V' : AllocView} {rd rd' : ByteReader}
    (h : CopySarray E a cap V rd (.ok (r, V', rd'))) (hr : HeapRanges V.heap) : HeapRanges V'.heap := by
  obtain ⟨_, _, _, -, -, _, -, -, hd⟩ := h
  exact hd.ranges (hr.addObj rfl)

theorem CopyString.ranges {E : RuntimeEnv A} {a cap r : Nat} {V V' : AllocView} {rd rd' : ByteReader}
    (h : CopyString E a cap V rd (.ok (r, V', rd'))) (hr : HeapRanges V.heap) : HeapRanges V'.heap := by
  obtain ⟨_, _, _, _, -, -, _, -, -, hd⟩ := h
  exact hd.ranges (hr.addObj rfl)

theorem CopyExpandArray.ranges {E : RuntimeEnv A} {a r : Nat} {expand : Bool} {V V' : AllocView}
    {rd rd' : ByteReader} (h : CopyExpandArray E a expand V rd (.ok (r, V', rd'))) (hr : HeapRanges V.heap) :
    HeapRanges V'.heap := by
  obtain ⟨hdr, cap, elems, -, -, rd₁, -, -, hrest⟩ := h
  have h₁ : HeapRanges (V.addObj r (copyArrayObj hdr (expandCap cap expand) elems)).heap :=
    hr.addObj rfl
  split at hrest
  · obtain ⟨rfl, -⟩ := hrest
    exact h₁.erase
  · obtain ⟨V₂, rd₂, hinc, hdec⟩ := hrest
    exact hdec.ranges (hinc.rcRange h₁)

theorem Prim.ranges {c p : Nat → Nat} {s : GState} {V' : AllocView} {rd' : ByteReader}
    {L' : List InFlight} (h : Prim A c p s V' rd' L') (hr : HeapRanges s.V.heap) : HeapRanges V'.heap := by
  cases h with
  | scratch => exact hr
  | incRefN _ _ _ _ _ _ hi => exact hi.ranges hr
  | decRefLive _ _ _ _ hd =>
    obtain ⟨o, rc', ho, hdec, hu⟩ := hd
    exact RcUpdate.ranges hu hr fun _ _ => decRef_range (hr _ o ho) hdec
  | decRef _ hd _ _ => exact hd.ranges hr
  | decRefCold _ _ hd _ _ => exact hd.ranges hr
  | freeObject _ _ hf => exact hf.ranges hr
  | miFree _ _ hf =>
    rcases hf with ⟨_, -, rfl, -⟩ | hf
    · exact hr
    · exact hf.ranges hr
  | copySarray _ _ hc _ _ => exact hc.ranges hr
  | copyString _ _ hc _ _ => exact hc.ranges hr
  | copyArray _ _ _ hc _ _ _ => exact hc.ranges hr
  | sarrayEnsure _ _ he _ _ _ =>
    obtain ⟨o, -, hm⟩ := he
    split at hm
    · cases hm; exact hr
    · exact hm.ranges hr
  | stringEnsure _ _ he _ _ _ =>
    obtain ⟨o, -, hm⟩ := he
    split at hm
    · cases hm; exact hr
    · exact hm.ranges hr
  | arrayEnsure _ _ _ he _ _ _ =>
    obtain ⟨o, -, hm⟩ := he
    split at hm
    · cases hm; exact hr
    · exact hm.ranges hr

section Adjust

variable {H₀ : LeanHeap} {L₀ : List InFlight} {pr : Nat → Nat} {D : List Nat}
  {ρ : Type} [DecidableEq ρ] {rec : Nat → Nat → ρ} {P₀ : List ρ}
  {V V' : AllocView} {rd rd' : ByteReader} {L L' : List InFlight} {P P' : List ρ}

/-- A stale test's adjustment moves a multi-threaded count by one within
`(LEAN_RC_STUCK_ST, 0)`. -/
theorem IncAdjust.ranges (h : IncAdjust A H₀ L₀ pr D rec P₀ V rd L P V' rd' L' P')
    (hr : HeapRanges V.heap) : HeapRanges V'.heap := by
  cases h with
  | pass _ ho hneg hst _ _ _ _ hu =>
    exact RcUpdate.ranges hu hr fun o' ho' => by
      rw [ho] at ho'; cases ho'; exact rcRange_band hst (by omega)
  | skip _ ho _ hst _ hneg _ _ _ hu =>
    exact RcUpdate.ranges hu hr fun o' ho' => by
      rw [ho] at ho'; cases ho'; exact rcRange_band (by omega) hneg

theorem IncAdjusts.ranges (h : IncAdjusts A H₀ L₀ pr D rec P₀ V rd L P V' rd' L' P') :
    HeapRanges V.heap → HeapRanges V'.heap := by
  induction h with
  | refl => exact id
  | tail _ h₂ ih => exact fun hr => h₂.ranges (ih hr)

end Adjust

section Steps

variable {c p : Nat → Nat} {s s' : GState}

theorem EnvStale.ranges (h : EnvStale A c p s s') (hr : HeapRanges s.V.heap) : HeapRanges s'.V.heap := by
  obtain ⟨g₁, hp, ha, -⟩ := h
  exact ha.ranges (hp.1.ranges hr)

theorem DelStep.ranges {c : Nat → Nat} (h : DelStep A c s s') (hr : HeapRanges s.V.heap) :
    HeapRanges s'.V.heap := fun x o' hx => by
  rcases h.heap x with e | ⟨o, rc', ho, ho', hmv⟩ | e
  · rw [e] at hx; exact hr x o' hx
  · rw [ho'] at hx; cases hx
    rcases hmv with hd | ⟨h1, h2, rfl⟩
    · exact decRef_range (hr x o ho) hd
    · exact rcRange_band (r := o.1.rc + 1) (by omega) (by omega)
  · rw [e] at hx; cases hx

theorem AllocStep.ranges (h : AllocStep A c p s s') (hr : HeapRanges s.V.heap) : HeapRanges s'.V.heap :=
  fun x o' hx => by
    rcases h.heap x with e | ⟨-, o, ho, h1, -⟩ | ⟨o, -, e, -⟩
    · rw [e] at hx; exact hr x o' hx
    · rw [ho] at hx; cases hx; rw [h1]; exact rcRange_one
    · rw [e] at hx; cases hx

theorem EnvMark.ranges {M : List Nat} {V' : AllocView} {rd' : ByteReader} {L' : List InFlight}
    (h : EnvMark A M s V' rd' L') (hr : HeapRanges s.V.heap) : HeapRanges V'.heap := by
  rcases h.heap with e | e <;> rw [e]
  · exact hr.markRc fun _ h => markMtRc_range h
  · exact hr.markRc fun _ _ => rcRange_zero

theorem MarkSplit.ranges {Q : Nat → Prop} (h : MarkSplit A Q s s') (hr : HeapRanges s.V.heap) :
    HeapRanges s'.V.heap := by
  obtain ⟨N, -, -, hW, -⟩ := h.writes
  rw [hW.1]
  exact hr.markRc fun _ h => markMtRc_range h

theorem MarkCleanup.ranges {c : Nat → Nat} (h : MarkCleanup A c s s') (hr : HeapRanges s.V.heap) :
    HeapRanges s'.V.heap := by
  cases h with
  | spendLive _ _ _ hp => exact hp.1.ranges hr
  | spendDel _ _ _ hdl => exact hdl.ranges hr
  | release _ _ _ _ e => subst e; exact hr
  | erase _ _ _ _ _ e => subst e; exact hr
  | spendCheck _ _ _ _ _ _ _ _ _ _ _ _ e => subst e; exact hr
  | spendCommit _ _ _ _ _ _ ho hst hrc _ _ hup =>
    exact RcUpdate.ranges hup hr fun o' ho' => by
      rw [ho] at ho'; cases ho'; exact rcRange_band (by omega) (by omega)
  | spendAbort _ _ _ _ e => subst e; exact hr

/-- **An operation in flight's step keeps every count a 32-bit one**: a
writer's store or a get window's slot write keeps the header, a
resolution's increment its stale tests' adjustments (`IncAdjusts.ranges`),
a commit, a get's commit and a release's commit move a multi-threaded
count within `(LEAN_RC_STUCK_ST, 0)`, a get's increment is
`lean_inc_ref`'s, and the rest change no object. -/
theorem PendStep.ranges (h : PendStep A c p s s') (hr : HeapRanges s.V.heap) : HeapRanges s'.V.heap := by
  cases h with
  | start _ _ _ _ _ _ _ _ _ _ _ _ _ _ hV => rw [hV]; exact hr
  | store _ _ hx _ _ _ _ _ hV => rw [hV]; exact hr.set (by have hh := hr _ _ hx; exact hh)
  | resolve _ _ _ _ _ _ _ _ _ _ hi _ hadj => exact hadj.ranges (hi.ranges hr)
  | finish _ _ _ _ _ hV => rw [hV]; exact hr
  | begin _ _ _ _ _ _ _ hV => rw [hV]; exact hr
  | commit _ _ ho hrc hk _ _ hi =>
    exact RcUpdate.ranges hi hr fun o' ho' => by
      rw [ho] at ho'; cases ho'; exact rcRange_band hk (by omega)
  | getOpen hx _ _ _ _ _ _ _ hV => rw [hV]; exact hr.set (by have hh := hr _ _ hx; exact hh)
  | @getInc _ _ _ w _ _ hsc hpt =>
    by_cases hs : IsScalar w
    · rw [(hsc hs).1]; exact hr
    · obtain ⟨_, -, -, -, -, -, hi, -⟩ := hpt hs
      exact hi.ranges hr
  | getCheck _ _ _ _ _ _ _ hV => rw [hV]; exact hr
  | getCommit _ _ _ ho hrc hk _ _ hi =>
    exact RcUpdate.ranges hi hr fun o' ho' => by
      rw [ho] at ho'; cases ho'; exact rcRange_band hk (by omega)
  | getSkip _ _ _ _ _ _ hV => rw [hV]; exact hr
  | getClose _ hx _ _ _ hV => rw [hV]; exact hr.set (by have hh := hr _ _ hx; exact hh)
  | relCheck _ _ _ _ _ _ _ hV => rw [hV]; exact hr
  | relCommit _ _ _ ho hst hrc _ _ hi =>
    exact RcUpdate.ranges hi hr fun o' ho' => by
      rw [ho] at ho'; cases ho'; exact rcRange_band (by omega) (by omega)
  | relAbort _ _ hV => rw [hV]; exact hr
  | staleCheck _ _ _ _ _ _ _ hV => rw [hV]; exact hr
  | staleAbort _ hV => rw [hV]; exact hr

/-- **Every step of the other threads keeps every count a 32-bit one**,
arm by arm of `EnvStepP`: a primitive's counts (`Prim.ranges`), a stale
test's adjustments, a marking's rewrite (`markMtRc`, or 0), an assumed
step's (each count kept, a fresh object persistent), a body write's or a
slot's (the header kept), a deletion's, an allocator's (a fresh object
at count 1), a split marking's, an in-place update's, a failed marking's
cleanup and an operation in flight's. -/
theorem EnvStepP.ranges {P Q : Nat → Prop} {hf : Nat → Nat} (h : EnvStepP A Ψ Q P hf c p s s')
    (hr : HeapRanges s.V.heap) : HeapRanges s'.V.heap := by
  cases h with
  | pending h => exact h.ranges hr
  | prim h => exact h.1.ranges hr
  | stale h => exact h.ranges hr
  | mark hm => exact hm.ranges hr
  | assumed _ _ _ _ _ _ _ _ _ _ _ _ hrc hnew =>
    intro x o' hx
    cases ho : s.V.heap x with
    | none => rw [(hnew x o' ho hx).1]; exact rcRange_zero
    | some o => rw [hrc x o o' ho hx]; exact hr x o ho
  | write hx _ _ _ _ hV => rw [hV]; exact hr.set (by have hh := hr _ _ hx; exact hh)
  | del h => exact h.ranges hr
  | alloc h => exact h.ranges hr
  | slot hy ha _ _ _ _ hV => rw [hV]; exact hr.set (by rw [ha.rc]; exact hr _ _ hy)
  | walk h => exact h.ranges hr
  | update h => rw [h.view]; exact hr.set (by rw [h.act.rc]; exact hr _ _ h.obj)
  | cleanup h => exact h.ranges hr

end Steps

/-- **Another thread's step keeps every count a 32-bit one**
(`EnvStepP.ranges`). -/
theorem OtherStepP.ranges {Q Pw : Nat → Prop} {hf c p : Nat → Nat} {σ σ' : RunState}
    (h : OtherStepP A Ψ Q Pw hf c p σ σ') (hr : HeapRanges σ.g.V.heap) : HeapRanges σ'.g.V.heap :=
  h.step.ranges hr

end LeanObjectModel
