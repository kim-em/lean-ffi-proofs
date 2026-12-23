/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.StaleInc
import LeanObjectModelTests.RelyAccounting
import LeanObjectModelTests.PendingEdge

/-!
# Tests for the split relations (OPSPLIT 3, part 2)

- **A copy's owed slot is settled alone** (`WriterSel`): a copy writer
  owing one slot settles it (`sel_copy_one`); one owing two has no
  settling step (`sel_copy_two`); a fill at its cursor's end settles all
  its slots or a chunk of `LEAN_RC_INC_MAX` (`sel_fill_all`,
  `sel_fill_chunk`), nothing before its end (`sel_fill_early`).
- **Copies kept whole** (`PrimX.copyArray`): the shared copy whose
  element is frozen at `LEAN_RC_STICKY` (`StaleInc.CopyF`, both increments
  skipped) is a whole step (`copyX_frozen`); the shared copy whose element
  is at `-2`, shared and unfrozen (`RelyAccounting.Copy`), is not
  (`copy_live_not_whole`): its increments are an edge writer's, a test
  each.
- **The call's writers are the ones it starts** (`GState.callW`,
  `GState.keepW`, on `PendingEdge`'s fixture). Another thread's copier
  into `0x100` finishes (`PendingEdge.finish_step`) with `0x100` not the
  call's (`finish_not_call`, `keep_finish`); the call then starts a
  writer of its own at the same address (`start_reuse`), which is the
  call's (`callW_reuse`). While the other thread's copier is in flight,
  an own step changing it is not the call's (`callW_store_other`): an
  `OwnStepS.writer` step on it has no attribution (`own_store_other`).
- **The other threads leave the call's writers alone**
  (`OtherStepT.callWriters`): the finish of a writer at an address the
  call's (`cw = (· = 0x100)`) is no `OtherStepT` step
  (`finish_call_rejected`), though it is the other threads' operation
  step (`EnvStepP.pending`, `finish_env`), as the merged relation
  takes every writer's.
-/

namespace LeanObjectModelTests.SplitRuns

open LeanObjectModel

private abbrev A : AddrProfile := .aarch64_va48

/-! ## A copy's owed slot is settled alone -/

def wc (out : List Nat) : EdgeWriter := ⟨0x100, .copy 0x500, 2, 2, out⟩

theorem sel_copy_one : WriterSel (wc [1]) 1 :=
  ⟨Nat.le_refl _, Nat.le_refl _, fun _ _ => ⟨rfl, rfl⟩, fun _ h => by cases h⟩

theorem sel_copy_two (k : Nat) : ¬ WriterSel (wc [0, 1]) k := fun h => by
  have := (h.2.2.1 0x500 rfl).2
  simp [wc] at this

def wf (cursor : Nat) (out : List Nat) : EdgeWriter := ⟨0x100, .fill 0x40, 3, cursor, out⟩

theorem sel_fill_all : WriterSel (wf 3 [0, 1, 2]) 3 :=
  ⟨by decide, Nat.le_refl _, fun _ h => (by cases h), fun _ _ => ⟨rfl, .inl rfl⟩⟩

theorem sel_fill_chunk : WriterSel (wf 3 (List.replicate (Layout.rcIncMax + 1) 0)) Layout.rcIncMax :=
  ⟨by decide, by simp [wf], fun _ h => (by cases h), fun _ _ => ⟨rfl, .inr rfl⟩⟩

theorem sel_fill_early (k : Nat) : ¬ WriterSel (wf 2 [0, 1]) k := fun h => by
  have := (h.2.2.2 0x40 rfl).1
  simp [wf] at this

/-! ## Copies kept whole -/

section Frozen
open LeanObjectModelTests.StaleInc LeanObjectModelTests.StaleInc.CopyF

/-- The copy whose element is frozen at `LEAN_RC_STICKY`: no element at a
shared, unfrozen count, so a whole step (`PrimX.copyArray`). -/
theorem copyX_frozen : PrimX A (single 0x500) (single 0xa00) g V' rd' (L₀ ++ L₂) :=
  .copyArray (s := g) (own := own) copyPre
    (fun o ho => .inr fun x _ ⟨ox, hx, h1, _⟩ => by
      have e : (V.heap 0x500) = some (arr2 (-2) 0x800) := rfl
      change V.heap 0x500 = some o at ho
      rw [e] at ho; cases ho
      have hm : x = 0x800 := by
        simp only [arr2, ObjBody.elems, List.mem_cons, List.not_mem_nil, or_false] at *
        rcases ‹x = 0x800 ∨ x = 0x800› with h | h <;> exact h
      subst hm
      have e' : V.heap 0x800 = some (ArrayGlobal.sarr S) := rfl
      change V.heap 0x800 = some ox at hx
      rw [e'] at hx; cases hx
      exact absurd h1 (by decide))
    hext hrange run (fun x hx => ⟨0x800, .inl (by simpa [L₂] using hx)⟩)
    (fun o ho h => by cases ho; exact absurd h (by decide)) skips

end Frozen

section Live
open LeanObjectModelTests.RelyAccounting.Copy

/-- The copy whose element is at `-2`, shared and unfrozen: not a whole
step (`PrimX.copyArray`'s premise fails), its element increments an edge
writer's. -/
theorem copy_live_not_whole :
    ¬ ∀ o, g.V.heap 0x500 = some o → o.1.rc = 1 ∨ ∀ x ∈ o.2.elems, ¬ g.SharedLive x := fun h => by
  rcases h (arr2 (-2) 0x800) rfl with h1 | h1
  · exact absurd h1 (by decide)
  · exact h1 0x800 (by simp [arr2, ObjBody.elems]) ⟨_, rfl, by decide, by decide⟩

end Live

/-! ## The call's writers are the ones it starts -/

section Attribution
open LeanObjectModelTests.PendingEdge

/-- The other thread's copier at `0x100`, its slot resolved, finishes: the
call's writers (`[]`) after it are none. -/
theorem keep_finish : gF.keepW [] = [] := by decide

theorem finish_not_call : (0x100 : Nat) ∉ ([] : List Nat) := List.not_mem_nil

/-- The call's own writer, started at the address the finished copier used. -/
def Wc : EdgeWriter := ⟨0x100, .copy 0x500, 1, 0, []⟩

def gC : GState := { gF with pend := [.writer Wc] }

/-- **The call's start at the reused address is the call's.** -/
theorem callW_reuse : gF.callW [] gC = [0x100] := by decide

theorem start_reuse : (fun d => d ∈ ([] : List Nat) ∨ d ∈ gF.callW [] gC) 0x100 := by
  rw [callW_reuse]; exact .inr List.mem_cons_self

/-- An own step changing the other thread's copier in flight (its slot
resolved): the address had a writer before the step, so it is not the
call's. -/
theorem callW_store_other : g₀.callW [] gR = [] := by decide

theorem own_store_other :
    ¬ ∃ w, PendingOp.writer WR = .writer w ∧
      (fun d => d ∈ ([] : List Nat) ∨ d ∈ g₀.callW [] gR) w.dst := by
  rintro ⟨w, e, hw⟩
  cases e
  rw [callW_store_other] at hw
  simp at hw

end Attribution

/-! ## The other threads leave the call's writers alone -/

section CallWriters
open LeanObjectModelTests.PendingEdge

def sF : RunState := ⟨gF, fun _ => 0, fun _ => False, fun _ => False⟩

/-- The copier's finish is the other threads' operation step. -/
theorem finish_env {Ψ : RetPolicy} {Q' P : Nat → Prop} {hf' : Nat → Nat} :
    EnvStepP A Ψ Q' P hf' (fun _ => 0) (fun _ => 0) gR gF :=
  .pending finish_step fun x w b l h => absurd (by simp [gF, gR]) h

/-- At a destination the call's, no other thread's step finishes it. -/
theorem finish_call_rejected {Ψ : RetPolicy} {Q' P : Nat → Prop} {t : Nat} {hf' c p : Nat → Nat} :
    ¬ OtherStepT A Ψ Q' P t (· = 0x100) hf' c p sR sF := fun h => by
  have := h.callWriters WR rfl
  revert this; decide

end CallWriters

end LeanObjectModelTests.SplitRuns
