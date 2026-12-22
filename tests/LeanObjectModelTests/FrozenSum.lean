/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.GlobalInv
import LeanObjectModelTests.RelySteps
import LeanObjectModelTests.BigTemp

/-!
# A frozen count with its releases in flight (FROZEN-SUM)

`FrozenSum.lean` on the box of `BigTemp`'s tests:
- at `LEAN_RC_STICKY - 1` with one release in flight (the sum at
  `LEAN_RC_STICKY`), the release's commit takes the count to
  `LEAN_RC_STICKY`: still frozen, the sum kept (`FrozenSum` at both
  ends, `PendStep.keepsSum`);
- at `LEAN_RC_STICKY` with one release in flight (`BigTempRelease.gF`,
  the sum one above), `FrozenSum` fails and the commit leaves the
  frozen band (`BigTempRelease.commit_step`): the premise is needed.
-/

namespace LeanObjectModelTests.FrozenSum

open LeanObjectModel LeanObjectModelTests.GlobalInv
open LeanObjectModelTests.RelySteps (setRcBytes setRcBytes_at setRcBytes_writes)
open LeanObjectModelTests.BigTempSticky (bx A H V setRc_H apart countWord heldOf_self heldOf_ne H_only)
open LeanObjectModelTests.BigTempRelease (rF NF gF gF' commit_step)

/-- One below `LEAN_RC_STICKY`, and the references it records. -/
def rP : Int := Layout.rcSticky - 1
def NP : Nat := NF + 1

theorem rangeP : RcRange rP := by unfold RcRange rP; decide

/-- Before the commit: the count at `NP` references, the ledger's skipped
increment one more, held by the caller (`NP`) and the releasing thread
(one, parked by its release record). -/
def gP (rd : ByteReader) : GState :=
  ⟨V rP, setRcBytes rd rP, heldOf [(0x40, NP + 1)], [.skippedInc 0x40], [], [], [], [], [],
    [.release 0 0x40]⟩

/-- After it: the count at `LEAN_RC_STICKY`, the releaser's reference spent. -/
def gP' (rd : ByteReader) : GState :=
  ⟨V (rP + 1), setRcBytes (setRcBytes rd rP) (rP + 1), heldOf [(0x40, NP)], [.skippedInc 0x40], [], [],
    [], [], [], []⟩

theorem invP (rd : ByteReader) : (gP rd).Inv ∧ (gP' rd).Inv :=
  ⟨⟨globalCount_of_check (l := [(0x40, bx rP)]) (hl := [(0x40, NP + 1)]) (L := [.skippedInc 0x40])
    (D := []) (by decide), fun _ h => nomatch h⟩,
   ⟨globalCount_of_check (l := [(0x40, bx (rP + 1))]) (hl := [(0x40, NP)]) (L := [.skippedInc 0x40])
    (D := []) (by decide), fun _ h => nomatch h⟩⟩

/-- **The commit is a `PendStep`** (`relCommit`). -/
theorem commitP (rd : ByteReader) :
    PendStep A (fun q => if q = 0x40 then 1 else 0) (fun _ => 0) (gP rd) (gP' rd) :=
  .relCommit (t := 0) (a := 0x40) (o := bx rP) (List.mem_singleton_self _)
    (by show 1 ≤ heldOf [(0x40, NP + 1)] 0x40; rw [heldOf_self]; omega) List.not_mem_nil rfl
    (by decide) (by decide) (countWord rd rP rangeP) (apart rP)
    ⟨bx rP, rfl, by show V (rP + 1) = { V rP with heap := (H rP).setRc 0x40 (rP + 1) }; rw [setRc_H]; rfl,
      setRcBytes_writes _ _, setRcBytes_at _ _⟩
    (funext fun q => by
      show heldOf [(0x40, NP)] q = heldOf [(0x40, NP + 1)] q - if q = 0x40 then 1 else 0
      by_cases h : q = 0x40
      · subst h; rw [heldOf_self, heldOf_self]; simp
      · rw [heldOf_ne h, heldOf_ne h]; simp [h])
    rfl rfl rfl rfl rfl rfl (by simp [gP, gP'])

theorem pendRelP (rd : ByteReader) : (gP rd).pendRel 0x40 = 1 ∧ (gP' rd).pendRel 0x40 = 0 :=
  ⟨rfl, rfl⟩

/-- **The commit keeps the sum, and the count frozen**: `FrozenSum`
before and after, the step's `KeepsSum`, the count after it at
`LEAN_RC_STICKY`, frozen. -/
theorem commit_frozen (rd : ByteReader) :
    (gP rd).FrozenSum 0x40 ∧ (gP' rd).FrozenSum 0x40 ∧ (gP rd).KeepsSum (gP' rd) ∧
      rcKind (rP + 1) = .mtFrozen :=
  ⟨⟨bx rP, rfl, by decide, by rw [(pendRelP rd).1]; decide⟩,
    ⟨({ (bx rP).1 with rc := rP + 1 }, (bx rP).2), rfl, by decide, by rw [(pendRelP rd).2]; decide⟩,
    (commitP rd).keepsSum, by decide⟩

/-- **The premise is needed**: at `LEAN_RC_STICKY` with a release in
flight the sum is one above, and the commit (`BigTempRelease.commit_step`)
leaves the frozen band. -/
theorem sticky_not_frozenSum (rd : ByteReader) :
    ¬ (gF rd).FrozenSum 0x40 ∧ rcKind (rF + 1) ≠ .mtFrozen ∧
      PendStep A (fun q => if q = 0x40 then 1 else 0) (fun _ => 0) (gF rd) (gF' rd) := by
  refine ⟨fun ⟨o, ho, _, hle⟩ => ?_, by decide, commit_step rd⟩
  cases (show (gF rd).V.heap 0x40 = some (bx rF) from rfl).symm.trans ho
  rw [show (gF rd).pendRel 0x40 = 1 from rfl] at hle
  revert hle; decide

/-- A frozen count with no release in flight is one with its sum at most
`LEAN_RC_STICKY` (`GState.FrozenSum.of_frozen`). -/
example (rd : ByteReader) : (gP' rd).FrozenSum 0x40 :=
  .of_frozen (o := ({ (bx rP).1 with rc := rP + 1 }, (bx rP).2)) rfl (by decide) rfl

end LeanObjectModelTests.FrozenSum
