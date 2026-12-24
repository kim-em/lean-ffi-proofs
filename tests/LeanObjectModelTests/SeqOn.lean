/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.OP3Writers

/-!
# Tests for `GRunS.SeqOn` (OPSPLIT 3, OP3-5 S1a)

These use `OP3Writers`' reuse run (`reuse_run`, trace `trU`). Another
thread's copier finishes and frees its array. The call then allocates the
block, adopts a fresh array, and starts, stores and finishes its own fill
writer there. So the call's writer index goes from `[]` to `[0x100]`
inside the trace, at the start.
- **Both directions** (`reuse_seqOn`, `reuse_seq_back`): the run is a
  `GRunS.SeqOn` run of the unrestricted instance, and back
  (`GRunS.seq_iff_seqOn`).
- **A cut after the writer's start** (`reuse_cut`): splitting the trace
  after its sixth step (`GRunS.SeqOn.append_iff`), the writer's start,
  gives a prefix ending at `sE₁` and a suffix from there at the live
  index `[0x100]` (`reuse_cut_index`).
- **The env-only prefix** (`reuse_env_prefix`): the first three steps are
  the other thread's, and as a `SeqOn` run they are a `GRunS.Seq` one
  (`GRunS.SeqOn.seq_of_env`).
- **Monotonicity** (`reuse_imp`): the witness survives weakening the own
  edge to "some `OwnStepS` step" (`GRunS.SeqOn.imp`).
-/

namespace LeanObjectModelTests.SeqOn

open LeanObjectModel
open LeanObjectModelTests.OP3Writers

private abbrev A : AddrProfile := .aarch64_va48

/-- **The reuse run as a `GRunS.SeqOn` run** of the unrestricted
instance. -/
theorem reuse_seqOn {Ψ : RetPolicy} {Qm P : Nat → Prop} :
    GRunS.SeqOn A Ψ Unit (GRunS.seqOwn A Ψ (fun _ => False) Qm 1 (fun _ => 0)) GRunS.envAny
      Qm P 1 (fun _ => 0) [] () sU₀ trU () :=
  GRunS.seq_iff_seqOn.mp reuse_run

/-- **And back**: the `GRunS.SeqOn` run is the `GRunS.Seq` one. -/
theorem reuse_seq_back {Ψ : RetPolicy} {Qm P : Nat → Prop} :
    GRunS.Seq A Ψ (fun _ => False) Qm P 1 (fun _ => 0) [] sU₀ trU :=
  GRunS.seq_iff_seqOn.mpr reuse_seqOn

/-- The live index after the run's first six steps: the call's writer,
started at its sixth step, is in flight. -/
theorem reuse_cut_index : GRunS.endW [] sU₀ (trU.take 6) = [0x100] := by
  show gE₀.callW (gU₄.callW (gU₃.callW (gU₃.keepW (gU₂.keepW (gE₀.keepW []))) gU₄) gE₀) gE₁ =
    [0x100]
  rw [keep_finishU, keepW_nil, keepW_nil, callW_alloc, callW_adopt, callW_start]

/-- **The run split after the writer's start**: a prefix of six steps
ending at `sE₁`, and the rest from `sE₁` at the live index `[0x100]`. -/
theorem reuse_cut {Ψ : RetPolicy} {Qm P : Nat → Prop} :
    GRunS.SeqOn A Ψ Unit (GRunS.seqOwn A Ψ (fun _ => False) Qm 1 (fun _ => 0)) GRunS.envAny
        Qm P 1 (fun _ => 0) [] () sU₀ (trU.take 6) () ∧
      RunStep.last sU₀ (trU.take 6) = sE₁ ∧
      GRunS.SeqOn A Ψ Unit (GRunS.seqOwn A Ψ (fun _ => False) Qm 1 (fun _ => 0)) GRunS.envAny
        Qm P 1 (fun _ => 0) [0x100] () sE₁ (trU.drop 6) () := by
  have h₀ : GRunS.SeqOn A Ψ Unit (GRunS.seqOwn A Ψ (fun _ => False) Qm 1 (fun _ => 0))
      GRunS.envAny Qm P 1 (fun _ => 0) [] () sU₀ (trU.take 6 ++ trU.drop 6) () := by
    rw [List.take_append_drop]; exact reuse_seqOn
  obtain ⟨⟨⟩, h₁, h₂⟩ := GRunS.SeqOn.append_iff.mp h₀
  have hl : RunStep.last sU₀ (trU.take 6) = sE₁ := rfl
  rw [reuse_cut_index, hl] at h₂
  exact ⟨h₁, hl, h₂⟩

/-- **The env-only prefix is a `GRunS.Seq` run**: the run's first three
steps, the other thread's, from the `SeqOn` witness. -/
theorem reuse_env_prefix {Ψ : RetPolicy} {Qm P : Nat → Prop} :
    GRunS.Seq A Ψ (fun _ => False) Qm P 1 (fun _ => 0) [] sU₀ (trU.take 3) := by
  have h₀ : GRunS.SeqOn A Ψ Unit (GRunS.seqOwn A Ψ (fun _ => False) Qm 1 (fun _ => 0))
      GRunS.envAny Qm P 1 (fun _ => 0) [] () sU₀ (trU.take 3 ++ trU.drop 3) () := by
    rw [List.take_append_drop]; exact reuse_seqOn
  obtain ⟨_, h₁, -⟩ := GRunS.SeqOn.append_iff.mp h₀
  exact h₁.seq_of_env (by decide)

/-- **Weakening the own edge**: the reuse run is a `SeqOn` run whose own
edge is some `OwnStepS` step for some attribution of the call's writers. -/
theorem reuse_imp {Ψ : RetPolicy} {Qm P : Nat → Prop} :
    GRunS.SeqOn A Ψ Unit
      (fun _ _ c p s s₁ _ => OwnStepSAny A Ψ (fun _ => False) Qm 1 (fun _ => 0) c p s s₁)
      GRunS.envAny Qm P 1 (fun _ => 0) [] () sU₀ trU () :=
  reuse_seqOn.imp (fun _ _ _ _ _ _ _ h => ⟨_, inferInstance, h⟩) (fun _ _ _ _ _ _ _ h => h)

end LeanObjectModelTests.SeqOn
