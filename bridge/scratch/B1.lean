import LeanHUnit
import LffiBridge.KernelIntake
open LeanCFrontend LeanCFrontend.Ast VerifiedCC.Frontend.Slice Scratch
set_option profiler true
set_option maxHeartbeats 0
set_option Elab.async false

theorem k1 : (LeanFFI.intake unit).2 = #[] := by
  rw [LeanFFI.intake, LffiBridge.KernelIntake.intake_eq_intakeL]; decide +kernel
#print axioms k1
