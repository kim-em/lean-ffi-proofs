import LeanHUnit
open LeanCFrontend LeanCFrontend.Ast VerifiedCC.Frontend.Slice Scratch
set_option profiler true
set_option maxHeartbeats 0

theorem t0 : unit.elaborated.program.functions.size = 1531 := by decide +kernel
theorem t1 : (LeanFFI.systemFiles unit.record).length = 59 := by decide +kernel
