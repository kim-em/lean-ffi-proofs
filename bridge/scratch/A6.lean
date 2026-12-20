import LeanHUnit
open LeanCFrontend LeanCFrontend.Ast VerifiedCC.Frontend.Slice Scratch
set_option profiler true
set_option maxHeartbeats 0

theorem t2 : (unit.elaborated.program.functions.filter (funPrunable fun f => (LeanFFI.systemFiles unit.record).contains f)).size = 649 := by decide +kernel
theorem t3 : (LeanFFI.intake unit).1.functions.size = 882 := by decide +kernel
