import LeanHUnit
open LeanCFrontend LeanCFrontend.Ast VerifiedCC.Frontend.Slice Scratch
set_option profiler true
set_option profiler.threshold 1
set_option maxHeartbeats 0
set_option Elab.async false

theorem e1 : (unit.elaborated.program.functions[1000]!).body.isSome = false := by decide +kernel
theorem e2 : (unit.elaborated.program.functions[1500]!).body.isSome = true := by decide +kernel
theorem e3 : ((unit.elaborated.program.functions.extract 0 100).filter fun f => f.body.isSome).size = 0 := by decide +kernel
theorem e4 : ((unit.elaborated.program.functions.extract 0 200).filter fun f => f.body.isSome).size = 0 := by decide +kernel
theorem e5 : ((unit.elaborated.program.functions.toList.take 200).filter fun f => f.body.isSome).length = 0 := by decide +kernel
