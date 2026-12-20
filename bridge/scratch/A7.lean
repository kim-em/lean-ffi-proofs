import LeanHUnit
open LeanCFrontend LeanCFrontend.Ast VerifiedCC.Frontend.Slice Scratch
set_option profiler true
set_option maxHeartbeats 0

theorem s1 : ("usr/include/x86_64-linux-gnu/bits/stdint-intn.h" == "usr/include/x86_64-linux-gnu/bits/stdint-uintn.h") = false := by decide +kernel
theorem s2 : (["a/b/c/d/e/f.h", "a/b/c/d/e/g.h", "a/b/c/d/e/h.h", "a/b/c/d/e/i.h", "a/b/c/d/e/j.h", "a/b/c/d/e/k.h", "a/b/c/d/e/l.h", "a/b/c/d/e/m.h", "a/b/c/d/e/n.h", "a/b/c/d/e/o.h"].contains "src/fnv1a.c") = false := by decide +kernel
theorem u1 : (unit.elaborated.program.functions.filter fun f => f.body.isSome).size = 650 := by decide +kernel
theorem u2 : (unit.elaborated.program.functions.filter fun f => f.loc.file == "src/fnv1a.c").size = 1 := by decide +kernel
theorem u3 : (unit.elaborated.program.functions.filter fun f => f.attrs == {}).size = 1531 := by decide +kernel
