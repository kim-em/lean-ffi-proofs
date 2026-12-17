/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

/-!
Self-test of `scripts/CheckAxioms.lean`: every declaration here must be
reported. Built only by `scripts/check.sh`, never imported.
-/

public section

namespace AuditProbe

axiom probeAxiom : False

theorem usesAxiom : 1 = 2 := probeAxiom.elim

def probeImpl (n : Nat) : Nat := n

@[implemented_by probeImpl] def probeImplemented (n : Nat) : Nat := n

opaque probeOpaque : Nat

theorem usesSorry : 2 = 3 := by sorry

private def privateImpl (n : Nat) : Nat := n

@[implemented_by privateImpl] private def privateImplemented (n : Nat) : Nat := n

private theorem privateUsesAxiom : 1 = 2 := probeAxiom.elim

theorem usesNative : 10 < 11 := by decide +native

end AuditProbe
