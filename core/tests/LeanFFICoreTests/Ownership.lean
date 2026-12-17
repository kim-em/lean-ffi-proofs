/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanFFICore

/-!
# `rc_balance` on small heaps
-/

namespace LeanFFICoreTests

open LeanFFI

/-- One object, a constructor with no fields, with count 2. -/
def h₁ : LeanHeap := LeanHeap.ofList [(16, (⟨2, 0, 0, 0⟩, .ctor [] []))]

/-- Dropping one of two references: 2 → 1. -/
example (ext : Nat → Nat) (hS : RCSoundMT h₁ ext) (hcl : h₁.Closed) :
    RCBalanced h₁ (h₁.setRc 16 1) (single 16) (fun _ => 0) := by
  unfold h₁ at *
  rc_balance

/-- A constructor with one field, the only reference to an object with
count 2. -/
def h₂ : LeanHeap := LeanHeap.ofList
  [(16, (⟨1, 0, 0, 0⟩, .ctor [32] [])), (32, (⟨2, 0, 0, 0⟩, .ctor [] []))]

/-- Freeing the parent decrements the child: 2 → 1. -/
example (ext : Nat → Nat) (hS : RCSoundMT h₂ ext) (hcl : h₂.Closed) (h16 : 1 ≤ ext 16) :
    RCBalanced h₂ ((h₂.erase 16).setRc 32 1) (single 16) (fun _ => 0) := by
  unfold h₂ at *
  rc_balance freed [16]

/-- A chain whose objects each have count 1. -/
def h₃ : LeanHeap := LeanHeap.ofList
  [(16, (⟨1, 0, 0, 0⟩, .ctor [32, 5] [])), (32, (⟨1, 0, 0, 0⟩, .ctor [48] [])),
    (48, (⟨1, 0, 0, 0⟩, .array 2 [64, 64])), (64, (⟨3, 0, 0, 0⟩, .sarray 0 []))]

/-- `rc_closure` finds the path 16 → 32 → 48. -/
example : DeletionClosure h₃ (single 16) 48 := by
  unfold h₃
  rc_closure [16, 32, 48]

-- `rc_balance` splits on every address of both heaps; four objects take more
-- than the default budget.
set_option maxHeartbeats 1000000 in
/-- Dropping the head frees the chain; the shared leaf loses two
references, 3 → 1. -/
example (ext : Nat → Nat) (hS : RCSoundMT h₃ ext) (hcl : h₃.Closed) (h16 : 1 ≤ ext 16) :
    RCBalanced h₃ (((h₃.erase 16).erase 32).erase 48 |>.setRc 64 1) (single 16)
      (fun _ => 0) := by
  unfold h₃ at *
  rc_balance freed [16, 32, 48]

/-- Allocating a constructor that holds a new reference to an existing
object: 2 → 3, and the result's count is the reference returned. -/
example (ext : Nat → Nat) (hS : RCSoundMT h₁ ext) (hcl : h₁.Closed) :
    RCBalanced h₁ ((h₁.setRc 16 3).set 48 (⟨1, 0, 0, 0⟩, .ctor [16, 1] [])) (fun _ => 0)
      (single 48) := by
  unfold h₁ at *
  rc_balance new [48]

/-- A symbolic single-threaded count: `n + 2` → `n + 1`. -/
example (n : Nat) (ext : Nat → Nat)
    (hS : RCSoundMT (LeanHeap.ofList [(16, (⟨n + 2, 0, 0, 0⟩, .ctor [] []))]) ext)
    (hcl : (LeanHeap.ofList [(16, (⟨n + 2, 0, 0, 0⟩, .ctor [] []))]).Closed) :
    RCBalanced (LeanHeap.ofList [(16, (⟨n + 2, 0, 0, 0⟩, .ctor [] []))])
      ((LeanHeap.ofList [(16, (⟨n + 2, 0, 0, 0⟩, .ctor [] []))]).setRc 16 (n + 1))
      (single 16) (fun _ => 0) := by
  rc_balance

/-- A multi-threaded count, stored negated: −3 → −2. -/
example (ext : Nat → Nat)
    (hS : RCSoundMT (LeanHeap.ofList [(16, (⟨-3, 0, 0, 0⟩, .ctor [] []))]) ext)
    (hcl : (LeanHeap.ofList [(16, (⟨-3, 0, 0, 0⟩, .ctor [] []))]).Closed) :
    RCBalanced (LeanHeap.ofList [(16, (⟨-3, 0, 0, 0⟩, .ctor [] []))])
      ((LeanHeap.ofList [(16, (⟨-3, 0, 0, 0⟩, .ctor [] []))]).setRc 16 (-2))
      (single 16) (fun _ => 0) := by
  rc_balance

/-- A persistent object is untouched by a drop. -/
example (ext : Nat → Nat)
    (hS : RCSoundMT (LeanHeap.ofList [(16, (⟨0, 0, 0, 0⟩, .ctor [] []))]) ext)
    (hcl : (LeanHeap.ofList [(16, (⟨0, 0, 0, 0⟩, .ctor [] []))]).Closed) :
    RCBalanced (LeanHeap.ofList [(16, (⟨0, 0, 0, 0⟩, .ctor [] []))])
      (LeanHeap.ofList [(16, (⟨0, 0, 0, 0⟩, .ctor [] []))]) (single 16) (fun _ => 0) := by
  rc_balance

/-- `rc_balance` does not prove a wrong count: 2 → 0 for one dropped
reference. -/
example (ext : Nat → Nat) (_hS : RCSoundMT h₁ ext) (_hcl : h₁.Closed) :
    True := by
  fail_if_success
    have : RCBalanced h₁ (h₁.setRc 16 0) (single 16) (fun _ => 0) := by
      unfold h₁ at *
      rc_balance
  trivial

end LeanFFICoreTests
