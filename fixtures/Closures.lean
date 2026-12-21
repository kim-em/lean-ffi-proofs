/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/

/-!
Closures for the closure fixtures (`closures.c`, decision 26 b′, stage
3), built and applied by code the pinned compiler emits:
`scripts/closures.sh` compiles this file with `lean -c`. Each closure is
the field of a one-field structure, which the compiler unboxes, so that
a builder returns the closure rather than being eta-expanded into a
function of more arguments; each `call*` applies one through a
`lean_apply_*` call site.
-/

structure FS where f : String → String
structure FP where f : String → String × String
structure FN where f : String → Nat × String
structure F2 where f : String → String → String × String
structure G1 where f : String → FS
structure FK where f : Nat → Nat
structure FQ where f : String → (String × String) × String

def clId (_ : Unit) (s : String) : String := s
def clPair (_ : Unit) (s : String) : String × String := (s, s)
def clScal (k : Nat) (s : String) : Nat × String := (k, s)
def clConst (c : String) (s : String) : String × String := (c, s)
def clTwo (_ : Unit) (a b : String) : String × String := (b, a)
def clKeep (c : String) (s : String) : String := if s.isEmpty then c else s
def clSel (c : String) (s : String) : FS := ⟨clKeep (if c.isEmpty then s else c)⟩
def clNest (_ : Unit) (s : String) : (String × String) × String := ((s, s), s)
def clPanic (msg : String) (n : Nat) : Nat := if n == 0 then @panic Nat ⟨0⟩ msg else n

@[export lom_mk_id] def mkId (u : Unit) : FS := ⟨clId u⟩
@[export lom_mk_pair] def mkPair (u : Unit) : FP := ⟨clPair u⟩
@[export lom_mk_scal] def mkScal (k : Nat) : FN := ⟨clScal k⟩
@[export lom_mk_const] def mkConst (c : String) : FP := ⟨clConst c⟩
@[export lom_mk_two] def mkTwo (u : Unit) : F2 := ⟨clTwo u⟩
@[export lom_mk_sel] def mkSel (c : String) : G1 := ⟨clSel c⟩
@[export lom_mk_nest] def mkNest (u : Unit) : FQ := ⟨clNest u⟩
@[export lom_mk_panic] def mkPanic (msg : String) : FK := ⟨clPanic msg⟩

@[export lom_call_s] def callS (f : FS) (s : String) : String := f.f s
@[export lom_call_p] def callP (f : FP) (s : String) : String × String := f.f s
@[export lom_call_n] def callN (f : FN) (s : String) : Nat × String := f.f s
@[export lom_call_k] def callK (f : FK) (n : Nat) : Nat := f.f n
@[export lom_call_under] def callUnder (f : F2) (a : String) : FP := ⟨f.f a⟩
@[export lom_call_over] def callOver (g : G1) (a b : String) : String := (g.f a).f b
@[export lom_call_q] def callQ (f : FQ) (s : String) : (String × String) × String := f.f s
