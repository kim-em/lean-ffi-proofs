/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/

/-!
Closures for the closure fixtures (`closures.c`, the operation rules' third
stage: checked against compiled code), built and applied by code the pinned compiler emits:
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
structure FL where f : List String → Nat
structure FW where f : String × String → String × String
structure FE where f : String ⊕ String → String ⊕ String
structure FD where f : String × String → String × String → String × String
structure FO where f : String → Option String → Option String × String

def clId (_ : Unit) (s : String) : String := s
def clPair (_ : Unit) (s : String) : String × String := (s, s)
def clScal (k : Nat) (s : String) : Nat × String := (k, s)
def clConst (c : String) (s : String) : String × String := (c, s)
def clTwo (_ : Unit) (a b : String) : String × String := (b, a)
def clKeep (c : String) (s : String) : String := if s.isEmpty then c else s
def clSel (c : String) (s : String) : FS := ⟨clKeep (if c.isEmpty then s else c)⟩
def clNest (_ : Unit) (s : String) : (String × String) × String := ((s, s), s)
def clPanic (msg : String) (n : Nat) : Nat := if n == 0 then @panic Nat ⟨0⟩ msg else n
def clLen (_ : Unit) (_ : List String) : Nat := 0
def clSwap (_ : Unit) (p : String × String) : String × String := (p.2, p.1)
def clSnd (_ : Unit) (p : String × String) : String × String := (p.1, p.1)
def clFlip (_ : Unit) (e : String ⊕ String) : String ⊕ String :=
  match e with
  | .inl a => .inr a
  | .inr b => .inl b
def clDel (_ : Unit) (q p : String × String) : String × String :=
  match p with
  | (a, b) => if a.isEmpty then q else (b, a)

-- `x` dead in the `some` branch, its constructor known: the compiler
-- drops it with lean_dec_ref_known (ExplicitRC's addDec)
def clKnown (_ : Unit) (s : String) (x : Option String) : Option String × String :=
  match x with
  | some _ => (none, s)
  | none => (x, s)

@[export lom_mk_id] def mkId (u : Unit) : FS := ⟨clId u⟩
@[export lom_mk_pair] def mkPair (u : Unit) : FP := ⟨clPair u⟩
@[export lom_mk_scal] def mkScal (k : Nat) : FN := ⟨clScal k⟩
@[export lom_mk_const] def mkConst (c : String) : FP := ⟨clConst c⟩
@[export lom_mk_two] def mkTwo (u : Unit) : F2 := ⟨clTwo u⟩
@[export lom_mk_sel] def mkSel (c : String) : G1 := ⟨clSel c⟩
@[export lom_mk_nest] def mkNest (u : Unit) : FQ := ⟨clNest u⟩
@[export lom_mk_panic] def mkPanic (msg : String) : FK := ⟨clPanic msg⟩
@[export lom_mk_len] def mkLen (u : Unit) : FL := ⟨clLen u⟩
@[export lom_mk_swap] def mkSwap (u : Unit) : FW := ⟨clSwap u⟩
@[export lom_mk_snd] def mkSnd (u : Unit) : FW := ⟨clSnd u⟩
@[export lom_mk_flip] def mkFlip (u : Unit) : FE := ⟨clFlip u⟩
@[export lom_mk_del] def mkDel (u : Unit) : FD := ⟨clDel u⟩
@[export lom_mk_known] def mkKnown (u : Unit) : FO := ⟨clKnown u⟩

@[export lom_call_s] def callS (f : FS) (s : String) : String := f.f s
@[export lom_call_p] def callP (f : FP) (s : String) : String × String := f.f s
@[export lom_call_n] def callN (f : FN) (s : String) : Nat × String := f.f s
@[export lom_call_k] def callK (f : FK) (n : Nat) : Nat := f.f n
@[export lom_call_under] def callUnder (f : F2) (a : String) : FP := ⟨f.f a⟩
@[export lom_call_over] def callOver (g : G1) (a b : String) : String := (g.f a).f b
@[export lom_call_q] def callQ (f : FQ) (s : String) : (String × String) × String := f.f s
@[export lom_call_l] def callL (f : FL) (l : List String) : Nat := f.f l
@[export lom_call_w] def callW (f : FW) (p : String × String) : String × String := f.f p
@[export lom_call_e] def callE (f : FE) (e : String ⊕ String) : String ⊕ String := f.f e
@[export lom_call_d] def callD (f : FD) (q p : String × String) : String × String := f.f q p
@[export lom_call_o] def callO (f : FO) (s : String) (x : Option String) : Option String × String :=
  f.f s x
