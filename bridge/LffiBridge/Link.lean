/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LffiBridge.Statement

/-!
# Linking: the syntactic part of `LeanCImplements.link`

PLAN.md, *One admitted environment per image*: `LeanCImplements.link`
lifts theorems over unit lists that define disjoint symbols, and neither
call nor otherwise reach each other's symbols, to their concatenation.

**What lvcc 00d3b2ff does not give.** The semantic part, that
`C.CImplementsFrom L E Inv sym spec` for a link `L` gives it for a larger
link `L'` (more units, disjoint symbols, every external reference of
`L`'s units resolving in `L'` as in `L`), is a simulation between
`openLTS L E` and `openLTS L' E`, which lvcc does not prove at the pin
or on main (no theorem relates the statements of two `Linked`s). The
generic `link` is therefore not stated here. What is proved:
* here, the parts of the statement that are about the units' syntax:
  the intake and typing conjuncts of a concatenation (`intake_append`,
  `wellTyped_append`), the
  declarations of an external symbol in a link where one unit alone
  declares it (`funDecls_none_split`), and with it the `Defined`
  conjunct;
* in `Examples/Link.lean`, `link` for the fixtures: their proofs (`Exec`
  proofs of the bodies through the call-in bridge) are already
  parametric in the link, so they hold in every larger unit list (FNV-1a
  at any position, SipHash-1-3 first), and in particular for both
  fixtures linked together under the one invariant
  `ConsBelowFn (linkOf units)`.
-/

namespace LeanFFI

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C

/-- The post-intake programs of the units are the link's units. -/
theorem linkOf_units (units : List Embed.Included) : (linkOf units).units = units.map fun u => (intake u).1 := by
  simp [linkOf, VerifiedCC.Main.srcOf]

/-- The intake conjunct of a concatenation. -/
theorem intake_append {A B : List Embed.Included} (hA : ∀ u ∈ A, (intake u).2 = #[])
    (hB : ∀ u ∈ B, (intake u).2 = #[]) : ∀ u ∈ A ++ B, (intake u).2 = #[] := by
  intro u hu
  rcases List.mem_append.mp hu with h | h
  · exact hA u h
  · exact hB u h

/-- The typing conjunct of a concatenation. -/
theorem wellTyped_append {A B : List Embed.Included}
    (hA : ∀ u ∈ A, Check.WellTyped Target.x86_64_linux u.elaborated.program)
    (hB : ∀ u ∈ B, Check.WellTyped Target.x86_64_linux u.elaborated.program) :
    ∀ u ∈ A ++ B, Check.WellTyped Target.x86_64_linux u.elaborated.program := by
  intro u hu
  rcases List.mem_append.mp hu with h | h
  · exact hA u h
  · exact hB u h

/-- The function declarations of `P` with external linkage named `sym`. -/
def extFns (P : Ast.Program) (sym : String) : List FunctionDecl :=
  P.functions.toList.filter fun f => decide (f.linkage = .external) && decide (f.symbol = sym)

theorem symOf_eq_none {u : Nat} {n : String} {l : Linkage} {sym : String} :
    symOf u n l = ⟨none, sym⟩ ↔ l = .external ∧ n = sym := by
  unfold symOf
  split
  · next h => simp [h]
  · next h => simp [h]

/-- **The declarations of an external symbol**: those of each unit, with
its index. -/
theorem funDecls_none (L : Linked) (sym : String) :
    L.funDecls ⟨none, sym⟩ = L.units.zipIdx.flatMap fun x => (extFns x.1 sym).map (x.2, ·) := by
  simp only [Linked.funDecls, Linked.unitsOf, List.flatMap_map]
  congr 1
  funext x
  congr 1
  unfold extFns
  congr 1
  funext f
  simp only [symOf_eq_none, Bool.decide_and]

theorem flatMap_zipIdx_nil {l : List Ast.Program} {sym : String} (h : ∀ Q ∈ l, extFns Q sym = []) (n : Nat) :
    (l.zipIdx n).flatMap (fun x => (extFns x.1 sym).map (x.2, ·)) = [] := by
  induction l generalizing n with
  | nil => rfl
  | cons Q l ih =>
    rw [List.zipIdx_cons, List.flatMap_cons, h Q (List.mem_cons_self ..), List.map_nil, List.nil_append]
    exact ih (fun Q' hQ' => h Q' (List.mem_cons_of_mem _ hQ')) (n + 1)

theorem flatMap_zipIdx_split {pre post : List Ast.Program} {P : Ast.Program} {sym : String}
    (h : ∀ Q ∈ pre ++ post, extFns Q sym = []) (n : Nat) :
    ((pre ++ P :: post).zipIdx n).flatMap (fun x => (extFns x.1 sym).map (x.2, ·)) =
      (extFns P sym).map (n + pre.length, ·) := by
  induction pre generalizing n with
  | nil =>
    rw [List.nil_append, List.zipIdx_cons, List.flatMap_cons,
      flatMap_zipIdx_nil (fun Q hQ => h Q (by simpa using hQ)), List.append_nil]
    rfl
  | cons Q pre ih =>
    rw [List.cons_append, List.zipIdx_cons, List.flatMap_cons, h Q (by simp), List.map_nil, List.nil_append,
      ih (fun Q' hQ' => h Q' (by simp only [List.cons_append, List.mem_cons]; exact .inr hQ')) (n + 1)]
    simp only [List.length_cons]
    rw [show n + 1 + pre.length = n + (pre.length + 1) by omega]

/-- **One unit alone declares the external symbol `sym`**: in the link
of `pre ++ P :: post`, where no unit of `pre` or `post` declares a
function `sym` with external linkage, the declarations of `sym` are
`P`'s, at index `pre.length`. -/
theorem funDecls_none_split {T : Target} {pre post : List Ast.Program} {P : Ast.Program} {pr : Nat → VerifiedCC.C.Profile}
    {sym : String} (h : ∀ Q ∈ pre ++ post, extFns Q sym = []) :
    Linked.funDecls ⟨T, pre ++ P :: post, pr⟩ ⟨none, sym⟩ = (extFns P sym).map (pre.length, ·) := by
  rw [funDecls_none]
  have := flatMap_zipIdx_split (P := P) h 0
  rw [Nat.zero_add] at this
  exact this

/-- `funDefs` from a single declaration with a body. -/
theorem funDefs_of_funDecls {L : Linked} {s : Sym} {u : Nat} {d : FunctionDecl} {body : FunctionBody}
    (h : L.funDecls s = [(u, d)]) (hb : d.body = some body) : L.funDefs s = [(u, d, body)] := by
  simp [Linked.funDefs, h, hb]

/-- `Defined` from a single definition. -/
theorem defined_of_funDefs {L : Linked} {sym : String} {u : Nat} {d : FunctionDecl} {body : FunctionBody}
    (h : L.funDefs ⟨none, sym⟩ = [(u, d, body)]) : Defined L sym := ⟨u, d, body, h⟩

/-- No unit declares an external function `sym`, by evaluation. -/
def noExtFn (units : List Embed.Included) (sym : String) : Bool :=
  units.all fun u => (extFns (intake u).1 sym).isEmpty

theorem extFns_nil_of_noExtFn {units : List Embed.Included} {sym : String} (h : noExtFn units sym = true) :
    ∀ Q ∈ units.map (fun u => (intake u).1), extFns Q sym = [] := by
  intro Q hQ
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hQ
  exact List.isEmpty_iff.mp (List.all_eq_true.mp h u hu)

/-! ### Membership in the link's symbols -/

theorem mem_foldl_dedup {α : Type} [DecidableEq α] (a : α) :
    ∀ (l acc : List α), a ∈ l.foldl (fun acc a => if a ∈ acc then acc else acc ++ [a]) acc ↔ a ∈ acc ∨ a ∈ l
  | [], acc => by simp
  | x :: l, acc => by
    rw [List.foldl_cons, mem_foldl_dedup a l]
    split
    · next hx =>
      simp only [List.mem_cons]
      constructor
      · rintro (h | h)
        · exact .inl h
        · exact .inr (.inr h)
      · rintro (h | rfl | h)
        · exact .inl h
        · exact .inl hx
        · exact .inr h
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro ((h | rfl) | h)
        · exact .inl h
        · exact .inr (.inl rfl)
        · exact .inr (.inr h)
      · rintro (h | rfl | h)
        · exact .inl (.inl h)
        · exact .inl (.inr rfl)
        · exact .inr h

theorem mem_dedup {α : Type} [DecidableEq α] {a : α} {l : List α} : a ∈ dedup l ↔ a ∈ l := by
  unfold dedup
  rw [mem_foldl_dedup]
  simp

/-- A symbol unit 0 contributes is a symbol of the link. -/
theorem mem_syms_cons {T : Target} {P : Ast.Program} {Ps : List Ast.Program} {pr : Nat → VerifiedCC.C.Profile} {s : Sym}
    (h : s ∈ unitSyms 0 P) : s ∈ Linked.syms ⟨T, P :: Ps, pr⟩ := by
  unfold Linked.syms
  rw [mem_dedup, List.zipIdx_cons, List.flatMap_cons]
  exact List.mem_append_left _ h

end LeanFFI
