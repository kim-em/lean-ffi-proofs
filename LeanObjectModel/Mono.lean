/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.Ownership

/-!
# Heap monotonicity of the representations

A representation fact reads only the shapes (tag, `m_other` and body) of
the objects in its footprint (`LeanRepr.Local`), so it holds in every
heap that agrees with its heap there (`LeanRepr.Local.of_agree`). In a
closed heap (`LeanHeap.Closed`, part of `Encodes`) every object of a
footprint is an object of the heap (`Footprint.live`), so a
representation also survives every step that keeps the shapes of the
objects already there, whatever it adds: allocation, publishing a filled
block, and count updates (`LeanRepr.Local.mono`, `LeanRepr.Local.of_extends`,
`LeanRepr.Local.of_set_fresh`, `LeanRepr.Local.publish`).

The root word must be a tagged scalar or an object of the heap: every
object instance requires its object, and a contract's domain asks for
it of every non-scalar argument.
-/

@[expose] public section

namespace LeanObjectModel

/-- In a closed heap, every object of the footprint of a word that is a
tagged scalar or an object of the heap is an object of the heap. -/
theorem Footprint.live {H : LeanHeap} {w a : Nat} (hcl : H.Closed)
    (hw : ¬ IsScalar w → H.Live w) (h : Footprint H w a) : H.Live a := by
  cases h with
  | root h => obtain ⟨rfl, hns⟩ := h; exact hw hns
  | edge _ hb hr => exact hcl _ _ hb _ hr

/-- A representation holds in every heap that agrees with its heap on its
footprint. -/
theorem LeanRepr.Local.of_agree {α : Type} [LeanRepr α] [LeanRepr.Local α] {H H' : LeanHeap}
    {x : α} {w : Nat} (hag : ∀ a, Footprint H w a → H' a = H a) (hx : LeanRepr.boxed H x w) :
    LeanRepr.boxed H' x w :=
  LeanRepr.Local.frame (fun a ha => by unfold SameShape; rw [hag a ha]) hx

/-- **Heap monotonicity**: in a closed heap, a representation at a word
that is a tagged scalar or an object of the heap holds in every heap
that keeps the shape of each object of the heap (its count and `m_cs_sz`
may change, and objects may be added). -/
theorem LeanRepr.Local.mono {α : Type} [LeanRepr α] [LeanRepr.Local α] {H H' : LeanHeap}
    {x : α} {w : Nat} (hcl : H.Closed) (hw : ¬ IsScalar w → H.Live w)
    (hle : ∀ a, H.Live a → SameShape H H' a) (hx : LeanRepr.boxed H x w) :
    LeanRepr.boxed H' x w :=
  LeanRepr.Local.frame (fun a ha => hle a (ha.live hcl hw)) hx

/-- Heap monotonicity for an extension: `H'` holds every object of `H`.
The root must be a tagged scalar or an object of `H`: a local
representation may read that its root holds no object, which filling
it would break. -/
theorem LeanRepr.Local.of_extends {α : Type} [LeanRepr α] [LeanRepr.Local α] {H H' : LeanHeap}
    {x : α} {w : Nat} (hcl : H.Closed) (hw : ¬ IsScalar w → H.Live w)
    (hle : ∀ a o, H a = some o → H' a = some o) (hx : LeanRepr.boxed H x w) :
    LeanRepr.boxed H' x w :=
  LeanRepr.Local.mono hcl hw (fun a ha => by
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp ha
    unfold SameShape; rw [ho, hle a o ho]) hx

/-- Adding an object at an address with none keeps every representation
of a closed heap at a tagged scalar or an object of the heap. -/
theorem LeanRepr.Local.of_set_fresh {α : Type} [LeanRepr α] [LeanRepr.Local α] {H : LeanHeap}
    {x : α} {w p : Nat} {o : Obj} (hcl : H.Closed) (hw : ¬ IsScalar w → H.Live w)
    (hp : H p = none) (hx : LeanRepr.boxed H x w) : LeanRepr.boxed (H.set p o) x w :=
  LeanRepr.Local.of_extends hcl hw (fun a o' ha => by
    have hap : a ≠ p := fun e => by subst e; rw [hp] at ha; cases ha
    simp [LeanHeap.set, hap, ha]) hx

/-- Publishing a filled block (`AllocView.publish`) at an address with no
object keeps every representation of a closed heap at a tagged scalar or
an object of the heap. -/
theorem LeanRepr.Local.publish {α : Type} [LeanRepr α] [LeanRepr.Local α] {V : AllocView}
    {x : α} {w p : Nat} {o : Obj} (hcl : V.heap.Closed) (hw : ¬ IsScalar w → V.heap.Live w)
    (hp : V.heap p = none) (hx : LeanRepr.boxed V.heap x w) :
    LeanRepr.boxed (V.publish p o).heap x w :=
  LeanRepr.Local.of_set_fresh (o := o) hcl hw hp hx

/-- Adding a fresh allocator-backed object (`AllocView.addObj`) keeps every
representation of a closed heap at a tagged scalar or an object of the
heap. -/
theorem LeanRepr.Local.addObj {α : Type} [LeanRepr α] [LeanRepr.Local α] {V : AllocView}
    {x : α} {w p : Nat} {o : Obj} (hcl : V.heap.Closed) (hw : ¬ IsScalar w → V.heap.Live w)
    (hp : V.heap p = none) (hx : LeanRepr.boxed V.heap x w) :
    LeanRepr.boxed (V.addObj p o).heap x w :=
  LeanRepr.Local.of_set_fresh hcl hw hp hx

/-- A count update keeps every representation: no shape changes. -/
theorem LeanRepr.Local.setRc {α : Type} [LeanRepr α] [LeanRepr.Local α] {H : LeanHeap}
    {x : α} {w a : Nat} {rc : Int} (hx : LeanRepr.boxed H x w) :
    LeanRepr.boxed (H.setRc a rc) x w :=
  LeanRepr.Local.frame (fun c _ => by
    unfold SameShape LeanHeap.setRc; split
    · subst c; cases H a <;> rfl
    · rfl) hx

end LeanObjectModel
