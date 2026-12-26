/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.DelAccount

/-!
# Tests for `DelQuiet`: the split deletion projected onto the landing's support

- **An own-only run** (`runE`, `sameE`, `walkE`, `quietE`, `frees_E`):
  from `OwnDelSeq`'s open release of `Y` (`0x40`, at `-1`), reached from
  entry (`DelPhaseEntry.cutE₃`), the call starts `Y`'s deletion, frees it
  and exits, an `OwnDelRunOnly` run. `OwnDelRunOnly.eq_final_quiet`, whose
  statement is `OwnDelRunOnly.eq_final`'s (checked below), gives
  `DelSameResult` against the final landing (`OwnRel.final_avail`, the
  cold drop's outcome from `DropPreGlobal.exists_decRefCold`). The same run
  as a walk with no other thread's edge is quiet on any support
  (`QuietCount.of_noenv`), and `DelWalk.quiet` pins the landing's frees:
  `[0x40]` (`frees_E`).
- **Three equal runs, quiet** (`quiet_three`): `DelAccount`'s two walks
  over one trace, the other thread's finish of an outer run read as the
  erase of run `0` or of run `2`. The other thread's edges come after `Y`'s
  free, so the support's one address is empty at each of them and
  `QuietCount` holds vacuously; `DelWalk.quiet` holds over both spines, the
  exit at cursor `0` on one and `1` on the other.
- **A free, then a reuse of the address, quiet** (`reuse_quiet`): the
  other thread allocates and adopts a fresh box at `0x40` after the call's
  free of `Y`. `QuietCount` asks nothing of a lifetime born in the window,
  so it holds; `DelWalk.quiet` concludes `Y`'s entry lifetime is over at the
  exit, while the final heap holds `Y'` at `0x40` and the landing's view
  none.
- **The hand-off, not quiet** (`not_quiet`): on `DelAccountHandoff`'s
  run, against any deletion of the root `0x400` on the entry heap,
  `0x100` is in the support (a field of the root), alive since entry, and
  the other thread's drop of it from `-2` to `-1` changes its heap entry:
  `QuietCount` fails. That run's frees and the atomic drop's are
  DEL-INTERLEAVED's.
-/

namespace LeanObjectModelTests.DelQuiet

open LeanObjectModel
open LeanObjectModelTests.OwnDelSeq
open LeanObjectModelTests.DelAccount
open LeanObjectModelTests.DelPhaseEntry (cutE₃ preE)
open LeanObjectModelTests.RelySteps (box)

private abbrev A : AddrProfile := .aarch64_va48

/-! ## The landing's support -/

/-- `Y` has no fields. -/
theorem edges_Y (x : Nat) : edgesFrom V₁.heap [0x40] x = 0 := by
  rw [edgesFrom_cons, edgesFrom_nil, show V₁.heap 0x40 = some (box (-1)) from rfl]; rfl

/-- The support of `Y`'s deletion is `Y` alone. -/
theorem quietT_Y {x : Nat} (h : quietT V₁.heap [0x40] x = true) : x = 0x40 := by
  simpa [quietT, edges_Y] using h

/-- A spine whose other threads' edges all come after `Y`'s address is
empty is quiet on `Y`'s support. -/
theorem quiet_of_dead {s : RunState} {tr : List RunStep} {sp : List DelEdge}
    (h : ∀ m e i₁, sp[m]? = some (.env e i₁) → (cutAt s tr m).g.V.heap 0x40 = none) :
    QuietCount s tr sp (quietT V₁.heap [0x40]) := by
  intro m e i₁ hm x hx hl
  obtain rfl := quietT_Y hx
  have := liveAt_present hl
  rw [h m e i₁ hm] at this
  simp at this

/-! ## An own-only run -/

section OwnOnly

/-- The call's exit at its run `0`. -/
theorem finE (rd : ByteReader) : OwnDelFinish A tid 0 (σ₅ rd) (σ₆ rd) :=
  .finish (.finish rfl rfl rfl rfl rfl rfl rfl rfl) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The own-only run's trace: the start, `Y`'s free, the exit. -/
def trOnly (rd : ByteReader) : List (DelAct × RunState) :=
  (.start tid 0x40, σ₃ rd) :: [(.free 0 tid 0x40, σ₄ rd)] ++ [(.finish 0 tid, σ₅ rd)]

/-- **The own-only run** (`OwnDelRunOnly`). -/
theorem runE (rd : ByteReader) (hV : V₀.WF A rd) : OwnDelRunOnly A tid 0x40 (σ₃ rd) (trOnly rd) (σ₆ rd) :=
  .run (startY rd hV) (.cons (freeY rd hV) .nil) (finE rd)

/-- **`eq_final_quiet` has `eq_final`'s statement.** -/
example : True := by
  have h₁ := @OwnDelRunOnly.eq_final
  have _h₂ : type_of% h₁ := @OwnDelRunOnly.eq_final_quiet
  trivial

/-- **Against the final landing, the same result** (`eq_final_quiet`):
the landing is available at the open release (`OwnRel.final_avail`), and
the discipline holds there (the cut invariant, `cutE₃`). -/
theorem sameE (rd : ByteReader) (hV : V₀.WF A rd) :
    ∃ sA, OwnRel A tid (fun _ => 0) [] (.final 0x40) (single 0x40) (fun _ => 0) (σ₃ rd) sA ∧
      DelSameResult sA (σ₆ rd) := by
  obtain ⟨_, _, cold⟩ := (preE hV).exists_decRefCold
  obtain ⟨_, hA⟩ := OwnRel.final_avail (hf := fun _ => 0) (W := []) (s := σ₃ rd) (o := box (-1))
    (List.mem_singleton_self _) rfl (by decide) (preE hV) cold (GState.callIdle_nil rfl) rfl
  have hd : DisciplineS (fun _ => False) (fun _ => False) (fun _ => 0) [] (σ₃ rd) := (cutE₃ hV).1
  exact ⟨_, hA, (runE rd hV).eq_final_quiet hA hd⟩

/-- The own-only run after its start, as a walk. -/
def trE' (rd : ByteReader) : List RunStep :=
  [⟨true, fun _ => 0, fun _ => 0, σ₅ rd⟩, ⟨true, fun _ => 0, fun _ => 0, σ₆ rd⟩]

def spE : List DelEdge := [.loop 0 (.free 0 tid 0x40), .finish 0]

theorem walkE (rd : ByteReader) (hV : V₀.WF A rd) :
    DelWalk A [] (fun _ => False) (fun _ => False) tid (fun _ => 0) true 0 (σ₄ rd) (trE' rd) spE :=
  .loop (freeY rd hV) (.finish (finE rd))

/-- The cold drop of `Y` at the open release is a deletion. -/
theorem delE {rd : ByteReader} (hV : V₀.WF A rd) : ∃ F HA, Deletion V₁.heap 0x40 F HA := by
  obtain ⟨_, _, o, ho, hm⟩ := (preE hV).exists_decRefCold
  obtain rfl : o = box (-1) := Option.some.inj (ho.symm.trans rfl)
  have h1 : decRefCold (box (-1)).1.rc = none := by decide
  rw [h1] at hm
  obtain ⟨F, HA, hD, -⟩ := hm
  exact ⟨F, HA, hD⟩

/-- **The quiet corollary on the own-only walk** (`DelWalk.quiet`, quiet
by `QuietCount.of_noenv`). -/
theorem quietE (rd : ByteReader) (hV : V₀.WF A rd) {F : List Nat} {HA : LeanHeap}
    (hD : Deletion V₁.heap 0x40 F HA) :
    QuietCountResult (σ₄ rd) (trE' rd) spE (quietT V₁.heap F) F
      { V₁ with heap := HA, blocks := V₁.blocks.filter fun b => b.1 ∉ F } :=
  (walkE rd hV).quiet (startY rd hV) (preE hV) hD (QuietCount.of_noenv (by simp [spE]))

/-- **The landing frees `Y` alone**: its frees are the walk's. -/
theorem frees_E {rd : ByteReader} (hV : V₀.WF A rd) {F : List Nat} {HA : LeanHeap}
    (hD : Deletion V₁.heap 0x40 F HA) : F = [0x40] :=
  (quietE rd hV hD).1.symm.trans rfl

theorem landingY {rd : ByteReader} (hV : V₀.WF A rd) : ∃ HA, Deletion V₁.heap 0x40 [0x40] HA := by
  obtain ⟨F, HA, hD⟩ := delE hV
  obtain rfl := frees_E hV hD
  exact ⟨HA, hD⟩

end OwnOnly

/-! ## Three equal runs, quiet -/

/-- **Both walks are quiet, with the landing's result** (`DelWalk.quiet`):
the exit at cursor `0` over `spErase0`, at `1` over `spErase2`. -/
theorem quiet_three (rd : ByteReader) (hV : V₀.WF A rd) :
    ∃ HA, QuietCountResult (σ₄ rd) (trThree rd) spErase0 (quietT V₁.heap [0x40]) [0x40]
        { V₁ with heap := HA, blocks := V₁.blocks.filter fun b => b.1 ∉ [0x40] } ∧
      QuietCountResult (σ₄ rd) (trThree rd) spErase2 (quietT V₁.heap [0x40]) [0x40]
        { V₁ with heap := HA, blocks := V₁.blocks.filter fun b => b.1 ∉ [0x40] } ∧
      cursorOf 0 (spErase0.take 4) = 0 ∧ cursorOf 0 (spErase2.take 4) = 1 := by
  obtain ⟨HA, hD⟩ := landingY hV
  have hq0 : QuietCount (σ₄ rd) (trThree rd) spErase0 (quietT V₁.heap [0x40]) :=
    quiet_of_dead fun m e i₁ hm => by
      have hm5 : m < 5 := (List.getElem?_eq_some_iff.mp hm).1
      match m, hm5, hm with
      | 0, _, hm => simp [spErase0] at hm
      | 1, _, _ | 2, _, _ | 3, _, _ | 4, _, _ => rfl
      | _ + 5, h, _ => absurd h (by omega)
  have hq2 : QuietCount (σ₄ rd) (trThree rd) spErase2 (quietT V₁.heap [0x40]) :=
    quiet_of_dead fun m e i₁ hm => by
      have hm5 : m < 5 := (List.getElem?_eq_some_iff.mp hm).1
      match m, hm5, hm with
      | 0, _, hm => simp [spErase2] at hm
      | 1, _, _ | 2, _, _ | 3, _, _ | 4, _, _ => rfl
      | _ + 5, h, _ => absurd h (by omega)
  refine ⟨HA, (walk0 (Ψ := []) (Q := fun _ => False) (P := fun _ => False) rd hV).quiet
      (startY rd hV) (preE hV) hD hq0,
    (walk2 (Ψ := []) (Q := fun _ => False) (P := fun _ => False) rd hV).quiet
      (startY rd hV) (preE hV) hD hq2, by decide, by decide⟩

/-! ## A free, then a reuse of the address, quiet -/

/-- **The reuse is quiet, and the result holds** (`DelWalk.quiet`): `Y`'s
entry lifetime is over at the exit, the landing's view has nothing at
`0x40`, the final heap has `Y'` there. -/
theorem reuse_quiet (rd : ByteReader) (hV : V₀.WF A rd) :
    ∃ HA, QuietCountResult (σ₄ rd) (trR rd) spR (quietT V₁.heap [0x40]) [0x40]
        { V₁ with heap := HA, blocks := V₁.blocks.filter fun b => b.1 ∉ [0x40] } ∧
      HA 0x40 = none ∧ (RunStep.last (σ₄ rd) (trR rd)).g.V.heap 0x40 = some Y' := by
  obtain ⟨HA, hD⟩ := landingY hV
  refine ⟨HA, (walkR (Ψ := []) (Q := fun _ => False) (P := fun _ => False) rd hV).quiet
      (startY rd hV) (preE hV) hD (quiet_of_dead fun m e i₁ hm => ?_),
    hD.freed _ List.mem_cons_self, rfl⟩
  have hm5 : m < 5 := (List.getElem?_eq_some_iff.mp hm).1
  match m, hm5, hm with
  | 0, _, hm => simp [spR] at hm
  | 1, _, _ | 2, _, _ | 3, _, _ | 4, _, _ => rfl
  | _ + 5, h, _ => absurd h (by omega)

end LeanObjectModelTests.DelQuiet

/-! ## The hand-off, not quiet -/

namespace LeanObjectModelTests.DelQuietHandoff

open LeanObjectModel
open LeanObjectModelTests.RelySteps (box)
open LeanObjectModelTests.OwnDelRun (σ m₁ Va R)
open LeanObjectModelTests.DelAccountHandoff (trRest spM)

/-- **The hand-off is not quiet** on the support of any deletion of the
root on the entry heap: `0x100`, a field of the root, alive since entry,
goes from `-2` to `-1` at the other thread's drop (the spine's edge `7`). -/
theorem not_quiet (rd : ByteReader) {F : List Nat} {HA : LeanHeap}
    (hD : Deletion Va.heap 0x400 F HA) :
    ¬ QuietCount (σ (m₁ rd)) (trRest rd) spM (quietT Va.heap F) := fun h => by
  have hT : quietT Va.heap F 0x100 = true := by
    have := edgesFrom_pos_of_mem (H := Va.heap) hD.root_mem
      (show Va.heap 0x400 = some (R (-1)) from rfl) (by decide)
    simp [quietT, this]
  have hl : liveAt (σ (m₁ rd)) (trRest rd) 0x100 7 = some 0 := rfl
  have e : some (box (-1)) = some (box (-2)) := (h 7 .keep 0 rfl 0x100 hT hl).1
  have e' : (some (-1) : Option Int) = some (-2) := congrArg (Option.map fun o : Obj => o.1.rc) e
  exact absurd (Option.some.inj e') (by decide)

end LeanObjectModelTests.DelQuietHandoff
