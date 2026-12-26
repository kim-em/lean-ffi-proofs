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
- **Another thread's edge while `Y` is live, quiet** (`walkZ`, `liveZ`,
  `writesZ`, `quietZ`, `quiet_live`): from the same cut after the call's
  start, another thread starts `Z`'s deletion (`EnvStepX.del`, a push, the
  call's run moved to `1`) while `Y` holds its entry lifetime, so
  `quiet_of_dead` does not apply there; the edge puts `0x80`, outside the
  support, on the deletion set. `QuietCount` holds, `Y`'s heap entry,
  membership of `D` and blocks kept at the edge, and `DelWalk.quiet` holds.
- **An own-only deletion with a skipped child: the ledger on the support**
  (`DelQuietSkip`: `walkK`, `runK`, `landK`, `ledgerK`, `sameK`): from
  `DelPhase`'s open release of the shared root `R` (`cut₀`, reached from an
  idle entry in `DelAccountHandoff`), the call skips the persistent and the
  frozen child, the frozen one's skipped drop recorded, tests and adds at
  `0xC0` and at `0x100`, frees `R` and exits. The landing frees `R` alone.
  The ledger's rows about the support go from none at the open release to
  `.skippedDrop 0x80` at the exit, and `DelWalk.quiet_ledger` gives the
  landing's skips about the support as that row, up to order;
  `eq_final_quiet` gives `DelSameResult`.
- **The hand-off, not quiet** (`not_quiet`, `not_mem_100`, `not_result`,
  `handoff_not_quiet`): on `DelAccountHandoff`'s run, against the atomic
  landing at the open release (a deletion of the root `0x400`, `delM`),
  `0x100` is in the support (a field of the root), alive since entry, and
  the other thread's drop of it from `-2` to `-1` changes its heap entry:
  `QuietCount` fails. And the conclusion fails with it: the call frees
  `0x100` (`frees_M`), the landing keeps it (at `-2`, one reference from the
  root, `Deletion.order`), so no view makes `QuietCountResult` hold.
-/

namespace LeanObjectModelTests.DelQuiet

open LeanObjectModel
open LeanObjectModelTests.OwnDelSeq
open LeanObjectModelTests.DelAccount
open LeanObjectModelTests.DelPhaseEntry (cutE₃ preE)
open LeanObjectModelTests.RelySteps (box setRcBytes setRcBytes_writes)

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
example : type_of% @OwnDelRunOnly.eq_final := OwnDelRunOnly.eq_final_quiet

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
      | _ + 5, _, _ => omega
  have hq2 : QuietCount (σ₄ rd) (trThree rd) spErase2 (quietT V₁.heap [0x40]) :=
    quiet_of_dead fun m e i₁ hm => by
      have hm5 : m < 5 := (List.getElem?_eq_some_iff.mp hm).1
      match m, hm5, hm with
      | 0, _, hm => simp [spErase2] at hm
      | 1, _, _ | 2, _, _ | 3, _, _ | 4, _, _ => rfl
      | _ + 5, _, _ => omega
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
  | 0, _, hm | 4, _, hm => simp [spR] at hm
  | 1, _, _ | 2, _, _ | 3, _, _ => rfl
  | _ + 5, _, _ => omega

/-! ## Another thread's edge while `Y` is live, quiet -/

section LiveEnv

variable {Ψ : RetPolicy} {Q P : Nat → Prop} {cw : Nat → Prop}

/-- After the other thread's start of `Z` at `σ₄`, `Y` still present:
`Z`'s run pushed, the call's run at `1`. -/
def ζ₁ (rd : ByteReader) : RunState :=
  ⟨⟨V₁, setRcBytes rd 0, fun q => held₄ q - single 0x80 q, [], [0x80, 0x40],
      [⟨some (0x80, 0), [], none⟩, ⟨some (0x40, 0), [], none⟩, e], [], [], [], []⟩, mine₁,
    fun _ => False, fun _ => False, none⟩

/-- After the call's free of `Y`, at its run `1`. -/
def ζ₂ (rd : ByteReader) : RunState :=
  ⟨⟨V₂, setRcBytes rd 0, fun q => held₄ q - single 0x80 q, [], [0x80],
      [⟨some (0x80, 0), [], none⟩, e, e], [], [], [], []⟩, mine₁,
    fun _ => False, fun _ => False, none⟩

/-- After the call's exit at `1`. -/
def ζ₃ (rd : ByteReader) : RunState :=
  ⟨⟨V₂, setRcBytes rd 0, fun q => held₄ q - single 0x80 q, [], [0x80],
      [⟨some (0x80, 0), [], none⟩, e], [], [], [], []⟩, mine₁,
    fun _ => False, fun _ => False, none⟩

/-- `Z`'s count word at `σ₄`: the start's write of `Y`'s word is apart. -/
theorem cwZ₁ {rd : ByteReader} (hV : V₀.WF A rd) : CountWordAt A V₁ (setRcBytes rd 0) 0x80 := by
  obtain ⟨o, ho, h1, h2, h3, h4, h5⟩ := (wf₁ hV).countWordAt (c := 0x80) rfl
  refine ⟨o, ho, h1, h2, fun i hi => ?_, h4, h5⟩
  rw [setRcBytes_writes rd 0 _ (.inr (by omega))]
  exact h3 i hi

/-- **The other thread starts `Z`'s deletion while `Y` is live**
(`DelStepAt.start`). -/
theorem startZ₄ (rd : ByteReader) (hV : V₀.WF A rd) :
    DelStepAt A (.start tE 0x80) (single 0x80) (σ₄ rd).g (ζ₁ rd).g :=
  .start (a := 0x80) (o := box 1) rfl (show 0x80 ∉ [0x40] by decide) (fun _ _ => ⟨nofun, nofun⟩)
    (by decide) held₄Z (fun _ h => by cases h) (fun _ => rfl) (cwZ₁ hV)
    ⟨16, show (0x80, 16) ∈ V₁.blocks by decide⟩ rfl (fun _ _ => rfl) (fun h => absurd rfl h)
    (fun _ => rfl) rfl rfl rfl rfl rfl

/-- The same as another thread's edge (`EnvStepX.del`, `OtherStepT`). -/
theorem envStartZ₄ (rd : ByteReader) (hV : V₀.WF A rd) :
    OtherStepT A Ψ Q P tid cw (fun _ => 0) (single 0x80) (fun _ => 0) (σ₄ rd) (ζ₁ rd) :=
  envT (.del (startZ₄ rd hV).toDelStep rfl rfl rfl rfl) rfl rfl rfl rfl rfl rfl rfl mine₁_zero
    single_le_held₄ (fun _ h => h) (fun _ h => h) rfl rfl
    (fun x h => absurd h (quiet rfl rfl x)) fun _ _ h => h

/-- **The call frees `Y`** at its run `1`. -/
theorem freeY₁ (rd : ByteReader) (hV : V₀.WF A rd) :
    OwnDelLoop A tid 1 (.free 1 tid 0x40) (ζ₁ rd) (ζ₂ rd) :=
  .step rfl rfl rfl
    (.free (k := 0) (r := ⟨some (0x40, 0), [], none⟩) (o := box (-1)) rfl rfl rfl rfl rfl
      ⟨(hV.1.objAt (show V₀.heap 0x40 = some (box (-1)) from rfl)).2.1, fun _ => headY hV, trivial⟩
      ⟨16, show (0x40, 16) ∈ V₁.blocks by decide⟩ (fun _ _ => ⟨nofun, nofun⟩)
      ⟨box (-1), 16, rfl, show (0x40, 16) ∈ V₁.blocks by decide, rfl, fun _ _ => rfl⟩
      rfl rfl rfl rfl rfl)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem finZ (rd : ByteReader) : OwnDelFinish A tid 1 (ζ₂ rd) (ζ₃ rd) :=
  .finish (.finish rfl rfl rfl rfl rfl rfl rfl rfl) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The trace from the cut after the call's start: the other thread's start
of `Z`, the call's free of `Y`, its exit. -/
def trZ (rd : ByteReader) : List RunStep :=
  [⟨false, single 0x80, fun _ => 0, ζ₁ rd⟩, ⟨true, fun _ => 0, fun _ => 0, ζ₂ rd⟩,
    ⟨true, fun _ => 0, fun _ => 0, ζ₃ rd⟩]

def spZ : List DelEdge := [.env .push 1, .loop 1 (.free 1 tid 0x40), .finish 1]

/-- **The walk.** -/
theorem walkZ (rd : ByteReader) (hV : V₀.WF A rd) :
    DelWalk A Ψ Q P tid (fun _ => 0) true 0 (σ₄ rd) (trZ rd) spZ :=
  .env ⟨_, envStartZ₄ (cw := fun _ => False) rd hV⟩
    (rf _ _ rfl rfl rfl rfl (by simp [σ₄, e]) (by simp [ζ₁, e])) ⟨_, rfl⟩ rfl <|
  .loop (freeY₁ rd hV) <|
  .finish (finZ rd)

/-- **`Y` is live at the other thread's edge, with its entry lifetime**:
present at the edge's pre-cut, so `quiet_of_dead`'s premise fails there. -/
theorem liveZ (rd : ByteReader) :
    liveAt (σ₄ rd) (trZ rd) 0x40 0 = some 0 ∧
      (cutAt (σ₄ rd) (trZ rd) 0).g.V.heap 0x40 = some (box (-1)) ∧
      ¬ ∀ m e i₁, spZ[m]? = some (.env e i₁) → (cutAt (σ₄ rd) (trZ rd) m).g.V.heap 0x40 = none :=
  ⟨rfl, rfl, fun h => by have := h 0 .push 1 rfl; cases this⟩

/-- **The other thread's edge starts the deletion of `Z`, outside the
support**: heap, blocks and bytes kept, it consumes its reference, puts `Z`
(`0x80`, not in the support) on the deletion set and pushes its run. -/
theorem writesZ (rd : ByteReader) :
    quietT V₁.heap [0x40] 0x80 = false ∧
      (cutAt (σ₄ rd) (trZ rd) 1).g.D = 0x80 :: (cutAt (σ₄ rd) (trZ rd) 0).g.D ∧
      (cutAt (σ₄ rd) (trZ rd) 1).g.dels =
        ⟨some (0x80, 0), [], none⟩ :: (cutAt (σ₄ rd) (trZ rd) 0).g.dels :=
  ⟨by simp [quietT, edges_Y], rfl, rfl⟩

/-- **Quiet, with the support live** (`QuietCount`, not by
`quiet_of_dead`): at the other thread's edge `Y` keeps its heap entry, its
membership of `D` and its blocks. -/
theorem quietZ (rd : ByteReader) : QuietCount (σ₄ rd) (trZ rd) spZ (quietT V₁.heap [0x40]) := by
  intro m e i₁ hm x hx _
  obtain rfl := quietT_Y hx
  match m, hm with
  | 0, _ => exact ⟨rfl, show 0x40 ∈ [0x80, 0x40] ↔ 0x40 ∈ [0x40] by decide, fun _ => Iff.rfl⟩
  | 1, hm | 2, hm => simp [spZ] at hm
  | _ + 3, hm => simp [spZ] at hm

/-- **The quiet corollary with the support live at another thread's edge**
(`DelWalk.quiet`): against the landing at the open release. -/
theorem quiet_live (rd : ByteReader) (hV : V₀.WF A rd) :
    ∃ HA, QuietCountResult (σ₄ rd) (trZ rd) spZ (quietT V₁.heap [0x40]) [0x40]
        { V₁ with heap := HA, blocks := V₁.blocks.filter fun b => b.1 ∉ [0x40] } := by
  obtain ⟨HA, hD⟩ := landingY hV
  exact ⟨HA, (walkZ (Ψ := []) (Q := fun _ => False) (P := fun _ => False) rd hV).quiet
    (startY rd hV) (preE hV) hD (quietZ rd)⟩

end LiveEnv

end LeanObjectModelTests.DelQuiet

/-! ## The hand-off, not quiet -/

namespace LeanObjectModelTests.DelQuietHandoff

open LeanObjectModel
open LeanObjectModelTests.RelySteps (box)
open LeanObjectModelTests.GlobalInv (mem_of_lookup)
open LeanObjectModelTests.OwnDelRun (tid σ m₀ m₁ Va R ownStartM)
open LeanObjectModelTests.DelPhase (pre₀)
open LeanObjectModelTests.DelAccountHandoff (trRest spM walkM)

private abbrev A : AddrProfile := .aarch64_va48

/-- The entry heap's addresses. -/
def domM : List Nat := [0x400, 0x40, 0x80, 0xC0, 0x100]

theorem mem_domM {b : Nat} {o : Obj} (h : Va.heap b = some o) : b ∈ domM :=
  List.mem_map_of_mem (f := Prod.fst) (mem_of_lookup (l := OwnDelRun.lM (-1) OwnDelRun.SD1 (-2)) h)

/-- **The landing at the open release is a deletion** (the cold drop's
outcome, `DropPreGlobal.exists_decRefCold`, at `DelPhase.pre₀`). -/
theorem delM {rd : ByteReader} (hV : Va.WF A rd) : ∃ F HA, Deletion Va.heap 0x400 F HA := by
  obtain ⟨_, _, o, ho, hm⟩ := (pre₀ hV).exists_decRefCold
  obtain rfl : o = R (-1) := Option.some.inj (ho.symm.trans rfl)
  have h1 : decRefCold (R (-1)).1.rc = none := by decide
  rw [h1] at hm
  obtain ⟨F, HA, hD, -⟩ := hm
  exact ⟨F, HA, hD⟩

/-- **The landing keeps `0x100`**: at `-2`, one reference from the root,
the only one on the entry heap, leaves it at `-1` (`Deletion.order`). -/
theorem not_mem_100 {F : List Nat} {HA : LeanHeap} (hD : Deletion Va.heap 0x400 F HA) :
    0x100 ∉ F := fun hm => by
  obtain ⟨i, hi, hFi⟩ := List.getElem_of_mem hm
  obtain ⟨o, ho, hdec⟩ := hD.order i hi
  rw [hFi] at ho hdec
  obtain rfl : o = box (-2) := Option.some.inj (ho.symm.trans rfl)
  have hle : edgesFrom Va.heap (F.take i) 0x100 ≤ 1 :=
    Nat.le_trans (edgesFrom_le_of_sub (H := Va.heap) (hD.nodup.sublist (List.take_sublist i F))
      (by decide) (fun b hb => (hD.mem_live (List.mem_of_mem_take hb)).elim fun _ h => mem_domM h)
      0x100) (by decide)
  have hne : ∀ n, n ≤ 1 → decN (box (-2)).1.rc n ≠ none := by decide
  exact hne _ hle (by simpa using hdec)

/-- The call's frees on the hand-off: the root and `0x100`. -/
theorem frees_M : (spineActs spM).filterMap DelAct.freeOf? = [0x400, 0x100] := rfl

/-- **The hand-off is not quiet** on the support of any deletion of the
root on the entry heap: `0x100`, a field of the root, alive since entry,
goes from `-2` to `-1` at the other thread's drop (the spine's edge `7`). -/
theorem not_quiet (rd : ByteReader) {F : List Nat} {HA : LeanHeap}
    (hD : Deletion Va.heap 0x400 F HA) :
    ¬ QuietCount (σ (m₁ rd)) (trRest rd) spM (quietT Va.heap F) := fun h => by
  have hT : quietT Va.heap F 0x100 = true := by
    have := edgesFrom_pos_of_mem (H := Va.heap) (a := 0x100) hD.root_mem
      (show Va.heap 0x400 = some (R (-1)) from rfl) (by decide)
    simp [quietT, this]
  have hl : liveAt (σ (m₁ rd)) (trRest rd) 0x100 7 = some 0 := rfl
  have e : some (box (-1)) = some (box (-2)) := (h 7 .keep 0 rfl 0x100 hT hl).1
  have e' : (some (-1) : Option Int) = some (-2) := congrArg (Option.map fun o : Obj => o.1.rc) e
  exact absurd (Option.some.inj e') (by decide)

/-- **Without the quiet premise, the conclusion fails**: the call frees
`0x100`, the landing does not, so no view makes `QuietCountResult` hold. -/
theorem not_result (rd : ByteReader) {F : List Nat} {HA : LeanHeap}
    (hD : Deletion Va.heap 0x400 F HA) (VA : AllocView) :
    ¬ QuietCountResult (σ (m₁ rd)) (trRest rd) spM (quietT Va.heap F) F VA := fun h =>
  not_mem_100 hD (by rw [← h.1, frees_M]; simp)

/-- **The hand-off against its landing**: every premise of `DelWalk.quiet`
but `QuietCount` holds (the split start, the walk to the exit, the drop's
domain, the landing's deletion; `(σ (m₀ rd)).g.V` is `Va` by definition),
the landing keeps `0x100`, the run is not quiet on the landing's support,
and the quiet corollary's conclusion fails there. -/
theorem handoff_not_quiet {rd : ByteReader} (hV : Va.WF A rd) :
    OwnDelStart A tid 0x400 (single 0x400) (fun _ => 0) (σ (m₀ rd)) (σ (m₁ rd)) ∧
    DelWalk A [] (fun _ => False) (fun _ => False) tid (fun _ => 0) true 0 (σ (m₁ rd)) (trRest rd)
      spM ∧
    DropPreGlobal A (σ (m₀ rd)).g.held (single 0x400) (σ (m₀ rd)).g.L (σ (m₀ rd)).g.D 0x400
      (σ (m₀ rd)).g.V (σ (m₀ rd)).g.rd ∧
    ∃ F HA, Deletion Va.heap 0x400 F HA ∧ 0x100 ∉ F ∧
      ¬ QuietCount (σ (m₁ rd)) (trRest rd) spM (quietT Va.heap F) ∧
      ∀ VA, ¬ QuietCountResult (σ (m₁ rd)) (trRest rd) spM (quietT Va.heap F) F VA := by
  obtain ⟨F, HA, hD⟩ := delM hV
  exact ⟨ownStartM hV, walkM hV, pre₀ hV, F, HA, hD, not_mem_100 hD, not_quiet rd hD,
    not_result rd hD⟩

end LeanObjectModelTests.DelQuietHandoff

/-! ## An own-only deletion with a skipped child: the ledger on the support -/

namespace LeanObjectModelTests.DelQuietSkip

open LeanObjectModel
open LeanObjectModelTests.GlobalInv (heldOf)
open LeanObjectModelTests.RelySteps (box)
open LeanObjectModelTests.OwnDelRun
open LeanObjectModelTests.DelPhase (cut₀ pre₀)

private abbrev A : AddrProfile := .aarch64_va48

/-- The count the call's add leaves at `0xC0`, from `LEAN_RC_STICKY_DROP + 1`
with no other thread's increment between. -/
def S2 : Int := SD1 + 1

def Vg : AllocView := VM (-1) S2 (-2)
def Vh : AllocView := VM (-1) S2 (-1)
def Vi : AllocView := Vh.freeObj 0x400

def rdA (rd : ByteReader) : ByteReader := wr (rd₁ rd) 0xC0 (rcBytes S2)
def rdB (rd : ByteReader) : ByteReader := wr (rdA rd) 0x100 (rcBytes (-1))

/-- After the call's add at `0xC0`, the record closed. -/
def n₅ (rd : ByteReader) : GState :=
  ⟨Vg, rdA rd, heldOf hA, L₃, [0x400], [⟨some (0x400, 3), [], none⟩], [], [], [], []⟩
/-- After the test of `0x100` at `-2`. -/
def n₆ (rd : ByteReader) : GState :=
  ⟨Vg, rdA rd, heldOf hA, L₃, [0x400], [⟨some (0x400, 3), [], some (tid, 0x100)⟩], [], [], [], []⟩
/-- After the add at `0x100`: `-2` to `-1`. -/
def n₇ (rd : ByteReader) : GState :=
  ⟨Vh, rdB rd, heldOf hA, L₄, [0x400], [⟨some (0x400, 4), [], none⟩], [], [], [], []⟩
/-- After the root's free: its stale entries filtered, the skipped drop left. -/
def n₈ (rd : ByteReader) : GState :=
  ⟨Vi, rdB rd, heldOf hA, L₅, [], [⟨none, [], none⟩], [], [], [], []⟩
/-- After the exit. -/
def n₉ (rd : ByteReader) : GState :=
  ⟨Vi, rdB rd, heldOf hA, L₅, [], [], [], [], [], []⟩

/-- `decide` on a goal about these states, their fields unfolded. -/
syntax "qkdec" : tactic
macro_rules
  | `(tactic| qkdec) => `(tactic| first
    | (dsimp only [m₀, m₁, m₂, m₃, m₄, n₅, n₆, n₇, n₈, n₉, σ]; decide)
    | decide)

section
variable {rd : ByteReader} (hV : Va.WF A rd)
include hV

theorem hWa : (VM 0 S2 (-2)).WF A (rdA rd) :=
  (hW₁ hV).rcUpdate (f := fun _ => S2) (rcUpd (o := box SD1) rfl rfl
    (by show VM 0 S2 (-2) = (⟨(HM 0 SD1 (-2)).setRc 0xC0 S2, [], blocksM⟩ : AllocView); rw [setRc_2]; rfl))
    fun _ _ => by decide

/-- **The add commits at `LEAN_RC_STICKY_DROP + 1`**, the record closed. -/
theorem commitA : DelStepAt A (.commit 0 tid 0x400 2 0xC0) (fun _ => 0) (m₄ rd) (n₅ rd) :=
  .commit (r := ⟨some (0x400, 2), [], some (tid, 0xC0)⟩) (o := R (-1)) (ow := box SD1) rfl rfl rfl
    rfl (by qkdec) rfl (by qkdec) (by qkdec) (cwM ((hW₁ hV).countWordAt rfl) (by qkdec))
    (apartM (hW₁ hV) rfl)
    (rcUpd (o := box SD1) rfl rfl
      (by show VM (-1) S2 (-2) = (⟨(HM (-1) SD1 (-2)).setRc 0xC0 S2, [], blocksM⟩ : AllocView)
          rw [setRc_2]; rfl))
    rfl rfl rfl rfl rfl

/-- **The test of `0x100` at `-2`.** -/
theorem checkB : DelStepAt A (.check 0 tid 0x400 3 0x100 (-2)) (fun _ => 0) (n₅ rd) (n₆ rd) :=
  .check (r := ⟨some (0x400, 3), [], none⟩) (o := R (-1)) (ow := box (-2)) rfl rfl rfl rfl
    (by qkdec) (scanR (wfR hV) (((hWa hV).1.objAt rfl).delScanRead 3)) rfl
    (cwM ((hWa hV).countWordAt rfl) (by qkdec)) (by qkdec) ⟨box (-2), rfl, rfl⟩ (by qkdec)
    (by qkdec) (by qkdec) (by simp [n₅, GState.releasers, DelRun.releaser?]) rfl rfl rfl rfl rfl rfl rfl

/-- **The add commits at `-2`**: `-1`, the record closed. -/
theorem commitB : DelStepAt A (.commit 0 tid 0x400 3 0x100) (fun _ => 0) (n₆ rd) (n₇ rd) :=
  .commit (r := ⟨some (0x400, 3), [], some (tid, 0x100)⟩) (o := R (-1)) (ow := box (-2)) rfl rfl rfl
    rfl (by qkdec) rfl (by qkdec) (by qkdec) (cwM ((hWa hV).countWordAt rfl) (by qkdec))
    (apartM (hWa hV) rfl)
    (rcUpd (o := box (-2)) rfl rfl
      (by show VM (-1) S2 (-1) = (⟨(HM (-1) S2 (-2)).setRc 0x100 (-1), [], blocksM⟩ : AllocView)
          rw [setRc_3]; rfl))
    rfl rfl rfl rfl rfl

/-- **The root freed**, its slots done. -/
theorem freeB : DelStepAt A (.free 0 tid 0x400) (fun _ => 0) (n₇ rd) (n₈ rd) :=
  .free (k := 4) (r := ⟨some (0x400, 4), [], none⟩) (o := R (-1)) rfl rfl rfl rfl (by qkdec)
    (by unfold DelFreeRead; exact ⟨wfR hV, fun h => absurd h (by qkdec), trivial⟩)
    ⟨40, List.mem_cons_self⟩ (fun _ _ => ⟨nofun, nofun⟩)
    ⟨R (-1), 40, rfl, List.mem_cons_self, rfl, fun _ _ => rfl⟩ rfl (by qkdec) (by qkdec) rfl rfl

end

theorem finishB {rd : ByteReader} : DelStepAt A (.finish 0 tid) (fun _ => 0) (n₈ rd) (n₉ rd) :=
  .finish rfl rfl rfl rfl rfl rfl rfl rfl

theorem finK {rd : ByteReader} : OwnDelFinish A tid 0 (σ (n₈ rd)) (σ (n₉ rd)) :=
  .finish finishB ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The own-only run's trace after its start. -/
def trK (rd : ByteReader) : List RunStep :=
  [⟨true, fun _ => 0, fun _ => 0, σ (m₂ rd)⟩, ⟨true, fun _ => 0, fun _ => 0, σ (m₃ rd)⟩,
    ⟨true, fun _ => 0, fun _ => 0, σ (m₄ rd)⟩, ⟨true, fun _ => 0, fun _ => 0, σ (n₅ rd)⟩,
    ⟨true, fun _ => 0, fun _ => 0, σ (n₆ rd)⟩, ⟨true, fun _ => 0, fun _ => 0, σ (n₇ rd)⟩,
    ⟨true, fun _ => 0, fun _ => 0, σ (n₈ rd)⟩, ⟨true, fun _ => 0, fun _ => 0, σ (n₉ rd)⟩]

def spK : List DelEdge :=
  [.loop 0 (.skip 0 tid 0x400 0 0x40 0), .loop 0 (.skip 0 tid 0x400 1 0x80 SD),
    .loop 0 (.check 0 tid 0x400 2 0xC0 SD1), .loop 0 (.commit 0 tid 0x400 2 0xC0),
    .loop 0 (.check 0 tid 0x400 3 0x100 (-2)), .loop 0 (.commit 0 tid 0x400 3 0x100),
    .loop 0 (.free 0 tid 0x400), .finish 0]

/-- **The walk**, from the cut after the call's split start (`ownStartM`)
at `DelPhase`'s open release of `R` (`cut₀`, which
`DelAccountHandoff.seqCheckR` reaches from an idle entry): the two skips, the frozen
one's skipped drop recorded; the tests and adds at `0xC0` and `0x100`; the
root's free; the exit. -/
theorem walkK {rd : ByteReader} (hV : Va.WF A rd) :
    DelWalk A [] (fun _ => False) (fun _ => False) tid (fun _ => 0) true 0 (σ (m₁ rd)) (trK rd) spK :=
  .loop (loopM rfl rfl rfl (skipP hV) rfl rfl rfl rfl) <|
  .loop (loopM rfl rfl rfl (skipF hV) rfl rfl rfl rfl) <|
  .loop (loopM rfl rfl rfl (checkS hV) rfl rfl rfl rfl) <|
  .loop (loopM rfl rfl rfl (commitA hV) rfl rfl rfl rfl) <|
  .loop (loopM rfl rfl rfl (checkB hV) rfl rfl rfl rfl) <|
  .loop (loopM rfl rfl rfl (commitB hV) rfl rfl rfl rfl) <|
  .loop (loopM rfl rfl rfl (freeB hV) rfl rfl rfl rfl) <|
  .finish finK

/-- **The same run, own-only** (`OwnDelRunOnly`). -/
theorem runK {rd : ByteReader} (hV : Va.WF A rd) :
    OwnDelRunOnly A tid 0x400 (σ (m₀ rd))
      ((.start tid 0x400, σ (m₀ rd)) ::
        [(.skip 0 tid 0x400 0 0x40 0, σ (m₁ rd)), (.skip 0 tid 0x400 1 0x80 SD, σ (m₂ rd)),
          (.check 0 tid 0x400 2 0xC0 SD1, σ (m₃ rd)), (.commit 0 tid 0x400 2 0xC0, σ (m₄ rd)),
          (.check 0 tid 0x400 3 0x100 (-2), σ (n₅ rd)), (.commit 0 tid 0x400 3 0x100, σ (n₆ rd)),
          (.free 0 tid 0x400, σ (n₇ rd))] ++ [(.finish 0 tid, σ (n₈ rd))])
      (σ (n₉ rd)) :=
  .run (ownStartM hV)
    (.cons (loopM rfl rfl rfl (skipP hV) rfl rfl rfl rfl) <|
      .cons (loopM rfl rfl rfl (skipF hV) rfl rfl rfl rfl) <|
      .cons (loopM rfl rfl rfl (checkS hV) rfl rfl rfl rfl) <|
      .cons (loopM rfl rfl rfl (commitA hV) rfl rfl rfl rfl) <|
      .cons (loopM rfl rfl rfl (checkB hV) rfl rfl rfl rfl) <|
      .cons (loopM rfl rfl rfl (commitB hV) rfl rfl rfl rfl) <|
      .cons (loopM rfl rfl rfl (freeB hV) rfl rfl rfl rfl) .nil)
    finK

/-- **The landing at the open release**: a deletion freeing the root
alone (its frees are the walk's, `DelWalk.quiet`), with its skips. -/
theorem landK {rd : ByteReader} (hV : Va.WF A rd) :
    ∃ HA L₂, Deletion Va.heap 0x400 [0x400] HA ∧ DropSkips Va.heap HA 0x400 L₂ := by
  obtain ⟨V', rd', cold⟩ := (pre₀ hV).exists_decRefCold
  obtain ⟨L₂, hsk, -⟩ := (pre₀ hV).decRefCold_skips (fun o ho => by
    obtain rfl : o = R (-1) := Option.some.inj (ho.symm.trans rfl)
    exact .inr (by decide)) cold
  obtain ⟨o, ho, hm⟩ := cold
  obtain rfl : o = R (-1) := Option.some.inj (ho.symm.trans rfl)
  have h1 : decRefCold (R (-1)).1.rc = none := by decide
  rw [h1] at hm
  obtain ⟨F, HA, hD, rfl, -⟩ := hm
  have hF : F = [0x400] :=
    ((walkK hV).quiet (ownStartM hV) (pre₀ hV) hD (QuietCount.of_noenv (by simp [spK]))).1.symm.trans
      rfl
  subst hF
  exact ⟨HA, L₂, hD, hsk⟩

/-- **The ledger on the support changes, by the skipped drop**
(`DelWalk.quiet_ledger`): the support's rows are none at the open release
and the skipped drop of `0x80` at the exit; so the landing's skips about
the support are that row, up to order. -/
theorem ledgerK {rd : ByteReader} (hV : Va.WF A rd) :
    (σ (m₀ rd)).g.L.filter (InFlight.mentions (quietT Va.heap [0x400])) = [] ∧
      (RunStep.last (σ (m₁ rd)) (trK rd)).g.L.filter (InFlight.mentions (quietT Va.heap [0x400])) =
        [.skippedDrop 0x80] ∧
      (σ (m₀ rd)).g.L.filter (InFlight.mentions (quietT Va.heap [0x400])) ≠
        (RunStep.last (σ (m₁ rd)) (trK rd)).g.L.filter (InFlight.mentions (quietT Va.heap [0x400])) ∧
      ∃ HA L₂, Deletion Va.heap 0x400 [0x400] HA ∧ DropSkips Va.heap HA 0x400 L₂ ∧
        (L₂.filter (InFlight.mentions (quietT Va.heap [0x400]))).Perm [.skippedDrop 0x80] := by
  have h0 : (σ (m₀ rd)).g.L.filter (InFlight.mentions (quietT Va.heap [0x400])) = [] := rfl
  have hl : (RunStep.last (σ (m₁ rd)) (trK rd)).g.L.filter
      (InFlight.mentions (quietT Va.heap [0x400])) = [.skippedDrop 0x80] := rfl
  obtain ⟨HA, L₂, hD, hS⟩ := landK hV
  have hM := (walkK hV).quiet_ledger (ownStartM hV) (pre₀ hV) hD hS
    (QuietCount.of_noenv (by simp [spK])) (QuietLedger.of_noenv (by simp [spK]))
  exact ⟨h0, hl, fun h => List.cons_ne_nil _ _ (hl.symm.trans (h.symm.trans h0)), HA, L₂, hD, hS,
    hM.symm.trans (.of_eq hl)⟩

/-- **Against the final landing, the same result** (`eq_final_quiet`):
the ledger's skipped row included. -/
theorem sameK {rd : ByteReader} (hV : Va.WF A rd) :
    ∃ sA, OwnRel A tid (fun _ => 0) [] (.final 0x400) (single 0x400) (fun _ => 0) (σ (m₀ rd)) sA ∧
      DelSameResult sA (σ (n₉ rd)) := by
  obtain ⟨_, _, cold⟩ := (pre₀ hV).exists_decRefCold
  obtain ⟨_, hA⟩ := OwnRel.final_avail (hf := fun _ => 0) (W := []) (s := σ (m₀ rd)) (o := R (-1))
    List.mem_cons_self rfl (by decide) (pre₀ hV) cold (GState.callIdle_nil rfl) rfl
  exact ⟨_, hA, (runK hV).eq_final_quiet hA (cut₀ hV).1⟩

end LeanObjectModelTests.DelQuietSkip
