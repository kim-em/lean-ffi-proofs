/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.RelySteps
import LeanObjectModelTests.GlobalInv

/-!
# Tests for `OwnDel`: the deletion's arms along reached runs

**A multi-threaded deletion, interleaved** (`runMT`, each state reached by
its steps from `m₀`, the call's release of the shared root `R` at `-1`
open). `R`'s four fields are boxes: persistent (`0`), frozen
(`LEAN_RC_STICKY_DROP`), at `LEAN_RC_STICKY_DROP + 1`, and at `-2`.
- The call's deletion starts at `R` (`OwnDelStart`).
- A skip at the persistent child (`skipP`), and a skip at the frozen child,
  whose count is tracked, so the skipped drop is recorded (`skipF`).
- The freeze (`checkS`, `incS`, `commitS`): the test at
  `LEAN_RC_STICKY_DROP + 1` opens the record. Another thread's increment
  (`EnvStep.prim`) takes the count to `LEAN_RC_STICKY_DROP`, and the add
  still commits, adding one and closing the record.
- The exhausting add (`checkL`, `dropL`, `finalL`): the test at `-2`, then
  another thread's drop to `-1`. The add with the record open is `finalMT`,
  which queues the child.
- `free` → `pop` → `free` → `finish` (`freeR`, `popL`, `freeL`,
  `finishL`): the root is freed and the child popped; the child, childless,
  is freed, and the run ends.

Each loop step is the call's `OwnDelLoop` at run `0` with the frame.

**Open records along the run** (`recAtRun`, `recOwn`): at every state with
a record open, the record is at an unfinished slot, and the child there is
allocated with its count in `(LEAN_RC_STUCK_ST, 0)`. After the increment
the count is `LEAN_RC_STICKY_DROP`, below `DelRunInv.relOpen`'s band. On
the call's own-only prefix this follows from the run's invariant
(`DelRunInv.recordOpen`, through `OwnDelStart.runInv` and
`OwnDelLoop.runInv`). Past it, with other threads' steps (`runMT`'s
merged `EnvStep`s, no `SeqRD` run), each cut is checked directly
(`recAtRun`). `tests/LeanObjectModelTests/DelRecord.lean` reaches the
state after the increment by a `SeqRD` run instead (the increment split,
then the commit), where `SeqRD.recordJ` gives the same; the later cuts of
this run, through the exhausting add, have no `SeqRD` witness in the tests.

**A single-threaded deletion** (`startS`, `plainS`, `finalS`,
`stMerged`): `plainLive` at a child at `2` and `finalST` at a child at
`1`, each its merged step (`DelStepAt.toDelStep`).

**The drop off the band, labelled by the count** (`relabel`): at a
single-threaded count above `1` the drop is `plainLive`, at the persistent
and the frozen counts it is `skip`; each is a merged step
(`DelStepAt.toDelStep`). The converse at two of these pairs
(`relabelConv`): the merged drops with no record open, at `2` and at
`LEAN_RC_STICKY_DROP`, are `plainLive` and `skip` by
`DelStepAt.of_scanLive`. The merged exhausting add at `-1` with the record
open is `finalMT` by `DelStepAt.of_scanFinal_open` (`finalConv`). The merged
final drop at `1` with no record open is `finalST` by
`DelStepAt.of_scanFinal` (`finalSConv`).

`wfM` and `wfS` show that readers encoding the fixtures exist, so no test
here is vacuous.
-/

namespace LeanObjectModelTests.OwnDelRun

open LeanObjectModel LeanObjectModelTests.GlobalInv
open LeanObjectModelTests.RelySteps (box)

private abbrev A : AddrProfile := .aarch64_va48

abbrev tid : Nat := 7

/-- `LEAN_RC_STICKY_DROP`, one above it, and the references `SD1` counts. -/
abbrev SD : Int := Layout.rcStickyDrop
abbrev SD1 : Int := Layout.rcStickyDrop + 1
def RD : Nat := 2 ^ 31 - 2 ^ 29 - 1

/-- The root, multi-threaded, its four fields the children. -/
def R (rc : Int) : Obj := (⟨rc, 40, 4, 0⟩, .ctor [0x40, 0x80, 0xC0, 0x100] [])

def lM (rR r2 r3 : Int) : List (Nat × Obj) :=
  [(0x400, R rR), (0x40, box 0), (0x80, box SD), (0xC0, box r2), (0x100, box r3)]
def HM (rR r2 r3 : Int) : LeanHeap := .ofList (lM rR r2 r3)
def blocksM : List (Nat × Nat) := [(0x400, 40), (0x40, 16), (0x80, 16), (0xC0, 16), (0x100, 16)]
def VM (rR r2 r3 : Int) : AllocView := ⟨HM rR r2 r3, [], blocksM⟩

theorem wfM : ∃ rd, (VM (-1) SD1 (-2)).WF A rd := by
  obtain ⟨rd, h, hW⟩ := HeapListOK.encodes_within (A := A) (l := lM (-1) SD1 (-2)) (by decide)
    (by decide)
  refine ⟨rd, h, List.nodup_nil, by simp [VM], by decide, fun b hb => ?_, hW⟩
  have key : ∀ b ∈ (VM (-1) SD1 (-2)).blocks, ((LeanHeap.ofList (lM (-1) SD1 (-2)) b.1).any
      fun o => decide (o.extent ≤ b.2)) ∧
      (∀ p ∈ lM (-1) SD1 (-2), p.1 ≠ b.1 → b.1 + b.2 ≤ p.1 ∨ p.1 + p.2.extent ≤ b.1) ∧
      ObjAddrOK A b.1 b.2 := by
    decide
  obtain ⟨k1, k2, k3⟩ := key b hb
  unfold AllocView.BlockOK
  refine ⟨?_, fun c oc hc hne => k2 (c, oc) (mem_of_lookup hc) hne, fun q hq => ?_, k3⟩
  · cases hH : LeanHeap.ofList (lM (-1) SD1 (-2)) b.1 with
    | none => rw [hH] at k1; cases k1
    | some o => rw [hH] at k1; exact ⟨o, hH, by simpa using k1⟩
  · simp [VM] at hq

theorem setRc_R (rR r2 r3 x : Int) : (HM rR r2 r3).setRc 0x400 x = HM x r2 r3 := by
  funext a
  by_cases h : a = 0x400
  · subst h; simp [LeanHeap.setRc, HM, lM, LeanHeap.ofList, R]
  · have hb : (a == 0x400) = false := beq_false_of_ne h
    simp [LeanHeap.setRc, HM, lM, LeanHeap.ofList, h, List.lookup, hb]

theorem setRc_2 (rR r2 r3 x : Int) : (HM rR r2 r3).setRc 0xC0 x = HM rR x r3 := by
  funext a
  by_cases h : a = 0xC0
  · subst h; rfl
  · have hb : (a == 0xC0) = false := beq_false_of_ne h
    simp [LeanHeap.setRc, HM, lM, LeanHeap.ofList, h, List.lookup, hb]

theorem setRc_3 (rR r2 r3 x : Int) : (HM rR r2 r3).setRc 0x100 x = HM rR r2 x := by
  funext a
  by_cases h : a = 0x100
  · subst h; rfl
  · have hb : (a == 0x100) = false := beq_false_of_ne h
    simp [LeanHeap.setRc, HM, lM, LeanHeap.ofList, h, List.lookup, hb]

/-- `rd` with `bs` written from `a`. -/
def wr (rd : ByteReader) (a : Nat) (bs : List UInt8) : ByteReader := fun x =>
  if a ≤ x ∧ x < a + bs.length then bs[x - a]? else rd x

theorem wr_at (rd : ByteReader) (a : Nat) (bs : List UInt8) : BytesAt (wr rd a bs) a bs := by
  intro i hi
  simp only [wr, show a ≤ a + i ∧ a + i < a + bs.length by omega, and_self, ↓reduceIte,
    Nat.add_sub_cancel_left]
  exact List.getElem?_eq_getElem hi

theorem wr_writes (rd : ByteReader) (a : Nat) (bs : List UInt8) :
    WritesOnly rd (wr rd a bs) a bs.length := by
  intro x hx
  simp only [wr]
  split
  · omega
  · rfl

theorem wr_rc (rd : ByteReader) (a : Nat) (rc : Int) : WritesOnly rd (wr rd a (rcBytes rc)) a 4 :=
  wr_writes rd a (rcBytes rc)

theorem rcUpd {rd : ByteReader} {a : Nat} {V V' : AllocView} {o : Obj} {f : Int → Int} {x : Int}
    (ho : V.heap a = some o) (hf : f o.1.rc = x) (hV : V' = { V with heap := V.heap.setRc a x }) :
    RcUpdate f a V rd V' (wr rd a (rcBytes x)) :=
  ⟨o, ho, by rw [hf]; exact hV, wr_rc _ _ _, by rw [hf]; exact wr_at _ _ _⟩

theorem HM_ne_R {x y r2 r3 : Int} {c : Nat} (hc : c ≠ 0x400) : HM x r2 r3 c = HM y r2 r3 c := by
  rw [← setRc_R y r2 r3 x]; simp [LeanHeap.setRc, hc]

theorem VM_R (x y r2 r3 : Int) :
    VM x r2 r3 = { VM y r2 r3 with heap := (VM y r2 r3).heap.setRc 0x400 x } := by
  show VM x r2 r3 = (⟨(HM y r2 r3).setRc 0x400 x, [], blocksM⟩ : AllocView); rw [setRc_R]; rfl

/-- The shadow view, the root's count at `0` as the start's write leaves
its bytes, gives the count words of the children. -/
theorem cwM {rd : ByteReader} {r2 r3 : Int} {c : Nat} (h : CountWordAt A (VM 0 r2 r3) rd c)
    (hc : c ≠ 0x400) : CountWordAt A (VM (-1) r2 r3) rd c := by
  obtain ⟨o, ho, h1, h2, h3, h4, h5⟩ := h
  refine ⟨o, ?_, h1, h2, h3, h4, fun hd => ?_⟩
  · show HM (-1) r2 r3 c = some o; rw [HM_ne_R hc (y := 0)]; exact ho
  · rw [VM_R (-1) 0]; exact (h5 hd).setRc

theorem apartM {rd : ByteReader} {r2 r3 : Int} {c : Nat} (h : (VM 0 r2 r3).WF A rd) {o : Obj}
    (ho : (VM 0 r2 r3).heap c = some o) : (VM (-1) r2 r3).CountApart c := by
  rw [VM_R (-1) 0]; exact (h.countApart ho).setRc

theorem scanR {rd : ByteReader} {k : Nat} (hwf : (R (-1)).WF) (h : DelScanRead rd 0x400 (R 0) k) :
    DelScanRead rd 0x400 (R (-1)) k := by
  unfold DelScanRead at h ⊢; exact ⟨hwf, h.2.1, h.2.2⟩

/-! ### The states -/

def rd₁ (rd : ByteReader) : ByteReader := wr rd 0x400 (rcBytes 0)
def rd₂ (rd : ByteReader) : ByteReader := wr (rd₁ rd) 0xC0 (rcBytes SD)
def rd₃ (rd : ByteReader) : ByteReader := wr (rd₂ rd) 0xC0 (rcBytes SD1)
def rd₄ (rd : ByteReader) : ByteReader := wr (rd₃ rd) 0x100 (rcBytes (-1))
def rd₅ (rd : ByteReader) : ByteReader := wr (rd₄ rd) 0x100 (leBytes 6 0)

def hA : List (Nat × Nat) := [(0x80, RD), (0xC0, RD - 1), (0x100, 1)]
def hB : List (Nat × Nat) := [(0x80, RD), (0xC0, RD), (0x100, 1)]
def hC : List (Nat × Nat) := [(0x80, RD), (0xC0, RD), (0x100, 0)]

def L₁ : List InFlight := [.stale 0x400 0x40]
def L₂ : List InFlight := [.stale 0x400 0x40, .skippedDrop 0x80, .stale 0x400 0x80]
def L₃ : List InFlight := L₂ ++ [.stale 0x400 0xC0]
def L₄ : List InFlight := L₃ ++ [.stale 0x400 0x100]
def L₅ : List InFlight := [.skippedDrop 0x80]

def Va : AllocView := VM (-1) SD1 (-2)
def Vb : AllocView := VM (-1) SD (-2)
def Vd : AllocView := VM (-1) SD1 (-1)
def Ve : AllocView := Vd.freeObj 0x400
def Vf : AllocView := Ve.freeObj 0x100

def run (r : DelRun) : List DelRun := [r]

/-- Before the start: the call's release of the root, at `-1`, open. -/
def m₀ (rd : ByteReader) : GState :=
  ⟨Va, rd, heldOf ((0x400, 1) :: hA), [], [], [], [], [], [], [.release tid 0x400]⟩
def m₁ (rd : ByteReader) : GState :=
  ⟨Va, rd₁ rd, heldOf hA, [], [0x400], [⟨some (0x400, 0), [], none⟩], [], [], [], []⟩
def m₂ (rd : ByteReader) : GState :=
  ⟨Va, rd₁ rd, heldOf hA, L₁, [0x400], [⟨some (0x400, 1), [], none⟩], [], [], [], []⟩
def m₃ (rd : ByteReader) : GState :=
  ⟨Va, rd₁ rd, heldOf hA, L₂, [0x400], [⟨some (0x400, 2), [], none⟩], [], [], [], []⟩
def m₄ (rd : ByteReader) : GState :=
  ⟨Va, rd₁ rd, heldOf hA, L₂, [0x400], [⟨some (0x400, 2), [], some (tid, 0xC0)⟩], [], [], [], []⟩
def m₅ (rd : ByteReader) : GState :=
  ⟨Vb, rd₂ rd, heldOf hB, L₂, [0x400], [⟨some (0x400, 2), [], some (tid, 0xC0)⟩], [], [], [], []⟩
def m₆ (rd : ByteReader) : GState :=
  ⟨Va, rd₃ rd, heldOf hB, L₃, [0x400], [⟨some (0x400, 3), [], none⟩], [], [], [], []⟩
def m₇ (rd : ByteReader) : GState :=
  ⟨Va, rd₃ rd, heldOf hB, L₃, [0x400], [⟨some (0x400, 3), [], some (tid, 0x100)⟩], [], [], [], []⟩
def m₈ (rd : ByteReader) : GState :=
  ⟨Vd, rd₄ rd, heldOf hC, L₃, [0x400], [⟨some (0x400, 3), [], some (tid, 0x100)⟩], [], [], [], []⟩
def m₉ (rd : ByteReader) : GState :=
  ⟨Vd, rd₅ rd, heldOf hC, L₄, [0x100, 0x400], [⟨some (0x400, 4), [0x100], none⟩], [], [], [], []⟩
def m₁₀ (rd : ByteReader) : GState :=
  ⟨Ve, rd₅ rd, heldOf hC, L₅, [0x100], [⟨none, [0x100], none⟩], [], [], [], []⟩
def m₁₁ (rd : ByteReader) : GState :=
  ⟨Ve, rd₅ rd, heldOf hC, L₅, [0x100], [⟨some (0x100, 0), [], none⟩], [], [], [], []⟩
def m₁₂ (rd : ByteReader) : GState :=
  ⟨Vf, rd₅ rd, heldOf hC, L₅, [], [⟨none, [], none⟩], [], [], [], []⟩
def m₁₃ (rd : ByteReader) : GState :=
  ⟨Vf, rd₅ rd, heldOf hC, L₅, [], [], [], [], [], []⟩

/-- The call's run states. -/
def σ (g : GState) : RunState := ⟨g, fun _ => 0, fun _ => False, fun _ => False, none⟩

/-! ### The shadow views' well-formedness -/

section
variable {rd : ByteReader} (hV : Va.WF A rd)
include hV

theorem wfR : (R (-1)).WF := (hV.1.objAt (show Va.heap 0x400 = some (R (-1)) from rfl)).2.1

theorem hW₁ : (VM 0 SD1 (-2)).WF A (rd₁ rd) :=
  hV.rcUpdate (f := fun _ => 0) (rcUpd (o := R (-1)) rfl rfl
    (by show VM 0 SD1 (-2) = (⟨(HM (-1) SD1 (-2)).setRc 0x400 0, [], blocksM⟩ : AllocView); rw [setRc_R]; rfl))
    fun _ _ => by decide

theorem hW₂ : (VM 0 SD (-2)).WF A (rd₂ rd) :=
  (hW₁ hV).rcUpdate (f := fun _ => SD) (rcUpd (o := box SD1) rfl rfl
    (by show VM 0 SD (-2) = (⟨(HM 0 SD1 (-2)).setRc 0xC0 SD, [], blocksM⟩ : AllocView); rw [setRc_2]; rfl))
    fun _ _ => by decide

theorem hW₃ : (VM 0 SD1 (-2)).WF A (rd₃ rd) :=
  (hW₂ hV).rcUpdate (f := fun _ => SD1) (rcUpd (o := box SD) rfl rfl
    (by show VM 0 SD1 (-2) = (⟨(HM 0 SD (-2)).setRc 0xC0 SD1, [], blocksM⟩ : AllocView); rw [setRc_2]; rfl))
    fun _ _ => by decide

theorem hW₄ : (VM 0 SD1 (-1)).WF A (rd₄ rd) :=
  (hW₃ hV).rcUpdate (f := fun _ => -1) (rcUpd (o := box (-2)) rfl rfl
    (by show VM 0 SD1 (-1) = (⟨(HM 0 SD1 (-2)).setRc 0x100 (-1), [], blocksM⟩ : AllocView); rw [setRc_3]; rfl))
    fun _ _ => by decide

end

/-- `decide` on a goal about the run's states, their fields unfolded. -/
syntax "mdec" : tactic
macro_rules
  | `(tactic| mdec) => `(tactic| first
    | (dsimp only [m₀, m₁, m₂, m₃, m₄, m₅, m₆, m₇, m₈, m₉, m₁₀, m₁₁, m₁₂, m₁₃, σ]; decide)
    | decide)

/-! ### The run -/

theorem heldStart : heldOf hA = fun q => heldOf ((0x400, 1) :: hA) q - single 0x400 q := by
  funext q
  by_cases h : q = 0x400
  · subst h; decide
  · have hb : (q == 0x400) = false := beq_false_of_ne h
    simp [heldOf, List.lookup, single, h, hb]

section
variable {rd : ByteReader} (hV : Va.WF A rd)
include hV

theorem startM : DelStepAt A (.start tid 0x400) (single 0x400) (m₀ rd) (m₁ rd) :=
  .start (a := 0x400) (o := R (-1)) rfl (fun h => by cases h) (fun _ _ => ⟨nofun, nofun⟩)
    (by mdec) (by mdec) (fun _ h => by cases h) (fun _ => rfl) (hV.countWordAt rfl)
    ⟨40, List.mem_cons_self⟩ rfl (wr_rc _ _ _) (fun _ => wr_at _ _ _) (fun h => absurd h (by mdec))
    heldStart rfl rfl rfl rfl

/-- **The call's deletion starts at the shared root** (`OwnDelStart`): its
release open at `-1`, no marking of the call's. -/
theorem ownStartM : OwnDelStart A tid 0x400 (single 0x400) (fun _ => 0) (σ (m₀ rd)) (σ (m₁ rd)) :=
  .start (o := R (-1)) List.mem_cons_self rfl rfl (fun _ h => by cases h) (startM hV) rfl rfl rfl
    (by mdec) rfl rfl rfl rfl rfl

/-- **A skip at a persistent child.** -/
theorem skipP : DelStepAt A (.skip 0 tid 0x400 0 0x40 0) (fun _ => 0) (m₁ rd) (m₂ rd) :=
  .skip (r := ⟨some (0x400, 0), [], none⟩) (o := R (-1)) (ow := box 0) rfl rfl rfl rfl (by mdec)
    (scanR (wfR hV) (((hW₁ hV).1.objAt rfl).delScanRead 0)) rfl
    (cwM ((hW₁ hV).countWordAt rfl) (by mdec)) (by mdec) ⟨box 0, rfl, rfl⟩ (by mdec)
    (.inl rfl) rfl rfl rfl rfl (by mdec) rfl rfl

/-- **A skip at a frozen child**, its count tracked: the skipped drop recorded. -/
theorem skipF : DelStepAt A (.skip 0 tid 0x400 1 0x80 SD) (fun _ => 0) (m₂ rd) (m₃ rd) :=
  .skip (r := ⟨some (0x400, 1), [], none⟩) (o := R (-1)) (ow := box SD) rfl rfl rfl rfl (by mdec)
    (scanR (wfR hV) (((hW₁ hV).1.objAt rfl).delScanRead 1)) rfl
    (cwM ((hW₁ hV).countWordAt rfl) (by mdec)) (by mdec) ⟨box SD, rfl, rfl⟩ (by mdec)
    (.inr (Int.le_refl _)) rfl rfl rfl rfl (by mdec) rfl rfl

/-- **The test at the child at `LEAN_RC_STICKY_DROP + 1`.** -/
theorem checkS : DelStepAt A (.check 0 tid 0x400 2 0xC0 SD1) (fun _ => 0) (m₃ rd) (m₄ rd) :=
  .check (r := ⟨some (0x400, 2), [], none⟩) (o := R (-1)) (ow := box SD1) rfl rfl rfl rfl
    (by mdec) (scanR (wfR hV) (((hW₁ hV).1.objAt rfl).delScanRead 2)) rfl
    (cwM ((hW₁ hV).countWordAt rfl) (by mdec)) (by mdec) ⟨box SD1, rfl, rfl⟩ (by mdec)
    (by mdec) (by mdec) (by simp [m₃, GState.releasers, DelRun.releaser?]) rfl rfl rfl rfl rfl rfl rfl

/-- **Another thread's increment of the child**, at any operations in
flight `P` (`EnvPrim`, `Prim.incRefN`): `LEAN_RC_STICKY_DROP + 1` to
`LEAN_RC_STICKY_DROP`, one reference more. -/
theorem incPrim (P : List PendingOp) : EnvPrim A (fun _ => 0) (fun q => if q = 0xC0 then 1 else 0)
    { m₄ rd with pend := P } { m₅ rd with pend := P } := by
  have hI : IncRefN 0xC0 1 Va (rd₁ rd) (.ok (Vb, rd₂ rd)) :=
    show RcUpdate (fun rc => incRefN rc 1) 0xC0 Va (rd₁ rd) Vb (rd₂ rd) from
    rcUpd (o := box SD1) rfl (by decide)
      (by show VM (-1) SD (-2) = (⟨(HM (-1) SD1 (-2)).setRc 0xC0 SD, [], blocksM⟩ : AllocView)
          rw [setRc_2]; rfl)
  have hp := Prim.incRefN (A := A) (s := { m₄ rd with pend := P }) (by mdec) rfl
    (by unfold RcRange; decide) (cwM ((hW₁ hV).countWordAt rfl) (by mdec))
    (fun _ _ _ => apartM (hW₁ hV) rfl) (by mdec) hI
  have hL : (m₄ rd).L ++ List.replicate (incSkipped (box SD1).1.rc 1) (.skippedInc 0xC0) = L₂ := by
    mdec
  rw [hL] at hp
  refine ⟨hp, ?_, rfl, ⟨globalCount_of_check (l := lM (-1) SD (-2)) (hl := hB) (L := L₂)
    (D := [0x400]) (by mdec), fun c hc => by
      simp only [m₅, List.mem_singleton] at hc; subst hc; exact ⟨40, List.mem_cons_self⟩⟩,
    rfl, rfl, rfl, rfl, rfl⟩
  funext q
  show heldOf hB q = heldOf hA q + (if q = 0xC0 then 1 else 0) - 0
  by_cases h : q = 0xC0
  · subst h; decide
  · have hb : (q == 0xC0) = false := beq_false_of_ne h
    simp [heldOf, hA, hB, List.lookup, h, hb]

/-- **Another thread's increment freezes the child**, the record open
(`EnvStep.prim`): `LEAN_RC_STICKY_DROP + 1` to `LEAN_RC_STICKY_DROP`. -/
theorem incS : EnvStep A [] (fun _ => False) (fun _ => 0) (fun _ => 0)
    (fun q => if q = 0xC0 then 1 else 0) (m₄ rd) (m₅ rd) :=
  .prim (incPrim hV [])

/-- **The add commits at the frozen count** and closes the record: one
added, back at `LEAN_RC_STICKY_DROP + 1`. -/
theorem commitS : DelStepAt A (.commit 0 tid 0x400 2 0xC0) (fun _ => 0) (m₅ rd) (m₆ rd) :=
  .commit (r := ⟨some (0x400, 2), [], some (tid, 0xC0)⟩) (o := R (-1)) (ow := box SD) rfl rfl rfl
    rfl (by mdec) rfl (by mdec) (by mdec) (cwM ((hW₂ hV).countWordAt rfl) (by mdec))
    (apartM (hW₂ hV) rfl)
    (rcUpd (o := box SD) rfl rfl
      (by show VM (-1) SD1 (-2) = (⟨(HM (-1) SD (-2)).setRc 0xC0 SD1, [], blocksM⟩ : AllocView)
          rw [setRc_2]; rfl))
    rfl rfl rfl rfl rfl

/-- **The test at the child at `-2`.** -/
theorem checkL : DelStepAt A (.check 0 tid 0x400 3 0x100 (-2)) (fun _ => 0) (m₆ rd) (m₇ rd) :=
  .check (r := ⟨some (0x400, 3), [], none⟩) (o := R (-1)) (ow := box (-2)) rfl rfl rfl rfl
    (by mdec) (scanR (wfR hV) (((hW₃ hV).1.objAt rfl).delScanRead 3)) rfl
    (cwM ((hW₃ hV).countWordAt rfl) (by mdec)) (by mdec) ⟨box (-2), rfl, rfl⟩ (by mdec)
    (by mdec) (by mdec) (by simp [m₆, GState.releasers, DelRun.releaser?]) rfl rfl rfl rfl rfl rfl rfl

/-- **Another thread drops the child's other reference**, the record open:
`-2` to `-1`. -/
theorem dropL : EnvStep A [] (fun _ => False) (fun _ => 0) (single 0x100) (fun _ => 0)
    (m₇ rd) (m₈ rd) := by
  have hD : DecRefLive 0x100 Va (rd₃ rd) (.ok (Vd, rd₄ rd)) :=
    ⟨box (-2), -1, rfl, by decide, rcUpd (o := box (-2)) rfl rfl
      (by show VM (-1) SD1 (-1) = (⟨(HM (-1) SD1 (-2)).setRc 0x100 (-1), [], blocksM⟩ : AllocView)
          rw [setRc_3]; rfl)⟩
  have hp := Prim.decRefLive (A := A) (s := m₇ rd) (a := 0x100) (by mdec) rfl
    (show decRef (box (-2)).1.rc = some (-1) by decide) (cwM ((hW₃ hV).countWordAt rfl) (by mdec)) hD
  have hL : ((m₇ rd).L ++ if (rawCount (box (-2)).1.rc).isSome ∧ (-1 : Int) = (box (-2)).1.rc then
      [InFlight.skippedDrop 0x100] else []) = L₃ := by mdec
  rw [hL] at hp
  refine .prim ⟨hp, ?_, rfl, ⟨globalCount_of_check (l := lM (-1) SD1 (-1)) (hl := hC) (L := L₃)
    (D := [0x400]) (by mdec), fun c hc => by
      simp only [m₈, List.mem_singleton] at hc; subst hc; exact ⟨40, List.mem_cons_self⟩⟩,
    rfl, rfl, rfl, rfl, rfl⟩
  funext q
  show heldOf hC q = heldOf hB q + 0 - single 0x100 q
  by_cases h : q = 0x100
  · subst h; decide
  · have hb : (q == 0x100) = false := beq_false_of_ne h
    simp [heldOf, hB, hC, List.lookup, single, h, hb]

theorem highM : ∀ j < 2, ((rd₄ rd) (0x100 + Layout.offOther + j)).isSome := fun j hj => by
  have := ((hW₄ hV).1.objAt (show (VM 0 SD1 (-1)).heap 0x100 = some (box (-1)) from rfl)).topBytes j
    (by simpa using hj)
  rw [this]; rfl

/-- **The exhausting add at `-1`, the record open** (`finalMT`): the child
queued, the record closed. -/
theorem finalL : DelStepAt A (.finalMT 0 tid 0x400 3 0x100) (fun _ => 0) (m₈ rd) (m₉ rd) :=
  .finalMT (r := ⟨some (0x400, 3), [], some (tid, 0x100)⟩) (o := R (-1)) (ow := box (-1)) rfl rfl
    rfl rfl (by mdec) (scanR (wfR hV) (((hW₄ hV).1.objAt rfl).delScanRead 3)) rfl
    (cwM ((hW₄ hV).countWordAt rfl) (by mdec)) rfl (by mdec) (by mdec)
    (fun x => List.count_eq_zero.2 (by dsimp only [m₈]; simp [L₃, L₂])) (fun _ _ => ⟨nofun, nofun⟩)
    ⟨16, by mdec⟩ (by unfold Packable; decide) rfl (wr_writes _ _ _) (wr_at _ _ _) rfl rfl rfl
    rfl (highM hV) rfl

/-- **The merged exhausting add with the record open is `finalMT`'s**
(`DelStepAt.of_scanFinal_open`): `finalL`'s pair, from the merged step's
premises at `-1`. -/
theorem finalConv : DelStepAt A (.finalMT 0 tid 0x400 3 0x100) (fun _ => 0) (m₈ rd) (m₉ rd) :=
  DelStepAt.of_scanFinal_open (r := ⟨some (0x400, 3), [], some (tid, 0x100)⟩) (o := R (-1))
    (ow := box (-1)) rfl rfl rfl rfl (by mdec)
    (scanR (wfR hV) (((hW₄ hV).1.objAt rfl).delScanRead 3)) rfl
    (cwM ((hW₄ hV).countWordAt rfl) (by mdec)) rfl (by mdec) (by mdec)
    (fun x => List.count_eq_zero.2 (by dsimp only [m₈]; simp [L₃, L₂])) (fun _ _ => ⟨nofun, nofun⟩)
    ⟨16, by mdec⟩ (by unfold Packable; decide) rfl (wr_writes _ _ _) (wr_at _ _ _) rfl rfl rfl
    rfl (highM hV) rfl

omit hV in
theorem rd₅_eq {x : Nat} (h : 0x100 + 6 ≤ x) : rd₅ rd x = rd₄ rd x :=
  wr_writes _ _ _ x (.inr (by rw [show (leBytes 6 0).length = 6 by decide]; exact h))

/-- **The root freed**, its slots done. -/
theorem freeR : DelStepAt A (.free 0 tid 0x400) (fun _ => 0) (m₉ rd) (m₁₀ rd) :=
  .free (k := 4) (r := ⟨some (0x400, 4), [0x100], none⟩) (o := R (-1)) rfl rfl rfl rfl (by mdec)
    (by unfold DelFreeRead; exact ⟨wfR hV, fun h => absurd h (by mdec), trivial⟩)
    ⟨40, List.mem_cons_self⟩ (fun _ _ => ⟨nofun, nofun⟩)
    ⟨R (-1), 40, rfl, List.mem_cons_self, rfl, fun _ _ => rfl⟩ rfl (by mdec) (by mdec) rfl rfl

/-- **The queued child popped.** -/
theorem popL : DelStepAt A (.pop 0 tid 0x100) (fun _ => 0) (m₁₀ rd) (m₁₁ rd) :=
  .pop (r := ⟨none, [0x100], none⟩) (rest := []) rfl rfl rfl rfl (wr_at _ _ _) rfl rfl rfl rfl rfl
    rfl (fun j hj => by
      show ((rd₅ rd) _).isSome = true
      rw [rd₅_eq (by simp [Layout.offOther])]; exact highM hV j hj) rfl

/-- **The popped child, childless, freed.** -/
theorem freeL : DelStepAt A (.free 0 tid 0x100) (fun _ => 0) (m₁₁ rd) (m₁₂ rd) := by
  have hO := (hW₄ hV).1.objAt (show (VM 0 SD1 (-1)).heap 0x100 = some (box (-1)) from rfl)
  exact .free (k := 0) (r := ⟨some (0x100, 0), [], none⟩) (o := box (-1)) rfl rfl rfl rfl rfl
    (by
      unfold DelFreeRead
      refine ⟨hO.2.1, fun _ => fun i hi => ?_, trivial⟩
      show rd₅ rd _ = _
      rw [rd₅_eq (by simp [Layout.offOther])]; exact hO.topBytes i hi)
    ⟨16, by mdec⟩ (fun _ _ => ⟨nofun, nofun⟩)
    ⟨box (-1), 16, rfl, by mdec, rfl, fun _ _ => rfl⟩ rfl (by mdec) (by mdec) rfl rfl

omit hV in
theorem finishL : DelStepAt A (.finish 0 tid) (fun _ => 0) (m₁₂ rd) (m₁₃ rd) :=
  .finish rfl rfl rfl rfl rfl rfl rfl rfl

end

/-- A loop step of the call's, at its run `0`, with the frame. -/
theorem loopM {act : DelAct} {g g' : GState} (hi : act.idx = 0) (ht : act.tid = tid)
    (hl : act.isLoop = true) (h : DelStepAt A act (fun _ => 0) g g') (hp : g'.pend = g.pend)
    (hraw : g'.raw = g.raw) (hres : g'.resv = g.resv) (hm : g'.marks = g.marks.map (Marking.unmark g'.D)) :
    OwnDelLoop A tid 0 act (σ g) (σ g') :=
  .step hi ht hl h ⟨hp, hraw, hres, hm, rfl, rfl, rfl, rfl, rfl⟩

/-- **The call's deletion of the shared root, interleaved** (each state
reached from the open release `m₀`): its start (`OwnDelStart`); a skip at
the persistent child and one at the frozen child; the test at the child
at `LEAN_RC_STICKY_DROP + 1`, another thread's increment freezing it
(`EnvStep.prim`), the add committed; the test at the child at `-2`,
another thread's drop to `-1`, the exhausting add (`finalMT`, the child
queued); the root freed, the child popped and freed, the deletion
finished. -/
theorem runMT {rd : ByteReader} (hV : Va.WF A rd) :
    OwnDelStart A tid 0x400 (single 0x400) (fun _ => 0) (σ (m₀ rd)) (σ (m₁ rd)) ∧
    OwnDelLoop A tid 0 (.skip 0 tid 0x400 0 0x40 0) (σ (m₁ rd)) (σ (m₂ rd)) ∧
    OwnDelLoop A tid 0 (.skip 0 tid 0x400 1 0x80 SD) (σ (m₂ rd)) (σ (m₃ rd)) ∧
    OwnDelLoop A tid 0 (.check 0 tid 0x400 2 0xC0 SD1) (σ (m₃ rd)) (σ (m₄ rd)) ∧
    EnvStep A [] (fun _ => False) (fun _ => 0) (fun _ => 0) (fun q => if q = 0xC0 then 1 else 0)
      (m₄ rd) (m₅ rd) ∧
    OwnDelLoop A tid 0 (.commit 0 tid 0x400 2 0xC0) (σ (m₅ rd)) (σ (m₆ rd)) ∧
    OwnDelLoop A tid 0 (.check 0 tid 0x400 3 0x100 (-2)) (σ (m₆ rd)) (σ (m₇ rd)) ∧
    EnvStep A [] (fun _ => False) (fun _ => 0) (single 0x100) (fun _ => 0) (m₇ rd) (m₈ rd) ∧
    OwnDelLoop A tid 0 (.finalMT 0 tid 0x400 3 0x100) (σ (m₈ rd)) (σ (m₉ rd)) ∧
    OwnDelLoop A tid 0 (.free 0 tid 0x400) (σ (m₉ rd)) (σ (m₁₀ rd)) ∧
    OwnDelLoop A tid 0 (.pop 0 tid 0x100) (σ (m₁₀ rd)) (σ (m₁₁ rd)) ∧
    OwnDelLoop A tid 0 (.free 0 tid 0x100) (σ (m₁₁ rd)) (σ (m₁₂ rd)) ∧
    OwnDelFinish A tid 0 (σ (m₁₂ rd)) (σ (m₁₃ rd)) :=
  ⟨ownStartM hV, loopM rfl rfl rfl (skipP hV) rfl rfl rfl rfl,
    loopM rfl rfl rfl (skipF hV) rfl rfl rfl rfl, loopM rfl rfl rfl (checkS hV) rfl rfl rfl rfl,
    incS hV, loopM rfl rfl rfl (commitS hV) rfl rfl rfl rfl,
    loopM rfl rfl rfl (checkL hV) rfl rfl rfl rfl, dropL hV,
    loopM rfl rfl rfl (finalL hV) rfl rfl rfl rfl, loopM rfl rfl rfl (freeR hV) rfl rfl rfl rfl,
    loopM rfl rfl rfl (popL hV) rfl rfl rfl rfl, loopM rfl rfl rfl (freeL hV) rfl rfl rfl rfl,
    .finish finishL ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- Non-vacuous: such a reader exists. -/
example : ∃ rd, Va.WF A rd := wfM

/-! ### Open records along the run -/

/-- An open record of `g`'s runs is at an unfinished slot, the child at it
allocated, its count in `(LEAN_RC_STUCK_ST, 0)`. -/
def RecAtSlot (g : GState) : Prop :=
  ∀ r ∈ g.dels, ∀ t w, r.rel = some (t, w) → ∃ b k ob ow, r.active = some (b, k) ∧
    g.V.heap b = some ob ∧ k < (delRefs ob.2).length ∧ (delRefs ob.2)[k]? = some w ∧
    g.V.heap w = some ow ∧ Layout.rcStuckSt < ow.1.rc ∧ ow.1.rc < 0

theorem recAt {g : GState} {r : DelRun} {t w b k : Nat} {ob ow : Obj} (hd : g.dels = [r])
    (hr : r.rel = some (t, w)) (ha : r.active = some (b, k)) (hb : g.V.heap b = some ob)
    (hk : (delRefs ob.2)[k]? = some w) (hw : g.V.heap w = some ow)
    (hlo : Layout.rcStuckSt < ow.1.rc) (hhi : ow.1.rc < 0) : RecAtSlot g := by
  intro r' hr' t' w' hrel
  rw [hd, List.mem_singleton] at hr'; subst hr'
  rw [hr] at hrel; cases hrel
  exact ⟨b, k, ob, ow, ha, hb, (List.getElem?_eq_some_iff.mp hk).1, hk, hw, hlo, hhi⟩

/-- **Along the run each open record is at an unfinished slot**, the child
in band: at the tests' states, and after the other threads' steps, the
frozen child at `LEAN_RC_STICKY_DROP` (below `DelRunInv.relOpen`'s band,
above `LEAN_RC_STUCK_ST`). -/
theorem recAtRun (rd : ByteReader) :
    RecAtSlot (m₄ rd) ∧ RecAtSlot (m₅ rd) ∧ RecAtSlot (m₇ rd) ∧ RecAtSlot (m₈ rd) ∧
      (m₅ rd).V.heap 0xC0 = some (box SD) :=
  ⟨recAt (ow := box SD1) rfl rfl rfl rfl (by decide) rfl (by decide) (by decide),
    recAt (ow := box SD) rfl rfl rfl rfl (by decide) rfl (by decide) (by decide),
    recAt (ow := box (-2)) rfl rfl rfl rfl (by decide) rfl (by decide) (by decide),
    recAt (ow := box (-1)) rfl rfl rfl rfl (by decide) rfl (by decide) (by decide), rfl⟩

/-- **The record opened on the call's own-only prefix is at an unfinished
slot** (`DelRunInv.recordOpen`): the run's invariant from the start
(`OwnDelStart.runInv`) carried by the loop steps (`OwnDelLoop.runInv`) to
the test at the child at `LEAN_RC_STICKY_DROP + 1`. -/
theorem recOwn {rd : ByteReader} (hV : Va.WF A rd) :
    ∃ b k ob ow, some ((0x400 : Nat), (2 : Nat)) = some (b, k) ∧ (m₄ rd).V.heap b = some ob ∧
      k < (delRefs ob.2).length ∧ (delRefs ob.2)[k]? = some 0xC0 ∧ (m₄ rd).V.heap 0xC0 = some ow ∧
      Layout.rcStuckSt < ow.1.rc ∧ ow.1.rc < 0 := by
  have hL : DelLoopNodup Va.heap 0x400 := ⟨1, [0x400], rfl, by decide⟩
  have hI₁ := (ownStartM hV).runInv
  obtain ⟨_, _, hI₂, -⟩ := (runMT hV).2.1.runInv hI₁ hL
  obtain ⟨_, _, hI₃, -⟩ := (runMT hV).2.2.1.runInv hI₂ hL
  obtain ⟨_, r₄, hI₄, -⟩ := (runMT hV).2.2.2.1.runInv hI₃ hL
  have e : (⟨some (0x400, 2), [], some (tid, 0xC0)⟩ : DelRun) = r₄ := Option.some.inj hI₄.run
  subst e
  exact DelRunInv.recordOpen hI₄ rfl

/-! ## A single-threaded deletion: `plainLive`, `finalST` -/

/-- The single-threaded root, its two fields boxes. -/
def Q : Obj := (⟨1, 24, 2, 0⟩, .ctor [0x40, 0x80] [])

def lS (r1 : Int) : List (Nat × Obj) := [(0x400, Q), (0x40, box r1), (0x80, box 1)]
def HS (r1 : Int) : LeanHeap := .ofList (lS r1)
def VS (r1 : Int) : AllocView := ⟨HS r1, [], [(0x400, 24), (0x40, 16), (0x80, 16)]⟩

theorem wfS : ∃ rd, (VS 2).WF A rd := by
  obtain ⟨rd, h, hW⟩ := HeapListOK.encodes_within (A := A) (l := lS 2) (by decide) (by decide)
  refine ⟨rd, h, List.nodup_nil, by simp [VS], by decide, fun b hb => ?_, hW⟩
  have key : ∀ b ∈ (VS 2).blocks, ((LeanHeap.ofList (lS 2) b.1).any
      fun o => decide (o.extent ≤ b.2)) ∧
      (∀ p ∈ lS 2, p.1 ≠ b.1 → b.1 + b.2 ≤ p.1 ∨ p.1 + p.2.extent ≤ b.1) ∧
      ObjAddrOK A b.1 b.2 := by
    decide
  obtain ⟨k1, k2, k3⟩ := key b hb
  unfold AllocView.BlockOK
  refine ⟨?_, fun c oc hc hne => k2 (c, oc) (mem_of_lookup hc) hne, fun q hq => ?_, k3⟩
  · cases hH : LeanHeap.ofList (lS 2) b.1 with
    | none => rw [hH] at k1; cases k1
    | some o => rw [hH] at k1; exact ⟨o, hH, by simpa using k1⟩
  · simp [VS] at hq

theorem setRc_S (r1 x : Int) : (HS r1).setRc 0x40 x = HS x := by
  funext a
  by_cases h : a = 0x40
  · subst h; rfl
  · have hb : (a == 0x40) = false := beq_false_of_ne h
    simp [LeanHeap.setRc, HS, lS, LeanHeap.ofList, h, List.lookup, hb]

/-- Before the start: another thread holds the root's one reference. -/
def n₀ (rd : ByteReader) : GState := ⟨VS 2, rd, heldOf [(0x400, 1), (0x40, 1)], [], [], [], [], [], [], []⟩
def n₁ (rd : ByteReader) : GState :=
  ⟨VS 2, rd, heldOf [(0x40, 1)], [], [0x400], [⟨some (0x400, 0), [], none⟩], [], [], [], []⟩
def n₂ (rd : ByteReader) : GState :=
  ⟨VS 1, wr rd 0x40 (rcBytes 1), heldOf [(0x40, 1)], [.stale 0x400 0x40], [0x400],
    [⟨some (0x400, 1), [], none⟩], [], [], [], []⟩
def n₃ (rd : ByteReader) : GState :=
  ⟨VS 1, wr (wr rd 0x40 (rcBytes 1)) 0x80 (leBytes 6 0), heldOf [(0x40, 1)],
    [.stale 0x400 0x40, .stale 0x400 0x80], [0x80, 0x400], [⟨some (0x400, 2), [0x80], none⟩],
    [], [], [], []⟩

theorem heldS : heldOf [(0x40, 1)] = fun q => heldOf [(0x400, 1), (0x40, 1)] q - single 0x400 q := by
  funext q
  by_cases h : q = 0x400
  · subst h; decide
  · have hb : (q == 0x400) = false := beq_false_of_ne h
    simp [heldOf, List.lookup, single, h, hb]

syntax "ndec" : tactic
macro_rules
  | `(tactic| ndec) => `(tactic| first | (dsimp only [n₀, n₁, n₂, n₃]; decide) | decide)

section
variable {rd : ByteReader} (hV : (VS 2).WF A rd)
include hV

theorem startS : DelStepAt A (.start tid 0x400) (single 0x400) (n₀ rd) (n₁ rd) :=
  .start (a := 0x400) (o := Q) rfl (fun h => by cases h) (fun _ _ => ⟨nofun, nofun⟩) (by ndec)
    (by ndec) (fun _ h => by cases h) (fun _ => rfl) (hV.countWordAt rfl) ⟨24, List.mem_cons_self⟩
    rfl (fun _ _ => rfl) (fun h => absurd rfl h) (fun _ => rfl) heldS rfl rfl rfl rfl

theorem hWS : (VS 1).WF A (wr rd 0x40 (rcBytes 1)) :=
  hV.rcUpdate (f := fun _ => 1) (rcUpd (o := box 2) rfl rfl
    (by show VS 1 = (⟨(HS 2).setRc 0x40 1, [], _⟩ : AllocView); rw [setRc_S]; rfl)) fun _ _ => by decide

/-- **`plainLive`**: a single-threaded child at `2`, the drop a plain
decrement. -/
theorem plainS : DelStepAt A (.plainLive 0 tid 0x400 0 0x40) (fun _ => 0) (n₁ rd) (n₂ rd) :=
  .plainLive (r := ⟨some (0x400, 0), [], none⟩) (o := Q) (ow := box 2) rfl rfl rfl rfl (by ndec)
    ((hV.1.objAt rfl).delScanRead 0) rfl (hV.countWordAt rfl) (by ndec)
    (rcUpd (o := box 2) rfl rfl (by show VS 1 = (⟨(HS 2).setRc 0x40 1, [], _⟩ : AllocView); rw [setRc_S]; rfl))
    rfl rfl rfl rfl rfl

theorem highS : ∀ j < 2, ((wr rd 0x40 (rcBytes 1)) (0x80 + Layout.offOther + j)).isSome :=
  fun j hj => by
    have := ((hWS hV).1.objAt (show (VS 1).heap 0x80 = some (RelySteps.box 1) from rfl)).topBytes j
      (by simpa using hj)
    rw [this]; rfl

/-- **`finalST`**: a single-threaded child at `1`, exhausted, queued. -/
theorem finalS : DelStepAt A (.finalST 0 tid 0x400 1 0x80) (fun _ => 0) (n₂ rd) (n₃ rd) :=
  .finalST (r := ⟨some (0x400, 1), [], none⟩) (o := Q) (ow := box 1) rfl rfl rfl rfl (by ndec)
    (((hWS hV).1.objAt rfl).delScanRead 1) rfl ((hWS hV).countWordAt rfl) rfl (by ndec)
    (by ndec) (fun x => List.count_eq_zero.2 (by dsimp only [n₂]; simp)) (fun _ _ => ⟨nofun, nofun⟩)
    ⟨16, by ndec⟩ (by unfold Packable; decide) rfl (wr_writes _ _ _) (wr_at _ _ _) rfl rfl rfl rfl
    (highS hV) rfl

/-- Each is its merged step (`DelStepAt.toDelStep`). -/
theorem stMerged : DelStep A (fun _ => 0) (n₁ rd) (n₂ rd) ∧ DelStep A (fun _ => 0) (n₂ rd) (n₃ rd) :=
  ⟨(plainS hV).toDelStep, (finalS hV).toDelStep⟩

/-- **The converse at `finalS`'s pair** (`DelStepAt.of_scanFinal`): the
merged final drop at `1` with no record open is `finalST`. -/
theorem finalSConv : DelStepAt A (.finalST 0 tid 0x400 1 0x80) (fun _ => 0) (n₂ rd) (n₃ rd) :=
  DelStepAt.of_scanFinal (r := ⟨some (0x400, 1), [], none⟩) (o := Q) (ow := box 1) tid rfl rfl rfl rfl
    (by ndec) (((hWS hV).1.objAt rfl).delScanRead 1) rfl ((hWS hV).countWordAt rfl) (by decide)
    (by ndec) (by ndec) (fun x => List.count_eq_zero.2 (by dsimp only [n₂]; simp))
    (fun _ _ => ⟨nofun, nofun⟩) ⟨16, by ndec⟩ (by unfold Packable; decide) rfl (wr_writes _ _ _)
    (wr_at _ _ _) rfl rfl rfl rfl (highS hV) rfl (by decide)

end

/-- Non-vacuous: such a reader exists. -/
example : ∃ rd, (VS 2).WF A rd := wfS

/-- **The drop off the band, labelled by the count**: at a
single-threaded `2` the drop is `plainLive`, at the persistent `0` and the
frozen `LEAN_RC_STICKY_DROP` it is `skip`, each a merged step
(`DelStepAt.toDelStep`). -/
theorem relabel {rd rd' : ByteReader} (hS : (VS 2).WF A rd) (hM : Va.WF A rd') :
    (DelStepAt A (.plainLive 0 tid 0x400 0 0x40) (fun _ => 0) (n₁ rd) (n₂ rd) ∧
      DelStep A (fun _ => 0) (n₁ rd) (n₂ rd)) ∧
    (DelStepAt A (.skip 0 tid 0x400 0 0x40 0) (fun _ => 0) (m₁ rd') (m₂ rd') ∧
      DelStep A (fun _ => 0) (m₁ rd') (m₂ rd')) ∧
    (DelStepAt A (.skip 0 tid 0x400 1 0x80 SD) (fun _ => 0) (m₂ rd') (m₃ rd') ∧
      DelStep A (fun _ => 0) (m₂ rd') (m₃ rd')) :=
  ⟨⟨plainS hS, (plainS hS).toDelStep⟩, ⟨skipP hM, (skipP hM).toDelStep⟩,
    ⟨skipF hM, (skipF hM).toDelStep⟩⟩

/-- **The converse at these pairs** (`DelStepAt.of_scanLive`): the merged
drop at the single-threaded `2` with no record open is `plainLive`, and at
the frozen `LEAN_RC_STICKY_DROP` it is `skip`. -/
theorem relabelConv {rd rd' : ByteReader} (hS : (VS 2).WF A rd) (hM : Va.WF A rd') :
    DelStepAt A (.plainLive 0 tid 0x400 0 0x40) (fun _ => 0) (n₁ rd) (n₂ rd) ∧
      DelStepAt A (.skip 0 tid 0x400 1 0x80 SD) (fun _ => 0) (m₂ rd') (m₃ rd') := by
  have h1 := DelStepAt.of_scanLive (A := A) (s := n₁ rd) (s' := n₂ rd)
    (i := 0) (r := ⟨some (0x400, 0), [], none⟩) (o := Q) (ow := box 2) (rc' := 1) tid rfl rfl rfl rfl
    (by decide) ((hS.1.objAt rfl).delScanRead 0) rfl (hS.countWordAt rfl) (by decide)
    (rcUpd (o := box 2) rfl rfl
      (by show VS 1 = (⟨(HS 2).setRc 0x40 1, [], _⟩ : AllocView); rw [setRc_S]; rfl))
    rfl rfl (by dsimp only [n₁, n₂]; decide) rfl rfl (by decide)
  have h2 := DelStepAt.of_scanLive (A := A) (s := m₂ rd') (s' := m₃ rd')
    (i := 0) (r := ⟨some (0x400, 1), [], none⟩) (o := R (-1)) (ow := box SD) (rc' := SD) tid rfl rfl rfl
    rfl (by decide) (scanR (wfR hM) (((hW₁ hM).1.objAt rfl).delScanRead 1)) rfl
    (cwM ((hW₁ hM).countWordAt rfl) (by decide)) (by decide)
    (RcUpdate.self (show Va.heap 0x80 = some (box SD) from rfl)
      (cwM ((hW₁ hM).countWordAt rfl) (by decide)))
    rfl rfl (by dsimp only [m₂, m₃]; decide) rfl rfl (by decide)
  simp only [show 1 < (RelySteps.box 2).1.rc by decide, show ¬ 1 < (box SD).1.rc by decide, ↓reduceIte]
    at h1 h2
  exact ⟨h1, h2⟩

/-! ### The call's get window token in the deletion's frame (GETWIN-2)

The deletion's own steps run `lean_dec_ref_cold`'s free loop and
`lean_del_core`, not `lean_st_ref_get`, so they keep the call's window
token: `DelOwnFrame`, `OwnDelStart.start` and `DelSameResult` each require it
kept, and `DelOwnFrame` and `OwnDelStart.start` also require it closed
(`noWin`, GETWIN-2). The steps above keep it closed (`ownStartM`, `loopM`,
`runMT`); a step that moves it, or runs with it open, is none of them. -/

/-- A state with the call's window open on `0x400`. -/
def σw (g : GState) : RunState := { σ g with callWin := some 0x400 }

/-- **Two results alike, the call's window open on both**: the frame admits
an open window it keeps. -/
theorem sameResult_open (g : GState) : DelSameResult (σw g) (σw g) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Perm.refl _⟩

/-- **Results differing only in the call's window are not alike.** -/
theorem not_sameResult_win (g : GState) : ¬ DelSameResult (σ g) (σw g) := fun h => by
  have := h.callWin
  simp [σ, σw] at this

/-- **A step opening the call's window is no deletion frame.** -/
theorem not_ownFrame_win (g : GState) : ¬ DelOwnFrame (σ g) (σw g) := fun h => by
  have := h.callWin
  simp [σ, σw] at this

section
variable {rd : ByteReader}

/-- **The deletion's start opening the call's window is no `OwnDelStart`**
(`ownStartM`'s states, the window opened at its end). -/
theorem not_ownStart_win :
    ¬ OwnDelStart A tid 0x400 (single 0x400) (fun _ => 0) (σ (m₀ rd)) (σw (m₁ rd)) := fun h => by
  have := h.callWin_none.2
  simp [σ, σw] at this

/-- **A deletion start inside the call's open window is no `OwnDelStart`**,
the window kept (`OwnDelStart`'s `noWin`: in `lean_st_ref_get`'s window the
call's thread runs only the saved word's increment, io.cpp:1539-1542 at the
pin 4b0b4e96). -/
theorem not_ownStart_open :
    ¬ OwnDelStart A tid 0x400 (single 0x400) (fun _ => 0) (σw (m₀ rd)) (σw (m₁ rd)) := fun h => by
  have := h.callWin_none.1
  simp [σ, σw] at this

end

/-- **A deletion step inside the call's open window is no `DelOwnFrame`**,
the window kept (`DelOwnFrame`'s `noWin`, as `OwnDelStart`'s). -/
theorem not_ownFrame_open (g : GState) : ¬ DelOwnFrame (σw g) (σw g) := fun h => by
  have := h.noWin
  simp [σ, σw] at this

end LeanObjectModelTests.OwnDelRun
