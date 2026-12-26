/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel.DelQuietBytes
import LeanObjectModelTests.DelQuiet

/-!
# Tests for `DelQuietBytes`: the split deletion's bytes against the landing's

- **An interleaved run, quiet, with a byte written outside `R`**
  (`DelQuietRich`): `DelQuietSkip`'s own-only deletion of the shared root
  `R` from `DelPhase`'s open release (reached from an idle entry), with another
  thread's step between the call's test of `0x100` and its add: a scratch
  store (`PrimX.scratch`) at `0x200`, apart from every object and block,
  while every survivor holds its entry lifetime and the record is open.
  `QuietCount` holds, and `QuietBytes` holds on every byte but `0x200`
  (`R`). `DelWalk.quiet_bytes` gives, against every `.ok` outcome of the
  atomic drop (one exists), the landing's bytes at the exit on the changed
  count words of `0xC0` and `0x100`, the unchanged words of `0x40` and `0x80`,
  and a payload byte; `DelWalk.quiet_countWord` the landing's counts on the
  words of `0x80` (sticky, its drop skipped) and `0x100`; the exit's byte at
  `0x200` differs from the landing's. The ledger's rows about the support
  at the exit are the skipped drop of `0x80`, the landing's skips about the
  support up to order (`DelWalk.quiet_ledger`).
- **The bytes need the counts** (`DelQuietHandoff.bytes_need_count`): on
  `DelAccountHandoff`'s run, which `QuietCount` refutes, the other thread's
  edges keep the byte `0x104` (`QuietBytes` on it holds), which is off the
  landing's freed storage; the call's claim of `0x100` writes its null link
  there, `0`, while the landing keeps the entry's `16` (the box's size
  byte): `DelWalk.quiet_bytes`' conclusion fails without `QuietCount`.
- **The own-only run's bytes** (`DelQuietSkip.bytesK`):
  `OwnDelRunOnly.bytes_final` against the final landing.
-/

namespace LeanObjectModelTests.DelQuietRich

open LeanObjectModel
open LeanObjectModelTests.GlobalInv (heldOf globalCount_of_check mem_of_lookup)
open LeanObjectModelTests.RelySteps (box)
open LeanObjectModelTests.OwnDelRun
open LeanObjectModelTests.DelRecord (notPend0)
open LeanObjectModelTests.DelPhase (pre₀)
open LeanObjectModelTests.DelQuietSkip (S2 Vg Vh Vi rdA rdB n₅ n₆ n₇ n₈ n₉ commitA checkB commitB
  freeB finishB finK)
open LeanObjectModelTests.DelQuietHandoff (mem_domM)

private abbrev A : AddrProfile := .aarch64_va48

/-! ## The scratch store -/

/-- `rd` with a different byte at `0x200`. -/
def scr (rd : ByteReader) : ByteReader := fun x =>
  if x = 0x200 then (if rd 0x200 = some 0 then some 1 else some 0) else rd x

theorem scr_ne (rd : ByteReader) : scr rd 0x200 ≠ rd 0x200 := by
  simp only [scr, ite_true]
  split <;> rename_i h
  · rw [h]; decide
  · exact fun e => h e.symm

theorem scr_off (rd : ByteReader) {x : Nat} (h : x ≠ 0x200) : scr rd x = rd x := by simp [scr, h]

/-- Every view of the run has `0x200` apart. -/
theorem apartX (rR r2 r3 : Int) : (VM rR r2 r3).Apart 0x200 1 := by
  refine ⟨fun a o ha => ?_, fun _ h => (by cases h), fun b hb => ?_⟩
  · have := mem_of_lookup (l := lM rR r2 r3) ha
    simp only [lM, List.mem_cons, List.mem_nil_iff, or_false] at this
    have e : ∀ r : Int, (RelySteps.box r).extent = 16 := fun r => by
      rw [Obj.extent_eq_of (o' := RelySteps.box r) (o := RelySteps.box 0) rfl rfl]; decide
    rcases this with h | h | h | h | h <;> cases h <;> first | exact .inl (by decide) | decide | (rw [e]; decide)
  · simp only [VM, blocksM, List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide

/-- A store apart from every object keeps the view consistent. -/
theorem wf_scr {V : AllocView} {rd rd' : ByteReader} (hV : V.WF A rd)
    (h : ∀ x, rd' x ≠ rd x → V.Apart x 1 ∧ x < A.top) : V.WF A rd' := by
  obtain ⟨hE, h1, h2, h3, h4, hW⟩ := hV
  refine ⟨⟨fun a o ha => (hE.objAt ha).frame fun x h1 h2 => ?_, hE.2.1, hE.2.2⟩, h1, h2, h3, h4,
    fun x b hb => ?_⟩
  · apply Classical.byContradiction
    intro hne
    rcases (h x hne).1.1 a o ha with h3 | h3 <;> omega
  · by_cases hx : rd' x = rd x
    · exact hW x b (hx ▸ hb)
    · exact (h x hx).2

theorem scr_cond (rd : ByteReader) (rR r2 r3 : Int) :
    ∀ x, scr rd x ≠ rd x → (VM rR r2 r3).Apart x 1 ∧ x < A.top := fun x hx => by
  by_cases h : x = 0x200
  · subst h; exact ⟨apartX rR r2 r3, by decide⟩
  · exact absurd (scr_off rd h) hx

/-- The run's readers commute with the store at `0x200`. -/
theorem rdA_scr (rd : ByteReader) : rdA (scr rd) = scr (rdA rd) := by
  funext x
  by_cases h : x = 0x200
  · subst h; simp [rdA, rd₁, wr, scr, rcBytes_length]
  · simp [rdA, rd₁, wr, scr, h, rcBytes_length]

theorem rdB_off (rd : ByteReader) {x : Nat} (h : x ≠ 0x200) : rdB (scr rd) x = rdB rd x := by
  simp [rdB, rdA, rd₁, wr, scr, h, rcBytes_length]

section
variable {rd : ByteReader} (hV : Va.WF A rd)
include hV

theorem hVs : Va.WF A (scr rd) := wf_scr hV (scr_cond rd _ _ _)

omit hV in
/-- The state before the store: `DelQuietSkip`'s test of `0x100`, the
record open. -/
theorem inv₆ : (n₆ rd).Inv :=
  ⟨globalCount_of_check (l := lM (-1) S2 (-2)) (hl := hA) (L := L₃) (D := [0x400]) (by decide),
    fun c hc => by
      simp only [n₆, List.mem_singleton] at hc; subst hc; exact ⟨40, List.mem_cons_self⟩⟩

omit hV in
/-- **Another thread's scratch store** (`PrimX.scratch`): the view, the
ledger and the references kept, one byte apart from everything changed. -/
theorem scrStep {Ψ : RetPolicy} {Q P : Nat → Prop} :
    EnvStepX A Ψ Q P (fun _ => 0) (fun _ => 0) (fun _ => 0) (n₆ rd) (n₆ (scr rd)) := by
  have hp := PrimX.scratch (A := A) (s := n₆ rd) (rd' := (n₆ (scr rd)).rd) fun x hx => by
    show Vg.Apart x 1 ∧ x < A.top
    have : rdA (scr rd) x ≠ rdA rd x := hx
    rw [rdA_scr] at this
    exact scr_cond (rdA rd) _ _ _ x this
  exact .prim ⟨hp, funext fun q => by simp [n₆], rfl, inv₆, rfl, rfl, rfl, rfl, rfl⟩

end

theorem not_changed_scr {s s' : GState} (hV : s'.V = s.V)
    (h : ∀ x, s'.rd x ≠ s.rd x → s.V.Apart x 1) (x : Nat) : ¬ s.Changed s' x := by
  rintro (hx | ⟨o, ho, hag⟩)
  · exact hx (by rw [hV])
  · apply hag
    intro y h1 h2
    apply Classical.byContradiction
    intro hne
    rcases (h y hne).1 x o ho with h3 | h3 <;> omega

section
variable {rd : ByteReader} (hV : Va.WF A rd)
include hV

omit hV in
/-- **The store as another thread's step** (`OtherStepT`): it changes no
object. -/
theorem envScr {Ψ : RetPolicy} {Q P : Nat → Prop} {cw : Nat → Prop} :
    OtherStepT A Ψ Q P tid cw (fun _ => 0) (fun _ => 0) (fun _ => 0) (σ (n₆ rd)) (σ (n₆ (scr rd))) where
  step := scrStep
  notCall := RunState.notCall_of_nil rfl rfl fun q => by simp [σ]
  notPending := notPend0 rfl (GState.markHeld_nil rfl)
    (fun q => by simp [σ, n₆, GState.pendHeld])
    (fun q => List.count_eq_zero.mpr (by simp [σ, n₆, L₃, L₂]))
  mine_eq := rfl
  access x hx := by
    rcases hx with hx | hx
    · refine absurd hx (not_changed_scr (s := (σ (n₆ rd)).g) (s' := (σ (n₆ (scr rd))).g) rfl
        (fun y hy => ?_) x)
      have : rdA (scr rd) y ≠ rdA rd y := hy
      rw [rdA_scr] at this
      exact (scr_cond (rdA rd) (-1) S2 (-2) y this).1
    · exact absurd hx (Nat.lt_irrefl 0)
  stores x o' y hx hlt := by
    change (σ (n₆ rd)).g.V.heap x = some o' at hx
    rw [hx] at hlt; exact absurd hlt (Nat.lt_irrefl _)
  notHeld _ _ _ _ _ := rfl
  visibleGain x o o' y ho ho' hlt _ _ := by
    change (σ (n₆ rd)).g.V.heap x = some o' at ho'
    rw [ho] at ho'; cases ho'; exact absurd hlt (Nat.lt_irrefl _)
  mineTok_eq := rfl
  hfTok_eq := rfl
  tokens _ h := by rcases h with h | h <;> exact h.elim
  staleRule _ _ _ _ hne := absurd rfl hne
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  newReserved _ h := absurd h (GState.not_reserved_nil rfl _)
  writerFrame _ hw _ := by simp [GState.writers, σ, n₆] at hw
  callMarks := rfl
  pend_eq := .inl rfl
  pendFrame := GState.PendKept.of_nil rfl
  callChecks _ := rfl
  callWriters _ _ := rfl
  checkAccess _ _ h := by simp [σ, n₆] at h
  callWin := rfl
  callWinRec _ h := by simp [σ, n₆] at h
  noCallLoan op hl := by cases op <;> simp [PendingOp.callLent, σ, n₆] at hl ⊢

/-- The call's add at `0x100` and the rest, after the store. -/
theorem walkTail {Ψ : RetPolicy} {Q P : Nat → Prop} :
    DelWalk A Ψ Q P tid (fun _ => 0) true 0 (σ (n₆ (scr rd)))
      [⟨true, fun _ => 0, fun _ => 0, σ (n₇ (scr rd))⟩, ⟨true, fun _ => 0, fun _ => 0, σ (n₈ (scr rd))⟩,
        ⟨true, fun _ => 0, fun _ => 0, σ (n₉ (scr rd))⟩]
      [.loop 0 (.commit 0 tid 0x400 3 0x100), .loop 0 (.free 0 tid 0x400), .finish 0] :=
  .loop (loopM rfl rfl rfl (commitB (hVs hV)) rfl rfl rfl rfl) <|
  .loop (loopM rfl rfl rfl (freeB (hVs hV)) rfl rfl rfl rfl) <|
  .finish finK

end

/-- The trace after the call's start: `DelQuietSkip`'s, the store between
the test of `0x100` and its add. -/
def trS (rd : ByteReader) : List RunStep :=
  [⟨true, fun _ => 0, fun _ => 0, σ (m₂ rd)⟩, ⟨true, fun _ => 0, fun _ => 0, σ (m₃ rd)⟩,
    ⟨true, fun _ => 0, fun _ => 0, σ (m₄ rd)⟩, ⟨true, fun _ => 0, fun _ => 0, σ (n₅ rd)⟩,
    ⟨true, fun _ => 0, fun _ => 0, σ (n₆ rd)⟩, ⟨false, fun _ => 0, fun _ => 0, σ (n₆ (scr rd))⟩,
    ⟨true, fun _ => 0, fun _ => 0, σ (n₇ (scr rd))⟩, ⟨true, fun _ => 0, fun _ => 0, σ (n₈ (scr rd))⟩,
    ⟨true, fun _ => 0, fun _ => 0, σ (n₉ (scr rd))⟩]

def spS : List DelEdge :=
  [.loop 0 (.skip 0 tid 0x400 0 0x40 0), .loop 0 (.skip 0 tid 0x400 1 0x80 SD),
    .loop 0 (.check 0 tid 0x400 2 0xC0 SD1), .loop 0 (.commit 0 tid 0x400 2 0xC0),
    .loop 0 (.check 0 tid 0x400 3 0x100 (-2)), .env .keep 0,
    .loop 0 (.commit 0 tid 0x400 3 0x100), .loop 0 (.free 0 tid 0x400), .finish 0]

/-- **The walk**, from the cut after the call's split start (`ownStartM`)
at `DelPhase`'s open release. -/
theorem walkS {rd : ByteReader} (hV : Va.WF A rd) :
    DelWalk A [] (fun _ => False) (fun _ => False) tid (fun _ => 0) true 0 (σ (m₁ rd)) (trS rd) spS :=
  .loop (loopM rfl rfl rfl (skipP hV) rfl rfl rfl rfl) <|
  .loop (loopM rfl rfl rfl (skipF hV) rfl rfl rfl rfl) <|
  .loop (loopM rfl rfl rfl (checkS hV) rfl rfl rfl rfl) <|
  .loop (loopM rfl rfl rfl (commitA hV) rfl rfl rfl rfl) <|
  .loop (loopM rfl rfl rfl (checkB hV) rfl rfl rfl rfl) <|
  .env ⟨_, envScr (cw := fun _ => False)⟩ (fun _ => ⟨rfl, rfl, rfl⟩) rfl rfl <|
  walkTail hV

/-- **Quiet for the counts, the support live** (`QuietCount`): the store
keeps the view and the deletion set. -/
theorem quietS (rd : ByteReader) (T : Nat → Bool) : QuietCount (σ (m₁ rd)) (trS rd) spS T := by
  intro m e i₁ hm x _ _
  have hm9 : m < 9 := (List.getElem?_eq_some_iff.mp hm).1
  match m, hm9, hm with
  | 5, _, _ => exact ⟨rfl, Iff.rfl, fun _ => Iff.rfl⟩
  | 0, _, hm | 1, _, hm | 2, _, hm | 3, _, hm | 4, _, hm | 6, _, hm | 7, _, hm | 8, _, hm =>
    simp [spS] at hm
  | _ + 9, _, _ => omega

/-- The client's bytes: every byte but the store's. -/
def RS : Nat → Prop := (· ≠ 0x200)

/-- **Quiet for the bytes on `RS`** (`QuietBytes`), the store's byte
excluded. -/
theorem bytesS (rd : ByteReader) : QuietBytes (σ (m₁ rd)) (trS rd) spS RS := by
  intro m e i₁ hm x hx
  have hm9 : m < 9 := (List.getElem?_eq_some_iff.mp hm).1
  match m, hm9, hm with
  | 5, _, _ =>
    show rdA (scr rd) x = rdA rd x
    rw [rdA_scr]; exact scr_off _ hx
  | 0, _, hm | 1, _, hm | 2, _, hm | 3, _, hm | 4, _, hm | 6, _, hm | 7, _, hm | 8, _, hm =>
    simp [spS] at hm
  | _ + 9, _, _ => omega

/-- The other thread's store changes a byte off `RS`, at an edge where the
support is live. -/
theorem store_off (rd : ByteReader) :
    ¬ RS 0x200 ∧ (cutAt (σ (m₁ rd)) (trS rd) 6).g.rd 0x200 ≠ (cutAt (σ (m₁ rd)) (trS rd) 5).g.rd 0x200 ∧
      liveAt (σ (m₁ rd)) (trS rd) 0x100 5 = some 0 := by
  refine ⟨fun h => h rfl, ?_, rfl⟩
  show rdA (scr rd) 0x200 ≠ rdA rd 0x200
  rw [rdA_scr]; exact scr_ne _

/-- The landing's freed storage is the root's. -/
theorem freedStore_root {x : Nat} (h : freedStore Va.heap Va.blocks [0x400] x) :
    0x400 ≤ x ∧ x < 0x428 := by
  obtain ⟨c, hc, h⟩ := h
  simp only [List.mem_singleton] at hc; subst hc
  rcases h with ⟨o, ho, h1, h2⟩ | ⟨n, hn, h1, h2⟩
  · obtain rfl : o = R (-1) := Option.some.inj (ho.symm.trans rfl)
    have : (R (-1)).extent = 40 := by decide
    omega
  · have : n = 40 := by
      simp [Va, VM, blocksM] at hn; exact hn
    omega

theorem landS {rd : ByteReader} (hV : Va.WF A rd) {VA : AllocView} {rdL : ByteReader}
    (hc : DecRefCold 0x400 Va rd (.ok (VA, rdL))) :
    ∃ HA, Deletion Va.heap 0x400 [0x400] HA ∧ DeletionBytes Va.blocks Va.heap HA [0x400] rd rdL := by
  obtain ⟨o, ho, hm⟩ := hc
  obtain rfl : o = R (-1) := Option.some.inj (ho.symm.trans rfl)
  have h1 : decRefCold (R (-1)).1.rc = none := by decide
  rw [h1] at hm
  obtain ⟨F, HA, hD, -, hDB⟩ := hm
  have hF : F = [0x400] :=
    ((walkS hV).quiet (ownStartM hV) (pre₀ hV) hD (quietS rd _)).1.symm.trans rfl
  subst hF
  exact ⟨HA, hD, hDB⟩

/-- **The exit's bytes are the landing's** (`DelWalk.quiet_bytes`,
`DelWalk.quiet_countWord`), against every `.ok` outcome of the atomic
drop: on the changed words of `0xC0` and `0x100`, the unchanged words of
`0x40` and `0x80` and the payload byte `0x88`; the counts on the words of
`0x80` and `0x100` the landing's; off `RS`, at the store, they differ. -/
theorem bytes_rich {rd : ByteReader} (hV : Va.WF A rd) (VA : AllocView) (rdL : ByteReader)
    (hc : DecRefCold 0x400 Va rd (.ok (VA, rdL))) :
    (∀ i < 4, (RunStep.last (σ (m₁ rd)) (trS rd)).g.rd (0xC0 + i) = rdL (0xC0 + i)) ∧
    (∀ i < 4, (RunStep.last (σ (m₁ rd)) (trS rd)).g.rd (0x100 + i) = rdL (0x100 + i)) ∧
    (∀ i < 4, (RunStep.last (σ (m₁ rd)) (trS rd)).g.rd (0x40 + i) = rdL (0x40 + i)) ∧
    (∀ i < 4, (RunStep.last (σ (m₁ rd)) (trS rd)).g.rd (0x80 + i) = rdL (0x80 + i)) ∧
    (RunStep.last (σ (m₁ rd)) (trS rd)).g.rd 0x88 = rdL 0x88 ∧
    BytesAt (RunStep.last (σ (m₁ rd)) (trS rd)).g.rd 0x80 (rcBytes SD) ∧
    BytesAt (RunStep.last (σ (m₁ rd)) (trS rd)).g.rd 0x100 (rcBytes (-1)) ∧
    (RunStep.last (σ (m₁ rd)) (trS rd)).g.rd 0x200 ≠ rdL 0x200 := by
  obtain ⟨HA, hD, hDB⟩ := landS hV hc
  have hq := quietS rd (quietT Va.heap [0x400])
  have hQB := (walkS hV).quiet_bytes (ownStartM hV) (pre₀ hV) hD hDB hq (bytesS rd)
  have key : ∀ x, x < 0x400 → x ≠ 0x200 →
      (RunStep.last (σ (m₁ rd)) (trS rd)).g.rd x = rdL x := fun x h1 h2 =>
    hQB x h2 fun h => by have := freedStore_root h; omega
  have hT : ∀ c, c ∈ [0x40, 0x80, 0xC0, 0x100] → quietT Va.heap [0x400] c = true := by decide
  have hcw : ∀ c, c ∈ [0x40, 0x80, 0xC0, 0x100] → ∀ (rc rc' : Int),
      Va.heap c = some (RelySteps.box rc) → decN rc 1 = some rc' →
      HA c = some (RelySteps.box rc') := by
    intro c hcm rc rc' hc hd
    obtain ⟨rc'', hdec, hHA⟩ := hD.survivors c (RelySteps.box rc) hc (by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcm
      rcases hcm with rfl | rfl | rfl | rfl <;> decide)
    have he : edgesFrom Va.heap [0x400] c = 1 := by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcm
      rcases hcm with rfl | rfl | rfl | rfl <;> decide
    rw [he] at hdec
    have := Option.some.inj (hdec.symm.trans hd)
    subst this
    rw [hHA]; rfl
  refine ⟨fun i hi => key _ (by omega) (by omega), fun i hi => key _ (by omega) (by omega),
    fun i hi => key _ (by omega) (by omega), fun i hi => key _ (by omega) (by omega),
    key _ (by omega) (by omega), ?_, ?_, ?_⟩
  · have := (walkS hV).quiet_countWord (ownStartM hV) (pre₀ hV) hD hq (bytesS rd)
      (hT 0x80 (by decide)) (hcw 0x80 (by decide) SD SD rfl (by decide)) (fun i hi => by show _ + i ≠ 0x200; omega)
    exact this
  · have := (walkS hV).quiet_countWord (ownStartM hV) (pre₀ hV) hD hq (bytesS rd)
      (hT 0x100 (by decide)) (hcw 0x100 (by decide) (-2) (-1) rfl (by decide)) (fun i hi => by show _ + i ≠ 0x200; omega)
    exact this
  · have hL : rdL 0x200 = rd 0x200 := by
      refine hDB.1 0x200 (fun c hcF o _ => ?_) (fun c hcF n hn => ?_) (fun c o _ hco _ _ => ?_)
      · simp only [List.mem_singleton] at hcF; subst hcF; exact .inl (by decide)
      · simp only [List.mem_singleton] at hcF; subst hcF; exact .inl (by decide)
      · have := mem_domM hco
        simp only [LeanObjectModelTests.DelQuietHandoff.domM, List.mem_cons, List.mem_nil_iff,
          or_false] at this
        rcases this with rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hL]
    show rdB (scr rd) 0x200 ≠ rd 0x200
    have : rdB (scr rd) 0x200 = scr rd 0x200 := by simp [rdB, rdA, rd₁, wr, rcBytes_length]
    rw [this]; exact scr_ne rd

/-- **An `.ok` outcome of the atomic drop exists** (`DropPreGlobal.exists_decRefCold`),
so `bytes_rich` is not vacuous. -/
theorem rich_exists {rd : ByteReader} (hV : Va.WF A rd) :
    ∃ VA rdL, DecRefCold 0x400 Va rd (.ok (VA, rdL)) := (pre₀ hV).exists_decRefCold

end LeanObjectModelTests.DelQuietRich

namespace LeanObjectModelTests.DelQuietHandoff

open LeanObjectModel
open LeanObjectModelTests.RelySteps (box)
open LeanObjectModelTests.OwnDelRun (tid σ m₀ m₁ Va R rd₁ rd₂ rd₃ rd₄ rd₅ wr wr_writes wr_at ownStartM)
open LeanObjectModelTests.DelPhase (pre₀)
open LeanObjectModelTests.DelAccountHandoff (trRest spM walkM)

private abbrev A : AddrProfile := .aarch64_va48

/-- **The bytes need the counts**: on the hand-off, the other thread's
edges keep `0x104` (`QuietBytes`), off the landing's freed storage, but the
run is not quiet for the counts, and the exit's byte there (the claimed
child's null link, `0`) is not the landing's (the entry's size byte, `16`). -/
theorem bytes_need_count {rd : ByteReader} (hV : Va.WF A rd) :
    QuietBytes (σ (m₁ rd)) (trRest rd) spM (· = 0x104) ∧
    (RunStep.last (σ (m₁ rd)) (trRest rd)).g.rd 0x104 = some 0 ∧
    ∀ VA rdL, DecRefCold 0x400 Va rd (.ok (VA, rdL)) → ∃ F HA,
      Deletion Va.heap 0x400 F HA ∧ DeletionBytes Va.blocks Va.heap HA F rd rdL ∧
      ¬ QuietCount (σ (m₁ rd)) (trRest rd) spM (quietT Va.heap F) ∧
      ¬ freedStore Va.heap Va.blocks F 0x104 ∧ rdL 0x104 = some 16 := by
  refine ⟨fun m e i₁ hm x hx => ?_, ?_, fun VA rdL hc => ?_⟩
  · subst hx
    have hm13 : m < 13 := (List.getElem?_eq_some_iff.mp hm).1
    match m, hm13, hm with
    | 3, _, _ => show (rd₁ rd) 0x104 = (rd₁ rd) 0x104; rfl
    | 4, _, _ =>
      show (rd₂ rd) 0x104 = (rd₁ rd) 0x104
      exact wr_writes _ _ _ _ (.inr (by rw [rcBytes_length]; decide))
    | 7, _, _ =>
      show (rd₄ rd) 0x104 = (rd₃ rd) 0x104
      exact wr_writes _ _ _ _ (.inr (by rw [rcBytes_length]; decide))
    | 0, _, hm | 1, _, hm | 2, _, hm | 5, _, hm | 6, _, hm | 8, _, hm | 9, _, hm | 10, _, hm
    | 11, _, hm | 12, _, hm => simp [spM] at hm
    | _ + 13, _, _ => omega
  · show rd₅ rd (0x100 + 4) = some 0
    rw [show rd₅ rd = wr (rd₄ rd) 0x100 (leBytes 6 0) from rfl, wr_at _ _ _ 4 (by decide)]
    rfl
  · obtain ⟨o, ho, hm⟩ := hc
    obtain rfl : o = R (-1) := Option.some.inj (ho.symm.trans rfl)
    have h1 : decRefCold (R (-1)).1.rc = none := by decide
    rw [h1] at hm
    obtain ⟨F, HA, hD, -, hDB⟩ := hm
    have h100 := not_mem_100 hD
    have hext : ∀ c ∈ domM, c ≠ 0x100 →
        (Va.heap c).all fun o => decide (0x104 < c ∨ c + o.extent ≤ 0x104) := by decide
    have hblk : ∀ b ∈ Va.blocks, b.1 ≠ 0x100 → 0x104 < b.1 ∨ b.1 + b.2 ≤ 0x104 := by decide
    have hFS : ¬ freedStore Va.heap Va.blocks F 0x104 := by
      rintro ⟨c, hcF, h⟩
      have hne : c ≠ 0x100 := fun e => h100 (e ▸ hcF)
      rcases h with ⟨o, hco, h1, h2⟩ | ⟨n, hn, h1, h2⟩
      · have := hext c (mem_domM hco) hne
        rw [hco] at this
        simp only [Option.all_some, decide_eq_true_eq] at this
        omega
      · have := hblk (c, n) hn hne
        omega
    have h16 : rd 0x104 = some 16 := by
      have := (hV.1.objAt (show Va.heap 0x100 = some (box (-2)) from rfl)).2.2.1 4 (by decide)
      rw [this]; rfl
    refine ⟨F, HA, hD, hDB, not_quiet rd hD, hFS, ?_⟩
    rw [← h16]
    refine hDB.1 0x104 (fun c hcF o hco => ?_) (fun c hcF n hn => ?_) (fun c o _ hco _ _ => ?_)
    · exact Classical.byContradiction fun hn => hFS ⟨c, hcF, .inl ⟨o, hco, by omega, by omega⟩⟩
    · exact Classical.byContradiction fun hn' => hFS ⟨c, hcF, .inr ⟨n, hn, by omega, by omega⟩⟩
    · have := mem_domM hco
      simp only [domM, List.mem_cons, List.mem_nil_iff, or_false] at this
      rcases this with rfl | rfl | rfl | rfl | rfl <;> decide

end LeanObjectModelTests.DelQuietHandoff

namespace LeanObjectModelTests.DelQuietSkip

open LeanObjectModel
open LeanObjectModelTests.OwnDelRun
open LeanObjectModelTests.DelPhase (pre₀)

private abbrev A : AddrProfile := .aarch64_va48

/-- **The own-only run's bytes are the final landing's** off its freed
storage (`OwnDelRunOnly.bytes_final`). -/
theorem bytesK {rd : ByteReader} (hV : Va.WF A rd) :
    ∃ sA, OwnRel A tid (fun _ => 0) [] (.final 0x400) (single 0x400) (fun _ => 0) (σ (m₀ rd)) sA ∧
      ∃ F, Deletion Va.heap 0x400 F sA.g.V.heap ∧
        ∀ x, ¬ freedStore Va.heap Va.blocks F x → (σ (n₉ rd)).g.rd x = sA.g.rd x := by
  obtain ⟨_, _, cold⟩ := (pre₀ hV).exists_decRefCold
  obtain ⟨_, hA⟩ := OwnRel.final_avail (hf := fun _ => 0) (W := []) (s := σ (m₀ rd)) (o := R (-1))
    List.mem_cons_self rfl (by decide) (pre₀ hV) cold (GState.callIdle_nil rfl) rfl
  exact ⟨_, hA, (runK hV).bytes_final hA⟩

end LeanObjectModelTests.DelQuietSkip
