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

/-- A spine erasing to `spS`'s has its one other thread's edge at `5`. -/
theorem env_idx {sp : List DelEdge} (hsp : sp.map DelEdge.erase = spS.map DelEdge.erase) {m : Nat}
    {e : DelsEdit} {i₁ : Nat} (hm : sp[m]? = some (.env e i₁)) : m = 5 := by
  have h := congrArg (fun l => l[m]?) hsp
  simp only [List.getElem?_map, hm, Option.map_some] at h
  have hl : m < 9 := by
    have := (List.getElem?_eq_some_iff.mp hm).1
    have hlen := congrArg List.length hsp
    simp only [List.length_map] at hlen
    rw [hlen] at this; exact this
  match m, hl with
  | 5, _ => rfl
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 6, _ | 7, _ | 8, _ => simp [spS, DelEdge.erase] at h
  | _ + 9, h => omega

/-- **Quiet for the counts, the support live** (`QuietCount`), on any
spine erasing to `spS`'s: the store keeps the view and the deletion set. -/
theorem quietSG (rd : ByteReader) (T : Nat → Bool) {sp : List DelEdge}
    (hsp : sp.map DelEdge.erase = spS.map DelEdge.erase) : QuietCount (σ (m₁ rd)) (trS rd) sp T := by
  intro m e i₁ hm x _ _
  obtain rfl := env_idx hsp hm
  exact ⟨rfl, Iff.rfl, fun _ => Iff.rfl⟩

theorem quietS (rd : ByteReader) (T : Nat → Bool) : QuietCount (σ (m₁ rd)) (trS rd) spS T :=
  quietSG rd T rfl

/-- The client's bytes: every byte but the store's. -/
def RS : Nat → Prop := (· ≠ 0x200)

/-- **Quiet for the bytes on `RS`** (`QuietBytes`), on any spine erasing
to `spS`'s: the store's byte excluded. -/
theorem bytesSG (rd : ByteReader) {sp : List DelEdge}
    (hsp : sp.map DelEdge.erase = spS.map DelEdge.erase) : QuietBytes (σ (m₁ rd)) (trS rd) sp RS := by
  intro m e i₁ hm x hx
  obtain rfl := env_idx hsp hm
  show rdA (scr rd) x = rdA rd x
  rw [rdA_scr]; exact scr_off _ hx

theorem bytesS (rd : ByteReader) : QuietBytes (σ (m₁ rd)) (trS rd) spS RS := bytesSG rd rfl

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

/-! ## The sequenced window -/

section Window

open LeanObjectModelTests.DelAccountHandoff (stStart seqStart cutEH)
open LeanObjectModelTests.DelPhase (HM_none)

variable {Ψ : RetPolicy} {Q₀ Q P : Nat → Prop}

/-- **The run after the start, sequenced** (`SeqRD`): `walkS`'s steps,
the store as another thread's `keep` edit with the record open. -/
theorem seqS {rd : ByteReader} (hV : Va.WF A rd) :
    SeqRD A Ψ Q₀ Q P tid (fun _ => 0) (GRunS.endW [] (σ (m₀ rd)) [stStart rd]) (.del 0x400 0)
      (σ (m₁ rd)) (trS rd) (.base .idle) :=
  .own (.inr (.inr (.inl ⟨0x400, 0, _, rfl, rfl, rfl, rfl, loopM rfl rfl rfl (skipP hV) rfl rfl rfl rfl⟩)))
    (fun _ h => by simp [σ, m₁] at h) (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ, m₁] at hw)
    (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ, m₁] at hw) <|
  .own (.inr (.inr (.inl ⟨0x400, 0, _, rfl, rfl, rfl, rfl, loopM rfl rfl rfl (skipF hV) rfl rfl rfl rfl⟩)))
    (fun _ h => by simp [σ, m₂] at h) (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ, m₂] at hw)
    (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ, m₂] at hw) <|
  .own (.inr (.inr (.inl ⟨0x400, 0, _, rfl, rfl, rfl, rfl, loopM rfl rfl rfl (checkS hV) rfl rfl rfl rfl⟩)))
    (fun _ h => by simp [σ, m₃] at h) (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ, m₃] at hw)
    (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ, m₃] at hw) <|
  .own (.inr (.inr (.inl ⟨0x400, 0, _, rfl, rfl, rfl, rfl, loopM rfl rfl rfl (commitA hV) rfl rfl rfl rfl⟩)))
    (fun _ h => by simp [σ, m₄] at h) (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ, m₄] at hw)
    (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ, m₄] at hw) <|
  .own (.inr (.inr (.inl ⟨0x400, 0, _, rfl, rfl, rfl, rfl, loopM rfl rfl rfl (checkB hV) rfl rfl rfl rfl⟩)))
    (fun _ h => by simp [σ, n₅] at h) (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ, n₅] at hw)
    (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ, n₅] at hw) <|
  .env envScr (.inr ⟨.keep, ⟨0x400, 0, 0, rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩, rfl, rfl⟩⟩) <|
  .own (.inr (.inr (.inl ⟨0x400, 0, _, rfl, rfl, rfl, rfl,
      loopM rfl rfl rfl (commitB (hVs hV)) rfl rfl rfl rfl⟩)))
    (fun _ h => by simp [σ, n₆] at h) (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ, n₆] at hw)
    (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ, n₆] at hw) <|
  .own (.inr (.inr (.inl ⟨0x400, 0, _, rfl, rfl, rfl, rfl,
      loopM rfl rfl rfl (freeB (hVs hV)) rfl rfl rfl rfl⟩)))
    (fun _ h => by simp [σ, n₇] at h) (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ, n₇] at hw)
    (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ, n₇] at hw) <|
  .own (.inr (.inr (.inr ⟨0x400, 0, rfl, rfl, rfl, rfl, finK⟩)))
    (fun _ h => by simp [σ, n₈] at h) (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ, n₈] at hw)
    (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ, n₈] at hw) (.done _ _ _)

/-- The whole trace from the open release. -/
def trMS (rd : ByteReader) : List RunStep := stStart rd :: trS rd

def viewsS : List AllocView := [Va, Va, Va, Va, Va, Vg, Vg, Vg, Vh, Vi, Vi]

theorem cut_viewS (rd : ByteReader) :
    ∀ k, k < 11 → (cutAt (σ (m₀ rd)) (trMS rd) k).g.V = viewsS.getD k Va
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ => rfl
  | _ + 11, h => absurd h (by omega)

theorem views_monoS : ∀ k, k < 10 → ∀ b, (viewsS.getD k Va).heap b = none →
    (viewsS.getD (k + 1) Va).heap b = none := by
  intro k hk b h
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => exact HM_none h
  | 8, _ =>
    simp only [viewsS, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
      Vi, AllocView.freeObj, LeanHeap.erase] at h ⊢
    split
    · rfl
    · exact h
  | 9, _ => exact h

theorem cut_monoS (rd : ByteReader) (k b : Nat)
    (h : (cutAt (σ (m₀ rd)) (trMS rd) k).g.V.heap b = none) :
    (cutAt (σ (m₀ rd)) (trMS rd) (k + 1)).g.V.heap b = none := by
  by_cases hk : k < 10
  · rw [cut_viewS rd (k + 1) (by omega)]; rw [cut_viewS rd k (by omega)] at h
    exact views_monoS k hk b h
  · have hl : (trMS rd).length = 10 := rfl
    rw [cutAt, List.take_of_length_le (by omega)]; rw [cutAt, List.take_of_length_le (by omega)] at h
    exact h

theorem cut_nowriterS (rd : ByteReader) :
    ∀ u ∈ σ (m₀ rd) :: (trMS rd).map RunStep.post, ∀ w, PendingOp.writer w ∉ u.g.pend := by
  intro u hu w
  simp only [trMS, trS, stStart, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [σ, m₀, m₁, m₂, m₃, m₄, n₅, n₆, n₇, n₈, n₉]

theorem ob_trMS (rd : ByteReader) :
    ∀ pre post c p u₁, trMS rd = pre ++ ⟨true, c, p, u₁⟩ :: post →
      OwnLayOb A (fun _ => 0) [] [] (RunStep.last (σ (m₀ rd)) pre) u₁ := by
  intro pre post c p u₁ e
  have e₀ : cutAt (σ (m₀ rd)) (trMS rd) pre.length = RunStep.last (σ (m₀ rd)) pre := by
    rw [cutAt, e, List.take_left]
  have e₁ : cutAt (σ (m₀ rd)) (trMS rd) (pre.length + 1) = u₁ := by
    rw [cutAt, e, List.take_length_add_append, List.take_succ_cons, List.take_zero,
      RunStep.last_append]
  have hmem := RunStep.last_mem_cuts (σ (m₀ rd)) pre (⟨true, c, p, u₁⟩ :: post)
  rw [← e] at hmem
  refine ⟨(fun _ h => nomatch h), fun b o h h₁ => ?_, fun w hw => absurd hw (cut_nowriterS rd _ hmem w),
    (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  rw [← e₀] at h; rw [← e₁, cut_monoS rd _ b h] at h₁; cases h₁

/-- **The sequenced window with the bytes** (`SeqRD.window_quiet_bytes`
from the open release reached from entry, `cutEH`; `DelWalk.erase_eq`
pins the window's spine to `spS`'s once erased): against every `.ok`
outcome of the atomic drop, the window's walk is quiet on the landing's
support for the counts and on `RS` for the bytes, so the exit's bytes on
`RS` off the landing's freed storage are the outcome's, with the counts'
result. -/
theorem window_rich {rd : ByteReader} (hV : Va.WF A rd) (VA : AllocView) (rdL : ByteReader)
    (hc : DecRefCold 0x400 Va rd (.ok (VA, rdL))) :
    QuietCountResult (σ (m₁ rd)) (trS rd) spS (quietT Va.heap [0x400]) [0x400] VA ∧
      ∀ x, RS x → ¬ freedStore Va.heap Va.blocks [0x400] x →
        (RunStep.last (σ (m₁ rd)) (trS rd)).g.rd x = rdL x := by
  obtain ⟨-, d, tr₁, tr₂, sp, etr, hw, hend, hres⟩ :=
    SeqRD.window_quiet_bytes (Ψ := []) (Q₀ := fun _ => False) (Q := fun _ => False)
      (P := fun _ => False) (W := []) (seqStart hV) (seqS hV) (fun _ h => h) (fun _ h => h.elim)
      (fun _ => []) (fun pre post c' p' u₁ _ _ e _ => ob_trMS rd pre post c' p' u₁ e)
      (fun _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl) (cutEH hV) (pre₀ hV)
  have wS := walkS hV
  have hr : (σ (m₁ rd)).g.dels[0]? = some ⟨some (0x400, 0), [], none⟩ := rfl
  have h₂ : tr₂ = [] := by
    rcases hend with ⟨-, h₂⟩ | ⟨hd, -⟩
    · exact h₂
    · rw [etr] at wS; exact hw.done_prefix hd wS hr hr
  subst h₂
  rw [List.append_nil] at etr; subst etr
  obtain ⟨hd, hsp⟩ := hw.erase_eq wS hr hr
  subst hd
  obtain ⟨F, HA, hD, hVA, -, hcont⟩ := hres VA rdL hc
  obtain ⟨HA', hD', -⟩ := landS hV hc
  obtain rfl : F = [0x400] := Deletion.frees_eq hD hD'
  obtain ⟨hR, hB⟩ := hcont rfl (quietSG rd _ hsp)
  refine ⟨?_, hB RS (bytesSG rd hsp)⟩
  rw [hVA]
  exact wS.quiet (ownStartM hV) (pre₀ hV) hD (quietS rd _)

end Window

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

/-! ## The call-first hand-off, not quiet -/

namespace LeanObjectModelTests.DelQuietHandoff1

open LeanObjectModel
open LeanObjectModelTests.OwnDelRun (tid σ m₁ Va R)
open LeanObjectModelTests.DelQuietHandoff (not_mem_100)
open LeanObjectModelTests.DelAccountHandoff1 (trRest₁ spM₁ walkM₁)

private abbrev A : AddrProfile := .aarch64_va48

/-- The entry heap's deletion loop from the root frees the root alone. -/
theorem loop₁ : delLoop Va.heap 1 (delCnt₀ Va.heap) 0x400 [] = some [0x400] := by decide

/-- **The landing frees the root alone**, by its loop (`Deletion.lifo`). -/
theorem frees_landing {F : List Nat} {HA : LeanHeap} (hD : Deletion Va.heap 0x400 F HA) :
    F = [0x400] := by
  obtain ⟨N, hN⟩ := hD.lifo
  have h1 := delLoop_mono N loop₁
  have h2 := delLoop_mono 1 hN
  rw [Nat.add_comm] at h2
  exact Option.some.inj (h2.symm.trans h1)

/-- **The call-first hand-off, against its landing**: both free the root
alone, but the other thread's start of `0x100`'s deletion at the spine's
edge `8` (a push) puts `0x100`, a field of the root alive since entry, on
the deletion set, so the run is not quiet on the landing's support;
`0x100`'s entry lifetime is over at the exit (the other thread freed it),
so no view makes `QuietCountResult` hold. -/
theorem handoff1_not_quiet {rd : ByteReader} (hV : Va.WF A rd) {F : List Nat} {HA : LeanHeap}
    (hD : Deletion Va.heap 0x400 F HA) :
    DelWalk A [] (fun _ => False) (fun _ => False) tid (fun _ => 0) true 0 (σ (m₁ rd)) (trRest₁ rd)
        spM₁ ∧
      F = [0x400] ∧ (spineActs spM₁).filterMap DelAct.freeOf? = [0x400] ∧
      liveAt (σ (m₁ rd)) (trRest₁ rd) 0x100 8 = some 0 ∧
      (cutAt (σ (m₁ rd)) (trRest₁ rd) 8).g.D = [0x400] ∧
      (cutAt (σ (m₁ rd)) (trRest₁ rd) 9).g.D = [0x100, 0x400] ∧
      ¬ QuietCount (σ (m₁ rd)) (trRest₁ rd) spM₁ (quietT Va.heap F) ∧
      liveAt (σ (m₁ rd)) (trRest₁ rd) 0x100 (trRest₁ rd).length = none ∧
      ∀ VA, ¬ QuietCountResult (σ (m₁ rd)) (trRest₁ rd) spM₁ (quietT Va.heap F) F VA := by
  have hT : quietT Va.heap F 0x100 = true := by
    have := edgesFrom_pos_of_mem (H := Va.heap) (a := 0x100) hD.root_mem
      (show Va.heap 0x400 = some (R (-1)) from rfl) (by decide)
    simp [quietT, this]
  have h100 := not_mem_100 hD
  have hdead : liveAt (σ (m₁ rd)) (trRest₁ rd) 0x100 (trRest₁ rd).length = none := rfl
  refine ⟨walkM₁ hV, frees_landing hD, rfl, rfl, rfl, rfl, fun h => ?_, hdead, fun VA h => ?_⟩
  · have hm := ((h 8 .push 1 rfl 0x100 hT rfl).2.1).mp
      (show 0x100 ∈ [0x100, 0x400] from List.mem_cons_self)
    have : (0x100 : Nat) ∈ [0x400] := hm
    simp at this
  · have := (h.2.2.1 0x100 hT h100).1
    rw [hdead] at this
    cases this

end LeanObjectModelTests.DelQuietHandoff1

/-! ## A reborn lifetime changed by another thread's edge -/

namespace LeanObjectModelTests.DelQuietReborn

open LeanObjectModel
open LeanObjectModelTests.OwnDelSeq
open LeanObjectModelTests.DelAccount
open LeanObjectModelTests.DelQuiet (quietT_Y landingY)
open LeanObjectModelTests.DelPhaseEntry (preE)
open LeanObjectModelTests.RelySteps (setRcBytes setRcBytes_at)

private abbrev A : AddrProfile := .aarch64_va48

variable {Ψ : RetPolicy} {Q P : Nat → Prop} {cw : Nat → Prop}

/-- After the other thread's start of `Y'`'s deletion: `Y'` on the
deletion set, its run pushed, the call's run at `1`. -/
def ρ₄ (rd : ByteReader) : RunState :=
  ⟨⟨W₂, rdY rd, fun q => held₅ q - single 0x40 q, [], [0x40], [⟨some (0x40, 0), [], none⟩, e, e],
      [], [], [], []⟩, mine₁, fun _ => False, fun _ => False, none⟩

/-- After the call's exit at its run `1`. -/
def ρ₅ (rd : ByteReader) : RunState :=
  ⟨⟨W₂, rdY rd, fun q => held₅ q - single 0x40 q, [], [0x40], [⟨some (0x40, 0), [], none⟩, e],
      [], [], [], []⟩, mine₁, fun _ => False, fun _ => False, none⟩

theorem held₅Y : held₅ 0x40 = 1 := by decide

theorem single_le_held₅ (q : Nat) : single 0x40 q ≤ held₅ q := by
  by_cases h : q = 0x40
  · subst h; rw [held₅Y]; simp
  · simp [single, h]

/-- `Y'`'s count word after its adoption, apart from everything else. -/
theorem cwY' (rd : ByteReader) : CountWordAt A W₂ (rdY rd) 0x40 := by
  refine ⟨Y', rfl, by decide, rcRange_one, setRcBytes_at _ 1, by decide, fun _ => ⟨?_, ?_, ?_⟩⟩
  · intro d od hd hne
    have h₁ : W₁.heap d = some od := by simpa [W₂, AllocView.publish, hne] using hd
    have := apart₂.1 d od h₁
    omega
  · decide
  · decide

/-- **The other thread starts `Y'`'s deletion** (`DelStepAt.start`, at
`1`: no write). -/
theorem startY' (rd : ByteReader) :
    DelStepAt A (.start tE 0x40) (single 0x40) (ρ₂ rd).g (ρ₄ rd).g :=
  .start (a := 0x40) (o := Y') rfl (fun h => by cases h) (fun _ _ => ⟨nofun, nofun⟩)
    (by decide) held₅Y (fun _ h => by cases h) (fun _ => rfl) (cwY' rd)
    ⟨16, show (0x40, 16) ∈ W₂.blocks by decide⟩ rfl (fun _ _ => rfl) (fun h => absurd rfl h)
    (fun _ => rfl) rfl rfl rfl rfl rfl

theorem envStartY' (rd : ByteReader) :
    OtherStepT A Ψ Q P tid cw (fun _ => 0) (single 0x40) (fun _ => 0) (ρ₂ rd) (ρ₄ rd) :=
  envT (.del (startY' rd).toDelStep rfl rfl rfl rfl) rfl rfl rfl rfl rfl rfl rfl mine₁_zero
    single_le_held₅ (fun _ h => h) (fun _ h => h) rfl rfl
    (fun x h => absurd h (quiet rfl rfl x)) fun _ _ h => h

theorem finR' (rd : ByteReader) : OwnDelFinish A tid 1 (ρ₄ rd) (ρ₅ rd) :=
  .finish (.finish rfl rfl rfl rfl rfl rfl rfl rfl) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `trR` with the other thread's start of `Y'`'s deletion after the
adoption, before the call's exit. -/
def trR' (rd : ByteReader) : List RunStep :=
  [⟨true, fun _ => 0, fun _ => 0, σ₅ rd⟩, ⟨false, fun _ => 0, fun _ => 0, ρ₁ rd⟩,
    ⟨false, fun _ => 0, fun _ => 0, ρᵢ rd⟩,
    ⟨false, fun q => Y'.2.refs.count q, single 0x40, ρ₂ rd⟩, ⟨false, single 0x40, fun _ => 0, ρ₄ rd⟩,
    ⟨true, fun _ => 0, fun _ => 0, ρ₅ rd⟩]

def spR' : List DelEdge :=
  [.loop 0 (.free 0 tid 0x40), .env .keep 0, .env .keep 0, .env .keep 0, .env .push 1, .finish 1]

/-- **The walk.** -/
theorem walkR' (rd : ByteReader) (hV : V₀.WF A rd) :
    DelWalk A Ψ Q P tid (fun _ => 0) true 0 (σ₄ rd) (trR' rd) spR' :=
  .loop (freeY rd hV) <|
  .env ⟨_, envAlloc (cw := fun _ => False) rd⟩
    (rf _ _ rfl rfl rfl rfl (by simp [σ₅, e]) (by simp [ρ₁, e])) rfl rfl <|
  .env ⟨_, envInit (cw := fun _ => False) rd⟩
    (rf _ _ rfl rfl rfl rfl (by simp [ρ₁, e]) (by simp [ρᵢ, e])) rfl rfl <|
  .env ⟨_, envAdopt (cw := fun _ => False) rd hV⟩
    (rf _ _ rfl rfl rfl rfl (by simp [ρᵢ, e]) (by simp [ρ₂, e])) rfl rfl <|
  .env ⟨_, envStartY' (cw := fun _ => False) rd⟩
    (rf _ _ rfl rfl rfl rfl (by simp [ρ₂, e]) (by simp [ρ₄, e])) ⟨_, rfl⟩ rfl <|
  .finish (finR' rd)

/-- **Quiet on `Y`'s support** (`QuietCount`): at the other thread's
edges before the adoption the address is empty; at its start of `Y'`'s
deletion the lifetime there is `Y'`'s, born at cut `4`, which `QuietCount`
asks nothing of. -/
theorem quietR' (rd : ByteReader) : QuietCount (σ₄ rd) (trR' rd) spR' (quietT V₁.heap [0x40]) := by
  intro m e i₁ hm x hx hl
  obtain rfl := quietT_Y hx
  have hm6 : m < 6 := (List.getElem?_eq_some_iff.mp hm).1
  match m, hm6, hm, hl with
  | 0, _, hm, _ | 5, _, hm, _ => simp [spR'] at hm
  | 1, _, _, hl => exact absurd hl (by rw [show liveAt (σ₄ rd) (trR' rd) 0x40 1 = none from rfl]; simp)
  | 2, _, _, hl => exact absurd hl (by rw [show liveAt (σ₄ rd) (trR' rd) 0x40 2 = none from rfl]; simp)
  | 3, _, _, hl => exact absurd hl (by rw [show liveAt (σ₄ rd) (trR' rd) 0x40 3 = none from rfl]; simp)
  | 4, _, _, hl => exact absurd hl (by rw [show liveAt (σ₄ rd) (trR' rd) 0x40 4 = some 4 from rfl]; simp)
  | _ + 6, _, _, _ => omega

/-- **The reborn lifetime, changed by another thread's edge**: `Y'`'s
lifetime at `0x40`, born at cut `4`, is live across the other thread's
start of its deletion and at the exit, and that edge puts `0x40` on the
deletion set. `QuietCount` holds; the premise asking the same at every
lifetime of the support, the reborn one included, fails at that edge;
and the quiet corollary concludes that `Y`'s entry lifetime is over at the
exit, while the lifetime there is `Y'`'s. -/
theorem reborn (rd : ByteReader) (hV : V₀.WF A rd) :
    liveAt (σ₄ rd) (trR' rd) 0x40 4 = some 4 ∧ liveAt (σ₄ rd) (trR' rd) 0x40 5 = some 4 ∧
      liveAt (σ₄ rd) (trR' rd) 0x40 (trR' rd).length = some 4 ∧
      (cutAt (σ₄ rd) (trR' rd) 4).g.V.heap 0x40 = some Y' ∧
      0x40 ∉ (cutAt (σ₄ rd) (trR' rd) 4).g.D ∧ 0x40 ∈ (cutAt (σ₄ rd) (trR' rd) 5).g.D ∧
      QuietCount (σ₄ rd) (trR' rd) spR' (quietT V₁.heap [0x40]) ∧
      ¬ (∀ m e i₁, spR'[m]? = some (.env e i₁) → ∀ x, quietT V₁.heap [0x40] x = true →
          ∀ b, liveAt (σ₄ rd) (trR' rd) x m = some b →
            (cutAt (σ₄ rd) (trR' rd) (m + 1)).g.V.heap x = (cutAt (σ₄ rd) (trR' rd) m).g.V.heap x ∧
            (x ∈ (cutAt (σ₄ rd) (trR' rd) (m + 1)).g.D ↔ x ∈ (cutAt (σ₄ rd) (trR' rd) m).g.D) ∧
            ∀ n, ((x, n) ∈ (cutAt (σ₄ rd) (trR' rd) (m + 1)).g.V.blocks ↔
              (x, n) ∈ (cutAt (σ₄ rd) (trR' rd) m).g.V.blocks)) ∧
      ∃ HA, QuietCountResult (σ₄ rd) (trR' rd) spR' (quietT V₁.heap [0x40]) [0x40]
        { V₁ with heap := HA, blocks := V₁.blocks.filter fun b => b.1 ∉ [0x40] } := by
  obtain ⟨HA, hD⟩ := landingY hV
  have hT : quietT V₁.heap [0x40] 0x40 = true := by simp [quietT]
  refine ⟨rfl, rfl, rfl, rfl, by simp [trR', cutAt, RunStep.last, ρ₂], List.mem_cons_self,
    quietR' rd, fun h => ?_, HA,
    (walkR' (Ψ := []) (Q := fun _ => False) (P := fun _ => False) rd hV).quiet (startY rd hV)
      (preE hV) hD (quietR' rd)⟩
  have := ((h 4 .push 1 rfl 0x40 hT 4 rfl).2.1).mp
    (show 0x40 ∈ [0x40] from List.mem_cons_self)
  have h' : (0x40 : Nat) ∈ ([] : List Nat) := this
  simp at h'

end LeanObjectModelTests.DelQuietReborn
