/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel.DelQuietBytes
import LeanObjectModelTests.DelQuiet

/-!
# Tests for `DelQuietBytes`: the split deletion's bytes against the landing's

- **An interleaved run, quiet, with a byte written outside `RS`**
  (`DelQuietRich`): `DelQuietSkip`'s own-only deletion of the shared root
  `R` from `DelPhase`'s open release (reached from an idle entry), with another
  thread's step between the call's test of `0x100` and its add: a scratch
  store (`PrimX.scratch`) at `0x200`, apart from every object and block,
  while `0x100`'s entry lifetime is live and the record is open
  (`store_off`).
  `QuietCount` holds, and `QuietBytes` holds on every byte but `0x200`
  (`RS`). `DelWalk.quiet_bytes` gives, against every `.ok` outcome of the
  atomic drop (one exists), the landing's bytes at the exit on the changed
  count words of `0xC0` and `0x100`, the unchanged words of `0x40` and `0x80`,
  and a payload byte; `DelWalk.quiet_countWord` the landing's counts on the
  words of `0x80` (sticky, its drop skipped) and `0x100`; the exit's byte at
  `0x200` differs from the landing's. The ledger's rows about the support
  at the exit are the skipped drop of `0x80`, the landing's skips about the
  support up to order (`ledger_rich`, through `DelWalk.quiet_ledger`).
- **The bytes need the counts** (`DelQuietHandoff.bytes_need_count`): on
  `DelAccountHandoff`'s run, which `QuietCount` refutes, the other thread's
  edges keep the byte `0x104` (`QuietBytes` on it holds), which is off the
  landing's freed storage; the call's claim of `0x100` writes its null link
  there, `0`, while the landing keeps the entry's `16` (the box's size
  byte): `DelWalk.quiet_bytes`' conclusion fails without `QuietCount`.
- **The own-only run's bytes** (`DelQuietSkip.bytesK`):
  `OwnDelRunOnly.bytes_final` against the final landing.
- **The sequenced window** (`DelQuietRich.window_rich`):
  `SeqRD.window_quiet_bytes` on the same run from the open release
  reached from entry, its spine agreeing with `spS`'s once erased: the
  counts' result, and the exit's
  bytes on `RS` off the landing's freed storage the outcome's.
- **The call-first hand-off is not quiet**
  (`DelQuietHandoff1.handoff1_not_quiet`): the call's frees and its
  landing's are the root alone (the other thread frees `0x100`), but the other thread's start of `0x100`'s deletion
  at edge `8` changes the deletion set at an entry-live field of the root,
  so `QuietCount` fails, and `0x100`'s entry lifetime is over at the exit,
  so no `QuietCountResult` holds.
- **A reborn lifetime changed** (`DelQuietReborn.reborn`): on
  `DelAccount`'s reuse window, after the adoption of `Y'` at `0x40`, the
  other thread starts `Y'`'s deletion. `QuietCount` holds, as it asks
  nothing of the lifetime born at cut `4`; the premise asking the same of
  every lifetime fails at that edge; `DelWalk.quiet` concludes on `Y`'s
  entry lifetime.
- **A claim, a skipped increment and a block's tail**
  (`DelQuietTail.tail_quiet`): a new heap reached from an idle entry
  (`cutE`, the call's test of the root), the root at `-1` with one field
  `0x100` at `-1` in a block of 32 bytes (its extent 16), and `0x240` at
  `LEAN_RC_STICKY`, the other threads'. The call tests `0x100`; another
  thread increments `0x240`, which keeps its count and records a
  `.skippedInc 0x240` while `0x100` is entry-live and the record is open;
  the call's add is the exhausting `finalMT`, which claims `0x100`; then
  the root is freed, `0x100` popped and freed, a byte of its block past its
  extent changed. Against every `.ok` outcome of the atomic drop (one
  exists, `tail_exists`): the frees are the landing's; the exit's ledger
  keeps the `.skippedInc` row, which is not about the support; the byte
  past the extent is freed storage by the block alone, and the byte past
  the block is the landing's. A second walk on the same spine, its child's
  free writing nothing, ends with the same bytes but at `0x118`, so against
  every `.ok` outcome one of the two exits differs there, off every freed
  extent: a comparison excluding only the extents fails
  (`extent_only_fails`).
- **The client set narrowed off the freed storage**
  (`DelQuietRich.bytes_narrow`): `QuietBytes` asked only on `RS` off the
  freed storage, with the same conclusion; where it matters
  (`DelQuietReborn.reuse_narrow`): on `DelAccount`'s original reuse window
  (`trR`) the other
  thread's header initialization rewrites a count word in `Y`'s freed block,
  so `QuietBytes` fails for the set of all bytes (at `0x40`) and holds off
  the freed storage, where
  the exit's bytes are every `.ok` outcome's.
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

/-- The other thread's store changes a byte off `RS`, at an edge before
which `0x100`'s entry lifetime is live. -/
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

/-- **Quiet for the ledger** (`QuietLedger`): the store keeps the ledger. -/
theorem ledgerQS (rd : ByteReader) (T : Nat → Bool) : QuietLedger (σ (m₁ rd)) (trS rd) spS T := by
  intro m e i₁ hm
  obtain rfl := env_idx rfl hm
  exact .refl _

/-- **The ledger on the support, across the store** (`DelWalk.quiet_ledger`),
against every `.ok` outcome of the atomic drop: the support's rows are none
at the open release and the skipped drop of `0x80` at the exit, so the
landing's skips about the support are that row, up to order. -/
theorem ledger_rich {rd : ByteReader} (hV : Va.WF A rd) (VA : AllocView) (rdL : ByteReader)
    (hc : DecRefCold 0x400 Va rd (.ok (VA, rdL))) :
    (σ (m₀ rd)).g.L.filter (InFlight.mentions (quietT Va.heap [0x400])) = [] ∧
      (RunStep.last (σ (m₁ rd)) (trS rd)).g.L.filter (InFlight.mentions (quietT Va.heap [0x400])) =
        [.skippedDrop 0x80] ∧
      ∃ L₂, Deletion Va.heap 0x400 [0x400] VA.heap ∧ DropSkips Va.heap VA.heap 0x400 L₂ ∧
        (L₂.filter (InFlight.mentions (quietT Va.heap [0x400]))).Perm [.skippedDrop 0x80] := by
  have h0 : (σ (m₀ rd)).g.L.filter (InFlight.mentions (quietT Va.heap [0x400])) = [] := rfl
  have hl : (RunStep.last (σ (m₁ rd)) (trS rd)).g.L.filter
      (InFlight.mentions (quietT Va.heap [0x400])) = [.skippedDrop 0x80] := rfl
  obtain ⟨L₂, hsk, -⟩ := (pre₀ hV).decRefCold_skips (fun o ho => by
    obtain rfl : o = R (-1) := Option.some.inj (ho.symm.trans rfl)
    exact .inr (by decide)) hc
  obtain ⟨o, ho, hm⟩ := hc
  obtain rfl : o = R (-1) := Option.some.inj (ho.symm.trans rfl)
  have h1 : decRefCold (R (-1)).1.rc = none := by decide
  rw [h1] at hm
  obtain ⟨F, HA, hD, rfl, -⟩ := hm
  have hF : F = [0x400] :=
    ((walkS hV).quiet (ownStartM hV) (pre₀ hV) hD (quietS rd _)).1.symm.trans rfl
  subst hF
  have hM := (walkS hV).quiet_ledger (ownStartM hV) (pre₀ hV) hD hsk (quietS rd _) (ledgerQS rd _)
  refine ⟨h0, hl, L₂, hD, hsk, ?_⟩
  have hM' : ((([] : List InFlight) ++ L₂).filter (InFlight.mentions (quietT Va.heap [0x400]))).Perm
      [.skippedDrop 0x80] := hl ▸ hM.symm
  rwa [List.nil_append] at hM'

/-- **The client set narrowed off the freed storage** (`QuietBytes` at
`RS x ∧ ¬ freedStore …`): the premise asked only there gives the same
conclusion through `DelWalk.quiet_bytes`. -/
theorem bytes_narrow {rd : ByteReader} (hV : Va.WF A rd) (VA : AllocView) (rdL : ByteReader)
    (hc : DecRefCold 0x400 Va rd (.ok (VA, rdL))) :
    ∀ x, RS x → ¬ freedStore Va.heap Va.blocks [0x400] x →
      (RunStep.last (σ (m₁ rd)) (trS rd)).g.rd x = rdL x := by
  obtain ⟨HA, hD, hDB⟩ := landS hV hc
  have hb : QuietBytes (σ (m₁ rd)) (trS rd) spS
      (fun x => RS x ∧ ¬ freedStore Va.heap Va.blocks [0x400] x) :=
    fun m e i₁ hm x hx => bytesS rd m e i₁ hm x hx.1
  exact fun x h1 h2 => (walkS hV).quiet_bytes (ownStartM hV) (pre₀ hV) hD hDB
    (quietS rd (quietT Va.heap [0x400])) hb x ⟨h1, h2⟩ h2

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
support for the counts and on `RS` for the bytes, so the window theorem
gives the counts' result on its spine, which erases to `spS`'s, and the
exit's bytes on `RS` off the landing's freed storage are the outcome's. -/
theorem window_rich {rd : ByteReader} (hV : Va.WF A rd) (VA : AllocView) (rdL : ByteReader)
    (hc : DecRefCold 0x400 Va rd (.ok (VA, rdL))) :
    ∃ sp, sp.map DelEdge.erase = spS.map DelEdge.erase ∧
      QuietCountResult (σ (m₁ rd)) (trS rd) sp (quietT Va.heap [0x400]) [0x400] VA ∧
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
  exact ⟨sp, hsp, hVA ▸ hR, hB RS (bytesSG rd hsp)⟩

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

/-- **The call-first hand-off, against its landing**: the call's frees and
the landing's are the root alone (the other thread's own run frees `0x100`), but the other thread's start of `0x100`'s deletion at the spine's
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
open LeanObjectModelTests.DelQuiet (quietT_Y landingY quiet_of_dead)
open LeanObjectModelTests.DelPhaseEntry (preE)
open LeanObjectModelTests.RelySteps (box setRcBytes setRcBytes_at setRcBytes_writes)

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

/-- Off `Y`'s freed storage: below `0x40` or from `0x50`. -/
theorem off_freedY {x : Nat} (h : ¬ freedStore V₁.heap V₁.blocks [0x40] x) : x < 0x40 ∨ 0x50 ≤ x := by
  apply Classical.byContradiction
  intro hx
  exact h ⟨0x40, List.mem_cons_self, .inl ⟨box (-1), rfl, by omega, by
    have : (box (-1)).extent = 16 := by decide
    omega⟩⟩

/-- **Where narrowing the client set matters**: on `DelAccount`'s original
reuse window (`trR`) the other thread's header initialization rewrites
`0x40`'s count word, in `Y`'s freed block, so `QuietBytes` fails for the set
of all bytes (at `0x40`) but holds off the landing's freed storage; there `DelWalk.quiet_bytes` gives, against
every `.ok` outcome of the atomic drop, the outcome's bytes at the exit. -/
theorem reuse_narrow (rd : ByteReader) (hV : V₀.WF A rd) :
    ¬ QuietBytes (σ₄ rd) (trR rd) spR (fun _ => True) ∧
      QuietBytes (σ₄ rd) (trR rd) spR (fun x => ¬ freedStore V₁.heap V₁.blocks [0x40] x) ∧
      ∀ VA rdL, DecRefCold 0x40 V₁ rd (.ok (VA, rdL)) →
        ∀ x, ¬ freedStore V₁.heap V₁.blocks [0x40] x → (RunStep.last (σ₄ rd) (trR rd)).g.rd x = rdL x := by
  have hb : QuietBytes (σ₄ rd) (trR rd) spR (fun x => ¬ freedStore V₁.heap V₁.blocks [0x40] x) := by
    intro m e i₁ hm x hx
    have hm5 : m < 5 := (List.getElem?_eq_some_iff.mp hm).1
    match m, hm5, hm with
    | 0, _, hm | 4, _, hm => simp [spR] at hm
    | 1, _, _ | 3, _, _ => rfl
    | 2, _, _ =>
      show rdY rd x = setRcBytes rd 0 x
      exact setRcBytes_writes _ 1 x (by have := off_freedY hx; omega)
    | _ + 5, _, _ => omega
  refine ⟨fun h => ?_, hb, fun VA rdL hc x hx => ?_⟩
  · have := h 2 .keep 0 rfl 0x40 trivial
    change rdY rd 0x40 = setRcBytes rd 0 0x40 at this
    have h1 : rdY rd 0x40 = (rcBytes 1)[0]? := setRcBytes_at _ 1 0 (by decide)
    have h0 : setRcBytes rd 0 0x40 = (rcBytes 0)[0]? := setRcBytes_at _ 0 0 (by decide)
    rw [h1, h0] at this
    exact absurd this (by decide)
  · obtain ⟨o, ho, hm⟩ := hc
    obtain rfl : o = box (-1) := Option.some.inj (ho.symm.trans rfl)
    have h1 : decRefCold (box (-1)).1.rc = none := by decide
    rw [h1] at hm
    obtain ⟨F, HA, hD, rfl, hDB⟩ := hm
    obtain ⟨HA', hD'⟩ := landingY hV
    obtain rfl := Deletion.frees_eq hD hD'
    have hq : QuietCount (σ₄ rd) (trR rd) spR (quietT V₁.heap [0x40]) := quiet_of_dead fun m e i₁ hm => by
      have hm5 : m < 5 := (List.getElem?_eq_some_iff.mp hm).1
      match m, hm5, hm with
      | 0, _, hm | 4, _, hm => simp [spR] at hm
      | 1, _, _ | 2, _, _ | 3, _, _ => rfl
      | _ + 5, _, _ => omega
    exact (walkR (Ψ := []) (Q := fun _ => False) (P := fun _ => False) rd hV).quiet_bytes
      (startY rd hV) (preE hV) hD hDB hq hb x hx hx

end LeanObjectModelTests.DelQuietReborn

/-! ## A claim, a skipped increment and a block's tail -/

namespace LeanObjectModelTests.DelQuietTail

open LeanObjectModel
open LeanObjectModelTests.GlobalInv (heldOf globalCount_of_check mem_of_lookup)
open LeanObjectModelTests.RelySteps (box)
open LeanObjectModelTests.OwnDelRun (tid σ wr wr_at wr_writes wr_rc rcUpd loopM)
open LeanObjectModelTests.DelRecord (notPend0)

private abbrev A : AddrProfile := .aarch64_va48

/-- The root, multi-threaded, its one field the child. -/
def Rt (rc : Int) : Obj := (⟨rc, 16, 1, 0⟩, .ctor [0x100] [])

/-- The root at `0x400`, the child at `0x100` in a block twice its extent,
and another thread's object at `0x240`, at `LEAN_RC_STICKY`. -/
def lT (rR : Int) : List (Nat × Obj) := [(0x400, Rt rR), (0x100, box (-1)), (0x240, box Layout.rcSticky)]
def HT (rR : Int) : LeanHeap := .ofList (lT rR)
def blocksT : List (Nat × Nat) := [(0x400, 16), (0x100, 32), (0x240, 16)]
def VT (rR : Int) : AllocView := ⟨HT rR, [], blocksT⟩

abbrev Vt : AllocView := VT (-1)
def Vu : AllocView := Vt.freeObj 0x400
def Vw : AllocView := Vu.freeObj 0x100

theorem wfT : ∃ rd, Vt.WF A rd := by
  obtain ⟨rd, h, hW⟩ := HeapListOK.encodes_within (A := A) (l := lT (-1)) (by decide) (by decide)
  refine ⟨rd, h, List.nodup_nil, by simp [VT], by decide, fun b hb => ?_, hW⟩
  have key : ∀ b ∈ Vt.blocks, ((LeanHeap.ofList (lT (-1)) b.1).any
      fun o => decide (o.extent ≤ b.2)) ∧
      (∀ p ∈ lT (-1), p.1 ≠ b.1 → b.1 + b.2 ≤ p.1 ∨ p.1 + p.2.extent ≤ b.1) ∧
      ObjAddrOK A b.1 b.2 := by
    decide
  obtain ⟨k1, k2, k3⟩ := key b hb
  unfold AllocView.BlockOK
  refine ⟨?_, fun c oc hc hne => k2 (c, oc) (mem_of_lookup hc) hne, fun q hq => ?_, k3⟩
  · cases hH : LeanHeap.ofList (lT (-1)) b.1 with
    | none => rw [hH] at k1; cases k1
    | some o => rw [hH] at k1; exact ⟨o, hH, by simpa using k1⟩
  · simp [VT] at hq

theorem setRc_R (rR x : Int) : (HT rR).setRc 0x400 x = HT x := by
  funext a
  by_cases h : a = 0x400
  · subst h; simp [LeanHeap.setRc, HT, lT, LeanHeap.ofList, Rt]
  · have hb : (a == 0x400) = false := beq_false_of_ne h
    simp [LeanHeap.setRc, HT, lT, LeanHeap.ofList, h, List.lookup, hb]

theorem HT_ne_R {x y : Int} {c : Nat} (hc : c ≠ 0x400) : HT x c = HT y c := by
  rw [← setRc_R y x]; simp [LeanHeap.setRc, hc]

theorem VT_R (x y : Int) : VT x = { VT y with heap := (VT y).heap.setRc 0x400 x } := by
  show VT x = (⟨(HT y).setRc 0x400 x, [], blocksT⟩ : AllocView); rw [setRc_R]; rfl

/-- The shadow view, the root's count at `0` as the start's write leaves
its bytes, gives the other objects' count words. -/
theorem cwT {rd : ByteReader} {c : Nat} (h : CountWordAt A (VT 0) rd c) (hc : c ≠ 0x400) :
    CountWordAt A Vt rd c := by
  obtain ⟨o, ho, h1, h2, h3, h4, h5⟩ := h
  refine ⟨o, ?_, h1, h2, h3, h4, fun hd => ?_⟩
  · show HT (-1) c = some o; rw [HT_ne_R hc (y := 0)]; exact ho
  · show (VT (-1)).CountApart c; rw [VT_R (-1) 0]; exact (h5 hd).setRc

theorem apartT {rd : ByteReader} {c : Nat} (h : (VT 0).WF A rd) {o : Obj} (ho : (VT 0).heap c = some o) :
    Vt.CountApart c := by
  show (VT (-1)).CountApart c; rw [VT_R (-1) 0]; exact (h.countApart ho).setRc

theorem scanRt {rd : ByteReader} {k : Nat} (hwf : (Rt (-1)).WF) (h : DelScanRead rd 0x400 (Rt 0) k) :
    DelScanRead rd 0x400 (Rt (-1)) k := by
  unfold DelScanRead at h ⊢; exact ⟨hwf, h.2.1, h.2.2⟩

/-! ### The states -/

/-- `LEAN_RC_STICKY`'s magnitude, the references the other threads hold to `0x240`. -/
def Mst : Nat := 0x70000000

def hA : List (Nat × Nat) := [(0x240, Mst)]
def hB : List (Nat × Nat) := [(0x240, Mst + 1)]

/-- The free of `0x100` changes a byte of its block past its extent. -/
def tl (rd : ByteReader) : ByteReader := fun x =>
  if x = 0x118 then (if rd 0x118 = some 0 then some 1 else some 0) else rd x

def rd₁ (rd : ByteReader) : ByteReader := wr rd 0x400 (rcBytes 0)
def rd₂ (rd : ByteReader) : ByteReader := wr (rd₁ rd) 0x100 (leBytes 6 0)
def rd₃ (rd : ByteReader) : ByteReader := tl (rd₂ rd)

/-- Before the start: the call's release of the root, at `-1`, open. -/
def t₀ (rd : ByteReader) : GState :=
  ⟨Vt, rd, heldOf ((0x400, 1) :: hA), [], [], [], [], [], [], [.release tid 0x400]⟩
def t₁ (rd : ByteReader) : GState :=
  ⟨Vt, rd₁ rd, heldOf hA, [], [0x400], [⟨some (0x400, 0), [], none⟩], [], [], [], []⟩
/-- The test of `0x100` at `-1`: the record open. -/
def t₂ (rd : ByteReader) : GState :=
  ⟨Vt, rd₁ rd, heldOf hA, [], [0x400], [⟨some (0x400, 0), [], some (tid, 0x100)⟩], [], [], [], []⟩
/-- Another thread's increment of `0x240`, sticky: one reference more, the
count kept, a skipped increment recorded. -/
def t₃ (rd : ByteReader) : GState :=
  ⟨Vt, rd₁ rd, heldOf hB, [.skippedInc 0x240], [0x400], [⟨some (0x400, 0), [], some (tid, 0x100)⟩],
    [], [], [], []⟩
/-- The exhausting add (`finalMT`): `0x100` claimed and queued. -/
def t₄ (rd : ByteReader) : GState :=
  ⟨Vt, rd₂ rd, heldOf hB, [.skippedInc 0x240, .stale 0x400 0x100], [0x100, 0x400],
    [⟨some (0x400, 1), [0x100], none⟩], [], [], [], []⟩
def t₅ (rd : ByteReader) : GState :=
  ⟨Vu, rd₂ rd, heldOf hB, [.skippedInc 0x240], [0x100], [⟨none, [0x100], none⟩], [], [], [], []⟩
def t₆ (rd : ByteReader) : GState :=
  ⟨Vu, rd₂ rd, heldOf hB, [.skippedInc 0x240], [0x100], [⟨some (0x100, 0), [], none⟩], [], [], [], []⟩
def t₇ (rd : ByteReader) : GState :=
  ⟨Vw, rd₃ rd, heldOf hB, [.skippedInc 0x240], [], [⟨none, [], none⟩], [], [], [], []⟩
def t₈ (rd : ByteReader) : GState :=
  ⟨Vw, rd₃ rd, heldOf hB, [.skippedInc 0x240], [], [], [], [], [], []⟩

/-- `decide` on a goal about the run's states, their fields unfolded. -/
syntax "tdec" : tactic
macro_rules
  | `(tactic| tdec) => `(tactic| first
    | (dsimp only [t₀, t₁, t₂, t₃, t₄, t₅, t₆, t₇, t₈, σ]; decide)
    | decide)

theorem tl_writes (rd : ByteReader) : WritesOnly rd (tl rd) 0x100 32 := by
  intro x hx
  have : x ≠ 0x118 := by omega
  simp [tl, this]

theorem tl_ne (rd : ByteReader) : tl rd 0x118 ≠ rd 0x118 := by
  simp only [tl, ite_true]
  split <;> rename_i h
  · rw [h]; decide
  · exact fun e => h e.symm

theorem rd₂_eq (rd : ByteReader) {x : Nat} (h : 0x100 + 6 ≤ x) : rd₂ rd x = rd₁ rd x :=
  wr_writes _ _ _ x (.inr (by rw [show (leBytes 6 0).length = 6 by decide]; exact h))

theorem heldStart : heldOf hA = fun q => heldOf ((0x400, 1) :: hA) q - single 0x400 q := by
  funext q
  by_cases h : q = 0x400
  · subst h; decide
  · have hb : (q == 0x400) = false := beq_false_of_ne h
    simp [heldOf, List.lookup, single, h, hb]

theorem heldInc : heldOf hB = fun q => heldOf hA q + (if q = 0x240 then 1 else 0) - 0 := by
  funext q
  by_cases h : q = 0x240
  · subst h; decide
  · have hb : (q == 0x240) = false := beq_false_of_ne h
    simp [heldOf, hA, hB, h, hb]

/-! ### The run -/

section
variable {rd : ByteReader} (hV : Vt.WF A rd)
include hV

theorem wfRt : (Rt (-1)).WF := (hV.1.objAt (show Vt.heap 0x400 = some (Rt (-1)) from rfl)).2.1

theorem hW₁ : (VT 0).WF A (rd₁ rd) :=
  hV.rcUpdate (f := fun _ => 0) (rcUpd (o := Rt (-1)) rfl rfl
    (by show VT 0 = (⟨(HT (-1)).setRc 0x400 0, [], blocksT⟩ : AllocView); rw [setRc_R]; rfl))
    fun _ _ => by decide

theorem startT : DelStepAt A (.start tid 0x400) (single 0x400) (t₀ rd) (t₁ rd) :=
  .start (a := 0x400) (o := Rt (-1)) rfl (fun h => by cases h) (fun _ _ => ⟨nofun, nofun⟩)
    (by tdec) (by tdec) (fun _ h => by cases h) (fun _ => rfl) (hV.countWordAt rfl)
    ⟨16, List.mem_cons_self⟩ rfl (wr_rc _ _ _) (fun _ => wr_at _ _ _) (fun h => absurd h (by tdec))
    heldStart rfl rfl rfl rfl

/-- **The call's deletion starts at the shared root** (`OwnDelStart`). -/
theorem ownStartT : OwnDelStart A tid 0x400 (single 0x400) (fun _ => 0) (σ (t₀ rd)) (σ (t₁ rd)) :=
  .start (o := Rt (-1)) List.mem_cons_self rfl rfl (fun _ h => by cases h) (startT hV) rfl rfl rfl
    (by tdec) rfl rfl rfl rfl rfl

/-- **The test of the child at `-1`**: the record open. -/
theorem checkT : DelStepAt A (.check 0 tid 0x400 0 0x100 (-1)) (fun _ => 0) (t₁ rd) (t₂ rd) :=
  .check (r := ⟨some (0x400, 0), [], none⟩) (o := Rt (-1)) (ow := box (-1)) rfl rfl rfl rfl
    (by tdec) (scanRt (wfRt hV) (((hW₁ hV).1.objAt rfl).delScanRead 0)) rfl
    (cwT ((hW₁ hV).countWordAt rfl) (by decide)) (by decide) ⟨box (-1), rfl, rfl⟩ (by decide)
    (by decide) (by decide) (by simp [t₁, GState.releasers, DelRun.releaser?]) rfl rfl rfl rfl rfl rfl rfl

omit hV in
/-- The increment at `LEAN_RC_STICKY` leaves the count (`incRefN`). -/
theorem incSt : incRefN (box Layout.rcSticky).1.rc 1 = (box Layout.rcSticky).1.rc := by decide

omit hV in
theorem invT₃ : (t₃ rd).Inv :=
  ⟨globalCount_of_check (l := lT (-1)) (hl := hB) (L := [.skippedInc 0x240]) (D := [0x400]) (by decide),
    fun c hc => by
      simp only [t₃, List.mem_singleton] at hc; subst hc; exact ⟨16, List.mem_cons_self⟩⟩

/-- **Another thread increments `0x240`**, sticky (`EnvStepX.prim`,
`PrimX.incRefN`): the count and the bytes kept, one reference more, the
increment the count did not take recorded (`.skippedInc`). -/
theorem incStep {Ψ : RetPolicy} {Q P : Nat → Prop} :
    EnvStepX A Ψ Q P (fun _ => 0) (fun _ => 0) (fun q => if q = 0x240 then 1 else 0) (t₂ rd) (t₃ rd) := by
  have hW : Vt.heap 0x240 = some (box Layout.rcSticky) := rfl
  have hword : CountWordAt A Vt (rd₁ rd) 0x240 := cwT ((hW₁ hV).countWordAt rfl) (by decide)
  have hI : IncRefN 0x240 1 Vt (rd₁ rd) (.ok (Vt, rd₁ rd)) := by
    refine ⟨box Layout.rcSticky, hW, ?_, fun _ _ => rfl, ?_⟩
    · show Vt = { Vt with heap := Vt.heap.setRc 0x240 (incRefN (box Layout.rcSticky).1.rc 1) }
      rw [incSt, LeanHeap.setRc_self hW]
    · show BytesAt _ _ (rcBytes (incRefN (box Layout.rcSticky).1.rc 1)); rw [incSt]
      obtain ⟨o', ho', -, -, hb, -⟩ := hword
      rw [hW] at ho'; cases ho'; exact hb
  have hp := PrimX.incRefN (A := A) (s := t₂ rd) (a := 0x240) (n := 1) (o := box Layout.rcSticky)
    (by tdec) hW (by unfold RcRange; decide) hword
    (fun o ho hne => by change Vt.heap 0x240 = some o at ho; rw [hW] at ho; cases ho; exact absurd incSt hne)
    (by decide) (.inr (by decide)) hI
  have hL : (t₂ rd).L ++ List.replicate (incSkipped (box Layout.rcSticky).1.rc 1) (.skippedInc 0x240) =
      [.skippedInc 0x240] := by
    show ([] : List InFlight) ++ _ = _; decide
  rw [hL] at hp
  exact .prim ⟨hp, heldInc, rfl, invT₃, rfl, rfl, rfl, rfl, rfl⟩

/-- **The increment as another thread's step** (`OtherStepT`): it changes
no object, and acquires a reference to one the other threads hold. -/
theorem envInc {Ψ : RetPolicy} {Q P : Nat → Prop} {cw : Nat → Prop} :
    OtherStepT A Ψ Q P tid cw (fun _ => 0) (fun _ => 0) (fun q => if q = 0x240 then 1 else 0)
      (σ (t₂ rd)) (σ (t₃ rd)) where
  step := incStep hV
  notCall := RunState.notCall_of_nil rfl rfl fun q => by simp [σ]
  notPending := notPend0 rfl (GState.markHeld_nil rfl)
    (fun q => by simp [σ, t₃, GState.pendHeld])
    (fun q => List.count_eq_zero.mpr (by simp [σ, t₂]))
  mine_eq := rfl
  access x hx := by
    rcases hx with hx | hx
    · exact absurd hx (GState.not_changed rfl rfl x)
    · have e : x = 0x240 := by
        by_cases e : x = 0x240
        · exact e
        · simp [e] at hx
      subst e
      exact .inr (.inl (.root (.inl (by simp [σ, t₂, GState.parkedHeld, GState.markHeld, GState.pendHeld, heldOf, hA, Mst]))))
  stores x o' y hx hlt := by
    change (σ (t₂ rd)).g.V.heap x = some o' at hx
    rw [hx] at hlt; exact absurd hlt (Nat.lt_irrefl _)
  notHeld _ _ _ _ _ := rfl
  visibleGain x o o' y ho ho' hlt _ _ := by
    change (σ (t₂ rd)).g.V.heap x = some o' at ho'
    rw [ho] at ho'; cases ho'; exact absurd hlt (Nat.lt_irrefl _)
  mineTok_eq := rfl
  hfTok_eq := rfl
  tokens _ h := by rcases h with h | h <;> exact h.elim
  staleRule _ _ _ _ hne := absurd (by simp [σ, t₂, t₃]) hne
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  newReserved _ h := absurd h (GState.not_reserved_nil rfl _)
  writerFrame _ hw _ := by simp [GState.writers, σ, t₂] at hw
  callMarks := rfl
  pend_eq := .inl rfl
  pendFrame := GState.PendKept.of_nil rfl
  callChecks _ := rfl
  callWriters _ _ := rfl
  checkAccess _ _ h := by simp [σ, t₂, t₃] at h
  callWin := rfl
  callWinRec _ h := by simp [σ, t₂] at h
  noCallLoan op hl := by cases op <;> simp [PendingOp.callLent, σ, t₂, t₃] at hl ⊢

theorem highT : ∀ j < 2, ((rd₁ rd) (0x100 + Layout.offOther + j)).isSome := fun j hj => by
  have := ((hW₁ hV).1.objAt (show (VT 0).heap 0x100 = some (box (-1)) from rfl)).topBytes j
    (by simpa using hj)
  rw [this]; rfl

/-- **The exhausting add at `-1`, the record open** (`finalMT`): the child
claimed, its null link written in its header, the record closed. -/
theorem finalT : DelStepAt A (.finalMT 0 tid 0x400 0 0x100) (fun _ => 0) (t₃ rd) (t₄ rd) :=
  .finalMT (r := ⟨some (0x400, 0), [], some (tid, 0x100)⟩) (o := Rt (-1)) (ow := box (-1)) rfl rfl
    rfl rfl (by tdec) (scanRt (wfRt hV) (((hW₁ hV).1.objAt rfl).delScanRead 0)) rfl
    (cwT ((hW₁ hV).countWordAt rfl) (by decide)) rfl (by tdec) (by tdec)
    (fun x => List.count_eq_zero.2 (by simp [t₃])) (fun _ _ => ⟨nofun, nofun⟩)
    ⟨32, by tdec⟩ (by unfold Packable; decide) rfl (wr_writes _ _ _) (wr_at _ _ _) rfl rfl rfl
    rfl (highT hV) rfl

/-- **The root freed**, its slot done. -/
theorem freeRt : DelStepAt A (.free 0 tid 0x400) (fun _ => 0) (t₄ rd) (t₅ rd) :=
  .free (k := 1) (r := ⟨some (0x400, 1), [0x100], none⟩) (o := Rt (-1)) rfl rfl rfl rfl (by tdec)
    (by unfold DelFreeRead; exact ⟨wfRt hV, fun h => absurd h (by tdec), trivial⟩)
    ⟨16, List.mem_cons_self⟩ (fun _ _ => ⟨nofun, nofun⟩)
    ⟨Rt (-1), 16, rfl, List.mem_cons_self, rfl, fun _ _ => rfl⟩ rfl (by tdec) (by tdec) rfl rfl

/-- **The claimed child popped.** -/
theorem popT : DelStepAt A (.pop 0 tid 0x100) (fun _ => 0) (t₅ rd) (t₆ rd) :=
  .pop (r := ⟨none, [0x100], none⟩) (rest := []) rfl rfl rfl rfl (wr_at _ _ _) rfl rfl rfl rfl rfl
    rfl (fun j hj => by
      show ((rd₂ rd) _).isSome = true
      rw [rd₂_eq rd (by simp [Layout.offOther])]; exact highT hV j hj) rfl

/-- **The popped child, childless, freed**: its whole block, a byte past
its extent changed. -/
theorem freeC : DelStepAt A (.free 0 tid 0x100) (fun _ => 0) (t₆ rd) (t₇ rd) := by
  have hO := (hW₁ hV).1.objAt (show (VT 0).heap 0x100 = some (box (-1)) from rfl)
  exact .free (k := 0) (r := ⟨some (0x100, 0), [], none⟩) (o := box (-1)) rfl rfl rfl rfl rfl
    (by
      unfold DelFreeRead
      refine ⟨hO.2.1, fun _ => fun i hi => ?_, trivial⟩
      show rd₂ rd _ = _
      rw [rd₂_eq rd (by simp [Layout.offOther])]; exact hO.topBytes i hi)
    ⟨32, by tdec⟩ (fun _ _ => ⟨nofun, nofun⟩)
    ⟨box (-1), 32, rfl, by tdec, rfl, tl_writes _⟩ rfl (by tdec) (by tdec) rfl rfl

omit hV in
theorem finishT : DelStepAt A (.finish 0 tid) (fun _ => 0) (t₇ rd) (t₈ rd) :=
  .finish rfl rfl rfl rfl rfl rfl rfl rfl

end

/-- The trace after the start. -/
def trT (rd : ByteReader) : List RunStep :=
  [⟨true, fun _ => 0, fun _ => 0, σ (t₂ rd)⟩,
    ⟨false, fun _ => 0, fun q => if q = 0x240 then 1 else 0, σ (t₃ rd)⟩,
    ⟨true, fun _ => 0, fun _ => 0, σ (t₄ rd)⟩, ⟨true, fun _ => 0, fun _ => 0, σ (t₅ rd)⟩,
    ⟨true, fun _ => 0, fun _ => 0, σ (t₆ rd)⟩, ⟨true, fun _ => 0, fun _ => 0, σ (t₇ rd)⟩,
    ⟨true, fun _ => 0, fun _ => 0, σ (t₈ rd)⟩]

def spT : List DelEdge :=
  [.loop 0 (.check 0 tid 0x400 0 0x100 (-1)), .env .keep 0, .loop 0 (.finalMT 0 tid 0x400 0 0x100),
    .loop 0 (.free 0 tid 0x400), .loop 0 (.pop 0 tid 0x100), .loop 0 (.free 0 tid 0x100), .finish 0]

/-- **The walk.** -/
theorem walkT {Ψ : RetPolicy} {Q P : Nat → Prop} {rd : ByteReader} (hV : Vt.WF A rd) :
    DelWalk A Ψ Q P tid (fun _ => 0) true 0 (σ (t₁ rd)) (trT rd) spT :=
  .loop (loopM rfl rfl rfl (checkT hV) rfl rfl rfl rfl) <|
  .env ⟨_, envInc (cw := fun _ => False) hV⟩ (fun _ => ⟨rfl, rfl, rfl⟩) rfl rfl <|
  .loop (loopM rfl rfl rfl (finalT hV) rfl rfl rfl rfl) <|
  .loop (loopM rfl rfl rfl (freeRt hV) rfl rfl rfl rfl) <|
  .loop (loopM rfl rfl rfl (popT hV) rfl rfl rfl rfl) <|
  .loop (loopM rfl rfl rfl (freeC hV) rfl rfl rfl rfl) <|
  .finish (.finish finishT ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

/-! ### The open release, reached from entry -/

/-- At entry: no release in flight, the call holding the root. -/
def mE (rd : ByteReader) : GState :=
  ⟨Vt, rd, heldOf ((0x400, 1) :: hA), [], [], [], [], [], [], []⟩

def mineE : Nat → Nat := heldOf [(0x400, 1)]

def σE (rd : ByteReader) : RunState := ⟨mE rd, mineE, fun _ => False, fun _ => False, none⟩

theorem mineE_eq (q : Nat) : mineE q = single 0x400 q := by
  by_cases h : q = 0x400
  · subst h; decide
  · have hb : (q == 0x400) = false := beq_false_of_ne h
    simp [mineE, heldOf, List.lookup, hb, single, h]

theorem mineE_le (q : Nat) : mineE q ≤ heldOf ((0x400, 1) :: hA) q := by
  by_cases h : q = 0x400
  · subst h; decide
  · rw [mineE_eq]; simp [single, h]

/-- **The discipline at entry.** -/
theorem discE (rd : ByteReader) : Discipline (fun _ => False) (fun _ => 0) (σE rd) where
  noCallLoan _ h := by simp [σE, mE] at h
  inv := ⟨globalCount_of_check (l := lT (-1)) (hl := (0x400, 1) :: hA) (L := []) (D := [])
    (by decide), fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => mineE_le q
  committed q := by
    rw [GState.markHeld_nil rfl]
    show mineE q + 0 + 0 + 0 + 0 ≤ heldOf ((0x400, 1) :: hA) q
    have := mineE_le q
    omega
  pendWF := ⟨fun a => by simp [σE, mE, GState.pendAcq], fun op h => by simp [σE, mE] at h,
    List.nodup_nil, fun _ h => (nomatch h), fun _ h => nomatch h⟩
  pendPublic := GState.pendPublic_of_marks
  winNotQ _ _ _ _ h := by simp [σE, mE] at h
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList (lT (-1))
  threadLocal := (RunState.threadLocal_of_ofList (s := σE fun _ => none) (hf := fun _ => 0)
    (lT (-1))).of_eq
  present _ h := h.elim
  notDeleting _ h := h.elim
  retained _ _ h := h.elim
  owned _ _ h := h.elim
  staleSource _ _ h := absurd h (by simp [σE, mE])
  pendingEdge := .of_noWriters rfl fun _ _ => by simp [σE, mE]
  deletions := .empty rfl rfl
  tokens := ⟨fun _ h => h.elim, fun _ h => by rcases h with h | h <;> cases h⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne

/-- **The cut invariant at entry** (`PhaseCut.of_idle`). -/
theorem cutE₀ {rd : ByteReader} (hV : Vt.WF A rd) :
    PhaseCut A (fun _ => False) (fun _ => False) tid (fun _ => 0) [] [] (.base .idle) (σE rd) :=
  PhaseCut.of_idle ((DisciplineS.iff_nil rfl).mpr (discE rd))
    (RunState.LaidE.nil_iff.mpr (RunState.Laid.of_laid hV.laid)) (fun _ h => nomatch h)
    ⟨List.nodup_nil, by simp [σE, mE], by simp [σE, mE], by simp [σE, mE, VT]⟩

/-- **The call's test of the root at `-1`** (`OwnRel.check`): the release
opens. -/
theorem checkR {rd : ByteReader} (hV : Vt.WF A rd) :
    OwnRel A tid (fun _ => 0) [] (.check 0x400 (-1)) (fun _ => 0) (fun _ => 0) (σE rd) (σ (t₀ rd)) :=
  .check (o := Rt (-1)) (by decide) (by simp [GState.releasers, σE, mE]) List.not_mem_nil rfl rfl
    (hV.countWordAt rfl) (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (show 1 ≤ mineE 0x400 by decide) (funext fun q => by show 0 = mineE q - single 0x400 q; rw [mineE_eq]; omega)
    (.root (.inl (by simp [σE, mineE, heldOf]))) (GState.callIdle_nil rfl)
    (fun _ h => by simp [GState.writers, σE, mE] at h) rfl rfl rfl rfl

def stCheckR (rd : ByteReader) : RunStep := ⟨true, fun _ => 0, fun _ => 0, σ (t₀ rd)⟩

/-- **From entry to the open release** (`SeqRD`, one step). -/
theorem seqCheckR {Ψ : RetPolicy} {Q₀ Q P : Nat → Prop} {rd : ByteReader} (hV : Vt.WF A rd) :
    SeqRD A Ψ Q₀ Q P tid (fun _ => 0) [] (.base .idle) (σE rd) [stCheckR rd]
      (.base (.rel 0x400 (-1) false)) :=
  .own (.inl ⟨.idle, .rel 0x400 (-1) false, rfl, rfl, .inr (.inl ⟨0x400, -1, false, rfl, rfl, checkR hV⟩)⟩)
    (fun _ h => by simp [σE, mE] at h) (fun ⟨_, hw, _⟩ => by simp [GState.writers, σE, mE] at hw)
    (fun ⟨_, hw, _⟩ => by simp [GState.writers, σE, mE] at hw) (.done _ _ _)

/-- **The cut invariant at the open release, from entry** (`SeqRD.phase`). -/
theorem cutE {rd : ByteReader} (hV : Vt.WF A rd) :
    PhaseCut A (fun _ => False) (fun _ => False) tid (fun _ => 0) [] []
      (.base (.rel 0x400 (-1) false)) (σ (t₀ rd)) := by
  have := SeqRD.phase (Ψ := []) (Q₀ := fun _ => False) (seqCheckR hV) (fun _ h => h)
    (fun _ h => h.elim) (fun _ => [])
    (fun pre post c p s₁ _ _ e _ => by
      rcases pre with _ | ⟨st, pre⟩
      · simp only [stCheckR, List.nil_append, List.cons.injEq, RunStep.mk.injEq] at e
        obtain ⟨⟨-, -, -, rfl⟩, -⟩ := e
        refine ⟨(fun _ h => nomatch h), fun b o h h₁ => ?_,
          fun w h => by simp [RunStep.last, σE, mE] at h, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
        change Vt.heap b = none at h
        change Vt.heap b = some o at h₁
        rw [h] at h₁; cases h₁
      · simp [stCheckR] at e)
    (fun _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl) (cutE₀ hV)
  exact this

theorem backedT {c : Nat} {o : Obj} (h : Vt.heap c = some o) : AllocBacked Vt c o := by
  have hm := mem_of_lookup h
  simp only [lT, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨16, by simp [VT, blocksT]⟩
  · exact ⟨32, by simp [VT, blocksT]⟩
  · exact ⟨16, by simp [VT, blocksT]⟩

theorem notTaskT {c : Nat} {o : Obj} (h : Vt.heap c = some o) : ∀ size fs, o.2 ≠ .sealed .task size fs := by
  have hm := mem_of_lookup h
  simp only [lT, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact fun _ _ h => nomatch h

/-- **The drop's domain at the open release** (`PhaseCut.release_dropPreGlobal`
at the cut reached from entry). -/
theorem preT {rd : ByteReader} (hV : Vt.WF A rd) :
    DropPreGlobal A (t₀ rd).held (single 0x400) (t₀ rd).L (t₀ rd).D 0x400 Vt rd :=
  (cutE hV).release_dropPreGlobal (fun _ _ _ h => backedT h)
    ⟨(cutE hV).exhausts_packable (by decide), fun _ _ _ h => notTaskT h⟩

/-! ### The landing, the claim, the skipped increment and the tail -/

/-- The landing's loop frees the root, then the child. -/
theorem loopT : delLoop Vt.heap 2 (delCnt₀ Vt.heap) 0x400 [] = some [0x400, 0x100] := by decide

/-- **The landing frees the root and the child**, by its loop (`Deletion.lifo`). -/
theorem frees_landing {F : List Nat} {HA : LeanHeap} (hD : Deletion Vt.heap 0x400 F HA) :
    F = [0x400, 0x100] := by
  obtain ⟨N, hN⟩ := hD.lifo
  have h1 := delLoop_mono N loopT
  have h2 := delLoop_mono 2 hN
  rw [Nat.add_comm] at h2
  exact Option.some.inj (h2.symm.trans h1)

/-- The spine's one other thread's edge is at `1`. -/
theorem env_one {m : Nat} {e : DelsEdit} {i₁ : Nat} (hm : spT[m]? = some (.env e i₁)) : m = 1 := by
  have hl : m < 7 := (List.getElem?_eq_some_iff.mp hm).1
  match m, hl with
  | 1, _ => rfl
  | 0, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => simp [spT] at hm

/-- **Quiet for the counts** (`QuietCount`): the increment keeps the view
and the deletion set. -/
theorem quietTC (rd : ByteReader) (T : Nat → Bool) : QuietCount (σ (t₁ rd)) (trT rd) spT T := by
  intro m e i₁ hm x _ _
  obtain rfl := env_one hm
  exact ⟨rfl, Iff.rfl, fun _ => Iff.rfl⟩

/-- **Quiet for the bytes** (`QuietBytes`), on every byte: the sticky
increment's update rewrites the bytes already there. -/
theorem quietTB (rd : ByteReader) (R : Nat → Prop) : QuietBytes (σ (t₁ rd)) (trT rd) spT R := by
  intro m e i₁ hm x _
  obtain rfl := env_one hm
  rfl

/-- **Quiet for the ledger** (`QuietLedger`): the skipped increment's row
is about `0x240`, off the support. -/
theorem quietTL (rd : ByteReader) :
    QuietLedger (σ (t₁ rd)) (trT rd) spT (quietT Vt.heap [0x400, 0x100]) := by
  intro m e i₁ hm
  obtain rfl := env_one hm
  show (([InFlight.skippedInc 0x240]).filter _).Perm (([] : List InFlight).filter _)
  rw [show ([InFlight.skippedInc 0x240]).filter (InFlight.mentions (quietT Vt.heap [0x400, 0x100])) = []
    by decide]
  exact .nil

/-- The landing's freed storage: the root's block and the child's, the
child's past its extent. -/
theorem freedStore_T {x : Nat} (h : freedStore Vt.heap Vt.blocks [0x400, 0x100] x) :
    (0x400 ≤ x ∧ x < 0x410) ∨ (0x100 ≤ x ∧ x < 0x120) := by
  obtain ⟨c, hc, h⟩ := h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc
  rcases hc with rfl | rfl <;> rcases h with ⟨o, ho, h1, h2⟩ | ⟨n, hn, h1, h2⟩
  · obtain rfl : o = Rt (-1) := Option.some.inj (ho.symm.trans rfl)
    have : (Rt (-1)).extent = 16 := by decide
    omega
  · have : n = 16 := by simp [VT, blocksT] at hn; exact hn
    omega
  · obtain rfl : o = box (-1) := Option.some.inj (ho.symm.trans rfl)
    have : (box (-1)).extent = 16 := by decide
    omega
  · have : n = 32 := by simp [VT, blocksT] at hn; exact hn
    omega

theorem rd₃_118 (rd : ByteReader) : rd₃ rd 0x118 ≠ rd 0x118 := by
  have h1 : rd₂ rd 0x118 = rd₁ rd 0x118 := rd₂_eq rd (by decide)
  have h2 : rd₁ rd 0x118 = rd 0x118 := wr_writes _ _ _ _ (.inl (by decide))
  show tl (rd₂ rd) 0x118 ≠ rd 0x118
  rw [← h2, ← h1]; exact tl_ne _

/-- **The claim, the skipped increment and the block's tail, against
every `.ok` outcome of the atomic drop** (`DelWalk.quiet`,
`DelWalk.quiet_ledger`, `DelWalk.quiet_bytes`; one outcome exists,
`tail_exists`):
- the claim: the spine's edge `2` is the exhausting add at `0x100`
  (`finalMT`), which puts it on the deletion set and writes its null link;
  it is the run's one claim, and the frees are the root and `0x100`, the
  landing's;
- the skipped increment: the other thread's edge `1`, with `0x100`
  entry-live and the record open, adds `.skippedInc 0x240` to the ledger,
  which keeps it to the exit; it is not about the support, and the
  landing's skips about the support match the exit's, none;
- the tail: `0x118`, past `0x100`'s extent and inside its block, is freed
  storage by the block alone; the child's free changes it; the byte just
  past the block is the landing's. -/
theorem tail_quiet {rd : ByteReader} (hV : Vt.WF A rd) (VA : AllocView) (rdL : ByteReader)
    (hc : DecRefCold 0x400 Vt rd (.ok (VA, rdL))) :
    spT[2]? = some (.loop 0 (.finalMT 0 tid 0x400 0 0x100)) ∧
      (cutAt (σ (t₁ rd)) (trT rd) 3).g.D = [0x100, 0x400] ∧
      LinkAt (cutAt (σ (t₁ rd)) (trT rd) 3).g.rd 0x100 0 ∧
      (spineActs spT).filterMap DelAct.claims? = [0x100] ∧
      (spineActs spT).filterMap DelAct.freeOf? = [0x400, 0x100] ∧
      liveAt (σ (t₁ rd)) (trT rd) 0x100 1 = some 0 ∧
      (cutAt (σ (t₁ rd)) (trT rd) 1).g.dels = [⟨some (0x400, 0), [], some (tid, 0x100)⟩] ∧
      (cutAt (σ (t₁ rd)) (trT rd) 2).g.L = (cutAt (σ (t₁ rd)) (trT rd) 1).g.L ++ [.skippedInc 0x240] ∧
      (RunStep.last (σ (t₁ rd)) (trT rd)).g.L = [.skippedInc 0x240] ∧
      InFlight.mentions (quietT Vt.heap [0x400, 0x100]) (.skippedInc 0x240) = false ∧
      (∃ L₂, Deletion Vt.heap 0x400 [0x400, 0x100] VA.heap ∧ DropSkips Vt.heap VA.heap 0x400 L₂ ∧
        (L₂.filter (InFlight.mentions (quietT Vt.heap [0x400, 0x100]))).Perm []) ∧
      (box (-1)).extent = 16 ∧ (0x100, 32) ∈ Vt.blocks ∧
      freedStore Vt.heap Vt.blocks [0x400, 0x100] 0x118 ∧
      (RunStep.last (σ (t₁ rd)) (trT rd)).g.rd 0x118 ≠ rd 0x118 ∧
      (RunStep.last (σ (t₁ rd)) (trT rd)).g.rd 0x120 = rdL 0x120 := by
  obtain ⟨L₂, hsk, -⟩ := (preT hV).decRefCold_skips (fun o ho => by
    obtain rfl : o = Rt (-1) := Option.some.inj (ho.symm.trans rfl)
    exact .inr (by decide)) hc
  obtain ⟨o, ho, hm⟩ := hc
  obtain rfl : o = Rt (-1) := Option.some.inj (ho.symm.trans rfl)
  have h1 : decRefCold (Rt (-1)).1.rc = none := by decide
  rw [h1] at hm
  obtain ⟨F, HA, hD, rfl, hDB⟩ := hm
  obtain rfl := frees_landing hD
  have hw := walkT (Ψ := []) (Q := fun _ => False) (P := fun _ => False) hV
  have hq := quietTC rd (quietT Vt.heap [0x400, 0x100])
  have hR := hw.quiet (ownStartT hV) (preT hV) hD hq
  have hM := hw.quiet_ledger (ownStartT hV) (preT hV) hD hsk hq (quietTL rd)
  have hlast : (RunStep.last (σ (t₁ rd)) (trT rd)).g.L.filter
      (InFlight.mentions (quietT Vt.heap [0x400, 0x100])) = [] := by
    show ([InFlight.skippedInc 0x240]).filter _ = []; decide
  have hB := hw.quiet_bytes (ownStartT hV) (preT hV) hD hDB hq (quietTB rd (fun _ => True))
  refine ⟨rfl, rfl, wr_at _ _ _, by decide, hR.1, rfl, rfl, rfl, rfl, by decide,
    ⟨L₂, hD, hsk, ?_⟩, by decide, by decide, ⟨0x100, by simp, .inr ⟨32, by decide, by decide, by decide⟩⟩,
    rd₃_118 rd, hB 0x120 trivial fun h => by have := freedStore_T h; omega⟩
  have hM' : ((([] : List InFlight) ++ L₂).filter (InFlight.mentions (quietT Vt.heap [0x400, 0x100]))).Perm
      ((RunStep.last (σ (t₁ rd)) (trT rd)).g.L.filter (InFlight.mentions (quietT Vt.heap [0x400, 0x100]))) :=
    hM.symm
  rw [hlast, List.nil_append] at hM'
  exact hM'

/-! ### The tail is not pinned: an extent-only comparison fails -/

/-- After the child's free writing nothing in its block. -/
def t₇₀ (rd : ByteReader) : GState := { t₇ rd with rd := rd₂ rd }
def t₈₀ (rd : ByteReader) : GState := { t₈ rd with rd := rd₂ rd }

theorem freeC₀ {rd : ByteReader} (hV : Vt.WF A rd) :
    DelStepAt A (.free 0 tid 0x100) (fun _ => 0) (t₆ rd) (t₇₀ rd) := by
  have hO := (hW₁ hV).1.objAt (show (VT 0).heap 0x100 = some (box (-1)) from rfl)
  exact .free (k := 0) (r := ⟨some (0x100, 0), [], none⟩) (o := box (-1)) rfl rfl rfl rfl rfl
    (by
      unfold DelFreeRead
      refine ⟨hO.2.1, fun _ => fun i hi => ?_, trivial⟩
      show rd₂ rd _ = _
      rw [rd₂_eq rd (by simp [Layout.offOther])]; exact hO.topBytes i hi)
    ⟨32, by tdec⟩ (fun _ _ => ⟨nofun, nofun⟩)
    ⟨box (-1), 32, rfl, by tdec, rfl, fun _ _ => rfl⟩ rfl
    (by dsimp only [t₆, t₇₀, t₇]; decide) (by dsimp only [t₆, t₇₀, t₇]; decide) rfl rfl

theorem finishT₀ {rd : ByteReader} : DelStepAt A (.finish 0 tid) (fun _ => 0) (t₇₀ rd) (t₈₀ rd) :=
  .finish rfl rfl rfl rfl rfl rfl rfl rfl

/-- The same trace, the child's free writing nothing. -/
def trT₀ (rd : ByteReader) : List RunStep :=
  (trT rd).take 5 ++
    [⟨true, fun _ => 0, fun _ => 0, σ (t₇₀ rd)⟩, ⟨true, fun _ => 0, fun _ => 0, σ (t₈₀ rd)⟩]

theorem walkT₀ {Ψ : RetPolicy} {Q P : Nat → Prop} {rd : ByteReader} (hV : Vt.WF A rd) :
    DelWalk A Ψ Q P tid (fun _ => 0) true 0 (σ (t₁ rd)) (trT₀ rd) spT :=
  .loop (loopM rfl rfl rfl (checkT hV) rfl rfl rfl rfl) <|
  .env ⟨_, envInc (cw := fun _ => False) hV⟩ (fun _ => ⟨rfl, rfl, rfl⟩) rfl rfl <|
  .loop (loopM rfl rfl rfl (finalT hV) rfl rfl rfl rfl) <|
  .loop (loopM rfl rfl rfl (freeRt hV) rfl rfl rfl rfl) <|
  .loop (loopM rfl rfl rfl (popT hV) rfl rfl rfl rfl) <|
  .loop (loopM rfl rfl rfl (freeC₀ hV) rfl rfl rfl rfl) <|
  .finish (.finish finishT₀ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

theorem quietTC₀ (rd : ByteReader) (T : Nat → Bool) : QuietCount (σ (t₁ rd)) (trT₀ rd) spT T := by
  intro m e i₁ hm x _ _
  obtain rfl := env_one hm
  exact ⟨rfl, Iff.rfl, fun _ => Iff.rfl⟩

theorem quietTB₀ (rd : ByteReader) (R : Nat → Prop) : QuietBytes (σ (t₁ rd)) (trT₀ rd) spT R := by
  intro m e i₁ hm x _
  obtain rfl := env_one hm
  rfl

/-- **The block's tail is not pinned by the extents**: two walks from the
same open release, on the same spine and quiet for the counts and every
byte, differ only in whether the child's free writes `0x118`, past its
extent and inside its block. Their exits agree on every other byte, and
differ at `0x118`; so against every `.ok` outcome of the atomic drop, its
deletion freeing `F`, one of the two exits differs from the outcome at
`0x118`, which is off the entry extent of every object in `F`: a comparison
excluding only the extents fails, and `freedStore` at `F` excludes `0x118` by
the block. -/
theorem extent_only_fails {rd : ByteReader} (hV : Vt.WF A rd) :
    DelWalk A [] (fun _ => False) (fun _ => False) tid (fun _ => 0) true 0 (σ (t₁ rd)) (trT rd) spT ∧
      DelWalk A [] (fun _ => False) (fun _ => False) tid (fun _ => 0) true 0 (σ (t₁ rd)) (trT₀ rd) spT ∧
      (∀ T, QuietCount (σ (t₁ rd)) (trT rd) spT T ∧ QuietCount (σ (t₁ rd)) (trT₀ rd) spT T) ∧
      (∀ R, QuietBytes (σ (t₁ rd)) (trT rd) spT R ∧ QuietBytes (σ (t₁ rd)) (trT₀ rd) spT R) ∧
      (∀ x, x ≠ 0x118 → (RunStep.last (σ (t₁ rd)) (trT rd)).g.rd x =
        (RunStep.last (σ (t₁ rd)) (trT₀ rd)).g.rd x) ∧
      (¬ ∃ c ∈ [0x400, 0x100], ∃ o, Vt.heap c = some o ∧ c ≤ 0x118 ∧ 0x118 < c + o.extent) ∧
      freedStore Vt.heap Vt.blocks [0x400, 0x100] 0x118 ∧
      (RunStep.last (σ (t₁ rd)) (trT rd)).g.rd 0x118 ≠ (RunStep.last (σ (t₁ rd)) (trT₀ rd)).g.rd 0x118 ∧
      ∀ VA rdL, DecRefCold 0x400 Vt rd (.ok (VA, rdL)) → ∃ F,
        Deletion Vt.heap 0x400 F VA.heap ∧
        (¬ ∃ c ∈ F, ∃ o, Vt.heap c = some o ∧ c ≤ 0x118 ∧ 0x118 < c + o.extent) ∧
        freedStore Vt.heap Vt.blocks F 0x118 ∧
        ((RunStep.last (σ (t₁ rd)) (trT rd)).g.rd 0x118 ≠ rdL 0x118 ∨
          (RunStep.last (σ (t₁ rd)) (trT₀ rd)).g.rd 0x118 ≠ rdL 0x118) := by
  have hne : (RunStep.last (σ (t₁ rd)) (trT rd)).g.rd 0x118 ≠
      (RunStep.last (σ (t₁ rd)) (trT₀ rd)).g.rd 0x118 := tl_ne (rd₂ rd)
  refine ⟨walkT hV, walkT₀ hV, fun T => ⟨quietTC rd T, quietTC₀ rd T⟩,
    fun R => ⟨quietTB rd R, quietTB₀ rd R⟩, fun x hx => ?_, ?_,
    ⟨0x100, by simp, .inr ⟨32, by decide, by decide, by decide⟩⟩, hne, fun VA rdL hc => ?_⟩
  · show tl (rd₂ rd) x = rd₂ rd x
    simp [tl, hx]
  · rintro ⟨c, hc, o, ho, h1, h2⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc
    rcases hc with rfl | rfl
    · omega
    · obtain rfl : o = box (-1) := Option.some.inj (ho.symm.trans rfl)
      have : (box (-1)).extent = 16 := by decide
      omega
  · obtain ⟨o, ho, hm⟩ := hc
    obtain rfl : o = Rt (-1) := Option.some.inj (ho.symm.trans rfl)
    have h1 : decRefCold (Rt (-1)).1.rc = none := by decide
    rw [h1] at hm
    obtain ⟨F, HA, hD, rfl, -⟩ := hm
    obtain rfl := frees_landing hD
    refine ⟨[0x400, 0x100], hD, ?_, ⟨0x100, by simp, .inr ⟨32, by decide, by decide, by decide⟩⟩, ?_⟩
    · rintro ⟨c, hc, o, ho, h1, h2⟩
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc
      rcases hc with rfl | rfl
      · omega
      · obtain rfl : o = box (-1) := Option.some.inj (ho.symm.trans rfl)
        have : (box (-1)).extent = 16 := by decide
        omega
    · by_cases h : (RunStep.last (σ (t₁ rd)) (trT rd)).g.rd 0x118 = rdL 0x118
      · exact .inr fun h' => hne (h.trans h'.symm)
      · exact .inl h

/-- **An `.ok` outcome of the atomic drop exists**, so `tail_quiet` is not
vacuous; nor is `Vt.WF` (`wfT`). -/
theorem tail_exists {rd : ByteReader} (hV : Vt.WF A rd) :
    ∃ VA rdL, DecRefCold 0x400 Vt rd (.ok (VA, rdL)) := (preT hV).exists_decRefCold

example : ∃ rd, Vt.WF A rd := wfT

end LeanObjectModelTests.DelQuietTail
