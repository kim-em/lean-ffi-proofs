/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel.DelCmp
import LeanObjectModelTests.DelQuietBytes

/-!
# Tests for `DelCmp`: the comparison over interleaved runs

`SeqRD.cmp_landing` applied to three sequenced interleaved runs from an open
release reached from an idle entry, its spine pinned, once erased, to the
fixture's walk (`DelWalk.erase_eq`), and its conclusions read off there.

- **A quiet interleaved store** (`DelCmpRich.cmp_rich`, on
  `DelQuietRich`'s run): the spine's first loop edge is the call's skip at
  cursor `0`; its edge `5` is the other thread's scratch store, with its
  frame on the call's releases and the edit it admits; its edge `8` the
  exit; the account holds at every cut over the erased spine, and the frees
  are the root then the activations; against every `.ok` outcome of the
  atomic drop (one exists, `DelQuietRich.rich_exists`): the counts' result,
  from which the landing's frees are read, the ledger's rows about the
  support those of the landing's skips (the skipped drop of `0x80`), the
  exit's bytes on `RS` off the landing's freed storage the outcome's, and
  `0x100`'s count word the landing's count.
- **A claim, a skipped increment and a block's tail**
  (`DelCmpTail.cmp_tail`, on `DelQuietTail`'s walk, sequenced here from the
  open release, `seqStartT` and `seqT`): the spine's edge `1` is the other
  thread's sticky increment of `0x240`, which records `.skippedInc 0x240`,
  with its frame and edit; its edge `2` the exhausting add claiming
  `0x100`; the account at the exit, whose ledger clause charges the row's
  one net count to edge `1`, and the one activation `0x100`;
  against every `.ok` outcome of the atomic drop (one exists,
  `DelQuietTail.tail_exists`): the counts' result, the frees the landing's,
  the landing's skips about the support none, while the exit's ledger keeps
  the `.skippedInc` row, which is not about the support; `0x118`, past the
  child's extent in its block and off every freed object's extent, is freed
  storage and changed at the exit, and the byte past the block is the
  landing's; an `.ok` outcome keeping the entry bytes exists, and the exit
  differs from it at `0x118` (`DelCmpTail.tail_differs`).
- **The cursor moving** (`DelCmpThree.cmp_three`, on `DelAccount`'s
  three-run window): the other thread's start of `Z` at edge `1` is a push,
  by its change to the deletion list, and moves the call's run from cursor
  `0` to `1`; the exit's index is the spine's cursor before it; the account
  holds at every cut over both erased spines of the trace.
-/

namespace LeanObjectModelTests.DelCmp

open LeanObjectModel

/-- A spine erasing to another's has an edge where the other has one, of
the same erasure. -/
theorem get_of_erase {sp sp' : List DelEdge} (h : sp.map DelEdge.erase = sp'.map DelEdge.erase)
    {m : Nat} {x : DelEdge} (hx : sp'[m]? = some x) : ∃ y, sp[m]? = some y ∧ y.erase = x.erase := by
  have h' := congrArg (fun l => l[m]?) h
  simp only [List.getElem?_map, hx, Option.map_some] at h'
  cases hy : sp[m]? with
  | none => rw [hy] at h'; simp at h'
  | some y => rw [hy, Option.map_some] at h'; exact ⟨y, rfl, Option.some.inj h'⟩

/-- An edge erasing to a loop edge's is a loop edge, its label's erasure
the same. -/
theorem loop_of_erase {y : DelEdge} {j : Nat} {act : DelAct} (h : y.erase = (DelEdge.loop j act).erase) :
    ∃ j' act', y = .loop j' act' ∧ act'.eraseIdx = act.eraseIdx := by
  cases y with
  | loop j' act' => exact ⟨j', act', rfl, by simpa [DelEdge.erase] using h⟩
  | finish _ => simp [DelEdge.erase] at h
  | env _ _ => simp [DelEdge.erase] at h

/-- An edge erasing to another thread's edge is one. -/
theorem env_of_erase {y : DelEdge} {e : DelsEdit} {i : Nat} (h : y.erase = (DelEdge.env e i).erase) :
    ∃ e' i', y = .env e' i' := by
  cases y with
  | env e' i' => exact ⟨e', i', rfl⟩
  | loop _ _ => simp [DelEdge.erase] at h
  | finish _ => simp [DelEdge.erase] at h

/-- An edge erasing to the exit is the exit. -/
theorem finish_of_erase {y : DelEdge} {i : Nat} (h : y.erase = (DelEdge.finish i).erase) :
    ∃ i', y = .finish i' := by
  cases y with
  | finish i' => exact ⟨i', rfl⟩
  | loop _ _ => simp [DelEdge.erase] at h
  | env _ _ => simp [DelEdge.erase] at h

end LeanObjectModelTests.DelCmp

namespace LeanObjectModelTests.DelCmpRich

open LeanObjectModel
open LeanObjectModelTests.DelCmp (get_of_erase loop_of_erase env_of_erase finish_of_erase)
open LeanObjectModelTests.OwnDelRun (tid σ m₁ m₂ Va)
open LeanObjectModelTests.DelQuietSkip (n₆ n₈ n₉)
open LeanObjectModelTests.DelQuietRich (scr trS spS walkS env_idx quietSG RS bytesSG seqS ob_trMS
  rich_exists)
open LeanObjectModelTests.DelAccountHandoff (seqStart cutEH)
open LeanObjectModelTests.DelPhase (pre₀)

private abbrev A : AddrProfile := .aarch64_va48

/-- **Quiet for the ledger** (`QuietLedger`), on any spine erasing to
`spS`'s: the store keeps the ledger. -/
theorem ledgerQSG (rd : ByteReader) (T : Nat → Bool) {sp : List DelEdge}
    (hsp : sp.map DelEdge.erase = spS.map DelEdge.erase) : QuietLedger (σ (m₁ rd)) (trS rd) sp T := by
  intro m e i₁ hm
  obtain rfl := env_idx hsp hm
  exact .refl _

/-- **The comparison on the quiet interleaved store** (`SeqRD.cmp_landing`
from the open release reached from entry, `cutEH`), against every `.ok`
outcome of the atomic drop: the window's spine, which erases to `spS`'s,
has the call's skip of `0x40` at cursor `0` first, the other thread's
store at edge `5` with its frame and edit, and the exit at edge `8`; the
account holds at every cut over the erased spine, the frees the root then
the activations; the counts' result is the landing's, the ledger's rows
about the support are the landing's skips (the skipped drop of `0x80`), the
exit's bytes on `RS` off the landing's freed storage are the outcome's, and
`0x100`'s count word holds the landing's count. The landing's frees are
read off the headline's counts' result and the erased spine. -/
theorem cmp_rich {rd : ByteReader} (hV : Va.WF A rd) (VA : AllocView) (rdL : ByteReader)
    (hc : DecRefCold 0x400 Va rd (.ok (VA, rdL))) :
    ∃ sp : List DelEdge, sp.map DelEdge.erase = spS.map DelEdge.erase ∧
      (∃ j act, sp[0]? = some (.loop j act) ∧
        act.eraseIdx = (DelAct.skip 0 tid 0x400 0 0x40 0).eraseIdx ∧
        j = 0 ∧ OwnDelLoop A tid j act (σ (m₁ rd)) (σ (m₂ rd))) ∧
      (∃ e i₁, sp[5]? = some (.env e i₁) ∧
        (∃ cw, OtherStepT A [] (fun _ => False) (fun _ => False) tid cw (fun _ => 0) (fun _ => 0)
          (fun _ => 0) (σ (n₆ rd)) (σ (n₆ (scr rd)))) ∧
        RelFrame tid (σ (n₆ rd)) (σ (n₆ (scr rd))) ∧
        e.Apply (σ (n₆ rd)).g.dels (σ (n₆ (scr rd))).g.dels ∧
        e.cursor (cursorOf 0 (sp.take 5)) = some i₁) ∧
      (∃ j, sp[8]? = some (.finish j) ∧ j = cursorOf 0 (sp.take 8) ∧
        OwnDelFinish A tid j (σ (n₈ (scr rd))) (σ (n₉ (scr rd)))) ∧
      (∀ k ≤ 9, AccountAt (σ (m₁ rd)) (trS rd) 0x400 (spS.map DelEdge.erase) k) ∧
      (spineActs (spS.map DelEdge.erase)).filterMap DelAct.freeOf? =
        0x400 :: (spineActs (spS.map DelEdge.erase)).filterMap DelAct.activates? ∧
      QuietCountResult (σ (m₁ rd)) (trS rd) sp (quietT Va.heap [0x400]) [0x400] VA ∧
      (∃ L₂, DropSkips Va.heap VA.heap 0x400 L₂ ∧
        (L₂.filter (InFlight.mentions (quietT Va.heap [0x400]))).Perm [.skippedDrop 0x80]) ∧
      (∀ x, RS x → ¬ freedStore Va.heap Va.blocks [0x400] x →
        (RunStep.last (σ (m₁ rd)) (trS rd)).g.rd x = rdL x) ∧
      BytesAt (RunStep.last (σ (m₁ rd)) (trS rd)).g.rd 0x100 (rcBytes (-1)) := by
  obtain ⟨-, hr, d, tr₁, tr₂, sp, etr, hw, hend, hloop, hfin, henv, -, -, -, hacc, hexit, hland⟩ :=
    SeqRD.cmp_landing (Ψ := []) (Q₀ := fun _ => False) (Q := fun _ => False)
      (P := fun _ => False) (W := []) (seqStart hV) (seqS hV) (fun _ h => h) (fun _ h => h.elim)
      (fun _ => []) (fun pre post c' p' u₁ _ _ e _ => ob_trMS rd pre post c' p' u₁ e)
      (fun _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl) (cutEH hV) (pre₀ hV)
  have wS := walkS hV
  have h₂ : tr₂ = [] := by
    rcases hend with ⟨-, h₂⟩ | ⟨hd, -⟩
    · exact h₂
    · rw [etr] at wS; exact hw.done_prefix hd wS hr hr
  subst h₂
  rw [List.append_nil] at etr; subst etr
  obtain ⟨hd, hsp⟩ := hw.erase_eq wS hr hr
  subst hd
  -- the landing
  obtain ⟨F, HA, L₂, hD, hVA, -, hS, hq⟩ := hland VA rdL hc
  obtain ⟨hR, hL, hB⟩ := hq rfl (quietSG rd _ hsp)
  have hF : F = [0x400] := by
    rw [← hR.1, ← filterMap_freeOf_eraseIdx, ← spineActs_erase, hsp, spineActs_erase,
      filterMap_freeOf_eraseIdx]
    decide
  subst hF
  have hl : (RunStep.last (σ (m₁ rd)) (trS rd)).g.L.filter
      (InFlight.mentions (quietT Va.heap [0x400])) = [.skippedDrop 0x80] := rfl
  have hM' : ((([] : List InFlight) ++ L₂).filter (InFlight.mentions (quietT Va.heap [0x400]))).Perm
      [.skippedDrop 0x80] := hl ▸ (hL (ledgerQSG rd _ hsp)).symm
  rw [List.nil_append] at hM'
  obtain ⟨hby, hcw⟩ := hB RS (bytesSG rd hsp)
  obtain ⟨rc'', hdec, hHA⟩ := hD.survivors 0x100 (RelySteps.box (-2)) rfl (by decide)
  have he : edgesFrom Va.heap [0x400] 0x100 = 1 := by decide
  change decN _ (edgesFrom Va.heap [0x400] 0x100) = some rc'' at hdec
  rw [he] at hdec
  have hrc := Option.some.inj (hdec.symm.trans (show decN (-2) 1 = some (-1) by decide))
  subst hrc
  have hx : HA 0x100 = some (RelySteps.box (-1)) := by rw [hHA]; rfl
  have hex := hexit rfl
  rw [hsp] at hex
  -- the frame
  obtain ⟨y₀, hy₀, he₀⟩ := get_of_erase hsp (m := 0) (x := .loop 0 (.skip 0 tid 0x400 0 0x40 0)) rfl
  obtain ⟨j, act, rfl, hact⟩ := loop_of_erase he₀
  refine ⟨sp, hsp, ⟨j, act, hy₀, hact, by simpa [cursorOf] using (hloop 0 j act hy₀).1,
    (hloop 0 j act hy₀).2⟩, ?_, ?_, fun k hk => ?_, hex.1, hR, ⟨L₂, by rw [hVA]; exact hS, hM'⟩,
    hby, hcw 0x100 _ (show quietT Va.heap [0x400] 0x100 = true by decide) hx (fun i hi => by show _ + i ≠ 0x200; omega)⟩
  · obtain ⟨y, hy, hye⟩ := get_of_erase hsp (m := 5) (x := .env .keep 0) rfl
    obtain ⟨e, i₁, rfl⟩ := env_of_erase hye
    obtain ⟨c', p', htr, hO, hRF, hAp, hcur⟩ := henv 5 e i₁ hy
    obtain ⟨-, rfl, rfl, -⟩ := RunStep.mk.inj (Option.some.inj
      ((show (trS rd)[5]? = some ⟨false, fun _ => 0, fun _ => 0, σ (n₆ (scr rd))⟩ from rfl).symm.trans htr))
    exact ⟨e, i₁, hy, hO, hRF, hAp, hcur⟩
  · obtain ⟨y, hy, hye⟩ := get_of_erase hsp (m := 8) (x := .finish 0) rfl
    obtain ⟨j', rfl⟩ := finish_of_erase hye
    exact ⟨j', hy, (hfin 8 j' hy).1, (hfin 8 j' hy).2⟩
  · have := hacc k (by simpa [trS] using hk)
    rwa [hsp] at this

/-- `cmp_rich` is not vacuous: an `.ok` outcome of the atomic drop exists. -/
example {rd : ByteReader} (hV : Va.WF A rd) : ∃ VA rdL, DecRefCold 0x400 Va rd (.ok (VA, rdL)) :=
  rich_exists hV

end LeanObjectModelTests.DelCmpRich

namespace LeanObjectModelTests.DelCmpTail

open LeanObjectModel
open LeanObjectModelTests.DelCmp (get_of_erase loop_of_erase env_of_erase)
open LeanObjectModelTests.OwnDelRun (tid σ loopM)
open LeanObjectModelTests.GlobalInv (mem_of_lookup)
open LeanObjectModelTests.DelQuietTail (Rt lT Vt Vu Vw t₀ t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ ownStartT checkT envInc
  finalT freeRt popT freeC finishT trT spT walkT env_one cutE preT frees_landing freedStore_T rd₃_118
  tail_exists wfT)

private abbrev A : AddrProfile := .aarch64_va48

/-! ### The run, sequenced from the open release -/

/-- The call's start of the root's deletion. -/
def stStartT (rd : ByteReader) : RunStep := ⟨true, single 0x400, fun _ => 0, σ (t₁ rd)⟩

/-- The whole trace from the open release. -/
def trMT (rd : ByteReader) : List RunStep := stStartT rd :: trT rd

section Seq

variable {Ψ : RetPolicy} {Q₀ Q P : Nat → Prop}

/-- **The start** (`SeqRD`, one step). -/
theorem seqStartT {rd : ByteReader} (hV : Vt.WF A rd) :
    SeqRD A Ψ Q₀ Q P tid (fun _ => 0) [] (.base (.rel 0x400 (-1) false)) (σ (t₀ rd)) [stStartT rd]
      (.del 0x400 0) :=
  .own (.inr (.inl ⟨0x400, -1, false, rfl, rfl, ownStartT hV⟩)) (fun _ h => by simp [σ, t₀] at h)
    (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ, t₀, PendingOp.writer?] at hw)
    (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ, t₀, PendingOp.writer?] at hw) (.done _ _ _)

/-- **The run after the start, sequenced** (`SeqRD`): `walkT`'s steps,
the increment as another thread's `keep` edit with the record open. -/
theorem seqT {rd : ByteReader} (hV : Vt.WF A rd) :
    SeqRD A Ψ Q₀ Q P tid (fun _ => 0) (GRunS.endW [] (σ (t₀ rd)) [stStartT rd]) (.del 0x400 0)
      (σ (t₁ rd)) (trT rd) (.base .idle) :=
  .own (.inr (.inr (.inl ⟨0x400, 0, _, rfl, rfl, rfl, rfl, loopM rfl rfl rfl (checkT hV) rfl rfl rfl rfl⟩)))
    (fun _ h => by simp [σ, t₁] at h) (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ, t₁] at hw)
    (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ, t₁] at hw) <|
  .env (envInc hV) (.inr ⟨.keep, ⟨0x400, 0, 0, rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩, rfl, rfl⟩⟩) <|
  .own (.inr (.inr (.inl ⟨0x400, 0, _, rfl, rfl, rfl, rfl, loopM rfl rfl rfl (finalT hV) rfl rfl rfl rfl⟩)))
    (fun _ h => by simp [σ, t₃] at h) (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ, t₃] at hw)
    (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ, t₃] at hw) <|
  .own (.inr (.inr (.inl ⟨0x400, 0, _, rfl, rfl, rfl, rfl, loopM rfl rfl rfl (freeRt hV) rfl rfl rfl rfl⟩)))
    (fun _ h => by simp [σ, t₄] at h) (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ, t₄] at hw)
    (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ, t₄] at hw) <|
  .own (.inr (.inr (.inl ⟨0x400, 0, _, rfl, rfl, rfl, rfl, loopM rfl rfl rfl (popT hV) rfl rfl rfl rfl⟩)))
    (fun _ h => by simp [σ, t₅] at h) (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ, t₅] at hw)
    (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ, t₅] at hw) <|
  .own (.inr (.inr (.inl ⟨0x400, 0, _, rfl, rfl, rfl, rfl, loopM rfl rfl rfl (freeC hV) rfl rfl rfl rfl⟩)))
    (fun _ h => by simp [σ, t₆] at h) (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ, t₆] at hw)
    (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ, t₆] at hw) <|
  .own (.inr (.inr (.inr ⟨0x400, 0, rfl, rfl, rfl, rfl,
      .finish finishT ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩)))
    (fun _ h => by simp [σ, t₇] at h) (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ, t₇] at hw)
    (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ, t₇] at hw) (.done _ _ _)

end Seq

/-! ### The own edges' layout obligations -/

/-- The views at the cuts of `trMT`. -/
def viewsT : List AllocView := [Vt, Vt, Vt, Vt, Vt, Vu, Vu, Vw, Vw]

theorem cut_viewT (rd : ByteReader) :
    ∀ k, k < 9 → (cutAt (σ (t₀ rd)) (trMT rd) k).g.V = viewsT.getD k Vt
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ => rfl
  | _ + 9, h => absurd h (by omega)

theorem erase_none {H : LeanHeap} {p b : Nat} (h : H b = none) : H.erase p b = none := by
  unfold LeanHeap.erase
  split
  · rfl
  · exact h

theorem views_monoT : ∀ k, k < 8 → ∀ b, (viewsT.getD k Vt).heap b = none →
    (viewsT.getD (k + 1) Vt).heap b = none := by
  intro k hk b h
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 5, _ | 7, _ => exact h
  | 4, _ => exact erase_none (H := Vt.heap) (p := 0x400) h
  | 6, _ => exact erase_none (H := Vu.heap) (p := 0x100) h

theorem cut_monoT (rd : ByteReader) (k b : Nat)
    (h : (cutAt (σ (t₀ rd)) (trMT rd) k).g.V.heap b = none) :
    (cutAt (σ (t₀ rd)) (trMT rd) (k + 1)).g.V.heap b = none := by
  by_cases hk : k < 8
  · rw [cut_viewT rd (k + 1) (by omega)]; rw [cut_viewT rd k (by omega)] at h
    exact views_monoT k hk b h
  · have hl : (trMT rd).length = 8 := rfl
    rw [cutAt, List.take_of_length_le (by omega)]; rw [cutAt, List.take_of_length_le (by omega)] at h
    exact h

theorem cut_nowriterT (rd : ByteReader) :
    ∀ u ∈ σ (t₀ rd) :: (trMT rd).map RunStep.post, ∀ w, PendingOp.writer w ∉ u.g.pend := by
  intro u hu w
  simp only [trMT, trT, stStartT, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [σ, t₀, t₁, t₂, t₃, t₄, t₅, t₆, t₇, t₈]

theorem ob_trMT (rd : ByteReader) :
    ∀ pre post c p u₁, trMT rd = pre ++ ⟨true, c, p, u₁⟩ :: post →
      OwnLayOb A (fun _ => 0) [] [] (RunStep.last (σ (t₀ rd)) pre) u₁ := by
  intro pre post c p u₁ e
  have e₀ : cutAt (σ (t₀ rd)) (trMT rd) pre.length = RunStep.last (σ (t₀ rd)) pre := by
    rw [cutAt, e, List.take_left]
  have e₁ : cutAt (σ (t₀ rd)) (trMT rd) (pre.length + 1) = u₁ := by
    rw [cutAt, e, List.take_length_add_append, List.take_succ_cons, List.take_zero,
      RunStep.last_append]
  have hmem := RunStep.last_mem_cuts (σ (t₀ rd)) pre (⟨true, c, p, u₁⟩ :: post)
  rw [← e] at hmem
  refine ⟨(fun _ h => nomatch h), fun b o h h₁ => ?_, fun w hw => absurd hw (cut_nowriterT rd _ hmem w),
    (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  rw [← e₀] at h; rw [← e₁, cut_monoT rd _ b h] at h₁; cases h₁

/-! ### The comparison -/

/-- A spine erasing to `spT`'s has its one other thread's edge at `1`. -/
theorem env_oneG {sp : List DelEdge} (hsp : sp.map DelEdge.erase = spT.map DelEdge.erase) {m : Nat}
    {e : DelsEdit} {i₁ : Nat} (hm : sp[m]? = some (.env e i₁)) : m = 1 := by
  obtain ⟨y, hy, hye⟩ := get_of_erase hsp.symm hm
  obtain ⟨e', i', rfl⟩ := env_of_erase hye
  exact env_one hy

/-- **Quiet for the counts** (`QuietCount`), on any spine erasing to
`spT`'s. -/
theorem quietTCG (rd : ByteReader) (T : Nat → Bool) {sp : List DelEdge}
    (hsp : sp.map DelEdge.erase = spT.map DelEdge.erase) : QuietCount (σ (t₁ rd)) (trT rd) sp T := by
  intro m e i₁ hm x _ _
  obtain rfl := env_oneG hsp hm
  exact ⟨rfl, Iff.rfl, fun _ => Iff.rfl⟩

/-- **Quiet for the bytes** (`QuietBytes`), on every byte, on any spine
erasing to `spT`'s. -/
theorem quietTBG (rd : ByteReader) (R : Nat → Prop) {sp : List DelEdge}
    (hsp : sp.map DelEdge.erase = spT.map DelEdge.erase) : QuietBytes (σ (t₁ rd)) (trT rd) sp R := by
  intro m e i₁ hm x _
  obtain rfl := env_oneG hsp hm
  rfl

/-- **Quiet for the ledger** (`QuietLedger`), on any spine erasing to
`spT`'s: the skipped increment's row is about `0x240`, off the support. -/
theorem quietTLG (rd : ByteReader) {sp : List DelEdge}
    (hsp : sp.map DelEdge.erase = spT.map DelEdge.erase) :
    QuietLedger (σ (t₁ rd)) (trT rd) sp (quietT Vt.heap [0x400, 0x100]) := by
  intro m e i₁ hm
  obtain rfl := env_oneG hsp hm
  show (([InFlight.skippedInc 0x240]).filter _).Perm (([] : List InFlight).filter _)
  rw [show ([InFlight.skippedInc 0x240]).filter (InFlight.mentions (quietT Vt.heap [0x400, 0x100])) = []
    by decide]
  exact .nil

/-- **The comparison on the claim, the skipped increment and the block's
tail** (`SeqRD.cmp_landing` from the open release reached from entry,
`cutE`), against every `.ok` outcome of the atomic drop: the window's
spine, which erases to `spT`'s, has the other thread's sticky increment of
`0x240` at edge `1`, with its frame and edit, the step that adds
`.skippedInc 0x240` to the ledger, and the exhausting add claiming `0x100`
at edge `2`; the account holds at the exit over the erased spine, its
ledger clause charging the `.skippedInc 0x240` row's one net count to
edge `1`, its frees the root then the one activation, `0x100`, its claims
the activations; the counts' result is the landing's (the frees the root and
`0x100`); the landing's skips about the support are none, while the
exit's ledger keeps the `.skippedInc` row, not about the support; `0x118`,
past `0x100`'s extent and inside its block, off every freed object's
extent, is freed storage and changed at the exit, and the byte past the
block is the landing's. -/
theorem cmp_tail {rd : ByteReader} (hV : Vt.WF A rd) (VA : AllocView) (rdL : ByteReader)
    (hc : DecRefCold 0x400 Vt rd (.ok (VA, rdL))) :
    ∃ sp : List DelEdge, sp.map DelEdge.erase = spT.map DelEdge.erase ∧
      (∃ e i₁, sp[1]? = some (.env e i₁) ∧
        (∃ cw, OtherStepT A [] (fun _ => False) (fun _ => False) tid cw (fun _ => 0) (fun _ => 0)
          (fun q => if q = 0x240 then 1 else 0) (σ (t₂ rd)) (σ (t₃ rd))) ∧
        RelFrame tid (σ (t₂ rd)) (σ (t₃ rd)) ∧
        e.Apply (σ (t₂ rd)).g.dels (σ (t₃ rd)).g.dels ∧
        e.cursor (cursorOf 0 (sp.take 1)) = some i₁) ∧
      (σ (t₃ rd)).g.L = (σ (t₂ rd)).g.L ++ [.skippedInc 0x240] ∧
      (∃ j act, sp[2]? = some (.loop j act) ∧
        act.eraseIdx = (DelAct.finalMT 0 tid 0x400 0 0x100).eraseIdx ∧
        j = cursorOf 0 (sp.take 2) ∧ OwnDelLoop A tid j act (σ (t₃ rd)) (σ (t₄ rd))) ∧
      AccountAt (σ (t₁ rd)) (trT rd) 0x400 (spT.map DelEdge.erase) 7 ∧
      ((List.range' 0 7).map
        (edgeLDelta (σ (t₁ rd)) (trT rd) (spT.map DelEdge.erase) (.skippedInc 0x240))).sum = 1 ∧
      edgeLDelta (σ (t₁ rd)) (trT rd) (spT.map DelEdge.erase) (.skippedInc 0x240) 1 = 1 ∧
      (spineActs (spT.map DelEdge.erase)).filterMap DelAct.freeOf? =
        0x400 :: (spineActs (spT.map DelEdge.erase)).filterMap DelAct.activates? ∧
      ((spineActs (spT.map DelEdge.erase)).filterMap DelAct.claims?).Perm
        ((spineActs (spT.map DelEdge.erase)).filterMap DelAct.activates?) ∧
      (spineActs (spT.map DelEdge.erase)).filterMap DelAct.activates? = [0x100] ∧
      QuietCountResult (σ (t₁ rd)) (trT rd) sp (quietT Vt.heap [0x400, 0x100]) [0x400, 0x100] VA ∧
      (∃ L₂, DropSkips Vt.heap VA.heap 0x400 L₂ ∧
        (L₂.filter (InFlight.mentions (quietT Vt.heap [0x400, 0x100]))).Perm []) ∧
      (RunStep.last (σ (t₁ rd)) (trT rd)).g.L = [.skippedInc 0x240] ∧
      InFlight.mentions (quietT Vt.heap [0x400, 0x100]) (.skippedInc 0x240) = false ∧
      (¬ ∃ c ∈ [0x400, 0x100], ∃ o, Vt.heap c = some o ∧ c ≤ 0x118 ∧ 0x118 < c + o.extent) ∧
      freedStore Vt.heap Vt.blocks [0x400, 0x100] 0x118 ∧
      (RunStep.last (σ (t₁ rd)) (trT rd)).g.rd 0x118 ≠ rd 0x118 ∧
      (RunStep.last (σ (t₁ rd)) (trT rd)).g.rd 0x120 = rdL 0x120 := by
  obtain ⟨-, hr, d, tr₁, tr₂, sp, etr, hw, hend, hloop, -, henv, -, -, -, hacc, hexit, hland⟩ :=
    SeqRD.cmp_landing (Ψ := []) (Q₀ := fun _ => False) (Q := fun _ => False)
      (P := fun _ => False) (W := []) (seqStartT hV) (seqT hV) (fun _ h => h) (fun _ h => h.elim)
      (fun _ => []) (fun pre post c' p' u₁ _ _ e _ => ob_trMT rd pre post c' p' u₁ e)
      (fun _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl) (cutE hV) (preT hV)
  have wT := walkT (Ψ := []) (Q := fun _ => False) (P := fun _ => False) hV
  have h₂ : tr₂ = [] := by
    rcases hend with ⟨-, h₂⟩ | ⟨hd, -⟩
    · exact h₂
    · rw [etr] at wT; exact hw.done_prefix hd wT hr hr
  subst h₂
  rw [List.append_nil] at etr; subst etr
  obtain ⟨hd, hsp⟩ := hw.erase_eq wT hr hr
  subst hd
  -- the landing
  obtain ⟨F, HA, L₂, hD, hVA, -, hS, hq⟩ := hland VA rdL hc
  obtain rfl := frees_landing hD
  obtain ⟨hR, hL, hB⟩ := hq rfl (quietTCG rd _ hsp)
  have hlast : (RunStep.last (σ (t₁ rd)) (trT rd)).g.L.filter
      (InFlight.mentions (quietT Vt.heap [0x400, 0x100])) = [] := by
    show ([InFlight.skippedInc 0x240]).filter _ = []; decide
  have hM' : ((([] : List InFlight) ++ L₂).filter (InFlight.mentions (quietT Vt.heap [0x400, 0x100]))).Perm
      ((RunStep.last (σ (t₁ rd)) (trT rd)).g.L.filter (InFlight.mentions (quietT Vt.heap [0x400, 0x100]))) :=
    (hL (quietTLG rd hsp)).symm
  rw [hlast, List.nil_append] at hM'
  obtain ⟨hby, -⟩ := hB (fun _ => True) (quietTBG rd _ hsp)
  have hex := hexit rfl
  rw [hsp] at hex
  have hA := hacc 7 (by simp [trT])
  rw [hsp] at hA
  -- the skipped increment's row in the account's ledger clause
  have h0 : lcAt (σ (t₁ rd)) (trT rd) (.skippedInc 0x240) 0 = 0 := rfl
  have h1 : lcAt (σ (t₁ rd)) (trT rd) (.skippedInc 0x240) 1 = 0 := rfl
  have h2 : lcAt (σ (t₁ rd)) (trT rd) (.skippedInc 0x240) 2 = 1 := rfl
  have h7 : lcAt (σ (t₁ rd)) (trT rd) (.skippedInc 0x240) 7 = 1 := rfl
  have hsum := hA.ledger 0 (Nat.zero_le _) (.skippedInc 0x240)
  rw [Nat.sub_zero, h7, h0] at hsum
  have he1 : edgeLDelta (σ (t₁ rd)) (trT rd) (spT.map DelEdge.erase) (.skippedInc 0x240) 1 = 1 := by
    show (lcAt (σ (t₁ rd)) (trT rd) (.skippedInc 0x240) 2 : Int) -
      lcAt (σ (t₁ rd)) (trT rd) (.skippedInc 0x240) 1 = 1
    rw [h2, h1]; decide
  have hext : ¬ ∃ c ∈ [0x400, 0x100], ∃ o, Vt.heap c = some o ∧ c ≤ 0x118 ∧ 0x118 < c + o.extent := by
    rintro ⟨c, hc, o, ho, h1, h2⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc
    rcases hc with rfl | rfl
    · omega
    · obtain rfl : o = LeanObjectModelTests.RelySteps.box (-1) := Option.some.inj (ho.symm.trans rfl)
      have : (LeanObjectModelTests.RelySteps.box (-1)).extent = 16 := by decide
      omega
  refine ⟨sp, hsp, ?_, rfl, ?_, hA, hsum.symm.trans (by decide), he1, hex.1, hex.2, by decide, hR,
    ⟨L₂, by rw [hVA]; exact hS, hM'⟩, rfl, by decide, hext,
    ⟨0x100, by simp, .inr ⟨32, by decide, by decide, by decide⟩⟩, rd₃_118 rd,
    hby 0x120 trivial fun h => by have := freedStore_T h; omega⟩
  · obtain ⟨y, hy, hye⟩ := get_of_erase hsp (m := 1) (x := .env .keep 0) rfl
    obtain ⟨e, i₁, rfl⟩ := env_of_erase hye
    obtain ⟨c', p', htr, hO, hRF, hAp, hcur⟩ := henv 1 e i₁ hy
    obtain ⟨-, rfl, rfl, -⟩ := RunStep.mk.inj (Option.some.inj
      ((show (trT rd)[1]? = some ⟨false, fun _ => 0, fun q => if q = 0x240 then 1 else 0, σ (t₃ rd)⟩
        from rfl).symm.trans htr))
    exact ⟨e, i₁, hy, hO, hRF, hAp, hcur⟩
  · obtain ⟨y, hy, hye⟩ := get_of_erase hsp (m := 2) (x := .loop 0 (.finalMT 0 tid 0x400 0 0x100)) rfl
    obtain ⟨j, act, rfl, hact⟩ := loop_of_erase hye
    exact ⟨j, act, hy, hact, (hloop 2 j act hy).1, (hloop 2 j act hy).2⟩

/-- **An outcome the tail differs from**: the atomic drop has an `.ok`
outcome whose bytes are the entry's (the one survivor, `0x240`, keeps its
sticky count, so `DeletionBytes` asks nothing more), and the exit's byte at
`0x118` differs from it. -/
theorem tail_differs {rd : ByteReader} (hV : Vt.WF A rd) :
    ∃ VA, DecRefCold 0x400 Vt rd (.ok (VA, rd)) ∧
      (RunStep.last (σ (t₁ rd)) (trT rd)).g.rd 0x118 ≠ rd 0x118 := by
  obtain ⟨VA, rdL, hc⟩ := tail_exists hV
  obtain ⟨o, ho, hm⟩ := hc
  obtain rfl : o = Rt (-1) := Option.some.inj (ho.symm.trans rfl)
  have h1 : decRefCold (Rt (-1)).1.rc = none := by decide
  rw [h1] at hm
  obtain ⟨F, HA, hD, -, -⟩ := hm
  obtain rfl := frees_landing hD
  refine ⟨{ Vt with heap := HA, blocks := Vt.blocks.filter fun b => b.1 ∉ [0x400, 0x100] },
    ⟨Rt (-1), rfl, ?_⟩, rd₃_118 rd⟩
  rw [h1]
  refine ⟨[0x400, 0x100], HA, hD, rfl, fun _ _ _ _ => rfl, fun c o o' hc hc' hne => ?_⟩
  exfalso
  by_cases hcF : c ∈ [0x400, 0x100]
  · rw [hD.freed c hcF] at hc'; cases hc'
  · obtain ⟨rc', hdec, hHA⟩ := hD.survivors c o hc hcF
    have hm := mem_of_lookup hc
    simp only [lT, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hcF (by decide)
    · exact hcF (by decide)
    · have he : edgesFrom Vt.heap [0x400, 0x100] 0x240 = 0 := by decide
      rw [he] at hdec
      have hrc := Option.some.inj hdec
      rw [hHA] at hc'
      cases hc'
      exact hne hrc.symm

/-- `cmp_tail` is not vacuous: the heap is well formed at some bytes, and
an `.ok` outcome of the atomic drop exists. -/
example : (∃ rd, Vt.WF A rd) ∧
    ∀ {rd : ByteReader}, Vt.WF A rd → ∃ VA rdL, DecRefCold 0x400 Vt rd (.ok (VA, rdL)) :=
  ⟨wfT, fun hV => tail_exists hV⟩

end LeanObjectModelTests.DelCmpTail

namespace LeanObjectModelTests.DelCmpThree

open LeanObjectModel
open LeanObjectModelTests.DelCmp (get_of_erase loop_of_erase env_of_erase finish_of_erase)
open LeanObjectModelTests.OwnDelSeq (tid V₀ σ₃ σ₄ σ₅)
open LeanObjectModelTests.DelAccount (τ₆ τ₈ τ₉ trThree spErase0 spErase2 spines_erase_eq walk0 seqY₀
  seqY₁ ob_trY endW_E)
open LeanObjectModelTests.DelPhaseEntry (cutE₃ preE)

private abbrev A : AddrProfile := .aarch64_va48

/-- An edit growing the deletion list by one run is a push. -/
theorem push_of_length {e : DelsEdit} {ds ds' : List DelRun} (h : e.Apply ds ds')
    (hl : ds'.length = ds.length + 1) : e = .push := by
  cases e with
  | keep =>
    have h' : ds' = ds := h
    subst h'; omega
  | push => rfl
  | touch j =>
    obtain ⟨-, r, rfl⟩ := h
    rw [List.length_set] at hl; omega
  | erase j =>
    obtain ⟨-, rfl⟩ := h
    rw [List.length_eraseIdx] at hl
    split at hl <;> omega

/-- The first two edges of a spine. -/
theorem take_two {sp : List DelEdge} {x y : DelEdge} (h0 : sp[0]? = some x) (h1 : sp[1]? = some y) :
    sp.take 1 = [x] ∧ sp.take 2 = [x, y] := by
  match sp, h0, h1 with
  | [], h0, _ => simp at h0
  | [_], _, h1 => simp at h1
  | a :: b :: _, h0, h1 =>
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at h0 h1
    subst h0; subst h1
    exact ⟨rfl, rfl⟩

/-- **The comparison on the three-run window, its cursor moving**
(`SeqRD.cmp_landing` from the open release reached from entry, `cutE₃`;
the window's spine pinned to `spErase0`'s once erased): the other
thread's start of `Z` at edge `1` is a push, by the change it makes to the
deletion list, which moves the call's run from cursor `0` to `1`; the
exit's index is the spine's cursor before it; and the account holds at
every cut over both erased spines, which are equal (`spines_erase_eq`). -/
theorem cmp_three {rd : ByteReader} (hV : V₀.WF A rd) :
    ∃ sp : List DelEdge, sp.map DelEdge.erase = spErase0.map DelEdge.erase ∧
      sp[1]? = some (.env .push 1) ∧
      (∃ cw, OtherStepT A [] (fun _ => False) (fun _ => False) tid cw (fun _ => 0) (single 0x80)
        (fun _ => 0) (σ₅ rd) (τ₆ rd)) ∧
      DelsEdit.Apply .push (σ₅ rd).g.dels (τ₆ rd).g.dels ∧
      cursorOf 0 (sp.take 1) = 0 ∧ cursorOf 0 (sp.take 2) = 1 ∧
      (∃ j, sp[4]? = some (.finish j) ∧ j = cursorOf 0 (sp.take 4) ∧
        OwnDelFinish A tid j (τ₈ rd) (τ₉ rd)) ∧
      ∀ k ≤ 5, AccountAt (σ₄ rd) (trThree rd) 0x40 (spErase0.map DelEdge.erase) k ∧
        AccountAt (σ₄ rd) (trThree rd) 0x40 (spErase2.map DelEdge.erase) k := by
  obtain ⟨-, hr, d, tr₁, tr₂, sp, etr, hw, hend, -, hfin, henv, -, -, -, hacc, -, -⟩ :=
    SeqRD.cmp_landing (Ψ := []) (Q₀ := fun _ => False) (Q := fun _ => False) (P := fun _ => False)
      (W := []) (seqY₀ rd hV) (seqY₁ rd hV) (fun _ h => h) (fun _ h => h.elim) (fun _ => [])
      (fun pre post c' p' u₁ _ _ e _ => ob_trY rd pre post c' p' u₁ e)
      (fun _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl)
      (by have := cutE₃ hV; rwa [endW_E] at this) (preE hV)
  have w0 := walk0 (Ψ := []) (Q := fun _ => False) (P := fun _ => False) rd hV
  have h₂ : tr₂ = [] := by
    rcases hend with ⟨-, h₂⟩ | ⟨hd, -⟩
    · exact h₂
    · rw [etr] at w0; exact hw.done_prefix hd w0 hr hr
  subst h₂
  rw [List.append_nil] at etr; subst etr
  obtain ⟨-, hsp⟩ := hw.erase_eq w0 hr hr
  -- edges 0 and 1
  obtain ⟨y₀, hy₀, he₀⟩ := get_of_erase hsp (m := 0) (x := .loop 0 (.free 0 tid 0x40)) rfl
  obtain ⟨j₀, act₀, rfl, -⟩ := loop_of_erase he₀
  obtain ⟨y₁, hy₁, he₁⟩ := get_of_erase hsp (m := 1) (x := .env .push 1) rfl
  obtain ⟨e, i₁, rfl⟩ := env_of_erase he₁
  obtain ⟨c', p', htr, hO, -, hAp, hcur⟩ := henv 1 e i₁ hy₁
  obtain ⟨-, rfl, rfl, -⟩ := RunStep.mk.inj (Option.some.inj
    ((show (trThree rd)[1]? = some ⟨false, single 0x80, fun _ => 0, τ₆ rd⟩ from rfl).symm.trans htr))
  have hpush : e = .push := push_of_length hAp rfl
  subst hpush
  obtain ⟨ht1, ht2⟩ := take_two hy₀ hy₁
  have hc1 : cursorOf 0 (sp.take 1) = 0 := by rw [ht1]; rfl
  rw [hc1] at hcur
  have hi : i₁ = 1 := (Option.some.inj hcur).symm
  subst hi
  refine ⟨sp, hsp, hy₁, hO, hAp, hc1, by rw [ht2]; rfl, ?_, fun k hk => ?_⟩
  · obtain ⟨y, hy, hye⟩ := get_of_erase hsp (m := 4) (x := .finish 0) rfl
    obtain ⟨j, rfl⟩ := finish_of_erase hye
    exact ⟨j, hy, (hfin 4 j hy).1, (hfin 4 j hy).2⟩
  · have hA := hacc k (by simpa [trThree] using hk)
    rw [hsp] at hA
    exact ⟨hA, spines_erase_eq ▸ hA⟩

end LeanObjectModelTests.DelCmpThree
