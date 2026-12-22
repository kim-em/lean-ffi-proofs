/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.MarkEvent

/-!
# A sequential call's own `lean_mark_mt` (SEQMARK)

Non-vacuity of the sequential event observations (`CallEvent.Seq`,
`SCallPost`) and of the global invariant over them (`IRun.callGlobal_reads`,
`EventSkips`, `UntrackedResets`): the sticky reset of `MarkSplit.lean`,
the call holding the object's `0x60000000` references, is a sequential
mark event (its whole-view `MarkMtResult`); from the premise at entry
with no ledger (`CallReads.nil`) the run keeps the invariant, its mark's
condition derived (`MarkQuiet`), and the ledger after it holds the
mark's one reset entry, `0x10000000` ahead, at the frozen count. A mark
the old layer cannot state: `UntrackedSkips` rejects the entry.
The entries a mark records are exact (`MarkResets`): the one correction,
no fewer and no other weight. A one-argument call that marks its
argument and returns it is a sequential call (`SCallPost`), from its
entry to its return with the reference it held.
-/

namespace LeanObjectModelTests.SeqMark

open LeanObjectModel LeanObjectModelTests.GlobalInv LeanObjectModelTests.Mark
  LeanObjectModelTests.MarkSplit LeanObjectModelTests.MarkEvent

private abbrev A : AddrProfile := .aarch64_va48

/-- The reset's whole-view result and its contract event, from one entry. -/
theorem seqMark {E : RuntimeEnv A} : ∃ rd rd',
    IRun E (fun _ => False) (cs₀ rd) [.mark 0x100 [] Vs1 rd'] ((cs₀ rd).withView Vs1 rd') ∧
    CallEvent.Seq (cs₀ rd) [.mark 0x100 [] Vs1 rd'] := by
  obtain ⟨rd, rd', hS, hV, hB⟩ := segment
  have hA : (cr (ss0 rd)).At (cs₀ rd) :=
    ⟨rfl, rfl, rfl, fun _ => by simp [cr, cs₀], fun _ h => absurd h List.not_mem_nil,
      fun _ h => absurd h List.not_mem_nil, List.nodup_nil⟩
  have hI := hS.iRun (E := E) (G := fun _ => False) (crDisc rd) (RunState.Laid.of_laid hV.laid)
    (fun _ h => hV.1.scalar_none h) hA (.inr (show 0 < hs 0x100 by decide)) preS (.nil _)
  obtain ⟨-, -, t, hr, he, -, hL⟩ :=
    hS.ret (crDisc rd) (RunState.Laid.of_laid hV.laid) fun _ h => hV.1.scalar_none h
  have hM := (MarkRun.complete (fun _ h => isUnshared_markMtRc h) (fun h => absurd h (by decide)) hr he).1
  have hdone : 0x100 ∈ t.done := hM.root os os_at (by decide)
  refine ⟨rd, rd', hI, ⟨⟨[0x100], markSetR (by decide), rfl, fun x hx => hB x (by simpa using hx),
    fun c hc o ho => ?_⟩, trivial⟩⟩
  simp only [List.mem_singleton] at hc
  subst hc
  exact hL.2.1 _ hdone o ho

/-- The call's state over the global invariant before the mark: the
object's `0x60000000` references are the call's, no ledger. -/
theorem callGlobal₀ (rd : ByteReader) : CallGlobal (fun _ => 0) [] [] (cs₀ rd) [] := by
  have hG : GlobalInv (Vr cs) (fun q => 0 + hs q) [] [] := by
    have h : (fun q => 0 + hs q) = heldOf [(0x100, 0x60000000)] := funext fun q => by
      simp [hs]
    rw [h]
    exact ⟨globalCount_of_check (by decide), fun _ h => by cases h⟩
  refine ⟨hG, UntrackedSkips.nil _, fun c o ho => ?_, (fun _ h => by cases h), (fun _ h => by cases h),
    (fun _ h => by cases h), List.nodup_nil, (fun _ h => by cases h), List.nodup_nil,
    (fun _ h => by cases h)⟩
  have h1 := mem_of_lookup (l := lr cs) ho
  simp only [lr, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1
  obtain ⟨-, rfl⟩ := h1
  exact ⟨by simp [RcRange, cs, Layout.intMin, Layout.intMax], by decide⟩

theorem supportS1 : Support Vs1.heap [0x100] :=
  ⟨by decide, fun a ha => by
    have : (Vr cs).heap.Live a := LeanHeap.markRc_live.mp ha
    exact lookup_isSome_mem (l := lr cs) this⟩

/-- **The global invariant over a sequential mark that resets**, from the
premise at entry (`IRun.callGlobal_reads`): the mark's condition holds
(derived, `EventLedgerOK`), the run records no skip and only reset
entries about the marked object, at its frozen count, and the invariant
holds with them: they correct its count by `0x10000000`, the frozen
count `0x70000000` less its `0x60000000` references, so there is one. -/
example {E : RuntimeEnv A} : ∃ rd rd' Rs K,
    EventLedgerOK (fun _ => False) [] [] (cs₀ rd) [.mark 0x100 [] Vs1 rd'] ∧
    EventSkips (cs₀ rd) [.mark 0x100 [] Vs1 rd'] Rs K ∧ K = [] ∧
    (∀ x ∈ Rs, ∃ d, d ≠ 0 ∧ x = .reset 0x100 d) ∧ ledgerAt Rs 0x100 = 0x10000000 ∧
    UntrackedResets Vs1.heap Rs ∧ ¬ UntrackedSkips Vs1.heap Rs ∧
    CallGlobal (fun _ => 0) ([] ++ ([] ++ Rs)) [] ((cs₀ rd).withView Vs1 rd') ([] ++ K) := by
  obtain ⟨rd, rd', hI, hseq⟩ := seqMark (E := E)
  obtain ⟨hok, Rs, K, hk, hC, hR, -⟩ := hI.callGlobal_reads (B := fun _ => 0) (G := fun _ => False)
    (fun _ h => h) (fun _ h => h.elim) (fun _ => Nat.le_refl _) (R := []) hseq CallReads.nil
    (by simpa using callGlobal₀ rd) (UntrackedResets.nil _)
  have hR' : UntrackedResets Vs1.heap Rs := by simpa [CallState.withView] using hR
  have hK : K = [] := by
    cases hk with
    | mark _ _ hk => cases hk; rfl
  have hform : ∀ x ∈ Rs, ∃ d, d ≠ 0 ∧ x = .reset 0x100 d := by
    cases hk with
    | mark hM hR₁ hk =>
      cases hk
      intro x hx
      simp only [List.append_nil] at hx
      obtain ⟨c, hc, -, d, hd, rfl⟩ := hR₁.1 x hx
      have hc' := ((markSetR (show isUnshared cs = true by decide)).mem_iff hM c).mpr hc
      simp only [List.mem_singleton] at hc'; subst hc'
      exact ⟨d, hd, rfl⟩
  have hled : ledgerAt Rs 0x100 = 0x10000000 := by
    obtain ⟨S, hS, hcount, -⟩ := (hC.inv.1 : GlobalCount Vs1.heap (fun q => 0 + hs q)
      ([] ++ ([] ++ Rs) ++ ([] ++ K)) [])
    have := hcount 0x100 (⟨markMtRc cs, 8, 0, 0⟩, .ctor [] []) 0x70000000 rfl (by simp) (by decide)
    rw [edgesFrom_support hS supportS1] at this
    rw [hK] at this
    simp only [List.nil_append, List.append_nil] at this
    have he : edgesFrom Vs1.heap [0x100] 0x100 = 0 := by decide
    have e2 : ((cs₀ rd).withView Vs1 rd').view.heap = Vs1.heap := rfl
    have e3 : ((cs₀ rd).withView Vs1 rd').held = hs := rfl
    rw [e2, e3, he] at this
    simp only [hs] at this
    have h6 : (heldOf [(0x100, 0x60000000)] 0x100 : Int) = 0x60000000 := by decide
    omega
  refine ⟨rd, rd', Rs, K, hok, hk, hK, hform, hled, hR', fun hsk => ?_, hC⟩
  cases Rs with
  | nil => simp [ledgerAt_nil] at hled
  | cons x Rs =>
    obtain ⟨d, -, rfl⟩ := hform x List.mem_cons_self
    obtain ⟨⟨c, e | e⟩, -⟩ := hsk _ List.mem_cons_self <;> cases e

/-- **A mark's recorded resets are exact** (`MarkResets`): whatever a
run of the reset records, it is the one correction, `0x10000000`; an
empty list and another weight are not its entries. -/
example (rd rd' : ByteReader) {Rs K : List InFlight}
    (hk : EventSkips (cs₀ rd) [.mark 0x100 [] Vs1 rd'] Rs K) :
    Rs = [.reset 0x100 0x10000000] ∧ K = [] := by
  cases hk with
  | @mark _ _ _ _ _ _ M R₁ _ _ hM hR₁ hk =>
    cases hk
    obtain ⟨hform, hnd, hex, hcov⟩ := hR₁
    have hmem : ∀ c, c ∈ M ↔ c = 0x100 := fun c =>
      (((markSetR (show isUnshared cs = true by decide)).mem_iff hM c).symm.trans
        List.mem_singleton)
    have hin := hcov 0x100 ((hmem _).mpr rfl) os 0x60000000 os_at (by decide) (by decide)
      (by decide)
    have hall : ∀ x ∈ R₁, x = .reset 0x100 0x10000000 := fun x hx => by
      obtain ⟨c, hc, -, d, -, rfl⟩ := hform x hx
      rw [hmem] at hc; subst hc
      rw [hex 0x100 d hx os 0x60000000 os_at (by decide)]; rfl
    refine ⟨?_, rfl⟩
    rw [List.append_nil]
    match R₁, hall, hnd, hin with
    | [], _, _, hin => cases hin
    | [x], hall, _, _ => rw [hall x List.mem_cons_self]
    | x :: y :: _, hall, hnd, _ =>
      rw [hall x List.mem_cons_self, hall y (List.mem_cons_of_mem _ List.mem_cons_self)] at hnd
      simp [InFlight.target] at hnd

/-- **A one-argument call that marks its argument and returns it**
meets the sequential contract (`SCallPost`): from its entry, holding the
argument's one reference, its `lean_mark_mt` the reset above (in the
contract's domain, `IRun.mark`, and the whole-view result,
`CallEvent.Seq`), its result the marked object with that reference. -/
example {E : RuntimeEnv A} {P : CallPolicy} : ∃ rd rd',
    SCallPost E (fun _ => False) P [0x100] (Vr cs) rd ⟨[.mark 0x100 [] Vs1 rd'], none⟩
      (.ok (0x100, Vs1, rd')) := by
  obtain ⟨rd, rd', hI, hseq⟩ := seqMark (E := E)
  cases hI with
  | mark _ hlt hpre hsame hret _ =>
    have hr : argRefs [0x100] = resultRefs 0x100 := funext fun q => by
      by_cases hq : q = 0x100
      · subst hq; decide
      · simp only [argRefs, resultRefs, hq, false_and, ite_false, List.count_singleton]
        split <;> simp [beq_iff_eq, Ne.symm hq]
    exact ⟨rd, rd', ⟨by decide, rfl, _,
      .mark (.inr (show 0 < argRefs [0x100] 0x100 by decide)) hlt hpre hsame hret (.nil _), rfl, rfl, hr, rfl, rfl⟩,
      hseq, fun e he => by cases he⟩

end LeanObjectModelTests.SeqMark
