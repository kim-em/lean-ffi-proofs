/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.TempRunOnProofs

/-!
# The labelled temporary run's boundary and sign (OPSPLIT 3, OP3-5-TEMP)

The boundary of `TempRunOn` (`LeanObjectModel/TempRunOn.lean`): at a cut
of a labelled run, the ledger is the rest, the call's live writers'
outstanding slot corrections `E` (`callWriterEntries`) and the logged
temporaries' skips `T`, up to permutation; the invariant holds with `T`
exactly when it holds with the residue `R`, `d - i` skipped drops; and,
at a closed log, the residue's sign. The sign argument needs only that no
prefix of the log drops more than it took (`PrefixNonneg`), not
`TempWord`'s depth bound.

Nothing here is trusted: theorems and one proof device (`PrefixNonneg`).
-/

@[expose] public section

namespace LeanObjectModel

/-! ## The sign at prefix nonnegativity -/

/-- No prefix of the steps drops more than it took (not trusted: a proof
device; `TempWord` without its depth bound). -/
def PrefixNonneg (w : List Bool) : Prop := ∀ k, 0 ≤ tempExcess (w.take k)

theorem PrefixNonneg.of_tempWord {w : List Bool} (h : TempWord w) : PrefixNonneg w :=
  fun k => (h k).1

theorem PrefixNonneg.of_append {l l' : List Bool} (h : PrefixNonneg (l ++ l')) : PrefixNonneg l :=
  fun k => by
  by_cases hk : k ≤ l.length
  · have := h k; rwa [List.take_append_of_le_length hk] at this
  · have := h l.length
    rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length] at this
    rw [List.take_of_length_le (by omega)]; exact this

theorem PrefixNonneg.excess_nonneg {w : List Bool} (h : PrefixNonneg w) : 0 ≤ tempExcess w := by
  have := h w.length; rwa [List.take_length] at this

/-- `tempLogSkips_sign_aux` at prefix nonnegativity. -/
theorem tempLogSkips_sign_aux' (a : Nat) (log : List (Bool × Int))
    (hw : PrefixNonneg (log.map Prod.fst)) (hS : SkipsOrdered a log) :
    (InFlight.skippedInc a ∉ tempLogSkips a log → (tempLogSkips a log).count (.skippedInc a) = 0) ∧
    (InFlight.skippedInc a ∈ tempLogSkips a log →
      ((tempLogSkips a log).count (.skippedInc a) : Int) ≤
        (tempLogSkips a log).count (.skippedDrop a) + tempExcess (log.map Prod.fst)) := by
  obtain ⟨r, rfl⟩ : ∃ r, log = r.reverse := ⟨log.reverse, by simp⟩
  induction r with
  | nil => exact ⟨fun _ => rfl, fun h => nomatch h⟩
  | cons x r ih =>
    rw [List.reverse_cons] at hw hS ⊢
    generalize r.reverse = log at hw hS ih ⊢
    rw [List.map_append] at hw
    obtain ⟨ih₁, ih₂⟩ := ih hw.of_append hS.of_append
    have hw₀ := hw.of_append.excess_nonneg
    have hw₁ := hw.excess_nonneg
    obtain ⟨b, rc⟩ := x
    have hmem : InFlight.skippedInc a ∈ tempLogSkips a (log ++ [(b, rc)]) ↔
        InFlight.skippedInc a ∈ tempLogSkips a log ∨ InFlight.skippedInc a ∈ tempEntry a rc b := by
      rw [tempLogSkips_append, tempLogSkips_singleton, List.mem_append]
    rw [hmem, tempLogSkips_append, tempLogSkips_singleton, List.count_append, List.count_append,
      List.map_append, tempExcess_append]
    rw [tempExcess_append] at hw₁
    have hex : tempExcess ([(b, rc)].map Prod.fst) = if b then 1 else -1 := by cases b <;> rfl
    rw [hex] at hw₁ ⊢
    cases b
    · rw [count_skippedInc_tempEntry_dec]
      by_cases hl : InFlight.skippedInc a ∈ tempLogSkips a log
      · have hs := hS.2 log [(false, rc)] rfl hl (false, rc) (List.mem_singleton_self _) rfl
        rw [count_skippedDrop_tempEntry_dec hs]
        have := ih₂ hl
        exact ⟨fun h => absurd (.inl hl) h, fun _ => by simp at this ⊢; omega⟩
      · exact ⟨fun _ => by rw [ih₁ hl], fun h => by
          rcases h with h | h
          · exact absurd h hl
          · exact absurd (tempEntry_mem h) (by simp)⟩
    · rw [count_skippedDrop_tempEntry_inc]
      have hle : incSkipped rc 1 ≤ 1 :=
        hS.1 (true, rc) (List.mem_append_right _ (List.mem_singleton_self _)) rfl
      have hc : (tempEntry a rc true).count (.skippedInc a) = incSkipped rc 1 := by
        rw [tempEntry_inc]; simp
      rw [hc]
      refine ⟨fun h => ?_, fun _ => ?_⟩
      · have : InFlight.skippedInc a ∉ tempEntry a rc true := fun hm => h (.inr hm)
        have hz : incSkipped rc 1 = 0 := by
          rw [← hc]; exact List.count_eq_zero.mpr this
        rw [ih₁ fun hm => h (.inl hm), hz]
      · by_cases hl : InFlight.skippedInc a ∈ tempLogSkips a log
        · have := ih₂ hl; simp at this ⊢; omega
        · rw [ih₁ hl]; simp; omega

/-- **The residue's sign at prefix nonnegativity** (`tempLogSkips_sign`
without the depth bound). -/
theorem tempLogSkips_sign' (a : Nat) {log : List (Bool × Int)} (hw : PrefixNonneg (log.map Prod.fst))
    (h0 : tempExcess (log.map Prod.fst) = 0) (hS : SkipsOrdered a log) :
    (tempLogSkips a log).count (.skippedInc a) ≤ (tempLogSkips a log).count (.skippedDrop a) := by
  obtain ⟨h₁, h₂⟩ := tempLogSkips_sign_aux' a log hw hS
  by_cases hl : InFlight.skippedInc a ∈ tempLogSkips a log
  · have := h₂ hl; omega
  · rw [h₁ hl]; exact Nat.zero_le _

/-! ## The boundary: `E` and `T` out of the ledger -/

theorem List.count_flatMap_filter_le {α β : Type} [BEq β] (l : List α) (p : α → Bool)
    (f : α → List β) (x : β) : ((l.filter p).flatMap f).count x ≤ (l.flatMap f).count x := by
  induction l with
  | nil => simp
  | cons y l ih =>
    by_cases h : p y = true
    · simp only [List.filter_cons, h, ↓reduceIte, List.flatMap_cons, List.count_append]; omega
    · simp only [List.filter_cons, h, Bool.false_eq_true, ↓reduceIte, List.flatMap_cons,
        List.count_append]; omega

/-- A list whose every count is at most another's is a part of it, up to
permutation. -/
theorem List.exists_perm_append_of_count_le {α : Type} [DecidableEq α] :
    ∀ {M L : List α}, (∀ y, M.count y ≤ L.count y) → ∃ l, L.Perm (M ++ l)
  | [], L, _ => ⟨L, List.Perm.refl _⟩
  | x :: M, L, h => by
    have hx : x ∈ L := List.count_pos_iff.mp (by have := h x; simp at this; omega)
    obtain ⟨l, hl⟩ := List.exists_perm_append_of_count_le (M := M) (L := L.erase x) fun y => by
      have := h y
      rw [List.count_erase]
      by_cases e : x = y
      · subst e; simp at this ⊢; omega
      · simp [e] at this ⊢; omega
    exact ⟨l, (List.perm_cons_erase hx).trans (List.Perm.cons x hl)⟩

/-- The call's live writers' entries are `edgeInc` ones. -/
theorem mem_callWriterEntries {W : List Nat} {g : GState} {y : InFlight}
    (hy : y ∈ callWriterEntries W g) : ∃ r b, y = .edgeInc r b := by
  simp only [callWriterEntries, List.mem_flatMap, EdgeWriter.entries, List.mem_map] at hy
  obtain ⟨w, -, k, -, rfl⟩ := hy
  exact ⟨_, _, rfl⟩

/-- At most the ledger's: the call's live writers' entries are among all
writers' (`GState.writerEntries`), which the ledger records exactly
(`PendingEdgesWF.ledger`). -/
theorem callWriterEntries_count_le {hf : Nat → Nat} {s : RunState} (hp : PendingEdgesWF hf s)
    (W : List Nat) (r b : Nat) :
    (callWriterEntries W s.g).count (.edgeInc r b) ≤ s.g.L.count (.edgeInc r b) := by
  rw [hp.ledger]
  exact List.count_flatMap_filter_le _ _ _ _

theorem mem_tempEvSkips {a : Nat} {log : List TempEv} {y : InFlight} (hy : y ∈ tempEvSkips a log) :
    y = .skippedInc a ∨ y = .skippedDrop a := by
  rw [← tempLogSkips_toLog] at hy
  exact mem_tempLogSkips hy

/-- **The boundary at a cut** (not trusted: a theorem). With the logged
skips among the ledger's and the writers' records well formed, the ledger
is the rest, the call's live writers' entries `E` and the skips `T`, up
to permutation, and, with as many skipped increments as drops at most,
the invariant holds with `T` exactly when it holds with the residue `R`,
`d - i` skipped drops, whose count at `a` is `d - i`.

`ledgerAt E a` is minus the call's outstanding slots to `a`, and is not
part of the sign: the sign is `R`'s. -/
theorem TempRunOn.boundary_of {hf : Nat → Nat} {a : Nat} {s : RunState} {log : List TempEv}
    (W : List Nat) (hp : PendingEdgesWF hf s)
    (hT : ∀ y, y = .skippedInc a ∨ y = .skippedDrop a → (tempEvSkips a log).count y ≤ s.g.L.count y)
    {o : Obj} (ho : s.g.V.heap a = some o) (hD : a ∉ s.g.D) (hmine : s.mine a ≤ s.g.held a)
    (hle : (tempEvSkips a log).count (.skippedInc a) ≤ (tempEvSkips a log).count (.skippedDrop a)) :
    let T := tempEvSkips a log
    let i := T.count (.skippedInc a)
    let d := T.count (.skippedDrop a)
    let E := callWriterEntries W s.g
    let R := List.replicate (d - i) (InFlight.skippedDrop a)
    ∃ Lrest, s.g.L.Perm (Lrest ++ E ++ T) ∧
      (s.g.Inv ↔ GlobalInv s.g.V s.g.held (Lrest ++ E ++ R) s.g.D) ∧
      ledgerAt R a = (d : Int) - i := by
  intro T i d E R
  have hTm : ∀ y ∈ T, y = .skippedInc a ∨ y = .skippedDrop a := fun y hy => mem_tempEvSkips hy
  have hsub : ∀ y, (E ++ T).count y ≤ s.g.L.count y := by
    intro y
    rw [List.count_append]
    by_cases hk : y = .skippedInc a ∨ y = .skippedDrop a
    · have hE0 : E.count y = 0 := List.count_eq_zero.mpr fun hm => by
        obtain ⟨r, b, rfl⟩ := mem_callWriterEntries hm
        rcases hk with h | h <;> cases h
      rw [hE0, Nat.zero_add]; exact hT y hk
    · have hT0 : T.count y = 0 := List.count_eq_zero.mpr fun hm => hk (hTm y hm)
      rw [hT0, Nat.add_zero]
      by_cases he : ∃ r b, y = .edgeInc r b
      · obtain ⟨r, b, rfl⟩ := he; exact callWriterEntries_count_le hp W r b
      · have : E.count y = 0 := List.count_eq_zero.mpr fun hm => he (mem_callWriterEntries hm)
        rw [this]; exact Nat.zero_le _
  obtain ⟨l, hl⟩ := List.exists_perm_append_of_count_le hsub
  have hL : s.g.L.Perm ((l ++ E) ++ T) := by
    refine hl.trans ?_
    rw [List.append_assoc l E T]
    exact List.perm_append_comm
  refine ⟨l, hL, ?_, ?_⟩
  · obtain ⟨hI, -⟩ := RunState.tempLiveProject s hTm hL ho hD (m := 0) (j := i) hle
      (by omega) (Nat.zero_le _) hmine
    have hR : List.replicate (T.count (.skippedInc a) - 0 - i) (InFlight.skippedInc a) ++
        List.replicate (T.count (.skippedDrop a) - i) (InFlight.skippedDrop a) = R := by
      simp [R, i, d]
    have e : (fun c => s.g.held c - (if c = a then 0 else 0)) = s.g.held := funext fun c => by
      split <;> rfl
    rw [hR] at hI
    refine hI.trans (Iff.of_eq ?_)
    show GlobalInv _ _ _ _ = GlobalInv _ _ _ _
    rw [e]
  · rw [ledgerAt_skipsOn (E := R) (fun y hy => .inr (List.eq_of_mem_replicate hy)),
      ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    have hle' : T.count (.skippedInc a) ≤ T.count (.skippedDrop a) := hle
    simp only [R, d, i, List.count_replicate_self, List.count_replicate]
    simp; omega

/-! ## The discipline along a labelled edge -/

section Disc

variable {A : AddrProfile} {Ψ : RetPolicy} {Q₀ Q P : Nat → Prop} {tid : Nat} {hf : Nat → Nat}
  {a : Nat} {Φ Wr : Type} {relOf : Φ → Option (Nat × Int × Bool)} {WrLab : WrLabel Φ Wr}

/-- **A labelled own edge keeps `DisciplineS`**, at the successor index:
each arm carries its operational witness (`GRunS.seqOwn`, or `OwnRel`'s
check or landing, which keep the writers). -/
theorem TempLabel.disc {W : List Nat} {φ φ' : Φ} {c p : Nat → Nat} {s s' : RunState}
    {t t' : TempPh Wr} {ev : List TempEv}
    (h : TempLabel A Ψ Q₀ Q tid hf a Φ Wr relOf WrLab W φ c p s s' φ' t t' ev)
    (hd : DisciplineS Q P hf W s) (hQ₀ : ∀ x, Q₀ x → Q x) (hM : ∀ x, Q x → ¬ Q₀ x → 0 < hf x) :
    DisciplineS Q P hf (s.g.callW W s'.g) s' := by
  have nost : ∀ {act : RelAct}, OwnRel A tid hf W act c p s s' →
      ∀ w ∈ s'.g.writers, w.dst ∈ s.g.writers.map (·.dst) := fun hr w hw => by
    rw [hr.writers_eq] at hw
    exact List.mem_map_of_mem hw
  cases h with
  | atomic _ _ _ hl => exact hd.ownStepS hl.seqOwn hQ₀ hM
  | own _ _ _ hs => exact hd.ownStepS hs hQ₀ hM
  | writer _ _ _ hs => exact hd.ownStepS hs hQ₀ hM
  | relCheck hr => exact (hr.check_disc hd).callW_of_noStart (nost hr)
  | relLand _ _ _ _ _ hr =>
    rcases hr with hr | hr
    · exact (hr.commit_disc hd).callW_of_noStart (nost hr)
    · exact (hr.final_disc hd).callW_of_noStart (nost hr)

end Disc

end LeanObjectModel
