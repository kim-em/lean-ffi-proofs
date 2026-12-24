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
`TempWord`'s depth bound. The run supplies it, with the history premise:
its invariant (`TempRunOn.Good`) holds at a closed start and every edge
keeps it (`TempRunOn.prefix`), at any `Q₀` and `P`, so the sign holds at
the end of every labelled run from a closed start at a closed log
(`TempRunOn.boundary_sign`).

Nothing here is trusted: theorems and two proof devices (`PrefixNonneg`,
`TempRunOn.Good`).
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

/-! ## The events of one labelled edge -/

section Events

variable {A : AddrProfile} {Ψ : RetPolicy} {Q₀ Q : Nat → Prop} {tid : Nat} {hf : Nat → Nat}
  {a : Nat} {Φ Wr : Type} {relOf : Φ → Option (Nat × Int × Bool)} {WrLab : WrLabel Φ Wr}
  {W : List Nat} {φ φ' : Φ} {c p : Nat → Nat} {s s' : RunState} {t t' : TempPh Wr}
  {ev : List TempEv}

/-- **A labelled own edge's events are all retains or all drops**: each
arm logs at most one event, a whole stored drop's drops, or the writer
family's retains. -/
theorem TempLabel.kinds
    (h : TempLabel A Ψ Q₀ Q tid hf a Φ Wr relOf WrLab W φ c p s s' φ' t t' ev) :
    (∀ e ∈ ev, e.kind = true) ∨ ∀ e ∈ ev, e.kind = false := by
  cases h with
  | atomic _ _ _ hat =>
    cases hat with
    | incImm => exact .inl (by simp [TempEv.ofInc_kind])
    | incCheck => exact .inl (by simp)
    | incLand => exact .inl (by simp [TempEv.kind])
    | incStale => exact .inl (by simp [TempEv.kind])
    | dec => exact .inr (by simp [TempEv.kind])
    | store => exact .inl (by simp)
    | retire => exact .inl (by simp)
    | dropStored => exact .inr fun e he => by obtain ⟨_, -, rfl⟩ := List.mem_map.mp he; rfl
  | own => exact .inl (by simp)
  | writer _ _ _ _ _ _ _ hk => exact .inl hk
  | @relCheck _ _ _ _ _ _ _ _ b rcT tag hr _ _ _ _ _ _ _ htag hntag =>
    cases tag with
    | true => obtain ⟨-, -, rfl⟩ := htag rfl; exact .inr (by simp [TempEv.kind])
    | false => obtain ⟨-, -, rfl⟩ := hntag rfl; exact .inl (by simp)
  | relLand => exact .inl (by simp)

/-- **No labelled own edge drops after a skip of its own**: its events are
retains, which drop nothing, or drops, which skip no increment. -/
theorem TempLabel.dropsSkip_ev
    (h : TempLabel A Ψ Q₀ Q tid hf a Φ Wr relOf WrLab W φ c p s s' φ' t t' ev) :
    DropsSkip a ev := by
  rcases h.kinds with hk | hk
  · intro l₁ l₂ e _ rc hrc
    have := hk _ (by rw [e]; exact List.mem_append_right l₁ hrc)
    simp [TempEv.kind] at this
  · refine DropsSkip.of_noInc fun hm => ?_
    unfold tempEvSkips at hm
    obtain ⟨x, hx, hm⟩ := List.mem_flatMap.mp hm
    cases x with
    | inc b => have := hk _ hx; simp [TempEv.kind] at this
    | noop => have := hk _ hx; simp [TempEv.kind] at this
    | dec rc => exact skippedInc_not_mem_dec a rc hm

end Events

/-- **Prefix nonnegativity across a monotone block**: a block of retains
only or drops only keeps every prefix nonnegative when its end is. -/
theorem PrefixNonneg.append_mono {l ev : List Bool} (h : PrefixNonneg l)
    (hk : (∀ b ∈ ev, b = true) ∨ ∀ b ∈ ev, b = false) (h0 : 0 ≤ tempExcess (l ++ ev)) :
    PrefixNonneg (l ++ ev) := fun k => by
  by_cases hkl : k ≤ l.length
  · rw [List.take_append_of_le_length hkl]; exact h k
  · rw [List.take_append, List.take_of_length_le (by omega), tempExcess_append]
    rw [tempExcess_append] at h0
    have hl := h.excess_nonneg
    have hsub := List.take_sublist (k - l.length) ev
    have ct := hsub.count_le true
    have cf := hsub.count_le false
    rcases hk with hk | hk
    · have e : (ev.take (k - l.length)).count false = 0 :=
        List.count_eq_zero.mpr fun hm => by cases hk _ (hsub.subset hm)
      simp only [tempExcess, e] at h0 hl ⊢; omega
    · have e : (ev.take (k - l.length)).count true = 0 :=
        List.count_eq_zero.mpr fun hm => by cases hk _ (hsub.subset hm)
      have e' : ev.count true = 0 := List.count_eq_zero.mpr fun hm => by cases hk _ hm
      simp only [tempExcess, e, e'] at h0 hl ⊢; omega

/-! ## The labelled run's invariant -/

/-- **The labelled run's invariant at a cut** (not trusted: a proof
device): the discipline at the live index, the accounting valid, the
logged skips among the ledger's, the stock the log's excess, no prefix of
the log dropping more than it took, every drop after a logged skipped
increment recording its skip, and, after one, `a` multi-threaded. -/
structure TempRunOn.Good (Q P : Nat → Prop) (hf : Nat → Nat) (a : Nat) {Wr : Type}
    (inv : WrInv Wr) (W : List Nat) (s : RunState) (t : TempPh Wr) (log : List TempEv) :
    Prop where
  disc : DisciplineS Q P hf W s
  stateOK : inv.StateOK a W s t
  skips : ∀ y, y = .skippedInc a ∨ y = .skippedDrop a →
    (tempEvSkips a log).count y ≤ s.g.L.count y
  stock : (inv.stock a W s t : Int) = tempExcess (log.map TempEv.kind)
  prefixNonneg : PrefixNonneg (log.map TempEv.kind)
  dropsSkip : DropsSkip a log
  mtBand : InFlight.skippedInc a ∈ tempEvSkips a log → s.g.MtBand a

/-- **The invariant at a closed start**: no writer of the call's, no open
temporary, no holder, an empty log. -/
theorem TempRunOn.Good.start {Q P : Nat → Prop} {hf : Nat → Nat} {a : Nat} {Wr : Type}
    {inv : WrInv Wr} {s : RunState} {wr₀ : Wr} (hd : DisciplineS Q P hf [] s)
    (hI : inv.I a [] s wr₀) :
    TempRunOn.Good Q P hf a inv [] s ⟨0, [], false, wr₀⟩ [] := by
  have hf₀ : inv.funded wr₀ = [] := List.eq_nil_iff_forall_not_mem.mpr fun k hk => by
    obtain ⟨w, hw, -⟩ := hI.2.2.2 k hk
    simp [liveWriters] at hw
  refine ⟨hd, ⟨hI, Nat.zero_le _, List.nodup_nil, nofun⟩, fun y _ => by simp [tempEvSkips],
    ?_, fun k => by simp [tempExcess], DropsSkip.nil a, fun hm => by simp [tempEvSkips] at hm⟩
  have hw₀ : liveWriters [] s.g = [] := List.filter_eq_nil_iff.mpr fun _ _ => by simp
  simp [WrInv.stock, WrInv.mass, hw₀, hf₀, edgesFrom_nil, tempExcess]

/-! ## The invariant along the run, and the sign -/

section Run

variable {A : AddrProfile} {Ψ : RetPolicy} {Q₀ Q P : Nat → Prop} {tid : Nat} {hf : Nat → Nat}
  {a : Nat} {Φ Wr : Type}
  {OwnE EnvE : List Nat → Φ → (Nat → Nat) → (Nat → Nat) → RunState → RunState → Φ → Prop}
  {relOf : Φ → Option (Nat × Int × Bool)} {WrLab : WrLabel Φ Wr} {inv : WrInv Wr}

/-- **The labelled run keeps its invariant** (not trusted: a theorem), at
any `Q₀` and `P` (the lent objects `Q \ Q₀` lent at a caller's held
reference, `hM`), for a tracked argument that is not lent (`Q₀ a`), the
writer family meeting its obligations (`hOK`): from the invariant at a
cut to the invariant at the run's end, at the index it reaches
(`GRunS.endW`). A labelled own edge keeps the discipline
(`TempLabel.disc`), the accounting (`TempLabel.stateOK`), the skips
(`TempLabel.skipsOK`), the history (`TempLabel.dropsSkip`, within the
edge `TempLabel.dropsSkip_ev`; `TempLabel.mtBand`, `mtBand_skip`) and the
prefixes' sign (its events retains only or drops only,
`TempLabel.kinds`, its end the stock); another thread's keeps all of
them, the log as it was (`DisciplineS.otherStepT`, `OtherStepT.stateOK`,
`count_le_S`, `mtBand_S`). -/
theorem TempRunOn.prefix {wr₀ : Wr}
    (hOK : WrLabOK A Ψ Q₀ Q P tid hf a Φ Wr relOf WrLab inv wr₀)
    (hQ₀ : ∀ x, Q₀ x → Q x) (hM : ∀ x, Q x → ¬ Q₀ x → 0 < hf x) (ha : Q₀ a)
    {W : List Nat} {x xₑ : Φ × TempPh Wr × List TempEv} {s : RunState} {tr : List RunStep}
    (h : TempRunOn A Ψ Q₀ Q P tid hf a Φ OwnE EnvE relOf Wr WrLab W x s tr xₑ) :
    TempRunOn.Good Q P hf a inv W s x.2.1 x.2.2 →
    TempRunOn.Good Q P hf a inv (GRunS.endW W s tr) (RunStep.last s tr) xₑ.2.1 xₑ.2.2 := by
  induction h with
  | done => exact id
  | @own W x x₁ xₑ c p s s₁ tr step seqCheck seqWriter seqSlot _ ih =>
    intro hG
    refine ih ?_
    obtain ⟨-, ev, hl, hlog⟩ := step
    have og : OwnGuards tid W s s₁ := ⟨seqCheck, seqWriter, seqSlot⟩
    have hd' := hl.disc hG.disc hQ₀ hM
    obtain ⟨hst', hstk⟩ := hl.stateOK hOK hG.disc hd' hG.stateOK og
    have hsk := hl.skipsOK hOK hG.disc hd' hG.stateOK og
    have hL : InFlight.skippedInc a ∈ tempEvSkips a x.2.2 → InFlight.skippedInc a ∈ s.g.L :=
      fun hm => List.count_pos_iff.mp
        (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr hm) (hG.skips _ (.inl rfl)))
    have hstock : (inv.stock a (s.g.callW W s₁.g) s₁ x₁.2.1 : Int) =
        tempExcess (x₁.2.2.map TempEv.kind) := by
      rw [hstk, hlog, List.map_append, tempExcess_append, hG.stock]
    refine ⟨hd', hst', fun y hy => ?_, hstock, ?_, ?_, fun hm => ?_⟩
    · rw [hlog, tempEvSkips_append, List.count_append]
      have := hG.skips y hy; have := hsk y hy; omega
    · rw [hlog, List.map_append]
      refine hG.prefixNonneg.append_mono ?_ ?_
      · rcases hl.kinds with hk | hk
        · exact .inl fun b hb => by
            obtain ⟨e, he, rfl⟩ := List.mem_map.mp hb; exact hk e he
        · exact .inr fun b hb => by
            obtain ⟨e, he, rfl⟩ := List.mem_map.mp hb; exact hk e he
      · rw [← List.map_append, ← hlog, ← hstock]; exact Int.natCast_nonneg _
    · rw [hlog]
      exact hG.dropsSkip.append hl.dropsSkip_ev fun hm =>
        hl.dropsSkip hG.disc (hL hm) (hG.mtBand hm)
    · rw [hlog, tempEvSkips_append, List.mem_append] at hm
      rcases hm with hm | hm
      · exact hl.mtBand hG.disc hQ₀ hM ha (hG.mtBand hm)
      · exact hl.mtBand_skip hOK hG.disc hd' hG.stateOK og ha hm
  | @env W x x₁ xₑ c p s s₁ tr step frame _ ih =>
    intro hG
    refine ih ?_
    obtain ⟨-, ht, hlog, -, -⟩ := frame
    obtain ⟨hst', hstk⟩ := step.stateOK hOK hG.disc hG.stateOK
    rw [ht, hlog]
    refine ⟨hG.disc.otherStepT step, hst', fun y hy => ?_, by rw [hstk]; exact hG.stock,
      hG.prefixNonneg, hG.dropsSkip, fun hm => step.mtBand_S hG.disc (hQ₀ a ha) (hG.mtBand hm)⟩
    obtain ⟨hsrc, he, hi⟩ := skip_src hy
    exact Nat.le_trans (hG.skips y hy) (step.count_le_S hG.disc hsrc he hi)

/-- **At the end of a labelled run from a closed start, at a closed log,
the residue is the logged temporaries' leaked increments** (not trusted:
a theorem; `TempRunS.boundary_sign` for the labelled run). From a state
of the discipline with closed temporary accounting (no writer of the
call's, `W = []`; no open temporary; no holder; an empty log), at any
`Q₀` and `P` for a tracked argument that is not lent (`Q₀ a`), the writer
family meeting its obligations: at the run's end, if the log's excess is
zero, the history premise holds, the skipped increments are at most the
skipped drops, and the ledger is the rest, the call's live writers'
outstanding slot corrections `E` and the skips `T`, the invariant
holding with `T` exactly when it holds with the residue `R`, `d - i`
skipped drops. No premise on the history or on the log's prefixes: the
run supplies both (`TempRunOn.prefix`: prefix nonnegativity, not
`TempWord`'s depth bound, which the sign does not need).

The log is the witness's: the theorem is about the temporaries the
labels log. Which of the call's retains and drops of `a` are
temporaries is the labelling's choice (an `own` edge may produce a
reference to `a` unlogged, and a split release of such a reference is
untagged); that the labels agree with the temporaries a given program
takes is the embedding's to show. The start's operational phase is not
restricted: a run may start inside a release window, whose landing logs
nothing, the release's drop not being one of the run's temporaries.

Read the sign off `R`, not off `E ++ R`: `ledgerAt E a` is minus the
number of the call's outstanding slots to `a`, so at a cut in the middle
of a copy, with an empty log, `ledgerAt (E ++ R) a` can be `-1` while `R`
is empty. The statement is about `R`. -/
theorem TempRunOn.boundary_sign {wr₀ : Wr}
    (hOK : WrLabOK A Ψ Q₀ Q P tid hf a Φ Wr relOf WrLab inv wr₀)
    (hQ₀ : ∀ x, Q₀ x → Q x) (hM : ∀ x, Q x → ¬ Q₀ x → 0 < hf x) (ha : Q₀ a)
    {φ₀ : Φ} {xₑ : Φ × TempPh Wr × List TempEv} {s₀ : RunState} {tr : List RunStep}
    (h : TempRunOn A Ψ Q₀ Q P tid hf a Φ OwnE EnvE relOf Wr WrLab [] (φ₀, ⟨0, [], false, wr₀⟩, [])
      s₀ tr xₑ)
    (hd : DisciplineS Q P hf [] s₀)
    (h0 : tempExcess (xₑ.2.2.map TempEv.kind) = 0) :
    let s := RunStep.last s₀ tr
    let log := xₑ.2.2
    let T := tempEvSkips a log
    let i := T.count (.skippedInc a)
    let d := T.count (.skippedDrop a)
    let E := callWriterEntries (GRunS.endW [] s₀ tr) s.g
    let R := List.replicate (d - i) (InFlight.skippedDrop a)
    SkipsOrdered a (log.map TempEv.toLog) ∧ i ≤ d ∧
    ∃ Lrest, s.g.L.Perm (Lrest ++ E ++ T) ∧
      (s.g.Inv ↔ GlobalInv s.g.V s.g.held (Lrest ++ E ++ R) s.g.D) ∧
      ledgerAt R a = (d : Int) - i := by
  intro s log T i d E R
  have hG := h.prefix hOK hQ₀ hM ha (TempRunOn.Good.start hd (hOK.init hd))
  have hSO := SkipsOrdered.of_dropsSkip hG.dropsSkip
  have hle : i ≤ d := by
    have := tempLogSkips_sign' a (log := log.map TempEv.toLog)
      (by rw [toLog_fst]; exact hG.prefixNonneg) (by rw [toLog_fst]; exact h0) hSO
    rwa [tempLogSkips_toLog] at this
  refine ⟨hSO, hle, ?_⟩
  have hQa := hQ₀ a ha
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp (hG.disc.present a hQa)
  have hmine : s.mine a ≤ s.g.held a := by
    have := hG.disc.markHeld_le a
    show (RunStep.last s₀ tr).mine a ≤ (RunStep.last s₀ tr).g.held a; omega
  exact TempRunOn.boundary_of (GRunS.endW [] s₀ tr) hG.disc.pendingEdge hG.skips ho
    (hG.disc.notDeleting a hQa) hmine hle

end Run

end LeanObjectModel
