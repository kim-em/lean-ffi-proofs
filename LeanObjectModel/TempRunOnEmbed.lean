/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.TempRunOnSign

/-!
# `TempRunS` as a labelled temporary run (OPSPLIT 3, OP3-5-TEMP)

`TempRunS`'s labelled runs, sequenced (`GRunS.Seq`) from no writer of the
call's at a state of the discipline (`Q₀ = Q`, `P = ⊥`), are scalar
`TempRunOn` runs (`TempRunS.toScalarRun`): the phase `Unit`, the own edge
`GRunS.seqOwn`, no condition on the other threads' edges, the writer
family `ScalarFillLab`. Each of `TempRunS`'s own arms is no writer edge
(the index stays empty, `TempRunS.ownSeq`), an `atomic` edge or, for its
`own` arm, an `own` one; its other threads' steps are `TempEnvE` edges.

Nothing here is trusted.
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile} {Ψ : RetPolicy} {Q : Nat → Prop} {tid : Nat} {hf : Nat → Nat} {a : Nat}

/-- An own step attributing the call no writer, from no writer of the
call's, is no writer edge: the successor index is empty
(`OwnStepS.nil_noStart`). -/
theorem OwnStepS.nil_notWriterEdge {Q₀ : Nat → Prop} {c p : Nat → Nat} {s s' : RunState}
    (hs : OwnStepS A Ψ Q₀ Q tid (fun _ => False) hf c p s s') (hinv : s.g.Inv) :
    ¬ WriterEdge tid [] s s' := by
  have hcw : s.g.callW [] s'.g = [] := GState.callW_nil (hs.nil_noStart hinv)
  have hl : ∀ g : GState, liveWriters [] g = [] := fun g => by simp [liveWriters]
  rintro (h | ⟨h, -⟩)
  · rw [hcw, hl, hl] at h; exact h rfl
  · exact h (hl _)

/-- The scalar run of a one-step trace of the call's own step at the
empty index, from its label. -/
theorem TempRunOn.scalar_own {c p : Nat → Nat} {s s' : RunState} {t t' : TempPh Unit}
    {log ev log' : List TempEv} (hlog : log' = log ++ ev)
    (h₂ : GRunS.Seq A Ψ Q Q (fun _ => False) tid hf [] s [⟨true, c, p, s'⟩])
    (lab : GRunS.seqOwn A Ψ Q Q tid hf [] () c p s s' () →
      TempLabel A Ψ Q Q tid hf a Unit Unit relOfUnit (ScalarFillLab A) [] () c p s s' () t t' ev) :
    TempRunOn A Ψ Q Q (fun _ => False) tid hf a Unit (GRunS.seqOwn A Ψ Q Q tid hf) GRunS.envAny
      relOfUnit Unit (ScalarFillLab A) [] ((), t, log) s [⟨true, c, p, s'⟩] ((), t', log') := by
  cases h₂ with
  | own step h1 h2 h3 rest =>
    cases rest
    exact .own ⟨step, ev, lab step, hlog⟩ h1 h2 h3 (.done _ _ _)

/-- The scalar run of a one-step trace of another thread's step, the
accounting and the log kept. -/
theorem TempRunOn.scalar_env {W : List Nat} {c p : Nat → Nat} {s s' : RunState} {t : TempPh Unit}
    {log : List TempEv} (h₂ : GRunS.Seq A Ψ Q Q (fun _ => False) tid hf W s [⟨false, c, p, s'⟩]) :
    TempRunOn A Ψ Q Q (fun _ => False) tid hf a Unit (GRunS.seqOwn A Ψ Q Q tid hf) GRunS.envAny
      relOfUnit Unit (ScalarFillLab A) W ((), t, log) s [⟨false, c, p, s'⟩] ((), t, log) := by
  cases h₂ with
  | env step rest =>
    cases rest
    exact .env step ⟨trivial, rfl, rfl, rfl, fun h => absurd rfl h⟩ (.done _ _ _)

/-- **`TempRunS`'s runs are scalar labelled runs**, with the sequencing
witness from no writer of the call's: the index empty at every cut, the
discipline kept (`TempRunS.ownSeqS`, `TempRunS.envSeqS`, over `DisciplineS`: the
call's gets included), each own arm an
`atomic` or `own` edge at no writer edge
(`OwnStepS.nil_notWriterEdge`), the other threads' steps `TempEnvE`
edges. An `own` step's open temporaries are among the call's references
(`TempRunS.mine_le`, from the incoming ones, `hn₀`). -/
theorem TempRunS.toScalarRun_auxS {s₀ : RunState} {S₀ : List Nat} {n₀ : Nat} {k₀ : Bool}
    {tr : List RunStep} {log : List TempEv} {S : List Nat} {n : Nat} {k : Bool} {s : RunState}
    (h : TempRunS A Ψ Q Q (fun _ => False) tid hf a s₀ S₀ n₀ k₀ tr log S n k s)
    (hd : DisciplineS Q (fun _ => False) hf [] s₀) (hS₀ : S₀.Nodup ∧ ∀ q ∈ S₀, Holder s₀ q ∧ q ≠ a)
    (hn₀ : n₀ ≤ s₀.mine a) :
    GRunS.Seq A Ψ Q Q (fun _ => False) tid hf [] s₀ tr →
    GRunS.endW [] s₀ tr = [] ∧ DisciplineS Q (fun _ => False) hf [] s ∧
      TempRunOn A Ψ Q Q (fun _ => False) tid hf a Unit (GRunS.seqOwn A Ψ Q Q tid hf) GRunS.envAny
        relOfUnit Unit (ScalarFillLab A) [] ((), ⟨n₀, S₀, k₀, ()⟩, []) s₀ tr ((), ⟨n, S, k, ()⟩, log) := by
  have glue : ∀ {tr : List RunStep} {st : RunStep} {x xₘ xₑ}, GRunS.endW [] s₀ tr = [] →
      TempRunOn A Ψ Q Q (fun _ => False) tid hf a Unit (GRunS.seqOwn A Ψ Q Q tid hf) GRunS.envAny
        relOfUnit Unit (ScalarFillLab A) [] x s₀ tr xₘ →
      TempRunOn A Ψ Q Q (fun _ => False) tid hf a Unit (GRunS.seqOwn A Ψ Q Q tid hf) GRunS.envAny
        relOfUnit Unit (ScalarFillLab A) [] xₘ (RunStep.last s₀ tr) [st] xₑ →
      TempRunOn A Ψ Q Q (fun _ => False) tid hf a Unit (GRunS.seqOwn A Ψ Q Q tid hf) GRunS.envAny
        relOfUnit Unit (ScalarFillLab A) [] x s₀ (tr ++ [st]) xₑ := fun hW h₁ h₂ =>
    GRunS.SeqOn.append_iff.mpr ⟨_, h₁, by rw [hW]; exact h₂⟩
  induction h with
  | done => intro _; exact ⟨rfl, hd, .done _ _ _⟩
  | @incImm tr log S n s s' c p o hr hs hx hc hp ho ih =>
    intro hseq
    have hseq₁ := (GRunS.Seq.append_iff.mp hseq).1
    obtain ⟨hW, hd', hR⟩ := ih hseq₁
    obtain ⟨hd'', hW'⟩ := TempRunS.ownSeqS hseq hr.last_eq hW hs hd'
    have h₂ := (GRunS.Seq.append_iff.mp hseq).2
    rw [hW, hr.last_eq] at h₂
    refine ⟨hW', hd'', glue hW hR ?_⟩
    rw [hr.last_eq]
    exact TempRunOn.scalar_own rfl h₂ fun so => .atomic rfl rfl (hs.nil_notWriterEdge hd'.inv)
      (.incImm so hx hc hp ho)
  | @incCheck tr log S n s s' c p hr hs hx hrec ih =>
    intro hseq
    have hseq₁ := (GRunS.Seq.append_iff.mp hseq).1
    obtain ⟨hW, hd', hR⟩ := ih hseq₁
    obtain ⟨hd'', hW'⟩ := TempRunS.ownSeqS hseq hr.last_eq hW hs hd'
    have h₂ := (GRunS.Seq.append_iff.mp hseq).2
    rw [hW, hr.last_eq] at h₂
    refine ⟨hW', hd'', glue hW hR ?_⟩
    rw [hr.last_eq]
    exact TempRunOn.scalar_own (List.append_nil _).symm h₂ fun so => .atomic rfl rfl (hs.nil_notWriterEdge hd'.inv)
      (.incCheck so hx hrec)
  | @incLand tr log S n s s' c p hr hs hl hc hp ih =>
    intro hseq
    have hseq₁ := (GRunS.Seq.append_iff.mp hseq).1
    obtain ⟨hW, hd', hR⟩ := ih hseq₁
    obtain ⟨hd'', hW'⟩ := TempRunS.ownSeqS hseq hr.last_eq hW hs hd'
    have h₂ := (GRunS.Seq.append_iff.mp hseq).2
    rw [hW, hr.last_eq] at h₂
    refine ⟨hW', hd'', glue hW hR ?_⟩
    rw [hr.last_eq]
    exact TempRunOn.scalar_own rfl h₂ fun so => .atomic rfl rfl (hs.nil_notWriterEdge hd'.inv)
      (.incLand so hl hc hp)
  | @incStale tr log S n s s' c p hr hs hl hc hp ih =>
    intro hseq
    have hseq₁ := (GRunS.Seq.append_iff.mp hseq).1
    obtain ⟨hW, hd', hR⟩ := ih hseq₁
    obtain ⟨hd'', hW'⟩ := TempRunS.ownSeqS hseq hr.last_eq hW hs hd'
    have h₂ := (GRunS.Seq.append_iff.mp hseq).2
    rw [hW, hr.last_eq] at h₂
    refine ⟨hW', hd'', glue hW hR ?_⟩
    rw [hr.last_eq]
    exact TempRunOn.scalar_own rfl h₂ fun so => .atomic rfl rfl (hs.nil_notWriterEdge hd'.inv)
      (.incStale so hl hc hp)
  | @dec tr log S n s s' c p o hr hs hc hp ho hH hL ih =>
    intro hseq
    have hseq₁ := (GRunS.Seq.append_iff.mp hseq).1
    obtain ⟨hW, hd', hR⟩ := ih hseq₁
    obtain ⟨hd'', hW'⟩ := TempRunS.ownSeqS hseq hr.last_eq hW hs hd'
    have h₂ := (GRunS.Seq.append_iff.mp hseq).2
    rw [hW, hr.last_eq] at h₂
    refine ⟨hW', hd'', glue hW hR ?_⟩
    rw [hr.last_eq]
    exact TempRunOn.scalar_own rfl h₂ fun so => .atomic rfl rfl (hs.nil_notWriterEdge hd'.inv)
      (.dec so hc hp ho hH hL)
  | @own tr log S n s s' c p hr hs hca hfr ih =>
    intro hseq
    have hseq₁ := (GRunS.Seq.append_iff.mp hseq).1
    obtain ⟨hW, hd', hR⟩ := ih hseq₁
    obtain ⟨hd'', hW'⟩ := TempRunS.ownSeqS hseq hr.last_eq hW hs hd'
    have h₂ := (GRunS.Seq.append_iff.mp hseq).2
    rw [hW, hr.last_eq] at h₂
    refine ⟨hW', hd'', glue hW hR ?_⟩
    rw [hr.last_eq]
    have hm := (hr.mine_le fun q hq => (hS₀.2 q hq).2).1
    exact TempRunOn.scalar_own (List.append_nil _).symm h₂ fun so =>
      .own rfl rfl (hs.nil_notWriterEdge hd'.inv) so (by dsimp only; omega) rfl hfr
  | @env tr log S n k s s' c p hr _ ih =>
    intro hseq
    have hseq₁ := (GRunS.Seq.append_iff.mp hseq).1
    obtain ⟨hW, hd', hR⟩ := ih hseq₁
    obtain ⟨hd'', hW', -⟩ := TempRunS.envSeqS hseq hr.last_eq hW hd'
    have h₂ := (GRunS.Seq.append_iff.mp hseq).2
    rw [hW, hr.last_eq] at h₂
    refine ⟨hW', hd'', glue hW hR ?_⟩
    rw [hr.last_eq]
    exact TempRunOn.scalar_env h₂
  | @store tr log S n k q s s' c p o' hr hs hal hqa hq0 hq1 hk hk0 hfr ih =>
    intro hseq
    have hseq₁ := (GRunS.Seq.append_iff.mp hseq).1
    obtain ⟨hW, hd', hR⟩ := ih hseq₁
    obtain ⟨hd'', hW'⟩ := TempRunS.ownSeqS hseq hr.last_eq hW hs hd'
    have h₂ := (GRunS.Seq.append_iff.mp hseq).2
    rw [hW, hr.last_eq] at h₂
    refine ⟨hW', hd'', glue hW hR ?_⟩
    rw [hr.last_eq]
    exact TempRunOn.scalar_own (List.append_nil _).symm h₂ fun so => .atomic rfl rfl (hs.nil_notWriterEdge hd'.inv)
      (.store so hal hqa hq0 hq1 hk hk0 hfr)
  | @retire tr log S n q s s' c p o hr hs hqS hc ho hq0 hp hfr ih =>
    intro hseq
    have hseq₁ := (GRunS.Seq.append_iff.mp hseq).1
    obtain ⟨hW, hd', hR⟩ := ih hseq₁
    obtain ⟨hd'', hW'⟩ := TempRunS.ownSeqS hseq hr.last_eq hW hs hd'
    have h₂ := (GRunS.Seq.append_iff.mp hseq).2
    rw [hW, hr.last_eq] at h₂
    refine ⟨hW', hd'', glue hW hR ?_⟩
    rw [hr.last_eq]
    exact TempRunOn.scalar_own (List.append_nil _).symm h₂ fun so => .atomic rfl rfl (hs.nil_notWriterEdge hd'.inv)
      (.retire so hqS hc ho hq0 hp hfr)
  | @dropStored tr log S n q s s' c p o oa hr hs hqS hc hp ho hq0 hpos hfr hoa hoa' hL ih =>
    intro hseq
    have hseq₁ := (GRunS.Seq.append_iff.mp hseq).1
    obtain ⟨hW, hd', hR⟩ := ih hseq₁
    obtain ⟨hd'', hW'⟩ := TempRunS.ownSeqS hseq hr.last_eq hW hs hd'
    have h₂ := (GRunS.Seq.append_iff.mp hseq).2
    rw [hW, hr.last_eq] at h₂
    refine ⟨hW', hd'', glue hW hR ?_⟩
    rw [hr.last_eq]
    exact TempRunOn.scalar_own rfl h₂ fun so => .atomic rfl rfl (hs.nil_notWriterEdge hd'.inv)
      (.dropStored so hqS hc hp ho hq0 hpos hfr hoa hoa' hL)

/-- **`TempRunS.toScalarRun`**: a `TempRunS` run, with its sequencing
witness from no writer of the call's (`GRunS.Seq` at the empty index), at
a state of the discipline whose incoming holders are distinct holders
other than `a` (`hS₀`, `TempRunS.invW`'s) and whose incoming open
temporaries are among the call's references (`hn₀`), is a scalar
`TempRunOn` run from the empty index, its accounting `TempRunS`'s (the
open temporaries, the holders, the open retain's test), the log
`TempRunS`'s. -/
theorem TempRunS.toScalarRun {s₀ : RunState} {S₀ : List Nat} {n₀ : Nat} {k₀ : Bool}
    {tr : List RunStep} {log : List TempEv} {S : List Nat} {n : Nat} {k : Bool} {s : RunState}
    (h : TempRunS A Ψ Q Q (fun _ => False) tid hf a s₀ S₀ n₀ k₀ tr log S n k s)
    (hseq : GRunS.Seq A Ψ Q Q (fun _ => False) tid hf [] s₀ tr)
    (hd : DisciplineS Q (fun _ => False) hf [] s₀) (hS₀ : S₀.Nodup ∧ ∀ q ∈ S₀, Holder s₀ q ∧ q ≠ a)
    (hn₀ : n₀ ≤ s₀.mine a) :
    TempRunOn A Ψ Q Q (fun _ => False) tid hf a Unit (GRunS.seqOwn A Ψ Q Q tid hf) GRunS.envAny
      relOfUnit Unit (ScalarFillLab A) [] ((), ⟨n₀, S₀, k₀, ()⟩, []) s₀ tr ((), ⟨n, S, k, ()⟩, log) :=
  (h.toScalarRun_auxS hd hS₀ hn₀ hseq).2.2

/-! ## The scalar fill as a segment -/

section ScalarSegment

variable {Q₀ P : Nat → Prop}

/-- **A scalar fill's step is a writer edge of the call's**: its start
pushes the record of a writer newly the call's, a store replaces it by
the advanced one, its finish erases it (`WriterEdge.of_count`). -/
theorem ScalarFillLab.writerEdge {W : List Nat} {c p : Nat → Nat} {s s' : RunState}
    {t t' : TempPh Unit} {ev : List TempEv} {φ φ' : Unit}
    (h : ScalarFillLab A a W φ c p s s' φ' t t' ev) : WriterEdge tid W s s' := by
  obtain ⟨-, -, -, w, v, -, -, -, -, -, hf⟩ := h
  rcases hf with ⟨-, hW, hp⟩ | ⟨hm, hW, -, hp⟩ | ⟨hm, hW, -, hp⟩
  · exact WriterEdge.of_count (.inr hW) (by rw [hp, List.count_cons_self]; omega)
  · refine WriterEdge.of_count (.inl hW) fun e => ?_
    have hne : PendingOp.writer (w.stored v) ≠ .writer w := fun h =>
      EdgeWriter.stored_ne w v (PendingOp.writer.inj h)
    rw [hp, count_mapIte_self _ hne] at e
    have := List.count_pos_iff.mpr hm; omega
  · refine WriterEdge.of_count (.inl hW) fun e => ?_
    rw [hp, List.count_erase_self] at e
    have := List.count_pos_iff.mpr hm; omega

/-- **Lifting a sequenced segment of scalar-fill edges with no open
temporary retain** (`t.inc = false`): a `GRunS.SeqOn` trace whose own
edges are each, independently, a step of the call's labelled by
`ScalarFillLab` at the accounting `t` (a start, store or finish of some
scalar fill, its destination neither `a` nor a holder of `t`), its other
threads' edges unrestricted, is a scalar `TempRunOn` segment at the same
index, every own edge a `writer` one (`ScalarFillLab.writerEdge`), the
accounting and the log kept. The premise asks nothing of the edges
together: it admits a suffix of a fill from a live cursor, several
fills, and the empty trace. A complete fill's witness supplies the shape
start, `k` stores, finish (start then finish at size 0), the other
threads' steps between them as the spine allows. -/
theorem TempRunOn.scalarFill {W : List Nat} {φ φₑ : Unit} {s : RunState} {tr : List RunStep}
    {t : TempPh Unit} {log : List TempEv} (ht : t.inc = false)
    (h : GRunS.SeqOn A Ψ Unit
      (fun W _ c p s s' _ => GRunS.seqOwn A Ψ Q₀ Q tid hf W () c p s s' () ∧
        ScalarFillLab A a W () c p s s' () t t [])
      GRunS.envAny Q P tid hf W φ s tr φₑ) :
    TempRunOn A Ψ Q₀ Q P tid hf a Unit (GRunS.seqOwn A Ψ Q₀ Q tid hf) GRunS.envAny
      relOfUnit Unit (ScalarFillLab A) W ((), t, log) s tr ((), t, log) := by
  induction h with
  | done => exact .done _ _ _
  | own step h1 h2 h3 _ ih =>
    obtain ⟨so, lab⟩ := step
    refine .own ⟨so, [], .writer rfl rfl lab.writerEdge so ht ht lab (fun _ h => by cases h),
      (List.append_nil _).symm⟩ h1 h2 h3 ih
  | env step _ _ ih =>
    exact .env step ⟨trivial, rfl, rfl, rfl, fun h => absurd rfl h⟩ ih

end ScalarSegment

/-! ## At any window of the call's

The statements of `TempRunS.bigTempLive`, `boundary`, `history` and
`boundary_sign` as before the get arm (GETWIN-2), at a start of the
discipline with the call's window open or closed. Such a start is a
state of `DisciplineS` at no writer of the call's, or has the call's
window open on a ref with no record in flight the call's loan funds
(`DisciplineP.cases_win`): there the call takes no own step (its window
guard asks for a get's, which finds a record the loan funds,
`TempRunS.idle_noOwn`), and another thread's step keeps the window, the
ref's records and the call's references (`OtherStepT.callWin`,
`callWinRec`, `mine_eq`), so `Discipline` is kept as at no window
(`TempRunS.envSeq`). The forms with no window of the call's open
at any cut: `TempRunS.bigTempLiveNoWin` and the others. -/

section AnyWin

variable {s₀ : RunState} {S₀ : List Nat} {n₀ : Nat} {k₀ : Bool}

/-- **Another thread's step keeps the call's window on a ref with no
record the call's loan funds** so: it keeps the token, every record on the
ref (`OtherStepT.callWinRec`, `GState.winRec_of_counts`) and the call's
references (`OtherStepT.mine_eq`). -/
theorem OtherStepT.idleRec {P : Nat → Prop} {t : Nat} {cw : Nat → Prop} {c p : Nat → Nat}
    {s s' : RunState} {x : Nat}
    (step : OtherStepT A Ψ Q P t cw hf c p s s') (hx : s.callWin = some x)
    (h0 : ∀ w b l, .refGet x w b l ∈ s.g.pend → ¬ s.CallLoan hf x l) :
    ∀ w b l, .refGet x w b l ∈ s'.g.pend → ¬ s'.CallLoan hf x l := fun w b l hm hl => by
  have hm₀ := (GState.winRec_of_counts (step.callWinRec x hx)).2 w b l hm
  exact h0 w b l hm₀ (hl.mono fun q => Nat.le_of_eq (by rw [step.mine_eq]))

/-- **The discipline at any window of the call's** (not trusted: a proof
device): `DisciplineS` at no writer of the call's, or `Discipline` with
the call's window open on a ref with no record in flight the call's loan
funds (`RunState.CallLoan`). -/
def AnyDisc (Q : Nat → Prop) (hf : Nat → Nat) (s : RunState) : Prop :=
  DisciplineS Q (fun _ => False) hf [] s ∨
    (Discipline Q hf s ∧ ∃ x, s.callWin = some x ∧
      ∀ w b l, .refGet x w b l ∈ s.g.pend → ¬ s.CallLoan hf x l)

/-- A state of the discipline is one of `AnyDisc`'s (`DisciplineP.cases_win`). -/
theorem AnyDisc.of_discipline {s : RunState} (hd : Discipline Q hf s) : AnyDisc Q hf s := by
  rcases DisciplineP.cases_win hd with h | ⟨x, hx, h0⟩
  · exact Or.inl h
  · exact Or.inr ⟨hd, x, hx, h0⟩

/-- What both of `AnyDisc`'s forms give: the protected objects allocated
and not being deleted, the call's and the caller's references among the
threads', the ledger's corrections well formed. -/
theorem AnyDisc.facts {s : RunState} (h : AnyDisc Q hf s) :
    (∀ a, Q a → (s.g.V.heap a).isSome) ∧ (∀ a, Q a → a ∉ s.g.D) ∧
      (∀ q, s.mine q + hf q ≤ s.g.held q) ∧ s.g.LedgerWF := by
  rcases h with hd | ⟨hd, -⟩
  · exact ⟨hd.present, hd.notDeleting,
      fun q => Nat.le_trans (Nat.le_add_right _ _) (hd.markHeld_le q), hd.ledgerWF⟩
  · exact ⟨hd.present, hd.notDeleting, hd.held_ge, hd.ledgerWF⟩

/-- **The call's own step attributing it no writer keeps a holder it does
not touch**, over `DisciplineS` (`OwnStepS.nil_keepHolder`'s cases). -/
theorem OwnStepS.nil_keepHolderS {c p : Nat → Nat} {s s' : RunState}
    (h : OwnStepS A Ψ Q Q tid (fun _ => False) hf c p s s')
    (hd : DisciplineS Q (fun _ => False) hf [] s) (hd' : DisciplineS Q (fun _ => False) hf [] s')
    {q : Nat} (hx : Holder s q) (hc : c q = 0) (hp : p q = 0)
    (hH : s'.g.V.heap q = s.g.V.heap q) : Holder s' q := by
  rcases h.nil_casesG with ⟨r, r', hm⟩ | ⟨b, hg, hmine, -, -, rfl, rfl⟩ | ⟨b, n, hl, rfl, rfl, hmine⟩ |
      ⟨b, n, hl, rfl, rfl, hmine⟩ | ⟨_, _, g⟩
  rotate_left 4
  · exact g.keepHolder hd.committed hx hp hH
  · exact hm.keepHolderB (hd.withRd r).toB (hd'.withRd r').toB hx hc hp hH
  · exact hx.frame (by rw [hg]) (fun y oy hy => ⟨oy, by rw [hg] at hy; exact hy, rfl⟩) (by rw [hg])
      (by rw [hmine]) (fun x _ => by rw [hg])
  · obtain ⟨hoth, hself, hheld, -, -, -, -, -, hL, -⟩ := hl.facts
    have hqb : q ≠ b := by
      rintro rfl
      obtain ⟨⟨⟨o, ho, hrc⟩, -⟩, -⟩ := hx
      have := (hself o ho).2.1
      omega
    refine hx.frame (hoth q hqb) (fun y oy hy => ?_) ?_ ?_ (fun x _ => by rw [hL])
    · obtain ⟨o, ho, he, -⟩ := hl.heap_back hy
      exact ⟨o, ho, he⟩
    · rw [hheld]; simp [hqb]
    · rw [hmine]; simp [hqb]
  · obtain ⟨hheap, hheld, -, -, -, -, -, hL, -⟩ := hl.facts
    simp only at hp
    refine hx.frame (by rw [hheap]) (fun y oy hy => ⟨oy, by rw [hheap] at hy; exact hy, rfl⟩)
      (by rw [hheld]; simp only; rw [hp, Nat.add_zero]) (by rw [hmine]; simp only; rw [hp, Nat.add_zero])
      (fun x hx' => ?_)
    have h0 : (List.replicate n (InFlight.skippedInc b)).count x = 0 := by
      rw [List.count_eq_zero]
      intro hm
      rw [List.eq_of_mem_replicate hm] at hx'
      by_cases hqb : q = b
      · subst hqb
        simp only [↓reduceIte] at hp
        subst hp
        simp at hm
      · rcases hx' with h1 | h1
        · exact hqb h1.symm
        · cases h1
    rw [hL, List.count_append, h0, Nat.add_zero]

/-- **The call's own step attributing it no writer: an object it
allocates whose one reference it holds is a holder of its**, over
`DisciplineS` (`OwnStepS.nil_newHolder`'s cases). -/
theorem OwnStepS.nil_newHolderS {c p : Nat → Nat} {s s' : RunState}
    (h : OwnStepS A Ψ Q Q tid (fun _ => False) hf c p s s')
    (hd : DisciplineS Q (fun _ => False) hf [] s) (hd' : DisciplineS Q (fun _ => False) hf [] s')
    {q : Nat} {o' : Obj} (hq0 : s.g.V.heap q = none)
    (hq1 : s'.g.V.heap q = some o') (hrc : o'.1.rc = 1) (hp : p q = 1) : Holder s' q := by
  rcases h.nil_casesG with ⟨r, r', hm⟩ | ⟨b, hg, -⟩ | ⟨b, n, hl, -⟩ | ⟨b, n, hl, -⟩ | ⟨_, _, g⟩
  rotate_left 4
  · rw [g.heap_none hq0] at hq1; cases hq1
  · exact hm.newHolderB (hd.withRd r).toB (hd'.withRd r').toB hq0 hq1 hrc hp
  · rw [hg] at hq1
    change s.g.V.heap q = some o' at hq1
    rw [hq0] at hq1; cases hq1
  · rw [(hl.none_iff' q).mpr hq0] at hq1; cases hq1
  · rw [hl.heap_eq, hq0] at hq1; cases hq1

/-- **The call's own step attributing it no writer and no get writes no
protected count it finds single-threaded** (`OwnStepS.nil_stQ`'s cases;
a get may, `OwnStepS.notW_stQ`). -/
theorem OwnStepS.nil_stQG {c p : Nat → Nat} {s s' : RunState}
    (h : OwnStepS A Ψ Q Q tid (fun _ => False) hf c p s s')
    (hng : ∀ x w, ¬ OwnGet A Q tid (fun _ => False) hf c p s s' x w) :
    ∀ x o, Q x → s.g.V.heap x = some o → 0 < o.1.rc → s'.g.V.heap x = s.g.V.heap x := by
  intro x o hx ho hpos
  rcases h.nil_casesG with ⟨r, r', hm⟩ | ⟨b, hg, -⟩ | ⟨b, n, hl, -⟩ | ⟨b, n, hl, -⟩ | ⟨_, _, g⟩
  · exact OwnStep.stQ hm x o hx ho hpos
  · rw [hg]
  · obtain ⟨hoth, hself, -⟩ := hl.facts
    by_cases e : x = b
    · subst e; have := (hself o ho).2.1; omega
    · exact hoth x e
  · rw [hl.heap_eq]
  · exact absurd g (hng _ _)

/-- The call's own step, from no writer of the call's, at a window open at
either end is its get (`OwnStepS.win`: its other arms run with the window
closed). -/
theorem TempRunS.ownWin {tr : List RunStep} {c p : Nat → Nat} {s s' : RunState}
    (hseq : GRunS.Seq A Ψ Q Q (fun _ => False) tid hf [] s₀ (tr ++ [⟨true, c, p, s'⟩]))
    (hl : RunStep.last s₀ tr = s) (hW : GRunS.endW [] s₀ tr = []) :
    s.callWin.isSome ∨ s'.callWin.isSome →
      ∃ x w, OwnGet A Q tid (fun d => d ∈ [] ∨ d ∈ s.g.callW [] s'.g) hf c p s s' x w := by
  obtain ⟨-, h₂⟩ := GRunS.Seq.append_iff.mp hseq
  rw [hW, hl] at h₂
  cases h₂ with
  | own step _ _ _ _ => exact step.win

/-- **At the call's window open on a ref with no record in flight the
call's loan funds, the call takes no own step**: a step of its at an open
window is a get (`TempRunS.ownWin`), which advances or closes a record on
the ref its loan funds (`OwnGet.phase`; its opening needs the window
closed). -/
theorem TempRunS.idle_noOwn {tr : List RunStep} {c p : Nat → Nat} {s s' : RunState}
    (hseq : GRunS.Seq A Ψ Q Q (fun _ => False) tid hf [] s₀ (tr ++ [⟨true, c, p, s'⟩]))
    (hl : RunStep.last s₀ tr = s) (hW : GRunS.endW [] s₀ tr = []) {x : Nat}
    (hx : s.callWin = some x)
    (h0 : ∀ w b l, .refGet x w b l ∈ s.g.pend → ¬ s.CallLoan hf x l) : False := by
  obtain ⟨x', w, g⟩ := TempRunS.ownWin hseq hl hW (.inl (by simp [hx]))
  rcases g.phase with ⟨e, -⟩ | ⟨e, -, -, _, _, _, hm, -, -, hcl⟩ | ⟨e, -, -, _, hm, -, hcl⟩
  · rw [hx] at e; cases e
  · rw [hx] at e; cases e
    exact h0 _ _ _ hm hcl
  · rw [hx] at e; cases e
    exact h0 _ _ _ hm hcl

/-- **The call's own step, from `AnyDisc`, from no writer of the
call's**: the start is a state of `DisciplineS` (`TempRunS.idle_noOwn`),
and so is the end (`TempRunS.ownSeqS`), still no writer of the call's. -/
theorem TempRunS.ownAny {tr : List RunStep} {c p : Nat → Nat} {s s' : RunState}
    (hseq : GRunS.Seq A Ψ Q Q (fun _ => False) tid hf [] s₀ (tr ++ [⟨true, c, p, s'⟩]))
    (hl : RunStep.last s₀ tr = s) (hW : GRunS.endW [] s₀ tr = [])
    (hs : OwnStepS A Ψ Q Q tid (fun _ => False) hf c p s s') (hD : AnyDisc Q hf s) :
    DisciplineS Q (fun _ => False) hf [] s ∧ DisciplineS Q (fun _ => False) hf [] s' ∧
      GRunS.endW [] s₀ (tr ++ [⟨true, c, p, s'⟩]) = [] := by
  rcases hD with hd | ⟨-, x, hx, h0⟩
  · exact ⟨hd, TempRunS.ownSeqS hseq hl hW hs hd⟩
  · exact (TempRunS.idle_noOwn hseq hl hW hx h0).elim

/-- **The call's own step, from `AnyDisc`, keeps a protected count
multi-threaded** (`OwnStepS.mtBand_S`). -/
theorem TempRunS.ownBand {tr : List RunStep} {c p : Nat → Nat} {s s' : RunState}
    (hseq : GRunS.Seq A Ψ Q Q (fun _ => False) tid hf [] s₀ (tr ++ [⟨true, c, p, s'⟩]))
    (hl : RunStep.last s₀ tr = s) (hW : GRunS.endW [] s₀ tr = [])
    (hs : OwnStepS A Ψ Q Q tid (fun _ => False) hf c p s s') (hD : AnyDisc Q hf s)
    {b : Nat} (hQ : Q b) (hb : s.g.MtBand b) : s'.g.MtBand b := by
  obtain ⟨hd, -, -⟩ := TempRunS.ownAny hseq hl hW hs hD
  exact hs.mtBand_S hd (fun _ h => h) (fun _ h h' => absurd h h') hQ hb

/-- **Another thread's step, from `AnyDisc`, from no writer of the
call's**: `AnyDisc` after it (`DisciplineS.otherStepT`; at the window
with no record the call's loan funds, `TempRunS.envSeq`, the window, the
ref's records and the call's references kept, `OtherStepT.callWin`,
`callWinRec`, `mine_eq`), still no writer of the call's,
the holders, the ledger's skips, the call's references and every
protected multi-threaded count kept (`OtherStepT.keepHolderS`,
`count_le_S`, `mtBand_S`; `OtherStepT.nil_frame`, `nil_mtBand`). -/
theorem TempRunS.envAny {tr : List RunStep} {c p : Nat → Nat} {s s' : RunState}
    (hseq : GRunS.Seq A Ψ Q Q (fun _ => False) tid hf [] s₀ (tr ++ [⟨false, c, p, s'⟩]))
    (hl : RunStep.last s₀ tr = s) (hW : GRunS.endW [] s₀ tr = []) (hD : AnyDisc Q hf s) :
    AnyDisc Q hf s' ∧ GRunS.endW [] s₀ (tr ++ [⟨false, c, p, s'⟩]) = [] ∧
      (∀ q, Holder s q → Holder s' q ∧ s'.g.V.heap q = s.g.V.heap q) ∧
      (∀ y : InFlight, y.src = none → (∀ r b, y ≠ .edgeInc r b) → (∀ b, y ≠ .incPending b) →
        s.g.L.count y ≤ s'.g.L.count y) ∧ s'.mine = s.mine ∧
      (∀ b, Q b → s.g.MtBand b → s'.g.MtBand b) := by
  have hW' : GRunS.endW [] s₀ (tr ++ [⟨false, c, p, s'⟩]) = [] := by
    rw [GRunS.endW_append, hW, hl]; exact GState.keepW_nil _
  obtain ⟨-, h₂⟩ := GRunS.Seq.append_iff.mp hseq
  rw [hW, hl] at h₂
  cases h₂ with
  | env step _ =>
    rcases hD with hd | ⟨hd, x, hx, h0⟩
    · have hd' := DisciplineS.otherStepT step hd
      rw [GState.keepW_nil] at hd'
      exact ⟨Or.inl hd', hW', fun q hq => step.keepHolderS hd hq,
        fun y hy he hi => step.count_le_S hd hy he hi, step.mine_eq,
        fun b hb hm => step.mtBand_S hd hb hm⟩
    · obtain ⟨hd', -, hk, hc, hm⟩ := TempRunS.envSeq hseq hl hW hd
      refine ⟨Or.inr ⟨hd', x, by rw [step.callWin]; exact hx, ?_⟩, hW', hk, hc, hm,
        fun b hb hbd => step.nil_mtBand hd hb hbd⟩
      exact OtherStepT.idleRec step hx h0

/-- **`TempRunS.invW` at any window of the call's** (from `Discipline`
alone): no writer of the call's at any cut, `AnyDisc` at the end, the
temporaries' skips entries of the ledger, the call's references, the
open temporaries and the holders as `TempRunS.invW`'s (the call's own
steps over `DisciplineS`, `TempRunS.ownAny`, `OwnStepS.count_le_S`,
`nil_keepHolderS`, `nil_newHolderS`; the other threads',
`TempRunS.envAny`). -/
theorem TempRunS.invAny {tr : List RunStep} {log : List TempEv} {S : List Nat} {n : Nat} {k : Bool}
    {s : RunState} (h : TempRunS A Ψ Q Q (fun _ => False) tid hf a s₀ S₀ n₀ k₀ tr log S n k s)
    (hd : Discipline Q hf s₀) (hS₀ : S₀.Nodup ∧ ∀ q ∈ S₀, Holder s₀ q ∧ q ≠ a) :
    GRunS.Seq A Ψ Q Q (fun _ => False) tid hf [] s₀ tr →
    GRunS.endW [] s₀ tr = [] ∧ AnyDisc Q hf s ∧
      (∀ y, (tempEvSkips a log).count y ≤ s.g.L.count y) ∧
      s₀.mine a + n ≤ s.mine a + n₀ ∧
      tempExcess (log.map TempEv.kind) + n₀ + edgesFrom s₀.g.V.heap S₀ a =
        n + edgesFrom s.g.V.heap S a ∧
      S.Nodup ∧ ∀ q ∈ S, Holder s q ∧ q ≠ a := by
  induction h with
  | done => intro _; exact ⟨rfl, .of_discipline hd, by simp [tempEvSkips], by omega, by simp [tempExcess], hS₀⟩
  | @incImm tr log S n s s' c p o hr hs hx hc hp ho ih =>
    intro hseq
    obtain ⟨hW, hD, hT, hm, hE, hN, hS⟩ := ih (GRunS.Seq.append_iff.mp hseq).1
    obtain ⟨hd', hd'', hW'⟩ := TempRunS.ownAny hseq hr.last_eq hW hs hD
    obtain ⟨hH, hL⟩ := hx.incOne hc hp ho
    have hkeep : ∀ q ∈ S, s'.g.V.heap q = s.g.V.heap q := fun q hq => by
      rw [hH]; simp [LeanHeap.setRc, (hS q hq).2]
    refine ⟨hW', Or.inl hd'', fun y => ?_, ?_, ?_, hN, fun q hq => ⟨?_, (hS q hq).2⟩⟩
    · rw [tempEvSkips_append, tempEvSkips_singleton, hL, List.count_append, List.count_append]
      have := hT y
      have := tempEvEntry_ofInc_count_le a o.1.rc y
      omega
    · rw [hs.nil_mine]; simp only [hc, hp, single_self]; omega
    · rw [edgesFrom_of_eq hkeep, List.map_append, tempExcess_append]
      simp [tempExcess, TempEv.ofInc_kind] at hE ⊢; omega
    · exact hs.nil_keepHolderS hd' hd'' (hS q hq).1 (hc q) (by rw [hp, single_ne (hS q hq).2]) (hkeep q hq)
  | @incCheck tr log S n s s' c p hr hs hx hrec ih =>
    intro hseq
    obtain ⟨hW, hD, hT, hm, hE, hN, hS⟩ := ih (GRunS.Seq.append_iff.mp hseq).1
    obtain ⟨hd', hd'', hW'⟩ := TempRunS.ownAny hseq hr.last_eq hW hs hD
    have hg := (hx.check_frame hrec).1
    obtain ⟨rfl, rfl⟩ := hx.check_cp hrec
    refine ⟨hW', Or.inl hd'', fun y => by rw [hg]; exact hT y, by rw [hs.nil_mine]; simpa using hm,
      by rw [edgesFrom_of_eq (H := s.g.V.heap) (H' := s'.g.V.heap) fun q _ => by rw [hg]]; exact hE, hN,
      fun q hq => ⟨hs.nil_keepHolderS hd' hd'' (hS q hq).1 rfl rfl (by rw [hg]), (hS q hq).2⟩⟩
  | @incLand tr log S n s s' c p hr hs hl hc hp ih =>
    intro hseq
    obtain ⟨hW, hD, hT, hm, hE, hN, hS⟩ := ih (GRunS.Seq.append_iff.mp hseq).1
    obtain ⟨hd', hd'', hW'⟩ := TempRunS.ownAny hseq hr.last_eq hW hs hD
    obtain ⟨hoth, -, -, -, -, -, -, -, hL, -⟩ := hl.facts
    have hkeep : ∀ q ∈ S, s'.g.V.heap q = s.g.V.heap q := fun q hq => hoth q (hS q hq).2
    refine ⟨hW', Or.inl hd'', fun y => ?_, ?_, ?_, hN, fun q hq => ⟨?_, (hS q hq).2⟩⟩
    · rw [tempEvSkips_append, tempEvSkips_singleton, hL]
      simpa [tempEvEntry] using hT y
    · rw [hs.nil_mine]; simp only [hc, hp, single_self]; omega
    · rw [edgesFrom_of_eq hkeep, List.map_append, tempExcess_append]
      simp [tempExcess, TempEv.kind] at hE ⊢; omega
    · exact hs.nil_keepHolderS hd' hd'' (hS q hq).1 (hc q) (by rw [hp, single_ne (hS q hq).2]) (hkeep q hq)
  | @incStale tr log S n s s' c p hr hs hl hc hp ih =>
    intro hseq
    obtain ⟨hW, hD, hT, hm, hE, hN, hS⟩ := ih (GRunS.Seq.append_iff.mp hseq).1
    obtain ⟨hd', hd'', hW'⟩ := TempRunS.ownAny hseq hr.last_eq hW hs hD
    obtain ⟨hheap, -, -, -, -, -, -, hL, -⟩ := hl.facts
    have hkeep : ∀ q ∈ S, s'.g.V.heap q = s.g.V.heap q := fun q _ => by rw [hheap]
    refine ⟨hW', Or.inl hd'', fun y => ?_, ?_, ?_, hN, fun q hq => ⟨?_, (hS q hq).2⟩⟩
    · have e : tempEvEntry a (.inc true) = List.replicate 1 (.skippedInc a) := rfl
      rw [tempEvSkips_append, tempEvSkips_singleton, hL, e, List.count_append, List.count_append]
      have := hT y; omega
    · rw [hs.nil_mine]; simp only [hc, hp, single_self]; omega
    · rw [edgesFrom_of_eq hkeep, List.map_append, tempExcess_append]
      simp [tempExcess, TempEv.kind] at hE ⊢; omega
    · exact hs.nil_keepHolderS hd' hd'' (hS q hq).1 (hc q) (by rw [hp, single_ne (hS q hq).2]) (hkeep q hq)
  | @dec tr log S n s s' c p o hr hs hc hp _ hH hL ih =>
    intro hseq
    obtain ⟨hW, hD, hT, hm, hE, hN, hS⟩ := ih (GRunS.Seq.append_iff.mp hseq).1
    obtain ⟨hd', hd'', hW'⟩ := TempRunS.ownAny hseq hr.last_eq hW hs hD
    have h1 := hs.nil_consumed a
    rw [hc, single_self] at h1
    obtain ⟨rc', -, hH⟩ := hH
    have hkeep : ∀ q ∈ S, s'.g.V.heap q = s.g.V.heap q := fun q hq => by
      rw [hH]; simp [LeanHeap.setRc, (hS q hq).2]
    refine ⟨hW', Or.inl hd'', fun y => ?_, ?_, ?_, hN, fun q hq => ⟨?_, (hS q hq).2⟩⟩
    · have e : tempEvEntry a (.dec o.1.rc) = tempEntry a o.1.rc false := rfl
      rw [tempEvSkips_append, tempEvSkips_singleton, hL, e, List.count_append, List.count_append]
      have := hT y; omega
    · rw [hs.nil_mine]; simp only [hc, hp, single_self]; omega
    · rw [edgesFrom_of_eq hkeep, List.map_append, tempExcess_append]
      simp [tempExcess, TempEv.kind] at hE ⊢; omega
    · exact hs.nil_keepHolderS hd' hd'' (hS q hq).1 (by rw [hc, single_ne (hS q hq).2]) (hp q) (hkeep q hq)
  | @own tr log S n s s' c p hr hs hca hfr ih =>
    intro hseq
    obtain ⟨hW, hD, hT, hm, hE, hN, hS⟩ := ih (GRunS.Seq.append_iff.mp hseq).1
    obtain ⟨hd', hd'', hW'⟩ := TempRunS.ownAny hseq hr.last_eq hW hs hD
    refine ⟨hW', Or.inl hd'', tempEvSkips_count_le hT fun y hy he hi => hs.count_le_S hd' hy he hi, ?_, ?_, hN,
      fun q hq => ⟨hs.nil_keepHolderS hd' hd'' (hS q hq).1 (hfr q hq).1 (hfr q hq).2.1 (hfr q hq).2.2,
        (hS q hq).2⟩⟩
    · rw [hs.nil_mine]; simp only [hca]; omega
    · rw [edgesFrom_of_eq fun q hq => (hfr q hq).2.2]; exact hE
  | @env tr log S n k s s' c p hr _ ih =>
    intro hseq
    obtain ⟨hW, hD, hT, hm, hE, hN, hS⟩ := ih (GRunS.Seq.append_iff.mp hseq).1
    obtain ⟨hd'', hW', hk, hcount, hmine, -⟩ := TempRunS.envAny hseq hr.last_eq hW hD
    refine ⟨hW', hd'', tempEvSkips_count_le hT hcount, by rw [hmine]; exact hm, ?_, hN,
      fun q hq => ⟨(hk q (hS q hq).1).1, (hS q hq).2⟩⟩
    rw [edgesFrom_of_eq fun q hq => (hk q (hS q hq).1).2]; exact hE
  | @store tr log S n k q s s' c p o' hr hs hal hqa hq0 hq1 hk _ hfr ih =>
    intro hseq
    obtain ⟨hW, hD, hT, hm, hE, hN, hS⟩ := ih (GRunS.Seq.append_iff.mp hseq).1
    obtain ⟨hrc, hc, hp, hoff, -⟩ := hal.adopt_new hq0 hq1
    obtain ⟨hd', hd'', hW'⟩ := TempRunS.ownAny hseq hr.last_eq hW hs hD
    have h1 := hs.nil_consumed a
    rw [hc, hk] at h1
    have hqS : q ∉ S := fun hq => by
      have := (hS q hq).1.isSome; rw [hq0] at this; cases this
    have hne : ∀ q' ∈ S, q' ≠ q := fun q' hq' e => hqS (e ▸ hq')
    refine ⟨hW', Or.inl hd'', tempEvSkips_count_le hT fun y hy he hi => hs.count_le_S hd' hy he hi, ?_, ?_,
      List.nodup_cons.mpr ⟨hqS, hN⟩, fun q' hq' => ?_⟩
    · rw [hs.nil_mine]; simp only [hc, hp, hk, single_ne (Ne.symm hqa)]; omega
    · rw [edgesFrom_cons, hq1, edgesFrom_of_eq fun q' hq' => hoff q' (hne q' hq')]
      simp only [Option.map_some, Option.getD_some, hk]
      push_cast at hE ⊢; omega
    · rcases List.mem_cons.mp hq' with rfl | hq'
      · exact ⟨hs.nil_newHolderS hd' hd'' hq0 hq1 hrc (by rw [hp, single_self]), hqa⟩
      · exact ⟨hs.nil_keepHolderS hd' hd'' (hS q' hq').1 (hfr q' hq') (by rw [hp, single_ne (hne q' hq')])
          (hoff q' (hne q' hq')), (hS q' hq').2⟩
  | @retire tr log S n q s s' c p o hr hs hqS hc ho hq0 hp hfr ih =>
    intro hseq
    obtain ⟨hW, hD, hT, hm, hE, hN, hS⟩ := ih (GRunS.Seq.append_iff.mp hseq).1
    obtain ⟨hd', hd'', hW'⟩ := TempRunS.ownAny hseq hr.last_eq hW hs hD
    have hqa := (hS q hqS).2
    have hmem : ∀ q', q' ∈ S.erase q → q' ∈ S ∧ q' ≠ q := fun q' h' =>
      ((List.Nodup.mem_erase_iff hN).mp h').symm
    have hkeep : ∀ q' ∈ S.erase q, s'.g.V.heap q' = s.g.V.heap q' := fun q' h' =>
      hfr q' (hmem q' h').1 (hmem q' h').2
    refine ⟨hW', Or.inl hd'', tempEvSkips_count_le hT fun y hy he hi => hs.count_le_S hd' hy he hi, ?_, ?_,
      hN.erase q, fun q' h' => ?_⟩
    · rw [hs.nil_mine]; simp only [hc, hp, single_ne (Ne.symm hqa)]; omega
    · rw [edgesFrom_of_eq hkeep]
      rw [edgesFrom_erase hqS ho] at hE
      push_cast at hE ⊢; omega
    · obtain ⟨h1, h2⟩ := hmem q' h'
      refine ⟨hs.nil_keepHolderS hd' hd'' (hS q' h1).1 (by rw [hc, single_ne h2]) ?_ (hkeep q' h'),
        (hS q' h1).2⟩
      rw [hp]; exact (hS q' h1).1.refs_zero ho (hS q hqS).1.2
  | @dropStored tr log S n q s s' c p o oa hr hs hqS hc hp ho hq0 _ hfr _ _ hL ih =>
    intro hseq
    obtain ⟨hW, hD, hT, hm, hE, hN, hS⟩ := ih (GRunS.Seq.append_iff.mp hseq).1
    obtain ⟨hd', hd'', hW'⟩ := TempRunS.ownAny hseq hr.last_eq hW hs hD
    have hqa := (hS q hqS).2
    have hmem : ∀ q', q' ∈ S.erase q → q' ∈ S ∧ q' ≠ q := fun q' h' =>
      ((List.Nodup.mem_erase_iff hN).mp h').symm
    have hkeep : ∀ q' ∈ S.erase q, s'.g.V.heap q' = s.g.V.heap q' := fun q' h' =>
      hfr q' (hmem q' h').1 (hmem q' h').2
    obtain ⟨L₂, hL, hL₂⟩ := hL
    refine ⟨hW', Or.inl hd'', fun y => ?_, ?_, ?_, hN.erase q, fun q' h' => ?_⟩
    · rw [tempEvSkips_append, tempEvSkips_decLog, hL, List.count_append, List.count_append]
      have := hT y; have := hL₂ y; omega
    · rw [hs.nil_mine]; simp only [hc, hp, single_ne (Ne.symm hqa)]; omega
    · rw [edgesFrom_of_eq hkeep, List.map_append, tempExcess_append, tempExcess_decEv]
      rw [edgesFrom_erase hqS ho] at hE
      push_cast at hE ⊢; omega
    · obtain ⟨h1, h2⟩ := hmem q' h'
      exact ⟨hs.nil_keepHolderS hd' hd'' (hS q' h1).1 (by rw [hc, single_ne h2]) (hp q') (hkeep q' h'),
        (hS q' h1).2⟩

/-- **Along a labelled run over the split steps, from a state of the
ownership discipline whose incoming holders are distinct holders other
than `a` (`hS₀`), sequenced from no writer of the call's** (the
statement of `TempRun.inv`, the events' entries for the counts' ones):
no writer of the call's at any cut, the discipline holds, the
temporaries' skips are entries of the ledger, the call holds its open
temporaries held directly beside the references it held at the start,
the open temporaries are those held directly and the holders' slots to
`a`, and the holders stay the call's. With the call's window closed at
the end (`s.callWin = none`): the run may open and close windows on the
way (`TempRunS.invAny`, `AnyDisc`), but at a cut inside a `.call`-lent
window the state is outside `Discipline` (`DisciplineP.noCallLoan`). The
form with no window at any cut: `TempRunS.invWNoWin`. -/
theorem TempRunS.invW {tr : List RunStep} {log : List TempEv} {S : List Nat} {n : Nat} {k : Bool}
    {s : RunState} (h : TempRunS A Ψ Q Q (fun _ => False) tid hf a s₀ S₀ n₀ k₀ tr log S n k s)
    (hd : Discipline Q hf s₀) (hS₀ : S₀.Nodup ∧ ∀ q ∈ S₀, Holder s₀ q ∧ q ≠ a) :
    s.callWin = none → GRunS.Seq A Ψ Q Q (fun _ => False) tid hf [] s₀ tr →
    GRunS.endW [] s₀ tr = [] ∧ Discipline Q hf s ∧
      (∀ y, (tempEvSkips a log).count y ≤ s.g.L.count y) ∧
      s₀.mine a + n ≤ s.mine a + n₀ ∧
      tempExcess (log.map TempEv.kind) + n₀ + edgesFrom s₀.g.V.heap S₀ a =
        n + edgesFrom s.g.V.heap S a ∧
      S.Nodup ∧ ∀ q ∈ S, Holder s q ∧ q ≠ a := fun hw hseq => by
  obtain ⟨hW, hD, rest⟩ := h.invAny hd hS₀ hseq
  refine ⟨hW, ?_, rest⟩
  rcases hD with hd' | ⟨hd', -⟩
  · exact (DisciplineS.iff_nil hw).mp hd'
  · exact hd'

/-- **`TempRun.inv` over the split steps** (`TempRunS.invW` without the
writer index), the call's window closed at the end. The form with no
window at any cut: `TempRunS.invNoWin`. -/
theorem TempRunS.inv {tr : List RunStep} {log : List TempEv} {S : List Nat} {n : Nat} {k : Bool}
    {s : RunState} (h : TempRunS A Ψ Q Q (fun _ => False) tid hf a s₀ S₀ n₀ k₀ tr log S n k s)
    (hseq : GRunS.Seq A Ψ Q Q (fun _ => False) tid hf [] s₀ tr) (hw : s.callWin = none)
    (hd : Discipline Q hf s₀) (hS₀ : S₀.Nodup ∧ ∀ q ∈ S₀, Holder s₀ q ∧ q ≠ a) :
    Discipline Q hf s ∧ (∀ y, (tempEvSkips a log).count y ≤ s.g.L.count y) ∧
      s₀.mine a + n ≤ s.mine a + n₀ ∧
      tempExcess (log.map TempEv.kind) + n₀ + edgesFrom s₀.g.V.heap S₀ a =
        n + edgesFrom s.g.V.heap S a ∧
      S.Nodup ∧ ∀ q ∈ S, Holder s q ∧ q ≠ a :=
  (h.invW hd hS₀ hw hseq).2

/-- **The window assumption, derived from a labelled run over the split
steps** (`TempRun.bigTempLive`): from a state of the ownership discipline,
for an argument `a` the caller protects, a window of states each reached
by a labelled run from no holder, no open temporary and no open retain,
sequenced from no writer of the call's, its log a `TempWord`, is in
`BigTempLive` with the adapter's logs (`TempEv.toLog`, which keeps the
entries, `tempLogSkips_toLog`, and the kinds, `toLog_fst`). At any window
of the call's (`TempRunS.invAny`). -/
theorem TempRunS.bigTempLive {win : List (RunState × List TempEv)}
    {S : RunState × List (Bool × Int) → List Nat}
    (hrun : ∀ p ∈ win, ∃ tr n k, TempRunS A Ψ Q Q (fun _ => False) tid hf a s₀ [] 0 false tr p.2
        (S (p.1, p.2.map TempEv.toLog)) n k p.1 ∧ GRunS.Seq A Ψ Q Q (fun _ => False) tid hf [] s₀ tr)
    (hd : Discipline Q hf s₀) (hQ : Q a) (hw : ∀ p ∈ win, TempWord (p.2.map TempEv.kind)) :
    BigTempLive a (win.map fun p => (p.1, p.2.map TempEv.toLog)) S := by
  intro p' hp'
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hp'
  obtain ⟨tr, n, k, hr, hseq⟩ := hrun p hp
  obtain ⟨-, hA, hT, hm, hE, hN, hS⟩ := hr.invAny hd ⟨List.nodup_nil, nofun⟩ hseq
  obtain ⟨hpres, hnd, -, -⟩ := hA.facts
  have hk := (hw p hp).excess_nonneg
  have hO : ownedEdgesFrom p.1.g.V.heap p.1.g.L (S (p.1, p.2.map TempEv.toLog)) a =
      edgesFrom p.1.g.V.heap (S (p.1, p.2.map TempEv.toLog)) a :=
    ownedEdgesFrom_eq fun b hb => (hS b hb).1.2 a
  simp only [edgesFrom, List.map_nil, List.sum_nil] at hE
  refine ⟨hpres a hQ, hnd a hQ, by rw [toLog_fst]; exact hw p hp,
    ⟨hN, fun q hq => (hS q hq).1.1, ?_, ?_⟩,
    by rw [tempLogSkips_toLog]; exact exists_perm_append_of_count_le hT⟩
  · dsimp only; rw [hO, toLog_fst]; unfold edgesFrom; omega
  · dsimp only; rw [hO, toLog_fst]; unfold edgesFrom; omega

/-- **At the end of a labelled run over the split steps**
(`TempRun.boundary`): the state's ledger is `L₀ ++ T` up to permutation
(`List.Perm`; another thread's entries may follow the temporaries'), `T`
the events' entries, and the invariant holds with `T` exactly when with its residue
(`BigTempLive.boundary`), from a closed start (no holder, no open
temporary, no open retain). The residue's sign at a closed log is
`TempRunS.boundary_sign`. At any window of the call's
(`TempRunS.invAny`). -/
theorem TempRunS.boundary {tr : List RunStep} {log : List TempEv} {S : List Nat} {n : Nat} {k : Bool}
    {s : RunState} (h : TempRunS A Ψ Q Q (fun _ => False) tid hf a s₀ [] 0 false tr log S n k s)
    (hseq : GRunS.Seq A Ψ Q Q (fun _ => False) tid hf [] s₀ tr)
    (hd : Discipline Q hf s₀) (hQ : Q a) (hw : TempWord (log.map TempEv.kind)) :
    ∃ L₀, s.g.L.Perm (L₀ ++ tempEvSkips a log) ∧
      let i := (tempEvSkips a log).count (.skippedInc a)
      let d := (tempEvSkips a log).count (.skippedDrop a)
      let R := List.replicate (i - min i d) (InFlight.skippedInc a) ++
        List.replicate (d - min i d) (InFlight.skippedDrop a)
      (s.g.Inv ↔ GlobalInv s.g.V s.g.held (L₀ ++ R) s.g.D) ∧
      (∀ S, Headroom s.g.V.heap s.g.L s.g.D S → Headroom s.g.V.heap (L₀ ++ R) s.g.D S) ∧
      (∀ b, DropLedgerOK s.g.L s.g.V.heap b → DropLedgerOK (L₀ ++ R) s.g.V.heap b) ∧
      ledgerAt R a = (d : Int) - i := by
  have hq := TempRunS.bigTempLive (win := [(s, log)]) (S := fun _ => S)
    (fun p hp => by
      rw [List.mem_singleton] at hp; subst hp; exact ⟨tr, n, k, h, hseq⟩) hd hQ
    (fun p hp => by rw [List.mem_singleton] at hp; subst hp; exact hw)
  obtain ⟨-, hA, -⟩ := h.invAny hd ⟨List.nodup_nil, nofun⟩ hseq
  obtain ⟨L₀, hL, hI, hH, hX, hR, -⟩ := hq.boundary (p := (s, log.map TempEv.toLog)) (by simp) (by
    show s.mine a ≤ s.g.held a
    have := hA.facts.2.2.1 a; omega)
  simp only [tempLogSkips_toLog] at hL hI hH hX hR
  exact ⟨L₀, hL, hI, hH, hX, hR⟩

/-- **Along a labelled run over the split steps, from a state of the
ownership discipline whose incoming holders are distinct holders other
than `a` (`hS₀`), for a protected argument, the history premise
holds** (`TempRunS.historyNoWin`'s statement at any window of the
call's): once a temporary increment has skipped, `a`'s count is
multi-threaded above `LEAN_RC_STUCK_ST` (the call's own steps keep it so,
`TempRunS.ownBand`, the other threads', `TempRunS.envAny`), and the skip
is in the ledger (`TempRunS.invAny`), so the count is at most
`LEAN_RC_STICKY_DROP` (`GState.LedgerWF.bound`): every later drop finds
it in the never-freed band and records its skip. That the passes' guard
holds of the runtime is the headroom premise
(`IncAdjust.guard_of_headroom`). -/
theorem TempRunS.history {tr : List RunStep} {log : List TempEv} {S : List Nat} {n : Nat} {k : Bool}
    {s : RunState} (h : TempRunS A Ψ Q Q (fun _ => False) tid hf a s₀ S₀ n₀ k₀ tr log S n k s)
    (hd : Discipline Q hf s₀) (hS₀ : S₀.Nodup ∧ ∀ q ∈ S₀, Holder s₀ q ∧ q ≠ a) (hQ : Q a) :
    GRunS.Seq A Ψ Q Q (fun _ => False) tid hf [] s₀ tr →
    DropsSkip a log ∧ (InFlight.skippedInc a ∈ tempEvSkips a log → s.g.MtBand a) := by
  -- a drop after a skip at a multi-threaded count records its skip
  have drop : ∀ {tr : List RunStep} {log : List TempEv} {S : List Nat} {n : Nat} {k : Bool}
      {s : RunState} {o : Obj}, TempRunS A Ψ Q Q (fun _ => False) tid hf a s₀ S₀ n₀ k₀ tr log S n k s →
      GRunS.Seq A Ψ Q Q (fun _ => False) tid hf [] s₀ tr →
      (InFlight.skippedInc a ∈ tempEvSkips a log → s.g.MtBand a) → s.g.V.heap a = some o →
      InFlight.skippedInc a ∈ tempEvSkips a log → NeverFreedBand o.1.rc := by
    intro tr log S n k s o hr hseq hB ho hs
    obtain ⟨-, hA, hT, -⟩ := hr.invAny hd hS₀ hseq
    obtain ⟨o', ho', h1, h2⟩ := hB hs
    rw [ho] at ho'; cases ho'
    have hL : InFlight.skippedInc a ∈ s.g.L :=
      List.count_pos_iff.mp (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr hs) (hT _))
    rcases hA.facts.2.2.2.bound a o ho (.inl hL) with h0 | h0
    · omega
    · exact ⟨h1, by omega⟩
  -- the steps keeping the band
  have keep : ∀ {log : List TempEv} {s s' : RunState}, (s.g.MtBand a → s'.g.MtBand a) →
      (InFlight.skippedInc a ∈ tempEvSkips a log → s.g.MtBand a) →
      InFlight.skippedInc a ∈ tempEvSkips a log → s'.g.MtBand a := fun hk hB hs => hk (hB hs)
  induction h with
  | done => intro _; exact ⟨DropsSkip.nil a, fun h => by cases h⟩
  | @incImm tr log S n s s' c p o hr hs hx hc hp ho ih =>
    intro hseq
    obtain ⟨hH, -⟩ := hx.incOne hc hp ho
    have hseq₁ := (GRunS.Seq.append_iff.mp hseq).1
    obtain ⟨hD, hB⟩ := ih hseq₁
    obtain ⟨hW, hA, -⟩ := hr.invAny hd hS₀ hseq₁
    refine ⟨hD.append (.single a _) fun _ _ hm =>
      absurd (List.mem_singleton.mp hm) (TempEv.ofInc_ne_dec _ _), fun hm => ?_⟩
    rw [tempEvSkips_append, List.mem_append] at hm
    rcases hm with hm | hm
    · exact TempRunS.ownBand hseq hr.last_eq hW hs hA hQ (hB hm)
    · -- the increment skipped: the count frozen, kept by the increment
      have hsk : incSkipped o.1.rc 1 = 1 :=
        incSkipped_of_mem_ofInc (by simpa [tempEvSkips] using hm)
      by_cases h0 : o.1.rc ≤ 0
      · obtain ⟨h1, h2⟩ := rcKind_frozen_iff.mp (incSkipped_frozen_of_nonpos h0 (by omega))
        have hneg : o.1.rc < 0 := by
          have : Layout.rcSticky < 0 := by decide
          omega
        obtain ⟨hn₁, hm₁, -⟩ := mtMove_incRefN o.1.rc 1 hneg
        refine ⟨({ o.1 with rc := incRefN o.1.rc 1 }, o.2), by rw [hH]; simp [LeanHeap.setRc, ho], ?_, hn₁⟩
        rcases hm₁ with hm₁ | hm₁
        · show Layout.rcStuckSt < incRefN o.1.rc 1
          rw [hm₁]; exact h1
        · exact hm₁
      · exfalso
        have e := hs.nil_stQG (fun _ _ g => g.pend_ne hx.2.2.2.2.2.2.2.2) a o hQ ho (by omega)
        rw [hH] at e
        simp only [LeanHeap.setRc, ↓reduceIte, ho, Option.map_some, Option.some.injEq] at e
        exact incRefN_one_ne_of_pos (by omega) (congrArg (fun o' : Obj => o'.1.rc) e)
  | @incCheck tr log S n s s' c p hr hs _ _ ih =>
    intro hseq
    have hseq₁ := (GRunS.Seq.append_iff.mp hseq).1
    obtain ⟨hD, hB⟩ := ih hseq₁
    obtain ⟨hW, hA, -⟩ := hr.invAny hd hS₀ hseq₁
    exact ⟨hD, keep (TempRunS.ownBand hseq hr.last_eq hW hs hA hQ) hB⟩
  | @incLand tr log S n s s' c p hr hs _ _ _ ih =>
    intro hseq
    have hseq₁ := (GRunS.Seq.append_iff.mp hseq).1
    obtain ⟨hD, hB⟩ := ih hseq₁
    obtain ⟨hW, hA, -⟩ := hr.invAny hd hS₀ hseq₁
    refine ⟨hD.append (.single a _) fun _ _ hm => (by cases List.mem_singleton.mp hm), fun hm => ?_⟩
    rw [tempEvSkips_append, tempEvSkips_singleton] at hm
    have hm' : InFlight.skippedInc a ∈ tempEvSkips a log := by simpa [tempEvEntry] using hm
    exact TempRunS.ownBand hseq hr.last_eq hW hs hA hQ (hB hm')
  | @incStale tr log S n s s' c p hr hs hl _ _ ih =>
    intro hseq
    have hseq₁ := (GRunS.Seq.append_iff.mp hseq).1
    obtain ⟨hD, -⟩ := ih hseq₁
    refine ⟨hD.append (.single a _) fun _ _ hm => (by cases List.mem_singleton.mp hm), fun _ => ?_⟩
    obtain ⟨o, ho, h1, h2⟩ := hl.band
    exact ⟨o, by rw [hl.heap_eq]; exact ho, h2, h1⟩
  | @dec tr log S n s s' c p o hr hs _ _ ho _ _ ih =>
    intro hseq
    have hseq₁ := (GRunS.Seq.append_iff.mp hseq).1
    obtain ⟨hD, hB⟩ := ih hseq₁
    obtain ⟨hW, hA, -⟩ := hr.invAny hd hS₀ hseq₁
    refine ⟨hD.append (.of_noInc (by rw [tempEvSkips_singleton]; exact skippedInc_not_mem_dec a _))
      fun hm rc hrc => ?_, fun hm => ?_⟩
    · cases List.mem_singleton.mp hrc
      rw [tempEntry_band a (drop hr hseq₁ hB ho hm)]; exact List.mem_singleton_self _
    · rw [tempEvSkips_append, tempEvSkips_singleton, List.mem_append] at hm
      rcases hm with hm | hm
      · exact TempRunS.ownBand hseq hr.last_eq hW hs hA hQ (hB hm)
      · exact absurd hm (skippedInc_not_mem_dec a _)
  | @own tr log S n s s' c p hr hs _ _ ih =>
    intro hseq
    have hseq₁ := (GRunS.Seq.append_iff.mp hseq).1
    obtain ⟨hD, hB⟩ := ih hseq₁
    obtain ⟨hW, hA, -⟩ := hr.invAny hd hS₀ hseq₁
    exact ⟨hD, keep (TempRunS.ownBand hseq hr.last_eq hW hs hA hQ) hB⟩
  | @env tr log S n k s s' c p hr _ ih =>
    intro hseq
    have hseq₁ := (GRunS.Seq.append_iff.mp hseq).1
    obtain ⟨hD, hB⟩ := ih hseq₁
    obtain ⟨hW, hA, -⟩ := hr.invAny hd hS₀ hseq₁
    exact ⟨hD, keep ((TempRunS.envAny hseq hr.last_eq hW hA).2.2.2.2.2 a hQ) hB⟩
  | @store tr log S n k q s s' c p o' hr hs _ _ _ _ _ _ _ ih =>
    intro hseq
    have hseq₁ := (GRunS.Seq.append_iff.mp hseq).1
    obtain ⟨hD, hB⟩ := ih hseq₁
    obtain ⟨hW, hA, -⟩ := hr.invAny hd hS₀ hseq₁
    exact ⟨hD, keep (TempRunS.ownBand hseq hr.last_eq hW hs hA hQ) hB⟩
  | @retire tr log S n q s s' c p o hr hs _ _ _ _ _ _ ih =>
    intro hseq
    have hseq₁ := (GRunS.Seq.append_iff.mp hseq).1
    obtain ⟨hD, hB⟩ := ih hseq₁
    obtain ⟨hW, hA, -⟩ := hr.invAny hd hS₀ hseq₁
    exact ⟨hD, keep (TempRunS.ownBand hseq hr.last_eq hW hs hA hQ) hB⟩
  | @dropStored tr log S n q s s' c p o oa hr hs _ _ _ _ _ _ _ hoa _ _ ih =>
    intro hseq
    have hseq₁ := (GRunS.Seq.append_iff.mp hseq).1
    obtain ⟨hD, hB⟩ := ih hseq₁
    obtain ⟨hW, hA, -⟩ := hr.invAny hd hS₀ hseq₁
    refine ⟨hD.append (.of_noInc (skippedInc_not_mem_decEv a _ _)) fun hm rc hrc => ?_, fun hm => ?_⟩
    · have hb := drop hr hseq₁ hB hoa hm
      obtain ⟨e, he, he'⟩ := List.mem_map.mp hrc
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp he
      cases he'
      simp only [decN_band hb, Option.getD_some]
      rw [tempEntry_band a hb]; exact List.mem_singleton_self _
    · rw [tempEvSkips_append, List.mem_append] at hm
      rcases hm with hm | hm
      · exact TempRunS.ownBand hseq hr.last_eq hW hs hA hQ (hB hm)
      · exact absurd hm (skippedInc_not_mem_decEv a _ _)

/-- **At the boundary of a labelled run over the split steps the residue
is the leaked increments** (`TempRun.boundary_sign`): at a closed log
(a `TempWord` with `tempExcess = 0`; the open-retain flag is not
restricted, so a checked add may still be in flight), from a closed
start (no holder, no open temporary, no open retain) at a state of the
ownership discipline, for a
protected argument, sequenced from no writer of the call's, the skipped
increments are at most the skipped drops, so the residue is `d - i`
`skippedDrop`s and no `skippedInc`. No premise on the history: the run
supplies it (`TempRunS.history`). It holds of the model, whose landings
stay above `LEAN_RC_STUCK_ST` by the passes' guard (`IncAdjust.pass`);
that the guard holds of the runtime is the headroom premise
(`IncAdjust.guard_of_headroom`, HEADROOM-INV). At any window of the
call's (`TempRunS.history`, `TempRunS.boundary`). -/
theorem TempRunS.boundary_sign {tr : List RunStep} {log : List TempEv} {S : List Nat} {n : Nat}
    {k : Bool} {s : RunState}
    (h : TempRunS A Ψ Q Q (fun _ => False) tid hf a s₀ [] 0 false tr log S n k s)
    (hseq : GRunS.Seq A Ψ Q Q (fun _ => False) tid hf [] s₀ tr)
    (hd : Discipline Q hf s₀) (hQ : Q a) (hw : TempWord (log.map TempEv.kind))
    (h0 : tempExcess (log.map TempEv.kind) = 0) :
    SkipsOrdered a (log.map TempEv.toLog) ∧
    (tempEvSkips a log).count (.skippedInc a) ≤ (tempEvSkips a log).count (.skippedDrop a) ∧
    ∃ L₀, s.g.L.Perm (L₀ ++ tempEvSkips a log) ∧
      let i := (tempEvSkips a log).count (.skippedInc a)
      let d := (tempEvSkips a log).count (.skippedDrop a)
      (s.g.Inv ↔ GlobalInv s.g.V s.g.held (L₀ ++ List.replicate (d - i) (.skippedDrop a)) s.g.D) ∧
      ledgerAt (List.replicate (d - i) (InFlight.skippedDrop a)) a = (d : Int) - i := by
  have hSO := SkipsOrdered.of_dropsSkip (h.history hd ⟨List.nodup_nil, nofun⟩ hQ hseq).1
  have hle := tempLogSkips_sign a (by rw [toLog_fst]; exact hw) (by rw [toLog_fst]; exact h0) hSO
  rw [tempLogSkips_toLog] at hle
  refine ⟨hSO, hle, ?_⟩
  obtain ⟨L₀, hL, hInv, -, -, hR⟩ := h.boundary hseq hd hQ hw
  refine ⟨L₀, hL, ?_⟩
  simp only at hInv hR ⊢
  rw [Nat.min_eq_left hle, Nat.sub_self, List.replicate_zero, List.nil_append] at hInv hR
  exact ⟨hInv, hR⟩

/-- **A window of the call's open on a ref with no record in flight the
call's loan funds stays so** along a sequenced run from no writer of the
call's: the call takes no own step there (`TempRunS.idle_noOwn`), and
another thread's step keeps the token, every record on the ref and the
call's references (`OtherStepT.callWin`, `callWinRec`, `mine_eq`). -/
theorem GRunS.Seq.idleWin {x : Nat} (hx : s₀.callWin = some x)
    (h0 : ∀ w b l, .refGet x w b l ∈ s₀.g.pend → ¬ s₀.CallLoan hf x l) :
    ∀ {tr : List RunStep}, GRunS.Seq A Ψ Q Q (fun _ => False) tid hf [] s₀ tr →
      GRunS.endW [] s₀ tr = [] ∧ (RunStep.last s₀ tr).callWin = some x ∧
        ∀ w b l, .refGet x w b l ∈ (RunStep.last s₀ tr).g.pend →
          ¬ (RunStep.last s₀ tr).CallLoan hf x l := by
  intro tr hseq
  suffices H : ∀ n (tr : List RunStep), tr.length = n →
      GRunS.Seq A Ψ Q Q (fun _ => False) tid hf [] s₀ tr →
      GRunS.endW [] s₀ tr = [] ∧ (RunStep.last s₀ tr).callWin = some x ∧
        ∀ w b l, .refGet x w b l ∈ (RunStep.last s₀ tr).g.pend →
          ¬ (RunStep.last s₀ tr).CallLoan hf x l from H _ tr rfl hseq
  intro n
  induction n with
  | zero =>
    intro tr hn _
    cases tr with
    | nil => exact ⟨rfl, hx, h0⟩
    | cons _ _ => cases hn
  | succ n ih =>
    intro tr' hn hseq
    rcases List.eq_nil_or_concat tr' with rfl | ⟨tr, st, rfl⟩
    · cases hn
    rw [List.concat_eq_append] at hn hseq ⊢
    have hlen : tr.length = n := by
      rw [List.length_append, List.length_singleton] at hn; omega
    obtain ⟨hW, hx', h0'⟩ := ih tr hlen (GRunS.Seq.append_iff.mp hseq).1
    obtain ⟨own, c, p, s'⟩ := st
    cases own with
    | true => exact (TempRunS.idle_noOwn hseq rfl hW hx' h0').elim
    | false =>
      have hW' : GRunS.endW [] s₀ (tr ++ [⟨false, c, p, s'⟩]) = [] := by
        rw [GRunS.endW_append, hW]; exact GState.keepW_nil _
      obtain ⟨-, h₂⟩ := GRunS.Seq.append_iff.mp hseq
      rw [hW] at h₂
      cases h₂ with
      | env step _ =>
        rw [RunStep.last_append]
        exact ⟨hW', by rw [step.callWin]; exact hx', OtherStepT.idleRec step hx' h0'⟩

/-- `TempRunS.toScalarRun_auxS` at `Discipline`, with the call's window
closed at the end (a cut inside a `.call`-lent window is outside
`Discipline`, `DisciplineP.noCallLoan`; the run may open and close
windows on the way). The start is a state of `DisciplineS`
(`DisciplineP.cases_win`): a window open there on a ref with no record
the call's loan funds stays open to the end (`GRunS.Seq.idleWin`). -/
theorem TempRunS.toScalarRun_aux {S₀ : List Nat} {n₀ : Nat} {k₀ : Bool}
    {tr : List RunStep} {log : List TempEv} {S : List Nat} {n : Nat} {k : Bool} {s : RunState}
    (h : TempRunS A Ψ Q Q (fun _ => False) tid hf a s₀ S₀ n₀ k₀ tr log S n k s)
    (hd : Discipline Q hf s₀) (hS₀ : S₀.Nodup ∧ ∀ q ∈ S₀, Holder s₀ q ∧ q ≠ a)
    (hn₀ : n₀ ≤ s₀.mine a) :
    s.callWin = none → GRunS.Seq A Ψ Q Q (fun _ => False) tid hf [] s₀ tr →
    GRunS.endW [] s₀ tr = [] ∧ Discipline Q hf s ∧
      TempRunOn A Ψ Q Q (fun _ => False) tid hf a Unit (GRunS.seqOwn A Ψ Q Q tid hf) GRunS.envAny
        relOfUnit Unit (ScalarFillLab A) [] ((), ⟨n₀, S₀, k₀, ()⟩, []) s₀ tr ((), ⟨n, S, k, ()⟩, log) := by
  intro hw hseq
  rcases DisciplineP.cases_win hd with hdS | ⟨x, hx, h0⟩
  · obtain ⟨hW, hd', hR⟩ := h.toScalarRun_auxS hdS hS₀ hn₀ hseq
    exact ⟨hW, (DisciplineS.iff_nil hw).mp hd', hR⟩
  · have e := (GRunS.Seq.idleWin hx h0 hseq).2.1
    rw [h.last_eq, hw] at e; cases e

end AnyWin

end LeanObjectModel
