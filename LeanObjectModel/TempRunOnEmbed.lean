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
discipline kept (`TempRunS.ownSeq`, `TempRunS.envSeq`), each own arm an
`atomic` or `own` edge at no writer edge
(`OwnStepS.nil_notWriterEdge`), the other threads' steps `TempEnvE`
edges. An `own` step's open temporaries are among the call's references
(`TempRunS.invW`, from the incoming ones, `hn₀`). -/
theorem TempRunS.toScalarRun_aux {s₀ : RunState} {S₀ : List Nat} {n₀ : Nat} {k₀ : Bool}
    {tr : List RunStep} {log : List TempEv} {S : List Nat} {n : Nat} {k : Bool} {s : RunState}
    (h : TempRunS A Ψ Q Q (fun _ => False) tid hf a s₀ S₀ n₀ k₀ tr log S n k s)
    (hd : Discipline Q hf s₀) (hS₀ : S₀.Nodup ∧ ∀ q ∈ S₀, Holder s₀ q ∧ q ≠ a)
    (hn₀ : n₀ ≤ s₀.mine a) :
    GRunS.Seq A Ψ Q Q (fun _ => False) tid hf [] s₀ tr →
    GRunS.endW [] s₀ tr = [] ∧ Discipline Q hf s ∧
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
    obtain ⟨hd'', hW'⟩ := TempRunS.ownSeq hseq hr.last_eq hW hs hd'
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
    obtain ⟨hd'', hW'⟩ := TempRunS.ownSeq hseq hr.last_eq hW hs hd'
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
    obtain ⟨hd'', hW'⟩ := TempRunS.ownSeq hseq hr.last_eq hW hs hd'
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
    obtain ⟨hd'', hW'⟩ := TempRunS.ownSeq hseq hr.last_eq hW hs hd'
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
    obtain ⟨hd'', hW'⟩ := TempRunS.ownSeq hseq hr.last_eq hW hs hd'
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
    obtain ⟨hd'', hW'⟩ := TempRunS.ownSeq hseq hr.last_eq hW hs hd'
    have h₂ := (GRunS.Seq.append_iff.mp hseq).2
    rw [hW, hr.last_eq] at h₂
    refine ⟨hW', hd'', glue hW hR ?_⟩
    rw [hr.last_eq]
    have hm := (hr.invW hd hS₀ hseq₁).2.2.2.1
    exact TempRunOn.scalar_own (List.append_nil _).symm h₂ fun so =>
      .own rfl rfl (hs.nil_notWriterEdge hd'.inv) so (by dsimp only; omega) rfl hfr
  | @env tr log S n k s s' c p hr _ ih =>
    intro hseq
    have hseq₁ := (GRunS.Seq.append_iff.mp hseq).1
    obtain ⟨hW, hd', hR⟩ := ih hseq₁
    obtain ⟨hd'', hW', -⟩ := TempRunS.envSeq hseq hr.last_eq hW hd'
    have h₂ := (GRunS.Seq.append_iff.mp hseq).2
    rw [hW, hr.last_eq] at h₂
    refine ⟨hW', hd'', glue hW hR ?_⟩
    rw [hr.last_eq]
    exact TempRunOn.scalar_env h₂
  | @store tr log S n k q s s' c p o' hr hs hal hqa hq0 hq1 hk hk0 hfr ih =>
    intro hseq
    have hseq₁ := (GRunS.Seq.append_iff.mp hseq).1
    obtain ⟨hW, hd', hR⟩ := ih hseq₁
    obtain ⟨hd'', hW'⟩ := TempRunS.ownSeq hseq hr.last_eq hW hs hd'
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
    obtain ⟨hd'', hW'⟩ := TempRunS.ownSeq hseq hr.last_eq hW hs hd'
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
    obtain ⟨hd'', hW'⟩ := TempRunS.ownSeq hseq hr.last_eq hW hs hd'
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
  (h.toScalarRun_aux (DisciplineS.iff_nil.mp hd) hS₀ hn₀ hseq).2.2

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

end LeanObjectModel
