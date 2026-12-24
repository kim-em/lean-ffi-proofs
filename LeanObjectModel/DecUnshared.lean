/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.DecEmbed
public import LeanObjectModel.CallStableKeep

/-!
# The decimal split path from an unshared entry

Not trusted (docs/TRUST.md, *Not trusted*): lemmas only.
`DecTraceOn.unshared_noSkips`: a trace of the decimal split path
(`DecTraceOn`) read at the lent domain `Q₀ = fun b => Q b ∧ b ≠ a`, whose
steps are all the call's, from an entry where `a`'s count is positive and
within `TempSafeRc`, logs no skip on `a`: at every cut `a` is present at a
positive count and the ledger's entries on `a` are the entry's, and the
log of its matched actions (`DecProv`) records no skip entry on `a`
(`tempEvSkips a log = []`). Its sign (`DecSign`) follows at once, with
no skip logged: the skipped retains and drops both 0, no residue
(`DecTraceOn.unshared_sign`). Nothing in that proof reads `Q₀`, so it is
also stated for any `Q₀` (`DecTraceOn.seq_noSkips`); at a `Q₀` holding
of `a` (the shared reading `Q₀ = Q` with `Q a`) no such trace exists,
since the call's own edges then keep `a`'s count and the export's
retain cannot occur: of the two documented readings, only the lent
one is informative.

Among the other threads' steps, at the lent reading, from a state of the
discipline where the caller holds a reference to `a` (`0 < hf a`), the
count stays positive and the log records no skip on `a` either, so the
sign holds as well (`DecTraceOn.unshared_sign_env`): the other threads'
steps leave `a` alone (`OtherStepT.unshared_keep`). That theorem claims
the positive count and the sign, not the ledger: the ledger's entries on
`a` are claimed unchanged only for traces without other threads' steps.

The count moves only by the call's whole increments (`incImm`) and whole
decrements (`decWhole`); every other action and every private edge keeps
`a`'s heap entry and its ledger entries (`DecKeepsBut`, or an allocator
step at another address). `decRef` frees at 1 and returns `rc - 1` above
1, and `decWhole` requires the object to survive, so at a positive count
a whole decrement starts above 1 and the count stays positive. The word
holds at most 66 whole increments: the export's retain, and at most one
per level of the power table, a tracked zero quotient's remainder
projection; the table is its seed and at most 64 appends (`decPows`'
fuel). From a count of at most `2 ^ 30` no increment wraps or skips.
The other retains and releases need a count that is not positive, and
do not occur: `incSkip` a persistent or sticky one (0, or at or below
`LEAN_RC_STICKY`), `incStale` a shared one (`StaleSkip.band`), `incLand`
a shared one (`CheckedLand`), `relCheck` a shared one (`OwnRel.check`);
`relLand` needs the release phase `relCheck` opens.
-/

@[expose] public section

namespace LeanObjectModel
variable {A : AddrProfile}

/-! ## The word's whole increments -/

theorem decPows_length (n : Nat) :
    ∀ (fuel : Nat) (acc : List Nat), (decPows n fuel acc).length ≤ acc.length + fuel
  | 0, acc => by simp [decPows]
  | fuel + 1, acc => by
    unfold decPows
    dsimp only
    split
    · refine Nat.le_trans (decPows_length n fuel _) ?_
      simp only [List.length_append, List.length_singleton]; omega
    · omega

theorem decLeaf_retains (x len acc : Nat) (tracked : Bool) :
    (decRecSkel.decLeaf x len acc tracked).1.count (.retainA .export) +
      (decRecSkel.decLeaf x len acc tracked).1.count (.retainA .remProj) = 0 := by
  unfold decRecSkel.decLeaf
  cases tracked <;> simp

/-- A level's retains of `a`: at most one per level when tracked (a zero
quotient's remainder projection), none when not. -/
theorem decRecSkel_retains (pows : List Nat) :
    ∀ (i x len acc : Nat) (tracked : Bool),
      (decRecSkel pows i x len acc tracked).1.count (.retainA .export) +
        (decRecSkel pows i x len acc tracked).1.count (.retainA .remProj) ≤
        if tracked then i else 0
  | 0, x, len, acc, tracked => by
    rw [decRecSkel, decLeaf_retains]; exact Nat.zero_le _
  | i + 1, x, len, acc, tracked => by
    rw [decRecSkel]
    split
    · dsimp only
      split
      · have ih := decRecSkel_retains pows i (x % pows.getD i 0) len acc tracked
        cases tracked
        · simpa using ih
        · simp at ih ⊢; omega
      · have h1 := decRecSkel_retains pows i (x % pows.getD i 0) (2 ^ i) acc false
        have h2 := decRecSkel_retains pows i (x / pows.getD i 0) (len - 2 ^ i)
          (decRecSkel pows i (x % pows.getD i 0) (2 ^ i) acc false).2 false
        simp at h1 h2
        cases tracked <;> simp [List.count_append] <;> omega
    · rw [decLeaf_retains]; exact Nat.zero_le _

theorem DecEvExp.count_incImm {e : DecEv} {acts : List DecAct} (h : DecEvExp e acts) :
    acts.count .incImm ≤ [e].count (.retainA .export) + [e].count (.retainA .remProj) := by
  cases h with
  | retImm site => cases site <;> simp
  | fill n => simp [List.count_append, List.count_replicate]
  | _ => simp

theorem DecEvsExp.count_incImm {es : List DecEv} {w : List DecAct} (h : DecEvsExp es w) :
    w.count .incImm ≤ es.count (.retainA .export) + es.count (.retainA .remProj) := by
  induction h with
  | nil => simp
  | @cons e es acts rest he _ ih =>
    have := he.count_incImm
    rw [List.count_append, List.count_cons (l := es), List.count_cons (l := es)]
    simp only [List.count_cons, List.count_nil] at this
    omega

/-- **The word holds at most 66 whole increments**: the export's retain
and at most one per level of the power table, which `decPows`' fuel of 64
bounds by 65. -/
theorem DecExpands.count_incImm {x : Nat} {word : List DecAct} (h : DecExpands x word) :
    word.count .incImm ≤ 66 := by
  have hw := DecEvsExp.count_incImm h
  have hr := decRecSkel_retains (decPows (decLimbs x) 64 [10 ^ 9])
    (decPows (decLimbs x) 64 [10 ^ 9]).length x 0 0 true
  have hl := decPows_length (decLimbs x) 64 [10 ^ 9]
  simp only [decSkel] at hw
  simp at hr hl hw
  omega

/-! ## Counts -/

theorem incSkipped_one_pos {rc : Int} (h0 : 0 < rc) (h1 : rc + 1 ≤ Layout.intMax) :
    incSkipped rc 1 = 0 := by
  unfold incSkipped rawCount
  rw [incRefN_st (n := 1) h0 (by decide) (by exact_mod_cast h1), Int.natCast_one]
  simp only [h0, show 0 < rc + 1 by omega, ↓reduceIte]
  omega

theorem decRef_pos {rc rc' : Int} (h0 : 0 < rc) (h : decRef rc = some rc') : 1 < rc ∧ rc' = rc - 1 := by
  unfold decRef at h
  split at h
  · cases h; exact ⟨by assumption, rfl⟩
  · have e : rc = 1 := by omega
    subst e
    simp [decRefCold] at h

/-! ## One own edge -/

section Step

variable {Ψ : RetPolicy} {Q₀ Q : Nat → Prop} {tid a : Nat} {hf : Nat → Nat} {W : List Nat}
  {φ φ' : PhaseR} {cur cur' : DecCursor} {c p : Nat → Nat} {s s' : RunState} {B : Int}
  {L₀ : List InFlight}

/-- **One own edge from an idle cut where `a` is at a positive count**,
its count plus the whole increments still to come at most `B`, itself at
most `Layout.intMax`: the phase stays idle, `a` stays at a positive
count, that sum stays at most `B`, its ledger entries stay as they were,
and the edge logs no skip on `a`. -/
theorem DecOwnE.unshared_step
    (step : DecOwnE A Ψ Q₀ Q tid a hf W (φ, cur) c p s s' (φ', cur')) (hB : B ≤ Layout.intMax)
    (hφ : φ = .idle) {o : Obj} (ho : s.g.V.heap a = some o) (hpos : 0 < o.1.rc)
    (hle : o.1.rc + (cur.rest.count .incImm : Int) ≤ B)
    (hL : s.g.L.filter (fun e => decide (e.target = a)) = L₀) :
    φ' = .idle ∧
      (∃ o', s'.g.V.heap a = some o' ∧ 0 < o'.1.rc ∧ o'.1.rc + (cur'.rest.count .incImm : Int) ≤ B ∧
        s'.g.L.filter (fun e => decide (e.target = a)) = L₀) ∧
      tempEvSkips a (DecStepEv a s φ' cur cur') = [] := by
  obtain ⟨-, -, hstep⟩ := step
  rcases hstep with ⟨act, hr, hop⟩ | ⟨-, hφ', rfl, hpriv⟩
  · rw [DecStepEv.of_action hr]
    have hcnt : (cur.rest.count .incImm : Int) =
        (cur'.rest.count .incImm : Int) + (if act = .incImm then 1 else 0) := by
      rw [hr, List.count_cons]
      by_cases e : act = .incImm
      · subst e; simp
      · simp [e]
    have keep : act ≠ .incImm → φ' = .idle → s'.g.V.heap a = s.g.V.heap a →
        s'.g.L.filter (fun e => decide (e.target = a)) = s.g.L.filter (fun e => decide (e.target = a)) →
        act.ev a s φ' = [] →
        φ' = .idle ∧
          (∃ o', s'.g.V.heap a = some o' ∧ 0 < o'.1.rc ∧
            o'.1.rc + (cur'.rest.count .incImm : Int) ≤ B ∧
            s'.g.L.filter (fun e => decide (e.target = a)) = L₀) ∧
          tempEvSkips a (act.ev a s φ') = [] := by
      intro hne hφ' hH hLf hev
      simp only [hne, ite_false] at hcnt
      exact ⟨hφ', ⟨o, by rw [hH]; exact ho, hpos, by omega, by rw [hLf]; exact hL⟩, by rw [hev]; rfl⟩
    have kept : ∀ {ex : List Nat}, DecKeepsBut a cur ex c p s s' → a ∉ ex →
        s'.g.V.heap a = s.g.V.heap a ∧
          s'.g.L.filter (fun e => decide (e.target = a)) = s.g.L.filter (fun e => decide (e.target = a)) :=
      fun hk hn => by
        obtain ⟨-, -, hH, -, -, -, hLk⟩ := hk a List.mem_cons_self hn
        exact ⟨hH, hLk⟩
    cases act with
    | incImm =>
      obtain ⟨-, hφ', -, -, -, -, hc0, hp1, hE, -, hinc⟩ := hop
      simp only [ite_true] at hcnt
      have h1 : o.1.rc + 1 ≤ Layout.intMax := by omega
      obtain ⟨o₂, ho₂, hV', -, -⟩ := hinc
      rw [ho] at ho₂; cases ho₂
      have hrc : incRefN o.1.rc 1 = o.1.rc + 1 := by
        have := incRefN_st (n := 1) hpos (by decide) (by exact_mod_cast h1)
        rwa [Int.natCast_one] at this
      have hsk := incSkipped_one_pos hpos h1
      obtain ⟨o₃, -, ho₃, -, -, -, -, -, hL'⟩ := prim_incRefN (k := 1) (funext hc0)
        (funext fun q => by rw [hp1 q]; rfl) (Nat.le_refl 1) hE.1.toPrim
      rw [ho] at ho₃; cases ho₃
      refine ⟨hφ', ⟨_, by rw [hV']; exact LeanHeap.setRc_self' ho, ?_, ?_, ?_⟩, ?_⟩
      · show 0 < incRefN o.1.rc 1; rw [hrc]; omega
      · show incRefN o.1.rc 1 + _ ≤ B; rw [hrc]; omega
      · rw [hL', hsk, List.replicate_zero, List.append_nil]; exact hL
      · simp only [DecAct.ev, ho, tempEvSkips, TempEv.ofInc, hsk]
        split <;> rfl
    | incSkip =>
      obtain ⟨-, -, -, -, -, -, -, -, -, ⟨o₁, ho₁, h0⟩, -⟩ := hop
      rw [ho] at ho₁; cases ho₁
      have : Layout.rcSticky < 0 := by decide
      omega
    | incStale =>
      obtain ⟨-, -, -, -, -, -, -, -, hS⟩ := hop
      obtain ⟨o₁, ho₁, h0, -⟩ := hS.band
      rw [ho] at ho₁; cases ho₁
      omega
    | incCheck =>
      obtain ⟨-, hφ', -, -, -, -, hP, hrec⟩ := hop
      have hg := (hP.check_frame hrec).1
      exact keep nofun hφ' (by rw [hg]) (by rw [hg]) rfl
    | incLand =>
      obtain ⟨-, -, -, -, -, -, -, -, hland⟩ := hop
      obtain ⟨-, -, -, ⟨o₁, ho₁, h0, -⟩, -⟩ := hland
      rw [ho] at ho₁; cases ho₁
      omega
    | decWhole site =>
      obtain ⟨-, hφ', -, -, -, -, hc, hp, hE, o₁, rc', ho₁, hd, -, hH⟩ := hop
      rw [ho] at ho₁; cases ho₁
      obtain ⟨h1, rfl⟩ := decRef_pos hpos hd
      simp at hcnt
      have hL' := PrimX.decWhole hE.1 hc hp ho hd hH
      have hte : tempEntry a o.1.rc false = [] := by
        rw [tempEntry_dec a hd]; simp [show o.1.rc - 1 ≠ o.1.rc by omega]
      refine ⟨hφ', ⟨_, by rw [hH]; exact LeanHeap.setRc_self' ho, by show 0 < o.1.rc - 1; omega,
        by show o.1.rc - 1 + _ ≤ B; omega, by rw [hL', hte, List.append_nil]; exact hL⟩, ?_⟩
      simp [DecAct.ev, ho, tempEvSkips, tempEvEntry, hte]
    | relCheck site =>
      obtain ⟨⟨rcT, -, -, hrel⟩, -⟩ := hop
      cases hrel with
      | check _ _ _ obj obs _ _ hi =>
        rw [ho] at obj; cases obj
        omega
    | relLand =>
      obtain ⟨⟨rcT, hφ₀, -, -⟩, -⟩ := hop
      rw [hφ] at hφ₀; cases hφ₀
    | accAlloc =>
      obtain ⟨-, hφ', -, -, -, -, hk, -⟩ := hop
      obtain ⟨hH, hLk⟩ := kept hk List.not_mem_nil
      exact keep nofun hφ' hH hLk rfl
    | zeroAlloc =>
      obtain ⟨-, hφ', -, -, -, -, hk, -⟩ := hop
      obtain ⟨hH, hLk⟩ := kept hk List.not_mem_nil
      exact keep nofun hφ' hH hLk rfl
    | adoptPair site =>
      cases site with
      | basecaseLt =>
        obtain ⟨-, hφ', -, -, -, -, q, z, h, -, -, -, hq, -, hadopt, -⟩ := hop
        have hqa : a ≠ q := fun e => hq (e ▸ List.mem_cons_self)
        exact keep nofun hφ' (hadopt.facts.2.2.2 a hqa) (by rw [hadopt.1.kept.1]) rfl
      | chunksLoop =>
        obtain ⟨-, hφ', -, -, -, -, q, r, h, -, -, -, hq, -, hadopt, -⟩ := hop
        have hqa : a ≠ q := fun e => hq (e ▸ List.mem_cons_self)
        exact keep nofun hφ' (hadopt.facts.2.2.2 a hqa) (by rw [hadopt.1.kept.1]) rfl
    | retirePair =>
      obtain ⟨-, hφ', -, -, -, hA, site, q, m, o', -, -, hqa, hq, -, -, hq', -, -⟩ := hop
      exact keep nofun hφ' ((AllocStep.retire_facts hA hq hq').2.2 a (Ne.symm hqa))
        (by rw [hA.kept.1]) rfl
    | freePair =>
      obtain ⟨-, hφ', -, -, -, -, -, -, -, -, hk, -⟩ := hop
      obtain ⟨hH, hLk⟩ := kept hk List.not_mem_nil
      exact keep nofun hφ' hH hLk rfl
    | zeroInc =>
      obtain ⟨-, hφ', -, -, -, -, -, z, o', -, hza, hk, -⟩ := hop
      obtain ⟨hH, hLk⟩ := kept hk fun h => hza (List.mem_singleton.1 h).symm
      exact keep nofun hφ' hH hLk rfl
    | zeroDecSlot =>
      obtain ⟨-, hφ', -, -, -, -, -, z, o', -, hza, hk, -⟩ := hop
      obtain ⟨hH, hLk⟩ := kept hk fun h => hza (List.mem_singleton.1 h).symm
      exact keep nofun hφ' hH hLk rfl
    | zeroDecProj =>
      obtain ⟨-, hφ', -, -, -, -, -, -, z, o', -, hza, hk, -⟩ := hop
      obtain ⟨hH, hLk⟩ := kept hk fun h => hza (List.mem_singleton.1 h).symm
      exact keep nofun hφ' hH hLk rfl
    | fillAlloc n =>
      obtain ⟨-, hφ', -, -, -, -, hk, -⟩ := hop
      obtain ⟨hH, hLk⟩ := kept hk List.not_mem_nil
      exact keep nofun hφ' hH hLk rfl
    | fillStart =>
      obtain ⟨-, hφ', -, -, -, -, dst, n, -, -, hda, hk, -⟩ := hop
      obtain ⟨hH, hLk⟩ := kept hk fun h => hda (List.mem_singleton.1 h).symm
      exact keep nofun hφ' hH hLk rfl
    | fillStore =>
      obtain ⟨-, hφ', -, -, -, dst, n, d, -, -, -, -, hda, hk, -⟩ := hop
      obtain ⟨hH, hLk⟩ := kept hk fun h => hda (List.mem_singleton.1 h).symm
      exact keep nofun hφ' hH hLk rfl
    | fillFinish =>
      obtain ⟨-, hφ', -, -, -, -, -, dst, n, -, -, hda, hk, -⟩ := hop
      obtain ⟨hH, hLk⟩ := kept hk fun h => hda (List.mem_singleton.1 h).symm
      exact keep nofun hφ' hH hLk rfl
  · obtain ⟨-, -, -, -, -, hk, -, -⟩ := hpriv
    obtain ⟨-, -, hH, -, -, -, hLk⟩ := hk a List.mem_cons_self List.not_mem_nil
    exact ⟨hφ', ⟨o, by rw [hH]; exact ho, hpos, hle, by rw [hLk]; exact hL⟩,
      by rw [DecStepEv.of_same]; rfl⟩

end Step

/-! ## The run -/

section Run

variable {Ψ : RetPolicy} {Q₀ Q : Nat → Prop} {tid a : Nat} {hf : Nat → Nat} {B : Int}
  {L₀ : List InFlight}

/-- **A sequential spine from an idle cut where `a` is at a positive
count**, its count plus the whole increments still to come at most `B`,
itself at most `Layout.intMax`: at every cut after it `a` is at a
positive count with the ledger entries `L₀`, and the log-carrying spine
(`DecProvOn`) appends no skip on `a`. -/
theorem DecTraceOn.seq_noSkips_of {W : List Nat} {x xₑ : PhaseR × DecCursor} {s : RunState}
    {tr : List RunStep}
    (h : GRunS.SeqOn A Ψ (PhaseR × DecCursor) (DecOwnE A Ψ Q₀ Q tid a hf) (DecEnvE tid) Q
      (fun _ => False) tid hf W x s tr xₑ)
    (hseq : ∀ st ∈ tr, st.own = true) (hB : B ≤ Layout.intMax) (hφ : x.1 = .idle) {o : Obj}
    (ho : s.g.V.heap a = some o) (hpos : 0 < o.1.rc)
    (hle : o.1.rc + (x.2.rest.count .incImm : Int) ≤ B)
    (hL : s.g.L.filter (fun e => decide (e.target = a)) = L₀) (log : List TempEv) :
    (∀ k, ∃ o', (RunStep.last s (tr.take k)).g.V.heap a = some o' ∧ 0 < o'.1.rc ∧
      (RunStep.last s (tr.take k)).g.L.filter (fun e => decide (e.target = a)) = L₀) ∧
    ∃ logR, DecProvOn A Ψ Q₀ Q tid hf a W (x.1, x.2, log) s tr (xₑ.1, xₑ.2, log ++ logR) ∧
      tempEvSkips a logR = [] := by
  induction h generalizing o log with
  | done W x s =>
    refine ⟨fun k => ⟨o, ?_⟩, [], ?_, rfl⟩
    · simp only [List.take_nil, RunStep.last]; exact ⟨ho, hpos, hL⟩
    · rw [List.append_nil]; exact .done _ _ _
  | @own W x x₁ xₑ c p s s₁ tr step seqCheck seqWriter seqSlot _ ih =>
    obtain ⟨φ, cur⟩ := x
    obtain ⟨φ₁, cur₁⟩ := x₁
    obtain ⟨hφ₁, ⟨o₁, ho₁, hpos₁, hle₁, hL₁⟩, hev⟩ :=
      DecOwnE.unshared_step step hB hφ ho hpos hle hL
    obtain ⟨hk, logR, hp, hsk⟩ := ih (fun st hst => hseq st (List.mem_cons_of_mem _ hst)) hφ₁ ho₁
      hpos₁ hle₁ hL₁ (log ++ DecStepEv a s φ₁ cur cur₁)
    refine ⟨fun k => ?_, DecStepEv a s φ₁ cur cur₁ ++ logR, ?_, ?_⟩
    · cases k with
      | zero => exact ⟨o, ho, hpos, hL⟩
      | succ k => exact hk k
    · rw [← List.append_assoc]
      exact .own ⟨step, rfl⟩ seqCheck seqWriter seqSlot hp
    · simp only [tempEvSkips, List.flatMap_append] at hev hsk ⊢
      rw [hev, hsk]; rfl
  | env step frame _ ih =>
    exact absurd (hseq _ List.mem_cons_self) nofun

/-- **The decimal split path from a positive count, sequentially, logs
no skip on `a`**, at any reading `Q₀` of the call's own edges: a
`DecTraceOn` trace whose steps are all the call's, from an entry where
`a`'s count is positive and within `TempSafeRc`, keeps `a` at a positive
count and its ledger entries as they were at every cut, and the log of
its matched actions (`DecProv`) records no skip entry on `a`. At a
`Q₀` holding of `a` no such trace exists (module docstring). -/
theorem DecTraceOn.seq_noSkips {x r : Nat} {s₀ : RunState} {tr : List RunStep}
    {word : List DecAct} (hg : DecTraceOn A Ψ Q₀ Q tid hf a x r s₀ tr word)
    (hseq : ∀ st ∈ tr, st.own = true) {o₀ : Obj} (ho₀ : s₀.g.V.heap a = some o₀)
    (hpos : 0 < o₀.1.rc) (hsafe : TempSafeRc o₀.1.rc) :
    (∀ k, ∃ o, (RunStep.last s₀ (tr.take k)).g.V.heap a = some o ∧ 0 < o.1.rc ∧
      (RunStep.last s₀ (tr.take k)).g.L.filter (fun e => decide (e.target = a)) =
        s₀.g.L.filter (fun e => decide (e.target = a))) ∧
    ∃ log, DecProv A Ψ Q₀ Q tid hf a s₀ tr word log ∧ tempEvSkips a log = [] := by
  obtain ⟨-, hx, hs, -⟩ := hg
  have hw := hx.count_incImm
  have h30 : o₀.1.rc ≤ 2 ^ 30 := by
    have : Layout.rcSticky < 0 := by decide
    unfold TempSafeRc at hsafe; omega
  have hI : Layout.intMax = 2 ^ 31 - 1 := rfl
  obtain ⟨hk, logR, hp, hsk⟩ := DecTraceOn.seq_noSkips_of (B := o₀.1.rc + 66) hs hseq
    (by rw [hI]; omega) rfl ho₀ hpos (by simp only [DecCursor.start]; omega) rfl []
  exact ⟨hk, logR, hp, hsk⟩

/-- **The decimal split path from an unshared entry, sequentially, logs
no skip on `a`**: `DecTraceOn.seq_noSkips` at the lent reading
`Q₀ = fun b => Q b ∧ b ≠ a`, the call's own edges reading `a` as lent. -/
theorem DecTraceOn.unshared_noSkips {x r : Nat} {s₀ : RunState} {tr : List RunStep}
    {word : List DecAct} (hg : DecTraceOn A Ψ (fun b => Q b ∧ b ≠ a) Q tid hf a x r s₀ tr word)
    (hseq : ∀ st ∈ tr, st.own = true) {o₀ : Obj} (ho₀ : s₀.g.V.heap a = some o₀)
    (hpos : 0 < o₀.1.rc) (hsafe : TempSafeRc o₀.1.rc) :
    (∀ k, ∃ o, (RunStep.last s₀ (tr.take k)).g.V.heap a = some o ∧ 0 < o.1.rc ∧
      (RunStep.last s₀ (tr.take k)).g.L.filter (fun e => decide (e.target = a)) =
        s₀.g.L.filter (fun e => decide (e.target = a))) ∧
    ∃ log, DecProv A Ψ (fun b => Q b ∧ b ≠ a) Q tid hf a s₀ tr word log ∧ tempEvSkips a log = [] :=
  hg.seq_noSkips hseq ho₀ hpos hsafe

/-- **A log with no skip on `a` is signed** (`DecSign`): the skipped
retains and drops both 0, no residue, the final ledger the rest. -/
theorem DecSign.of_noSkips {a : Nat} {s₀ : RunState} {tr : List RunStep} {log : List TempEv}
    (hsk : tempEvSkips a log = []) : DecSign a s₀ tr log := by
  have hd := DropsSkip.of_noInc (a := a) (l := log) (by rw [hsk]; nofun)
  refine ⟨SkipsOrdered.of_dropsSkip hd, ?_, (RunStep.last s₀ tr).g.L, ?_, ?_, ?_⟩ <;>
    simp [hsk, ledgerAt, GState.Inv]

/-- **The split path's sign from an unshared entry, sequentially**: the
log of `DecTraceOn.unshared_noSkips` signed (`DecSign`), with no skip
logged: the skipped retains and drops both 0, no residue, the final
ledger the rest. -/
theorem DecTraceOn.unshared_sign {x r : Nat} {s₀ : RunState} {tr : List RunStep}
    {word : List DecAct} (hg : DecTraceOn A Ψ (fun b => Q b ∧ b ≠ a) Q tid hf a x r s₀ tr word)
    (hseq : ∀ st ∈ tr, st.own = true) {o₀ : Obj} (ho₀ : s₀.g.V.heap a = some o₀)
    (hpos : 0 < o₀.1.rc) (hsafe : TempSafeRc o₀.1.rc) :
    ∃ log, DecProv A Ψ (fun b => Q b ∧ b ≠ a) Q tid hf a s₀ tr word log ∧
      tempEvSkips a log = [] ∧ DecSign a s₀ tr log := by
  obtain ⟨-, log, hp, hsk⟩ := hg.unshared_noSkips hseq ho₀ hpos hsafe
  exact ⟨log, hp, hsk, DecSign.of_noSkips hsk⟩

end Run

/-! ## Among the other threads' steps -/

section Env

variable {Ψ : RetPolicy} {Q P : Nat → Prop} {tid a : Nat} {hf : Nat → Nat} {B : Int}

/-- **Another thread's step leaves `a` alone where the caller lends it
at a positive count**, from a state of the discipline: `a` is the call's
to reach (the caller's reference, `0 < hf a`) and unshared, so the
discipline's `threadLocal` puts it out of the other threads' reach
(`OtherStepP.callAccessible_unshared`, through `OtherStepT.legacy`); a
writer's checked landing changes only a shared count (`WriterLand.facts`). -/
theorem OtherStepT.unshared_keep {W : List Nat} {t : Nat} {c p : Nat → Nat} {s s' : RunState}
    (h : OtherStepT A Ψ Q P t (· ∈ W) hf c p s s') (hd : DisciplineS Q P hf W s)
    (hhf : 0 < hf a) {o : Obj} (ho : s.g.V.heap a = some o) (hpos : 0 < o.1.rc) :
    s'.g.V.heap a = s.g.V.heap a := by
  have hu : isUnshared o.1.rc = true := by simp [isUnshared, hpos]
  have hca : ∀ s₁ : RunState, CallAccessible hf s₁ a := fun _ => .root (.inl (by omega))
  have hkeep : ∀ w : EdgeWriter, w.dst ∈ W → s'.g.pend.count (.writer w) = s.g.pend.count (.writer w) :=
    fun w hw => h.callWriters w hw
  have hwf : ∀ w ∈ s.g.writers, w.dst ∉ s.g.D ∧ ¬ s.g.Reserved w.dst := fun w hw =>
    ⟨(hd.pendingEdge.wf w hw).notD, (hd.pendingEdge.wf w hw).notReserved⟩
  rcases h.legacy hwf with hP | ⟨s₂, hP₁, hP₂, t', b, he⟩ | ⟨t', w, b, k, -, hl⟩
  · exact hP.callAccessible_unshared hd hkeep (hca s) ho hu
  · have hc : ∀ w : EdgeWriter, s'.g.pend.count (.writer w) = s₂.g.pend.count (.writer w) := fun w => by
      rw [he, List.count_erase]; simp
    have hk₁ : ∀ w : EdgeWriter, w.dst ∈ W → s₂.g.pend.count (.writer w) = s.g.pend.count (.writer w) :=
      fun w hw => by rw [← hc w]; exact hkeep w hw
    have hd₂ := (hd.otherStepP hP₁ hk₁).2.1
    have e₁ := hP₁.callAccessible_unshared hd hk₁ (hca s) ho hu
    have ho₂ : s₂.g.V.heap a = some o := by rw [e₁]; exact ho
    rw [hP₂.callAccessible_unshared hd₂ (fun w _ => hc w) (hca s₂) ho₂ hu, e₁]
  · obtain ⟨hne, hat, -⟩ := hl.facts
    by_cases hx : a = b
    · subst hx
      obtain ⟨-, hneg, -⟩ := hat o ho
      omega
    · exact hne a hx

/-- **A spine among the other threads' steps, from an idle cut of the
discipline where the caller lends `a` at a positive count**, its count
plus the whole increments still to come at most `B`, itself at most
`Layout.intMax`, the call's own edges reading `a` as lent: at every cut
after it `a` is at a positive count, and the log-carrying spine
(`DecProvOn`) appends no skip on `a`. The discipline is carried by the
call's edges (`SeqR.own_disc`, whose lent premise is `0 < hf a`) and the
other threads' (`DisciplineS.otherStepT`); the other threads' edges keep
`a` (`OtherStepT.unshared_keep`) and the cursor. -/
theorem DecTraceOn.env_noSkips_of {W : List Nat} {x xₑ : PhaseR × DecCursor} {s : RunState}
    {tr : List RunStep}
    (h : GRunS.SeqOn A Ψ (PhaseR × DecCursor) (DecOwnE A Ψ (fun b => Q b ∧ b ≠ a) Q tid a hf)
      (DecEnvE tid) Q (fun _ => False) tid hf W x s tr xₑ)
    (hd : DisciplineS Q (fun _ => False) hf W s) (hhf : 0 < hf a) (hB : B ≤ Layout.intMax)
    (hφ : x.1 = .idle) {o : Obj} (ho : s.g.V.heap a = some o) (hpos : 0 < o.1.rc)
    (hle : o.1.rc + (x.2.rest.count .incImm : Int) ≤ B) (log : List TempEv) :
    (∀ k, ∃ o', (RunStep.last s (tr.take k)).g.V.heap a = some o' ∧ 0 < o'.1.rc) ∧
    ∃ logR, DecProvOn A Ψ (fun b => Q b ∧ b ≠ a) Q tid hf a W (x.1, x.2, log) s tr
        (xₑ.1, xₑ.2, log ++ logR) ∧ tempEvSkips a logR = [] := by
  induction h generalizing o log with
  | done W x s =>
    refine ⟨fun k => ⟨o, ?_⟩, [], ?_, rfl⟩
    · simp only [List.take_nil, RunStep.last]; exact ⟨ho, hpos⟩
    · rw [List.append_nil]; exact .done _ _ _
  | @own W x x₁ xₑ c p s s₁ tr step seqCheck seqWriter seqSlot _ ih =>
    obtain ⟨φ, cur⟩ := x
    obtain ⟨φ₁, cur₁⟩ := x₁
    obtain ⟨hφ₁, ⟨o₁, ho₁, hpos₁, hle₁, -⟩, hev⟩ :=
      DecOwnE.unshared_step (L₀ := s.g.L.filter fun e => decide (e.target = a)) step hB hφ ho
        hpos hle rfl
    have hd₁ := SeqR.own_disc step.1 hd (fun _ hb => hb.1) fun b hb hn => by
      have e : b = a := Classical.byContradiction fun e => hn ⟨hb, e⟩
      subst e; exact hhf
    obtain ⟨hk, logR, hp, hsk⟩ := ih hd₁ hφ₁ ho₁ hpos₁ hle₁ (log ++ DecStepEv a s φ₁ cur cur₁)
    refine ⟨fun k => ?_, DecStepEv a s φ₁ cur cur₁ ++ logR, ?_, ?_⟩
    · cases k with
      | zero => exact ⟨o, ho, hpos⟩
      | succ k => exact hk k
    · rw [← List.append_assoc]
      exact .own ⟨step, rfl⟩ seqCheck seqWriter seqSlot hp
    · simp only [tempEvSkips, List.flatMap_append] at hev hsk ⊢
      rw [hev, hsk]; rfl
  | @env W x x₁ xₑ c p s s₁ tr step frame _ ih =>
    have hH := step.unshared_keep hd hhf ho hpos
    have hφ₁ : x₁.1 = .idle := by rw [frame.1.1]; exact hφ
    have hle₁ : o.1.rc + (x₁.2.rest.count .incImm : Int) ≤ B := by rw [frame.2]; exact hle
    obtain ⟨hk, logR, hp, hsk⟩ := ih (hd.otherStepT step) hφ₁ (by rw [hH]; exact ho) hpos hle₁ log
    refine ⟨fun k => ?_, logR, .env (φ₁ := (x₁.1, x₁.2, log)) step ⟨frame, rfl⟩ hp, hsk⟩
    cases k with
    | zero => exact ⟨o, ho, hpos⟩
    | succ k => exact hk k

/-- **The decimal split path's sign from an unshared entry, among the
other threads' steps**: a `DecTraceOn` trace at the lent reading
`Q₀ = fun b => Q b ∧ b ≠ a`, its steps the call's and the other
threads', from a state of the discipline at no writer of the call's
where the caller holds a reference to `a` (`0 < hf a`) and `a`'s count
is positive and within `TempSafeRc`: at every cut `a` is present at a
positive count, and the log of its matched actions (`DecProv`) records
no skip entry on `a`, so its sign (`DecSign`) has no skipped retain or
drop and no residue. It claims the positive count and the sign, not the
ledger: that the ledger's entries on `a` stay as they were is claimed
only for traces without other threads' steps (`OtherStepT`), by
`DecTraceOn.unshared_noSkips`. -/
theorem DecTraceOn.unshared_sign_env {x r : Nat} {s₀ : RunState} {tr : List RunStep}
    {word : List DecAct} (hg : DecTraceOn A Ψ (fun b => Q b ∧ b ≠ a) Q tid hf a x r s₀ tr word)
    (hd : DisciplineS Q (fun _ => False) hf [] s₀) (hhf : 0 < hf a) {o₀ : Obj}
    (ho₀ : s₀.g.V.heap a = some o₀) (hpos : 0 < o₀.1.rc) (hsafe : TempSafeRc o₀.1.rc) :
    (∀ k, ∃ o, (RunStep.last s₀ (tr.take k)).g.V.heap a = some o ∧ 0 < o.1.rc) ∧
    ∃ log, DecProv A Ψ (fun b => Q b ∧ b ≠ a) Q tid hf a s₀ tr word log ∧
      tempEvSkips a log = [] ∧ DecSign a s₀ tr log := by
  obtain ⟨-, hx, hs, -⟩ := hg
  have hw := hx.count_incImm
  have h30 : o₀.1.rc ≤ 2 ^ 30 := by
    have : Layout.rcSticky < 0 := by decide
    unfold TempSafeRc at hsafe; omega
  have hI : Layout.intMax = 2 ^ 31 - 1 := rfl
  obtain ⟨hk, logR, hp, hsk⟩ := DecTraceOn.env_noSkips_of (B := o₀.1.rc + 66) hs hd hhf
    (by rw [hI]; omega) rfl ho₀ hpos (by simp only [DecCursor.start]; omega) []
  exact ⟨hk, logR, hp, hsk, DecSign.of_noSkips hsk⟩

end Env

end LeanObjectModel
