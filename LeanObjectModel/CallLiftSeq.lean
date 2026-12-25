/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.MarkSolo

/-!
# The lifted run of a sequential observation, its marks included (S2)

A sequential execution, its own ref exchanges admitted
(`CallEvent.SeqX`: no other threads' event, each mark returning as
`lean_mark_mt` does alone), has a lifted run with no other threads' step
(`ILifts.traceSeq`), under what the lift asks (`ILifts`): each operation
lifted where it runs (`CallStep.liftOwnIn`), each exchange the call's
own step (`RefSwapEffect.ownStepPut` or `RefSwapEffect.ownRefUpd`, at `ILifts`' exchange domain, `RefSwapDom`), each mark the call's own walk alone
(`MarkSegment.soloRun`), from the lifted state before it, whose
`MarkSet` is outside the own steps' `Q₀` by `ILifts`' mark domain
(`MarkDom`) and private by the discipline (`Discipline.markPrivate`:
the call's thread holds it alone, `RunState.ThreadLocal`, and no
marking reserves it, `Discipline.reserved`). The walk's end is the
event's view and bytes: a marking's writes are determined by the
objects it marks (`MarkWrites.unique`), and on the fast path it writes
and requests nothing (`MarkRun.reqs_of_skip`).
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile} {Ψ : RetPolicy}

/-- **A marking's writes are determined by the objects it marks**: two
writes of the counts of the same live objects, from the same view and
bytes, leave the same view and bytes (the heap by `LeanHeap.markRc`;
each byte of a count word by its `rcBytes`, every other byte kept). -/
theorem MarkWrites.unique {M M' : List Nat} {f : Int → Int} {V V₁ V₂ : AllocView}
    {rd rd₁ rd₂ : ByteReader} (hmem : ∀ c, c ∈ M ↔ c ∈ M') (hlive : ∀ c ∈ M, V.heap.Live c)
    (h₁ : MarkWrites M f V rd V₁ rd₁) (h₂ : MarkWrites M' f V rd V₂ rd₂) : V₁ = V₂ ∧ rd₁ = rd₂ := by
  have h₂ := MarkWrites.congr (fun c => (hmem c).symm) h₂
  refine ⟨h₁.1.trans h₂.1.symm, funext fun x => ?_⟩
  by_cases hx : ∀ c ∈ M, x < c ∨ c + 4 ≤ x
  · rw [h₁.2.1 x hx, h₂.2.1 x hx]
  · obtain ⟨c, hc⟩ := Classical.not_forall.mp hx
    have hcM : c ∈ M := Classical.byContradiction fun h => hc fun h' => absurd h' h
    have hcx : ¬ (x < c ∨ c + 4 ≤ x) := fun h => hc fun _ => h
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp (hlive c hcM)
    have hi : x - c < (rcBytes (f o.1.rc)).length := by rw [rcBytes_length]; omega
    have e : x = c + (x - c) := by omega
    rw [e, h₁.2.2 c hcM o ho _ hi, h₂.2.2 c hcM o ho _ hi]

/-- **On the fast path the walk requests nothing**: a finished walk from
a tagged scalar, or from an object whose count it rejects, skips its
root and stops, with no request. -/
theorem MarkRun.reqs_of_skip {P : Int → Bool} {f : Int → Int} {H : LeanHeap} {w : Nat}
    {t : MarkWalk} (hrun : MarkRun P f (.start H w) t) (hte : t.todo = [])
    (hs : IsScalar w ∨ ∃ o, H w = some o ∧ P o.1.rc = false) : t.reqs = [] := by
  cases hrun with
  | refl => simp [MarkWalk.start] at hte
  | step hst hrun =>
    cases hst with
    | skip ht _ =>
      simp only [MarkWalk.start, List.cons.injEq] at ht
      obtain ⟨rfl, rfl⟩ := ht
      cases hrun with
      | refl => rfl
      | step hst' _ =>
        cases hst' with
        | skip h _ => simp at h
        | mark h _ _ _ => simp at h
    | mark ht hns ho hp =>
      simp only [MarkWalk.start, List.cons.injEq] at ht
      obtain ⟨rfl, rfl⟩ := ht
      rcases hs with hs | ⟨o', ho', hp'⟩
      · exact absurd hs hns
      · simp only [MarkWalk.start] at ho
        rw [ho'] at ho; cases ho; rw [hp] at hp'; cases hp'

/-- **What an idle call's marking of an object it holds reaches is
private**, from the discipline: each object of the `MarkSet` of a root
the call or its caller's frame holds is reached by the call
(`MarkReach.callAccessible`) and unshared, so the call's thread holds it
alone (`RunState.ThreadLocal`: no other thread's reference, no deletion
and no operation in flight reaches it), and no marking reserves it
(`Discipline.reserved`, the call's own marking idle). -/
theorem Discipline.markPrivate {Q : Nat → Prop} {hf : Nat → Nat} {u : RunState} {r : Nat}
    {M : List Nat} (hd : Discipline Q hf u) (hidle : u.g.CallIdle) (hm : 0 < u.mine r + hf r)
    (hM : MarkSet isUnshared u.g.V.heap r M) :
    ∀ x ∈ M, ¬ u.g.Reserved x ∧ ¬ OtherAccessible hf u x ∧ ¬ DelAccess u x ∧ ¬ u.g.PendReach x := by
  intro x hx
  have hmr := hM.sound x hx
  have hca := MarkReach.callAccessible hd hm hmr
  obtain ⟨o, ho, hu⟩ := hmr.live
  have htl := hd.threadLocal x o hca ho hu
  exact ⟨fun hr => (hd.reserved x hr).1 (hidle.not_callReserved x) hca.visible,
    fun h => htl.1 h.accessible, htl.2, fun hp => htl.1 (hp.accessible hd.pendWF hd.committed)⟩

/-- **The call's own `lean_mark_mt(r)` of a private object, run alone,
is a mark segment with no other threads' step** (`MarkSegment.solo`,
with its run): the segment's start, iterations and finish are a run of
the call's own steps alone. -/
theorem MarkSegment.soloRun {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {u₀ : RunState} {r : Nat} {o : Obj}
    {M : List Nat} {t : MarkWalk} (hd : Discipline Q hf u₀) (hl : u₀.Laid A hf)
    (hidle : u₀.g.CallIdle) (ho : u₀.g.V.heap r = some o) (hu : isUnshared o.1.rc = true)
    (hm : 0 < u₀.mine r + hf r) (hpre : MarkMtPre r u₀.g.V)
    (hMs : MarkSet isUnshared u₀.g.V.heap r M)
    (hQ : ∀ x ∈ M, ¬ Q₀ x) (hR : ∀ x ∈ M, ¬ u₀.g.Reserved x)
    (hOA : ∀ x ∈ M, ¬ OtherAccessible hf u₀ x) (hDA : ∀ x ∈ M, ¬ DelAccess u₀ x)
    (hPR : ∀ x ∈ M, ¬ u₀.g.PendReach x)
    (ht : MarkRun isUnshared markMtRc (.start u₀.g.V.heap r) t) (hte : t.todo = []) :
    ∃ (V : AllocView) (rd : ByteReader) (K : List InFlight),
      MarkSegment A Ψ Q₀ Q hf r t.reqs u₀
        { u₀ with g := { u₀.g with V := V, rd := rd, L := u₀.g.L ++ K } } ∧
      (∃ c p, GRun (OwnStepM A Ψ Q₀ Q hf) (fun _ _ _ _ => False) c p u₀
        { u₀ with g := { u₀.g with V := V, rd := rd, L := u₀.g.L ++ K } }) ∧
      MarkWrites M markMtRc u₀.g.V u₀.g.rd V rd ∧ ∀ e ∈ K, ∃ a d, e = .reset a d := by
  obtain ⟨c₄, p₄, s₁, V, rd, K, hrun, hfin, hrq, hW, S, -, rfl⟩ :=
    GRun.markSoloRun (Ψ := Ψ) hd hl hidle ho hm hMs hQ ht hte
  have hK := markResetLedger_resets (H := u₀.g.V.heap) (S := S) (held := u₀.g.held) (L := u₀.g.L)
    (M := t.done)
  have hrun' := hrun.mono (env' := OtherStep A Ψ Q hf) (fun _ _ _ _ h => h) fun _ _ _ _ h => h.elim
  have hst := OwnStepM.markStart_of_private (Ψ := Ψ) (Q₀ := Q₀) hd hl hidle ho hu hm hMs hpre
    fun x hx => ⟨hQ x hx, hOA x hx, hDA x hx, hR x hx, hPR x hx⟩
  refine ⟨V, rd, _, ⟨hidle, hidle, .inr ⟨_, _, _, _, _, _, u₀.markStart hf r M, s₁, hst,
    fun hi => ?_, ⟨u₀.markRecord hf r M, by simp [RunState.markStart], rfl, rfl⟩, hrun', hfin,
    hrq⟩⟩, ⟨_, _, .own hst ((hrun.mono (fun _ _ _ _ h => h.1) fun _ _ _ _ h => h).append
      (.own hfin (.done _)))⟩, hW, hK⟩
  have := hi (u₀.markRecord hf r M) (by simp [RunState.markStart])
  simp [RunState.markRecord] at this

section Seq

variable {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {E : RuntimeEnv A} {G : Nat → Prop}
  {Fin : RunState → CallState → Prop}

/-- **A lifted run of a sequential observation, with no other threads'
step** (`ILifts.trace` with the steps the observation takes built, not
asked): each operation lifted where it runs (`CallStep.liftOwnIn`), and
each mark the call's own walk alone from the lifted state before it
(`MarkSegment.soloRun`; on the fast path the segment that changes
nothing), its `MarkSet` outside `Q₀` by `ILifts`' mark domain and
private by the discipline (`Discipline.markPrivate`), its end the
event's view and bytes (`MarkWrites.unique`), and each exchange of a
reference the call's own step at `ILifts`' exchange domain
(`RefSwapDom`): an exchange on the atomic path (`RefSwapEffect.ownStepPut`)
or an in-place store on the single-threaded one
(`RefSwapEffect.ownRefUpd`). A sequential observation, its exchanges admitted, has
no other threads' event (`CallEvent.SeqX`). -/
theorem ILifts.traceSeq (hQ₀ : ∀ a, Q₀ a → Q a) (hM : ∀ a, Q a → ¬ Q₀ a → 0 < hf a)
    {s : CallState} {evs : List CallEvent} {u : CallState} (h : IRun E G s evs u) :
    CallEvent.SeqX s evs → ∀ {σ : RunState}, ILifts A Ψ Q₀ Q hf G Fin σ s evs → σ.At s →
      Discipline Q hf σ → σ.Laid A hf → σ.g.TokensOK →
      ∃ τ, ILiftTrace A Ψ Q₀ Q hf σ s evs τ ∧
        ∃ c p, GRun (OwnStepM A Ψ Q₀ Q hf) (fun _ _ _ _ => False) c p σ τ := by
  induction h with
  | nil s => exact fun _ _ _ _ _ _ _ => ⟨_, .nil _ _, _, _, .done _⟩
  | @own s t u evs hs _ ih =>
    intro hseq σ hI hA hd hl ht
    obtain ⟨hidle, hdom, hk⟩ := hI
    have e := hA.eq_liftIn fun q => by have := hd.held_ge q; omega
    have ht₀ : (σ.liftIn [] s σ.g.raw σ.g.resv).g.TokensOK := by rw [e]; exact ht
    obtain ⟨K₂, hS, c, p, hr⟩ := CallStep.liftOwnIn (Q := Q₀) (hf := hf) (κ := σ) (K := [])
      hidle hA.raw hA.resv hA.nodup hs (by rw [e]; exact hd.mono hQ₀) (by rw [e]; exact hl) ht₀
      (by rw [e]; exact hdom)
    have hr₀ := hr (Qm := Q) (env := fun _ _ _ _ => False)
    rw [e, List.nil_append] at hr₀
    have hr' := hr₀.mono (env' := OtherStep A Ψ Q hf) (fun _ _ _ _ h => h) fun _ _ _ _ h => h.elim
    have hnd := hs.nodup_next hA.raw hA.resv hA.nodup ht₀
    have hd₁ := (hr'.callMut hd hQ₀ hM).1
    have hl₁ := hr'.laidMut hd hQ₀ hM hl
    have ht₁ := hr'.tokensMut hd hQ₀ hM hl ht
    obtain ⟨τ, htr, c', p', hrun⟩ :=
      ih hseq (hk K₂ hS hd₁ hl₁ ht₁) (hA.liftIn_next hnd) hd₁ hl₁ ht₁
    exact ⟨τ, .own hS hr₀ htr, _, _, hr₀.append hrun⟩
  | env _ _ => intro hseq; exact hseq.elim
  | @mark s u w reqs V rd evs hroot haddr hpre hfast hret _ ih =>
    intro hseq σ hI hA hd hl ht
    obtain ⟨⟨M, hMs, hW⟩, hseq'⟩ := hseq
    obtain ⟨hidle, hdom, hk⟩ := hI
    obtain ⟨tw, hrw, hte, hreqs, -⟩ := hret
    simp only [← hA.view, ← hA.bytes] at hMs hW hpre hfast hrw
    -- the segment and its run alone
    obtain ⟨σ', hS, hV, hrd, hr⟩ : ∃ σ', MarkSegment A Ψ Q₀ Q hf w reqs σ σ' ∧ σ'.g.V = V ∧
        σ'.g.rd = rd ∧ ∃ c p, GRun (OwnStepM A Ψ Q₀ Q hf) (fun _ _ _ _ => False) c p σ σ' := by
      by_cases hf' : IsScalar w ∨ ∃ o, σ.g.V.heap w = some o ∧ isUnshared o.1.rc = false
      · obtain ⟨hV, hrd⟩ := hfast hf'
        have hrq : reqs = [] := hreqs ▸ MarkRun.reqs_of_skip hrw hte hf'
        exact ⟨σ, ⟨hidle, hidle, .inl ⟨hf', haddr, rfl, hrq⟩⟩, hV.symm, hrd.symm, _, _, .done _⟩
      · have hns : ¬ IsScalar w := fun h => hf' (.inl h)
        obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp (hpre.1.resolve_left hns)
        have hu : isUnshared o.1.rc = true := by
          cases e : isUnshared o.1.rc
          · exact absurd (.inr ⟨o, ho, e⟩) hf'
          · rfl
        have hm : 0 < σ.mine w + hf w := by
          rw [hA.mine]; have := hroot.resolve_left hns; omega
        have hQ : ∀ x ∈ M, ¬ Q₀ x := (hdom.resolve_left hns) M hMs
        have hP := hd.markPrivate hidle hm hMs
        obtain ⟨V', rd', K, hS, hr, hW', -⟩ := MarkSegment.soloRun (Ψ := Ψ) (Q := Q) hd hl hidle ho hu hm
          hpre hMs hQ (fun x hx => (hP x hx).1) (fun x hx => (hP x hx).2.1)
          (fun x hx => (hP x hx).2.2.1) (fun x hx => (hP x hx).2.2.2) hrw hte
        obtain ⟨e1, e2⟩ := MarkWrites.unique (fun _ => Iff.rfl) (fun c hc => by
          obtain ⟨o, h, -⟩ := hMs.live hc; simp [LeanHeap.Live, h]) hW' hW
        rw [hreqs] at hS
        exact ⟨_, hS, e1, e2, hr⟩
    obtain ⟨c, p, hr'⟩ := MarkSegment.grun hS
    have hd' := (hr'.callMut hd hQ₀ hM).1
    have hl' := hr'.laidMut hd hQ₀ hM hl
    have ht' := hr'.tokensMut hd hQ₀ hM hl ht
    obtain ⟨τ, htr, c₂, p₂, hrun⟩ :=
      ih hseq' (hk σ' hS hV hrd hd' hl' ht') (MarkSegment.at hS hA hV hrd) hd' hl' ht'
    obtain ⟨c₁, p₁, hr₁⟩ := hr
    exact ⟨τ, .mark hS hV hrd htr, _, _, hr₁.append hrun⟩
  | @refSwap s t u k x evs hs _ ih =>
    intro hseq σ hI hA hd hl ht
    obtain ⟨hidle, hnQ, hnD, hst, hreach, hdom, hk⟩ := hI
    have hgo : ∀ {c p : Nat → Nat},
        GRun (OwnStepM A Ψ Q₀ Q hf) (fun _ _ _ _ => False) c p σ (σ.liftIn [] t σ.g.raw σ.g.resv) →
        ∃ τ, ILiftTrace A Ψ Q₀ Q hf (σ.liftIn [] t σ.g.raw σ.g.resv) t evs τ ∧
          ∃ c p, GRun (OwnStepM A Ψ Q₀ Q hf) (fun _ _ _ _ => False) c p σ τ := fun hr₀ => by
      have hr := hr₀.mono (env' := OtherStep A Ψ Q hf) (fun _ _ _ _ h => h) fun _ _ _ _ h => h.elim
      have hd' := (hr.callMut hd hQ₀ hM).1
      have hl' := hr.laidMut hd hQ₀ hM hl
      have ht' := hr.tokensMut hd hQ₀ hM hl ht
      obtain ⟨e1, e2⟩ := hs.lists
      obtain ⟨τ, htr, c, p, hrun⟩ := ih hseq (hk hd' hl' ht') (hA.liftIn_same e1 e2) hd' hl' ht'
      exact ⟨τ, htr, _, _, hr₀.append hrun⟩
    obtain ⟨o, b, ho, hb⟩ := hs.heap
    rw [← hA.view] at ho
    rcases Int.lt_or_le 0 o.1.rc with hrc' | hrc
    · -- the single-threaded path: the call's own in-place store into the ref (`OwnRefUpd`)
      obtain ⟨hauth, hkeep⟩ := (hdom o b ho hb).2 hrc'
      obtain ⟨c, p, o', hupd, hwk⟩ := hs.ownRefUpd hA hd hidle hnQ hnD hst hreach ho hrc'
        (fun b' hb' => by
          have e : b = b' := congrArg Prod.snd (Option.some.inj (hb.symm.trans hb'))
          subst e; exact hauth) hkeep
      obtain ⟨τ, htr, hrun⟩ := hgo (.own hupd.ownStepM (.done _))
      exact ⟨τ, .refSwapUpd hupd hwk htr, hrun⟩
    · -- the atomic path: the call's own exchange of the ref (`OwnRefx`)
      have hok : ∀ o' b', σ.g.V.heap x = some o' → t.view.heap x = some (o'.1, b') →
          RefSwapOK Ψ Q hf (fun y => b'.refs.count y) σ.g x o' b' := fun o' b' ho' hb' => by
        obtain rfl := Option.some.inj (ho.symm.trans ho')
        exact ((hdom o b' ho hb').1 hrc).1
      obtain ⟨o', b', hstep, hwk⟩ :=
        hs.ownStepPut hA hd hl hidle hnQ hnD hst hreach hok ((hdom o b ho hb).1 hrc).2
      obtain ⟨τ, htr, hrun⟩ := hgo (.own (.refx hstep) (.done _))
      exact ⟨τ, .refSwap hstep hwk htr, hrun⟩

end Seq

end LeanObjectModel
