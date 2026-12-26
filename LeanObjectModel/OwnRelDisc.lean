/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.OwnRel
public import LeanObjectModel.DisciplineS

/-!
# The call's release steps keep the discipline (OPSPLIT 3, OP3-5-REL-DISC)

The three arms of `OwnRel` (OP3-5 S1b, `LeanObjectModel/OwnRel.lean`) each
keep `DisciplineS`, as they are, with no premise beyond the discipline
before the step:
- `OwnRel.check_disc`: the check parks one of the call's references to
  its target in the record `.release tid a`. What the parked reference
  reaches is shared, off the deletion list and no marking's
  (`DisciplineS.reach_shared`): the target is shared (its count in the
  split band), the call reaches it with no marking of its own, and the
  shared closure carries sharedness along owning edges. So what
  `AccessibleS` may newly reach through the call's former reference (the
  target and its owning reach) is nothing unshared, and the
  operations' new reach (`PendReach`) nothing marked or reserved;
- `OwnRel.commit_disc`: the nonfinal landing is another thread's step as
  the rely models it (`OtherStepP`, a `PendStep.relCommit`), between the
  endpoints with their token predicates emptied
  (`OwnRel.commit_otherStepP`), so `DisciplineS.otherStepP` applies, the
  tokens then restored;
- `OwnRel.final_disc`: the final landing returns the record's reference
  to the call and then is the call's ordinary whole drop
  (`OwnStepS.prim` of `PrimX.decRefCold`, `OwnRel.final_ownStepSM`), so
  `DisciplineS.ownStepM` applies (`OwnRel.final_mut`).

Nothing here is trusted: theorems only.
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile}

/-- A count is shared (`isUnshared` false) exactly in the band above
`LEAN_RC_STUCK_ST` up to persistent `0`. -/
theorem isUnshared_eq_false_iff {rc : Int} :
    isUnshared rc = false ↔ Layout.rcStuckSt < rc ∧ rc ≤ 0 := by
  unfold isUnshared
  by_cases h1 : 0 < rc <;> by_cases h2 : rc ≤ Layout.rcStuckSt <;> simp [h1, h2] <;> omega

section Reach

variable {Q P : Nat → Prop} {hf : Nat → Nat} {W : List Nat} {s : RunState}

/-- **What owning edges reach from a shared root off the deletion list is
shared and off the deletion list**, when nothing it reaches is marked:
the shared closure (`GState.SharedClosed`) and `GlobalCount.owning_live`
along the edges. -/
theorem DisciplineS.reach_shared (hd : DisciplineS Q P hf W s) {a : Nat}
    (ha : ∃ o, s.g.V.heap a = some o ∧ isUnshared o.1.rc = false) (haD : a ∉ s.g.D)
    (hm : ∀ x, OwnedReach s.g.V.heap s.g.L (fun _ => True) (· = a) x → ¬ s.g.Marked x) {x : Nat}
    (hx : OwnedReach s.g.V.heap s.g.L (fun _ => True) (· = a) x) :
    (∃ o, s.g.V.heap x = some o ∧ isUnshared o.1.rc = false) ∧ x ∉ s.g.D := by
  induction hx with
  | root h => subst h; exact ⟨ha, haD⟩
  | @edge y x o hy ho hlt _ ih =>
    obtain ⟨⟨oy, hoy, hsy⟩, hyD⟩ := ih
    rw [ho] at hoy; cases hoy
    exact ⟨hd.sharedClosed y o x ho hsy hyD (hm y hy) hlt, (hd.inv.1.owning_live ho hlt).2⟩

/-- What the call reaches with no marking of its own is no marking's:
neither marked nor reserved. -/
theorem DisciplineS.callAccessible_public (hd : DisciplineS Q P hf W s) (idle : s.g.CallIdle)
    {x : Nat} (hx : CallAccessible hf s x) : ¬ s.g.Marked x ∧ ¬ s.g.Reserved x :=
  ⟨fun h => (hd.markedHidden x h).1 (idle.not_callReserved x) hx,
    fun h => (hd.reserved x h).1 (idle.not_callReserved x) (CallAccessible.visible hx)⟩

end Reach

/-! ## The check -/

section Check

variable {Q P : Nat → Prop} {hf : Nat → Nat} {W : List Nat}

/-- The call's release steps keep its get window token (`OwnRel`'s
`callWin`). -/
theorem OwnRel.callWin_eq {tid : Nat} {act : RelAct} {c p : Nat → Nat} {s s₁ : RunState}
    (h : OwnRel A tid hf W act c p s s₁) : s₁.callWin = s.callWin := by
  cases h <;> assumption

/-- **A release step of the call's runs with its window closed** before
and after it (`OwnRel`'s `noWin`, with its frame `callWin`). -/
theorem OwnRel.callWin_none {tid : Nat} {act : RelAct} {c p : Nat → Nat} {s s₁ : RunState}
    (h : OwnRel A tid hf W act c p s s₁) : s.callWin = none ∧ s₁.callWin = none := by
  have hnw : s.callWin = none := by cases h <;> assumption
  exact ⟨hnw, h.callWin_eq.trans hnw⟩

/-- The check's endpoint: the record pushed, one of the call's references
to `a` moved into it. -/
theorem OwnRel.check_eq {tid a : Nat} {rcT : Int} {c p : Nat → Nat} {s s₁ : RunState}
    (h : OwnRel A tid hf W (.check a rcT) c p s s₁) :
    s₁ = ⟨{ s.g with pend := .release tid a :: s.g.pend }, fun q => s.mine q - single a q,
      s.mineTok, s.hfTok, s.callWin⟩ := by
  cases h with
  | check _ _ _ _ _ _ _ _ V rd held L D dels raw resv marks pend _ mine _ _ _ mineTok hfTok callWin =>
    obtain ⟨⟨V₁, rd₁, held₁, L₁, D₁, dels₁, raw₁, resv₁, marks₁, pend₁⟩, m₁, mt₁, ht₁, cw₁⟩ := s₁
    simp only at V rd held L D dels raw resv marks pend mine mineTok hfTok callWin
    subst V rd held L D dels raw resv marks pend mine mineTok hfTok callWin
    rfl

/-- **An operation in flight's nodes are live**: one not lent by the call's
loan by `GState.PendRoot.live`; the call's own get window by its chain
(`Lender.WinOK`, whose `GState.ChainTo` keeps it off the deletion list). -/
theorem DisciplineS.node_notD {s : RunState} (hd : DisciplineS Q P hf W s) {op : PendingOp}
    (hop : op ∈ s.g.pend) {y : Nat} (hn : y ∈ op.nodes) : y ∉ s.g.D := by
  cases hcl : op.callLent with
  | false =>
    exact (GState.PendRoot.live (m := fun q => s.mine q + hf q) hd.inv.1 hd.pendWF
      (fun q => hd.committed q) (.inr (.inr ⟨op, hop, hcl, hn⟩))).elim
      (fun h1 => (hd.inv.1.held_live h1).1) And.right
  | true =>
    cases op with
    | refGet x w b l =>
      cases l with
      | call chain =>
        obtain ⟨-, -, -, -, -, hok, -⟩ := hd.pendWF.lender _ hop
        rcases hok with hok | ⟨e, -⟩ | ⟨chain', e, hch⟩
        · simp [Lender.OK] at hok
        · cases e
        · cases e
          rcases hch with rfl | hch
          · simp [PendingOp.nodes, Lender.nodes] at hn
          · exact hch.2.1 y hn
      | _ => simp [PendingOp.callLent] at hcl
    | _ => simp [PendingOp.callLent] at hcl

/-- **The check keeps `DisciplineS`**: the check parks the call's
reference to `a` only, and at its closed window (`OwnRel.callWin_none`) no
record lent by the call's loan is in flight (`DisciplineS.noCallLoan`), so
the call's window fields hold vacuously after it. -/
theorem OwnRel.check_disc {tid a : Nat} {rcT : Int} {c p : Nat → Nat} {s s₁ : RunState}
    (h : OwnRel A tid hf W (.check a rcT) c p s s₁) (hd : DisciplineS Q P hf W s) :
    DisciplineS Q P hf W s₁ := by
  have hna : ∀ x w b chain, .refGet x w b (.call chain) ∈ s.g.pend → chain.head?.getD x ≠ a :=
    fun _ _ _ _ hm => absurd (hd.noCallLoan h.callWin_none.1 _ hm) (by simp [PendingOp.callLent])
  obtain ⟨o, obj, obs, lo, hi⟩ := h.check_range
  have notD : a ∉ s.g.D := by cases h with | check _ _ notD => exact notD
  have owned1 : 1 ≤ s.mine a := h.check_mine_pos
  have access : CallAccessible hf s a := by cases h with | check _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ access => exact access
  have idle : s.g.CallIdle := h.idle.1
  have hph := h.check_pendHeld
  have hpwf := h.check_pendWF hd.pendWF
  have hinv := h.check_inv hd.inv
  have e := h.check_eq
  subst e
  -- the reach of the parked reference
  have hreachA : ∀ x, OwnedReach s.g.V.heap s.g.L (fun _ => True) (· = a) x → CallAccessible hf s x :=
    fun x hx => hx.trans_roots fun r hr => hr ▸ access
  have hpubA : ∀ x, OwnedReach s.g.V.heap s.g.L (fun _ => True) (· = a) x →
      ¬ s.g.Marked x ∧ ¬ s.g.Reserved x :=
    fun x hx => hd.callAccessible_public idle (hreachA x hx)
  have hshA : ∀ x, OwnedReach s.g.V.heap s.g.L (fun _ => True) (· = a) x →
      (∃ o, s.g.V.heap x = some o ∧ isUnshared o.1.rc = false) ∧ x ∉ s.g.D :=
    fun x hx => hd.reach_shared ⟨o, obj, isUnshared_eq_false_iff.mpr
      ⟨by have : Layout.rcStuckSt < Layout.rcStickyDrop := by decide
          omega, by omega⟩⟩ notD
      (fun y hy => (hpubA y hy).1) hx
  have hsingle : ∀ q, s.mine q - single a q + single a q = s.mine q := fun q => by
    by_cases e : q = a
    · subst e; simp only [single, ↓reduceIte]; omega
    · simp only [single, e, ↓reduceIte]; omega
  -- reaches after the check
  have hcall : ∀ x, CallAccessible hf ⟨{ s.g with pend := .release tid a :: s.g.pend },
      fun q => s.mine q - single a q, s.mineTok, s.hfTok, s.callWin⟩ x → CallAccessible hf s x :=
    fun x hx => OwnedReach.frame (fun _ o ho => ⟨o, ho, rfl⟩) (fun _ _ => rfl)
      (fun r hr => hr.imp_left fun h' => by simp only at h'; omega) hx
  have hvis : ∀ x, Visible hf ⟨{ s.g with pend := .release tid a :: s.g.pend },
      fun q => s.mine q - single a q, s.mineTok, s.hfTok, s.callWin⟩ x → Visible hf s x :=
    fun x hx => OwnedReach.frame (fun _ o ho => ⟨o, ho, rfl⟩) (fun _ _ => rfl)
      (fun r hr => hr.imp_left fun h' => by simp only at h'; omega) hx
  have hother : ∀ x, OtherAccessible hf ⟨{ s.g with pend := .release tid a :: s.g.pend },
      fun q => s.mine q - single a q, s.mineTok, s.hfTok, s.callWin⟩ x → OtherAccessible hf s x :=
    fun x hx => OwnedReach.frame (fun _ o ho => ⟨o, ho, rfl⟩) (fun _ _ => rfl)
      (fun r hr => hr.imp_left fun h' => by
        simp only [GState.parkedHeld] at h' ⊢
        have := hph r; have := hsingle r
        unfold GState.markHeld at h' ⊢
        dsimp only at *
        omega) hx
  have haccS : ∀ x, AccessibleS hf W ⟨{ s.g with pend := .release tid a :: s.g.pend },
      fun q => s.mine q - single a q, s.mineTok, s.hfTok, s.callWin⟩ x →
      AccessibleS hf W s x ∨ OwnedReach s.g.V.heap s.g.L (fun _ => True) (· = a) x := by
    intro x hx
    have hx' : OwnedReach s.g.V.heap s.g.L (fun _ => True) (fun r =>
        (s.mine r + s.g.callPark (· ∈ W) r + hf r < s.g.held r ∨
          (∃ o, s.g.V.heap r = some o ∧ o.1.rc = 0) ∧ r ∉ s.g.D) ∨ r = a) x :=
      OwnedReach.frame (fun _ o ho => ⟨o, ho, rfl⟩) (fun _ _ => rfl) (fun r hr => by
        by_cases e : r = a
        · exact .inr e
        · refine .inl (hr.imp_left fun h' => ?_)
          simp only [single, e, ↓reduceIte, Nat.sub_zero] at h'
          exact h') hx
    exact OwnedReach.or_roots hx'
  have hunsh : ∀ x o', s.g.V.heap x = some o' → isUnshared o'.1.rc = true →
      ¬ OwnedReach s.g.V.heap s.g.L (fun _ => True) (· = a) x := fun x o' ho' hu hx => by
    obtain ⟨⟨o'', ho'', hs⟩, -⟩ := hshA x hx
    rw [ho'] at ho''; cases ho''; rw [hu] at hs; cases hs
  exact {
    inv := hinv
    markHeld_le := fun q => by
      have := hd.markHeld_le q
      show s.mine q - single a q + hf q + s.g.markHeld q ≤ s.g.held q
      omega
    committed := fun q => by
      have := hd.committed q; have := hph q; have := hsingle q
      simp only [GState.markHeld] at *
      omega
    present := hd.present
    notDeleting := hd.notDeleting
    retained := fun b o hQ ho hn => by
      have := hd.retained b o hQ ho hn
      show OwnedReach ({ s.g with pend := .release tid a :: s.g.pend } : GState).logHeap.stable _ _ _ _
      have e : ({ s.g with pend := .release tid a :: s.g.pend } : GState).logHeap = s.g.logHeap :=
        funext fun y => by unfold GState.logHeap; rw [GState.getWin_cons (g := s.g) rfl rfl]
      rw [e]; exact this
    owned := fun b o' hQ ho' hu => by
      obtain ⟨h1, h2⟩ := hd.owned b o' hQ ho' hu
      exact ⟨fun hx => (haccS b hx).elim h1 (hunsh b o' ho' hu), h2⟩
    staleSource := fun y x hpos => (hd.staleSource y x hpos).imp_right fun hv hv' => hv (hvis y hv')
    deletions := ⟨hd.deletions.perm, hd.deletions.active, hd.deletions.queued, hd.deletions.kind,
      hd.deletions.packed⟩
    tokens := hd.tokens
    reserved := fun x hx => let h := hd.reserved x hx
      ⟨fun hc hv => h.1 hc (hvis x hv), h.2⟩
    marked := hd.marked
    reservedLive := hd.reservedLive
    disjoint := hd.disjoint
    reservedPrivate := fun x hx =>
      ⟨fun ho => (hd.reservedPrivate x hx).1 (hother x ho), (hd.reservedPrivate x hx).2⟩
    markedShared := hd.markedShared
    pendingEdge := ⟨hd.pendingEdge.ledger, hd.pendingEdge.dsts, fun w hw =>
      let h := hd.pendingEdge.wf w hw
      ⟨h.body, h.notD, h.notReserved, h.noStale, h.outNodup, h.out, h.held, h.rc, h.noNeg, h.srcClean,
        h.fill, h.lend⟩, fun w hw hv => hd.pendingEdge.hidden w hw (hvis _ hv)⟩
    markedHidden := fun x hx => let h := hd.markedHidden x hx
      ⟨fun hc hca => h.1 hc (hcall x hca), h.2.1, h.2.2.1, fun ho => h.2.2.2 (hother x ho)⟩
    callParked := fun q => idle.callParked_le (fun q => s.mine q - single a q + hf q) q
    callMark := hd.callMark
    callOne := hd.callOne
    pendWF := hpwf
    pendPublic := fun x hx => by
      have hx' : OwnedReach s.g.V.heap s.g.L (fun _ => True) (fun r => s.g.PendRoot r ∨ r = a) x :=
        OwnedReach.frame (fun _ o ho => ⟨o, ho, rfl⟩) (fun _ _ => rfl) (fun r hr => by
          by_cases e : r = a
          · exact .inr e
          · refine .inl ?_
            unfold GState.PendRoot at hr ⊢
            have := hph r
            simp only [single, e, ↓reduceIte, Nat.add_zero] at this
            rw [this] at hr
            rcases hr with hr | hr | ⟨op, hop, hcl, hn⟩
            · exact .inl hr
            · exact .inr (.inl (by simpa [GState.pendAcq, PendingOp.acquires] using hr))
            · rcases List.mem_cons.mp hop with rfl | hop
              · simp [PendingOp.nodes] at hn
              · exact .inr (.inr ⟨op, hop, hcl, hn⟩)) hx
      rcases OwnedReach.or_roots hx' with hx | hx
      · exact hd.pendPublic x hx
      · exact hpubA x hx
    ledgerWF := {
      bound := fun b o' ho' hU => by
        have hr : ({ s.g with pend := .release tid a :: s.g.pend } : GState).pendRel b =
            s.g.pendRel b + if b = a then 1 else 0 := by
          simp only [GState.pendRel, List.map_cons, List.sum_cons, PendingOp.releases]
          omega
        rw [hr]
        by_cases e : b = a
        · subst e
          have ho'' : o' = o := by
            have : s.g.V.heap b = some o' := ho'
            rw [obj] at this; cases this; rfl
          subst ho''
          rcases hd.ledgerWF.bound b o' obj hU with h0 | h0
          · exfalso; omega
          · exfalso; omega
        · simp only [e, ↓reduceIte, Nat.add_zero]
          exact hd.ledgerWF.bound b o' ho' hU
      resetNonzero := hd.ledgerWF.resetNonzero }
    winNotQ := fun x v b l hm hQ => by
      rcases List.mem_cons.mp hm with e | hm
      · cases e
      · exact hd.winNotQ x v b l hm hQ
    sharedClosed := hd.sharedClosed
    threadLocal := fun x o' hx ho' hu => by
      have hx' : CallAccessible hf s x ∨ ∃ w ∈ s.g.writers, w.dst ∈ W ∧ s.g.OpReach (.writer w) x :=
        hx.imp_left (hcall x)
      obtain ⟨h1, h2⟩ := hd.threadLocal x o' hx' ho' hu
      exact ⟨fun hs => (haccS x hs).elim h1 (hunsh x o' ho' hu), h2⟩
    writerStale := hd.writerStale
    callWin := hd.callWin_keepC rfl (fun y _ op hop => by
      cases op with
      | refGet x w b l => show (PendingOp.release tid a :: s.g.pend).count _ = _; simp
      | _ => exact absurd rfl hop) fun _ e => nomatch h.callWin_none.1.symm.trans e
    callLoan := fun x w b chain hm' => by
      have hm : .refGet x w b (.call chain) ∈ s.g.pend := by
        rcases List.mem_cons.mp hm' with e | h
        · cases e
        · exact h
      obtain ⟨e, hl⟩ := hd.callLoan x w b chain hm
      refine ⟨e, ?_⟩
      simp only [RunState.CallLoan] at hl ⊢
      have h0 : single a (chain.head?.getD x) = 0 := by simp [single, hna x w b chain hm]
      omega }

end Check

/-! ## The nonfinal landing -/

section Commit

variable {Ψ : RetPolicy} {Q P : Nat → Prop} {hf : Nat → Nat} {W : List Nat}

/-- **The nonfinal landing is another thread's step as the rely models
it** (`OtherStepP`, its step `PendStep.relCommit`), between the endpoints
with no token of the call's or the caller's (`OtherStepP.tokens` asks the
tokens' bytes kept; a block apart from the count word suffices for that,
and the discipline does not place the tokens so). -/
theorem OwnRel.commit_otherStepP {tid a : Nat} {c p : Nat → Nat} {s s₁ : RunState}
    (h : OwnRel A tid hf W (.commit a) c p s s₁) (hd : DisciplineS Q P hf W s) :
    OtherStepP A Ψ Q P hf c p { s with mineTok := fun _ => False, hfTok := fun _ => False }
      { s₁ with mineTok := fun _ => False, hfTok := fun _ => False } := by
  have hph := h.commit_pendHeld
  have hstep := h.commit_pendStepX.toPendStep
  cases h with
  | @commit _ _ _ o hrec heldA notD obj lo hi word apart update held L D dels raw resv marks pend mine =>
  have hmk : ∀ q, s₁.g.markHeld q = s.g.markHeld q := fun q => by
    unfold GState.markHeld; rw [marks]
  have hheap := update.heap_apply obj
  have hshA : isUnshared o.1.rc = false := isUnshared_eq_false_iff.mpr ⟨lo, by omega⟩
  have hpos : 0 < s.g.pend.count (.release tid a) := List.count_pos_iff.mpr hrec
  have hcnt : s₁.g.pend.count (.release tid a) + 1 = s.g.pend.count (.release tid a) := by
    rw [pend, List.count_erase_self]; omega
  have hchanged : ∀ x, s.g.Changed s₁.g x → x = a := fun x hx => by
    rcases hx with hx | hx
    · refine Classical.byContradiction fun e => hx ?_
      rw [hheap x]; simp only [e, ↓reduceIte]
    · obtain ⟨-, -, -, hw, -⟩ := update
      exact GState.ByteChanged.eq_of_writes hw (fun z oz hz hza => apart.1 z oz hz hza) hx
  have hroot : (PendingOp.release tid a).Root a := .inl (by
    show 0 < single a a
    simp [single])
  have hpubA : ¬ s.g.Reserved a :=
    (hd.pendPublic a (.root (.inl (by have := hph a; simp [single] at this; omega)))).2
  have hbody : ∀ x o', s₁.g.V.heap x = some o' → ∃ o, s.g.V.heap x = some o ∧ o'.2 = o.2 :=
    fun x o' hx => update.body_back hx
  have hkeptD : ∀ op ∈ s.g.pend, ∀ y ∈ op.keptAt s₁.g, y ∉ s.g.D := by
    intro op hop y hy
    have hnode : y ∈ op.nodes → y ∉ s.g.D := fun hn => hd.node_notD hop hn
    cases op with
    | refGet x w b l =>
      simp only [PendingOp.keptAt] at hy
      split at hy
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact (hd.pendWF.lender _ hop).2.1
        · exact hnode hy
      · exact hnode hy
    | _ => exact hnode hy
  exact {
    step := .pending hstep fun x w b l hne => absurd (by rw [pend, List.count_erase]; simp) hne
    notCall := fun q => by
      have := hd.committed q; have := hph q; rw [hmk q]
      show single a q + s.mine q + hf q + s.g.markHeld q ≤ s.g.held q
      omega
    notPending := fun q => by
      have := hd.committed q; have := hph q; rw [hmk q, L]
      show single a q + s.mine q + hf q + s.g.markHeld q + s₁.g.pendHeld q +
        s.g.L.count (.incPending q) ≤ s.g.held q + _
      omega
    mine_eq := by show s₁.mine = s.mine; exact mine
    access := fun x hx => by
      rcases hx with hx | hx
      · have e := hchanged x hx
        subst e
        exact .inr (.inr (.inr (.inr (.inr ⟨hstep, .release tid x, hrec,
          by show s₁.g.pend.count _ ≠ s.g.pend.count _; omega, .root hroot⟩))))
      · exact absurd hx (Nat.lt_irrefl 0)
    stores := fun x o' y hx' hlt => by
      obtain ⟨o₀, ho₀, hb⟩ := hbody x o' hx'
      exfalso
      change ((s.g.V.heap x).map fun o => o.2.refs.count y).getD 0 < o'.2.refs.count y at hlt
      rw [ho₀, hb] at hlt
      exact Nat.lt_irrefl _ hlt
    notHeld := fun x o' hx hu hch => by
      have e := hchanged x hch
      subst e
      rw [obj] at hx; cases hx; rw [hshA] at hu; cases hu
    visibleGain := fun x o₁ o' y hx hx' hlt _ _ => by
      obtain ⟨o₀, ho₀, hb⟩ := hbody x o' hx'
      rw [hx] at ho₀; cases ho₀; rw [hb] at hlt; exact absurd hlt (Nat.lt_irrefl _)
    mineTok_eq := rfl
    hfTok_eq := rfl
    tokens := fun b hb => by rcases hb with hb | hb <;> exact hb.elim
    staleRule := fun y z _ _ hne => absurd (by rw [L]) hne
    reserved := fun x hr hch => by
      exfalso
      rcases hch with hch | ⟨z, hz⟩ | ⟨hD, hD'⟩
      · have e := hchanged x hch; subst e; exact hpubA hr
      · exact hz (by rw [L])
      · rw [D] at hD; exact hD' hD
    newReserved := fun x hr' hnr => absurd (by unfold GState.Reserved at hr' ⊢; rw [marks] at hr'; exact hr') hnr
    writerFrame := fun w hw _ => by
      have hne : w.dst ≠ a := fun e => by
        have := (hd.pendingEdge.wf w hw).rc o (e ▸ obj)
        omega
      refine ⟨by rw [held]; simp [single, hne], by rw [D]; exact (hd.pendingEdge.wf w hw).notD,
        by unfold GState.Reserved; rw [marks]; exact (hd.pendingEdge.wf w hw).notReserved,
        fun z => by rw [L]⟩
    callMarks := by rw [marks]
    pend_eq := .inr (.inl hstep)
    pendFrame := fun op hop y hy o' ho' => by
      refine ⟨?_, by rw [D]; exact hkeptD op hop y hy, fun z => by rw [L]⟩
      · by_cases e : y = a
        · subst e
          rw [obj] at ho'; cases ho'
          refine ⟨({ o.1 with rc := o.1.rc + 1 }, o.2), by rw [hheap]; simp, rfl,
            fun h0 => absurd h0 (by omega), fun _ h0 => absurd h0 (by show o.1.rc + 1 ≠ 0; omega)⟩
        · exact ⟨o', by rw [hheap]; simp only [e, ↓reduceIte]; exact ho', rfl, id, fun _ => id⟩
    noCallLoan := fun op hop => by
      rw [pend]; exact List.count_erase_of_ne fun e => by subst e; simp [PendingOp.callLent] at hop }

/-- **The nonfinal landing keeps `DisciplineS`.** -/
theorem OwnRel.commit_disc {tid a : Nat} {c p : Nat → Nat} {s s₁ : RunState}
    (h : OwnRel A tid hf W (.commit a) c p s s₁) (hd : DisciplineS Q P hf W s) :
    DisciplineS Q P hf W s₁ := by
  have hkeep : ∀ w : EdgeWriter, w.dst ∈ W →
      s₁.g.pend.count (.writer w) = s.g.pend.count (.writer w) := fun w _ => by
    cases h with
    | commit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ pend => rw [pend, List.count_erase]; simp
  have htok : (∀ b, s₁.mineTok b → ¬ s₁.hfTok b) ∧ ∀ b, s₁.mineTok b ∨ s₁.hfTok b → b ∈ s₁.g.raw ++ s₁.g.resv := by
    cases h with
    | commit _ _ _ _ _ _ _ _ _ _ _ _ _ raw resv _ _ _ _ mineTok hfTok =>
      rw [mineTok, hfTok, raw, resv]; exact hd.tokens
  have hd₀ : DisciplineS Q P hf W { s with mineTok := fun _ => False, hfTok := fun _ => False } :=
    { hd with
      tokens := ⟨fun _ h => h.elim, fun _ h => by rcases h with h | h <;> exact h.elim⟩
      pendingEdge := ⟨hd.pendingEdge.ledger, hd.pendingEdge.dsts, hd.pendingEdge.wf,
        hd.pendingEdge.hidden⟩ }
  obtain ⟨-, hd₁, -⟩ := hd₀.otherStepP (Ψ := []) (h.commit_otherStepP hd) hkeep h.callWin_eq
    fun _ _ op hop => by
      cases h with
      | commit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ pend =>
        show s₁.g.pend.count op = s.g.pend.count op
        rw [pend]; exact List.count_erase_of_ne fun e => hop (by subst e; rfl)
  exact { hd₁ with
    tokens := htok
    pendingEdge := ⟨hd₁.pendingEdge.ledger, hd₁.pendingEdge.dsts, hd₁.pendingEdge.wf,
      hd₁.pendingEdge.hidden⟩ }

end Commit

/-! ## The final landing -/

section Final

variable {Q P : Nat → Prop} {hf : Nat → Nat} {W : List Nat}

/-- Erasing a release record keeps the writers. -/
theorem GState.writers_erase_release (g : GState) (t a : Nat) :
    ({ g with pend := g.pend.erase (.release t a) } : GState).writers = g.writers :=
  List.filterMap_erase_of_none (f := PendingOp.writer?) rfl g.pend

/-- Erasing a release record lowers the parked references by its one. -/
theorem GState.pendHeld_erase_release {g : GState} {t a : Nat} (hm : .release t a ∈ g.pend)
    (q : Nat) : ({ g with pend := g.pend.erase (.release t a) } : GState).pendHeld q + single a q =
      g.pendHeld q := by
  unfold GState.pendHeld
  have := ((List.perm_cons_erase hm).map fun op => op.parked q).sum_nat
  simp only [List.map_cons, List.sum_cons] at this
  rw [this, show PendingOp.parked (.release t a) q = single a q from rfl, Nat.add_comm]

/-- **The record's reference returned to the call keeps `DisciplineS`**,
at a shared target: the call's new reach is the record's, which no
marking has and which is shared and off the deletion list. -/
theorem DisciplineS.unpark {s : RunState} {tid a : Nat} (hd : DisciplineS Q P hf W s)
    (hrec : .release tid a ∈ s.g.pend)
    (shared : ∃ o, s.g.V.heap a = some o ∧ isUnshared o.1.rc = false) :
    DisciplineS Q P hf W ⟨{ s.g with pend := s.g.pend.erase (.release tid a) },
      fun q => s.mine q + single a q, s.mineTok, s.hfTok, s.callWin⟩ := by
  have hph := GState.pendHeld_erase_release hrec
  have hw := GState.writers_erase_release s.g tid a
  have hpa : 1 ≤ s.g.pendHeld a := by have := hph a; simp [single] at this; omega
  have hheld : 1 ≤ s.g.held a := by have := hd.committed a; omega
  have haD : a ∉ s.g.D := (hd.inv.1.held_live hheld).1
  have hpubA : ∀ x, OwnedReach s.g.V.heap s.g.L (fun _ => True) (· = a) x →
      ¬ s.g.Marked x ∧ ¬ s.g.Reserved x :=
    fun x hx => hd.pendPublic x (hx.trans_roots fun r hr => .root (by subst hr; exact .inl hpa))
  have hshA : ∀ x, OwnedReach s.g.V.heap s.g.L (fun _ => True) (· = a) x →
      (∃ o, s.g.V.heap x = some o ∧ isUnshared o.1.rc = false) ∧ x ∉ s.g.D :=
    fun x hx => hd.reach_shared shared haD (fun y hy => (hpubA y hy).1) hx
  have hunsh : ∀ x o', s.g.V.heap x = some o' → isUnshared o'.1.rc = true →
      ¬ OwnedReach s.g.V.heap s.g.L (fun _ => True) (· = a) x := fun x o' ho' hu hx => by
    obtain ⟨⟨o'', ho'', hs⟩, -⟩ := hshA x hx
    rw [ho'] at ho''; cases ho''; rw [hu] at hs; cases hs
  -- the root `a` is visible before: shared, unmarked, off the deletion list
  have hvisA : Visible hf s a := by
    obtain ⟨o, ho, hs⟩ := shared
    exact .root (.inr ⟨⟨o, ho, hs, .inr (hpubA a (.root rfl)).1⟩, haD⟩)
  have hvis : ∀ x, Visible hf ⟨{ s.g with pend := s.g.pend.erase (.release tid a) },
      fun q => s.mine q + single a q, s.mineTok, s.hfTok, s.callWin⟩ x → Visible hf s x := fun x hx => by
    refine hx.trans_roots fun r hr => ?_
    by_cases e : r = a
    · subst e; exact hvisA
    · exact .root (hr.imp_left fun h' => by simp only [single, e, ↓reduceIte, Nat.add_zero] at h'; exact h')
  have hcall : ∀ x, CallAccessible hf ⟨{ s.g with pend := s.g.pend.erase (.release tid a) },
      fun q => s.mine q + single a q, s.mineTok, s.hfTok, s.callWin⟩ x →
      CallAccessible hf s x ∨ OwnedReach s.g.V.heap s.g.L (fun _ => True) (· = a) x := by
    intro x hx
    have hx' : OwnedReach s.g.V.heap s.g.L (fun _ => True) (fun r =>
        (0 < s.mine r + hf r ∨ (∃ o, s.g.V.heap r = some o ∧ o.1.rc = 0) ∧ r ∉ s.g.D) ∨ r = a) x :=
      OwnedReach.frame (fun _ o ho => ⟨o, ho, rfl⟩) (fun _ _ => rfl) (fun r hr => by
        by_cases e : r = a
        · exact .inr e
        · refine .inl (hr.imp_left fun h' => ?_)
          simp only [single, e, ↓reduceIte, Nat.add_zero] at h'
          exact h') hx
    exact OwnedReach.or_roots hx'
  have hother : ∀ x, OtherAccessible hf ⟨{ s.g with pend := s.g.pend.erase (.release tid a) },
      fun q => s.mine q + single a q, s.mineTok, s.hfTok, s.callWin⟩ x → OtherAccessible hf s x :=
    fun x hx => OwnedReach.frame (fun _ o ho => ⟨o, ho, rfl⟩) (fun _ _ => rfl)
      (fun r hr => hr.imp_left fun h' => by
        simp only [GState.parkedHeld] at h' ⊢
        have := hph r
        unfold GState.markHeld at h' ⊢
        dsimp only at *
        omega) hx
  have hcp : ∀ r, ({ s.g with pend := s.g.pend.erase (.release tid a) } : GState).callPark (· ∈ W) r =
      s.g.callPark (· ∈ W) r := fun r => by unfold GState.callPark; rw [hw]
  have haccS : ∀ x, AccessibleS hf W ⟨{ s.g with pend := s.g.pend.erase (.release tid a) },
      fun q => s.mine q + single a q, s.mineTok, s.hfTok, s.callWin⟩ x → AccessibleS hf W s x :=
    fun x hx => OwnedReach.frame (fun _ o ho => ⟨o, ho, rfl⟩) (fun _ _ => rfl)
      (fun r hr => hr.imp_left fun h' => by
        have := hcp r
        simp only at h' this ⊢
        omega) hx
  have hacq : ∀ r, ({ s.g with pend := s.g.pend.erase (.release tid a) } : GState).pendAcq r =
      s.g.pendAcq r := fun r => by
    unfold GState.pendAcq
    have := ((List.perm_cons_erase hrec).map fun op => op.acquires r).sum_nat
    simp only [List.map_cons, List.sum_cons] at this
    rw [this]; simp [PendingOp.acquires]
  -- the record erased: the other operations as they were, a window's
  -- count of its ref not raised (`GState.winCount_erase`)
  have hpwf : ({ s.g with pend := s.g.pend.erase (.release tid a) } : GState).PendingWF :=
    ⟨fun b => (hd.pendWF.ledger b).trans (hacq b).symm,
      fun op hop => by
        have hok := hd.pendWF.lender op (List.mem_of_mem_erase hop)
        cases op with
        | refGet x w ph l =>
          obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hok
          have := GState.winCount_erase (g := s.g)
            (g' := { s.g with pend := s.g.pend.erase (.release tid a) }) hrec rfl x
          exact ⟨h1, h2, h3, by omega, h5, h6, h7, h8, h9, h10⟩
        | _ => exact hok,
      by
        unfold GState.releasers
        exact hd.pendWF.relNodup.sublist
          (((List.erase_sublist.filterMap _).append_right _).append_right _),
      hd.pendWF.delLt, hd.pendWF.markRel⟩
  exact {
    inv := hd.inv
    markHeld_le := fun q => by
      have := hd.committed q; have := hph q
      show s.mine q + single a q + hf q + s.g.markHeld q ≤ s.g.held q
      omega
    committed := fun q => by
      have := hd.committed q; have := hph q
      show s.mine q + single a q + hf q + s.g.markHeld q +
        ({ s.g with pend := s.g.pend.erase (.release tid a) } : GState).pendHeld q +
        s.g.L.count (.incPending q) ≤ s.g.held q
      dsimp only at *
      omega
    present := hd.present
    notDeleting := hd.notDeleting
    retained := fun b o hQ ho hn => by
      have := hd.retained b o hQ ho hn
      show OwnedReach ({ s.g with pend := s.g.pend.erase (.release tid a) } : GState).logHeap.stable _ _ _ _
      have e : ({ s.g with pend := s.g.pend.erase (.release tid a) } : GState).logHeap = s.g.logHeap :=
        funext fun y => by unfold GState.logHeap; rw [GState.getWin_erase (g := s.g) rfl rfl]
      rw [e]; exact this
    owned := fun b o' hQ ho' hu => by
      obtain ⟨h1, h2⟩ := hd.owned b o' hQ ho' hu
      exact ⟨fun hx => h1 (haccS b hx), h2⟩
    staleSource := fun y x hpos => (hd.staleSource y x hpos).imp_right fun hv hv' => hv (hvis y hv')
    deletions := ⟨hd.deletions.perm, hd.deletions.active, hd.deletions.queued, hd.deletions.kind,
      hd.deletions.packed⟩
    tokens := hd.tokens
    reserved := fun x hx => let h := hd.reserved x hx
      ⟨fun hc hv => h.1 hc (hvis x hv), h.2⟩
    marked := hd.marked
    reservedLive := hd.reservedLive
    disjoint := hd.disjoint
    reservedPrivate := fun x hx =>
      ⟨fun ho => (hd.reservedPrivate x hx).1 (hother x ho), (hd.reservedPrivate x hx).2⟩
    markedShared := hd.markedShared
    pendingEdge := {
      ledger := fun r b => by unfold GState.writerEntries; rw [hw]; exact hd.pendingEdge.ledger r b
      dsts := by rw [hw]; exact hd.pendingEdge.dsts
      wf := fun w hw' => by
        rw [hw] at hw'
        let h := hd.pendingEdge.wf w hw'
        exact ⟨h.body, h.notD, h.notReserved, h.noStale, h.outNodup, h.out, h.held, h.rc, h.noNeg,
          h.srcClean, h.fill, h.lend⟩
      hidden := fun w hw' hv => by
        rw [hw] at hw'
        exact hd.pendingEdge.hidden w hw' (hvis _ hv) }
    markedHidden := fun x hx => let h := hd.markedHidden x hx
      ⟨fun hc hca => (hcall x hca).elim (h.1 hc) fun hr => (hpubA x hr).1 hx, h.2.1, h.2.2.1,
        fun ho => h.2.2.2 (hother x ho)⟩
    callParked := fun q => by
      have := hd.callParked q
      show s.g.callParked q ≤ s.mine q + single a q + hf q
      omega
    callMark := hd.callMark
    callOne := hd.callOne
    pendWF := hpwf
    pendPublic := fun x hx => hd.pendPublic x (OwnedReach.frame (fun _ o ho => ⟨o, ho, rfl⟩)
      (fun _ _ => rfl) (fun r hr => by
        unfold GState.PendRoot at hr ⊢
        rcases hr with hr | hr | ⟨op, hop, hn⟩
        · have := hph r; dsimp only at *; exact .inl (by omega)
        · exact .inr (.inl (by rw [← hacq r]; exact hr))
        · exact .inr (.inr ⟨op, List.mem_of_mem_erase hop, hn⟩)) hx)
    ledgerWF := {
      bound := fun b o' ho' hU => by
        have hle : ({ s.g with pend := s.g.pend.erase (.release tid a) } : GState).pendRel b ≤
            s.g.pendRel b := by
          unfold GState.pendRel
          have := ((List.perm_cons_erase hrec).map fun op => op.releases b).sum_nat
          simp only [List.map_cons, List.sum_cons] at this
          show _ + _ + _ ≤ _ + _ + _
          dsimp only at *
          omega
        rcases hd.ledgerWF.bound b o' ho' hU with h0 | h0
        · exact .inl h0
        · exact .inr (by have : (_ : Int) ≤ _ := Int.ofNat_le.mpr hle; dsimp only at *; omega)
      resetNonzero := hd.ledgerWF.resetNonzero }
    winNotQ := fun x v b l hm hQ => hd.winNotQ x v b l (List.mem_of_mem_erase hm) hQ
    sharedClosed := hd.sharedClosed
    threadLocal := fun x o' hx ho' hu => by
      rw [hw] at hx
      have hx' : CallAccessible hf s x ∨ ∃ w ∈ s.g.writers, w.dst ∈ W ∧ s.g.OpReach (.writer w) x := by
        rcases hx with hx | hx
        · exact (hcall x hx).elim .inl fun hr => absurd hr (hunsh x o' ho' hu)
        · exact .inr hx
      obtain ⟨h1, h2⟩ := hd.threadLocal x o' hx' ho' hu
      exact ⟨fun hs => h1 (haccS x hs), h2⟩
    writerStale := fun w hw' hW y hy x hx => by
      rw [hw] at hw'
      exact hd.writerStale w hw' hW y hy x hx
    callWin := hd.callWin_keepC rfl (fun _ _ op hop => by
      show (s.g.pend.erase _).count op = _
      exact List.count_erase_of_ne fun e => hop (by subst e; rfl)) fun _ _ _ => Nat.le_add_right _ _
    callLoan := hd.callLoan_mono rfl (fun _ => Nat.le_add_right _ _)
      fun _ hop _ => List.mem_of_mem_erase hop }

/-- **The final landing's adapter to the call's whole drop**: from the
state with the record's reference returned to the call, the final
landing is the call's `OwnStepS.prim` step of `PrimX.decRefCold`, its
reference the record's (`own := single a`). Each heap entry it changes is
in the target's owning reach, which is shared, so none had a positive
count before the step (`stQ`), and the call reaches it through the
returned reference (`access`). -/
theorem OwnRel.final_ownStepSM {Ψ : RetPolicy} {Q₀ : Nat → Prop} {tid a : Nat} {c p : Nat → Nat}
    {s s₁ : RunState} (h : OwnRel A tid hf W (.final a) c p s s₁) (hd : DisciplineS Q P hf W s) :
    OwnStepS A Ψ Q₀ Q tid (fun d => d ∈ W ∨ d ∈ ({ s.g with pend := s.g.pend.erase (.release tid a) } :
        GState).callW W s₁.g) hf c p
      ⟨{ s.g with pend := s.g.pend.erase (.release tid a) }, fun q => s.mine q + single a q,
        s.mineTok, s.hfTok, s.callWin⟩ s₁ ∧
    OwnStepM A Ψ Q₀ Q hf c p
      ⟨{ s.g with pend := s.g.pend.erase (.release tid a) }, fun q => s.mine q + single a q,
        s.mineTok, s.hfTok, s.callWin⟩ s₁ := by
  cases h with
  | @final _ _ _ o L₂ hrec obj rc pre cold skipsAt skips L held inv D dels raw resv marks pend mine idle
      mineTok hfTok callWin noWin =>
  have hroot : ∀ o', s.g.V.heap a = some o' → o'.1.rc = 1 ∨ o'.1.rc < 0 :=
    fun o' ho' => by rw [obj] at ho'; cases ho'; exact .inr (by omega)
  have hpa : 1 ≤ s.g.pendHeld a := by
    have := GState.pendHeld_erase_release hrec a; simp [single] at this; omega
  have hpubA : ∀ x, OwnedReach s.g.V.heap s.g.L (fun _ => True) (· = a) x → ¬ s.g.Marked x :=
    fun x hx => (hd.pendPublic x (hx.trans_roots fun r hr => .root (by subst hr; exact .inl hpa))).1
  have htouch : ∀ x, s₁.g.V.heap x ≠ s.g.V.heap x →
      OwnedReach s.g.V.heap s.g.L (fun _ => True) (· = a) x :=
    fun x hx => DropTouches.ownedReach pre.2.2.2.1 (DropBy.touches (DecRefCold.toDecRef hroot cold) hx)
  have hshared : ∃ o, s.g.V.heap a = some o ∧ isUnshared o.1.rc = false :=
    ⟨o, obj, by rw [rc]; decide⟩
  refine ⟨.prim ?step ?stQ ?cons ?mn ?acc mineTok hfTok idle callWin noWin,
    .prim (?step).envPrim ?stQ ?cons ?mn ?acc mineTok hfTok idle⟩
  case step =>
    exact ⟨.decRefCold pre hroot cold skipsAt skips |> fun h => L ▸ h, by
        rw [held]; funext q; simp, D, inv, dels, raw, resv, marks, pend⟩
  case stQ =>
    exact (fun x o' _ ho' hpos => Classical.byContradiction fun hne => by
      obtain ⟨⟨o'', ho'', hs⟩, -⟩ := hd.reach_shared hshared pre.live.1 hpubA (htouch x hne)
      change s.g.V.heap x = some o' at ho'
      rw [ho'] at ho''; cases ho''
      unfold isUnshared at hs; simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hs
      omega)
  case cons =>
    exact (fun q => by show single a q ≤ s.mine q + single a q; omega)
  case mn =>
    exact (by rw [mine]; funext q; show s.mine q = s.mine q + single a q + 0 - single a q; omega)
  case acc =>
    exact (fun x hx => by
      rcases hx with hx | hx
      · exact .inr ((htouch x hx).trans_roots fun r hr => .root (.inl (by
          subst hr; show 0 < s.mine r + single r r + hf r; simp [single]; omega)))
      · exact absurd hx (Nat.lt_irrefl 0))

/-- `OwnRel.final_ownStepSM`'s split step. -/
theorem OwnRel.final_ownStepS {Ψ : RetPolicy} {Q₀ : Nat → Prop} {tid a : Nat} {c p : Nat → Nat}
    {s s₁ : RunState} (h : OwnRel A tid hf W (.final a) c p s s₁) (hd : DisciplineS Q P hf W s) :
    OwnStepS A Ψ Q₀ Q tid (fun d => d ∈ W ∨ d ∈ ({ s.g with pend := s.g.pend.erase (.release tid a) } :
        GState).callW W s₁.g) hf c p
      ⟨{ s.g with pend := s.g.pend.erase (.release tid a) }, fun q => s.mine q + single a q,
        s.mineTok, s.hfTok, s.callWin⟩ s₁ :=
  (h.final_ownStepSM hd).1

/-- **The final landing keeps `DisciplineS`, moving the counts as a legacy
own step does**: the record's reference returned to the call
(`DisciplineS.unpark`), then the call's whole drop
(`OwnRel.final_ownStepSM`), the legacy one (`DisciplineS.ownStepM`, the
call's window closed before and after it: `OwnRel.callWin_none`), the
writers as they were. -/
theorem OwnRel.final_mut {tid a : Nat} {c p : Nat → Nat} {s s₁ : RunState}
    (h : OwnRel A tid hf W (.final a) c p s s₁) (hd : DisciplineS Q P hf W s) :
    Rely Q hf s.g.V.heap s₁.g.V.heap ∧ DisciplineS Q P hf W s₁ ∧ s₁.g.Inv ∧
      ∀ b o o', Q b → s.g.V.heap b = some o → s₁.g.V.heap b = some o' → o.1.rc < 0 →
        RelyCount (hf b) o.1.rc o'.1.rc ∨
          (¬ Q b ∧ LentMark (hf b) o o' ∧ ¬ CountMove o.1.rc o'.1.rc) := by
  have hrec := h.final_rec
  have hshared : ∃ o, s.g.V.heap a = some o ∧ isUnshared o.1.rc = false := by
    cases h with
    | final _ obj rc => exact ⟨_, obj, by rw [rc]; decide⟩
  have hd' := hd.unpark hrec hshared
  have hst := h.final_ownStepSM (Ψ := []) (Q₀ := Q) hd
  obtain ⟨hnw, hnw'⟩ := h.callWin_none
  exact DisciplineS.ownStepM (s := ⟨{ s.g with pend := s.g.pend.erase (.release tid a) },
      fun q => s.mine q + single a q, s.mineTok, s.hfTok, s.callWin⟩) hst.2 (fun _ h => h)
    (fun _ hq hn => absurd hq hn) hd' hnw hnw'

/-- **The final landing keeps `DisciplineS`** (`OwnRel.final_mut`). -/
theorem OwnRel.final_disc {tid a : Nat} {c p : Nat → Nat} {s s₁ : RunState}
    (h : OwnRel A tid hf W (.final a) c p s s₁) (hd : DisciplineS Q P hf W s) :
    DisciplineS Q P hf W s₁ :=
  (h.final_mut hd).2.1

end Final

/-! ## A get of the call's changes the operations in flight (GETWIN-2) -/

section Window

variable {Q : Nat → Prop} {hf : Nat → Nat} {W : List Nat}

/-- **A get of the call's changes the operations in flight**: it adds a
get record, advances one (its count before the advance drops), or erases
one. -/
theorem OwnGet.pend_ne {tid : Nat} {cw : Nat → Prop} {c p : Nat → Nat}
    {s s₁ : RunState} {x w : Nat} (g : OwnGet A Q tid cw hf c p s s₁ x w) :
    s₁.g.pend ≠ s.g.pend := by
  intro hp
  rcases g.phase with ⟨-, -, -, _, e⟩ | ⟨-, -, -, l, b, b', hm, hadv, e, -⟩ | ⟨-, -, -, _, hm, e, -⟩
  · have := congrArg List.length (hp.symm.trans e.1)
    simp only [List.length_cons] at this; omega
  · have hne : PendingOp.refGet x w b' l ≠ .refGet x w b l := fun e' => by
      cases e'; rcases hadv with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> cases h
    -- the advanced record's count drops to none
    have h0 : (s.g.pend.map fun e => if e = .refGet x w b l then .refGet x w b' l else e).count
        (.refGet x w b l) = 0 := by
      rw [List.count_eq_zero]
      intro hm'
      obtain ⟨e', -, he⟩ := List.mem_map.mp hm'
      by_cases h : e' = .refGet x w b l
      · simp only [h, ↓reduceIte] at he; exact hne he
      · simp only [h, ↓reduceIte] at he
    have := List.count_pos_iff.mpr hm
    rw [← e, hp] at h0; omega
  · have := congrArg List.length (hp.symm.trans e)
    rw [List.length_erase_of_mem hm] at this
    have := List.length_pos_of_mem hm
    omega

end Window


end LeanObjectModel
