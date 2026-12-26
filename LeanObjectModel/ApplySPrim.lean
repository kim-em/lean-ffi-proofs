/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.ApplyS
public import LeanObjectModel.ApplyIRun

/-!
# An application's operations as the call's own steps (milestone 5, A3d-3b)

Each operation of a phase (`ApplyPrim`), from a state the application's
run reaches (`ApplyReady`), in its domain (`ApplyPrimDom`) and with what
the phase it is in gives it (`ApplyPrimCtx`: the call holds what it
drops, a closure it holds reaches what it increments, the count of an
exclusive closure is 1, the pending block it stores into is its token),
is one own step of the call's to the state `ApplyPrimPost` names
(`ApplyPrim.ownRun`), which the application's run reaches again
(`ApplyPrim.ready`).
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile} {Ψ : RetPolicy}

/-- What an operation needs of the phase it is in, at the state `e` it
runs at (derived by each phase's walk, not asked by its domain): for a
drop, the call holds the object; for an increment, a closure the call
holds refers to it; for an exclusive free or a retirement, the call holds
the object, at a count of 1; for the retired block's free and the
stores, the block is the call's token (and, for the stores, its raw
block); for an adoption, the block is the call's raw token, the object is
a fresh closure at a count of 1 whose references the call holds. -/
def ApplyPrimCtx : ApplyPrim → RunState → Prop
  | .dec w, e => 1 ≤ e.mine w
  | .inc w, e => ∃ f o, 1 ≤ e.mine f ∧ e.g.V.heap f = some o ∧ w ∈ o.2.refs
  | .free f, e => 1 ≤ e.mine f ∧ ∃ o, e.g.V.heap f = some o ∧ o.1.rc = 1 ∧ FreeObjectKind o.2
  | .retire f _, e => 1 ≤ e.mine f ∧ ∃ o, e.g.V.heap f = some o ∧ o.1.rc = 1
  | .freeRetired f n _, e => e.mineTok (f, n)
  | .alloc r _, _ => Packable r
  | .store r n _ _, e => (r, n) ∈ e.g.raw ∧ e.mineTok (r, n)
  | .adopt r o, e => (r, o.extent) ∈ e.g.raw ∧ e.mineTok (r, o.extent) ∧ o.1.rc = 1 ∧ AllocHeader o ∧
      ∀ q, o.2.refs.count q ≤ e.mine q

/-- One increment of an object a closure the call holds refers to, as one
own step. -/
theorem OwnStep.incOneRun {Q : Nat → Prop} {hf : Nat → Nat}
    (s : RunState) {w : Nat} {t : ApplySnap}
    (hd : Discipline Q hf s) (hl : s.Laid A hf) (hidle : s.g.CallIdle)
    {f : Nat} {of : Obj} (hf1 : 1 ≤ s.mine f) (hof : s.g.V.heap f = some of) (hw : w ∈ of.2.refs)
    (hQ : Q w → ∀ o, s.g.V.heap w = some o → o.1.rc ≤ 0)
    (hinc : IncRefN w 1 s.g.V s.g.rd (.ok t)) :
    OwnStepM A Ψ Q (fun _ => True) hf (fun _ => 0) (single w) s
      ⟨⟨t.1, t.2, fun q => s.g.held q + single w q, s.g.L ++ incEachList s.g.V.heap [w], s.g.D,
        s.g.dels, s.g.raw, s.g.resv, s.g.marks, s.g.pend⟩, fun q => s.mine q + single w q, s.mineTok,
        s.hfTok, s.callWin⟩ := by
  obtain ⟨hwD, hcw, hca, hacc⟩ := hd.incDomain hl hf1 hof hw
  obtain ⟨o, ho, hok, hrr, hbytes, hhdr, -⟩ := hcw
  have hinv := hd.inv
  obtain ⟨o', ho', hG⟩ := hinv.incRefN hwD (fun o₁ h₁ => by rw [ho] at h₁; cases h₁; exact hrr) hinc
  rw [ho] at ho'; cases ho'
  have hinc' := hinc
  obtain ⟨o₂, ho₂, hV₁, -, -⟩ := hinc'
  rw [ho] at ho₂; cases ho₂
  have hL : incEachList s.g.V.heap [w] = List.replicate (incSkipped o.1.rc 1) (.skippedInc w) := by
    simp [incEachList, ho]
  rw [hL]
  have hst : OwnStepM A Ψ Q (fun _ => True) hf (fun _ => 0) (single w) s
      ⟨⟨t.1, t.2, fun q => s.g.held q + single w q,
        s.g.L ++ List.replicate (incSkipped o.1.rc 1) (.skippedInc w), s.g.D, s.g.dels, s.g.raw,
        s.g.resv, s.g.marks, s.g.pend⟩, fun q => s.mine q + single w q, s.mineTok, s.hfTok, s.callWin⟩ := by
    refine OwnPrimStep.ownStep ⟨⟨.incRefN hwD ho hrr ⟨o, ho, hok, hrr, hbytes, hhdr, fun _ => hca⟩
        (fun _ _ _ => hca) (by decide) hinc, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl⟩,
      fun x ox hq hx hpos => ?_, fun _ => Nat.zero_le _, ?_, fun _ x hx => ?_, rfl, rfl, hidle⟩
    · simpa [GState.Inv, single] using hG
    · by_cases e : x = w
      · subst e; rw [ho] at hx; cases hx; exact absurd (hQ hq o ho) (by omega)
      · show t.1.heap x = _; rw [hV₁]; simp [LeanHeap.setRc, e]
    · funext q; simp [single]
    · by_cases e : x = w
      · subst e; exact hacc
      · simp [single, e] at hx
  exact hst

/-- An exclusive object the call holds freed (`lean_free_object`), as one
own step: its references the call's (no `stale` entry is from it,
`Discipline.noSrc_of_mine`). -/
theorem OwnStep.freeOneRun {Q : Nat → Prop} {hf : Nat → Nat}
    (s : RunState) {f : Nat} {t : ApplySnap}
    (hd : Discipline Q hf s) (hl : s.Laid A hf) (hidle : s.g.CallIdle)
    (hf1 : 1 ≤ s.mine f) {o : Obj} (ho : s.g.V.heap f = some o) (hrc : o.1.rc = 1)
    (hk : FreeObjectKind o.2) (hso : StaleOnly s.g.L f) (hab : AllocBacked s.g.V f o) (hQf : ¬ Q f)
    (hfree : FreeObject f s.g.V s.g.rd (.ok t)) :
    OwnStepM A Ψ Q (fun _ => True) hf (single f) (fun q => o.2.refs.count q) s
      ⟨⟨t.1, t.2, fun q => s.g.held q + o.2.refs.count q - single f q, s.g.L, s.g.D, s.g.dels,
        s.g.raw, s.g.resv, s.g.marks, s.g.pend⟩, fun q => s.mine q + o.2.refs.count q - single f q,
        s.mineTok, s.hfTok, s.callWin⟩ := by
  have hsrc := hd.noSrc_of_mine hf1
  have hst0 : ∀ x, s.g.L.count (.stale f x) = 0 := fun x =>
    List.count_eq_zero.mpr fun hm => hsrc _ hm rfl
  have hpre := hd.freeObjectPreGlobal hl hf1 ho hrc hk hab hso
  obtain ⟨op', hop', -, -, hG⟩ := hpre.freeObject hfree
  rw [ho] at hop'; cases hop'
  have hown : OwnStepM A Ψ Q (fun _ => True) hf (single f)
      (fun q => o.2.refs.count q - s.g.L.count (.stale f q)) s
      ⟨⟨t.1, t.2, fun q => s.g.held q + (o.2.refs.count q - s.g.L.count (.stale f q)) - single f q,
        s.g.L.filter fun x => x.src ≠ some f, s.g.D, s.g.dels, s.g.raw, s.g.resv, s.g.marks, s.g.pend⟩,
        fun q => s.mine q + (o.2.refs.count q - s.g.L.count (.stale f q)) - single f q, s.mineTok,
        s.hfTok, s.callWin⟩ :=
    OwnPrimStep.ownStep ⟨⟨.freeObject hpre ho hfree, rfl, rfl, hG, rfl, rfl, rfl, rfl, rfl⟩,
      fun x ox hq hx _ => by
        have hxf : x ≠ f := fun e => hQf (e ▸ hq)
        obtain ⟨-, -, -, -, e, -⟩ := hfree
        show t.1.heap x = _
        rw [e]; simp [AllocView.freeObj, LeanHeap.erase, hxf],
      single_le_of_one_le hf1, rfl, fun h0 => absurd (h0 f) (by simp), rfl, rfl, hidle⟩
  have hflt : (s.g.L.filter fun x => x.src ≠ some f) = s.g.L :=
    List.filter_eq_self.mpr fun x hx => by simpa using hsrc x hx
  simp only [hst0, Nat.sub_zero, hflt] at hown
  exact hown

/-- A pending block the call holds as a token freed (`AllocStep.free`),
as one own step. -/
theorem OwnStep.freeTokRun {Q : Nat → Prop} {hf : Nat → Nat}
    (s : RunState) {f n : Nat} {rd₀ : ByteReader} {t : ApplySnap}
    (hl : s.Laid A hf) (ht : s.g.TokensOK) (hidle : s.g.CallIdle) (hm : s.mineTok (f, n))
    (h : FreeRetired f n rd₀ s.g.V s.g.rd t.1 t.2) :
    OwnStepM A Ψ Q (fun _ => True) hf (fun _ => 0) (fun _ => 0) s
      ⟨⟨t.1, t.2, s.g.held, s.g.L, s.g.D, s.g.dels, s.g.raw.erase (f, n), s.g.resv.erase (f, n),
        s.g.marks, s.g.pend⟩, s.mine,
        fun b => (s.mineTok b ∨ b ∉ s.g.raw ++ s.g.resv) ∧
          b ∈ s.g.raw.erase (f, n) ++ s.g.resv.erase (f, n), s.hfTok, s.callWin⟩ := by
  obtain ⟨hp, -, hV, hw⟩ := h
  have hrr := ht.2.2.2 _ hp
  have hpend := hl.2.2.1
  refine .alloc (.free (List.mem_append.mp hrr) hp hV hw rfl rfl rfl rfl rfl rfl)
    (fun _ => Nat.zero_le _) (funext fun _ => by simp) (fun b hb hnm => ?_) rfl rfl
    (fun x o h h' => by simp only [hV] at h'; rw [h] at h'; cases h') (fun x o _ h _ => by
      show t.1.heap x = _; rw [hV]) rfl hidle rfl
  have hne : b ≠ (f, n) := fun e => hnm (e ▸ hm)
  refine ⟨by simp [List.count_append, List.count_erase, Ne.symm hne], by
    rw [hV]; simp [List.count_erase, Ne.symm hne], fun x h1 h2 => hw x ?_⟩
  have hbp := ht.2.1 b hb
  rcases (hpend (f, n) hp).2.2.2 b hbp hne with e | e
  · exact .inr (by simp only at e h1 ⊢; omega)
  · exact .inl (by simp only at e h2 ⊢; omega)

/-- A fresh block granted (`AllocStep.alloc`), as one own step: the
call's new raw token. -/
theorem OwnStep.allocOneRun {Q : Nat → Prop} {hf : Nat → Nat} {E : RuntimeEnv A}
    (s : RunState) {r n : Nat} {t : ApplySnap}
    (hE : Packable r) (ht : s.g.TokensOK) (hidle : s.g.CallIdle)
    (hfb : s.g.V.FreshBlock E n r) (hmx : n ≤ mallocMax)
    (hV : t.1 = { s.g.V with pending := (r, n) :: s.g.V.pending }) (hw : WritesOnly s.g.rd t.2 r n) :
    OwnStepM A Ψ Q (fun _ => True) hf (fun _ => 0) (fun _ => 0) s
      ⟨⟨t.1, t.2, s.g.held, s.g.L, s.g.D, s.g.dels, (r, n) :: s.g.raw, s.g.resv, s.g.marks, s.g.pend⟩,
        s.mine, fun b => (s.mineTok b ∨ b ∉ s.g.raw ++ s.g.resv) ∧ b ∈ (r, n) :: s.g.raw ++ s.g.resv,
        s.hfTok, s.callWin⟩ := by
  obtain ⟨hn, -, hok, hap⟩ := hfb
  have hnot : (r, n) ∉ s.g.raw ++ s.g.resv := fun hm => by
    rcases hap.2.1 _ (ht.2.1 _ hm) with e | e <;> simp at e <;> omega
  have hne : ∀ b, b ∈ s.g.raw ++ s.g.resv → b ≠ (r, n) := fun b hb e => hnot (e ▸ hb)
  exact .alloc (.alloc hn hok hap hV hw rfl rfl rfl rfl rfl rfl hE hmx)
      (fun _ => Nat.zero_le _) (funext fun _ => by simp)
      (fun b hb _ => ⟨by simp [Ne.symm (hne b hb)], by rw [hV]; simp [Ne.symm (hne b hb)],
        fun x h1 h2 => hw x (by rcases hap.2.1 b (ht.2.1 b hb) with e | e <;> omega)⟩) rfl rfl
      (fun x _ h h' => by simp only [hV] at h'; rw [h] at h'; cases h')
      (fun x _ _ _ _ => by show t.1.heap x = _; rw [hV]) rfl hidle rfl

/-- A pending raw block of the call's published as an object
(`AllocStep.adopt`), as one own step, the block anywhere among the
pending ones: its token spent, the object's references moved into its
slots, the call holding the one to it. -/
theorem OwnStep.adoptAtRun {Q : Nat → Prop} {hf : Nat → Nat}
    (s : RunState) {r : Nat} {o : Obj} (hd : Discipline Q hf s)
    (hraw : (r, o.extent) ∈ s.g.raw) (hpend : (r, o.extent) ∈ s.g.V.pending)
    (hmt : s.mineTok (r, o.extent)) (hr0 : s.g.V.heap r = none)
    (hobj : ObjAt A s.g.rd r o) (hz : ZeroPadded s.g.rd r o) (hrc : o.1.rc = 1) (hah : AllocHeader o)
    (hrefs : ∀ q, o.2.refs.count q ≤ s.mine q) (hidle : s.g.CallIdle) :
    OwnStepM A Ψ Q (fun _ => True) hf (fun q => o.2.refs.count q) (single r) s
      ⟨⟨s.g.V.publish r o, s.g.rd, fun q => s.g.held q + single r q - o.2.refs.count q, s.g.L, s.g.D,
        s.g.dels, s.g.raw.erase (r, o.extent), s.g.resv, s.g.marks, s.g.pend⟩,
        fun q => s.mine q + single r q - o.2.refs.count q,
        fun b => (s.mineTok b ∨ b ∉ s.g.raw ++ s.g.resv) ∧ b ∈ s.g.raw.erase (r, o.extent) ++ s.g.resv,
        s.hfTok, s.callWin⟩ := by
  have hrh : ∀ q, o.2.refs.count q ≤ s.g.held q := fun q => by
    have := hrefs q; have := hd.held_ge q; omega
  refine .alloc (.adopt hraw hpend hr0 hobj.2.1 hrc hrh rfl rfl rfl rfl rfl rfl rfl rfl hah)
    hrefs rfl (fun b hb hnm => ?_) rfl rfl (fun x o' h h' => ?_) (fun x o' _ h _ => ?_) rfl hidle rfl
  · have hb' : b ≠ (r, o.extent) := fun e => hnm (e ▸ hmt)
    refine ⟨by simp [List.count_append, List.count_erase, Ne.symm hb'], ?_, fun _ _ _ => rfl⟩
    simp [AllocView.publish, List.count_erase, Ne.symm hb']
  · simp only [AllocView.publish] at h'
    split at h'
    · rename_i e; subst e; cases h'; exact ⟨hobj, hz⟩
    · rw [h] at h'; cases h'
  · have hx : x ≠ r := fun e => by subst e; rw [hr0] at h; cases h
    simp [AllocView.publish, hx]

/-- An exclusive object the call holds retired, as one own step
(`OwnStep.retireRun`'s). -/
theorem OwnStep.retireStep {Q : Nat → Prop} {hf : Nat → Nat}
    (s : RunState) {f : Nat} {o : Obj} (hd : Discipline Q hf s)
    (hl : s.Laid A hf) (ht : s.g.TokensOK) (ho : s.g.V.heap f = some o)
    (hrc : o.1.rc = 1)
    (hb : (f, o.extent) ∈ s.g.V.blocks) (hso : StaleOnly s.g.L f) (hf1 : 1 ≤ s.mine f)
    (hQf : ¬ Q f) (hidle : s.g.CallIdle) :
    OwnStepM A Ψ Q (fun _ => True) hf (single f) (fun q => o.2.refs.count q) s
      ⟨⟨s.g.V.retire f o.extent, s.g.rd, fun q => s.g.held q + o.2.refs.count q - single f q,
        s.g.L, s.g.D, s.g.dels, (f, o.extent) :: s.g.raw, s.g.resv, s.g.marks, s.g.pend⟩,
        fun q => s.mine q + o.2.refs.count q - single f q,
        fun b => (s.mineTok b ∨ b ∉ s.g.raw ++ s.g.resv) ∧ b ∈ (f, o.extent) :: s.g.raw ++ s.g.resv,
        s.hfTok, s.callWin⟩ := by
  have hnp := (AllocView.LaidOff.retire hl ho hb).2
  have hh := hd.held_ge f
  refine .alloc (.retire ho hrc (by omega) hb hso (hd.noSrc_of_mine hf1) rfl rfl rfl rfl rfl
      rfl rfl rfl (hd.objAt_of_mine hl hf1 ho)) (single_le_of_one_le hf1) rfl (fun b hb' _ => ?_) rfl rfl
      (fun x o' h h' => ?_) (fun x o' hq h _ => ?_) rfl hidle rfl
  · have hne : b ≠ (f, o.extent) := fun e => by subst e; exact hnp (ht.2.1 _ hb')
    exact ⟨by simp [Ne.symm hne], by simp [AllocView.retire, Ne.symm hne], fun _ _ _ => rfl⟩
  · simp only [AllocView.retire, LeanHeap.erase] at h'
    split at h'
    · cases h'
    · rw [h] at h'; cases h'
  · have hxf : x ≠ f := fun e => hQf (e ▸ hq)
    simp [AllocView.retire, LeanHeap.erase, hxf]

/-- A write inside one of the call's pending raw blocks, as one own step
(`OwnStep.initRun`'s). -/
theorem OwnStep.initStep {Q : Nat → Prop} {hf : Nat → Nat}
    (s : RunState) {r n q m : Nat} {rd' : ByteReader}
    (hraw : (r, n) ∈ s.g.raw) (hpend : (r, n) ∈ s.g.V.pending) (hmt : s.mineTok (r, n))
    (h1 : r ≤ q) (h2 : q + m ≤ r + n) (hw : WritesOnly s.g.rd rd' q m)
    (hap : ∀ b ∈ s.g.raw ++ s.g.resv, b ≠ (r, n) → b.1 + b.2 ≤ r ∨ r + n ≤ b.1)
    (hidle : s.g.CallIdle) :
    OwnStepM A Ψ Q (fun _ => True) hf (fun _ => 0) (fun _ => 0) s
      ⟨{ s.g with rd := rd' }, s.mine,
        fun b => (s.mineTok b ∨ b ∉ s.g.raw ++ s.g.resv) ∧ b ∈ s.g.raw ++ s.g.resv, s.hfTok, s.callWin⟩ :=
  .alloc (.init hraw hpend h1 h2 rfl hw rfl rfl rfl rfl rfl rfl)
      (fun _ => Nat.zero_le _) (funext fun _ => by simp)
      (fun b hb hnm => by
        have hb' : b ≠ (r, n) := fun e => hnm (e ▸ hmt)
        exact ⟨rfl, rfl, fun x h3 h4 => hw x (by rcases hap b hb hb' with e | e <;> omega)⟩)
      rfl rfl
      (fun x _ h h' => by simp only at h h'; rw [h] at h'; cases h')
      (fun _ _ _ _ _ => rfl) rfl hidle rfl

/-! ## One operation as one own step -/

/-- **An operation as the call's own step**: from a laid-out state of the
discipline with well-formed tokens, the call idle, in the operation's
domain, with what its phase gives it, each outcome of the operation is
one own step of the call's, to the state `ApplyPrimPost` names. -/
theorem ApplyPrim.ownStep {Q : Nat → Prop} {hf : Nat → Nat} {E : RuntimeEnv A}
    {p : ApplyPrim} {e : RunState} {t : ApplySnap}
    (hd : Discipline Q hf e) (hl : e.Laid A hf) (ht : e.g.TokensOK) (hidle : e.g.CallIdle)
    (hI : ApplyPrimI A E p (e.g.V, e.g.rd) t) (hD : ApplyPrimDom Q p e t) (hC : ApplyPrimCtx p e) :
    ∃ (u : RunState) (c c' : Nat → Nat), ApplyPrimPost p e t u ∧
      OwnStepM A Ψ Q (fun _ => True) hf c c' e u := by
  cases p with
  | dec w =>
    obtain ⟨hfr, hch⟩ := hD
    have hdom := hd.dropPreGlobal hl hC hfr
    obtain ⟨L₂, hS, hL₂, hG, -⟩ := hdom.decRef_skips hI
    have hown : OwnStepM A Ψ Q (fun _ => True) hf (single w) (fun _ => 0) e
        ⟨⟨t.1, t.2, fun q => e.g.held q + 0 - single w q, e.g.L ++ L₂, e.g.D, e.g.dels,
          e.g.raw, e.g.resv, e.g.marks, e.g.pend⟩, fun q => e.mine q + 0 - single w q, e.mineTok,
          e.hfTok, e.callWin⟩ :=
      OwnPrimStep.ownStep ⟨⟨.decRef hdom hI hL₂ hS, rfl, rfl, by simpa [GState.Inv] using hG,
        rfl, rfl, rfl, rfl, rfl⟩,
        fun x ox hq hx hpos => DecRef.heap_eq_of_not_touches hI (hch x ox hq hx hpos),
        single_le_of_one_le hC, rfl, fun h0 => absurd (h0 w) (by simp), rfl, rfl, hidle⟩
    simp only [Nat.add_zero] at hown
    exact ⟨_, _, _, ⟨L₂, hS, rfl⟩, hown⟩
  | inc w =>
    obtain ⟨f, o, hf1, ho, hw⟩ := hC
    exact ⟨_, _, _, rfl, OwnStep.incOneRun e hd hl hidle hf1 ho hw hD hI⟩
  | free f =>
    obtain ⟨hf1, o, ho, hrc, hk⟩ := hC
    obtain ⟨hso, hab, hQf⟩ := hD o ho
    exact ⟨_, _, _, ⟨o, ho, rfl⟩, OwnStep.freeOneRun e hd hl hidle hf1 ho hrc hk hso hab hQf hI⟩
  | retire f n =>
    obtain ⟨hf1, o, ho, hrc⟩ := hC
    obtain ⟨hso, hQf⟩ := hD
    obtain ⟨hb, ⟨o', ho', hn⟩, rfl⟩ := hI
    rw [ho] at ho'; cases ho'; subst hn
    exact ⟨_, _, _, ⟨o, ho, rfl⟩, OwnStep.retireStep e hd hl ht ho hrc hb hso hf1 hQf hidle⟩
  | freeRetired f n rd₀ =>
    exact ⟨_, _, _, rfl, OwnStep.freeTokRun e hl ht hidle hC hI⟩
  | alloc r n =>
    obtain ⟨hfb, hmx, hV, hw, -⟩ := hI
    exact ⟨_, _, _, rfl, OwnStep.allocOneRun e hC ht hidle hfb hmx hV hw⟩
  | store r n q bs =>
    obtain ⟨hpend, h1, h2, rfl⟩ := hI
    obtain ⟨hraw, hmt⟩ := hC
    have hst := OwnStep.initStep (A := A) (Ψ := Ψ) (Q := Q) (hf := hf) e hraw hpend hmt h1 h2
      (writeBytes_writesOnly e.g.rd q bs)
      (fun b hb hne => ((hl.2.2.1 (r, n) hpend).2.2.2 b (ht.2.1 b hb) hne).symm) hidle
    exact ⟨_, _, _, rfl, hst⟩
  | adopt r o =>
    obtain ⟨hpend, hr0, hobj, hz, rfl⟩ := hI
    obtain ⟨hraw, hmt, hrc, hah, hrefs⟩ := hC
    exact ⟨_, _, _, rfl, OwnStep.adoptAtRun e hd hraw hpend hmt hr0 hobj hz hrc hah hrefs hidle⟩

/-- What every operation's end keeps: the markings and the caller's
tokens. -/
theorem ApplyPrimPost.kept {p : ApplyPrim} {e u : RunState} {t : ApplySnap}
    (h : ApplyPrimPost p e t u) : u.g.marks = e.g.marks ∧ u.hfTok = e.hfTok ∧ u.g.V = t.1 ∧
      u.g.rd = t.2 := by
  cases p <;> simp only [ApplyPrimPost] at h
  all_goals first
    | (obtain ⟨_, _, rfl⟩ := h; exact ⟨rfl, rfl, rfl, rfl⟩)
    | (subst h; exact ⟨rfl, rfl, rfl, rfl⟩)

/-- **An operation's end is a state the application's run reaches**: one
own step (protecting `Q₀`, among the other threads' steps protecting
`Q`) from such a state keeps the discipline, the layout and the tokens,
and, keeping the markings, the call idle. -/
theorem ApplyPrim.ready {Q₀ Q : Nat → Prop} {hf : Nat → Nat} (hQ₀ : ∀ x, Q₀ x → Q x)
    (hM : ∀ x, Q x → ¬ Q₀ x → 0 < hf x) {p : ApplyPrim} {e u : RunState} {t : ApplySnap}
    {c c' : Nat → Nat} (hr : ApplyReady A Q hf e) (hs : OwnStepM A Ψ Q₀ (fun _ => True) hf c c' e u)
    (hP : ApplyPrimPost p e t u) : ApplyReady A Q hf u := by
  obtain ⟨hd, hl, ht, hi⟩ := hr
  have hrun : GRun (OwnStepM A Ψ Q₀ Q hf) (OtherStep A Ψ Q hf) _ _ e u :=
    GRun.own (hs.monoM fun _ _ => trivial) (.done _)
  have hm := hP.kept.1
  exact ⟨(hrun.callMut hd hQ₀ hM).1, hrun.laidMut hd hQ₀ hM hl, hrun.tokensMut hd hQ₀ hM hl ht,
    fun r hr' => hi r (hm ▸ hr')⟩

/-! ## A phase's walk -/

/-- **A phase's operations among other threads' steps as one run of the
caller's.** For a phase whose operations are `ps`, logged as `log`
(`ApplyStepsI`, from the view and bytes of the caller's state `u`), its
walk realized (`ApplyPhaseEnv`, with the continuation `K`) and its
domain (`ApplyPhaseDom`, with `K'`), and an invariant `I` of the index
of the next operation (counted from 0), the remaining operations and
the state, which the inner steps the policy admits before an operation
`k ≥ 1` keep at the same index (`hgap`), which gives each operation what
its phase gives it (`hctx`), which each operation's end keeps at the
next index (`hpost`), and under which
the call holds at least `B` (`hfloor`): from a state the application's
run reaches, the phase is a run of the caller's own steps and the inner
steps, every own step's state above `B`, to a state at the log's last
view and bytes, which the run reaches, at which `I` holds, at some
index, of no operation left and both continuations hold. -/
theorem ApplyPhase.walk {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {E : RuntimeEnv A}
    {Bi : ApplyStepPolicy} {op : ApplyPhaseOp} {B : Nat → Nat}
    (hQ₀ : ∀ x, Q₀ x → Q x) (hM : ∀ x, Q x → ¬ Q₀ x → 0 < hf x)
    (I : Nat → List ApplyPrim → RunState → Prop)
    (hgap : ∀ k p ps u g e, k ≠ 0 → Bi op.policyView k g → I k (p :: ps) u → ApplyReady A Q hf u →
      ApplyGapTrace A Ψ Q hf u g e → I k (p :: ps) e)
    (hctx : ∀ k p ps e, I k (p :: ps) e → ApplyReady A Q hf e → ApplyPrimCtx p e)
    (hpost : ∀ k p ps e t u, I k (p :: ps) e → ApplyReady A Q hf e → ApplyPrimI A E p (e.g.V, e.g.rd) t →
      ApplyPrimDom Q₀ p e t → ApplyPrimPost p e t u → ApplyReady A Q hf u → I (k + 1) ps u)
    (hfloor : ∀ k ps u, I k ps u → ∀ q, B q ≤ u.mine q) :
    ∀ {ps : List ApplyPrim} {s₀ : ApplySnap} {log : ApplyPhaseLog} {t : ApplySnap},
      ApplyStepsI A E ps s₀ log t → ∀ (k : Nat) (u : RunState) (K K' : RunState → Prop),
      (u.g.V, u.g.rd) = s₀ → I k ps u → ApplyReady A Q hf u →
      ApplyPhaseEnv A Ψ Q hf Bi op k ps log u K → ApplyPhaseDom A Ψ Q₀ Q hf E Bi op k ps u K' →
      ∃ (c c' : Nat → Nat) (w : RunState),
        GRun (fun c p s s' => OwnStepM A Ψ Q₀ Q hf c p s s' ∧ ∀ q, B q ≤ s'.mine q)
          (OtherStep A Ψ Q hf) c c' u w ∧
        (w.g.V, w.g.rd) = t ∧ ApplyReady A Q hf w ∧ (∃ k', I k' [] w) ∧ K w ∧ K' w ∧ w.hfTok = u.hfTok := by
  intro ps s₀ log t h
  induction h with
  | nil s =>
    intro k u K K' hu hI hr hE hD
    exact ⟨_, _, u, .done u, hu, hr, ⟨k, hI⟩, hE, hD hr, rfl⟩
  | @cons p ps s t' t g log hp _ ih =>
    intro k u K K' hu hI hr hE hD
    -- the other threads' steps before the operation, realized
    obtain ⟨e, htr, hpol, hIe, hEk⟩ : ∃ e, ApplyGapTrace A Ψ Q hf u g e ∧
        (if k = 0 then g = [] else Bi op.policyView k g) ∧ I k (p :: ps) e ∧
        (ApplyReady A Q hf e → ∀ u', ApplyPrimPost p e t' u' → ApplyReady A Q hf u' →
          ApplyPhaseEnv A Ψ Q hf Bi op (k + 1) ps log u' K) := by
      by_cases hk : k = 0
      · subst hk
        simp only [ApplyPhaseEnvP, ↓reduceIte] at hE
        obtain ⟨rfl, hE⟩ := hE
        exact ⟨u, .nil u, by simp, hI, hE⟩
      · simp only [ApplyPhaseEnvP, hk, ↓reduceIte] at hE
        obtain ⟨hB, e, htr, hE⟩ := hE
        exact ⟨e, htr, by simp [hk, hB], hgap k p ps u g e hk hB hI hr htr, hE⟩
    obtain ⟨hd, hl, ht, hi⟩ := hr
    obtain ⟨⟨c₁, p₁, hr₁⟩, hd₁, hl₁, ht₁, hi₁, hm₁, -, hh₁, he₁⟩ := htr.facts hd hl ht hi
    have hre : ApplyReady A Q hf e := ⟨hd₁, hl₁, ht₁, hi₁⟩
    have hp' : ApplyPrimI A E p (e.g.V, e.g.rd) t' := by rw [he₁, hu]; exact hp
    obtain ⟨hdom, hnext⟩ := hD g e hpol htr hre t' hp'
    obtain ⟨u', c, c', hP, hst⟩ := ApplyPrim.ownStep (Ψ := Ψ) (hd₁.mono hQ₀) hl₁ ht₁ hi₁ hp' hdom
      (hctx k p ps e hIe hre)
    have hru' := ApplyPrim.ready hQ₀ hM hre hst hP
    have hI' := hpost k p ps e t' u' hIe hre hp' hdom hP hru'
    obtain ⟨hmk, hhf, hV', hrd'⟩ := hP.kept
    obtain ⟨c₂, c₂', w, hrun, hw, hrw, hIw, hKw, hK'w, hhw⟩ :=
      ih (k + 1) u' K K' (by rw [hV', hrd']) hI' hru' (hEk hre u' hP hru') (hnext u' hP hru')
    refine ⟨_, _, w, hr₁.envAbove.append (.own ⟨hst.monoM fun _ _ => trivial, hfloor (k + 1) ps u' hI'⟩ hrun),
      hw, hrw, hIw, hKw, hK'w, by rw [hhw, hhf, hh₁]⟩


/-- A phase's walk realized with one continuation is realized with any
weaker one. -/
theorem ApplyPhaseEnvP.mono {Q Pw : Nat → Prop} {hf : Nat → Nat} {Bi : ApplyStepPolicy}
    {op : ApplyPhaseOp} {K K' : RunState → Prop} (hK : ∀ u, K u → K' u) :
    ∀ {k : Nat} {ps : List ApplyPrim} {log : ApplyPhaseLog} {u : RunState},
      ApplyPhaseEnvP A Ψ Q Pw hf Bi op k ps log u K → ApplyPhaseEnvP A Ψ Q Pw hf Bi op k ps log u K'
  | _, [], [], u, h => hK u h
  | _, [], _ :: _, _, h => by simp [ApplyPhaseEnvP] at h
  | _, _ :: _, [], _, h => by simp [ApplyPhaseEnvP] at h
  | k, _ :: _, (_, _) :: _, _, h => by
    by_cases hk : k = 0
    · subst hk
      simp only [ApplyPhaseEnvP, ↓reduceIte] at h ⊢
      exact ⟨h.1, fun hr u' hP hr' => ApplyPhaseEnvP.mono hK (h.2 hr u' hP hr')⟩
    · simp only [ApplyPhaseEnvP, hk, ↓reduceIte] at h ⊢
      obtain ⟨hB, e, htr, h⟩ := h
      exact ⟨hB, e, htr, fun hr u' hP hr' => ApplyPhaseEnvP.mono hK (h hr u' hP hr')⟩

end LeanObjectModel
