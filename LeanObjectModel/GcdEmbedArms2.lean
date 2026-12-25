/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.GcdEmbedArms

/-!
# The gcd call's own edges, continued: the pairs and the ordinary steps

Not trusted (docs/TRUST.md, *Not trusted*): lemmas. The second half of
`DecInvCore.arm_*`'s counterpart (`GcdEmbedArms.lean`): the pairs'
adoptions, which store the call's references in a fresh object
(`TempRunS`'s `store` when one of them is `t`), their retirements, and
the ordinary own steps.
-/

@[expose] public section

namespace LeanObjectModel
variable {A : AddrProfile}

/-! ## Facts of the pairs -/

theorem GcdRawKept.retired {cur : GcdCursor} {ex : List (Nat × Nat)} {s s' : RunState}
    (hk : GcdRawKept cur ex s s') (h : ∀ blk ∈ cur.rawBlocks, s.mineTok blk ∧ blk ∈ s.g.raw)
    {blk : Nat × Nat} (hb : blk ∈ cur.rawBlocks) (hex : blk ∉ ex) :
    s'.mineTok blk ∧ blk ∈ s'.g.raw := by
  obtain ⟨hc, -, hm, -⟩ := hk blk hb hex
  obtain ⟨h1, h2⟩ := h blk hb
  exact ⟨hm.mpr h1, List.count_pos_iff.mp (hc ▸ List.count_pos_iff.mpr h2)⟩

/-- A pair's references to a non-scalar `t`: its fields equal to `t`. -/
theorem gcd_refs_pair (h : ObjHdr) (f₀ f₁ : Nat) {t : Nat} (ht : ¬ IsScalar t) :
    (h, ObjBody.ctor [f₀, f₁] []).2.refs.count t =
      (if f₀ = t then 1 else 0) + (if f₁ = t then 1 else 0) := by
  rw [ctor_refs_count ht]
  by_cases h0 : f₀ = t <;> by_cases h1 : f₁ = t <;> simp [h0, h1]

theorem gcdHolders_nil {t : Nat} {cur : GcdCursor} (h1 : ¬ gcdLive cur.st) (h2 : ¬ gcdLive cur.res) :
    gcdHolders t cur = [] := by
  unfold gcdHolders
  unfold gcdLive at h1 h2
  revert h1 h2
  rcases cur.st with _ | (⟨q, f₀, f₁⟩ | ⟨q, e⟩) <;> rcases cur.res with _ | (⟨q', f₀', f₁'⟩ | ⟨q', e'⟩) <;>
    simp

/-- No result pair is live at a state's making. -/
theorem GcdInvCore.res_dead {Q : Nat → Prop} {hf : Nat → Nat} {tid : Nat} {g : GcdArgs} {t : Nat}
    {W : List Nat} {φ : PhaseR} {cur cur₁ : GcdCursor} {s : RunState} {pre l : List GcdAct}
    {act : GcdAct} (hI : GcdInvCore Q hf tid g t W (φ, cur) s) (hr : cur.rest = pre ++ act :: l)
    (hpre : GcdAnnots g s pre cur cur₁) (h1 : act.stMade = true) (h2 : act.resEnds = false) :
    ¬ gcdLive cur₁.res := by
  have hA := hpre.annot
  intro hl
  have key : ∀ m, gcdFirst GcdAct.resEnds GcdAct.stMade (m ++ act :: l) →
      (∀ a ∈ m, a.annot = true) → False := fun m hm hmA => by
    obtain ⟨-, h'⟩ := gcdFirst_append hm fun a ha => (GcdAct.annot_facts (hmA a ha)).2.2.1
    rcases h' with h' | ⟨h', -⟩
    · rw [h2] at h'; cases h'
    · rw [h1] at h'; cases h'
  by_cases hc : cur₁.res = cur.res
  · rw [hc] at hl
    exact key pre (hr ▸ hI.resLive hl) hA
  · obtain ⟨p₁, p₂, e⟩ := List.append_of_mem (hpre.res_new hc)
    exact key p₂ (hI.word.resAfter p₁ .bindRes (p₂ ++ act :: l) (by rw [hr, e]; simp) rfl)
      fun a ha => hA a (by rw [e]; simp [ha])

/-- No state pair is live at a result pair's making. -/
theorem GcdInvCore.st_dead {Q : Nat → Prop} {hf : Nat → Nat} {tid : Nat} {g : GcdArgs} {t : Nat}
    {W : List Nat} {φ : PhaseR} {cur cur₁ : GcdCursor} {s : RunState} {pre l : List GcdAct}
    {act : GcdAct} (hI : GcdInvCore Q hf tid g t W (φ, cur) s) (hr : cur.rest = pre ++ act :: l)
    (hpre : GcdAnnots g s pre cur cur₁) (h1 : act.resMade = true) (h2 : act.stEnds = false) :
    ¬ gcdLive cur₁.st := by
  have hA := hpre.annot
  rw [hpre.shape.2.2.2]
  intro hl
  have := hI.stLive hl
  rw [hr] at this
  obtain ⟨-, h'⟩ := gcdFirst_append this fun a ha => (GcdAct.annot_facts (hA a ha)).1
  rcases h' with h' | ⟨h', -⟩
  · rw [h2] at h'; cases h'
  · rw [h1] at h'; cases h'

theorem GcdAnnotShape.res_live {g : GcdArgs} {cur cur₁ : GcdCursor} (h : GcdAnnotShape g cur cur₁)
    (hl : gcdLive cur.res) : cur₁.res = cur.res := by
  rcases h.2.2.1 with e | ⟨e, -⟩
  · exact e
  · rw [e] at hl; exact absurd hl id

/-! ## The pairs' adoptions -/

section Adopt

variable {Q : Nat → Prop} {hf : Nat → Nat} {tid : Nat} {g : GcdArgs} {t : Nat}
  {cur cur₁ cur' : GcdCursor} {s s' : RunState} {pre : List GcdAct} {act : GcdAct}
  {Ψ : RetPolicy} {c p : Nat → Nat}

/-- **An adoption storing the call's references `f₀`, `f₁` in a fresh
pair `q`** (the cursor's facts given): the invariant's core kept;
labelled `TempRunS`'s `store` when a field is `t`, its references to `t`
moved into a new holder, else an ordinary own step. -/
theorem GcdInvCore.adopt_gen (hI : GcdInvCore Q hf tid g t [] (.idle, cur) s)
    (hr : cur.rest = pre ++ act :: cur'.rest) (hpre : GcdAnnots g s pre cur cur₁)
    (hact : act.annot = false) (hev0 : ∀ φ' l, act.ev g t s φ' cur l = [])
    (hnla : ∀ r, act ≠ .inc r .land) (hnch : ∀ r, act ≠ .inc r .check) (hrd : act.resvDrop = false)
    (hown : OwnE_R A Ψ Q Q tid hf [] .idle c p s s' .idle)
    {q f₀ f₁ : Nat} {h : ObjHdr} (hD : DecAdopts A c p s s' q (h, .ctor [f₀, f₁] [])) (hqt : q ≠ t)
    (hcnt : gcdCnt t cur' + gcdIs t (some f₀) + gcdIs t (some f₁) = gcdCnt t cur)
    (hY : (if cur'.y = some t then gcdDY cur'.rest else 0) =
      (if cur.y = some t then gcdDY cur.rest else 0))
    (hresv : cur'.resv = cur.resv)
    (hS0 : gcdHolders t cur = [])
    (hS1 : gcdHolders t cur' = if f₀ = t ∨ f₁ = t then [q] else [])
    (hstL : gcdLive cur'.st → gcdFirst GcdAct.stEnds GcdAct.resMade cur'.rest)
    (hresL : gcdLive cur'.res → gcdFirst GcdAct.resEnds GcdAct.stMade cur'.rest)
    (hone : ¬ (gcdLive cur'.st ∧ gcdLive cur'.res))
    (hret : ∀ blk ∈ cur'.rawBlocks, s'.mineTok blk ∧ blk ∈ s'.g.raw) :
    GcdInvCore Q hf tid g t (s.g.callW [] s'.g) (.idle, cur') s' ∧
      TempLabel A Ψ Q Q tid hf t PhaseR Unit relOfR (ScalarFillLab A) [] .idle c p s s' .idle
        (gcdT g t cur s) (gcdT g t cur' s') (GcdStepEv g t s .idle cur cur') := by
  have hA := hpre.annot
  have hw : GcdWordOK (pre ++ act :: cur'.rest) := hr ▸ hI.word
  have hseq := hown.idle_seqOwn
  have hnl : ∀ r' l, cur.rest ≠ .inc r' .land :: l := by
    rw [hr]; exact gcd_head_not_land hA hnla
  have hnl' : ∀ r' l, cur'.rest ≠ .inc r' .land :: l := hw.next_not_land hnch
  have hchk : gcdOpenChk g cur = none := gcdOpenChk_none hnl
  have hnc : ∀ b, .staleCheck tid b ∉ s.g.pend := fun b hb => by
    have h0 := hI.checks b
    dsimp only at h0
    rw [hchk] at h0
    simp only [reduceCtorEq, ↓reduceIte] at h0
    exact (List.count_eq_zero.mp h0) hb
  obtain ⟨hcf, hpf, -, -⟩ := hD.facts
  obtain ⟨hA', hq0, hq1⟩ := hD
  obtain ⟨hnw, hpend, hmarks⟩ := OwnStepS.allocAct hseq hA'
    (.inl fun e => by rw [e, hq0] at hq1; cases hq1) hnc
  have hcw := WriterEdge.callW_nil_of_not hnw
  have hd' := SeqR.own_disc (Or.inl ⟨rfl, rfl, hseq⟩) hI.disc (fun _ h => h) (fun _ h hn => absurd h hn)
  rw [hcw] at hd' ⊢
  have hk : c t = (if f₀ = t then 1 else 0) + (if f₁ = t then 1 else 0) := by
    rw [hcf t, gcd_refs_pair h f₀ f₁ hI.scalar]
  have hmine : s'.mine t = s.mine t - c t := by
    rw [hseq.notW_mine hnw]; simp only []; rw [hpf t, single_ne (Ne.symm hqt)]; simp
  have hcons := hseq.notW_consumed hnw t
  have hc := hI.count
  simp only [gcdRelOpen_idle, ↓reduceIte] at hc
  have hIs : ∀ f, gcdIs t (some f) = if f = t then 1 else 0 := fun f => gcdIs_some t f
  -- the spare reference and the references stored are among the call's
  have hsp : gcdSpare t cur' ↔ gcdSpare t cur := by
    have : cur'.rest.any GcdAct.resvDrop = cur.rest.any GcdAct.resvDrop := by
      rw [hr, List.any_append, List.any_cons, hrd]
      have : pre.any GcdAct.resvDrop = false :=
        List.any_eq_false.mpr fun a ha => by rw [(GcdAct.annot_facts (hA a ha)).2.2.2.2.2.2]; nofun
      rw [this]; rfl
    simp only [gcdSpare, hresv, this]
  have hspn : (if gcdSpare t cur' then 1 else 0) = (if gcdSpare t cur then 1 else 0) := by
    by_cases h : gcdSpare t cur
    · simp [h, hsp.mpr h]
    · have h' : ¬ gcdSpare t cur' := fun h' => h (hsp.mp h')
      simp [h, h']
  have hbound : (if gcdSpare t cur then 1 else 0) + c t ≤ s.mine t := by
    have hY0 : 0 ≤ (if cur'.y = some t then gcdDY cur'.rest else 0) := by
      split
      · exact hw.after.winNeg [] _ rfl
      · exact Int.le_refl 0
    have hn := fun o => gcdIs_nonneg t o
    have hge : gcdIs t cur'.resv ≤ gcdCnt t cur' := by
      have := hn cur'.ra; have := hn cur'.rb; have := hn cur'.x; have := hn cur'.y
      have := hn cur'.ltZero; have := hn cur'.quot; have := hn cur'.rem; have := hn cur'.fin0
      have := hn (gcdZeroRef cur')
      unfold gcdCnt; omega
    have hrv : gcdSpare t cur → gcdIs t cur'.resv = 1 := fun h => by simp [gcdIs, hresv, h.1]
    have := hn cur'.resv
    rw [← hY] at hc
    rw [hIs, hIs] at hcnt
    rw [hk]
    by_cases hs : gcdSpare t cur
    · have := hrv hs; simp only [hs, ↓reduceIte]
      split <;> split <;> omega
    · simp only [hs, ↓reduceIte]
      split <;> split <;> omega
  refine ⟨⟨hd', rfl, hI.scalar, hw.after, ?_, fun b => ?_,
    DecRelInv.idle_of (GState.releasers_congr hpend hA'.kept.2.2 (by rw [hmarks])) hI.rel,
    fun _ _ _ h => (by cases h), hret, fun hn => ?_, hstL, hresL, hone⟩, ?_⟩
  · show (s'.mine t : Int) = gcdCnt t cur' + (if cur'.y = some t then gcdDY cur'.rest else 0) -
      (if gcdRelOpen t .idle cur' then 1 else 0)
    have hm' : (s'.mine t : Int) = s.mine t - c t := by rw [hmine]; omega
    simp only [gcdRelOpen_idle, ↓reduceIte, hY, hm']
    rw [hIs, hIs] at hcnt
    by_cases h0 : f₀ = t <;> by_cases h1 : f₁ = t <;> simp [h0, h1] at hk hcnt <;> omega
  · show s'.g.pend.count _ = if gcdOpenChk g cur' = some b then 1 else 0
    rw [hpend, gcdOpenChk_none hnl']
    have h0 := hI.checks b
    dsimp only at h0
    rw [hchk] at h0
    exact h0
  · rw [hresv] at hn
    have := hI.resvOnce hn
    rw [List.any_eq_false] at this ⊢
    exact fun a ha => this a (by rw [hr]; simp [ha])
  · rw [GcdStepEv.of_action hA hact hr, hev0]
    have hi0 : (gcdT g t cur s).inc = false := by simp [gcdT, gcdIncOpen_false hnl]
    have hi1 : (gcdT g t cur' s').inc = false := by simp [gcdT, gcdIncOpen_false hnl']
    obtain ⟨N, hN⟩ : ∃ N, (gcdT g t cur' s').n = N := ⟨_, rfl⟩
    have hn : (gcdT g t cur s).n = N + c t := by
      rw [← hN]; simp only [gcdT]; rw [hspn, hmine]; omega
    by_cases hft : f₀ = t ∨ f₁ = t
    · simp only [hft, ↓reduceIte] at hS1
      have hpos : 0 < c t := by
        rw [hk]; rcases hft with e | e <;> simp only [e, ↓reduceIte] <;> split <;> omega
      rw [TempPh.eq_mk (S := []) hn (by simp only [gcdT]; exact hS0) hi0,
        TempPh.eq_mk (S := [q]) hN (by simp only [gcdT]; exact hS1) hi1]
      exact .atomic rfl rfl hnw (.store hseq hA' hqt hq0 hq1 (by rw [← hcf t]) hpos nofun)
    · simp only [hft, ↓reduceIte] at hS1
      have hc0 : c t = 0 := by
        rw [hk]; simp only [not_or] at hft; simp [hft.1, hft.2]
      rw [hc0, Nat.add_zero] at hn
      rw [show gcdT g t cur' s' = gcdT g t cur s by
        rw [TempPh.eq_mk (x := gcdT g t cur' s') (n := (gcdT g t cur s).n) (by rw [hN, hn])
          (S := (gcdT g t cur s).S) (by simp only [gcdT]; rw [hS1, hS0]) hi1, TempPh.eq_mk rfl rfl hi0]]
      exact .own rfl rfl hnw hseq (by rw [hc0]; simp only [gcdT]; omega) hi0
        (by simp only [gcdT, hS0]; nofun)

end Adopt

theorem gcdDY_step {pre l : List GcdAct} {act : GcdAct} (hpre : ∀ a ∈ pre, a.annot = true)
    (hd : act.delim = false) (hw : act.divW = 0) : gcdDY (pre ++ act :: l) = gcdDY l := by
  rw [gcdDY_append_of (fun a ha => (GcdAct.annot_facts (hpre a ha)).2.2.2.1),
    gcdW_quiet (fun a ha => (GcdAct.annot_facts (hpre a ha)).2.2.2.2.1), gcdDY_cons_of hd, hw]
  omega

section AdoptArms

variable {Q : Nat → Prop} {hf : Nat → Nat} {tid : Nat} {g : GcdArgs} {t : Nat}
  {cur cur₁ cur' : GcdCursor} {s s' : RunState} {pre : List GcdAct}
  {W : List Nat} {φ φ' : PhaseR} {Ψ : RetPolicy} {c p : Nat → Nat}

theorem GcdCursor.not_mem_heapOps {g : GcdArgs} {cur : GcdCursor} {q t : Nat} (hq : q ∉ cur.addrs g)
    (ht : t ∈ g.heapOps) : q ≠ t := fun e => hq (e ▸ List.mem_append_left _ (List.mem_append_left _ ht))

/-- **The state's adoption** (`adoptState`): the operands' references
stored in the fresh state pair. -/
theorem GcdInvCore.arm_adoptState (hI : GcdInvCore Q hf tid g t W (φ, cur) s)
    (ht : g.target = some t) (hr : cur.rest = pre ++ .adoptState :: cur'.rest)
    (hpre : GcdAnnots g s pre cur cur₁)
    (hop : GcdActOp A tid hf g W φ c p s s' φ' cur₁ cur' .adoptState)
    (hown : OwnE_R A Ψ Q Q tid hf W φ c p s s' φ') :
    GcdInvCore Q hf tid g t (s.g.callW W s'.g) (φ', cur') s' ∧
      TempLabel A Ψ Q Q tid hf t PhaseR Unit relOfR (ScalarFillLab A) W φ c p s s' φ'
        (gcdT g t cur s) (gcdT g t cur' s') (GcdStepEv g t s φ' cur cur') := by
  have hW := hI.W_nil
  subst hW
  have htm := GcdArgs.target_mem ht
  obtain ⟨rfl, rfl, hst0, hRK, q, ra, rb, h, hra, hrb, hqn, -, hD, -, hcur'⟩ := hop
  have hsh := hpre.shape
  obtain ⟨-, hcnt₁, -, hy₁, hresv₁, hst₁, hblk₁, -⟩ := hsh.keeps htm
  have hA := hpre.annot
  have hw : GcdWordOK (pre ++ .adoptState :: cur'.rest) := hr ▸ hI.word
  have hres1 : ¬ gcdLive cur₁.res := hI.res_dead hr hpre rfl rfl
  have hres0 : ¬ gcdLive cur.res := fun hl => hres1 (by rw [hsh.res_live hl]; exact hl)
  have hres' : cur'.res = cur₁.res := by rw [hcur']
  refine hI.adopt_gen hr hpre rfl (fun _ _ => rfl) nofun nofun rfl hown hD
    (GcdCursor.not_mem_heapOps hqn htm) ?_ ?_ (by rw [hcur']; exact hresv₁)
    (gcdHolders_nil (by rw [← hst₁, hst0]; nofun) hres0) ?_
    (fun _ => hw.stAfter pre .adoptState cur'.rest rfl rfl)
    (fun h => absurd (hres' ▸ h) hres1) (fun ⟨_, h⟩ => hres1 (hres' ▸ h)) ?_
  · rw [← hcnt₁, hcur']; simp only [gcdCnt, gcdZeroRef, hra, hrb, gcdIs_none]; omega
  · have : cur'.y = cur.y := by rw [hcur']; exact hy₁
    rw [this, hr, gcdDY_step hA rfl rfl]
  · rw [hcur']; unfold gcdHolders
    revert hres1
    rcases cur₁.res with _ | (⟨_, _, _⟩ | ⟨_, _⟩) <;> simp [gcdLive]
  · intro blk hb
    have : cur'.rawBlocks = cur₁.rawBlocks := by
      rw [hcur']; simp only [GcdCursor.rawBlocks, GcdPair.block, hst0]
    rw [this] at hb
    exact hRK.retired (hblk₁ ▸ hI.retired) hb List.not_mem_nil

/-- **The `lt` result's adoption** (`adoptResMoved`): the zero and the
dividend moved into the fresh result pair. -/
theorem GcdInvCore.arm_adoptResMoved (hI : GcdInvCore Q hf tid g t W (φ, cur) s)
    (ht : g.target = some t) (hr : cur.rest = pre ++ .adoptResMoved :: cur'.rest)
    (hpre : GcdAnnots g s pre cur cur₁)
    (hop : GcdActOp A tid hf g W φ c p s s' φ' cur₁ cur' .adoptResMoved)
    (hown : OwnE_R A Ψ Q Q tid hf W φ c p s s' φ') :
    GcdInvCore Q hf tid g t (s.g.callW W s'.g) (φ', cur') s' ∧
      TempLabel A Ψ Q Q tid hf t PhaseR Unit relOfR (ScalarFillLab A) W φ c p s s' φ'
        (gcdT g t cur s) (gcdT g t cur' s') (GcdStepEv g t s φ' cur cur') := by
  have hW := hI.W_nil
  subst hW
  have htm := GcdArgs.target_mem ht
  obtain ⟨rfl, rfl, hres0, hRK, q, z, x, h, hx, hz, hqn, -, hD, -, hcur'⟩ := hop
  have hsh := hpre.shape
  obtain ⟨-, hcnt₁, -, hy₁, hresv₁, hst₁, hblk₁, -⟩ := hsh.keeps htm
  have hA := hpre.annot
  have hw : GcdWordOK (pre ++ .adoptResMoved :: cur'.rest) := hr ▸ hI.word
  have hst1 : ¬ gcdLive cur₁.st := hI.st_dead hr hpre rfl rfl
  have hresc : ¬ gcdLive cur.res := fun hl => by
    have := hsh.res_live hl; rw [hres0] at this; rw [← this] at hl; exact hl
  have hst' : cur'.st = cur₁.st := by rw [hcur']
  refine hI.adopt_gen hr hpre rfl (fun _ _ => rfl) nofun nofun rfl hown hD
    (GcdCursor.not_mem_heapOps hqn htm) ?_ ?_ (by rw [hcur']; exact hresv₁)
    (gcdHolders_nil (by rw [← hst₁]; exact hst1) hresc) ?_
    (fun h => absurd (hst' ▸ h) hst1) (fun _ => hw.resAfter pre .adoptResMoved cur'.rest rfl rfl)
    (fun ⟨h, _⟩ => hst1 (hst' ▸ h)) ?_
  · rw [← hcnt₁, hcur']; simp only [gcdCnt, gcdZeroRef, hx, hz, gcdIs_none]; omega
  · have : cur'.y = cur.y := by rw [hcur']; exact hy₁
    rw [this, hr, gcdDY_step hA rfl rfl]
  · rw [hcur']; unfold gcdHolders
    revert hst1
    rcases cur₁.st with _ | (⟨_, _, _⟩ | ⟨_, _⟩) <;> simp [gcdLive]
  · intro blk hb
    have : cur'.rawBlocks = cur₁.rawBlocks := by
      rw [hcur']; simp only [GcdCursor.rawBlocks, GcdPair.block, hres0]
    rw [this] at hb
    exact hRK.retired (hblk₁ ▸ hI.retired) hb List.not_mem_nil

/-- **The state's re-adoption** (`readopt`): the divisor and the
remainder stored in the retired result's block, the new state. -/
theorem GcdInvCore.arm_readopt (hI : GcdInvCore Q hf tid g t W (φ, cur) s)
    (ht : g.target = some t) (hR : GcdRoles g cur) (hr : cur.rest = pre ++ .readopt :: cur'.rest)
    (hpre : GcdAnnots g s pre cur cur₁)
    (hop : GcdActOp A tid hf g W φ c p s s' φ' cur₁ cur' .readopt)
    (hown : OwnE_R A Ψ Q Q tid hf W φ c p s s' φ') :
    GcdInvCore Q hf tid g t (s.g.callW W s'.g) (φ', cur') s' ∧
      TempLabel A Ψ Q Q tid hf t PhaseR Unit relOfR (ScalarFillLab A) W φ c p s s' φ'
        (gcdT g t cur s) (gcdT g t cur' s') (GcdStepEv g t s φ' cur cur') := by
  have hW := hI.W_nil
  subst hW
  have htm := GcdArgs.target_mem ht
  obtain ⟨rfl, rfl, hst0, -, -, q, e, y, r, h, hres1, hy, hrem, hRK, -, hD, -, -, hcur'⟩ := hop
  have hsh := hpre.shape
  obtain ⟨-, hcnt₁, -, hy₁, hresv₁, hst₁, hblk₁, -⟩ := hsh.keeps htm
  have hA := hpre.annot
  have hw : GcdWordOK (pre ++ .readopt :: cur'.rest) := hr ▸ hI.word
  have hres : cur.res = some (.retired q e) := by
    rcases hsh.2.2.1 with h' | ⟨-, _, _, _, -, -, -, h'⟩
    · rw [← h', hres1]
    · rw [hres1] at h'; cases h'
  have hst : cur.st = none := by rw [← hst₁, hst0]
  have hqt : q ≠ t := by
    intro he
    apply hR.2.2 q (by simp [GcdCursor.blocks, hres])
    rw [he]; simp [GcdCursor.refs, htm]
  refine hI.adopt_gen hr hpre rfl (fun _ _ => rfl) nofun nofun rfl hown hD hqt ?_ ?_
    (by rw [hcur']; exact hresv₁)
    (gcdHolders_nil (by rw [hst]; nofun) (by rw [hres]; nofun)) ?_
    (fun _ => hw.stAfter pre .readopt cur'.rest rfl rfl) (fun h => by rw [hcur'] at h; exact False.elim h)
    (fun ⟨_, h⟩ => by rw [hcur'] at h; exact False.elim h) ?_
  · rw [← hcnt₁, hcur']; simp only [gcdCnt, gcdZeroRef, hy, hrem, gcdIs_none]; omega
  · have : cur'.y = none := by rw [hcur']
    rw [this, hr, gcdDY_append_of (fun a ha => (GcdAct.annot_facts (hA a ha)).2.2.2.1),
      gcdW_quiet (fun a ha => (GcdAct.annot_facts (hA a ha)).2.2.2.2.1), gcdDY_delim rfl]
    simp
  · rw [hcur']; simp [gcdHolders]
  · intro blk hb
    have hzb : blk ∈ cur₁.rawBlocks ∧ blk ≠ (q, e) := by
      rw [hcur'] at hb
      simp only [GcdCursor.rawBlocks, GcdPair.block, List.nil_append] at hb
      split at hb
      · rename_i z e' hze
        simp only [List.mem_singleton] at hb; subst hb
        refine ⟨by simp [GcdCursor.rawBlocks, hze], fun h' => ?_⟩
        cases h'
        have hnd := hR.2.1
        rw [show cur₁.zero = cur.zero by rw [hsh.2.2.2]] at hze
        simp [GcdCursor.blocks, hst, hres, hze] at hnd
      · cases hb
    exact hRK.retired (hblk₁ ▸ hI.retired) hzb.1 (by simpa using hzb.2)

end AdoptArms

/-! ## The pairs' retirements -/

section Retire

variable {Q : Nat → Prop} {hf : Nat → Nat} {tid : Nat} {g : GcdArgs} {t : Nat}
  {cur cur₁ cur' : GcdCursor} {s s' : RunState} {pre : List GcdAct} {act : GcdAct}
  {Ψ : RetPolicy} {c p : Nat → Nat}

/-- **A live pair's retirement** (the cursor's facts given): its fields
bound by the call again, the invariant's core kept; labelled
`TempRunS`'s `retire` when it holds `t`, else an ordinary own step. -/
theorem GcdInvCore.retire_gen (hI : GcdInvCore Q hf tid g t [] (.idle, cur) s)
    (hr : cur.rest = pre ++ act :: cur'.rest) (hpre : GcdAnnots g s pre cur cur₁)
    (hact : act.annot = false) (hev0 : ∀ φ' l, act.ev g t s φ' cur l = [])
    (hnla : ∀ r, act ≠ .inc r .land) (hnch : ∀ r, act ≠ .inc r .check) (hrd : act.resvDrop = false)
    (hown : OwnE_R A Ψ Q Q tid hf [] .idle c p s s' .idle)
    {q f₀ f₁ : Nat} {o : Obj} (hA : AllocStep A c p s.g s'.g) (ho : s.g.V.heap q = some o)
    (hbody : o.2 = .ctor [f₀, f₁] []) (ho' : s'.g.V.heap q = none) (hqt : q ≠ t)
    (hcnt : gcdCnt t cur' = gcdCnt t cur + gcdIs t (some f₀) + gcdIs t (some f₁))
    (hY : (if cur'.y = some t then gcdDY cur'.rest else 0) =
      (if cur.y = some t then gcdDY cur.rest else 0))
    (hresv : cur'.resv = cur.resv)
    (hS0 : gcdHolders t cur = if f₀ = t ∨ f₁ = t then [q] else [])
    (hS1 : gcdHolders t cur' = [])
    (hstL : gcdLive cur'.st → gcdFirst GcdAct.stEnds GcdAct.resMade cur'.rest)
    (hresL : gcdLive cur'.res → gcdFirst GcdAct.resEnds GcdAct.stMade cur'.rest)
    (hone : ¬ (gcdLive cur'.st ∧ gcdLive cur'.res))
    (hret : ∀ blk ∈ cur'.rawBlocks, s'.mineTok blk ∧ blk ∈ s'.g.raw) :
    GcdInvCore Q hf tid g t (s.g.callW [] s'.g) (.idle, cur') s' ∧
      TempLabel A Ψ Q Q tid hf t PhaseR Unit relOfR (ScalarFillLab A) [] .idle c p s s' .idle
        (gcdT g t cur s) (gcdT g t cur' s') (GcdStepEv g t s .idle cur cur') := by
  have hA0 := hpre.annot
  have hw : GcdWordOK (pre ++ act :: cur'.rest) := hr ▸ hI.word
  have hseq := hown.idle_seqOwn
  have hnl : ∀ r' l, cur.rest ≠ .inc r' .land :: l := by
    rw [hr]; exact gcd_head_not_land hA0 hnla
  have hnl' : ∀ r' l, cur'.rest ≠ .inc r' .land :: l := hw.next_not_land hnch
  have hchk : gcdOpenChk g cur = none := gcdOpenChk_none hnl
  have hnc : ∀ b, .staleCheck tid b ∉ s.g.pend := fun b hb => by
    have h0 := hI.checks b
    dsimp only at h0
    rw [hchk] at h0
    simp only [reduceCtorEq, ↓reduceIte] at h0
    exact (List.count_eq_zero.mp h0) hb
  obtain ⟨hcf, hpf, -⟩ := hA.retire_facts ho ho'
  obtain ⟨hnw, hpend, hmarks⟩ := OwnStepS.allocAct hseq hA
    (.inl fun e => by rw [e, ho] at ho'; cases ho') hnc
  have hcw := WriterEdge.callW_nil_of_not hnw
  have hd' := SeqR.own_disc (Or.inl ⟨rfl, rfl, hseq⟩) hI.disc (fun _ h => h) (fun _ h hn => absurd h hn)
  rw [hcw] at hd' ⊢
  have hk : p t = (if f₀ = t then 1 else 0) + (if f₁ = t then 1 else 0) := by
    rw [hpf t, hbody, ctor_refs_count hI.scalar]
    by_cases h0 : f₀ = t <;> by_cases h1 : f₁ = t <;> simp [h0, h1]
  have hmine : s'.mine t = s.mine t + p t := by
    rw [hseq.notW_mine hnw]; simp only []; rw [hcf t, single_ne (Ne.symm hqt)]; simp
  have hc := hI.count
  simp only [gcdRelOpen_idle, ↓reduceIte] at hc
  have hsp : gcdSpare t cur' ↔ gcdSpare t cur := by
    have : cur'.rest.any GcdAct.resvDrop = cur.rest.any GcdAct.resvDrop := by
      rw [hr, List.any_append, List.any_cons, hrd]
      have : pre.any GcdAct.resvDrop = false :=
        List.any_eq_false.mpr fun a ha => by rw [(GcdAct.annot_facts (hA0 a ha)).2.2.2.2.2.2]; nofun
      rw [this]; rfl
    simp only [gcdSpare, hresv, this]
  have hspn : (if gcdSpare t cur' then 1 else 0) = (if gcdSpare t cur then 1 else 0) := by
    by_cases h : gcdSpare t cur
    · simp [h, hsp.mpr h]
    · have h' : ¬ gcdSpare t cur' := fun h' => h (hsp.mp h')
      simp [h, h']
  refine ⟨⟨hd', rfl, hI.scalar, hw.after, ?_, fun b => ?_,
    DecRelInv.idle_of (GState.releasers_congr hpend hA.kept.2.2 (by rw [hmarks])) hI.rel,
    fun _ _ _ h => (by cases h), hret, fun hn => ?_, hstL, hresL, hone⟩, ?_⟩
  · show (s'.mine t : Int) = gcdCnt t cur' + (if cur'.y = some t then gcdDY cur'.rest else 0) -
      (if gcdRelOpen t .idle cur' then 1 else 0)
    simp only [gcdRelOpen_idle, ↓reduceIte, hY, hmine, hcnt, gcdIs_some]
    rw [hk]
    by_cases h0 : f₀ = t <;> by_cases h1 : f₁ = t <;> simp [h0, h1] <;> omega
  · show s'.g.pend.count _ = if gcdOpenChk g cur' = some b then 1 else 0
    rw [hpend, gcdOpenChk_none hnl']
    have h0 := hI.checks b
    dsimp only at h0
    rw [hchk] at h0
    exact h0
  · rw [hresv] at hn
    have := hI.resvOnce hn
    rw [List.any_eq_false] at this ⊢
    exact fun a ha => this a (by rw [hr]; simp [ha])
  · rw [GcdStepEv.of_action hA0 hact hr, hev0]
    have hi0 : (gcdT g t cur s).inc = false := by simp [gcdT, gcdIncOpen_false hnl]
    have hi1 : (gcdT g t cur' s').inc = false := by simp [gcdT, gcdIncOpen_false hnl']
    have hn : (gcdT g t cur' s').n = (gcdT g t cur s).n + o.2.refs.count t := by
      simp only [gcdT]; rw [hspn, hmine, ← hpf t]
      have : (if gcdSpare t cur then 1 else 0) ≤ s.mine t := by
        split
        · rename_i h; exact hI.spare_mine h
        · exact Nat.zero_le _
      omega
    by_cases hft : f₀ = t ∨ f₁ = t
    · simp only [hft, ↓reduceIte] at hS0
      rw [TempPh.eq_mk (S := [q]) rfl (by simp only [gcdT]; exact hS0) hi0,
        TempPh.eq_mk (S := [q].erase q) hn (by simp only [gcdT]; rw [hS1]; simp) hi1]
      exact .atomic rfl rfl hnw (.retire hseq (List.mem_singleton_self q) hcf ho ho' hpf
        (fun q' hq' hne => absurd (List.mem_singleton.mp hq') hne))
    · simp only [hft, ↓reduceIte] at hS0
      have hp0 : o.2.refs.count t = 0 := by
        rw [← hpf t, hk]; simp only [not_or] at hft; simp [hft.1, hft.2]
      rw [hp0, Nat.add_zero] at hn
      rw [show gcdT g t cur' s' = gcdT g t cur s by
        rw [TempPh.eq_mk (x := gcdT g t cur' s') (n := (gcdT g t cur s).n) hn
          (S := (gcdT g t cur s).S) (by simp only [gcdT]; rw [hS1, hS0]) hi1, TempPh.eq_mk rfl rfl hi0]]
      exact .own rfl rfl hnw hseq (by rw [hcf t, single_ne (Ne.symm hqt)]; simp only [gcdT]; omega)
        hi0 (by simp only [gcdT, hS0]; nofun)

end Retire

/-- A window of no divisor weight balanced. -/
theorem gcdDY_still : ∀ {l : List GcdAct}, (∀ a ∈ l, a.divW = 0) → gcdDY l = 0
  | [], _ => rfl
  | a :: l, h => by
    cases hd : a.delim
    · rw [gcdDY_cons_of hd, h a List.mem_cons_self,
        gcdDY_still fun b hb => h b (List.mem_cons_of_mem a hb)]
      simp
    · exact gcdDY_delim hd l

theorem GcdRawKept.retire_ret {cur cur₁ cur' : GcdCursor} {s s' : RunState} {blk₀ : Nat × Nat}
    (hI : ∀ blk ∈ cur.rawBlocks, s.mineTok blk ∧ blk ∈ s.g.raw)
    (hblk₁ : cur₁.rawBlocks = cur.rawBlocks) (hRK : GcdRawKept cur₁ [] s s')
    (hnew : s'.mineTok blk₀ ∧ blk₀ ∈ s'.g.raw)
    (hsub : ∀ blk ∈ cur'.rawBlocks, blk = blk₀ ∨ blk ∈ cur₁.rawBlocks) :
    ∀ blk ∈ cur'.rawBlocks, s'.mineTok blk ∧ blk ∈ s'.g.raw := fun blk hb => by
  rcases hsub blk hb with rfl | hb'
  · exact hnew
  · exact hRK.retired (hblk₁ ▸ hI) hb' List.not_mem_nil

section RetireArms

variable {Q : Nat → Prop} {hf : Nat → Nat} {tid : Nat} {g : GcdArgs} {t : Nat}
  {cur cur₁ cur' : GcdCursor} {s s' : RunState} {pre : List GcdAct}
  {W : List Nat} {φ φ' : PhaseR} {Ψ : RetPolicy} {c p : Nat → Nat}

/-- At most one live pair after the annotations: a result pair they
bind comes before any state's retirement. -/
theorem GcdInvCore.one₁ (hI : GcdInvCore Q hf tid g t W (φ, cur) s) {l : List GcdAct}
    (hr : cur.rest = pre ++ l) (hpre : GcdAnnots g s pre cur cur₁) :
    ¬ (gcdLive cur₁.st ∧ gcdLive cur₁.res) := by
  rintro ⟨hs, hl⟩
  have hst : cur₁.st = cur.st := by rw [hpre.shape.2.2.2]
  rw [hst] at hs
  by_cases hc : cur₁.res = cur.res
  · rw [hc] at hl; exact hI.onePair ⟨hs, hl⟩
  · obtain ⟨p₁, p₂, e⟩ := List.append_of_mem (hpre.res_new hc)
    have h := hI.stLive hs
    rw [hr, e, List.append_assoc, List.cons_append] at h
    obtain ⟨-, h'⟩ := gcdFirst_append h fun a ha =>
      (GcdAct.annot_facts (hpre.annot a (by rw [e]; simp [ha]))).1
    rcases h' with h' | ⟨h', -⟩ <;> simp [GcdAct.stEnds, GcdAct.resMade] at h'

/-- **The state's retirement** (`retireState`): its fields bound as the
division's dividend and divisor. -/
theorem GcdInvCore.arm_retireState (hI : GcdInvCore Q hf tid g t W (φ, cur) s)
    (ht : g.target = some t) (hR : GcdRoles g cur) (hr : cur.rest = pre ++ .retireState :: cur'.rest)
    (hpre : GcdAnnots g s pre cur cur₁)
    (hop : GcdActOp A tid hf g W φ c p s s' φ' cur₁ cur' .retireState)
    (hown : OwnE_R A Ψ Q Q tid hf W φ c p s s' φ') :
    GcdInvCore Q hf tid g t (s.g.callW W s'.g) (φ', cur') s' ∧
      TempLabel A Ψ Q Q tid hf t PhaseR Unit relOfR (ScalarFillLab A) W φ c p s s' φ'
        (gcdT g t cur s) (gcdT g t cur' s') (GcdStepEv g t s φ' cur cur') := by
  have hW := hI.W_nil
  subst hW
  have htm := GcdArgs.target_mem ht
  obtain ⟨rfl, rfl, hA, hRK, hx, hy, q, f₀, f₁, o, hst, ho, -, hbody, ho', hmt, -, _, _, -, -,
    hcur'⟩ := hop
  have hsh := hpre.shape
  obtain ⟨-, hcnt₁, hhold₁, hy₁, hresv₁, hst₁, hblk₁, -⟩ := hsh.keeps htm
  have hw : GcdWordOK (pre ++ .retireState :: cur'.rest) := hr ▸ hI.word
  have hres1 : ¬ gcdLive cur₁.res := fun h => hI.one₁ hr hpre ⟨by rw [hst]; trivial, h⟩
  have hqt : q ≠ t := by
    intro he
    apply hR.2.2 q (by simp [GcdCursor.blocks, ← hst₁, hst])
    rw [he]; simp [GcdCursor.refs, htm]
  refine hI.retire_gen hr hpre rfl (fun _ _ => rfl) nofun nofun rfl hown hA ho hbody ho' hqt ?_ ?_
    (by rw [hcur']; exact hresv₁) ?_ ?_ (fun h => by rw [hcur'] at h; exact False.elim h)
    (fun h => (hres1 (by rw [hcur'] at h; exact h)).elim)
    (fun ⟨h, _⟩ => by rw [hcur'] at h; exact False.elim h) ?_
  · rw [← hcnt₁, hcur']; simp only [gcdCnt, gcdZeroRef, hx, hy, gcdIs_none]; omega
  · rw [show cur'.y = some f₁ by rw [hcur'], hw.segY pre cur'.rest rfl, ← hy₁, hy]; simp
  · rw [← hhold₁]; unfold gcdHolders; rw [hst]
    revert hres1
    rcases cur₁.res with _ | (⟨_, _, _⟩ | ⟨_, _⟩) <;> simp [gcdLive]
  · exact gcdHolders_nil (by rw [hcur']; exact id) (by rw [hcur']; exact hres1)
  · refine GcdRawKept.retire_ret hI.retired hblk₁ hRK
      ⟨hmt, by rw [(hA.retire_block ho ho').2.2.1]; exact List.mem_cons_self⟩ fun blk hb => ?_
    rw [hcur'] at hb
    simp only [GcdCursor.rawBlocks, GcdPair.block, hst] at hb ⊢
    simpa using hb

/-- **The result pair's retirement** (`retireRes`): its fields bound as
the quotient and the remainder. -/
theorem GcdInvCore.arm_retireRes (hI : GcdInvCore Q hf tid g t W (φ, cur) s)
    (ht : g.target = some t) (hR : GcdRoles g cur) (hr : cur.rest = pre ++ .retireRes :: cur'.rest)
    (hpre : GcdAnnots g s pre cur cur₁)
    (hop : GcdActOp A tid hf g W φ c p s s' φ' cur₁ cur' .retireRes)
    (hown : OwnE_R A Ψ Q Q tid hf W φ c p s s' φ') :
    GcdInvCore Q hf tid g t (s.g.callW W s'.g) (φ', cur') s' ∧
      TempLabel A Ψ Q Q tid hf t PhaseR Unit relOfR (ScalarFillLab A) W φ c p s s' φ'
        (gcdT g t cur s) (gcdT g t cur' s') (GcdStepEv g t s φ' cur cur') := by
  have hW := hI.W_nil
  subst hW
  have htm := GcdArgs.target_mem ht
  obtain ⟨rfl, rfl, hA, hRK, hquot, hrem, q, f₀, f₁, o, hres, ho, -, hbody, ho', hmt, -, hcur'⟩ := hop
  have hsh := hpre.shape
  obtain ⟨-, hcnt₁, hhold₁, hy₁, hresv₁, -, hblk₁, -⟩ := hsh.keeps htm
  have hst1 : ¬ gcdLive cur₁.st := fun h => hI.one₁ hr hpre ⟨h, by rw [hres]; trivial⟩
  have hqt : q ≠ t := by
    rcases hsh.2.2.1 with h' | ⟨-, q', _, _, hq', -, -, h'⟩
    · intro he
      apply hR.2.2 q (by simp [GcdCursor.blocks, ← h', hres])
      rw [he]; simp [GcdCursor.refs, htm]
    · rw [hres] at h'
      simp only [Option.some.injEq, GcdPair.live.injEq] at h'
      obtain ⟨rfl, -, -⟩ := h'
      exact fun he => hq' (by rw [he]; exact htm)
  refine hI.retire_gen hr hpre rfl (fun _ _ => rfl) nofun nofun rfl hown hA ho hbody ho' hqt ?_ ?_
    (by rw [hcur']; exact hresv₁) ?_ ?_ (fun h => (hst1 (by rw [hcur'] at h; exact h)).elim)
    (fun h => by rw [hcur'] at h; exact False.elim h)
    (fun ⟨_, h⟩ => by rw [hcur'] at h; exact False.elim h) ?_
  · rw [← hcnt₁, hcur']; simp only [gcdCnt, gcdZeroRef, hquot, hrem, gcdIs_none]; omega
  · have : cur'.y = cur.y := by rw [hcur']; exact hy₁
    rw [this, hr, gcdDY_step hpre.annot rfl rfl]
  · rw [← hhold₁]; unfold gcdHolders; rw [hres]
    revert hst1
    rcases cur₁.st with _ | (⟨_, _, _⟩ | ⟨_, _⟩) <;> simp [gcdLive]
  · exact gcdHolders_nil (by rw [hcur']; exact hst1) (by rw [hcur']; exact id)
  · refine GcdRawKept.retire_ret hI.retired hblk₁ hRK
      ⟨hmt, by rw [(hA.retire_block ho ho').2.2.1]; exact List.mem_cons_self⟩ fun blk hb => ?_
    rw [hcur'] at hb
    simp only [GcdCursor.rawBlocks, GcdPair.block, hres, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hb ⊢
    rcases hb with (h | h) | h
    · exact .inr (.inl h)
    · exact .inl h
    · exact .inr (.inr h)

/-- **The final state's retirement** (`retireFinal`): its fields bound
as the moved slot 0 and the live zero. -/
theorem GcdInvCore.arm_retireFinal (hI : GcdInvCore Q hf tid g t W (φ, cur) s)
    (ht : g.target = some t) (hR : GcdRoles g cur) (hr : cur.rest = pre ++ .retireFinal :: cur'.rest)
    (hpre : GcdAnnots g s pre cur cur₁)
    (hop : GcdActOp A tid hf g W φ c p s s' φ' cur₁ cur' .retireFinal)
    (hown : OwnE_R A Ψ Q Q tid hf W φ c p s s' φ') :
    GcdInvCore Q hf tid g t (s.g.callW W s'.g) (φ', cur') s' ∧
      TempLabel A Ψ Q Q tid hf t PhaseR Unit relOfR (ScalarFillLab A) W φ c p s s' φ'
        (gcdT g t cur s) (gcdT g t cur' s') (GcdStepEv g t s φ' cur cur') := by
  have hW := hI.W_nil
  subst hW
  have htm := GcdArgs.target_mem ht
  obtain ⟨rfl, rfl, hA, hRK, hfin, hzero, q, f₀, f₁, o, hst, ho, -, hbody, ho', hmt, -, hcur'⟩ := hop
  have hsh := hpre.shape
  obtain ⟨-, hcnt₁, hhold₁, hy₁, hresv₁, hst₁, hblk₁, -⟩ := hsh.keeps htm
  have hw : GcdWordOK (pre ++ .retireFinal :: cur'.rest) := hr ▸ hI.word
  have hres1 : ¬ gcdLive cur₁.res := fun h => hI.one₁ hr hpre ⟨by rw [hst]; trivial, h⟩
  have hqt : q ≠ t := by
    intro he
    apply hR.2.2 q (by simp [GcdCursor.blocks, ← hst₁, hst])
    rw [he]; simp [GcdCursor.refs, htm]
  refine hI.retire_gen hr hpre rfl (fun _ _ => rfl) nofun nofun rfl hown hA ho hbody ho' hqt ?_ ?_
    (by rw [hcur']; exact hresv₁) ?_ ?_ (fun h => by rw [hcur'] at h; exact False.elim h)
    (fun h => (hres1 (by rw [hcur'] at h; exact h)).elim)
    (fun ⟨h, _⟩ => by rw [hcur'] at h; exact False.elim h) ?_
  · rw [← hcnt₁, hcur']; simp only [gcdCnt, gcdZeroRef, hfin, hzero, gcdIs_none]; omega
  · have hy' : cur'.y = cur.y := by rw [hcur']; exact hy₁
    rw [hy', gcdDY_still (hw.final pre cur'.rest rfl), hr,
      gcdDY_append_of (fun a ha => (GcdAct.annot_facts (hpre.annot a ha)).2.2.2.1),
      gcdW_quiet (fun a ha => (GcdAct.annot_facts (hpre.annot a ha)).2.2.2.2.1), gcdDY_delim rfl]
    simp
  · rw [← hhold₁]; unfold gcdHolders; rw [hst]
    revert hres1
    rcases cur₁.res with _ | (⟨_, _, _⟩ | ⟨_, _⟩) <;> simp [gcdLive]
  · exact gcdHolders_nil (by rw [hcur']; exact id) (by rw [hcur']; exact hres1)
  · refine GcdRawKept.retire_ret hI.retired hblk₁ hRK
      ⟨hmt, by rw [(hA.retire_block ho ho').2.2.1]; exact List.mem_cons_self⟩ fun blk hb => ?_
    rw [hcur'] at hb
    simp only [GcdCursor.rawBlocks, GcdPair.block, hst] at hb ⊢
    simp only [List.nil_append, List.cons_append, List.append_nil, List.mem_cons, List.mem_append]
      at hb ⊢
    rcases hb with h | h
    · exact .inl h
    · exact .inr (.inl h)

end RetireArms

/-! ## The own steps -/

theorem gcd_erase_ne {l : List (Nat × Nat)} {b : Nat × Nat} (h : b ∈ l) : l.erase b ≠ l := by
  intro e
  have h1 := congrArg List.length e
  rw [List.length_erase_of_mem h] at h1
  have h2 := List.length_pos_of_mem h
  omega

theorem gcdHolders_live {g : GcdArgs} {t q : Nat} {cur : GcdCursor} (hq : q ∈ gcdHolders t cur) :
    q ∈ g.heapOps ++ cur.liveAddrs := by
  refine List.mem_append_right _ ?_
  unfold gcdHolders at hq
  rcases List.mem_append.mp hq with hq | hq <;> split at hq <;> (try split at hq) <;>
    simp_all [GcdCursor.liveAddrs, GcdPair.liveAddrs]

/-- A holder is not the live zero: the blocks distinct. -/
theorem GcdRoles.holder_ne_zero {g : GcdArgs} {cur : GcdCursor} {t q z : Nat} (hR : GcdRoles g cur)
    (hq : q ∈ gcdHolders t cur) (hz : cur.zero = some (.live z)) : q ≠ z := by
  have hnd := hR.2.1
  rintro rfl
  simp only [GcdCursor.blocks, hz] at hnd
  unfold gcdHolders at hq
  rcases List.mem_append.mp hq with hq | hq <;> split at hq <;> (try split at hq) <;>
    simp_all [List.nodup_append]

/-- A freed state's block is none of the cursor's other raw blocks. -/
theorem GcdRoles.raw_free_st {g : GcdArgs} {cur cur₁ : GcdCursor} (hR : GcdRoles g cur)
    (hsh : GcdAnnotShape g cur cur₁) {q e : Nat} (hst : cur.st = some (.retired q e)) :
    ∀ blk ∈ ({ cur₁ with st := none } : GcdCursor).rawBlocks, blk ∈ cur₁.rawBlocks ∧ blk ≠ (q, e) := by
  have hst₁ : cur₁.st = cur.st := by rw [hsh.2.2.2]
  have hz₁ : cur₁.zero = cur.zero := by rw [hsh.2.2.2]
  have hnd := hR.2.1
  intro blk hb
  simp only [GcdCursor.rawBlocks, GcdPair.block, List.nil_append] at hb
  refine ⟨by
    simp only [GcdCursor.rawBlocks, hst₁, hst, GcdPair.block, List.cons_append, List.nil_append]
    exact List.mem_cons_of_mem _ hb, ?_⟩
  rintro rfl
  rw [hz₁] at hb
  simp only [GcdCursor.blocks, hst] at hnd
  rcases hsh.2.2.1 with hres | ⟨hn, q', f₀, f₁, -, -, -, hres⟩
  · rw [hres] at hb
    clear hR hsh hst₁ hz₁ hres
    revert hb hnd
    rcases cur.res with _ | (⟨_, _, _⟩ | ⟨_, _⟩) <;> rcases cur.zero with _ | (_ | ⟨_, _⟩) <;>
      intro hb hnd <;> simp_all
  · rw [hres] at hb
    rw [hn] at hnd
    clear hR hsh hst₁ hz₁ hres hn
    revert hb hnd
    rcases cur.zero with _ | (_ | ⟨_, _⟩) <;> intro hb hnd <;> simp_all

/-- A freed zero's block is none of the cursor's other raw blocks. -/
theorem GcdRoles.raw_free_zero {g : GcdArgs} {cur cur₁ : GcdCursor} (hR : GcdRoles g cur)
    (hsh : GcdAnnotShape g cur cur₁) {z e : Nat} (hz : cur.zero = some (.retired z e)) :
    ∀ blk ∈ ({ cur₁ with zero := none } : GcdCursor).rawBlocks, blk ∈ cur₁.rawBlocks ∧ blk ≠ (z, e) := by
  have hst₁ : cur₁.st = cur.st := by rw [hsh.2.2.2]
  have hnd := hR.2.1
  intro blk hb
  simp only [GcdCursor.rawBlocks, List.append_nil] at hb
  refine ⟨by simp only [GcdCursor.rawBlocks]; exact List.mem_append_left _ hb, ?_⟩
  rintro rfl
  rw [hst₁] at hb
  simp only [GcdCursor.blocks, hz] at hnd
  rcases hsh.2.2.1 with hres | ⟨hn, q', f₀, f₁, -, -, -, hres⟩
  · rw [hres] at hb
    clear hR hsh hst₁ hres
    revert hb hnd
    rcases cur.st with _ | (⟨_, _, _⟩ | ⟨_, _⟩) <;> rcases cur.res with _ | (⟨_, _, _⟩ | ⟨_, _⟩) <;>
      intro hb hnd <;> simp_all [GcdPair.block] <;> omega
  · rw [hres] at hb
    rw [hn] at hnd
    clear hR hsh hst₁ hres hn
    revert hb hnd
    rcases cur.st with _ | (⟨_, _, _⟩ | ⟨_, _⟩) <;> intro hb hnd <;> simp_all [GcdPair.block] <;> omega

/-- An allocator step keeping the view is an initialisation: the raw
blocks kept. -/
theorem AllocStep.raw_of_V {c p : Nat → Nat} {s s' : GState} (h : AllocStep A c p s s')
    (hV : s'.V = s.V) : s'.raw = s.raw := by
  cases h with
  | alloc _ _ _ hV' =>
    have := congrArg (fun V : AllocView => V.pending.length) (hV'.symm.trans hV)
    simp at this
  | reserve _ _ hV' =>
    have := congrArg (fun V : AllocView => V.pending.length) (hV'.symm.trans hV)
    simp at this
  | init _ _ _ _ _ _ _ _ _ _ hr => exact hr
  | @adopt _ _ r o' _ _ h0 _ _ _ hV' =>
    have := congrArg (fun V : AllocView => V.heap r) (hV'.symm.trans hV)
    simp [AllocView.publish_heap, LeanHeap.set, h0] at this
  | @free _ _ r n _ hpm hV' =>
    have := congrArg (fun V : AllocView => V.pending.length) (hV'.symm.trans hV)
    simp only [List.length_erase_of_mem hpm] at this
    have := List.length_pos_of_mem hpm
    omega
  | @retire _ _ r o' ho' _ _ _ _ _ hV' =>
    have := congrArg (fun V : AllocView => V.heap r) (hV'.symm.trans hV)
    simp [AllocView.retire, LeanHeap.erase, ho'] at this

section OwnGen

variable {Q : Nat → Prop} {hf : Nat → Nat} {tid : Nat} {g : GcdArgs} {t : Nat}
  {cur cur₁ cur' : GcdCursor} {s s' : RunState} {pre : List GcdAct} {act : GcdAct}
  {W : List Nat} {φ : PhaseR} {Ψ : RetPolicy} {c p : Nat → Nat}

/-- A state pair live after the annotations stays so to its end. -/
theorem GcdInvCore.stL_keep (hI : GcdInvCore Q hf tid g t W (φ, cur) s) {l : List GcdAct}
    (hr : cur.rest = pre ++ act :: l) (hpre : GcdAnnots g s pre cur cur₁) (h1 : act.stEnds = false) :
    gcdLive cur₁.st → gcdFirst GcdAct.stEnds GcdAct.resMade l := by
  intro hl
  have hst : cur₁.st = cur.st := by rw [hpre.shape.2.2.2]
  rw [hst] at hl
  have h := hI.stLive hl
  rw [hr] at h
  obtain ⟨-, h'⟩ := gcdFirst_append h fun a ha => (GcdAct.annot_facts (hpre.annot a ha)).1
  rcases h' with h' | ⟨-, h'⟩
  · rw [h1] at h'; cases h'
  · exact h'

/-- A result pair live after the annotations stays so to its end. -/
theorem GcdInvCore.resL_keep (hI : GcdInvCore Q hf tid g t W (φ, cur) s) {l : List GcdAct}
    (hr : cur.rest = pre ++ act :: l) (hpre : GcdAnnots g s pre cur cur₁) (h1 : act.resEnds = false) :
    gcdLive cur₁.res → gcdFirst GcdAct.resEnds GcdAct.stMade l := by
  intro hl
  have key : ∀ m, gcdFirst GcdAct.resEnds GcdAct.stMade (m ++ act :: l) →
      (∀ a ∈ m, a.annot = true) → gcdFirst GcdAct.resEnds GcdAct.stMade l := fun m hm hmA => by
    obtain ⟨-, h'⟩ := gcdFirst_append hm fun a ha => (GcdAct.annot_facts (hmA a ha)).2.2.1
    rcases h' with h' | ⟨-, h'⟩
    · rw [h1] at h'; cases h'
    · exact h'
  by_cases hc : cur₁.res = cur.res
  · rw [hc] at hl
    exact key pre (hr ▸ hI.resLive hl) hpre.annot
  · obtain ⟨p₁, p₂, e⟩ := List.append_of_mem (hpre.res_new hc)
    exact key p₂ (hI.word.resAfter p₁ .bindRes (p₂ ++ act :: l) (by rw [hr, e]; simp) rfl)
      fun a ha => hpre.annot a (by rw [e]; simp [ha])

/-- **An ordinary own step** (the cursor's facts given): no writer
edge, the pending operations, markings and deletions kept, `t`, its
count and its holders left alone; the invariant's core kept, labelled
`TempLabel.own`. -/
theorem GcdInvCore.own_core (hI : GcdInvCore Q hf tid g t [] (.idle, cur) s)
    (hr : cur.rest = pre ++ act :: cur'.rest) (hpre : GcdAnnots g s pre cur cur₁)
    (hact : act.annot = false) (hev0 : ∀ φ' l, act.ev g t s φ' cur l = [])
    (hnla : ∀ r, act ≠ .inc r .land) (hnch : ∀ r, act ≠ .inc r .check) (hrd : act.resvDrop = false)
    (hown : OwnE_R A Ψ Q Q tid hf [] .idle c p s s' .idle) (hnw : ¬ WriterEdge tid [] s s')
    (hpend : s'.g.pend = s.g.pend) (hmarks : s'.g.marks = s.g.marks) (hdels : s'.g.dels = s.g.dels)
    (hct : c t = 0) (hpt : p t = 0) (hcnt : gcdCnt t cur' = gcdCnt t cur)
    (hY : (if cur'.y = some t then gcdDY cur'.rest else 0) =
      (if cur.y = some t then gcdDY cur.rest else 0))
    (hresv : cur'.resv = cur.resv) (hS : gcdHolders t cur' = gcdHolders t cur)
    (hSk : ∀ q ∈ gcdHolders t cur, c q = 0 ∧ p q = 0 ∧ s'.g.V.heap q = s.g.V.heap q)
    (hstL : gcdLive cur'.st → gcdFirst GcdAct.stEnds GcdAct.resMade cur'.rest)
    (hresL : gcdLive cur'.res → gcdFirst GcdAct.resEnds GcdAct.stMade cur'.rest)
    (hone : ¬ (gcdLive cur'.st ∧ gcdLive cur'.res))
    (hret : ∀ blk ∈ cur'.rawBlocks, s'.mineTok blk ∧ blk ∈ s'.g.raw) :
    GcdInvCore Q hf tid g t (s.g.callW [] s'.g) (.idle, cur') s' ∧
      TempLabel A Ψ Q Q tid hf t PhaseR Unit relOfR (ScalarFillLab A) [] .idle c p s s' .idle
        (gcdT g t cur s) (gcdT g t cur' s') (GcdStepEv g t s .idle cur cur') := by
  have hA0 := hpre.annot
  have hw : GcdWordOK (pre ++ act :: cur'.rest) := hr ▸ hI.word
  have hseq := hown.idle_seqOwn
  have hnl : ∀ r' l, cur.rest ≠ .inc r' .land :: l := by
    rw [hr]; exact gcd_head_not_land hA0 hnla
  have hnl' : ∀ r' l, cur'.rest ≠ .inc r' .land :: l := hw.next_not_land hnch
  have hchk : gcdOpenChk g cur = none := gcdOpenChk_none hnl
  have hcw := WriterEdge.callW_nil_of_not hnw
  have hd' := SeqR.own_disc (Or.inl ⟨rfl, rfl, hseq⟩) hI.disc (fun _ h => h) (fun _ h hn => absurd h hn)
  rw [hcw] at hd' ⊢
  have hmine : s'.mine t = s.mine t := by
    rw [hseq.notW_mine hnw]; simp only []; rw [hct, hpt]; simp
  have hc := hI.count
  simp only [gcdRelOpen_idle, ↓reduceIte] at hc
  have hsp : gcdSpare t cur' ↔ gcdSpare t cur := by
    have : cur'.rest.any GcdAct.resvDrop = cur.rest.any GcdAct.resvDrop := by
      rw [hr, List.any_append, List.any_cons, hrd]
      have : pre.any GcdAct.resvDrop = false :=
        List.any_eq_false.mpr fun a ha => by rw [(GcdAct.annot_facts (hA0 a ha)).2.2.2.2.2.2]; nofun
      rw [this]; rfl
    simp only [gcdSpare, hresv, this]
  have hspn : (if gcdSpare t cur' then 1 else 0) = (if gcdSpare t cur then 1 else 0) := by
    by_cases h : gcdSpare t cur
    · simp [h, hsp.mpr h]
    · have h' : ¬ gcdSpare t cur' := fun h' => h (hsp.mp h')
      simp [h, h']
  refine ⟨⟨hd', rfl, hI.scalar, hw.after, ?_, fun b => ?_,
    DecRelInv.idle_of (GState.releasers_congr hpend hdels (by rw [hmarks])) hI.rel,
    fun _ _ _ h => (by cases h), hret, fun hn => ?_, hstL, hresL, hone⟩, ?_⟩
  · show (s'.mine t : Int) = gcdCnt t cur' + (if cur'.y = some t then gcdDY cur'.rest else 0) -
      (if gcdRelOpen t .idle cur' then 1 else 0)
    simp only [gcdRelOpen_idle, ↓reduceIte, hY, hmine, hcnt]
    omega
  · show s'.g.pend.count _ = if gcdOpenChk g cur' = some b then 1 else 0
    rw [hpend, gcdOpenChk_none hnl']
    have h0 := hI.checks b
    dsimp only at h0
    rw [hchk] at h0
    exact h0
  · rw [hresv] at hn
    have := hI.resvOnce hn
    rw [List.any_eq_false] at this ⊢
    exact fun a ha => this a (by rw [hr]; simp [ha])
  · rw [GcdStepEv.of_action hA0 hact hr, hev0]
    have hi0 : (gcdT g t cur s).inc = false := by simp [gcdT, gcdIncOpen_false hnl]
    have hi1 : (gcdT g t cur' s').inc = false := by simp [gcdT, gcdIncOpen_false hnl']
    have hn : (gcdT g t cur' s').n = (gcdT g t cur s).n := by
      simp only [gcdT]; rw [hspn, hmine]
    rw [show gcdT g t cur' s' = gcdT g t cur s by
      rw [TempPh.eq_mk (x := gcdT g t cur' s') (n := (gcdT g t cur s).n) hn
        (S := (gcdT g t cur s).S) (by simp only [gcdT]; rw [hS]) hi1, TempPh.eq_mk rfl rfl hi0]]
    exact .own rfl rfl hnw hseq (by rw [hct]; simp only [gcdT]; omega) hi0 hSk

/-- **An ordinary own step by an allocator step** changing the heap or
the raw blocks (`OwnStepS.allocAct`): `own_core`. -/
theorem GcdInvCore.own_gen (hI : GcdInvCore Q hf tid g t [] (.idle, cur) s)
    (hr : cur.rest = pre ++ act :: cur'.rest) (hpre : GcdAnnots g s pre cur cur₁)
    (hact : act.annot = false) (hev0 : ∀ φ' l, act.ev g t s φ' cur l = [])
    (hnla : ∀ r, act ≠ .inc r .land) (hnch : ∀ r, act ≠ .inc r .check) (hrd : act.resvDrop = false)
    (hown : OwnE_R A Ψ Q Q tid hf [] .idle c p s s' .idle) (hA : AllocStep A c p s.g s'.g)
    (hX : s'.g.V.heap ≠ s.g.V.heap ∨ (s'.g.raw ≠ s.g.raw ∧ ∀ q, p q = 0))
    (hct : c t = 0) (hpt : p t = 0) (hcnt : gcdCnt t cur' = gcdCnt t cur)
    (hY : (if cur'.y = some t then gcdDY cur'.rest else 0) =
      (if cur.y = some t then gcdDY cur.rest else 0))
    (hresv : cur'.resv = cur.resv) (hS : gcdHolders t cur' = gcdHolders t cur)
    (hSk : ∀ q ∈ gcdHolders t cur, c q = 0 ∧ p q = 0 ∧ s'.g.V.heap q = s.g.V.heap q)
    (hstL : gcdLive cur'.st → gcdFirst GcdAct.stEnds GcdAct.resMade cur'.rest)
    (hresL : gcdLive cur'.res → gcdFirst GcdAct.resEnds GcdAct.stMade cur'.rest)
    (hone : ¬ (gcdLive cur'.st ∧ gcdLive cur'.res))
    (hret : ∀ blk ∈ cur'.rawBlocks, s'.mineTok blk ∧ blk ∈ s'.g.raw) :
    GcdInvCore Q hf tid g t (s.g.callW [] s'.g) (.idle, cur') s' ∧
      TempLabel A Ψ Q Q tid hf t PhaseR Unit relOfR (ScalarFillLab A) [] .idle c p s s' .idle
        (gcdT g t cur s) (gcdT g t cur' s') (GcdStepEv g t s .idle cur cur') := by
  have hnl : ∀ r' l, cur.rest ≠ .inc r' .land :: l := by
    rw [hr]; exact gcd_head_not_land hpre.annot hnla
  have hnc : ∀ b, .staleCheck tid b ∉ s.g.pend := fun b hb => by
    have h0 := hI.checks b
    dsimp only at h0
    rw [gcdOpenChk_none hnl] at h0
    simp only [reduceCtorEq, ↓reduceIte] at h0
    exact (List.count_eq_zero.mp h0) hb
  obtain ⟨hnw, hpend, hmarks⟩ := OwnStepS.allocAct hown.idle_seqOwn hA hX hnc
  exact hI.own_core hr hpre hact hev0 hnla hnch hrd hown hnw hpend hmarks hA.kept.2.2 hct hpt hcnt
    hY hresv hS hSk hstL hresL hone hret

end OwnGen

section OwnArms

variable {Q : Nat → Prop} {hf : Nat → Nat} {tid : Nat} {g : GcdArgs} {t : Nat}
  {cur cur₁ cur' : GcdCursor} {s s' : RunState} {pre : List GcdAct}
  {W : List Nat} {φ φ' : PhaseR} {Ψ : RetPolicy} {c p : Nat → Nat}

/-- **The state's free** (`freeState`): its raw block freed. -/
theorem GcdInvCore.arm_freeState (hI : GcdInvCore Q hf tid g t W (φ, cur) s)
    (ht : g.target = some t) (hR : GcdRoles g cur) (hr : cur.rest = pre ++ .freeState :: cur'.rest)
    (hpre : GcdAnnots g s pre cur cur₁)
    (hop : GcdActOp A tid hf g W φ c p s s' φ' cur₁ cur' .freeState)
    (hown : OwnE_R A Ψ Q Q tid hf W φ c p s s' φ') :
    GcdInvCore Q hf tid g t (s.g.callW W s'.g) (φ', cur') s' ∧
      TempLabel A Ψ Q Q tid hf t PhaseR Unit relOfR (ScalarFillLab A) W φ c p s s' φ'
        (gcdT g t cur s) (gcdT g t cur' s') (GcdStepEv g t s φ' cur cur') := by
  have hW := hI.W_nil
  subst hW
  have htm := GcdArgs.target_mem ht
  obtain ⟨rfl, rfl, hA, hc0, hp0, -, -, q, e, hst, hRK, hraw, -, hcur'⟩ := hop
  have hsh := hpre.shape
  obtain ⟨-, hcnt₁, hhold₁, hy₁, hresv₁, hst₁, hblk₁, -⟩ := hsh.keeps htm
  have hst0 : cur.st = some (.retired q e) := by rw [← hst₁, hst]
  have hmem : (q, e) ∈ s.g.raw :=
    (hI.retired (q, e) (by simp [GcdCursor.rawBlocks, GcdPair.block, hst0])).2
  refine hI.own_gen hr hpre rfl (fun _ _ => rfl) nofun nofun rfl hown hA
    (.inr ⟨by rw [hraw]; exact gcd_erase_ne hmem, hp0⟩) (hc0 t) (hp0 t)
    (by rw [← hcnt₁, hcur']; rfl) ?_ (by rw [hcur']; exact hresv₁) ?_
    (fun q' _ => ⟨hc0 q', hp0 q', by rw [hA.heap_of_zero hc0 hp0]⟩)
    (fun h => by rw [hcur'] at h; exact False.elim h)
    (fun h => hI.resL_keep hr hpre rfl (by rw [hcur'] at h; exact h))
    (fun ⟨h, _⟩ => by rw [hcur'] at h; exact False.elim h) ?_
  · have : cur'.y = cur.y := by rw [hcur']; exact hy₁
    rw [this, hr, gcdDY_step hpre.annot rfl rfl]
  · rw [← hhold₁, hcur']; simp [gcdHolders, hst]
  · intro blk hb
    obtain ⟨hm, hne⟩ := GcdRoles.raw_free_st hR hsh hst0 blk (by rw [hcur'] at hb; exact hb)
    exact hRK.retired (hblk₁ ▸ hI.retired) hm (by simpa using hne)

/-- **The final state's free** (`freeFinal`): its raw block freed. -/
theorem GcdInvCore.arm_freeFinal (hI : GcdInvCore Q hf tid g t W (φ, cur) s)
    (ht : g.target = some t) (hR : GcdRoles g cur) (hr : cur.rest = pre ++ .freeFinal :: cur'.rest)
    (hpre : GcdAnnots g s pre cur cur₁)
    (hop : GcdActOp A tid hf g W φ c p s s' φ' cur₁ cur' .freeFinal)
    (hown : OwnE_R A Ψ Q Q tid hf W φ c p s s' φ') :
    GcdInvCore Q hf tid g t (s.g.callW W s'.g) (φ', cur') s' ∧
      TempLabel A Ψ Q Q tid hf t PhaseR Unit relOfR (ScalarFillLab A) W φ c p s s' φ'
        (gcdT g t cur s) (gcdT g t cur' s') (GcdStepEv g t s φ' cur cur') := by
  have hW := hI.W_nil
  subst hW
  have htm := GcdArgs.target_mem ht
  obtain ⟨rfl, rfl, hA, hc0, hp0, -, -, q, e, hst, hRK, hraw, -, hcur'⟩ := hop
  have hsh := hpre.shape
  obtain ⟨-, hcnt₁, hhold₁, hy₁, hresv₁, hst₁, hblk₁, -⟩ := hsh.keeps htm
  have hst0 : cur.st = some (.retired q e) := by rw [← hst₁, hst]
  have hmem : (q, e) ∈ s.g.raw :=
    (hI.retired (q, e) (by simp [GcdCursor.rawBlocks, GcdPair.block, hst0])).2
  refine hI.own_gen hr hpre rfl (fun _ _ => rfl) nofun nofun rfl hown hA
    (.inr ⟨by rw [hraw]; exact gcd_erase_ne hmem, hp0⟩) (hc0 t) (hp0 t)
    (by rw [← hcnt₁, hcur']; rfl) ?_ (by rw [hcur']; exact hresv₁) ?_
    (fun q' _ => ⟨hc0 q', hp0 q', by rw [hA.heap_of_zero hc0 hp0]⟩)
    (fun h => by rw [hcur'] at h; exact False.elim h)
    (fun h => hI.resL_keep hr hpre rfl (by rw [hcur'] at h; exact h))
    (fun ⟨h, _⟩ => by rw [hcur'] at h; exact False.elim h) ?_
  · have : cur'.y = cur.y := by rw [hcur']; exact hy₁
    rw [this, hr, gcdDY_step hpre.annot rfl rfl]
  · rw [← hhold₁, hcur']; simp [gcdHolders, hst]
  · intro blk hb
    obtain ⟨hm, hne⟩ := GcdRoles.raw_free_st hR hsh hst0 blk (by rw [hcur'] at hb; exact hb)
    exact hRK.retired (hblk₁ ▸ hI.retired) hm (by simpa using hne)

/-- **The zero's free** (`freeZero`): its raw block freed after the pair. -/
theorem GcdInvCore.arm_freeZero (hI : GcdInvCore Q hf tid g t W (φ, cur) s)
    (ht : g.target = some t) (hR : GcdRoles g cur) (hr : cur.rest = pre ++ .freeZero :: cur'.rest)
    (hpre : GcdAnnots g s pre cur cur₁)
    (hop : GcdActOp A tid hf g W φ c p s s' φ' cur₁ cur' .freeZero)
    (hown : OwnE_R A Ψ Q Q tid hf W φ c p s s' φ') :
    GcdInvCore Q hf tid g t (s.g.callW W s'.g) (φ', cur') s' ∧
      TempLabel A Ψ Q Q tid hf t PhaseR Unit relOfR (ScalarFillLab A) W φ c p s s' φ'
        (gcdT g t cur s) (gcdT g t cur' s') (GcdStepEv g t s φ' cur cur') := by
  have hW := hI.W_nil
  subst hW
  have htm := GcdArgs.target_mem ht
  obtain ⟨rfl, rfl, hA, hc0, hp0, -, -, hst0, z, e, hzero, hRK, hraw, -, hcur'⟩ := hop
  have hsh := hpre.shape
  obtain ⟨-, hcnt₁, hhold₁, hy₁, hresv₁, -, hblk₁, -⟩ := hsh.keeps htm
  have hz₁ : cur₁.zero = cur.zero := by rw [hsh.2.2.2]
  have hz0 : cur.zero = some (.retired z e) := by rw [← hz₁, hzero]
  have hmem : (z, e) ∈ s.g.raw :=
    (hI.retired (z, e) (by simp [GcdCursor.rawBlocks, hz0])).2
  refine hI.own_gen hr hpre rfl (fun _ _ => rfl) nofun nofun rfl hown hA
    (.inr ⟨by rw [hraw]; exact gcd_erase_ne hmem, hp0⟩) (hc0 t) (hp0 t)
    (by rw [← hcnt₁, hcur']; simp only [gcdCnt, gcdZeroRef, hzero]) ?_
    (by rw [hcur']; exact hresv₁) (by rw [← hhold₁, hcur']; rfl)
    (fun q' _ => ⟨hc0 q', hp0 q', by rw [hA.heap_of_zero hc0 hp0]⟩)
    (fun h => by rw [hcur'] at h; simp [hst0, gcdLive] at h)
    (fun h => hI.resL_keep hr hpre rfl (by rw [hcur'] at h; exact h))
    (fun ⟨h, _⟩ => by rw [hcur'] at h; simp [hst0, gcdLive] at h) ?_
  · have : cur'.y = cur.y := by rw [hcur']; exact hy₁
    rw [this, hr, gcdDY_step hpre.annot rfl rfl]
  · intro blk hb
    obtain ⟨hm, hne⟩ := GcdRoles.raw_free_zero hR hsh hz0 blk (by rw [hcur'] at hb; exact hb)
    exact hRK.retired (hblk₁ ▸ hI.retired) hm (by simpa using hne)

/-- **The `lt` result's zero** (`adoptLtZero`): an empty scalar array
adopted fresh, no reference of the call's in it. -/
theorem GcdInvCore.arm_adoptLtZero (hI : GcdInvCore Q hf tid g t W (φ, cur) s)
    (ht : g.target = some t) (hr : cur.rest = pre ++ .adoptLtZero :: cur'.rest)
    (hpre : GcdAnnots g s pre cur cur₁)
    (hop : GcdActOp A tid hf g W φ c p s s' φ' cur₁ cur' .adoptLtZero)
    (hown : OwnE_R A Ψ Q Q tid hf W φ c p s s' φ') :
    GcdInvCore Q hf tid g t (s.g.callW W s'.g) (φ', cur') s' ∧
      TempLabel A Ψ Q Q tid hf t PhaseR Unit relOfR (ScalarFillLab A) W φ c p s s' φ'
        (gcdT g t cur s) (gcdT g t cur' s') (GcdStepEv g t s φ' cur cur') := by
  have hW := hI.W_nil
  subst hW
  have htm := GcdArgs.target_mem ht
  obtain ⟨rfl, rfl, hlz, hRK, hK, z, h, hz, hD, -, -, hcur'⟩ := hop
  obtain ⟨hA', hq0, hq1⟩ := hD
  have hsh := hpre.shape
  obtain ⟨-, hcnt₁, hhold₁, hy₁, hresv₁, -, hblk₁, -⟩ := hsh.keeps htm
  have hzt : z ≠ t := GcdCursor.not_mem_heapOps hz htm
  obtain ⟨hct, hpt, -⟩ := hK t (List.mem_append_left _ htm) List.not_mem_nil
  refine hI.own_gen hr hpre rfl (fun _ _ => rfl) nofun nofun rfl hown hA'
    (.inl fun e => by rw [e, hq0] at hq1; cases hq1) hct hpt ?_ ?_
    (by rw [hcur']; exact hresv₁) (by rw [← hhold₁, hcur']; rfl) (fun q hq => by
      rw [← hhold₁] at hq
      obtain ⟨h1, h2, h3, -⟩ := hK q (gcdHolders_live hq) List.not_mem_nil
      exact ⟨h1, h2, h3⟩)
    (fun h' => hI.stL_keep hr hpre rfl (by rw [hcur'] at h'; exact h'))
    (fun h' => hI.resL_keep hr hpre rfl (by rw [hcur'] at h'; exact h'))
    (fun h' => hI.one₁ hr hpre (by rw [hcur'] at h'; exact h'))
    (fun blk hb => hRK.retired (hblk₁ ▸ hI.retired) (by rw [hcur'] at hb; exact hb) List.not_mem_nil)
  · rw [← hcnt₁, hcur']
    simp only [gcdCnt, gcdZeroRef, hlz, gcdIs_none, gcdIs_some, hzt, ↓reduceIte]
  · have : cur'.y = cur.y := by rw [hcur']; exact hy₁
    rw [this, hr, gcdDY_step hpre.annot rfl rfl]

/-- **The zero's retirement** (`retireZero`): the final zero, holding no
reference, retired to its raw block. -/
theorem GcdInvCore.arm_retireZero (hI : GcdInvCore Q hf tid g t W (φ, cur) s)
    (ht : g.target = some t) (hR : GcdRoles g cur) (hr : cur.rest = pre ++ .retireZero :: cur'.rest)
    (hpre : GcdAnnots g s pre cur cur₁)
    (hop : GcdActOp A tid hf g W φ c p s s' φ' cur₁ cur' .retireZero)
    (hown : OwnE_R A Ψ Q Q tid hf W φ c p s s' φ') :
    GcdInvCore Q hf tid g t (s.g.callW W s'.g) (φ', cur') s' ∧
      TempLabel A Ψ Q Q tid hf t PhaseR Unit relOfR (ScalarFillLab A) W φ c p s s' φ'
        (gcdT g t cur s) (gcdT g t cur' s') (GcdStepEv g t s φ' cur cur') := by
  have hW := hI.W_nil
  subst hW
  have htm := GcdArgs.target_mem ht
  obtain ⟨rfl, rfl, hA, hRK, z, o, cap, d, hzero, ho, -, ho', hmt, hK, hcur'⟩ := hop
  have hsh := hpre.shape
  obtain ⟨-, hcnt₁, hhold₁, hy₁, hresv₁, -, hblk₁, -⟩ := hsh.keeps htm
  have hz₁ : cur₁.zero = cur.zero := by rw [hsh.2.2.2]
  have hz0 : cur.zero = some (.live z) := by rw [← hz₁, hzero]
  have hzt : z ≠ t := by
    intro he
    apply hR.2.2 z (by simp [GcdCursor.blocks, hz0])
    rw [he]; simp [GcdCursor.refs, htm]
  obtain ⟨hct, hpt, -⟩ := hK t (List.mem_append_left _ htm) (by simpa using Ne.symm hzt)
  refine hI.own_gen hr hpre rfl (fun _ _ => rfl) nofun nofun rfl hown hA
    (.inl fun e => by rw [e, ho] at ho'; cases ho') hct hpt ?_ ?_
    (by rw [hcur']; exact hresv₁) (by rw [← hhold₁, hcur']; rfl) (fun q hq => by
      have hqz := GcdRoles.holder_ne_zero hR hq hz0
      rw [← hhold₁] at hq
      obtain ⟨h1, h2, h3, -⟩ := hK q (gcdHolders_live hq) (by simpa using hqz)
      exact ⟨h1, h2, h3⟩)
    (fun h' => hI.stL_keep hr hpre rfl (by rw [hcur'] at h'; exact h'))
    (fun h' => hI.resL_keep hr hpre rfl (by rw [hcur'] at h'; exact h'))
    (fun h' => hI.one₁ hr hpre (by rw [hcur'] at h'; exact h')) ?_
  · rw [← hcnt₁, hcur']
    simp only [gcdCnt, gcdZeroRef, hzero, gcdIs_none, gcdIs_some, hzt, ↓reduceIte]
  · have : cur'.y = cur.y := by rw [hcur']; exact hy₁
    rw [this, hr, gcdDY_step hpre.annot rfl rfl]
  · refine GcdRawKept.retire_ret hI.retired hblk₁ hRK
      ⟨hmt, by rw [(hA.retire_block ho ho').2.2.1]; exact List.mem_cons_self⟩ fun blk hb => ?_
    rw [hcur'] at hb
    simp only [GcdCursor.rawBlocks, hzero, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, List.append_nil] at hb ⊢
    exact hb.symm

/-- **The retired result's slot 0 written** (`initSlot0`): the divisor's
address stored in the call's raw block, nothing else changed. -/
theorem GcdInvCore.arm_initSlot0 (hI : GcdInvCore Q hf tid g t W (φ, cur) s)
    (ht : g.target = some t) (hr : cur.rest = pre ++ .initSlot0 :: cur'.rest)
    (hpre : GcdAnnots g s pre cur cur₁)
    (hop : GcdActOp A tid hf g W φ c p s s' φ' cur₁ cur' .initSlot0)
    (hown : OwnE_R A Ψ Q Q tid hf W φ c p s s' φ') :
    GcdInvCore Q hf tid g t (s.g.callW W s'.g) (φ', cur') s' ∧
      TempLabel A Ψ Q Q tid hf t PhaseR Unit relOfR (ScalarFillLab A) W φ c p s s' φ'
        (gcdT g t cur s) (gcdT g t cur' s') (GcdStepEv g t s φ' cur cur') := by
  have hW := hI.W_nil
  subst hW
  have htm := GcdArgs.target_mem ht
  obtain ⟨rfl, rfl, hA, hK, q, e, y, -, -, hmt0, hraw0, hRK, hmtk, -, -, hV, hpend, hmarks,
    hcur'⟩ := hop
  have hsh := hpre.shape
  obtain ⟨-, hcnt₁, hhold₁, hy₁, hresv₁, -, hblk₁, -⟩ := hsh.keeps htm
  obtain ⟨hct, hpt, -⟩ := hK t (List.mem_append_left _ htm) List.not_mem_nil
  have hnw : ¬ WriterEdge tid [] s s' :=
    WriterEdge.not_nil_of_writers (by unfold GState.writers; rw [hpend])
  refine hI.own_core hr hpre rfl (fun _ _ => rfl) nofun nofun rfl hown hnw hpend hmarks
    hA.kept.2.2 hct hpt (by rw [← hcnt₁, hcur']; rfl) ?_ (by rw [hcur']; exact hresv₁)
    (by rw [← hhold₁, hcur']; rfl) (fun q' hq => by
      rw [← hhold₁] at hq
      obtain ⟨h1, h2, h3, -⟩ := hK q' (gcdHolders_live hq) List.not_mem_nil
      exact ⟨h1, h2, h3⟩)
    (fun h' => hI.stL_keep hr hpre rfl (by rw [hcur'] at h'; exact h'))
    (fun h' => hI.resL_keep hr hpre rfl (by rw [hcur'] at h'; exact h'))
    (fun h' => hI.one₁ hr hpre (by rw [hcur'] at h'; exact h')) fun blk hb => ?_
  · have : cur'.y = cur.y := by rw [hcur']; exact hy₁
    rw [this, hr, gcdDY_step hpre.annot rfl rfl]
  · have hb₁ : blk ∈ cur₁.rawBlocks := by rw [hcur'] at hb; exact hb
    by_cases hbe : blk = (q, e)
    · subst hbe
      exact ⟨by rw [hmtk]; exact hmt0, by rw [hA.raw_of_V hV]; exact hraw0⟩
    · exact hRK.retired (hblk₁ ▸ hI.retired) hb₁ (by simpa using hbe)

/-- **The zero's link cleared** (`linkZero`): the low 48 bits of its
header word set to the null link, in the call's raw block. -/
theorem GcdInvCore.arm_linkZero (hI : GcdInvCore Q hf tid g t W (φ, cur) s)
    (ht : g.target = some t) (hr : cur.rest = pre ++ .linkZero :: cur'.rest)
    (hpre : GcdAnnots g s pre cur cur₁)
    (hop : GcdActOp A tid hf g W φ c p s s' φ' cur₁ cur' .linkZero)
    (hown : OwnE_R A Ψ Q Q tid hf W φ c p s s' φ') :
    GcdInvCore Q hf tid g t (s.g.callW W s'.g) (φ', cur') s' ∧
      TempLabel A Ψ Q Q tid hf t PhaseR Unit relOfR (ScalarFillLab A) W φ c p s s' φ'
        (gcdT g t cur s) (gcdT g t cur' s') (GcdStepEv g t s φ' cur cur') := by
  have hW := hI.W_nil
  subst hW
  have htm := GcdArgs.target_mem ht
  obtain ⟨rfl, rfl, hA, hK, z, e, w, -, hmt0, hraw0, hRK, hmtk, -, -, -, hV, hpend, hmarks,
    hcur'⟩ := hop
  have hsh := hpre.shape
  obtain ⟨-, hcnt₁, hhold₁, hy₁, hresv₁, -, hblk₁, -⟩ := hsh.keeps htm
  obtain ⟨hct, hpt, -⟩ := hK t (List.mem_append_left _ htm) List.not_mem_nil
  have hnw : ¬ WriterEdge tid [] s s' :=
    WriterEdge.not_nil_of_writers (by unfold GState.writers; rw [hpend])
  refine hI.own_core hr hpre rfl (fun _ _ => rfl) nofun nofun rfl hown hnw hpend hmarks
    hA.kept.2.2 hct hpt (by rw [← hcnt₁, hcur']; rfl) ?_ (by rw [hcur']; exact hresv₁)
    (by rw [← hhold₁, hcur']; rfl) (fun q' hq => by
      rw [← hhold₁] at hq
      obtain ⟨h1, h2, h3, -⟩ := hK q' (gcdHolders_live hq) List.not_mem_nil
      exact ⟨h1, h2, h3⟩)
    (fun h' => hI.stL_keep hr hpre rfl (by rw [hcur'] at h'; exact h'))
    (fun h' => hI.resL_keep hr hpre rfl (by rw [hcur'] at h'; exact h'))
    (fun h' => hI.one₁ hr hpre (by rw [hcur'] at h'; exact h')) fun blk hb => ?_
  · have : cur'.y = cur.y := by rw [hcur']; exact hy₁
    rw [this, hr, gcdDY_step hpre.annot rfl rfl]
  · have hb₁ : blk ∈ cur₁.rawBlocks := by rw [hcur'] at hb; exact hb
    by_cases hbe : blk = (z, e)
    · subst hbe
      exact ⟨by rw [hmtk]; exact hmt0, by rw [hA.raw_of_V hV]; exact hraw0⟩
    · exact hRK.retired (hblk₁ ▸ hI.retired) hb₁ (by simpa using hbe)

end OwnArms

section PrivArm

variable {Q : Nat → Prop} {hf : Nat → Nat} {tid : Nat} {g : GcdArgs} {t : Nat}
  {cur : GcdCursor} {s s' : RunState} {W : List Nat} {Ψ : RetPolicy} {c p : Nat → Nat}

/-- **A private own edge**: `TempLabel.own`, the cursor and the
accounting kept. -/
theorem GcdInvCore.arm_priv (hI : GcdInvCore Q hf tid g t W (.idle, cur) s)
    (ht : g.target = some t) (hpv : GcdPriv A Q tid g W cur c p s s')
    (hown : OwnE_R A Ψ Q Q tid hf W .idle c p s s' .idle) :
    GcdInvCore Q hf tid g t (s.g.callW W s'.g) (.idle, cur) s' ∧
      TempLabel A Ψ Q Q tid hf t PhaseR Unit relOfR (ScalarFillLab A) W .idle c p s s' .idle
        (gcdT g t cur s) (gcdT g t cur s') (GcdStepEv g t s .idle cur cur) := by
  have hW := hI.W_nil
  subst hW
  have htm := GcdArgs.target_mem ht
  obtain ⟨hnl, hform, hnw, hpend, hK, hRK, -⟩ := hpv
  have hseq := hown.idle_seqOwn
  have hcw := WriterEdge.callW_nil_of_not hnw
  have hd' := SeqR.own_disc (Or.inl ⟨rfl, rfl, hseq⟩) hI.disc (fun _ h => h) (fun _ h hn => absurd h hn)
  rw [hcw] at hd' ⊢
  obtain ⟨hct, -, -, hmt, -⟩ := hK t (List.mem_append_left _ htm) List.not_mem_nil
  have hdm : s'.g.dels = s.g.dels ∧ s'.g.marks = s.g.marks := by
    rcases hform with h | ⟨hX, -⟩
    · exact h.dels_marks
    · exact ⟨hX.2.2.2.2.1, hX.2.2.2.2.2.2.2.1⟩
  have hnl' : ∀ r l, cur.rest ≠ .inc r .land :: l := fun r l => (hnl r l).1
  refine ⟨⟨hd', rfl, hI.scalar, hI.word, by rw [hmt]; exact hI.count,
    fun b => by rw [hpend]; exact hI.checks b,
    DecRelInv.idle_of (GState.releasers_congr hpend hdm.1 (by rw [hdm.2])) hI.rel,
    fun _ _ _ h => (by cases h), fun blk hb => hRK.retired hI.retired hb List.not_mem_nil,
    hI.resvOnce, hI.stLive, hI.resLive, hI.onePair⟩, ?_⟩
  rw [GcdStepEv.of_same]
  have hi0 : (gcdT g t cur s).inc = false := by simp [gcdT, gcdIncOpen_false hnl']
  rw [show gcdT g t cur s' = gcdT g t cur s by simp only [gcdT, hmt]]
  exact .own rfl rfl hnw hseq (by rw [hct]; simp only [gcdT]; omega) hi0 fun q hq => by
    obtain ⟨h1, h2, h3, -⟩ := hK q (gcdHolders_live hq) List.not_mem_nil
    exact ⟨h1, h2, h3⟩

end PrivArm

/-! ## Every own edge -/

section Own

variable {Q : Nat → Prop} {hf : Nat → Nat} {tid : Nat} {g : GcdArgs} {t : Nat} {Ψ : RetPolicy}

/-- **Every own edge of the gcd call** (`DecInvCore.own`'s counterpart)
carries the cursor invariant's core and is labelled at the accounting
the cursor reads. The operands' scalar words at small values come from
the entry's `IsNat` (a small value's word is its box, whatever the
heap); `hQ` is the drops'. -/
theorem GcdInvCore.own {s₀ : RunState} (hE : GcdEntry tid g s₀) (ht : g.target = some t) (hQ : Q t)
    {W : List Nat} {x x' : PhaseR × GcdCursor} {c p : Nat → Nat} {s s' : RunState}
    (hI : GcdInvCore Q hf tid g t W x s) (h : GcdOwnE A Ψ Q Q tid hf g W x c p s s' x') :
    GcdInvCore Q hf tid g t (s.g.callW W s'.g) x' s' ∧
      TempLabel A Ψ Q Q tid hf t PhaseR Unit relOfR (ScalarFillLab A) W x.1 c p s s' x'.1
        (gcdT g t x.2 s) (gcdT g t x'.2 s') (GcdStepEv g t s x'.1 x.2 x'.2) := by
  have hsa : SmallNat g.xa → IsScalar g.a := fun hs => by
    rw [(IsNat.small hs).mp hE.2.2.1]; exact box_isScalar _
  have hsb : SmallNat g.xb → IsScalar g.b := fun hs => by
    rw [(IsNat.small hs).mp hE.2.2.2]; exact box_isScalar _
  obtain ⟨φ, cur⟩ := x
  obtain ⟨φ', cur'⟩ := x'
  obtain ⟨hown, hR, hstep⟩ := h
  simp only at hown hR hstep hI ⊢
  rcases hstep with ⟨pre, act, cur₁, hr, hact, hpre, hop⟩ | ⟨rfl, rfl, rfl, hpv⟩
  · cases act with
    | inc r k => exact hI.arm_inc ht hsa hsb hR hr hpre hop hown
    | dec r k => exact hI.arm_dec ht hQ hR hr hpre hop hown
    | bindConv _ => cases hact
    | bindRes => cases hact
    | adoptLtZero => exact hI.arm_adoptLtZero ht hr hpre hop hown
    | adoptState => exact hI.arm_adoptState ht hr hpre hop hown
    | retireState => exact hI.arm_retireState ht hR hr hpre hop hown
    | freeState => exact hI.arm_freeState ht hR hr hpre hop hown
    | adoptResMoved => exact hI.arm_adoptResMoved ht hr hpre hop hown
    | retireRes => exact hI.arm_retireRes ht hR hr hpre hop hown
    | initSlot0 => exact hI.arm_initSlot0 ht hr hpre hop hown
    | readopt => exact hI.arm_readopt ht hR hr hpre hop hown
    | retireFinal => exact hI.arm_retireFinal ht hR hr hpre hop hown
    | retireZero => exact hI.arm_retireZero ht hR hr hpre hop hown
    | linkZero => exact hI.arm_linkZero ht hr hpre hop hown
    | freeFinal => exact hI.arm_freeFinal ht hR hr hpre hop hown
    | freeZero => exact hI.arm_freeZero ht hR hr hpre hop hown
  · exact hI.arm_priv ht hpv hown

end Own

end LeanObjectModel
