/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.GcdEmbed

/-!
# The gcd call's own edges: the invariant's core kept, each edge labelled

Not trusted (docs/TRUST.md, *Not trusted*): definitions that are proof
devices, and lemmas. The counterpart of `DecInvCore.arm_*`
(`DecEmbed.lean`): each own edge of the gcd call (`GcdOwnE`) keeps the
cursor invariant's core (`GcdInvCore`) and is labelled (`TempLabel`) from
the accounting before it to the accounting after it (`gcdT`).

The annotations a cut reads (`GcdAnnots`) bind fresh objects only, apart
from the heap operands and so from the tracked operand: they change
neither the rest, nor the count, nor the holders (`GcdAnnots.shape`).

An edge's events (`GcdStepEv`) are its action's on `t`, after the cut's
annotations: a temporary's retain logs its effect, a whole drop of `t`
its count, a temporary's release check the count its test read. A
retain of `t` is a temporary's unless it is the exit's retain of slot 0
with no box drop left after it, whose reference is the spare result
reference (`gcdTmpInc`). A retain (`GcdInvCore.arm_inc`) is labelled
`TempRunS`'s retain arm when it is a temporary's, else an ordinary own
step. A drop (`GcdInvCore.arm_dec`) of `t` is `TempRunS`'s `dec` when
whole, a tagged `TempLabel.relCheck` and then `relLand` when split; a
drop of another object is an ordinary own step, or an untagged release.
A freeing drop of `t` is impossible: `t`, the caller's, stays present
(`DisciplineS.present`).
-/

@[expose] public section

namespace LeanObjectModel
variable {A : AddrProfile}

/-! ## The annotations -/

/-- The tracked operand is a heap operand. -/
theorem GcdArgs.target_mem {g : GcdArgs} {t : Nat} (ht : g.target = some t) : t ∈ g.heapOps := by
  unfold GcdArgs.target at ht
  unfold GcdArgs.heapOps
  split at ht <;> split at ht <;> cases ht <;> simp_all

/-- **What the annotations at a cut change** (a proof device's shape):
only the operands' converted references and the result pair, each from
unbound to a fresh binding apart from the heap operands. -/
def GcdAnnotShape (g : GcdArgs) (cur cur₁ : GcdCursor) : Prop :=
  (cur₁.ra = cur.ra ∨ (cur.ra = none ∧ ∃ z, z ∉ g.heapOps ∧ cur₁.ra = some z)) ∧
  (cur₁.rb = cur.rb ∨ (cur.rb = none ∧ ∃ z, z ∉ g.heapOps ∧ cur₁.rb = some z)) ∧
  (cur₁.res = cur.res ∨ (cur.res = none ∧ ∃ q f₀ f₁, q ∉ g.heapOps ∧ f₀ ∉ g.heapOps ∧
    f₁ ∉ g.heapOps ∧ cur₁.res = some (.live q f₀ f₁))) ∧
  cur₁ = { cur with ra := cur₁.ra, rb := cur₁.rb, res := cur₁.res }

theorem GcdAnnotShape.refl (g : GcdArgs) (cur : GcdCursor) : GcdAnnotShape g cur cur :=
  ⟨.inl rfl, .inl rfl, .inl rfl, rfl⟩

theorem GcdAnnotShape.trans {g : GcdArgs} {c₁ c₂ c₃ : GcdCursor} (h₁ : GcdAnnotShape g c₁ c₂)
    (h₂ : GcdAnnotShape g c₂ c₃) : GcdAnnotShape g c₁ c₃ := by
  obtain ⟨a₁, b₁, r₁, e₁⟩ := h₁
  obtain ⟨a₂, b₂, r₂, e₂⟩ := h₂
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases a₂ with a₂ | ⟨h, z, hz, e⟩
    · rw [a₂]; exact a₁
    · rcases a₁ with a₁ | ⟨_, z', _, e'⟩
      · exact .inr ⟨a₁ ▸ h, z, hz, e⟩
      · rw [h] at e'; cases e'
  · rcases b₂ with b₂ | ⟨h, z, hz, e⟩
    · rw [b₂]; exact b₁
    · rcases b₁ with b₁ | ⟨_, z', _, e'⟩
      · exact .inr ⟨b₁ ▸ h, z, hz, e⟩
      · rw [h] at e'; cases e'
  · rcases r₂ with r₂ | ⟨h, q, f₀, f₁, hq, h0, h1, e⟩
    · rw [r₂]; exact r₁
    · rcases r₁ with r₁ | ⟨_, q', f₀', f₁', _, _, _, e'⟩
      · exact .inr ⟨r₁ ▸ h, q, f₀, f₁, hq, h0, h1, e⟩
      · rw [h] at e'; cases e'
  · rw [e₂, e₁]

theorem GcdCursor.heapOps_sub_addrs {g : GcdArgs} {cur : GcdCursor} {z : Nat} (hz : z ∉ cur.addrs g) :
    z ∉ g.heapOps := fun h => hz (List.mem_append_left _ (List.mem_append_left _ h))

/-- **The annotations' shape** (`GcdAnnot`): `bindConv` binds an operand's
converted reference, `bindRes` the result pair, each fresh. -/
theorem GcdAnnots.shape {g : GcdArgs} {s : RunState} :
    ∀ {pre : List GcdAct} {cur cur₁ : GcdCursor}, GcdAnnots g s pre cur cur₁ → GcdAnnotShape g cur cur₁
  | [], cur, cur₁, h => by cases h; exact .refl g cur
  | an :: pre, cur, cur₁, ⟨cur₂, h₁, h₂⟩ => by
    refine GcdAnnotShape.trans ?_ (GcdAnnots.shape h₂)
    match an, h₁ with
    | .bindConv .a, ⟨hn, z, hz, _, _, e⟩ =>
      subst e
      exact ⟨.inr ⟨hn, z, GcdCursor.heapOps_sub_addrs hz, rfl⟩, .inl rfl, .inl rfl, rfl⟩
    | .bindConv .b, ⟨hn, z, hz, _, _, e⟩ =>
      subst e
      exact ⟨.inl rfl, .inr ⟨hn, z, GcdCursor.heapOps_sub_addrs hz, rfl⟩, .inl rfl, rfl⟩
    | .bindRes, h₁ =>
      obtain ⟨hn, q, f₀, f₁, _, _, _, _, hq, h0, h1, _, _, _, _, _, _, _, e⟩ := h₁
      subst e
      exact ⟨.inl rfl, .inl rfl, .inr ⟨hn, q, f₀, f₁, GcdCursor.heapOps_sub_addrs hq,
        GcdCursor.heapOps_sub_addrs h0,
        GcdCursor.heapOps_sub_addrs h1, rfl⟩, rfl⟩

/-- The annotations keep the rest, the count of `t`, the holders of `t`,
the divisor, the reservation, the state and the raw blocks. -/
theorem GcdAnnotShape.keeps {g : GcdArgs} {cur cur₁ : GcdCursor} {t : Nat} (h : GcdAnnotShape g cur cur₁)
    (ht : t ∈ g.heapOps) :
    cur₁.rest = cur.rest ∧ gcdCnt t cur₁ = gcdCnt t cur ∧ gcdHolders t cur₁ = gcdHolders t cur ∧
      cur₁.y = cur.y ∧ cur₁.resv = cur.resv ∧ cur₁.st = cur.st ∧ cur₁.rawBlocks = cur.rawBlocks ∧
      gcdZeroRef cur₁ = gcdZeroRef cur := by
  obtain ⟨ha, hb, hr, e⟩ := h
  have hIa : gcdIs t cur₁.ra = gcdIs t cur.ra := by
    rcases ha with ha | ⟨h0, z, hz, e⟩
    · rw [ha]
    · rw [e, h0]
      have : some z ≠ some t := fun h' => by cases h'; exact hz ht
      simp [gcdIs, this]
  have hIb : gcdIs t cur₁.rb = gcdIs t cur.rb := by
    rcases hb with hb | ⟨h0, z, hz, e⟩
    · rw [hb]
    · rw [e, h0]
      have : some z ≠ some t := fun h' => by cases h'; exact hz ht
      simp [gcdIs, this]
  have hH : gcdHolders t cur₁ = gcdHolders t cur := by
    rcases hr with hr | ⟨h0, q, f₀, f₁, -, h₀, h₁, e'⟩
    · rw [e]; simp only [gcdHolders, hr]
    · rw [e]; simp only [gcdHolders, e', h0]
      have : ¬ (f₀ = t ∨ f₁ = t) := by rintro (rfl | rfl) <;> contradiction
      simp only [this, ↓reduceIte]
  have hB : cur₁.rawBlocks = cur.rawBlocks := by
    rcases hr with hr | ⟨h0, q, f₀, f₁, -, -, -, e'⟩
    · rw [e]; simp only [GcdCursor.rawBlocks, hr]
    · rw [e]; simp only [GcdCursor.rawBlocks, e', h0, GcdPair.block]
  rw [e] at hIa hIb ⊢
  refine ⟨rfl, ?_, by rw [e] at hH; exact hH, rfl, rfl, rfl, by rw [e] at hB; exact hB, rfl⟩
  simp only [gcdCnt] at hIa hIb ⊢
  rw [hIa, hIb]; rfl

/-! ## The step's events -/

/-- The rest after a cut's annotations (a proof device). -/
def gcdNext : List GcdAct → List GcdAct
  | act :: l => if act.annot then gcdNext l else act :: l
  | [] => []

/-- A retain of `t` that is a temporary's (a proof device): its address
`t`, other than the exit's retain of slot 0 when its reference is spare
(no box drop left after it). -/
def gcdTmpInc (g : GcdArgs) (t : Nat) (cur : GcdCursor) (r : GcdRole) (l : List GcdAct) : Prop :=
  cur.rcAddr g r = some t ∧ (r ≠ .st0 ∨ l.any GcdAct.resvDrop = true)

instance (g : GcdArgs) (t : Nat) (cur : GcdCursor) (r : GcdRole) (l : List GcdAct) :
    Decidable (gcdTmpInc g t cur r l) := by
  unfold gcdTmpInc; infer_instance

/-- An action's events on `t` (a proof device), the rest after it `l`:
a temporary's retain its effect's; a whole drop of `t` its count's; a
temporary's release check the count its test read. -/
def GcdAct.ev (g : GcdArgs) (t : Nat) (s : RunState) (φ' : PhaseR) (cur : GcdCursor)
    (l : List GcdAct) : GcdAct → List TempEv
  | .inc r .imm | .inc r .skip =>
    if gcdTmpInc g t cur r l then
      (match s.g.V.heap t with
       | some o => [TempEv.ofInc o.1.rc]
       | none => [])
    else []
  | .inc r .stale => if gcdTmpInc g t cur r l then [.inc true] else []
  | .inc r .land => if gcdTmpInc g t cur r l then [.inc false] else []
  | .dec r .whole =>
    if cur.role r = some t then
      (match s.g.V.heap t with
       | some o => [.dec o.1.rc]
       | none => [])
    else []
  | .dec _ .relCheck =>
    match φ' with
    | .rel _ rcT true => [.dec rcT]
    | _ => []
  | _ => []

/-- **The events of one own edge of the gcd call** (a proof device): its
action's, after the cut's annotations, if it consumed one. -/
def GcdStepEv (g : GcdArgs) (t : Nat) (s : RunState) (φ' : PhaseR) (cur cur' : GcdCursor) :
    List TempEv :=
  match gcdNext cur.rest with
  | act :: l => if cur'.rest = l ∧ cur'.rest ≠ cur.rest then act.ev g t s φ' cur l else []
  | [] => []

theorem GcdAnnots.annot {g : GcdArgs} {s : RunState} :
    ∀ {pre : List GcdAct} {cur cur₁ : GcdCursor}, GcdAnnots g s pre cur cur₁ →
      ∀ a ∈ pre, a.annot = true
  | [], _, _, _ => nofun
  | an :: pre, cur, cur₁, ⟨cur₂, h₁, h₂⟩ => by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · match a, h₁ with
      | .bindConv _, _ => rfl
      | .bindRes, _ => rfl
    · exact GcdAnnots.annot h₂ a ha

theorem gcdNext_append {pre : List GcdAct} (hpre : ∀ a ∈ pre, a.annot = true) {act : GcdAct}
    (hact : act.annot = false) (l : List GcdAct) : gcdNext (pre ++ act :: l) = act :: l := by
  induction pre with
  | nil => simp [gcdNext, hact]
  | cons a pre ih =>
    simp only [List.cons_append, gcdNext, hpre a List.mem_cons_self, ↓reduceIte]
    exact ih fun b hb => hpre b (List.mem_cons_of_mem _ hb)

theorem GcdStepEv.of_action {g : GcdArgs} {t : Nat} {s : RunState} {φ' : PhaseR}
    {cur cur' : GcdCursor} {pre : List GcdAct} {act : GcdAct} (hpre : ∀ a ∈ pre, a.annot = true)
    (hact : act.annot = false) (hr : cur.rest = pre ++ act :: cur'.rest) :
    GcdStepEv g t s φ' cur cur' = act.ev g t s φ' cur cur'.rest := by
  unfold GcdStepEv
  rw [hr, gcdNext_append hpre hact]
  refine ite_eq_left_of_eq_true _ _ (eq_true ⟨rfl, fun e => ?_⟩)
  have := congrArg List.length e
  simp at this; omega

theorem GcdStepEv.of_same {g : GcdArgs} {t : Nat} {s : RunState} {φ' : PhaseR} {cur : GcdCursor} :
    GcdStepEv g t s φ' cur cur = [] := by
  unfold GcdStepEv
  split
  · exact ite_eq_right_of_eq_false _ _ (eq_false fun h => h.2 rfl)
  · rfl

/-! ## Facts of a cut -/

theorem GcdAct.annot_facts {a : GcdAct} (h : a.annot = true) :
    a.stEnds = false ∧ a.stMade = false ∧ a.resEnds = false ∧ a.delim = false ∧ a.divW = 0 ∧
      a.st0Land = false ∧ a.resvDrop = false := by
  rcases a with ⟨r, k⟩ | ⟨r, k⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
    simp_all [GcdAct.annot, GcdAct.stEnds, GcdAct.stMade, GcdAct.resEnds, GcdAct.delim,
      GcdAct.divW, GcdAct.st0Land, GcdAct.resvDrop]

theorem gcdFirst_append {p q : GcdAct → Bool} {l₁ l₂ : List GcdAct} (h : gcdFirst p q (l₁ ++ l₂))
    (hp : ∀ a ∈ l₁, p a = false) : (∀ a ∈ l₁, q a = false) ∧ gcdFirst p q l₂ := by
  induction l₁ with
  | nil => exact ⟨nofun, h⟩
  | cons a l ih =>
    rcases h with h | ⟨hq, h⟩
    · rw [hp a List.mem_cons_self] at h; cases h
    · obtain ⟨h1, h2⟩ := ih h fun b hb => hp b (List.mem_cons_of_mem _ hb)
      exact ⟨fun b hb => (List.mem_cons.mp hb).elim (fun e => e ▸ hq) (h1 b), h2⟩

/-- A result pair the annotations bind is `bindRes`'s. -/
theorem GcdAnnots.res_new {g : GcdArgs} {s : RunState} :
    ∀ {pre : List GcdAct} {cur cur₁ : GcdCursor}, GcdAnnots g s pre cur cur₁ →
      cur₁.res ≠ cur.res → GcdAct.bindRes ∈ pre
  | [], cur, cur₁, h, hne => by cases h; exact absurd rfl hne
  | an :: pre, cur, cur₁, ⟨cur₂, h₁, h₂⟩, hne => by
    by_cases h : cur₁.res = cur₂.res
    · match an, h₁ with
      | .bindConv .a, ⟨_, z, _, _, _, e⟩ => subst e; exact absurd h hne
      | .bindConv .b, ⟨_, z, _, _, _, e⟩ => subst e; exact absurd h hne
      | .bindRes, _ => exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (GcdAnnots.res_new h₂ h)

theorem GcdAnnotShape.rcAddr {g : GcdArgs} {cur cur₁ : GcdCursor} (h : GcdAnnotShape g cur cur₁)
    {r : GcdRole} {b : Nat} (hb : cur₁.rcAddr g r = some b) : cur.rcAddr g r = some b := by
  obtain ⟨ha, hb', -, e⟩ := h
  rw [e] at hb
  cases r with
  | refA =>
    simp only [GcdCursor.rcAddr] at hb ⊢
    rcases ha with ha | ⟨h0, z, -, hz⟩
    · rw [← ha]; exact hb
    · rw [hz] at hb; simp at hb
  | refB =>
    simp only [GcdCursor.rcAddr] at hb ⊢
    rcases hb' with hb' | ⟨h0, z, -, hz⟩
    · rw [← hb']; exact hb
    · rw [hz] at hb; simp at hb
  | _ => exact hb

theorem GcdAnnotShape.role {g : GcdArgs} {cur cur₁ : GcdCursor} (h : GcdAnnotShape g cur cur₁)
    {r : GcdRole} (h1 : r ≠ .refA) (h2 : r ≠ .refB) : cur₁.role r = cur.role r := by
  rw [h.2.2.2]
  cases r <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2

/-- An RC action's address is a reference the cursor binds, or a scalar
(an operand's word, scalar exactly when its value is small). -/
theorem GcdCursor.rcAddr_mem {g : GcdArgs} {cur : GcdCursor} {r : GcdRole} {b : Nat}
    (hsa : SmallNat g.xa → IsScalar g.a) (hsb : SmallNat g.xb → IsScalar g.b)
    (hb : cur.rcAddr g r = some b) : b ∈ cur.refs g ∨ IsScalar b := by
  cases r with
  | refA =>
    simp only [GcdCursor.rcAddr] at hb
    split at hb <;> cases hb
    by_cases hs : SmallNat g.xa
    · exact .inr (hsa hs)
    · exact .inl (by simp [GcdCursor.refs, GcdArgs.heapOps, hs])
  | refB =>
    simp only [GcdCursor.rcAddr] at hb
    split at hb <;> cases hb
    by_cases hs : SmallNat g.xb
    · exact .inr (hsb hs)
    · exact .inl (by simp [GcdCursor.refs, GcdArgs.heapOps, hs])
  | st0 =>
    simp only [GcdCursor.rcAddr, GcdCursor.role] at hb
    split at hb <;> cases hb
    rename_i q f₀ f₁ e
    exact .inl (by simp [GcdCursor.refs, e])
  | _ => exact .inl (by simp_all [GcdCursor.rcAddr, GcdCursor.role, GcdCursor.refs])

/-- A holder of `t` is a live pair's block, apart from every reference the
cursor binds and from every scalar. -/
theorem GcdRoles.holder_ne {g : GcdArgs} {cur : GcdCursor} {t q b : Nat} (hR : GcdRoles g cur)
    (hq : q ∈ gcdHolders t cur) (hb : b ∈ cur.refs g ∨ IsScalar b) : q ≠ b := by
  have hbl : q ∈ cur.blocks ∧ q ∈ cur.addrs g := by
    unfold gcdHolders at hq
    rcases List.mem_append.mp hq with hq | hq <;> split at hq <;> (try split at hq) <;>
      simp_all [GcdCursor.blocks, GcdCursor.addrs, GcdCursor.liveAddrs, GcdPair.liveAddrs]
  rintro rfl
  rcases hb with hb | hb
  · exact hR.2.2 _ hbl.1 hb
  · exact hR.1 _ hbl.2 hb

/-- **The pairs' stage after an action that neither makes nor ends a
pair**, the cut's annotations binding at most a result pair. -/
theorem GcdInvCore.stage_keep {Q : Nat → Prop} {hf : Nat → Nat} {tid : Nat} {g : GcdArgs} {t : Nat}
    {W : List Nat} {φ : PhaseR} {cur cur₁ cur' : GcdCursor} {s : RunState} {pre : List GcdAct}
    {act : GcdAct} (hI : GcdInvCore Q hf tid g t W (φ, cur) s)
    (hr : cur.rest = pre ++ act :: cur'.rest) (hpre : GcdAnnots g s pre cur cur₁)
    (h2 : act.stEnds = false) (h4 : act.resEnds = false) (hst : cur'.st = cur₁.st) (hres : cur'.res = cur₁.res) :
    (gcdLive cur'.st → gcdFirst GcdAct.stEnds GcdAct.resMade cur'.rest) ∧
    (gcdLive cur'.res → gcdFirst GcdAct.resEnds GcdAct.stMade cur'.rest) ∧
    ¬ (gcdLive cur'.st ∧ gcdLive cur'.res) := by
  have hsh := hpre.shape
  have hst₁ : cur₁.st = cur.st := by rw [hsh.2.2.2]
  have hA := hpre.annot
  have hstF : gcdLive cur.st → gcdFirst GcdAct.stEnds GcdAct.resMade (pre ++ act :: cur'.rest) :=
    fun h => hr ▸ hI.stLive h
  refine ⟨fun h => ?_, fun h => ?_, fun ⟨hs, hq⟩ => ?_⟩
  · rw [hst, hst₁] at h
    obtain ⟨-, h'⟩ := gcdFirst_append (hstF h) fun a ha => (GcdAct.annot_facts (hA a ha)).1
    rcases h' with h' | ⟨-, h'⟩
    · rw [h2] at h'; cases h'
    · exact h'
  · rw [hres] at h
    by_cases hc : cur₁.res = cur.res
    · rw [hc] at h
      have := hI.resLive h
      rw [hr] at this
      obtain ⟨-, h'⟩ := gcdFirst_append this fun a ha => (GcdAct.annot_facts (hA a ha)).2.2.1
      rcases h' with h' | ⟨-, h'⟩
      · rw [h4] at h'; cases h'
      · exact h'
    · obtain ⟨p₁, p₂, e⟩ := List.append_of_mem (hpre.res_new hc)
      have := hI.word.resAfter p₁ .bindRes (p₂ ++ act :: cur'.rest) (by rw [hr, e]; simp) rfl
      obtain ⟨-, h'⟩ := gcdFirst_append this fun a ha =>
        (GcdAct.annot_facts (hA a (by rw [e]; simp [ha]))).2.2.1
      rcases h' with h' | ⟨-, h'⟩
      · rw [h4] at h'; cases h'
      · exact h'
  · rw [hst, hst₁] at hs
    rw [hres] at hq
    by_cases hc : cur₁.res = cur.res
    · rw [hc] at hq; exact hI.onePair ⟨hs, hq⟩
    · have hm := hpre.res_new hc
      obtain ⟨h', -⟩ := gcdFirst_append (hstF hs) fun a ha => (GcdAct.annot_facts (hA a ha)).1
      have := h' _ hm
      simp [GcdAct.resMade] at this

/-! ## Retains -/

theorem gcdCnt_rest (t : Nat) (cur : GcdCursor) (l : List GcdAct) :
    gcdCnt t { cur with rest := l } = gcdCnt t cur := rfl

theorem gcdCnt_ra (t : Nat) (cur : GcdCursor) (o : Option Nat) :
    gcdCnt t { cur with ra := o } = gcdCnt t cur - gcdIs t cur.ra + gcdIs t o := by
  simp only [gcdCnt, gcdZeroRef]; omega

theorem gcdCnt_rb (t : Nat) (cur : GcdCursor) (o : Option Nat) :
    gcdCnt t { cur with rb := o } = gcdCnt t cur - gcdIs t cur.rb + gcdIs t o := by
  simp only [gcdCnt, gcdZeroRef]; omega

theorem gcdCnt_resv (t : Nat) (cur : GcdCursor) (o : Option Nat) :
    gcdCnt t { cur with resv := o } = gcdCnt t cur - gcdIs t cur.resv + gcdIs t o := by
  simp only [gcdCnt, gcdZeroRef]; omega

theorem gcdIs_none (t : Nat) : gcdIs t none = 0 := rfl

theorem gcdIs_some (t b : Nat) : gcdIs t (some b) = if b = t then 1 else 0 := by
  by_cases h : b = t <;> simp [gcdIs, h]

theorem gcdRelOpen_idle (t : Nat) (cur : GcdCursor) : ¬ gcdRelOpen t .idle cur := by
  rintro ⟨⟨_, _, h⟩, -⟩; cases h

theorem GcdAct.divW_inc (r : GcdRole) (k : GcdInc) :
    (GcdAct.inc r k).divW = if r = .divY ∧ k ≠ .check then 1 else 0 := by
  cases r <;> cases k <;> rfl

theorem GcdAct.st0Land_inc (r : GcdRole) (k : GcdInc) :
    (GcdAct.inc r k).st0Land = decide (r = .st0 ∧ k ≠ .check) := by
  cases r <;> cases k <;> rfl

theorem GcdCursor.afterRc_true (g : GcdArgs) (cur : GcdCursor) (b : Nat) (r : GcdRole) :
    (cur.afterRc g b true r).st = cur.st ∧ (cur.afterRc g b true r).res = cur.res ∧
      (cur.afterRc g b true r).zero = cur.zero ∧ (cur.afterRc g b true r).y = cur.y ∧
      (r ≠ .st0 → (cur.afterRc g b true r).resv = cur.resv) := by
  cases r <;> simp [GcdCursor.afterRc]

/-- The word's rest after an action, from the word at the cut. -/
theorem GcdWordOK.after {pre l : List GcdAct} {act : GcdAct} (h : GcdWordOK (pre ++ act :: l)) :
    GcdWordOK l :=
  GcdWordOK.append_right (l₀ := pre ++ [act]) (by simpa using h)

/-- No landing is next after an action other than a split retain's or
release's check. -/
theorem GcdWordOK.next_not_land {pre l : List GcdAct} {act : GcdAct}
    (h : GcdWordOK (pre ++ act :: l)) (hc : ∀ r, act ≠ .inc r .check) :
    ∀ r l', l ≠ .inc r .land :: l' := by
  rintro r l' rfl
  exact hc r (h.land pre act r l' rfl)

/-- A landing at a cut has no annotation before it. -/
theorem GcdWordOK.land_pre {pre l : List GcdAct} {r : GcdRole}
    (h : GcdWordOK (pre ++ .inc r .land :: l)) (hpre : ∀ a ∈ pre, a.annot = true) : pre = [] := by
  rcases List.eq_nil_or_concat pre with e | ⟨p, x, e⟩
  · exact e
  · subst e
    have := h.land p x r l (by simp)
    have := hpre x (by simp)
    subst_vars; cases this

theorem gcdOpenChk_none {g : GcdArgs} {cur : GcdCursor} (h : ∀ r l, cur.rest ≠ .inc r .land :: l) :
    gcdOpenChk g cur = none := by
  unfold gcdOpenChk
  split
  · rename_i r l e; exact absurd e (h r l)
  · rfl

theorem gcdIncOpen_false {g : GcdArgs} {t : Nat} {cur : GcdCursor}
    (h : ∀ r l, cur.rest ≠ .inc r .land :: l) : ¬ gcdIncOpen g t cur := by
  rintro ⟨r, l, e, -⟩; exact h r l e

/-- The rest at a cut: no landing first unless the action is one. -/
theorem gcd_head_not_land {pre l : List GcdAct} {act : GcdAct} (hpre : ∀ a ∈ pre, a.annot = true)
    (hact : ∀ r, act ≠ .inc r .land) : ∀ r l', pre ++ act :: l ≠ .inc r .land :: l' := by
  intro r l' e
  cases pre with
  | nil => cases e; exact hact r rfl
  | cons a pre => cases e; simp [GcdAct.annot] at hpre

section Inc

variable {Q : Nat → Prop} {hf : Nat → Nat} {tid : Nat} {g : GcdArgs} {t : Nat}
  {cur cur₁ cur' : GcdCursor} {s s' : RunState} {pre : List GcdAct} {r : GcdRole} {k : GcdInc}
  {b : Nat}

/-- **The invariant after a retain** (`.inc r k` at `b`, after the cut's
annotations): given the discipline, the count of `t` moved by the
retain's landing on `t`, the checks, the releasers and the tokens. -/
theorem GcdInvCore.inc_next (hI : GcdInvCore Q hf tid g t [] (.idle, cur) s) (ht : t ∈ g.heapOps)
    (hr : cur.rest = pre ++ .inc r k :: cur'.rest) (hpre : GcdAnnots g s pre cur cur₁)
    (hb : cur₁.rcAddr g r = some b)
    (hcur' : cur' = { (if k = .check then cur₁ else cur₁.afterRc g b true r) with rest := cur'.rest })
    (hd' : DisciplineS Q (fun _ => False) hf [] s')
    (hmine : (s'.mine t : Int) = s.mine t + (if b = t ∧ k ≠ .check then 1 else 0))
    (hk : ∀ b', s'.g.pend.count (.staleCheck tid b') = if gcdOpenChk g cur' = some b' then 1 else 0)
    (hrel : s'.g.releasers = s.g.releasers)
    (hraw : ∀ blk, s.mineTok blk → blk ∈ s.g.raw → s'.mineTok blk ∧ blk ∈ s'.g.raw) :
    GcdInvCore Q hf tid g t [] (.idle, cur') s' := by
  have hsh := hpre.shape
  obtain ⟨-, hcnt₁, -, hy₁, hresv₁, hst₁, hblk₁, -⟩ := hsh.keeps ht
  have hA := hpre.annot
  have hw : GcdWordOK (pre ++ .inc r k :: cur'.rest) := hr ▸ hI.word
  have hX := GcdCursor.afterRc_true g cur₁ b r
  -- the bindings after
  have hy' : cur'.y = cur.y := by
    rw [hcur', ← hy₁]; split
    · rfl
    · exact hX.2.2.2.1
  have hst' : cur'.st = cur₁.st := by rw [hcur']; split; rfl; exact hX.1
  have hres' : cur'.res = cur₁.res := by rw [hcur']; split; rfl; exact hX.2.1
  have hblk' : cur'.rawBlocks = cur.rawBlocks := by
    rw [← hblk₁]
    have hz : cur'.zero = cur₁.zero := by rw [hcur']; split; rfl; exact hX.2.2.1
    simp only [GcdCursor.rawBlocks, hst', hres', hz]
  have hmem : GcdAct.inc r k ∈ cur.rest := by rw [hr]; simp
  have hst0 : r = .st0 → k ≠ .check → cur.resv = none := fun e1 e2 => by
    cases hv : cur.resv with
    | none => rfl
    | some v =>
      have := hI.resvOnce (fun h => by simp [hv] at h)
      rw [List.any_eq_false] at this
      exact absurd (by rw [GcdAct.st0Land_inc]; simp [e1, e2]) (this _ hmem)
  -- the count
  have hcnt : gcdCnt t cur' = gcdCnt t cur + (if b = t ∧ k ≠ .check ∧ r ≠ .divY then 1 else 0) := by
    rw [hcur', gcdCnt_rest, ← hcnt₁]
    by_cases hck : k = .check
    · simp [hck]
    · simp only [hck, ↓reduceIte]
      rcases hI.word.incRole r k hmem with rfl | rfl | rfl | rfl
      · simp only [GcdCursor.rcAddr] at hb
        split at hb <;> cases hb
        rename_i h0
        simp only [GcdCursor.afterRc, ↓reduceIte, gcdCnt_ra, h0, gcdIs_none, gcdIs_some]
        by_cases hbt : g.a = t <;> simp [hbt, hck]
      · simp only [GcdCursor.rcAddr] at hb
        split at hb <;> cases hb
        rename_i h0
        simp only [GcdCursor.afterRc, ↓reduceIte, gcdCnt_rb, h0, gcdIs_none, gcdIs_some]
        by_cases hbt : g.b = t <;> simp [hbt, hck]
      · simp [GcdCursor.afterRc]
      · have h0 : cur₁.resv = none := by rw [hresv₁]; exact hst0 rfl hck
        simp only [GcdCursor.afterRc, ↓reduceIte, gcdCnt_resv, h0, gcdIs_none, gcdIs_some]
        by_cases hbt : b = t <;> simp [hbt, hck]
  have hdy : gcdDY cur.rest = -(if r = .divY ∧ k ≠ .check then 1 else 0) + gcdDY cur'.rest := by
    rw [hr, gcdDY_append_of (fun a ha => (GcdAct.annot_facts (hA a ha)).2.2.2.1),
      gcdW_quiet (fun a ha => (GcdAct.annot_facts (hA a ha)).2.2.2.2.1),
      gcdDY_cons_of (by rfl), GcdAct.divW_inc]
    omega
  have hyb : r = .divY → cur.y = some b := fun e => by
    subst e; rw [← hy₁]; exact hb
  have hc := hI.count
  simp only [gcdRelOpen_idle, ↓reduceIte] at hc
  obtain ⟨hstL, hresL, hone⟩ := hI.stage_keep hr hpre rfl rfl hst' hres'
  refine ⟨hd', rfl, hI.scalar, hw.after, ?_, hk, DecRelInv.idle_of hrel hI.rel,
    fun _ _ _ h => (by cases h), fun blk hb' => ?_, fun hn => ?_, hstL, hresL, hone⟩
  · simp only [gcdRelOpen_idle, ↓reduceIte, hy', hcnt, hmine]
    rw [hdy] at hc
    by_cases hyt : cur.y = some t
    · simp only [hyt, ↓reduceIte] at hc ⊢
      by_cases hrd : r = .divY
      · have := hyb hrd; rw [hyt] at this; cases this
        simp only [hrd] at hc ⊢
        by_cases hck : k = .check <;> simp [hck] at hc ⊢ <;> omega
      · simp only [hrd, false_and, ↓reduceIte] at hc ⊢
        by_cases hbt : b = t <;> by_cases hck : k = .check <;> simp [hbt, hck, hrd] <;> omega
    · simp only [hyt, ↓reduceIte] at hc ⊢
      by_cases hrd : r = .divY
      · have hbt : b ≠ t := fun e => hyt (e ▸ hyb hrd)
        simp [hbt, hrd]; omega
      · by_cases hbt : b = t <;> by_cases hck : k = .check <;> simp [hbt, hck, hrd] <;> omega
  · rw [hblk'] at hb'
    obtain ⟨h1, h2⟩ := hI.retired blk hb'
    exact hraw blk h1 h2
  · rw [List.any_eq_false]
    intro a ha hl
    have hfl := hI.word.st0
    by_cases hs : r = .st0 ∧ k ≠ .check
    · rw [hr] at hfl
      have hpos : 0 < (cur'.rest.filter GcdAct.st0Land).length :=
        List.length_pos_iff.mpr (List.ne_nil_of_mem (List.mem_filter.mpr ⟨ha, hl⟩))
      obtain ⟨hr0, hk'⟩ := hs
      simp only [List.filter_append, List.filter_cons, GcdAct.st0Land_inc] at hfl
      simp [hr0, hk'] at hfl
      omega
    · have hrv : cur'.resv = cur.resv := by
        rw [← hresv₁, hcur']; split
        · rfl
        · exact hX.2.2.2.2 fun e => hs ⟨e, by assumption⟩
      rw [hrv] at hn
      have := hI.resvOnce hn
      rw [List.any_eq_false] at this
      exact this a (by rw [hr]; simp [ha]) hl

end Inc

theorem TempPh.eq_mk {x : TempPh Unit} {n : Nat} {S : List Nat} {i : Bool} (hn : x.n = n)
    (hS : x.S = S) (hi : x.inc = i) : x = ⟨n, S, i, ()⟩ := by
  cases x; subst hn hS hi; rfl

/-- The spare reference after a retain, against its being a temporary's:
the exit's retain of slot 0 makes the reservation, spare exactly when it
is no temporary's. -/
theorem gcdSpare_inc {g : GcdArgs} {t b : Nat} {r : GcdRole} {k : GcdInc} {cur cur' : GcdCursor}
    (hany : cur'.rest.any GcdAct.resvDrop = cur.rest.any GcdAct.resvDrop)
    (hresv : cur'.resv = if r = .st0 ∧ k ≠ .check then some b else cur.resv)
    (hst0 : r = .st0 → k ≠ .check → cur.resv = none) (hb : cur.rcAddr g r = some b) :
    (if gcdSpare t cur' then 1 else 0) + (if gcdTmpInc g t cur r cur'.rest ∧ k ≠ .check then 1 else 0) =
      (if gcdSpare t cur then 1 else 0) + (if b = t ∧ k ≠ .check then 1 else 0) := by
  by_cases hs : r = .st0 ∧ k ≠ .check
  · obtain ⟨rfl, hk⟩ := hs
    have h0 := hst0 rfl hk
    simp only [true_and] at hresv
    simp only [gcdSpare, gcdTmpInc, hresv, h0, hb, Option.some.injEq, ne_eq, not_true_eq_false,
      false_or, reduceCtorEq, false_and, ↓reduceIte, hk, not_false_eq_true, and_true]
    by_cases hbt : b = t <;> cases cur'.rest.any GcdAct.resvDrop <;> simp [hbt]
  · simp only [hs, ↓reduceIte] at hresv
    have hsp : gcdSpare t cur' ↔ gcdSpare t cur := by
      simp only [gcdSpare, hresv, hany]
    by_cases hk : k = .check
    · simp [hk, hsp]
    · have hr : r ≠ .st0 := fun e => hs ⟨e, hk⟩
      simp only [gcdTmpInc, hb, Option.some.injEq, ne_eq, hr, not_false_eq_true, true_or, and_true,
        hk]
      by_cases h : gcdSpare t cur <;> simp [h, hsp]

section IncLabel

variable {Q : Nat → Prop} {hf : Nat → Nat} {tid : Nat} {g : GcdArgs} {t : Nat}
  {cur cur₁ cur' : GcdCursor} {s s' : RunState} {pre : List GcdAct} {r : GcdRole} {k : GcdInc}
  {b : Nat}

/-- **The accounting after a retain**: its holders kept, its count of
temporaries up by one exactly for a temporary's retain that lands. -/
theorem GcdInvCore.inc_nS (hI : GcdInvCore Q hf tid g t [] (.idle, cur) s) (ht : t ∈ g.heapOps)
    (hr : cur.rest = pre ++ .inc r k :: cur'.rest) (hpre : GcdAnnots g s pre cur cur₁)
    (hb : cur₁.rcAddr g r = some b)
    (hcur' : cur' = { (if k = .check then cur₁ else cur₁.afterRc g b true r) with rest := cur'.rest })
    (hmine : s'.mine t = s.mine t + (if b = t ∧ k ≠ .check then 1 else 0)) :
    (gcdT g t cur' s').n = (gcdT g t cur s).n +
        (if gcdTmpInc g t cur r cur'.rest ∧ k ≠ .check then 1 else 0) ∧
      (gcdT g t cur' s').S = (gcdT g t cur s).S := by
  have hsh := hpre.shape
  obtain ⟨-, -, hhold₁, -, hresv₁, -, -, -⟩ := hsh.keeps ht
  have hA := hpre.annot
  have hb0 := hsh.rcAddr hb
  have hX := GcdCursor.afterRc_true g cur₁ b r
  have hmem : GcdAct.inc r k ∈ cur.rest := by rw [hr]; simp
  have hst0 : r = .st0 → k ≠ .check → cur.resv = none := fun e1 e2 => by
    cases hv : cur.resv with
    | none => rfl
    | some v =>
      have := hI.resvOnce (fun h => by simp [hv] at h)
      rw [List.any_eq_false] at this
      exact absurd (by rw [GcdAct.st0Land_inc]; simp [e1, e2]) (this _ hmem)
  have hany : cur'.rest.any GcdAct.resvDrop = cur.rest.any GcdAct.resvDrop := by
    rw [hr, List.any_append, List.any_cons]
    have : pre.any GcdAct.resvDrop = false :=
      List.any_eq_false.mpr fun a ha => by rw [(GcdAct.annot_facts (hA a ha)).2.2.2.2.2.2]; nofun
    rw [this]; rfl
  have hresv : cur'.resv = if r = .st0 ∧ k ≠ .check then some b else cur.resv := by
    rw [← hresv₁, hcur']
    by_cases hck : k = .check
    · simp [hck]
    · simp only [hck, ↓reduceIte]
      by_cases hr0 : r = .st0
      · subst hr0; simp [GcdCursor.afterRc, hck]
      · simp only [hr0, false_and, ↓reduceIte]; exact hX.2.2.2.2 hr0
  have key := gcdSpare_inc (t := t) hany hresv hst0 hb0
  have hsp : (if gcdSpare t cur then 1 else 0) ≤ s.mine t := by
    split
    · rename_i h; exact hI.spare_mine h
    · exact Nat.zero_le _
  refine ⟨?_, ?_⟩
  · simp only [gcdT, hmine]
    omega
  · simp only [gcdT]
    rw [← hhold₁, hcur']
    split
    · rfl
    · simp only [gcdHolders, hX.1, hX.2.1]

end IncLabel

theorem GcdCursor.rcAddr_rest (g : GcdArgs) (cur : GcdCursor) (l : List GcdAct) (r : GcdRole) :
    ({ cur with rest := l } : GcdCursor).rcAddr g r = cur.rcAddr g r := by
  cases r <;> rfl

section IncArm

variable {Q : Nat → Prop} {hf : Nat → Nat} {tid : Nat} {g : GcdArgs} {t : Nat}
  {cur cur₁ cur' : GcdCursor} {s s' : RunState} {pre : List GcdAct} {r : GcdRole} {k : GcdInc}
  {W : List Nat} {φ φ' : PhaseR} {Ψ : RetPolicy} {c p : Nat → Nat}

/-- **A retain** (`.inc r k`, after the cut's annotations): the
invariant's core kept; labelled `TempRunS`'s retain arm (`incImm`,
`incStale`, `incCheck`, `incLand`) when it is a temporary's retain of
`t`, else an ordinary own step (another object's, or the exit's retain
of slot 0 made spare). -/
theorem GcdInvCore.arm_inc (hI : GcdInvCore Q hf tid g t W (φ, cur) s) (ht : g.target = some t)
    (hsa : SmallNat g.xa → IsScalar g.a) (hsb : SmallNat g.xb → IsScalar g.b)
    (hR : GcdRoles g cur) (hr : cur.rest = pre ++ .inc r k :: cur'.rest)
    (hpre : GcdAnnots g s pre cur cur₁)
    (hop : GcdActOp A tid hf g W φ c p s s' φ' cur₁ cur' (.inc r k))
    (hown : OwnE_R A Ψ Q Q tid hf W φ c p s s' φ') :
    GcdInvCore Q hf tid g t (s.g.callW W s'.g) (φ', cur') s' ∧
      TempLabel A Ψ Q Q tid hf t PhaseR Unit relOfR (ScalarFillLab A) W φ c p s s' φ'
        (gcdT g t cur s) (gcdT g t cur' s') (GcdStepEv g t s φ' cur cur') := by
  have hW := hI.W_nil
  subst hW
  have htm := GcdArgs.target_mem ht
  obtain ⟨b, hb, hk, hcur'⟩ := hop
  have hsh := hpre.shape
  have hb0 := hsh.rcAddr hb
  have hA := hpre.annot
  have hw : GcdWordOK (pre ++ .inc r k :: cur'.rest) := hr ▸ hI.word
  have hev := GcdStepEv.of_action (g := g) (t := t) (s := s) (φ' := φ') hA rfl hr
  have hne : ∀ q ∈ gcdHolders t cur, q ≠ b := fun q hq =>
    hR.holder_ne hq (GcdCursor.rcAddr_mem hsa hsb hb0)
  have hbt : gcdTmpInc g t cur r cur'.rest → b = t := fun h =>
    Option.some.inj (hb0.symm.trans h.1)
  cases k with
  | imm | skip =>
    obtain ⟨rfl, rfl, hc0, hp1, hE, ⟨o, ho, -⟩, hinc⟩ := hk
    have hseq := hown.idle_seqOwn
    have hpend : s'.g.pend = s.g.pend := hE.2.2.2.2.2.2.2.2
    have hnw : ¬ WriterEdge tid [] s s' :=
      WriterEdge.not_nil_of_writers (by unfold GState.writers; rw [hpend])
    have hcw := WriterEdge.callW_nil_of_not hnw
    have hd' := SeqR.own_disc (Or.inl ⟨rfl, rfl, hseq⟩) hI.disc (fun _ h => h) (fun _ h hn => absurd h hn)
    rw [hcw] at hd' ⊢
    have hmine : s'.mine t = s.mine t + (if b = t then 1 else 0) := by
      rw [hseq.notW_mine hnw]
      by_cases h : b = t
      · subst h; simp [hc0, hp1]
      · simp [hc0, hp1, single_ne (Ne.symm h), h]
    have hnl : ∀ r' l, cur.rest ≠ .inc r' .land :: l := by
      rw [hr]; exact gcd_head_not_land hA fun _ h => by cases h
    have hnl' : ∀ r' l, cur'.rest ≠ .inc r' .land :: l := hw.next_not_land fun _ h => by cases h
    have hk' : ∀ b', s'.g.pend.count (.staleCheck tid b') =
        if gcdOpenChk g cur' = some b' then 1 else 0 := fun b' => by
      have h0 := hI.checks b'
      dsimp only at h0
      rw [gcdOpenChk_none hnl] at h0
      rw [gcdOpenChk_none hnl', hpend, h0]
    have hrel : s'.g.releasers = s.g.releasers :=
      GState.releasers_congr hpend hE.2.2.2.2.1 (by rw [hE.2.2.2.2.2.2.2.1])
    have hraw := hE.2.2.2.2.2.1
    refine ⟨hI.inc_next htm hr hpre hb hcur' hd' (by rw [hmine]; by_cases h : b = t <;> simp [h]) hk' hrel
      (fun blk h1 h2 => ⟨hseq.mineTok_keep h1 (List.mem_append_left _ (hraw ▸ h2)), hraw ▸ h2⟩), ?_⟩
    obtain ⟨hn, hS⟩ := hI.inc_nS (s' := s') htm hr hpre hb hcur' (by rw [hmine]; simp)
    have hi0 : (gcdT g t cur s).inc = false := by simp [gcdT, gcdIncOpen_false hnl]
    have hi1 : (gcdT g t cur' s').inc = false := by simp [gcdT, gcdIncOpen_false hnl']
    rw [hev]
    by_cases hT : gcdTmpInc g t cur r cur'.rest
    · have hbt := hbt hT; subst b
      simp only [hT, ne_eq, reduceCtorEq, not_false_eq_true, and_self, ↓reduceIte] at hn
      simp only [GcdAct.ev, hT, ↓reduceIte, ho]
      rw [TempPh.eq_mk rfl rfl hi0, TempPh.eq_mk hn hS hi1]
      exact .atomic rfl rfl hnw (.incImm hseq hE hc0 hp1 ho)
    · simp only [hT, false_and, ↓reduceIte, Nat.add_zero] at hn
      simp only [GcdAct.ev, hT, ↓reduceIte]
      rw [show gcdT g t cur' s' = gcdT g t cur s by
        rw [TempPh.eq_mk hn hS hi1, TempPh.eq_mk rfl rfl hi0]]
      exact .own rfl rfl hnw hseq (by simp only [hc0, gcdT]; omega) hi0 fun q hq =>
        ⟨hc0 q, by rw [hp1, single_ne (hne q hq)], hinc.heap_ne (hne q hq)⟩
  | stale =>
    obtain ⟨rfl, rfl, hc0, hp1, hS⟩ := hk
    have hseq := hown.idle_seqOwn
    have hpend : s'.g.pend = s.g.pend := hS.facts.2.2.2.2.2.2.2.2
    have hnw : ¬ WriterEdge tid [] s s' := WriterEdge.not_nil_of_writers hS.writers
    have hcw := WriterEdge.callW_nil_of_not hnw
    have hd' := SeqR.own_disc (Or.inl ⟨rfl, rfl, hseq⟩) hI.disc (fun _ h => h) (fun _ h hn => absurd h hn)
    rw [hcw] at hd' ⊢
    have hmine : s'.mine t = s.mine t + (if b = t then 1 else 0) := by
      rw [hseq.notW_mine hnw]
      by_cases h : b = t
      · subst h; simp [hc0, hp1]
      · simp [hc0, hp1, single_ne (Ne.symm h), h]
    have hnl : ∀ r' l, cur.rest ≠ .inc r' .land :: l := by
      rw [hr]; exact gcd_head_not_land hA fun _ h => by cases h
    have hnl' : ∀ r' l, cur'.rest ≠ .inc r' .land :: l := hw.next_not_land fun _ h => by cases h
    have hk' : ∀ b', s'.g.pend.count (.staleCheck tid b') =
        if gcdOpenChk g cur' = some b' then 1 else 0 := fun b' => by
      have h0 := hI.checks b'
      dsimp only at h0
      rw [gcdOpenChk_none hnl] at h0
      rw [gcdOpenChk_none hnl', hpend, h0]
    have hraw := hS.facts.2.2.2.2.2.1
    refine ⟨hI.inc_next htm hr hpre hb hcur' hd' (by rw [hmine]; by_cases h : b = t <;> simp [h]) hk' hS.releasers
      (fun blk h1 h2 => ⟨hseq.mineTok_keep h1 (List.mem_append_left _ (hraw ▸ h2)), hraw ▸ h2⟩), ?_⟩
    obtain ⟨hn, hS'⟩ := hI.inc_nS (s' := s') htm hr hpre hb hcur' (by rw [hmine]; simp)
    have hi0 : (gcdT g t cur s).inc = false := by simp [gcdT, gcdIncOpen_false hnl]
    have hi1 : (gcdT g t cur' s').inc = false := by simp [gcdT, gcdIncOpen_false hnl']
    rw [hev]
    by_cases hT : gcdTmpInc g t cur r cur'.rest
    · have hbt := hbt hT; subst b
      simp only [hT, ne_eq, reduceCtorEq, not_false_eq_true, and_self, ↓reduceIte] at hn
      simp only [GcdAct.ev, hT, ↓reduceIte]
      rw [TempPh.eq_mk rfl rfl hi0, TempPh.eq_mk hn hS' hi1]
      exact .atomic rfl rfl hnw (.incStale hseq hS hc0 hp1)
    · simp only [hT, false_and, ↓reduceIte, Nat.add_zero] at hn
      simp only [GcdAct.ev, hT, ↓reduceIte]
      rw [show gcdT g t cur' s' = gcdT g t cur s by
        rw [TempPh.eq_mk hn hS' hi1, TempPh.eq_mk rfl rfl hi0]]
      exact .own rfl rfl hnw hseq (by simp only [hc0, gcdT]; omega) hi0 fun q hq =>
        ⟨hc0 q, by rw [hp1, single_ne (hne q hq)], by rw [hS.heap_eq]⟩
  | check =>
    obtain ⟨rfl, rfl, hP, hrec⟩ := hk
    have hseq := hown.idle_seqOwn
    have hwr : s'.g.writers = s.g.writers := by
      unfold GState.writers; rw [hrec]; exact List.filterMap_cons_none rfl
    have hnw : ¬ WriterEdge tid [] s s' := WriterEdge.not_nil_of_writers hwr
    have hcw := WriterEdge.callW_nil_of_not hnw
    have hd' := SeqR.own_disc (Or.inl ⟨rfl, rfl, hseq⟩) hI.disc (fun _ h => h) (fun _ h hn => absurd h hn)
    rw [hcw] at hd' ⊢
    obtain ⟨rfl, rfl⟩ := hP.check_cp hrec
    have hframe := (hP.check_frame hrec).1
    have hmine : s'.mine t = s.mine t + (if b = t ∧ GcdInc.check ≠ .check then 1 else 0) := by
      rw [hseq.notW_mine hnw]; simp
    have hnl : ∀ r' l, cur.rest ≠ .inc r' .land :: l := by
      rw [hr]; exact gcd_head_not_land hA fun _ h => by cases h
    obtain ⟨l, hl⟩ : ∃ l, cur'.rest = .inc r .land :: l := by
      have := hw.chk pre r cur'.rest rfl
      match h : cur'.rest, this with
      | y :: l, h' => cases h'; exact ⟨l, rfl⟩
    have hrc' : cur'.rcAddr g r = some b := by
      rw [hcur']; simp only [↓reduceIte, GcdCursor.rcAddr_rest]; exact hb
    have hchk' : gcdOpenChk g cur' = some b := by
      unfold gcdOpenChk; rw [hl]; exact hrc'
    have hk' : ∀ b', s'.g.pend.count (.staleCheck tid b') =
        if gcdOpenChk g cur' = some b' then 1 else 0 := fun b' => by
      have h0 := hI.checks b'
      dsimp only at h0
      rw [gcdOpenChk_none hnl] at h0
      rw [hchk', hrec, List.count_cons, h0]
      by_cases hb' : b = b'
      · subst hb'; simp
      · simp [hb']
    have hrel : s'.g.releasers = s.g.releasers := by
      apply GState.releasers_of_pendRel _ (by rw [hframe]) (by rw [hframe])
      rw [hrec]; exact List.filterMap_cons_none rfl
    have hraw : s'.g.raw = s.g.raw := by rw [hframe]
    refine ⟨hI.inc_next htm hr hpre hb hcur' hd' (by rw [hmine]; simp) hk' hrel
      (fun blk h1 h2 => ⟨hseq.mineTok_keep h1 (List.mem_append_left _ (hraw ▸ h2)), hraw ▸ h2⟩), ?_⟩
    obtain ⟨hn, hS⟩ := hI.inc_nS htm hr hpre hb hcur' (by rw [hmine])
    simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte, Nat.add_zero] at hn
    have hi0 : (gcdT g t cur s).inc = false := by simp [gcdT, gcdIncOpen_false hnl]
    rw [hev]
    simp only [GcdAct.ev]
    by_cases hT : b = t ∧ (r ≠ .st0 ∨ l.any GcdAct.resvDrop = true)
    · obtain ⟨hbt, hT⟩ := hT
      subst b
      have hi1 : (gcdT g t cur' s').inc = true := by
        simp only [gcdT, decide_eq_true_eq]; exact ⟨r, l, hl, hrc', hT⟩
      rw [TempPh.eq_mk rfl rfl hi0, TempPh.eq_mk hn hS hi1]
      exact .atomic rfl rfl hnw (.incCheck hseq hP hrec)
    · have hi1 : (gcdT g t cur' s').inc = false := by
        simp only [gcdT, decide_eq_false_iff_not]
        rintro ⟨r', l', hl', hrt, h'⟩
        rw [hl] at hl'; cases hl'
        rw [hrc'] at hrt; cases hrt
        exact hT ⟨rfl, h'⟩
      rw [show gcdT g t cur' s' = gcdT g t cur s by
        rw [TempPh.eq_mk hn hS hi1, TempPh.eq_mk rfl rfl hi0]]
      exact .own rfl rfl hnw hseq (by simp only [gcdT]; omega) hi0 fun q _ =>
        ⟨rfl, rfl, by rw [hframe]⟩
  | land =>
    obtain ⟨rfl, rfl, hc0, hp1, hL⟩ := hk
    have hp0 : pre = [] := hw.land_pre hA
    subst hp0
    have e₁ : cur₁ = cur := hpre
    have hseq := hown.idle_seqOwn
    have hnw : ¬ WriterEdge tid [] s s' := WriterEdge.not_nil_of_writers hL.writers
    have hcw := WriterEdge.callW_nil_of_not hnw
    have hd' := SeqR.own_disc (Or.inl ⟨rfl, rfl, hseq⟩) hI.disc (fun _ h => h) (fun _ h hn => absurd h hn)
    rw [hcw] at hd' ⊢
    have hmine : s'.mine t = s.mine t + (if b = t then 1 else 0) := by
      rw [hseq.notW_mine hnw]
      by_cases h : b = t
      · subst h; simp [hc0, hp1]
      · simp [hc0, hp1, single_ne (Ne.symm h), h]
    have hnl' : ∀ r' l, cur'.rest ≠ .inc r' .land :: l := hw.next_not_land fun _ h => by cases h
    have hchk : gcdOpenChk g cur = some b := by
      unfold gcdOpenChk; rw [hr]; exact hb0
    have hk' : ∀ b', s'.g.pend.count (.staleCheck tid b') =
        if gcdOpenChk g cur' = some b' then 1 else 0 := fun b' => by
      have h0 := hI.checks b'
      dsimp only at h0
      rw [hchk] at h0
      rw [gcdOpenChk_none hnl', hL.facts.2.2.2.2.2.2.2.2.2]
      by_cases hb' : b = b'
      · subst hb'; simp [h0]
      · rw [List.count_erase_of_ne (fun e => hb' (by cases e; rfl)), h0]; simp [hb']
    have hraw := hL.facts.2.2.2.2.2.2.1
    refine ⟨hI.inc_next htm hr hpre hb hcur' hd' (by rw [hmine]; by_cases h : b = t <;> simp [h]) hk' hL.releasers
      (fun blk h1 h2 => ⟨hseq.mineTok_keep h1 (List.mem_append_left _ (hraw ▸ h2)), hraw ▸ h2⟩), ?_⟩
    obtain ⟨hn, hS⟩ := hI.inc_nS (s' := s') htm hr hpre hb hcur' (by rw [hmine]; simp)
    have hi1 : (gcdT g t cur' s').inc = false := by simp [gcdT, gcdIncOpen_false hnl']
    have hopen : gcdIncOpen g t cur ↔ gcdTmpInc g t cur r cur'.rest := by
      constructor
      · rintro ⟨r', l', hl', h1, h2⟩
        rw [hr] at hl'; cases hl'; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨r, cur'.rest, hr, h1, h2⟩
    rw [hev]
    by_cases hT : gcdTmpInc g t cur r cur'.rest
    · have hbt := hbt hT; subst b
      simp only [hT, ne_eq, reduceCtorEq, not_false_eq_true, and_self, ↓reduceIte] at hn
      simp only [GcdAct.ev, hT, ↓reduceIte]
      have hi0 : (gcdT g t cur s).inc = true := by simp [gcdT, hopen.mpr hT]
      rw [TempPh.eq_mk rfl rfl hi0, TempPh.eq_mk hn hS hi1]
      exact .atomic rfl rfl hnw (.incLand hseq hL hc0 hp1)
    · simp only [hT, false_and, ↓reduceIte, Nat.add_zero] at hn
      simp only [GcdAct.ev, hT, ↓reduceIte]
      have hi0 : (gcdT g t cur s).inc = false := by
        simp only [gcdT, decide_eq_false_iff_not]; exact fun h => hT (hopen.mp h)
      rw [show gcdT g t cur' s' = gcdT g t cur s by
        rw [TempPh.eq_mk hn hS hi1, TempPh.eq_mk rfl rfl hi0]]
      exact .own rfl rfl hnw hseq (by simp only [hc0, gcdT]; omega) hi0 fun q hq =>
        ⟨hc0 q, by rw [hp1, single_ne (hne q hq)], hL.facts.1 q (hne q hq)⟩

end IncArm

/-! ## Drops -/

theorem gcdCnt_x (t : Nat) (cur : GcdCursor) (o : Option Nat) :
    gcdCnt t { cur with x := o } = gcdCnt t cur - gcdIs t cur.x + gcdIs t o := by
  simp only [gcdCnt, gcdZeroRef]; omega

theorem gcdCnt_quot (t : Nat) (cur : GcdCursor) (o : Option Nat) :
    gcdCnt t { cur with quot := o } = gcdCnt t cur - gcdIs t cur.quot + gcdIs t o := by
  simp only [gcdCnt, gcdZeroRef]; omega

theorem gcdCnt_fin0 (t : Nat) (cur : GcdCursor) (o : Option Nat) :
    gcdCnt t { cur with fin0 := o } = gcdCnt t cur - gcdIs t cur.fin0 + gcdIs t o := by
  simp only [gcdCnt, gcdZeroRef]; omega

theorem GcdAct.divW_dec (r : GcdRole) (k : GcdDec) :
    (GcdAct.dec r k).divW = if r = .divY ∧ k ≠ .relLand then -1 else 0 := by
  cases r <;> cases k <;> rfl

theorem GcdCursor.afterRc_false (g : GcdArgs) (cur : GcdCursor) (b : Nat) (r : GcdRole) :
    (cur.afterRc g b false r).st = cur.st ∧ (cur.afterRc g b false r).res = cur.res ∧
      (cur.afterRc g b false r).zero = cur.zero ∧ (cur.afterRc g b false r).y = cur.y ∧
      (r ≠ .resv → (cur.afterRc g b false r).resv = cur.resv) := by
  cases r <;> simp [GcdCursor.afterRc]

/-- A role's binding is a reference the cursor binds. -/
theorem GcdCursor.role_mem {g : GcdArgs} {cur : GcdCursor} {r : GcdRole} {b : Nat}
    (hb : cur.role r = some b) : b ∈ cur.refs g := by
  cases r with
  | st0 =>
    simp only [GcdCursor.role] at hb
    split at hb <;> cases hb
    rename_i q f₀ f₁ e
    simp [GcdCursor.refs, e]
  | _ => simp_all [GcdCursor.role, GcdCursor.refs]

/-- The spare reference after a drop is the one before it: a drop of the
reservation is its box drop, before which nothing is spare. -/
theorem gcdSpare_dec {t : Nat} {r : GcdRole} {k : GcdDec} {cur cur' : GcdCursor}
    {pre : List GcdAct} (hpre : ∀ a ∈ pre, a.annot = true)
    (hr : cur.rest = pre ++ .dec r k :: cur'.rest)
    (hresv : r ≠ .resv → cur'.resv = cur.resv)
    (hrl : r = .resv → k ≠ .relCheck → cur'.resv = none)
    (hrl' : r = .resv → k = .relCheck → cur'.rest.any GcdAct.resvDrop = true) :
    gcdSpare t cur' ↔ gcdSpare t cur := by
  have hany : cur.rest.any GcdAct.resvDrop =
      ((GcdAct.dec r k).resvDrop || cur'.rest.any GcdAct.resvDrop) := by
    rw [hr, List.any_append, List.any_cons]
    have : pre.any GcdAct.resvDrop = false :=
      List.any_eq_false.mpr fun a ha => by rw [(GcdAct.annot_facts (hpre a ha)).2.2.2.2.2.2]; nofun
    rw [this]; rfl
  by_cases h : r = .resv
  · subst h
    have h1 : ¬ gcdSpare t cur := fun h' => by
      have := h'.2; rw [hany] at this; simp [GcdAct.resvDrop] at this
    simp only [h1, iff_false]
    rintro ⟨h2, h3⟩
    by_cases hk : k = .relCheck
    · rw [hrl' rfl hk] at h3; cases h3
    · rw [hrl rfl hk] at h2; cases h2
  · have : (GcdAct.dec r k).resvDrop = false := by cases r <;> simp_all [GcdAct.resvDrop]
    simp only [gcdSpare, hresv h, hany, this, Bool.false_or]

section Dec

variable {Q : Nat → Prop} {hf : Nat → Nat} {tid : Nat} {g : GcdArgs} {t : Nat}
  {cur cur₁ cur' : GcdCursor} {s s' : RunState} {pre : List GcdAct} {r : GcdRole} {k : GcdDec}
  {b : Nat}

/-- **A drop of `t` is of one of the call's references beyond the spare
one**: its binding (or the divisor's outstanding retain) and, when the
reservation is spare, the reservation's. -/
theorem GcdInvCore.drop_mine {W : List Nat} (hI : GcdInvCore Q hf tid g t W (.idle, cur) s)
    (hr : cur.rest = pre ++ .dec r k :: cur₁.rest) (hpre : ∀ a ∈ pre, a.annot = true)
    (hk : k ≠ .relLand) (hb : cur.role r = some t) :
    (if gcdSpare t cur then 1 else 0) + 1 ≤ s.mine t := by
  have hc := hI.count
  simp only [gcdRelOpen_idle, ↓reduceIte] at hc
  have hmem : GcdAct.dec r k ∈ cur.rest := by rw [hr]; simp
  have hw : 0 ≤ gcdDY cur₁.rest := hI.word.winNeg (pre ++ [.dec r k]) _ (by rw [hr]; simp)
  have hY : 0 ≤ (if cur.y = some t then gcdDY cur.rest else 0) := by
    split
    · exact hI.word.winNeg [] _ rfl
    · exact Int.le_refl 0
  have hsp : gcdSpare t cur → gcdIs t cur.resv = 1 := fun h => by simp [gcdIs, h.1]
  have hn := fun o => gcdIs_nonneg t o
  have := hn cur.ra; have := hn cur.rb; have := hn cur.x; have := hn cur.y; have := hn cur.ltZero
  have := hn cur.quot; have := hn cur.rem; have := hn cur.fin0; have := hn (gcdZeroRef cur)
  have := hn cur.resv
  unfold gcdCnt at hc
  rcases hI.word.decRole r k hmem with rfl | rfl | rfl | rfl | rfl
  · have h1 : gcdIs t cur.x = 1 := by simp [gcdIs, GcdCursor.role] at hb ⊢; exact hb
    by_cases h : gcdSpare t cur <;> simp only [h, ↓reduceIte] <;> (try have := hsp h) <;> omega
  · have hy : cur.y = some t := hb
    have hdy : gcdDY cur.rest = 1 + gcdDY cur₁.rest := by
      rw [hr, gcdDY_append_of (fun a ha => (GcdAct.annot_facts (hpre a ha)).2.2.2.1),
        gcdW_quiet (fun a ha => (GcdAct.annot_facts (hpre a ha)).2.2.2.2.1),
        gcdDY_cons_of (by rfl), GcdAct.divW_dec]
      simp [hk]
    simp only [hy, ↓reduceIte, hdy, gcdIs_some] at hc
    by_cases h : gcdSpare t cur <;> simp only [h, ↓reduceIte] <;> (try have := hsp h) <;> omega
  · have h1 : gcdIs t cur.quot = 1 := by simp [gcdIs, GcdCursor.role] at hb ⊢; exact hb
    by_cases h : gcdSpare t cur <;> simp only [h, ↓reduceIte] <;> (try have := hsp h) <;> omega
  · have h1 : gcdIs t cur.fin0 = 1 := by simp [gcdIs, GcdCursor.role] at hb ⊢; exact hb
    by_cases h : gcdSpare t cur <;> simp only [h, ↓reduceIte] <;> (try have := hsp h) <;> omega
  · have h1 : gcdIs t cur.resv = 1 := by simp [gcdIs, GcdCursor.role] at hb ⊢; exact hb
    have h : ¬ gcdSpare t cur := fun h => by
      have := h.2; rw [List.any_eq_false] at this
      exact this _ hmem (by simp [GcdAct.resvDrop])
    simp only [h, ↓reduceIte]; omega

end Dec

theorem GcdCursor.role_rest (cur : GcdCursor) (l : List GcdAct) (r : GcdRole) :
    ({ cur with rest := l } : GcdCursor).role r = cur.role r := by
  cases r <;> rfl

section DecNext

variable {Q : Nat → Prop} {hf : Nat → Nat} {tid : Nat} {g : GcdArgs} {t : Nat}
  {cur cur₁ cur' : GcdCursor} {s s' : RunState} {pre : List GcdAct} {r : GcdRole} {k : GcdDec}
  {b : Nat} {φ' : PhaseR} {rcT : Int}

/-- **The invariant after a drop at an idle cut** (`.dec r k`, `k` a whole
or freeing drop or a split release's check, after the cut's
annotations): given the discipline, the count of `t` down by the drop of
`t`, the checks and tokens kept, the releasers kept when no release
opens. -/
theorem GcdInvCore.dec_next (hI : GcdInvCore Q hf tid g t [] (.idle, cur) s) (ht : t ∈ g.heapOps)
    (hr : cur.rest = pre ++ .dec r k :: cur'.rest) (hpre : GcdAnnots g s pre cur cur₁)
    (hkl : k ≠ .relLand) (hb : cur₁.role r = some b)
    (hcur' : cur' = { (if k = .relCheck then cur₁ else cur₁.afterRc g b false r) with rest := cur'.rest })
    (hφ' : φ' = if k = .relCheck then .rel b rcT (decide (g.target = some b)) else .idle)
    (hd' : DisciplineS Q (fun _ => False) hf [] s')
    (hmine : (s'.mine t : Int) = s.mine t - (if b = t then 1 else 0))
    (hk : ∀ b', s'.g.pend.count (.staleCheck tid b') = s.g.pend.count (.staleCheck tid b'))
    (hrel : φ' = .idle → s'.g.releasers = s.g.releasers)
    (hraw : ∀ blk, s.mineTok blk → blk ∈ s.g.raw → s'.mineTok blk ∧ blk ∈ s'.g.raw) :
    GcdInvCore Q hf tid g t [] (φ', cur') s' := by
  have hsh := hpre.shape
  obtain ⟨-, hcnt₁, -, hy₁, hresv₁, hst₁, hblk₁, -⟩ := hsh.keeps ht
  have hA := hpre.annot
  have hw : GcdWordOK (pre ++ .dec r k :: cur'.rest) := hr ▸ hI.word
  have hX := GcdCursor.afterRc_false g cur₁ b r
  have hmem : GcdAct.dec r k ∈ cur.rest := by rw [hr]; simp
  have hrole := hI.word.decRole r k hmem
  have hb0 : cur.role r = some b := by
    rw [← hsh.role (by rcases hrole with rfl | rfl | rfl | rfl | rfl <;> nofun)
      (by rcases hrole with rfl | rfl | rfl | rfl | rfl <;> nofun)]; exact hb
  have hy' : cur'.y = cur.y := by
    rw [hcur', ← hy₁]; split
    · rfl
    · exact hX.2.2.2.1
  have hst' : cur'.st = cur₁.st := by rw [hcur']; split; rfl; exact hX.1
  have hres' : cur'.res = cur₁.res := by rw [hcur']; split; rfl; exact hX.2.1
  have hblk' : cur'.rawBlocks = cur.rawBlocks := by
    rw [← hblk₁]
    have hz : cur'.zero = cur₁.zero := by rw [hcur']; split; rfl; exact hX.2.2.1
    simp only [GcdCursor.rawBlocks, hst', hres', hz]
  have hcnt : gcdCnt t cur' =
      gcdCnt t cur - (if b = t ∧ k ≠ .relCheck ∧ r ≠ .divY then 1 else 0) := by
    rw [hcur', gcdCnt_rest, ← hcnt₁]
    by_cases hck : k = .relCheck
    · simp [hck]
    · simp only [hck, ↓reduceIte]
      have hb1 : cur₁.role r = some b := hb
      rcases hrole with rfl | rfl | rfl | rfl | rfl
      · simp only [GcdCursor.role] at hb1
        simp only [GcdCursor.afterRc, Bool.false_eq_true, ↓reduceIte, gcdCnt_x, hb1, gcdIs_none,
          gcdIs_some]
        by_cases hbt : b = t <;> simp [hbt, hck]
      · simp [GcdCursor.afterRc]
      · simp only [GcdCursor.role] at hb1
        simp only [GcdCursor.afterRc, Bool.false_eq_true, ↓reduceIte, gcdCnt_quot, hb1, gcdIs_none,
          gcdIs_some]
        by_cases hbt : b = t <;> simp [hbt, hck]
      · simp only [GcdCursor.role] at hb1
        simp only [GcdCursor.afterRc, Bool.false_eq_true, ↓reduceIte, gcdCnt_fin0, hb1, gcdIs_none,
          gcdIs_some]
        by_cases hbt : b = t <;> simp [hbt, hck]
      · simp only [GcdCursor.role] at hb1
        simp only [GcdCursor.afterRc, Bool.false_eq_true, ↓reduceIte, gcdCnt_resv, hb1, gcdIs_none,
          gcdIs_some]
        by_cases hbt : b = t <;> simp [hbt, hck]
  have hdy : gcdDY cur.rest = (if r = .divY then 1 else 0) + gcdDY cur'.rest := by
    rw [hr, gcdDY_append_of (fun a ha => (GcdAct.annot_facts (hA a ha)).2.2.2.1),
      gcdW_quiet (fun a ha => (GcdAct.annot_facts (hA a ha)).2.2.2.2.1),
      gcdDY_cons_of (by rfl), GcdAct.divW_dec]
    simp only [hkl, ne_eq, not_false_eq_true, and_true]
    split <;> omega
  have hyb : r = .divY → cur.y = some b := fun e => by subst e; exact hb0
  -- the release opened
  have hnext : k = .relCheck → ∃ l, cur'.rest = .dec r .relLand :: l := fun e => by
    subst e
    have := hw.rel pre r cur'.rest rfl
    match h : cur'.rest, this with
    | y :: l, h' => cases h'; exact ⟨l, rfl⟩
  have hro : gcdRelOpen t φ' cur' ↔ (k = .relCheck ∧ b = t ∧ r ≠ .divY) := by
    by_cases hck : k = .relCheck
    · obtain ⟨l, hl⟩ := hnext hck
      simp only [hck, ↓reduceIte] at hφ'
      subst hφ'
      constructor
      · rintro ⟨⟨_, _, e⟩, r', l', hr', e'⟩
        cases e; rw [hl] at e'; cases e'
        exact ⟨hck, rfl, hr'⟩
      · rintro ⟨-, rfl, hr'⟩
        exact ⟨⟨_, _, rfl⟩, r, l, hr', hl⟩
    · simp only [hck, ↓reduceIte] at hφ'
      subst hφ'
      simp [gcdRelOpen_idle, hck]
  have hc := hI.count
  simp only [gcdRelOpen_idle, ↓reduceIte] at hc
  obtain ⟨hstL, hresL, hone⟩ := hI.stage_keep hr hpre rfl rfl hst' hres'
  have hnl' : k ≠ .relCheck → ∀ r' l, cur'.rest ≠ .inc r' .land :: l :=
    fun _ => hw.next_not_land fun _ h => by cases h
  have hchk' : gcdOpenChk g cur' = none := by
    by_cases hck : k = .relCheck
    · obtain ⟨l, hl⟩ := hnext hck
      unfold gcdOpenChk; rw [hl]
    · exact gcdOpenChk_none (hnl' hck)
  have hchk : gcdOpenChk g cur = none := by
    apply gcdOpenChk_none; rw [hr]; exact gcd_head_not_land hA fun _ h => by cases h
  refine ⟨hd', rfl, hI.scalar, hw.after, ?_, fun b' => ?_, ?_, fun b' rcT' tg he => ?_,
    fun blk hb' => ?_, fun hn => ?_, hstL, hresL, hone⟩
  · -- the count
    have hro' : (if gcdRelOpen t φ' cur' then (1 : Int) else 0) =
        if k = .relCheck ∧ b = t ∧ r ≠ .divY then 1 else 0 := by
      by_cases h : gcdRelOpen t φ' cur'
      · have h' := hro.mp h
        rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true h')]
      · have h' : ¬ (k = .relCheck ∧ b = t ∧ r ≠ .divY) := fun h' => h (hro.mpr h')
        simp only [h, h', ↓reduceIte]
    show (s'.mine t : Int) = gcdCnt t cur' + (if cur'.y = some t then gcdDY cur'.rest else 0) -
      (if gcdRelOpen t φ' cur' then 1 else 0)
    rw [hro', hy', hcnt, hmine]
    rw [hdy] at hc
    by_cases hyt : cur.y = some t
    · simp only [hyt, ↓reduceIte] at hc ⊢
      by_cases hrd : r = .divY
      · have := hyb hrd; rw [hyt] at this; cases this
        simp only [hrd, ↓reduceIte] at hc ⊢
        by_cases hck : k = .relCheck <;> simp [hck] <;> omega
      · simp only [hrd, ↓reduceIte] at hc ⊢
        by_cases hbt : b = t <;> by_cases hck : k = .relCheck <;> simp [hbt, hck, hrd] <;> omega
    · simp only [hyt, ↓reduceIte] at hc ⊢
      by_cases hrd : r = .divY
      · have hbt : b ≠ t := fun e => hyt (e ▸ hyb hrd)
        simp [hbt, hrd] at hc ⊢; omega
      · by_cases hbt : b = t <;> by_cases hck : k = .relCheck <;> simp [hbt, hck, hrd] at hc ⊢ <;>
          omega
  · show s'.g.pend.count _ = if gcdOpenChk g cur' = some b' then 1 else 0
    rw [hk, hchk']
    have h0 := hI.checks b'
    dsimp only at h0
    rw [hchk] at h0
    exact h0
  · by_cases hck : k = .relCheck
    · simp only [hck, ↓reduceIte] at hφ'; subst hφ'; trivial
    · simp only [hck, ↓reduceIte] at hφ'
      have := hrel hφ'
      subst hφ'
      exact DecRelInv.idle_of this hI.rel
  · by_cases hck : k = .relCheck
    · simp only [hck, ↓reduceIte] at hφ'
      rw [hφ'] at he; cases he
      obtain ⟨l, hl⟩ := hnext hck
      refine ⟨r, l, hl, ?_, rfl⟩
      rw [hcur']; simp only [hck, ↓reduceIte, GcdCursor.role_rest]; exact hb
    · simp only [hck, ↓reduceIte] at hφ'
      rw [hφ'] at he; cases he
  · rw [hblk'] at hb'
    obtain ⟨h1, h2⟩ := hI.retired blk hb'
    exact hraw blk h1 h2
  · rw [List.any_eq_false]
    intro a ha hl
    have hrv : cur'.resv = cur.resv ∨ cur'.resv = none := by
      rw [← hresv₁, hcur']; split
      · exact .inl rfl
      · by_cases hrr : r = .resv
        · subst hrr; exact .inr rfl
        · exact .inl (hX.2.2.2.2 hrr)
    rcases hrv with hrv | hrv
    · rw [hrv] at hn
      have := hI.resvOnce hn
      rw [List.any_eq_false] at this
      exact this a (by rw [hr]; simp [ha]) hl
    · exact hn hrv

end DecNext

/-- A release's landing at a cut has no annotation before it. -/
theorem GcdWordOK.relLand_pre {pre l : List GcdAct} {r : GcdRole}
    (h : GcdWordOK (pre ++ .dec r .relLand :: l)) (hpre : ∀ a ∈ pre, a.annot = true) : pre = [] := by
  rcases List.eq_nil_or_concat pre with e | ⟨p, x, e⟩
  · exact e
  · subst e
    have := h.relLand p x r l (by simp)
    have := hpre x (by simp)
    subst_vars; cases this

section DecT

variable {Q : Nat → Prop} {hf : Nat → Nat} {tid : Nat} {g : GcdArgs} {t : Nat}
  {cur cur₁ cur' : GcdCursor} {s s' : RunState} {pre : List GcdAct} {r : GcdRole} {k : GcdDec}
  {b : Nat} {φ : PhaseR}

/-- **The accounting's holders, open retain and spare reference after a
drop**: all kept, no retain open before or after. -/
theorem GcdInvCore.dec_T {W : List Nat} (hI : GcdInvCore Q hf tid g t W (φ, cur) s)
    (ht : t ∈ g.heapOps)
    (hr : cur.rest = pre ++ .dec r k :: cur'.rest) (hpre : GcdAnnots g s pre cur cur₁)
    (hcur' : cur' = { (if k = .relCheck then cur₁ else cur₁.afterRc g b false r) with rest := cur'.rest }) :
    (gcdT g t cur' s').S = (gcdT g t cur s).S ∧ (gcdT g t cur s).inc = false ∧
      (gcdT g t cur' s').inc = false ∧ (gcdSpare t cur' ↔ gcdSpare t cur) := by
  have hsh := hpre.shape
  obtain ⟨-, -, hhold₁, -, hresv₁, -, -, -⟩ := hsh.keeps ht
  have hA := hpre.annot
  have hw : GcdWordOK (pre ++ .dec r k :: cur'.rest) := hr ▸ hI.word
  have hX := GcdCursor.afterRc_false g cur₁ b r
  have hnl : ∀ r' l, cur.rest ≠ .inc r' .land :: l := by
    rw [hr]; exact gcd_head_not_land hA fun _ h => by cases h
  have hnl' : ∀ r' l, cur'.rest ≠ .inc r' .land :: l := hw.next_not_land fun _ h => by cases h
  refine ⟨?_, by simp [gcdT, gcdIncOpen_false hnl], by simp [gcdT, gcdIncOpen_false hnl'], ?_⟩
  · simp only [gcdT]
    rw [← hhold₁, hcur']
    split
    · rfl
    · simp only [gcdHolders, hX.1, hX.2.1]
  · refine gcdSpare_dec hA hr (fun h => ?_) (fun h hk => ?_) (fun h hk => ?_)
    · rw [← hresv₁, hcur']; split
      · rfl
      · exact hX.2.2.2.2 h
    · subst h; rw [hcur']; simp [hk, GcdCursor.afterRc]
    · subst h hk
      have := hw.rel pre .resv cur'.rest rfl
      match e : cur'.rest, this with
      | y :: l, h' => cases h'; simp [GcdAct.resvDrop]

end DecT

/-- From a childless root nothing but the root is reachable. -/
theorem Reachable.eq_of_refs_nil {H : LeanHeap} {a c : Nat} {o : Obj} (ha : H a = some o)
    (hr : o.2.refs = []) (h : Reachable H (· = a) c) : c = a := by
  induction h with
  | root h => exact h
  | edge _ hb hm ih =>
    subst ih; rw [ha] at hb; cases hb; rw [hr] at hm; cases hm

/-- The count after a drop's binding ends (`afterRc` on a drop). -/
theorem gcdCnt_afterRc_false {g : GcdArgs} {t b : Nat} {cur : GcdCursor} {r : GcdRole}
    (hrole : r = .divX ∨ r = .divY ∨ r = .quot ∨ r = .fin0 ∨ r = .resv)
    (hb : cur.role r = some b) :
    gcdCnt t (cur.afterRc g b false r) = gcdCnt t cur - (if b = t ∧ r ≠ .divY then 1 else 0) := by
  rcases hrole with rfl | rfl | rfl | rfl | rfl <;> simp only [GcdCursor.role] at hb
  · simp only [GcdCursor.afterRc, Bool.false_eq_true, ↓reduceIte, gcdCnt_x, hb, gcdIs_none, gcdIs_some]
    by_cases hbt : b = t <;> simp [hbt]
  · simp [GcdCursor.afterRc]
  · simp only [GcdCursor.afterRc, Bool.false_eq_true, ↓reduceIte, gcdCnt_quot, hb, gcdIs_none,
      gcdIs_some]
    by_cases hbt : b = t <;> simp [hbt]
  · simp only [GcdCursor.afterRc, Bool.false_eq_true, ↓reduceIte, gcdCnt_fin0, hb, gcdIs_none,
      gcdIs_some]
    by_cases hbt : b = t <;> simp [hbt]
  · simp only [GcdCursor.afterRc, Bool.false_eq_true, ↓reduceIte, gcdCnt_resv, hb, gcdIs_none,
      gcdIs_some]
    by_cases hbt : b = t <;> simp [hbt]

section DecArm

variable {Q : Nat → Prop} {hf : Nat → Nat} {tid : Nat} {g : GcdArgs} {t : Nat}
  {cur cur₁ cur' : GcdCursor} {s s' : RunState} {pre : List GcdAct} {r : GcdRole} {k : GcdDec}
  {W : List Nat} {φ φ' : PhaseR} {Ψ : RetPolicy} {c p : Nat → Nat}

/-- **A drop** (`.dec r k`, after the cut's annotations): the invariant's
core kept; a whole drop of `t` labelled `TempRunS`'s `dec`, a split
release's check and landing `TempLabel.relCheck` (tagged exactly on `t`)
and `relLand`, any other drop an ordinary own step. A freeing drop of `t`
is impossible: `t` is the caller's (`Q t`), present after every own
step (`DisciplineS.present`). -/
theorem GcdInvCore.arm_dec (hI : GcdInvCore Q hf tid g t W (φ, cur) s) (ht : g.target = some t)
    (hQ : Q t) (hR : GcdRoles g cur) (hr : cur.rest = pre ++ .dec r k :: cur'.rest)
    (hpre : GcdAnnots g s pre cur cur₁)
    (hop : GcdActOp A tid hf g W φ c p s s' φ' cur₁ cur' (.dec r k))
    (hown : OwnE_R A Ψ Q Q tid hf W φ c p s s' φ') :
    GcdInvCore Q hf tid g t (s.g.callW W s'.g) (φ', cur') s' ∧
      TempLabel A Ψ Q Q tid hf t PhaseR Unit relOfR (ScalarFillLab A) W φ c p s s' φ'
        (gcdT g t cur s) (gcdT g t cur' s') (GcdStepEv g t s φ' cur cur') := by
  have hW := hI.W_nil
  subst hW
  have htm := GcdArgs.target_mem ht
  obtain ⟨b, hb, hk, hcur'⟩ := hop
  have hsh := hpre.shape
  have hA := hpre.annot
  have hw : GcdWordOK (pre ++ .dec r k :: cur'.rest) := hr ▸ hI.word
  have hev := GcdStepEv.of_action (g := g) (t := t) (s := s) (φ' := φ') hA rfl hr
  have hmem : GcdAct.dec r k ∈ cur.rest := by rw [hr]; simp
  have hrole := hI.word.decRole r k hmem
  have hb0 : cur.role r = some b := by
    rw [← hsh.role (by rcases hrole with rfl | rfl | rfl | rfl | rfl <;> nofun)
      (by rcases hrole with rfl | rfl | rfl | rfl | rfl <;> nofun)]; exact hb
  have hne : ∀ q ∈ gcdHolders t cur, q ≠ b := fun q hq =>
    hR.holder_ne hq (.inl (GcdCursor.role_mem hb0))
  obtain ⟨hS, hi0, hi1, hsp⟩ := hI.dec_T (s' := s') htm hr hpre hcur'
  have hspn : (if gcdSpare t cur' then 1 else 0) = (if gcdSpare t cur then 1 else 0) := by
    by_cases h : gcdSpare t cur
    · simp [h, hsp.mpr h]
    · have h' : ¬ gcdSpare t cur' := fun h' => h (hsp.mp h')
      simp [h, h']
  have hspl : (if gcdSpare t cur then 1 else 0) ≤ s.mine t := by
    split
    · rename_i h; exact hI.spare_mine h
    · exact Nat.zero_le _
  have hnS : b ∉ (gcdT g t cur s).S := fun h => hne b h rfl
  cases k with
  | whole =>
    obtain ⟨rfl, rfl, hc1, hp0, hE, o, rc', ho, hdr, -, hH⟩ := hk
    have hseq := hown.idle_seqOwn
    have hpend : s'.g.pend = s.g.pend := hE.2.2.2.2.2.2.2.2
    have hnw : ¬ WriterEdge tid [] s s' :=
      WriterEdge.not_nil_of_writers (by unfold GState.writers; rw [hpend])
    have hcw := WriterEdge.callW_nil_of_not hnw
    have hd' := SeqR.own_disc (Or.inl ⟨rfl, rfl, hseq⟩) hI.disc (fun _ h => h) (fun _ h hn => absurd h hn)
    rw [hcw] at hd' ⊢
    have hm : s'.mine t = s.mine t + p t - c t := by rw [hseq.notW_mine hnw]
    have hrel : s'.g.releasers = s.g.releasers :=
      GState.releasers_congr hpend hE.2.2.2.2.1 (by rw [hE.2.2.2.2.2.2.2.1])
    have hraw := hE.2.2.2.2.2.1
    by_cases hbt : b = t
    · subst b
      have hdm := hI.drop_mine hr hA nofun hb0
      have hmine : s'.mine t + 1 = s.mine t := by rw [hm, hc1, hp0]; simp; omega
      refine ⟨hI.dec_next (rcT := 0) htm hr hpre nofun hb hcur' (by simp) hd' (by simp; omega)
        (fun b' => by rw [hpend]) (fun _ => hrel)
        (fun blk h1 h2 => ⟨hseq.mineTok_keep h1 (List.mem_append_left _ (hraw ▸ h2)), hraw ▸ h2⟩), ?_⟩
      rw [hev]
      simp only [GcdAct.ev, hb0, ↓reduceIte, ho]
      obtain ⟨N, hN⟩ : ∃ N, (gcdT g t cur' s').n = N := ⟨_, rfl⟩
      have hn : (gcdT g t cur s).n = N + 1 := by
        rw [← hN]; simp only [gcdT] at hspn ⊢; rw [hspn]; omega
      rw [TempPh.eq_mk hn rfl hi0, TempPh.eq_mk hN hS hi1]
      exact .atomic rfl rfl hnw (.dec hseq hc1 hp0 ho ⟨rc', hdr, hH⟩
        (PrimX.decWhole hE.1 hc1 hp0 ho hdr hH))
    · have hmine : s'.mine t = s.mine t := by
        rw [hm, hc1, hp0, single_ne (Ne.symm hbt)]; simp
      refine ⟨hI.dec_next (rcT := 0) htm hr hpre nofun hb hcur' (by simp) hd' (by simp [hmine, hbt])
        (fun b' => by rw [hpend]) (fun _ => hrel)
        (fun blk h1 h2 => ⟨hseq.mineTok_keep h1 (List.mem_append_left _ (hraw ▸ h2)), hraw ▸ h2⟩), ?_⟩
      rw [hev]
      have hb' : cur.role r ≠ some t := fun h => hbt (Option.some.inj (hb0.symm.trans h))
      simp only [GcdAct.ev, hb', ↓reduceIte]
      rw [show gcdT g t cur' s' = gcdT g t cur s by
        rw [TempPh.eq_mk (x := gcdT g t cur' s') (n := (gcdT g t cur s).n)
          (by simp only [gcdT] at hspn ⊢; rw [hspn, hmine])
          hS hi1, TempPh.eq_mk rfl rfl hi0]]
      exact .own rfl rfl hnw hseq (by rw [hc1, single_ne (Ne.symm hbt)]; simp only [gcdT]; omega) hi0
        fun q hq => ⟨by rw [hc1, single_ne (hne q hq)], hp0 q,
          by rw [hH, LeanHeap.setRc_ne' (hne q hq)]⟩
  | free =>
    obtain ⟨rfl, rfl, hc1, hp0, hE, o, ho, -, hrefs, hnone, -, -, hdr⟩ := hk
    have hseq := hown.idle_seqOwn
    have hpend : s'.g.pend = s.g.pend := hE.2.2.2.2.2.2.2.2
    have hnw : ¬ WriterEdge tid [] s s' :=
      WriterEdge.not_nil_of_writers (by unfold GState.writers; rw [hpend])
    have hcw := WriterEdge.callW_nil_of_not hnw
    have hd' := SeqR.own_disc (Or.inl ⟨rfl, rfl, hseq⟩) hI.disc (fun _ h => h) (fun _ h hn => absurd h hn)
    rw [hcw] at hd' ⊢
    have hbt : b ≠ t := fun e => by
      subst e
      have := hd'.present b hQ
      rw [hnone] at this; cases this
    have hm : s'.mine t = s.mine t + p t - c t := by rw [hseq.notW_mine hnw]
    have hmine : s'.mine t = s.mine t := by
      rw [hm, hc1, hp0, single_ne (Ne.symm hbt)]; simp
    have hrel : s'.g.releasers = s.g.releasers :=
      GState.releasers_congr hpend hE.2.2.2.2.1 (by rw [hE.2.2.2.2.2.2.2.1])
    have hraw := hE.2.2.2.2.2.1
    refine ⟨hI.dec_next (rcT := 0) htm hr hpre nofun hb hcur' (by simp) hd' (by simp [hmine, hbt])
      (fun b' => by rw [hpend]) (fun _ => hrel)
      (fun blk h1 h2 => ⟨hseq.mineTok_keep h1 (List.mem_append_left _ (hraw ▸ h2)), hraw ▸ h2⟩), ?_⟩
    rw [hev]
    simp only [GcdAct.ev]
    rw [show gcdT g t cur' s' = gcdT g t cur s by
      rw [TempPh.eq_mk (x := gcdT g t cur' s') (n := (gcdT g t cur s).n)
          (by simp only [gcdT] at hspn ⊢; rw [hspn, hmine])
        hS hi1, TempPh.eq_mk rfl rfl hi0]]
    exact .own rfl rfl hnw hseq (by rw [hc1, single_ne (Ne.symm hbt)]; simp only [gcdT]; omega) hi0
      fun q hq => ⟨by rw [hc1, single_ne (hne q hq)], hp0 q,
        Classical.byContradiction fun hx =>
          (DropBy.touches hdr hx).elim (hne q hq) fun ⟨b', ob, hx', hb', hq'⟩ => by
            have := Reachable.eq_of_refs_nil ho hrefs hx'.reachable
            subst this; rw [ho] at hb'; cases hb'; rw [hrefs] at hq'; cases hq'⟩
  | relCheck =>
    obtain ⟨rcT, rfl, rfl, hOR⟩ := hk
    have hd' := SeqR.own_disc hown hI.disc (fun _ h => h) (fun _ h hn => absurd h hn)
    have hcw : s.g.callW [] s'.g = [] := GState.callW_nil (by
      rw [hOR.writers_eq]; exact fun w hw => List.mem_map_of_mem hw)
    rw [hcw] at hd' ⊢
    obtain ⟨hm, hpend, hraw, hmt⟩ : s'.mine = (fun q => s.mine q - single b q) ∧
        s'.g.pend = .release tid b :: s.g.pend ∧ s'.g.raw = s.g.raw ∧ s'.mineTok = s.mineTok := by
      cases hOR with
      | check _ _ _ _ _ _ _ _ _ _ _ _ _ _ raw _ _ pend owned mine _ _ _ mineTok =>
        exact ⟨mine, pend, raw, mineTok⟩
    have hk' : ∀ b', s'.g.pend.count (.staleCheck tid b') = s.g.pend.count (.staleCheck tid b') :=
      fun b' => by rw [hpend, PendingOp.count_staleCheck_cons_release]
    have htok : ∀ blk, s.mineTok blk → blk ∈ s.g.raw → s'.mineTok blk ∧ blk ∈ s'.g.raw :=
      fun blk h1 h2 => ⟨hmt ▸ h1, hraw ▸ h2⟩
    have hφ : ∀ x : PhaseR, x = .rel b rcT (decide (g.target = some b)) →
        x = if GcdDec.relCheck = .relCheck then .rel b rcT (decide (g.target = some b)) else .idle :=
      fun x e => by simp [e]
    by_cases hbt : b = t
    · subst b
      have hdm := hI.drop_mine hr hA nofun hb0
      have hmine : s'.mine t + 1 = s.mine t := by rw [hm]; simp; omega
      refine ⟨hI.dec_next htm hr hpre nofun hb hcur' (hφ _ rfl) hd' (by simp; omega) hk' nofun htok, ?_⟩
      rw [hev]
      obtain ⟨N, hN⟩ : ∃ N, (gcdT g t cur' s').n = N := ⟨_, rfl⟩
      have hn : (gcdT g t cur s).n = N + 1 := by
        rw [← hN]; simp only [gcdT] at hspn ⊢; rw [hspn]; omega
      refine .relCheck hOR rfl rfl hnS hi0 hi1 hS rfl (fun _ => ⟨rfl, by omega, ?_⟩)
        (fun h => by simp [ht] at h)
      simp [GcdAct.ev, ht]
    · have hmine : s'.mine t = s.mine t := by rw [hm]; simp [single_ne (Ne.symm hbt)]
      refine ⟨hI.dec_next htm hr hpre nofun hb hcur' (hφ _ rfl) hd' (by simp [hmine, hbt]) hk'
        nofun htok, ?_⟩
      rw [hev]
      have htg : decide (g.target = some b) = false := by
        simp [ht]; exact Ne.symm hbt
      refine .relCheck hOR rfl rfl hnS hi0 hi1 hS rfl (fun h => by rw [htg] at h; cases h)
        (fun _ => ⟨fun e => absurd e hbt, ?_, ?_⟩)
      · simp only [gcdT] at hspn ⊢; rw [hspn, hmine]
      · simp only [GcdAct.ev, htg]
  | relLand =>
    obtain ⟨rcT, rfl, rfl, hOR⟩ := hk
    have hp0 : pre = [] := hw.relLand_pre hA
    subst hp0
    have e₁ : cur₁ = cur := hpre
    rw [e₁] at hb hcur'
    simp only [reduceCtorEq, ↓reduceIte] at hcur'
    have hd' := SeqR.own_disc hown hI.disc (fun _ h => h) (fun _ h hn => absurd h hn)
    have hcw : s.g.callW [] s'.g = [] := GState.callW_nil (by
      rw [hOR.writers_eq]; exact fun w hw => List.mem_map_of_mem hw)
    rw [hcw] at hd' ⊢
    obtain ⟨hm, hpend, hraw, hmt⟩ : s'.mine = s.mine ∧
        s'.g.pend = s.g.pend.erase (.release tid b) ∧ s'.g.raw = s.g.raw ∧ s'.mineTok = s.mineTok := by
      cases hOR with
      | commit _ _ _ _ _ _ _ _ _ _ _ _ _ raw _ _ pend mine _ mineTok => exact ⟨mine, pend, raw, mineTok⟩
    have hX := GcdCursor.afterRc_false g cur b r
    have hy' : cur'.y = cur.y := by rw [hcur']; exact hX.2.2.2.1
    have hst' : cur'.st = cur.st := by rw [hcur']; exact hX.1
    have hres' : cur'.res = cur.res := by rw [hcur']; exact hX.2.1
    have hblk' : cur'.rawBlocks = cur.rawBlocks := by
      have hz : cur'.zero = cur.zero := by rw [hcur']; exact hX.2.2.1
      simp only [GcdCursor.rawBlocks, hst', hres', hz]
    have hcnt : gcdCnt t cur' = gcdCnt t cur - (if b = t ∧ r ≠ .divY then 1 else 0) := by
      rw [hcur', gcdCnt_rest]; exact gcdCnt_afterRc_false hrole hb
    have hdy : gcdDY cur.rest = gcdDY cur'.rest := by
      rw [hr, List.nil_append, gcdDY_cons_of (by rfl), GcdAct.divW_dec]; simp
    have hro : gcdRelOpen t (.rel b rcT (decide (g.target = some b))) cur ↔ (b = t ∧ r ≠ .divY) := by
      constructor
      · rintro ⟨⟨_, _, e⟩, r', l', hr', e'⟩
        cases e; rw [hr] at e'; cases e'; exact ⟨rfl, hr'⟩
      · rintro ⟨rfl, hr'⟩; exact ⟨⟨_, _, rfl⟩, r, cur'.rest, hr', hr⟩
    have hc := hI.count
    have hro' : (if gcdRelOpen t (.rel b rcT (decide (g.target = some b))) cur then (1 : Int) else 0) =
        if b = t ∧ r ≠ .divY then 1 else 0 := by
      by_cases h : b = t ∧ r ≠ .divY
      · rw [ite_eq_left_of_eq_true _ _ (eq_true (hro.mpr h)), ite_eq_left_of_eq_true _ _ (eq_true h)]
      · have h' : ¬ gcdRelOpen t (.rel b rcT (decide (g.target = some b))) cur := fun h' => h (hro.mp h')
        simp only [h, h', ↓reduceIte]
    dsimp only at hc
    rw [hro'] at hc
    obtain ⟨hstL, hresL, hone⟩ := hI.stage_keep (pre := []) hr hpre rfl rfl (by rw [hst', e₁])
      (by rw [hres', e₁])
    have hnl : ∀ r' l, cur.rest ≠ .inc r' .land :: l := by
      rw [hr]; exact gcd_head_not_land (pre := []) nofun fun _ h => by cases h
    have hnl' : ∀ r' l, cur'.rest ≠ .inc r' .land :: l := hw.next_not_land fun _ h => by cases h
    refine ⟨⟨hd', rfl, hI.scalar, hw.after, ?_, fun b' => ?_, hOR.commit_closed hI.disc.pendWF.relNodup,
      fun _ _ _ h => (by cases h), fun blk hb' => ?_, fun hn => ?_, hstL, hresL, hone⟩, ?_⟩
    · show (s'.mine t : Int) = gcdCnt t cur' + (if cur'.y = some t then gcdDY cur'.rest else 0) -
        (if gcdRelOpen t .idle cur' then 1 else 0)
      simp only [gcdRelOpen_idle, ↓reduceIte, hy', hcnt, hm, ← hdy]
      omega
    · show s'.g.pend.count _ = if gcdOpenChk g cur' = some b' then 1 else 0
      rw [hpend, PendingOp.count_staleCheck_erase_release, gcdOpenChk_none hnl']
      have h0 := hI.checks b'
      dsimp only at h0
      rw [gcdOpenChk_none hnl] at h0
      exact h0
    · rw [hblk'] at hb'
      obtain ⟨h1, h2⟩ := hI.retired blk hb'
      exact ⟨hmt ▸ h1, hraw ▸ h2⟩
    · rw [List.any_eq_false]
      intro a ha hl
      have hrv : cur'.resv = cur.resv ∨ cur'.resv = none := by
        rw [hcur']
        by_cases hrr : r = .resv
        · subst hrr; exact .inr rfl
        · exact .inl (hX.2.2.2.2 hrr)
      rcases hrv with hrv | hrv
      · rw [hrv] at hn
        have := hI.resvOnce hn
        rw [List.any_eq_false] at this
        exact this a (by rw [hr]; simp [ha]) hl
      · exact hn hrv
    · rw [hev]
      simp only [GcdAct.ev]
      rw [show gcdT g t cur' s' = gcdT g t cur s by
        rw [TempPh.eq_mk (x := gcdT g t cur' s') (n := (gcdT g t cur s).n)
          (by simp only [gcdT] at hspn ⊢; rw [hspn, hm]) hS hi1, TempPh.eq_mk rfl rfl hi0]]
      exact .relLand rfl rfl (fun h => by
          have := of_decide_eq_true h; rw [ht] at this; cases this; rfl) hnS hi0 (.inl hOR)

end DecArm

end LeanObjectModel
