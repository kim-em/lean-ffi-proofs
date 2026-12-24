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
-/

@[expose] public section

namespace LeanObjectModel

/-! ## The annotations -/

/-- The tracked operand is a heap operand. -/
theorem GcdArgs.target_mem {g : GcdArgs} {t : Nat} (ht : g.target = some t) : t ∈ g.heapOps := by
  unfold GcdArgs.target at ht
  unfold GcdArgs.heapOps
  split at ht <;> split at ht <;> cases ht <;> simp_all

/-- **What the annotations at a cut change** (a proof device's shape):
only the operands' converted references and the result pair, each from
unbound to a fresh binding apart from every address the cursor binds. -/
def GcdAnnotShape (g : GcdArgs) (cur cur₁ : GcdCursor) : Prop :=
  (cur₁.ra = cur.ra ∨ (cur.ra = none ∧ ∃ z, z ∉ g.heapOps ∧ cur₁.ra = some z)) ∧
  (cur₁.rb = cur.rb ∨ (cur.rb = none ∧ ∃ z, z ∉ g.heapOps ∧ cur₁.rb = some z)) ∧
  (cur₁.res = cur.res ∨ (cur.res = none ∧ ∃ q f₀ f₁, f₀ ∉ g.heapOps ∧ f₁ ∉ g.heapOps ∧
    cur₁.res = some (.live q f₀ f₁))) ∧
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
  · rcases r₂ with r₂ | ⟨h, q, f₀, f₁, h0, h1, e⟩
    · rw [r₂]; exact r₁
    · rcases r₁ with r₁ | ⟨_, q', f₀', f₁', _, _, e'⟩
      · exact .inr ⟨r₁ ▸ h, q, f₀, f₁, h0, h1, e⟩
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
      obtain ⟨hn, q, f₀, f₁, _, _, _, _, _, h0, h1, _, _, _, _, _, _, _, e⟩ := h₁
      subst e
      exact ⟨.inl rfl, .inl rfl, .inr ⟨hn, q, f₀, f₁, GcdCursor.heapOps_sub_addrs h0,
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
    rcases hr with hr | ⟨h0, q, f₀, f₁, h₀, h₁, e'⟩
    · rw [e]; simp only [gcdHolders, hr]
    · rw [e]; simp only [gcdHolders, e', h0]
      have : ¬ (f₀ = t ∨ f₁ = t) := by rintro (rfl | rfl) <;> contradiction
      simp only [this, ↓reduceIte]
  have hB : cur₁.rawBlocks = cur.rawBlocks := by
    rcases hr with hr | ⟨h0, q, f₀, f₁, -, -, e'⟩
    · rw [e]; simp only [GcdCursor.rawBlocks, hr]
    · rw [e]; simp only [GcdCursor.rawBlocks, e', h0, GcdPair.block]
  rw [e] at hIa hIb ⊢
  refine ⟨rfl, ?_, by rw [e] at hH; exact hH, rfl, rfl, rfl, by rw [e] at hB; exact hB, rfl⟩
  simp only [gcdCnt] at hIa hIb ⊢
  rw [hIa, hIb]; rfl

end LeanObjectModel
