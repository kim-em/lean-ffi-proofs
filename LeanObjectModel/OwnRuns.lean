/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.RelySteps
public import LeanObjectModel.BigNumGlobal
public import LeanObjectModel.FixArgsEntry

/-!
# The closure and big-number contracts as runs of the call's own steps (milestone 5)

Each contract below is realized by a run of the call's own steps
(`OwnStep`, a `GRun` with no other thread's step), from a run state whose
view and bytes are the contract's start to one whose view and bytes are
its end, with the call's references updated by what the contract
consumes and produces:

- a fresh object (`NewObj`, `NewBig`, `StringResult`): scratch storage
  written (`Prim.scratch`), a block allocated (`AllocStep.alloc`, the
  call's new token), its bytes written (`AllocStep.init`) and the block
  adopted as the object (`AllocStep.adopt`), whose end view is the
  contract's `V.addObj r o` (`AllocView.publish_allocated`);
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile}

/-- A run's consumed and produced references are functions: pointwise
equal ones give the same run. -/
theorem GRun.cast {own env : (Nat → Nat) → (Nat → Nat) → RunState → RunState → Prop}
    {c p c' p' : Nat → Nat} {s s' : RunState} (h : GRun own env c p s s')
    (hc : ∀ q, c q = c' q) (hp : ∀ q, p q = p' q) : GRun own env c' p' s s' := by
  rw [← funext hc, ← funext hp]; exact h

/-- A byte inside a range apart from the view is apart from it. -/
theorem AllocView.Apart.point {V : AllocView} {p n x : Nat} (h : V.Apart p n) (h1 : p ≤ x)
    (h2 : x < p + n) : V.Apart x 1 :=
  ⟨fun a o ha => (h.1 a o ha).imp (fun _ => by omega) (fun _ => by omega),
    fun b hb => (h.2.1 b hb).imp (fun _ => by omega) (fun _ => by omega),
    fun b hb => (h.2.2 b hb).imp (fun _ => by omega) (fun _ => by omega)⟩

/-- Scratch storage (`ScratchOnly`) is what `Prim.scratch` writes: bytes
apart from the view, in the address space. -/
theorem ScratchOnly.scratch {E : RuntimeEnv A} {V : AllocView} {rd rd' : ByteReader}
    (h : ScratchOnly E V rd rd') : ∀ x, rd' x ≠ rd x → V.Apart x 1 ∧ x < A.top := fun x hx => by
  obtain ⟨p, n, hF, hap, h1, h2⟩ := h x hx
  have := E.fresh_ok p n hF
  unfold AddrProfile.RangeOK at this
  exact ⟨hap.point h1 h2, by omega⟩

/-- **The call writes scratch storage** as its own step: no count, body,
ledger entry or token changes. -/
theorem OwnStep.scratch {Q : Nat → Prop} {hf : Nat → Nat} {E : RuntimeEnv A} (s : RunState)
    {rd₁ : ByteReader} (hinv : s.g.Inv) (hsc : ScratchOnly E s.g.V s.g.rd rd₁) :
    OwnStep A Q hf (fun _ => 0) (fun _ => 0) s
      { s with g := { s.g with rd := rd₁ } } :=
  .prim ⟨.scratch hsc.scratch, by funext q; simp, rfl, hinv, rfl, rfl, rfl⟩
    (fun _ _ _ _ _ => rfl) (fun _ => Nat.zero_le _) (by funext q; simp)
    (fun x hx => by rcases hx with h | h; exact absurd rfl h; exact absurd h (Nat.lt_irrefl 0))
    rfl rfl

/-- **A fresh object as the call's own steps**: from a state of the
global invariant with well-formed tokens, scratch storage written
(`ScratchOnly`), a fresh block (`FreshBlock`) allocated as the call's
new token, its bytes written (`WritesOnly`) and the block adopted as the
object `o`, encoded where it stands, its padding zero, at a count of 1,
holding references the call holds (they move into its slots). The end
state is the contract's: the view `V.addObj r o`, the bytes `rd'`, the
call holding the reference to `r` instead of `o`'s, every token as
before (the new one spent). In a profile no wider than `2 ^ 48` (`hA`),
the block's address is packable and its size within `mallocMax`, as
`AllocStep.alloc` asks and `FreshBlock` does not say. -/
theorem OwnStep.freshRun {Q : Nat → Prop} {hf : Nat → Nat}
    {env : (Nat → Nat) → (Nat → Nat) → RunState → RunState → Prop} {E : RuntimeEnv A}
    (s : RunState) {o : Obj} {r : Nat} {rd₁ rd' : ByteReader}
    (hA : A.top ≤ 2 ^ 48) (hinv : s.g.Inv) (ht : s.g.TokensOK)
    (hext : ∀ c oc, s.g.V.heap c = some oc → 8 ≤ oc.extent)
    (hfb : s.g.V.FreshBlock E o.extent r) (hsc : ScratchOnly E s.g.V s.g.rd rd₁)
    (hw : WritesOnly rd₁ rd' r o.extent) (hobj : ObjAt A rd' r o) (hz : ZeroPadded rd' r o)
    (hwf : o.WF) (hrc : o.1.rc = 1) (hah : AllocHeader o)
    (hrefs : ∀ q, o.2.refs.count q ≤ s.mine q) (hmh : ∀ q, s.mine q ≤ s.g.held q) :
    ∃ mt : Nat × Nat → Prop, (∀ b, mt b ↔ s.mineTok b ∧ b ∈ s.g.raw ++ s.g.resv) ∧
      GRun (OwnStep A Q hf) env (fun q => o.2.refs.count q) (single r) s
        ⟨⟨s.g.V.addObj r o, rd', fun q => s.g.held q + single r q - o.2.refs.count q, s.g.L, s.g.D,
          s.g.dels, s.g.raw, s.g.resv⟩, fun q => s.mine q + single r q - o.2.refs.count q, mt,
          s.hfTok⟩ := by
  have hr0 : s.g.V.heap r = none := hfb.heap_none hext
  obtain ⟨hn, -, hok, hap⟩ := hfb
  have hnot : (r, o.extent) ∉ s.g.raw ++ s.g.resv := fun hm => by
    rcases hap.2.1 _ (ht.2.1 _ hm) with e | e <;> simp at e <;> omega
  have hne : ∀ b, b ∈ s.g.raw ++ s.g.resv → b ≠ (r, o.extent) := fun b hb e => hnot (e ▸ hb)
  have hcnt : ∀ b, b ≠ (r, o.extent) → ∀ l : List (Nat × Nat), ((r, o.extent) :: l).count b = l.count b :=
    fun b hb l => by simp [Ne.symm hb]
  -- the states
  let s₁ : RunState := { s with g := { s.g with rd := rd₁ } }
  let V₂ : AllocView := { s.g.V with pending := (r, o.extent) :: s.g.V.pending }
  let s₂ : RunState := ⟨{ s.g with V := V₂, rd := rd₁, raw := (r, o.extent) :: s.g.raw }, s.mine,
    fun b => (s₁.mineTok b ∨ b ∉ s₁.g.raw ++ s₁.g.resv) ∧ b ∈ (r, o.extent) :: s.g.raw ++ s.g.resv,
    s.hfTok⟩
  let s₃ : RunState := ⟨{ s₂.g with rd := rd' }, s.mine,
    fun b => (s₂.mineTok b ∨ b ∉ s₂.g.raw ++ s₂.g.resv) ∧ b ∈ s₂.g.raw ++ s₂.g.resv, s.hfTok⟩
  let mt := fun b => (s₃.mineTok b ∨ b ∉ s₃.g.raw ++ s₃.g.resv) ∧ b ∈ s.g.raw ++ s.g.resv
  have hm₂ : s₂.mineTok (r, o.extent) := ⟨.inr hnot, List.mem_cons_self⟩
  have hm₃ : s₃.mineTok (r, o.extent) := ⟨.inl hm₂, List.mem_cons_self⟩
  refine ⟨mt, fun b => ?_, ?_⟩
  · constructor
    · rintro ⟨h₃ | h₃, hb⟩
      · obtain ⟨h₂ | h₂, -⟩ := h₃
        · obtain ⟨h₁ | h₁, -⟩ := h₂
          · exact ⟨h₁, hb⟩
          · exact absurd hb h₁
        · exact absurd (List.mem_cons_of_mem _ hb) h₂
      · exact absurd (List.mem_cons_of_mem _ hb) h₃
    · rintro ⟨h₁, hb⟩
      exact ⟨.inl ⟨.inl ⟨.inl h₁, List.mem_cons_of_mem _ hb⟩, List.mem_cons_of_mem _ hb⟩, hb⟩
  have st₁ : OwnStep A Q hf (fun _ => 0) (fun _ => 0) s s₁ := OwnStep.scratch s hinv hsc
  have st₂ : OwnStep A Q hf (fun _ => 0) (fun _ => 0) s₁ s₂ :=
    .alloc (.alloc hn hok hap rfl (fun _ _ => rfl) rfl rfl rfl rfl rfl rfl
        (AddrProfile.packable_of_le hA hn hok.rangeOK)
        (by have := hok.2.2; unfold mallocMax; omega))
      (fun _ => Nat.zero_le _) (funext fun _ => rfl)
      (fun b hb _ => ⟨hcnt b (hne b hb) _, hcnt b (hne b hb) _, fun _ _ _ => rfl⟩) rfl rfl
      (fun x _ h h' => by simp only [s₁, s₂, V₂] at h h'; rw [h] at h'; cases h')
      (fun _ _ _ _ _ => rfl)
  have st₃ : OwnStep A Q hf (fun _ => 0) (fun _ => 0) s₂ s₃ :=
    .alloc (.init (p := r) (n := o.extent) (q := r) (m := o.extent) List.mem_cons_self
        List.mem_cons_self (Nat.le_refl _) (Nat.le_refl _) rfl hw rfl rfl rfl rfl rfl rfl)
      (fun _ => Nat.zero_le _) (funext fun _ => rfl)
      (fun b hb hnm => by
        have hb' : b ≠ (r, o.extent) := fun e => hnm (e ▸ hm₂)
        have hbs : b ∈ s.g.raw ++ s.g.resv := by
          simp only [s₂, List.cons_append, List.mem_cons] at hb
          exact hb.resolve_left hb'
        exact ⟨rfl, rfl, fun x h1 h2 => hw x (by rcases hap.2.1 b (ht.2.1 b hbs) with e | e <;> omega)⟩)
      rfl rfl
      (fun x _ h h' => by simp only [s₂, s₃, V₂] at h h'; rw [h] at h'; cases h')
      (fun _ _ _ _ _ => rfl)
  have st₄ : OwnStep A Q hf (fun q => o.2.refs.count q) (single r) s₃
      ⟨⟨s.g.V.addObj r o, rd', fun q => s.g.held q + single r q - o.2.refs.count q, s.g.L, s.g.D,
        s.g.dels, s.g.raw, s.g.resv⟩, fun q => s.mine q + single r q - o.2.refs.count q, mt,
        s.hfTok⟩ :=
    .alloc (.adopt List.mem_cons_self List.mem_cons_self hr0 hwf hrc
        (fun q => Nat.le_trans (hrefs q) (hmh q)) (AllocView.publish_allocated _ _ _).symm rfl rfl
        rfl rfl rfl (List.erase_cons_head _ _).symm rfl hah)
      hrefs rfl
      (fun b hb hnm => by
        have hb' : b ≠ (r, o.extent) := fun e => hnm (e ▸ hm₃)
        refine ⟨(hcnt b hb' _).symm, ?_, fun _ _ _ => rfl⟩
        simp only [s₃, s₂, V₂, AllocView.addObj]
        exact (hcnt b hb' _).symm)
      rfl rfl
      (fun x o' h h' => by
        simp only [s₃, s₂, V₂, AllocView.addObj, LeanHeap.set] at h h'
        split at h'
        · rename_i e; subst e; cases h'; exact ⟨hobj, hz⟩
        · rw [h] at h'; cases h')
      (fun x o' _ h _ => by
        have hx : x ≠ r := fun e => by subst e; simp only [s₃, s₂, V₂] at h; rw [hr0] at h; cases h
        simp [s₃, s₂, V₂, AllocView.addObj, LeanHeap.set, hx])
  exact (GRun.own st₁ (.own st₂ (.own st₃ (.own st₄ (.done _))))).cast (fun q => by simp)
    (fun q => by simp)

end LeanObjectModel
