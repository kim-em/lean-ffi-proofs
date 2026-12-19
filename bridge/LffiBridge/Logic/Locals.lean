/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCLogic
import VerifiedCC.Proof.CStep.Mem
import VerifiedCC.Proof.CStep.Alloc
import LffiBridge.Bridge

/-!
# Memory facts for bodies with locals

* `storeMem` algebra: a second store to the same cell overwrites the
  first, stores to different blocks commute, and an allocation commutes
  with a store to an existing block.
* **Room for a local** (`ConsBelow`, `room_alloc`). A block entry
  (`Step.block`) allocates its objects only if the memory after the
  allocation has a consistent placement (`AllocLocals`); otherwise the
  block is undefined (`Step.blockUB`). An arbitrary well-formed memory
  (`MInv`) can record a placement constraint (`Mem.constraints`) on a
  block not yet allocated that no placement can meet once that block is
  allocated. `ConsBelow m` says that every recorded constraint is about
  blocks below `m.next`; it gives the room (`alloc_consistent`), and it
  holds after an allocation or a store.
-/

namespace LffiBridge.Logic

open VerifiedCC.C VerifiedCC.Logic

/-! ### `storeMem` -/

theorem setBytes_setBytes {blk : Block} {bs bs' : List VerifiedCC.Spike.AByte} (h : bs.length = bs'.length) :
    Mem.setBytes (Mem.setBytes blk 0 bs) 0 bs' = Mem.setBytes blk 0 bs' := by
  simp only [Mem.setBytes]
  congr 1
  funext j
  by_cases hj : j < bs'.length
  · simp [hj]
  · simp [hj, h]

theorem storeMem_storeMem {m : Mem} {b : BlockId} {n : Nat} {v v' : Int} :
    storeMem (storeMem m b n v) b n v' = storeMem m b n v' := by
  unfold storeMem
  cases h : m.blocks b with
  | none => simp [h]
  | some blk =>
    simp only [Mem.update, ↓reduceIte]
    rw [setBytes_setBytes (by simp [bytesOfInt])]
    congr 1
    funext b'
    split <;> rfl

theorem storeMem_comm {m : Mem} {b b' : BlockId} {n n' : Nat} {v v' : Int} (hne : b ≠ b') :
    storeMem (storeMem m b n v) b' n' v' = storeMem (storeMem m b' n' v') b n v := by
  unfold storeMem
  cases h : m.blocks b with
  | none =>
    cases h' : m.blocks b' with
    | none => simp [h]
    | some blk' => simp [h, Mem.update, hne]
  | some blk =>
    cases h' : m.blocks b' with
    | none => simp [h, h', Mem.update, Ne.symm hne]
    | some blk' =>
      simp only [Mem.update, h, h', hne, Ne.symm hne, ↓reduceIte]
      congr 1
      funext x
      by_cases e : x = b' <;> by_cases e' : x = b <;> simp_all

theorem alloc_storeMem {m : Mem} {b : BlockId} {n : Nat} {v : Int} (hb : b ≠ m.next) {size align : Nat}
    {vol : List (Nat × Nat)} {kind : BlockKind} {owner : Owner} {rl : Bool} :
    ((storeMem m b n v).alloc size align vol kind owner rl).1 =
      storeMem (m.alloc size align vol kind owner rl).1 b n v := by
  unfold storeMem
  cases h : m.blocks b with
  | none => simp [h, alloc_blocks_ne hb]
  | some blk =>
    simp only [h, alloc_blocks_ne hb]
    simp only [Mem.alloc, Mem.update]
    congr 1
    funext x
    by_cases e : x = m.next <;> by_cases e' : x = b <;> simp_all

theorem storeMem_aliveB {m : Mem} {b : BlockId} {n : Nat} {v : Int} (b' : BlockId) :
    (storeMem m b n v).aliveB b' = m.aliveB b' := by
  unfold storeMem
  cases h : m.blocks b with
  | none => rfl
  | some blk =>
    by_cases e : b' = b
    · subst e; simp [Mem.aliveB, Mem.update, h, Mem.setBytes]
    · simp [Mem.aliveB, Mem.update, e]

theorem storeMem_fields {m : Mem} {b : BlockId} {n : Nat} {v : Int} :
    (storeMem m b n v).ambChoice = m.ambChoice ∧ (storeMem m b n v).ambRep = m.ambRep ∧
      (storeMem m b n v).next = m.next ∧ (storeMem m b n v).constraints = m.constraints := by
  unfold storeMem; split <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem storeMem_alive {m : Mem} {b b' : BlockId} {n : Nat} {v : Int} {blk : Block}
    (h : (storeMem m b n v).blocks b' = some blk) (ha : blk.alive = true) :
    ∃ blk₀, m.blocks b' = some blk₀ ∧ blk₀.alive = true ∧ blk₀.shared = blk.shared := by
  by_cases e : b' = b
  · subst e
    unfold storeMem at h
    split at h
    · rename_i blk₀ h₀
      simp only [Mem.update, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨blk₀, h₀, by simpa [Mem.setBytes] using ha, rfl⟩
    · exact ⟨blk, h, ha, rfl⟩
  · rw [storeMem_blocks_ne e] at h
    exact ⟨blk, h, ha, rfl⟩

theorem minv_storeMem {m : Mem} {b : BlockId} {n al : Nat} {v : Int} (hc : CellAt m b n al) (hw : MInv m) :
    MInv (storeMem m b n v) :=
  (VerifiedCC.Proof.CStep.store_pres (store_cell (s := false) hc v) hw).1

theorem cellAt_alloc_ne {m : Mem} {b : BlockId} {n al : Nat} (hb : b ≠ m.next) (hc : CellAt m b n al)
    {size align : Nat} {vol : List (Nat × Nat)} {kind : BlockKind} {owner : Owner} {rl : Bool} :
    CellAt (m.alloc size align vol kind owner rl).1 b n al := by
  obtain ⟨blk, h, hok⟩ := hc
  exact ⟨blk, by rw [alloc_blocks_ne hb]; exact h, hok⟩

theorem freeAll_append (m : Mem) (bs bs' : List BlockId) : (m.freeAll bs).freeAll bs' = m.freeAll (bs ++ bs') := by
  induction bs generalizing m with
  | nil => rfl
  | cons b bs ih =>
    simp only [Mem.freeAll, List.cons_append]
    split <;> exact ih _

/-! ### Room for a local -/

/-- A pointer whose location (`Mem.locOf`) depends only on the
placement of blocks below `n`. -/
def PtrBelow (n : Nat) : VerifiedCC.Spike.Ptr → Prop
  | .blk b _ => b < n
  | .addr _ => True
  | .amb b₁ b₂ _ => b₁ < n ∧ b₂ < n

/-- **Every recorded placement constraint is about allocated blocks**
(below `m.next`). -/
def ConsBelow (m : Mem) : Prop :=
  ∀ c ∈ m.constraints, PtrBelow m.next c.p ∧ PtrBelow m.next c.q

theorem locOf_upd {pl : BlockId → Nat} {n : Nat} {p : VerifiedCC.Spike.Ptr} (hp : PtrBelow n p) {N : Nat}
    (hN : n ≤ N) (x : Nat) : Mem.locOf (fun b => if b = N then x else pl b) p = Mem.locOf pl p := by
  cases p with
  | blk b off =>
    have hb : b < n := hp
    have : b ≠ N := Nat.ne_of_lt (Nat.lt_of_lt_of_le hb hN)
    simp [Mem.locOf, this]
  | addr a => rfl
  | amb b₁ b₂ i =>
    have hb : b₂ < n := hp.2
    have : b₂ ≠ N := Nat.ne_of_lt (Nat.lt_of_lt_of_le hb hN)
    simp [Mem.locOf, this]

theorem PtrBelow.mono {n n' : Nat} {p : VerifiedCC.Spike.Ptr} (h : PtrBelow n p) (hn : n ≤ n') : PtrBelow n' p := by
  cases p with
  | blk b => exact Nat.lt_of_lt_of_le (show b < n from h) hn
  | addr => trivial
  | amb b₁ b₂ => exact ⟨Nat.lt_of_lt_of_le h.1 hn, Nat.lt_of_lt_of_le h.2 hn⟩

theorem ConsBelow.alloc {m : Mem} (h : ConsBelow m) {size align : Nat} {vol : List (Nat × Nat)} {kind : BlockKind}
    {owner : Owner} {rl : Bool} : ConsBelow (m.alloc size align vol kind owner rl).1 := fun c hc =>
  ⟨(h c hc).1.mono (Nat.le_succ _), (h c hc).2.mono (Nat.le_succ _)⟩

theorem ConsBelow.storeMem {m : Mem} (h : ConsBelow m) {b : BlockId} {n : Nat} {v : Int} :
    ConsBelow (VerifiedCC.Logic.storeMem m b n v) := by
  intro c hc
  rw [storeMem_fields.2.2.2] at hc
  rw [storeMem_fields.2.2.1]
  exact h c hc

/-- **The room for a local**: in a well-formed memory whose constraints
are about allocated blocks, a block of alignment `align > 0` that fits
the address space can be allocated with a consistent placement. -/
theorem room_alloc {m : Mem} (hw : MInv m) (hcb : ConsBelow m) {size align : Nat} {vol : List (Nat × Nat)}
    {kind : BlockKind} {owner : Owner} {rl : Bool} (hal : 0 < align) (hfit : align + size ≤ Mem.addrBound) :
    ∃ pl, Mem.Consistent (m.alloc size align vol kind owner rl).1 pl := by
  obtain ⟨pl, hc⟩ := hw.consistent
  obtain ⟨pl', h, -⟩ := VerifiedCC.Proof.CStep.alloc_consistent hc hw.bounded (vr := vol) (k := kind) (o := owner)
    (rl := rl) hal hfit fun c hc x => ⟨locOf_upd (hcb c hc).1 (Nat.le_refl _) x, locOf_upd (hcb c hc).2 (Nat.le_refl _) x⟩
  exact ⟨pl', h⟩

/-! ### The memory a body returns in

`Agree m M`: `M` is `m` with blocks added above `m.next` (and those
stored to or freed): the blocks below `m.next`, the pointer choices and
the recorded constraints are `m`'s. A body that only allocates, stores
to and frees its own locals returns, once they are freed, in a memory
that is closed if `m` is (`envClosed_of_agree`). -/

structure Agree (m M : Mem) : Prop where
  choice : M.ambChoice = m.ambChoice
  rep : M.ambRep = m.ambRep
  cons : M.constraints = m.constraints
  next : m.next ≤ M.next
  low : ∀ b, b < m.next → M.blocks b = m.blocks b

theorem Agree.refl (m : Mem) : Agree m m := ⟨rfl, rfl, rfl, Nat.le_refl _, fun _ _ => rfl⟩

theorem Agree.alloc {m M : Mem} (h : Agree m M) {size align : Nat} {vol : List (Nat × Nat)} {kind : BlockKind}
    {owner : Owner} {rl : Bool} : Agree m (M.alloc size align vol kind owner rl).1 :=
  ⟨h.choice, h.rep, h.cons, Nat.le_succ_of_le h.next, fun b hb => by
    rw [alloc_blocks_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hb h.next))]; exact h.low b hb⟩

theorem Agree.storeMem {m M : Mem} (h : Agree m M) {b : BlockId} {n : Nat} {v : Int} (hb : m.next ≤ b) :
    Agree m (VerifiedCC.Logic.storeMem M b n v) :=
  ⟨storeMem_fields.1.trans h.choice, storeMem_fields.2.1.trans h.rep, storeMem_fields.2.2.2.trans h.cons,
    by rw [storeMem_fields.2.2.1]; exact h.next, fun b' hb' => by
      rw [storeMem_blocks_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hb' hb))]; exact h.low b' hb'⟩

theorem Agree.free {m M : Mem} (h : Agree m M) {b : BlockId} {blk : Block} (hb : m.next ≤ b) :
    Agree m (M.free b blk) :=
  ⟨h.choice, h.rep, h.cons, h.next, fun b' hb' => by
    simp only [Mem.free, Mem.update, Nat.ne_of_lt (Nat.lt_of_lt_of_le hb' hb), ↓reduceIte]; exact h.low b' hb'⟩

theorem Agree.freeAll {m M : Mem} (h : Agree m M) {bs : List BlockId} (hbs : ∀ b ∈ bs, m.next ≤ b) :
    Agree m (M.freeAll bs) := by
  induction bs generalizing M with
  | nil => exact h
  | cons b bs ih =>
    simp only [Mem.freeAll]
    split
    · exact ih (h.free (hbs b (List.mem_cons_self ..))) fun b' hb' => hbs b' (List.mem_cons_of_mem _ hb')
    · exact ih h fun b' hb' => hbs b' (List.mem_cons_of_mem _ hb')

theorem ConsBelow.agree {m M : Mem} (hc : ConsBelow m) (h : Agree m M) : ConsBelow M := fun c hc' => by
  rw [h.cons] at hc'
  exact ⟨(hc c hc').1.mono h.next, (hc c hc').2.mono h.next⟩

/-- **A closed memory with private blocks added and freed** is closed:
`M` agrees with `m`, and no block of `M` at or above `m.next` is live. -/
theorem envClosed_of_agree {m M : Mem} (h : Agree m M) (hw : MInv m) (hc : m.EnvClosed)
    (hdead : ∀ b, m.next ≤ b → M.aliveB b = false) : M.EnvClosed := by
  refine LffiBridge.envClosed_agree (fun i => by simp [Mem.choiceOf, h.choice, h.rep]) (fun b => ?_)
    (fun b blk hb ha => ?_) hc
  · by_cases hlt : b < m.next
    · simp [Mem.aliveB, h.low b hlt]
    · rw [hdead b (Nat.le_of_not_lt hlt)]
      simp [Mem.aliveB, hw.bounded b (Nat.le_of_not_lt hlt)]
  · by_cases hlt : b < m.next
    · rw [← h.low b hlt]; exact hb
    · have := hdead b (Nat.le_of_not_lt hlt)
      simp [Mem.aliveB, hb, ha] at this

/-- After freeing `bs`, no block at or above `m.next` is live, if every
such block of `M` that is not in `bs` is above `M.next`. -/
theorem freeAll_dead {m M : Mem} (hw : MInv M) {bs : List BlockId}
    (hbs : ∀ b, m.next ≤ b → b ∉ bs → M.next ≤ b) : ∀ b, m.next ≤ b → (M.freeAll bs).aliveB b = false := by
  intro b hb
  by_cases hin : b ∈ bs
  · exact LffiBridge.freeAll_aliveB_mem M bs hin
  · simp [Mem.aliveB, LffiBridge.freeAll_blocks_not_mem M bs hin, hw.bounded b (hbs b hb hin)]

end LffiBridge.Logic
