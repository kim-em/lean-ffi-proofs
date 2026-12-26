/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.GlobalInv
import LeanObjectModelTests.DropGlobal
import LeanObjectModelTests.GetSplit

/-!
# The cold drop returns in its domain, on small heaps

`Deletion.exists_of_globalCount` and `DropPreGlobal.exists_decRefCold`
(`LeanObjectModel/DropTotal.lean`).

- **The loop's order** (`H₁`): `a` refers to `b` then `d`, both refer to
  `c` at count 2, all three parents at count 1. The deletion exists
  (`del₁`), and its free order is the loop's LIFO order `[a, d, b, c]`
  (`order₁`): `d`'s drop of `c` only decrements it, `b`'s exhausts it.
- **Two equal slots, a survivor and a surviving cycle** (`H₂`): `a`
  refers twice to `b` at count 2 (exhausted on the second slot) and once
  to a multi-threaded `s` at `-3` that two threads also hold; an
  unreachable cycle `p ↔ q` is not freed. The order is `[a, b]`, and the
  survivor's count after the deletion is `-2` (`surv₂`).
- **The outcome** at the pending-copy fixture of `DropGlobal` (its root at
  `1`, its pending increment on a survivor): an `.ok` outcome
  (`outcome_copy`); and the three arms of `decRefCold`: free at `-1`,
  move at `-2`, leave at `2` (`cold_arms`), the last why the theorem has
  no premise on the root's count.
- **The outcomes that delete nothing**: at a box at `-2` the outcome
  moves the count to `-1`, writing `-1` into its count word and no other
  byte (`outcome_move`); at `2` it leaves the view and the bytes
  (`outcome_leave`). `lean_dec_ref` at the box at `2` moves it to `1`
  (`outcome_decRef`), and at the pending-copy fixture returns through the
  deletion (`outcome_copy_decRef`).
- **The cold path's deletion at `-1`, and the byte frame** (`VM`): a
  constructor at `-1` whose fields are two boxes at `-2`, each also held.
  Every outcome frees the constructor, moves both boxes to `-1`, writes
  both count words and keeps every byte between them, `0x44` to `0x7f`
  (`outcome_free`).
- **Each premise of `Deletion.exists_of_globalCount` is needed**:
  - the global count (`N₀`): `a → [c, c]`, both at `-1`, no ledger entry;
  - the ledger premise's target restriction (`N₁`): `a → [c, c]`, both at
    `-1`, with a pending increment on `c`. The global count and the
    source restriction hold; the loop queues `c` twice (`[a, c, c]`), so no
    deletion exists;
  - its source restriction (`N₂`): the same heap with a `stale a c` entry
    instead, the target restriction holding;
  - the held reference (`N₃`): a root at count 1 whose only reference is
    its own slot, held by no thread. The global count and the ledger
    premise hold; the loop never ends;
  - the final drop (`N₄`): a root at count 2 is not freed by one drop.
  Each states the other premises holding. The root's liveness is no
  premise: the held reference gives it (`GlobalCount.held_live`).
-/

namespace LeanObjectModelTests.DropTotal

open LeanObjectModel LeanObjectModelTests.GlobalInv

/-- Two `delLoop` results from the same state agree. -/
theorem delLoop_det {H : LeanHeap} {n m : Nat} {cnt : Nat → Int} {o : Nat} {todo R₁ R₂ : List Nat}
    (h₁ : delLoop H n cnt o todo = some R₁) (h₂ : delLoop H m cnt o todo = some R₂) : R₁ = R₂ := by
  have e₁ := delLoop_mono m h₁
  have e₂ := delLoop_mono n h₂
  rw [Nat.add_comm] at e₂
  rw [e₁] at e₂; cases e₂; rfl

/-- The counts the loop starts from. -/
def cnt₀ (H : LeanHeap) : Nat → Int := fun c => ((H c).map (·.1.rc)).getD 0

/-- A constructor at count `rc` with the fields `fs`. -/
def node (rc : Int) (fs : List Nat) : Obj := (⟨rc, 8 + 8 * fs.length, fs.length, 0⟩, .ctor fs [])

/-! ## The loop's order -/

def l₁ : List (Nat × Obj) :=
  [(0x100, node 1 [0x200, 0x300]), (0x200, node 1 [0x400]), (0x300, node 1 [0x400]),
    (0x400, node 2 [])]

def H₁ : LeanHeap := .ofList l₁

theorem inv₁ : GlobalCount H₁ (heldOf [(0x100, 1)]) [] [] := globalCount_of_check (by decide)

theorem del₁ : ∃ F H', Deletion H₁ 0x100 F H' :=
  Deletion.exists_of_globalCount inv₁ (DropLedgerOK.nil _ _) (by decide) fun o ho => by cases ho; decide

theorem loop₁ : delLoop H₁ 4 (cnt₀ H₁) 0x100 [] = some [0x100, 0x300, 0x200, 0x400] := by decide

/-- **The free order is the loop's LIFO order**. -/
theorem order₁ {F : List Nat} {H' : LeanHeap} (h : Deletion H₁ 0x100 F H') :
    F = [0x100, 0x300, 0x200, 0x400] := by
  obtain ⟨fuel, hf⟩ := h.lifo
  exact delLoop_det hf loop₁

/-! ## Two equal slots, a survivor and a surviving cycle -/

def l₂ : List (Nat × Obj) :=
  [(0x100, node 1 [0x200, 0x200, 0x300]), (0x200, node 2 []), (0x300, node (-3) []),
    (0x500, node 1 [0x600]), (0x600, node 1 [0x500])]

def H₂ : LeanHeap := .ofList l₂

theorem inv₂ : GlobalCount H₂ (heldOf [(0x100, 1), (0x300, 2)]) [] [] := globalCount_of_check (by decide)

theorem del₂ : ∃ F H', Deletion H₂ 0x100 F H' :=
  Deletion.exists_of_globalCount inv₂ (DropLedgerOK.nil _ _) (by decide) fun o ho => by cases ho; decide

theorem loop₂ : delLoop H₂ 2 (cnt₀ H₂) 0x100 [] = some [0x100, 0x200] := by decide

/-- **The survivor's count**, and the cycle untouched. -/
theorem surv₂ {F : List Nat} {H' : LeanHeap} (h : Deletion H₂ 0x100 F H') :
    F = [0x100, 0x200] ∧ H' 0x300 = some (node (-2) []) ∧ H' 0x500 = some (node 1 [0x600]) := by
  obtain ⟨fuel, hf⟩ := h.lifo
  have hF := delLoop_det hf loop₂
  subst hF
  refine ⟨rfl, ?_, ?_⟩
  · obtain ⟨rc', h1, h2⟩ := h.survivors 0x300 (node (-3) []) rfl (by decide)
    rw [show decN (node (-3) []).1.rc (edgesFrom H₂ [0x100, 0x200] 0x300) = some (-2) by decide] at h1
    cases h1; rw [h2]; rfl
  · obtain ⟨rc', h1, h2⟩ := h.survivors 0x500 (node 1 [0x600]) rfl (by decide)
    rw [show decN (node 1 [0x600]).1.rc (edgesFrom H₂ [0x100, 0x200] 0x500) = some 1 by decide] at h1
    cases h1; rw [h2]; rfl

/-! ## The outcome -/

/-- **The pending-copy fixture's drop returns**: its root `P` at `1`, the
copied element's pending increment on a survivor. -/
theorem outcome_copy {rd : ByteReader} (hV : DropGlobal.V.WF .aarch64_va48 rd) :
    ∃ V' rd', DecRefCold 0x400 DropGlobal.V rd (.ok (V', rd')) :=
  (DropGlobal.pre hV).exists_decRefCold

/-- `decRefCold`'s arms: it frees at `-1`, moves `-2` to `-1`, and leaves
a single-threaded `2`. The contract excludes a direct call at a
single-threaded count above `1`; the model's outcome there exists and
changes nothing (`outcome_leave`). -/
theorem cold_arms : decRefCold (-1) = none ∧ decRefCold (-2) = some (-1) ∧ decRefCold 2 = some 2 := by
  decide

/-! ### The outcomes that delete nothing

A box at `0x40` (`RelySteps.box`), at count `R`, held twice by threads,
beside a persistent ref whose slot is null (`GetSplit`'s `Vw R gx0`). Nothing
refers to the box, so the drop can exhaust nothing (`noEx`), and the drop of
one held reference is in the domain at `R = -2` and `R = 2` (`pre_box`).
At `-2` the outcome writes the count `-1` (`outcome_move`); at `2` it leaves
the view and the bytes (`outcome_leave`). -/

open LeanObjectModelTests.GetSplit (Vw lw gx0 gx0_extent rdR countWord_Vw setRc_Vw)

theorem edges_zero {H : LeanHeap} {c : Nat} (h : ∀ b ob, H b = some ob → ob.2.refs.count c = 0) :
    ∀ R : List Nat, edgesFrom H R c = 0
  | [] => rfl
  | b :: R => by
    rw [edgesFrom_cons, edges_zero h R]
    cases hb : H b with
    | none => rfl
    | some ob => simp [h b ob hb]

theorem noEx (R : Int) (hk : ∀ p ∈ lw R gx0, (rcKind p.2.1.rc).logical.all (fun n => 1 < n))
    (he : ∀ p ∈ lw R gx0, ∀ q ∈ lw R gx0, p.2.2.refs.count q.1 = 0) (c : Nat) :
    ¬ DropExhausts (Vw R gx0).heap 0x40 c := fun h => by
  cases h with
  | mk R' ho hn _ _ hle =>
    have hm := mem_of_lookup (l := lw R gx0) ho
    have h1 := hk _ hm
    simp only [hn, Option.all_some, decide_eq_true_eq] at h1
    rw [edges_zero (H := (Vw R gx0).heap) (fun b ob hb => he _ (mem_of_lookup (l := lw R gx0) hb) _ hm) R'] at hle
    split at hle <;> omega

theorem pre_box (R : Int) (hR : RcRange R) (hc : Check (lw R gx0) [(0x40, 2)] [] [])
    (hk : ∀ p ∈ lw R gx0, (rcKind p.2.1.rc).logical.all (fun n => 1 < n))
    (he : ∀ p ∈ lw R gx0, ∀ q ∈ lw R gx0, p.2.2.refs.count q.1 = 0) :
    DropPreGlobal .aarch64_va48 (heldOf [(0x40, 2)]) (heldOf [(0x40, 1)]) [] [] 0x40 (Vw R gx0) (rdR R) := by
  refine ⟨⟨globalCount_of_check hc, fun _ h => by cases h⟩, fun q => ?_, by decide,
    DropLedgerOK.nil _ _, fun c hc => ?_, fun c hc => absurd hc (noEx R hk he c)⟩
  · simp only [heldOf, List.lookup]
    by_cases e : q = 0x40
    · subst e; decide
    · simp [beq_false_of_ne e]
  · rcases hc with rfl | ⟨b, -, hb, -⟩
    · exact countWord_Vw (rd := fun _ => none) R gx0 gx0_extent hR
    · exact absurd hb (noEx R hk he b)

theorem pre_move : DropPreGlobal .aarch64_va48 (heldOf [(0x40, 2)]) (heldOf [(0x40, 1)]) [] [] 0x40
    (Vw (-2) gx0) (rdR (-2)) :=
  pre_box (-2) (by unfold RcRange; decide) (by decide) (by decide) (by decide)

theorem pre_leave : DropPreGlobal .aarch64_va48 (heldOf [(0x40, 2)]) (heldOf [(0x40, 1)]) [] [] 0x40
    (Vw 2 gx0) (rdR 2) :=
  pre_box 2 (by unfold RcRange; decide) (by decide) (by decide) (by decide)

/-- **At `-2` the outcome moves the count to `-1`**: it exists, and every
such outcome has the box at `-1`, its count word holding `-1`, and no
other byte written. -/
theorem outcome_move : (∃ V' rd', DecRefCold 0x40 (Vw (-2) gx0) (rdR (-2)) (.ok (V', rd'))) ∧
    ∀ V' rd', DecRefCold 0x40 (Vw (-2) gx0) (rdR (-2)) (.ok (V', rd')) →
      V'.heap 0x40 = some (RelySteps.box (-1)) ∧ BytesAt rd' 0x40 (rcBytes (-1)) ∧
        WritesOnly (rdR (-2)) rd' 0x40 4 := by
  refine ⟨pre_move.exists_decRefCold, fun V' rd' h => ?_⟩
  obtain ⟨o, ho, h⟩ := h
  cases ho
  rw [show decRefCold (RelySteps.box (-2)).1.rc = some (-1) by decide] at h
  simp only [show ((-1 : Int) = (RelySteps.box (-2)).1.rc) = False by decide, ite_false] at h
  obtain ⟨o', ho', rfl, hw, hb⟩ := h
  cases ho'
  refine ⟨?_, hb, hw⟩
  show (Vw (-2) gx0).heap.setRc 0x40 (-1) 0x40 = _
  rw [setRc_Vw]; rfl

/-- **At `2` the outcome leaves the view and the bytes**. -/
theorem outcome_leave : (∃ V' rd', DecRefCold 0x40 (Vw 2 gx0) (rdR 2) (.ok (V', rd'))) ∧
    ∀ V' rd', DecRefCold 0x40 (Vw 2 gx0) (rdR 2) (.ok (V', rd')) → V' = Vw 2 gx0 ∧ rd' = rdR 2 := by
  refine ⟨pre_leave.exists_decRefCold, fun V' rd' h => ?_⟩
  obtain ⟨o, ho, h⟩ := h
  cases ho
  rw [show decRefCold (RelySteps.box 2).1.rc = some 2 by decide] at h
  simpa only [show ((2 : Int) = (RelySteps.box 2).1.rc) = True from eq_true rfl, ite_true] using h

/-- **`lean_dec_ref` at the same box at `2`** moves the count to `1`: an
outcome exists, and every outcome has the box at `1`, its count word
holding `1`, and no other byte written. -/
theorem outcome_decRef : (∃ V' rd', DecRef 0x40 (Vw 2 gx0) (rdR 2) (.ok (V', rd'))) ∧
    ∀ V' rd', DecRef 0x40 (Vw 2 gx0) (rdR 2) (.ok (V', rd')) →
      V'.heap 0x40 = some (RelySteps.box 1) ∧ BytesAt rd' 0x40 (rcBytes 1) ∧
        WritesOnly (rdR 2) rd' 0x40 4 := by
  refine ⟨pre_leave.exists_decRef, fun V' rd' h => ?_⟩
  obtain ⟨o, ho, h⟩ := h
  cases ho
  rw [show decRef (RelySteps.box 2).1.rc = some 1 by decide] at h
  simp only [show ((1 : Int) = (RelySteps.box 2).1.rc) = False by decide, ite_false] at h
  obtain ⟨o', ho', rfl, hw, hb⟩ := h
  cases ho'
  refine ⟨?_, hb, hw⟩
  show (Vw 2 gx0).heap.setRc 0x40 1 0x40 = _
  rw [setRc_Vw]; rfl

/-- **`lean_dec_ref` at the pending-copy fixture** (its root at `1`):
an `.ok` outcome, through the deletion. -/
theorem outcome_copy_decRef {rd : ByteReader} (hV : DropGlobal.V.WF .aarch64_va48 rd) :
    ∃ V' rd', DecRef 0x400 DropGlobal.V rd (.ok (V', rd')) :=
  (DropGlobal.pre hV).exists_decRef

/-! ### The cold path's deletion at `-1`, and the byte frame

A constructor `M` at `-1` (multi-threaded, one reference: the cold path's
`fetch_add` returns `-1`) whose fields are two boxes at `-2`, each also
held by a thread. The drop frees `M` alone and moves both boxes to `-1`:
every outcome writes both count words, and every byte between them (from
the first box's header after its count word, at `0x44`, through the gap to
the byte below the second count word, at `0x7f`) is the old one. -/

def M : Obj := (⟨-1, 24, 2, 0⟩, .ctor [0x40, 0x80] [])

def lM : List (Nat × Obj) := [(0x400, M), (0x40, DropGlobal.box (-2)), (0x80, DropGlobal.box (-2))]

def VM : AllocView := ⟨.ofList lM, [], [(0x400, 24), (0x40, 16), (0x80, 16)]⟩

def hlM : List (Nat × Nat) := [(0x400, 1), (0x40, 1), (0x80, 1)]

theorem invM : GlobalInv VM (heldOf hlM) [] [] :=
  ⟨globalCount_of_check (by decide), fun _ h => by cases h⟩

/-- Only `M` can be exhausted: each box keeps its thread's reference. -/
theorem exhaustsM {c : Nat} (h : DropExhausts VM.heap 0x400 c) : c = 0x400 := by
  induction h with
  | @mk c o n R ho hn hR _ hle ih =>
    by_cases e : c = 0x400
    · exact e
    have key : ∀ p ∈ lM, p.1 ≠ 0x400 → (rcKind p.2.1.rc).logical.all
        fun n => edgesFrom VM.heap [0x400] p.1 + single 0x400 p.1 < n := by decide
    have k := key (c, o) (mem_of_lookup ho) e
    rw [hn] at k
    have hlt : edgesFrom VM.heap [0x400] c + single 0x400 c < n := by simpa using k
    have hle' : n ≤ edgesFrom VM.heap R c + single 0x400 c := hle
    have := edgesFrom_le_of_sub (H := VM.heap) (S := [0x400]) hR (by decide)
      (fun b hb => by simp [ih b hb]) c
    omega

theorem preM {rd : ByteReader} (hV : VM.WF .aarch64_va48 rd) :
    DropPreGlobal .aarch64_va48 (heldOf hlM) (heldOf [(0x400, 1)]) [] [] 0x400 VM rd := by
  refine ⟨invM, fun q => ?_, by decide, DropLedgerOK.nil _ _, hV.dropCountWords rfl,
    hV.dropFrees fun c hc o ho => ?_⟩
  · simp only [heldOf, hlM, List.lookup]
    by_cases e : q = 0x400
    · subst e; decide
    · simp [beq_false_of_ne e]
  · obtain rfl := exhaustsM hc
    rw [show VM.heap 0x400 = some M from rfl] at ho; cases ho
    exact ⟨⟨24, by simp [VM]⟩, by unfold Packable; decide, fun _ _ => by simp [M]⟩

/-- Some bytes encode the heap, and the view's blocks are its objects'. -/
theorem wfM : ∃ rd, VM.WF .aarch64_va48 rd := by
  obtain ⟨rd, h, hW⟩ := HeapListOK.encodes_within (A := .aarch64_va48) (l := lM) (by decide) (by decide)
  refine ⟨rd, h, List.nodup_nil, by simp [VM], by decide, fun b hb => ?_, hW⟩
  have key : ∀ b ∈ VM.blocks, ((LeanHeap.ofList lM b.1).any fun o => decide (o.extent ≤ b.2)) ∧
      (∀ p ∈ lM, p.1 ≠ b.1 → b.1 + b.2 ≤ p.1 ∨ p.1 + p.2.extent ≤ b.1) ∧
      ObjAddrOK .aarch64_va48 b.1 b.2 := by
    decide
  obtain ⟨k1, k2, k3⟩ := key b hb
  unfold AllocView.BlockOK
  refine ⟨?_, fun c oc hc hne => k2 (c, oc) (mem_of_lookup hc) hne, fun q hq => ?_, k3⟩
  · cases hH : LeanHeap.ofList lM b.1 with
    | none => rw [hH] at k1; cases k1
    | some o => rw [hH] at k1; exact ⟨o, hH, by simpa using k1⟩
  · simp [VM] at hq

theorem loopM : delLoop VM.heap 1 (cnt₀ VM.heap) 0x400 [] = some [0x400] := by decide

/-- A byte below `M` and outside both count words is kept by every
outcome of the drop. -/
theorem keptM {rd rd' : ByteReader} {H' : LeanHeap}
    (hb : DeletionBytes VM.blocks VM.heap H' [0x400] rd rd') {x : Nat} (hx : x < 0x400)
    (h40 : 0x44 ≤ x ∨ x < 0x40) (h80 : 0x84 ≤ x ∨ x < 0x80) : rd' x = rd x := by
  refine hb.1 x (fun c hc _ _ => ?_) (fun c hc _ _ => ?_) (fun c o _ ho _ _ => ?_)
  · simp only [List.mem_singleton] at hc; subst hc; exact .inl hx
  · simp only [List.mem_singleton] at hc; subst hc; exact .inl hx
  · have hm := mem_of_lookup (l := lM) ho
    simp only [lM, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega

/-- **The cold path's deletion at `-1`**: an outcome exists, and every
outcome frees `M`, moves both boxes to `-1`, writes `-1` into both count
words, and keeps every byte between them (`0x44` to `0x7f`). -/
theorem outcome_free {rd : ByteReader} (hV : VM.WF .aarch64_va48 rd) :
    (∃ V' rd', DecRefCold 0x400 VM rd (.ok (V', rd'))) ∧
    ∀ V' rd', DecRefCold 0x400 VM rd (.ok (V', rd')) →
      V'.heap 0x400 = none ∧ V'.heap 0x40 = some (DropGlobal.box (-1)) ∧
      V'.heap 0x80 = some (DropGlobal.box (-1)) ∧
      BytesAt rd' 0x40 (rcBytes (-1)) ∧ BytesAt rd' 0x80 (rcBytes (-1)) ∧
      ∀ x, 0x44 ≤ x → x < 0x80 → rd' x = rd x := by
  refine ⟨(preM hV).exists_decRefCold, fun V' rd' h => ?_⟩
  obtain ⟨o, ho, h⟩ := h
  rw [show VM.heap 0x400 = some M from rfl] at ho; cases ho
  rw [show decRefCold M.1.rc = none by decide] at h
  obtain ⟨F, H', hD, rfl, hb⟩ := h
  obtain ⟨fuel, hf⟩ := hD.lifo
  have hF := delLoop_det hf loopM
  subst hF
  obtain ⟨r₁, h₁, e₁⟩ := hD.survivors 0x40 (DropGlobal.box (-2)) rfl (by decide)
  rw [show decN (DropGlobal.box (-2)).1.rc (edgesFrom VM.heap [0x400] 0x40) = some (-1) by decide] at h₁
  cases h₁
  obtain ⟨r₂, h₂, e₂⟩ := hD.survivors 0x80 (DropGlobal.box (-2)) rfl (by decide)
  rw [show decN (DropGlobal.box (-2)).1.rc (edgesFrom VM.heap [0x400] 0x80) = some (-1) by decide] at h₂
  cases h₂
  exact ⟨hD.freed 0x400 (by simp), e₁, e₂, hb.2 _ _ _ rfl e₁ (by decide), hb.2 _ _ _ rfl e₂ (by decide),
    fun x h1 h2 => keptM hb (by omega) (.inl h1) (.inr h2)⟩

/-- The fixture is not vacuous: some bytes encode it. -/
example : ∃ rd, VM.WF .aarch64_va48 rd ∧ ∃ V' rd', DecRefCold 0x400 VM rd (.ok (V', rd')) :=
  let ⟨rd, hV⟩ := wfM
  ⟨rd, hV, (outcome_free hV).1⟩

/-! ## Each premise is needed -/

/-- The objects of `a → [c, c]`, both at `-1`. -/
def lN : List (Nat × Obj) := [(0x100, node (-1) [0x200, 0x200]), (0x200, node (-1) [])]

def HN : LeanHeap := .ofList lN

/-- The loop queues `c` twice. -/
theorem loopN : delLoop HN 3 (cnt₀ HN) 0x100 [] = some [0x100, 0x200, 0x200] := by decide

theorem no_deletionN {F : List Nat} {H' : LeanHeap} : ¬ Deletion HN 0x100 F H' := fun h => by
  obtain ⟨fuel, hf⟩ := h.lifo
  have hF := delLoop_det hf loopN
  have := h.nodup
  rw [hF] at this
  revert this; decide

/-- `c` can be exhausted by the drop of `a` (`a`'s two slots). -/
theorem exhN : DropExhausts HN 0x100 0x200 :=
  .mk (n := 1) [0x100] rfl (by decide) (by decide)
    (fun b hb => by
      simp only [List.mem_singleton] at hb; subst hb
      exact .mk (n := 1) [] rfl (by decide) List.nodup_nil (by simp) (by decide))
    (by decide)

/-- **The global count** (`N₀`): the same heap with no ledger entry, so
`c`'s count `1` is below its two references; the ledger premise holds
(vacuously), the root is held and at its final drop, and no deletion
exists. -/
theorem N₀ : ¬ GlobalCount HN (heldOf [(0x100, 1)]) [] [] ∧ DropLedgerOK [] HN 0x100 ∧
    1 ≤ heldOf [(0x100, 1)] 0x100 ∧ (∀ o, HN 0x100 = some o → decRef o.1.rc = none) ∧
    ¬ ∃ F H', Deletion HN 0x100 F H' :=
  ⟨fun h => by
      have := h.count_eq (T := [0x100, 0x200]) ⟨by decide, fun a ha => lookup_isSome_mem (l := lN) ha⟩
        (a := 0x200) (n := 1) rfl (by simp) (by decide)
      revert this; decide,
    DropLedgerOK.nil _ _, by decide, fun o ho => by cases ho; decide,
    fun ⟨_, _, h⟩ => no_deletionN h⟩

/-- **The ledger's target restriction** (`N₁`): a pending increment on
`c`. The global count holds, the root is held and at its final drop, the
ledger premise fails while its source restriction holds, and no deletion
exists. -/
theorem N₁ : GlobalCount HN (heldOf [(0x100, 1)]) [.incPending 0x200] [] ∧
    1 ≤ heldOf [(0x100, 1)] 0x100 ∧ (∀ o, HN 0x100 = some o → decRef o.1.rc = none) ∧
    (∀ x ∈ [InFlight.incPending 0x200], ∀ c, DropExhausts HN 0x100 c → x.src ≠ some c) ∧
    ¬ DropLedgerOK [.incPending 0x200] HN 0x100 ∧ ¬ ∃ F H', Deletion HN 0x100 F H' :=
  ⟨globalCount_of_check (by decide), by decide, fun o ho => by cases ho; decide,
    fun x hx _ _ => by simp only [List.mem_singleton] at hx; subst hx; simp [InFlight.src],
    fun h => by have := (h _ (List.mem_singleton_self _) 0x200 exhN).1 rfl; simp [InFlight.src] at this,
    fun ⟨_, _, h⟩ => no_deletionN h⟩

/-- **The ledger's source restriction** (`N₂`): a `stale` entry from `a`
to `c` instead; its target restriction holds. -/
theorem N₂ : GlobalCount HN (heldOf [(0x100, 1)]) [.stale 0x100 0x200] [] ∧
    1 ≤ heldOf [(0x100, 1)] 0x100 ∧ (∀ o, HN 0x100 = some o → decRef o.1.rc = none) ∧
    (∀ x ∈ [InFlight.stale 0x100 0x200], ∀ c, DropExhausts HN 0x100 c →
      x.target = c → x.src.isSome) ∧
    ¬ DropLedgerOK [.stale 0x100 0x200] HN 0x100 ∧ ¬ ∃ F H', Deletion HN 0x100 F H' :=
  ⟨globalCount_of_check (by decide), by decide, fun o ho => by cases ho; decide,
    fun x hx _ _ _ => by simp only [List.mem_singleton] at hx; subst hx; simp [InFlight.src],
    fun h => (h _ (List.mem_singleton_self _) 0x100
      (.mk (n := 1) [] rfl (by decide) List.nodup_nil (by simp) (by decide))).2 rfl,
    fun ⟨_, _, h⟩ => no_deletionN h⟩

/-- A root at count 1 whose only reference is its own slot. -/
def HS : LeanHeap := .ofList [(0x100, node 1 [0x100])]

theorem loopS : ∀ fuel, delLoop HS fuel (cnt₀ HS) 0x100 [] = none
  | 0 => rfl
  | fuel + 1 => by
    have : delLoop HS (fuel + 1) (cnt₀ HS) 0x100 [] =
        (delLoop HS fuel (cnt₀ HS) 0x100 []).map (0x100 :: ·) := rfl
    rw [this, loopS fuel]; rfl

/-- **The held reference** (`N₃`): held by no thread, the root's count is
its own slot's. The global count and the ledger premise hold and the root
is at its final drop, but it is not held, and no deletion exists: the
loop frees the root, its slot's drop queues it again, and it never ends. -/
theorem N₃ : GlobalCount HS (heldOf []) [] [] ∧ DropLedgerOK [] HS 0x100 ∧
    (∀ o, HS 0x100 = some o → decRef o.1.rc = none) ∧ ¬ 1 ≤ heldOf [] 0x100 ∧
    ¬ ∃ F H', Deletion HS 0x100 F H' :=
  ⟨globalCount_of_check (by decide), DropLedgerOK.nil _ _, fun o ho => by cases ho; decide, by decide,
    fun ⟨F, H', h⟩ => by
      obtain ⟨fuel, hf⟩ := h.lifo
      rw [show (fun c => ((HS c).map (·.1.rc)).getD 0) = cnt₀ HS from rfl, loopS] at hf
      cases hf⟩

/-- A root at count 2, held twice. -/
def HT : LeanHeap := .ofList [(0x100, node 2 [])]

/-- **The final drop** (`N₄`): the global count and the ledger premise hold
and the root is held, but one drop does not free it, and no deletion of
it exists. -/
theorem N₄ : GlobalCount HT (heldOf [(0x100, 2)]) [] [] ∧ DropLedgerOK [] HT 0x100 ∧
    1 ≤ heldOf [(0x100, 2)] 0x100 ∧ ¬ (∀ o, HT 0x100 = some o → decRef o.1.rc = none) ∧
    ¬ ∃ F H', Deletion HT 0x100 F H' :=
  ⟨globalCount_of_check (by decide), DropLedgerOK.nil _ _, by decide,
    fun h => by have := h _ rfl; revert this; decide,
    fun ⟨F, H', h⟩ => by
      have hF := h.head
      cases F with
      | nil => cases hF
      | cons x F =>
        simp only [List.head?_cons, Option.some.injEq] at hF
        subst hF
        obtain ⟨o, ho, hd⟩ := h.order 0 (by simp)
        simp only [List.getElem_cons_zero, List.take_zero] at ho hd
        rw [show HT 0x100 = some (node 2 []) from rfl] at ho
        cases ho
        revert hd; decide⟩

end LeanObjectModelTests.DropTotal
