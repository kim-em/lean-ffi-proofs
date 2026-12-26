/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.EpisodeReplay

/-!
# A whole drop's cascade: two writes to one count in one block (REPLAY-READS)

`CallWitnessMatch.frozenWrites` bounds a block's writes to a count only
between frozen counts. This file shows that the narrower bound is one a real
run can meet, though a whole drop writes a surviving shared, unfrozen count
once per slot of what it frees: several writes in one block.

- **In a replayed run** (`Run`): the call (thread 0, `EpisodeReplay`'s
  context `C`) holds the box (`0x40`). Another thread holds an exclusive
  parent (`0x200`, count 1) whose two slots are the box, and the
  persistent constructor at `0x100` holds one more slot: the box is at `-4`.
  - The other thread's last drop of the parent is an `OtherStepT` edge
    (`EnvStepX.prim`, `PrimX.decRef`, `env0`). It frees the parent and
    writes the box twice, `-4` to `-3` to `-2`.
  - The call then tests the box at `-2` and lands its checked add, at
    `-3`.
  - The run is replayed (`cascade_replay`), for bytes that encode the
    entry's heap (`wf0`).
  - The replay is matched to a coherent witness whose box modifications
    are `-4`, `-3`, `-2` (the cascade's two `dec`s) and the call's landing
    `-3` (`cascade_run_match`, `cascade_run_admitted`). Across the
    cascade's block, the box's current modification moves by two
    (`cascade_run_two_writes`), and the call's check reads the cascade's
    second write (`cascade_run_reads`).
  - **`frozenWrites` is trivial there**: no endpoint is frozen (every
    count of the box is above `LEAN_RC_STICKY`), so its premise
    `Frozen u.rc` fails at every block. The test's content is that the
    other fields accept the two-write block in a real run with a call
    check and landing:
    - `cut`, `sameLife`, `modMono`;
    - the call's `check`, `land` and `pair`: there is one call check, at
      block 1, and its landing, at block 2. `pair` holds by the constant
      record map, as there is one record. `exitOpen` is vacuous here,
      since the check is followed by its landing; `ReplayReads`'s
      `prefix_open` exercises it.
- **Cut to cut** (`cascadeStep`, `cascade_admitted`): the same cascade on
  a heap of the parent and the child alone, `-3` to `-1`. It is a
  `PrimX.decRef` step whose states the history's cuts match, matched for
  every context. This is a helper, with no call step.
-/

namespace LeanObjectModelTests.ReplayReadsCascade

open LeanObjectModel LeanObjectModel.EpisodeReplay LeanObjectModel.ActorWitness
open LeanObjectModelTests.GlobalInv

private abbrev A : AddrProfile := .aarch64_va48

/-! ## The heap and the drop -/

/-- The parent: a constructor whose two fields are both `c`. -/
def P : Obj := (⟨1, 24, 2, 0⟩, .ctor [0x200, 0x200] [])

/-- The child, a constructor with no fields at the count `rc`. -/
def leaf (rc : Int) : Obj := (⟨rc, 8, 0, 0⟩, .ctor [] [])

def l : List (Nat × Obj) := [(0x100, P), (0x200, leaf (-3))]

/-- The thread holds `P` once and `c` once: `c`'s count, `-3`, is its
two slots in `P` and that reference. -/
def hl : List (Nat × Nat) := [(0x100, 1), (0x200, 1)]

/-- The dropping invocation's references: its one to `P`. -/
def own : Nat → Nat := heldOf [(0x100, 1)]

def V : AllocView := ⟨.ofList l, [], [(0x100, 24), (0x200, 8)]⟩

theorem heap_P : V.heap 0x100 = some P := rfl

theorem inv : GlobalInv V (heldOf hl) [] [] :=
  ⟨globalCount_of_check (by decide), fun _ h => by cases h⟩

theorem own_le (q : Nat) : own q ≤ heldOf hl q := by
  simp only [own, heldOf, hl, List.lookup]
  by_cases h1 : q = 0x100
  · subst h1; decide
  · by_cases h2 : q = 0x200
    · subst h2; decide
    · simp [beq_false_of_ne h1, beq_false_of_ne h2]

/-- The only object the drop of `P` can exhaust is `P`: `c` keeps the
thread's reference. -/
theorem exhausts_eq {c : Nat} (h : DropExhausts V.heap 0x100 c) : c = 0x100 := by
  induction h with
  | @mk c o n R ho hn hR _ hle ih =>
    by_cases e : c = 0x100
    · exact e
    have key : ∀ p ∈ l, p.1 ≠ 0x100 → (rcKind p.2.1.rc).logical.all
        fun n => edgesFrom V.heap [0x100] p.1 + single 0x100 p.1 < n := by decide
    have k := key (c, o) (mem_of_lookup ho) e
    rw [hn] at k
    have hlt : edgesFrom V.heap [0x100] c + single 0x100 c < n := by simpa using k
    have hle' : n ≤ edgesFrom V.heap R c + single 0x100 c := hle
    have := edgesFrom_le_of_sub (H := V.heap) (S := [0x100]) hR (by decide)
      (fun b hb => by simp [ih b hb]) c
    omega

theorem pre {rd : ByteReader} (hV : V.WF A rd) : DropPreGlobal A (heldOf hl) own [] [] 0x100 V rd := by
  refine ⟨inv, own_le, by decide, DropLedgerOK.nil _ _, hV.dropCountWords rfl,
    hV.dropFrees fun c hc o ho => ?_⟩
  obtain rfl := exhausts_eq hc
  rw [heap_P] at ho; cases ho
  exact ⟨⟨24, by simp [V]⟩, by unfold Packable; decide, fun _ _ => by simp [P]⟩

/-- Some bytes encode the heap, and the view's blocks are its objects'. -/
theorem wf : ∃ rd, V.WF A rd := by
  obtain ⟨rd, h, hW⟩ := HeapListOK.encodes_within (A := A) (l := l) (by decide) (by decide)
  refine ⟨rd, h, List.nodup_nil, by simp [V], by decide, fun b hb => ?_, hW⟩
  have key : ∀ b ∈ V.blocks, ((LeanHeap.ofList l b.1).any fun o => decide (o.extent ≤ b.2)) ∧
      (∀ p ∈ l, p.1 ≠ b.1 → b.1 + b.2 ≤ p.1 ∨ p.1 + p.2.extent ≤ b.1) ∧ ObjAddrOK A b.1 b.2 := by
    decide
  obtain ⟨k1, k2, k3⟩ := key b hb
  unfold AllocView.BlockOK
  refine ⟨?_, fun c oc hc hne => k2 (c, oc) (mem_of_lookup hc) hne, fun q hq => ?_, k3⟩
  · cases hH : LeanHeap.ofList l b.1 with
    | none => rw [hH] at k1; cases k1
    | some o => rw [hH] at k1; exact ⟨o, hH, by simpa using k1⟩
  · simp [V] at hq

/-- The heap after the drop: `P` freed, `c` at `-1`. -/
def l' : List (Nat × Obj) := [(0x200, leaf (-1))]

def H' : LeanHeap := .ofList l'

theorem H'_eq {c : Nat} (h1 : c ≠ 0x100) (h2 : c ≠ 0x200) : H' c = V.heap c := by
  simp only [H', V, LeanHeap.ofList, l', l, List.lookup, beq_false_of_ne h1, beq_false_of_ne h2]

/-- The cascade: `c` receives two drops, `-3` to `-2` to `-1`. -/
theorem cascade_decN : decN (-3) 2 = some (-1) := by decide

theorem del : Deletion V.heap 0x100 [0x100] H' where
  nodup := by decide
  head := rfl
  lifo := ⟨1, by decide⟩
  order := by
    intro i hi
    simp only [List.length_singleton, Nat.lt_one_iff] at hi; subst hi
    refine ⟨P, rfl, ?_⟩
    simp [edgesFrom]
    decide
  freed := by
    intro c hc
    simp only [List.mem_singleton] at hc; subst hc; rfl
  survivors := by
    intro c o hc hcF
    have hm := mem_of_lookup hc
    simp only [l, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp at hcF
    · exact ⟨_, by decide, rfl⟩
  absent := by
    intro c hc
    by_cases h1 : c = 0x100
    · subst h1; cases hc
    · by_cases h2 : c = 0x200
      · subst h2; cases hc
      · rw [H'_eq h1 h2, hc]

/-- The bytes after the drop: `c`'s `m_rc` holds `-1`. -/
def rd' (rd : ByteReader) : ByteReader := fun x =>
  if 0x200 ≤ x ∧ x < 0x204 then (rcBytes (-1))[x - 0x200]? else rd x

theorem bytes (rd : ByteReader) : DeletionBytes V.blocks V.heap H' [0x100] rd (rd' rd) := by
  have changed : ∀ c o o', V.heap c = some o → H' c = some o' → o'.1.rc ≠ o.1.rc →
      c = 0x200 ∧ o' = leaf (-1) := by
    intro c o o' hc hc' hne
    by_cases h1 : c = 0x100
    · subst h1; cases hc'
    · by_cases h2 : c = 0x200
      · subst h2; cases hc'; exact ⟨rfl, rfl⟩
      · rw [H'_eq h1 h2, hc] at hc'; cases hc'; exact absurd rfl hne
  refine ⟨fun x _ _ hrc => ?_, fun c o o' hc hc' hne => ?_⟩
  · have k1 := hrc 0x200 (leaf (-3)) (leaf (-1)) rfl rfl (by decide)
    simp only [rd']
    split
    · omega
    · rfl
  · obtain ⟨rfl, rfl⟩ := changed c o o' hc hc' hne
    intro i hi
    have hi' : i < 4 := by simpa [rcBytes, leBytes] using hi
    simp only [rd', show 0x200 ≤ 0x200 + i ∧ 0x200 + i < 0x204 by omega, and_self, ↓reduceIte,
      Nat.add_sub_cancel_left]
    exact List.getElem?_eq_getElem hi

def V' : AllocView := { V with heap := H', blocks := V.blocks.filter fun b => b.1 ∉ [0x100] }

theorem drop (rd : ByteReader) : DecRef 0x100 V rd (.ok (V', rd' rd)) :=
  ⟨P, rfl, ⟨[0x100], H', del, rfl, bytes rd⟩⟩

/-- No skipped drop: `c`'s count is tracked. -/
theorem skips : DropSkips V.heap H' 0x100 [] := by
  refine .inr ⟨[0x100], del, by simp, fun c => ?_⟩
  simp only [List.count_nil, deletionSkipped]
  by_cases h1 : c = 0x100
  · subst h1; decide
  by_cases h2 : c = 0x200
  · subst h2; decide
  · simp [V, l, LeanHeap.ofList, List.lookup, beq_false_of_ne h1, beq_false_of_ne h2]

/-- The state before the drop. -/
def g0 (rd : ByteReader) : GState := { V := V, rd := rd, held := heldOf hl, L := [], D := [] }

/-- **The cascade, a primitive step**: the thread's last drop of `P`, a
`PrimX.decRef` step, frees `P` and leaves `c` at `-1`. -/
theorem cascadeStep {rd : ByteReader} (hV : V.WF A rd) :
    PrimX A (single 0x100) (fun _ => 0) (g0 rd) V' (rd' rd) ((g0 rd).L ++ []) :=
  .decRef (L₂ := []) (pre hV) (drop rd) (by simp) skips

/-! ## The block: cuts either side, a count replay -/

def x0 : Snapshot :=
  ⟨fun a => if a = 0x100 then some ⟨1, 0⟩ else if a = 0x200 then some ⟨-3, 0⟩ else none, []⟩

def x1 : Snapshot := ⟨fun a => if a = 0x200 then some ⟨-1, 0⟩ else none, []⟩

def hist : History := ⟨x0, [⟨.ordinary, none, x1⟩]⟩

theorem x0_matches (rd : ByteReader) : x0.matches (g0 rd) := by
  refine ⟨fun a => ?_, by simp [x0, g0]⟩
  simp only [x0, g0, V, List.not_mem_nil, ↓reduceIte, LeanHeap.ofList, l, List.lookup]
  by_cases h1 : a = 0x100
  · subst h1; rfl
  by_cases h2 : a = 0x200
  · subst h2; rfl
  · simp [h1, h2, beq_false_of_ne h1, beq_false_of_ne h2]

theorem x1_matches (rd : ByteReader) : x1.matches { g0 rd with V := V', rd := rd' rd } := by
  refine ⟨fun a => ?_, by simp [x1, g0]⟩
  simp only [x1, g0, V', H', List.not_mem_nil, ↓reduceIte, LeanHeap.ofList, l', List.lookup]
  by_cases h2 : a = 0x200
  · subst h2; rfl
  · simp [h2, beq_false_of_ne h2]

theorem not_frozen_m3 : ¬ Frozen (-3) := by
  simp only [Frozen, Layout.rcStuckSt, Layout.rcSticky, Layout.intMin, Layout.rcIncMax]; omega

theorem not_frozen_m1 : ¬ Frozen (-1) := by
  simp only [Frozen, Layout.rcStuckSt, Layout.rcSticky, Layout.intMin, Layout.rcIncMax]; omega

theorem not_frozen_1 : ¬ Frozen 1 := by
  simp only [Frozen, Layout.rcStuckSt, Layout.rcSticky, Layout.intMin, Layout.rcIncMax]; omega

theorem shared_m1 : Shared (-1) := by
  simp only [Shared, Layout.rcStuckSt, Layout.intMin, Layout.rcIncMax]; omega

theorem cascade_count : CountReplay hist := by
  refine ⟨fun x hx => ?_, fun a v hv => ?_, fun k x b hx hb => ?_⟩
  · simp only [hist, History.cuts, List.map, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · refine ⟨fun a v hv => ?_, List.nodup_nil, fun t ht => absurd ht List.not_mem_nil⟩
      simp only [x0] at hv
      split at hv
      · cases hv; unfold RcRange; decide
      · split at hv
        · cases hv; unfold RcRange; decide
        · cases hv
    · refine ⟨fun a v hv => ?_, List.nodup_nil, fun t ht => absurd ht List.not_mem_nil⟩
      simp only [x1] at hv
      split at hv
      · cases hv; unfold RcRange; decide
      · cases hv
  · simp only [hist, x0] at hv
    split at hv
    · cases hv; exact ⟨fun h => absurd h not_frozen_1, fun _ => rfl⟩
    · split at hv
      · cases hv; exact ⟨fun h => absurd h not_frozen_m3, fun _ => rfl⟩
      · cases hv
  · rcases k with _ | k
    · cases hx; cases hb
      refine ⟨rfl, fun a v hv => ?_⟩
      simp only [x1] at hv
      split at hv
      · cases hv
        rename_i ha; subst ha
        simp only [↓reduceIte, Move.amountAt]
        refine ⟨⟨fun _ => .inr ⟨shared_m1, by decide⟩, fun _ h => absurd ?_ h⟩, ?_⟩
        · simp only [Shared, Layout.rcStuckSt, Layout.intMin, Layout.rcIncMax]; omega
        · simp [not_frozen_m1]
      · cases hv
    · simp [hist] at hb

/-! ## The witness and the match -/

def oc : Lifetime := ⟨0x200, 0⟩
def oP : Lifetime := ⟨0x100, 0⟩

/-- `c`'s modifications, each `dec` of the cascade one; `P`'s count. -/
def moC : List Modification := [⟨-3, none⟩, ⟨-2, none⟩, ⟨-1, none⟩]

def wC : C11Witness := ⟨fun o => if o = oc then moC else if o = oP then [⟨1, none⟩] else [], []⟩

theorem wC_coherent : Coherent wC := fun _ hc => absurd hc List.not_mem_nil

/-- **The match**: for any context, `c`'s current modification is the
first at the entry and the third after the drop. -/
def cascade_match (C : Context) : CallWitnessMatch C hist wC where
  incarnation := 0
  birth _ _ := 0
  modAt k a := if a = 0x200 then 2 * k else 0
  record _ := 0
  cut k x a v hx hv := by
    rcases k with _ | _ | k
    · cases hx
      change (if a = 0x100 then _ else if a = 0x200 then _ else none) = some v at hv
      split at hv
      · cases hv; rename_i ha; subst ha; exact ⟨⟨1, none⟩, rfl, rfl⟩
      · split at hv
        · cases hv; rename_i ha; subst ha; exact ⟨⟨-3, none⟩, rfl, rfl⟩
        · cases hv
    · cases hx
      change (if a = 0x200 then _ else none) = some v at hv
      split at hv
      · cases hv; rename_i ha; subst ha; exact ⟨⟨-1, none⟩, rfl, rfl⟩
      · cases hv
    · simp [hist, History.cuts] at hx
  sameLife _ _ _ _ _ _ _ _ _ _ := rfl
  modMono k _ _ a _ _ _ _ _ _ := by
    show (if a = 0x200 then 2 * k else 0) ≤ (if a = 0x200 then 2 * (k + 1) else 0)
    split <;> omega
  frozenWrites k x b a u v hx hb hu hv _ hfv := by
    rcases k with _ | k
    · cases hb
      simp only [x1] at hv
      split at hv
      · cases hv; exact absurd hfv not_frozen_m1
      · cases hv
    · simp [hist] at hb
  check j b r t hb hl _ := by
    rcases j with _ | j
    · cases hb; cases hl
    · simp [hist] at hb
  land l b t hb hl _ := by
    rcases l with _ | l
    · cases hb; cases hl
    · simp [hist] at hb
  pair j _ bj _ _ _ hj hjl _ _ _ := by
    rcases j with _ | j
    · cases hj; cases hjl
    · simp [hist] at hj
  exitOpen j b _ _ _ _ _ hb hl := by
    rcases j with _ | j
    · cases hb; cases hl
    · simp [hist] at hb

/-- **Two writes in one block, admitted**: the block moves `c`'s current
modification from the first to the third, from `-3` to `-1`, between
shared, unfrozen counts; `frozenWrites` does not constrain it. -/
theorem cascade_two_writes (C : Context) :
    (cascade_match C).modAt 1 0x200 = (cascade_match C).modAt 0 0x200 + 2 ∧
      Shared (-3) ∧ Shared (-1) ∧ ¬ Frozen (-3) ∧ ¬ Frozen (-1) :=
  ⟨rfl, by simp only [Shared, Layout.rcStuckSt, Layout.intMin, Layout.rcIncMax]; omega, shared_m1,
    not_frozen_m3, not_frozen_m1⟩

/-- **The whole test**: there are bytes for which the drop is a
`PrimX.decRef` step whose states the history's cuts match, the history a
count replay, matched to a coherent witness writing `c` twice in its one
block. -/
theorem cascade_admitted (C : Context) :
    ∃ rd, PrimX A (single 0x100) (fun _ => 0) (g0 rd) V' (rd' rd) ((g0 rd).L ++ []) ∧
      x0.matches (g0 rd) ∧ x1.matches { g0 rd with V := V', rd := rd' rd } ∧
      CountReplay hist ∧ Coherent wC ∧ Nonempty (CallWitnessMatch C hist wC) := by
  obtain ⟨rd, hV⟩ := wf
  exact ⟨rd, cascadeStep hV, x0_matches rd, x1_matches rd, cascade_count, wC_coherent,
    ⟨cascade_match C⟩⟩


/-! ## The cascade inside a replayed run

The call (thread 0, `EpisodeReplay`'s context `C`) holds the box
(`0x40`); another thread holds an exclusive parent `Pb` (`0x200`) whose two
slots are the box, and the persistent constructor at `0x100` has one more
(`TempRunS.gc`): the box at `-4`. The other thread's last drop of `Pb`
(an `OtherStepT` edge, `EnvStepX.prim` of `PrimX.decRef`) frees it and
writes the box twice, `-4` to `-3` to `-2`; the call then tests the box
at `-2` and lands its checked add, `-3`. -/

namespace Run

open LeanObjectModelTests.GetSplit (Vw rdR countWord_Vw apart_Vw setRc_Vw lw)
open LeanObjectModelTests.RelySteps (setRcBytes setRcBytes_at setRcBytes_writes)
open LeanObjectModelTests.StaleInc (pInc held_inc)
open LeanObjectModelTests.TempRunS (r m₀ m₁ Q hf gc gc_extent Vw_eq heap_none access not_unshared)
open LeanObjectModelTests.EpisodeReplay (C t0 t0_wf cells cells_some snap_wf replay_100 match_cells
  setRcBytes_twice refs_t0)

/-- The parent: two slots, both the box. -/
def Pb : Obj := (⟨1, 24, 2, 0⟩, .ctor [0x40, 0x40] [])

def l0 : List (Nat × Obj) := [(0x40, RelySteps.box (-4)), (0x100, gc), (0x200, Pb)]

def V0 : AllocView := ⟨.ofList l0, [], [(0x40, 16), (0x100, 16), (0x200, 24)]⟩

/-- The call holds the box once, the other thread the parent once. -/
def hl0 : List (Nat × Nat) := [(0x40, 1), (0x200, 1)]

/-- The dropping thread's references: its one to the parent. -/
def own0 : Nat → Nat := heldOf [(0x200, 1)]

theorem heap_Pb : V0.heap 0x200 = some Pb := rfl

theorem inv0 : GlobalInv V0 (heldOf hl0) [] [] :=
  ⟨globalCount_of_check (by decide), fun _ h => by cases h⟩

theorem own0_le (q : Nat) : own0 q ≤ heldOf hl0 q := by
  simp only [own0, heldOf, hl0, List.lookup]
  by_cases h1 : q = 0x200
  · subst h1; decide
  · by_cases h2 : q = 0x40
    · subst h2; decide
    · simp [beq_false_of_ne h1, beq_false_of_ne h2]

theorem exhausts0 {c : Nat} (h : DropExhausts V0.heap 0x200 c) : c = 0x200 := by
  induction h with
  | @mk c o n R ho hn hR _ hle ih =>
    by_cases e : c = 0x200
    · exact e
    have key : ∀ p ∈ l0, p.1 ≠ 0x200 → (rcKind p.2.1.rc).logical.all
        fun n => edgesFrom V0.heap [0x200] p.1 + single 0x200 p.1 < n := by decide
    have k := key (c, o) (mem_of_lookup ho) e
    rw [hn] at k
    have hlt : edgesFrom V0.heap [0x200] c + single 0x200 c < n := by simpa using k
    have hle' : n ≤ edgesFrom V0.heap R c + single 0x200 c := hle
    have := edgesFrom_le_of_sub (H := V0.heap) (S := [0x200]) hR (by decide)
      (fun b hb => by simp [ih b hb]) c
    omega

theorem pre0 {rd : ByteReader} (hV : V0.WF A rd) :
    DropPreGlobal A (heldOf hl0) own0 [] [] 0x200 V0 rd := by
  refine ⟨inv0, own0_le, by decide, DropLedgerOK.nil _ _, hV.dropCountWords rfl,
    hV.dropFrees fun c hc o ho => ?_⟩
  obtain rfl := exhausts0 hc
  rw [heap_Pb] at ho; cases ho
  exact ⟨⟨24, by simp [V0]⟩, by unfold Packable; decide, fun _ _ => by simp [Pb]⟩

theorem wf0 : ∃ rd, V0.WF A rd := by
  obtain ⟨rd, h, hW⟩ := HeapListOK.encodes_within (A := A) (l := l0) (by decide) (by decide)
  refine ⟨rd, h, List.nodup_nil, by simp [V0], by decide, fun b hb => ?_, hW⟩
  have key : ∀ b ∈ V0.blocks, ((LeanHeap.ofList l0 b.1).any fun o => decide (o.extent ≤ b.2)) ∧
      (∀ p ∈ l0, p.1 ≠ b.1 → b.1 + b.2 ≤ p.1 ∨ p.1 + p.2.extent ≤ b.1) ∧ ObjAddrOK A b.1 b.2 := by
    decide
  obtain ⟨k1, k2, k3⟩ := key b hb
  unfold AllocView.BlockOK
  refine ⟨?_, fun c oc hc hne => k2 (c, oc) (mem_of_lookup hc) hne, fun q hq => ?_, k3⟩
  · cases hH : LeanHeap.ofList l0 b.1 with
    | none => rw [hH] at k1; cases k1
    | some o => rw [hH] at k1; exact ⟨o, hH, by simpa using k1⟩
  · simp [V0] at hq

/-- The cascade: the box receives two drops, `-4` to `-3` to `-2`. -/
theorem decN_box : decN (-4) 2 = some (-2) := by decide

theorem H1_eq {c : Nat} (h1 : c ≠ 0x40) (h2 : c ≠ 0x100) (h3 : c ≠ 0x200) :
    (Vw (-2) gc).heap c = V0.heap c := by
  simp only [Vw, lw, V0, LeanHeap.ofList, l0, List.lookup, beq_false_of_ne h1, beq_false_of_ne h2,
    beq_false_of_ne h3]

theorem del0 : Deletion V0.heap 0x200 [0x200] (Vw (-2) gc).heap where
  nodup := by decide
  head := rfl
  lifo := ⟨1, by decide⟩
  order := by
    intro i hi
    simp only [List.length_singleton, Nat.lt_one_iff] at hi; subst hi
    refine ⟨Pb, rfl, ?_⟩
    simp [edgesFrom]
    decide
  freed := by
    intro c hc
    simp only [List.mem_singleton] at hc; subst hc; rfl
  survivors := by
    intro c o hc hcF
    have hm := mem_of_lookup hc
    simp only [l0, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨_, by decide, rfl⟩
    · exact ⟨_, by decide, rfl⟩
    · simp at hcF
  absent := by
    intro c hc
    by_cases h1 : c = 0x40
    · subst h1; cases hc
    · by_cases h2 : c = 0x100
      · subst h2; cases hc
      · by_cases h3 : c = 0x200
        · subst h3; cases hc
        · rw [H1_eq h1 h2 h3, hc]

theorem setRcBytes_off (rd : ByteReader) (rc : Int) {x : Nat} (h : ¬ (0x40 ≤ x ∧ x < 0x44)) :
    setRcBytes rd rc x = rd x := by
  simp [setRcBytes, h]

theorem bytes0 (rd : ByteReader) :
    DeletionBytes V0.blocks V0.heap (Vw (-2) gc).heap [0x200] rd (setRcBytes rd (-2)) := by
  have changed : ∀ c o o', V0.heap c = some o → (Vw (-2) gc).heap c = some o' → o'.1.rc ≠ o.1.rc →
      c = 0x40 ∧ o' = RelySteps.box (-2) := by
    intro c o o' hc hc' hne
    by_cases h1 : c = 0x40
    · subst h1; cases hc'; exact ⟨rfl, rfl⟩
    · by_cases h2 : c = 0x100
      · subst h2; cases hc; cases hc'; exact absurd rfl hne
      · by_cases h3 : c = 0x200
        · subst h3; cases hc'
        · rw [H1_eq h1 h2 h3, hc] at hc'; cases hc'; exact absurd rfl hne
  refine ⟨fun x _ _ hrc => ?_, fun c o o' hc hc' hne => ?_⟩
  · have k1 := hrc 0x40 (RelySteps.box (-4)) (RelySteps.box (-2)) rfl rfl (by decide)
    exact setRcBytes_off rd _ (by omega)
  · obtain ⟨rfl, rfl⟩ := changed c o o' hc hc' hne
    exact setRcBytes_at _ _

theorem V1_eq : { V0 with heap := (Vw (-2) gc).heap, blocks := V0.blocks.filter fun b => b.1 ∉ [0x200] } =
    Vw (-2) gc := rfl

theorem drop0 (rd : ByteReader) : DecRef 0x200 V0 rd (.ok (Vw (-2) gc, setRcBytes rd (-2))) :=
  ⟨Pb, rfl, ⟨[0x200], (Vw (-2) gc).heap, del0, V1_eq.symm, bytes0 rd⟩⟩

theorem skips0 : DropSkips V0.heap (Vw (-2) gc).heap 0x200 [] := by
  refine .inr ⟨[0x200], del0, by simp, fun c => ?_⟩
  simp only [List.count_nil, deletionSkipped]
  by_cases h1 : c = 0x40
  · subst h1; decide
  by_cases h2 : c = 0x100
  · subst h2; decide
  by_cases h3 : c = 0x200
  · subst h3; decide
  · simp [V0, l0, LeanHeap.ofList, List.lookup, beq_false_of_ne h1, beq_false_of_ne h2,
      beq_false_of_ne h3]

/-! ### The run's states -/

def G0 (rd : ByteReader) : GState := ⟨V0, rd, heldOf hl0, [], [], [], [], [], [], []⟩

/-- After the cascade: the parent freed, the box at `-2`. -/
def G1 (rd : ByteReader) : GState :=
  ⟨Vw (-2) gc, setRcBytes rd (-2), heldOf [(0x40, 1)], [], [], [], [], [], [], []⟩

/-- After the call's test: its record in flight. -/
def G2 (rd : ByteReader) : GState := { G1 rd with pend := [.staleCheck 0 0x40] }

/-- The call's increment, at the unfrozen count: a write, to `-3`. -/
def G2a (rd : ByteReader) : GState :=
  ⟨Vw (-3) gc, setRcBytes (setRcBytes rd (-2)) (-3), heldOf [(0x40, 2)], [], [], [], [], [], [],
    (G2 rd).pend⟩

/-- After the call's landing: its record retired. -/
def G3 (rd : ByteReader) : GState := { G2a rd with pend := [] }

theorem held_drop (q : Nat) : heldOf [(0x40, 1)] q = heldOf hl0 q + (fun _ => 0) q - single 0x200 q := by
  by_cases h1 : q = 0x200
  · subst h1; decide
  by_cases h2 : q = 0x40
  · subst h2; decide
  · simp [heldOf, hl0, List.lookup, single, h1, beq_false_of_ne h1, beq_false_of_ne h2]

theorem inv1 (rd : ByteReader) : (G1 rd).Inv :=
  ⟨globalCount_of_check (l := lw (-2) gc) (hl := [(0x40, 1)]) (L := []) (D := []) (by decide),
    fun _ h => by cases h⟩

theorem inv2a (rd : ByteReader) : (G2a rd).Inv :=
  ⟨globalCount_of_check (l := lw (-3) gc) (hl := [(0x40, 2)]) (L := []) (D := []) (by decide),
    fun _ h => by cases h⟩

/-- **The cascade, an environment primitive**: `PrimX.decRef`. -/
theorem prim0 {rd : ByteReader} (hV : V0.WF A rd) :
    EnvPrimX A (single 0x200) (fun _ => 0) (G0 rd) (G1 rd) :=
  ⟨.decRef (L₂ := []) (pre0 hV) (drop0 rd) (by simp) skips0, funext held_drop, rfl, inv1 rd,
    rfl, rfl, rfl, rfl, rfl⟩

/-- **The cascade as another thread's step** (`OtherStepT`): it consumes
the other thread's reference to the parent, frees it (unshared, not the
call's) and writes the box, reached through the persistent constructor. -/
theorem env0 {rd : ByteReader} (hV : V0.WF A rd) {cw : Nat → Prop} :
    OtherStepT A [] Q Q 0 cw hf (single 0x200) (fun _ => 0) (r (G0 rd) m₀) (r (G1 rd) m₀) where
  step := .prim (prim0 hV)
  notCall := RunState.notCall_of_nil rfl rfl fun q => by
    show single 0x200 q + m₀ q + 0 ≤ heldOf hl0 q
    by_cases h1 : q = 0x200
    · subst h1; decide
    by_cases h2 : q = 0x40
    · subst h2; decide
    · simp [m₀, heldOf, hl0, List.lookup, single, h1, beq_false_of_ne h1, beq_false_of_ne h2]
  notPending q := by
    rw [GState.markHeld_nil rfl]
    have h1 : (r (G1 rd) m₀).g.pendHeld q = 0 := by simp [GState.pendHeld, r, G1]
    have h2 : (r (G1 rd) m₀).g.winHeld q = 0 := by simp [GState.winHeld, r, G1]
    have h3 : (r (G0 rd) m₀).g.L.count (.incPending q) = 0 := by simp [r, G0]
    rw [h1, h2, h3]
    show single 0x200 q + m₀ q + 0 + 0 + 0 + 0 ≤ heldOf hl0 q + _
    refine Nat.le_trans ?_ (Nat.le_add_right _ _)
    by_cases h1 : q = 0x200
    · subst h1; decide
    by_cases h2 : q = 0x40
    · subst h2; decide
    · simp [m₀, heldOf, hl0, List.lookup, single, h1, beq_false_of_ne h1, beq_false_of_ne h2]
  mine_eq := rfl
  access x _ := by
    by_cases e : x = 0x40
    · subst e
      exact .inr (.inl (.edge (y := 0x100) (o := gc) (.root (.inr ⟨⟨gc, rfl, rfl⟩, List.not_mem_nil⟩)) rfl
        (by show List.count _ ([] : List InFlight) < _; decide) trivial))
    · by_cases e' : x = 0x100
      · subst e'; exact .inr (.inl (.root (.inr ⟨⟨gc, rfl, rfl⟩, List.not_mem_nil⟩)))
      · by_cases e'' : x = 0x200
        · subst e''
          exact .inr (.inl (.root (.inl (by simp [r, G0, m₀, heldOf, hl0, GState.parkedHeld, GState.markHeld, GState.pendHeld]; decide))))
        · left
          change V0.heap x = none
          rw [← H1_eq e e' e'']; exact heap_none e e'
  stores x o' y hx hlt := by
    change (Vw (-2) gc).heap x = some o' at hx
    rcases Vw_eq hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd hlt (by simp [RelySteps.box, ObjBody.refs, ObjBody.fields])
    · exact absurd hlt (by change ¬ (gc.2.refs.count y < gc.2.refs.count y); exact Nat.lt_irrefl _)
  notHeld x o ho hun _ := by
    have hm := mem_of_lookup ho
    simp only [l0, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases hun
    · cases hun
    · rfl
  visibleGain x o o' y ho ho' hlt _ _ := by
    change (Vw (-2) gc).heap x = some o' at ho'
    rcases Vw_eq ho' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases ho; exact absurd hlt (by simp [RelySteps.box, ObjBody.refs, ObjBody.fields])
    · cases ho; exact absurd hlt (Nat.lt_irrefl _)
  mineTok_eq := rfl
  hfTok_eq := rfl
  tokens _ h := by rcases h with h | h <;> exact h.elim
  staleRule _ _ _ _ hne := absurd rfl hne
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  newReserved _ h := absurd h (GState.not_reserved_nil rfl _)
  writerFrame _ hw _ := by simp [GState.writers, r, G0] at hw
  callMarks := rfl
  pend_eq := .inl rfl
  pendFrame := GState.PendKept.of_nil rfl
  callChecks _ := rfl
  callWriters _ _ := rfl
  checkAccess _ _ h := absurd h (Nat.lt_irrefl _)
  callWin := rfl
  callWinRec _ _ _ _ := rfl
  noCallLoan _ _ := rfl

/-- The call's passed test of the box at `-2`. -/
theorem check1 (rd : ByteReader) : PendStepX A (fun _ => 0) (fun _ => 0) (G1 rd) (G2 rd) :=
  .staleCheck (t := 0) (o := RelySteps.box (-2)) (by decide) List.not_mem_nil List.not_mem_nil rfl
    (countWord_Vw _ _ gc_extent (by unfold RcRange; decide)) (by decide) (by decide)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem own_check1 (rd : ByteReader) {cw : Nat → Prop} [DecidablePred cw] :
    OwnStepS A [] Q Q 0 cw hf (fun _ => 0) (fun _ => 0) (r (G1 rd) m₀) (r (G2 rd) m₀) :=
  .check (check1 rd) rfl (.inl ⟨fun _ hw _ => by simp [GState.writers, r, G1] at hw,
    .root (.inl (by simp [r, m₀, heldOf]))⟩) rfl rfl rfl (GState.callIdle_nil rfl) rfl rfl

theorem inc2 (rd : ByteReader) : IncRefN 0x40 1 (G2 rd).V (G2 rd).rd (.ok ((G2a rd).V, (G2a rd).rd)) :=
  ⟨RelySteps.box (-2), rfl, by
      show Vw (-3) gc = { Vw (-2) gc with
        heap := (Vw (-2) gc).heap.setRc 0x40 (incRefN (RelySteps.box (-2)).1.rc 1) }
      rw [show incRefN (RelySteps.box (-2)).1.rc 1 = -3 by decide, setRc_Vw]; rfl,
    setRcBytes_writes _ _, by
      show BytesAt _ 0x40 (rcBytes (incRefN (RelySteps.box (-2)).1.rc 1))
      rw [show incRefN (RelySteps.box (-2)).1.rc 1 = -3 by decide]; exact setRcBytes_at _ _⟩

theorem prim2 (rd : ByteReader) : EnvPrim A (fun _ => 0) pInc (G2 rd) (G2a rd) := by
  have hp : Prim A (fun _ => 0) (fun q => if q = 0x40 then 1 else 0) (G2 rd) (G2a rd).V (G2a rd).rd
      ((G2 rd).L ++ List.replicate (incSkipped (RelySteps.box (-2)).1.rc 1) (.skippedInc 0x40)) :=
    .incRefN (o := RelySteps.box (-2)) List.not_mem_nil rfl (by unfold RcRange; decide)
      (countWord_Vw _ _ gc_extent (by unfold RcRange; decide))
      (fun _ _ _ => apart_Vw _ _ gc_extent) (by decide) (inc2 rd)
  rw [show (G2 rd).L ++ List.replicate (incSkipped (RelySteps.box (-2)).1.rc 1) (InFlight.skippedInc 0x40) =
    (G2a rd).L by rw [show incSkipped (RelySteps.box (-2)).1.rc 1 = 0 by decide]; rfl] at hp
  exact ⟨hp, funext held_inc, rfl, inv2a rd, rfl, rfl, rfl, rfl, rfl⟩

/-- **The call's checked add landing** at `-2`: a write, to `-3`. -/
theorem land2 (rd : ByteReader) : CheckedLand A 0 0x40 1 (G2 rd) (G3 rd) :=
  ⟨(show List.count (PendingOp.staleCheck 0 0x40) [PendingOp.staleCheck 0 0x40] = 1 by decide), Nat.le_refl _, by decide, ⟨_, rfl, by decide, by decide⟩, G2a rd,
    ⟨G2a rd, prim2 rd, .refl, rfl, rfl, rfl, rfl, rfl, rfl⟩, .inl rfl, rfl, rfl⟩

theorem raw2 (rd : ByteReader) : RawLand A 0 t0 (G2 rd) (G3 rd) := by
  refine ⟨(show List.count (PendingOp.staleCheck 0 0x40) [PendingOp.staleCheck 0 0x40] = 1 by decide), countWord_Vw _ _ gc_extent (by unfold RcRange; decide), apart_Vw _ _ gc_extent,
    ?_, G2a rd, ?_, ?_⟩
  · refine ⟨RelySteps.box (-2), rfl, ?_, ?_, ?_⟩
    · show Vw (-3) gc = { Vw (-2) gc with heap := (Vw (-2) gc).heap.setRc 0x40 (wrap32 (-2 - 1)) }
      rw [show wrap32 (-2 - 1) = -3 by decide, setRc_Vw]; rfl
    · exact setRcBytes_writes _ _
    · show BytesAt (setRcBytes (setRcBytes rd (-2)) (-3)) 0x40 (rcBytes (wrap32 (-2 - 1)))
      rw [show wrap32 (-2 - 1) = -3 by decide]; exact setRcBytes_at _ _
  · rw [refs_t0]; exact prim2 rd
  · rfl

/-! ### The history and its replay -/

/-- The entry's live counts: the box at `-4`, the constructor, the parent. -/
def cells0 : Nat → Option Cell := fun a =>
  if a = 0x40 then some ⟨-4, 0⟩ else if a = 0x100 then some ⟨0, 0⟩ else
    if a = 0x200 then some ⟨1, 0⟩ else none

def y0 : Snapshot := ⟨cells0, []⟩
def y1 : Snapshot := ⟨cells (-2) 0, []⟩
def y2 : Snapshot := ⟨cells (-2) 0, [t0]⟩
def y3 : Snapshot := ⟨cells (-3) 0, []⟩

def histR : History :=
  ⟨y0, [⟨.ordinary, none, y1⟩, ⟨.opens t0, some (.check (-2)), y2⟩, ⟨.lands t0, some .land, y3⟩]⟩

def trR (rd : ByteReader) : List RunStep :=
  [⟨false, single 0x200, fun _ => 0, r (G1 rd) m₀⟩, ⟨true, fun _ => 0, fun _ => 0, r (G2 rd) m₀⟩,
    ⟨true, fun _ => 0, pInc, r (G3 rd) m₁⟩]

theorem shared_m2 : Shared (-2) := by
  simp only [Shared, Layout.rcStuckSt, Layout.intMin, Layout.rcIncMax]; omega
theorem shared_m3 : Shared (-3) := by
  simp only [Shared, Layout.rcStuckSt, Layout.intMin, Layout.rcIncMax]; omega
theorem shared_m4 : Shared (-4) := by
  simp only [Shared, Layout.rcStuckSt, Layout.intMin, Layout.rcIncMax]; omega
theorem not_frozen_lt {rc : Int} (h : Layout.rcSticky < rc) : ¬ Frozen rc := fun hf => by
  have := hf.2; omega
theorem sticky_lt_m4 : Layout.rcSticky < -4 := by decide

theorem cells0_some {a : Nat} {v : Cell} (h : cells0 a = some v) :
    (a = 0x40 ∧ v = ⟨-4, 0⟩) ∨ (a = 0x100 ∧ v = ⟨0, 0⟩) ∨ (a = 0x200 ∧ v = ⟨1, 0⟩) := by
  unfold cells0 at h
  split at h
  · cases h; exact .inl ⟨by assumption, rfl⟩
  · split at h
    · cases h; exact .inr (.inl ⟨by assumption, rfl⟩)
    · split at h
      · cases h; exact .inr (.inr ⟨by assumption, rfl⟩)
      · cases h

theorem histR_wf : ∀ x ∈ histR.cuts, x.WF := by
  intro x hx
  simp only [histR, History.cuts, List.map, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · refine ⟨fun a v hv => ?_, List.nodup_nil, fun t ht => absurd ht List.not_mem_nil⟩
    rcases cells0_some hv with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> (unfold RcRange; decide)
  · exact snap_wf (by unfold RcRange; decide) shared_m2 List.nodup_nil (fun _ h => absurd h List.not_mem_nil)
  · exact snap_wf (by unfold RcRange; decide) shared_m2 (by decide) fun t ht => by
      simp only [List.mem_singleton] at ht; subst ht; exact ⟨t0_wf, rfl⟩
  · exact snap_wf (by unfold RcRange; decide) shared_m3 List.nodup_nil (fun _ h => absurd h List.not_mem_nil)

open Classical in
/-- **The cascade's block**: the box from `-4` to `-2`, a shared count
raised (a drop), the parent gone, the constructor kept. -/
theorem replay_cascade : Move.ordinary.replay y0 y1 := by
  refine ⟨rfl, fun a v hv => ?_⟩
  rcases cells_some hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · show (_ ∧ _)
    simp only [Move.amountAt, ite_true]
    refine ⟨⟨fun _ => .inr ⟨shared_m2, by decide⟩, fun _ h => absurd shared_m4 h⟩, ?_⟩
    rw [ite_eq_right (not_frozen_lt (by decide))]
  · show (_ ∧ _)
    simp only [Move.amountAt, ite_true]
    refine ⟨⟨fun h => absurd h.2 (by decide), fun h => absurd h.2 (by decide)⟩, ?_⟩
    rw [ite_eq_right (not_frozen_lt (by decide))]

open Classical in
theorem replay_open2 : (Move.opens t0).replay y1 y2 := by
  refine ⟨rfl, fun a v hv => ?_⟩
  rcases cells_some hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · show (_ ∧ _)
    simp only [Move.amountAt, ite_true]
    refine ⟨⟨fun _ => .inr ⟨shared_m2, Int.le_refl _⟩, fun _ h => absurd shared_m2 h⟩, ?_⟩
    rw [ite_eq_right (not_frozen_lt (by decide))]
  · exact replay_100 (rc := -2) (sp := 0) (l := []) _ rfl _ rfl

open Classical in
theorem replay_land2 : (Move.lands t0).replay y2 y3 := by
  refine ⟨⟨by simp [y2], by decide, _, _, rfl, rfl⟩, fun a v hv => ?_⟩
  rcases cells_some hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · show (_ ∧ _)
    have hn : (Move.lands t0).amountAt 0x40 = 1 := rfl
    simp only [hn]
    refine ⟨⟨shared_m2, by decide⟩, ?_⟩
    rw [ite_eq_right (not_frozen_lt (by decide))]
  · exact replay_100 (rc := -2) (sp := 0) (l := [t0]) _ rfl _ rfl

theorem histR_count : CountReplay histR := by
  refine ⟨histR_wf, fun a v hv => ?_, fun k x b hx hb => ?_⟩
  · rcases cells0_some hv with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;>
      exact ⟨fun h => absurd h (not_frozen_lt (by decide)), fun _ => rfl⟩
  · rcases k with _ | _ | _ | k
    · cases hx; cases hb; exact replay_cascade
    · cases hx; cases hb; exact replay_open2
    · cases hx; cases hb; exact replay_land2
    · simp [histR] at hb

theorem match0 (rd : ByteReader) : y0.matches (G0 rd) := by
  refine ⟨fun a => ?_, (show (List.map Ticket.record ([] : List Ticket)).Perm (List.filter reservedAdd ([] : List PendingOp)) by decide)⟩
  simp only [y0, G0, V0, List.not_mem_nil, ite_false]
  by_cases h1 : a = 0x40
  · subst h1; rfl
  by_cases h2 : a = 0x100
  · subst h2; rfl
  by_cases h3 : a = 0x200
  · subst h3; rfl
  · simp [cells0, LeanHeap.ofList, l0, List.lookup, h1, h2, h3, beq_false_of_ne h1, beq_false_of_ne h2,
      beq_false_of_ne h3]

theorem histR_matches (rd : ByteReader) : ∀ (k : Nat) (x : Snapshot), histR.cuts[k]? = some x →
    x.matches (RunStep.last (r (G0 rd) m₀) ((trR rd).take k)).g := by
  intro k x hx
  rcases k with _ | _ | _ | _ | k
  · cases hx; exact match0 rd
  · cases hx; exact match_cells rfl rfl (show (List.map Ticket.record ([] : List Ticket)).Perm (List.filter reservedAdd ([] : List PendingOp)) by decide)
  · cases hx
    exact match_cells rfl rfl (show (List.map Ticket.record [t0]).Perm
      (List.filter reservedAdd [PendingOp.staleCheck 0 0x40]) by decide)
  · cases hx; exact match_cells rfl rfl (show (List.map Ticket.record ([] : List Ticket)).Perm (List.filter reservedAdd ([] : List PendingOp)) by decide)
  · simp [histR, History.cuts] at hx

/-- **The run with the cascade, replayed**: the other thread's whole drop
(an `OtherStepT` edge, `PrimX.decRef`), the call's test and its landing. -/
theorem cascade_replay {rd : ByteReader} (hV : V0.WF A rd) : Replay C histR [] (r (G0 rd) m₀) (trR rd) := by
  refine ⟨histR_count, rfl, GRunS.entryOK_nil _, histR_matches rd, fun k x b st hx hb hst => ?_⟩
  rcases k with _ | _ | _ | k
  · cases hx; cases hb; cases hst
    exact ⟨rfl, env0 hV, trivial⟩
  · cases hx; cases hb; cases hst
    refine ⟨rfl, ⟨fun t ht _ => absurd ht List.not_mem_nil, fun _ _ h => (Ticket.not_ofCallGet rfl h).elim, WinGet.of_none rfl rfl⟩, rfl,
      fun ⟨_, hw, _⟩ => by simp [trR, RunStep.last, r, G1, GState.writers] at hw,
      by decide, rfl, check1 rd, own_check1 rd⟩
  · cases hx; cases hb; cases hst
    refine ⟨rfl, ⟨fun t ht _ => ⟨t0, rfl, ?_⟩, fun _ _ h => (Ticket.not_ofCallGet rfl h).elim, WinGet.of_none rfl rfl⟩, rfl,
      fun ⟨_, hw, _⟩ => by
        simp [trR, RunStep.last, r, G2, G1, GState.writers, PendingOp.writer?] at hw, rfl, rfl, rfl,
      GState.callIdle_nil rfl, raw2 rd, rfl, access (G2 rd), rfl⟩
    simp only [y2, List.mem_cons, List.not_mem_nil, or_false] at ht
    subst ht; rfl
  · simp [histR] at hb

/-! ### The witness and the match -/

def oB : Lifetime := ⟨0x40, 0⟩

def callA : ActorId := ⟨0, 0⟩

/-- The box's modifications: the entry's count, the cascade's two
`dec`s, the call's landing. -/
def moB : List Modification := [⟨-4, none⟩, ⟨-3, none⟩, ⟨-2, none⟩, ⟨-3, some (callA, 1)⟩]

/-- The call's checked add: its test (at program position 0) read the
third modification, `-2`; its landing (1) is the fourth. -/
def cB : CheckedAdd := ⟨callA, oB, 1, 0, 2, some (1, 3)⟩

def wR : C11Witness :=
  ⟨fun o => if o = oB then moB else if o = ⟨0x100, 0⟩ then [⟨0, none⟩]
    else if o = ⟨0x200, 0⟩ then [⟨1, none⟩] else [], [cB]⟩

theorem wR_coherent : Coherent wR := by
  intro c hc
  simp only [wR, List.mem_singleton] at hc; subst hc
  refine ⟨by decide, by decide, ⟨_, rfl, by decide⟩, fun k w p hk hw hp => ?_, fun p k hl => ?_⟩
  · exact absurd hp (Nat.not_lt_zero _)
  · cases hl
    exact ⟨by decide, by decide, _, _, rfl, rfl, rfl, by decide⟩

/-- The box's current modification at each cut: the first at entry, the
third after the cascade (two writes in its one block) and the test, the
fourth after the landing. -/
def modB : Nat → Nat
  | 0 => 0
  | 1 => 2
  | 2 => 2
  | _ => 3

def cascade_run_match : CallWitnessMatch C histR wR where
  incarnation := 0
  birth _ _ := 0
  modAt k a := if a = 0x40 then modB k else 0
  record _ := 0
  cut k x a v hx hv := by
    rcases k with _ | _ | _ | _ | k
    · cases hx
      rcases cells0_some hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨_, rfl, rfl⟩
      · exact ⟨_, rfl, rfl⟩
      · exact ⟨_, rfl, rfl⟩
    · cases hx
      rcases cells_some hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨_, rfl, rfl⟩
      · exact ⟨_, rfl, rfl⟩
    · cases hx
      rcases cells_some hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨_, rfl, rfl⟩
      · exact ⟨_, rfl, rfl⟩
    · cases hx
      rcases cells_some hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨_, rfl, rfl⟩
      · exact ⟨_, rfl, rfl⟩
    · simp [histR, History.cuts] at hx
  sameLife _ _ _ _ _ _ _ _ _ _ := rfl
  modMono k _ _ a _ _ _ hb _ _ := by
    show (if a = 0x40 then modB k else 0) ≤ (if a = 0x40 then modB (k + 1) else 0)
    split
    · rcases k with _ | _ | _ | k
      · decide
      · decide
      · decide
      · simp [histR] at hb
    · exact Nat.le_refl _
  frozenWrites k x b a u v hx hb hu _ hfu _ := by
    exfalso
    rcases k with _ | _ | _ | k
    · cases hx
      rcases cells0_some hu with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;>
        exact not_frozen_lt (by decide) hfu
    · cases hx
      rcases cells_some hu with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> exact not_frozen_lt (by decide) hfu
    · cases hx
      rcases cells_some hu with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> exact not_frozen_lt (by decide) hfu
    · simp [histR] at hb
  check j b r t hb hl hm := by
    rcases j with _ | _ | _ | j
    · cases hb; cases hl
    · cases hb; cases hl; cases hm
      exact ⟨cB, _, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · cases hb; cases hl
    · simp [histR] at hb
  land l b t hb hl hm := by
    rcases l with _ | _ | _ | l
    · cases hb; cases hl
    · cases hb; cases hl
    · cases hb; cases hm
      exact ⟨cB, 1, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · simp [histR] at hb
  pair _ _ _ _ _ _ _ _ _ _ _ := rfl
  exitOpen j b r t c p m hb hl _ hnext := by
    rcases j with _ | _ | _ | j
    · cases hb; cases hl
    · cases hb
      exact absurd (hnext 2 _ (by decide) rfl) (by simp)
    · cases hb; cases hl
    · simp [histR] at hb

/-- **A two-write block in a matched replay**: in the run with the
cascade, the match moves the box's current modification by two across
the cascade's block (`-4` to `-2`), and by one across the call's
landing. `frozenWrites` holds trivially there: no endpoint is frozen
(every count of the box is above `LEAN_RC_STICKY`), so the block's two
writes are not bounded by it; what the test pins is that the other
fields (`cut`, `sameLife`, `modMono`, and the call's `check`, `land`,
`pair`, `exitOpen`) accept the two-write block in a real run. -/
theorem cascade_run_two_writes :
    cascade_run_match.modAt 1 0x40 = cascade_run_match.modAt 0 0x40 + 2 ∧
      cascade_run_match.modAt 3 0x40 = cascade_run_match.modAt 2 0x40 + 1 ∧
      ¬ Frozen (-4) ∧ ¬ Frozen (-2) :=
  ⟨rfl, rfl, not_frozen_lt (by decide), not_frozen_lt (by decide)⟩

/-- **The whole test**: there are bytes encoding the entry's heap for
which the run is replayed and the replay matched to a coherent witness;
the call's check reads the cascade's second write (`Replay.callCheckReadsFrom`). -/
theorem cascade_run_admitted :
    ∃ rd, Replay C histR [] (r (G0 rd) m₀) (trR rd) ∧ Coherent wR ∧
      Nonempty (CallWitnessMatch C histR wR) := by
  obtain ⟨rd, hV⟩ := wf0
  exact ⟨rd, cascade_replay hV, wR_coherent, ⟨cascade_run_match⟩⟩

theorem cascade_run_reads {rd : ByteReader} (hV : V0.WF A rd) :
    ∃ c src, wR.checks[cascade_run_match.record 1]? = some c ∧ (wR.mo c.target)[c.source]? = some src ∧
      src.rc = -2 := by
  obtain ⟨-, c, src, -, -, hc, -, -, -, -, hsrc, hrc, -⟩ :=
    (cascade_replay hV).callCheckReadsFrom cascade_run_match wR_coherent (j := 1) rfl rfl
  exact ⟨c, src, hc, hsrc, hrc⟩

end Run

end LeanObjectModelTests.ReplayReadsCascade
