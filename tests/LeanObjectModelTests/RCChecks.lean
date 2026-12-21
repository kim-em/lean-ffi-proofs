/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel

/-!
# Boolean checks of the RC predicates

Boolean forms of `RCSoundMT`, `RCBalanced`, `Deletion`, `OwnsRef`,
`DropPre`, `DecRefColdPre` and `BorrowedLive` on finite heaps, each
proved to imply the predicate (`rcSoundMT_of_B`, `rcBalanced_of_B`,
`deletion_of_B`, `ownsRef_of_B`, `dropPre_of_B`, `decRefColdPre_of_B`,
`borrowedLive_of_B`), so that a check that passes them
has checked the predicates themselves. The contract check
(`tests/ContractCheck.lean`) runs them on the runtime's heaps, and the
agreement check with Lean's RC model (`tests/RCAgree.lean`) on generated
ones.
-/

open LeanObjectModel

namespace RCChecks

/-- The model address of node `i` of a record. -/
def nodeAddr (i : Nat) : Nat := 4096 * (i + 1)

/-! ## RC accounting on observed heaps

`rcSoundMTB` and `rcBalancedB` are Boolean checks over a heap's
support, and `rcSoundMT_of_B` and `rcBalanced_of_B` prove that passing
them gives the package's `RCSoundMT` and `RCBalanced`. -/

instance (k k' : RcKind) (d : Int) : Decidable (CountStep k k' d) := by
  unfold CountStep; split <;> infer_instance

/-- A finite heap's addresses are its support. -/
theorem support_ofList {l : List (Nat × Obj)} (h : (l.map (·.1)).Nodup) :
    Support (LeanHeap.ofList l) (l.map (·.1)) := by
  refine ⟨h, fun a ha => ?_⟩
  induction l with
  | nil => simp [LeanHeap.ofList_nil_apply] at ha
  | cons p l ih =>
    obtain ⟨b, o⟩ := p
    rw [LeanHeap.ofList_cons_apply] at ha
    by_cases hab : a = b
    · simp [hab]
    · simp only [hab, ite_false] at ha
      simp only [List.map_cons, List.nodup_cons] at h
      exact List.mem_cons_of_mem _ (ih h.2 ha)

/-- `RCSoundMT`'s bound at every address of `S`. -/
def rcSoundMTB (H : LeanHeap) (S : List Nat) (ext : Nat → Nat) : Bool :=
  S.all fun a => match H a with
    | some o => match (rcKind o.1.rc).logical with
      | some n => decide (edgesFrom H S a + ext a ≤ n)
      | none => true
    | none => true

theorem rcSoundMT_of_B {H : LeanHeap} {S : List Nat} {ext : Nat → Nat} (hS : Support H S)
    (h : rcSoundMTB H S ext = true) : RCSoundMT H ext := by
  refine ⟨S, hS, fun a o n ha hn => ?_⟩
  have := List.all_eq_true.1 h a (hS.2 a (by simp [ha]))
  simpa [ha, hn] using this

/-- Each object of `F`, in order, is consumed or referred to by an
object before it (or in `seen`). -/
def closedB (H : LeanHeap) (consumed : Nat → Nat) : List Nat → List Nat → Bool
  | _, [] => true
  | seen, c :: cs =>
    (decide (0 < consumed c) || seen.any fun b => (H b).any fun o => decide (c ∈ o.2.refs)) &&
      closedB H consumed (c :: seen) cs

theorem closure_of_closedB {H : LeanHeap} {consumed : Nat → Nat} :
    ∀ {seen F : List Nat}, (∀ b ∈ seen, DeletionClosure H consumed b) →
      closedB H consumed seen F = true → ∀ c ∈ F, DeletionClosure H consumed c
  | _, [], _, _, _, hc => absurd hc List.not_mem_nil
  | seen, c :: cs, hs, h, d, hd => by
    simp only [closedB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      List.any_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    have hc : DeletionClosure H consumed c := by
      rcases h1 with h1 | ⟨b, hb, hob⟩
      · exact .root h1
      · cases ho : H b with
        | none => simp [ho] at hob
        | some o =>
          simp only [ho, Option.any_some, decide_eq_true_eq] at hob
          exact .child (hs b hb) ho hob
    have hrest := closure_of_closedB (seen := c :: seen) (fun b hb => by
      rcases List.mem_cons.1 hb with rfl | hb
      · exact hc
      · exact hs b hb) h2
    rcases List.mem_cons.1 hd with rfl | hd
    · exact hc
    · exact hrest d hd

/-- `RCBalanced`'s three clauses over the supports `S` and `S'`, the
freed objects listed, in an order `closedB` accepts, in `F`. -/
def rcBalancedB (H H' : LeanHeap) (S S' : List Nat) (consumed produced : Nat → Nat)
    (F : List Nat) : Bool :=
  closedB H consumed [] F &&
  S.all (fun a => match H a, H' a with
    | some o, some o' => decide (o'.1.tag = o.1.tag ∧ o'.1.other = o.1.other ∧
        CountStep (rcKind o.1.rc) (rcKind o'.1.rc)
          ((edgesFrom H' S' a : Int) - edgesFrom H S a - consumed a + produced a))
    | some o, none => decide (a ∈ F ∧
        (rcKind o.1.rc).logical = some (edgesFrom H S a + consumed a) ∧
        edgesFrom H' S' a = 0 ∧ produced a = 0)
    | none, _ => true) &&
  S'.all (fun a => match H a, H' a with
    | none, some o' =>
      decide (rcKind o'.1.rc = .st (edgesFrom H' S' a + produced a) ∧ consumed a = 0)
    | _, _ => true)

theorem rcBalanced_of_B {H H' : LeanHeap} {S S' : List Nat} {consumed produced : Nat → Nat}
    {F : List Nat} (hS : Support H S) (hS' : Support H' S')
    (h : rcBalancedB H H' S S' consumed produced F = true) : RCBalanced H H' consumed produced := by
  simp only [rcBalancedB, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hc, h1⟩, h2⟩ := h
  refine ⟨S, S', hS, hS', fun a o o' ha ha' => ?_, fun a o ha ha' => ?_, fun a o' ha ha' => ?_⟩
  · have := h1 a (hS.2 a (by simp [ha]))
    simp only [ha, ha', decide_eq_true_eq] at this
    exact this
  · have := h1 a (hS.2 a (by simp [ha]))
    simp only [ha, ha', decide_eq_true_eq] at this
    exact ⟨closure_of_closedB (by simp) hc a this.1, this.2⟩
  · have := h2 a (hS'.2 a (by simp [ha']))
    simp only [ha, ha', decide_eq_true_eq] at this
    exact this

/-- The heap of the live nodes `(I, o)`, node `I` at `nodeAddr I`, and its
support. -/
def nodeHeap (live : List (Nat × Obj)) : LeanHeap × List Nat :=
  let l := live.map fun (i, o) => (nodeAddr i, o)
  (LeanHeap.ofList l, l.map (·.1))

/-- The accounting of one recorded step from the live nodes `live` to
`live'`, with the external references `ext` before and `ext'` after:
both heaps `RCSoundMT` (by `rcSoundMTB` over their supports, distinct
by construction: `support_ofList`), and the step `RCBalanced` with the
step's `consumed` and `produced` (by `rcBalancedB`, the freed nodes in
the order `F`). -/
def checkAccounting (what : String) (live live' : List (Nat × Obj)) (ext ext' : Nat → Nat)
    (consumed produced : Nat → Nat) (F : List Nat) : Option String :=
  let (H, S) := nodeHeap live
  let (H', S') := nodeHeap live'
  if !(decide S.Nodup && decide S'.Nodup) then some s!"{what}: a node listed twice"
  else if !rcSoundMTB H S ext then some s!"{what}: the heap before is not RCSoundMT"
  else if !rcSoundMTB H' S' ext' then some s!"{what}: the heap after is not RCSoundMT"
  else if !rcBalancedB H H' S S' consumed produced F then some s!"{what}: the step is not RCBalanced"
  else none

-- The accounting checks reject: an undercounted child, a count that
-- moves without a reference change, and a freed object nothing consumed
-- or referred to.
#guard rcSoundMTB (nodeHeap [(0, (⟨1, 0, 1, 0⟩, .ctor [nodeAddr 1] [])), (1, (⟨1, 0, 0, 0⟩, .ctor [] []))]).1
  (nodeHeap [(0, (⟨1, 0, 1, 0⟩, .ctor [nodeAddr 1] [])), (1, (⟨1, 0, 0, 0⟩, .ctor [] []))]).2
  (fun a => if a = nodeAddr 1 then 1 else 0) == false
#guard checkAccounting "t" [(0, (⟨2, 0, 0, 0⟩, .ctor [] []))] [(0, (⟨3, 0, 0, 0⟩, .ctor [] []))]
  (fun _ => 1) (fun _ => 1) (fun _ => 0) (fun _ => 0) [] |>.isSome
#guard checkAccounting "t" [(0, (⟨1, 0, 0, 0⟩, .ctor [] [])), (1, (⟨1, 0, 1, 0⟩, .ctor [nodeAddr 1] []))]
  [] (fun a => if a = nodeAddr 0 then 1 else 0) (fun _ => 0)
  (fun a => if a = nodeAddr 0 then 1 else 0) (fun _ => 0) [nodeAddr 0, nodeAddr 1] |>.isSome
-- (that one only for reachability: the self-cycle's count is its own edge)
#guard rcBalancedB (nodeHeap [(0, (⟨1, 0, 0, 0⟩, .ctor [] [])), (1, (⟨1, 0, 1, 0⟩, .ctor [nodeAddr 1] []))]).1
  (nodeHeap []).1 [nodeAddr 0, nodeAddr 1] [] (fun a => if a = nodeAddr 0 then 1 else 0) (fun _ => 0)
  [nodeAddr 0, nodeAddr 1] == false
#guard closedB (nodeHeap [(0, (⟨1, 0, 0, 0⟩, .ctor [] [])), (1, (⟨1, 0, 1, 0⟩, .ctor [nodeAddr 1] []))]).1
  (fun a => if a = nodeAddr 0 then 1 else 0) [] [nodeAddr 0, nodeAddr 1] == false
#guard checkAccounting "t" [(0, (⟨1, 0, 1, 0⟩, .ctor [nodeAddr 1] [])), (1, (⟨1, 0, 0, 0⟩, .ctor [] []))] []
  (fun a => if a = nodeAddr 0 then 1 else 0) (fun _ => 0)
  (fun a => if a = nodeAddr 0 then 1 else 0) (fun _ => 0) [nodeAddr 0, nodeAddr 1] |>.isNone

/-! ## Deletions, owned and borrowed references -/

/-- `Deletion`'s fields over the supports `S` of `H` and `S'` of `H'`,
`lifo` at the fuel `fuel`. -/
def deletionB (H : LeanHeap) (a : Nat) (F : List Nat) (H' : LeanHeap) (S S' : List Nat)
    (fuel : Nat) : Bool :=
  decide F.Nodup && F.head? == some a &&
  delLoop H fuel (fun c => ((H c).map (·.1.rc)).getD 0) a [] == some F &&
  (List.range F.length).all (fun i => match F[i]? with
    | some c => match H c with
      | some o => decN o.1.rc (edgesFrom H (F.take i) c + if c = a then 1 else 0) == none
      | none => false
    | none => false) &&
  F.all (fun c => (H' c).isNone) &&
  S.all (fun c => match H c with
    | some o => F.contains c || match decN o.1.rc (edgesFrom H F c) with
      | some rc' => H' c == some ({ o.1 with rc := rc' }, o.2)
      | none => false
    | none => true) &&
  S'.all (fun c => (H' c).isNone || (H c).isSome)

theorem deletion_of_B {H H' : LeanHeap} {a : Nat} {F S S' : List Nat} {fuel : Nat}
    (hS : Support H S) (hS' : Support H' S') (h : deletionB H a F H' S S' fuel = true) :
    Deletion H a F H' := by
  simp only [deletionB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hnd, hhd⟩, hlifo⟩, hord⟩, hfr⟩, hsurv⟩, habs⟩ := h
  refine ⟨hnd, hhd, ⟨fuel, hlifo⟩, fun i hi => ?_, fun c hc => ?_, fun c o hc hcF => ?_,
    fun c hc => ?_⟩
  · have := hord i (List.mem_range.2 hi)
    rw [List.getElem?_eq_getElem hi] at this
    cases ho : H F[i] with
    | none => simp [ho] at this
    | some o => exact ⟨o, rfl, by simpa [ho] using this⟩
  · simpa using hfr c hc
  · have := hsurv c (hS.2 c (by simp [hc]))
    simp only [hc] at this
    have hF : F.contains c = false := by simpa using hcF
    simp only [hF, Bool.false_or] at this
    split at this
    · exact ⟨_, by assumption, by simpa using this⟩
    · cases this
  · cases h' : H' c with
    | none => rfl
    | some o' =>
      have := habs c (hS'.2 c (by simp [h']))
      simp [h', hc] at this

/-- `OwnsRef`'s accounting over the support `S` of the heap and the
addresses `Q` outside which `own` is zero. -/
def ownsRefB (H : LeanHeap) (S Q : List Nat) (ext own : Nat → Nat) (p : Nat) : Bool :=
  rcSoundMTB H S ext && Q.all (fun q => decide (own q ≤ ext q)) && decide (1 ≤ own p)

theorem ownsRef_of_B {V : AllocView} {S Q : List Nat} {ext own : Nat → Nat} {p : Nat}
    (hS : Support V.heap S) (hQ : ∀ q, q ∉ Q → own q = 0)
    (h : ownsRefB V.heap S Q ext own p = true) : OwnsRef V ext own p := by
  simp only [ownsRefB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hs, hq⟩, hp⟩ := h
  refine ⟨rcSoundMT_of_B hS hs, fun q => ?_, hp⟩
  by_cases hm : q ∈ Q
  · exact hq q hm
  · simp [hQ q hm]

/-- `AllocBacked`. -/
def allocBackedB (V : AllocView) (c : Nat) (o : Obj) : Bool :=
  match o.2 with
  | .ctor .. | .sealed .thunk .. | .sealed .ref .. => V.blocks.any (·.1 == c)
  | _ => V.blocks.contains (c, o.extent)

theorem allocBacked_of_B {V : AllocView} {c : Nat} {o : Obj} (h : allocBackedB V c o = true) :
    AllocBacked V c o := by
  obtain ⟨hd, b⟩ := o
  unfold allocBackedB at h
  unfold AllocBacked
  cases b with
  | sealed k size fs =>
    cases k <;> simp_all [List.any_eq_true]
  | _ => simp_all [List.any_eq_true]

/-- `DropPre` over the support `S` of the heap and the addresses `Q`
outside which `own` is zero, checked conservatively: every object of
`S`, not only those the drop can free (`DropExhausts`), with a tracked
count is allocator-backed, packable and not a task. -/
def dropPreB (V : AllocView) (S Q : List Nat) (ext own : Nat → Nat) (a : Nat) : Bool :=
  ownsRefB V.heap S Q ext own a && (V.heap a).isSome &&
  S.all fun c => match V.heap c with
    | some o => !(rcKind o.1.rc).logical.isSome ||
      (allocBackedB V c o && decide (c < 2 ^ 48) && match o.2 with
        | .sealed .task _ _ => false
        | _ => true)
    | none => true

theorem dropPre_of_B {V : AllocView} {S Q : List Nat} {ext own : Nat → Nat} {a : Nat}
    (hS : Support V.heap S) (hQ : ∀ q, q ∉ Q → own q = 0)
    (h : dropPreB V S Q ext own a = true) : DropPre ext own a V := by
  simp only [dropPreB, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨ho, hl⟩, hall⟩ := h
  refine ⟨ownsRef_of_B hS hQ ho, hl, fun c hE o hc => ?_⟩
  have ht := hE.tracked hc
  have := hall c (hS.2 c (by simp [hc]))
  simp only [hc, ht, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at this
  obtain ⟨⟨hb, hp⟩, htask⟩ := this
  refine ⟨allocBacked_of_B hb, fun _ => hp, fun size fs he => ?_⟩
  simp [he] at htask

/-- `DecRefColdPre`. -/
def decRefColdPreB (V : AllocView) (S Q : List Nat) (ext own : Nat → Nat) (a : Nat) : Bool :=
  dropPreB V S Q ext own a && match V.heap a with
    | some o => o.1.rc == 1 || decide (o.1.rc < 0)
    | none => false

theorem decRefColdPre_of_B {V : AllocView} {S Q : List Nat} {ext own : Nat → Nat} {a : Nat}
    (hS : Support V.heap S) (hQ : ∀ q, q ∉ Q → own q = 0)
    (h : decRefColdPreB V S Q ext own a = true) : DecRefColdPre ext own a V := by
  simp only [decRefColdPreB, Bool.and_eq_true] at h
  obtain ⟨hd, hc⟩ := h
  refine ⟨dropPre_of_B hS hQ hd, ?_⟩
  cases ha : V.heap a with
  | none => simp [ha] at hc
  | some o =>
    simp only [ha, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    exact ⟨o, rfl, hc⟩

/-- `BorrowedLive`: each borrowed object argument is a scalar or live. -/
def borrowedLiveB (H : LeanHeap) (own : List Own) (args : List AbiVal) : Bool :=
  (own.zip args).all fun p => p.1 != .borrowed || match p.2 with
    | .obj a => decide (IsScalar a) || (H a).isSome
    | _ => true

theorem borrowedLive_of_B {H : LeanHeap} {own : List Own} {args : List AbiVal}
    (h : borrowedLiveB H own args = true) : BorrowedLive H own args := by
  intro p hp hb a ha
  have := List.all_eq_true.1 h p hp
  simp only [hb, ha, bne_self_eq_false, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq] at this
  exact this

end RCChecks
