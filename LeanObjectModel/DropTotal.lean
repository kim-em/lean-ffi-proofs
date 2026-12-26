/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.DropGlobal

/-!
# The cold drop returns in its domain

`lean_dec_ref_cold` (object.cpp:469-484) leaves the count, moves it, or
enters the deletion worklist (object.cpp:317-353, 433-484) and processes
it; the model's `decRefCold` and `delLoop` are those branches. Two
theorems say the model's drop always has an outcome, over the global
invariant, and that its loop ends. They are about the model (`delLoop`,
`DecRefCold`), not the C worklist: the first's premises admit, for
example, the final drop of a task, which the worklist hands to
`deactivate_task` (object.cpp:417-419). That frees a completed task but
drops its value by a nested `lean_dec` (object.cpp:1113-1134, 1219-1227),
not through the current worklist; the drop's domain excludes it
(`DropFrees`, as `DropPre` does).

- `Deletion.exists_of_globalCount`: from the global count (`GlobalCount`),
  the drop's ledger condition (`DropLedgerOK`), a held reference to the
  root and the root's count at its final drop, a `Deletion` exists: the
  loop (`delLoop`) ends, freeing each object once, and every other object
  survives with a count.
- `DropPreGlobal.exists_decRefCold`: from the drop's domain
  (`DropPreGlobal`), `DecRefCold` has an `.ok` outcome. There is no
  premise on the root's count: at a count other than `1` and `-1` the
  model's `decRefCold` returns a count, unchanged or moved
  (`DropPreGlobal.decRefCold_skips` keeps its root premise, which is the
  conversion to `DecRef`'s). That is the model's totality, not the
  runtime's: a direct call of the pinned `lean_dec_ref_cold` on a
  single-threaded count above `1` reaches `lean_is_never_freed`
  (object.cpp:472-473), whose `assert(!lean_is_st(o))` (lean.h:695)
  stops it in a build with assertions; without them the unsigned
  comparison (lean.h:696) holds and the call returns without a write
  (object.cpp:474). The runtime contract excludes that call in every
  build (PLAN.md's `lean_dec_ref_cold` row; `DecRefColdPre`).
  `DropPreGlobal.exists_decRef` is the same for `DecRef` (`lean_dec_ref`):
  both are instances of `DropPreGlobal.exists_dropBy`, for any count
  primitive that frees only where `decRef` does.

The proof of the first is a forward simulation of `delLoop`. At each point
of the loop, the drops paid to an object `c` are one per reference from the
objects whose slots are all scanned (`done`), one per slot of the current
object scanned so far (`pre`), and the root's own (`single a c`). An object
the loop has scheduled (freed, current or queued) has its count exhausted
by what it has been paid; every other object's count, after what it has
been paid, is the loop's `cnt`. A scheduled object is never paid again: a
further slot would pay it more than its count, which the budget
(`dropBudget`, the count against its references from objects the drop can
exhaust and its holders) rules out. So no object is queued twice, every
queued object is one the drop can exhaust (`DropExhausts`), and the loop
ends within the support's length of iterations.
-/

@[expose] public section

namespace LeanObjectModel

section Budget

variable {H : LeanHeap} {held : Nat → Nat} {L : List InFlight} {D : List Nat} {a : Nat}

/-- An object the drop can exhaust is live. -/
theorem DropExhausts.live {c : Nat} (h : DropExhausts H a c) : ∃ o, H c = some o := by
  cases h with
  | mk _ ho _ _ _ _ => exact ⟨_, ho⟩

/-- An object the drop can exhaust has no reference to an `Unreferenced`
address: each would be a `stale` entry from it, which `DropLedgerOK`
excludes. -/
theorem DropLedgerOK.no_edge_unref (hL : DropLedgerOK L H a) {c b : Nat} {ob : Obj}
    (hU : Unreferenced H held L c) (hb : DropExhausts H a b) (hob : H b = some ob) :
    ob.2.refs.count c = 0 := by
  rw [hU.2.2 b ob hob]
  rcases Nat.eq_zero_or_pos (L.count (.stale b c)) with h0 | h0
  · exact h0
  · exact absurd rfl ((hL _ (List.count_pos_iff.mp h0) b hb).2)

theorem DropLedgerOK.edgesFrom_unref (hL : DropLedgerOK L H a) {c : Nat}
    (hU : Unreferenced H held L c) :
    ∀ {R : List Nat}, (∀ b ∈ R, DropExhausts H a b) → edgesFrom H R c = 0
  | [], _ => rfl
  | b :: R, hR => by
    rw [edgesFrom_cons, hL.edgesFrom_unref hU fun x hx => hR x (by simp [hx])]
    cases hob : H b with
    | none => rfl
    | some ob => simp [hL.no_edge_unref hU (hR b (by simp)) hob]

theorem edgesFrom_filter_add (H : LeanHeap) (p : Nat → Bool) (c : Nat) :
    ∀ S : List Nat, edgesFrom H S c =
      edgesFrom H (S.filter p) c + edgesFrom H (S.filter fun b => !p b) c
  | [] => rfl
  | b :: S => by
    rw [edgesFrom_cons, edgesFrom_filter_add H p c S]
    by_cases hp : p b = true
    · simp [hp, edgesFrom_cons]; omega
    · simp [hp, edgesFrom_cons]; omega

theorem sum_map_le_sum_map {f g : Nat → Nat} :
    ∀ {l : List Nat}, (∀ x ∈ l, f x ≤ g x) → (l.map f).sum ≤ (l.map g).sum
  | [], _ => Nat.le_refl _
  | x :: l, h => by
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h x (by simp)) (sum_map_le_sum_map fun y hy => h y (by simp [hy]))

/-- **The budget of an object the drop can exhaust** (not trusted): its
logical count is at least its references from any objects the drop can
exhaust, each counted once, and its holders. The object is off the
deletion list (an `Unreferenced` one would have no reference from what the
drop can exhaust, and no holder, so nothing to exhaust it), so the global
count reads it; every ledger entry about it is a `stale` edge from an object
the drop cannot exhaust (`DropLedgerOK`), which discounts at most that
object's references (`GlobalCount.stale_le`). -/
theorem dropBudget (hG : GlobalCount H held L D) (hL : DropLedgerOK L H a) (hheld : 1 ≤ held a)
    {c : Nat} {oc : Obj} {n : Nat} (hc : DropExhausts H a c) (hoc : H c = some oc)
    (hn : (rcKind oc.1.rc).logical = some n) {R : List Nat} (hR : R.Nodup)
    (hRx : ∀ b ∈ R, DropExhausts H a b) :
    edgesFrom H R c + held c ≤ n := by
  have hpos : 0 < n := by rcases rcKind_logical_iff.mp hn with h | h <;> omega
  have hcD : c ∉ D := by
    intro hcD
    have hU := hG.unref (.inl hcD)
    cases hc with
    | mk R' ho' hn' _ hR'x hle =>
      rw [hoc] at ho'; cases ho'
      rw [hn] at hn'; cases hn'
      rw [hL.edgesFrom_unref hU hR'x] at hle
      by_cases e : c = a
      · subst e; have := hU.1; omega
      · simp only [e, ite_false] at hle; omega
  obtain ⟨S, hS, -⟩ := id hG
  have heq := hG.count_eq hS hoc hcD (rawCount_of_logical hn)
  have hLc : ∀ x ∈ L, x.target = c → ∃ b ∈ S.filter (fun b => !decide (b ∈ R)), x = .stale b c := by
    intro x hx ht
    have hsrc := (hL x hx c hc).1 ht
    cases x with
    | stale s t =>
      simp only [InFlight.target] at ht
      rw [ht] at hx
      refine ⟨s, ?_, by rw [ht]⟩
      simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
      exact ⟨stale_mem_support hS (fun src => hG.stale_le src c) hx,
        fun hsR => (hL _ hx s (hRx s hsR)).2 rfl⟩
    | _ => simp [InFlight.src] at hsrc
  have hz := ledgerAt_stale (hS.1.filter _) hLc
  have hsum : ((S.filter fun b => !decide (b ∈ R)).map fun b => L.count (.stale b c)).sum ≤
      edgesFrom H (S.filter fun b => !decide (b ∈ R)) c :=
    sum_map_le_sum_map fun b _ => hG.stale_le b c
  have hsplit := edgesFrom_filter_add H (fun b => decide (b ∈ R)) c S
  have hperm : (S.filter fun b => decide (b ∈ R)).Perm R := by
    refine (List.perm_ext_iff_of_nodup (hS.1.filter _) hR).mpr fun x => ?_
    simp only [List.mem_filter, decide_eq_true_eq]
    refine ⟨fun h => h.2, fun h => ⟨hS.2 x ?_, h⟩⟩
    obtain ⟨o, ho⟩ := (hRx x h).live
    simp [ho]
  rw [edgesFrom_perm hperm] at hsplit
  omega

end Budget

/-! ## The loop, simulated -/

section Sim

variable {H : LeanHeap} {held : Nat → Nat} {L : List InFlight} {D : List Nat} {a : Nat}


/-- `decN` frees at a number of drops, and at every larger one. -/
theorem decN_none_mono {rc : Int} {k m : Nat} (h : decN rc k = none) (hk : k ≤ m) : decN rc m = none := by
  obtain ⟨n, hn, hle⟩ := decN_eq_none_iff.mp h
  exact decN_eq_none_iff.mpr ⟨n, hn, by omega⟩

theorem decN_succ_eq {rc r : Int} {k : Nat} (h : decN rc k = some r) : decN rc (k + 1) = decRef r := by
  simp [decN, h]

/-- A count the drops exhaust is the count of an object. -/
theorem live_of_decN_none {c : Nat} {k : Nat} (h : decN (((H c).map (·.1.rc)).getD 0) k = none) :
    ∃ o, H c = some o := by
  cases hc : H c with
  | some o => exact ⟨o, rfl⟩
  | none =>
    rw [hc] at h
    obtain ⟨n, hn, -⟩ := decN_eq_none_iff.mp h
    rcases rcKind_logical_iff.mp hn with h | h <;> simp at h <;> omega

/-- **The scan of one object's slots** (not trusted): `decChildren` over
the slots `cs` of the current object `b` still to scan, `pre` scanned,
keeps the simulation: scheduled objects (`done`, `b`, the worklist)
distinct, each one the drop can exhaust and exhausted by what it has been
paid; every other object's count after what it has been paid is the
loop's. At the end the paid drops are those of `done ++ [b]`. -/
theorem scan_sim (hG : GlobalCount H held L D) (hL : DropLedgerOK L H a) (hheld : 1 ≤ held a)
    {done : List Nat} {b : Nat} {ob : Obj} (hb : H b = some ob) :
    ∀ (cs pre todo : List Nat) (cnt : Nat → Int), pre ++ cs = delRefs ob.2 →
      (done ++ b :: todo).Nodup → (∀ x ∈ done ++ b :: todo, DropExhausts H a x) →
      (∀ x ∈ done ++ b :: todo,
        decN (((H x).map (·.1.rc)).getD 0) (edgesFrom H done x + pre.count x + single a x) = none) →
      (∀ x, x ∉ done ++ b :: todo →
        decN (((H x).map (·.1.rc)).getD 0) (edgesFrom H done x + pre.count x + single a x) =
          some (cnt x)) →
      (done ++ b :: (decChildren cnt todo cs).2).Nodup ∧
      (∀ x ∈ done ++ b :: (decChildren cnt todo cs).2, DropExhausts H a x) ∧
      (∀ x ∈ done ++ b :: (decChildren cnt todo cs).2,
        decN (((H x).map (·.1.rc)).getD 0) (edgesFrom H (done ++ [b]) x + single a x) = none) ∧
      (∀ x, x ∉ done ++ b :: (decChildren cnt todo cs).2 →
        decN (((H x).map (·.1.rc)).getD 0) (edgesFrom H (done ++ [b]) x + single a x) =
          some ((decChildren cnt todo cs).1 x))
  | [], pre, todo, cnt, hpre, hnd, hex, hsch, hrest => by
    have hE : ∀ x, edgesFrom H (done ++ [b]) x = edgesFrom H done x + pre.count x := fun x => by
      rw [List.append_nil] at hpre
      rw [edgesFrom_append, edgesFrom_cons, edgesFrom_nil, hb, hpre, delRefs_count]
      simp
    simp only [decChildren]
    exact ⟨hnd, hex, fun x hx => by rw [hE]; exact hsch x hx, fun x hx => by rw [hE]; exact hrest x hx⟩
  | c :: cs, pre, todo, cnt, hpre, hnd, hex, hsch, hrest => by
    have hpre' : (pre ++ [c]) ++ cs = delRefs ob.2 := by rw [← hpre]; simp
    have hP' : ∀ x, edgesFrom H done x + (pre ++ [c]).count x + single a x =
        (edgesFrom H done x + pre.count x + single a x) + if x = c then 1 else 0 := fun x => by
      rw [List.count_append, List.count_singleton]
      by_cases e : x = c
      · subst e; simp; omega
      · simp [e, Ne.symm e]
    have hPc : edgesFrom H done c + (pre ++ [c]).count c + single a c =
        (edgesFrom H done c + pre.count c + single a c) + 1 := by rw [hP']; simp
    have hPne : ∀ x, x ≠ c → edgesFrom H done x + (pre ++ [c]).count x + single a x =
        edgesFrom H done x + pre.count x + single a x := fun x h => by rw [hP']; simp [h]
    -- the drops the slots pay `c`, at most its references from `b`
    have hle : (pre ++ [c]).count c ≤ ob.2.refs.count c := by
      rw [← delRefs_count, ← hpre]
      simp [List.count_append]
    have hEb : edgesFrom H (done ++ [b]) c = edgesFrom H done c + ob.2.refs.count c := by
      rw [edgesFrom_append, edgesFrom_cons, edgesFrom_nil, hb]; simp
    have hnd' : (done ++ [b]).Nodup := hnd.sublist (by simp)
    have hexb : ∀ x ∈ done ++ [b], DropExhausts H a x := fun x hx =>
      hex x ((show (done ++ [b]).Sublist (done ++ b :: todo) by simp).subset hx)
    by_cases hcS : c ∈ done ++ b :: todo
    · -- a scheduled object is not paid again: the budget
      exfalso
      have hd := hsch c hcS
      obtain ⟨oc, hoc⟩ := (hex c hcS).live
      simp only [hoc, Option.map_some, Option.getD_some] at hd
      obtain ⟨n, hn, hnle⟩ := decN_eq_none_iff.mp hd
      have hB := dropBudget hG hL hheld (hex c hcS) hoc hn hnd' hexb
      have hsa : single a c ≤ held c := by
        by_cases e : c = a
        · subst e; simp; omega
        · simp [single_ne e]
      have := hPc
      omega
    · have hr := hrest c hcS
      have hstep := decN_succ_eq hr
      have hne : ∀ x ∈ done ++ b :: todo, x ≠ c := fun x hx e => hcS (e ▸ hx)
      rcases hd : decRef (cnt c) with _ | v
      · -- `c` exhausted now: queued, once
        simp only [decChildren, hd]
        have hcnone : decN (((H c).map (·.1.rc)).getD 0)
            (edgesFrom H done c + (pre ++ [c]).count c + single a c) = none := by
          rw [hPc, hstep, hd]
        obtain ⟨oc, hoc⟩ := live_of_decN_none hcnone
        have hcn' := hcnone
        simp only [hoc, Option.map_some, Option.getD_some] at hcn'
        obtain ⟨n, hn, hnle⟩ := decN_eq_none_iff.mp hcn'
        have hcx : DropExhausts H a c :=
          .mk (done ++ [b]) hoc hn hnd' hexb (by show _ ≤ _ + single a c; omega)
        have hmem : ∀ x, x ∈ done ++ b :: c :: todo ↔ x = c ∨ x ∈ done ++ b :: todo := fun x => by
          simp only [List.mem_append, List.mem_cons]
          constructor
          · rintro (h | h | h | h) <;> simp [h]
          · rintro (h | h | h | h) <;> simp [h]
        have hnd₁ : (done ++ b :: c :: todo).Nodup := by
          have h1 : (c :: (done ++ b :: todo)).Nodup := List.nodup_cons.mpr ⟨hcS, hnd⟩
          have hp : (done ++ [b] ++ c :: todo).Perm (c :: (done ++ [b] ++ todo)) := List.perm_middle
          have h2 : (done ++ [b] ++ c :: todo).Nodup := hp.nodup_iff.mpr (by simpa using h1)
          simpa using h2
        exact scan_sim hG hL hheld hb cs (pre ++ [c]) (c :: todo) cnt hpre' hnd₁
          (fun x hx => by
            rcases (hmem x).mp hx with rfl | h
            · exact hcx
            · exact hex x h)
          (fun x hx => by
            rcases (hmem x).mp hx with rfl | h
            · exact hcnone
            · rw [hPne x (hne x h)]; exact hsch x h)
          (fun x hx => by
            have hx' : x ∉ done ++ b :: todo := fun h => hx ((hmem x).mpr (.inr h))
            have hxc : x ≠ c := fun e => hx ((hmem x).mpr (.inl e))
            rw [hPne x hxc]; exact hrest x hx')
      · simp only [decChildren, hd]
        exact scan_sim hG hL hheld hb cs (pre ++ [c]) todo (fun x => if x = c then v else cnt x) hpre' hnd hex
          (fun x hx => by rw [hPne x (hne x hx)]; exact hsch x hx)
          (fun x hx => by
            by_cases e : x = c
            · subst e; rw [hPc, hstep, hd]; simp
            · rw [hPne x e]; simp only [e, ite_false]; exact hrest x hx)


/-- The free order of a list extended by one object freed at its drops. -/
theorem order_snoc {l : List Nat} {o : Nat}
    (hl : ∀ i (h : i < l.length), decN (((H l[i]).map (·.1.rc)).getD 0)
      (edgesFrom H (l.take i) l[i] + single a l[i]) = none)
    (ho : decN (((H o).map (·.1.rc)).getD 0) (edgesFrom H l o + single a o) = none) :
    ∀ i (h : i < (l ++ [o]).length), decN (((H (l ++ [o])[i]).map (·.1.rc)).getD 0)
      (edgesFrom H ((l ++ [o]).take i) (l ++ [o])[i] + single a (l ++ [o])[i]) = none := by
  intro i hi
  rcases Nat.lt_or_ge i l.length with h | h
  · rw [List.getElem_append_left h, List.take_append_of_le_length (Nat.le_of_lt h)]
    exact hl i h
  · have e : i = l.length := by simp at hi; omega
    subst e
    simpa using ho

/-- **The loop, run to its end** (not trusted): from a point where the
current object `b` is popped (no slot scanned), the simulation holding
and enough fuel for the objects not yet freed (the support's), `delLoop`
returns the rest of the free order; the whole order is distinct, each
object freed by the drops paid before it was popped, and every object
outside it is left with a count. -/
theorem run_sim (hG : GlobalCount H held L D) (hL : DropLedgerOK L H a) (hheld : 1 ≤ held a)
    {S : List Nat} (hS : Support H S) :
    ∀ (fuel : Nat) (done : List Nat) (b : Nat) (todo : List Nat) (cnt : Nat → Int),
      S.length ≤ done.length + fuel →
      (done ++ b :: todo).Nodup → (∀ x ∈ done ++ b :: todo, DropExhausts H a x) →
      (∀ x ∈ done ++ b :: todo,
        decN (((H x).map (·.1.rc)).getD 0) (edgesFrom H done x + single a x) = none) →
      (∀ x, x ∉ done ++ b :: todo →
        decN (((H x).map (·.1.rc)).getD 0) (edgesFrom H done x + single a x) = some (cnt x)) →
      (∀ i (h : i < (done ++ [b]).length), decN (((H (done ++ [b])[i]).map (·.1.rc)).getD 0)
        (edgesFrom H ((done ++ [b]).take i) (done ++ [b])[i] + single a (done ++ [b])[i]) = none) →
      ∃ F, delLoop H fuel cnt b todo = some F ∧ F.head? = some b ∧ (done ++ F).Nodup ∧
        (∀ i (h : i < (done ++ F).length), decN (((H (done ++ F)[i]).map (·.1.rc)).getD 0)
          (edgesFrom H ((done ++ F).take i) (done ++ F)[i] + single a (done ++ F)[i]) = none) ∧
        ∀ x, x ∉ done ++ F → ∃ v, decN (((H x).map (·.1.rc)).getD 0) (edgesFrom H (done ++ F) x) = some v
  | 0, done, b, todo, _, hlen, hnd, hex, _, _, _ => by
    exfalso
    have hnd' : (done ++ [b]).Nodup := hnd.sublist (by simp)
    have hsub : done ++ [b] ⊆ S := fun x hx => by
      obtain ⟨o, ho⟩ := (hex x ((show (done ++ [b]).Sublist (done ++ b :: todo) by simp).subset hx)).live
      exact hS.2 x (by simp [ho])
    have := List.Nodup.length_le_of_subset hnd' hsub
    simp at this; omega
  | fuel + 1, done, b, todo, cnt, hlen, hnd, hex, hsch, hrest, hord => by
    obtain ⟨ob, hb⟩ := (hex b (by simp)).live
    obtain ⟨n1, e1, s1, r1⟩ := scan_sim hG hL hheld hb (delRefs ob.2) [] todo cnt (by simp) hnd hex
      (fun x hx => by simpa using hsch x hx) (fun x hx => by simpa using hrest x hx)
    have hdl : delLoop H (fuel + 1) cnt b todo =
        match decChildren cnt todo (delRefs ob.2) with
        | (_, []) => some [b]
        | (cnt', o' :: rest) => (delLoop H fuel cnt' o' rest).map (b :: ·) := by
      simp only [delLoop, hb]; rfl
    rw [hdl]
    generalize decChildren cnt todo (delRefs ob.2) = p at n1 e1 s1 r1 ⊢
    obtain ⟨cnt', todo'⟩ := p
    cases todo' with
    | nil =>
      refine ⟨[b], rfl, rfl, n1, hord, fun x hx => ?_⟩
      rcases hv : decN (((H x).map (·.1.rc)).getD 0) (edgesFrom H (done ++ [b]) x) with _ | v
      · have := r1 x (by simpa using hx)
        rw [decN_none_mono hv (Nat.le_add_right _ _)] at this
        cases this
      · exact ⟨v, rfl⟩
    | cons o' rest =>
      have hm : ∀ l : List Nat, done ++ b :: l = (done ++ [b]) ++ l := fun l => by simp
      rw [hm] at n1 e1 s1 r1
      obtain ⟨F, hF, hh, hnd₂, hord₂, hsurv⟩ := run_sim hG hL hheld hS fuel (done ++ [b]) o' rest cnt'
        (by simp; omega) n1 e1 s1 r1 (order_snoc hord (s1 o' (by simp)))
      refine ⟨b :: F, by simp [hF], rfl, ?_, ?_, ?_⟩
      · rw [hm]; exact hnd₂
      · rw [hm]; exact hord₂
      · rw [hm]; exact hsurv


/-- **A deletion exists under the global count** (not trusted): a drop of
a held reference to `a` (so `a` is live, `GlobalCount.held_live`) at its
final drop (`decRef` frees it), whose ledger
has no entry about what the drop can exhaust but `stale` edges from what it
cannot (`DropLedgerOK`), runs the model of `lean_dec_ref_cold`'s deletion
worklist to its end (`delLoop`): a `Deletion` of `a`. (The proof runs the
loop with the support's length as its fuel; `Deletion.lifo` states only
that some fuel suffices.) The survivors' counts are those after one
drop per reference from the freed objects. This is the model's loop: the
premises admit objects whose C deletion leaves the current worklist (a
task goes to `deactivate_task`, object.cpp:417-419, which drops a
completed task's value by a nested `lean_dec`, object.cpp:1113-1134,
1219-1227), which the drop's domain excludes (`DropFrees`, as `DropPre`
does). -/
theorem Deletion.exists_of_globalCount (hG : GlobalCount H held L D) (hL : DropLedgerOK L H a)
    (hheld : 1 ≤ held a) (hzero : ∀ o, H a = some o → decRef o.1.rc = none) :
    ∃ F H', Deletion H a F H' := by
  obtain ⟨S, hS, -⟩ := id hG
  obtain ⟨-, o, ha⟩ := hG.held_live hheld
  have hz1 : decN o.1.rc 1 = none := by simp [decN, hzero o ha]
  obtain ⟨n, hn, hn1⟩ := decN_eq_none_iff.mp hz1
  have hax : DropExhausts H a a := .mk [] ha hn List.nodup_nil (by simp) (by simp; omega)
  obtain ⟨F, hF, hh, hnd, hord, hsurv⟩ := run_sim hG hL hheld hS S.length [] a []
    (fun c => ((H c).map (·.1.rc)).getD 0) (by simp) (by simp)
    (fun x hx => by simp at hx; subst hx; exact hax)
    (fun x hx => by simp at hx; subst hx; simp [ha, hz1, edgesFrom_nil])
    (fun x hx => by
      have hxa : x ≠ a := by simpa using hx
      simp [single_ne hxa, edgesFrom_nil, decN])
    (fun i hi => by
      have : i = 0 := by simpa using hi
      subst this; simp [ha, hz1, edgesFrom_nil])
  simp only [List.nil_append] at hnd hord hsurv
  refine ⟨F, fun c => if c ∈ F then none else
    (H c).bind fun oc => (decN oc.1.rc (edgesFrom H F c)).map fun r => ({ oc.1 with rc := r }, oc.2),
    hnd, hh, ⟨S.length, hF⟩, fun i hi => ?_, fun c hc => by simp [hc], fun c oc hoc hcF => ?_,
    fun c hc => by simp [hc]⟩
  · have h := hord i hi
    obtain ⟨oi, hoi⟩ := live_of_decN_none h
    rw [hoi] at h
    exact ⟨oi, hoi, by simpa [single] using h⟩
  · obtain ⟨v, hv⟩ := hsurv c hcF
    rw [hoc] at hv
    simp only [Option.map_some, Option.getD_some] at hv
    exact ⟨v, hv, by simp [hcF, hoc, hv]⟩

end Sim


/-! ## The runtime outcome -/

section Outcome

variable {A : AddrProfile} {held own : Nat → Nat} {L : List InFlight} {D : List Nat} {a : Nat}
  {V : AllocView} {rd : ByteReader}

/-- In the model, where `decRefCold` frees (`none`), so does `decRef`:
both free at `1` and `-1`. Only this implication is proved; it says
nothing of the C entry points. -/
theorem decRef_none_of_decRefCold {rc : Int} (h : decRefCold rc = none) : decRef rc = none := by
  unfold decRefCold at h
  by_cases h1 : rc = 1
  · subst h1; decide
  · have h2 : rc = -1 := by
      simp only [h1, ne_eq, not_false_eq_true, ite_true] at h
      split at h
      · cases h
      · split at h
        · cases h
        · omega
    subst h2; decide

/-- A drop that leaves a count leaves it at every number of drops. -/
theorem decN_fix {rc : Int} (h : decRef rc = some rc) : ∀ k, decN rc k = some rc
  | 0 => rfl
  | k + 1 => by simp [decN, decN_fix h k, h]

/-- **A drop returns in its domain** (not trusted), for any count
primitive `f` that frees only where `decRef` does: from `DropPreGlobal`,
`DropBy f` has an `.ok` outcome. `DecRef` (`f = decRef`) and `DecRefCold`
(`f = decRefCold`) are its instances (`DropPreGlobal.exists_decRef`,
`DropPreGlobal.exists_decRefCold`). -/
theorem DropPreGlobal.exists_dropBy {f : Int → Option Int}
    (hf : ∀ rc, f rc = none → LeanObjectModel.decRef rc = none)
    (pre : DropPreGlobal A held own L D a V rd) :
    ∃ V' rd', DropBy f a V rd (.ok (V', rd')) := by
  obtain ⟨hinv, hown, hown_a, hL, hcw, -⟩ := pre
  have hheld : 1 ≤ held a := by have := hown a; omega
  have hG := hinv.1
  obtain ⟨o, ho, -⟩ := hcw a (.inl rfl)
  have hl4 : ∀ r : Int, (rcBytes r).length = 4 := fun r => by simp [rcBytes]
  rcases hd : f o.1.rc with _ | rc'
  · obtain ⟨F, H', hD⟩ := Deletion.exists_of_globalCount hG hL hheld fun o' ho' => by
      rw [ho] at ho'; cases ho'; exact hf _ hd
    obtain ⟨S, hS, -⟩ := id hG
    -- the survivors whose count changes
    let Ch := S.filter fun c => decide (c ∉ F ∧ (H' c).map (·.1.rc) ≠ (V.heap c).map (·.1.rc))
    have hCh : ∀ c ∈ Ch, CountWordAt A V rd c ∧ V.CountApart c := by
      intro c hc
      simp only [Ch, List.mem_filter, decide_eq_true_eq] at hc
      obtain ⟨-, hcF, hne⟩ := hc
      cases hoc : V.heap c with
      | none => rw [hoc, hD.absent c hoc] at hne; exact absurd rfl hne
      | some oc =>
        obtain ⟨r, hr, hH'⟩ := hD.survivors c oc hoc hcF
        rw [hoc, hH'] at hne
        simp only [Option.map_some, ne_eq, Option.some.injEq] at hne
        have hpos : 0 < edgesFrom V.heap F c := by
          rcases Nat.eq_zero_or_pos (edgesFrom V.heap F c) with h0 | h0
          · rw [h0] at hr; simp [decN] at hr; exact absurd hr.symm hne
          · exact h0
        obtain ⟨b, hb, ob, hob, hcb⟩ := edgesFrom_pos hpos
        have hw := hcw c (.inr ⟨b, ob, hD.dropExhausts hb, hob, hcb⟩)
        obtain ⟨oc', hoc', -, -, -, -, hap⟩ := id hw
        rw [hoc] at hoc'; cases hoc'
        refine ⟨hw, hap fun hfix => hne ?_⟩
        rw [decN_fix hfix] at hr; cases hr; rfl
    have hdisj : ∀ c₁ ∈ Ch, ∀ c₂ ∈ Ch, ∀ x, c₁ ≤ x → x < c₁ + 4 → c₂ ≤ x → x < c₂ + 4 → c₁ = c₂ := by
      intro c₁ h₁ c₂ h₂ x a₁ b₁ a₂ b₂
      refine Classical.byContradiction fun hne => ?_
      obtain ⟨-, hap⟩ := hCh c₁ h₁
      obtain ⟨⟨o₂, ho₂, -, -, -, hext, -⟩, -⟩ := hCh c₂ h₂
      have := hap.1 c₂ o₂ ho₂ (Ne.symm hne)
      simp only [Layout.hdrSize] at hext
      omega
    let newrc : Nat → Int := fun c => ((H' c).map (·.1.rc)).getD 0
    let rd' : ByteReader := fun x =>
      match Ch.find? (fun c => decide (c ≤ x ∧ x < c + 4)) with
      | some c => (rcBytes (newrc c))[x - c]?
      | none => rd x
    have hat : ∀ c ∈ Ch, BytesAt rd' c (rcBytes (newrc c)) := by
      intro c hc i hi
      rw [hl4] at hi
      show (match Ch.find? (fun c' => decide (c' ≤ c + i ∧ c + i < c' + 4)) with
        | some c' => (rcBytes (newrc c'))[c + i - c']?
        | none => rd (c + i)) = _
      rcases hf : Ch.find? (fun c' => decide (c' ≤ c + i ∧ c + i < c' + 4)) with _ | c'
      · rw [List.find?_eq_none] at hf
        exact absurd (by simp; omega) (hf c hc)
      · have hp := List.find?_some hf
        simp only [decide_eq_true_eq] at hp
        have e := hdisj c' (List.mem_of_find?_eq_some hf) c hc (c + i) hp.1 hp.2 (by omega) (by omega)
        subst e
        simp
    have hout : ∀ x, (∀ c o o', V.heap c = some o → H' c = some o' → o'.1.rc ≠ o.1.rc →
        x < c ∨ c + 4 ≤ x) → rd' x = rd x := by
      intro x hx
      show (match Ch.find? (fun c => decide (c ≤ x ∧ x < c + 4)) with
        | some c => (rcBytes (newrc c))[x - c]?
        | none => rd x) = rd x
      rcases hf : Ch.find? (fun c => decide (c ≤ x ∧ x < c + 4)) with _ | c
      · rfl
      · exfalso
        have hp := List.find?_some hf
        simp only [decide_eq_true_eq] at hp
        have hc := List.mem_of_find?_eq_some hf
        simp only [Ch, List.mem_filter, decide_eq_true_eq] at hc
        obtain ⟨-, hcF, hne⟩ := hc
        cases hoc : V.heap c with
        | none => rw [hoc, hD.absent c hoc] at hne; exact hne rfl
        | some oc =>
          obtain ⟨r, -, hH'⟩ := hD.survivors c oc hoc hcF
          rw [hoc, hH'] at hne
          simp only [Option.map_some, ne_eq, Option.some.injEq] at hne
          have := hx c oc _ hoc hH' hne
          omega
    refine ⟨{ V with heap := H', blocks := V.blocks.filter fun b => b.1 ∉ F }, rd', o, ho, ?_⟩
    simp only [hd]
    refine ⟨F, H', hD, rfl, fun x _ _ h3 => hout x h3, fun c oc oc' hoc hoc' hne => ?_⟩
    have hcF : c ∉ F := fun h => by rw [hD.freed c h] at hoc'; cases hoc'
    have hc : c ∈ Ch := by
      simp only [Ch, List.mem_filter, decide_eq_true_eq]
      refine ⟨hS.2 c (by simp [hoc]), hcF, ?_⟩
      rw [hoc, hoc']; simpa using hne
    have := hat c hc
    simp only [newrc, hoc', Option.map_some, Option.getD_some] at this
    exact this
  · by_cases e : rc' = o.1.rc
    · exact ⟨V, rd, o, ho, by simp [hd, e]⟩
    · refine ⟨{ V with heap := V.heap.setRc a rc' }, writeBytes rd a (rcBytes rc'), o, ho, ?_⟩
      simp only [hd, e, ite_false]
      exact ⟨o, ho, rfl, by simpa [hl4] using writeBytes_writesOnly rd a (rcBytes rc'),
        writeBytes_bytesAt rd a (rcBytes rc')⟩

/-- **`lean_dec_ref_cold` returns in its domain** (not trusted): from the
drop's domain over the global invariant (`DropPreGlobal`), `DecRefCold` has
an `.ok` outcome, at every count of the root. This is the model's
totality: a direct call of the runtime's on a single-threaded count above
`1` is outside its contract in every build (`DecRefColdPre`), asserts in a
build with assertions (lean.h:695), and without them returns without a
write (object.cpp:474). At a count it leaves (persistent, sticky, frozen,
or single-threaded above `1`) the view and bytes are unchanged; at one it
moves (`rc + 1` in the multi-threaded band) the root's count word is
written (`DropCountWords`); at `1` or `-1` the deletion runs
(`Deletion.exists_of_globalCount`). There the outcome the proof chooses has
the old bytes with each changed survivor's count word written: each such
survivor is a reference of a freed object (`DropTouches`), so its word is
readable and apart from every other object (`DropCountWords`), and the
words are disjoint. `DeletionBytes` itself, which callers get, keeps the
bytes outside the freed objects' extents and blocks and the changed count
words, and requires each changed count word to hold its new count; here
those words are apart from the freed objects (`DropCountWords`), so the
freed storage's bytes are unconstrained. -/
theorem DropPreGlobal.exists_decRefCold (pre : DropPreGlobal A held own L D a V rd) :
    ∃ V' rd', DecRefCold a V rd (.ok (V', rd')) :=
  pre.exists_dropBy fun _ => decRef_none_of_decRefCold

/-- **`lean_dec_ref` returns in its domain** (not trusted): from
`DropPreGlobal`, `DecRef` has an `.ok` outcome, at every count of the
root. Above `1` it moves the count to `rc - 1` (the root's count word is
written, `DropCountWords`); at `0` it leaves it; elsewhere it is
`decRefCold`'s, as for `DropPreGlobal.exists_decRefCold`. -/
theorem DropPreGlobal.exists_decRef (pre : DropPreGlobal A held own L D a V rd) :
    ∃ V' rd', DecRef a V rd (.ok (V', rd')) :=
  pre.exists_dropBy fun _ h => h

end Outcome

end LeanObjectModel
