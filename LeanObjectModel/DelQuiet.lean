/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.DelAccount
public import LeanObjectModel.OwnDelPerm
public import LeanObjectModel.DropTotal

/-!
# The quiet corollary of the call's split deletion (DEL-CMP-QUIET)

Not trusted (docs/TRUST.md, *Not trusted*): projections of a walk's cuts,
premises on the other threads' edges, and lemmas over them; no definition
of a step or a run changed.

With the atomic drop in its domain at the split start (`DropPreGlobal`, a
premise of each corollary; `DropPreGlobal.exists_decRefCold` gives an
`.ok` outcome there), against any such outcome, whose deletion frees `F`
from the entry heap `H₀`, the support is `F` and every object one of them references
(`quietT`). Where each other thread's edge of a walk keeps, at each
address of the support whose entry lifetime is live at the edge's pre-cut,
the heap entry itself, membership of `D` and the blocks (`QuietCount`; a
count change is a change of the entry),
the walk frees `F` in its order, each freed object's entry lifetime is over
at the exit, and each other object of the support keeps its entry lifetime
with the landing's heap entry and blocks (`DelWalk.quiet`). The exit's heap
itself can differ from the landing's on the support: an address freed in
the window can be reused there, a lifetime `QuietCount` asks nothing of.
Where the other threads' edges also keep the ledger's rows about the
support up to order (`QuietLedger`), the walk's rows about the support at
the exit are, up to order, the start's rows about the support followed by
the skipped drops the landing records (`DropSkips`, a further premise)
(`DelWalk.quiet_ledger`). The proof projects each cut onto the support (`projCut`): the entry lifetimes there, the entry heap
off it, the call's run alone; the merged own-only step lemmas
(`DelRunInv.slot`, `free`, `pop`, `check`) and the ledger step factored out
of `OwnDelLoop.ledgerInv` here (`DelLedgerInv.step`) apply to the
projections unchanged. At a loop edge of the walk whose run at its cursor
is the projected run and whose projection carries the run invariant
(`DelWalk.proj_at` gives it at every cut of a quiet walk before the exit),
the run's nodes and the child the label reads (`DelAct.reads?`) are entry
lifetimes of the support (`DelWalk.reads_entry`), by the entry drop budget
(`dropBudget`). At a walk with no other threads' edges the premises are
vacuous: `OwnDelRunOnly.eq_final_quiet` has
`OwnDelRunOnly.eq_final`'s statement.
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile}
variable {Ψ : RetPolicy} {Q₀ Q P : Nat → Prop} {tid : Nat} {hf : Nat → Nat}

/-! ## The support and the quiet premises -/

/-- **The support of the atomic landing's deletion** (not trusted): the
objects it frees, `F`, and every object one of them references on the entry
heap `H₀`. Fixed by the landing, not by the walk. -/
def quietT (H₀ : LeanHeap) (F : List Nat) (x : Nat) : Bool :=
  decide (x ∈ F) || decide (0 < edgesFrom H₀ F x)

/-- **A ledger row about `T`** (not trusted): its target, or its `stale`
source, is in `T`. By address: a row on an address of `T` reborn in the
window is about `T` too. -/
def InFlight.mentions (T : Nat → Bool) (x : InFlight) : Bool :=
  T x.target || (match x.src with | some b => T b | none => false)

/-- **The other threads' edges are quiet on `T` for the counts** (not
trusted): each other thread's edge of the spine `sp` over the trace `tr`
from `s` keeps, at each address of `T` whose entry lifetime is live at the
edge's pre-cut, the heap entry, membership of `D`, and the blocks recorded
at that address. Nothing is asked of a lifetime born in the window. -/
def QuietCount (s : RunState) (tr : List RunStep) (sp : List DelEdge) (T : Nat → Bool) : Prop :=
  ∀ m e i₁, sp[m]? = some (.env e i₁) → ∀ x, T x = true → liveAt s tr x m = some 0 →
    (cutAt s tr (m + 1)).g.V.heap x = (cutAt s tr m).g.V.heap x ∧
    (x ∈ (cutAt s tr (m + 1)).g.D ↔ x ∈ (cutAt s tr m).g.D) ∧
    ∀ n, ((x, n) ∈ (cutAt s tr (m + 1)).g.V.blocks ↔ (x, n) ∈ (cutAt s tr m).g.V.blocks)

/-- **The other threads' edges are quiet on `T` for the ledger** (not
trusted): each other thread's edge keeps the ledger's rows about `T`
(`InFlight.mentions`), up to order. -/
def QuietLedger (s : RunState) (tr : List RunStep) (sp : List DelEdge) (T : Nat → Bool) : Prop :=
  ∀ m e i₁, sp[m]? = some (.env e i₁) →
    ((cutAt s tr (m + 1)).g.L.filter (InFlight.mentions T)).Perm
      ((cutAt s tr m).g.L.filter (InFlight.mentions T))

/-! ## The projection onto the support -/

/-- **The heap of a cut on the support** (not trusted): at an address of
`T`, the cut's object if it is the entry lifetime (`liveAt` at birth `0`),
else none; off `T`, the entry heap `H₀`'s. -/
def projHeap (s : RunState) (tr : List RunStep) (H₀ : LeanHeap) (T : Nat → Bool) (k : Nat) :
    LeanHeap := fun x =>
  if T x then (if liveAt s tr x k = some 0 then (cutAt s tr k).g.V.heap x else none) else H₀ x

/-- **A cut projected onto the support** (not trusted): the heap on the
support (`projHeap`), `D` filtered to `T`, the deletion list the run `r`
alone, the ledger's rows about `T`; every other field the cut's. -/
def projCut (s : RunState) (tr : List RunStep) (H₀ : LeanHeap) (T : Nat → Bool) (k : Nat)
    (r : DelRun) : GState :=
  { (cutAt s tr k).g with
    V := { (cutAt s tr k).g.V with heap := projHeap s tr H₀ T k }
    D := (cutAt s tr k).g.D.filter T
    dels := [r]
    L := (cutAt s tr k).g.L.filter (InFlight.mentions T) }

section Proj

variable {s : RunState} {tr : List RunStep} {H₀ : LeanHeap} {T : Nat → Bool}

theorem projCut_V (k : Nat) (r : DelRun) :
    (projCut s tr H₀ T k r).V = { (cutAt s tr k).g.V with heap := projHeap s tr H₀ T k } := rfl

theorem projCut_heap (k : Nat) (r : DelRun) :
    (projCut s tr H₀ T k r).V.heap = projHeap s tr H₀ T k := rfl

theorem projCut_D (k : Nat) (r : DelRun) :
    (projCut s tr H₀ T k r).D = (cutAt s tr k).g.D.filter T := rfl

theorem projCut_dels (k : Nat) (r : DelRun) : (projCut s tr H₀ T k r).dels = [r] := rfl

theorem projCut_L (k : Nat) (r : DelRun) :
    (projCut s tr H₀ T k r).L = (cutAt s tr k).g.L.filter (InFlight.mentions T) := rfl

/-- A lifetime is present at its cut. -/
theorem liveAt_present {x k b : Nat} (h : liveAt s tr x k = some b) :
    ((cutAt s tr k).g.V.heap x).isSome := by
  rw [← liveAt_isSome]; simp [h]

/-- The entry lifetime at a cut was the entry lifetime at the cut before. -/
theorem liveAt_zero_pred {x k : Nat} (h : liveAt s tr x (k + 1) = some 0) :
    liveAt s tr x k = some 0 := by
  simp only [liveAt] at h
  split at h
  · simp at h
  · simp at h
  · exact h

/-- The entry lifetime at a cut was the entry lifetime at every earlier one. -/
theorem liveAt_zero_le {x : Nat} : ∀ {k j : Nat}, j ≤ k → liveAt s tr x k = some 0 →
    liveAt s tr x j = some 0
  | 0, j, hj, h => by rw [Nat.le_zero.mp hj]; exact h
  | k + 1, j, hj, h => by
    rcases Nat.lt_or_eq_of_le hj with hlt | rfl
    · exact liveAt_zero_le (Nat.le_of_lt_succ hlt) (liveAt_zero_pred h)
    · exact h

/-- An unchanged heap entry carries the lifetime. -/
theorem liveAt_succ_of_eq {x m : Nat}
    (he : (cutAt s tr (m + 1)).g.V.heap x = (cutAt s tr m).g.V.heap x) :
    liveAt s tr x (m + 1) = liveAt s tr x m := by
  cases h : (cutAt s tr m).g.V.heap x with
  | none =>
    have h0 : liveAt s tr x m = none := by
      have := liveAt_isSome (s := s) (tr := tr) (x := x) m
      rw [h] at this; simpa using this
    rw [h0]; simp only [liveAt, he, h]
  | some o => exact liveAt_succ_of_present (by simp [h]) (by simp [he, h])

/-- An unchanged heap entry has an unchanged projection. -/
theorem projHeap_succ_of_eq {x m : Nat}
    (he : (cutAt s tr (m + 1)).g.V.heap x = (cutAt s tr m).g.V.heap x) :
    projHeap s tr H₀ T (m + 1) x = projHeap s tr H₀ T m x := by
  simp only [projHeap, liveAt_succ_of_eq he, he]

/-- A heap kept on the support's entry lifetimes keeps the projection. -/
theorem projHeap_succ_of_live {m : Nat}
    (hq : ∀ x, T x = true → liveAt s tr x m = some 0 →
      (cutAt s tr (m + 1)).g.V.heap x = (cutAt s tr m).g.V.heap x) :
    projHeap s tr H₀ T (m + 1) = projHeap s tr H₀ T m := by
  funext x
  unfold projHeap
  by_cases hT : T x = true
  · by_cases h0 : liveAt s tr x m = some 0
    · have he := hq x hT h0
      have h1 : liveAt s tr x (m + 1) = some 0 := by rw [liveAt_succ_of_eq he]; exact h0
      simp [hT, h0, h1, he]
    · have h1 : liveAt s tr x (m + 1) ≠ some 0 := fun h => h0 (liveAt_zero_pred h)
      simp [hT, h0, h1]
  · simp [hT]

/-- A kept heap keeps the projection. -/
theorem projHeap_succ_keep {m : Nat}
    (hH : (cutAt s tr (m + 1)).g.V.heap = (cutAt s tr m).g.V.heap) :
    projHeap s tr H₀ T (m + 1) = projHeap s tr H₀ T m :=
  projHeap_succ_of_live fun x _ _ => by rw [hH]

/-- A count update at an entry lifetime of the support is the projection's. -/
theorem projHeap_succ_setRc {m w : Nat} {v : Int} (hT : T w = true)
    (hl : liveAt s tr w m = some 0)
    (hH : (cutAt s tr (m + 1)).g.V.heap = (cutAt s tr m).g.V.heap.setRc w v) :
    projHeap s tr H₀ T (m + 1) = (projHeap s tr H₀ T m).setRc w v := by
  funext x
  rw [LeanHeap.setRc_apply]
  by_cases e : x = w
  · subst e
    simp only [ite_true]
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp (liveAt_present hl)
    have h1 : ((cutAt s tr (m + 1)).g.V.heap x).isSome := by
      rw [hH, LeanHeap.setRc_apply]; simp [ho]
    have hl₁ : liveAt s tr x (m + 1) = some 0 := by
      rw [liveAt_succ_of_present (liveAt_present hl) h1]; exact hl
    simp only [projHeap, hT, ite_true, hl₁, hl, hH, LeanHeap.setRc_apply]
  · simp only [e, ite_false]
    exact projHeap_succ_of_eq (by rw [hH, LeanHeap.setRc_apply]; simp [e])

/-- A free of an object of the support is the projection's. -/
theorem projHeap_succ_erase {m b : Nat} (hT : T b = true)
    (hH : (cutAt s tr (m + 1)).g.V.heap = (cutAt s tr m).g.V.heap.erase b) :
    projHeap s tr H₀ T (m + 1) = (projHeap s tr H₀ T m).erase b := by
  funext x
  simp only [LeanHeap.erase]
  by_cases e : x = b
  · subst e
    simp [projHeap, hT, hH, LeanHeap.erase]
  · simp only [e, ite_false]
    exact projHeap_succ_of_eq (by rw [hH]; simp [LeanHeap.erase, e])

/-- The projected heap at an entry lifetime of the support is the cut's. -/
theorem projHeap_live {x k : Nat} (hT : T x = true) (hl : liveAt s tr x k = some 0) :
    projHeap s tr H₀ T k x = (cutAt s tr k).g.V.heap x := by
  simp [projHeap, hT, hl]

/-- An address of the support present in the projection holds its entry
lifetime. -/
theorem projHeap_isSome {x k : Nat} (hT : T x = true)
    (h : (projHeap s tr H₀ T k x).isSome) : liveAt s tr x k = some 0 := by
  unfold projHeap at h
  simp only [hT, ite_true] at h
  split at h
  · assumption
  · simp at h

end Proj

/-! ## The run invariant under a projection -/

/-- **The run's invariant reads only the heap, the run and the nodes'
membership of `D`** (not trusted). -/
theorem DelRunInv.congr {H₀ : LeanHeap} {a : Nat} {g g' : GState} {Fd : List Nat} {r : DelRun}
    (hI : DelRunInv H₀ a g Fd r) (hH : g'.V.heap = g.V.heap) (hr : g'.dels[0]? = some r)
    (hD : ∀ c ∈ r.nodes, c ∈ g.D → c ∈ g'.D) : DelRunInv H₀ a g' Fd r := by
  obtain ⟨-, hb, hn, hf, hq, he, hs, ho, hao, hro, hsim⟩ := hI
  refine ⟨hr, fun c o h => hb c o (by rw [← hH]; exact h), fun c h => by rw [hH]; exact hn c h,
    fun c => by rw [hH]; exact hf c, fun c hc => ⟨by rw [hH]; exact (hq c hc).1,
      hD c hc (hq c hc).2⟩, he, fun c o₀ o h₀ h hc => hs c o₀ o h₀ (by rw [← hH]; exact h) hc,
    ho, hao, fun t w h => by rw [hH]; exact hro t w h, ?_⟩
  obtain ⟨m, cnt, hc, hl⟩ := hsim
  exact ⟨m, cnt, fun c o h => hc c o (by rw [← hH]; exact h), hl⟩

section Walk

variable {a : Nat} {c p : Nat → Nat} {s s₁ : RunState} {tr : List RunStep} {sp : List DelEdge}

/-- **The projected cut `0` carries the start's run invariant** (not
trusted). -/
theorem DelRunInv.proj₀ (hs : OwnDelStart A tid a c p s s₁) {T : Nat → Bool} (haT : T a = true) :
    DelRunInv s.g.V.heap a (projCut s₁ tr s.g.V.heap T 0 ⟨some (a, 0), [], none⟩) []
      ⟨some (a, 0), [], none⟩ := by
  have hI := hs.runInv
  have hV := hs.view_eq
  have hc0 : cutAt s₁ tr 0 = s₁ := by simp [cutAt, RunStep.last]
  refine hI.congr ?_ rfl ?_
  · rw [projCut_heap]
    funext x
    unfold projHeap
    rw [hc0]
    by_cases hT : T x = true
    · by_cases hx : (s₁.g.V.heap x).isSome
      · have : liveAt s₁ tr x 0 = some 0 := by simp [liveAt, hc0, hx]
        simp [hT, this]
      · have : liveAt s₁ tr x 0 = none := by simp [liveAt, hc0, hx]
        simp only [hT, ite_true, this]
        exact (Option.not_isSome_iff_eq_none.mp hx).symm
    · simp only [hT]; rw [hV]; rfl
  · intro x hx hxD
    simp [DelRun.nodes] at hx
    subst hx
    rw [projCut_D, hc0]
    exact List.mem_filter.mpr ⟨hxD, haT⟩

/-- **Another thread's edge, quiet on `T`, keeps the projected run
invariant** (not trusted): the projection's heap is kept, the run's nodes
stay on `D`. -/
theorem DelRunInv.proj_env {H₀ : LeanHeap} {T : Nat → Bool} {m : Nat} {e : DelsEdit} {i₁ : Nat}
    {Fd : List Nat} {r : DelRun}
    (hq : QuietCount s₁ tr sp T) (hm : sp[m]? = some (.env e i₁))
    (hI : DelRunInv H₀ a (projCut s₁ tr H₀ T m r) Fd r) :
    DelRunInv H₀ a (projCut s₁ tr H₀ T (m + 1) r) Fd r := by
  refine hI.congr ?_ rfl ?_
  · rw [projCut_heap, projCut_heap]
    exact projHeap_succ_of_live fun x hT hl => (hq m e i₁ hm x hT hl).1
  · intro x hx hxD
    rw [projCut_D] at hxD ⊢
    obtain ⟨hxD, hT⟩ := List.mem_filter.mp hxD
    have hl : liveAt s₁ tr x m = some 0 :=
      projHeap_isSome hT (by have := (hI.queuedLive x hx).1; rwa [projCut_heap] at this)
    exact List.mem_filter.mpr ⟨(hq m e i₁ hm x hT hl).2.1.mpr hxD, hT⟩

end Walk

/-! ## The call reads only entry lifetimes -/

section Reads

variable {a : Nat} {s s₁ : RunState} {tr : List RunStep}

/-- A node of the run is an entry lifetime of the support (not trusted). -/
theorem DelRunInv.node_live {H₀ : LeanHeap} {T : Nat → Bool} {m : Nat} {Fd : List Nat}
    {r : DelRun} (hI : DelRunInv H₀ a (projCut s₁ tr H₀ T m r) Fd r) {x : Nat}
    (hx : x ∈ r.nodes) : T x = true ∧ liveAt s₁ tr x m = some 0 := by
  obtain ⟨hp, hD⟩ := hI.queuedLive x hx
  rw [projCut_D] at hD
  have hT := (List.mem_filter.mp hD).2
  exact ⟨hT, projHeap_isSome hT (by rwa [projCut_heap] at hp)⟩

/-- When `w` is the child at the run's active slot (that slot's own drop
not yet counted), the drops of `w` the run has made so far are strictly below the landing's
total for `w`: its references from `F`, and the root's own drop when `w`
is the root. -/
theorem DelRunInv.dropped_lt {H₀ : LeanHeap} {g : GState} {Fd F : List Nat} {r : DelRun}
    {N : Nat} (hI : DelRunInv H₀ a g Fd r) (hL : DelLoopNodup H₀ a)
    (hN : delLoop H₀ N (delCnt₀ H₀) a [] = some F) (hF : F.Nodup)
    {b k w : Nat} {o₀ : Obj} (ha : r.active = some (b, k)) (h₀ : H₀ b = some o₀)
    (hw : (delRefs o₀.2)[k]? = some w) :
    r.dropped H₀ a Fd w < edgesFrom H₀ F w + if w = a then 1 else 0 := by
  have hnd := hI.nodup hL
  have hbn : b ∈ r.nodes := by rw [DelRun.nodes_of_active ha]; exact List.mem_cons_self
  have hbF : b ∈ F := hI.nodes_sub hN b hbn
  have hFd : ∀ x ∈ Fd, x ∈ F := by
    obtain ⟨m, cnt, -, hsim⟩ := hI.sim
    have h1 := delLoop_mono m hN
    rw [hsim N] at h1
    obtain ⟨R, -, hFR⟩ := Option.map_eq_some_iff.mp h1
    intro x hx; rw [← hFR]; exact List.mem_append_left _ hx
  have hbFd : b ∉ Fd := fun h => (List.nodup_append.mp hnd).2.2 b h b hbn rfl
  have hnd' : (Fd ++ [b]).Nodup :=
    List.nodup_append.mpr ⟨(List.nodup_append.mp hnd).1, (by simp),
      fun x hx y hy e => hbFd (by simp only [List.mem_singleton] at hy; rw [← hy, ← e]; exact hx)⟩
  have hle := edgesFrom_le_of_sub (H := H₀) hnd' hF (fun x hx => by
    rcases List.mem_append.mp hx with hx | hx
    · exact hFd x hx
    · simp only [List.mem_singleton] at hx; subst hx; exact hbF) w
  rw [edgesFrom_append, edgesFrom_cons, edgesFrom_nil, h₀] at hle
  simp only [Option.map_some, Option.getD_some, Nat.add_zero] at hle
  have htake : ((delRefs o₀.2).take (k + 1)).count w = ((delRefs o₀.2).take k).count w + 1 := by
    rw [List.take_add_one, List.count_append, hw]; simp
  have hsub : ((delRefs o₀.2).take (k + 1)).count w ≤ (delRefs o₀.2).count w :=
    (List.take_sublist _ _).count_le _
  rw [delRefs_count] at hsub
  simp only [DelRun.dropped, ha, h₀, Option.map_some, Option.getD_some]
  omega

/-- **The active slot's child is an entry lifetime** (not trusted; against
the landing's deletion, with the drop's domain at the split start): at a
cut whose projection carries the run invariant, the child at the active
slot is in the support and holds its entry lifetime (the run's nodes are
`DelRunInv.node_live`'s; both together, `DelWalk.reads_entry`). A freed child is not met again: its count was exhausted by its last drop
(`dropBudget`, `decN_eq_none_iff`), and the active slot is one drop more. -/
theorem DelRunInv.child_live
    (hpre : DropPreGlobal A s.g.held (single a) s.g.L s.g.D a s.g.V s.g.rd)
    {F : List Nat} {HA : LeanHeap} (hD : Deletion s.g.V.heap a F HA) {m : Nat} {Fd : List Nat}
    {r : DelRun}
    (hI : DelRunInv s.g.V.heap a (projCut s₁ tr s.g.V.heap (quietT s.g.V.heap F) m r) Fd r)
    {b k w : Nat} {ob : Obj} (ha : r.active = some (b, k))
    (hb : (cutAt s₁ tr m).g.V.heap b = some ob) (hw : (delRefs ob.2)[k]? = some w) :
    quietT s.g.V.heap F w = true ∧ liveAt s₁ tr w m = some 0 := by
  have hbn : b ∈ r.nodes := by rw [DelRun.nodes_of_active ha]; exact List.mem_cons_self
  obtain ⟨hbT, hbl⟩ := hI.node_live hbn
  have hbP : (projCut s₁ tr s.g.V.heap (quietT s.g.V.heap F) m r).V.heap b = some ob := by
    rw [projCut_heap, projHeap_live hbT hbl, hb]
  obtain ⟨o₀, h₀, eb⟩ := hI.active_refs hbP
  rw [eb] at hw
  have hL := hD.loopNodup
  obtain ⟨N, hN₀⟩ := hD.lifo
  have hN : delLoop s.g.V.heap N (delCnt₀ s.g.V.heap) a [] = some F := hN₀
  have hbF : b ∈ F := hI.nodes_sub hN b hbn
  have hwr : w ∈ o₀.2.refs := by
    have : 0 < (delRefs o₀.2).count w :=
      List.count_pos_iff.mpr (List.mem_of_getElem? hw)
    rw [delRefs_count] at this
    exact List.count_pos_iff.mp this
  have hwT : quietT s.g.V.heap F w = true := by
    simp [quietT, edgesFrom_pos_of_mem hbF h₀ hwr]
  obtain ⟨hinv, hown, hone, hLok, hcw, -⟩ := hpre
  obtain ⟨ow₀, hw₀, -⟩ := hcw w (.inr ⟨b, o₀, hD.dropExhausts hbF, h₀, hwr⟩)
  have hwFd : w ∉ Fd := by
    intro hwFd
    have hFd : ∀ x ∈ Fd, x ∈ F := by
      obtain ⟨m', cnt, -, hsim⟩ := hI.sim
      have h1 := delLoop_mono m' hN
      rw [hsim N] at h1
      obtain ⟨R, -, hFR⟩ := Option.map_eq_some_iff.mp h1
      intro x hx; rw [← hFR]; exact List.mem_append_left _ hx
    have hex := hI.exhausted w ow₀ hw₀ (.inl hwFd)
    obtain ⟨n, hn, hnle⟩ := decN_eq_none_iff.mp hex
    have hheld : 1 ≤ s.g.held a := Nat.le_trans hone (hown a)
    have hbud := dropBudget hinv.1 hLok hheld (hD.dropExhausts (hFd w hwFd)) hw₀ hn hD.nodup
      (fun x hx => hD.dropExhausts hx)
    have hlt := hI.dropped_lt hL hN hD.nodup ha h₀ hw
    have hha : (if w = a then 1 else 0) ≤ s.g.held w := by
      split
      · next e => rw [e]; exact hheld
      · exact Nat.zero_le _
    omega
  have hP : ((projCut s₁ tr s.g.V.heap (quietT s.g.V.heap F) m r).V.heap w).isSome := by
    cases e : (projCut s₁ tr s.g.V.heap (quietT s.g.V.heap F) m r).V.heap w with
    | some _ => rfl
    | none => exact absurd ((hI.freedIff w).mpr ⟨by simp [hw₀], e⟩) hwFd
  exact ⟨hwT, projHeap_isSome hwT (by rwa [projCut_heap] at hP)⟩

end Reads

/-! ## The spine's positions -/

section Spine

variable {d : Bool} {i : Nat} {s : RunState} {tr : List RunStep} {sp : List DelEdge}

theorem cutAt_zero (s : RunState) (tr : List RunStep) : cutAt s tr 0 = s := by
  simp [cutAt, RunStep.last]

theorem cutAt_length (s : RunState) (tr : List RunStep) : cutAt s tr tr.length = RunStep.last s tr := by
  simp [cutAt]

theorem take_succ_of_getElem? {α : Type} {l : List α} {m : Nat} {e : α} (h : l[m]? = some e) :
    l.take (m + 1) = l.take m ++ [e] := by
  rw [List.take_add_one, h, Option.toList_some]

theorem runOf_snoc (r : DelRun) (l : List DelEdge) (e : DelEdge) :
    runOf r (l ++ [e]) = e.runStep (runOf r l) := by
  simp [runOf, List.foldl_append]

theorem filterMap_singleton' {α β : Type} (f : α → Option β) (x : α) :
    [x].filterMap f = (f x).toList := by
  cases h : f x <;> simp [h]

theorem spineActs_snoc (l : List DelEdge) (e : DelEdge) :
    spineActs (l ++ [e]) = spineActs l ++ e.label?.toList := by
  cases e <;> simp [spineActs, DelEdge.label?]

/-- A loop step's run index is the spine's cursor before it. -/
theorem DelWalk.loop_cursor (h : DelWalk A Ψ Q P tid hf d i s tr sp) :
    ∀ {k j : Nat} {act : DelAct}, sp[k]? = some (.loop j act) → j = cursorOf i (sp.take k) := by
  induction h with
  | stop => intro k _ _ hk; simp at hk
  | finish => intro k _ _ hk; cases k <;> simp at hk
  | loop _ _ ih =>
    intro k _ _ hk
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, DelEdge.loop.injEq] at hk
      obtain ⟨rfl, rfl⟩ := hk
      simp [cursorOf]
    | succ k => simpa [cursorOf, DelEdge.cursorStep] using ih (by simpa using hk)
  | env _ _ _ _ _ ih =>
    intro k _ _ hk
    cases k with
    | zero => simp at hk
    | succ k => simpa [cursorOf, DelEdge.cursorStep] using ih (by simpa using hk)

/-- The exit edge of a walk is its step. -/
theorem DelWalk.finish_at (h : DelWalk A Ψ Q P tid hf d i s tr sp) :
    ∀ {k j : Nat}, sp[k]? = some (.finish j) →
      OwnDelFinish A tid j (cutAt s tr k) (cutAt s tr (k + 1)) := by
  induction h with
  | stop => intro k _ hk; simp at hk
  | finish hfin =>
    intro k _ hk
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, DelEdge.finish.injEq] at hk
      subst hk
      simpa [cutAt, RunStep.last] using hfin
    | succ k => simp at hk
  | loop _ _ ih =>
    intro k _ hk
    cases k with
    | zero => simp at hk
    | succ k => simpa [cutAt, RunStep.last] using ih (by simpa using hk)
  | env _ _ _ _ _ ih =>
    intro k _ hk
    cases k with
    | zero => simp at hk
    | succ k => simpa [cutAt, RunStep.last] using ih (by simpa using hk)

/-- **Where a walk reaching its exit ends** (not trusted): its last edge,
at cut `k`, is the exit at the cursor there, and no edge before it is. -/
theorem DelWalk.finish_pos (h : DelWalk A Ψ Q P tid hf true i s tr sp) :
    ∃ k, sp.length = k + 1 ∧ tr.length = k + 1 ∧
      sp[k]? = some (.finish (cursorOf i (sp.take k))) ∧ (∀ e ∈ sp.take k, e.isFinish = false) ∧
      OwnDelFinish A tid (cursorOf i (sp.take k)) (cutAt s tr k) (cutAt s tr (k + 1)) := by
  generalize hd : true = d at h
  induction h with
  | stop => cases hd
  | finish hfin =>
    exact ⟨0, rfl, rfl, by simp [cursorOf], by simp, by simpa [cutAt, RunStep.last, cursorOf] using hfin⟩
  | loop _ _ ih =>
    obtain ⟨k, h1, h2, h3, h4, h5⟩ := ih hd
    refine ⟨k + 1, by simp [h1], by simp [h2], by simpa [cursorOf, DelEdge.cursorStep] using h3,
      ?_, by simpa [cutAt, RunStep.last, cursorOf, DelEdge.cursorStep] using h5⟩
    intro e he
    simp only [List.take_succ_cons, List.mem_cons] at he
    rcases he with rfl | he
    · rfl
    · exact h4 e he
  | env _ _ _ _ _ ih =>
    obtain ⟨k, h1, h2, h3, h4, h5⟩ := ih hd
    refine ⟨k + 1, by simp [h1], by simp [h2], by simpa [cursorOf, DelEdge.cursorStep] using h3,
      ?_, by simpa [cutAt, RunStep.last, cursorOf, DelEdge.cursorStep] using h5⟩
    intro e he
    simp only [List.take_succ_cons, List.mem_cons] at he
    rcases he with rfl | he
    · rfl
    · exact h4 e he

end Spine

/-! ## A loop step on the projections -/

section Step

variable {a : Nat} {s s₁ : RunState} {tr : List RunStep}

/-- The slot a reading label reads, at its run. -/
theorem DelStepAt.reads_slot {act : DelAct} {c : Nat → Nat} {g g' : GState}
    (h : DelStepAt A act c g g') {w : Nat} (hw : act.reads? = some w) :
    ∃ r b k o, g.dels[act.idx]? = some r ∧ r.active = some (b, k) ∧ g.V.heap b = some o ∧
      (delRefs o.2)[k]? = some w := by
  cases h with
  | start => simp [DelAct.reads?] at hw
  | finish => simp [DelAct.reads?] at hw
  | free => simp [DelAct.reads?] at hw
  | pop => simp [DelAct.reads?] at hw
  | plainLive hr ha _ ho hw' =>
    simp only [DelAct.reads?, Option.some.injEq] at hw; subst hw; exact ⟨_, _, _, _, hr, ha, ho, hw'⟩
  | finalST hr ha _ ho hw' =>
    simp only [DelAct.reads?, Option.some.injEq] at hw; subst hw; exact ⟨_, _, _, _, hr, ha, ho, hw'⟩
  | skip hr ha _ ho hw' =>
    simp only [DelAct.reads?, Option.some.injEq] at hw; subst hw; exact ⟨_, _, _, _, hr, ha, ho, hw'⟩
  | check hr ha _ ho hw' =>
    simp only [DelAct.reads?, Option.some.injEq] at hw; subst hw; exact ⟨_, _, _, _, hr, ha, ho, hw'⟩
  | commit hr ha _ ho hw' =>
    simp only [DelAct.reads?, Option.some.injEq] at hw; subst hw; exact ⟨_, _, _, _, hr, ha, ho, hw'⟩
  | finalMT hr ha _ ho hw' =>
    simp only [DelAct.reads?, Option.some.injEq] at hw; subst hw; exact ⟨_, _, _, _, hr, ha, ho, hw'⟩

/-- **A loop step on the projections** (not trusted): at a cut whose
projection carries the run invariant, where the active slot's child holds
its entry lifetime of `T`, the step's projection carries it for the run
after the step, the freed object appended. Each label is the merged
own-only lemma's (`DelRunInv.slot`, `free`, `pop`, `check`) at the
projected heaps and sets. -/
theorem DelRunInv.proj_step {H₀ : LeanHeap} {T : Nat → Bool} {m j : Nat} {act : DelAct}
    {Fd : List Nat} {r : DelRun}
    (hI : DelRunInv H₀ a (projCut s₁ tr H₀ T m r) Fd r)
    (hl : OwnDelLoop A tid j act (cutAt s₁ tr m) (cutAt s₁ tr (m + 1)))
    (hr : (cutAt s₁ tr m).g.dels[j]? = some r) (hL : DelLoopNodup H₀ a)
    (hlive : ∀ b k ob w, r.active = some (b, k) → (cutAt s₁ tr m).g.V.heap b = some ob →
      (delRefs ob.2)[k]? = some w → T w = true ∧ liveAt s₁ tr w m = some 0) :
    DelRunInv H₀ a (projCut s₁ tr H₀ T (m + 1) (act.runAfter r)) (Fd ++ act.freeOf?.toList)
      (act.runAfter r) := by
  obtain ⟨hat, -, hloop, hstep, -⟩ := hl
  generalize (fun _ : Nat => (0 : Nat)) = c₀ at hstep
  have hnode : ∀ b k o, r.active = some (b, k) → (cutAt s₁ tr m).g.V.heap b = some o →
      projHeap s₁ tr H₀ T m b = some o ∧ T b = true := fun b k o ha hb => by
    obtain ⟨hT, h0⟩ := hI.node_live (by rw [DelRun.nodes_of_active ha]; exact List.mem_cons_self)
    exact ⟨by rw [projHeap_live hT h0, hb], hT⟩
  have hchild : ∀ b k o w ow, r.active = some (b, k) → (cutAt s₁ tr m).g.V.heap b = some o →
      (delRefs o.2)[k]? = some w → (cutAt s₁ tr m).g.V.heap w = some ow →
      projHeap s₁ tr H₀ T m w = some ow := fun b k o w ow ha hb hw hwo => by
    obtain ⟨hT, h0⟩ := hlive b k o w ha hb hw
    rw [projHeap_live hT h0, hwo]
  have hdl₁ : (projCut s₁ tr H₀ T (m + 1) (act.runAfter r)).dels[0]? = some (act.runAfter r) := rfl
  have hkeep : (cutAt s₁ tr (m + 1)).g.V = (cutAt s₁ tr m).g.V →
      (projCut s₁ tr H₀ T (m + 1) (act.runAfter r)).V = (projCut s₁ tr H₀ T m r).V := fun hV => by
    rw [projCut_V, projCut_V, projHeap_succ_keep (H₀ := H₀) (T := T) (congrArg AllocView.heap hV), hV]
  cases hstep with
  | start => simp [DelAct.isLoop] at hloop
  | finish => simp [DelAct.isLoop] at hloop
  | @plainLive _ _ i tid' b k w r' o ow hr' ha _ ho hw _ hwo _ hgt hup _ hD _ _ _ =>
    simp only [DelAct.idx] at hat; subst hat
    have e := Option.some.inj (hr.symm.trans hr'); subst e
    obtain ⟨o', ho', hV, -, -⟩ := hup
    rw [hwo] at ho'; cases ho'
    obtain ⟨hbP, -⟩ := hnode b k o ha ho
    have hwP := hchild b k o w ow ha ho hw hwo
    obtain ⟨hT, h0⟩ := hlive b k o w ha ho hw
    have hdec : decRef ow.1.rc = some (ow.1.rc - 1) := by unfold decRef; simp [hgt]
    show DelRunInv _ _ _ (Fd ++ []) _
    rw [List.append_nil]
    exact hI.slot ha hbP hw hwP hdl₁ (.inl ⟨_, hdec,
      projHeap_succ_setRc hT h0 (congrArg AllocView.heap hV), rfl,
      by rw [projCut_D, projCut_D, hD]⟩)
  | @finalST _ _ i tid' b k w r' o ow hr' ha _ ho hw _ hwo _ h1 _ _ _ _ _ _ hV _ _ _ hD _ _ _ _ =>
    simp only [DelAct.idx] at hat; subst hat
    have e := Option.some.inj (hr.symm.trans hr'); subst e
    obtain ⟨hbP, -⟩ := hnode b k o ha ho
    have hwP := hchild b k o w ow ha ho hw hwo
    obtain ⟨hT, -⟩ := hlive b k o w ha ho hw
    have hdec : decRef ow.1.rc = none := by rw [h1]; decide
    show DelRunInv _ _ _ (Fd ++ []) _
    rw [List.append_nil]
    exact hI.slot ha hbP hw hwP hdl₁ (.inr ⟨hdec, projHeap_succ_keep (congrArg AllocView.heap hV), rfl,
      by rw [projCut_D, projCut_D, hD, List.filter_cons_of_pos hT]⟩)
  | @skip _ _ i tid' b k w r' o ow rc hr' ha _ ho hw _ hwo _ _ hobs hrc hband hV _ _ hD _ _ _ =>
    simp only [DelAct.idx] at hat; subst hat
    have e := Option.some.inj (hr.symm.trans hr'); subst e
    have er := hobs.eq hwo
    subst er
    obtain ⟨hbP, -⟩ := hnode b k o ha ho
    have hwP := hchild b k o w ow ha ho hw hwo
    show DelRunInv _ _ _ (Fd ++ []) _
    rw [List.append_nil]
    exact hI.slot ha hbP hw hwP hdl₁ (.inl ⟨_, decRef_skip hrc hband,
      by rw [projCut_heap, projCut_heap,
        projHeap_succ_keep (H₀ := H₀) (T := T) (congrArg AllocView.heap hV), LeanHeap.setRc_self hwP],
      rfl, by rw [projCut_D, projCut_D, hD]⟩)
  | @check _ _ i tid' b k w r' o ow rc hr' ha _ ho hw _ hwo _ _ hobs hlo hhi _ _ hV _ _ _ hD _ _ =>
    simp only [DelAct.idx] at hat; subst hat
    have e := Option.some.inj (hr.symm.trans hr'); subst e
    have er := hobs.eq hwo
    subst er
    obtain ⟨hbP, -⟩ := hnode b k o ha ho
    have hwP := hchild b k o w ow ha ho hw hwo
    show DelRunInv _ _ _ (Fd ++ []) _
    rw [List.append_nil]
    exact hI.check ha hbP hw hwP hlo hhi hdl₁ (hkeep hV) (by rw [projCut_D, projCut_D, hD])
  | @commit _ _ i tid' b k w r' o ow hr' ha hrel ho hw hwo hlo hhi _ _ hup _ hD _ _ _ =>
    simp only [DelAct.idx] at hat; subst hat
    have e := Option.some.inj (hr.symm.trans hr'); subst e
    obtain ⟨hbP, -⟩ := hnode b k o ha ho
    have hwP := hchild b k o w ow ha ho hw hwo
    obtain ⟨hT, h0⟩ := hlive b k o w ha ho hw
    obtain ⟨_, _, _, ow', _, _, _, hwo', hlo', _⟩ := hI.relOpen _ _ hrel
    have e' := Option.some.inj (hwP.symm.trans hwo'); subst e'
    obtain ⟨o', ho', hV, -, -⟩ := hup
    rw [hwo] at ho'; cases ho'
    have hdec : decRef ow.1.rc = some (ow.1.rc + 1) := by
      unfold decRef decRefCold
      have h1 : ¬ 1 < ow.1.rc := by omega
      have h2 : ow.1.rc ≠ 0 := by omega
      have h3 : ow.1.rc ≠ 1 := by omega
      have h4 : ¬ (0 ≤ ow.1.rc ∨ ow.1.rc ≤ Layout.rcStickyDrop) := by omega
      have h5 : ow.1.rc ≠ -1 := by omega
      simp [h1, h2, h3, h4, h5]
    show DelRunInv _ _ _ (Fd ++ []) _
    rw [List.append_nil]
    exact hI.slot ha hbP hw hwP hdl₁ (.inl ⟨_, hdec,
      projHeap_succ_setRc hT h0 (congrArg AllocView.heap hV), rfl,
      by rw [projCut_D, projCut_D, hD]⟩)
  | @finalMT _ _ i tid' b k w r' o ow hr' ha _ ho hw _ hwo _ h1 _ _ _ _ _ _ hV _ _ _ hD _ _ _ _ =>
    simp only [DelAct.idx] at hat; subst hat
    have e := Option.some.inj (hr.symm.trans hr'); subst e
    obtain ⟨hbP, -⟩ := hnode b k o ha ho
    have hwP := hchild b k o w ow ha ho hw hwo
    obtain ⟨hT, -⟩ := hlive b k o w ha ho hw
    have hdec : decRef ow.1.rc = none := by rw [h1]; decide
    show DelRunInv _ _ _ (Fd ++ []) _
    rw [List.append_nil]
    exact hI.slot ha hbP hw hwP hdl₁ (.inr ⟨hdec, projHeap_succ_keep (congrArg AllocView.heap hV), rfl,
      by rw [projCut_D, projCut_D, hD, List.filter_cons_of_pos hT]⟩)
  | @free _ _ i tid' b k r' o hr' ha _ ho hk _ _ _ hfree _ hD _ _ _ =>
    simp only [DelAct.idx] at hat; subst hat
    have e := Option.some.inj (hr.symm.trans hr'); subst e
    obtain ⟨o₁, n, -, -, hV, -⟩ := hfree
    obtain ⟨hbP, hbT⟩ := hnode b k o ha ho
    exact hI.free hL ha hbP hk hdl₁ (projHeap_succ_erase hbT (congrArg AllocView.heap hV))
      (by rw [projCut_D, projCut_D, hD, List.erase_filter])
  | @pop _ _ i tid' t r' rest hr' ha _ ht _ hV _ _ _ hD _ _ _ =>
    simp only [DelAct.idx] at hat; subst hat
    have e := Option.some.inj (hr.symm.trans hr'); subst e
    have hra : (DelAct.pop i tid' t).runAfter r = ⟨some (t, 0), rest, none⟩ := by
      simp [DelAct.runAfter, ht]
    have hV' := hkeep hV
    rw [hra] at hdl₁ hV' ⊢
    show DelRunInv _ _ _ (Fd ++ []) _
    rw [List.append_nil]
    exact hI.pop ha ht hdl₁ hV' (by rw [projCut_D, projCut_D, hD])

/-- **The call reads only entry lifetimes** (not trusted; against the
landing's deletion, with the drop's domain at the split start): at a loop
step of the walk, with `r` the run at its cursor and the projection onto
`r` carrying the run invariant, each node of `r` and the child the label
reads (`DelAct.reads?`) are in the support and hold their entry lifetimes;
so the projected heap is the cut's there. -/
theorem DelWalk.reads_entry {d : Bool} {i : Nat} {sp : List DelEdge}
    (hw : DelWalk A Ψ Q P tid hf d i s₁ tr sp)
    (hpre : DropPreGlobal A s.g.held (single a) s.g.L s.g.D a s.g.V s.g.rd)
    {F : List Nat} {HA : LeanHeap} (hD : Deletion s.g.V.heap a F HA)
    {m j : Nat} {act : DelAct} (hm : sp[m]? = some (.loop j act)) {Fd : List Nat} {r : DelRun}
    (hr : (cutAt s₁ tr m).g.dels[j]? = some r)
    (hI : DelRunInv s.g.V.heap a (projCut s₁ tr s.g.V.heap (quietT s.g.V.heap F) m r) Fd r)
    {x : Nat} (hx : x ∈ r.nodes ∨ act.reads? = some x) :
    quietT s.g.V.heap F x = true ∧ liveAt s₁ tr x m = some 0 := by
  rcases hx with hx | hx
  · exact hI.node_live hx
  · obtain ⟨hat, -, -, hstep, -⟩ := hw.loop_at hm
    obtain ⟨r', b, k, o, hr', ha, ho, hwk⟩ := hstep.reads_slot hx
    rw [hat, hr] at hr'; cases hr'
    exact hI.child_live hpre hD ha ho hwk

/-- **A loop step of the walk keeps the projected run invariant** (not
trusted): `DelRunInv.proj_step`, its child's entry lifetime from
`DelRunInv.child_live`. -/
theorem DelRunInv.proj_loop {d : Bool} {i : Nat} {sp : List DelEdge}
    (hw : DelWalk A Ψ Q P tid hf d i s₁ tr sp)
    (hpre : DropPreGlobal A s.g.held (single a) s.g.L s.g.D a s.g.V s.g.rd)
    {F : List Nat} {HA : LeanHeap} (hD : Deletion s.g.V.heap a F HA)
    {m j : Nat} {act : DelAct} (hm : sp[m]? = some (.loop j act)) {Fd : List Nat} {r : DelRun}
    (hr : (cutAt s₁ tr m).g.dels[j]? = some r)
    (hI : DelRunInv s.g.V.heap a (projCut s₁ tr s.g.V.heap (quietT s.g.V.heap F) m r) Fd r) :
    DelRunInv s.g.V.heap a
      (projCut s₁ tr s.g.V.heap (quietT s.g.V.heap F) (m + 1) (act.runAfter r))
      (Fd ++ act.freeOf?.toList) (act.runAfter r) :=
  hI.proj_step (hw.loop_at hm) hr hD.loopNodup fun _ _ _ _ ha hb hwk => hI.child_live hpre hD ha hb hwk

end Step

/-! ## The walk on the projections -/

section Along

variable {a : Nat} {c p : Nat → Nat} {s s₁ : RunState} {tr : List RunStep} {sp : List DelEdge}

/-- **The projected run invariant at every cut before the exit** (not
trusted): at cut `m`, for the start's run after the spine so far, having
freed the spine's frees so far. -/
theorem DelWalk.proj_at {d : Bool} (hs : OwnDelStart A tid a c p s s₁)
    (hw : DelWalk A Ψ Q P tid hf d 0 s₁ tr sp)
    (hpre : DropPreGlobal A s.g.held (single a) s.g.L s.g.D a s.g.V s.g.rd)
    {F : List Nat} {HA : LeanHeap} (hD : Deletion s.g.V.heap a F HA)
    (hq : QuietCount s₁ tr sp (quietT s.g.V.heap F)) :
    ∀ m, m ≤ sp.length → (∀ e ∈ sp.take m, e.isFinish = false) →
      DelRunInv s.g.V.heap a
        (projCut s₁ tr s.g.V.heap (quietT s.g.V.heap F) m
          (runOf ⟨some (a, 0), [], none⟩ (sp.take m)))
        ((spineActs (sp.take m)).filterMap DelAct.freeOf?)
        (runOf ⟨some (a, 0), [], none⟩ (sp.take m)) := by
  intro m
  induction m with
  | zero =>
    intro _ _
    have haT : quietT s.g.V.heap F a = true := by simp [quietT, hD.root_mem]
    simpa [runOf, spineActs] using DelRunInv.proj₀ (tr := tr) hs haT
  | succ m ih =>
    intro hlen hfin
    obtain ⟨e, he⟩ : ∃ e, sp[m]? = some e := ⟨sp[m], List.getElem?_eq_getElem (by omega)⟩
    have htk := take_succ_of_getElem? he
    have hfin' : ∀ e' ∈ sp.take m, e'.isFinish = false := fun e' h' =>
      hfin e' (by rw [htk]; exact List.mem_append_left _ h')
    have hI := ih (by omega) hfin'
    rw [htk, runOf_snoc, spineActs_snoc, List.filterMap_append]
    cases e with
    | loop j act =>
      have hj := hw.loop_cursor he
      have hr := hw.run_at hs.runInv.run m hfin'
      rw [← hj] at hr
      show DelRunInv _ _ (projCut s₁ tr _ _ (m + 1) (act.runAfter _))
        (_ ++ [act].filterMap DelAct.freeOf?) (act.runAfter _)
      rw [filterMap_singleton']
      exact hI.proj_loop hw hpre hD he hr
    | env e' i₁ =>
      show DelRunInv _ _ (projCut s₁ tr _ _ (m + 1) _) (_ ++ []) _
      rw [List.append_nil]
      exact hI.proj_env hq he
    | finish j =>
      have := hfin (.finish j) (by rw [htk]; simp)
      simp [DelEdge.isFinish] at this

/-- **A finished run, against the landing's deletion** (not trusted): the
landing frees what the run freed, and its deletion leaves the run's heap.
`OwnDelRunOnly.deletion`'s endgame, for any state carrying the run
invariant at the drained run. -/
theorem DelRunInv.deletion_of_done {H₀ : LeanHeap} {g : GState} {Fd F : List Nat} {H' : LeanHeap}
    (hI : DelRunInv H₀ a g Fd ⟨none, [], none⟩) (hD : Deletion H₀ a F H') :
    F = Fd ∧ Deletion H₀ a F g.V.heap := by
  obtain ⟨m, cnt, -, hsim⟩ := hI.sim
  obtain ⟨N, hN⟩ := hD.lifo
  have hFd : F = Fd := by
    have h1 : delLoop H₀ (N + m) (delCnt₀ H₀) a [] = some F := delLoop_mono m hN
    rw [hsim N] at h1
    simpa [delCont] using h1.symm
  subst hFd
  have haF : a ∈ F := hD.root_mem
  refine ⟨rfl, hD.nodup, hD.head, hD.lifo, hD.order, fun c hc => ((hI.freedIff c).mp hc).2,
    fun c o hc hcF => ?_, hI.noNew⟩
  cases hcB : g.V.heap c with
  | none => exact absurd ((hI.freedIff c).mpr ⟨by simp [hc], hcB⟩) hcF
  | some o' =>
    obtain ⟨o₀, ho₀, e⟩ := hI.body c o' hcB
    rw [hc] at ho₀; cases ho₀
    have hca : c ≠ a := fun e => hcF (e ▸ haF)
    have := hI.survivor c o o' hc hcB (by simp [DelRun.nodes])
    simp only [DelRun.dropped, hca, ite_false, Nat.add_zero] at this
    exact ⟨o'.1.rc, this, by rw [e]⟩

/-- A lifetime is over once its address is empty. -/
theorem liveAt_succ_none {x m : Nat} (h : (cutAt s tr (m + 1)).g.V.heap x = none) :
    liveAt s tr x (m + 1) = none := by
  simp only [liveAt]
  split <;> simp_all

/-- The blocks a loop label keeps: all but a freed object's. -/
theorem DelAct.viewAfter_blocks (act : DelAct) (V : AllocView) {x n : Nat}
    (hx : ∀ i t b, act = .free i t b → x ≠ b) :
    (x, n) ∈ (act.viewAfter V).blocks ↔ (x, n) ∈ V.blocks := by
  cases act with
  | free i t b => simp [DelAct.viewAfter, AllocView.freeObj, hx i t b rfl]
  | _ => simp [DelAct.viewAfter]

/-- **The blocks at an entry lifetime of `T` are kept along a quiet walk**
(not trusted): an own loop step changes the blocks only at the object it
frees, whose lifetime ends; the exit keeps the view; another thread's edge
keeps them by `QuietCount`. -/
theorem DelWalk.blocks_keep {d : Bool} {i : Nat} {T : Nat → Bool}
    (hw : DelWalk A Ψ Q P tid hf d i s₁ tr sp) (hq : QuietCount s₁ tr sp T) {x n : Nat}
    (hT : T x = true) :
    ∀ m, m ≤ sp.length → liveAt s₁ tr x m = some 0 →
      ((x, n) ∈ (cutAt s₁ tr m).g.V.blocks ↔ (x, n) ∈ s₁.g.V.blocks) := by
  intro m
  induction m with
  | zero => intro _ _; rw [cutAt_zero]
  | succ m ih =>
    intro hlen hl
    have hl₀ := liveAt_zero_pred hl
    rw [← ih (by omega) hl₀]
    obtain ⟨e, he⟩ : ∃ e, sp[m]? = some e := ⟨sp[m], List.getElem?_eq_getElem (by omega)⟩
    cases e with
    | loop j act =>
      have hl' := hw.loop_at he
      obtain ⟨_, -, -, hV, -⟩ := hl'.effect
      rw [hV]
      refine act.viewAfter_blocks _ fun _ _ b hb e => ?_
      subst hb; subst e
      have : (cutAt s₁ tr (m + 1)).g.V.heap x = none := by
        rw [hV]; simp [DelAct.viewAfter, AllocView.freeObj, LeanHeap.erase]
      rw [liveAt_succ_none this] at hl
      cases hl
    | env e' i₁ => exact (hq m e' i₁ he x hT hl₀).2.2 n
    | finish j => rw [(hw.finish_at he).view_eq]

end Along

/-! ## The quiet corollary for the counts -/

/-- An object some object of `S` refers to has a referrer in `S`. -/
theorem exists_of_edgesFrom_pos {H : LeanHeap} {x : Nat} :
    ∀ {S : List Nat}, 0 < edgesFrom H S x → ∃ b ∈ S, ∃ o, H b = some o ∧ x ∈ o.2.refs
  | [], h => by simp [edgesFrom_nil] at h
  | b :: S, h => by
    rw [edgesFrom_cons] at h
    cases hb : H b with
    | none =>
      simp only [hb, Option.map_none, Option.getD_none, Nat.zero_add] at h
      obtain ⟨c, hc, rest⟩ := exists_of_edgesFrom_pos h
      exact ⟨c, List.mem_cons_of_mem _ hc, rest⟩
    | some o =>
      by_cases hx : x ∈ o.2.refs
      · exact ⟨b, List.mem_cons_self, o, hb, hx⟩
      · have h0 : o.2.refs.count x = 0 := List.count_eq_zero.mpr hx
        simp only [hb, Option.map_some, Option.getD_some, h0, Nat.zero_add] at h
        obtain ⟨c, hc, rest⟩ := exists_of_edgesFrom_pos h
        exact ⟨c, List.mem_cons_of_mem _ hc, rest⟩

/-- **The support is on the entry heap** (not trusted): what the landing
frees, and every object one of them references, is an object of the
split start, by the drop's domain (`DropCountWords`). -/
theorem quietT_present {A : AddrProfile} {s : RunState} {a : Nat}
    (hpre : DropPreGlobal A s.g.held (single a) s.g.L s.g.D a s.g.V s.g.rd)
    {F : List Nat} {HA : LeanHeap} (hD : Deletion s.g.V.heap a F HA) {x : Nat}
    (hx : quietT s.g.V.heap F x = true) : ∃ o, s.g.V.heap x = some o := by
  by_cases hxF : x ∈ F
  · exact hD.mem_live hxF
  · have hpos : 0 < edgesFrom s.g.V.heap F x := by simpa [quietT, hxF] using hx
    obtain ⟨b, hbF, ob, hob, hxr⟩ := exists_of_edgesFrom_pos hpos
    obtain ⟨-, -, -, -, hcw, -⟩ := hpre
    obtain ⟨o, ho, -⟩ := hcw x (.inr ⟨b, ob, hD.dropExhausts hbF, hob, hxr⟩)
    exact ⟨o, ho⟩

/-- **What the quiet corollary concludes for the counts** (not trusted),
of a walk reaching its exit, against the landing's frees `F` and view
`VA`: the call frees `F` in its order; each freed object's entry lifetime
is over at the exit; each other object of `T` keeps its entry lifetime,
with `VA`'s heap entry and blocks; the spine's edge at `tr.length - 1` is
the exit, at the cursor before it, and erases the drained run there. That
it is the spine's last edge is the walk's (a `DelWalk` to its exit has
equal trace and spine lengths, `DelWalk.finish_pos`), not this
predicate's. -/
def QuietCountResult (s : RunState) (tr : List RunStep) (sp : List DelEdge) (T : Nat → Bool)
    (F : List Nat) (VA : AllocView) : Prop :=
  (spineActs sp).filterMap DelAct.freeOf? = F ∧
  (∀ x ∈ F, liveAt s tr x tr.length ≠ some 0) ∧
  (∀ x, T x = true → x ∉ F →
    liveAt s tr x tr.length = some 0 ∧ (RunStep.last s tr).g.V.heap x = VA.heap x ∧
    ∀ n, ((x, n) ∈ (RunStep.last s tr).g.V.blocks ↔ (x, n) ∈ VA.blocks)) ∧
  sp[tr.length - 1]? = some (.finish (cursorOf 0 (sp.take (tr.length - 1)))) ∧
  (cutAt s tr (tr.length - 1)).g.dels[cursorOf 0 (sp.take (tr.length - 1))]? =
    some ⟨none, [], none⟩ ∧
  (RunStep.last s tr).g.dels =
    (cutAt s tr (tr.length - 1)).g.dels.eraseIdx (cursorOf 0 (sp.take (tr.length - 1)))

section Quiet

variable {a : Nat} {c p : Nat → Nat} {s s₁ : RunState} {tr : List RunStep} {sp : List DelEdge}

/-- **The quiet corollary for the counts** (not trusted): a walk of the
call's split deletion that reaches its exit, against an atomic drop's
deletion at the split start (`DropPreGlobal`, the drop's domain there),
quiet on its support for the counts, has `QuietCountResult` against the
landing's view. -/
theorem DelWalk.quiet (hs : OwnDelStart A tid a c p s s₁)
    (hw : DelWalk A Ψ Q P tid hf true 0 s₁ tr sp)
    (hpre : DropPreGlobal A s.g.held (single a) s.g.L s.g.D a s.g.V s.g.rd)
    {F : List Nat} {HA : LeanHeap} (hD : Deletion s.g.V.heap a F HA)
    (hq : QuietCount s₁ tr sp (quietT s.g.V.heap F)) :
    QuietCountResult s₁ tr sp (quietT s.g.V.heap F) F
      { s.g.V with heap := HA, blocks := s.g.V.blocks.filter fun b => b.1 ∉ F } := by
  obtain ⟨k, hlen, htrlen, hk, hpref, hfin⟩ := hw.finish_pos
  have hI := hw.proj_at hs hpre hD hq k (by omega) hpref
  have hrun := hw.run_at hs.runInv.run k hpref
  obtain ⟨hfr0, hdl, hV, -⟩ := hfin.frameAt
  have hR := Option.some.inj (hrun.symm.trans hfr0)
  rw [hR] at hI
  obtain ⟨hF, hDk⟩ := hI.deletion_of_done hD
  have hHA : HA = projHeap s₁ tr s.g.V.heap (quietT s.g.V.heap F) k :=
    Deletion.heap_unique hD hDk
  have hlast : RunStep.last s₁ tr = cutAt s₁ tr (k + 1) := by rw [← htrlen, cutAt_length]
  have hk1 : tr.length - 1 = k := by omega
  have hheap : (cutAt s₁ tr (k + 1)).g.V.heap = (cutAt s₁ tr k).g.V.heap :=
    congrArg AllocView.heap hV
  have hlive_end : ∀ x, liveAt s₁ tr x (k + 1) = liveAt s₁ tr x k := fun x =>
    liveAt_succ_of_eq (congrFun hheap x)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hsp : sp = sp.take k ++ [.finish (cursorOf 0 (sp.take k))] := by
      rw [← take_succ_of_getElem? hk, List.take_of_length_le (show sp.length ≤ k + 1 by omega)]
    rw [hsp, spineActs_snoc]
    simp [DelEdge.label?, hF]
  · intro x hxF h
    rw [htrlen, hlive_end] at h
    have hxT : quietT s.g.V.heap F x = true := by simp [quietT, hxF]
    have hpx := projHeap_live (H₀ := s.g.V.heap) hxT h
    rw [← hHA, hD.freed x hxF] at hpx
    have := liveAt_present h
    rw [← hpx] at this
    simp at this
  · intro x hxT hxF
    obtain ⟨o, ho⟩ := quietT_present hpre hD hxT
    obtain ⟨rc', -, hx'⟩ := hD.survivors x o ho hxF
    have hP : (projHeap s₁ tr s.g.V.heap (quietT s.g.V.heap F) k x).isSome :=
      Option.isSome_iff_exists.mpr ⟨_, by rw [← hHA]; exact hx'⟩
    have h0 := projHeap_isSome hxT hP
    have hl1 : liveAt s₁ tr x (k + 1) = some 0 := by rw [hlive_end]; exact h0
    refine ⟨by rw [htrlen]; exact hl1, ?_, fun n => ?_⟩
    · rw [hlast, hheap, ← projHeap_live (H₀ := s.g.V.heap) hxT h0, ← hHA]
    · rw [hlast, hw.blocks_keep hq hxT (k + 1) (by omega) hl1, hs.view_eq]
      simp [hxF]
  · rw [hk1]; exact hk
  · rw [hk1]; exact hfr0
  · rw [hk1, hlast]; exact hdl

end Quiet

/-! ## The ledger on the projections -/

section Ledger

variable {a : Nat} {s s₁ : RunState} {tr : List RunStep}

/-- A skipped object of a deletion is referenced from what it frees. -/
theorem edgesFrom_pos_of_deletionSkipped {H : LeanHeap} {F : List Nat} {c : Nat}
    (h : 0 < deletionSkipped H F c) : 0 < edgesFrom H F c := by
  unfold deletionSkipped at h
  cases h₀ : H c with
  | none => simp [h₀] at h
  | some o₀ =>
    simp only [h₀, Option.map_some, Option.getD_some] at h
    split at h
    · exact h
    · exact absurd h (Nat.lt_irrefl 0)

theorem DelAct.freed?_eq_freeOf? (act : DelAct) : act.freed? = act.freeOf? := by
  cases act <;> rfl

/-- **The ledger invariant reads only the ledger and the nodes' heap**
(not trusted). -/
theorem DelLedgerInv.congr {L₀ : List InFlight} {H₀ : LeanHeap} {g g' : GState} {Fd : List Nat}
    {r : DelRun} (hJ : DelLedgerInv L₀ H₀ g Fd r) (hL : g'.L.Perm g.L)
    (hH : g'.V.heap = g.V.heap) : DelLedgerInv L₀ H₀ g' Fd r := by
  obtain ⟨⟨K, St, hp, hK, hKc, hSt⟩, hc, ht⟩ := hJ
  exact ⟨⟨K, St, hL.trans hp, hK, hKc, hSt⟩, hc, fun c hc o h => ht c hc o (by rw [← hH]; exact h)⟩

/-- **A loop step's ledger effect on the projections** (not trusted): the
label's `DelAct.LedgerEffect` between the projected cuts, from its
`DelStepAt` arm, where the active slot's child holds its entry lifetime of
`T`. By label: a slot label appends its rows to the ledger's rows about
`T`, each about `T`; `free` filters them by source; `check` and `pop` keep
them. -/
theorem DelRunInv.proj_effect {H₀ : LeanHeap} {T : Nat → Bool} {m j : Nat} {act : DelAct}
    {Fd : List Nat} {r : DelRun}
    (hI : DelRunInv H₀ a (projCut s₁ tr H₀ T m r) Fd r)
    (hl : OwnDelLoop A tid j act (cutAt s₁ tr m) (cutAt s₁ tr (m + 1)))
    (hr : (cutAt s₁ tr m).g.dels[j]? = some r)
    (hlive : ∀ b k ob w, r.active = some (b, k) → (cutAt s₁ tr m).g.V.heap b = some ob →
      (delRefs ob.2)[k]? = some w → T w = true ∧ liveAt s₁ tr w m = some 0) :
    act.LedgerEffect (projCut s₁ tr H₀ T m r) (projCut s₁ tr H₀ T (m + 1) (act.runAfter r)) r
      (act.runAfter r) := by
  obtain ⟨hat, -, hloop, hstep, -⟩ := hl
  generalize (fun _ : Nat => (0 : Nat)) = c₀ at hstep
  have hnode : ∀ b k o, r.active = some (b, k) → (cutAt s₁ tr m).g.V.heap b = some o →
      projHeap s₁ tr H₀ T m b = some o ∧ T b = true := fun b k o ha hb => by
    obtain ⟨hT, h0⟩ := hI.node_live (by rw [DelRun.nodes_of_active ha]; exact List.mem_cons_self)
    exact ⟨by rw [projHeap_live hT h0, hb], hT⟩
  have hchild : ∀ b k o w ow, r.active = some (b, k) → (cutAt s₁ tr m).g.V.heap b = some o →
      (delRefs o.2)[k]? = some w → (cutAt s₁ tr m).g.V.heap w = some ow →
      projHeap s₁ tr H₀ T m w = some ow := fun b k o w ow ha hb hw hwo => by
    obtain ⟨hT, h0⟩ := hlive b k o w ha hb hw
    rw [projHeap_live hT h0, hwo]
  have hstale : ∀ w, (∀ x, (cutAt s₁ tr m).g.L.count (.stale w x) = 0) →
      ∀ x, (projCut s₁ tr H₀ T m r).L.count (.stale w x) = 0 := fun w h x => by
    have := List.Sublist.count_le (InFlight.stale w x)
      (List.filter_sublist (p := InFlight.mentions T) (l := (cutAt s₁ tr m).g.L))
    rw [h x] at this
    exact Nat.le_zero.mp this
  have hsame : (cutAt s₁ tr (m + 1)).g.L = (cutAt s₁ tr m).g.L →
      (projCut s₁ tr H₀ T (m + 1) (act.runAfter r)).L = (projCut s₁ tr H₀ T m r).L := fun h => by
    rw [projCut_L, projCut_L, h]
  cases hstep with
  | start => simp [DelAct.isLoop] at hloop
  | finish => simp [DelAct.isLoop] at hloop
  | @plainLive _ _ i tid' b k w r' o ow hr' ha _ ho hw _ hwo _ hgt hup _ _ hLs _ _ =>
    simp only [DelAct.idx] at hat; subst hat
    have e := Option.some.inj (hr.symm.trans hr'); subst e
    obtain ⟨o', ho', hV, -, -⟩ := hup
    rw [hwo] at ho'; cases ho'
    obtain ⟨hT, h0⟩ := hlive b k o w ha ho hw
    exact ⟨o, ow, ha, (hnode b k o ha ho).1, hw, hchild b k o w ow ha ho hw hwo, hgt, rfl,
      projHeap_succ_setRc hT h0 (congrArg AllocView.heap hV),
      by rw [projCut_L, projCut_L, hLs, List.filter_append]; simp [InFlight.mentions, InFlight.target, hT]⟩
  | @finalST _ _ i tid' b k w r' o ow hr' ha _ ho hw _ hwo _ h1 _ _ hst _ _ _ hV _ _ _ _ hLs _ _ _ =>
    simp only [DelAct.idx] at hat; subst hat
    have e := Option.some.inj (hr.symm.trans hr'); subst e
    obtain ⟨hT, -⟩ := hlive b k o w ha ho hw
    exact ⟨o, ow, ha, (hnode b k o ha ho).1, hw, hchild b k o w ow ha ho hw hwo, h1,
      hstale w hst, rfl, projHeap_succ_keep (congrArg AllocView.heap hV),
      by rw [projCut_L, projCut_L, hLs, List.filter_append]; simp [InFlight.mentions, InFlight.target, hT]⟩
  | @skip _ _ i tid' b k w r' o ow rc hr' ha _ ho hw _ hwo _ _ hobs hrc hband hV _ _ _ hLs _ _ =>
    simp only [DelAct.idx] at hat; subst hat
    have e := Option.some.inj (hr.symm.trans hr'); subst e
    have er := hobs.eq hwo
    subst er
    obtain ⟨hT, -⟩ := hlive b k o w ha ho hw
    refine ⟨o, ow, ha, (hnode b k o ha ho).1, hw, hchild b k o w ow ha ho hw hwo, hrc, hband, rfl,
      projHeap_succ_keep (congrArg AllocView.heap hV), ?_⟩
    rw [projCut_L, projCut_L, hLs, List.filter_append, List.filter_append]
    split <;> simp [InFlight.mentions, InFlight.target, hT]
  | @check _ _ i tid' b k w r' o ow rc hr' _ _ _ _ _ _ _ _ _ _ _ _ _ hV _ _ hLs _ _ _ =>
    simp only [DelAct.idx] at hat; subst hat
    have e := Option.some.inj (hr.symm.trans hr'); subst e
    exact ⟨rfl, projHeap_succ_keep (congrArg AllocView.heap hV), hsame hLs⟩
  | @commit _ _ i tid' b k w r' o ow hr' ha hrel ho hw hwo _ hhi _ _ hup _ _ hLs _ _ =>
    simp only [DelAct.idx] at hat; subst hat
    have e := Option.some.inj (hr.symm.trans hr'); subst e
    obtain ⟨o', ho', hV, -, -⟩ := hup
    rw [hwo] at ho'; cases ho'
    obtain ⟨hT, h0⟩ := hlive b k o w ha ho hw
    exact ⟨o, ow, ha, hrel, (hnode b k o ha ho).1, hw, hchild b k o w ow ha ho hw hwo, hhi, rfl,
      projHeap_succ_setRc hT h0 (congrArg AllocView.heap hV),
      by rw [projCut_L, projCut_L, hLs, List.filter_append]; simp [InFlight.mentions, InFlight.target, hT]⟩
  | @finalMT _ _ i tid' b k w r' o ow hr' ha _ ho hw _ hwo _ h1 _ _ hst _ _ _ hV _ _ _ _ hLs _ _ _ =>
    simp only [DelAct.idx] at hat; subst hat
    have e := Option.some.inj (hr.symm.trans hr'); subst e
    obtain ⟨hT, -⟩ := hlive b k o w ha ho hw
    exact ⟨o, ow, ha, (hnode b k o ha ho).1, hw, hchild b k o w ow ha ho hw hwo, h1,
      hstale w hst, rfl, projHeap_succ_keep (congrArg AllocView.heap hV),
      by rw [projCut_L, projCut_L, hLs, List.filter_append]; simp [InFlight.mentions, InFlight.target, hT]⟩
  | @free _ _ i tid' b k r' o hr' ha _ ho hk _ _ _ hfree _ _ hLs _ _ =>
    simp only [DelAct.idx] at hat; subst hat
    have e := Option.some.inj (hr.symm.trans hr'); subst e
    obtain ⟨o₁, n, -, -, hV, -⟩ := hfree
    obtain ⟨hbP, hbT⟩ := hnode b k o ha ho
    refine ⟨k, o, ha, hbP, hk, rfl, projHeap_succ_erase hbT (congrArg AllocView.heap hV), ?_⟩
    rw [projCut_L, projCut_L, hLs, List.filter_filter, List.filter_filter]
    congr 1
    funext x
    exact Bool.and_comm _ _
  | @pop _ _ i tid' t r' rest hr' ha _ ht _ hV _ _ hLs _ _ _ _ =>
    simp only [DelAct.idx] at hat; subst hat
    have e := Option.some.inj (hr.symm.trans hr'); subst e
    exact ⟨rest, ha, ht, by simp [DelAct.runAfter, ht], projHeap_succ_keep (congrArg AllocView.heap hV),
      hsame hLs⟩

/-- **The projected cut `0` carries the start's ledger invariant** (not
trusted), against the start's ledger rows about `T`. -/
theorem DelLedgerInv.proj₀ {c p : Nat → Nat} (hs : OwnDelStart A tid a c p s s₁) {T : Nat → Bool}
    (haT : T a = true) :
    DelLedgerInv (s.g.L.filter (InFlight.mentions T)) s.g.V.heap
      (projCut s₁ tr s.g.V.heap T 0 ⟨some (a, 0), [], none⟩) [] ⟨some (a, 0), [], none⟩ := by
  have hJ := hs.ledgerInv
  have hL : s₁.g.L = s.g.L := hs.frameAt.2.2.2.2.2.1
  obtain ⟨o, ho⟩ : ∃ o, s.g.V.heap a = some o := by
    have := (hs.runInv.queuedLive a (by simp [DelRun.nodes])).1
    rw [hs.view_eq] at this
    exact Option.isSome_iff_exists.mp this
  refine ⟨⟨[], [], by rw [projCut_L, cutAt_zero, hL]; simp, by simp, fun c => ?_, by simp⟩,
    fun x hx b hb => hJ.clean x (List.mem_filter.mp hx).1 b hb, fun c hc o' hc' => ?_⟩
  · simp only [List.count_nil]
    split
    · simp [DelRun.seen, edgesFrom_nil, ho]
    · rfl
  · have hT : T c = true := by simp [DelRun.nodes] at hc; rw [hc]; exact haT
    have hc'' : projHeap s₁ tr s.g.V.heap T 0 c = some o' := hc'
    have h0 := projHeap_isSome hT (Option.isSome_iff_exists.mpr ⟨o', hc''⟩)
    rw [projHeap_live hT h0, cutAt_zero] at hc''
    exact hJ.tracked c hc o' hc''

end Ledger

section LedgerWalk

variable {a : Nat} {c p : Nat → Nat} {s s₁ : RunState} {tr : List RunStep} {sp : List DelEdge}

/-- **The projected ledger invariant at every cut before the exit** (not
trusted), against the start's ledger rows about the support, along a walk
quiet on it for the counts and the ledger. -/
theorem DelWalk.ledger_at {d : Bool} (hs : OwnDelStart A tid a c p s s₁)
    (hw : DelWalk A Ψ Q P tid hf d 0 s₁ tr sp)
    (hpre : DropPreGlobal A s.g.held (single a) s.g.L s.g.D a s.g.V s.g.rd)
    {F : List Nat} {HA : LeanHeap} (hD : Deletion s.g.V.heap a F HA)
    (hq : QuietCount s₁ tr sp (quietT s.g.V.heap F))
    (hl : QuietLedger s₁ tr sp (quietT s.g.V.heap F)) :
    ∀ m, m ≤ sp.length → (∀ e ∈ sp.take m, e.isFinish = false) →
      DelLedgerInv (s.g.L.filter (InFlight.mentions (quietT s.g.V.heap F))) s.g.V.heap
        (projCut s₁ tr s.g.V.heap (quietT s.g.V.heap F) m
          (runOf ⟨some (a, 0), [], none⟩ (sp.take m)))
        ((spineActs (sp.take m)).filterMap DelAct.freeOf?)
        (runOf ⟨some (a, 0), [], none⟩ (sp.take m)) := by
  intro m
  induction m with
  | zero =>
    intro _ _
    have haT : quietT s.g.V.heap F a = true := by simp [quietT, hD.root_mem]
    simpa [runOf, spineActs] using DelLedgerInv.proj₀ (tr := tr) hs haT
  | succ m ih =>
    intro hlen hfin
    obtain ⟨e, he⟩ : ∃ e, sp[m]? = some e := ⟨sp[m], List.getElem?_eq_getElem (by omega)⟩
    have htk := take_succ_of_getElem? he
    have hfin' : ∀ e' ∈ sp.take m, e'.isFinish = false := fun e' h' =>
      hfin e' (by rw [htk]; exact List.mem_append_left _ h')
    have hJ := ih (by omega) hfin'
    have hI := hw.proj_at hs hpre hD hq m (by omega) hfin'
    rw [htk, runOf_snoc, spineActs_snoc, List.filterMap_append]
    cases e with
    | loop j act =>
      have hj := hw.loop_cursor he
      have hr := hw.run_at hs.runInv.run m hfin'
      rw [← hj] at hr
      show DelLedgerInv _ _ (projCut s₁ tr _ _ (m + 1) (act.runAfter _))
        (_ ++ [act].filterMap DelAct.freeOf?) (act.runAfter _)
      rw [filterMap_singleton', ← DelAct.freed?_eq_freeOf?]
      exact DelLedgerInv.step hI (hI.proj_effect (hw.loop_at he) hr
        fun _ _ _ _ ha hb hwk => hI.child_live hpre hD ha hb hwk) hJ
    | env e' i₁ =>
      show DelLedgerInv _ _ (projCut s₁ tr _ _ (m + 1) _) (_ ++ []) _
      rw [List.append_nil]
      exact hJ.congr (by rw [projCut_L, projCut_L]; exact hl m e' i₁ he)
        (projHeap_succ_of_live fun x hT h0 => (hq m e' i₁ he x hT h0).1)
    | finish j =>
      have := hfin (.finish j) (by rw [htk]; simp)
      simp [DelEdge.isFinish] at this

/-- **The quiet corollary for the ledger** (not trusted): a walk of the
call's split deletion that reaches its exit, against an atomic drop's
deletion at the split start, the drop in its domain there
(`DropPreGlobal`), and the skips its landing records (`DropSkips`),
quiet on the support for the counts and the ledger: the ledger's rows about
the support at the exit are, up to order, the start's rows about the
support followed by the skipped drops `DropSkips` gives the landing (all
about the support). Address based. -/
theorem DelWalk.quiet_ledger (hs : OwnDelStart A tid a c p s s₁)
    (hw : DelWalk A Ψ Q P tid hf true 0 s₁ tr sp)
    (hpre : DropPreGlobal A s.g.held (single a) s.g.L s.g.D a s.g.V s.g.rd)
    {F : List Nat} {HA : LeanHeap} {L₂ : List InFlight} (hD : Deletion s.g.V.heap a F HA)
    (hS : DropSkips s.g.V.heap HA a L₂)
    (hq : QuietCount s₁ tr sp (quietT s.g.V.heap F))
    (hl : QuietLedger s₁ tr sp (quietT s.g.V.heap F)) :
    ((RunStep.last s₁ tr).g.L.filter (InFlight.mentions (quietT s.g.V.heap F))).Perm
      ((s.g.L ++ L₂).filter (InFlight.mentions (quietT s.g.V.heap F))) := by
  obtain ⟨k, hlen, htrlen, -, hpref, hfin⟩ := hw.finish_pos
  have hI := hw.proj_at hs hpre hD hq k (by omega) hpref
  have hJ := hw.ledger_at hs hpre hD hq hl k (by omega) hpref
  have hrun := hw.run_at hs.runInv.run k hpref
  obtain ⟨hfr0, -, -, -, -, hLk, -⟩ := hfin.frameAt
  have hR := Option.some.inj (hrun.symm.trans hfr0)
  rw [hR] at hI hJ
  obtain ⟨hF, -⟩ := hI.deletion_of_done hD
  rw [← hF] at hI hJ
  obtain ⟨K, St, hp, hK, hKc, hSt⟩ := hJ.perm
  have hSt0 : St = [] := List.eq_nil_iff_forall_not_mem.mpr fun x hx => by
    obtain ⟨_, _, _, ha, -⟩ := hSt x hx; cases ha
  subst hSt0
  have hKc' : ∀ c, K.count (.skippedDrop c) = deletionSkipped s.g.V.heap F c := by
    intro c
    rw [hKc c]
    simp only [DelRun.seen, Nat.add_zero, deletionSkipped]
    by_cases hsk : DelSkipAt s.g.V.heap c
    · obtain ⟨o₀, h₀, hraw, hu⟩ := hsk
      have hcF : c ∉ F := fun hc => by
        have := hI.exhausted c o₀ h₀ (.inl hc)
        rw [decN_untracked (not_rcTracked_iff.mp hu)] at this; cases this
      have hlog : (rcKind o₀.1.rc).logical = none := by
        unfold RcTracked at hu; simpa using hu
      simp [h₀, hcF, hraw, hlog, show DelSkipAt s.g.V.heap c from ⟨o₀, h₀, hraw, hu⟩]
    · simp only [hsk, ↓reduceIte]
      cases h₀ : s.g.V.heap c with
      | none => rfl
      | some o₀ =>
        simp only [Option.map_some, Option.getD_some]
        split
        · next hc => exact absurd ⟨o₀, h₀, hc.2.1, by unfold RcTracked; simp [hc.2.2]⟩ hsk
        · rfl
  have hKL : K.Perm L₂ := DropSkips.perm (.inr ⟨F, hD, hK, hKc'⟩) hS
  have hKf : K.filter (InFlight.mentions (quietT s.g.V.heap F)) = K :=
    List.filter_eq_self.mpr fun x hx => by
      obtain ⟨c, rfl⟩ := hK x hx
      have hpos : 0 < K.count (.skippedDrop c) := List.count_pos_iff.mpr hx
      rw [hKc'] at hpos
      have hE := edgesFrom_pos_of_deletionSkipped hpos
      simp [InFlight.mentions, InFlight.target, InFlight.src, quietT, hE]
  have hKM : K.Perm (L₂.filter (InFlight.mentions (quietT s.g.V.heap F))) := by
    have := hKL.filter (InFlight.mentions (quietT s.g.V.heap F))
    rwa [hKf] at this
  have hlast : RunStep.last s₁ tr = cutAt s₁ tr (k + 1) := by rw [← htrlen, cutAt_length]
  rw [projCut_L, List.append_nil] at hp
  rw [hlast, hLk, List.filter_append]
  exact hp.trans (hKM.append_left _)

end LedgerWalk

/-! ## The sequenced window -/

section Window

variable {a : Nat} {c p : Nat → Nat} {s s₁ : RunState}

/-- **The quiet corollary on a window** (not trusted): `SeqRD.window_acct`'s
window from an open release, with its walk; with the atomic drop in its
domain at the open release (`DropPreGlobal`, a premise), against every
`.ok` outcome of it (one exists, `DropPreGlobal.exists_decRefCold`), its
deletion and view, and, where the
walk reaches its exit and is quiet on that deletion's support for the
counts, `QuietCountResult` against that view. -/
theorem SeqRD.window_quiet {W : List Nat} {rcT : Int} {temp : Bool} {tr : List RunStep}
    {φₑ : PhaseRD}
    (h₀ : SeqRD A Ψ Q₀ Q P tid hf W (.base (.rel a rcT temp)) s [⟨true, c, p, s₁⟩] (.del a 0))
    (h₁ : SeqRD A Ψ Q₀ Q P tid hf (GRunS.endW W s [⟨true, c, p, s₁⟩]) (.del a 0) s₁ tr φₑ)
    (hQ₀ : ∀ a, Q₀ a → Q a) (hM : ∀ a, Q a → ¬ Q₀ a → 0 < hf a) (Ex : List RunStep → List Nat)
    (hbase : ∀ pre post c' p' u₁ ψ ψ₁,
      (⟨true, c, p, s₁⟩ :: tr : List RunStep) = pre ++ ⟨true, c', p', u₁⟩ :: post →
      OwnE_R A Ψ Q₀ Q tid hf (GRunS.endW W s pre) ψ c' p' (RunStep.last s pre) u₁ ψ₁ →
      OwnLayOb A hf (Ex pre) (Ex (pre ++ [⟨true, c', p', u₁⟩])) (RunStep.last s pre) u₁)
    (hdel : ∀ pre post c' p' u₁,
      (⟨true, c, p, s₁⟩ :: tr : List RunStep) = pre ++ ⟨true, c', p', u₁⟩ :: post →
      OwnDelEdge A tid c' p' (RunStep.last s pre) u₁ → Ex (pre ++ [⟨true, c', p', u₁⟩]) = Ex pre)
    (henv : ∀ pre post c' p' u₁,
      (⟨true, c, p, s₁⟩ :: tr : List RunStep) = pre ++ ⟨false, c', p', u₁⟩ :: post →
      Ex (pre ++ [⟨false, c', p', u₁⟩]) = Ex pre)
    (hcut : PhaseCut A Q P tid hf (Ex []) W (.base (.rel a rcT temp)) s)
    (hpre : DropPreGlobal A s.g.held (single a) s.g.L s.g.D a s.g.V s.g.rd) :
    OwnDelStart A tid a c p s s₁ ∧
      ∃ (d : Bool) (tr₁ tr₂ : List RunStep) (sp : List DelEdge),
        tr = tr₁ ++ tr₂ ∧
        DelWalk A Ψ Q P tid hf d 0 s₁ tr₁ sp ∧
        ((d = false ∧ tr₂ = []) ∨
          (d = true ∧
            SeqRD A Ψ Q₀ Q P tid hf
              (GRunS.endW W s (⟨true, c, p, s₁⟩ :: tr₁)) (.base .idle)
              (RunStep.last s₁ tr₁) tr₂ φₑ)) ∧
        (∀ (VA : AllocView) (rdA : ByteReader),
          DecRefCold a s.g.V s.g.rd (.ok (VA, rdA)) →
          ∃ (F : List Nat) (HA : LeanHeap),
            Deletion s.g.V.heap a F HA ∧
            VA = { s.g.V with heap := HA, blocks := s.g.V.blocks.filter fun b => b.1 ∉ F } ∧
            (d = true → QuietCount s₁ tr₁ sp (quietT s.g.V.heap F) →
              QuietCountResult s₁ tr₁ sp (quietT s.g.V.heap F) F VA)) := by
  obtain ⟨hst, -, d, tr₁, tr₂, sp, htr, hw, hend, -⟩ :=
    SeqRD.window_acct h₀ h₁ hQ₀ hM Ex hbase hdel henv hcut
  refine ⟨hst, d, tr₁, tr₂, sp, htr, hw, hend, fun VA rdA hcold => ?_⟩
  obtain ⟨o, ho, hrc⟩ : ∃ o : Obj, s.g.V.heap a = some o ∧ o.1.rc = -1 := by
    cases hst with
    | start _ obj rc => exact ⟨_, obj, rc⟩
  obtain ⟨o', ho', hm⟩ := hcold
  rw [ho] at ho'; cases ho'
  have h1 : decRefCold o.1.rc = none := by rw [hrc]; decide
  rw [h1] at hm
  obtain ⟨F, HA, hD, hVA, -⟩ := hm
  refine ⟨F, HA, hD, hVA, fun hd hq => ?_⟩
  subst hd
  subst hVA
  exact hw.quiet hst hpre hD hq

end Window

/-! ## The own-only runs as walks -/

section OwnOnly

theorem trace_mid {α : Type} (x y : α) (l : List α) :
    ((x :: l ++ [y]).drop 1).take ((x :: l ++ [y]).length - 2) = l := by
  simp only [List.cons_append, List.drop_succ_cons, List.drop_zero, List.length_cons,
    List.length_append, List.length_nil]
  exact List.take_left' (by omega)

theorem trace_tail {α β : Type} (x : α × β) (z : α) (w : β) (l : List (α × β)) :
    ((x :: l ++ [(z, w)]).drop 2).map Prod.snd = (l.map Prod.snd ++ [w]).drop 1 := by
  simp

theorem posts_cons {s₁ sB : RunState} {l ws : List RunState} (hh : l.head? = some s₁)
    (hposts : ws = l.drop 1 ++ [sB]) : s₁ :: ws = l ++ [sB] := by
  cases l with
  | nil => cases hh
  | cons y ys =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh hposts
    rfl

/-- An own-only loop's first state. -/
theorem OwnDelLoopRun.head_state {tid : Nat} {s sE : RunState} {tr : List (DelAct × RunState)}
    (h : OwnDelLoopRun A tid s tr sE) : (tr.map Prod.snd ++ [sE]).head? = some s := by
  cases h <;> rfl

/-- **An own-only loop and its exit as a walk** at cursor `0` with no
other threads' edges (not trusted); the walk's labels are the loop's, its
post-states the loop's states after the first and the exit's. -/
theorem OwnDelLoopRun.toWalk (Ψ : RetPolicy) (Q P : Nat → Prop) (hf : Nat → Nat) {tid : Nat}
    {s sE sB : RunState} {tr : List (DelAct × RunState)}
    (h : OwnDelLoopRun A tid s tr sE) (hfin : OwnDelFinish A tid 0 sE sB) :
    ∃ (trW : List RunStep) (sp : List DelEdge), DelWalk A Ψ Q P tid hf true 0 s trW sp ∧
      RunStep.last s trW = sB ∧ (∀ e ∈ sp, ∀ ed i₁, e ≠ .env ed i₁) ∧
      spineActs sp = tr.map Prod.fst ∧
      trW.map RunStep.post = (tr.map Prod.snd ++ [sE]).drop 1 ++ [sB] := by
  induction h with
  | nil =>
    exact ⟨[⟨true, fun _ => 0, fun _ => 0, sB⟩], [.finish 0], .finish hfin, rfl,
      by simp, by simp [spineActs, DelEdge.label?], by simp⟩
  | cons hl rest ih =>
    obtain ⟨trW, sp, hw, hlast, hne, hacts, hposts⟩ := ih hfin
    refine ⟨⟨true, fun _ => 0, fun _ => 0, _⟩ :: trW, .loop 0 _ :: sp, .loop hl hw,
      by simpa [RunStep.last] using hlast, ?_, ?_, posts_cons rest.head_state hposts⟩
    · intro e he ed i₁ hee
      rcases List.mem_cons.mp he with rfl | he
      · cases hee
      · exact hne e he ed i₁ hee
    · simp only [spineActs, List.filterMap_cons, DelEdge.label?, List.map_cons] at hacts ⊢
      rw [hacts]

/-- **An own-only run of the call's deletion as a walk** at cursor `0`
with no other threads' edges (not trusted), from the state after its
start: the walk's labels are the run's loop labels, and its post-states the
run's states after the start's, then the exit's. -/
theorem OwnDelRunOnly.toWalk (Ψ : RetPolicy) (Q P : Nat → Prop) (hf : Nat → Nat)
    {tid a : Nat} {s sB : RunState} {tr : List (DelAct × RunState)}
    (h : OwnDelRunOnly A tid a s tr sB) :
    ∃ (c p : Nat → Nat) (s₁ : RunState) (trW : List RunStep) (sp : List DelEdge),
      OwnDelStart A tid a c p s s₁ ∧ DelWalk A Ψ Q P tid hf true 0 s₁ trW sp ∧
      RunStep.last s₁ trW = sB ∧ (∀ e ∈ sp, ∀ ed i₁, e ≠ .env ed i₁) ∧
      spineActs sp = ((tr.drop 1).take (tr.length - 2)).map Prod.fst ∧
      trW.map RunStep.post = (tr.drop 2).map Prod.snd ++ [sB] := by
  cases h with
  | run hs hl hfin =>
    obtain ⟨trW, sp, hw, hlast, hne, hacts, hposts⟩ := hl.toWalk Ψ Q P hf hfin
    refine ⟨_, _, _, trW, sp, hs, hw, hlast, hne, ?_, ?_⟩
    · rw [hacts, trace_mid]
    · rw [hposts, trace_tail]

/-- Another thread's edges are quiet on any support where there are none. -/
theorem QuietCount.of_noenv {s : RunState} {tr : List RunStep} {sp : List DelEdge}
    {T : Nat → Bool} (h : ∀ e ∈ sp, ∀ ed i₁, e ≠ .env ed i₁) : QuietCount s tr sp T :=
  fun _ e i₁ hm => (h _ (List.mem_of_getElem? hm) e i₁ rfl).elim

theorem QuietLedger.of_noenv {s : RunState} {tr : List RunStep} {sp : List DelEdge}
    {T : Nat → Bool} (h : ∀ e ∈ sp, ∀ ed i₁, e ≠ .env ed i₁) : QuietLedger s tr sp T :=
  fun _ e i₁ hm => (h _ (List.mem_of_getElem? hm) e i₁ rfl).elim

/-- Two deletions from one heap at one root free the same objects in the
same order. -/
theorem Deletion.frees_eq {H H₁ H₂ : LeanHeap} {a : Nat} {F₁ F₂ : List Nat}
    (h₁ : Deletion H a F₁ H₁) (h₂ : Deletion H a F₂ H₂) : F₁ = F₂ := by
  obtain ⟨n₁, e₁⟩ := h₁.lifo
  obtain ⟨n₂, e₂⟩ := h₂.lifo
  have a1 := delLoop_mono n₂ e₁
  have a2 := delLoop_mono n₁ e₂
  rw [Nat.add_comm, a1] at a2
  exact Option.some.inj a2

/-- **A deletion's skips are about its support** (not trusted). -/
theorem DropSkips.mentions {H₀ HA : LeanHeap} {a : Nat} {F : List Nat} {L₂ : List InFlight}
    (hS : DropSkips H₀ HA a L₂) (hD : Deletion H₀ a F HA) :
    ∀ x ∈ L₂, InFlight.mentions (quietT H₀ F) x = true := by
  rcases hS with ⟨o, o', -, ho', -⟩ | ⟨F', hD', hk, hc⟩
  · rw [hD.freed a hD.root_mem] at ho'; cases ho'
  · have hF : F' = F := Deletion.frees_eq hD' hD
    subst hF
    intro x hx
    obtain ⟨c, rfl⟩ := hk x hx
    have hpos : 0 < L₂.count (.skippedDrop c) := List.count_pos_iff.mpr hx
    rw [hc] at hpos
    have hE := edgesFrom_pos_of_deletionSkipped hpos
    simp [InFlight.mentions, InFlight.target, InFlight.src, quietT, hE]

variable {a : Nat} {s s₁ : RunState} {tr : List RunStep}

/-- **An own loop step keeps the ledger's rows off the support** (not
trusted): each row it appends is about the active object's child, and each
row it removes has the freed object as its source, both in `T`. -/
theorem OwnDelLoop.compl_keep {H₀ : LeanHeap} {T : Nat → Bool} {m j : Nat} {act : DelAct}
    {Fd : List Nat} {r : DelRun}
    (hl : OwnDelLoop A tid j act (cutAt s₁ tr m) (cutAt s₁ tr (m + 1)))
    (hr : (cutAt s₁ tr m).g.dels[j]? = some r)
    (hI : DelRunInv H₀ a (projCut s₁ tr H₀ T m r) Fd r)
    (hlive : ∀ b k ob w, r.active = some (b, k) → (cutAt s₁ tr m).g.V.heap b = some ob →
      (delRefs ob.2)[k]? = some w → T w = true ∧ liveAt s₁ tr w m = some 0) :
    (cutAt s₁ tr (m + 1)).g.L.filter (fun x => !InFlight.mentions T x) =
      (cutAt s₁ tr m).g.L.filter (fun x => !InFlight.mentions T x) := by
  obtain ⟨r', hr', -, -, -, hL, -⟩ := hl.effect
  rw [hr] at hr'; cases hr'
  obtain ⟨hat, -, hloop, hstep, -⟩ := hl
  have hg := hstep.guard hloop (by rw [hat]; exact hr)
  have hwT : ∀ w, act.reads? = some w → T w = true := fun w hw => by
    obtain ⟨r'', b, k, o, h1, h2, h3, h4⟩ := hstep.reads_slot hw
    rw [hat, hr] at h1; cases h1
    exact (hlive b k o w h2 h3 h4).1
  rw [hL]
  cases act with
  | start => simp [DelAct.isLoop] at hloop
  | finish => simp [DelAct.isLoop] at hloop
  | plainLive i t b k w =>
    simp [DelAct.lAfter, List.filter_append, InFlight.mentions, InFlight.target, hwT w rfl]
  | finalST i t b k w =>
    simp [DelAct.lAfter, List.filter_append, InFlight.mentions, InFlight.target, hwT w rfl]
  | finalMT i t b k w =>
    simp [DelAct.lAfter, List.filter_append, InFlight.mentions, InFlight.target, hwT w rfl]
  | commit i t b k w =>
    simp [DelAct.lAfter, List.filter_append, InFlight.mentions, InFlight.target, hwT w rfl]
  | skip i t b k w rc =>
    have hT := hwT w rfl
    simp only [DelAct.lAfter]
    split <;> simp [List.filter_append, InFlight.mentions, InFlight.target, hT]
  | check => rfl
  | pop => rfl
  | free i t b =>
    obtain ⟨⟨k, ha⟩, -⟩ := hg
    have hbT := (hI.node_live (by rw [DelRun.nodes_of_active ha]; exact List.mem_cons_self)).1
    simp only [DelAct.lAfter]
    rw [List.filter_filter]
    congr 1
    funext x
    cases hx : x.src with
    | none => simp
    | some c =>
      by_cases e : c = b
      · subst e; simp [InFlight.mentions, hx, hbT]
      · simp [e]

end OwnOnly

section OwnOnlyWalk

variable {a : Nat} {c p : Nat → Nat} {s s₁ : RunState} {tr : List RunStep} {sp : List DelEdge}

/-- **A walk with no other threads' edges keeps the ledger's rows off the
support** (not trusted), at every cut before its exit. -/
theorem DelWalk.compl_at {d : Bool} (hs : OwnDelStart A tid a c p s s₁)
    (hw : DelWalk A Ψ Q P tid hf d 0 s₁ tr sp)
    (hpre : DropPreGlobal A s.g.held (single a) s.g.L s.g.D a s.g.V s.g.rd)
    {F : List Nat} {HA : LeanHeap} (hD : Deletion s.g.V.heap a F HA)
    (hne : ∀ e ∈ sp, ∀ ed i₁, e ≠ .env ed i₁) :
    ∀ m, m ≤ sp.length → (∀ e ∈ sp.take m, e.isFinish = false) →
      (cutAt s₁ tr m).g.L.filter (fun x => !InFlight.mentions (quietT s.g.V.heap F) x) =
        s.g.L.filter (fun x => !InFlight.mentions (quietT s.g.V.heap F) x) := by
  have hq : QuietCount s₁ tr sp (quietT s.g.V.heap F) := QuietCount.of_noenv hne
  intro m
  induction m with
  | zero => intro _ _; rw [cutAt_zero, hs.frameAt.2.2.2.2.2.1]
  | succ m ih =>
    intro hlen hfin
    obtain ⟨e, he⟩ : ∃ e, sp[m]? = some e := ⟨sp[m], List.getElem?_eq_getElem (by omega)⟩
    have htk := take_succ_of_getElem? he
    have hfin' : ∀ e' ∈ sp.take m, e'.isFinish = false := fun e' h' =>
      hfin e' (by rw [htk]; exact List.mem_append_left _ h')
    rw [← ih (by omega) hfin']
    have hI := hw.proj_at hs hpre hD hq m (by omega) hfin'
    cases e with
    | loop j act =>
      have hj := hw.loop_cursor he
      have hr := hw.run_at hs.runInv.run m hfin'
      rw [← hj] at hr
      exact (hw.loop_at he).compl_keep hr hI fun _ _ _ _ ha hb hwk =>
        hI.child_live hpre hD ha hb hwk
    | env e' i₁ => exact (hne _ (List.mem_of_getElem? he) e' i₁ rfl).elim
    | finish j =>
      have := hfin (.finish j) (by rw [htk]; simp)
      simp [DelEdge.isFinish] at this

end OwnOnlyWalk

/-- **`OwnDelRunOnly.eq_final`, through the quiet corollary** (not
trusted): the same statement, its ledger from `DelWalk.quiet_ledger` on the
run as a walk (`OwnDelRunOnly.toWalk`), where both quiet premises are
vacuous, the rows off the support kept (`DelWalk.compl_at`), and the rest
from `OwnDelRunOnly.frame_disc`. -/
theorem OwnDelRunOnly.eq_final_quiet {Q P : Nat → Prop} {hf : Nat → Nat} {W : List Nat}
    {c p : Nat → Nat} {tid a : Nat} {s sA sB : RunState} {tr : List (DelAct × RunState)}
    (h : OwnDelRunOnly A tid a s tr sB) (hA : OwnRel A tid hf W (.final a) c p s sA)
    (hd : DisciplineS Q P hf W s) : DelSameResult sA sB := by
  refine h.frame_disc hA hd ?_
  obtain ⟨F, H', L₂, hD, hH, hS, hL, hpre⟩ : ∃ F H' L₂, Deletion s.g.V.heap a F H' ∧
      sA.g.V.heap = H' ∧ DropSkips s.g.V.heap sA.g.V.heap a L₂ ∧ sA.g.L = s.g.L ++ L₂ ∧
      DropPreGlobal A s.g.held (single a) s.g.L s.g.D a s.g.V s.g.rd := by
    cases hA with
    | @final _ _ _ o L₂ _ obj rc pre cold _ skips L =>
      obtain ⟨o', ho', hm⟩ := cold
      rw [obj] at ho'; cases ho'
      have h1 : decRefCold o.1.rc = none := by rw [rc]; decide
      rw [h1] at hm
      obtain ⟨F, H', hD, hV, -⟩ := hm
      exact ⟨F, H', L₂, hD, by rw [hV], skips, L, pre⟩
  rw [hH] at hS
  obtain ⟨_, _, s₁, trW, sp, hs, hw, hlast, hne, -, -⟩ := h.toWalk [] Q P hf
  have hM := hw.quiet_ledger hs hpre hD hS (QuietCount.of_noenv hne) (QuietLedger.of_noenv hne)
  obtain ⟨k, hlen, htrlen, -, hpref, hfin⟩ := hw.finish_pos
  have hC := hw.compl_at hs hpre hD hne k (by omega) hpref
  obtain ⟨-, -, -, -, -, hLk, -⟩ := hfin.frameAt
  have hlast' : RunStep.last s₁ trW = cutAt s₁ trW (k + 1) := by rw [← htrlen, cutAt_length]
  rw [hlast'] at hM
  rw [← hlast, hL, hlast']
  have hL₂ : L₂.filter (fun x => !InFlight.mentions (quietT s.g.V.heap F) x) = [] :=
    List.filter_eq_nil_iff.mpr fun x hx => by simp [hS.mentions hD x hx]
  have h2 : (cutAt s₁ trW (k + 1)).g.L.filter
        (fun x => !InFlight.mentions (quietT s.g.V.heap F) x) =
      (s.g.L ++ L₂).filter (fun x => !InFlight.mentions (quietT s.g.V.heap F) x) := by
    rw [hLk, hC, List.filter_append, hL₂, List.append_nil]
  exact (List.filter_append_perm _ _).symm.trans
    ((hM.append (List.Perm.of_eq h2)).trans (List.filter_append_perm _ _))

end LeanObjectModel
