/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.MarkSegFrame

/-!
# What a marking's worklist holds (milestone 5, MARK-TODO-COVERED)

A split marking's iteration (`MarkSplit.step`) asks that the object it
marks be one its record reserves (`y ∈ r.res`), a premise of the trusted
rule. This file shows the premise denies no marking iteration of the
runs `GRun.markTodoOwned` covers. Those are runs of the call's own steps
at `Q₀ ⊆ Q` (with `0 < hf` on `Q \ Q₀`) and the other threads' at `Pw`,
from a state of the discipline that has the invariant
`GState.MarkTodoOwned` (a state with no marking in progress has it,
`GState.markTodoOwned_of_nil`). Along such a run, what a marking in
progress holds on its worklist is reserved by it or shared
(`GState.MarkTodoCovered`). An iteration that marks pops an unshared
object (`MarkStep.mark`), so the object it marks is one the record
reserves (`GState.MarkTodoCovered.popped_res`). An iteration that skips
may pop a shared object outside the reservation, and marks nothing.

The ruled form is not kept by a step on its own. A shared object on a
worklist that no reserved object owns an edge to may be freed by another
thread's drop, after which it is neither reserved nor allocated
(`tests/LeanObjectModelTests/MarkTodo.lean`). The invariant kept is
`GState.MarkTodoOwned`, per record not failed (`GState.MarkTodoRec`):
- (B) every object outside the reservation that a reserved object has an
  owning edge to (`GState.OwnsEdge`) is shared;
- (T) every object word on the worklist is reserved, or the target of an
  owning edge from a reserved object.
The ruled form follows (`GState.MarkTodoOwned.covered`). The owning
edges from an object a marking in progress reserves are framed by every
other thread's step but a split marking's (`OtherStepP.reserved_kept`: a
failed record's cleanup changes no object a marking in progress
reserves), and by every own step but the call's walk (an idle call
changes an existing heap entry only where it reaches,
`OwnFacts.access`, which no marking reserves,
`DisciplineP.callAccessible_unmarked`). A split
marking's step keeps bodies, `stale` entries and the attributed pending
increments (`MarkSplit.ownsEdge_iff`). A reserved object has no
attributed pending increment (`PendingEdgesWF.edgeInc_reserved`). So
the edges (B) speaks of are kept, and their shared targets stay
allocated (`GlobalCount.owning_live`) and shared (`EnvStepP.shared_fwd`,
`OwnStepM.shared_fwd`). A start's record has (B) from its `MarkSet`'s
closure and (T) from its root; an iteration pushes the words of what it
marks, its references owned by it (no `stale` slot, by the step's
premise).

- `MarkSplit.markTodoOwned`, `OtherStepP.markTodoOwned`,
  `OwnStepM.markTodoOwned`: one step keeps it;
- `GRun.markTodoOwned`: a run of the call's own steps and the other
  threads' from a state of the discipline that has it keeps it, and
  gives the ruled form at its end.
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile} {Ψ : RetPolicy}

/-- **One record's worklist hangs from its reservation** (not trusted: a
proof device, MARK-TODO-COVERED):
- (B) the boundary: every object outside `r.res` that an object of
  `r.res` has an owning edge to (`GState.OwnsEdge`: a slot not `stale`,
  its increment not pending as `edgeInc`) is shared;
- (T) the worklist: every object word on `r.todo` is reserved by it, or
  has an owning edge from an object it reserves. -/
def GState.MarkTodoRec (g : GState) (r : Marking) : Prop :=
  (∀ m ∈ r.res, ∀ x, g.OwnsEdge m x → x ∉ r.res →
      ∃ o, g.V.heap x = some o ∧ isUnshared o.1.rc = false) ∧
    ∀ x ∈ r.todo, ¬ IsScalar x → x ∈ r.res ∨ ∃ m ∈ r.res, g.OwnsEdge m x

/-- **The markings' worklists hang from their reservations** (not
trusted: a proof device, MARK-TODO-COVERED): `GState.MarkTodoRec` of
every record not failed. -/
def GState.MarkTodoOwned (g : GState) : Prop :=
  ∀ r ∈ g.marks, r.failed = false → g.MarkTodoRec r

/-- **What a marking's worklist holds is reserved or shared** (not
trusted: MARK-TODO-COVERED's ruled form): every object word on the
worklist of a record not failed is reserved by it, or allocated and
shared. -/
def GState.MarkTodoCovered (g : GState) : Prop :=
  ∀ r ∈ g.marks, r.failed = false → ∀ x ∈ r.todo, ¬ IsScalar x →
    x ∈ r.res ∨ ∃ o, g.V.heap x = some o ∧ isUnshared o.1.rc = false

/-- The ruled form follows: an owning edge from the reservation is to a
reserved or a shared object. -/
theorem GState.MarkTodoOwned.covered {g : GState} (h : g.MarkTodoOwned) : g.MarkTodoCovered :=
  fun r hr hf x hx hs => by
    rcases (h r hr hf).2 x hx hs with h' | ⟨m, hm, he⟩
    · exact .inl h'
    · by_cases hxr : x ∈ r.res
      · exact .inl hxr
      · exact .inr ((h r hr hf).1 m hm x he hxr)

/-- **The object an iteration pops and marks is one its record
reserves**, at a state whose worklists are covered: it marks an unshared
object alone (`MarkStep.mark`), which is not shared. So `MarkSplit.step`'s
premise that what it marks is reserved excludes no step from such a
state. -/
theorem GState.MarkTodoCovered.popped_res {g : GState} (h : g.MarkTodoCovered) {r : Marking}
    (hr : r ∈ g.marks) (hf : r.failed = false) {x : Nat} {rest : List Nat}
    (he : r.todo = x :: rest) (hs : ¬ IsScalar x) {o : Obj} (ho : g.V.heap x = some o)
    (hu : isUnshared o.1.rc = true) : x ∈ r.res := by
  rcases h r hr hf x (by rw [he]; exact List.mem_cons_self) hs with h' | ⟨o', ho', hu'⟩
  · exact h'
  · rw [ho] at ho'; cases ho'; rw [hu] at hu'; cases hu'

/-- No marking, no worklist. -/
theorem GState.markTodoOwned_of_nil {g : GState} (h : g.marks = []) : g.MarkTodoOwned :=
  fun r hr => by rw [h] at hr; cases hr

/-- An owning edge's target is allocated. -/
theorem GState.OwnsEdge.live {g : GState} {y x : Nat} (h : g.OwnsEdge y x)
    (hG : GlobalCount g.V.heap g.held g.L g.D) : (g.V.heap x).isSome := by
  obtain ⟨o, ho, hlt⟩ := h
  exact (hG.owning_live ho (by omega)).1

/-- **A reserved object has no attributed pending increment**: an
`edgeInc` entry's object is reserved by no marking
(`PendingEdgesWF.edge_le`). -/
theorem PendingEdgesWF.edgeInc_reserved {hf : Nat → Nat} {s : RunState} (hp : PendingEdgesWF hf s)
    {m : Nat} (hm : s.g.Reserved m) (z : Nat) : s.g.L.count (.edgeInc m z) = 0 :=
  Nat.eq_zero_of_not_pos fun hpos => (hp.edge_le m z hpos).2.1 hm

/-- Owning edges from an object whose body, `stale` entries and
attributed pending increments are kept are kept. -/
theorem GState.ownsEdge_congr {g g' : GState} {m : Nat}
    (hb : ∀ o', g'.V.heap m = some o' → ∃ o, g.V.heap m = some o ∧ o'.2 = o.2)
    (hb' : ∀ o, g.V.heap m = some o → ∃ o', g'.V.heap m = some o' ∧ o'.2 = o.2)
    (hs : ∀ z, g'.L.count (.stale m z) = g.L.count (.stale m z))
    (he : ∀ z, g'.L.count (.edgeInc m z) = g.L.count (.edgeInc m z)) (x : Nat) :
    g'.OwnsEdge m x ↔ g.OwnsEdge m x := by
  constructor
  · rintro ⟨o', ho', hlt⟩
    obtain ⟨o, ho, e⟩ := hb o' ho'
    exact ⟨o, ho, by rw [hs, he, e] at hlt; exact hlt⟩
  · rintro ⟨o, ho, hlt⟩
    obtain ⟨o', ho', e⟩ := hb' o ho
    exact ⟨o', ho', by rw [hs, he, e]; exact hlt⟩

/-- `GState.ownsEdge_congr` for a heap entry kept. -/
theorem GState.ownsEdge_congr_heap {g g' : GState} {m : Nat} (hH : g'.V.heap m = g.V.heap m)
    (hs : ∀ z, g'.L.count (.stale m z) = g.L.count (.stale m z))
    (he : ∀ z, g'.L.count (.edgeInc m z) = g.L.count (.edgeInc m z)) (x : Nat) :
    g'.OwnsEdge m x ↔ g.OwnsEdge m x :=
  GState.ownsEdge_congr (fun o' ho' => ⟨o', by rw [← hH]; exact ho', rfl⟩)
    (fun o ho => ⟨o, by rw [hH]; exact ho, rfl⟩) hs he x

/-- **A record's invariant carries over a step** that keeps its
reservation, keeps or shrinks its worklist, keeps the owning edges from
what it reserves, and keeps a shared target of such an edge allocated
and shared. -/
theorem GState.MarkTodoRec.frame {g g' : GState} {r r' : Marking} (ht : g.MarkTodoRec r)
    (hres : r'.res = r.res) (htodo : ∀ x ∈ r'.todo, x ∈ r.todo)
    (hedge : ∀ m ∈ r.res, ∀ x, g'.OwnsEdge m x ↔ g.OwnsEdge m x)
    (hsh : ∀ m ∈ r.res, ∀ x o, g'.OwnsEdge m x → g.V.heap x = some o → isUnshared o.1.rc = false →
      ∃ o', g'.V.heap x = some o' ∧ isUnshared o'.1.rc = false) : g'.MarkTodoRec r' := by
  unfold GState.MarkTodoRec at ht ⊢
  rw [hres]
  refine ⟨fun m hm x he hx => ?_, fun x hx hs => ?_⟩
  · obtain ⟨o, ho, hu⟩ := ht.1 m hm x ((hedge m hm x).1 he) hx
    exact hsh m hm x o he ho hu
  · rcases ht.2 x (htodo x hx) hs with h | ⟨m, hm, he⟩
    · exact .inl h
    · exact .inr ⟨m, hm, (hedge m hm x).2 he⟩

/-- A shared target of an owning edge after a step, shared before it,
stays allocated (`GlobalCount.owning_live`) and, by a step that keeps a
surviving shared object shared, shared. -/
theorem GState.OwnsEdge.shared_fwd {g g' : GState} (hG : GlobalCount g'.V.heap g'.held g'.L g'.D)
    (hsh : ∀ x o o', g.V.heap x = some o → g'.V.heap x = some o' → isUnshared o.1.rc = false →
      isUnshared o'.1.rc = false)
    {m x : Nat} {o : Obj} (he : g'.OwnsEdge m x) (ho : g.V.heap x = some o)
    (hu : isUnshared o.1.rc = false) : ∃ o', g'.V.heap x = some o' ∧ isUnshared o'.1.rc = false := by
  obtain ⟨o', ho'⟩ := Option.isSome_iff_exists.mp (he.live hG)
  exact ⟨o', ho', hsh x o o' ho ho' hu⟩

/-- **A split marking's step keeps every owning edge**: it allocates and
frees nothing, keeps every body (`MarkSplit.body_eq`), the `stale`
entries (`MarkSplit.stale_eq`) and, adding resets alone to the ledger,
the attributed pending increments. -/
theorem MarkSplit.ownsEdge_iff {Q : Nat → Prop} {s s' : GState} (h : MarkSplit A Q s s') (m x : Nat) :
    s'.OwnsEdge m x ↔ s.OwnsEdge m x := by
  obtain ⟨N, hW⟩ := h.writes
  cases e : s.V.heap m with
  | some o =>
    have hm : (s.V.heap m).isSome := by rw [e]; rfl
    have hm' := h.isSome hm
    refine GState.ownsEdge_congr (fun o' ho' => ⟨o, e, h.body_eq e ho'⟩) (fun o₁ ho₁ => ?_)
      (h.stale_eq hm') (hW.ledger.1.edgeInc m) x
    obtain ⟨o', ho'⟩ := Option.isSome_iff_exists.mp hm'
    exact ⟨o', ho', h.body_eq ho₁ ho'⟩
  | none =>
    have e' : s'.V.heap m = none := by
      cases e₁ : s'.V.heap m with
      | none => rfl
      | some o' =>
        rw [hW.2.2.1.1] at e₁
        obtain ⟨o₀, h₀, -⟩ := LeanHeap.markRc_some e₁
        rw [e] at h₀; cases h₀
    exact ⟨fun ⟨_, ho, _⟩ => (by rw [e'] at ho; cases ho), fun ⟨_, ho, _⟩ => (by rw [e] at ho; cases ho)⟩

/-- **A split marking's step keeps the worklists hanging from the
reservations**, from a state of the count invariant whose reservations
have no attributed pending increment:
- a start's record has (B) from its `MarkSet`'s closure (an unshared
  target of an owning edge from what it reserves is reserved:
  `MarkSet.closed`, the target allocated, `GlobalCount.owning_live`) and
  (T) from its root (`MarkSet.root`);
- an iteration pushes the words of the object it marks, which its record
  reserves, with no `stale` slot (the step's premises): each object word
  pushed is a reference of it (`ObjBody.mem_refs_iff`), an owning edge;
- a failure's record has failed, a finish's goes;
- every other record keeps its reservation and worklist, and the edges
  from what it reserves (`MarkSplit.ownsEdge_iff`), whose shared targets
  stay as they are (`MarkSplit.shared_fwd`). -/
theorem MarkSplit.markTodoOwned {Q : Nat → Prop} {s s' : GState} (h : MarkSplit A Q s s')
    (hG : GlobalCount s.V.heap s.held s.L s.D)
    (hedge0 : ∀ x z, s.Reserved x → s.L.count (.edgeInc x z) = 0)
    (ht : s.MarkTodoOwned) : s'.MarkTodoOwned := by
  have hE : ∀ m x, s'.OwnsEdge m x ↔ s.OwnsEdge m x := h.ownsEdge_iff
  have hold : ∀ r ∈ s.marks, r.failed = false → s'.MarkTodoRec r := fun r hr hf =>
    (ht r hr hf).frame rfl (fun _ hx => hx) (fun m _ x => hE m x)
      (fun _ _ _ o _ ho hu => ⟨o, h.shared_fwd ho hu, hu⟩)
  cases h with
  | @start w o M _ _ hw hu _ hM _ _ hV _ _ hL _ _ _ _ hmk =>
    intro r hr hf
    rw [hmk] at hr
    rcases List.mem_append.mp hr with hr | hr
    · exact hold r hr hf
    · rw [List.mem_singleton] at hr; subst hr
      have he : ∀ m x, s'.OwnsEdge m x ↔ s.OwnsEdge m x := fun m x => by
        unfold GState.OwnsEdge; rw [hV, hL]
      unfold GState.MarkTodoRec
      refine ⟨fun m hm x hex hx => ?_, fun x hx _ => ?_⟩
      · rw [he] at hex
        obtain ⟨om, hom, hlt⟩ := hex
        obtain ⟨ox, hox⟩ := Option.isSome_iff_exists.mp (hG.owning_live (x := x) hom (by omega)).1
        refine ⟨ox, by rw [hV]; exact hox, ?_⟩
        cases hux : isUnshared ox.1.rc
        · rfl
        · exact absurd (hM.closed m hm om hom x (List.count_pos_iff.mp (by omega)) ox hox hux) hx
      · rw [List.mem_singleton] at hx; subst hx
        exact .inl (hM.root o hw hu)
  | @step i r t x rest S hi hfl he hst _ hy _ _ _ _ _ _ _ _ hmk =>
    intro q hq hqf
    rw [hmk] at hq
    rcases mem_set_cases hq with rfl | ⟨j, -, hj⟩
    · have hr := List.mem_of_getElem? hi
      have hR := hold r hr hfl
      unfold GState.MarkTodoRec at hR ⊢
      refine ⟨hR.1, fun z hz hzs => ?_⟩
      cases hst with
      | @skip x' rest' he' _ =>
        have hz' : z ∈ r.todo := by
          change z ∈ (r.walk s.V.heap).todo; rw [he']; exact List.mem_cons_of_mem _ hz
        exact hR.2 z hz' hzs
      | @mark x' rest' o he' _ ho _ =>
        obtain ⟨hxres, -, hob⟩ := hy x' (by rw [(MarkWalk.foldl_push _ _).2.1]; simp [Marking.walk])
        obtain ⟨-, hst0⟩ := hob o ho
        rw [(MarkWalk.foldl_push _ _).2.2] at hz
        rcases List.mem_append.mp hz with hz | hz
        · have hzr : z ∈ o.2.refs := ObjBody.mem_refs_iff.mpr ⟨List.mem_reverse.mp hz, hzs⟩
          have hpos := List.count_pos_iff.mpr hzr
          refine .inr ⟨x', hxres, (hE x' z).2 ⟨o, ho, ?_⟩⟩
          rw [hst0 z, hedge0 x' z ⟨r, hr, hxres⟩]; omega
        · have hz' : z ∈ r.todo := by
            change z ∈ (r.walk s.V.heap).todo; rw [he']; exact List.mem_cons_of_mem _ hz
          exact hR.2 z hz' hzs
    · exact hold q (List.mem_of_getElem? hj) hqf
  | fail hi _ _ _ _ _ _ _ _ _ _ _ _ _ _ hmk =>
    intro q hq hqf
    rw [hmk] at hq
    rcases mem_set_cases hq with rfl | ⟨j, -, hj⟩
    · simp at hqf
    · exact hold q (List.mem_of_getElem? hj) hqf
  | finish _ _ _ _ _ _ _ _ _ _ _ _ hmk =>
    intro q hq hqf
    rw [hmk] at hq
    exact hold q (List.mem_of_mem_eraseIdx hq) hqf

/-- **A failed record's cleanup keeps the records in progress' reservations
and worklists**: each record not failed after it has one not failed
before it with the same reservation and worklist (a `spendDel`'s release
misses them, `MarkCleanup.spendDel`'s premise; its unmarking may shrink
`done`). -/
theorem MarkCleanup.live_back {c : Nat → Nat} {s s' : GState} (h : MarkCleanup A c s s')
    {r' : Marking} (hr' : r' ∈ s'.marks) (hf : r'.failed = false) :
    ∃ r ∈ s.marks, r.failed = false ∧ r'.res = r.res ∧ r'.todo = r.todo := by
  have hset : ∀ {i : Nat} {x q : Marking}, q ∈ s.marks.set i x → x.failed = true →
      q.failed = false → q ∈ s.marks := fun hq hx hqf => by
    rcases mem_set_cases hq with rfl | ⟨j, -, hj⟩
    · rw [hx] at hqf; cases hqf
    · exact List.mem_of_getElem? hj
  cases h with
  | spendLive _ hfl _ _ _ hmk _ _ =>
    rw [hmk] at hr'; exact ⟨r', hset hr' hfl hf, hf, rfl, rfl⟩
  | spendDel _ hfl _ _ _ _ hnd hmk _ _ =>
    rw [hmk] at hr'
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr'
    have hq' := hset hq hfl hf
    refine ⟨q, hq', hf, List.filter_eq_self.mpr fun x hx => ?_, rfl⟩
    simpa using hnd q hq' hf x hx
  | release _ hfl _ _ hs' =>
    subst hs'; exact ⟨r', hset hr' hfl hf, hf, rfl, rfl⟩
  | erase _ _ _ _ _ hs' _ =>
    subst hs'; exact ⟨r', List.mem_of_mem_eraseIdx hr', hf, rfl, rfl⟩
  | spendCheck _ hfl _ _ _ _ _ _ _ _ _ _ hs' =>
    subst hs'; exact ⟨r', hset hr' hfl hf, hf, rfl, rfl⟩
  | spendCommit _ hfl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hmk =>
    rw [hmk] at hr'; exact ⟨r', hset hr' hfl hf, hf, rfl, rfl⟩
  | spendAbort _ hfl _ _ hs' =>
    subst hs'; exact ⟨r', hset hr' hfl hf, hf, rfl, rfl⟩

/-- **Another thread's step keeps the worklists hanging from the
reservations**, from a state of the discipline: a split marking's step
by `MarkSplit.markTodoOwned`; any other keeps each record in progress,
its reservation and worklist (`EnvStepP.marks_or`,
`MarkCleanup.live_back`), and what it reserves, heap entry and `stale`
entries (`OtherStepP.reserved_kept`), with no attributed pending
increment before or after (`PendingEdgesWF.edgeInc_reserved`). -/
theorem OtherStepP.markTodoOwned {Q Pw : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : OtherStepP A Ψ Q Pw hf c p s s') (hd : DisciplineP Q Pw hf s)
    (ht : s.g.MarkTodoOwned) : s'.g.MarkTodoOwned := by
  have hedge0 : ∀ x z, s.g.Reserved x → s.g.L.count (.edgeInc x z) = 0 :=
    fun x z hx => hd.pendingEdge.edgeInc_reserved hx z
  by_cases hs : MarkSplit A Q s.g s'.g
  · exact hs.markTodoOwned hd.inv.1 hedge0 ht
  have hd' := (h.discipline hd).2.1
  have hG' := hd'.inv.1
  have hE : ∀ r ∈ s.g.marks, r.failed = false → ∀ m ∈ r.res, s'.g.Reserved m →
      ∀ x, s'.g.OwnsEdge m x ↔ s.g.OwnsEdge m x := fun r hr hf m hm hm' x => by
    obtain ⟨hH, -, hst⟩ := h.reserved_kept ⟨r, hr, hm⟩ hs (.inr ⟨r, hr, hf, hm⟩)
    exact GState.ownsEdge_congr_heap hH hst
      (fun z => by rw [hd'.pendingEdge.edgeInc_reserved hm' z, hedge0 m z ⟨r, hr, hm⟩]) x
  have hsh : ∀ x o o', s.g.V.heap x = some o → s'.g.V.heap x = some o' →
      isUnshared o.1.rc = false → isUnshared o'.1.rc = false :=
    fun _ _ _ ho ho' hu => h.step.shared_fwd ho ho' hu
  intro r' hr' hf'
  obtain ⟨r, hr, hf, hres, htd⟩ : ∃ r ∈ s.g.marks, r.failed = false ∧ r'.res = r.res ∧
      r'.todo = r.todo := by
    rcases h.step.marks_or with ⟨D, hmk⟩ | ⟨hw, -⟩ | hc
    · rw [hmk] at hr'
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
      exact ⟨r, hr, hf', rfl, rfl⟩
    · exact absurd hw hs
    · exact hc.live_back hr' hf'
  exact (ht r hr hf).frame hres (fun x hx => by rw [← htd]; exact hx)
    (fun m hm x => hE r hr hf m hm ⟨r', hr', by rw [hres]; exact hm⟩ x)
    (fun _ _ _ _ he ho hu => he.shared_fwd hG' hsh ho hu)

/-- **The call's own step keeps the worklists hanging from the
reservations**, from a state of the discipline: its marking's step by
`MarkSplit.markTodoOwned`; any other is taken by an idle call, keeps the
markings (`OwnFacts.marks`), and changes only what the call reaches
(`OwnFacts.access`), which no marking reserves
(`DisciplineP.callAccessible_unmarked`), its ledger step keeping the
`stale` entries of what is allocated and the attributed pending
increments. -/
theorem OwnStepM.markTodoOwned {Pw Q₀ Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : OwnStepM A Ψ Q₀ Q hf c p s s') (hd : DisciplineP Q Pw hf s)
    (ht : s.g.MarkTodoOwned) : s'.g.MarkTodoOwned := by
  have hedge0 : ∀ x z, s.g.Reserved x → s.g.L.count (.edgeInc x z) = 0 :=
    fun x z hx => hd.pendingEdge.edgeInc_reserved hx z
  rcases h.facts_or hd.inv with hF | hw
  · have hkeep : ∀ m, s.g.Reserved m → s'.g.V.heap m = s.g.V.heap m := fun m hm => by
      rcases Classical.em (s'.g.V.heap m = s.g.V.heap m) with e | hne
      · exact e
      · exfalso
        rcases hF.access m (.inl hne) with h0 | ha
        · have := hd.reservedLive m hm; rw [h0] at this; cases this
        · exact (hd.callAccessible_unmarked hF.idle ha).2 hm
    intro r hr hf'
    rw [hF.marks] at hr
    refine (ht r hr hf').frame rfl (fun _ hx => hx) (fun m hm x => ?_)
      (fun _ _ _ _ he ho hu => he.shared_fwd hF.inv.1 (fun _ _ _ ho ho' hu => h.shared_fwd ho ho' hu) ho hu)
    have hres : s.g.Reserved m := ⟨r, hr, hm⟩
    have hH := hkeep m hres
    exact GState.ownsEdge_congr_heap hH
      ((hF.ledger fun _ => True).stale (by rw [hH]; exact hd.reservedLive m hres))
      ((hF.ledger fun _ => True).edgeInc m) x
  · exact hw.step.markTodoOwned hd.inv.1 hedge0 ht

/-- **A run keeps the worklists hanging from the reservations, and so
covered** (MARK-TODO-COVERED): along a run of the call's own steps at
`Q₀ ⊆ Q` (with `0 < hf` on `Q \ Q₀`) and the other threads' at the write
permission `Pw` from a state of the discipline that has it,
`GState.MarkTodoOwned` is kept, the discipline
with it (`OwnStepM.discipline_mut`, `OtherStepP.discipline`), and at
the run's end what a marking in progress holds on its worklist is
reserved by it or shared (`GState.MarkTodoCovered`). -/
theorem GRun.markTodoOwned {Pw Q₀ Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : GRun (OwnStepM A Ψ Q₀ Q hf) (OtherStepP A Ψ Q Pw hf) c p s s')
    (hQ₀ : ∀ a, Q₀ a → Q a) (hM : ∀ a, Q a → ¬ Q₀ a → 0 < hf a) (hd : DisciplineP Q Pw hf s)
    (ht : s.g.MarkTodoOwned) : s'.g.MarkTodoOwned ∧ s'.g.MarkTodoCovered := by
  induction h with
  | done => exact ⟨ht, ht.covered⟩
  | own hs _ ih => exact ih (hs.discipline_mut hQ₀ hM hd).2.1 (hs.markTodoOwned hd ht)
  | env hs _ ih => exact ih (hs.discipline hd).2.1 (hs.markTodoOwned hd ht)

end LeanObjectModel
