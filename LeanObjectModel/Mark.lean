/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.Headroom
public import LeanObjectModel.PointsTo

/-!
# The marking helpers (milestone 5)

`lean_mark_mt` and `lean_mark_persistent` (lean.h:831-832, exported from
`src/runtime/object.cpp` at v4.38.0-rc1, lines 589-720) walk the graph
reachable from their argument and rewrite counts: `lean_mark_mt` turns
each unshared count it reaches (single-threaded, or overflowed
single-threaded) into a multi-threaded one, `lean_mark_persistent` sets
each nonzero count it reaches to 0. They write nothing else the caller
can read (PLAN.md, *Runtime contracts*, the row of `lean_mark_mt` and
`lean_mark_persistent`).

- `MarkReach P H r`: the objects the traversal from `r` marks, when it
  marks the counts `P` accepts and walks on from each marked object to
  every reference (`isUnshared` for `lean_mark_mt`, `hasRc` for
  `lean_mark_persistent`). A count it does not mark stops the walk
  there: a multi-threaded or persistent object, for `lean_mark_mt`; a
  persistent one, for `lean_mark_persistent`. An object it has marked
  no longer passes `P`, so each is marked once.
- `MarkSet P H r M`: `M` lists exactly those objects.
- `MarkWrites M f`: the count of each object of `M` becomes `f` of it,
  and only those four bytes of each change.
- `MarkWalk`, `MarkStep`, `MarkRun`: the traversal's loop itself, with
  its worklist, a `buffer<object*>` (`buffer.h`) of 16 inline slots
  that, pushed when full, doubles with `new char[8 * 2cap]`
  (`MarkWalk.push`); the words pushed are `ObjBody.markPushList`, in the
  C order; the objects written are recorded in order (`MarkWalk.done`).
- `MarkResults` (`MarkMtResult`, `MarkPersistentResult`): how a marking
  ends, with the count `lean_mark_mt` writes (`markMtRc`, Lean's own
  `markMtRc`) or 0. A return (`MarkResult.ret`) writes exactly the
  `MarkSet`. Each growth request may fail (`new[]` throws
  `std::bad_alloc`, before the push): a failure at the `k`-th request
  (`MarkResult.failed`, `MarkFails`) leaves the counts the traversal has
  written through the object whose push made it, its `done`, and
  nothing else (a C++ caller that catches the exception sees that
  state; a retry stops at the already-marked root).
- `MarkMt` and `MarkPersistent`: the results' projection to `Outcome`
  under the *uncaught premise* (`MarkResult.uncaught`): nothing in the
  pinned runtime library (`src/runtime`) catches `std::bad_alloc`, so
  the process ends, an abort (the `lean` executable itself catches it,
  `src/util/shell.cpp:358`, and is outside the premise). That projection is the only place the premise is used. The walk
  is deterministic (`MarkStep.det`), so the projection aborts exactly
  when the walk run to its end makes a request (`MarkResults.abort_iff`,
  `markSpills_iff`): on a graph whose pushes never fill the inline slots
  no abort is allowed. The request is freed before the call returns, or
  by the unwinding, and its storage is the C++ allocator's, not
  caller-visible (`Runtime.lean`: the reader excludes the runtime's
  private memory).
- The traversal's end, proved: when every request succeeds it
  terminates on a consistent view, and every run of it to an empty
  worklist has written exactly a `MarkSet`, its heap the return's
  (`markRun_terminates`, `MarkRun.complete`, `markRun_end`,
  `MarkMt.ret_traversal`): the return clause is where the C loop ends.
  The fixtures check that the loop is the C one.
- `MarkPre`, `MarkMtPre`, `MarkPersistentPre`: their domains, for any
  graph size. External objects (whose `m_foreach` allocates a closure)
  are excluded; `Encodes` admits only completed tasks, on which
  `lean_task_get` returns the value without waiting. `lean_mark_mt`'s
  domain includes the *resets* (`markMtResets`): it writes
  `LEAN_RC_STICKY` over a single-threaded count of `-LEAN_RC_STICKY_DROP`
  (`0x60000000`) or more and over an overflowed single-threaded count
  (`markMtRc`, object.cpp:695-697), whatever its references. It keeps a
  count it does not reset rather than recomputing it, so `MarkMt.exact`
  asks that count to be exact and in band (`MarkMtInBand`, a fact's
  hypothesis, not a domain). The domains are supplemental to `AllocView.WF`, which
  every use of a contract assumes, as for the other runtime contracts
  (`Runtime.lean`): under it every reference of an object is to an
  object (`Encodes` is closed), so a null or dangling slot, which the C
  walk would push and read the header of, is excluded; every fact here
  takes it.

The facts: both keep the view consistent (`MarkMt.wf`,
`MarkPersistent.wf`) and every representation, so a value read before
is read after (`MarkMt.valueAt`, `MarkPersistent.valueAt`: only `m_rc`
bytes change, and no footprint holds one); `lean_mark_mt` keeps
`RCSoundMT` (`MarkMt.rcSoundMT`: a reset count is frozen, no logical
count), makes every count it marks in band a multi-threaded count of
exactly its references (`MarkMt.exact`), and keeps the global invariant
with its resets' corrections in the ledger (`GlobalInv.markMt`,
`markResetLedger`; without them `GlobalCount`, a whole-heap invariant,
breaks exactly when a reset object's references and corrections are not
the `0x70000000` `LEAN_RC_STICKY` reads as, `GlobalCount.markMt_iff`)
and the headroom bound given the bound after each write
(`Headroom.markMt`: a reset count's pending adjustments within its
margins, a negated one's increment headroom and no inherited undercount);
`lean_mark_persistent` keeps it
too (`GlobalInv.markPersistent`), and a persistent object is never freed:
no count primitive moves a count of 0 (`incRefN_zero`, `decRef_zero`,
`decRefCold_zero`), a drop of it writes nothing (`DropBy.persistent`), no
deletion frees it (`Deletion.not_persistent`), and nobody has the right
to free it (`FreeRight.not_persistent`), though its block stays in
`AllocView.blocks`.

Under interference, `GlobalInv.markMt` and `GlobalInv.markPersistent`
take the call as one step of the global invariant. That is the
*quiescence premise*, which no hypothesis here states (the interleaving
has no step inside a call): no other thread steps on an object the walk
reads or writes, from the call's start to its end (the graph is the
caller's alone, as for an object about to be shared, or the program is
quiescent there, as at initialization), and no other thread resumes RC
operations on those objects without a happens-before edge from the
call's end (synchronized publication: `m_rc` is written with plain
stores, and another thread's drop that read an older count could
otherwise commit an add of 1 against the 0 `lean_mark_persistent`
wrote). Other threads' steps during the
call then touch nothing the walk reads or writes, so they commute with
it, and the execution is equivalent to one in which they run before or
after the call, which is then one step from a state to a state related
by `MarkWrites` (that reduction is the premise, not proved here: a
`MarkWrites` relation between the call's actual entry and exit states,
with other objects changed in between, does not hold). A use of the
theorems has to discharge it from the program. Their hypotheses add what can be read off the state at
the call: `MarkQuiet`, that the root (when an object) and every object
the walk reads (each marked object, and every object a marked one
refers to) is allocated and outside the deletion worklist, and
`AllocView.WF`, that the bytes encode the heap. The global invariant lets
a `stale` slot outlive its target, or point at an object being deleted,
whose header holds the worklist's link, and lets an array mid-
initialization list fewer slots than its `m_size`; the C loop would read
those headers and slots, which `MarkReach` does not describe, so the
hypotheses exclude them (`AllocView.WF` is stronger than the walk needs:
it asks the whole view to encode, not only what the walk reads). With
them, after either marking every reference from a marked object is to a
live object outside the worklist that the marking left shared
(`lean_mark_mt`: no unshared count is reachable in one step) or
persistent (`lean_mark_persistent`).

`lean_mark_persistent` needs one thing more: a decrement whose check
passed before the 0 is written commits after it (an atomic add from 0
writes 1, a single-threaded count a later drop frees), and an increment
that passed its check subtracts from 0 (a live multi-threaded count). So
its step also asks that no `incPending` or `decPending` entry be about a
marked object, and then every entry left about one is a lasting
correction on a count nothing moves again; the quiescence premise keeps
another thread from starting one during the walk.

Promises (`LeanPromise`, whose arm pushes `m_result`) have no `ObjBody`,
so no heap here holds one, and the contracts do not describe walking
one; the fixtures cover the kinds the model has.
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile}

/-! ## The traversal -/

/-- `is_unshared` (object.cpp:544-547; Lean's `isUnshared`): a count
only one thread owns, single-threaded or overflowed from one. -/
def isUnshared (rc : Int) : Bool := decide (0 < rc) || decide (rc ≤ Layout.rcStuckSt)

/-- `lean_has_rc` (lean.h:659-661): a count that is not persistent. -/
def hasRc (rc : Int) : Bool := rc != 0

/-- The count `lean_mark_mt` writes over an unshared one
(object.cpp:693-697; Lean's `markMtRc`, on unshared counts): the
negated count, or `LEAN_RC_STICKY` for an overflowed single-threaded
count and for a count whose negation would reach `LEAN_RC_STICKY_DROP`
or below. -/
def markMtRc (rc : Int) : Int :=
  if rc < 0 ∨ -rc ≤ Layout.rcStickyDrop then Layout.rcSticky else -rc

/-- The objects a marking traversal from `r` marks (object.cpp:602-668
and 681-720): `r`, if its count passes `P`, and every object reached by a
reference from a marked object whose count passes `P`. -/
inductive MarkReach (P : Int → Bool) (H : LeanHeap) (r : Nat) : Nat → Prop
  | root {o : Obj} : H r = some o → P o.1.rc = true → MarkReach P H r r
  | child {a b : Nat} {o ob : Obj} : MarkReach P H r a → H a = some o → b ∈ o.2.refs →
      H b = some ob → P ob.1.rc = true → MarkReach P H r b

/-- `M` lists, once each, exactly the objects the traversal from `r`
marks. -/
structure MarkSet (P : Int → Bool) (H : LeanHeap) (r : Nat) (M : List Nat) : Prop where
  nodup : M.Nodup
  sound : ∀ c ∈ M, MarkReach P H r c
  root : ∀ o, H r = some o → P o.1.rc = true → r ∈ M
  closed : ∀ c ∈ M, ∀ o, H c = some o → ∀ b ∈ o.2.refs, ∀ ob, H b = some ob →
    P ob.1.rc = true → b ∈ M

/-- The words the traversal pushes for a marked object, in the order it
pushes them (object.cpp:617-660 and 699-720): a constructor's object
fields, an array's elements and a closure's fixed arguments, first to
last (tagged scalars included, popped and skipped); a thunk's
`m_closure`, then its `m_value`, each when not null (the body lists
`m_value` first, at offset 8); a ref's `m_value` when not null; a
task's value. -/
def ObjBody.markPushList : ObjBody → List Nat
  | .sealed .thunk _ fs => fs.reverse.filter (· != 0)
  | .sealed .ref _ fs => fs.filter (· != 0)
  | b => b.fields

/-- The inline slots of the traversal's worklist, `buffer<object*>`'s
`INITIAL_SIZE` (`src/runtime/buffer.h`). -/
def markWorklistInline : Nat := 16

/-- A state of the traversal: the heap with the counts written so far,
the worklist (`todo`, its last pushed word first), the worklist's
capacity, the growth requests made so far, in bytes, in order, and the
objects whose counts have been written, in order (`done`). -/
structure MarkWalk where
  heap : LeanHeap
  todo : List Nat
  cap : Nat
  reqs : List Nat
  done : List Nat

/-- The traversal's first state from `w`: `w` pushed onto the inline
worklist, no request made. (`lean_mark_mt` returns before creating the
worklist when `w` is a tagged scalar or shared; the walk's first pop
then skips it, which writes and requests nothing either.) -/
def MarkWalk.start (H : LeanHeap) (w : Nat) : MarkWalk := ⟨H, [w], markWorklistInline, [], []⟩

/-- `buffer::push_back` (buffer.h): into a full worklist, the buffer
first grows to twice its capacity, `new char[sizeof(T) * new_capacity]`,
a request of `8 * (2 * cap)` bytes. -/
def MarkWalk.push (s : MarkWalk) (w : Nat) : MarkWalk :=
  if s.todo.length < s.cap then { s with todo := w :: s.todo }
  else { s with todo := w :: s.todo, cap := 2 * s.cap, reqs := s.reqs ++ [8 * (2 * s.cap)] }

/-- One iteration of the traversal's loop (object.cpp:604-666 and
687-720), which marks the counts `P` accepts with `f`: pop the last
word; a tagged scalar, or an object whose count `P` rejects, is skipped;
otherwise its count becomes `f` of it, and its words are pushed. A word
that is neither a tagged scalar nor an object of the heap has no step
(the C loop would read a header there; the domains exclude it). -/
inductive MarkStep (P : Int → Bool) (f : Int → Int) : MarkWalk → MarkWalk → Prop
  | skip {s : MarkWalk} {x : Nat} {rest : List Nat} : s.todo = x :: rest →
      (IsScalar x ∨ ∃ o, s.heap x = some o ∧ P o.1.rc = false) →
      MarkStep P f s { s with todo := rest }
  | mark {s : MarkWalk} {x : Nat} {rest : List Nat} {o : Obj} : s.todo = x :: rest →
      ¬ IsScalar x → s.heap x = some o → P o.1.rc = true →
      MarkStep P f s (o.2.markPushList.foldl MarkWalk.push
        { s with heap := s.heap.setRc x (f o.1.rc), todo := rest, done := s.done ++ [x] })

/-- A run of the traversal's loop: some iterations, in order. -/
inductive MarkRun (P : Int → Bool) (f : Int → Int) : MarkWalk → MarkWalk → Prop
  | refl (s : MarkWalk) : MarkRun P f s s
  | step {s t u : MarkWalk} : MarkStep P f s t → MarkRun P f t u → MarkRun P f s u

/-- The traversal from `w` fails at its `k`-th growth request, in the
iteration from `s` to `t`: `s` is reached, and the pushes of the object
`t` has just written (its count written before them, object.cpp:609 and
697) make the `k`-th request. `new[]` throws `std::bad_alloc` there,
before the push, and the exception leaves the call: `t.heap` has the
counts written through that object, `t.done` lists them (its worklist
and requests past the `k`-th are not reached). -/
def MarkFails (P : Int → Bool) (f : Int → Int) (H : LeanHeap) (w k : Nat) (t : MarkWalk) : Prop :=
  ∃ s, MarkRun P f (MarkWalk.start H w) s ∧ MarkStep P f s t ∧ s.reqs.length < k ∧
    k ≤ t.reqs.length

/-! ## An executable marked list (for the contract fixtures; not trusted) -/

/-- The objects reached from `M` by rounds that add every unlisted object
a listed one refers to whose count `P` accepts, for at most `fuel`
rounds. -/
def markClosure (P : Int → Bool) (H : LeanHeap) : Nat → List Nat → List Nat
  | 0, M => M
  | fuel + 1, M =>
    let new := ((M.flatMap fun c => ((H c).map (·.2.refs)).getD []).filter fun b =>
      (H b).any (P ·.1.rc) && !M.contains b).eraseDups
    if new.isEmpty then M else markClosure P H fuel (M ++ new)

/-- The walk's start: the root, if its count passes `P`. -/
def markStart (P : Int → Bool) (H : LeanHeap) (r : Nat) : List Nat :=
  if (H r).any (P ·.1.rc) then [r] else []

/-- The checks that make a list a `MarkSet` (`markSet_of_check`): no
duplicates, and closed under the references whose targets pass `P`. -/
def markSetCheck (P : Int → Bool) (H : LeanHeap) (M : List Nat) : Bool :=
  decide M.Nodup && M.all fun c => ((H c).map fun o => o.2.refs.all fun b =>
    !(H b).any (P ·.1.rc) || M.contains b).getD true

theorem markClosure_sub {P : Int → Bool} {H : LeanHeap} :
    ∀ (fuel : Nat) (M : List Nat), ∀ c ∈ M, c ∈ markClosure P H fuel M
  | 0, _, _, hc => hc
  | fuel + 1, M, c, hc => by
    simp only [markClosure]
    split
    · exact hc
    · exact markClosure_sub fuel _ c (List.mem_append_left _ hc)

theorem markClosure_reach {P : Int → Bool} {H : LeanHeap} {r : Nat} :
    ∀ (fuel : Nat) (M : List Nat), (∀ c ∈ M, MarkReach P H r c) →
      ∀ c ∈ markClosure P H fuel M, MarkReach P H r c
  | 0, _, h => h
  | fuel + 1, M, h => by
    simp only [markClosure]
    split
    · exact h
    · refine markClosure_reach fuel _ fun c hc => ?_
      rcases List.mem_append.mp hc with hc | hc
      · exact h c hc
      · obtain ⟨hc, hp⟩ := List.mem_filter.mp (List.mem_eraseDups.mp hc)
        obtain ⟨a, ha, hca⟩ := List.mem_flatMap.mp hc
        cases hHa : H a with
        | none => simp [hHa] at hca
        | some o =>
          simp only [hHa, Option.map_some, Option.getD_some] at hca
          cases hHc : H c with
          | none => simp [hHc] at hp
          | some oc =>
            simp only [hHc, Option.any_some, Bool.and_eq_true] at hp
            exact .child (h a ha) hHa hca hHc hp.1

/-- A closure that passes the checks lists exactly the objects the walk
marks. -/
theorem markSet_of_check {P : Int → Bool} {H : LeanHeap} {r fuel : Nat}
    (h : markSetCheck P H (markClosure P H fuel (markStart P H r)) = true) :
    MarkSet P H r (markClosure P H fuel (markStart P H r)) := by
  simp only [markSetCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨hnd, hcl⟩ := h
  refine ⟨hnd, markClosure_reach fuel _ fun c hc => ?_, fun o ho hp => ?_, ?_⟩
  · unfold markStart at hc
    split at hc
    · next hr =>
      simp only [List.mem_singleton] at hc; subst hc
      cases hH : H c with
      | none => simp [hH] at hr
      | some o => simp only [hH, Option.any_some] at hr; exact .root hH hr
    · simp at hc
  · exact markClosure_sub fuel _ r (by simp [markStart, ho, hp])
  · intro c hc o ho b hb ob hob hp
    have := hcl c hc
    simp only [ho, Option.map_some, Option.getD_some, List.all_eq_true] at this
    have := this b hb
    simp only [hob, Option.any_some, hp, Bool.not_true, Bool.false_or, List.contains_iff_mem] at this
    exact this

/-! ## The traversal run to its end (for the fixtures and the tests; not trusted) -/

/-- The traversal run to its end, for at most `fuel` iterations: its
final state, or `none` (out of fuel, or a word that is no object). -/
def markWalkExec (P : Int → Bool) (f : Int → Int) : Nat → MarkWalk → Option MarkWalk
  | 0, _ => none
  | fuel + 1, s =>
    match s.todo with
    | [] => some s
    | x :: rest =>
      if IsScalar x then markWalkExec P f fuel { s with todo := rest }
      else match s.heap x with
        | none => none
        | some o =>
          if P o.1.rc then
            markWalkExec P f fuel (o.2.markPushList.foldl MarkWalk.push
              { s with heap := s.heap.setRc x (f o.1.rc), todo := rest, done := s.done ++ [x] })
          else markWalkExec P f fuel { s with todo := rest }

/-- The traversal run until its `k`-th growth request, for at most
`fuel` iterations: the state after the iteration that made it, or
`none` (it ends first, runs out of fuel, or meets a word that is no
object). -/
def markFailExec (P : Int → Bool) (f : Int → Int) (k : Nat) : Nat → MarkWalk → Option MarkWalk
  | 0, _ => none
  | fuel + 1, s =>
    match s.todo with
    | [] => none
    | x :: rest =>
      if IsScalar x then markFailExec P f k fuel { s with todo := rest }
      else match s.heap x with
        | none => none
        | some o =>
          if P o.1.rc then
            let t := o.2.markPushList.foldl MarkWalk.push
              { s with heap := s.heap.setRc x (f o.1.rc), todo := rest, done := s.done ++ [x] }
            if k ≤ t.reqs.length then some t else markFailExec P f k fuel t
          else markFailExec P f k fuel { s with todo := rest }

section Walk

variable {P : Int → Bool} {f : Int → Int}

/-- A final state of `markWalkExec` is a run's, with the worklist
empty. -/
theorem markWalkExec_run : ∀ (fuel : Nat) (s t : MarkWalk), markWalkExec P f fuel s = some t →
    MarkRun P f s t ∧ t.todo = []
  | 0, _, _, h => by simp [markWalkExec] at h
  | fuel + 1, s, t, h => by
    simp only [markWalkExec] at h
    split at h
    · next he => cases h; exact ⟨.refl _, he⟩
    · next x rest he =>
      split at h
      · next hx =>
        obtain ⟨hr, ht⟩ := markWalkExec_run fuel _ t h
        exact ⟨.step (.skip he (.inl hx)) hr, ht⟩
      · next hx =>
        split at h
        · cases h
        · next o ho =>
          split at h
          · next hp =>
            obtain ⟨hr, ht⟩ := markWalkExec_run fuel _ t h
            exact ⟨.step (.mark he hx ho hp) hr, ht⟩
          · next hp =>
            obtain ⟨hr, ht⟩ := markWalkExec_run fuel _ t h
            exact ⟨.step (.skip he (.inr ⟨o, ho, by simpa using hp⟩)) hr, ht⟩

/-- A state `markFailExec` returns is a failure at the `k`-th request. -/
theorem markFailExec_fails {k : Nat} : ∀ (fuel : Nat) (s t : MarkWalk),
    markFailExec P f k fuel s = some t → s.reqs.length < k →
      ∃ u, MarkRun P f s u ∧ MarkStep P f u t ∧ u.reqs.length < k ∧ k ≤ t.reqs.length
  | 0, _, _, h, _ => by simp [markFailExec] at h
  | fuel + 1, s, t, h, hk => by
    simp only [markFailExec] at h
    split at h
    · cases h
    · next x rest he =>
      split at h
      · next hx =>
        obtain ⟨u, hu, h1, h2, h3⟩ := markFailExec_fails fuel _ t h hk
        exact ⟨u, .step (.skip he (.inl hx)) hu, h1, h2, h3⟩
      · next hx =>
        split at h
        · cases h
        · next o ho =>
          split at h
          · next hp =>
            split at h
            · next hle => cases h; exact ⟨s, .refl _, .mark he hx ho hp, hk, hle⟩
            · next hle =>
              obtain ⟨u, hu, h1, h2, h3⟩ := markFailExec_fails fuel _ t h (by omega)
              exact ⟨u, .step (.mark he hx ho hp) hu, h1, h2, h3⟩
          · next hp =>
            obtain ⟨u, hu, h1, h2, h3⟩ := markFailExec_fails fuel _ t h hk
            exact ⟨u, .step (.skip he (.inr ⟨o, ho, by simpa using hp⟩)) hu, h1, h2, h3⟩

/-- `markFailExec_fails` from the start: a `MarkFails`. -/
theorem markFails_of_exec {H : LeanHeap} {w k fuel : Nat} {t : MarkWalk} (hk : 0 < k)
    (h : markFailExec P f k fuel (.start H w) = some t) : MarkFails P f H w k t :=
  markFailExec_fails fuel _ t h (by simp [MarkWalk.start]; omega)

/-- The traversal is deterministic. -/
theorem MarkStep.det {s t t' : MarkWalk} (h : MarkStep P f s t) (h' : MarkStep P f s t') :
    t = t' := by
  cases h with
  | skip he hs =>
    cases h' with
    | skip he' _ => rw [he] at he'; cases he'; rfl
    | mark he' hx ho hp =>
      rw [he] at he'; cases he'
      rcases hs with hs | ⟨o', ho', hp'⟩
      · exact absurd hs hx
      · rw [ho] at ho'; cases ho'; rw [hp] at hp'; cases hp'
  | mark he hx ho hp =>
    cases h' with
    | skip he' hs =>
      rw [he] at he'; cases he'
      rcases hs with hs | ⟨o', ho', hp'⟩
      · exact absurd hs hx
      · rw [ho] at ho'; cases ho'; rw [hp] at hp'; cases hp'
    | mark he' _ ho' _ => rw [he] at he'; cases he'; rw [ho] at ho'; cases ho'; rfl

/-- No iteration follows an empty worklist. -/
theorem MarkStep.todo_ne {s t : MarkWalk} (h : MarkStep P f s t) : s.todo ≠ [] := by
  cases h with
  | skip he _ => rw [he]; simp
  | mark he _ _ _ => rw [he]; simp

theorem MarkWalk.push_reqs (s : MarkWalk) (w : Nat) : s.reqs <+: (s.push w).reqs := by
  unfold MarkWalk.push; split
  · exact List.prefix_refl _
  · exact List.prefix_append _ _

theorem MarkWalk.foldl_push_reqs : ∀ (ws : List Nat) (s : MarkWalk),
    s.reqs <+: (ws.foldl MarkWalk.push s).reqs
  | [], _ => List.prefix_refl _
  | w :: ws, s => (s.push_reqs w).trans (MarkWalk.foldl_push_reqs ws _)

/-- The requests made only grow. -/
theorem MarkStep.reqs {s t : MarkWalk} (h : MarkStep P f s t) : s.reqs <+: t.reqs := by
  cases h with
  | skip => exact List.prefix_refl _
  | mark he hx ho hp =>
    rename_i x rest o
    have := MarkWalk.foldl_push_reqs o.2.markPushList
      { s with heap := s.heap.setRc x (f o.1.rc), todo := rest, done := s.done ++ [x] }
    exact this

theorem MarkRun.reqs {s t : MarkWalk} (h : MarkRun P f s t) : s.reqs <+: t.reqs := by
  induction h with
  | refl => exact List.prefix_refl _
  | step hs _ ih => exact hs.reqs.trans ih

/-- Every state a run reaches is on the way to its end. -/
theorem MarkRun.to_end {s t u : MarkWalk} (ht : MarkRun P f s t) (he : t.todo = [])
    (hu : MarkRun P f s u) : MarkRun P f u t := by
  induction hu generalizing t with
  | refl => exact ht
  | step hs _ ih =>
    cases ht with
    | refl => exact absurd he hs.todo_ne
    | step hs' ht' => rw [hs.det hs'] at *; exact ih ht' he

/-- The traversal from `w` makes a growth request: some state it reaches
has made one. It is when a marking can fail (`markFails_iff_spills`). -/
def MarkSpills (P : Int → Bool) (f : Int → Int) (H : LeanHeap) (w : Nat) : Prop :=
  ∃ s, MarkRun P f (MarkWalk.start H w) s ∧ s.reqs ≠ []

theorem MarkRun.snoc {s t u : MarkWalk} (h : MarkRun P f s t) (h' : MarkStep P f t u) :
    MarkRun P f s u := by
  induction h with
  | refl => exact .step h' (.refl _)
  | step hs _ ih => exact .step hs (ih h')

/-- The iteration that makes the `k`-th request, in a run that makes it. -/
theorem MarkRun.split_req {a b : MarkWalk} (hr : MarkRun P f a b) {k : Nat}
    (ha : a.reqs.length < k) (hb : k ≤ b.reqs.length) :
    ∃ s t, MarkRun P f a s ∧ MarkStep P f s t ∧ MarkRun P f t b ∧ s.reqs.length < k ∧
      k ≤ t.reqs.length := by
  induction hr with
  | refl => omega
  | @step a t b hs hr' ih =>
    by_cases hk : k ≤ t.reqs.length
    · exact ⟨a, t, .refl _, hs, hr', ha, hk⟩
    · obtain ⟨s', t', h1, h2, h3, h4, h5⟩ := ih (by omega) hb
      exact ⟨s', t', .step hs h1, h2, h3, h4, h5⟩

/-- Two runs from one state: one is a prefix of the other. -/
theorem MarkRun.comparable {a b c : MarkWalk} (hb : MarkRun P f a b) (hc : MarkRun P f a c) :
    MarkRun P f b c ∨ MarkRun P f c b := by
  induction hb generalizing c with
  | refl => exact .inl hc
  | step hs hr ih =>
    cases hc with
    | refl => exact .inr (.step hs hr)
    | step hs' hr' => have e := hs.det hs'; subst e; exact ih hr'

/-- The failure at the `k`-th request is unique: it is in the one
iteration that makes that request, so its view is determined. -/
theorem MarkFails.unique {H : LeanHeap} {w k : Nat} {t t' : MarkWalk}
    (h : MarkFails P f H w k t) (h' : MarkFails P f H w k t') : t = t' := by
  obtain ⟨s, hs, hst, h1, h2⟩ := h
  obtain ⟨s', hs', hst', h1', h2'⟩ := h'
  -- the step out of the earlier state leads to the later one, past `k`
  have past : ∀ {s s' t : MarkWalk}, MarkRun P f s s' → MarkStep P f s t → s ≠ s' →
      k ≤ t.reqs.length → s'.reqs.length < k → False := by
    intro s s' t hr hst hne h2 h1
    cases hr with
    | refl => exact hne rfl
    | step hs hr =>
      rw [hst.det hs] at h2
      obtain ⟨l, hl⟩ := hr.reqs
      have := congrArg List.length hl
      simp only [List.length_append] at this
      omega
  rcases hs.comparable hs' with hr | hr
  · by_cases e : s = s'
    · subst e; exact hst.det hst'
    · exact (past hr hst e h2 h1').elim
  · by_cases e : s' = s
    · subst e; exact hst.det hst'
    · exact (past hr hst' e h2' h1).elim

/-- A marking can fail at its `k`-th request exactly when the traversal
makes `k` requests; at some request, exactly when it spills. -/
theorem markFails_iff_reqs {H : LeanHeap} {w k : Nat} :
    (∃ t, MarkFails P f H w k t) ↔ 0 < k ∧ ∃ s, MarkRun P f (.start H w) s ∧ k ≤ s.reqs.length := by
  constructor
  · rintro ⟨t, s, hs, hst, h1, h2⟩
    exact ⟨by omega, t, hs.snoc hst, h2⟩
  · rintro ⟨hk, s, hs, hle⟩
    obtain ⟨u, t, hu, hut, -, h1, h2⟩ := hs.split_req (k := k) (by simp [MarkWalk.start]; omega) hle
    exact ⟨t, u, hu, hut, h1, h2⟩

theorem markFails_iff_spills {H : LeanHeap} {w : Nat} :
    (∃ k t, MarkFails P f H w k t) ↔ MarkSpills P f H w := by
  constructor
  · rintro ⟨k, t, ht⟩
    obtain ⟨hk, s, hs, hle⟩ := markFails_iff_reqs.mp ⟨t, ht⟩
    exact ⟨s, hs, fun h => by rw [h] at hle; simp at hle; omega⟩
  · rintro ⟨s, hs, hne⟩
    obtain ⟨t, ht⟩ := markFails_iff_reqs.mpr ⟨Nat.one_pos, s, hs,
      Nat.one_le_iff_ne_zero.mpr fun h => hne (List.length_eq_zero_iff.mp h)⟩
    exact ⟨1, t, ht⟩

/-- The traversal from `w` makes a growth request exactly when, run to
its end, it has made one: on a graph whose pushes never fill the inline
worklist the contracts allow no abort. -/
theorem markSpills_iff {H : LeanHeap} {w fuel : Nat} {t : MarkWalk}
    (h : markWalkExec P f fuel (.start H w) = some t) : MarkSpills P f H w ↔ t.reqs ≠ [] := by
  obtain ⟨hr, he⟩ := markWalkExec_run fuel _ t h
  constructor
  · rintro ⟨s, hs, hne⟩ hnil
    obtain ⟨l, hl⟩ := (hr.to_end he hs).reqs
    rw [hnil] at hl
    exact hne (List.append_eq_nil_iff.mp hl).1
  · exact fun hne => ⟨t, hr, hne⟩

/-- `markSpills_iff` as a check: the traversal run to its end has made a
request. -/
theorem markSpills_of_exec {H : LeanHeap} {w fuel : Nat}
    (h : (markWalkExec P f fuel (.start H w)).map (·.reqs.isEmpty) = some false) :
    MarkSpills P f H w := by
  cases ht : markWalkExec P f fuel (.start H w) with
  | none => rw [ht] at h; cases h
  | some t =>
    rw [ht] at h
    exact (markSpills_iff ht).mpr fun hn => by simp [hn] at h

/-- `markSpills_iff` as a check: the traversal run to its end has made
no request, so no state it reaches has. -/
theorem not_markSpills_of_exec {H : LeanHeap} {w fuel : Nat}
    (h : (markWalkExec P f fuel (.start H w)).map (·.reqs.isEmpty) = some true) :
    ¬ MarkSpills P f H w := by
  cases ht : markWalkExec P f fuel (.start H w) with
  | none => rw [ht] at h; cases h
  | some t =>
    rw [ht] at h
    rw [markSpills_iff ht]
    simpa using h

end Walk

/-! ## The contracts -/

/-- The heap with the count of each object at an address of `M` replaced
by `f` of it. -/
def LeanHeap.markRc (H : LeanHeap) (M : List Nat) (f : Int → Int) : LeanHeap := fun c =>
  if c ∈ M then (H c).map fun o => ({ o.1 with rc := f o.1.rc }, o.2) else H c

/-- The counts of the objects of `M` become `f` of them: their `m_rc`
fields, and nothing else the caller reads, change. -/
def MarkWrites (M : List Nat) (f : Int → Int) (V : AllocView) (rd : ByteReader) (V' : AllocView)
    (rd' : ByteReader) : Prop :=
  V' = { V with heap := V.heap.markRc M f } ∧
  (∀ x, (∀ c ∈ M, x < c ∨ c + 4 ≤ x) → rd' x = rd x) ∧
  ∀ c ∈ M, ∀ o, V.heap c = some o → BytesAt rd' c (rcBytes (f o.1.rc))

/-- How a marking ends: it returns, or its `k`-th worklist growth
request fails and `std::bad_alloc` leaves the call, with the view and
bytes after the counts written so far. -/
inductive MarkResult where
  | ret (V : AllocView) (rd : ByteReader)
  | failed (k : Nat) (V : AllocView) (rd : ByteReader)

/-- What a marking's result is to a caller that does not catch
`std::bad_alloc` (the uncaught premise): nothing in the pinned runtime
catches it, so the process ends (`std::terminate`), an abort. A C++
caller that catches it sees `MarkResult.failed`'s state instead; that
case is described (`MarkResults`), and only the projection to `Outcome`
assumes the premise. -/
def MarkResult.uncaught : MarkResult → Outcome (AllocView × ByteReader)
  | .ret V rd => .ok (V, rd)
  | .failed _ _ _ => .abort

/-- The results of a marking from `w` that marks the counts `P` accepts
with `f`: a return writes exactly the `MarkSet` (where the traversal
ends, `markRun_end`); a failure at the `k`-th growth request writes the
objects the traversal has written through the one whose push made it
(`MarkFails`). -/
def MarkResults (P : Int → Bool) (f : Int → Int) (w : Nat) (V : AllocView) (rd : ByteReader) :
    MarkResult → Prop
  | .ret V' rd' => ∃ M, MarkSet P V.heap w M ∧ MarkWrites M f V rd V' rd'
  | .failed k V' rd' => ∃ t, MarkFails P f V.heap w k t ∧ MarkWrites t.done f V rd V' rd'

/-- `lean_mark_mt(o)`'s results (object.cpp:681-720, a multi-threaded
build): the unshared objects reached from `o` through unshared ones get
`markMtRc` of their counts. On a tagged scalar, or an object already
shared, it does nothing (no object is marked). Its worklist's growth
requests may each fail. -/
def MarkMtResult (w : Nat) (V : AllocView) (rd : ByteReader) : MarkResult → Prop :=
  MarkResults isUnshared markMtRc w V rd

/-- `lean_mark_persistent(o)`'s results (object.cpp:602-668): the
objects with a nonzero count reached from `o` through such objects get
count 0. The allocation records (`AllocView.blocks`) are kept. -/
def MarkPersistentResult (w : Nat) (V : AllocView) (rd : ByteReader) : MarkResult → Prop :=
  MarkResults hasRc (fun _ => 0) w V rd

/-- `lean_mark_mt` to a caller that does not catch `std::bad_alloc`
(the uncaught premise, `MarkResult.uncaught`): a result's projection.
It aborts only when a growth request fails. -/
def MarkMt (w : Nat) (V : AllocView) (rd : ByteReader) (o : Outcome (AllocView × ByteReader)) :
    Prop :=
  ∃ r, MarkMtResult w V rd r ∧ r.uncaught = o

/-- `lean_mark_persistent` to a caller that does not catch
`std::bad_alloc` (the uncaught premise). -/
def MarkPersistent (w : Nat) (V : AllocView) (rd : ByteReader)
    (o : Outcome (AllocView × ByteReader)) : Prop :=
  ∃ r, MarkPersistentResult w V rd r ∧ r.uncaught = o

/-- The domain shared by both helpers, supplemental to `AllocView.WF`
(the module docstring): the argument is a tagged scalar or an object of
the heap, and it marks no external object. Any graph size: the
worklist grows past its inline slots (`MarkWalk.push`), and the
contracts' abort clause is that growth's failure. -/
def MarkPre (P : Int → Bool) (w : Nat) (V : AllocView) : Prop :=
  (IsScalar w ∨ V.heap.Live w) ∧ ∀ M, MarkSet P V.heap w M →
    ∀ c ∈ M, ∀ o, V.heap c = some o → ∀ sz fs, o.2 ≠ .sealed .external sz fs

/-- Whether `lean_mark_mt` resets a count it marks (object.cpp:695-697):
an overflowed single-threaded count (`rc < 0`, which `is_unshared`
accepts only at or below `LEAN_RC_STUCK_ST`), or a single-threaded one
whose negation would be at or below `LEAN_RC_STICKY_DROP`; `markMtRc`
writes `LEAN_RC_STICKY` over both. -/
def markMtResets (rc : Int) : Bool := decide (rc < 0) || decide (-rc ≤ Layout.rcStickyDrop)

/-- `lean_mark_mt`'s domain (PLAN.md, its row): `MarkPre`, for every
unshared count it marks, those it resets included (`markMtResets`). -/
def MarkMtPre (w : Nat) (V : AllocView) : Prop := MarkPre isUnshared w V

/-- **What the call's `lean_mark_mt` leaves at its finish** (its walk's,
`MarkMtCall.realize_ret`; the contract's mark event's, `IRun.mark`), from
the start's heap `H₀`:
the objects `M` of the `MarkSet` of `w` over `H₀` each hold `markMtRc` of
their count in `H₀`, their count words so written. -/
def MarkMtCall.Ret (H₀ : LeanHeap) (w : Nat) (M : List Nat) (H : LeanHeap) (rd : ByteReader) :
    Prop :=
  MarkSet isUnshared H₀ w M ∧ (∀ c ∈ M, H c = (H₀.markRc M markMtRc) c) ∧
    ∀ c ∈ M, ∀ o, H₀ c = some o → BytesAt rd c (rcBytes (markMtRc o.1.rc))

/-- **What a mark's walk `t` from the heap `H₀` and bytes `rd₀` leaves
on the objects `N`** at the heap `H` and bytes `rd` the call sees when it
leaves the walk (the contract's mark event, `MarkRet`, `MarkFailRet`):
each object of `N` is as the walk left it (`t.heap`, the counts it wrote
over `H₀`'s, `MarkRun.heap_eq`); each object the walk wrote has its count
word so written (object.cpp:692-697, the only bytes the walk writes); and
the rest of each object of `N`'s extent at the call (its bytes past the
count word) is as it was. What else `H` and `rd` show is other threads'
doing. -/
def MarkLocal (H₀ : LeanHeap) (rd₀ : ByteReader) (N : List Nat) (t : MarkWalk) (H : LeanHeap)
    (rd : ByteReader) : Prop :=
  (∀ c ∈ N, H c = t.heap c) ∧
    (∀ c ∈ t.done, ∀ o, H₀ c = some o → BytesAt rd c (rcBytes (markMtRc o.1.rc))) ∧
    ∀ c ∈ N, ∀ o, H₀ c = some o → ∀ y, c + 4 ≤ y → y < c + o.extent → rd y = rd₀ y

/-- **The call's `lean_mark_mt(w)` returning** (trusted, docs/TRUST.md;
the contract's mark event, `IRun.mark`) from the heap `H₀` and bytes
`rd₀` at its start to `H` and `rd`: the sequential walk from `w` over
`H₀` (`MarkRun`, object.cpp:604-666 and 687-720) run to an empty
worklist, its worklist growth requests (`MarkWalk.reqs`, `buffer`'s
`new char[]`, in bytes, in order) `reqs`, and the objects it wrote (its
`MarkSet`, `MarkRun.complete`) left as it leaves them (`MarkLocal`).
The walk is stated over `H₀`: other threads' steps during it change no
object it marks (each is reserved, `MarkSplit.start`) and no
classification it reads of the others (a scalar, or a count not
`is_unshared`), so the iterations it takes are the sequential walk's. -/
def MarkRet (H₀ : LeanHeap) (rd₀ : ByteReader) (w : Nat) (reqs : List Nat) (H : LeanHeap)
    (rd : ByteReader) : Prop :=
  ∃ t, MarkRun isUnshared markMtRc (.start H₀ w) t ∧ t.todo = [] ∧ t.reqs = reqs ∧
    MarkLocal H₀ rd₀ t.done t H rd

/-- **The call's `lean_mark_mt(w)` failing** (trusted, docs/TRUST.md;
the contract's `markFailed` end, `ICallPost`) from `H₀` and `rd₀` at
its start: the sequential walk from `w` over `H₀` reaches its
`prior.length + 1`-th worklist growth request, of `n` bytes, after the
requests `prior` that were granted (`MarkFails`: `new[]` throws
`std::bad_alloc` there and the exception leaves the call); the objects
it wrote, through the failing iteration's, are as it leaves them
(`MarkLocal` on `t.done`), and every other object of the `MarkSet` (the
walk's record reserves them all at its start, `MarkSplit.start`) keeps
its heap entry and every byte of its extent, count word included. -/
def MarkFailRet (H₀ : LeanHeap) (rd₀ : ByteReader) (w : Nat) (prior : List Nat) (n : Nat)
    (H : LeanHeap) (rd : ByteReader) : Prop :=
  ∃ t, MarkFails isUnshared markMtRc H₀ w (prior.length + 1) t ∧
    t.reqs.take (prior.length + 1) = prior ++ [n] ∧ MarkLocal H₀ rd₀ t.done t H rd ∧
    ∀ M, MarkSet isUnshared H₀ w M → ∀ c ∈ M, c ∉ t.done →
      H c = H₀ c ∧ ∀ o, H₀ c = some o → ∀ y, c ≤ y → y < c + o.extent → rd y = rd₀ y

/-- The hypothesis of `MarkMt.exact` (not a domain): every count
`lean_mark_mt` marks is single-threaded, negates above the sticky band
(no reset), and is exact: the references to it in the heap and the
`ext` held outside it. -/
def MarkMtInBand (ext : Nat → Nat) (w : Nat) (V : AllocView) : Prop :=
  ∃ S, Support V.heap S ∧ ∀ M, MarkSet isUnshared V.heap w M →
    ∀ c ∈ M, ∀ o, V.heap c = some o →
      0 < o.1.rc ∧ Layout.rcStickyDrop < -o.1.rc ∧ o.1.rc = edgesFrom V.heap S c + ext c

/-- `lean_mark_persistent`'s domain under the sequential premise:
`MarkPre`. (Under interference, `GlobalInv.markPersistent` adds
`MarkQuiet` and that no adjustment is in flight on a marked object.) -/
def MarkPersistentPre (w : Nat) (V : AllocView) : Prop := MarkPre hasRc w V

/-- What a marking under interference needs of the state at the call
(the module docstring; the quiescence premise, that no other thread
steps on these objects during the walk, is what treating it as one step
assumes): the root, when an object, and every object the walk reads,
each marked object and every object a marked one refers to, is allocated
and outside the deletion worklist `D`. -/
def MarkQuiet (H : LeanHeap) (D : List Nat) (w : Nat) (M : List Nat) : Prop :=
  (¬ IsScalar w → H.Live w ∧ w ∉ D) ∧
    ∀ c ∈ M, c ∉ D ∧ ∀ o, H c = some o → ∀ b ∈ o.2.refs, H.Live b ∧ b ∉ D

/-! ## The traversal's facts -/

theorem MarkReach.live {P : Int → Bool} {H : LeanHeap} {r c : Nat} (h : MarkReach P H r c) :
    ∃ o, H c = some o ∧ P o.1.rc = true := by
  cases h with
  | root ho hp => exact ⟨_, ho, hp⟩
  | child _ _ _ hb hp => exact ⟨_, hb, hp⟩

theorem MarkSet.live {P : Int → Bool} {H : LeanHeap} {r : Nat} {M : List Nat}
    (h : MarkSet P H r M) {c : Nat} (hc : c ∈ M) : ∃ o, H c = some o ∧ P o.1.rc = true :=
  (h.sound c hc).live

/-- Every object the traversal reaches is listed. -/
theorem MarkSet.complete {P : Int → Bool} {H : LeanHeap} {r : Nat} {M : List Nat}
    (h : MarkSet P H r M) {c : Nat} (hc : MarkReach P H r c) : c ∈ M := by
  induction hc with
  | root ho hp => exact h.root _ ho hp
  | child _ ha hb hb' hp ih => exact h.closed _ ih _ ha _ hb _ hb' hp

/-- Two lists of the marked objects have the same members. -/
theorem MarkSet.mem_iff {P : Int → Bool} {H : LeanHeap} {r : Nat} {M M' : List Nat}
    (h : MarkSet P H r M) (h' : MarkSet P H r M') (c : Nat) : c ∈ M ↔ c ∈ M' :=
  ⟨fun hc => h'.complete (h.sound c hc), fun hc => h.complete (h'.sound c hc)⟩

/-- Two lists of the marked objects are permutations of each other. -/
theorem MarkSet.perm {P : Int → Bool} {H : LeanHeap} {r : Nat} {M M' : List Nat}
    (h : MarkSet P H r M) (h' : MarkSet P H r M') : M.Perm M' :=
  (List.perm_ext_iff_of_nodup h.nodup h'.nodup).mpr (h.mem_iff h')


/-! ## The heap after marking -/

section MarkRc

variable {H : LeanHeap} {M : List Nat} {f : Int → Int}

theorem LeanHeap.markRc_some {c : Nat} {o' : Obj} (h : H.markRc M f c = some o') :
    ∃ o, H c = some o ∧ o'.2 = o.2 ∧ o'.1.tag = o.1.tag ∧ o'.1.other = o.1.other ∧
      o'.1.csSz = o.1.csSz ∧ o'.1.rc = (if c ∈ M then f o.1.rc else o.1.rc) := by
  unfold LeanHeap.markRc at h
  split at h
  · next hc =>
    cases hH : H c with
    | none => rw [hH] at h; cases h
    | some o => rw [hH] at h; cases h; exact ⟨o, rfl, rfl, rfl, rfl, rfl, by simp [hc]⟩
  · next hc => exact ⟨o', h, rfl, rfl, rfl, rfl, by simp [hc]⟩

/-- An object's extent depends on its body and `m_other` only. -/
theorem Obj.extent_of_shape {o o' : Obj} (hb : o'.2 = o.2) (ho : o'.1.other = o.1.other) :
    o'.extent = o.extent := by
  obtain ⟨h', b'⟩ := o'; obtain ⟨h, b⟩ := o
  simp only at hb ho; subst hb
  cases b' <;> simp [Obj.extent, ObjHdr.elemSize, ho]

theorem LeanHeap.markRc_extent {c : Nat} {o' : Obj} (h : H.markRc M f c = some o') :
    ∃ o, H c = some o ∧ o'.extent = o.extent := by
  obtain ⟨o, h0, hb, -, ho, -⟩ := LeanHeap.markRc_some h
  exact ⟨o, h0, Obj.extent_of_shape hb ho⟩

theorem LeanHeap.markRc_of_mem {c : Nat} (hc : c ∈ M) {o : Obj} (ho : H c = some o) :
    H.markRc M f c = some ({ o.1 with rc := f o.1.rc }, o.2) := by
  simp [LeanHeap.markRc, hc, ho]

theorem LeanHeap.markRc_of_not_mem {c : Nat} (hc : c ∉ M) : H.markRc M f c = H c := by
  simp [LeanHeap.markRc, hc]

theorem LeanHeap.markRc_none {c : Nat} : H.markRc M f c = none ↔ H c = none := by
  unfold LeanHeap.markRc; split <;> cases H c <;> simp

theorem LeanHeap.markRc_live {c : Nat} : (H.markRc M f).Live c ↔ H.Live c := by
  simp only [LeanHeap.Live, Option.isSome_iff_ne_none, ne_eq, LeanHeap.markRc_none]

theorem LeanHeap.markRc_refs (c : Nat) :
    ((H.markRc M f c).map fun o => o.2.refs) = ((H c).map fun o => o.2.refs) := by
  unfold LeanHeap.markRc; split <;> cases H c <;> rfl

theorem refsCount_markRc (src c : Nat) :
    (((H.markRc M f) src).map fun o => o.2.refs.count c).getD 0 =
      ((H src).map fun o => o.2.refs.count c).getD 0 := by
  have := LeanHeap.markRc_refs (H := H) (M := M) (f := f) src
  cases h1 : H.markRc M f src <;> cases h2 : H src <;> simp_all

theorem Support.markRc {S : List Nat} (h : Support H S) : Support (H.markRc M f) S :=
  ⟨h.1, fun c hc => h.2 c (LeanHeap.markRc_live.mp hc)⟩

theorem edgesFrom_markRc (S : List Nat) (c : Nat) :
    edgesFrom (H.markRc M f) S c = edgesFrom H S c :=
  edgesFrom_congr (fun b _ => LeanHeap.markRc_refs b) c

/-- Marking keeps every object's shape. -/
theorem LeanHeap.markRc_sameShape (c : Nat) : SameShape H (H.markRc M f) c := by
  unfold SameShape LeanHeap.markRc; split <;> cases H c <;> rfl

/-- Marking keeps every representation. -/
theorem LeanRepr.Local.markRc {α : Type} [LeanRepr α] [LeanRepr.Local α] {x : α} {w : Nat}
    (hx : LeanRepr.boxed H x w) : LeanRepr.boxed (H.markRc M f) x w :=
  LeanRepr.Local.frame (fun c _ => LeanHeap.markRc_sameShape c) hx

theorem Unreferenced.markRc {held : Nat → Nat} {L : List InFlight} {a : Nat}
    (hU : Unreferenced H held L a) : Unreferenced (H.markRc M f) held L a := by
  refine ⟨hU.1, hU.2.1, fun c oc' hc' => ?_⟩
  obtain ⟨oc, hc, hb, -⟩ := LeanHeap.markRc_some hc'
  rw [hb]; exact hU.2.2 c oc hc

end MarkRc

/-! ## The traversal's end (proved)

When every growth request succeeds, the traversal terminates on a
closed finite heap (`markRun_terminates`), and every run of it to an
empty worklist has written exactly the `MarkSet`, its heap
`LeanHeap.markRc` of it (`MarkRun.complete`): the contracts' return is
where the C loop ends. The proof is the worklist argument (`MarkInv`):
what is written is reached, each written object's references the test
accepts are written or still on the worklist, and each word on the
worklist is the root or one a written object pushed. A written count
fails the test (`P (f rc) = false`: `isUnshared_markMtRc`, and `hasRc 0`),
so no object is written twice. -/

section WalkEnd

variable {P : Int → Bool} {f : Int → Int} {H : LeanHeap} {w : Nat}

theorem ObjBody.mem_refs_iff {b : ObjBody} {x : Nat} :
    x ∈ b.refs ↔ x ∈ b.markPushList ∧ ¬ IsScalar x := by
  rcases b with _ | _ | _ | _ | _ | ⟨k, sz, fs⟩
  all_goals try cases k
  all_goals simp only [ObjBody.refs, ObjBody.markPushList, ObjBody.fields, List.mem_filter,
    List.mem_reverse, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, bne_iff_ne,
    ne_eq, List.not_mem_nil, false_and]
  all_goals exact ⟨fun ⟨a, b, c⟩ => ⟨⟨a, c⟩, b⟩, fun ⟨⟨a, c⟩, b⟩ => ⟨a, b, c⟩⟩

theorem MarkWalk.foldl_push : ∀ (ws : List Nat) (s : MarkWalk),
    (ws.foldl MarkWalk.push s).heap = s.heap ∧ (ws.foldl MarkWalk.push s).done = s.done ∧
      (ws.foldl MarkWalk.push s).todo = ws.reverse ++ s.todo
  | [], _ => ⟨rfl, rfl, rfl⟩
  | w :: ws, s => by
    obtain ⟨h1, h2, h3⟩ := MarkWalk.foldl_push ws (s.push w)
    simp only [List.foldl_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
    have e : (s.push w).heap = s.heap ∧ (s.push w).done = s.done ∧ (s.push w).todo = w :: s.todo := by
      unfold MarkWalk.push; split <;> exact ⟨rfl, rfl, rfl⟩
    rw [h1, h2, h3, e.1, e.2.1, e.2.2]; exact ⟨rfl, rfl, rfl⟩

theorem LeanHeap.markRc_nil : H.markRc [] f = H := by
  funext c; simp [LeanHeap.markRc]

theorem LeanHeap.markRc_congr {M M' : List Nat} (h : ∀ c, c ∈ M ↔ c ∈ M') :
    H.markRc M f = H.markRc M' f := by
  funext c; simp [LeanHeap.markRc, h c]

theorem LeanHeap.setRc_markRc {M : List Nat} {x : Nat} {o : Obj} (hx : x ∉ M) (ho : H x = some o) :
    (H.markRc M f).setRc x (f o.1.rc) = H.markRc (M ++ [x]) f := by
  funext c
  simp only [LeanHeap.setRc, LeanHeap.markRc, List.mem_append, List.mem_singleton]
  by_cases hc : c = x
  · subst hc; simp [hx, ho]
  · simp [hc]

/-- The worklist argument's invariant of a traversal state from `w`. -/
structure MarkInv (P : Int → Bool) (f : Int → Int) (H : LeanHeap) (w : Nat) (s : MarkWalk) :
    Prop where
  heap : s.heap = H.markRc s.done f
  nodup : s.done.Nodup
  sound : ∀ c ∈ s.done, MarkReach P H w c
  todo : ∀ x ∈ s.todo, x = w ∨ ∃ c ∈ s.done, ∃ o, H c = some o ∧ x ∈ o.2.markPushList
  closed : ∀ c ∈ s.done, ∀ o, H c = some o → ∀ b ∈ o.2.refs, ∀ ob, H b = some ob →
    P ob.1.rc = true → b ∈ s.done ∨ b ∈ s.todo
  root : ∀ o, H w = some o → P o.1.rc = true → w ∈ s.done ∨ w ∈ s.todo

theorem MarkInv.start : MarkInv P f H w (.start H w) where
  heap := LeanHeap.markRc_nil.symm
  nodup := List.nodup_nil
  sound := fun _ h => by cases h
  todo := fun x hx => .inl (List.mem_singleton.mp hx)
  closed := fun _ h => by cases h
  root := fun _ _ _ => .inr (List.mem_singleton_self w)

/-- A word popped whose count, read in the state, fails the test: it is
written already, or fails it in `H`. -/
theorem MarkInv.not_done {s : MarkWalk} (hPf : ∀ rc, P rc = true → P (f rc) = false)
    (hI : MarkInv P f H w s) {x : Nat} {o : Obj} (ho : s.heap x = some o) (hp : P o.1.rc = true) :
    x ∉ s.done ∧ H x = some o := by
  have hnd : x ∉ s.done := fun hx => by
    obtain ⟨o₀, h₀, hp₀⟩ := (hI.sound x hx).live
    rw [hI.heap, LeanHeap.markRc_of_mem hx h₀] at ho
    cases ho
    rw [hPf _ hp₀] at hp; cases hp
  refine ⟨hnd, ?_⟩
  rw [hI.heap, LeanHeap.markRc_of_not_mem hnd] at ho; exact ho

/-- The invariant is kept by every iteration, given a root that is no
tagged scalar with an object. -/
theorem MarkInv.step {s t : MarkWalk} (hPf : ∀ rc, P rc = true → P (f rc) = false)
    (hw : IsScalar w → H w = none) (hI : MarkInv P f H w s) (hs : MarkStep P f s t) :
    MarkInv P f H w t := by
  cases hs with
  | @skip x rest he hsk =>
    -- the popped word, if an object the test accepts, is written already
    have hpop : ∀ b ob, H b = some ob → P ob.1.rc = true → ¬ IsScalar b → b = x → b ∈ s.done := by
      intro b ob hob hpb hbs hbx
      subst hbx
      rcases hsk with hsc | ⟨o', ho', hp'⟩
      · exact absurd hsc hbs
      · refine Classical.byContradiction fun hbd => ?_
        rw [hI.heap, LeanHeap.markRc_of_not_mem hbd, hob] at ho'
        cases ho'; rw [hpb] at hp'; cases hp'
    have keep : ∀ b ob, H b = some ob → P ob.1.rc = true → ¬ IsScalar b →
        b ∈ s.done ∨ b ∈ s.todo → b ∈ s.done ∨ b ∈ rest := by
      intro b ob hob hpb hbs hb
      rcases hb with hb | hb
      · exact .inl hb
      rw [he] at hb
      rcases List.mem_cons.mp hb with hb | hb
      · exact .inl (hpop b ob hob hpb hbs hb)
      · exact .inr hb
    exact ⟨hI.heap, hI.nodup, hI.sound, fun y hy => hI.todo y (he ▸ List.mem_cons_of_mem _ hy),
      fun c hc o ho b hb ob hob hpb => keep b ob hob hpb (ObjBody.mem_refs_iff.mp hb).2
        (hI.closed c hc o ho b hb ob hob hpb),
      fun o ho hp => keep w o ho hp (fun hsc => by rw [hw hsc] at ho; cases ho) (hI.root o ho hp)⟩
  | @mark x rest o he hx ho hp =>
    obtain ⟨hnd, hHx⟩ := hI.not_done hPf ho hp
    obtain ⟨e1, e2, e3⟩ := MarkWalk.foldl_push o.2.markPushList
      { s with heap := s.heap.setRc x (f o.1.rc), todo := rest, done := s.done ++ [x] }
    have hreach : MarkReach P H w x := by
      rcases hI.todo x (he ▸ List.mem_cons_self) with rfl | ⟨c, hc, oc, hoc, hxc⟩
      · exact .root hHx hp
      · exact .child (hI.sound c hc) hoc (ObjBody.mem_refs_iff.mpr ⟨hxc, hx⟩) hHx hp
    have hdone : ∀ b, b ∈ s.done ∨ b ∈ s.todo →
        b ∈ s.done ++ [x] ∨ b ∈ o.2.markPushList.reverse ++ rest := by
      intro b hb
      rcases hb with hb | hb
      · exact .inl (List.mem_append_left _ hb)
      rw [he] at hb
      rcases List.mem_cons.mp hb with hb | hb
      · rw [hb]; exact .inl (List.mem_append_right _ (List.mem_singleton_self x))
      · exact .inr (List.mem_append_right _ hb)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [e1, e2]; simp only; rw [hI.heap, LeanHeap.setRc_markRc hnd hHx]
    · rw [e2]
      exact List.nodup_append.mpr ⟨hI.nodup, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, by
        simp only [List.mem_singleton]
        first
          | exact fun a ha b hb e => hnd (hb ▸ e ▸ ha)
          | exact fun a ha hb => hnd (hb ▸ ha)
          | (intro a ha b hb; subst hb; exact fun e => hnd (e ▸ ha))⟩
    · intro c hc
      rw [e2] at hc
      rcases List.mem_append.mp hc with hc | hc
      · exact hI.sound c hc
      · rw [List.mem_singleton.mp hc]; exact hreach
    · intro y hy
      rw [e3] at hy
      rw [e2]
      rcases List.mem_append.mp hy with hy | hy
      · exact .inr ⟨x, List.mem_append_right _ (List.mem_singleton_self x), o, hHx,
          List.mem_reverse.mp hy⟩
      · rcases hI.todo y (he ▸ List.mem_cons_of_mem _ hy) with h | ⟨c, hc, oc, hoc, hyc⟩
        · exact .inl h
        · exact .inr ⟨c, List.mem_append_left _ hc, oc, hoc, hyc⟩
    · intro c hc oc hoc b hb ob hob hpb
      rw [e2] at hc ⊢; rw [e3]
      rcases List.mem_append.mp hc with hc | hc
      · exact hdone b (hI.closed c hc oc hoc b hb ob hob hpb)
      · rw [List.mem_singleton.mp hc, hHx] at hoc
        cases hoc
        exact .inr (List.mem_append_left _ (List.mem_reverse.mpr (ObjBody.mem_refs_iff.mp hb).1))
    · intro o' ho' hp'
      rw [e2, e3]
      exact hdone w (hI.root o' ho' hp')

theorem MarkInv.run {s t : MarkWalk} (hPf : ∀ rc, P rc = true → P (f rc) = false)
    (hw : IsScalar w → H w = none) (hI : MarkInv P f H w s) (hr : MarkRun P f s t) :
    MarkInv P f H w t := by
  induction hr with
  | refl => exact hI
  | step hs _ ih => exact ih (hI.step hPf hw hs)

/-- Every state a run from the start reaches has the counts of exactly
the objects written so far marked: a failed growth request leaves the
heap `LeanHeap.markRc` of `done`. -/
theorem MarkRun.heap_eq {t : MarkWalk} (hPf : ∀ rc, P rc = true → P (f rc) = false)
    (hw : IsScalar w → H w = none) (hr : MarkRun P f (.start H w) t) :
    t.heap = H.markRc t.done f ∧ t.done.Nodup ∧ ∀ c ∈ t.done, MarkReach P H w c :=
  have hI := MarkInv.start.run hPf hw hr
  ⟨hI.heap, hI.nodup, hI.sound⟩

/-- A run of the traversal to an empty worklist has written exactly the
objects of a `MarkSet`, and its heap is the contract's. -/
theorem MarkRun.complete {t : MarkWalk} (hPf : ∀ rc, P rc = true → P (f rc) = false)
    (hw : IsScalar w → H w = none) (hr : MarkRun P f (.start H w) t) (he : t.todo = []) :
    MarkSet P H w t.done ∧ t.heap = H.markRc t.done f := by
  have hI := MarkInv.start.run hPf hw hr
  refine ⟨⟨hI.nodup, hI.sound, fun o ho hp => ?_, fun c hc o ho b hb ob hob hpb => ?_⟩, hI.heap⟩
  · rcases hI.root o ho hp with h | h
    · exact h
    · rw [he] at h; cases h
  · rcases hI.closed c hc o ho b hb ob hob hpb with h | h
    · exact h
    · rw [he] at h; cases h

/-- An iteration exists from every state with a word on its worklist,
on a closed heap from a root that is a tagged scalar or an object; it
writes one more object, or pops a word and writes none. -/
theorem MarkInv.progress {s : MarkWalk} (hcl : H.Closed) (hw : IsScalar w ∨ H.Live w)
    (hI : MarkInv P f H w s) {x : Nat} {rest : List Nat} (he : s.todo = x :: rest) :
    ∃ t, MarkStep P f s t ∧ (t.done.length = s.done.length + 1 ∨
      (t.done = s.done ∧ t.todo.length < s.todo.length)) := by
  by_cases hx : IsScalar x
  · exact ⟨_, .skip he (.inl hx), .inr ⟨rfl, by rw [he]; simp⟩⟩
  have hl : H.Live x := by
    rcases hI.todo x (he ▸ List.mem_cons_self) with rfl | ⟨c, -, oc, hoc, hxc⟩
    · exact hw.resolve_left hx
    · exact hcl c oc hoc x (ObjBody.mem_refs_iff.mpr ⟨hxc, hx⟩)
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp (hI.heap ▸ LeanHeap.markRc_live.mpr hl :
    (s.heap x).isSome)
  cases hp : P o.1.rc
  · exact ⟨_, .skip he (.inr ⟨o, ho, hp⟩), .inr ⟨rfl, by rw [he]; simp⟩⟩
  · refine ⟨_, .mark he hx ho hp, .inl ?_⟩
    rw [(MarkWalk.foldl_push _ _).2.1]; simp

/-- When every growth request succeeds, the traversal terminates: on a
closed heap with a finite support, from a root that is a tagged scalar
or an object, some run reaches an empty worklist. -/
theorem markRun_terminates {S : List Nat} (hPf : ∀ rc, P rc = true → P (f rc) = false)
    (hcl : H.Closed) (hS : Support H S) (hw : IsScalar w ∨ H.Live w)
    (hw' : IsScalar w → H w = none) :
    ∃ t, MarkRun P f (.start H w) t ∧ t.todo = [] := by
  -- the written objects are live and distinct, so at most `S.length`
  have hbound : ∀ s, MarkInv P f H w s → s.done.length ≤ S.length := fun s hI =>
    List.Nodup.length_le_of_subset hI.nodup fun c hc => by
      obtain ⟨o, ho, -⟩ := (hI.sound c hc).live
      exact hS.2 c (by simp [ho])
  have main : ∀ n m s, S.length - s.done.length = n → s.todo.length = m → MarkInv P f H w s →
      ∃ t, MarkRun P f s t ∧ t.todo = [] := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ihn =>
      intro m
      induction m using Nat.strongRecOn with
      | ind m ihm =>
        intro s hn hm hI
        cases ht : s.todo with
        | nil => exact ⟨s, .refl s, ht⟩
        | cons x rest =>
          obtain ⟨t, hst, hd⟩ := hI.progress hcl hw ht
          have hIt := hI.step hPf hw' hst
          have hb := hbound t hIt
          rcases hd with hd | ⟨hd, hl⟩
          · obtain ⟨u, hu, he⟩ := ihn (S.length - t.done.length) (by omega) _ t rfl rfl hIt
            exact ⟨u, .step hst hu, he⟩
          · obtain ⟨u, hu, he⟩ := ihm t.todo.length (by omega) t (by rw [hd]; exact hn) rfl hIt
            exact ⟨u, .step hst hu, he⟩
  exact main _ _ _ rfl rfl MarkInv.start

/-- The traversal's end on the contracts' domain, for either test: it
terminates, and every run of it to an empty worklist (all of them end at
the same state, `MarkRun.to_end`) has the heap `LeanHeap.markRc` of any
`MarkSet`. -/
theorem markRun_end {A : AddrProfile} {rd : ByteReader} (hPf : ∀ rc, P rc = true → P (f rc) = false)
    (hE : Encodes A H rd) (hw : IsScalar w ∨ H.Live w) :
    (∃ t, MarkRun P f (.start H w) t ∧ t.todo = []) ∧
      ∀ t, MarkRun P f (.start H w) t → t.todo = [] → ∀ M, MarkSet P H w M →
        t.heap = H.markRc M f ∧ t.done.Perm M := by
  have hw' : IsScalar w → H w = none := fun hsc => by
    cases hH : H w with
    | none => rfl
    | some o =>
      have := (hE.1 w o hH).1.2.1
      simp only [IsScalar] at hsc; omega
  obtain ⟨S, hS⟩ := hE.support
  refine ⟨markRun_terminates hPf hE.2.1 hS hw hw', fun t hr he M hM => ?_⟩
  obtain ⟨hMt, hh⟩ := MarkRun.complete hPf hw' hr he
  exact ⟨hh.trans (LeanHeap.markRc_congr (hMt.mem_iff hM)), hMt.perm hM⟩

end WalkEnd

/-! ## The view stays consistent -/

/-- Rewriting the counts of objects of the heap keeps the view
consistent, when each new count is a 32-bit one. -/
theorem AllocView.WF.markWrites {M : List Nat} {f : Int → Int} {V V' : AllocView}
    {rd rd' : ByteReader} (hV : V.WF A rd) (hM : ∀ c ∈ M, V.heap.Live c)
    (hf : ∀ c ∈ M, ∀ o, V.heap c = some o → RcRange (f o.1.rc))
    (h : MarkWrites M f V rd V' rd') : V'.WF A rd' := by
  obtain ⟨rfl, hw, hrc⟩ := h
  obtain ⟨hE, hnd, hb, hbnd, hblive, hW⟩ := hV
  -- a byte of an object's extent from its fifth on is apart from every
  -- marked count
  have hother : ∀ a o x, V.heap a = some o → a + 4 ≤ x → x < a + o.extent →
      ∀ c ∈ M, x < c ∨ c + 4 ≤ x := by
    intro a o x ha h1 h2 c hc
    by_cases hca : c = a
    · subst hca; omega
    · obtain ⟨oc, hoc⟩ : ∃ oc, V.heap c = some oc := by
        have := hM c hc; simp only [LeanHeap.Live, Option.isSome_iff_exists] at this; exact this
      have := Obj.extent_ge (hE.objAt hoc).2.1
      rcases hE.2.2 a c o oc ha hoc (Ne.symm hca) with h3 | h3 <;> omega
  -- and an unmarked object is apart from them all
  have hunm : ∀ a o x, V.heap a = some o → a ∉ M → a ≤ x → x < a + o.extent →
      ∀ c ∈ M, x < c ∨ c + 4 ≤ x := by
    intro a o x ha haM h1 h2 c hc
    have hca : c ≠ a := fun e => haM (e ▸ hc)
    obtain ⟨oc, hoc⟩ : ∃ oc, V.heap c = some oc := by
      have := hM c hc; simp only [LeanHeap.Live, Option.isSome_iff_exists] at this; exact this
    have := Obj.extent_ge (hE.objAt hoc).2.1
    rcases hE.2.2 a c o oc ha hoc (Ne.symm hca) with h3 | h3 <;> omega
  refine ⟨⟨fun c o' h => ?_, fun c o' h x hx => ?_, fun c d oc od hc hd' hne => ?_⟩, hnd,
    fun p hp => ?_, hbnd, fun b hbm => (hblive b hbm).of_sub (fun o h => ?_) (fun c o' h => ?_)
      (fun _ h => h), hW.of_eq_above fun x hx => hw x fun c hc => .inr (by
        obtain ⟨oc, hoc⟩ : ∃ oc, V.heap c = some oc := by
          have := hM c hc; simp only [LeanHeap.Live, Option.isSome_iff_exists] at this; exact this
        have := (hE.objAt hoc).1.2.2
        have := Obj.extent_ge (hE.objAt hoc).2.1
        omega)⟩
  · simp only at h
    by_cases hcM : c ∈ M
    · obtain ⟨⟨hd, b⟩, h0, -⟩ := LeanHeap.markRc_some h
      rw [LeanHeap.markRc_of_mem hcM h0] at h; cases h
      exact (hE.objAt h0).withRc (hf c hcM _ h0) (hrc c hcM _ h0)
        fun x h1 h2 => hw x (hother c _ x h0 h1 h2)
    · rw [LeanHeap.markRc_of_not_mem hcM] at h
      exact (hE.objAt h).frame fun x h1 h2 => hw x (hunm c o' x h hcM h1 h2)
  · obtain ⟨o, h0, hb0, -⟩ := LeanHeap.markRc_some h
    rw [hb0] at hx
    exact LeanHeap.markRc_live.mpr (hE.2.1 c o h0 x hx)
  · obtain ⟨oc₀, hc₀, ec⟩ := LeanHeap.markRc_extent hc
    obtain ⟨od₀, hd₀, ed⟩ := LeanHeap.markRc_extent hd'
    rw [ec, ed]; exact hE.2.2 c d oc₀ od₀ hc₀ hd₀ hne
  · obtain ⟨h0, hok, hpH, hpP⟩ := hb p hp
    refine ⟨h0, hok, fun c oc hc => ?_, hpP⟩
    obtain ⟨oc₀, hc₀, ec⟩ := LeanHeap.markRc_extent hc
    rw [ec]; exact hpH c oc₀ hc₀
  · by_cases hcM : b.1 ∈ M
    · exact ⟨({ o.1 with rc := f o.1.rc }, o.2), LeanHeap.markRc_of_mem hcM h,
        Obj.extent_setRc _ _ _⟩
    · exact ⟨o, by simp only; rw [LeanHeap.markRc_of_not_mem hcM]; exact h, rfl⟩
  · exact LeanHeap.markRc_extent h

/-! ## The contracts' facts -/

section Contracts

variable {V V' : AllocView} {rd rd' : ByteReader} {w : Nat}

/-- A return is described by the `MarkSet`'s writes. -/
theorem MarkResults.ok_iff {P : Int → Bool} {f : Int → Int} :
    (∃ r, MarkResults P f w V rd r ∧ r.uncaught = .ok (V', rd')) ↔
      ∃ M, MarkSet P V.heap w M ∧ MarkWrites M f V rd V' rd' := by
  constructor
  · rintro ⟨r, hr, he⟩
    cases r with
    | ret V₁ rd₁ =>
      simp only [MarkResult.uncaught, Outcome.ok.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he; exact hr
    | failed => cases he
  · intro h; exact ⟨.ret V' rd', h, rfl⟩

theorem MarkMt.ok (h : MarkMt w V rd (.ok (V', rd'))) :
    ∃ M, MarkSet isUnshared V.heap w M ∧ MarkWrites M markMtRc V rd V' rd' :=
  MarkResults.ok_iff.mp h

theorem MarkMt.of_ok (h : ∃ M, MarkSet isUnshared V.heap w M ∧ MarkWrites M markMtRc V rd V' rd') :
    MarkMt w V rd (.ok (V', rd')) :=
  MarkResults.ok_iff.mpr h

theorem MarkPersistent.ok (h : MarkPersistent w V rd (.ok (V', rd'))) :
    ∃ M, MarkSet hasRc V.heap w M ∧ MarkWrites M (fun _ => 0) V rd V' rd' :=
  MarkResults.ok_iff.mp h

theorem MarkPersistent.of_ok
    (h : ∃ M, MarkSet hasRc V.heap w M ∧ MarkWrites M (fun _ => 0) V rd V' rd') :
    MarkPersistent w V rd (.ok (V', rd')) :=
  MarkResults.ok_iff.mpr h

theorem markMtRc_range {rc : Int} (h : RcRange rc) : RcRange (markMtRc rc) := by
  unfold markMtRc
  split <;> simp only [RcRange, Layout.intMin, Layout.intMax, Layout.rcSticky,
    Layout.rcStickyDrop] at * <;> omega

/-- A count in `lean_mark_mt`'s domain (single-threaded, negating above
the sticky band) becomes the multi-threaded count of as many
references. -/
theorem markMtRc_logical {rc : Int} (h0 : 0 < rc) (h1 : Layout.rcStickyDrop < -rc) :
    markMtRc rc = -rc ∧ (rcKind (markMtRc rc)).logical = (rcKind rc).logical ∧
      (rcKind rc).logical = some rc.toNat ∧ rawCount (markMtRc rc) = rawCount rc := by
  have hm : markMtRc rc = -rc := by
    unfold markMtRc; split
    · omega
    · rfl
  have hst : (rcKind rc).logical = some rc.toNat := rcKind_logical_iff.mpr (.inl ⟨h0, by omega⟩)
  have hmt : (rcKind (-rc)).logical = some rc.toNat :=
    rcKind_logical_iff.mpr (.inr ⟨by omega, h1, by omega⟩)
  refine ⟨hm, by rw [hm, hmt, hst], hst, ?_⟩
  rw [hm, rawCount_pos h0, rawCount_neg (by omega) (by
    simp only [Layout.rcStickyDrop, Layout.rcStuckSt, Layout.intMin, Layout.rcIncMax] at *; omega)]
  congr 1; omega

/-- A reset count becomes `LEAN_RC_STICKY`. -/
theorem markMtRc_of_resets {rc : Int} (h : markMtResets rc = true) : markMtRc rc = Layout.rcSticky := by
  simp only [markMtResets, Bool.or_eq_true, decide_eq_true_eq] at h
  simp [markMtRc, h]

/-- An unshared count that is not reset is single-threaded and negates
above the sticky band. -/
theorem markMtRc_not_resets {rc : Int} (hu : isUnshared rc = true) (h : markMtResets rc = false) :
    0 < rc ∧ Layout.rcStickyDrop < -rc := by
  simp only [markMtResets, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
  simp only [isUnshared, Bool.or_eq_true, decide_eq_true_eq] at hu
  simp only [Layout.rcStickyDrop, Layout.rcStuckSt, Layout.intMin, Layout.rcIncMax] at h hu ⊢
  omega

/-- `LEAN_RC_STICKY` is frozen: no logical count. -/
theorem rcKind_rcSticky_logical : (rcKind Layout.rcSticky).logical = none := by decide

/-- The global invariant reads `LEAN_RC_STICKY` as `0x70000000`. -/
theorem rawCount_rcSticky : rawCount Layout.rcSticky = some 0x70000000 := by decide

/-- `LEAN_RC_STICKY` is not unshared: no later `lean_mark_mt` marks it. -/
theorem isUnshared_rcSticky : isUnshared Layout.rcSticky = false := by decide

/-- Every count `lean_mark_mt` writes is shared: not unshared. -/
theorem isUnshared_markMtRc {rc : Int} (hu : isUnshared rc = true) :
    isUnshared (markMtRc rc) = false := by
  cases hr : markMtResets rc
  · obtain ⟨h1, h2⟩ := markMtRc_not_resets hu hr
    rw [(markMtRc_logical h1 h2).1]
    have hns : ¬ -rc ≤ Layout.rcStuckSt := by
      simp only [Layout.rcStickyDrop, Layout.rcStuckSt, Layout.intMin, Layout.rcIncMax] at h2 ⊢
      omega
    simp [isUnshared, hns]
    omega
  · rw [markMtRc_of_resets hr]; exact isUnshared_rcSticky

/-- `lean_mark_mt` keeps the view consistent. -/
theorem MarkMt.wf (hV : V.WF A rd) (h : MarkMt w V rd (.ok (V', rd'))) : V'.WF A rd' := by
  obtain ⟨M, hM, hw⟩ := h.ok
  exact hV.markWrites (fun c hc => by obtain ⟨o, ho, -⟩ := hM.live hc; simp [LeanHeap.Live, ho])
    (fun c _ o ho => markMtRc_range (Obj.rcRange (hV.1.objAt ho).2.1)) hw

/-- `lean_mark_persistent` keeps the view consistent. -/
theorem MarkPersistent.wf (hV : V.WF A rd) (h : MarkPersistent w V rd (.ok (V', rd'))) :
    V'.WF A rd' := by
  obtain ⟨M, hM, hw⟩ := h.ok
  exact hV.markWrites (fun c hc => by obtain ⟨o, ho, -⟩ := hM.live hc; simp [LeanHeap.Live, ho])
    (fun _ _ _ _ => by simp [RcRange, Layout.intMin, Layout.intMax]) hw

/-- A value read from the heap before a marking is read, from the same
address, after it: the heap after is a heap for the new bytes with the
same representations. -/
theorem MarkWrites.valueAt {M : List Nat} {f : Int → Int} {α : Type} [LeanRepr α]
    [LeanRepr.Local α] (hV : V.WF A rd) (hM : ∀ c ∈ M, V.heap.Live c)
    (hf : ∀ c ∈ M, ∀ o, V.heap c = some o → RcRange (f o.1.rc))
    (h : MarkWrites M f V rd V' rd') {x : α} {p : Nat} (hx : LeanRepr.boxed V.heap x p) :
    ValueAt A rd' p x ∧ LeanRepr.boxed V'.heap x p := by
  have hV' := hV.markWrites hM hf h
  have hb : LeanRepr.boxed V'.heap x p := by rw [h.1]; exact LeanRepr.Local.markRc hx
  exact ⟨⟨V'.heap, hV'.1.toView, hb⟩, hb⟩

/-- `lean_mark_mt` keeps every value. -/
theorem MarkMt.valueAt {α : Type} [LeanRepr α] [LeanRepr.Local α] (hV : V.WF A rd)
    (h : MarkMt w V rd (.ok (V', rd'))) {x : α} {p : Nat} (hx : LeanRepr.boxed V.heap x p) :
    ValueAt A rd' p x ∧ LeanRepr.boxed V'.heap x p := by
  obtain ⟨M, hM, hw⟩ := h.ok
  exact hw.valueAt hV (fun c hc => by obtain ⟨o, ho, -⟩ := hM.live hc; simp [LeanHeap.Live, ho])
    (fun c _ o ho => markMtRc_range (Obj.rcRange (hV.1.objAt ho).2.1)) hx

/-- `lean_mark_persistent` keeps every value. -/
theorem MarkPersistent.valueAt {α : Type} [LeanRepr α] [LeanRepr.Local α] (hV : V.WF A rd)
    (h : MarkPersistent w V rd (.ok (V', rd'))) {x : α} {p : Nat} (hx : LeanRepr.boxed V.heap x p) :
    ValueAt A rd' p x ∧ LeanRepr.boxed V'.heap x p := by
  obtain ⟨M, hM, hw⟩ := h.ok
  exact hw.valueAt hV (fun c hc => by obtain ⟨o, ho, -⟩ := hM.live hc; simp [LeanHeap.Live, ho])
    (fun _ _ _ _ => by simp [RcRange, Layout.intMin, Layout.intMax]) hx

/-- `lean_mark_mt` keeps `RCSoundMT`: a count it does not reset becomes
a multi-threaded count of as many references, a count it resets becomes
frozen (`LEAN_RC_STICKY`, no logical count, which `RCSoundMT` does not
read), and the references in the heap do not change. -/
theorem MarkMt.rcSoundMT {ext : Nat → Nat} (hS : RCSoundMT V.heap ext)
    (h : MarkMt w V rd (.ok (V', rd'))) : RCSoundMT V'.heap ext := by
  obtain ⟨M, hM, rfl, -⟩ := h.ok
  obtain ⟨S, hSup, hc⟩ := hS
  refine ⟨S, hSup.markRc, fun a o' n ha hn => ?_⟩
  obtain ⟨o, h0, -, -, -, -, hrc⟩ := LeanHeap.markRc_some ha
  rw [edgesFrom_markRc]
  refine hc a o n h0 ?_
  rw [hrc] at hn
  split at hn
  · next haM =>
    obtain ⟨o₀, h₀, hu⟩ := hM.live haM
    rw [h0] at h₀; cases h₀
    cases hr : markMtResets o.1.rc
    · obtain ⟨h1, h2⟩ := markMtRc_not_resets hu hr
      rw [(markMtRc_logical h1 h2).2.1] at hn; exact hn
    · rw [markMtRc_of_resets hr, rcKind_rcSticky_logical] at hn; cases hn
  · exact hn

/-- In its domain, `lean_mark_mt` makes every count it marks the
multi-threaded count of exactly the references to the object, in the
heap and held outside it: the marked region is `RCSoundMT` with no
slack. -/
theorem MarkMt.exact {ext : Nat → Nat} (hpre : MarkMtInBand ext w V)
    (h : MarkMt w V rd (.ok (V', rd'))) :
    ∃ M S, MarkSet isUnshared V.heap w M ∧ Support V'.heap S ∧ ∀ c ∈ M, ∃ o' n,
      V'.heap c = some o' ∧ (rcKind o'.1.rc).logical = some n ∧ o'.1.rc < 0 ∧
      (n : Int) = edgesFrom V'.heap S c + ext c := by
  obtain ⟨M, hM, rfl, -⟩ := h.ok
  obtain ⟨S, hSup, hc⟩ := hpre
  refine ⟨M, S, hM, hSup.markRc, fun c hcM => ?_⟩
  obtain ⟨o, ho, -⟩ := hM.live hcM
  obtain ⟨h1, h2, he⟩ := hc M hM c hcM o ho
  obtain ⟨hm, hl, hst, -⟩ := markMtRc_logical h1 h2
  refine ⟨_, o.1.rc.toNat, LeanHeap.markRc_of_mem hcM ho, by simp only; rw [hl, hst], ?_, ?_⟩
  · simp only; rw [hm]; omega
  · rw [edgesFrom_markRc]; omega

/-- After a marking, a reference from a marked object to a live object
is to one whose count satisfies `Q`, when `Q` holds of every count the
marking writes and of every count it does not mark: an unmarked target
fails `P`, by closure. -/
theorem MarkSet.refs_markRc {P : Int → Bool} {H : LeanHeap} {r : Nat} {M : List Nat}
    {f : Int → Int} (hM : MarkSet P H r M) {Q : Int → Prop}
    (hf : ∀ c ∈ M, ∀ o, H c = some o → Q (f o.1.rc)) (hP : ∀ rc, P rc = false → Q rc)
    {c : Nat} (hc : c ∈ M) {o' : Obj} (ho' : H.markRc M f c = some o') {b : Nat}
    (hb : b ∈ o'.2.refs) (hl : H.Live b) : ∃ ob, H.markRc M f b = some ob ∧ Q ob.1.rc := by
  obtain ⟨o, ho, hbo, -⟩ := LeanHeap.markRc_some ho'
  rw [hbo] at hb
  obtain ⟨ob, hob⟩ := Option.isSome_iff_exists.mp hl
  by_cases hbM : b ∈ M
  · exact ⟨_, LeanHeap.markRc_of_mem hbM hob, hf b hbM ob hob⟩
  · refine ⟨ob, by rw [LeanHeap.markRc_of_not_mem hbM, hob], hP _ ?_⟩
    cases hp : P ob.1.rc
    · rfl
    · exact absurd (hM.closed c hc o ho b hb ob hob hp) hbM

/-- A marking keeps the global invariant when no count it writes to an
object outside `D` reads as a raw count other than its old one: every
count equation is kept, and nothing about references changes. -/
theorem GlobalCount.markRc {H : LeanHeap} {held : Nat → Nat} {L : List InFlight} {D : List Nat}
    (h : GlobalCount H held L D) {M : List Nat} {f : Int → Int}
    (hf : ∀ c ∈ M, c ∉ D → ∀ o n, H c = some o → rawCount (f o.1.rc) = some n →
      rawCount o.1.rc = some n) :
    GlobalCount (H.markRc M f) held L D := by
  obtain ⟨S, hS, hc, hnd, hDl, hU, hst⟩ := h
  refine ⟨S, hS.markRc, fun a o' n ha haD hn => ?_, hnd,
    fun a haD => LeanHeap.markRc_live.mpr (hDl a haD), fun a ha => ?_, fun src a => ?_⟩
  · obtain ⟨o, h0, -, -, -, -, hrc⟩ := LeanHeap.markRc_some ha
    rw [edgesFrom_markRc]
    rw [hrc] at hn
    split at hn
    · next haM => exact hc a o n h0 haD (hf a haM haD o n h0 hn)
    · exact hc a o n h0 haD hn
  · exact (hU a (ha.imp id LeanHeap.markRc_none.mp)).markRc
  · rw [refsCount_markRc]; exact hst src a

/-! ### The resets and the global count

`GlobalCount` is a condition on every object's count, so a reset breaks
it unless the ledger accounts for it: the reset object's raw count
becomes `0x70000000` (`rawCount_rcSticky`; an overflowed count, not read
before, is read from then on), whatever its references are
(`GlobalCount.markMt_iff`). The ledger records the difference as one
lasting correction per reset object (`markResetLedger`): a `reset` entry
whose weight is the frozen count less the references, positive when the
count overstates them (which only leaks), negative when it undercounts
them (`Undercounts`, which binds the drops pending, as a skipped
increment does). A reset acquires and releases nothing, so the entry is
no skipped operation. A frozen count is never freed while `Headroom`
holds (`Headroom.commitDec_frozen`), and `lean_mark_mt` keeps `Headroom`
within the bounds after each write (`Headroom.markMt`). -/

/-- How far `LEAN_RC_STICKY`, read as `0x70000000`, is above the
references to `c`: from the heap over `S`, held, and the ledger `L`'s
corrections. -/
def resetGap (H : LeanHeap) (S : List Nat) (held : Nat → Nat) (L : List InFlight) (c : Nat) : Int :=
  0x70000000 - (edgesFrom H S c + held c + ledgerAt L c)

/-- The corrections for every count `lean_mark_mt` resets among the
marked objects `M` (`markMtResets`), in `M`'s order: for each, one
`reset` entry of its `resetGap`, when that is not zero. -/
def markResetLedger (H : LeanHeap) (S : List Nat) (held : Nat → Nat) (L : List InFlight)
    (M : List Nat) : List InFlight :=
  M.filterMap fun c =>
    if (H c).any (markMtResets ·.1.rc) ∧ resetGap H S held L c ≠ 0 then
      some (.reset c (resetGap H S held L c))
    else none

section ResetLedger

variable {H : LeanHeap} {S : List Nat} {held : Nat → Nat} {L : List InFlight}

theorem markResetLedger_mem {M : List Nat} {x : InFlight} (hx : x ∈ markResetLedger H S held L M) :
    ∃ c ∈ M, (H c).any (markMtResets ·.1.rc) = true ∧ resetGap H S held L c ≠ 0 ∧
      x = .reset c (resetGap H S held L c) := by
  obtain ⟨c, hc, hx⟩ := List.mem_filterMap.mp hx
  split at hx
  · next hr => cases hx; exact ⟨c, hc, hr.1, hr.2, rfl⟩
  · cases hx

theorem markResetLedger_target {M : List Nat} {x : InFlight}
    (hx : x ∈ markResetLedger H S held L M) : x.target ∈ M ∧ x.src = none := by
  obtain ⟨c, hc, -, -, rfl⟩ := markResetLedger_mem hx; exact ⟨hc, rfl⟩

/-- The ledger's correction at `a`: the difference, for a reset marked
object, and none otherwise. -/
theorem ledgerAt_markResetLedger {M : List Nat} (hnd : M.Nodup) (a : Nat) :
    ledgerAt (markResetLedger H S held L M) a =
      if a ∈ M ∧ (H a).any (markMtResets ·.1.rc) = true then resetGap H S held L a else 0 := by
  induction M with
  | nil => simp [markResetLedger, ledgerAt_nil]
  | cons c M ih =>
    obtain ⟨hcM, hnd⟩ := List.nodup_cons.mp hnd
    have hrest : markResetLedger H S held L (c :: M) =
        (if (H c).any (markMtResets ·.1.rc) ∧ resetGap H S held L c ≠ 0 then
          [InFlight.reset c (resetGap H S held L c)] else []) ++ markResetLedger H S held L M := by
      simp only [markResetLedger, List.filterMap_cons]
      by_cases hc : (H c).any (markMtResets ·.1.rc) = true ∧ resetGap H S held L c ≠ 0
      · simp [hc]
      · simp [hc]
    rw [hrest, ledgerAt_append, ih hnd]
    by_cases hca : c = a
    · subst hca
      by_cases hr : (H c).any (markMtResets ·.1.rc) = true
      · by_cases hg : resetGap H S held L c = 0
        · simp [hr, hg, hcM, ledgerAt_nil]
        · simp [hr, hg, hcM, ledgerAt_cons, ledgerAt_nil, InFlight.target, InFlight.weight]
      · simp [hr, hcM, ledgerAt_nil]
    · have h0 : ledgerAt (if (H c).any (markMtResets ·.1.rc) ∧ resetGap H S held L c ≠ 0 then
          [InFlight.reset c (resetGap H S held L c)] else []) a = 0 := by
        split
        · simp [ledgerAt_cons, ledgerAt_nil, InFlight.target, hca]
        · rfl
      rw [h0]
      simp [Ne.symm hca]

/-- One marked object, reset, its count `d` away from its references:
one entry. -/
theorem markResetLedger_single {c : Nat} {o : Obj} {d : Int} (ho : H c = some o)
    (hr : markMtResets o.1.rc = true) (hd : resetGap H S held L c = d) (h0 : d ≠ 0) :
    markResetLedger H S held L [c] = [.reset c d] := by
  subst hd; simp [markResetLedger, ho, hr, h0]

/-- With no reset among the marked objects, there is no correction. -/
theorem markResetLedger_eq_nil {M : List Nat}
    (h : ∀ c ∈ M, ∀ o, H c = some o → markMtResets o.1.rc = false) :
    markResetLedger H S held L M = [] := by
  refine List.filterMap_eq_nil_iff.mpr fun c hc => ?_
  split
  · next hr =>
    cases hH : H c with
    | none => simp [hH] at hr
    | some o => simp [hH, h c hc o hH] at hr
  · rfl

/-- The corrections add no undercount to an object that is not a reset
marked one. -/
theorem undercounts_markResetLedger {M : List Nat} {a : Nat}
    (h : Undercounts (L ++ markResetLedger H S held L M) a)
    (ha : a ∉ M ∨ ∀ o, H a = some o → markMtResets o.1.rc = false) : Undercounts L a := by
  have hE : ∀ x, x ∈ markResetLedger H S held L M → x.target = a → False := fun x hx e => by
    obtain ⟨c, hc, hr, -, rfl⟩ := markResetLedger_mem hx
    simp only [InFlight.target] at e; subst e
    rcases ha with ha | ha
    · exact ha hc
    · cases hH : H c with
      | none => simp [hH] at hr
      | some o => simp [hH, ha o hH] at hr
  rcases h with h | ⟨d, hd, h⟩
  · rcases List.mem_append.mp h with h | h
    · exact .inl h
    · exact (hE _ h rfl).elim
  · rcases List.mem_append.mp h with h | h
    · exact .inr ⟨d, hd, h⟩
    · exact (hE _ h rfl).elim

end ResetLedger

/-- A marking keeps the global count with the corrections `E` added,
when each is about a marked live object outside `D` (and no `stale`
edge), and each marked object's new raw count is its references with
`L`'s and `E`'s corrections. -/
theorem GlobalCount.markRc_ledger {H : LeanHeap} {held : Nat → Nat} {L : List InFlight}
    {D : List Nat} (h : GlobalCount H held L D) {S : List Nat} (hS : Support H S) {M : List Nat}
    {f : Int → Int} {E : List InFlight}
    (hE : ∀ x ∈ E, x.target ∈ M ∧ x.target ∉ D ∧ H.Live x.target ∧ x.src = none)
    (hf : ∀ c ∈ M, c ∉ D → ∀ o n, H c = some o → rawCount (f o.1.rc) = some n →
      (n : Int) = edgesFrom H S c + held c + ledgerAt L c + ledgerAt E c) :
    GlobalCount (H.markRc M f) held (L ++ E) D := by
  have h' := h
  obtain ⟨S₀, hS₀, hc, hnd, hDl, hU, hst⟩ := h'
  have hEs : ∀ src a, E.count (.stale src a) = 0 := fun src a =>
    List.count_eq_zero_of_not_mem fun hx => by simpa [InFlight.src] using (hE _ hx).2.2.2
  refine ⟨S₀, hS₀.markRc, fun a o' n ha haD hn => ?_, hnd,
    fun a haD => LeanHeap.markRc_live.mpr (hDl a haD), fun a ha => ?_, fun src a => ?_⟩
  · obtain ⟨o, h0, -, -, -, -, hrc⟩ := LeanHeap.markRc_some ha
    rw [edgesFrom_markRc, ledgerAt_append, edgesFrom_support hS₀ hS]
    rw [hrc] at hn
    split at hn
    · next haM => have := hf a haM haD o n h0 hn; omega
    · next haM =>
      have hE0 : ledgerAt E a = 0 := ledgerAt_of_target_ne fun x hx e => haM (e ▸ (hE x hx).1)
      rw [h.count_eq hS h0 haD hn, hE0]; omega
  · have hUa := (hU a (ha.imp id LeanHeap.markRc_none.mp)).markRc (M := M) (f := f)
    refine ⟨hUa.1, fun x hx hxa => ?_, fun c oc hc' => ?_⟩
    · rcases List.mem_append.mp hx with hx | hx
      · exact hUa.2.1 x hx hxa
      · obtain ⟨-, hxD, hxl, -⟩ := hE x hx
        rw [hxa] at hxD hxl
        rcases ha with ha | ha
        · exact absurd ha hxD
        · have := LeanHeap.markRc_none.mp ha
          simp [LeanHeap.Live, this] at hxl
    · rw [List.count_append, hEs, Nat.add_zero]; exact hUa.2.2 c oc hc'
  · rw [List.count_append, hEs, Nat.add_zero, refsCount_markRc]; exact hst src a

/-- **When a reset breaks the global count.** Without corrections,
`lean_mark_mt`'s writes keep `GlobalCount` exactly when every reset
object it marks (outside the deletion worklist) has as many references,
with the ledger's corrections, as `LEAN_RC_STICKY` reads: `0x70000000`. -/
theorem GlobalCount.markMt_iff {H : LeanHeap} {held : Nat → Nat} {L : List InFlight}
    {D : List Nat} (h : GlobalCount H held L D) {S : List Nat} (hS : Support H S) {w : Nat}
    {M : List Nat} (hM : MarkSet isUnshared H w M) (hD : ∀ c ∈ M, c ∉ D) :
    GlobalCount (H.markRc M markMtRc) held L D ↔ ∀ c ∈ M, ∀ o, H c = some o →
      markMtResets o.1.rc = true → (0x70000000 : Int) = edgesFrom H S c + held c + ledgerAt L c := by
  constructor
  · intro h' c hc o ho hr
    obtain ⟨S', hS', hc', -⟩ := h'
    have := hc' c _ 0x70000000 (LeanHeap.markRc_of_mem hc ho) (hD c hc)
      (by simp only; rw [markMtRc_of_resets hr]; exact rawCount_rcSticky)
    have hS'H : Support H S' := ⟨hS'.1, fun a ha => hS'.2 a (LeanHeap.markRc_live.mpr ha)⟩
    rw [edgesFrom_markRc, edgesFrom_support hS'H hS] at this
    exact this
  · intro hr
    have := h.markRc_ledger hS (M := M) (f := markMtRc) (E := []) (fun _ h => by cases h)
      fun c hc hcD o n ho hn => by
        obtain ⟨o₀, h₀, hu⟩ := hM.live hc
        rw [ho] at h₀; cases h₀
        rw [ledgerAt_nil, Int.add_zero]
        cases hres : markMtResets o.1.rc
        · obtain ⟨h1, h2⟩ := markMtRc_not_resets hu hres
          rw [(markMtRc_logical h1 h2).2.2.2] at hn
          exact h.count_eq hS ho hcD hn
        · rw [markMtRc_of_resets hres, rawCount_rcSticky] at hn
          cases hn; exact hr c hc o ho hres
    simpa using this

/-- `GlobalInv.markMt`'s facts about the invariant alone, from no
premise on the bytes: the counts a marking writes, and what it links
to, are the heap's. -/
theorem GlobalInv.markMtInv {held : Nat → Nat} {L : List InFlight} {D : List Nat}
    (h : GlobalInv V held L D)
    (hq : ∀ M, MarkSet isUnshared V.heap w M → MarkQuiet V.heap D w M)
    {S : List Nat} (hS : Support V.heap S)
    (hm : MarkMt w V rd (.ok (V', rd'))) :
    ∃ M, MarkSet isUnshared V.heap w M ∧
      GlobalInv V' held (L ++ markResetLedger V.heap S held L M) D ∧
      ∀ c ∈ M, ∀ o', V'.heap c = some o' → ∀ b ∈ o'.2.refs, b ∉ D ∧
        ∃ ob, V'.heap b = some ob ∧ isUnshared ob.1.rc = false := by
  obtain ⟨M, hM, rfl, -⟩ := hm.ok
  refine ⟨M, hM, ⟨h.1.markRc_ledger hS (fun x hx => ?_) fun c hc hcD o n ho hn => ?_, h.2⟩,
    fun c hc o' ho' b hb => ?_⟩
  · obtain ⟨htM, hsrc⟩ := markResetLedger_target hx
    obtain ⟨o, ho, -⟩ := hM.live htM
    exact ⟨htM, ((hq M hM).2 _ htM).1, by simp [LeanHeap.Live, ho], hsrc⟩
  · obtain ⟨o₀, h₀, hu⟩ := hM.live hc
    rw [ho] at h₀; cases h₀
    rw [ledgerAt_markResetLedger hM.nodup]
    cases hres : markMtResets o.1.rc
    · obtain ⟨h1, h2⟩ := markMtRc_not_resets hu hres
      rw [(markMtRc_logical h1 h2).2.2.2] at hn
      simp only [ho, Option.any_some, hres, Bool.false_eq_true, and_false, ite_false]
      rw [h.1.count_eq hS ho hcD hn]; omega
    · rw [markMtRc_of_resets hres, rawCount_rcSticky] at hn
      cases hn
      simp only [ho, Option.any_some, hres, hc, and_self, ite_true, resetGap]
      omega
  · obtain ⟨o, ho, hbo, -⟩ := LeanHeap.markRc_some ho'
    obtain ⟨hl, hbD⟩ := ((hq M hM).2 c hc).2 o ho b (hbo ▸ hb)
    refine ⟨hbD, hM.refs_markRc (Q := fun rc => isUnshared rc = false) (fun c hc o ho => ?_)
      (fun _ h => h) hc ho' hb hl⟩
    obtain ⟨o₀, h₀, hu⟩ := hM.live hc
    rw [ho] at h₀; cases h₀
    exact isUnshared_markMtRc hu

/-- `lean_mark_mt`, as one step (the quiescence premise, the module
docstring), keeps the global invariant, with nothing held changed and
the resets' corrections added to the ledger (`markResetLedger`, over any
support `S` of the heap): a count it does not reset becomes a
multi-threaded count the raw count reads as the old single-threaded one;
a count it resets becomes `LEAN_RC_STICKY`, and its corrections make up
the difference to its references. The view stays consistent. Its
hypotheses: a consistent view in which `MarkQuiet` holds; nothing about
the counts. After it, every reference from a marked object is to a live
object outside the deletion worklist whose count is not unshared: the
marked region reaches no single-threaded object in one step. -/
theorem GlobalInv.markMt {held : Nat → Nat} {L : List InFlight} {D : List Nat}
    (h : GlobalInv V held L D) (hV : V.WF A rd)
    (hq : ∀ M, MarkSet isUnshared V.heap w M → MarkQuiet V.heap D w M)
    {S : List Nat} (hS : Support V.heap S)
    (hm : MarkMt w V rd (.ok (V', rd'))) :
    ∃ M, MarkSet isUnshared V.heap w M ∧
      GlobalInv V' held (L ++ markResetLedger V.heap S held L M) D ∧ V'.WF A rd' ∧
      ∀ c ∈ M, ∀ o', V'.heap c = some o' → ∀ b ∈ o'.2.refs, b ∉ D ∧
        ∃ ob, V'.heap b = some ob ∧ isUnshared ob.1.rc = false :=
  let ⟨M, hM, hG, hr⟩ := h.markMtInv hq hS hm
  ⟨M, hM, hG, MarkMt.wf hV hm, hr⟩

/-- `GlobalInv.markMt` in the count band, where nothing resets: every
count it marks single-threaded and negating above the sticky band. The
ledger is unchanged. -/
theorem GlobalInv.markMt_inBand {held : Nat → Nat} {L : List InFlight} {D : List Nat}
    (h : GlobalInv V held L D) (hV : V.WF A rd)
    (hq : ∀ M, MarkSet isUnshared V.heap w M → MarkQuiet V.heap D w M)
    (hdom : ∀ M, MarkSet isUnshared V.heap w M → ∀ c ∈ M, ∀ o, V.heap c = some o →
      0 < o.1.rc ∧ Layout.rcStickyDrop < -o.1.rc)
    (hm : MarkMt w V rd (.ok (V', rd'))) :
    GlobalInv V' held L D ∧ V'.WF A rd' ∧ ∃ M, MarkSet isUnshared V.heap w M ∧ ∀ c ∈ M, ∀ o',
      V'.heap c = some o' → ∀ b ∈ o'.2.refs, b ∉ D ∧
        ∃ ob, V'.heap b = some ob ∧ isUnshared ob.1.rc = false := by
  obtain ⟨S, hS, -⟩ := h.1
  obtain ⟨M, hM, hG, hwf, hr⟩ := h.markMt hV hq hS hm
  rw [markResetLedger_eq_nil fun c hc o ho => by
    obtain ⟨h1, h2⟩ := hdom M hM c hc o ho
    simp only [markMtResets, Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega,
    List.append_nil] at hG
  exact ⟨hG, hwf, M, hM, hr⟩

/-- `lean_mark_mt` keeps the headroom bound, with its resets'
corrections, given the bound after each write (outside the deletion
worklist): a count it resets becomes `LEAN_RC_STICKY`, frozen, so its
pending increments must stay within `headroomIncs` maximal increments
and its pending drops within `0x10000000` (the distance to
`LEAN_RC_STICKY_DROP`), whatever it undercounts (a `skippedInc`, or its
own negative `reset` entry, adds no constraint: the frozen count binds
the drops already); a count it negates becomes a multi-threaded count
above the sticky band, which needs the increment headroom below it and
no inherited undercount (`Undercounts`, which would bind its drops at a
count above `LEAN_RC_STICKY_DROP`). The quiescence premise is separate
(`MarkQuiet`, `GlobalInv.markMt`). -/
theorem Headroom.markMt {H : LeanHeap} {L : List InFlight} {D : List Nat} {K : Nat → Nat} {w : Nat}
    {M : List Nat} (hH : Headroom H L D K) (hM : MarkSet isUnshared H w M)
    (hb : ∀ c ∈ M, c ∉ D → ∀ o, H c = some o →
      if markMtResets o.1.rc then
        L.count (.incPending c) + Layout.rcIncMax * K c ≤ headroomIncs * Layout.rcIncMax ∧
          Layout.rcSticky + L.count (.decPending c) ≤ Layout.rcStickyDrop
      else
        Layout.rcSticky - headroomIncs * Layout.rcIncMax ≤
            -o.1.rc - L.count (.incPending c) - (Layout.rcIncMax * K c : Nat) ∧
          ¬ Undercounts L c)
    (S : List Nat) (held : Nat → Nat) :
    Headroom (H.markRc M markMtRc) (L ++ markResetLedger H S held L M) D K := by
  have hE : ∀ x, (∀ c d, x ≠ .reset c d) → (markResetLedger H S held L M).count x = 0 :=
    fun x hx => List.count_eq_zero_of_not_mem fun hm => by
      obtain ⟨c, -, -, -, h⟩ := markResetLedger_mem hm
      exact hx _ _ h
  have hinc : ∀ a, (markResetLedger H S held L M).count (.incPending a) = 0 :=
    fun a => hE _ fun c d => by simp
  have hdec : ∀ a, (markResetLedger H S held L M).count (.decPending a) = 0 :=
    fun a => hE _ fun c d => by simp
  intro a o' ha haD hrc hst
  rw [List.count_append, hinc, List.count_append, hdec, Nat.add_zero, Nat.add_zero]
  by_cases haM : a ∈ M
  · obtain ⟨o, ho, hu⟩ := hM.live haM
    rw [LeanHeap.markRc_of_mem haM ho] at ha
    cases ha
    simp only at hrc hst ⊢
    have hb' := hb a haM haD o ho
    cases hres : markMtResets o.1.rc
    · rw [hres] at hb'
      simp only [Bool.false_eq_true, ite_false] at hb'
      obtain ⟨h1, h2⟩ := markMtRc_not_resets hu hres
      rw [(markMtRc_logical h1 h2).1]
      refine ⟨by omega, fun hs' => ?_⟩
      rcases hs' with hs' | hs'
      · simp only [Layout.rcSticky, Layout.rcStickyDrop, Layout.intMin] at *; omega
      · exact absurd (undercounts_markResetLedger hs' (.inr fun o' ho' => by
          rw [ho] at ho'; cases ho'; exact hres)) hb'.2
    · rw [hres] at hb'
      simp only [ite_true] at hb'
      rw [markMtRc_of_resets hres]
      refine ⟨by omega, fun _ => hb'.2⟩
  · rw [LeanHeap.markRc_of_not_mem haM] at ha
    obtain ⟨h1, h2⟩ := hH a o' ha haD hrc hst
    exact ⟨h1, fun hs => h2 (hs.imp id fun hu => undercounts_markResetLedger hu (.inl haM))⟩

/-- `GlobalInv.markPersistent`'s facts about the invariant alone, from
no premise on the bytes. -/
theorem GlobalInv.markPersistentInv {held : Nat → Nat} {L : List InFlight} {D : List Nat}
    (h : GlobalInv V held L D)
    (hq : ∀ M, MarkSet hasRc V.heap w M → MarkQuiet V.heap D w M ∧
      ∀ c ∈ M, .incPending c ∉ L ∧ .decPending c ∉ L)
    (hm : MarkPersistent w V rd (.ok (V', rd'))) :
    GlobalInv V' held L D ∧ ∃ M, MarkSet hasRc V.heap w M ∧ ∀ c ∈ M, ∀ o',
      V'.heap c = some o' → ∀ b ∈ o'.2.refs, b ∉ D ∧ ∃ ob, V'.heap b = some ob ∧ ob.1.rc = 0 := by
  obtain ⟨M, hM, rfl, -⟩ := hm.ok
  refine ⟨⟨h.1.markRc (M := M) (f := fun _ => 0) fun _ _ _ _ _ _ hn => by simp [rawCount] at hn,
    h.2⟩, M, hM, fun c hc o' ho' b hb => ?_⟩
  simp only at ho'
  obtain ⟨o, ho, hbo, -⟩ := LeanHeap.markRc_some ho'
  obtain ⟨hl, hbD⟩ := ((hq M hM).1.2 c hc).2 o ho b (hbo ▸ hb)
  exact ⟨hbD, hM.refs_markRc (Q := fun rc => rc = 0) (fun _ _ _ _ => rfl)
    (fun rc h => by simpa [hasRc] using h) hc ho' hb hl⟩

/-- `lean_mark_persistent`, as one step (the quiescence premise),
keeps the global invariant and the view consistent, from a consistent
view in which `MarkQuiet` holds and no `incPending` or `decPending` entry
is about a marked object, since no step of the invariant is the commit
of one onto a count of 0 (the module docstring). A persistent count is
not read. After it, every reference from a marked object is to a live
persistent object outside the deletion worklist. -/
theorem GlobalInv.markPersistent {held : Nat → Nat} {L : List InFlight} {D : List Nat}
    (h : GlobalInv V held L D) (hV : V.WF A rd)
    (hq : ∀ M, MarkSet hasRc V.heap w M → MarkQuiet V.heap D w M ∧
      ∀ c ∈ M, .incPending c ∉ L ∧ .decPending c ∉ L)
    (hm : MarkPersistent w V rd (.ok (V', rd'))) :
    GlobalInv V' held L D ∧ V'.WF A rd' ∧ ∃ M, MarkSet hasRc V.heap w M ∧ ∀ c ∈ M, ∀ o',
      V'.heap c = some o' → ∀ b ∈ o'.2.refs, b ∉ D ∧ ∃ ob, V'.heap b = some ob ∧ ob.1.rc = 0 :=
  let ⟨hG, hr⟩ := h.markPersistentInv hq hm
  ⟨hG, MarkPersistent.wf hV hm, hr⟩

/-- `MarkWrites` is satisfiable: writing the marked counts one after
another, at addresses whose counts are apart, gives the bytes it
describes. -/
theorem markWrites_exists (V : AllocView) (rd : ByteReader) (f : Int → Int) {M : List Nat}
    (hap : M.Pairwise fun c d => c + 4 ≤ d ∨ d + 4 ≤ c) :
    ∃ rd', MarkWrites M f V rd { V with heap := V.heap.markRc M f } rd' := by
  let bs (c : Nat) : List UInt8 := rcBytes (f (((V.heap c).map (·.1.rc)).getD 0))
  have hlen (c : Nat) : (bs c).length = 4 := by simp [bs, rcBytes]
  suffices key : ∃ rd', (∀ x, (∀ c ∈ M, x < c ∨ c + 4 ≤ x) → rd' x = rd x) ∧
      ∀ c ∈ M, BytesAt rd' c (bs c) by
    obtain ⟨rd', h1, h2⟩ := key
    refine ⟨rd', rfl, h1, fun c hc o ho => ?_⟩
    have := h2 c hc; simp only [bs, ho, Option.map_some, Option.getD_some] at this; exact this
  induction M with
  | nil => exact ⟨rd, fun _ _ => rfl, fun _ h => by cases h⟩
  | cons c M ih =>
    obtain ⟨hc, hM⟩ := List.pairwise_cons.mp hap
    obtain ⟨rd₁, h1, h2⟩ := ih hM
    have hw := writeBytes_writesOnly rd₁ c (bs c)
    rw [hlen] at hw
    refine ⟨writeBytes rd₁ c (bs c), fun x hx => ?_, fun d hd => ?_⟩
    · rw [hw x (hx c List.mem_cons_self)]
      exact h1 x fun d hd => hx d (List.mem_cons_of_mem _ hd)
    · rcases List.mem_cons.mp hd with rfl | hd
      · exact writeBytes_bytesAt _ _ _
      · intro i hi
        rw [hlen] at hi
        rw [hw _ (by rcases hc d hd with h | h <;> omega)]
        exact h2 d hd i (by rw [hlen]; exact hi)

/-! ### Persistent objects are never freed -/

theorem incRefN_zero (n : Nat) : incRefN 0 n = 0 := by
  have hu : ¬ isUnstuckMt 0 = true := by decide
  simp only [incRefN, incRefHugeN, Int.lt_irrefl, ite_false, incRefHugeMt_of_not hu, hu,
    Bool.false_eq_true]
  split <;> rfl

theorem decRef_zero : decRef 0 = some 0 := by decide

theorem decRefCold_zero : decRefCold 0 = some 0 := by decide

theorem decN_zero (k : Nat) : decN 0 k = some 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [decN, ih, decRef_zero]

/-- A drop of a persistent object writes nothing (`lean_dec_ref`, and
`lean_dec_ref_cold`, whose `lean_is_never_freed` holds at 0). -/
theorem DropBy.persistent {f : Int → Option Int} (hf : f 0 = some 0) {a : Nat} {o : Obj}
    (ho : V.heap a = some o) (h0 : o.1.rc = 0) (h : DropBy f a V rd (.ok (V', rd'))) :
    V' = V ∧ rd' = rd := by
  obtain ⟨o', ho', hm⟩ := h
  rw [ho] at ho'; cases ho'
  rw [h0, hf] at hm
  simpa using hm

theorem DecRef.persistent {a : Nat} {o : Obj} (ho : V.heap a = some o) (h0 : o.1.rc = 0)
    (h : DecRef a V rd (.ok (V', rd'))) : V' = V ∧ rd' = rd :=
  DropBy.persistent decRef_zero ho h0 h

theorem DecRefCold.persistent {a : Nat} {o : Obj} (ho : V.heap a = some o) (h0 : o.1.rc = 0)
    (h : DecRefCold a V rd (.ok (V', rd'))) : V' = V ∧ rd' = rd :=
  DropBy.persistent decRefCold_zero ho h0 h

/-- No deletion frees a persistent object, wherever it is in the graph:
no number of drops exhausts a count of 0. -/
theorem Deletion.not_persistent {H H' : LeanHeap} {a : Nat} {F : List Nat}
    (hD : Deletion H a F H') {c : Nat} (hc : c ∈ F) {o : Obj} (ho : H c = some o) :
    o.1.rc ≠ 0 := by
  intro h0
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
  obtain ⟨o', ho', hn⟩ := hD.order i hi
  rw [ho] at ho'; cases ho'
  rw [h0, decN_zero] at hn; cases hn

/-- Nobody has the right to free a persistent object. -/
theorem FreeRight.not_persistent {ext own : Nat → Nat} {p : Nat} (h : FreeRight V ext own p)
    {o : Obj} (ho : V.heap p = some o) : o.1.rc ≠ 0 := by
  obtain ⟨-, -, o', ho', h1, -⟩ := h
  rw [ho] at ho'; cases ho'; omega

/-- After `lean_mark_persistent`, every marked object is persistent, and
keeps its allocation record. -/
theorem MarkPersistent.persistent (h : MarkPersistent w V rd (.ok (V', rd'))) :
    ∃ M, MarkSet hasRc V.heap w M ∧ V'.blocks = V.blocks ∧ V'.pending = V.pending ∧
      ∀ c ∈ M, ∃ o', V'.heap c = some o' ∧ o'.1.rc = 0 := by
  obtain ⟨M, hM, rfl, -⟩ := h.ok
  refine ⟨M, hM, rfl, rfl, fun c hc => ?_⟩
  obtain ⟨o, ho, -⟩ := hM.live hc
  exact ⟨({ o.1 with rc := 0 }, o.2), LeanHeap.markRc_of_mem (f := fun _ => 0) hc ho, rfl⟩

/-- After `lean_mark_persistent`, nobody has the right to free a marked
object, and neither a drop of it nor a deletion elsewhere frees it. -/
theorem MarkPersistent.never_freed (h : MarkPersistent w V rd (.ok (V', rd'))) :
    ∃ M, MarkSet hasRc V.heap w M ∧ ∀ c ∈ M,
      (∀ ext own, ¬ FreeRight V' ext own c) ∧
      (∀ V'' rd'', DecRef c V' rd' (.ok (V'', rd'')) → V'' = V' ∧ rd'' = rd') ∧
      (∀ a F H'', Deletion V'.heap a F H'' → c ∉ F) := by
  obtain ⟨M, hM, -, -, hp⟩ := MarkPersistent.persistent h
  refine ⟨M, hM, fun c hc => ?_⟩
  obtain ⟨o', ho', h0⟩ := hp c hc
  exact ⟨fun _ _ hf => hf.not_persistent ho' h0, fun _ _ hd => DecRef.persistent ho' h0 hd,
    fun _ _ _ hD hcF => hD.not_persistent hcF ho' h0⟩

/-! ### The failures and the abort clause -/

/-- An object of an encoding heap is at no tagged scalar's address. -/
theorem Encodes.scalar_none {H : LeanHeap} (hE : Encodes A H rd) {w : Nat} (hw : IsScalar w) :
    H w = none := by
  cases hH : H w with
  | none => rfl
  | some o =>
    have := (hE.1 w o hH).1.2.1
    simp only [IsScalar] at hw; omega

/-- A failure's writes are at distinct objects, apart, so its bytes
exist (`markWrites_exists`): on a consistent view, every failure the
traversal can reach is a result. -/
theorem MarkResults.failed_exists {P : Int → Bool} {f : Int → Int}
    (hPf : ∀ rc, P rc = true → P (f rc) = false) (hE : Encodes A V.heap rd) {k : Nat}
    {t : MarkWalk} (ht : MarkFails P f V.heap w k t) :
    ∃ rd', MarkResults P f w V rd (.failed k { V with heap := V.heap.markRc t.done f } rd') := by
  obtain ⟨s, hs, hst, hk1, hk2⟩ := ht
  obtain ⟨-, hnd, hre⟩ := MarkRun.heap_eq hPf (hE.scalar_none) (hs.snoc hst)
  have hal : ∀ c ∈ t.done, c % 8 = 0 := fun c hc => by
    obtain ⟨o, ho, -⟩ := (hre c hc).live
    exact (hE.1 c o ho).1.2.1
  obtain ⟨rd', hw⟩ := markWrites_exists V rd f (M := t.done)
    (hnd.imp_of_mem fun ha hb hne => by have := hal _ ha; have := hal _ hb; omega)
  exact ⟨rd', t, ⟨s, hs, hst, hk1, hk2⟩, hw⟩

/-- The projection's abort is exactly a reachable failure, and, on a
consistent view, exactly a spilling traversal. -/
theorem MarkResults.abort_iff {P : Int → Bool} {f : Int → Int}
    (hPf : ∀ rc, P rc = true → P (f rc) = false) (hE : Encodes A V.heap rd) :
    (∃ r, MarkResults P f w V rd r ∧ r.uncaught = .abort) ↔ MarkSpills P f V.heap w := by
  constructor
  · rintro ⟨r, hr, he⟩
    cases r with
    | ret => cases he
    | failed k V₁ rd₁ =>
      obtain ⟨t, ht, -⟩ := hr
      exact markFails_iff_spills.mp ⟨k, t, ht⟩
  · intro h
    obtain ⟨k, t, ht⟩ := markFails_iff_spills.mpr h
    obtain ⟨rd', hr⟩ := MarkResults.failed_exists hPf hE ht
    exact ⟨_, hr, rfl⟩

theorem MarkMt.abort_iff (hE : Encodes A V.heap rd) :
    MarkMt w V rd .abort ↔ MarkSpills isUnshared markMtRc V.heap w :=
  MarkResults.abort_iff (fun _ h => isUnshared_markMtRc h) hE

theorem MarkPersistent.abort_iff (hE : Encodes A V.heap rd) :
    MarkPersistent w V rd .abort ↔ MarkSpills hasRc (fun _ => 0) V.heap w :=
  MarkResults.abort_iff (fun _ _ => rfl) hE

/-- The abort clause as a check (`checkMarkFail` in `ContractCheck`):
when the traversal run to its end has made a growth request,
`lean_mark_mt` may abort. -/
theorem MarkMt.abort_of_exec (hE : Encodes A V.heap rd) {fuel : Nat}
    (h : (markWalkExec isUnshared markMtRc fuel (.start V.heap w)).map (·.reqs.isEmpty) =
      some false) : MarkMt w V rd .abort :=
  (MarkMt.abort_iff hE).mpr (markSpills_of_exec h)

/-- The abort clause as a check, of `lean_mark_persistent`. -/
theorem MarkPersistent.abort_of_exec (hE : Encodes A V.heap rd) {fuel : Nat}
    (h : (markWalkExec hasRc (fun _ => 0) fuel (.start V.heap w)).map (·.reqs.isEmpty) =
      some false) : MarkPersistent w V rd .abort :=
  (MarkPersistent.abort_iff hE).mpr (markSpills_of_exec h)

/-- When the traversal run to its end has made none, neither may abort. -/
theorem MarkMt.not_abort_of_exec (hE : Encodes A V.heap rd) {fuel : Nat}
    (h : (markWalkExec isUnshared markMtRc fuel (.start V.heap w)).map (·.reqs.isEmpty) =
      some true) : ¬ MarkMt w V rd .abort :=
  fun ha => not_markSpills_of_exec h ((MarkMt.abort_iff hE).mp ha)

theorem MarkPersistent.not_abort_of_exec (hE : Encodes A V.heap rd) {fuel : Nat}
    (h : (markWalkExec hasRc (fun _ => 0) fuel (.start V.heap w)).map (·.reqs.isEmpty) =
      some true) : ¬ MarkPersistent w V rd .abort :=
  fun ha => not_markSpills_of_exec h ((MarkPersistent.abort_iff hE).mp ha)

/-- The return clause is where the traversal ends: on a consistent
view, from a root that is a tagged scalar or an object, the traversal
terminates when every growth request succeeds, and the view and bytes
of every return are those of its end (`markRun_end`). -/
theorem MarkMt.ret_traversal (hV : V.WF A rd) (hw : IsScalar w ∨ V.heap.Live w) :
    (∃ t, MarkRun isUnshared markMtRc (.start V.heap w) t ∧ t.todo = []) ∧
      ∀ t, MarkRun isUnshared markMtRc (.start V.heap w) t → t.todo = [] →
        ∀ V' rd', MarkMt w V rd (.ok (V', rd')) → V'.heap = t.heap ∧
          MarkWrites t.done markMtRc V rd V' rd' := by
  have he := markRun_end (fun _ h => isUnshared_markMtRc h) hV.1 hw
  refine ⟨he.1, fun t hr ht V' rd' hm => ?_⟩
  obtain ⟨M, hM, hwr⟩ := hm.ok
  obtain ⟨hh, hp⟩ := he.2 t hr ht M hM
  have hmem : ∀ c, c ∈ t.done ↔ c ∈ M := fun c => hp.mem_iff
  refine ⟨by rw [hwr.1, hh], ?_⟩
  refine ⟨by rw [hwr.1, LeanHeap.markRc_congr hmem], fun x hx => hwr.2.1 x fun c hc => hx c
    (hmem c |>.mpr hc), fun c hc => hwr.2.2 c ((hmem c).mp hc)⟩

theorem MarkPersistent.ret_traversal (hV : V.WF A rd) (hw : IsScalar w ∨ V.heap.Live w) :
    (∃ t, MarkRun hasRc (fun _ => 0) (.start V.heap w) t ∧ t.todo = []) ∧
      ∀ t, MarkRun hasRc (fun _ => 0) (.start V.heap w) t → t.todo = [] →
        ∀ V' rd', MarkPersistent w V rd (.ok (V', rd')) → V'.heap = t.heap ∧
          MarkWrites t.done (fun _ => 0) V rd V' rd' := by
  have he := markRun_end (P := hasRc) (f := fun _ => 0) (fun _ _ => rfl) hV.1 hw
  refine ⟨he.1, fun t hr ht V' rd' hm => ?_⟩
  obtain ⟨M, hM, hwr⟩ := hm.ok
  obtain ⟨hh, hp⟩ := he.2 t hr ht M hM
  have hmem : ∀ c, c ∈ t.done ↔ c ∈ M := fun c => hp.mem_iff
  refine ⟨by rw [hwr.1, hh], ?_⟩
  refine ⟨by rw [hwr.1, LeanHeap.markRc_congr hmem], fun x hx => hwr.2.1 x fun c hc => hx c
    (hmem c |>.mpr hc), fun c hc => hwr.2.2 c ((hmem c).mp hc)⟩

/-- A failure's view: the heap the traversal had when its request
failed, `LeanHeap.markRc` of the objects written. -/
theorem MarkResults.failed_heap {P : Int → Bool} {f : Int → Int}
    (hPf : ∀ rc, P rc = true → P (f rc) = false) (hE : Encodes A V.heap rd) {k : Nat}
    (h : MarkResults P f w V rd (.failed k V' rd')) :
    ∃ t, MarkFails P f V.heap w k t ∧ V'.heap = t.heap := by
  obtain ⟨t, ht, hw⟩ := h
  obtain ⟨s, hs, hst, hk1, hk2⟩ := ht
  obtain ⟨hh, -, -⟩ := MarkRun.heap_eq hPf hE.scalar_none (hs.snoc hst)
  exact ⟨t, ⟨s, hs, hst, hk1, hk2⟩, by rw [hw.1, hh]⟩

end Contracts

/-- A count has no logical value exactly when it is persistent or at
most `LEAN_RC_STICKY_DROP` (sticky-drop, frozen or stuck). -/
theorem logical_none_iff {rc : Int} :
    (rcKind rc).logical = none ↔ rc = 0 ∨ rc ≤ Layout.rcStickyDrop := by
  unfold rcKind
  by_cases h1 : 0 < rc
  · have : Layout.rcStickyDrop < 0 := by decide
    simp only [h1, ite_true, RcKind.logical, reduceCtorEq, false_iff]; omega
  by_cases h2 : rc = 0
  · simp [h2, RcKind.logical]
  by_cases h3 : Layout.rcStickyDrop < rc
  · simp only [h1, h2, h3, ite_true, ite_false, RcKind.logical, reduceCtorEq, false_iff]
    simp only [false_or, Int.not_le]; exact h3
  simp only [h1, h2, h3, ite_false]
  constructor
  · intro _; omega
  · intro _; split <;> (try split) <;> rfl

/-- A count at `LEAN_RC_STICKY_DROP` or below has no logical count. -/
theorem untracked_of_le {rc : Int} (h : rc ≤ Layout.rcStickyDrop) : (rcKind rc).logical = none :=
  logical_none_iff.mpr (.inr h)

/-- `lean_mark_mt`'s rewrite keeps an untracked count untracked: a stuck count
becomes `LEAN_RC_STICKY`, a persistent one is not marked (and stays 0). -/
theorem markMtRc_untracked {rc : Int} (h : (rcKind rc).logical = none) :
    (rcKind (markMtRc rc)).logical = none := by
  unfold markMtRc
  split
  · exact untracked_of_le (by decide)
  · rcases logical_none_iff.mp h with h | h
    · subst h; exact logical_none_iff.mpr (.inl rfl)
    · next hn =>
      have : Layout.rcStickyDrop < 0 := by decide
      exact absurd (.inl (by omega)) hn

end LeanObjectModel
