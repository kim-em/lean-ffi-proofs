/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel

/-!
# Checking observed runs of compiled closures against the rules

The executable checker of decision 26 b′'s stage 3 (`closurecheck`,
`tests/ClosureCheck.lean`) replays the steps a compiled closure's code
was observed to make (`fixtures/closures.c`) on a concrete state (`CS`:
finite lists for the heap, the tokens and the raw blocks, the bytes a
reader updated by `writeBytes`), and compares the state after each with
the bytes the run left at the tracked addresses.

Here are the steps it replays (`Act`), their computable successors
(`CS.step`), and the theorems that make the replay a check of the
rules: each accepted step is a `CallStep` (`CS.step_sound`), an
accepted run from the entry state is a `LegalRun`, and an accepted
return or end satisfies `CallPost` (`callPost_ok_of_check`,
`callPost_abort_of_check`). The comparison with the observed bytes is
the projection: the observed run, at the tracked addresses, is that
legal run.

The steps are a subset of the rules: `retain`, a `drop` that does not
free, `alloc`, `init` and `publish`. `closurecheck` rejects a trace
that shows another (a freeing drop, a store into a published object, a
free) rather than accepting it under a weaker check; what the trace
does not show (a write outside the tracked bytes, or one undone between
two snapshots other than through a traced store) it cannot reject.
-/

namespace CallCheck

open LeanObjectModel

/-! ## States -/

/-- A token count from an association list: the first entry for `q`,
else none. -/
def heldFn (l : List (Nat × Nat)) (q : Nat) : Nat := (l.lookup q).getD 0

/-- A concrete call state: the tracked heap as a list, the pending and
allocator blocks, the bytes, the tokens and the raw blocks. -/
structure CS where
  heap : List (Nat × Obj)
  pending : List (Nat × Nat)
  blocks : List (Nat × Nat)
  bytes : ByteReader
  held : List (Nat × Nat)
  raw : List (Nat × Nat)

/-- The call state a concrete state stands for. -/
def CS.st (c : CS) : CallState :=
  ⟨⟨.ofList c.heap, c.pending, c.blocks⟩, c.bytes, heldFn c.held, c.raw⟩

/-- The entry tokens of arguments `args`: one entry per occurrence's
word, counting its occurrences. -/
def entryHeld (args : List Nat) : List (Nat × Nat) :=
  (args.filter fun w => !decide (IsScalar w)).map fun q => (q, args.count q)

/-! ## Lookups -/

theorem lookup_map_self {β : Type} (K : List Nat) (f : Nat → β) (x : Nat) :
    (K.map fun q => (q, f q)).lookup x = if x ∈ K then some (f x) else none := by
  induction K with
  | nil => simp
  | cons k K ih =>
    simp only [List.map_cons, List.lookup, List.mem_cons]
    by_cases h : x = k
    · subst h; simp
    · have : (x == k) = false := by simp [h]
      rw [this]; simp [ih, h]

theorem lookup_append {β : Type} (l m : List (Nat × β)) (x : Nat) :
    (l ++ m).lookup x = (l.lookup x).or (m.lookup x) := by
  induction l with
  | nil => simp [List.lookup]
  | cons p l ih =>
    obtain ⟨k, v⟩ := p
    simp only [List.cons_append, List.lookup]
    split <;> simp_all

theorem mem_of_lookup {β : Type} {l : List (Nat × β)} {x : Nat} {v : β} (h : l.lookup x = some v) :
    (x, v) ∈ l := by
  induction l with
  | nil => simp [List.lookup] at h
  | cons p l ih =>
    obtain ⟨k, w⟩ := p
    simp only [List.lookup] at h
    split at h
    · next he => cases h; simp only [beq_iff_eq] at he; subst he; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

theorem entryHeld_eq (args : List Nat) : heldFn (entryHeld args) = argRefs args := by
  funext q
  simp only [heldFn, entryHeld, lookup_map_self, argRefs, List.mem_filter, Bool.not_eq_eq_eq_not,
    Bool.not_true, decide_eq_false_iff_not]
  by_cases hs : IsScalar q
  · simp [hs]
  · by_cases hm : q ∈ args
    · simp [hs, hm]
    · simp [hs, hm, List.count_eq_zero_of_not_mem hm]

/-! ## Heap updates -/

/-- The count of every entry for `a` set to `rc`. -/
def setRcL (l : List (Nat × Obj)) (a : Nat) (rc : Int) : List (Nat × Obj) :=
  l.map fun q => if q.1 = a then (q.1, ({ q.2.1 with rc }, q.2.2)) else q

theorem lookup_setRcL (l : List (Nat × Obj)) (a : Nat) (rc : Int) (b : Nat) :
    (setRcL l a rc).lookup b =
      if b = a then (l.lookup a).map (fun o => ({ o.1 with rc }, o.2)) else l.lookup b := by
  induction l with
  | nil => simp [setRcL, List.lookup]
  | cons p l ih =>
    obtain ⟨k, o⟩ := p
    simp only [setRcL, List.map_cons] at ih ⊢
    by_cases hk : k = a
    · subst hk
      by_cases hb : b = k
      · subst hb; simp [List.lookup]
      · have e : (b == k) = false := by simpa using hb
        simp only [ite_true, List.lookup, e, hb, ite_false] at ih ⊢
        exact ih
    · have e : (a == k) = false := by simpa using Ne.symm hk
      by_cases hb : b = a
      · subst hb
        simp only [hk, ite_false, List.lookup, e, ite_true] at ih ⊢
        exact ih
      · simp only [hk, ite_false, List.lookup, hb] at ih ⊢
        split <;> simp_all

theorem ofList_setRcL (l : List (Nat × Obj)) (a : Nat) (rc : Int) :
    LeanHeap.ofList (setRcL l a rc) = (LeanHeap.ofList l).setRc a rc := by
  funext b
  simp only [LeanHeap.ofList, LeanHeap.setRc, lookup_setRcL]

theorem ofList_cons (p : Nat) (o : Obj) (l : List (Nat × Obj)) :
    LeanHeap.ofList ((p, o) :: l) = fun a => if a = p then some o else LeanHeap.ofList l a := by
  funext a
  simp only [LeanHeap.ofList, List.lookup]
  by_cases h : a = p
  · subst h; simp
  · have : (a == p) = false := by simp [h]
    simp [this, h]

/-! ## Decided conditions -/

/-- The addresses reachable from the worklist `todo`, each expanded once
(`seen`: those expanded), within `k` worklist steps. -/
def reachList (heap : List (Nat × Obj)) : Nat → List Nat → List Nat → List Nat
  | 0, _, seen => seen
  | _ + 1, [], seen => seen
  | k + 1, q :: todo, seen =>
    if q ∈ seen then reachList heap k todo seen
    else reachList heap k (todo ++ ((heap.lookup q).map (·.2.refs)).getD []) (q :: seen)

theorem reachList_sound {heap : List (Nat × Obj)} {R : Nat → Prop} :
    ∀ k todo seen, (∀ y ∈ todo, Reachable (LeanHeap.ofList heap) R y) →
      (∀ y ∈ seen, Reachable (LeanHeap.ofList heap) R y) →
      ∀ x ∈ reachList heap k todo seen, Reachable (LeanHeap.ofList heap) R x
  | 0, _, _, _, hs, x, hx => hs x hx
  | _ + 1, [], _, _, hs, x, hx => hs x hx
  | k + 1, q :: todo, seen, ht, hs, x, hx => by
    simp only [reachList] at hx
    have hq := ht q List.mem_cons_self
    split at hx
    · exact reachList_sound k todo seen (fun y hy => ht y (List.mem_cons_of_mem _ hy)) hs x hx
    · refine reachList_sound k _ (q :: seen) (fun y hy => ?_) (fun y hy => ?_) x hx
      · rcases List.mem_append.mp hy with hy | hy
        · exact ht y (List.mem_cons_of_mem _ hy)
        · cases ho : heap.lookup q with
          | none => simp [ho] at hy
          | some o =>
            simp only [ho, Option.map_some, Option.getD_some] at hy
            exact Reachable.edge hq ho hy
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact hq
        · exact hs y hy

/-- The addresses a call holding `c.held` holds tokens to. -/
def heldRoots (c : CS) : List Nat := (c.held.map (·.1)).filter fun q => decide (0 < heldFn c.held q)

/-- Enough worklist steps to expand everything reachable: the roots and
every reference slot once each. -/
def reachFuel (c : CS) : Nat := (heldRoots c).length + (c.heap.map (·.2.2.refs.length)).sum + 1

/-- What a call holding `c.held` can read, as far as the heap list
reaches. -/
def readable (c : CS) : List Nat := reachList c.heap (reachFuel c) (heldRoots c) []

theorem reads_of_reach {G : Nat → Prop} {c : CS} {a : Nat} (h : a ∈ readable c) : c.st.Reads G a :=
  reachList_sound (R := fun q => 0 < heldFn c.held q ∨ G q) _ _ _ (fun y hy => by
    simp only [heldRoots, List.mem_filter, decide_eq_true_eq] at hy
    exact Reachable.root (.inl hy.2)) (fun _ h => by simp at h) a h

/-- No object of the heap is a task. -/
def noTasks (heap : List (Nat × Obj)) : Bool :=
  heap.all fun q => match q.2.2 with
    | .sealed .task _ _ => false
    | _ => true

theorem taskFree_of_noTasks {heap : List (Nat × Obj)} (h : noTasks heap = true) (a : Nat) :
    TaskFree (LeanHeap.ofList heap) a := by
  intro c _ o ho _ size fs he
  have hm := mem_of_lookup ho
  have := List.all_eq_true.mp h _ hm
  simp [he] at this

/-- A block apart from the heap, the pending blocks and the allocator's. -/
def apartB (c : CS) (p n : Nat) : Bool :=
  (c.heap.all fun q => decide (p + n ≤ q.1 ∨ q.1 + q.2.extent ≤ p)) &&
  (c.pending.all fun b => decide (p + n ≤ b.1 ∨ b.1 + b.2 ≤ p)) &&
  (c.blocks.all fun b => decide (p + n ≤ b.1 ∨ b.1 + b.2 ≤ p))

theorem apart_of_B {c : CS} {p n : Nat} (h : apartB c p n = true) : c.st.view.Apart p n := by
  simp only [apartB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hh, hp⟩, hb⟩ := h
  exact ⟨fun a o ho => hh (a, o) (mem_of_lookup ho), hp, hb⟩

/-- A constructor's padding is zero. -/
def zeroPaddedB (rd : ByteReader) (p : Nat) (o : Obj) : Bool :=
  match o.2 with
  | .ctor objs sc =>
    let lo := p + Layout.ctorObjsOff + 8 * objs.length + sc.length
    (List.range (p + o.extent - lo)).all fun i => rd (lo + i) == some 0
  | _ => true

theorem zeroPadded_of_B {rd : ByteReader} {p : Nat} {o : Obj} (h : zeroPaddedB rd p o = true) :
    ZeroPadded rd p o := by
  intro objs sc he x hlo hhi
  simp only [zeroPaddedB, he] at h
  have := List.all_eq_true.mp h (x - (p + Layout.ctorObjsOff + 8 * objs.length + sc.length))
    (List.mem_range.mpr (by omega))
  simp only [beq_iff_eq] at this
  rwa [show p + Layout.ctorObjsOff + 8 * objs.length + sc.length +
    (x - (p + Layout.ctorObjsOff + 8 * objs.length + sc.length)) = x by omega] at this

instance (p : Nat) : Decidable (Packable p) := inferInstanceAs (Decidable (_ < _))

instance (o : Obj) : Decidable (AllocHeader o) := by
  unfold AllocHeader; split <;> infer_instance

/-- Not a task. -/
def notTaskB (o : Obj) : Bool :=
  match o.2 with
  | .sealed .task _ _ => false
  | _ => true

theorem notTask_of_B {o : Obj} (h : notTaskB o = true) : ∀ size fs, o.2 ≠ .sealed .task size fs := by
  intro size fs he; simp [notTaskB, he] at h

/-! ## Steps -/

/-- The steps the checker replays. -/
inductive Act where
  /-- `lean_inc_ref_n(a, n)`. -/
  | retain (a n : Nat)
  /-- `lean_dec_ref(a)` of an object it does not free. -/
  | drop (a : Nat)
  /-- An allocation of `n` bytes at `p`. -/
  | alloc (p n : Nat)
  /-- The bytes `bs` written at `p`, inside a raw block. -/
  | init (p : Nat) (bs : List UInt8)
  /-- The raw block at `p` becomes `o`. -/
  | publish (p : Nat) (o : Obj)
  deriving Repr

/-- The tokens after a publish: the object's references move into it, and
the call gains one to it. -/
def publishHeld (c : CS) (p : Nat) (o : Obj) : List (Nat × Nat) :=
  ((p :: o.2.refs).map fun q => (q, heldFn c.held q - o.2.refs.count q + if q = p then 1 else 0)) ++ c.held

/-- The successor of `c` by `a`, when the checker accepts the step. -/
def CS.step (c : CS) : Act → Option CS
  | .retain a n =>
    match c.heap.lookup a with
    | some o =>
      if a ∈ readable c ∧ n < addrSpace then
        let rc := incRefN o.1.rc n
        some { c with
               heap := setRcL c.heap a rc,
               bytes := writeBytes c.bytes a (rcBytes rc),
               held := (a, heldFn c.held a + n) :: c.held }
      else none
    | none => none
  | .drop a =>
    match c.heap.lookup a with
    | some o =>
      if 0 < heldFn c.held a ∧ noTasks c.heap = true then
        match decRef o.1.rc with
        | some rc' =>
          if rc' = o.1.rc then some { c with held := (a, heldFn c.held a - 1) :: c.held }
          else some { c with
                      heap := setRcL c.heap a rc',
                      bytes := writeBytes c.bytes a (rcBytes rc'),
                      held := (a, heldFn c.held a - 1) :: c.held }
        | none => none
      else none
    | none => none
  | .alloc p n =>
    if Packable p ∧ n ≤ mallocMax ∧ 0 < n ∧ ObjAddrOK p n ∧ apartB c p n = true then
      some { c with pending := (p, n) :: c.pending, raw := (p, n) :: c.raw }
    else none
  | .init p bs =>
    if c.raw.any fun b => b.1 = p ∧ bs.length ≤ b.2 then some { c with bytes := writeBytes c.bytes p bs }
    else none
  | .publish p o =>
    if (p, o.extent) ∈ c.raw ∧ ObjAt c.bytes p o ∧ o.1.rc = 1 ∧ AllocHeader o ∧
        zeroPaddedB c.bytes p o = true ∧ notTaskB o = true ∧
        (o.2.refs.all fun q => decide (o.2.refs.count q ≤ heldFn c.held q)) = true then
      some { c with
             heap := (p, o) :: c.heap,
             pending := c.pending.erase (p, o.extent),
             blocks := (p, o.extent) :: c.blocks,
             held := publishHeld c p o,
             raw := c.raw.erase (p, o.extent) }
    else none

theorem heldFn_cons (l : List (Nat × Nat)) (a v : Nat) :
    heldFn ((a, v) :: l) = fun q => if q = a then v else heldFn l q := by
  funext q
  simp only [heldFn, List.lookup]
  by_cases h : q = a
  · subst h; simp
  · have : (q == a) = false := by simp [h]
    simp [this, h]

theorem heldFn_publish (c : CS) (p : Nat) (o : Obj) :
    heldFn (publishHeld c p o) =
      fun q => heldFn c.held q - o.2.refs.count q + if q = p then 1 else 0 := by
  funext q
  simp only [heldFn, publishHeld, lookup_append, lookup_map_self]
  by_cases hq : q ∈ p :: o.2.refs
  · simp [hq]
  · simp only [hq, ite_false, Option.none_or]
    simp only [List.mem_cons, not_or] at hq
    simp [hq.1, List.count_eq_zero_of_not_mem hq.2]

/-- Every accepted step is an operation of the rules. -/
theorem CS.step_sound {G : Nat → Prop} {c c' : CS} {a : Act} (h : c.step a = some c') :
    CallStep .anyRoom G c.st c'.st := by
  cases a with
  | retain a n =>
    simp only [CS.step] at h
    split at h
    · next o ho =>
      split at h
      · next hc =>
        cases h
        have e : (CS.st { c with
                          heap := setRcL c.heap a (incRefN o.1.rc n),
                          bytes := writeBytes c.bytes a (rcBytes (incRefN o.1.rc n)),
                          held := (a, heldFn c.held a + n) :: c.held }) =
            ⟨{ c.st.view with heap := c.st.view.heap.setRc a (incRefN o.1.rc n) },
              writeBytes c.bytes a (rcBytes (incRefN o.1.rc n)),
              fun q => c.st.held q + if q = a then n else 0, c.st.raw⟩ := by
          simp only [CS.st, ofList_setRcL, heldFn_cons]
          congr 1
          funext q; split <;> simp_all
        rw [e]
        refine CallStep.retain (reads_of_reach hc.1) hc.2 ⟨o, ho, rfl, ?_, writeBytes_bytesAt _ _ _⟩
        have := writeBytes_writesOnly c.bytes a (rcBytes (incRefN o.1.rc n))
        rwa [rcBytes_length] at this
      · cases h
    · cases h
  | drop a =>
    simp only [CS.step] at h
    split at h
    · next o ho =>
      split at h
      · next hc =>
        split at h
        · next rc' hrc =>
          split at h
          · next hsame =>
            cases h
            have e' : (CS.st { c with held := (a, heldFn c.held a - 1) :: c.held }) =
                ⟨c.st.view, c.st.bytes, fun q => c.st.held q - if q = a then 1 else 0, c.st.raw⟩ := by
              simp only [CS.st, heldFn_cons]; congr 1; funext q; split <;> simp_all
            rw [e']
            refine CallStep.drop hc.1 (taskFree_of_noTasks hc.2 a) ⟨o, ho, ?_⟩
            simp [hrc, hsame]
          · next hne =>
            cases h
            have e' : (CS.st { c with
                               heap := setRcL c.heap a rc',
                               bytes := writeBytes c.bytes a (rcBytes rc'),
                               held := (a, heldFn c.held a - 1) :: c.held }) =
                ⟨{ c.st.view with heap := c.st.view.heap.setRc a rc' }, writeBytes c.bytes a (rcBytes rc'),
                  fun q => c.st.held q - if q = a then 1 else 0, c.st.raw⟩ := by
              simp only [CS.st, ofList_setRcL, heldFn_cons]; congr 1; funext q; split <;> simp_all
            rw [e']
            refine CallStep.drop hc.1 (taskFree_of_noTasks hc.2 a) ⟨o, ho, ?_⟩
            simp only [hrc, hne, ite_false]
            refine ⟨o, ho, rfl, ?_, writeBytes_bytesAt _ _ _⟩
            have := writeBytes_writesOnly c.bytes a (rcBytes rc')
            rwa [rcBytes_length] at this
        · cases h
      · cases h
    · cases h
  | alloc p n =>
    simp only [CS.step] at h
    split at h
    · next hc =>
      cases h
      obtain ⟨hpk, hmax, hpos, hok, hap⟩ := hc
      exact CallStep.alloc (V' := { c.st.view with pending := (p, n) :: c.st.view.pending })
        (rd' := c.bytes) hpk hmax ⟨hpos, trivial, hok, apart_of_B hap, rfl, fun _ _ => rfl⟩
    · cases h
  | init p bs =>
    simp only [CS.step] at h
    split at h
    · next hc =>
      cases h
      obtain ⟨⟨q, n⟩, hb, hq⟩ := List.any_eq_true.mp hc
      simp only [decide_eq_true_eq] at hq
      obtain ⟨rfl, hle⟩ := hq
      exact CallStep.init (p := q) (n := n) (q := q) (m := bs.length) hb (Nat.le_refl _)
        (by omega) (writeBytes_writesOnly _ _ _)
    · cases h
  | publish p o =>
    simp only [CS.step] at h
    split at h
    · next hc =>
      cases h
      obtain ⟨hraw, hat, hrc, hah, hzp, hnt, hcnt⟩ := hc
      have e : (CS.st { c with
                        heap := (p, o) :: c.heap,
                        pending := c.pending.erase (p, o.extent),
                        blocks := (p, o.extent) :: c.blocks,
                        held := publishHeld c p o,
                        raw := c.raw.erase (p, o.extent) }) =
          ⟨c.st.view.publish p o, c.st.bytes,
            fun q => c.st.held q - o.2.refs.count q + (if q = p then 1 else 0),
            c.st.raw.erase (p, o.extent)⟩ := by
        simp only [CS.st, AllocView.publish, ofList_cons, heldFn_publish]
      rw [e]
      refine CallStep.publish hraw hat hrc hah (zeroPadded_of_B hzp) (notTask_of_B hnt) (fun q => ?_)
      by_cases hq : q ∈ o.2.refs
      · exact of_decide_eq_true (List.all_eq_true.mp hcnt q hq)
      · simp [List.count_eq_zero_of_not_mem hq]
    · cases h

/-! ## Runs -/

/-- The states of an accepted run of `acts` from `c`, in order. -/
def CS.run (c : CS) : List Act → Option (List CS)
  | [] => some []
  | a :: acts => do
    let c' ← c.step a
    let cs ← c'.run acts
    pure (c' :: cs)

/-- The last of the states, or `c`. -/
def lastOr (c : CS) : List CS → CS
  | [] => c
  | d :: ds => lastOr d ds

theorem CS.run_sound {G : Nat → Prop} : ∀ {c : CS} {acts : List Act} {cs : List CS},
    c.run acts = some cs → LegalRun .anyRoom G c.st (cs.map CS.st) (lastOr c cs).st
  | c, [], cs, h => by
    simp only [CS.run, Option.some.injEq] at h; subst h; exact .refl _
  | c, a :: acts, cs, h => by
    simp only [CS.run, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨c', hc', cs', hcs', rfl⟩ := h
    have hr := CS.run_sound (G := G) hcs'
    show LegalRun _ _ _ _ (lastOr c' cs').st
    exact .step (CS.step_sound hc') hr

/-- A return of `r` is accepted where the call holds exactly the
reference to `r` and no raw block. -/
def retB (c : CS) (r : Nat) : Bool :=
  decide (r < addrSpace) && c.raw.isEmpty &&
  ((r :: c.held.map (·.1)).all fun q => heldFn c.held q == resultRefs r q)

theorem held_of_retB {c : CS} {r : Nat} (h : retB c r = true) : heldFn c.held = resultRefs r := by
  funext q
  simp only [retB, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  by_cases hq : q ∈ r :: c.held.map (·.1)
  · exact h.2 q hq
  · simp only [List.mem_cons, not_or, List.mem_map] at hq
    have hn : c.held.lookup q = none := by
      cases hl : c.held.lookup q with
      | none => rfl
      | some v => exact absurd ⟨(q, v), mem_of_lookup hl, rfl⟩ hq.2
    simp [heldFn, hn, resultRefs, hq.1]

/-- The entry state of a call on `args` from the tracked heap `heap`, the
caller's reserved blocks `pending` (an over-applied exclusive closure's,
retired during the call: `AllocView.retire`), its allocator blocks
`blocks` and bytes `rd`. -/
def entryCS (args : List Nat) (heap : List (Nat × Obj)) (pending blocks : List (Nat × Nat))
    (rd : ByteReader) : CS := ⟨heap, pending, blocks, rd, entryHeld args, []⟩

theorem entryCS_st (args : List Nat) (heap : List (Nat × Obj)) (pending blocks : List (Nat × Nat))
    (rd : ByteReader) :
    (entryCS args heap pending blocks rd).st =
      CallState.entry args ⟨.ofList heap, pending, blocks⟩ rd := by
  simp [entryCS, CS.st, CallState.entry, entryHeld_eq]

/-- **An accepted return satisfies the trusted effect contract**: the
replayed states are a legal run from the entry state to a state holding
exactly the result's reference, with no raw block. -/
theorem callPost_ok_of_check {G : Nat → Prop} {P : CallPolicy} {args : List Nat}
    {heap : List (Nat × Obj)} {pending blocks : List (Nat × Nat)} {rd : ByteReader} {acts : List Act}
    {cs : List CS} {r : Nat} (hrun : (entryCS args heap pending blocks rd).run acts = some cs)
    (hret : retB (lastOr (entryCS args heap pending blocks rd) cs) r = true) :
    CallPost .anyRoom G P args ⟨.ofList heap, pending, blocks⟩ rd ⟨cs.map CS.st, none⟩
      (.ok (r, (lastOr (entryCS args heap pending blocks rd) cs).st.view,
        (lastOr (entryCS args heap pending blocks rd) cs).st.bytes)) := by
  have hl := CS.run_sound (G := G) hrun
  rw [entryCS_st] at hl
  have hr := hret
  simp only [retB, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at hr
  exact ⟨hr.1.1, rfl, _, hl, rfl, rfl, held_of_retB hret, hr.1.2⟩

/-- **An accepted abort satisfies the trusted effect contract**: a legal
prefix, and an end the policy permits. -/
theorem callPost_abort_of_check {G : Nat → Prop} {P : CallPolicy} {args : List Nat}
    {heap : List (Nat × Obj)} {pending blocks : List (Nat × Nat)} {rd : ByteReader} {acts : List Act}
    {cs : List CS} {why : CallEnd} (hrun : (entryCS args heap pending blocks rd).run acts = some cs)
    (hwhy : why.Permitted P) :
    CallPost .anyRoom G P args ⟨.ofList heap, pending, blocks⟩ rd ⟨cs.map CS.st, some why⟩ .abort := by
  have hl := CS.run_sound (G := G) hrun
  rw [entryCS_st] at hl
  exact ⟨⟨_, hl⟩, why, rfl, hwhy⟩

end CallCheck
