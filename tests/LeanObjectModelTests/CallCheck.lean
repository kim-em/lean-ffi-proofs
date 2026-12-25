/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.RCChecks

/-!
# Checking observed runs of compiled closures against the rules

The executable checker of the operation rules' third stage (`closurecheck`,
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

The steps cover every rule but `freeRaw`: `retain`; `drop`, a drop
that does not free, and `dropFree`, one that does, with the deletion
the runtime's loop makes (`delLoop`'s order from the replayed heap, the
survivors' counts, `RCChecks.deletionB` proved to give `Deletion`, and
the survivors' count bytes written, `deletionBytes_of`); `alloc`,
`init` and `publish`; `write`, an in-place update of an object the call
holds exclusively (a reused constructor's fields or tag); and `free`
(`lean_del_object`). `closurecheck` rejects a trace that shows another
(`freeRaw`, an `mi_free` of a raw block; a free or allocation the
runtime makes inside the call outside these) rather than accepting it under a weaker check;
what the trace does not show (a write outside the tracked bytes, or one
undone between two snapshots other than through a traced store) it
cannot reject.
-/

namespace CallCheck

open LeanObjectModel

/-- The address profile the checks of dumped bytes run at: the host's.
The dumps (`fixturecheck`, `contractcheck`, `closurecheck`) are of the
pinned runtime running on the machine the checks run on, a 64-bit Linux
host (`README.md`, *Prerequisites*): x86-64 with four-level paging (the
profile both adapters use), or AArch64 with 48-bit virtual addresses,
whose user mappings reach `2 ^ 48`, past x86-64's `2 ^ 47`. It is chosen
by the target Lean was built for, so it is not a constant the theorems
here can compute with; they hold at any profile. -/
def A : AddrProfile :=
  if System.Platform.target.startsWith "aarch64" then .aarch64_va48 else .x86_64_4level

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
  ⟨⟨.ofList c.heap, c.pending, c.blocks⟩, c.bytes, heldFn c.held, c.raw, []⟩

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

/-- A string rewritten in place stays valid UTF-8 with its length its
characters' count, if it was (`CallStep.write`). -/
def utf8KeptB (o o' : Obj) : Bool :=
  match o.2, o'.2 with
  | .string _ len data, .string _ len' data' => !decide (Utf8Length data len) || decide (Utf8Length data' len')
  | _, _ => true

theorem utf8Kept_of_B {o o' : Obj} (h : utf8KeptB o o' = true) :
    ∀ cap len data cap' len' data', o.2 = .string cap len data → o'.2 = .string cap' len' data' →
      Utf8Length data len → Utf8Length data' len' := by
  intro cap len data cap' len' data' he he' hu
  simp only [utf8KeptB, he, he', Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq] at h
  exact h.resolve_left fun h' => h' hu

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

instance (o o' : Obj) : Decidable (InPlace o o') := by
  unfold InPlace MarkKept; split <;> infer_instance

instance (b : ObjBody) : Decidable (FreeObjectKind b) := by
  unfold FreeObjectKind; split <;> infer_instance

/-! ## Updates for the in-place steps -/

/-- Every entry for `a` replaced by `o`. -/
def setL (l : List (Nat × Obj)) (a : Nat) (o : Obj) : List (Nat × Obj) :=
  l.map fun q => if q.1 = a then (a, o) else q

theorem lookup_setL (l : List (Nat × Obj)) (a : Nat) (o : Obj) (b : Nat) :
    (setL l a o).lookup b = if b = a then (l.lookup a).map (fun _ => o) else l.lookup b := by
  induction l with
  | nil => simp [setL, List.lookup]
  | cons p l ih =>
    obtain ⟨k, x⟩ := p
    simp only [setL, List.map_cons] at ih ⊢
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

theorem ofList_setL {l : List (Nat × Obj)} {a : Nat} {o o' : Obj} (ho : l.lookup a = some o) :
    LeanHeap.ofList (setL l a o') = (LeanHeap.ofList l).set a o' := by
  funext b
  simp only [LeanHeap.ofList, LeanHeap.set, lookup_setL]
  by_cases hb : b = a
  · subst hb; simp [ho]
  · simp [hb]

theorem lookup_filter_ne (l : List (Nat × Obj)) (a b : Nat) :
    (l.filter fun q => q.1 ≠ a).lookup b = if b = a then none else l.lookup b := by
  induction l with
  | nil => simp [List.lookup]
  | cons p l ih =>
    obtain ⟨k, x⟩ := p
    by_cases hk : k = a
    · subst hk
      simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
        ite_false, ih]
      by_cases hb : b = k
      · simp [hb]
      · have e : (b == k) = false := by simpa using hb
        simp [List.lookup, e, hb]
    · simp only [List.filter_cons, ne_eq, hk, not_false_eq_true, decide_true, ite_true, List.lookup]
      split
      · next he =>
        simp only [beq_iff_eq] at he; subst he; simp [hk]
      · next he =>
        rw [ih]

theorem ofList_filter_ne (l : List (Nat × Obj)) (a : Nat) :
    LeanHeap.ofList (l.filter fun q => q.1 ≠ a) = (LeanHeap.ofList l).erase a := by
  funext b
  simp only [LeanHeap.ofList, LeanHeap.erase, lookup_filter_ne]

/-- The tokens with the entries for `ks` set by `f`. -/
def adjHeld (l : List (Nat × Nat)) (ks : List Nat) (f : Nat → Nat) : List (Nat × Nat) :=
  (ks.map fun q => (q, f q)) ++ l

theorem heldFn_adj {l : List (Nat × Nat)} {ks : List Nat} {f : Nat → Nat}
    (h : ∀ q, q ∉ ks → f q = heldFn l q) : heldFn (adjHeld l ks f) = f := by
  funext q
  simp only [heldFn, adjHeld, lookup_append, lookup_map_self]
  by_cases hq : q ∈ ks
  · simp [hq]
  · simp only [hq, ite_false, Option.none_or]
    exact (h q hq).symm

/-! ## Deletions -/

/-- `rd` with each of the byte strings written at its address, the first
listed last. -/
def writeAll (rd : ByteReader) : List (Nat × List UInt8) → ByteReader
  | [] => rd
  | (a, bs) :: l => writeBytes (writeAll rd l) a bs

/-- The ranges written are pairwise apart. -/
def apartAll : List (Nat × List UInt8) → Bool
  | [] => true
  | (a, bs) :: l => (l.all fun p => decide (a + bs.length ≤ p.1 ∨ p.1 + p.2.length ≤ a)) && apartAll l

theorem writeAll_outside {rd : ByteReader} {x : Nat} : ∀ {l : List (Nat × List UInt8)},
    (∀ p ∈ l, x < p.1 ∨ p.1 + p.2.length ≤ x) → writeAll rd l x = rd x
  | [], _ => rfl
  | (a, bs) :: l, h => by
    have ha := h (a, bs) List.mem_cons_self
    simp only [writeAll, writeBytes]
    split
    · simp only at ha; omega
    · exact writeAll_outside fun p hp => h p (List.mem_cons_of_mem _ hp)

theorem bytesAt_writeBytes_apart {r : ByteReader} {a b : Nat} {bs cs : List UInt8}
    (h : BytesAt r b cs) (hap : a + bs.length ≤ b ∨ b + cs.length ≤ a) :
    BytesAt (writeBytes r a bs) b cs := fun i hi => by
  simp only [writeBytes]
  split
  · omega
  · exact h i hi

theorem writeAll_bytesAt {rd : ByteReader} : ∀ {l : List (Nat × List UInt8)} {b : Nat} {cs : List UInt8},
    apartAll l = true → (b, cs) ∈ l → BytesAt (writeAll rd l) b cs
  | [], _, _, _, hm => absurd hm List.not_mem_nil
  | (a, bs) :: l, b, cs, h, hm => by
    simp only [apartAll, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    simp only [writeAll]
    rcases List.mem_cons.mp hm with he | hm
    · simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he; exact writeBytes_bytesAt _ _ _
    · exact bytesAt_writeBytes_apart (writeAll_bytesAt h.2 hm) (h.1 (b, cs) hm)

/-- The count writes of a deletion from `H` to `H'`: each object of `S'`
whose count changed, with its new count's bytes. -/
def rcWrites (H H' : LeanHeap) (S' : List Nat) : List (Nat × List UInt8) :=
  S'.filterMap fun q => match H q, H' q with
    | some o, some o' => if o'.1.rc = o.1.rc then none else some (q, rcBytes o'.1.rc)
    | _, _ => none

theorem mem_rcWrites {H H' : LeanHeap} {S' : List Nat} {p : Nat × List UInt8}
    (h : p ∈ rcWrites H H' S') :
    ∃ o o', H p.1 = some o ∧ H' p.1 = some o' ∧ o'.1.rc ≠ o.1.rc ∧ p.2 = rcBytes o'.1.rc := by
  simp only [rcWrites, List.mem_filterMap] at h
  obtain ⟨q, _, hq⟩ := h
  split at hq
  · next o o' ho ho' =>
    split at hq
    · cases hq
    · next hne => cases hq; exact ⟨o, o', ho, ho', hne, rfl⟩
  · cases hq

/-- The bytes `writeAll` of the count writes leaves are a deletion's. -/
theorem deletionBytes_of {blocks : List (Nat × Nat)} {H H' : LeanHeap} {F S' : List Nat}
    {rd : ByteReader} (hS' : Support H' S') (hap : apartAll (rcWrites H H' S') = true) :
    DeletionBytes blocks H H' F rd (writeAll rd (rcWrites H H' S')) := by
  refine ⟨fun x _ _ h3 => writeAll_outside fun p hp => ?_, fun c o o' ho ho' hne =>
    writeAll_bytesAt hap ?_⟩
  · obtain ⟨o, o', ho, ho', hne, he⟩ := mem_rcWrites hp
    rw [he, rcBytes_length]; exact h3 _ _ _ ho ho' hne
  · simp only [rcWrites, List.mem_filterMap]
    exact ⟨c, hS'.2 c (by simp [ho']), by simp [ho, ho', hne]⟩

/-- The objects a deletion of the objects `F` leaves: the others, each
with the count the references from `F` leave it (dropped when it would
be freed too: `deletionB` then rejects). -/
def survivorsL (heap : List (Nat × Obj)) (F : List Nat) : List (Nat × Obj) :=
  heap.filterMap fun q => if q.1 ∈ F then none else
    (decN q.2.1.rc (edgesFrom (.ofList heap) F q.1)).map fun rc => (q.1, ({ q.2.1 with rc }, q.2.2))

/-! ## Steps -/

/-- The steps the checker replays. -/
inductive Act where
  /-- `lean_inc_ref_n(a, n)`. -/
  | retain (a n : Nat)
  /-- `lean_dec_ref(a)` of an object it does not free. -/
  | drop (a : Nat)
  /-- `lean_dec_ref(a)` of an object it frees, with the deletion. -/
  | dropFree (a : Nat)
  /-- An in-place update of the object at `a` to `o'`, the bytes `bs`
  written at `a`. -/
  | write (a : Nat) (bs : List UInt8) (o' : Obj)
  /-- `lean_del_object(a)`: the free of an object held exclusively. -/
  | free (a : Nat)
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
  | .dropFree a =>
    match c.heap.lookup a with
    | some o =>
      let H := LeanHeap.ofList c.heap
      match delLoop H (c.heap.length + 1) (fun q => ((H q).map (·.1.rc)).getD 0) a [] with
      | some F =>
        let heap' := survivorsL c.heap F
        let L := rcWrites H (.ofList heap') (heap'.map (·.1))
        if 0 < heldFn c.held a ∧ noTasks c.heap = true ∧ decRef o.1.rc = none ∧
            decide (c.heap.map (·.1)).Nodup = true ∧ decide (heap'.map (·.1)).Nodup = true ∧
            RCChecks.deletionB H a F (.ofList heap') (c.heap.map (·.1)) (heap'.map (·.1))
              (c.heap.length + 1) = true ∧
            apartAll L = true then
          some { c with heap := heap', blocks := c.blocks.filter fun b => b.1 ∉ F,
                        bytes := writeAll c.bytes L, held := (a, heldFn c.held a - 1) :: c.held }
        else none
      | none => none
    | none => none
  | .write a bs o' =>
    match c.heap.lookup a with
    | some o =>
      if 0 < heldFn c.held a ∧ o.1.rc = 1 ∧ o'.1.rc = 1 ∧ o'.extent = o.extent ∧ InPlace o o' ∧
          RCChecks.allocBackedB c.st.view a o' = true ∧ notTaskB o' = true ∧ a ∉ o'.2.refs ∧
          (o'.2.refs.all fun q => decide (o'.2.refs.count q ≤ heldFn c.held q + o.2.refs.count q)) = true ∧
          bs.length ≤ o.extent ∧ ObjAt A (writeBytes c.bytes a bs) a o' ∧
          zeroPaddedB (writeBytes c.bytes a bs) a o' = true ∧ utf8KeptB o o' = true then
        some { c with heap := setL c.heap a o', bytes := writeBytes c.bytes a bs,
                      held := adjHeld c.held (o.2.refs ++ o'.2.refs)
                        fun q => heldFn c.held q + o.2.refs.count q - o'.2.refs.count q }
      else none
    | none => none
  | .free a =>
    match c.heap.lookup a with
    | some o =>
      if 0 < heldFn c.held a ∧ o.1.rc = 1 ∧ FreeObjectKind o.2 ∧ (c.blocks.any fun b => b.1 = a) = true then
        some { c with heap := c.heap.filter (fun q => q.1 ≠ a), blocks := c.blocks.filter fun b => b.1 ≠ a,
                      held := adjHeld c.held (a :: o.2.refs)
                        fun q => heldFn c.held q - (if q = a then 1 else 0) + o.2.refs.count q }
      else none
    | none => none
  | .alloc p n =>
    if Packable p ∧ p + n ≤ A.top ∧ n ≤ mallocMax ∧ 0 < n ∧ ObjAddrOK A p n ∧ apartB c p n = true then
      some { c with pending := (p, n) :: c.pending, raw := (p, n) :: c.raw }
    else none
  | .init p bs =>
    if c.raw.any fun b => b.1 = p ∧ bs.length ≤ b.2 then some { c with bytes := writeBytes c.bytes p bs }
    else none
  | .publish p o =>
    if (p, o.extent) ∈ c.raw ∧ ObjAt A c.bytes p o ∧ o.1.rc = 1 ∧ AllocHeader o ∧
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

theorem heldFn_dec (l : List (Nat × Nat)) (a : Nat) :
    heldFn ((a, heldFn l a - 1) :: l) = fun q => heldFn l q - if q = a then 1 else 0 := by
  rw [heldFn_cons]; funext q; split <;> simp_all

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
    CallStep (.anyRoom A) G c.st c'.st := by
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
              fun q => c.st.held q + if q = a then n else 0, c.st.raw, c.st.resv⟩ := by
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
                ⟨c.st.view, c.st.bytes, fun q => c.st.held q - if q = a then 1 else 0, c.st.raw, c.st.resv⟩ := by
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
                  fun q => c.st.held q - if q = a then 1 else 0, c.st.raw, c.st.resv⟩ := by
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
  | dropFree a =>
    simp only [CS.step] at h
    split at h
    · next o ho =>
      split at h
      · next F hF =>
        split at h
        · next hc =>
          cases h
          obtain ⟨hheld, hnt, hdec, hnd, hnd', hdel, hap⟩ := hc
          simp only [decide_eq_true_eq] at hnd hnd'
          simp only [CS.st, heldFn_dec]
          refine CallStep.drop hheld (taskFree_of_noTasks hnt a) ⟨o, ho, ?_⟩
          simp only [hdec]
          exact ⟨F, _, RCChecks.deletion_of_B (RCChecks.support_ofList hnd) (RCChecks.support_ofList hnd') hdel,
            rfl, deletionBytes_of (RCChecks.support_ofList hnd') hap⟩
        · cases h
      · cases h
    · cases h
  | write a bs o' =>
    simp only [CS.step] at h
    split at h
    · next o ho =>
      split at h
      · next hc =>
        cases h
        obtain ⟨hheld, hrc, hrc', hext, hip, hab, hnt, hself, hcnt, hlen, hat, hzp, hutf⟩ := hc
        have hh : heldFn (adjHeld c.held (o.2.refs ++ o'.2.refs)
            fun q => heldFn c.held q + o.2.refs.count q - o'.2.refs.count q) =
            fun q => heldFn c.held q + o.2.refs.count q - o'.2.refs.count q := by
          refine heldFn_adj fun q hq => ?_
          simp only [List.mem_append, not_or] at hq
          simp [List.count_eq_zero_of_not_mem hq.1, List.count_eq_zero_of_not_mem hq.2]
        simp only [CS.st, hh, ofList_setL ho]
        refine CallStep.write (o := o) hheld ho hrc hrc' hext hip (RCChecks.allocBacked_of_B hab)
          (notTask_of_B hnt) hself (fun q => ?_) (fun x hx => ?_) hat (zeroPadded_of_B hzp)
          (utf8Kept_of_B hutf)
        · by_cases hq : q ∈ o'.2.refs
          · exact of_decide_eq_true (List.all_eq_true.mp hcnt q hq)
          · simp [List.count_eq_zero_of_not_mem hq]
        · exact writeBytes_writesOnly c.bytes a bs x (by omega)
      · cases h
    · cases h
  | free a =>
    simp only [CS.step] at h
    split at h
    · next o ho =>
      split at h
      · next hc =>
        cases h
        obtain ⟨hheld, hrc, hk, hb⟩ := hc
        obtain ⟨⟨q, n⟩, hqm, hq⟩ := List.any_eq_true.mp hb
        simp only [decide_eq_true_eq] at hq
        subst hq
        have hh : heldFn (adjHeld c.held (q :: o.2.refs)
            fun x => heldFn c.held x - (if x = q then 1 else 0) + o.2.refs.count x) =
            fun x => heldFn c.held x - (if x = q then 1 else 0) + o.2.refs.count x := by
          refine heldFn_adj fun x hx => ?_
          simp only [List.mem_cons, not_or] at hx
          simp [hx.1, List.count_eq_zero_of_not_mem hx.2]
        simp only [CS.st, hh, ofList_filter_ne]
        exact CallStep.free (V' := c.st.view.freeObj q) (rd' := c.bytes) hheld ho hrc hk
          ⟨o, n, ho, hqm, rfl, fun _ _ => rfl⟩
      · cases h
    · cases h
  | alloc p n =>
    simp only [CS.step] at h
    split at h
    · next hc =>
      cases h
      obtain ⟨hpk, hmax, hmal, hpos, hok, hap⟩ := hc
      exact CallStep.alloc (V' := { c.st.view with pending := (p, n) :: c.st.view.pending })
        (rd' := c.bytes) hpk hmax hmal ⟨hpos, hok.2.2, hok, apart_of_B hap, rfl, fun _ _ => rfl⟩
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
            c.st.raw.erase (p, o.extent), c.st.resv⟩ := by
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
    c.run acts = some cs → LegalRun (.anyRoom A) G c.st (cs.map CS.st) (lastOr c cs).st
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
    CallPost (.anyRoom A) G P args ⟨.ofList heap, pending, blocks⟩ rd ⟨cs.map CS.st, none⟩
      (.ok (r, (lastOr (entryCS args heap pending blocks rd) cs).st.view,
        (lastOr (entryCS args heap pending blocks rd) cs).st.bytes)) := by
  have hl := CS.run_sound (G := G) hrun
  rw [entryCS_st] at hl
  have hr := hret
  simp only [retB, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at hr
  exact ⟨hr.1.1, rfl, _, hl, rfl, rfl, held_of_retB hret, hr.1.2, rfl⟩

/-- **An accepted abort satisfies the trusted effect contract**: a legal
prefix, and an end the policy permits. -/
theorem callPost_abort_of_check {G : Nat → Prop} {P : CallPolicy} {args : List Nat}
    {heap : List (Nat × Obj)} {pending blocks : List (Nat × Nat)} {rd : ByteReader} {acts : List Act}
    {cs : List CS} {why : CallEnd} (hrun : (entryCS args heap pending blocks rd).run acts = some cs)
    (hwhy : why.Permitted A P) :
    CallPost (.anyRoom A) G P args ⟨.ofList heap, pending, blocks⟩ rd ⟨cs.map CS.st, some why⟩ .abort := by
  have hl := CS.run_sound (G := G) hrun
  rw [entryCS_st] at hl
  exact ⟨⟨_, hl⟩, why, rfl, hwhy⟩

end CallCheck
