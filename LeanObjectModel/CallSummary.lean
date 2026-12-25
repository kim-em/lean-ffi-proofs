/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.CallRules
public import LeanObjectModel.CopyFacts
public import LeanObjectModel.Ownership
public import LeanObjectModel.ResultFacts

/-!
# The call summary (under the operation rules)

What a caller of opaque compiled code may conclude from the trusted
operation rules (`CallRules.lean`), without looking inside the callee.
Everything here is proved.

A caller describes what it keeps through the call with a `CallFrame`:
the references held outside the call (`ext`: the caller's own, other
frames' and the declared globals'), and the blocks it has reserved
(`reserved`, pending blocks such as `apply_oversat`'s retired closure).
`CallInv` is the invariant every legal step preserves (`CallStep.inv`):
the view consistent, the counts sound for `ext` plus the call's tokens,
every token and every reference in `ext` to a live object, the raw
blocks the call's and pending, the reserved blocks pending and not the
call's, and everything the call can read allocator-backed and packable
(`DropStorage`, a drop's storage conditions; that a drop reaches no
task is asked of each drop, `TaskFree`). `EntryOK` is that invariant at
entry.

Each step also keeps the caller's part (`StepFrame`): every object
reachable from `ext` (`Protected`) keeps its shape and its allocator
block, and its bytes other than `m_rc`, with the reserved blocks' bytes
(`ProtByte`), are unchanged. The frame is checked at every step, so it holds at every
state of the observed trace (`LegalRun.summary`, `CallPost.trace`, for
returns and aborts alike), not only at its end: a write to the caller's
part that a later step restores is not a legal run.

`CallPost.summary` is the theorem for a return: the view consistent;
`RCSoundMT` for the caller's references plus the result's
(`RC balance`, derived from the rules, not trusted); the result live,
and in the domain of a drop when it reaches no task (`TaskFree`); the
frame; the reserved blocks still pending. `CallPost.keeps_dropStorage`
carries the storage conditions of the caller's drops
through the call. `CallPost.keeps_repr` carries a local representation fact at
a word the caller refers to through the call. `CallInv.dropPre` shows
that every drop a legal run makes is in `DecRef`'s domain.

Non-vacuity: `entryOK_of` builds `EntryOK` from its parts, and `tests/LeanObjectModelTests/CallRules.lean` has
legal runs for an identity callee, a callee that allocates a `String`,
and one that drops a capture, with their summaries.
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile}

/-- What a caller keeps through a call: the references held outside it
(`ext`, every frame's and every global's), and the pending blocks it has
reserved. -/
structure CallFrame where
  ext : Nat → Nat
  reserved : List (Nat × Nat)

/-- The objects reachable from `roots`, with a tracked count, are in
the domain of a drop (`DropPre`'s storage conditions, asked here of
everything the roots reach, which includes what any drop of one of them
can free): allocator-backed with their allocation size, and at a
packable address. That they are
not tasks is asked of each drop (`TaskFree`), not of the call's whole
reach. -/
def DropStorage (V : AllocView) (roots : Nat → Prop) : Prop :=
  ∀ c, Reachable V.heap roots c → ∀ o, V.heap c = some o → (rcKind o.1.rc).logical.isSome →
    AllocBacked V c o ∧ Packable c

/-- The invariant of a call with frame `F` and globals `G`, which every
operation keeps (`CallStep.inv`). -/
structure CallInv (A : AddrProfile) (F : CallFrame) (G : Nat → Prop) (s : CallState) : Prop where
  wf : s.view.WF A s.bytes
  sound : RCSoundMT s.view.heap (fun q => F.ext q + s.held q)
  held_live : ∀ q, 0 < s.held q → s.view.heap.Live q
  ext_live : ∀ q, 0 < F.ext q → s.view.heap.Live q
  globals : ∀ g, G g → 0 < F.ext g
  raw_nodup : s.raw.Nodup
  raw_pending : ∀ b ∈ s.raw, b ∈ s.view.pending
  raw_packable : ∀ b ∈ s.raw, Packable b.1
  reserved : ∀ b ∈ F.reserved, b ∈ s.view.pending ∧ b ∉ s.raw
  storage : DropStorage s.view (fun q => 0 < s.held q ∨ G q)
  resv_nodup : s.resv.Nodup
  resv_pending : ∀ b ∈ s.resv, b ∈ s.view.pending
  resv_raw : ∀ b ∈ s.resv, b ∉ s.raw
  reserved_resv : ∀ b ∈ F.reserved, b ∉ s.resv

/-- The entry conditions of a call on `args` from `V` and `rd`, with
frame `F` and globals `G`: the invariant at the entry state. So the
arguments' references are the call's (`argRefs`), on top of `F.ext`; the
non-scalar arguments are live; every global is referred to from
outside (its variable's reference); and the arguments' and globals'
reach is allocator-backed and packable (`DropStorage`). -/
abbrev EntryOK (A : AddrProfile) (F : CallFrame) (G : Nat → Prop) (args : List Nat) (V : AllocView)
    (rd : ByteReader) : Prop :=
  CallInv A F G (CallState.entry args V rd)

/-- The objects the caller's references reach. -/
def Protected (F : CallFrame) (H : LeanHeap) : Nat → Prop :=
  Reachable H fun q => 0 < F.ext q

/-- The bytes the caller keeps: those of its reserved blocks, and those
of each object its references reach, but its count (`m_rc`, the first
four bytes), which a retain or a drop of a shared object writes. -/
def ProtByte (F : CallFrame) (V : AllocView) (x : Nat) : Prop :=
  (∃ b ∈ F.reserved, b.1 ≤ x ∧ x < b.1 + b.2) ∨
    ∃ c o, Protected F V.heap c ∧ V.heap c = some o ∧ c + 4 ≤ x ∧ x < c + o.extent

/-- The caller's part is unchanged from `s` to `s'`: the objects its
references reach keep their shapes and their allocator blocks, and
none starts being tracked, and the bytes it keeps their values. -/
structure StepFrame (F : CallFrame) (s s' : CallState) : Prop where
  shape : ∀ c, Protected F s.view.heap c → SameShape s.view.heap s'.view.heap c
  bytes : ∀ x, ProtByte F s.view x → s'.bytes x = s.bytes x
  blocks : ∀ c n, Protected F s.view.heap c → (c, n) ∈ s.view.blocks → (c, n) ∈ s'.view.blocks
  tracked : ∀ c o', Protected F s.view.heap c → s'.view.heap c = some o' →
    (rcKind o'.1.rc).logical.isSome → ∃ o, s.view.heap c = some o ∧ (rcKind o.1.rc).logical.isSome


/-- **What `roots` reach in `H` without passing through an object of
`X`**: an object of `X` is reached, but no edge out of it is followed.
With `X` the refs a call exchanges, an exchanged ref's slot is the cut:
what only that slot reaches may be exchanged out and freed. -/
inductive ReachOff (H : LeanHeap) (X roots : Nat → Prop) : Nat → Prop
  | root {a : Nat} : roots a → ReachOff H X roots a
  | edge {a b : Nat} {o : Obj} : ReachOff H X roots a → ¬ X a → H a = some o → b ∈ o.2.refs →
      ReachOff H X roots b

/-- **The objects the caller's references reach without passing an
object of `X`** (`ReachOff`; `Protected` with no cut). -/
def ProtectedCut (X : Nat → Prop) (F : CallFrame) (H : LeanHeap) : Nat → Prop :=
  ReachOff H X fun q => 0 < F.ext q

/-- **`H'` keeps `H`'s shape at `c`, or `c` is a ref in both, of the
same size, tag and `m_other`**, its slot's word free to change. -/
def RefShape (H H' : LeanHeap) (c : Nat) : Prop :=
  SameShape H H' c ∨
    ∃ (hd hd' : ObjHdr) (size v v' : Nat), H c = some (hd, .sealed .ref size [v]) ∧
      H' c = some (hd', .sealed .ref size [v']) ∧ hd'.tag = hd.tag ∧ hd'.other = hd.other

/-- The bytes the caller keeps across a call that may exchange the refs
of `X`: those of its reserved blocks; those of each object off `X` its
references reach without passing `X` (`ProtectedCut`) but its count;
and of each such object of `X`, only the four bytes after its count
(its header's tag, `m_other` and `m_cs_sz`), not its count nor its
slot. -/
def ProtByteCut (X : Nat → Prop) (F : CallFrame) (V : AllocView) (x : Nat) : Prop :=
  (∃ b ∈ F.reserved, b.1 ≤ x ∧ x < b.1 + b.2) ∨
    ∃ c o, ProtectedCut X F V.heap c ∧ V.heap c = some o ∧
      ((¬ X c ∧ c + 4 ≤ x ∧ x < c + o.extent) ∨ (X c ∧ c + 4 ≤ x ∧ x < c + 8))

/-- **The caller's part reached without passing a ref of `X` is
unchanged** from `s` to `s'` (`StepFrame` with the cut `X`): the objects
of `ProtectedCut` off `X` keep their shapes, those of `X` among them
their ref shape (`RefShape`), all of them their allocator blocks and
none starts being tracked, and the bytes kept (`ProtByteCut`) their
values. -/
structure StepFrameCut (X : Nat → Prop) (F : CallFrame) (s s' : CallState) : Prop where
  shape : ∀ c, ProtectedCut X F s.view.heap c → ¬ X c → SameShape s.view.heap s'.view.heap c
  refShape : ∀ c, ProtectedCut X F s.view.heap c → X c → RefShape s.view.heap s'.view.heap c
  bytes : ∀ x, ProtByteCut X F s.view x → s'.bytes x = s.bytes x
  blocks : ∀ c n, ProtectedCut X F s.view.heap c → (c, n) ∈ s.view.blocks → (c, n) ∈ s'.view.blocks
  tracked : ∀ c o', ProtectedCut X F s.view.heap c → s'.view.heap c = some o' →
    (rcKind o'.1.rc).logical.isSome → ∃ o, s.view.heap c = some o ∧ (rcKind o.1.rc).logical.isSome

/-! ## Generic facts -/

theorem RCSoundMT.mono {H : LeanHeap} {e e' : Nat → Nat} (h : RCSoundMT H e)
    (hle : ∀ x, (H x).isSome → e' x ≤ e x) : RCSoundMT H e' := by
  obtain ⟨S, hS, hb⟩ := h
  refine ⟨S, hS, fun a o n ha hn => ?_⟩
  have := hb a o n ha hn
  have := hle a (by simp [ha])
  omega

/-- The references to `x` from `S`, after the object at `a ∈ S` alone
changed. -/
theorem edgesFrom_update {H H' : LeanHeap} {S : List Nat} {a x : Nat} (hS : S.Nodup) (haS : a ∈ S)
    (hsame : ∀ b, b ≠ a → H' b = H b) :
    edgesFrom H' S x + ((H a).map fun o => o.2.refs.count x).getD 0 =
      edgesFrom H S x + ((H' a).map fun o => o.2.refs.count x).getD 0 := by
  have hp := List.perm_cons_erase haS
  rw [edgesFrom_perm hp, edgesFrom_perm (H := H) hp, edgesFrom_cons, edgesFrom_cons,
    edgesFrom_congr (H := H') (H' := H) (A := S.erase a) (fun b hb => by
      rw [hsame b ((List.Nodup.mem_erase_iff hS).mp hb).1])]
  omega

/-- Reachability in `H'` from `R'`, transferred to a property `P`. -/
theorem Reachable.lift {H : LeanHeap} {R : Nat → Prop} {P : Nat → Prop} (hR : ∀ c, R c → P c)
    (hE : ∀ a o b, H a = some o → b ∈ o.2.refs → P a → P b) {c : Nat} (h : Reachable H R c) :
    P c := by
  induction h with
  | root h => exact hR _ h
  | edge _ ha hb ih => exact hE _ _ _ ha hb ih

/-- The objects reachable in a closed heap are live, when the roots are. -/
theorem Reachable.live {H : LeanHeap} {R : Nat → Prop} (hcl : H.Closed) (hR : ∀ c, R c → H.Live c)
    {c : Nat} (h : Reachable H R c) : H.Live c :=
  h.lift hR fun _ _ _ ha hb _ => hcl _ _ ha _ hb

theorem Reachable.mono_roots {H : LeanHeap} {R R' : Nat → Prop} (hR : ∀ c, R c → R' c) {c : Nat}
    (h : Reachable H R c) : Reachable H R' c :=
  h.lift (fun c hc => .root (hR c hc)) fun _ _ _ ha hb ih => .edge ih ha hb

/-- Protected objects are live. -/
theorem Protected.live {F : CallFrame} {G : Nat → Prop} {s : CallState} (hI : CallInv A F G s)
    {c : Nat} (h : Protected F s.view.heap c) : s.view.heap.Live c :=
  Reachable.live hI.wf.1.2.1 hI.ext_live h

/-- An object the call holds at a single-threaded count of 1 is the
call's alone: no other reference outside, no reference in the heap, the
call's one token. -/
theorem CallInv.exclusive {F : CallFrame} {G : Nat → Prop} {s : CallState} (hI : CallInv A F G s)
    {a : Nat} {o : Obj} (ha : s.view.heap a = some o) (h1 : o.1.rc = 1) (hh : 0 < s.held a) :
    F.ext a = 0 ∧ s.held a = 1 ∧ NoRefsTo s.view.heap a := by
  have := Uniq.sole hI.sound.toRCSound ⟨o, ha, h1⟩ (show 1 ≤ F.ext a + s.held a by omega)
  exact ⟨by omega, by omega, this.2⟩

/-- An object the call holds exclusively is not the caller's. -/
theorem CallInv.not_protected {F : CallFrame} {G : Nat → Prop} {s : CallState} (hI : CallInv A F G s)
    {a : Nat} {o : Obj} (ha : s.view.heap a = some o) (h1 : o.1.rc = 1) (hh : 0 < s.held a) :
    ¬ Protected F s.view.heap a := by
  obtain ⟨he, -, hno⟩ := hI.exclusive ha h1 hh
  intro h
  cases h with
  | root h => omega
  | edge _ hb hr => exact hno _ _ hb hr

/-- A byte the caller keeps is outside a range `[p, p + n)` apart from
the reserved blocks and from every protected object but its count. -/
theorem ProtByte.out {F : CallFrame} {V : AllocView} {x p n : Nat} (h : ProtByte F V x)
    (hres : ∀ b ∈ F.reserved, p + n ≤ b.1 ∨ b.1 + b.2 ≤ p)
    (hobj : ∀ c o, Protected F V.heap c → V.heap c = some o → p + n ≤ c + 4 ∨ c + o.extent ≤ p) :
    x < p ∨ p + n ≤ x := by
  rcases h with ⟨b, hb, h1, h2⟩ | ⟨c, o, hc, ho, h1, h2⟩
  · rcases hres b hb with h | h <;> omega
  · rcases hobj c o hc ho with h | h <;> omega

/-- The reserved blocks are apart from every object. -/
theorem CallInv.reserved_apart {F : CallFrame} {G : Nat → Prop} {s : CallState} (hI : CallInv A F G s)
    {b : Nat × Nat} (hb : b ∈ F.reserved) {c : Nat} {o : Obj} (hc : s.view.heap c = some o) :
    b.1 + b.2 ≤ c ∨ c + o.extent ≤ b.1 :=
  (hI.wf.2.2.1 b (hI.reserved b hb).1).2.2.1 c o hc

/-- A range of an object's extent, the object's own, keeps clear of the
protected objects but its own count, when the object is not protected. -/
theorem CallInv.obj_apart {F : CallFrame} {G : Nat → Prop} {s : CallState} (hI : CallInv A F G s)
    {a : Nat} {oa : Obj} (ha : s.view.heap a = some oa) (hnp : ¬ Protected F s.view.heap a) :
    ∀ c o, Protected F s.view.heap c → s.view.heap c = some o →
      a + oa.extent ≤ c + 4 ∨ c + o.extent ≤ a := by
  intro c o hc ho
  have hca : c ≠ a := fun e => hnp (e ▸ hc)
  rcases hI.wf.1.2.2 a c oa o ha ho (Ne.symm hca) with h | h <;> omega


/-- `DropStorage` carries over to a new view in which everything
reachable was reachable before, with the same body, extent and block
and a count that was tracked if it is, or is an object `Q` covers. -/
theorem DropStorage.transfer {V V' : AllocView} {R R' Q : Nat → Prop} (hS : DropStorage V R)
    (hreach : ∀ c, Reachable V'.heap R' c → Reachable V.heap R c ∨ Q c)
    (hQ : ∀ c o', Q c → V'.heap c = some o' → (rcKind o'.1.rc).logical.isSome →
      AllocBacked V' c o' ∧ Packable c)
    (hobj : ∀ c o', V'.heap c = some o' → (rcKind o'.1.rc).logical.isSome → Reachable V.heap R c →
      ¬ Q c → ∃ o, V.heap c = some o ∧ (rcKind o.1.rc).logical.isSome ∧ o'.2 = o.2 ∧
        o'.extent = o.extent)
    (hkeep : ∀ c n, (V'.heap c).isSome → ¬ Q c → (c, n) ∈ V.blocks → (c, n) ∈ V'.blocks) :
    DropStorage V' R' := by
  intro c hc o' ho' ht
  by_cases hq : Q c
  · exact hQ c o' hq ho' ht
  · have hr := (hreach c hc).resolve_right hq
    obtain ⟨o, ho, ht0, hb, he⟩ := hobj c o' ho' ht hr hq
    obtain ⟨hab, hpk⟩ := hS c hr o ho ht0
    exact ⟨hab.transfer hb he fun n hn => hkeep c n (by simp [ho']) hq hn, hpk⟩

/-- The protected objects of a later view are those of the earlier one,
when the earlier ones keep their shapes. -/
theorem Protected.of_shape {F : CallFrame} {H H' : LeanHeap}
    (hsh : ∀ c, Protected F H c → SameShape H H' c) {c : Nat} :
    Protected F H' c ↔ Protected F H c := by
  constructor
  · intro h
    refine h.lift (fun c hc => .root hc) fun a o' b ha hb hpa => ?_
    have := hsh a hpa
    unfold SameShape at this; rw [ha] at this
    cases h0 : H a with
    | none => rw [h0] at this; cases this
    | some o =>
      rw [h0] at this
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at this
      exact .edge hpa h0 (this.2.2 ▸ hb)
  · intro h
    refine h.lift (P := fun c => Protected F H c ∧ Protected F H' c)
      (fun c hc => ⟨.root hc, .root hc⟩) (fun a o b ha hb hpa => ⟨.edge hpa.1 ha hb, ?_⟩) |>.2
    have := hsh a hpa.1
    unfold SameShape at this; rw [ha] at this
    cases h0 : H' a with
    | none => rw [h0] at this; cases this
    | some o' =>
      rw [h0] at this
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at this
      exact .edge hpa.2 h0 (this.2.2 ▸ hb)

theorem SameShape.extent {H H' : LeanHeap} {c : Nat} {o o' : Obj} (h : SameShape H H' c)
    (ho : H c = Option.some o) (ho' : H' c = Option.some o') : o'.extent = o.extent := by
  unfold SameShape at h; rw [ho, ho'] at h
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨hd, b⟩ := o; obtain ⟨hd', b'⟩ := o'
  obtain ⟨-, h2, h3⟩ := h
  simp only at h2 h3; subst h3
  exact Obj.extent_of_other _ h2.symm

/-- The bytes the caller keeps are the same set in a later view whose
protected objects kept their shapes. -/
theorem ProtByte.of_shape {F : CallFrame} {V V' : AllocView}
    (hsh : ∀ c, Protected F V.heap c → SameShape V.heap V'.heap c) {x : Nat} :
    ProtByte F V' x ↔ ProtByte F V x := by
  constructor
  · rintro (h | ⟨c, o', hc, ho', h1, h2⟩)
    · exact .inl h
    · have hc0 := (Protected.of_shape hsh).mp hc
      have := hsh c hc0
      unfold SameShape at this; rw [ho'] at this
      cases h0 : V.heap c with
      | none => rw [h0] at this; cases this
      | some o =>
        exact .inr ⟨c, o, hc0, h0, h1, by rw [← (hsh c hc0).extent h0 ho']; exact h2⟩
  · rintro (h | ⟨c, o, hc, ho, h1, h2⟩)
    · exact .inl h
    · have := hsh c hc
      unfold SameShape at this; rw [ho] at this
      cases h0 : V'.heap c with
      | none => rw [h0] at this; cases this
      | some o' =>
        exact .inr ⟨c, o', (Protected.of_shape hsh).mpr hc, h0, h1,
          by rw [(hsh c hc).extent ho h0]; exact h2⟩

/-- A write to an object's count (its first four bytes) keeps clear of
the bytes the caller keeps. -/
theorem CallInv.rc_apart {F : CallFrame} {G : Nat → Prop} {s : CallState} (hI : CallInv A F G s)
    {a : Nat} {oa : Obj} (ha : s.view.heap a = some oa) {x : Nat} (hx : ProtByte F s.view x) :
    x < a ∨ a + 4 ≤ x := by
  have h8 := Obj.extent_ge (hI.wf.1.1 a oa ha).2.1
  refine hx.out (fun b hb => ?_) fun c o _ ho => ?_
  · rcases hI.reserved_apart hb ha with h | h
    · exact .inr h
    · exact .inl (by omega)
  · by_cases hca : c = a
    · subst hca; exact .inl (Nat.le_refl _)
    · rcases hI.wf.1.2.2 a c oa o ha ho (Ne.symm hca) with h | h
      · exact .inl (by omega)
      · exact .inr h


/-- What a drop does, abstractly: the pending blocks stay; every object
after it is an object before it with its body, `m_other`, tag and block,
whose count was tracked if it is; nothing appears; an object still
referred to from outside besides by the dropped reference, or from a
survivor, survives; and only the freed objects' storage and the counts
of objects change in the bytes. -/
theorem DecRef.char {V V' : AllocView} {rd rd' : ByteReader} {T : Nat → Nat} {a : Nat}
    (hV : V.WF A rd) (hS : RCSoundMT V.heap T) (hext : 1 ≤ T a)
    (h : DecRef a V rd (.ok (V', rd'))) :
    V'.pending = V.pending ∧
    (∀ c o', V'.heap c = some o' → ∃ o, V.heap c = some o ∧ o'.2 = o.2 ∧ o'.1.other = o.1.other ∧
      o'.1.tag = o.1.tag ∧ ((rcKind o'.1.rc).logical.isSome → (rcKind o.1.rc).logical.isSome) ∧
      ∀ n, (c, n) ∈ V.blocks → (c, n) ∈ V'.blocks) ∧
    (∀ q, (V.heap q).isSome → single a q < T q → (V'.heap q).isSome) ∧
    (∀ b ob' c, V'.heap b = some ob' → c ∈ ob'.2.refs → (V'.heap c).isSome) ∧
    (∀ x, (∀ c o, V.heap c = some o → V'.heap c = none → x < c ∨ c + o.extent ≤ x) →
      (∀ c n, (c, n) ∈ V.blocks → V'.heap c = none → x < c ∨ c + n ≤ x) →
      (∀ c o, V.heap c = some o → x < c ∨ c + 4 ≤ x) → rd' x = rd x) := by
  have hcl := hV.1.2.1
  obtain ⟨oa, ha, h⟩ := h
  have hr := Obj.rcRange (hV.1.objAt ha).2.1
  split at h
  · next rc' hd =>
    split at h
    · obtain ⟨rfl, rfl⟩ := h
      refine ⟨rfl, fun c o' ho' => ⟨o', ho', rfl, rfl, rfl, id, fun _ h => h⟩,
        fun _ h _ => h, fun b ob' c hb hc => hcl b ob' hb c hc, fun _ _ _ _ => rfl⟩
    · obtain ⟨o₀, h₀, rfl, hw, -⟩ := h
      rw [ha] at h₀; cases h₀
      refine ⟨rfl, fun c o' ho' => ?_, fun q hq _ => ?_, fun b ob' c hb hc => ?_,
        fun x _ _ h3 => hw x (h3 a oa ha)⟩
      · obtain ⟨o, h0, hb, -, hne⟩ := setRc_some ho'
        refine ⟨o, h0, hb, ?_, ?_, fun ht => ?_, fun _ h => h⟩
        · by_cases hca : c = a
          · subst hca; rw [ha] at h0; cases h0
            simp only [LeanHeap.setRc, ite_true, ha, Option.map_some, Option.some.injEq] at ho'
            subst ho'; rfl
          · rw [hne hca]
        · by_cases hca : c = a
          · subst hca; rw [ha] at h0; cases h0
            simp only [LeanHeap.setRc, ite_true, ha, Option.map_some, Option.some.injEq] at ho'
            subst ho'; rfl
          · rw [hne hca]
        · by_cases hca : c = a
          · subst hca; rw [ha] at h0; cases h0
            simp only [LeanHeap.setRc, ite_true, ha, Option.map_some, Option.some.injEq] at ho'
            subst ho'
            obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp ht
            have hstep := (decN_countStep hr (k := 1) (by rw [decN_one]; exact hd)).1
            obtain ⟨m₀, hm₀, -⟩ := hstep.logical (n' := m) hm
            simp [hm₀]
          · rw [hne hca] at ht; exact ht
      · have : (V.heap.setRc a rc').Live q := setRc_live.mpr hq
        exact this
      · obtain ⟨o, h0, hbo, -, -⟩ := setRc_some hb
        exact setRc_live.mpr (hcl b o h0 c (hbo ▸ hc))
  · obtain ⟨F, H', hD, rfl, hB⟩ := h
    refine ⟨rfl, fun c o' ho' => ?_, fun q hq hlt => ?_, fun b ob' c hb hc => ?_,
      fun x h1 h2 h3 => hB.1 x (fun c hc o ho => h1 c o ho (hD.freed c hc))
        (fun c hc n hn => h2 c n hn (hD.freed c hc)) fun c o o' ho _ _ => h3 c o ho⟩
    · have hcF : c ∉ F := fun hm => by simp [hD.freed c hm] at ho'
      cases h0 : V.heap c with
      | none => simp [hD.absent c h0] at ho'
      | some o =>
        obtain ⟨rc', hdc, h'⟩ := hD.survivors c o h0 hcF
        rw [show H' c = some o' from ho', Option.some.injEq] at h'
        subst h'
        refine ⟨o, rfl, rfl, rfl, rfl, fun ht => ?_, fun n hn => ?_⟩
        · obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp ht
          have hstep := (decN_countStep (Obj.rcRange (hV.1.objAt h0).2.1) hdc).1
          obtain ⟨m₀, hm₀, -⟩ := hstep.logical (n' := m) hm
          simp [hm₀]
        · simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨hn, hcF⟩
    · have hqF := hD.keeps_held hS hlt
      obtain ⟨o, h0⟩ := Option.isSome_iff_exists.mp hq
      obtain ⟨rc', -, h'⟩ := hD.survivors q o h0 hqF
      simp [h']
    · have hcF := hD.no_dangling hV.1 hS hext hb hc
      have hbF : b ∉ F := fun hm => by simp [hD.freed b hm] at hb
      cases h0 : V.heap b with
      | none => simp [hD.absent b h0] at hb
      | some ob =>
        obtain ⟨rc', -, h'⟩ := hD.survivors b ob h0 hbF
        rw [show H' b = some ob' from hb, Option.some.injEq] at h'; subst h'
        obtain ⟨oc, hoc⟩ := Option.isSome_iff_exists.mp (hcl b ob h0 c hc)
        obtain ⟨rc'', -, h''⟩ := hD.survivors c oc hoc hcF
        simp [h'']


theorem SameShape.of_same {H H' : LeanHeap} {c : Nat} {o o' : Obj} (ho : H c = Option.some o)
    (ho' : H' c = Option.some o') (hb : o'.2 = o.2) (hother : o'.1.other = o.1.other)
    (htag : o'.1.tag = o.1.tag) : SameShape H H' c := by
  unfold SameShape; rw [ho, ho']; simp [hb, hother, htag]


/-- Replacing an object in place by one of the same extent, writing only
its extent, keeps the view consistent, when the new object's references
are to objects of the heap. -/
theorem AllocView.WF.replace {V : AllocView} {rd rd' : ByteReader} {a : Nat} {o o' : Obj}
    (hV : V.WF A rd) (ha : V.heap a = some o) (he : o'.extent = o.extent)
    (hw : WritesOnly rd rd' a o.extent) (ho' : ObjAt A rd' a o')
    (hrefs : ∀ r ∈ o'.2.refs, V.heap.Live r) :
    ({ V with heap := V.heap.set a o' } : AllocView).WF A rd' := by
  obtain ⟨⟨hobj, hcl, hdis⟩, hnd, hb, hbnd, hbl, hW⟩ := hV
  have hlive : ∀ r, V.heap.Live r → (V.heap.set a o').Live r := fun r hr => by
    simp only [LeanHeap.Live, LeanHeap.set] at hr ⊢
    split <;> simp_all
  have hsome : ∀ c oc, (V.heap.set a o') c = some oc →
      ∃ oc₀, V.heap c = some oc₀ ∧ oc.extent = oc₀.extent ∧ (c ≠ a → oc = oc₀) := fun c oc h => by
    simp only [LeanHeap.set] at h
    split at h
    · cases h; subst_vars; exact ⟨o, ha, he, fun h => absurd rfl h⟩
    · exact ⟨oc, h, rfl, fun _ => rfl⟩
  refine ⟨⟨fun c oc h => ?_, fun c oc h r hr => ?_, fun c d oc od hc hd hne => ?_⟩, hnd,
    fun q hq => ?_, hbnd, fun b hbm => ?_, hW.of_agree hw (hobj a o ha).1.2.2⟩
  · simp only [LeanHeap.set] at h
    split at h
    · cases h; subst_vars; exact ho'
    · next hca =>
      refine (hobj c oc h).frame fun x h1 h2 => hw x ?_
      rcases hdis a c o oc ha h (Ne.symm hca) with h3 | h3 <;> omega
  · simp only [LeanHeap.set] at h
    split at h
    · cases h; exact hlive r (hrefs r hr)
    · exact hlive r (hcl c oc h r hr)
  · obtain ⟨oc₀, hc0, hce, -⟩ := hsome c oc hc
    obtain ⟨od₀, hd0, hde, -⟩ := hsome d od hd
    rw [hce, hde]; exact hdis c d oc₀ od₀ hc0 hd0 hne
  · obtain ⟨h0, hok, hqH, hqP⟩ := hb q hq
    refine ⟨h0, hok, fun c oc h => ?_, hqP⟩
    obtain ⟨oc₀, hc0, hce, -⟩ := hsome c oc h
    rw [hce]; exact hqH c oc₀ hc0
  · refine (hbl b hbm).transfer (fun o₀ h0 => ?_) (fun c oc' h _ => .inl ?_) fun q hq => .inl hq
    · by_cases hba : b.1 = a
      · rw [hba] at h0 ⊢; rw [ha] at h0; cases h0
        exact ⟨o', by simp [LeanHeap.set], he⟩
      · exact ⟨o₀, by simp [LeanHeap.set, hba, h0], rfl⟩
    · obtain ⟨oc₀, hc0, hce, -⟩ := hsome c oc' h
      exact ⟨oc₀, hc0, hce⟩

/-- An allocator block recorded with an object's extent backs it, at
every kind. -/
theorem AllocBacked.of_extent {V : AllocView} {c : Nat} {o : Obj} (h : (c, o.extent) ∈ V.blocks) :
    AllocBacked V c o := by
  obtain ⟨hd, b⟩ := o
  unfold AllocBacked
  cases b with
  | sealed k _ _ => cases k <;> first | exact ⟨_, h⟩ | exact h
  | _ => first | exact ⟨_, h⟩ | exact h

/-! ## Each operation keeps the invariant and the frame -/

section Steps

variable {E : RuntimeEnv A} {F : CallFrame} {G : Nat → Prop} {s : CallState}

theorem CallStep.inv_alloc {n p : Nat} {V' : AllocView} {rd' : ByteReader} (hI : CallInv A F G s)
    (hpk : Packable p) (h : s.view.Allocated E s.bytes n p V' rd') :
    CallInv A F G ⟨V', rd', s.held, (p, n) :: s.raw, s.resv⟩ ∧ StepFrame F s ⟨V', rd', s.held, (p, n) :: s.raw, s.resv⟩ := by
  have hwf := hI.wf.allocated h
  obtain ⟨hn, -, -, ⟨hH, hP, -⟩, rfl, hw⟩ := h
  have hnot : (p, n) ∉ s.view.pending := fun hm => by
    rcases hP _ hm with h | h <;> simp at h <;> omega
  refine ⟨⟨hwf, hI.sound, hI.held_live, hI.ext_live, hI.globals, ?_, ?_, ?_, ?_, hI.storage,
    hI.resv_nodup, fun b hb => List.mem_cons_of_mem _ (hI.resv_pending b hb), fun b hb hm =>
      (List.mem_cons.mp hm).elim (fun e => hnot (e ▸ hI.resv_pending _ hb)) (hI.resv_raw b hb),
    hI.reserved_resv⟩,
    ⟨fun _ _ => rfl, fun x hx => hw x (hx.out (fun b hb => ?_) fun c o _ ho => ?_),
      fun _ _ _ h => h, fun _ o' _ h ht => ⟨o', h, ht⟩⟩⟩
  · exact List.nodup_cons.mpr ⟨fun hm => hnot (hI.raw_pending _ hm), hI.raw_nodup⟩
  · intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hI.raw_pending b hb)
  · intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hpk
    · exact hI.raw_packable b hb
  · intro b hb
    obtain ⟨h1, h2⟩ := hI.reserved b hb
    refine ⟨List.mem_cons_of_mem _ h1, fun hm => ?_⟩
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hnot h1
    · exact h2 hm
  · rcases hP b (hI.reserved b hb).1 with h | h
    · exact .inl h
    · exact .inr h
  · rcases hH c o ho with h | h
    · exact .inl (by omega)
    · exact .inr h

theorem CallStep.inv_init {p n q m : Nat} {rd' : ByteReader} (hI : CallInv A F G s)
    (hb : (p, n) ∈ s.raw) (hq : p ≤ q) (hm : q + m ≤ p + n) (hw : WritesOnly s.bytes rd' q m) :
    CallInv A F G ⟨s.view, rd', s.held, s.raw, s.resv⟩ ∧ StepFrame F s ⟨s.view, rd', s.held, s.raw, s.resv⟩ := by
  have hpend := hI.raw_pending _ hb
  have hwf := hI.wf.writePending hpend hq hm hw
  obtain ⟨-, -, hpb, -⟩ := hI.wf.2.2.1 _ hpend
  refine ⟨⟨hwf, hI.sound, hI.held_live, hI.ext_live, hI.globals, hI.raw_nodup, hI.raw_pending,
    hI.raw_packable, hI.reserved, hI.storage, hI.resv_nodup, hI.resv_pending, hI.resv_raw,
    hI.reserved_resv⟩,
    ⟨fun _ _ => rfl, fun x hx => hw x (hx.out (fun b hb' => ?_) fun c o _ ho => ?_),
      fun _ _ _ h => h, fun _ o' _ h ht => ⟨o', h, ht⟩⟩⟩
  · obtain ⟨h1, h2⟩ := hI.reserved b hb'
    have hne : b ≠ (p, n) := fun e => h2 (e ▸ hb)
    obtain ⟨-, -, -, hpp⟩ := hI.wf.2.2.1 _ hpend
    rcases hpp b h1 hne with h | h
    · exact .inl (by simp at h; omega)
    · exact .inr (by simp at h; omega)
  · rcases hpb c o ho with h | h
    · exact .inl (by simp at h; omega)
    · exact .inr (by simp at h; omega)

theorem CallStep.inv_freeRaw {p n : Nat} {rd' : ByteReader} (hI : CallInv A F G s)
    (hb : (p, n) ∈ s.raw) (hw : WritesOnly s.bytes rd' p n) :
    CallInv A F G ⟨{ s.view with pending := s.view.pending.erase (p, n) }, rd', s.held, s.raw.erase (p, n), s.resv⟩ ∧
      StepFrame F s ⟨{ s.view with pending := s.view.pending.erase (p, n) }, rd', s.held,
        s.raw.erase (p, n), s.resv⟩ := by
  have hpend := hI.raw_pending _ hb
  have hwf := hI.wf.freePending hpend hw
  obtain ⟨-, -, hpb, hpp⟩ := hI.wf.2.2.1 _ hpend
  refine ⟨⟨hwf, hI.sound, hI.held_live, hI.ext_live, hI.globals, hI.raw_nodup.erase _, ?_,
    fun b hb' => hI.raw_packable b (List.mem_of_mem_erase hb'), ?_, hI.storage, hI.resv_nodup,
    (fun b hb' => by
      have hne : b ≠ (p, n) := fun e => hI.resv_raw b hb' (e ▸ hb)
      exact (List.mem_erase_of_ne hne).mpr (hI.resv_pending b hb')),
    (fun b hb' hm => hI.resv_raw b hb' (List.mem_of_mem_erase hm)), hI.reserved_resv⟩,
    ⟨fun _ _ => rfl, fun x hx => hw x (hx.out (fun b hb' => ?_) fun c o _ ho => ?_),
      fun _ _ _ h => h, fun _ o' _ h ht => ⟨o', h, ht⟩⟩⟩
  · intro b hb'
    obtain ⟨hne, hb''⟩ := (List.Nodup.mem_erase_iff hI.raw_nodup).mp hb'
    exact (List.mem_erase_of_ne hne).mpr (hI.raw_pending b hb'')
  · intro b hb'
    obtain ⟨h1, h2⟩ := hI.reserved b hb'
    have hne : b ≠ (p, n) := fun e => h2 (e ▸ hb)
    exact ⟨(List.mem_erase_of_ne hne).mpr h1, fun hm => h2 (List.mem_of_mem_erase hm)⟩
  · obtain ⟨h1, h2⟩ := hI.reserved b hb'
    have hne : b ≠ (p, n) := fun e => h2 (e ▸ hb)
    rcases hpp b h1 hne with h | h
    · exact .inl (by simp at h; omega)
    · exact .inr (by simp at h; omega)
  · rcases hpb c o ho with h | h
    · exact .inl (by simp at h; omega)
    · exact .inr (by simp at h; omega)

theorem CallStep.inv_reserve {p : Nat} {V' : AllocView} {rd' : ByteReader} (hI : CallInv A F G s)
    (h : s.view.Reserved E s.bytes (miMallocExtent 0) p V' rd') :
    CallInv A F G ⟨V', rd', s.held, s.raw, (p, miMallocExtent 0) :: s.resv⟩ ∧
      StepFrame F s ⟨V', rd', s.held, s.raw, (p, miMallocExtent 0) :: s.resv⟩ := by
  have hwf := hI.wf.reserved h
  obtain ⟨hn, -, -, ⟨hH, hP, -⟩, rfl, hw⟩ := h
  have hnot : (p, miMallocExtent 0) ∉ s.view.pending := fun hm => by
    rcases hP _ hm with h | h <;> simp at h <;> omega
  refine ⟨⟨hwf, hI.sound, hI.held_live, hI.ext_live, hI.globals, hI.raw_nodup,
    fun b hb => List.mem_cons_of_mem _ (hI.raw_pending b hb), hI.raw_packable,
    fun b hb => ⟨List.mem_cons_of_mem _ (hI.reserved b hb).1, (hI.reserved b hb).2⟩, hI.storage,
    List.nodup_cons.mpr ⟨fun hm => hnot (hI.resv_pending _ hm), hI.resv_nodup⟩,
    fun b hb => (List.mem_cons.mp hb).elim (fun e => e ▸ List.mem_cons_self)
      (fun hb => List.mem_cons_of_mem _ (hI.resv_pending b hb)),
    fun b hb hm => (List.mem_cons.mp hb).elim (fun e => hnot (e ▸ hI.raw_pending _ hm))
      (fun hb => hI.resv_raw b hb hm),
    fun b hb hm => (List.mem_cons.mp hm).elim (fun e => hnot (e ▸ (hI.reserved b hb).1))
      (fun hm => hI.reserved_resv b hb hm)⟩,
    ⟨fun _ _ => rfl, fun x hx => hw x (hx.out (fun b hb => ?_) fun c o _ ho => ?_),
      fun _ _ _ h => h, fun _ o' _ h ht => ⟨o', h, ht⟩⟩⟩
  · rcases hP b (hI.reserved b hb).1 with h | h
    · exact .inl h
    · exact .inr h
  · rcases hH c o ho with h | h
    · exact .inl (by omega)
    · exact .inr h

theorem CallStep.inv_freeReserved {p n : Nat} {rd' : ByteReader} (hI : CallInv A F G s)
    (hb : (p, n) ∈ s.resv) (hw : WritesOnly s.bytes rd' p n) :
    CallInv A F G ⟨{ s.view with pending := s.view.pending.erase (p, n) }, rd', s.held, s.raw,
        s.resv.erase (p, n)⟩ ∧
      StepFrame F s ⟨{ s.view with pending := s.view.pending.erase (p, n) }, rd', s.held, s.raw,
        s.resv.erase (p, n)⟩ := by
  have hpend := hI.resv_pending _ hb
  have hwf := hI.wf.freePending hpend hw
  obtain ⟨-, -, hpb, hpp⟩ := hI.wf.2.2.1 _ hpend
  have hnr : ∀ b ∈ s.raw, b ≠ (p, n) := fun b hb' e => hI.resv_raw _ hb (e ▸ hb')
  refine ⟨⟨hwf, hI.sound, hI.held_live, hI.ext_live, hI.globals, hI.raw_nodup,
    fun b hb' => (List.mem_erase_of_ne (hnr b hb')).mpr (hI.raw_pending b hb'), hI.raw_packable,
    fun b hb' => ⟨(List.mem_erase_of_ne fun (e : b = (p, n)) => hI.reserved_resv b hb' (e ▸ hb)).mpr
      (hI.reserved b hb').1, (hI.reserved b hb').2⟩, hI.storage, hI.resv_nodup.erase _,
    fun b hb' => by
      obtain ⟨hne, hb''⟩ := (List.Nodup.mem_erase_iff hI.resv_nodup).mp hb'
      exact (List.mem_erase_of_ne hne).mpr (hI.resv_pending b hb''),
    fun b hb' => hI.resv_raw b (List.mem_of_mem_erase hb'),
    fun b hb' hm => hI.reserved_resv b hb' (List.mem_of_mem_erase hm)⟩,
    ⟨fun _ _ => rfl, fun x hx => hw x (hx.out (fun b hb' => ?_) fun c o _ ho => ?_),
      fun _ _ _ h => h, fun _ o' _ h ht => ⟨o', h, ht⟩⟩⟩
  · have hne : b ≠ (p, n) := fun (e : b = (p, n)) => hI.reserved_resv b hb' (e ▸ hb)
    rcases hpp b (hI.reserved b hb').1 hne with h | h
    · exact .inl (by simp at h; omega)
    · exact .inr (by simp at h; omega)
  · rcases hpb c o ho with h | h
    · exact .inl (by simp at h; omega)
    · exact .inr (by simp at h; omega)

theorem CallStep.inv_retain {a n : Nat} {V' : AllocView} {rd' : ByteReader} (hI : CallInv A F G s)
    (hr : s.Reads G a) (h : IncRefN a n s.view s.bytes (.ok (V', rd'))) :
    CallInv A F G ⟨V', rd', fun q => s.held q + (if q = a then n else 0), s.raw, s.resv⟩ ∧
      StepFrame F s ⟨V', rd', fun q => s.held q + (if q = a then n else 0), s.raw, s.resv⟩ := by
  have hwf := hI.wf.incRefN h
  have hB := (IncRefN.rcBalanced hI.wf h).1
  have hS' := RCSoundMT.of_rcBalanced hI.sound hB fun x => Nat.zero_le _
  obtain ⟨oa, ha, rfl, hw, -⟩ := h
  have hlive : ∀ c, (s.view.heap.setRc a (incRefN oa.1.rc n)).Live c ↔ s.view.heap.Live c :=
    fun c => setRc_live
  have htrk : ∀ c o', s.view.heap.setRc a (incRefN oa.1.rc n) c = some o' →
      (rcKind o'.1.rc).logical.isSome → ∃ o, s.view.heap c = some o ∧ (rcKind o.1.rc).logical.isSome := by
    intro c o' ho' ht
    obtain ⟨o₀, h0, -, -, hne⟩ := setRc_some ho'
    refine ⟨o₀, h0, ?_⟩
    by_cases hca : c = a
    · subst hca
      rw [ha] at h0; cases h0
      simp only [LeanHeap.setRc, ite_true, ha, Option.map_some, Option.some.injEq] at ho'
      subst ho'
      obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp ht
      obtain ⟨m₀, hm₀, -⟩ := (incRefN_countStep (Obj.rcRange (hI.wf.1.1 c oa ha).2.1) n).logical
        (n' := m) hm
      simp [hm₀]
    · rw [hne hca] at ht; exact ht
  refine ⟨⟨hwf, hS'.mono fun x hx => ?_, fun q hq => ?_, fun q hq => (hlive q).mpr (hI.ext_live q hq),
    hI.globals, hI.raw_nodup, hI.raw_pending, hI.raw_packable, hI.reserved, ?_, hI.resv_nodup, hI.resv_pending, hI.resv_raw, hI.reserved_resv⟩,
    ⟨fun c _ => setRc_sameShape _ _ _ c, fun x hx => hw x (hI.rc_apart ha hx), fun _ _ _ h => h,
      fun c o' _ ho' ht => htrk c o' ho' ht⟩⟩
  · have : s.view.heap x ≠ none := by
      have := (hlive x).mp hx; simp only [LeanHeap.Live] at this
      intro h0; rw [h0] at this; cases this
    simp only [this, ite_false]; omega
  · simp only at hq
    refine (hlive q).mpr ?_
    by_cases hqa : q = a
    · subst hqa; simp [LeanHeap.Live, ha]
    · simp only [hqa, ite_false, Nat.add_zero] at hq; exact hI.held_live q hq
  · refine hI.storage.transfer (Q := fun _ => False) (fun c hc => .inl ?_) (fun _ _ h => h.elim)
      (fun c o' ho' ht _ _ => ?_) fun c n' _ _ hn => hn
    · refine hc.lift (fun c hc => ?_) fun a' o' b ha' hb hp => ?_
      · simp only at hc
        rcases hc with hc | hc
        · by_cases hca : c = a
          · subst hca; exact hr
          · simp only [hca, ite_false, Nat.add_zero] at hc; exact .root (.inl hc)
        · exact .root (.inr hc)
      · obtain ⟨o₀, h0, hb0, -, -⟩ := setRc_some ha'
        exact .edge hp h0 (hb0 ▸ hb)
    · obtain ⟨o₀, h0, hb0, he0, hne⟩ := setRc_some ho'
      refine ⟨o₀, h0, ?_, hb0, he0⟩
      by_cases hca : c = a
      · subst hca
        rw [ha] at h0; cases h0
        simp only [LeanHeap.setRc, ite_true, ha, Option.map_some, Option.some.injEq] at ho'
        subst ho'
        obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp ht
        obtain ⟨m₀, hm₀, -⟩ := (incRefN_countStep (Obj.rcRange (hI.wf.1.1 c oa ha).2.1) n).logical
          (n' := m) hm
        simp [hm₀]
      · rw [hne hca] at ht; exact ht

theorem CallStep.inv_drop {a : Nat} {V' : AllocView} {rd' : ByteReader} (hI : CallInv A F G s)
    (hh : 0 < s.held a) (h : DecRef a s.view s.bytes (.ok (V', rd'))) :
    CallInv A F G ⟨V', rd', fun q => s.held q - (if q = a then 1 else 0), s.raw, s.resv⟩ ∧
      StepFrame F s ⟨V', rd', fun q => s.held q - (if q = a then 1 else 0), s.raw, s.resv⟩ := by
  have hext : 1 ≤ F.ext a + s.held a := by omega
  have hwf := hI.wf.drop hI.sound hext h
  have hB := (DecRef.rcBalanced hI.wf hI.sound hext h).1
  have hcons : ∀ x, single a x ≤ F.ext x + s.held x := fun x => by
    unfold single; split
    · subst_vars; exact hext
    · exact Nat.zero_le _
  have hS' := RCSoundMT.of_rcBalanced hI.sound hB hcons
  obtain ⟨hpend, hsurv, hkeep, hrefs, hbytes⟩ := DecRef.char hI.wf hI.sound hext h
  have hback : ∀ x, (V'.heap x).isSome → (s.view.heap x).isSome := fun x hx => by
    obtain ⟨o', ho'⟩ := Option.isSome_iff_exists.mp hx
    obtain ⟨o, ho, -⟩ := hsurv x o' ho'
    simp [ho]
  -- the caller's objects survive, with their shapes
  have hprot : ∀ c, Protected F s.view.heap c → (V'.heap c).isSome := fun c hc => by
    refine hc.lift (P := fun c => (V'.heap c).isSome) (fun c hc => ?_) fun b ob c hb hc hpb => ?_
    · refine hkeep c (hI.ext_live c hc) ?_
      by_cases hca : c = a
      · subst hca; simp [single]; omega
      · simp [single, hca]; omega
    · obtain ⟨ob', hob'⟩ := Option.isSome_iff_exists.mp hpb
      obtain ⟨o, ho, hbo, -⟩ := hsurv b ob' hob'
      rw [hb] at ho; cases ho
      exact hrefs b ob' c hob' (hbo ▸ hc)
  have hshape : ∀ c, Protected F s.view.heap c → SameShape s.view.heap V'.heap c := fun c hc => by
    obtain ⟨o', ho'⟩ := Option.isSome_iff_exists.mp (hprot c hc)
    obtain ⟨o, ho, hb, hot, htg, -⟩ := hsurv c o' ho'
    exact SameShape.of_same ho ho' hb hot htg
  refine ⟨⟨hwf, hS'.mono fun x hx => ?_, fun q hq => ?_, fun q hq => ?_, hI.globals, hI.raw_nodup,
    fun b hb => hpend ▸ hI.raw_pending b hb, hI.raw_packable,
    fun b hb => hpend ▸ hI.reserved b hb, ?_, hI.resv_nodup, fun b hb => hpend ▸ hI.resv_pending b hb,
    hI.resv_raw, hI.reserved_resv⟩, ⟨hshape, fun x hx => ?_, fun c n hc hn => ?_,
      fun c o' _ ho' ht => ?_⟩⟩
  · have : s.view.heap x ≠ none := by
      have := hback x hx; intro h0; rw [h0] at this; cases this
    simp only [this, ite_false, Nat.add_zero]
    by_cases hxa : x = a
    · subst hxa; simp [single]; omega
    · simp [single, hxa]
  · simp only at hq
    by_cases hqa : q = a
    · subst hqa
      simp only [ite_true] at hq
      exact hkeep q (hI.held_live q hh) (by simp [single]; omega)
    · simp only [hqa, ite_false, Nat.sub_zero] at hq
      exact hkeep q (hI.held_live q hq) (by simp [single, hqa]; omega)
  · refine hkeep q (hI.ext_live q hq) ?_
    by_cases hqa : q = a
    · subst hqa; simp [single]; omega
    · simp [single, hqa]; omega
  · refine hI.storage.transfer (Q := fun _ => False) (fun c hc => .inl ?_) (fun _ _ h => h.elim)
      (fun c o' ho' ht _ _ => ?_) fun c n' hc _ hn => ?_
    · refine hc.lift (fun c hc => ?_) fun a' o' b ha' hb hp => ?_
      · simp only at hc
        rcases hc with hc | hc
        · exact .root (.inl (by split at hc <;> omega))
        · exact .root (.inr hc)
      · obtain ⟨o, h0, hb0, -⟩ := hsurv a' o' ha'
        exact .edge hp h0 (hb0 ▸ hb)
    · obtain ⟨o, h0, hb0, hot, -, htr, -⟩ := hsurv c o' ho'
      refine ⟨o, h0, htr ht, hb0, ?_⟩
      obtain ⟨hd, b⟩ := o; obtain ⟨hd', b'⟩ := o'
      simp only at hb0 hot; subst hb0
      exact Obj.extent_of_other _ hot
    · obtain ⟨o', ho'⟩ := Option.isSome_iff_exists.mp hc
      obtain ⟨o, -, -, -, -, -, hbl⟩ := hsurv c o' ho'
      exact hbl n' hn
  · -- the bytes the caller keeps are outside the freed storage and every count
    refine hbytes x (fun c o ho hc => ?_) (fun c n hn hc => ?_) fun c o ho => hI.rc_apart ho hx
    · have hnp : ¬ Protected F s.view.heap c := fun hp => by
        have := hprot c hp; rw [hc] at this; cases this
      refine hx.out (fun b hb => ?_) (hI.obj_apart ho hnp)
      rcases hI.reserved_apart hb ho with h | h
      · exact .inr h
      · exact .inl h
    · have hbok := hI.wf.2.2.2.2.1 _ hn
      obtain ⟨-, hO, hP, -⟩ := hbok
      have hnp : ¬ Protected F s.view.heap c := fun hp => by
        have := hprot c hp; rw [hc] at this; cases this
      refine hx.out (fun b hb => ?_) (fun d od hd hod => ?_)
      · rcases hP b (hI.reserved b hb).1 with h | h
        · exact .inl h
        · exact .inr h
      · have hdc : d ≠ c := fun e => hnp (e ▸ hd)
        rcases hO d od hod hdc with h | h
        · exact .inl (by simp at h; omega)
        · exact .inr h
  · obtain ⟨o', ho'⟩ := Option.isSome_iff_exists.mp (hprot c hc)
    obtain ⟨o, -, -, -, -, -, hbl⟩ := hsurv c o' ho'
    exact hbl n hn
  · obtain ⟨o, h0, -, -, -, htr, -⟩ := hsurv c o' ho'
    exact ⟨o, h0, htr ht⟩

theorem CallStep.inv_publish {p : Nat} {o : Obj} (hI : CallInv A F G s) (hraw : (p, o.extent) ∈ s.raw)
    (ho : ObjAt A s.bytes p o) (h1 : o.1.rc = 1)
    (hle : ∀ q, o.2.refs.count q ≤ s.held q) :
    CallInv A F G ⟨s.view.publish p o, s.bytes,
        fun q => s.held q - o.2.refs.count q + (if q = p then 1 else 0), s.raw.erase (p, o.extent), s.resv⟩ ∧
      StepFrame F s ⟨s.view.publish p o, s.bytes,
        fun q => s.held q - o.2.refs.count q + (if q = p then 1 else 0), s.raw.erase (p, o.extent), s.resv⟩ := by
  have hpend := hI.raw_pending _ hraw
  have hrefs : ∀ r ∈ o.2.refs, s.view.heap.Live r := fun r hr =>
    hI.held_live r (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr hr) (hle r))
  have hwf := hI.wf.publish hpend ho hrefs
  obtain ⟨-, -, hpH, -⟩ := hI.wf.2.2.1 _ hpend
  have hpnone : s.view.heap p = none := by
    cases h : s.view.heap p with
    | none => rfl
    | some o' =>
      have h1 := hpH p o' h
      have := Obj.extent_ge ho.2.1
      have := Obj.extent_ge (hI.wf.1.objAt h).2.1
      simp only at h1; omega
  have hnl : ¬ s.view.heap.Live p := by simp [LeanHeap.Live, hpnone]
  have hheld0 : s.held p = 0 := by
    rcases Nat.eq_zero_or_pos (s.held p) with h | h
    · exact h
    · exact absurd (hI.held_live p h) hnl
  have hext0 : F.ext p = 0 := by
    rcases Nat.eq_zero_or_pos (F.ext p) with h | h
    · exact h
    · exact absurd (hI.ext_live p h) hnl
  have hH' : ∀ c, (s.view.publish p o).heap c = if c = p then some o else s.view.heap c :=
    fun _ => rfl
  have hlive' : ∀ c, s.view.heap.Live c → (s.view.publish p o).heap.Live c := fun c hc => by
    have hcp : c ≠ p := fun e => hnl (e ▸ hc)
    simpa [LeanHeap.Live, hH', hcp] using hc
  have hnd := hI.raw_nodup
  have hpm : (p, o.extent) ∈ s.view.pending := hpend
  refine ⟨⟨hwf, ?_, fun q hq => ?_, fun q hq => hlive' q (hI.ext_live q hq), hI.globals,
    hnd.erase _, fun b hb => ?_, fun b hb => hI.raw_packable b (List.mem_of_mem_erase hb),
    fun b hb => ?_, ?_, hI.resv_nodup,
    fun b hb => (List.mem_erase_of_ne (fun (e : b = (p, o.extent)) => hI.resv_raw b hb (e ▸ hraw))).mpr (hI.resv_pending b hb),
    fun b hb hm => hI.resv_raw b hb (List.mem_of_mem_erase hm), hI.reserved_resv⟩,
    ⟨fun c hc => ?_, fun _ _ => rfl, fun _ _ _ hn => List.mem_cons_of_mem _ hn,
      fun c o' hc ho' ht => ?_⟩⟩
  · -- the counts: the new object has its own reference, and its slots the moved ones
    obtain ⟨S, hS, hb⟩ := hI.sound
    let S₁ := p :: S.erase p
    have hS₁ : Support s.view.heap S₁ :=
      ⟨List.nodup_cons.mpr ⟨hS.1.not_mem_erase, hS.1.erase _⟩, fun c hc => by
        have hcp : c ≠ p := fun e => by subst e; simp [hpnone] at hc
        exact List.mem_cons_of_mem _ ((List.Nodup.mem_erase_iff hS.1).mpr ⟨hcp, hS.2 c hc⟩)⟩
    have hS₁' : Support (s.view.publish p o).heap S₁ := ⟨hS₁.1, fun c hc => by
      by_cases hcp : c = p
      · subst hcp; exact List.mem_cons_self
      · exact hS₁.2 c (by simpa [hH', hcp] using hc)⟩
    have hedge : ∀ x, edgesFrom (s.view.publish p o).heap S₁ x = edgesFrom s.view.heap S x +
        o.2.refs.count x := fun x => by
      have := edgesFrom_update (H := s.view.heap) (H' := (s.view.publish p o).heap) (x := x) hS₁.1
        List.mem_cons_self fun b hbp => by simp [hH', hbp]
      rw [edgesFrom_support hS hS₁]
      simp only [hpnone, Option.map_none, Option.getD_none, Nat.add_zero, hH', ite_true,
        Option.map_some, Option.getD_some] at this
      exact this
    refine ⟨S₁, hS₁', fun c oc n hc hn => ?_⟩
    rw [hedge]
    rw [hH'] at hc
    split at hc
    · next hcp =>
      subst hcp; cases hc
      rw [h1] at hn; simp [rcKind, RcKind.logical] at hn; subst hn
      dsimp only
      rw [edgesFrom_eq_zero_of_closed hI.wf.1.2.1 hpnone, hext0, hheld0]
      have := hle c; rw [hheld0] at this; simp; omega
    · next hcp =>
      have h2 := hb c oc n hc hn
      have h3 := hle c
      dsimp only at h2 ⊢
      simp only [hcp, ite_false, Nat.add_zero]; omega
  · simp only at hq
    by_cases hqp : q = p
    · subst hqp; simp [LeanHeap.Live, hH']
    · simp only [hqp, ite_false, Nat.add_zero] at hq
      exact hlive' q (hI.held_live q (by omega))
  · obtain ⟨hne, hb'⟩ := (List.Nodup.mem_erase_iff hnd).mp hb
    exact (List.mem_erase_of_ne hne).mpr (hI.raw_pending b hb')
  · obtain ⟨h1', h2⟩ := hI.reserved b hb
    have hne : b ≠ (p, o.extent) := fun e => h2 (e ▸ hraw)
    exact ⟨(List.mem_erase_of_ne hne).mpr h1', fun hm => h2 (List.mem_of_mem_erase hm)⟩
  · refine hI.storage.transfer (Q := (· = p)) (fun c hc => ?_) (fun c o' hq ho' _ => ?_)
      (fun c o' ho' _ _ hq => ?_) fun c n _ _ hn => List.mem_cons_of_mem _ hn
    · refine hc.lift (P := fun c => Reachable s.view.heap _ c ∨ c = p) (fun c hc => ?_)
        fun a' o' b ha' hb hp => ?_
      · simp only at hc
        rcases hc with hc | hc
        · by_cases hcp : c = p
          · exact .inr hcp
          · simp only [hcp, ite_false, Nat.add_zero] at hc; exact .inl (.root (.inl (by omega)))
        · exact .inl (.root (.inr hc))
      · rw [hH'] at ha'
        split at ha'
        · cases ha'
          exact .inl (.root (.inl (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr hb) (hle b))))
        · next hap => exact .inl (.edge (hp.resolve_right hap) ha' hb)
    · subst hq
      rw [hH'] at ho'; simp only [ite_true, Option.some.injEq] at ho'; subst ho'
      exact ⟨AllocBacked.of_extent List.mem_cons_self, hI.raw_packable _ hraw⟩
    · rw [hH'] at ho'; simp only [hq, ite_false] at ho'
      exact ⟨o', ho', ‹_›, rfl, rfl⟩
  · have hcp : c ≠ p := fun e => hnl (e ▸ Protected.live hI hc)
    unfold SameShape; rw [hH']; simp [hcp]
  · have hcp : c ≠ p := fun e => hnl (e ▸ Protected.live hI hc)
    rw [hH'] at ho'; simp only [hcp, ite_false] at ho'
    exact ⟨o', ho', ht⟩

theorem CallStep.inv_write {a : Nat} {o o' : Obj} {rd' : ByteReader} (hI : CallInv A F G s)
    (hh : 0 < s.held a) (ha : s.view.heap a = some o) (h1 : o.1.rc = 1) (h1' : o'.1.rc = 1)
    (he : o'.extent = o.extent) (hab : AllocBacked s.view a o')
    (hself : a ∉ o'.2.refs)
    (hle : ∀ q, o'.2.refs.count q ≤ s.held q + o.2.refs.count q)
    (hw : WritesOnly s.bytes rd' a o.extent) (ho' : ObjAt A rd' a o') :
    CallInv A F G ⟨{ s.view with heap := s.view.heap.set a o' }, rd',
        fun q => s.held q + o.2.refs.count q - o'.2.refs.count q, s.raw, s.resv⟩ ∧
      StepFrame F s ⟨{ s.view with heap := s.view.heap.set a o' }, rd',
        fun q => s.held q + o.2.refs.count q - o'.2.refs.count q, s.raw, s.resv⟩ := by
  obtain ⟨hext0, hheld1, hno⟩ := hI.exclusive ha h1 hh
  have hnp := hI.not_protected ha h1 hh
  have hcl := hI.wf.1.2.1
  have hlive_of : ∀ q, 0 < s.held q + o.2.refs.count q - o'.2.refs.count q → s.view.heap.Live q :=
    fun q hq => by
      by_cases hq0 : 0 < s.held q
      · exact hI.held_live q hq0
      · exact hcl a o ha q (List.count_pos_iff.mp (by omega))
  have hrefs : ∀ r ∈ o'.2.refs, s.view.heap.Live r := fun r hr => by
    have := List.count_pos_iff.mpr hr
    have := hle r
    by_cases hr0 : 0 < s.held r
    · exact hI.held_live r hr0
    · exact hcl a o ha r (List.count_pos_iff.mp (by omega))
  have hwf := hI.wf.replace ha he hw ho' hrefs
  have hH' : ∀ c, s.view.heap.set a o' c = if c = a then some o' else s.view.heap c := fun _ => rfl
  have hlive' : ∀ c, s.view.heap.Live c → (s.view.heap.set a o').Live c := fun c hc => by
    by_cases hca : c = a
    · subst hca; simp [LeanHeap.Live, hH']
    · simpa [LeanHeap.Live, hH', hca] using hc
  refine ⟨⟨hwf, ?_, fun q hq => hlive' q (hlive_of q hq), fun q hq => hlive' q (hI.ext_live q hq),
    hI.globals, hI.raw_nodup, hI.raw_pending, hI.raw_packable, hI.reserved, ?_, hI.resv_nodup, hI.resv_pending, hI.resv_raw, hI.reserved_resv⟩,
    ⟨fun c hc => ?_, fun x hx => hw x (hx.out (fun b hb => ?_) (hI.obj_apart ha hnp)),
      fun _ _ _ h => h, fun c o'' hc ho'' ht => ?_⟩⟩
  · obtain ⟨S, hS, hb⟩ := hI.sound
    have haS : a ∈ S := hS.2 a (by simp [ha])
    have hS' : Support (s.view.heap.set a o') S := ⟨hS.1, fun c hc => by
      by_cases hca : c = a
      · subst hca; exact haS
      · exact hS.2 c (by simpa [hH', hca] using hc)⟩
    have hedge : ∀ x, edgesFrom (s.view.heap.set a o') S x + o.2.refs.count x =
        edgesFrom s.view.heap S x + o'.2.refs.count x := fun x => by
      have := edgesFrom_update (H := s.view.heap) (H' := s.view.heap.set a o') (x := x) hS.1 haS
        fun b hba => by simp [hH', hba]
      simpa [ha, hH'] using this
    refine ⟨S, hS', fun c oc n hc hn => ?_⟩
    have hec := hedge c
    dsimp only at hc ⊢
    rw [hH'] at hc
    split at hc
    · next hca =>
      subst hca; cases hc
      rw [h1'] at hn; simp [rcKind, RcKind.logical] at hn; subst hn
      have h0 := hno.edges S
      have hc0 : o'.2.refs.count c = 0 := List.count_eq_zero.mpr hself
      omega
    · next hca =>
      have h2 := hb c oc n hc hn
      have h3 := hle c
      dsimp only at h2 ⊢
      omega
  · refine hI.storage.transfer (Q := (· = a)) (fun c hc => ?_) (fun c oc hq hoc _ => ?_)
      (fun c oc hoc _ _ hq => ?_) fun c n _ _ hn => hn
    · refine hc.lift (P := fun c => Reachable s.view.heap _ c ∨ c = a) (fun c hc => ?_)
        fun a' oc b ha' hb hp => ?_
      · simp only at hc
        rcases hc with hc | hc
        · by_cases hc0 : 0 < s.held c
          · exact .inl (.root (.inl hc0))
          · exact .inl (.edge (.root (.inl hh)) ha (List.count_pos_iff.mp (by omega)))
        · exact .inl (.root (.inr hc))
      · dsimp only at ha'
        rw [hH'] at ha'
        split at ha'
        · next hea =>
          subst hea; cases ha'
          have := List.count_pos_iff.mpr hb
          have := hle b
          by_cases hb0 : 0 < s.held b
          · exact .inl (.root (.inl hb0))
          · exact .inl (.edge (.root (.inl hh)) ha (List.count_pos_iff.mp (by omega)))
        · next hea => exact .inl (.edge (hp.resolve_right hea) ha' hb)
    · subst hq
      dsimp only at hoc
      rw [hH'] at hoc; simp only [ite_true, Option.some.injEq] at hoc; subst hoc
      have ht : (rcKind o.1.rc).logical.isSome := by rw [h1]; decide
      exact ⟨hab, (hI.storage c (.root (.inl hh)) o ha ht).2⟩
    · dsimp only at hoc
      rw [hH'] at hoc; simp only [hq, ite_false] at hoc
      exact ⟨oc, hoc, ‹_›, rfl, rfl⟩
  · have hca : c ≠ a := fun e => hnp (e ▸ hc)
    unfold SameShape; simp [hH', hca]
  · rcases hI.reserved_apart hb ha with h | h
    · exact .inr h
    · exact .inl h
  · have hca : c ≠ a := fun e => hnp (e ▸ hc)
    dsimp only at ho''; rw [hH'] at ho''; simp only [hca, ite_false] at ho''
    exact ⟨o'', ho'', ht⟩

theorem CallStep.inv_free {a : Nat} {o : Obj} {V' : AllocView} {rd' : ByteReader}
    (hI : CallInv A F G s) (hh : 0 < s.held a) (ha : s.view.heap a = some o) (h1 : o.1.rc = 1)
    (h : FreeObject a s.view s.bytes (.ok (V', rd'))) :
    CallInv A F G ⟨V', rd', fun q => s.held q - (if q = a then 1 else 0) + o.2.refs.count q, s.raw, s.resv⟩ ∧
      StepFrame F s ⟨V', rd', fun q => s.held q - (if q = a then 1 else 0) + o.2.refs.count q,
        s.raw, s.resv⟩ := by
  obtain ⟨hext0, hheld1, hno⟩ := hI.exclusive ha h1 hh
  have hnp := hI.not_protected ha h1 hh
  have hcl := hI.wf.1.2.1
  obtain ⟨o₀, n, ha0, hn, rfl, hw⟩ := h
  rw [ha] at ha0; cases ha0
  have hwf := hI.wf.freeObj hn hno hw
  have haa : o.2.refs.count a = 0 := List.count_eq_zero.mpr (hno a o ha)
  have hH' : ∀ c, (s.view.freeObj a).heap c = if c = a then none else s.view.heap c := fun _ => rfl
  have hlive' : ∀ c, c ≠ a → s.view.heap.Live c → (s.view.freeObj a).heap.Live c := fun c hca hc => by
    simpa [LeanHeap.Live, hH', hca] using hc
  have hne_of : ∀ q, 0 < s.held q - (if q = a then 1 else 0) + o.2.refs.count q → q ≠ a := by
    intro q hq e; subst e; simp only [ite_true] at hq; omega
  refine ⟨⟨hwf, ?_, fun q hq => hlive' q (hne_of q hq) ?_, fun q hq => hlive' q
      (fun e => by subst e; omega) (hI.ext_live q hq), hI.globals, hI.raw_nodup, hI.raw_pending,
    hI.raw_packable, hI.reserved, ?_, hI.resv_nodup, hI.resv_pending, hI.resv_raw, hI.reserved_resv⟩,
    ⟨fun c hc => ?_, fun x hx => hw x (hx.out (fun b hb => ?_) (fun d od hd hod => ?_)),
      fun c n hc hn => ?_, fun c o' hc ho' ht => ?_⟩⟩
  · obtain ⟨S, hS, hb⟩ := hI.sound
    have haS : a ∈ S := hS.2 a (by simp [ha])
    have hS' : Support (s.view.freeObj a).heap S := ⟨hS.1, fun c hc => by
      by_cases hca : c = a
      · subst hca; exact haS
      · exact hS.2 c (by simpa [hH', hca] using hc)⟩
    have hedge : ∀ x, edgesFrom (s.view.freeObj a).heap S x + o.2.refs.count x =
        edgesFrom s.view.heap S x := fun x => by
      have := edgesFrom_update (H := s.view.heap) (H' := (s.view.freeObj a).heap) (x := x) hS.1 haS
        fun b hba => by simp [hH', hba]
      simpa [ha, hH'] using this
    refine ⟨S, hS', fun c oc m hc hm => ?_⟩
    have hec := hedge c
    dsimp only at hc ⊢
    rw [hH'] at hc
    split at hc
    · cases hc
    · next hca =>
      have h2 := hb c oc m hc hm
      dsimp only at h2 ⊢
      simp only [hca, ite_false, Nat.sub_zero]
      omega
  · by_cases hq0 : 0 < s.held q
    · exact hI.held_live q hq0
    · have hqa := hne_of q hq
      simp only [hqa, ite_false, Nat.sub_zero] at hq
      exact hcl a o ha q (List.count_pos_iff.mp (by omega))
  · refine hI.storage.transfer (Q := fun _ => False) (fun c hc => .inl ?_) (fun _ _ h => h.elim)
      (fun c oc hoc _ _ _ => ?_) fun c n' hc _ hn' => ?_
    · refine hc.lift (fun c hc => ?_) fun a' oc b ha' hb hp => ?_
      · simp only at hc
        rcases hc with hc | hc
        · by_cases hc0 : 0 < s.held c
          · exact .root (.inl hc0)
          · have hca := hne_of c hc
            simp only [hca, ite_false, Nat.sub_zero] at hc
            exact .edge (.root (.inl hh)) ha (List.count_pos_iff.mp (by omega))
        · exact .root (.inr hc)
      · rw [hH'] at ha'
        split at ha'
        · cases ha'
        · exact .edge hp ha' hb
    · rw [hH'] at hoc
      split at hoc
      · cases hoc
      · exact ⟨oc, hoc, ‹_›, rfl, rfl⟩
    · have hca : c ≠ a := fun e => by subst e; simp [hH'] at hc
      simp only [AllocView.freeObj, List.mem_filter, decide_eq_true_eq]; exact ⟨hn', hca⟩
  · have hca : c ≠ a := fun e => hnp (e ▸ hc)
    unfold SameShape; simp [hH', hca]
  · obtain ⟨-, -, hP, -⟩ := hI.wf.2.2.2.2.1 _ hn
    rcases hP b (hI.reserved b hb).1 with h | h
    · exact .inl h
    · exact .inr h
  · obtain ⟨-, hO, -, -⟩ := hI.wf.2.2.2.2.1 _ hn
    have hda : d ≠ a := fun e => hnp (e ▸ hd)
    rcases hO d od hod hda with h | h
    · exact .inl (by simp at h; omega)
    · exact .inr h
  · have hca : c ≠ a := fun e => hnp (e ▸ hc)
    simp only [AllocView.freeObj, List.mem_filter, decide_eq_true_eq]; exact ⟨hn, hca⟩
  · have hca : c ≠ a := fun e => hnp (e ▸ hc)
    rw [hH'] at ho'; simp only [hca, ite_false] at ho'
    exact ⟨o', ho', ht⟩

end Steps

/-! ## Runs -/

/-- Every operation keeps the invariant and the caller's part. -/
theorem CallStep.inv {E : RuntimeEnv A} {F : CallFrame} {G : Nat → Prop} {s s' : CallState}
    (hI : CallInv A F G s) (h : CallStep E G s s') : CallInv A F G s' ∧ StepFrame F s s' := by
  cases h with
  | retain hr _ h => exact CallStep.inv_retain hI hr h
  | drop hh _ h => exact CallStep.inv_drop hI hh h
  | alloc hp _ _ h => exact CallStep.inv_alloc hI hp h
  | init hb hq hm hw => exact CallStep.inv_init hI hb hq hm hw
  | publish hr ho h1 _ _ _ hle => exact CallStep.inv_publish hI hr ho h1 hle
  | write hh ha h1 h1' he _ hab _ hself hle hw ho' _ =>
    exact CallStep.inv_write hI hh ha h1 h1' he hab hself hle hw ho'
  | free hh ha h1 _ h => exact CallStep.inv_free hI hh ha h1 h
  | freeRaw hb hw => exact CallStep.inv_freeRaw hI hb hw
  | reserve h => exact CallStep.inv_reserve hI h
  | freeReserved hb hw => exact CallStep.inv_freeReserved hI hb hw

theorem StepFrame.refl (F : CallFrame) (s : CallState) : StepFrame F s s :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ h => h, fun _ o _ h ht => ⟨o, h, ht⟩⟩

theorem StepFrame.trans {F : CallFrame} {s₁ s₂ s₃ : CallState} (h₁ : StepFrame F s₁ s₂)
    (h₂ : StepFrame F s₂ s₃) : StepFrame F s₁ s₃ :=
  ⟨fun c hc => (h₁.shape c hc).trans (h₂.shape c ((Protected.of_shape h₁.shape).mpr hc)),
    fun x hx => (h₂.bytes x ((ProtByte.of_shape h₁.shape).mpr hx)).trans (h₁.bytes x hx),
    fun c n hc hn => h₂.blocks c n ((Protected.of_shape h₁.shape).mpr hc) (h₁.blocks c n hc hn),
    fun c o hc ho ht => by
      obtain ⟨o₂, h₂', ht₂⟩ := h₂.tracked c o ((Protected.of_shape h₁.shape).mpr hc) ho ht
      exact h₁.tracked c o₂ hc h₂' ht₂⟩

/-- **Every state of a legal run** keeps the invariant, and the caller's
part as it was at the run's start: the frame holds at each state of the
trace `tr`, not only at the end. -/
theorem LegalRun.summary {E : RuntimeEnv A} {F : CallFrame} {G : Nat → Prop} {s₀ s : CallState}
    {tr : List CallState} (hI : CallInv A F G s₀) (h : LegalRun E G s₀ tr s) :
    CallInv A F G s ∧ StepFrame F s₀ s ∧ ∀ t ∈ tr, CallInv A F G t ∧ StepFrame F s₀ t := by
  induction h with
  | refl => exact ⟨hI, StepFrame.refl F _, fun _ h => nomatch h⟩
  | step hs _ ih =>
    obtain ⟨hI₂, hf₁⟩ := hs.inv hI
    obtain ⟨hI₃, hf₂, hall⟩ := ih hI₂
    refine ⟨hI₃, hf₁.trans hf₂, fun t ht => ?_⟩
    rcases List.mem_cons.mp ht with rfl | ht
    · exact ⟨hI₂, hf₁⟩
    · obtain ⟨hIt, hft⟩ := hall t ht
      exact ⟨hIt, hf₁.trans hft⟩

/-- A reference the call holds, reaching no task, is in the domain of a
drop: so every `drop` of a legal run from a state satisfying the
invariant is within `DecRef`'s domain (`DropPre`). -/
theorem CallInv.dropPre {F : CallFrame} {G : Nat → Prop} {s : CallState} (hI : CallInv A F G s)
    {a : Nat} (ha : 0 < s.held a) (hT : TaskFree s.view.heap a) :
    DropPre (fun q => F.ext q + s.held q) s.held a s.view :=
  ⟨⟨hI.sound, fun _ => Nat.le_add_left _ _, ha⟩, hI.held_live a ha, fun c hc o ho =>
    have h := hI.storage c (hc.reachable.mono_roots fun _ hq => .inl (hq ▸ ha)) o ho (hc.tracked ho)
    ⟨h.1, fun _ => h.2, hT c hc.reachable o ho (hc.tracked ho)⟩⟩

/-- The entry conditions from their parts: a consistent view, counts
sound for the caller's references plus the arguments', live non-scalar
arguments, the caller's references to live objects, globals referred to
from outside, the reserved blocks pending, and what the arguments and
globals reach allocator-backed and packable. -/
theorem entryOK_of {F : CallFrame} {G : Nat → Prop} {args : List Nat} {V : AllocView}
    {rd : ByteReader} (hV : V.WF A rd) (hS : RCSoundMT V.heap (fun q => F.ext q + argRefs args q))
    (hargs : ∀ a ∈ args, ¬ IsScalar a → V.heap.Live a) (hext : ∀ q, 0 < F.ext q → V.heap.Live q)
    (hG : ∀ g, G g → 0 < F.ext g) (hres : ∀ b ∈ F.reserved, b ∈ V.pending)
    (hst : DropStorage V (fun q => 0 < argRefs args q ∨ G q)) : EntryOK A F G args V rd := by
  refine ⟨hV, hS, fun q hq => ?_, hext, hG, List.nodup_nil, (fun _ h => nomatch h),
    (fun _ h => nomatch h), fun b hb => ⟨hres b hb, List.not_mem_nil⟩, hst, List.nodup_nil,
    (fun _ h => nomatch h), (fun _ h => nomatch h), fun _ _ h => nomatch h⟩
  simp only [CallState.entry, argRefs] at hq
  split at hq
  · omega
  · exact hargs q (List.count_pos_iff.mp hq) ‹_›

/-- The arguments' references are the result's when every argument
but the last, `x`, is a tagged scalar. -/
theorem argRefs_scalars_append {l : List Nat} (hl : ∀ w ∈ l, IsScalar w) (x : Nat) :
    argRefs (l ++ [x]) = resultRefs x := by
  funext q
  simp only [argRefs, resultRefs]
  by_cases hs : IsScalar q
  · have : ¬ (q = x ∧ ¬ IsScalar x) := fun ⟨e, h⟩ => h (e ▸ hs)
    simp [hs, this]
  · have hl0 : l.count q = 0 := List.count_eq_zero.mpr fun hm => hs (hl q hm)
    by_cases hq : q = x
    · subst hq; simp [hs, hl0]
    · simp [hs, hl0, hq, Ne.symm hq]

/-- A call that hands its last argument back, its others tagged
scalars, with no operation, obeys the rules. -/
theorem CallPost.returnArg {E : RuntimeEnv A} {G : Nat → Prop} {P : CallPolicy} {l : List Nat}
    {x : Nat} {V : AllocView} {rd : ByteReader} (hl : ∀ w ∈ l, IsScalar w) (hx : x < addrSpace) :
    CallPost E G P (l ++ [x]) V rd ⟨[], none⟩ (.ok (x, V, rd)) :=
  ⟨hx, rfl, _, .refl _, rfl, rfl, argRefs_scalars_append hl x, rfl, rfl⟩

/-- **The call summary** (under the operation rules): a return of `r` from a call
whose code obeys the rules (`CallPost`), from a state satisfying the
entry conditions with frame `F`, leaves
- a consistent view;
- sound counts for the caller's references plus the result's
  (`RCSoundMT`; the arguments' references were the call's to spend);
- a non-scalar result live, and in the domain of a drop when it
  reaches no task;
- every object the caller refers to live;
- the caller's reserved blocks pending;
- every object the caller's references reach with its shape and its
  allocator block (so a drop the caller makes after the call, such as
  over-application's of a retired closure, keeps its domain), and the
  bytes the caller keeps (`ProtByte`) unchanged. -/
theorem CallPost.summary {E : RuntimeEnv A} {G : Nat → Prop} {P : CallPolicy} {F : CallFrame}
    {args : List Nat} {V V' : AllocView} {rd rd' : ByteReader} {r : Nat} {obs : CallObs}
    (hentry : EntryOK A F G args V rd) (h : CallPost E G P args V rd obs (.ok (r, V', rd'))) :
    V'.WF A rd' ∧ RCSoundMT V'.heap (fun q => F.ext q + resultRefs r q) ∧
      (¬ IsScalar r → V'.heap.Live r ∧
        (TaskFree V'.heap r → DropPre (fun q => F.ext q + resultRefs r q) (resultRefs r) r V')) ∧
      (∀ q, 0 < F.ext q → V'.heap.Live q) ∧ (∀ b ∈ F.reserved, b ∈ V'.pending) ∧
      (∀ c, Protected F V.heap c → SameShape V.heap V'.heap c) ∧
      (∀ x, ProtByte F V x → rd' x = rd x) ∧
      (∀ c n, Protected F V.heap c → (c, n) ∈ V.blocks → (c, n) ∈ V'.blocks) := by
  obtain ⟨-, -, s, hrun, rfl, rfl, hheld, -⟩ := h
  obtain ⟨hI, hf, -⟩ := hrun.summary hentry
  have hrr : 0 < resultRefs r r ∨ IsScalar r := by
    by_cases hr : IsScalar r
    · exact .inr hr
    · exact .inl (by simp [resultRefs, hr])
  refine ⟨hI.wf, hheld ▸ hI.sound, fun hr => ?_, hI.ext_live, fun b hb => (hI.reserved b hb).1,
    hf.shape, hf.bytes, hf.blocks⟩
  have hpos : 0 < s.held r := by rw [hheld]; simp [resultRefs, hr]
  exact ⟨hI.held_live r hpos, fun hT => hheld ▸ hI.dropPre hpos hT⟩

/-- The caller's references keep the storage conditions of a drop: what
they reach allocator-backed and packable at entry (`DropStorage`) still
is after a return, so a drop the caller makes after the call
(over-application's of a closure it kept) has the storage facts it had;
it still needs `TaskFree`. -/
theorem CallPost.keeps_dropStorage {E : RuntimeEnv A} {G : Nat → Prop} {P : CallPolicy}
    {F : CallFrame} {args : List Nat} {V V' : AllocView} {rd rd' : ByteReader} {r : Nat}
    {obs : CallObs} (hentry : EntryOK A F G args V rd) (h : CallPost E G P args V rd obs (.ok (r, V', rd')))
    (hS : DropStorage V (0 < F.ext ·)) : DropStorage V' (0 < F.ext ·) := by
  obtain ⟨-, -, s, hrun, rfl, rfl, -, -⟩ := h
  obtain ⟨-, hf, -⟩ := hrun.summary hentry
  intro c hc o' ho' ht
  have hc0 : Protected F V.heap c := (Protected.of_shape hf.shape).mp hc
  obtain ⟨o, ho, hto⟩ := hf.tracked c o' hc0 ho' ht
  have hsh := hf.shape c hc0
  have he := hsh.extent ho ho'
  have hb : o'.2 = o.2 := by
    unfold SameShape at hsh; rw [ho, ho'] at hsh
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hsh
    exact hsh.2.2.symm
  obtain ⟨hab, hpk⟩ := hS c hc0 o ho hto
  exact ⟨hab.transfer hb he fun n hn => hf.blocks c n hc0 hn, hpk⟩

/-- A representation fact the caller holds through a reference it keeps
survives the call. -/
theorem CallPost.keeps_repr {α : Type} [LeanRepr α] [LeanRepr.Local α] {E : RuntimeEnv A}
    {G : Nat → Prop} {P : CallPolicy} {F : CallFrame} {args : List Nat} {V V' : AllocView}
    {rd rd' : ByteReader} {r w : Nat} {x : α} {obs : CallObs} (hentry : EntryOK A F G args V rd)
    (h : CallPost E G P args V rd obs (.ok (r, V', rd'))) (hw : ¬ IsScalar w → 0 < F.ext w)
    (hx : LeanRepr.boxed V.heap x w) : LeanRepr.boxed V'.heap x w := by
  have hsh := (h.summary hentry).2.2.2.2.2.1
  refine LeanRepr.Local.frame (fun c hc => hsh c ?_) hx
  exact hc.mono_roots fun q ⟨hq, hns⟩ => hq ▸ hw (hq ▸ hns)

/-- **Every observed state** of a call that obeys the rules, whether it
returns or aborts, keeps the invariant and the caller's part as it was
at entry: a write the code undoes before it returns is still a write the
rules had to allow. -/
theorem CallPost.trace {E : RuntimeEnv A} {G : Nat → Prop} {P : CallPolicy} {F : CallFrame}
    {args : List Nat} {V : AllocView} {rd : ByteReader} {obs : CallObs}
    {out : Outcome (Nat × AllocView × ByteReader)} (hentry : EntryOK A F G args V rd)
    (h : CallPost E G P args V rd obs out) :
    ∀ t ∈ obs.states, CallInv A F G t ∧ StepFrame F (CallState.entry args V rd) t := by
  match out, h with
  | .ok _, ⟨_, _, _, hrun, _⟩ => exact (hrun.summary hentry).2.2
  | .abort, ⟨⟨_, hrun⟩, _⟩ => exact (hrun.summary hentry).2.2

/-! ## Sequential runs of events -/

/-- A count `lean_mark_mt` writes is tracked only if the count it
rewrote was. -/
theorem markRc_tracked {H : LeanHeap} {M : List Nat} {c : Nat} {o' : Obj}
    (ho' : H.markRc M markMtRc c = some o') (ht : (rcKind o'.1.rc).logical.isSome) :
    ∃ o, H c = some o ∧ (rcKind o.1.rc).logical.isSome ∧ o'.2 = o.2 ∧ o'.extent = o.extent := by
  obtain ⟨o, h0, hb, -, hother, -, hrc⟩ := LeanHeap.markRc_some ho'
  refine ⟨o, h0, ?_, hb, Obj.extent_of_shape hb hother⟩
  cases hk : (rcKind o.1.rc).logical with
  | some _ => rfl
  | none =>
    exfalso
    rw [hrc] at ht
    split at ht
    · rw [markMtRc_untracked hk] at ht; cases ht
    · rw [hk] at ht; cases ht

/-- **The sequential `lean_mark_mt` keeps the invariant and the
caller's part**: it writes only the counts of what it marks
(`MarkWrites`), to multi-threaded counts of as many references or to
frozen ones (`MarkMt.rcSoundMT`), and none starts being tracked. -/
theorem CallInv.markMt {F : CallFrame} {G : Nat → Prop} {s : CallState} {w : Nat} {V : AllocView}
    {rd : ByteReader} (hI : CallInv A F G s) (h : MarkMtResult w s.view s.bytes (.ret V rd)) :
    CallInv A F G (s.withView V rd) ∧ StepFrame F s (s.withView V rd) := by
  have hMt : MarkMt w s.view s.bytes (.ok (V, rd)) := MarkMt.of_ok h
  have hwf := MarkMt.wf hI.wf hMt
  have hS := MarkMt.rcSoundMT hI.sound hMt
  obtain ⟨M, hM, hV, hb, -⟩ := h
  subst hV
  have hlive : ∀ c, (s.view.heap.markRc M markMtRc).Live c ↔ s.view.heap.Live c :=
    fun c => LeanHeap.markRc_live
  have hsh : ∀ c, SameShape s.view.heap (s.view.heap.markRc M markMtRc) c :=
    fun c => LeanHeap.markRc_sameShape c
  have htrk : ∀ c o', s.view.heap.markRc M markMtRc c = some o' → (rcKind o'.1.rc).logical.isSome →
      ∃ o, s.view.heap c = some o ∧ (rcKind o.1.rc).logical.isSome ∧ o'.2 = o.2 ∧ o'.extent = o.extent :=
    fun c o' ho' ht => markRc_tracked ho' ht
  refine ⟨⟨hwf, hS, fun q hq => (hlive q).mpr (hI.held_live q hq),
    fun q hq => (hlive q).mpr (hI.ext_live q hq), hI.globals, hI.raw_nodup,
    hI.raw_pending, hI.raw_packable,
    hI.reserved, ?_, hI.resv_nodup,
    hI.resv_pending, hI.resv_raw, hI.reserved_resv⟩,
    ⟨fun c _ => hsh c, fun x hx => hb x fun c hc => ?_, fun c n _ h => h,
      fun c o' _ ho' ht => let ⟨o, h0, ht0, _⟩ := htrk c o' ho' ht; ⟨o, h0, ht0⟩⟩⟩
  · exact hI.storage.transfer (Q := fun _ => False)
      (fun c hc => .inl (Reachable.of_shape (fun c _ => (hsh c).symm) hc))
      (fun _ _ h => h.elim) (fun c o' ho' ht _ _ => htrk c o' ho' ht) fun c n _ _ hn => hn
  · obtain ⟨o, ho, -⟩ := hM.live hc
    exact hI.rc_apart ho hx

/-- The view and bytes a sequential event run's events lead to, and
each of its states, keep the invariant and the caller's part as it was
at the run's start (`LegalRun.summary` for runs with marks): each
operation by `CallStep.inv`, each mark by `CallInv.markMt`. -/
theorem IRun.seqSummary {E : RuntimeEnv A} {F : CallFrame} {G : Nat → Prop} {s₀ s : CallState}
    {evs : List CallEvent} (hI : CallInv A F G s₀) (h : IRun E G s₀ evs s) (hs : CallEvent.Seq s₀ evs) :
    CallInv A F G s ∧ StepFrame F s₀ s ∧
      ∀ t ∈ CallEvent.states s₀ evs, CallInv A F G t ∧ StepFrame F s₀ t := by
  induction h with
  | nil => exact ⟨hI, StepFrame.refl F _, fun _ h => nomatch h⟩
  | own hst _ ih =>
    obtain ⟨hI₂, hf₁⟩ := hst.inv hI
    obtain ⟨hI₃, hf₂, hall⟩ := ih hI₂ hs
    refine ⟨hI₃, hf₁.trans hf₂, fun t ht => ?_⟩
    rcases List.mem_cons.mp ht with rfl | ht
    · exact ⟨hI₂, hf₁⟩
    · obtain ⟨hIt, hft⟩ := hall t ht
      exact ⟨hIt, hf₁.trans hft⟩
  | env _ _ => exact hs.elim
  | mark _ _ _ _ _ _ ih =>
    obtain ⟨hm, hs'⟩ := hs
    obtain ⟨hI₂, hf₁⟩ := hI.markMt hm
    obtain ⟨hI₃, hf₂, hall⟩ := ih hI₂ hs'
    refine ⟨hI₃, hf₁.trans hf₂, fun t ht => ?_⟩
    rcases List.mem_cons.mp ht with rfl | ht
    · exact ⟨hI₂, hf₁⟩
    · obtain ⟨hIt, hft⟩ := hall t ht
      exact ⟨hIt, hf₁.trans hft⟩
  | refSwap _ _ _ => exact hs.elim

/-! ### Sequential calls with ref exchanges (REFST) -/

/-- **The refs a run's events exchange**, in order. -/
def CallEvent.refs : List CallEvent → List Nat
  | [] => []
  | .refSwap _ x _ :: evs => x :: CallEvent.refs evs
  | _ :: evs => CallEvent.refs evs

/-- **`P` at each exchange of a run's events**, from the state before it
to the one after it. -/
def CallEvent.SwapsAll (P : CallState → RefOp → Nat → CallState → Prop) :
    CallState → List CallEvent → Prop
  | _, [] => True
  | s, .refSwap k x t :: evs => P s k x t ∧ CallEvent.SwapsAll P t evs
  | s, e :: evs => CallEvent.SwapsAll P (e.next s) evs

/-- The objects the caller's references reach at a later heap were
reached at the earlier one, when the earlier ones keep their shapes. -/
theorem Protected.back_of_shape {F : CallFrame} {H H' : LeanHeap}
    (hsh : ∀ c, Protected F H c → SameShape H H' c) {c : Nat} (h : Protected F H' c) :
    Protected F H c := by
  induction h with
  | root e => exact .root e
  | @edge b c ob _ hb hm ih =>
    obtain ⟨hd, bd⟩ := ob
    obtain ⟨hd', hb', -⟩ := SameShape.some (H := H') (H' := H) (hsh b ih).symm hb
    exact .edge ih hb' hm

/-- **An exchange of a ref the caller's references do not reach keeps
the invariant and the caller's part**: it changes no count, and the
ref's references balance the call's tokens (the old word's edge to the
call, the call's token for the new word to the slot), so every count
still bounds its references and the references outside the call; the
new word, a token the call held, is live; the ref keeps its header,
extent and block; and only its extent is written, which the caller's
objects avoid (`CallInv.obj_apart`). -/
theorem CallInv.refSwap {F : CallFrame} {G : Nat → Prop} {s t : CallState} {k : RefOp} {x : Nat}
    (hI : CallInv A F G s) (he : RefSwapEffect A G k s x t) (hnp : ¬ Protected F s.view.heap x) :
    CallInv A F G t ∧ StepFrame F s t := by
  obtain ⟨⟨hdr, body⟩, size, v, v', rd', hx, ha, hb, -, -, hheld, hw, ho', rfl⟩ := he
  simp only at hb; subst hb
  have hcl := hI.wf.1.2.1
  have hlive_of : ∀ q, 0 < s.held q + (ObjBody.sealed .ref size [v]).refs.count q -
      (ObjBody.sealed .ref size [v']).refs.count q → s.view.heap.Live q := fun q hq => by
    by_cases hq0 : 0 < s.held q
    · exact hI.held_live q hq0
    · exact hcl x _ ha q (List.count_pos_iff.mp
        (show 0 < List.count q (ObjBody.sealed .ref size [v]).refs by omega))
  have hrefs : ∀ r ∈ (ObjBody.sealed .ref size [v']).refs, s.view.heap.Live r := fun r hr => by
    have := List.count_pos_iff.mpr hr
    have := hheld r
    exact hI.held_live r (by omega)
  have hwf := hI.wf.replace (o' := (hdr, .sealed .ref size [v'])) ha rfl hw ho' hrefs
  have hH' : ∀ c, s.view.heap.set x (hdr, .sealed .ref size [v']) c =
      if c = x then some (hdr, .sealed .ref size [v']) else s.view.heap c := fun _ => rfl
  have hlive' : ∀ c, s.view.heap.Live c → (s.view.heap.set x (hdr, .sealed .ref size [v'])).Live c :=
    fun c hc => by
      by_cases hca : c = x
      · subst hca; simp [LeanHeap.Live, hH']
      · simpa [LeanHeap.Live, hH', hca] using hc
  refine ⟨⟨hwf, ?_, fun q hq => hlive' q (hlive_of q hq), fun q hq => hlive' q (hI.ext_live q hq),
    hI.globals, hI.raw_nodup, hI.raw_pending, hI.raw_packable, hI.reserved, ?_, hI.resv_nodup,
    hI.resv_pending, hI.resv_raw, hI.reserved_resv⟩,
    ⟨fun c hc => ?_, fun y hy => hw y (hy.out (fun b hb => ?_) (hI.obj_apart ha hnp)),
      fun _ _ _ h => h, fun c o'' hc ho'' ht => ?_⟩⟩
  · obtain ⟨S, hS, hbd⟩ := hI.sound
    have haS : x ∈ S := hS.2 x (by simp [ha])
    have hS' : Support (s.view.heap.set x (hdr, .sealed .ref size [v'])) S := ⟨hS.1, fun c hc => by
      by_cases hca : c = x
      · subst hca; exact haS
      · exact hS.2 c (by simpa [hH', hca] using hc)⟩
    have hedge : ∀ y, edgesFrom (s.view.heap.set x (hdr, .sealed .ref size [v'])) S y +
        (ObjBody.sealed .ref size [v]).refs.count y =
        edgesFrom s.view.heap S y + (ObjBody.sealed .ref size [v']).refs.count y := fun y => by
      have := edgesFrom_update (H := s.view.heap) (H' := s.view.heap.set x (hdr, .sealed .ref size [v']))
        (x := y) hS.1 haS fun b hba => by simp [hH', hba]
      simpa [ha, hH'] using this
    refine ⟨S, hS', fun c oc n hc hn => ?_⟩
    have hec := hedge c
    have h3 := hheld c
    dsimp only at hc ⊢
    rw [hH'] at hc
    split at hc
    · next hca =>
      subst hca; cases hc
      have h2 := hbd c _ n ha hn
      dsimp only at h2 ⊢
      omega
    · have h2 := hbd c oc n hc hn
      dsimp only at h2 ⊢
      omega
  · refine hI.storage.transfer (Q := (· = x)) (fun c hc => ?_) (fun c oc hq hoc ht => ?_)
      (fun c oc hoc _ _ hq => ?_) fun c n _ _ hn => hn
    · refine hc.lift (P := fun c => Reachable s.view.heap _ c ∨ c = x) (fun c hc => ?_)
        fun a' oc b ha' hb hp => ?_
      · simp only at hc
        rcases hc with hc | hc
        · by_cases hc0 : 0 < s.held c
          · exact .inl (.root (.inl hc0))
          · exact .inl (.edge hx ha (List.count_pos_iff.mp
              (show 0 < List.count c (ObjBody.sealed .ref size [v]).refs by omega)))
        · exact .inl (.root (.inr hc))
      · dsimp only at ha'
        rw [hH'] at ha'
        split at ha'
        · next hea =>
          subst hea; cases ha'
          have := List.count_pos_iff.mpr (show b ∈ (ObjBody.sealed .ref size [v']).refs from hb)
          have := hheld b
          exact .inl (.root (.inl (by omega)))
        · next hea => exact .inl (.edge (hp.resolve_right hea) ha' hb)
    · subst hq
      dsimp only at hoc
      rw [hH'] at hoc; simp only [ite_true, Option.some.injEq] at hoc; subst hoc
      have := hI.storage c hx _ ha ht
      exact this
    · dsimp only at hoc
      rw [hH'] at hoc; simp only [hq, ite_false] at hoc
      exact ⟨oc, hoc, ‹_›, rfl, rfl⟩
  · have hca : c ≠ x := fun e => hnp (e ▸ hc)
    unfold SameShape; simp [hH', hca]
  · rcases hI.reserved_apart hb ha with h | h
    · exact .inr h
    · exact .inl h
  · have hca : c ≠ x := fun e => hnp (e ▸ hc)
    dsimp only at ho''; rw [hH'] at ho''; simp only [hca, ite_false] at ho''
    exact ⟨o'', ho'', ht⟩

/-- **An exchange keeps the invariant**, whatever ref it exchanges
(`CallInv.refSwap`'s invariant part, which asks nothing of the ref): no
count changes, the ref's references balance the call's tokens, the new
word is live, and the reach of the call's tokens and globals is the one
before, the old word through the ref's slot. -/
theorem CallInv.refSwap_inv {F : CallFrame} {G : Nat → Prop} {s t : CallState} {k : RefOp} {x : Nat}
    (hI : CallInv A F G s) (he : RefSwapEffect A G k s x t) : CallInv A F G t := by
  obtain ⟨⟨hdr, body⟩, size, v, v', rd', hx, ha, hb, -, -, hheld, hw, ho', rfl⟩ := he
  simp only at hb; subst hb
  have hcl := hI.wf.1.2.1
  have hlive_of : ∀ q, 0 < s.held q + (ObjBody.sealed .ref size [v]).refs.count q -
      (ObjBody.sealed .ref size [v']).refs.count q → s.view.heap.Live q := fun q hq => by
    by_cases hq0 : 0 < s.held q
    · exact hI.held_live q hq0
    · exact hcl x _ ha q (List.count_pos_iff.mp
        (show 0 < List.count q (ObjBody.sealed .ref size [v]).refs by omega))
  have hrefs : ∀ r ∈ (ObjBody.sealed .ref size [v']).refs, s.view.heap.Live r := fun r hr => by
    have := List.count_pos_iff.mpr hr
    have := hheld r
    exact hI.held_live r (by omega)
  have hwf := hI.wf.replace (o' := (hdr, .sealed .ref size [v'])) ha rfl hw ho' hrefs
  have hH' : ∀ c, s.view.heap.set x (hdr, .sealed .ref size [v']) c =
      if c = x then some (hdr, .sealed .ref size [v']) else s.view.heap c := fun _ => rfl
  have hlive' : ∀ c, s.view.heap.Live c → (s.view.heap.set x (hdr, .sealed .ref size [v'])).Live c :=
    fun c hc => by
      by_cases hca : c = x
      · subst hca; simp [LeanHeap.Live, hH']
      · simpa [LeanHeap.Live, hH', hca] using hc
  refine ⟨hwf, ?_, fun q hq => hlive' q (hlive_of q hq), fun q hq => hlive' q (hI.ext_live q hq),
    hI.globals, hI.raw_nodup, hI.raw_pending, hI.raw_packable, hI.reserved, ?_, hI.resv_nodup,
    hI.resv_pending, hI.resv_raw, hI.reserved_resv⟩
  · obtain ⟨S, hS, hbd⟩ := hI.sound
    have haS : x ∈ S := hS.2 x (by simp [ha])
    have hS' : Support (s.view.heap.set x (hdr, .sealed .ref size [v'])) S := ⟨hS.1, fun c hc => by
      by_cases hca : c = x
      · subst hca; exact haS
      · exact hS.2 c (by simpa [hH', hca] using hc)⟩
    have hedge : ∀ y, edgesFrom (s.view.heap.set x (hdr, .sealed .ref size [v'])) S y +
        (ObjBody.sealed .ref size [v]).refs.count y =
        edgesFrom s.view.heap S y + (ObjBody.sealed .ref size [v']).refs.count y := fun y => by
      have := edgesFrom_update (H := s.view.heap) (H' := s.view.heap.set x (hdr, .sealed .ref size [v']))
        (x := y) hS.1 haS fun b hba => by simp [hH', hba]
      simpa [ha, hH'] using this
    refine ⟨S, hS', fun c oc n hc hn => ?_⟩
    have hec := hedge c
    have h3 := hheld c
    dsimp only at hc ⊢
    rw [hH'] at hc
    split at hc
    · next hca =>
      subst hca; cases hc
      have h2 := hbd c _ n ha hn
      dsimp only at h2 ⊢
      omega
    · have h2 := hbd c oc n hc hn
      dsimp only at h2 ⊢
      omega
  · refine hI.storage.transfer (Q := (· = x)) (fun c hc => ?_) (fun c oc hq hoc ht => ?_)
      (fun c oc hoc _ _ hq => ?_) fun c n _ _ hn => hn
    · refine hc.lift (P := fun c => Reachable s.view.heap _ c ∨ c = x) (fun c hc => ?_)
        fun a' oc b ha' hb hp => ?_
      · simp only at hc
        rcases hc with hc | hc
        · by_cases hc0 : 0 < s.held c
          · exact .inl (.root (.inl hc0))
          · exact .inl (.edge hx ha (List.count_pos_iff.mp
              (show 0 < List.count c (ObjBody.sealed .ref size [v]).refs by omega)))
        · exact .inl (.root (.inr hc))
      · dsimp only at ha'
        rw [hH'] at ha'
        split at ha'
        · next hea =>
          subst hea; cases ha'
          have := List.count_pos_iff.mpr (show b ∈ (ObjBody.sealed .ref size [v']).refs from hb)
          have := hheld b
          exact .inl (.root (.inl (by omega)))
        · next hea => exact .inl (.edge (hp.resolve_right hea) ha' hb)
    · subst hq
      dsimp only at hoc
      rw [hH'] at hoc; simp only [ite_true, Option.some.injEq] at hoc; subst hoc
      have := hI.storage c hx _ ha ht
      exact this
    · dsimp only at hoc
      rw [hH'] at hoc; simp only [hq, ite_false] at hoc
      exact ⟨oc, hoc, ‹_›, rfl, rfl⟩

/-- **The view and bytes a sequential run of events with ref exchanges
leads to, and each of its states, keep the invariant and the caller's
part** as it was at the run's start (`IRun.seqSummary`), when no ref it
exchanges is one the caller's references reach at the start
(`Protected`; the caller's objects keep their shapes, so the same ones
are reached at each state): each exchange by `CallInv.refSwap`. An
exchange of a reached ref changes a protected object's shape
(`RefST.lean`). -/
theorem IRun.seqSummaryX {E : RuntimeEnv A} {F : CallFrame} {G : Nat → Prop} {s₀ s : CallState}
    {evs : List CallEvent} (hI : CallInv A F G s₀) (h : IRun E G s₀ evs s)
    (hs : CallEvent.SeqX s₀ evs) (hX : ∀ x ∈ CallEvent.refs evs, ¬ Protected F s₀.view.heap x) :
    CallInv A F G s ∧ StepFrame F s₀ s ∧
      ∀ t ∈ CallEvent.states s₀ evs, CallInv A F G t ∧ StepFrame F s₀ t := by
  induction h with
  | nil => exact ⟨hI, StepFrame.refl F _, fun _ h => nomatch h⟩
  | own hst _ ih =>
    obtain ⟨hI₂, hf₁⟩ := hst.inv hI
    obtain ⟨hI₃, hf₂, hall⟩ := ih hI₂ hs fun x hx hp => hX x hx (Protected.back_of_shape hf₁.shape hp)
    refine ⟨hI₃, hf₁.trans hf₂, fun t ht => ?_⟩
    rcases List.mem_cons.mp ht with rfl | ht
    · exact ⟨hI₂, hf₁⟩
    · obtain ⟨hIt, hft⟩ := hall t ht
      exact ⟨hIt, hf₁.trans hft⟩
  | env _ _ => exact hs.elim
  | mark _ _ _ _ _ _ ih =>
    obtain ⟨hm, hs'⟩ := hs
    obtain ⟨hI₂, hf₁⟩ := hI.markMt hm
    obtain ⟨hI₃, hf₂, hall⟩ := ih hI₂ hs' fun x hx hp => hX x hx (Protected.back_of_shape hf₁.shape hp)
    refine ⟨hI₃, hf₁.trans hf₂, fun t ht => ?_⟩
    rcases List.mem_cons.mp ht with rfl | ht
    · exact ⟨hI₂, hf₁⟩
    · obtain ⟨hIt, hft⟩ := hall t ht
      exact ⟨hIt, hf₁.trans hft⟩
  | refSwap hsw _ ih =>
    obtain ⟨hI₂, hf₁⟩ := hI.refSwap hsw (hX _ List.mem_cons_self)
    obtain ⟨hI₃, hf₂, hall⟩ := ih hI₂ hs fun x hx hp =>
      hX x (List.mem_cons_of_mem _ hx) (Protected.back_of_shape hf₁.shape hp)
    refine ⟨hI₃, hf₁.trans hf₂, fun t ht => ?_⟩
    rcases List.mem_cons.mp ht with rfl | ht
    · exact ⟨hI₂, hf₁⟩
    · obtain ⟨hIt, hft⟩ := hall t ht
      exact ⟨hIt, hf₁.trans hft⟩

/-- **A return of a sequential call** keeps what `CallPost.summary`
gives, for observations whose events include the call's own marks. -/
theorem SCallPost.summary {E : RuntimeEnv A} {G : Nat → Prop} {P : CallPolicy} {F : CallFrame}
    {args : List Nat} {V V' : AllocView} {rd rd' : ByteReader} {r : Nat} {io : ICallObs}
    (hentry : EntryOK A F G args V rd) (h : SCallPost E G P args V rd io (.ok (r, V', rd'))) :
    V'.WF A rd' ∧ RCSoundMT V'.heap (fun q => F.ext q + resultRefs r q) ∧
      (¬ IsScalar r → V'.heap.Live r ∧
        (TaskFree V'.heap r → DropPre (fun q => F.ext q + resultRefs r q) (resultRefs r) r V')) ∧
      (∀ q, 0 < F.ext q → V'.heap.Live q) ∧ (∀ b ∈ F.reserved, b ∈ V'.pending) ∧
      (∀ c, Protected F V.heap c → SameShape V.heap V'.heap c) ∧
      (∀ x, ProtByte F V x → rd' x = rd x) ∧
      (∀ c n, Protected F V.heap c → (c, n) ∈ V.blocks → (c, n) ∈ V'.blocks) := by
  obtain ⟨⟨-, -, s, hrun, rfl, rfl, hheld, -⟩, hseq, -⟩ := h
  obtain ⟨hI, hf, -⟩ := hrun.seqSummary hentry hseq
  refine ⟨hI.wf, hheld ▸ hI.sound, fun hr => ?_, hI.ext_live, fun b hb => (hI.reserved b hb).1,
    hf.shape, hf.bytes, hf.blocks⟩
  have hpos : 0 < s.held r := by rw [hheld]; simp [resultRefs, hr]
  exact ⟨hI.held_live r hpos, fun hT => hheld ▸ hI.dropPre hpos hT⟩

/-- `CallPost.keeps_dropStorage` for a sequential call's observation as
events. -/
theorem SCallPost.keeps_dropStorage {E : RuntimeEnv A} {G : Nat → Prop} {P : CallPolicy}
    {F : CallFrame} {args : List Nat} {V V' : AllocView} {rd rd' : ByteReader} {r : Nat}
    {io : ICallObs} (hentry : EntryOK A F G args V rd) (h : SCallPost E G P args V rd io (.ok (r, V', rd')))
    (hS : DropStorage V (0 < F.ext ·)) : DropStorage V' (0 < F.ext ·) := by
  obtain ⟨⟨-, -, s, hrun, rfl, rfl, -, -⟩, hseq, -⟩ := h
  obtain ⟨-, hf, -⟩ := hrun.seqSummary hentry hseq
  intro c hc o' ho' ht
  have hc0 : Protected F (CallState.entry args V rd).view.heap c := (Protected.of_shape hf.shape).mp hc
  obtain ⟨o, ho, hto⟩ := hf.tracked c o' hc0 ho' ht
  have hsh := hf.shape c hc0
  have he := hsh.extent ho ho'
  have hb : o'.2 = o.2 := by
    unfold SameShape at hsh; rw [ho, ho'] at hsh
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hsh
    exact hsh.2.2.symm
  obtain ⟨hab, hpk⟩ := hS c hc0 o ho hto
  exact ⟨hab.transfer hb he fun n hn => hf.blocks c n hc0 hn, hpk⟩

/-- `CallPost.keeps_repr` for a sequential call's observation as
events. -/
theorem SCallPost.keeps_repr {α : Type} [LeanRepr α] [LeanRepr.Local α] {E : RuntimeEnv A}
    {G : Nat → Prop} {P : CallPolicy} {F : CallFrame} {args : List Nat} {V V' : AllocView}
    {rd rd' : ByteReader} {r w : Nat} {x : α} {io : ICallObs} (hentry : EntryOK A F G args V rd)
    (h : SCallPost E G P args V rd io (.ok (r, V', rd'))) (hw : ¬ IsScalar w → 0 < F.ext w)
    (hx : LeanRepr.boxed V.heap x w) : LeanRepr.boxed V'.heap x w := by
  have hsh := (h.summary hentry).2.2.2.2.2.1
  refine LeanRepr.Local.frame (fun c hc => hsh c ?_) hx
  exact hc.mono_roots fun q ⟨hq, hns⟩ => hq ▸ hw (hq ▸ hns)

/-- **Every observed state** of a sequential call's observation as
events keeps the invariant and the caller's part (`CallPost.trace`):
each state its events reach. A failed mark's end, the view and bytes at
the failure, is not one of them. -/
theorem SCallPost.trace {E : RuntimeEnv A} {G : Nat → Prop} {P : CallPolicy} {F : CallFrame}
    {args : List Nat} {V : AllocView} {rd : ByteReader} {io : ICallObs}
    {out : Outcome (Nat × AllocView × ByteReader)} (hentry : EntryOK A F G args V rd)
    (h : SCallPost E G P args V rd io out) :
    ∀ t ∈ CallEvent.states (CallState.entry args V rd) io.events,
      CallInv A F G t ∧ StepFrame F (CallState.entry args V rd) t := by
  obtain ⟨h, hseq, -⟩ := h
  match out, h with
  | .ok _, ⟨_, _, _, hrun, _⟩ => exact (hrun.seqSummary hentry hseq).2.2
  | .abort, ⟨_, hrun, _⟩ => exact (hrun.seqSummary hentry hseq).2.2

/-! ## Sequential calls with ref exchanges (REFST-APPLY) -/

/-- The reach that never passes `X` is reach. -/
theorem ReachOff.reachable {H : LeanHeap} {X R : Nat → Prop} {c : Nat} (h : ReachOff H X R c) :
    Reachable H R c := by
  induction h with
  | root h => exact .root h
  | edge _ _ ha hb ih => exact .edge ih ha hb

/-- With no cut, it is all of the reach. -/
theorem reachOff_bot {H : LeanHeap} {R : Nat → Prop} {c : Nat} :
    ReachOff H (fun _ => False) R c ↔ Reachable H R c := by
  refine ⟨ReachOff.reachable, fun h => ?_⟩
  induction h with
  | root h => exact .root h
  | edge _ ha hb ih => exact .edge ih (fun h => h) ha hb

/-- A larger cut reaches less. -/
theorem ReachOff.mono_cut {H : LeanHeap} {X X' R : Nat → Prop} (hX : ∀ c, X c → X' c) {c : Nat}
    (h : ReachOff H X' R c) : ReachOff H X R c := by
  induction h with
  | root h => exact .root h
  | edge _ hn ha hb ih => exact .edge ih (fun h => hn (hX _ h)) ha hb

theorem ProtectedCut.protected {X : Nat → Prop} {F : CallFrame} {H : LeanHeap} {c : Nat}
    (h : ProtectedCut X F H c) : Protected F H c :=
  ReachOff.reachable h

theorem RefShape.of_sameShape {H H' : LeanHeap} {c : Nat} (h : SameShape H H' c) : RefShape H H' c :=
  .inl h

theorem RefShape.trans {H₁ H₂ H₃ : LeanHeap} {c : Nat} (h₁ : RefShape H₁ H₂ c)
    (h₂ : RefShape H₂ H₃ c) : RefShape H₁ H₃ c := by
  rcases h₁ with h₁ | ⟨hd, hd', size, v, v', e₁, e₂, ht, ho⟩
  · rcases h₂ with h₂ | ⟨hd₂, hd₃, size₂, v₂, v₃, e₂, e₃, ht₂, ho₂⟩
    · exact .inl (h₁.trans h₂)
    · obtain ⟨hd₁, e₁, ht₁, ho₁⟩ := SameShape.some h₁.symm e₂
      exact .inr ⟨hd₁, hd₃, size₂, v₂, v₃, e₁, e₃, by rw [ht₂, ht₁], by rw [ho₂, ho₁]⟩
  · rcases h₂ with h₂ | ⟨hd₂, hd₃, size₂, v₂, v₃, e₂', e₃, ht₂, ho₂⟩
    · obtain ⟨hd₃, e₃, ht₃, ho₃⟩ := SameShape.some h₂ e₂
      exact .inr ⟨hd, hd₃, size, v, v', e₁, e₃, by rw [ht₃, ht], by rw [ho₃, ho]⟩
    · rw [e₂] at e₂'; cases e₂'
      exact .inr ⟨hd, hd₃, size, v, v₃, e₁, e₃, by rw [ht₂, ht], by rw [ho₂, ho]⟩

/-- An edge `ReachOff` follows (out of an object off `X`) is one in
every heap that keeps that object's shape; so the cut reach is the same
set in a later heap keeping the shapes of its objects off `X`. -/
theorem ProtectedCut.of_shape {X : Nat → Prop} {F : CallFrame} {H H' : LeanHeap}
    (hsh : ∀ c, ProtectedCut X F H c → ¬ X c → SameShape H H' c) {c : Nat} :
    ProtectedCut X F H' c ↔ ProtectedCut X F H c := by
  constructor
  · intro h
    induction h with
    | root h => exact .root h
    | @edge a b o _ hn ha hb ih =>
      obtain ⟨hd, bd⟩ := o
      obtain ⟨hd', ha', -⟩ := SameShape.some (hsh a ih hn).symm ha
      exact .edge ih hn ha' hb
  · intro h
    induction h with
    | root h => exact .root h
    | @edge a b o hr hn ha hb ih =>
      obtain ⟨hd, bd⟩ := o
      obtain ⟨hd', ha', -⟩ := SameShape.some (hsh a hr hn) ha
      exact .edge ih hn ha' hb

/-- A full frame is a cut frame, the cut's objects being reached. -/
theorem StepFrame.cut {X : Nat → Prop} {F : CallFrame} {s s' : CallState}
    (hext : ∀ c o, s.view.heap c = some o → 8 ≤ o.extent) (h : StepFrame F s s') :
    StepFrameCut X F s s' where
  shape c hc _ := h.shape c hc.protected
  refShape c hc _ := .inl (h.shape c hc.protected)
  bytes x hx := h.bytes x (by
    rcases hx with hx | ⟨c, o, hc, ho, hx⟩
    · exact .inl hx
    · refine .inr ⟨c, o, hc.protected, ho, ?_⟩
      have := hext c o ho
      rcases hx with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩ <;> exact ⟨h1, by omega⟩)
  blocks c n hc hn := h.blocks c n hc.protected hn
  tracked c o' hc ho' ht := h.tracked c o' hc.protected ho' ht

theorem StepFrameCut.refl (X : Nat → Prop) (F : CallFrame) (s : CallState) : StepFrameCut X F s s :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => .inl rfl, fun _ _ => rfl, fun _ _ _ h => h,
    fun _ o _ h ht => ⟨o, h, ht⟩⟩

/-- Every object of a call's view spans at least its header. -/
theorem CallInv.extent_ge {F : CallFrame} {G : Nat → Prop} {s : CallState} (hI : CallInv A F G s) :
    ∀ c o, s.view.heap c = some o → 8 ≤ o.extent :=
  fun c o h => Obj.extent_ge (hI.wf.1.1 c o h).2.1

/-- An object of the same shape in a later heap spans as much. -/
theorem SameShape.extent_some {H H' : LeanHeap} {c : Nat} {o : Obj} (h : SameShape H H' c)
    (ho : H c = Option.some o) : ∃ o', H' c = Option.some o' ∧ o'.extent = o.extent := by
  obtain ⟨hd, b⟩ := o
  obtain ⟨hd', ho', -, -⟩ := h.some ho
  exact ⟨_, ho', h.extent ho ho'⟩

/-- The bytes kept with the cut at `s` are kept with it at `s'`, when the
step keeps the cut's shapes. -/
theorem ProtByteCut.of_frame {X : Nat → Prop} {F : CallFrame} {s s' : CallState}
    (h : StepFrameCut X F s s') {x : Nat} (hx : ProtByteCut X F s.view x) :
    ProtByteCut X F s'.view x := by
  rcases hx with hx | ⟨c, o, hc, ho, hx⟩
  · exact .inl hx
  · have hc' : ProtectedCut X F s'.view.heap c := (ProtectedCut.of_shape h.shape).mpr hc
    rcases hx with ⟨hn, h1, h2⟩ | ⟨hX, h1, h2⟩
    · obtain ⟨o', ho', he⟩ := SameShape.extent_some (h.shape c hc hn) ho
      exact .inr ⟨c, o', hc', ho', .inl ⟨hn, h1, by rw [he]; exact h2⟩⟩
    · rcases h.refShape c hc hX with hs | ⟨hd, hd', size, v, v', -, e', -, -⟩
      · obtain ⟨o', ho', -⟩ := SameShape.extent_some hs ho
        exact .inr ⟨c, o', hc', ho', .inr ⟨hX, h1, h2⟩⟩
      · exact .inr ⟨c, _, hc', e', .inr ⟨hX, h1, h2⟩⟩

theorem StepFrameCut.trans {X : Nat → Prop} {F : CallFrame} {s₁ s₂ s₃ : CallState}
    (h₁ : StepFrameCut X F s₁ s₂) (h₂ : StepFrameCut X F s₂ s₃) : StepFrameCut X F s₁ s₃ where
  shape c hc hn := (h₁.shape c hc hn).trans (h₂.shape c ((ProtectedCut.of_shape h₁.shape).mpr hc) hn)
  refShape c hc hX :=
    (h₁.refShape c hc hX).trans (h₂.refShape c ((ProtectedCut.of_shape h₁.shape).mpr hc) hX)
  bytes x hx := (h₂.bytes x (ProtByteCut.of_frame h₁ hx)).trans (h₁.bytes x hx)
  blocks c n hc hn := h₂.blocks c n ((ProtectedCut.of_shape h₁.shape).mpr hc) (h₁.blocks c n hc hn)
  tracked c o hc ho ht := by
    obtain ⟨o₂, h₂', ht₂⟩ := h₂.tracked c o ((ProtectedCut.of_shape h₁.shape).mpr hc) ho ht
    exact h₁.tracked c o₂ hc h₂' ht₂

/-- **An exchange keeps the cut frame when the cut holds the ref if the
caller's references reach it without passing the cut**, whatever the
ref: objects off the cut are not the ref and are unchanged; the ref keeps
its ref shape, its block and its header, whose bytes after its count it
rewrites with their own values (its encoding before and after); only its
extent is written, which the other objects and the reserved blocks
avoid. -/
theorem CallInv.refSwap_cut_of {X : Nat → Prop} {F : CallFrame} {G : Nat → Prop}
    {s t : CallState} {k : RefOp} {x : Nat} (hI : CallInv A F G s) (he : RefSwapEffect A G k s x t)
    (hXx : ProtectedCut X F s.view.heap x → X x) : StepFrameCut X F s t := by
  obtain ⟨⟨hdr, body⟩, size, v, v', rd', -, ha, hb, -, -, -, hw, ho', rfl⟩ := he
  simp only at hb; subst hb
  have hH' : ∀ c, s.view.heap.set x (hdr, .sealed .ref size [v']) c =
      if c = x then some (hdr, .sealed .ref size [v']) else s.view.heap c := fun _ => rfl
  have h8 := hI.extent_ge
  refine ⟨fun c hc hn => ?_, fun c _ hXc => ?_, fun y hy => ?_, fun _ _ _ h => h,
    fun c o'' _ ho'' ht => ?_⟩
  · have hca : c ≠ x := fun e => by subst e; exact hn (hXx hc)
    unfold SameShape; simp [hH', hca]
  · by_cases hca : c = x
    · subst hca
      exact .inr ⟨hdr, hdr, size, v, v', ha, by simp [hH'], rfl, rfl⟩
    · exact .inl (by unfold SameShape; simp [hH', hca])
  · show rd' y = s.bytes y
    have hxe := h8 x _ ha
    rcases hy with ⟨b, hb, h1, h2⟩ | ⟨c, o, hcP, ho, hy⟩
    · refine hw y ?_
      rcases hI.reserved_apart hb ha with h | h <;> omega
    · by_cases hca : c = x
      · subst hca
        rw [ha] at ho; cases ho
        rcases hy with ⟨hn, -, -⟩ | ⟨-, h1, h2⟩
        · exact absurd (hXx hcP) hn
        have hold := (hI.wf.1.1 c _ ha).2.2.1
        have hnew := ho'.2.2.1
        have hl : y - c < (hdrBytes hdr).length := by
          rw [(hdrBytes_offsets hdr).1]; simp only [Layout.hdrSize]; omega
        have e1 := hold (y - c) hl
        have e2 := hnew (y - c) hl
        have hy' : c + (y - c) = y := by omega
        rw [hy'] at e1 e2
        exact e2.trans e1.symm
      · have hc8 := h8 c o ho
        refine hw y ?_
        rcases hI.wf.1.2.2 x c _ o ha ho (Ne.symm hca) with h | h <;>
          rcases hy with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩ <;> omega
  · by_cases hca : c = x
    · subst hca
      dsimp only at ho''; rw [hH'] at ho''; simp only [ite_true, Option.some.injEq] at ho''
      subst ho''
      exact ⟨_, ha, ht⟩
    · dsimp only at ho''; rw [hH'] at ho''; simp only [hca, ite_false] at ho''
      exact ⟨o'', ho'', ht⟩

/-- **An exchange of a ref of the cut keeps the cut frame**, whatever the
ref (`CallInv.refSwap_cut_of`). -/
theorem CallInv.refSwap_cut {X : Nat → Prop} {F : CallFrame} {G : Nat → Prop} {s t : CallState}
    {k : RefOp} {x : Nat} (hI : CallInv A F G s) (he : RefSwapEffect A G k s x t) (hXx : X x) :
    StepFrameCut X F s t :=
  hI.refSwap_cut_of he fun _ => hXx

/-- **The view and bytes a sequential run of events with ref exchanges
leads to, and each of its states, keep the invariant and the caller's
part reached without passing an exchanged ref** (`IRun.seqSummaryX`
with no premise on the refs): for a cut `X` holding every ref the run
exchanges, the objects the caller's references reach without passing
`X` (`ProtectedCut`) keep their shapes off `X` and their ref shapes on
it, with their blocks, and the bytes kept (`ProtByteCut`) their values.
Every operation and mark keeps the whole caller's part at its state
(`CallStep.inv`, `CallInv.markMt`), which the cut part is of; every
exchange keeps the invariant (`CallInv.refSwap_inv`) and the cut frame
(`CallInv.refSwap_cut`). -/
theorem IRun.seqSummary_cut {E : RuntimeEnv A} {F : CallFrame} {G : Nat → Prop} {X : Nat → Prop}
    {s₀ s : CallState} {evs : List CallEvent} (hI : CallInv A F G s₀) (h : IRun E G s₀ evs s)
    (hs : CallEvent.SeqX s₀ evs) (hX : ∀ x ∈ CallEvent.refs evs, X x) :
    CallInv A F G s ∧ StepFrameCut X F s₀ s ∧
      ∀ t ∈ CallEvent.states s₀ evs, CallInv A F G t ∧ StepFrameCut X F s₀ t := by
  induction h with
  | nil => exact ⟨hI, StepFrameCut.refl X F _, fun _ h => nomatch h⟩
  | own hst _ ih =>
    obtain ⟨hI₂, hf₁⟩ := hst.inv hI
    have hc₁ := hf₁.cut (X := X) hI.extent_ge
    obtain ⟨hI₃, hf₂, hall⟩ := ih hI₂ hs hX
    refine ⟨hI₃, hc₁.trans hf₂, fun t ht => ?_⟩
    rcases List.mem_cons.mp ht with rfl | ht
    · exact ⟨hI₂, hc₁⟩
    · obtain ⟨hIt, hft⟩ := hall t ht
      exact ⟨hIt, hc₁.trans hft⟩
  | env _ _ => exact hs.elim
  | mark _ _ _ _ _ _ ih =>
    obtain ⟨hm, hs'⟩ := hs
    obtain ⟨hI₂, hf₁⟩ := hI.markMt hm
    have hc₁ := hf₁.cut (X := X) hI.extent_ge
    obtain ⟨hI₃, hf₂, hall⟩ := ih hI₂ hs' hX
    refine ⟨hI₃, hc₁.trans hf₂, fun t ht => ?_⟩
    rcases List.mem_cons.mp ht with rfl | ht
    · exact ⟨hI₂, hc₁⟩
    · obtain ⟨hIt, hft⟩ := hall t ht
      exact ⟨hIt, hc₁.trans hft⟩
  | refSwap hsw _ ih =>
    have hI₂ := hI.refSwap_inv hsw
    have hc₁ := hI.refSwap_cut hsw (hX _ List.mem_cons_self)
    obtain ⟨hI₃, hf₂, hall⟩ := ih hI₂ hs fun x hx => hX x (List.mem_cons_of_mem _ hx)
    refine ⟨hI₃, hc₁.trans hf₂, fun t ht => ?_⟩
    rcases List.mem_cons.mp ht with rfl | ht
    · exact ⟨hI₂, hc₁⟩
    · obtain ⟨hIt, hft⟩ := hall t ht
      exact ⟨hIt, hc₁.trans hft⟩

/-- **A return of a sequential call with ref exchanges** keeps what
`SCallPost.summary` gives, when no ref it exchanges is one the caller's
references reach at its entry (`IRun.seqSummaryX`). -/
theorem SCallPostX.summary {E : RuntimeEnv A} {G : Nat → Prop} {P : CallPolicy} {F : CallFrame}
    {args : List Nat} {V V' : AllocView} {rd rd' : ByteReader} {r : Nat} {io : ICallObs}
    (hentry : EntryOK A F G args V rd) (h : SCallPostX E G P args V rd io (.ok (r, V', rd')))
    (hX : ∀ x ∈ CallEvent.refs io.events, ¬ Protected F V.heap x) :
    V'.WF A rd' ∧ RCSoundMT V'.heap (fun q => F.ext q + resultRefs r q) ∧
      (¬ IsScalar r → V'.heap.Live r ∧
        (TaskFree V'.heap r → DropPre (fun q => F.ext q + resultRefs r q) (resultRefs r) r V')) ∧
      (∀ q, 0 < F.ext q → V'.heap.Live q) ∧ (∀ b ∈ F.reserved, b ∈ V'.pending) ∧
      (∀ c, Protected F V.heap c → SameShape V.heap V'.heap c) ∧
      (∀ x, ProtByte F V x → rd' x = rd x) ∧
      (∀ c n, Protected F V.heap c → (c, n) ∈ V.blocks → (c, n) ∈ V'.blocks) := by
  obtain ⟨⟨-, -, s, hrun, rfl, rfl, hheld, -⟩, hseq, -⟩ := h
  obtain ⟨hI, hf, -⟩ := hrun.seqSummaryX hentry hseq hX
  refine ⟨hI.wf, hheld ▸ hI.sound, fun hr => ?_, hI.ext_live, fun b hb => (hI.reserved b hb).1,
    hf.shape, hf.bytes, hf.blocks⟩
  have hpos : 0 < s.held r := by rw [hheld]; simp [resultRefs, hr]
  exact ⟨hI.held_live r hpos, fun hT => hheld ▸ hI.dropPre hpos hT⟩

/-- `SCallPost.keeps_repr` with ref exchanges, none of a ref the
caller's references reach (`SCallPostX.summary`). -/
theorem SCallPostX.keeps_repr {α : Type} [LeanRepr α] [LeanRepr.Local α] {E : RuntimeEnv A}
    {G : Nat → Prop} {P : CallPolicy} {F : CallFrame} {args : List Nat} {V V' : AllocView}
    {rd rd' : ByteReader} {r w : Nat} {x : α} {io : ICallObs} (hentry : EntryOK A F G args V rd)
    (h : SCallPostX E G P args V rd io (.ok (r, V', rd')))
    (hX : ∀ x ∈ CallEvent.refs io.events, ¬ Protected F V.heap x) (hw : ¬ IsScalar w → 0 < F.ext w)
    (hx : LeanRepr.boxed V.heap x w) : LeanRepr.boxed V'.heap x w := by
  have hsh := (h.summary hentry hX).2.2.2.2.2.1
  refine LeanRepr.Local.frame (fun c hc => hsh c ?_) hx
  exact hc.mono_roots fun q ⟨hq, hns⟩ => hq ▸ hw (hq ▸ hns)

/-- **Every observed state** of a sequential call with ref exchanges
keeps the invariant and the caller's part (`SCallPost.trace`), when no
ref it exchanges is one the caller's references reach at its entry. -/
theorem SCallPostX.trace {E : RuntimeEnv A} {G : Nat → Prop} {P : CallPolicy} {F : CallFrame}
    {args : List Nat} {V : AllocView} {rd : ByteReader} {io : ICallObs}
    {out : Outcome (Nat × AllocView × ByteReader)} (hentry : EntryOK A F G args V rd)
    (h : SCallPostX E G P args V rd io out)
    (hX : ∀ x ∈ CallEvent.refs io.events, ¬ Protected F V.heap x) :
    ∀ t ∈ CallEvent.states (CallState.entry args V rd) io.events,
      CallInv A F G t ∧ StepFrame F (CallState.entry args V rd) t := by
  obtain ⟨h, hseq, -⟩ := h
  match out, h with
  | .ok _, ⟨_, _, _, hrun, _⟩ => exact (hrun.seqSummaryX hentry hseq hX).2.2
  | .abort, ⟨_, hrun, _⟩ => exact (hrun.seqSummaryX hentry hseq hX).2.2

/-- **A return of a sequential call with ref exchanges keeps the
caller's part reached without passing an exchanged ref**, with no
premise on the refs (`SCallPostX.summary` with the cut `X`, any set
holding every ref the call exchanges; `IRun.seqSummary_cut`). -/
theorem SCallPostX.summary_cut {E : RuntimeEnv A} {G : Nat → Prop} {P : CallPolicy} {F : CallFrame}
    {X : Nat → Prop} {args : List Nat} {V V' : AllocView} {rd rd' : ByteReader} {r : Nat}
    {io : ICallObs} (hentry : EntryOK A F G args V rd)
    (h : SCallPostX E G P args V rd io (.ok (r, V', rd')))
    (hX : ∀ x ∈ CallEvent.refs io.events, X x) :
    V'.WF A rd' ∧ RCSoundMT V'.heap (fun q => F.ext q + resultRefs r q) ∧
      (¬ IsScalar r → V'.heap.Live r ∧
        (TaskFree V'.heap r → DropPre (fun q => F.ext q + resultRefs r q) (resultRefs r) r V')) ∧
      (∀ q, 0 < F.ext q → V'.heap.Live q) ∧ (∀ b ∈ F.reserved, b ∈ V'.pending) ∧
      (∀ c, ProtectedCut X F V.heap c → ¬ X c → SameShape V.heap V'.heap c) ∧
      (∀ c, ProtectedCut X F V.heap c → X c → RefShape V.heap V'.heap c) ∧
      (∀ x, ProtByteCut X F V x → rd' x = rd x) ∧
      (∀ c n, ProtectedCut X F V.heap c → (c, n) ∈ V.blocks → (c, n) ∈ V'.blocks) := by
  obtain ⟨⟨-, -, s, hrun, rfl, rfl, hheld, -⟩, hseq, -⟩ := h
  obtain ⟨hI, hf, -⟩ := hrun.seqSummary_cut hentry hseq hX
  refine ⟨hI.wf, hheld ▸ hI.sound, fun hr => ?_, hI.ext_live, fun b hb => (hI.reserved b hb).1,
    hf.shape, hf.refShape, hf.bytes, hf.blocks⟩
  have hpos : 0 < s.held r := by rw [hheld]; simp [resultRefs, hr]
  exact ⟨hI.held_live r hpos, fun hT => hheld ▸ hI.dropPre hpos hT⟩

/-- **Every observed state** of a sequential call with ref exchanges
keeps the invariant and the caller's part reached without passing an
exchanged ref (`SCallPostX.trace` with the cut, no premise on the
refs). -/
theorem SCallPostX.trace_cut {E : RuntimeEnv A} {G : Nat → Prop} {P : CallPolicy} {F : CallFrame}
    {X : Nat → Prop} {args : List Nat} {V : AllocView} {rd : ByteReader} {io : ICallObs}
    {out : Outcome (Nat × AllocView × ByteReader)} (hentry : EntryOK A F G args V rd)
    (h : SCallPostX E G P args V rd io out) (hX : ∀ x ∈ CallEvent.refs io.events, X x) :
    ∀ t ∈ CallEvent.states (CallState.entry args V rd) io.events,
      CallInv A F G t ∧ StepFrameCut X F (CallState.entry args V rd) t := by
  obtain ⟨h, hseq, -⟩ := h
  match out, h with
  | .ok _, ⟨_, _, _, hrun, _⟩ => exact (hrun.seqSummary_cut hentry hseq hX).2.2
  | .abort, ⟨_, hrun, _⟩ => exact (hrun.seqSummary_cut hentry hseq hX).2.2

/-- A footprint, from a word the caller holds, that meets no object of
`X` is in the caller's part reached without passing `X`. -/
theorem Footprint.protectedCut {X : Nat → Prop} {F : CallFrame} {H : LeanHeap} {w : Nat}
    (hw : ¬ IsScalar w → 0 < F.ext w) (hfp : ∀ a, Footprint H w a → ¬ X a) {a : Nat}
    (ha : Footprint H w a) : ProtectedCut X F H a := by
  induction ha with
  | root hr => obtain ⟨rfl, hns⟩ := hr; exact .root (hw hns)
  | @edge y b o hy ho hm ih => exact .edge ih (hfp y hy) ho hm

/-- **A representation the caller holds through a reference survives a
sequential call with ref exchanges** (`SCallPostX.keeps_repr` with no
premise on the frame), when its footprint meets no ref the call
exchanges. The premise cannot be dropped: a representation local to its
footprint may read a ref's slot word, which an exchange of that ref
changes (`RefSTApply.lean`). -/
theorem SCallPostX.keeps_repr_cut {α : Type} [LeanRepr α] [LeanRepr.Local α] {E : RuntimeEnv A}
    {G : Nat → Prop} {P : CallPolicy} {F : CallFrame} {args : List Nat} {V V' : AllocView}
    {rd rd' : ByteReader} {r w : Nat} {x : α} {io : ICallObs} (hentry : EntryOK A F G args V rd)
    (h : SCallPostX E G P args V rd io (.ok (r, V', rd'))) (hw : ¬ IsScalar w → 0 < F.ext w)
    (hfp : ∀ a, Footprint V.heap w a → a ∉ CallEvent.refs io.events)
    (hx : LeanRepr.boxed V.heap x w) : LeanRepr.boxed V'.heap x w := by
  have hsh := (h.summary_cut (X := (· ∈ CallEvent.refs io.events)) hentry fun _ h => h).2.2.2.2.2.1
  exact LeanRepr.Local.frame (fun a ha => hsh a (Footprint.protectedCut hw hfp ha) (hfp a ha)) hx

end LeanObjectModel
