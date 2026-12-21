/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.Ownership

/-!
# Facts about the array copy and the array and string `ensure_exclusive`

Under `RCSoundMT`, with the caller holding the reference to the argument:
- `lean_copy_expand_array_nonlinear` keeps `AllocView.WF`, is
  `RCBalanced` (consuming the argument, producing the copy), and frames
  everything outside the argument's reach and the fresh storage, on both
  of its paths: an exclusive argument's elements move to the copy and its
  block is freed; a shared one's elements are incremented and it is
  dropped (`CopyExpandArray.facts`);
- `lean_ensure_exclusive_array` and `lean_string_ensure_exclusive`
  return the argument itself when it is exclusive, else a fresh copy
  (`ArrayEnsureExclusive.facts`, `StringEnsureExclusive.facts`), as
  `SarrayEnsureExclusive.facts` does for scalar arrays;
- a fresh copy is in an allocator block of its extent, so the facts
  compose (a second copy's exclusive path needs that block), and every
  object other than the copy keeps its shape, except a freed argument
  that nothing referred to, so an `IsArray` representation with local
  elements moves to the result (`CopyExpandArray.isArray`,
  `ArrayEnsureExclusive.isArray`);
- every surviving object keeps its allocator block record, so the
  result of an array copy, owned, is in the next drop's or copy's domain
  (`CopyExpandArray.dropPre_result`: what the result's drop can free,
  the argument's could, `DropExhausts.of_copy`, and the argument is not
  among it, `CopyExpandArray.not_exhausts_arg`).

The shared path composes three steps: a fresh object, the increments of
its references (`IncEach.fresh`: balanced, producing the fresh
reference), and a drop (`DecRef.rcBalanced`); `RCBalanced.trans_new`
composes a step that only creates objects with any balanced step after
it.
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile}

/-! ## Counts and soundness across a balanced step -/

/-- A count step that ends at a tracked count starts at one, and moves
it exactly. -/
theorem CountStep.logical {k k' : RcKind} {d : Int} {n' : Nat} (h : CountStep k k' d)
    (h' : k'.logical = some n') : ∃ n, k.logical = some n ∧ (n' : Int) = n + d := by
  cases k <;> cases k' <;> simp_all [CountStep, RcKind.logical]

/-- `RCSoundMT` survives a balanced step: the references held outside
the heap lose the consumed ones and gain the produced ones (an object new
in the step is held only through its produced references). -/
theorem RCSoundMT.of_rcBalanced {H H' : LeanHeap} {ext consumed produced : Nat → Nat}
    (hS : RCSoundMT H ext) (hB : RCBalanced H H' consumed produced)
    (hc : ∀ x, consumed x ≤ ext x) :
    RCSoundMT H' (fun x => (if H x = none then 0 else ext x - consumed x) + produced x) := by
  obtain ⟨T, hT, hb⟩ := hS
  obtain ⟨S, S', hS, hS', hsurv, -, hnew⟩ := hB
  refine ⟨S', hS', fun a o' n h' hn => ?_⟩
  cases h : H a with
  | none =>
    obtain ⟨hk, -⟩ := hnew a o' h h'
    rw [hk] at hn
    simp only [RcKind.logical, Option.some.injEq] at hn
    simp only [h, ite_true]; omega
  | some o =>
    obtain ⟨-, -, hk⟩ := hsurv a o o' h h'
    obtain ⟨m, hm, he⟩ := hk.logical hn
    have := hb a o m h hm
    rw [edgesFrom_support hT hS] at this
    have := hc a
    simp only [h, reduceCtorEq, ite_false]
    omega

/-! ## Composing a creation with a balanced step -/

/-- A deletion closure is a root or a reference from an object. -/
theorem DeletionClosure.root_or_ref {H : LeanHeap} {c : Nat → Nat} {a : Nat}
    (h : DeletionClosure H c a) : 0 < c a ∨ ∃ b o, H b = some o ∧ a ∈ o.2.refs := by
  cases h with
  | root h => exact .inl h
  | child _ hb hr => exact .inr ⟨_, _, hb, hr⟩

/-- A deletion closure after a step that only creates the objects `N`,
none of them in it, is one before the step. -/
theorem DeletionClosure.of_reshape {H H₁ : LeanHeap} {N : List Nat} {c₁ c₂ : Nat → Nat} {a : Nat}
    (hR : Reshape H H₁ [] N) (hN : ∀ x ∈ N, ¬ DeletionClosure H₁ c₂ x)
    (h : DeletionClosure H₁ c₂ a) : DeletionClosure H (fun x => c₁ x + c₂ x) a := by
  induction h with
  | root h => exact .root (by omega)
  | @child x b ob hdc hb hr ih =>
    have hbN : b ∉ N := fun hm => hN b hm hdc
    have hk := hR.keep b (by simp) hbN
    rw [hb] at hk
    cases h0 : H b with
    | none => rw [h0] at hk; cases hk
    | some o₀ =>
      rw [h0] at hk
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hk
      exact .child ih h0 (by rw [hk.2.2]; exact hr)

/-- Composing a balanced step that frees nothing and creates the objects
`N` with any balanced step after it: the consumed and produced
references add up. The second step must not have a new object of the
first in its deletion closure, nor free an object the first produced a
reference to; the first must not consume or produce a reference to an
address the second starts without; and an object new in the
composition must end single-threaded. -/
theorem RCBalanced.trans_new {H H₁ H₂ : LeanHeap} {c₁ p₁ c₂ p₂ : Nat → Nat} {N : List Nat}
    (h₁ : RCBalanced H H₁ c₁ p₁) (hR : Reshape H H₁ [] N) (h₂ : RCBalanced H₁ H₂ c₂ p₂)
    (hN : ∀ x ∈ N, ¬ DeletionClosure H₁ c₂ x)
    (hp : ∀ x o, H x = some o → H₂ x = none → p₁ x = 0)
    (hdead : ∀ x, H₁ x = none → c₁ x = 0 ∧ p₁ x = 0)
    (hfresh : ∀ x o₂, H x = none → H₂ x = some o₂ → ∃ n, rcKind o₂.1.rc = .st n) :
    RCBalanced H H₂ (fun x => c₁ x + c₂ x) (fun x => p₁ x + p₂ x) := by
  obtain ⟨S, S₁, hS, hS₁, s1, -, n1⟩ := h₁
  obtain ⟨T₁, T₂, hT₁, hT₂, s2, f2, n2⟩ := h₂
  have hE₁ : ∀ x, edgesFrom H₁ T₁ x = edgesFrom H₁ S₁ x := edgesFrom_support hT₁ hS₁
  have hsome : ∀ x o, H x = some o → ∃ o₁, H₁ x = some o₁ := fun x o h => by
    have hxN : x ∉ N := fun hm => by rw [hR.newFresh x hm] at h; cases h
    have hk := hR.keep x (by simp) hxN
    rw [h] at hk
    cases h1 : H₁ x with
    | none => rw [h1] at hk; cases hk
    | some o₁ => exact ⟨o₁, rfl⟩
  refine ⟨S, T₂, hS, hT₂, fun a o o₂ ha ha₂ => ?_, fun a o ha ha₂ => ?_, fun a o₂ ha ha₂ => ?_⟩
  · obtain ⟨o₁, ha₁⟩ := hsome a o ha
    obtain ⟨t1, o1, k1⟩ := s1 a o o₁ ha ha₁
    obtain ⟨t2, o2, k2⟩ := s2 a o₁ o₂ ha₁ ha₂
    refine ⟨t2.trans t1, o2.trans o1, ?_⟩
    have := k1.trans k2
    rw [hE₁] at this
    have e : ((edgesFrom H₁ S₁ a : Nat) : Int) - edgesFrom H S a - c₁ a + p₁ a +
        ((edgesFrom H₂ T₂ a : Int) - edgesFrom H₁ S₁ a - c₂ a + p₂ a) =
        (edgesFrom H₂ T₂ a : Int) - edgesFrom H S a - ((c₁ a + c₂ a : Nat) : Int) +
          ((p₁ a + p₂ a : Nat) : Int) := by push_cast; omega
    rw [← e]; exact this
  · obtain ⟨o₁, ha₁⟩ := hsome a o ha
    obtain ⟨hdc, hlog, h0, hp2⟩ := f2 a o₁ ha₁ ha₂
    obtain ⟨-, -, k1⟩ := s1 a o o₁ ha ha₁
    obtain ⟨m, hm, he⟩ := k1.logical hlog
    have hp1 := hp a o ha ha₂
    rw [hE₁] at he
    refine ⟨hdc.of_reshape hR hN, ?_, h0, by simp only [hp1, hp2]⟩
    rw [hm]; congr 1; dsimp only; omega
  · cases ha₁ : H₁ a with
    | none =>
      obtain ⟨hk, hc2⟩ := n2 a o₂ ha₁ ha₂
      obtain ⟨hc1, hp1⟩ := hdead a ha₁
      exact ⟨by rw [hk]; simp only [hp1, Nat.zero_add], by simp only [hc1, hc2]⟩
    | some o₁ =>
      obtain ⟨hk1, hc1⟩ := n1 a o₁ ha ha₁
      obtain ⟨-, -, k2⟩ := s2 a o₁ o₂ ha₁ ha₂
      obtain ⟨n, hn⟩ := hfresh a o₂ ha ha₂
      have haN : a ∈ N := by
        refine Classical.byContradiction fun hn' => ?_
        have hk := hR.keep a (by simp) hn'
        rw [ha, ha₁] at hk; cases hk
      have hc2 : c₂ a = 0 := by
        refine Classical.byContradiction fun h' => hN a haN (.root (by omega))
      rw [hk1, hn, hE₁] at k2
      simp only [CountStep] at k2
      refine ⟨?_, by simp only [hc1, hc2]⟩
      rw [hn]; congr 1; dsimp only; omega

/-! ## Increments of a fresh object's references -/

/-- The heap after `IncEach`, at an object. -/
theorem incHeap_some {H : LeanHeap} {ws : List Nat} {c : Nat} {o' : Obj}
    (h : ((H c).map fun o => (({ o.1 with rc := incIter o.1.rc (ws.count c) } : ObjHdr), o.2)) =
      some o') :
    ∃ hd b, H c = some (hd, b) ∧ o' = ({ hd with rc := incIter hd.rc (ws.count c) }, b) := by
  cases hc : H c with
  | none => rw [hc] at h; cases h
  | some o => obtain ⟨hd, b⟩ := o; rw [hc] at h; cases h; exact ⟨hd, b, rfl, rfl⟩

/-- `lean_inc` of each of a list of references keeps the view consistent. -/
theorem AllocView.WF.incEach {ws : List Nat} {V V' : AllocView} {rd rd' : ByteReader}
    (hV : V.WF A rd) (h : IncEach ws V rd V' rd') : V'.WF A rd' := by
  obtain ⟨rfl, hw, hrc⟩ := h
  obtain ⟨hE, hnd, hb, hbnd, hblive, hW⟩ := hV
  -- another object is apart from the bytes the increments write
  have hother : ∀ c hd b d od x, V.heap c = some (hd, b) → V.heap d = some od → d ≠ c →
      c ≤ x → x < c + Obj.extent (hd, b) → x < d ∨ d + 4 ≤ x := by
    intro c hd b d od x h0 hod hdc h1 h2
    have := Obj.extent_ge (hE.objAt hod).2.1
    rcases hE.2.2 c d _ od h0 hod (Ne.symm hdc) with h3 | h3 <;> omega
  refine ⟨⟨fun c o' h => ?_, fun c o' h x hx => ?_, fun c d oc od hc hd' hne => ?_⟩, hnd,
    fun p hp => ?_, hbnd, fun b hbm => (hblive b hbm).of_sub (fun o h => ?_) (fun c o' h => ?_)
      (fun _ h => h), hW.of_eq_above fun x hx => hw x fun c o hc _ => .inr (by
        have := (hE.objAt hc).1.2.2; have := Obj.extent_ge (hE.objAt hc).2.1; omega)⟩
  · obtain ⟨hd, b, h0, rfl⟩ := incHeap_some h
    have hoa := hE.objAt h0
    by_cases hch : incIter hd.rc (ws.count c) = hd.rc
    · rw [hch]
      have e : ({ hd with rc := hd.rc } : ObjHdr) = hd := rfl
      rw [e]
      refine hoa.frame fun x h1 h2 => hw x fun d od hod hne => ?_
      by_cases hdc : d = c
      · subst hdc; rw [h0] at hod; cases hod; exact absurd hch hne
      · exact hother c hd b d od x h0 hod hdc h1 h2
    · refine hoa.withRc (incIter_countStep (Obj.rcRange hoa.2.1) _).2 (hrc c _ h0 hch)
        fun x h1 h2 => hw x fun d od hod hne => ?_
      by_cases hdc : d = c
      · subst hdc; omega
      · exact hother c hd b d od x h0 hod hdc (by omega) h2
  · obtain ⟨hd, b, h0, rfl⟩ := incHeap_some h
    have := hE.2.1 c _ h0 x hx
    simpa [LeanHeap.Live] using this
  · obtain ⟨hdc, bc, hc₀, rfl⟩ := incHeap_some hc
    obtain ⟨hdd, bd, hd₀, rfl⟩ := incHeap_some hd'
    simpa only [Obj.extent_setRc] using hE.2.2 c d _ _ hc₀ hd₀ hne
  · obtain ⟨h0, hok, hpH, hpP⟩ := hb p hp
    refine ⟨h0, hok, fun c oc hc => ?_, hpP⟩
    obtain ⟨hd, b, h₀, rfl⟩ := incHeap_some hc
    rw [Obj.extent_setRc]; exact hpH c _ h₀
  · exact ⟨({ o.1 with rc := incIter o.1.rc (ws.count b.1) }, o.2), by simp [h],
      Obj.extent_setRc _ _ _⟩
  · obtain ⟨hd, b, h₀, rfl⟩ := incHeap_some h
    exact ⟨_, h₀, Obj.extent_setRc _ _ _⟩

/-- A fresh object `o` at `r`, at count 1 and with references to
objects of the heap, then a `lean_inc` of each of its references: the
step is balanced, producing the reference to `o`, which it creates and
leaves unchanged; every other object keeps its shape, and its count when
`o` does not refer to it. -/
theorem IncEach.fresh {V V₂ : AllocView} {rd rd₁ rd₂ : ByteReader} {ext : Nat → Nat} {r : Nat}
    {o : Obj} (hE : Encodes A V.heap rd) (hS : RCSoundMT V.heap ext) (hr : V.heap r = none)
    (hrefs : ∀ x ∈ o.2.refs, V.heap.Live x) (hrc : o.1.rc = 1)
    (h : IncEach o.2.refs (V.addObj r o) rd₁ V₂ rd₂) :
    RCBalanced V.heap V₂.heap (fun _ => 0) (single r) ∧ Reshape V.heap V₂.heap [] [r] ∧
      V₂.heap r = some o ∧
      ∀ c, V₂.heap c = ((V.heap.set r o) c).map fun o' =>
        (({ o'.1 with rc := incIter o'.1.rc (o.2.refs.count c) } : ObjHdr), o'.2) := by
  have hH : ∀ c, V₂.heap c = ((V.heap.set r o) c).map fun o' =>
      (({ o'.1 with rc := incIter o'.1.rc (o.2.refs.count c) } : ObjHdr), o'.2) := fun c => by
    rw [h.1]; rfl
  have hcount : o.2.refs.count r = 0 := List.count_eq_zero.mpr fun hm => by
    have := hrefs r hm; simp [LeanHeap.Live, hr] at this
  have hr₂ : V₂.heap r = some o := by
    rw [hH]; simp only [LeanHeap.set, ite_true, Option.map_some, hcount, incIter]
  have hEr : ∀ x, edgesFrom V₂.heap [r] x = o.2.refs.count x := fun x => by
    simp [edgesFrom, hr₂]
  have hR : Reshape V.heap V₂.heap [] [r] := ⟨List.nodup_nil, by simp, by simp, by simp,
    by simp [hr], by simp [hr₂], fun c _ hc => by
      simp only [List.mem_singleton] at hc
      rw [hH]; simp only [LeanHeap.set, hc, ite_false]
      cases V.heap c <;> rfl⟩
  refine ⟨rcBalanced_of_reshape hS hE.2.1 hR (fun c o₀ o' h0 h' => ?_) (by simp)
    (fun c hc => ?_), hR, hr₂, hH⟩
  · have hcr : c ≠ r := fun e => by subst e; rw [hr] at h0; cases h0
    rw [hH] at h'
    simp only [LeanHeap.set, hcr, ite_false, h0, Option.map_some, Option.some.injEq] at h'
    subst h'
    rw [hEr, edgesFrom_nil, single_ne hcr]
    simpa using (incIter_countStep (Obj.rcRange (hE.objAt h0).2.1) (o.2.refs.count c)).1
  · simp only [List.mem_singleton] at hc; subst hc
    refine ⟨o, hr₂, ?_, rfl⟩
    rw [hEr, hcount, single_self, hrc]; decide

/-! ## Drops that keep an unreferenced object -/

/-- A drop keeps every object nothing refers to, other than the dropped
one. -/
theorem DecRef.keeps {V V' : AllocView} {rd rd' : ByteReader} {a r : Nat}
    (h : DecRef a V rd (.ok (V', rd'))) (hra : r ≠ a) (hno : NoRefsTo V.heap r) :
    V'.heap r = V.heap r := by
  obtain ⟨oa, hoa, h⟩ := h
  split at h
  · split at h
    · obtain ⟨rfl, rfl⟩ := h; rfl
    · obtain ⟨-, -, rfl, -, -⟩ := h
      simp [LeanHeap.setRc, hra]
  · obtain ⟨F, H', hD, rfl, -⟩ := h
    cases h₀ : V.heap r with
    | none => exact hD.absent r h₀
    | some o =>
      have hrF : r ∉ F := fun hm => by
        obtain ⟨o₀, n, -, hn, hle⟩ := hD.count_le hm
        rw [hno.edges, single_ne hra] at hle
        rcases rcKind_logical_iff.mp hn with h | h <;> omega
      obtain ⟨rc', hdec, h'⟩ := hD.survivors r o h₀ hrF
      rw [hno.edges] at hdec; cases hdec
      simpa using h'

/-- A deletion whose root's references all survive in one object `r`
frees only the root: every other freed object would be referred to,
through a chain of freed objects, by one of the root's references. -/
theorem Deletion.subset_root {H H' : LeanHeap} {a : Nat} {F : List Nat} {rd : ByteReader}
    {ext : Nat → Nat} (hE : Encodes A H rd) (hS : RCSoundMT H ext) (hext : 1 ≤ ext a)
    (hD : Deletion H a F H') {r : Nat} {o oa : Obj} (hr : H' r = some o) (ha : H a = some oa)
    (hsub : ∀ x ∈ oa.2.refs, x ∈ o.2.refs) : ∀ x ∈ F, x = a := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  clear hx
  induction i using Nat.strongRecOn with
  | _ i ih =>
    by_cases hia : F[i] = a
    · exact hia
    · obtain ⟨o', -, hd⟩ := hD.order i hi
      obtain ⟨n, hn, hle⟩ := decN_eq_none_iff.mp hd
      have hpos : 0 < n := by rcases rcKind_logical_iff.mp hn with h | h <;> omega
      simp only [hia, ite_false, Nat.add_zero] at hle
      obtain ⟨b, hb, ob, hob, href⟩ :=
        edgesFrom_pos (show 0 < edgesFrom H (F.take i) F[i] by omega)
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
      simp only [List.length_take] at hj
      have hja := ih j (by omega) (by omega)
      rw [List.getElem_take] at hob
      rw [hja, ha] at hob; cases hob
      exact absurd (List.getElem_mem hi) (hD.no_dangling hE hS hext hr (hsub _ href))

theorem setRc_sameShape (H : LeanHeap) (a : Nat) (r : Int) (c : Nat) :
    SameShape H (H.setRc a r) c := by
  unfold SameShape; simp only [LeanHeap.setRc]; split
  · subst c; cases H a <;> rfl
  · rfl

/-- A drop whose root's references all survive in one object `r` keeps
the shape of every other object, and either keeps the root's or frees
it, leaving nothing that refers to it. -/
theorem DecRef.shape {V V' : AllocView} {rd rd' : ByteReader} {ext : Nat → Nat} {a r : Nat}
    {o oa : Obj} (hV : V.WF A rd) (hS : RCSoundMT V.heap ext) (hext : 1 ≤ ext a)
    (h : DecRef a V rd (.ok (V', rd'))) (hr : V'.heap r = some o) (ha : V.heap a = some oa)
    (hsub : ∀ x ∈ oa.2.refs, x ∈ o.2.refs) :
    (∀ c, c ≠ a → SameShape V.heap V'.heap c) ∧
      (SameShape V.heap V'.heap a ∨ (V'.heap a = none ∧ NoRefsTo V'.heap a)) := by
  obtain ⟨oa', hoa, h⟩ := h
  split at h
  · split at h
    · obtain ⟨rfl, rfl⟩ := h; exact ⟨fun _ _ => rfl, .inl rfl⟩
    · obtain ⟨-, -, rfl, -, -⟩ := h
      exact ⟨fun c _ => setRc_sameShape _ _ _ c, .inl (setRc_sameShape _ _ _ a)⟩
  · obtain ⟨F, H', hD, rfl, -⟩ := h
    have hFa := hD.subset_root hV.1 hS hext hr ha hsub
    have hsurv : ∀ c, c ∉ F → SameShape V.heap H' c := fun c hc => by
      unfold SameShape
      cases h0 : V.heap c with
      | none => rw [hD.absent c h0]
      | some o₀ => obtain ⟨rc', -, h'⟩ := hD.survivors c o₀ h0 hc; rw [h']; rfl
    exact ⟨fun c hca => hsurv c fun hm => hca (hFa c hm),
      .inr ⟨hD.freed a hD.root_mem, fun c oc hc hm => hD.no_dangling hV.1 hS hext hc hm hD.root_mem⟩⟩

/-! ## `lean_copy_expand_array_nonlinear` -/

/-- `lean_copy_expand_array_nonlinear(a, expand)`, from a consistent view
under `RCSoundMT` with the caller holding the reference to `a`, and, for
an exclusive `a`, its allocator block recorded with its extent (the
block `lean_dealloc` frees): the view stays consistent, the call
consumes `a`'s reference and produces the copy's, the copy holds `a`'s
elements at count 1 with the chosen capacity, in an allocator block of
its extent, and nothing outside `a`'s reach and the fresh storage (which
held no object) changes. Every surviving object keeps its block record,
and every object other than the copy keeps its
shape (so the objects the elements reach do), except `a` itself when it
is freed, which nothing referred to. -/
theorem CopyExpandArray.facts {E : RuntimeEnv A} {V V' : AllocView} {rd rd' : ByteReader}
    {ext : Nat → Nat} {a r : Nat} {expand : Bool} (hV : V.WF A rd) (hS : RCSoundMT V.heap ext)
    (hext : 1 ≤ ext a) (hblk : ∀ o, V.heap a = some o → o.1.rc = 1 → (a, o.extent) ∈ V.blocks)
    (h : CopyExpandArray E a expand V rd (.ok (r, V', rd'))) :
    ∃ hdr cap elems, V.heap a = some (hdr, .array cap elems) ∧ V'.WF A rd' ∧
      RCBalanced V.heap V'.heap (single a) (single r) ∧
      V'.heap r = some (copyArrayObj hdr (expandCap cap expand) elems) ∧
      FrameOK V.heap V'.heap (fun c => Reachable V.heap (· = a) c ∨ V.heap c = none) ∧
      V.heap r = none ∧
      (r, (copyArrayObj hdr (expandCap cap expand) elems).extent) ∈ V'.blocks ∧
      (∀ b ∈ V.blocks, V'.heap b.1 ≠ none → b ∈ V'.blocks) ∧
      ∀ c, c ≠ r → SameShape V.heap V'.heap c ∨
        (c = a ∧ V'.heap c = none ∧ NoRefsTo V.heap a) := by
  obtain ⟨hdr, cap, elems, ha, hf, rd₁, hw, ho, hrest⟩ := h
  generalize hodef : copyArrayObj hdr (expandCap cap expand) elems = o at hf hw ho hrest
  have hrefs : o.2.refs = (ObjBody.array cap elems).refs := by subst hodef; rfl
  have hrc : o.1.rc = 1 := by subst hodef; rfl
  have hcl := hV.1.2.1
  have hlive : ∀ x ∈ o.2.refs, V.heap.Live x := fun x hx => hcl a _ ha x (by rw [← hrefs]; exact hx)
  obtain ⟨hV₁, hrnone⟩ := hV.addObj hf hw ho hlive
  have har : a ≠ r := fun e => by subst e; rw [ha] at hrnone; cases hrnone
  have hnr : r ∉ o.2.refs := fun hm => by have := hlive r hm; simp [LeanHeap.Live, hrnone] at this
  refine ⟨hdr, cap, elems, ha, ?_⟩
  split at hrest
  · -- exclusive: the elements move to the copy, and `a`'s block is freed
    next h1 =>
    obtain ⟨rfl, hw'⟩ := hrest
    have ⟨S, hSup, hb⟩ := hS
    have ha0 : edgesFrom V.heap S a = 0 := by
      have := hb a _ 1 ha (by show (rcKind hdr.rc).logical = some 1; rw [h1]; decide)
      omega
    have hnoA : NoRefsTo V.heap a := fun c oc hc hm => by
      have := edgesFrom_pos_of_mem (hSup.2 c (by simp [hc])) hc hm; omega
    have hnaA : a ∉ o.2.refs := fun hm => hnoA a _ ha (by rw [← hrefs]; exact hm)
    have hno₁ : ∀ c oc, (V.addObj r o).heap c = some oc → a ∉ oc.2.refs := fun c oc hc hm => by
      simp only [AllocView.addObj, LeanHeap.set] at hc; split at hc
      · cases hc; exact hnaA hm
      · exact hnoA c oc hc hm
    have hblk' : (a, Obj.extent (hdr, .array cap elems)) ∈ (V.addObj r o).blocks :=
      List.mem_cons_of_mem _ (hblk _ ha h1)
    have hH' : ∀ c, ((V.addObj r o).freeObj a).heap c =
        if c = a then none else if c = r then some o else V.heap c := fun _ => rfl
    have e1 : ∀ c, edgesFrom ((V.addObj r o).freeObj a).heap [r] c = o.2.refs.count c := fun c => by
      simp [edgesFrom, hH', Ne.symm har]
    have e2 : ∀ c, edgesFrom V.heap [a] c = o.2.refs.count c := fun c => by
      simp [edgesFrom, ha, hrefs]
    refine ⟨hV₁.freeObj hblk' hno₁ hw', ?_, by simp [hH', Ne.symm har, hodef], fun c hc => .inl ?_,
      hrnone, by simp [AllocView.freeObj, AllocView.addObj, Ne.symm har, hodef],
      fun b hb hl => ?_, fun c hcr => ?_⟩
    · refine rcBalanced_of_reshape (F := [a]) (N := [r]) hS hcl
        ⟨by simp, by simp, by simp [ha], by simp [hH'], by simp [hrnone],
          by simp [hH', Ne.symm har], fun c hcF hcN => ?_⟩ (fun c o₀ o' h h' => ?_)
        (fun c hc => ?_) (fun c hc => ?_)
      · simp only [List.mem_singleton] at hcF hcN
        simp [hH', hcF, hcN]
      · have hca : c ≠ a := fun e => by subst e; simp [hH'] at h'
        have hcr : c ≠ r := fun e => by subst e; rw [hrnone] at h; cases h
        rw [hH'] at h'
        simp only [hca, hcr, ite_false] at h'
        rw [h] at h'; cases h'
        rw [e1, e2, single_ne hca, single_ne hcr]
        simpa using countStep_refl (rcKind o₀.1.rc)
      · simp only [List.mem_singleton] at hc; subst hc
        refine ⟨_, 1, ha, by show (rcKind hdr.rc).logical = some 1; rw [h1]; decide,
          by rw [single_self]; omega, by rw [single_self]; exact hext, .root (by simp), ?_,
          single_ne har⟩
        rw [e1]; exact List.count_eq_zero.mpr hnaA
      · simp only [List.mem_singleton] at hc; subst hc
        refine ⟨o, by simp [hH', Ne.symm har], ?_, single_ne (Ne.symm har)⟩
        rw [e1, List.count_eq_zero.mpr hnr, single_self, hrc]; decide
    · have hca : c ≠ a := fun e => hc (.inl (.root e))
      have hcr : c ≠ r := fun e => hc (.inr (e ▸ hrnone))
      simp [hH', hca, hcr]
    · have hba : b.1 ≠ a := fun e => hl (by rw [hH', e]; simp)
      simp [AllocView.freeObj, AllocView.addObj, hb, hba]
    · by_cases hca : c = a
      · exact .inr ⟨hca, by simp [hH', hca], hnoA⟩
      · refine .inl ?_
        unfold SameShape; rw [hH']; simp only [hca, hcr, ite_false]
  · -- shared: each element gets a `lean_inc`, then `a` is dropped
    next h1 =>
    obtain ⟨V₂, rd₂, hinc, hd⟩ := hrest
    rw [← hrefs] at hinc
    obtain ⟨hB₁, hR₁, hr₂, hH₂⟩ := IncEach.fresh hV.1 hS hrnone hlive hrc hinc
    have hV₂ := hV₁.incEach hinc
    have hS₂ := hS.of_rcBalanced hB₁ fun _ => Nat.zero_le _
    have hext₂ : 1 ≤ (fun x => (if V.heap x = none then 0 else ext x - 0) + single r x) a := by
      simp only [ha, reduceCtorEq, ite_false, single_ne har]; omega
    have hno₂ : NoRefsTo V₂.heap r := fun c oc hc hm => by
      rw [hH₂] at hc
      simp only [LeanHeap.set] at hc
      split at hc
      · simp only [Option.map_some, Option.some.injEq] at hc; subst hc; exact hnr hm
      · cases h0 : V.heap c with
        | none => simp [h0] at hc
        | some o₀ =>
          simp only [h0, Option.map_some, Option.some.injEq] at hc; subst hc
          have := hcl c o₀ h0 r hm; simp [LeanHeap.Live, hrnone] at this
    obtain ⟨hB₂, hF₂⟩ := DecRef.rcBalanced hV₂ hS₂ hext₂ hd
    have hr' : V'.heap r = some o := (DecRef.keeps hd (Ne.symm har) hno₂).trans hr₂
    have ha₂ : V₂.heap a =
        some ({ hdr with rc := incIter hdr.rc (o.2.refs.count a) }, .array cap elems) := by
      rw [hH₂]; simp [LeanHeap.set, har, ha]
    obtain ⟨hsh, hsha⟩ := DecRef.shape hV₂ hS₂ hext₂ hd hr' ha₂
      (fun x hx => by rw [hrefs]; exact hx)
    have hs₁ : ∀ c, c ≠ r → SameShape V.heap V₂.heap c := fun c hcr => by
      unfold SameShape; rw [hH₂]; simp only [LeanHeap.set, hcr, ite_false]
      cases V.heap c <;> rfl
    have hblk₂ : (r, o.extent) ∈ V₂.blocks := by rw [hinc.1]; simp [AllocView.addObj]
    refine ⟨hV₂.drop hS₂ hext₂ hd, ?_, by rw [hr', hodef], fun c hc => ?_, hrnone,
      hodef ▸ hd.blocks_of_live hblk₂ (by simp [hr']),
      fun b hb hl => hd.blocks_of_live (by rw [hinc.1]; simp [AllocView.addObj, hb]) hl,
      fun c hcr => ?_⟩
    · have := hB₁.trans_new hR₁ hB₂ (fun x hx hdc => ?_)
        (fun x o h _ => single_ne fun e => by subst e; rw [hrnone] at h; cases h)
        (fun x hx => ⟨rfl, single_ne fun e => by subst e; rw [hr₂] at hx; cases hx⟩)
        (fun x o₂ hx h' => ?_)
      · simpa using this
      · simp only [List.mem_singleton] at hx; subst hx
        rcases hdc.root_or_ref with h | ⟨b, ob, hb, hm⟩
        · simp [single_ne (Ne.symm har)] at h
        · exact hno₂ b ob hb hm
      · obtain ⟨o₀, h₀, -⟩ := DecRef.sub hd x o₂ h'
        have hxr : x = r := Classical.byContradiction fun hne => by
          rw [hH₂] at h₀; simp [LeanHeap.set, hne, hx] at h₀
        subst hxr; rw [hr'] at h'; cases h'
        exact ⟨1, by rw [hrc]; decide⟩
    · have hcr : c ≠ r := fun e => hc (.inr (e ▸ hrnone))
      have hcnt : o.2.refs.count c = 0 := List.count_eq_zero.mpr fun hm =>
        hc (.inl (.edge (.root rfl) ha (by rw [← hrefs]; exact hm)))
      have h₂c : V₂.heap c = V.heap c := by
        rw [hH₂]; simp only [LeanHeap.set, hcr, ite_false, hcnt, incIter]
        cases V.heap c <;> rfl
      have hback : ∀ x, Reachable V₂.heap (· = a) x → Reachable V.heap (· = a) x ∧ x ≠ r := by
        intro x hR
        induction hR with
        | root h => exact ⟨.root h, by subst h; exact har⟩
        | @edge x y ob _ hb hm ih =>
          obtain ⟨ih1, ih2⟩ := ih
          rw [hH₂] at hb
          simp only [LeanHeap.set, ih2, ite_false] at hb
          cases h0 : V.heap x with
          | none => simp [h0] at hb
          | some o₀ =>
            simp only [h0, Option.map_some, Option.some.injEq] at hb; subst hb
            refine ⟨.edge ih1 h0 hm, fun e => ?_⟩
            subst e
            have := hcl x o₀ h0 _ hm; simp [LeanHeap.Live, hrnone] at this
      rcases hF₂ c fun hR => hc (.inl (hback c hR).1) with e | e
      · exact .inl (e.trans h₂c)
      · exact .inr e
    · by_cases hca : c = a
      · rw [hca]
        rcases hsha with hs | ⟨hn, hno⟩
        · exact .inl (Eq.trans (hs₁ a har) hs)
        · refine .inr ⟨rfl, hn, fun b ob hb hm => ?_⟩
          by_cases hba : b = a
          · rw [hba, ha] at hb; cases hb
            exact hno r o hr' (by rw [hrefs]; exact hm)
          · have hbr : b ≠ r := fun e => by rw [e, hrnone] at hb; cases hb
            obtain ⟨hdb, bb⟩ := ob
            obtain ⟨hd', hb', -, -⟩ := SameShape.some (Eq.trans (hs₁ b hbr) (hsh b hba)) hb
            exact hno b _ hb' hm
      · exact .inl (Eq.trans (hs₁ c hcr) (hsh c hca))

/-- `CopyExpandArray.facts` in the contract's domain, which supplies the
caller's reference and an exclusive argument's block. -/
theorem CopyExpandArray.facts_of_pre {E : RuntimeEnv A} {V V' : AllocView} {rd rd' : ByteReader}
    {ext own : Nat → Nat} {a r : Nat} {expand : Bool} (hV : V.WF A rd)
    (hpre : CopyExpandArrayPre ext own a expand V)
    (h : CopyExpandArray E a expand V rd (.ok (r, V', rd'))) :
    ∃ hdr cap elems, V.heap a = some (hdr, .array cap elems) ∧ V'.WF A rd' ∧
      RCBalanced V.heap V'.heap (single a) (single r) ∧
      V'.heap r = some (copyArrayObj hdr (expandCap cap expand) elems) ∧
      FrameOK V.heap V'.heap (fun c => Reachable V.heap (· = a) c ∨ V.heap c = none) ∧
      V.heap r = none ∧
      (r, (copyArrayObj hdr (expandCap cap expand) elems).extent) ∈ V'.blocks ∧
      (∀ b ∈ V.blocks, V'.heap b.1 ≠ none → b ∈ V'.blocks) ∧
      ∀ c, c ≠ r → SameShape V.heap V'.heap c ∨
        (c = a ∧ V'.heap c = none ∧ NoRefsTo V.heap a) := by
  obtain ⟨⟨hdr, cap, elems, ha, -⟩, ⟨hS, hle, hown⟩, -, hreach⟩ := hpre
  refine CopyExpandArray.facts hV hS (Nat.le_trans hown (hle a)) (fun o ho h1 => ?_) h
  have hb := (hreach a (DropExhausts.of_rc_one ho h1) o ho).1
  rw [ha] at ho; cases ho
  exact hb

/-! ## The array and string `ensure_exclusive` -/

/-- `lean_ensure_exclusive_array(a)` on an array: the result `r` is an
array with the same elements, at count 1, the view stays consistent, the
call consumes `a`'s reference and produces `r`'s, and when `a` was
exclusive it is `a` itself, with the final view and bytes equal to the
initial ones (pointer reuse; that no block was allocated and freed on
the way needs an allocation trace, PLAN.md, *Proof tools*); otherwise it
is a fresh copy at `a`'s capacity, in an allocator block of its extent,
and every object other than the copy keeps its shape, except a freed
`a`, which nothing referred to. Nothing outside `a`'s reach and the
fresh storage changes. -/
theorem ArrayEnsureExclusive.facts {E : RuntimeEnv A} {V V' : AllocView} {rd rd' : ByteReader}
    {ext : Nat → Nat} {a r : Nat} {hdr : ObjHdr} {cap : Nat} {elems : List Nat} (hV : V.WF A rd)
    (hS : RCSoundMT V.heap ext) (hext : 1 ≤ ext a) (ha : V.heap a = some (hdr, .array cap elems))
    (h : ArrayEnsureExclusive E a V rd (.ok (r, V', rd'))) :
    V'.WF A rd' ∧ RCBalanced V.heap V'.heap (single a) (single r) ∧
      (∃ hdr' cap', V'.heap r = some (hdr', .array cap' elems) ∧ hdr'.rc = 1 ∧
        hdr'.tag = hdr.tag) ∧
      (hdr.rc = 1 → r = a ∧ V' = V ∧ rd' = rd) ∧
      (hdr.rc ≠ 1 → V.heap r = none ∧ V'.heap r = some (copyArrayObj hdr cap elems) ∧
        (r, (copyArrayObj hdr cap elems).extent) ∈ V'.blocks ∧
        ∀ c, c ≠ r → SameShape V.heap V'.heap c ∨
          (c = a ∧ V'.heap c = none ∧ NoRefsTo V.heap a)) ∧
      (FrameOK V.heap V'.heap fun c => Reachable V.heap (· = a) c ∨ V.heap c = none) ∧
      ∀ b ∈ V.blocks, V'.heap b.1 ≠ none → b ∈ V'.blocks := by
  obtain ⟨o, ho, h⟩ := h
  rw [ha] at ho; cases ho
  split at h
  · next h1 =>
    cases h
    exact ⟨hV, rcBalanced_return hS hV.1.2.1, ⟨hdr, cap, ha, h1, rfl⟩,
      fun _ => ⟨rfl, rfl, rfl⟩, fun e => absurd h1 e, frameOK_refl _ _, fun _ hb _ => hb⟩
  · next h1 =>
    obtain ⟨hdr₀, cap₀, elems₀, ha₀, hW, hB, hr, hF, hfresh, hbl, hkeep, hsh⟩ :=
      CopyExpandArray.facts hV hS hext (fun o ho h1' => by
        rw [ha] at ho; cases ho; exact absurd h1' h1) h
    rw [ha] at ha₀; cases ha₀
    have htag : hdr.tag = Layout.tagArray := by
      have := (hV.1.objAt ha).2.1; simp only [Obj.WF] at this; exact this.2.2.2.2.2.2.1
    exact ⟨hW, hB, ⟨_, _, hr, rfl, htag.symm⟩, fun e => absurd e h1,
      fun _ => ⟨hfresh, hr, hbl, hsh⟩, hF, hkeep⟩

/-- `lean_string_ensure_exclusive(s)` on a string, as
`ArrayEnsureExclusive.facts`: the result has `s`'s bytes and length, and
a fresh copy is in an allocator block of its extent. -/
theorem StringEnsureExclusive.facts {E : RuntimeEnv A} {V V' : AllocView} {rd rd' : ByteReader}
    {ext : Nat → Nat} {s r : Nat} {hdr : ObjHdr} {cap len : Nat} {data : List UInt8}
    (hV : V.WF A rd) (hS : RCSoundMT V.heap ext) (hext : 1 ≤ ext s)
    (hs : V.heap s = some (hdr, .string cap len data))
    (h : StringEnsureExclusive E s V rd (.ok (r, V', rd'))) :
    V'.WF A rd' ∧ RCBalanced V.heap V'.heap (single s) (single r) ∧
      (∃ hdr' cap', V'.heap r = some (hdr', .string cap' len data) ∧ hdr'.rc = 1 ∧
        hdr'.tag = hdr.tag) ∧
      (hdr.rc = 1 → r = s ∧ V' = V ∧ rd' = rd) ∧
      (hdr.rc ≠ 1 → V.heap r = none ∧ V'.heap r = some (copyStringObj hdr cap len data) ∧
        (r, (copyStringObj hdr cap len data).extent) ∈ V'.blocks) ∧
      (FrameOK V.heap V'.heap fun c => Reachable V.heap (· = s) c ∨ V.heap c = none) ∧
      ∀ b ∈ V.blocks, V'.heap b.1 ≠ none → b ∈ V'.blocks := by
  obtain ⟨o, ho, h⟩ := h
  rw [hs] at ho; cases ho
  split at h
  · next h1 =>
    cases h
    exact ⟨hV, rcBalanced_return hS hV.1.2.1, ⟨hdr, cap, hs, h1, rfl⟩,
      fun _ => ⟨rfl, rfl, rfl⟩, fun e => absurd h1 e, frameOK_refl _ _, fun _ hb _ => hb⟩
  · next h1 =>
    obtain ⟨hdr₀, cap₀, len₀, data₀, hs₀, hW, hB, hr, hF, hfresh, hbl, hkeep⟩ :=
      CopyString.facts hV hS hext h
    rw [hs] at hs₀; cases hs₀
    have htag : hdr.tag = Layout.tagString := by
      have := (hV.1.objAt hs).2.1; simp only [Obj.WF] at this; exact this.2.2.2.2.2.2.1
    exact ⟨hW, hB, ⟨_, _, hr, rfl, htag.symm⟩, fun e => absurd e h1, fun _ => ⟨hfresh, hr, hbl⟩,
      hF, hkeep⟩

/-! ## Array representations through a copy -/

/-- An array representation moves to a copy with the same elements when
every object other than the copy keeps its shape, except possibly the
original array freed with nothing referring to it: the elements'
footprints avoid both. -/
theorem IsArray.of_copy {α : Type} [LeanRepr α] [LeanRepr.Local α] {V V' : AllocView}
    {rd rd' : ByteReader} {a r cap cap' : Nat} {hdr hdr' : ObjHdr} {elems : List Nat}
    {xs : Array α} (hV : V.WF A rd) (hW : V'.WF A rd') (ha : V.heap a = some (hdr, .array cap elems))
    (hrn : V.heap r = none) (hr : V'.heap r = some (hdr', .array cap' elems))
    (htag : hdr'.tag = Layout.tagArray)
    (hsh : ∀ c, c ≠ r → SameShape V.heap V'.heap c ∨
      (c = a ∧ V'.heap c = none ∧ NoRefsTo V.heap a))
    (hx : IsArray V.heap a xs) : IsArray V'.heap r xs := by
  obtain ⟨-, hd, cap₀, ws, ho, -, hlen, hel⟩ := hx
  rw [ha] at ho; cases ho
  have hptr : IsObjPtr r := by
    obtain ⟨⟨h0, h8, hlt⟩, hwf, -⟩ := hW.1.objAt hr
    have := Obj.extent_ge hwf
    exact ⟨h0, h8, by have _htl := A.top_le; (try simp only [addrSpace] at hlt); omega⟩
  refine ⟨hptr, hdr', cap', elems, hr, htag, hlen, fun i hi hxi => ?_⟩
  refine LeanRepr.Local.frame (fun c hc => ?_) (hel i hi hxi)
  -- every object of an element's footprint is referred to by an object
  have href : ∃ b ob, V.heap b = some ob ∧ c ∈ ob.2.refs := by
    cases hc with
    | root h =>
      obtain ⟨rfl, hns⟩ := h
      exact ⟨a, _, ha, array_refs_of_field (List.getElem_mem hi) hns⟩
    | edge _ hb hm => exact ⟨_, _, hb, hm⟩
  obtain ⟨b, ob, hb, hm⟩ := href
  have hcr : c ≠ r := fun e => by
    have := hV.1.2.1 b ob hb c hm; rw [e] at this; simp [LeanHeap.Live, hrn] at this
  rcases hsh c hcr with hs | ⟨rfl, -, hno⟩
  · exact hs
  · exact absurd hm (hno b ob hb)

/-- `lean_copy_expand_array_nonlinear` in its domain carries an array
representation with local elements to the copy. -/
theorem CopyExpandArray.isArray {α : Type} [LeanRepr α] [LeanRepr.Local α] {E : RuntimeEnv A}
    {V V' : AllocView} {rd rd' : ByteReader} {ext own : Nat → Nat} {a r : Nat} {expand : Bool}
    {xs : Array α} (hV : V.WF A rd) (hpre : CopyExpandArrayPre ext own a expand V)
    (h : CopyExpandArray E a expand V rd (.ok (r, V', rd'))) (hx : IsArray V.heap a xs) :
    IsArray V'.heap r xs := by
  obtain ⟨hdr, cap, elems, ha, hW, -, hr, -, hrn, -, -, hsh⟩ := CopyExpandArray.facts_of_pre hV hpre h
  exact hx.of_copy hV hW ha hrn hr rfl hsh

/-- `lean_ensure_exclusive_array` carries an array representation with
local elements to its result. -/
theorem ArrayEnsureExclusive.isArray {α : Type} [LeanRepr α] [LeanRepr.Local α] {E : RuntimeEnv A}
    {V V' : AllocView} {rd rd' : ByteReader} {ext : Nat → Nat} {a r : Nat} {xs : Array α}
    (hV : V.WF A rd) (hS : RCSoundMT V.heap ext) (hext : 1 ≤ ext a)
    (h : ArrayEnsureExclusive E a V rd (.ok (r, V', rd'))) (hx : IsArray V.heap a xs) :
    IsArray V'.heap r xs := by
  obtain ⟨-, hdr, cap, elems, ha, -⟩ := id hx
  obtain ⟨hW, -, -, hsame, hcopy, -⟩ := ArrayEnsureExclusive.facts hV hS hext ha h
  by_cases h1 : hdr.rc = 1
  · obtain ⟨rfl, rfl, -⟩ := hsame h1; exact hx
  · obtain ⟨hrn, hr, -, hsh⟩ := hcopy h1
    exact hx.of_copy hV hW ha hrn hr rfl hsh

/-! ## The copy's result in the next copy's domain -/

/-- Objects of the same tag, `m_other` and body have the same extent. -/
theorem Obj.extent_of_other {hd hd' : ObjHdr} (b : ObjBody) (h : hd'.other = hd.other) :
    Obj.extent (hd', b) = Obj.extent (hd, b) := by
  cases b <;> simp [Obj.extent, ObjHdr.elemSize, h]

/-- Allocator backing carries over to an object of the same body and
extent whose block records survive. -/
theorem AllocBacked.transfer {V V' : AllocView} {c : Nat} {o o' : Obj} (h : AllocBacked V c o)
    (hb : o'.2 = o.2) (he : o'.extent = o.extent)
    (hkeep : ∀ n, (c, n) ∈ V.blocks → (c, n) ∈ V'.blocks) : AllocBacked V' c o' := by
  obtain ⟨hd, b⟩ := o; obtain ⟨hd', b'⟩ := o'
  simp only at hb; subst hb
  unfold AllocBacked at h ⊢
  cases b' with
  | sealed k _ _ =>
    cases k <;> first
      | (obtain ⟨n, hn⟩ := h; exact ⟨n, hkeep n hn⟩)
      | (rw [he]; exact hkeep _ h)
  | _ => first
      | (obtain ⟨n, hn⟩ := h; exact ⟨n, hkeep n hn⟩)
      | (rw [he]; exact hkeep _ h)

/-! ## What the copy's drop can free -/

/-- Taking a member out of a list takes its references out of the
count. -/
theorem edgesFrom_erase_ite (H : LeanHeap) (L : List Nat) (b c : Nat) :
    edgesFrom H L c = (if b ∈ L then ((H b).map fun o => o.2.refs.count c).getD 0 else 0) +
      edgesFrom H (L.erase b) c := by
  by_cases hb : b ∈ L
  · simp only [hb, ite_true]; rw [edgesFrom_perm (List.perm_cons_erase hb), edgesFrom_cons]
  · simp only [hb, ite_false]; rw [List.erase_of_not_mem hb, Nat.zero_add]

/-- Objects of the same shape hold the same references. -/
theorem SameShape.refs {H H' : LeanHeap} {b : Nat} (h : SameShape H H' b) :
    ((H b).map fun o => o.2.refs) = ((H' b).map fun o => o.2.refs) := by
  unfold SameShape at h
  cases h1 : H b <;> cases h2 : H' b <;> simp_all

/-- What the drop of a copy's result can exhaust, the drop of the
argument could before the copy: across a step balanced by consuming `a`
and producing `r`, a fresh object holding `a`'s references, in which
every other object keeps its shape except `a` when it is freed (and
nothing referred to it). The copy's references stand for `a`'s: a count
the drop of `r` can exhaust after the step moved by the edges the step
added, which are `r`'s, less `a`'s when it is freed. -/
theorem DropExhausts.of_copy {H H' : LeanHeap} {a r : Nat} {oa or : Obj}
    (hB : RCBalanced H H' (single a) (single r)) (ha : H a = some oa) (hrn : H r = none)
    (hr : H' r = some or) (hrefs : or.2.refs = oa.2.refs)
    (hsh : ∀ c, c ≠ r → SameShape H H' c ∨ (c = a ∧ H' c = none ∧ NoRefsTo H a))
    {c : Nat} (h : DropExhausts H' r c) (hcr : c ≠ r) : DropExhausts H a c := by
  have har : a ≠ r := fun e => by rw [e, hrn] at ha; cases ha
  obtain ⟨S, S', hS, hS', hsurv, hfreed, -⟩ := hB
  -- one support for both heaps
  let T := if r ∈ S then S else r :: S
  have hrT : r ∈ T := by by_cases h : r ∈ S <;> simp [T, h]
  have hTn : T.Nodup := by
    by_cases h : r ∈ S
    · simp only [T, h, ite_true]; exact hS.1
    · simp only [T, h, ite_false]; exact List.nodup_cons.mpr ⟨h, hS.1⟩
  have hST : ∀ b, b ∈ S → b ∈ T := fun b hb => by by_cases h : r ∈ S <;> simp [T, h, hb]
  have hTH : Support H T := ⟨hTn, fun b hb => hST b (hS.2 b hb)⟩
  have hTH' : Support H' T := ⟨hTn, fun b hb => by
    by_cases hbr : b = r
    · rw [hbr]; exact hrT
    · rcases hsh b hbr with hs | ⟨rfl, hn, -⟩
      · refine hST b (hS.2 b ?_)
        unfold SameShape at hs
        cases h1 : H b <;> cases h2 : H' b <;> simp_all
      · rw [hn] at hb; cases hb⟩
  have haT : a ∈ T := hST a (hS.2 a (by simp [ha]))
  -- the references of an object other than `a` and `r` are unchanged
  have hsame : ∀ b, b ≠ a → b ≠ r → ((H b).map fun o => o.2.refs) = ((H' b).map fun o => o.2.refs) :=
    fun b hba hbr => by
      rcases hsh b hbr with hs | ⟨e, -⟩
      · exact hs.refs
      · exact absurd e hba
  -- the drop of `a` can exhaust `a`'s count when the step frees it
  have hroot : H' a = none → DropExhausts H a a := fun hn => by
    obtain ⟨-, hlog, -, -⟩ := hfreed a oa ha hn
    rcases hsh a har with hs | ⟨-, -, hno⟩
    · unfold SameShape at hs; rw [ha, hn] at hs; cases hs
    · rw [hno.edges S, single_self] at hlog
      exact .mk [] ha hlog List.nodup_nil (by simp) (by simp [edgesFrom])
  induction h with
  | @mk c o' n' R' ho' hn' hR' hex hle ih =>
    simp only [hcr, ite_false, Nat.add_zero] at hle
    -- `c` was there before, with the count the step moved
    have hsc : SameShape H H' c := by
      rcases hsh c hcr with hs | ⟨rfl, hn, -⟩
      · exact hs
      · rw [hn] at ho'; cases ho'
    obtain ⟨o, ho⟩ : ∃ o, H c = some o := by
      unfold SameShape at hsc
      cases h1 : H c with
      | none => rw [h1, ho'] at hsc; cases hsc
      | some o => exact ⟨o, rfl⟩
    obtain ⟨-, -, hstep⟩ := hsurv c o o' ho ho'
    obtain ⟨n, hn, hnn⟩ := hstep.logical hn'
    rw [edgesFrom_support hS hTH, edgesFrom_support hS' hTH'] at hnn
    -- the counts of the whole heap, before and after
    have hWr : ((H r).map fun o => o.2.refs.count c).getD 0 = 0 := by simp [hrn]
    have hWr' : ((H' r).map fun o => o.2.refs.count c).getD 0 =
        ((H a).map fun o => o.2.refs.count c).getD 0 := by simp [hr, ha, hrefs]
    have hT₀ : edgesFrom H ((T.erase a).erase r) c = edgesFrom H' ((T.erase a).erase r) c :=
      edgesFrom_congr (fun b hb => by
        have hb₁ := (List.Nodup.erase _ hTn).mem_erase_iff.mp hb
        have hb₂ := hTn.mem_erase_iff.mp hb₁.2
        exact hsame b hb₂.1 hb₁.1) c
    have hrTa : r ∈ T.erase a := (hTn.mem_erase_iff).mpr ⟨Ne.symm har, hrT⟩
    have eT := edgesFrom_erase_ite H T a c
    have eT₁ := edgesFrom_erase_ite H (T.erase a) r c
    have eT' := edgesFrom_erase_ite H' T a c
    have eT₁' := edgesFrom_erase_ite H' (T.erase a) r c
    simp only [haT, hrTa, ite_true] at eT eT₁ eT' eT₁'
    rw [hWr] at eT₁; rw [hWr'] at eT₁'
    -- the exhausted objects, before and after
    have hR₀ : edgesFrom H' ((R'.erase r).erase a) c = edgesFrom H ((R'.erase r).erase a) c :=
      edgesFrom_congr (fun b hb => by
        have hb₁ := (List.Nodup.erase _ hR').mem_erase_iff.mp hb
        have hb₂ := hR'.mem_erase_iff.mp hb₁.2
        exact (hsame b hb₁.1 hb₂.1).symm) c
    have eR := edgesFrom_erase_ite H' R' r c
    have eR₁ := edgesFrom_erase_ite H' (R'.erase r) a c
    rw [hWr'] at eR
    have hmem : a ∈ R'.erase r ↔ a ∈ R' := by
      rw [hR'.mem_erase_iff]; exact ⟨fun h => h.2, fun h => ⟨har, h⟩⟩
    have hR₀n : ((R'.erase r).erase a).Nodup := (hR'.erase _).erase _
    have haR₀ : a ∉ (R'.erase r).erase a := fun h => ((hR'.erase _).mem_erase_iff.mp h).1 rfl
    have hexR₀ : ∀ b ∈ (R'.erase r).erase a, DropExhausts H a b := fun b hb => by
      have hb₁ := (List.Nodup.erase _ hR').mem_erase_iff.mp hb
      have hb₂ := hR'.mem_erase_iff.mp hb₁.2
      exact ih b hb₂.2 hb₂.1
    -- an exhausted object is in the heap
    have hlive : ∀ b ∈ R', (H' b).isSome := fun b hb => by
      cases hex b hb with
      | mk _ hb' _ _ _ _ => simp [hb']
    have hsr : single r c = 0 := by simp [single, hcr]
    rw [hsr, Int.ofNat_zero, Int.add_zero] at hnn
    simp only [hmem] at eR₁
    rcases hsh a har with hsa | ⟨-, hna, -⟩
    · -- `a` survives with its references: the new list is the old one without `r`
      have hWa : ((H' a).map fun o => o.2.refs.count c).getD 0 =
          ((H a).map fun o => o.2.refs.count c).getD 0 := by
        have := hsa.refs
        cases h1 : H a <;> cases h2 : H' a <;> simp_all
      rw [hWa] at eT' eR₁
      by_cases haR : a ∈ R'
      · refine .mk (a :: (R'.erase r).erase a) ho hn (List.nodup_cons.mpr ⟨haR₀, hR₀n⟩)
          (fun b hb => ?_) ?_
        · rcases List.mem_cons.mp hb with rfl | hb
          · exact ih b haR har
          · exact hexR₀ b hb
        · rw [edgesFrom_cons]
          change _ ≤ _ + single a c
          simp only [haR, ite_true] at eR₁
          by_cases hrR : r ∈ R' <;> simp only [hrR, ite_true, ite_false] at eR <;> omega
      · refine .mk ((R'.erase r).erase a) ho hn hR₀n hexR₀ ?_
        change _ ≤ _ + single a c
        simp only [haR, ite_false] at eR₁
        by_cases hrR : r ∈ R' <;> simp only [hrR, ite_true, ite_false] at eR <;> omega
    · -- `a` is freed: `r`'s references stand for `a`'s
      have haR : a ∉ R' := fun h => by have := hlive a h; rw [hna] at this; cases this
      have hca : c ≠ a := fun e => by rw [e, hna] at ho'; cases ho'
      have hWa : ((H' a).map fun o => o.2.refs.count c).getD 0 = 0 := by simp [hna]
      rw [hWa] at eT'
      simp only [haR, ite_false] at eR₁
      simp only [single, hca, ite_false, Int.ofNat_zero, Int.sub_zero] at hnn ⊢
      by_cases hrR : r ∈ R'
      · refine .mk (a :: (R'.erase r).erase a) ho hn (List.nodup_cons.mpr ⟨haR₀, hR₀n⟩)
          (fun b hb => ?_) ?_
        · rcases List.mem_cons.mp hb with rfl | hb
          · exact hroot hna
          · exact hexR₀ b hb
        · rw [edgesFrom_cons]
          simp only [hrR, ite_true] at eR
          omega
      · refine .mk ((R'.erase r).erase a) ho hn hR₀n hexR₀ ?_
        simp only [hrR, ite_false] at eR
        omega

/-- The drop of a copy's result cannot exhaust the argument's count:
it could only if the argument's drop could exhaust it before the copy
(`DropExhausts.of_copy`), so its count was one reference
(`DropExhausts.root`), the caller's, and no object referred to it; but
the result's drop could only reach it through an edge to it, which the
copy keeps or duplicates from one before it. -/
theorem CopyExpandArray.not_exhausts_arg {E : RuntimeEnv A} {V V' : AllocView} {rd rd' : ByteReader}
    {ext own : Nat → Nat} {a r : Nat} {expand : Bool} (hV : V.WF A rd)
    (hpre : CopyExpandArrayPre ext own a expand V)
    (h : CopyExpandArray E a expand V rd (.ok (r, V', rd'))) : ¬ DropExhausts V'.heap r a := by
  intro hx
  obtain ⟨hdr, cap, elems, ha, -, hB, hr, -, hrn, -, -, hsh⟩ :=
    CopyExpandArray.facts_of_pre hV hpre h
  have har : a ≠ r := fun e => by rw [e, hrn] at ha; cases ha
  obtain ⟨o₁, ho₁, h1⟩ := (DropExhausts.of_copy hB ha hrn hr rfl hsh hx har).root
  -- the result's drop reaches `a` through an edge from an object it can exhaust
  obtain ⟨b, ob, hb, hm⟩ : ∃ b ob, V.heap b = some ob ∧ a ∈ ob.2.refs := by
    cases hx with
    | @mk _ o' n' R' ho' hn' _ _ hle =>
      simp only [har, ite_false, Nat.add_zero] at hle
      have hpos : 0 < n' := by rcases rcKind_logical_iff.mp hn' with h | h <;> omega
      obtain ⟨b, -, ob', hb', hm'⟩ := edgesFrom_pos (by omega : 0 < edgesFrom V'.heap R' a)
      by_cases hbr : b = r
      · subst hbr; rw [hr] at hb'; cases hb'
        exact ⟨a, _, ha, by simpa [copyArrayObj, ObjBody.refs, ObjBody.fields] using hm'⟩
      · rcases hsh b hbr with hs | ⟨-, hn, -⟩
        · obtain ⟨hd', b'⟩ := ob'
          obtain ⟨hd₀, h₀, -, -⟩ := SameShape.some (Eq.symm hs) hb'
          exact ⟨b, _, h₀, hm'⟩
        · rw [hn] at hb'; cases hb'
  -- but the caller's reference was `a`'s only one
  obtain ⟨⟨S, hS, hsnd⟩, hle, hpos⟩ := hpre.2.1
  have := hsnd a o₁ 1 ho₁ h1
  have := edgesFrom_pos_of_mem (hS.2 b (by simp [hb])) hb hm
  have := hle a
  omega

/-- The result of `lean_copy_expand_array_nonlinear` in its domain is in
the domain of a drop (and so, with the size bound, of another copy),
for any references that own it, at any address (the root of a drop
need not be packable): what the result's drop can free, the argument's
could (`DropExhausts.of_copy`), so it has `DropPre`'s storage conditions
there, and keeps its body and block. The argument itself is not one
the result's drop can free (`CopyExpandArray.not_exhausts_arg`), so its
own exemption from packability as a root is not needed here. -/
theorem CopyExpandArray.dropPre_result {E : RuntimeEnv A} {V V' : AllocView} {rd rd' : ByteReader}
    {ext own ext' own' : Nat → Nat} {a r : Nat} {expand : Bool} (hV : V.WF A rd)
    (hpre : CopyExpandArrayPre ext own a expand V)
    (h : CopyExpandArray E a expand V rd (.ok (r, V', rd')))
    (hown : OwnsRef V' ext' own' r) : DropPre ext' own' r V' := by
  obtain ⟨hdr, cap, elems, ha, -, hB, hr, -, hrn, hbl, hkeep, hsh⟩ :=
    CopyExpandArray.facts_of_pre hV hpre h
  refine ⟨hown, by simp [LeanHeap.Live, hr], fun c hc o ho => ?_⟩
  by_cases hcr : c = r
  · subst hcr; rw [hr] at ho; cases ho
    exact ⟨hbl, fun h => absurd rfl h, fun _ _ e => by simp [copyArrayObj] at e⟩
  · have hc₀ := DropExhausts.of_copy hB ha hrn hr rfl hsh hc hcr
    obtain ⟨hd, b⟩ := o
    rcases hsh c hcr with hs | ⟨-, hn, -⟩
    · obtain ⟨hd₀, h₀, -, hot⟩ := SameShape.some (Eq.symm hs) ho
      obtain ⟨hab, hpc, hnt⟩ := hpre.2.2.2 c hc₀ _ h₀
      refine ⟨hab.transfer rfl (Obj.extent_of_other b hot.symm)
        (fun n hn => hkeep _ hn (by simp [ho])), fun _ => ?_, hnt⟩
      by_cases hca : c = a
      · subst hca; exact absurd hc (CopyExpandArray.not_exhausts_arg hV hpre h)
      · exact hpc hca
    · rw [hn] at ho; cases ho

end LeanObjectModel
