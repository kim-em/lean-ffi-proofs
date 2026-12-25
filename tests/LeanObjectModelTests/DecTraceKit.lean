/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.GlobalInv

/-!
# A kit for concrete decimal traces (DEC-TRACE-WITNESS, DEC-PROVENANCE)

The states, holdings, adoptions, frames, count updates of `a`, fill
writers and sequencing guards shared by
`tests/LeanObjectModelTests/DecWitness.lean` and
`tests/LeanObjectModelTests/DecCharged.lean`, over `a`'s object at its
count (`ao`, at `0x40`) and the cuts' reader family (`rdf`). The facts
about them the count lemmas need are `Arg ao rdf`: the count word holds
the count, a count update rewrites only it, and the reader below `a`'s
end does not depend on the family's first index. Test definitions only.
-/

namespace LeanObjectModelTests.DecTraceKit

open LeanObjectModel LeanObjectModelTests LeanObjectModelTests.GlobalInv

abbrev A : AddrProfile := .aarch64_va48

section Defs

variable (ao : Int → Obj) (rdf : Nat → Int → ByteReader)

def heapOf (rc : Int) (l : List (Nat × Obj)) : LeanHeap := .ofList ((0x40, ao rc) :: l)

def heldL (n : Nat) (l : List (Nat × Obj)) : Nat → Nat := heldOf ((0x40, n) :: l.map fun q => (q.1, 1))

def gs (rc : Int) (ha : Nat) (l : List (Nat × Obj)) (R B : List (Nat × Nat)) (pre : Nat)
    (pd : List PendingOp) : GState :=
  ⟨⟨heapOf ao rc l, R, B⟩, rdf pre rc, heldL ha l, [], [], [], R, [], [], pd⟩

def rs (rc : Int) (ha ma : Nat) (l : List (Nat × Obj)) (R B : List (Nat × Nat)) (pre : Nat)
    (pd : List PendingOp) (w : Option Nat) : RunState :=
  ⟨gs ao rdf rc ha l R B pre pd, fun q => if w = some q then 0 else heldL ma l q, (· ∈ R), fun _ => False⟩

/-- The facts about `a`'s object and the reader family the count lemmas use. -/
structure Arg : Prop where
  rc : ∀ r, (ao r).1.rc = r
  set : ∀ r r', (({ (ao r).1 with rc := r' }, (ao r).2) : Obj) = ao r'
  writes : ∀ k r r', WritesOnly (rdf k r) (rdf k r') 0x40 4
  word : ∀ k r, BytesAt (rdf k r) 0x40 (rcBytes r)
  ext : ∀ r, Layout.hdrSize ≤ (ao r).extent
  low : ∀ k k' r x, x < 0x40 + (ao r).extent → rdf k' r x = rdf k r x

end Defs

/-- The fill writers. -/
def wr (dst n done : Nat) : List PendingOp := [.writer (decFillW dst n done)]

/-- What an adoption reads: the object encoded at once, or (the fill's
destination) its size word ahead of it. -/
def AdoptReads (rd : ByteReader) (p : Nat) (o : Obj) : Prop :=
  ObjAt A rd p o ∧ ZeroPadded rd p o ∨
    ∃ cap rd₀, o.2 = .array cap [] ∧ (∃ n ≤ cap, WordAt rd (p + Layout.offSize) n) ∧
      WritesOnly rd₀ rd (p + Layout.offSize) 8 ∧ ObjAt A rd₀ p o ∧ ZeroPadded rd₀ p o

section Lemmas

variable {ao : Int → Obj} {rdf : Nat → Int → ByteReader}

theorem heldOf_cons_ne {l : List (Nat × Nat)} {p q v : Nat} (h : q ≠ p) :
    heldOf ((p, v) :: l) q = heldOf l q := by
  simp [heldOf, List.lookup, beq_false_of_ne h]

theorem heldOf_cons_self {l : List (Nat × Nat)} {p v : Nat} : heldOf ((p, v) :: l) p = v := by
  simp [heldOf, List.lookup]

theorem heldOf_not_mem {l : List (Nat × Nat)} {q : Nat} (h : q ∉ l.map (·.1)) : heldOf l q = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨b, v⟩ := x
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [heldOf_cons_ne h.1]; exact ih h.2

theorem heapOf_ne {rc : Int} {l : List (Nat × Obj)} {x : Nat} (h : x ≠ 0x40) :
    heapOf ao rc l x = l.lookup x := by
  simp [heapOf, LeanHeap.ofList, List.lookup, beq_false_of_ne h]

theorem heapOf_a (rc : Int) (l : List (Nat × Obj)) : heapOf ao rc l 0x40 = some (ao rc) := by
  simp [heapOf, LeanHeap.ofList, List.lookup]

theorem lookup_none {l : List (Nat × Obj)} {x : Nat} (h : x ∉ l.map (·.1)) : l.lookup x = none := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    obtain ⟨b, v⟩ := y
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp [List.lookup, beq_false_of_ne h.1, ih h.2]

theorem heapOf_publish {rc : Int} {l : List (Nat × Obj)} {p : Nat} {o : Obj} (hp : p ≠ 0x40) :
    (fun x => if x = p then some o else heapOf ao rc l x) = heapOf ao rc ((p, o) :: l) := by
  funext x
  by_cases e : x = p
  · subst e; simp [heapOf, LeanHeap.ofList, List.lookup, beq_false_of_ne hp]
  · simp only [e, ite_false]
    by_cases e' : x = 0x40
    · subst e'; rw [heapOf_a, heapOf_a]
    · rw [heapOf_ne e', heapOf_ne e']; simp [List.lookup, beq_false_of_ne e]

theorem heldL_adopt {n : Nat} {l : List (Nat × Obj)} {p : Nat} {o : Obj} (hp : p ≠ 0x40) (hl : p ∉ l.map (·.1))
    (q : Nat) : heldL n ((p, o) :: l) q = heldL n l q + single p q - 0 := by
  unfold heldL
  by_cases e : q = 0x40
  · subst e; rw [heldOf_cons_self, heldOf_cons_self, single_ne (Ne.symm hp)]; rfl
  rw [heldOf_cons_ne e, heldOf_cons_ne e, List.map_cons]
  by_cases e' : q = p
  · subst e'
    rw [heldOf_cons_self, heldOf_not_mem (by simpa using hl), single_self]
  · rw [heldOf_cons_ne e', single_ne e']; rfl

/-! ## Adoptions -/

/-- **An adoption of the call's**: the raw block at `p` published as `o`,
the reference to it the call's. -/
theorem adopt_step {rc : Int} {ha : Nat} {l : List (Nat × Obj)} {R B : List (Nat × Nat)} {pre : Nat}
    {p : Nat} {o : Obj} (hp : p ≠ 0x40) (hl : p ∉ l.map (·.1)) (hwf : o.WF) (hrc : o.1.rc = 1)
    (hrefs : o.2.refs = []) (hH : AllocHeader o) :
    AllocStep A (fun q => o.2.refs.count q) (single p) (gs ao rdf rc ha l ((p, o.extent) :: R) B pre [])
      (gs ao rdf rc ha ((p, o) :: l) R ((p, o.extent) :: B) pre []) :=
  .adopt List.mem_cons_self List.mem_cons_self
    (by show heapOf ao rc l p = none; rw [heapOf_ne hp]; exact lookup_none hl) hwf hrc
    (fun q => by rw [hrefs]; exact Nat.zero_le _)
    (by
      show AllocView.mk (heapOf ao rc ((p, o) :: l)) R ((p, o.extent) :: B) =
        AllocView.mk (fun x => if x = p then some o else heapOf ao rc l x)
          (((p, o.extent) :: R).erase (p, o.extent)) ((p, o.extent) :: B)
      rw [heapOf_publish hp, List.erase_cons_head])
    rfl (funext fun q => by rw [hrefs]; exact heldL_adopt hp hl q) rfl rfl rfl
    (List.erase_cons_head _ _).symm rfl hH


theorem heapOf_cons {rc : Int} {l : List (Nat × Obj)} {p : Nat} {o : Obj} (hp : p ≠ 0x40) (x : Nat) :
    heapOf ao rc ((p, o) :: l) x = if x = p then some o else heapOf ao rc l x :=
  (congrFun (heapOf_publish hp) x).symm


theorem adopt_own {Ψ : RetPolicy} {Q₀ Q : Nat → Prop} {tid : Nat} {cw : Nat → Prop} [DecidablePred cw]
    {hf : Nat → Nat} {rc : Int} {ha ma : Nat} {l : List (Nat × Obj)} {R B : List (Nat × Nat)}
    {pre : Nat} {p : Nat} {o : Obj} (hp : p ≠ 0x40) (hl : p ∉ l.map (·.1)) (hwf : o.WF)
    (hrc : o.1.rc = 1) (hrefs : o.2.refs = []) (hH : AllocHeader o)
    (hreads : AdoptReads (rdf pre rc) p o) :
    OwnStepS A Ψ Q₀ Q tid cw hf (fun q => o.2.refs.count q) (single p)
      (rs ao rdf rc ha ma l ((p, o.extent) :: R) B pre [] none)
      (rs ao rdf rc ha ma ((p, o) :: l) R ((p, o.extent) :: B) pre [] none) :=
  .alloc (adopt_step hp hl hwf hrc hrefs hH)
    (fun q => by rw [hrefs]; exact Nat.zero_le _)
    (funext fun q => by
      simp only [rs, reduceCtorEq, ite_false]
      rw [hrefs]; exact heldL_adopt hp hl q)
    (fun b hb hn => absurd (by simpa [rs, gs] using hb) hn)
    (funext fun b => propext (by
      simp only [rs, gs, List.append_nil, List.mem_cons]
      constructor
      · intro h; exact ⟨.inl (.inr h), h⟩
      · intro h; exact h.2))
    rfl
    (fun x o' hx hx' => by
      change heapOf ao rc ((p, o) :: l) x = some o' at hx'
      change heapOf ao rc l x = none at hx
      rw [heapOf_cons hp] at hx'
      by_cases e : x = p
      · subst e; simp only [ite_true, Option.some.injEq] at hx'; subst hx'; exact hreads
      · simp only [e, ite_false] at hx'; rw [hx] at hx'; cases hx')
    (fun x o' _ hx _ => by
      change heapOf ao rc ((p, o) :: l) x = heapOf ao rc l x
      rw [heapOf_cons hp]
      have e : x ≠ p := fun e => by
        subst e; change heapOf ao rc l x = some o' at hx
        rw [heapOf_ne hp, lookup_none hl] at hx; cases hx
      simp [e])
    rfl (GState.callIdle_nil rfl) rfl


/-- `a` left alone: its entry, the references to it, its bytes. -/
theorem keepsA (hA : Arg ao rdf) {c p : Nat → Nat} {rc : Int} {ha ma : Nat} {l l' : List (Nat × Obj)}
    {R R' B B' : List (Nat × Nat)} {pre pre' : Nat} {pd pd' : List PendingOp} {w w' : Option Nat}
    (hc : c 0x40 = 0) (hp : p 0x40 = 0) (hw : w ≠ some 0x40) (hw' : w' ≠ some 0x40) :
    DecKeeps c p (rs ao rdf rc ha ma l R B pre pd w) (rs ao rdf rc ha ma l' R' B' pre' pd' w') 0x40 :=
  ⟨hc, hp, by simp only [rs, gs]; rw [heapOf_a, heapOf_a],
    by simp only [rs, hw, hw', ite_false, heldL, heldOf_cons_self],
    by simp only [rs, gs, heldL, heldOf_cons_self],
    fun o ho x h1 h2 => by
      simp only [rs, gs, heapOf_a, Option.some.injEq] at ho
      subst ho
      exact hA.low pre pre' rc x (by omega),
    rfl⟩

theorem keepsBut_of {c p : Nat → Nat} {s s' : RunState} {cur : DecCursor} {ex : List Nat}
    (hl : ∀ b ∈ cur.liveAddrs, b ∈ ex) (hk : DecKeeps c p s s' 0x40) :
    DecKeepsBut 0x40 cur ex c p s s' := by
  intro b hb hn
  rcases List.mem_cons.mp hb with rfl | hb
  · exact hk
  · exact absurd (hl b hb) hn

theorem retiredKept_of {s s' : RunState} {cur : DecCursor} (h : cur.pair = none) :
    DecRetiredKept cur s s' := fun _ _ _ e => by rw [h] at e; cases e

theorem zp_array {rd : ByteReader} {p cap : Nat} {h : ObjHdr} {es : List Nat} :
    ZeroPadded rd p (h, .array cap es) := fun _ _ e => by cases e

theorem zp_string {rd : ByteReader} {p cap len : Nat} {h : ObjHdr} {d : List UInt8} :
    ZeroPadded rd p (h, .string cap len d) := fun _ _ e => by cases e

theorem heapOf_setRc (hA : Arg ao rdf) (rc rc' : Int) (l : List (Nat × Obj)) :
    (heapOf ao rc l).setRc 0x40 rc' = heapOf ao rc' l := by
  funext x
  by_cases e : x = 0x40
  · subst e; simp only [LeanHeap.setRc, ite_true, heapOf_a, Option.map_some]; rw [hA.set]
  · simp only [LeanHeap.setRc, e, ite_false, heapOf_ne e]

theorem heldL_a {n : Nat} {l : List (Nat × Obj)} : heldL n l 0x40 = n := by
  simp only [heldL, heldOf_cons_self]

theorem heldL_ne {n m : Nat} {l : List (Nat × Obj)} {q : Nat} (h : q ≠ 0x40) : heldL n l q = heldL m l q := by
  simp only [heldL, heldOf_cons_ne h]

theorem heldL_inc (n : Nat) (l : List (Nat × Obj)) :
    heldL (n + 1) l = fun q => heldL n l q + single 0x40 q - (fun _ => 0) q := by
  funext q
  by_cases e : q = 0x40
  · subst e; simp only [heldL_a, single_self]; rfl
  · rw [heldL_ne (m := n) e, single_ne e]; rfl

theorem heldL_dec (n : Nat) (l : List (Nat × Obj)) :
    heldL n l = fun q => heldL (n + 1) l q + (fun _ => 0) q - single 0x40 q := by
  funext q
  by_cases e : q = 0x40
  · subst e; simp only [heldL_a, single_self]; omega
  · rw [heldL_ne (m := n + 1) e, single_ne e]; rfl

theorem countApart {rc : Int} {l : List (Nat × Obj)} {R B : List (Nat × Nat)}
    (hl : ∀ q ∈ l, 0x44 ≤ q.1) (hR : ∀ q ∈ R, 0x44 ≤ q.1) (hB : ∀ q ∈ B, 0x44 ≤ q.1) :
    AllocView.CountApart ⟨heapOf ao rc l, R, B⟩ 0x40 :=
  ⟨fun d od hd hne => by
      change heapOf ao rc l d = some od at hd
      rw [heapOf_ne hne] at hd
      exact .inl (hl _ (mem_of_lookup hd)),
    fun q hq => .inl (hR q hq), fun b hb _ => .inl (hB b hb)⟩

theorem countWord (hA : Arg ao rdf) {rc : Int} {l : List (Nat × Obj)} {R B : List (Nat × Nat)} {pre : Nat}
    (hr : RcRange rc) (hap : decRef rc ≠ some rc → AllocView.CountApart ⟨heapOf ao rc l, R, B⟩ 0x40) :
    CountWordAt A ⟨heapOf ao rc l, R, B⟩ (rdf pre rc) 0x40 :=
  ⟨ao rc, heapOf_a rc l, by decide, by rw [hA.rc]; exact hr, by rw [hA.rc]; exact hA.word pre rc,
    hA.ext rc, by rw [hA.rc]; exact hap⟩

/-- A count update of `a` from `rc` to `rc'`. -/
theorem rcUpdate (hA : Arg ao rdf) {f : Int → Int} {rc rc' : Int} {l : List (Nat × Obj)} {R B : List (Nat × Nat)}
    {pre : Nat} (hf : f rc = rc') :
    RcUpdate f 0x40 ⟨heapOf ao rc l, R, B⟩ (rdf pre rc) ⟨heapOf ao rc' l, R, B⟩ (rdf pre rc') :=
  ⟨ao rc, heapOf_a rc l, by
      show AllocView.mk _ _ _ = AllocView.mk _ _ _
      rw [hA.rc, hf, heapOf_setRc hA],
    hA.writes pre rc rc', by rw [hA.rc, hf]; exact hA.word pre rc'⟩


theorem acc_a (hA : Arg ao rdf) {hf : Nat → Nat} {rc : Int} {ha ma : Nat} {l : List (Nat × Obj)} {R B : List (Nat × Nat)}
    {pre : Nat} {pd : List PendingOp} (h : 0 < ma + hf 0x40 ∨ rc = 0) :
    CallAccessible hf (rs ao rdf rc ha ma l R B pre pd none) 0x40 := by
  rcases h with h | h
  · exact .root (.inl (by simp only [rs, reduceCtorEq, ite_false, heldL_a]; exact h))
  · exact .root (.inr ⟨⟨ao rc, heapOf_a rc l, by rw [hA.rc]; exact h⟩, List.not_mem_nil⟩)


/-- The retain's primitive: `lean_inc_ref` of `a`, `rc₀` to `rc₁`. -/
theorem retain_prim (hA : Arg ao rdf) {rc₀ rc₁ : Int} {k pre : Nat} {l : List (Nat × Obj)}
    {R B : List (Nat × Nat)} (hap : ∀ rc, AllocView.CountApart ⟨heapOf ao rc l, R, B⟩ 0x40)
    (hr : RcRange rc₀) (hinc : incRefN rc₀ 1 = rc₁)
    (hsk : incSkipped rc₀ 1 = 0) (hst : ¬ (Layout.rcSticky < rc₀ ∧ rc₀ < 0))
    (hinv : (gs ao rdf rc₁ (k + 1) l R B pre []).Inv) :
    EnvPrimX A (fun _ => 0) (single 0x40) (gs ao rdf rc₀ k l R B pre [])
      (gs ao rdf rc₁ (k + 1) l R B pre []) := by
  have h := PrimX.incRefN (A := A) (s := gs ao rdf rc₀ k l R B pre []) (a := 0x40) (n := 1)
    (o := ao rc₀) List.not_mem_nil (heapOf_a rc₀ l) (by rw [hA.rc]; exact hr)
    (countWord hA hr fun _ => hap rc₀) (fun _ _ _ => hap _) (by decide) (.inr (by rw [hA.rc]; exact hst))
    (rcUpdate hA (f := fun rc => incRefN rc 1) (l := l) (R := R) (B := B) (pre := pre)
      hinc)
  rw [hA.rc, hsk] at h
  exact ⟨h, heldL_inc k l, rfl, hinv, rfl, rfl, rfl, rfl, rfl⟩

/-- The drop's primitive: `lean_dec_ref` of `a`, `rc₁` to `rc₀`, not freeing it. -/
theorem drop_prim (hA : Arg ao rdf) {rc₀ rc₁ : Int} {k pre : Nat} {l : List (Nat × Obj)}
    {R B : List (Nat × Nat)} (hap : ∀ rc, AllocView.CountApart ⟨heapOf ao rc l, R, B⟩ 0x40)
    (hr : RcRange rc₁) (hdec : decRef rc₁ = some rc₀)
    (hsk : (if (rawCount rc₁).isSome ∧ rc₀ = rc₁ then [InFlight.skippedDrop 0x40] else []) = [])
    (hinv : (gs ao rdf rc₀ k l R B pre []).Inv) :
    EnvPrimX A (single 0x40) (fun _ => 0) (gs ao rdf rc₁ (k + 1) l R B pre [])
      (gs ao rdf rc₀ k l R B pre []) := by
  have h := PrimX.decRefLive (A := A) (s := gs ao rdf rc₁ (k + 1) l R B pre []) (a := 0x40)
    (o := ao rc₁) (by show 1 ≤ heldL (k + 1) l 0x40; rw [heldL_a]; omega) (heapOf_a rc₁ l)
    (by rw [hA.rc]; exact hdec) (countWord hA hr fun _ => hap rc₁)
    ⟨ao rc₁, rc₀, heapOf_a rc₁ l, by rw [hA.rc]; exact hdec,
      rcUpdate hA (f := fun _ => rc₀) (rc := rc₁) (l := l) (R := R) (B := B) (pre := pre) rfl⟩
  rw [hA.rc, hsk] at h
  exact ⟨h, heldL_dec k l, rfl, hinv, rfl, rfl, rfl, rfl, rfl⟩

theorem retain_own (hA : Arg ao rdf) {Ψ : RetPolicy} {Q₀ Q : Nat → Prop} {tid : Nat}
    {cw : Nat → Prop} [DecidablePred cw] {hf : Nat → Nat} {rc₀ rc₁ : Int} {k ma pre : Nat}
    {l : List (Nat × Obj)} {R B : List (Nat × Nat)}
    (hp : EnvPrimX A (fun _ => 0) (single 0x40) (gs ao rdf rc₀ k l R B pre [])
      (gs ao rdf rc₁ (k + 1) l R B pre []))
    (hQ : ∀ x, Q₀ x → 0 < rc₀ → x ≠ 0x40) (hacc : 0 < ma + hf 0x40 ∨ rc₀ = 0) :
    OwnStepS A Ψ Q₀ Q tid cw hf (fun _ => 0) (single 0x40) (rs ao rdf rc₀ k ma l R B pre [] none)
      (rs ao rdf rc₁ (k + 1) (ma + 1) l R B pre [] none) :=
  .prim hp
    (fun x o hx ho hpos => by
      change heapOf ao rc₀ l x = some o at ho
      by_cases e : x = 0x40
      · subst e; rw [heapOf_a] at ho; cases ho; rw [hA.rc] at hpos; exact absurd rfl (hQ _ hx hpos)
      · show heapOf ao rc₁ l x = heapOf ao rc₀ l x; rw [heapOf_ne e, heapOf_ne e])
    (fun _ => Nat.zero_le _)
    (funext fun q => by
      simp only [rs, reduceCtorEq, ite_false]; exact congrFun (heldL_inc ma l) q)
    (fun x hx => by
      by_cases e : x = 0x40
      · subst e; exact .inr (acc_a hA hacc)
      · rcases hx with hx | hx
        · exact absurd (by show heapOf ao rc₁ l x = heapOf ao rc₀ l x; rw [heapOf_ne e, heapOf_ne e]) hx
        · rw [single_ne e] at hx; exact absurd hx (Nat.lt_irrefl 0))
    rfl rfl (GState.callIdle_nil rfl)

theorem drop_own (hA : Arg ao rdf) {Ψ : RetPolicy} {Q₀ Q : Nat → Prop} {tid : Nat}
    {cw : Nat → Prop} [DecidablePred cw] {hf : Nat → Nat} {rc₀ rc₁ : Int} {k ma pre : Nat}
    {l : List (Nat × Obj)} {R B : List (Nat × Nat)}
    (hp : EnvPrimX A (single 0x40) (fun _ => 0) (gs ao rdf rc₁ (k + 1) l R B pre [])
      (gs ao rdf rc₀ k l R B pre []))
    (hQ : ∀ x, Q₀ x → 0 < rc₁ → x ≠ 0x40) :
    OwnStepS A Ψ Q₀ Q tid cw hf (single 0x40) (fun _ => 0) (rs ao rdf rc₁ (k + 1) (ma + 1) l R B pre [] none)
      (rs ao rdf rc₀ k ma l R B pre [] none) :=
  .prim hp
    (fun x o hx ho hpos => by
      change heapOf ao rc₁ l x = some o at ho
      by_cases e : x = 0x40
      · subst e; rw [heapOf_a] at ho; cases ho; rw [hA.rc] at hpos; exact absurd rfl (hQ _ hx hpos)
      · show heapOf ao rc₀ l x = heapOf ao rc₁ l x; rw [heapOf_ne e, heapOf_ne e])
    (fun q => by
      simp only [rs, reduceCtorEq, ite_false]
      by_cases e : q = 0x40
      · subst e; rw [heldL_a, single_self]; omega
      · rw [single_ne e]; exact Nat.zero_le _)
    (funext fun q => by
      simp only [rs, reduceCtorEq, ite_false]; exact congrFun (heldL_dec ma l) q)
    (fun x hx => by
      by_cases e : x = 0x40
      · subst e; exact .inr (acc_a hA (.inl (by omega)))
      · rcases hx with hx | hx
        · exact absurd (by show heapOf ao rc₀ l x = heapOf ao rc₁ l x; rw [heapOf_ne e, heapOf_ne e]) hx
        · exact absurd hx (Nat.lt_irrefl 0))
    rfl rfl (GState.callIdle_nil rfl)

end Lemmas

/-! ## The fills' writers -/

section Writers

variable {ao : Int → Obj} {rdf : Nat → Int → ByteReader}

variable {cw : Nat → Prop} [DecidablePred cw]

theorem park_nil {rc : Int} {ha : Nat} {l : List (Nat × Obj)} {R B : List (Nat × Nat)} {pre : Nat}
    (q : Nat) : (gs ao rdf rc ha l R B pre []).callPark cw q = 0 := by
  simp [GState.callPark, GState.writers, gs]

theorem park_fill {rc : Int} {ha : Nat} {l : List (Nat × Obj)} {R B : List (Nat × Nat)} {pre : Nat}
    {dst n d : Nat} (hcw : cw dst) (q : Nat) :
    (gs ao rdf rc ha l R B pre (wr dst n d)).callPark cw q = if q = dst then 1 else 0 := by
  simp [GState.callPark, GState.writers, gs, wr, PendingOp.writer?, decFillW, EdgeWriter.parked,
    IsScalar, box, hcw]

omit [DecidablePred cw] in
theorem own_of' {dst : Nat} (hcw : ∀ d, cw d ↔ d = dst) {l l' : List PendingOp}
    (h : ∀ op ∈ l ++ l', ∃ w, op = .writer w ∧ w.dst = dst) :
    ∀ op, l'.count op ≠ l.count op → ∃ w, op = .writer w ∧ cw w.dst := by
  intro op hne
  by_cases hm : op ∈ l ++ l'
  · obtain ⟨w, e, hd⟩ := h op hm
    exact ⟨w, e, (hcw _).2 hd⟩
  · simp only [List.mem_append, not_or] at hm
    rw [List.count_eq_zero_of_not_mem hm.1, List.count_eq_zero_of_not_mem hm.2] at hne
    exact absurd rfl hne

theorem start_px {rc : Int} {ha : Nat} {l : List (Nat × Obj)} {R B : List (Nat × Nat)} {pre : Nat}
    {dst n : Nat} {hd : ObjHdr} (hdst : dst ≠ 0x40) (hH : l.lookup dst = some (hd, .array n []))
    (hrc : hd.rc = 1) (hheld : heldL ha l dst = 1)
    (hrd : ∃ rd₀, WritesOnly rd₀ (rdf pre rc) (dst + Layout.offSize) 8 ∧ ObjAt A rd₀ dst (hd, .array n []))
    (hword : WordAt (rdf pre rc) (dst + Layout.offSize) n) :
    PendStepX A (fun _ => 0) (fun _ => 0) (gs ao rdf rc ha l R B pre []) (gs ao rdf rc ha l R B pre (wr dst n 0)) :=
  .start (w := decFillW dst n 0) (h := hd) (cap := n) rfl rfl
    (by show heapOf ao rc l dst = _; rw [heapOf_ne hdst]; exact hH) hrd hrc (Nat.le_refl _)
    List.not_mem_nil (fun h => GState.not_reserved_nil rfl _ h) hheld (fun _ => rfl)
    (fun _ h => by simp [gs] at h) (fun _ h => by simp [gs, GState.writers] at h)
    (fun _ h => by simp [decFillW] at h)
    (fun v hv hn => by
      simp only [decFillW, EdgeOp.fill.injEq] at hv; subst hv; exact absurd (by decide) hn)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ _ => rfl) hword

theorem start_own {Ψ : RetPolicy} {Q₀ Q : Nat → Prop} {tid : Nat} {hf : Nat → Nat} {rc : Int}
    {ha : Nat} {l : List (Nat × Obj)} {R B : List (Nat × Nat)} {pre : Nat} {dst n : Nat} {hd : ObjHdr}
    (hcw : ∀ d, cw d ↔ d = dst) (hdst : dst ≠ 0x40) (hQ : ¬ Q₀ dst)
    (hH : l.lookup dst = some (hd, .array n [])) (hother : hd.other = 0) (hm : heldL 0 l dst = 1)
    (hpx : PendStepX A (fun _ => 0) (fun _ => 0) (gs ao rdf rc ha l R B pre []) (gs ao rdf rc ha l R B pre (wr dst n 0))) :
    OwnStepS A Ψ Q₀ Q tid cw hf (fun _ => 0) (fun _ => 0) (rs ao rdf rc ha 0 l R B pre [] none)
      (rs ao rdf rc ha 0 l R B pre (wr dst n 0) (some dst)) :=
  .writer hpx (own_of' hcw fun op hop => by
      simp only [rs, gs, wr, List.nil_append, List.mem_singleton] at hop
      exact ⟨_, hop, rfl⟩)
    (fun q => by
      show 0 + GState.callPark cw (gs ao rdf rc ha l R B pre (wr dst n 0)) q ≤
        (if (none : Option Nat) = some q then 0 else heldL 0 l q) +
          GState.callPark cw (gs ao rdf rc ha l R B pre []) q + 0
      rw [park_fill ((hcw dst).2 rfl), park_nil]
      simp only [reduceCtorEq, ite_false]
      by_cases e : q = dst
      · subst e; simp only [ite_true]; omega
      · simp only [e, ite_false]; omega)
    (fun w hw _ => by
      simp [rs, gs, wr, GState.writers, PendingOp.writer?] at hw; subst hw; exact hQ)
    (fun w v hw _ _ _ => by
      simp [rs, gs, wr] at hw; subst hw
      exact ⟨hd, hother, by show heapOf ao rc l dst = _; rw [heapOf_ne hdst]; exact hH⟩)
    (funext fun q => by
      show (if some dst = some q then 0 else heldL 0 l q) =
        (if (none : Option Nat) = some q then 0 else heldL 0 l q) +
          GState.callPark cw (gs ao rdf rc ha l R B pre []) q + 0 - 0 -
            GState.callPark cw (gs ao rdf rc ha l R B pre (wr dst n 0)) q
      rw [park_fill ((hcw dst).2 rfl), park_nil]
      by_cases e : q = dst
      · subst e; simp only [ite_true, reduceCtorEq, ite_false]; omega
      · simp only [Option.some.injEq, Ne.symm e, e, reduceCtorEq, ite_false]; omega)
    (fun _ h => by
      rcases h with h | h
      · exact absurd rfl h
      · exact absurd h (Nat.lt_irrefl 0))
    (fun _ _ _ _ _ => rfl) rfl rfl (GState.callIdle_nil rfl)

theorem finish_px {rc : Int} {ha : Nat} {l : List (Nat × Obj)} {R B : List (Nat × Nat)} {pre : Nat}
    {dst n : Nat} {o : Obj} (hdst : dst ≠ 0x40) (hH : l.lookup dst = some o)
    (hobj : ObjAt A (rdf pre rc) dst o) :
    PendStepX A (fun _ => 0) (fun _ => 0) (gs ao rdf rc ha l R B pre (wr dst n n)) (gs ao rdf rc ha l R B pre []) :=
  .finish (w := decFillW dst n n) (o := o) (List.mem_singleton_self _) rfl rfl
    (by show heapOf ao rc l dst = _; rw [heapOf_ne hdst]; exact hH) hobj
    rfl rfl rfl rfl rfl rfl rfl rfl rfl (List.erase_cons_head _ _).symm

theorem finish_own {Ψ : RetPolicy} {Q₀ Q : Nat → Prop} {tid : Nat} {hf : Nat → Nat} {rc : Int}
    {ha : Nat} {l : List (Nat × Obj)} {R B : List (Nat × Nat)} {pre : Nat} {dst n : Nat}
    (hcw : ∀ d, cw d ↔ d = dst) (hm : heldL 0 l dst = 1)
    (hpx : PendStepX A (fun _ => 0) (fun _ => 0) (gs ao rdf rc ha l R B pre (wr dst n n)) (gs ao rdf rc ha l R B pre [])) :
    OwnStepS A Ψ Q₀ Q tid cw hf (fun _ => 0) (fun _ => 0) (rs ao rdf rc ha 0 l R B pre (wr dst n n) (some dst))
      (rs ao rdf rc ha 0 l R B pre [] none) :=
  .writer hpx (own_of' hcw fun op hop => by
      simp only [rs, gs, wr, List.append_nil, List.mem_singleton] at hop
      exact ⟨_, hop, rfl⟩)
    (fun q => by
      show 0 + GState.callPark cw (gs ao rdf rc ha l R B pre []) q ≤
        (if some dst = some q then 0 else heldL 0 l q) +
          GState.callPark cw (gs ao rdf rc ha l R B pre (wr dst n n)) q + 0
      rw [park_fill ((hcw dst).2 rfl), park_nil]; omega)
    (fun _ h => by simp [rs, gs, GState.writers] at h)
    (fun _ _ hw => by simp [rs, gs] at hw)
    (funext fun q => by
      show (if (none : Option Nat) = some q then 0 else heldL 0 l q) =
        (if some dst = some q then 0 else heldL 0 l q) +
          GState.callPark cw (gs ao rdf rc ha l R B pre (wr dst n n)) q + 0 - 0 -
            GState.callPark cw (gs ao rdf rc ha l R B pre []) q
      rw [park_fill ((hcw dst).2 rfl), park_nil]
      by_cases e : q = dst
      · subst e; simp only [ite_true, reduceCtorEq, ite_false]; omega
      · simp only [Option.some.injEq, Ne.symm e, e, reduceCtorEq, ite_false]; omega)
    (fun _ h => by
      rcases h with h | h
      · exact absurd rfl h
      · exact absurd h (Nat.lt_irrefl 0))
    (fun _ _ _ _ _ => rfl) rfl rfl (GState.callIdle_nil rfl)

end Writers

section Edges

variable {ao : Int → Obj} {rdf : Nat → Int → ByteReader}

/-! ## The edges' common parts -/

theorem adopts {rc : Int} {ha ma : Nat} {l : List (Nat × Obj)} {R B : List (Nat × Nat)} {pre : Nat}
    {p : Nat} {o : Obj} (hp : p ≠ 0x40) (hl : p ∉ l.map (·.1)) (hwf : o.WF) (hrc : o.1.rc = 1)
    (hrefs : o.2.refs = []) (hH : AllocHeader o) :
    DecAdopts A (fun q => o.2.refs.count q) (single p) (rs ao rdf rc ha ma l ((p, o.extent) :: R) B pre [] none)
      (rs ao rdf rc ha ma ((p, o) :: l) R ((p, o.extent) :: B) pre [] none) p o :=
  ⟨adopt_step hp hl hwf hrc hrefs hH,
    by show heapOf ao rc l p = none; rw [heapOf_ne hp, lookup_none hl],
    by show heapOf ao rc ((p, o) :: l) p = some o; rw [heapOf_cons hp]; simp⟩

theorem chk0 {rc : Int} {ha ma : Nat} {l : List (Nat × Obj)} {R B : List (Nat × Nat)} {pre : Nat}
    {pd : List PendingOp} {w : Option Nat} (hpd : ∀ tid b, PendingOp.staleCheck tid b ∉ pd) (tid b : Nat) :
    (rs ao rdf rc ha ma l R B pre pd w).g.pend.count (.staleCheck tid b) = 0 :=
  List.count_eq_zero_of_not_mem (hpd tid b)

theorem nochk_nil (tid b : Nat) : PendingOp.staleCheck tid b ∉ ([] : List PendingOp) := List.not_mem_nil

theorem nochk_wr (dst n d tid b : Nat) : PendingOp.staleCheck tid b ∉ wr dst n d := by simp [wr]

theorem roles_none (cur : DecCursor) (h : cur.pair = none) (h1 : (0x40 :: cur.addrs).Nodup)
    (h2 : ∀ b ∈ 0x40 :: cur.addrs, ¬ IsScalar b) : DecRoles 0x40 cur :=
  ⟨h1, h2, fun _ _ e => by rw [h] at e; cases e⟩


theorem gChk {s s₁ : RunState} {tid : Nat} (h : ∀ b, PendingOp.staleCheck tid b ∉ s.g.pend) :
    ∀ a, 0 < s.g.pend.count (.staleCheck tid a) →
      s₁.g.pend.count (.staleCheck tid a) < s.g.pend.count (.staleCheck tid a) := fun a ha =>
  absurd ha (by rw [List.count_eq_zero_of_not_mem (h a)]; exact Nat.lt_irrefl 0)

theorem gSlot {s s₁ : RunState} {tid : Nat} {W : List Nat}
    (h : ∀ b, PendingOp.staleCheck tid b ∉ s.g.pend) :
    (∃ w ∈ s.g.writers, w.dst ∈ W) → (∃ a, 0 < s.g.pend.count (.staleCheck tid a)) →
      s₁.g.writers ≠ s.g.writers := fun _ ⟨a, ha⟩ =>
  absurd ha (by rw [List.count_eq_zero_of_not_mem (h a)]; exact Nat.lt_irrefl 0)

theorem gWnil {s s₁ : RunState} {W : List Nat} (h : s.g.pend = []) :
    (∃ w ∈ s.g.writers, w.dst ∈ W) → s₁.g.pend ≠ s.g.pend := fun ⟨_, hw, _⟩ => by
  simp [GState.writers, h] at hw

end Edges

end LeanObjectModelTests.DecTraceKit
