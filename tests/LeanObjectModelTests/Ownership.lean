/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel

/-!
# `rc_balance` on small heaps
-/

namespace LeanObjectModelTests

open LeanObjectModel

/-- One object, a constructor with no fields, with count 2. -/
def h₁ : LeanHeap := LeanHeap.ofList [(16, (⟨2, 0, 0, 0⟩, .ctor [] []))]

/-- Dropping one of two references: 2 → 1. -/
example (ext : Nat → Nat) (hS : RCSoundMT h₁ ext) (hcl : h₁.Closed) :
    RCBalanced h₁ (h₁.setRc 16 1) (single 16) (fun _ => 0) := by
  unfold h₁ at *
  rc_balance

/-- A constructor with one field, the only reference to an object with
count 2. -/
def h₂ : LeanHeap := LeanHeap.ofList
  [(16, (⟨1, 0, 0, 0⟩, .ctor [32] [])), (32, (⟨2, 0, 0, 0⟩, .ctor [] []))]

/-- Freeing the parent decrements the child: 2 → 1. -/
example (ext : Nat → Nat) (hS : RCSoundMT h₂ ext) (hcl : h₂.Closed) (h16 : 1 ≤ ext 16) :
    RCBalanced h₂ ((h₂.erase 16).setRc 32 1) (single 16) (fun _ => 0) := by
  unfold h₂ at *
  rc_balance freed [16]

/-- A chain whose objects each have count 1. -/
def h₃ : LeanHeap := LeanHeap.ofList
  [(16, (⟨1, 0, 0, 0⟩, .ctor [32, 5] [])), (32, (⟨1, 0, 0, 0⟩, .ctor [48] [])),
    (48, (⟨1, 0, 0, 0⟩, .array 2 [64, 64])), (64, (⟨3, 0, 0, 0⟩, .sarray 0 []))]

/-- `rc_closure` finds the path 16 → 32 → 48. -/
example : DeletionClosure h₃ (single 16) 48 := by
  unfold h₃
  rc_closure [16, 32, 48]

-- `rc_balance` splits on every address of both heaps; four objects take more
-- than the default budget.
set_option maxHeartbeats 1000000 in
/-- Dropping the head frees the chain; the shared leaf loses two
references, 3 → 1. -/
example (ext : Nat → Nat) (hS : RCSoundMT h₃ ext) (hcl : h₃.Closed) (h16 : 1 ≤ ext 16) :
    RCBalanced h₃ (((h₃.erase 16).erase 32).erase 48 |>.setRc 64 1) (single 16)
      (fun _ => 0) := by
  unfold h₃ at *
  rc_balance freed [16, 32, 48]

/-- Allocating a constructor that holds a new reference to an existing
object: 2 → 3, and the result's count is the reference returned. -/
example (ext : Nat → Nat) (hS : RCSoundMT h₁ ext) (hcl : h₁.Closed) :
    RCBalanced h₁ ((h₁.setRc 16 3).set 48 (⟨1, 0, 0, 0⟩, .ctor [16, 1] [])) (fun _ => 0)
      (single 48) := by
  unfold h₁ at *
  rc_balance new [48]

/-- A symbolic single-threaded count: `n + 2` → `n + 1`. -/
example (n : Nat) (ext : Nat → Nat)
    (hS : RCSoundMT (LeanHeap.ofList [(16, (⟨n + 2, 0, 0, 0⟩, .ctor [] []))]) ext)
    (hcl : (LeanHeap.ofList [(16, (⟨n + 2, 0, 0, 0⟩, .ctor [] []))]).Closed) :
    RCBalanced (LeanHeap.ofList [(16, (⟨n + 2, 0, 0, 0⟩, .ctor [] []))])
      ((LeanHeap.ofList [(16, (⟨n + 2, 0, 0, 0⟩, .ctor [] []))]).setRc 16 (n + 1))
      (single 16) (fun _ => 0) := by
  rc_balance

/-- A multi-threaded count, stored negated: −3 → −2. -/
example (ext : Nat → Nat)
    (hS : RCSoundMT (LeanHeap.ofList [(16, (⟨-3, 0, 0, 0⟩, .ctor [] []))]) ext)
    (hcl : (LeanHeap.ofList [(16, (⟨-3, 0, 0, 0⟩, .ctor [] []))]).Closed) :
    RCBalanced (LeanHeap.ofList [(16, (⟨-3, 0, 0, 0⟩, .ctor [] []))])
      ((LeanHeap.ofList [(16, (⟨-3, 0, 0, 0⟩, .ctor [] []))]).setRc 16 (-2))
      (single 16) (fun _ => 0) := by
  rc_balance

/-- A single `lean_inc` saturates a multi-threaded count at the top of
the sticky-drop band: `LEAN_RC_STICKY_DROP + 1` → `LEAN_RC_STICKY_DROP`. -/
example (ext : Nat → Nat)
    (hS : RCSoundMT (LeanHeap.ofList [(16, (⟨Layout.rcStickyDrop + 1, 0, 0, 0⟩, .ctor [] []))]) ext)
    (hcl : (LeanHeap.ofList [(16, (⟨Layout.rcStickyDrop + 1, 0, 0, 0⟩, .ctor [] []))]).Closed) :
    RCBalanced (LeanHeap.ofList [(16, (⟨Layout.rcStickyDrop + 1, 0, 0, 0⟩, .ctor [] []))])
      ((LeanHeap.ofList [(16, (⟨Layout.rcStickyDrop + 1, 0, 0, 0⟩, .ctor [] []))]).setRc 16
        Layout.rcStickyDrop) (fun _ => 0) (single 16) := by
  rc_balance

/-- A persistent object is untouched by a drop. -/
example (ext : Nat → Nat)
    (hS : RCSoundMT (LeanHeap.ofList [(16, (⟨0, 0, 0, 0⟩, .ctor [] []))]) ext)
    (hcl : (LeanHeap.ofList [(16, (⟨0, 0, 0, 0⟩, .ctor [] []))]).Closed) :
    RCBalanced (LeanHeap.ofList [(16, (⟨0, 0, 0, 0⟩, .ctor [] []))])
      (LeanHeap.ofList [(16, (⟨0, 0, 0, 0⟩, .ctor [] []))]) (single 16) (fun _ => 0) := by
  rc_balance

/-- `rc_balance` does not prove a wrong count: 2 → 0 for one dropped
reference. -/
example (ext : Nat → Nat) (_hS : RCSoundMT h₁ ext) (_hcl : h₁.Closed) :
    True := by
  fail_if_success
    have : RCBalanced h₁ (h₁.setRc 16 0) (single 16) (fun _ => 0) := by
      unfold h₁ at *
      rc_balance
  trivial

/-! ## An in-place update, at the core level

The shape of an FFI function that XORs a borrowed `ByteArray` `k` into
an owned one `a`: `lean_sarray_ensure_exclusive(a)`, then a write of the
result's bytes. The composition consumes `a`'s reference and produces
the result's, the result is exclusive, the borrowed array is untouched,
and when `a` was exclusive the result is `a` itself, with the view and
bytes unchanged by `ensure_exclusive`.

This proves pointer reuse only: the `allocs` given to `Reuses` is
chosen here (empty exactly when `a` was exclusive), not read from an
allocation trace, which the contracts do not yet carry (PLAN.md,
*Proof tools*), so it cannot tell this call from one that allocates and
frees a temporary. -/

theorem inPlaceUpdate {E : RuntimeEnv} {V V' : AllocView} {rd rd' : ByteReader}
    {ext : Nat → Nat} {a k r : Nat} {hdr : ObjHdr} {cap : Nat} {data : List UInt8} {y : ByteArray}
    (f : List UInt8 → List UInt8) (hV : V.WF rd) (hS : RCSoundMT V.heap ext) (hext : 1 ≤ ext a)
    (ha : V.heap a = some (hdr, .sarray cap data)) (hk : IsByteArray V.heap k y) (hka : k ≠ a)
    (h : SarrayEnsureExclusive E a V rd (.ok (r, V', rd'))) :
    ∃ hdr' cap', V'.heap r = some (hdr', .sarray cap' data) ∧
      RCBalanced V.heap (V'.heap.set r (hdr', .sarray cap' (f data))) (single a) (single r) ∧
      Uniq (V'.heap.set r (hdr', .sarray cap' (f data))) r ∧
      IsByteArray (V'.heap.set r (hdr', .sarray cap' (f data))) k y ∧
      Reuses [0] [.obj a] V.heap (some (.obj r)) (if hdr.rc = 1 then [] else [(r, 0)]) ∧
      (hdr.rc = 1 → r = a ∧ V' = V ∧ rd' = rd) ∧
      (hdr.rc ≠ 1 → (r, (copySarrayObj hdr cap data).extent) ∈ V'.blocks) ∧
      ∀ b ∈ V.blocks, V'.heap b.1 ≠ none → b ∈ V'.blocks := by
  obtain ⟨_, hbal, ⟨hdr', cap', hr, hrc, -, -⟩, hsame, hfresh, hframe, hkeep⟩ :=
    SarrayEnsureExclusive.facts hV hS hext ha h
  have hleaf : (hdr, ObjBody.sarray cap data).2.refs = [] := rfl
  obtain ⟨hkp, hdk, capk, hko, hkt, hke⟩ := hk
  -- the borrowed array survives `ensure_exclusive` unchanged
  have hk' : V'.heap k = V.heap k := by
    rcases hframe k (fun hc => hc.elim (fun hR => hka (hR.eq_of_leaf ha hleaf))
      (fun hn => by rw [hko] at hn; cases hn)) with e | e
    · exact e
    · obtain ⟨S, S', -, -, -, hfr, -⟩ := hbal
      exact absurd ((hfr k _ hko e).1.eq_of_leaf ha hleaf) hka
  have hkr : k ≠ r := by
    intro e; subst e
    by_cases h1 : hdr.rc = 1
    · exact hka (hsame h1).1
    · rw [(hfresh h1).1] at hko; cases hko
  refine ⟨hdr', cap', hr, ?_, ⟨(hdr', .sarray cap' (f data)), by simp [LeanHeap.set], hrc⟩, ?_, ?_,
    hsame, fun h1 => (hfresh h1).2.2, hkeep⟩
  · refine hbal.of_payload fun x => ?_
    by_cases hx : x = r
    · subst hx; simp [LeanHeap.set, hr, ObjBody.refs, ObjBody.fields]
    · simp [LeanHeap.set, hx]
  · exact ⟨hkp, hdk, capk, by simp [LeanHeap.set, hkr, hk', hko], hkt, hke⟩
  · intro i hi p hp hu
    simp only [List.mem_singleton] at hi; subst hi
    simp only [List.getElem?_cons_zero, Option.some.injEq, AbiVal.obj.injEq] at hp; subst hp
    obtain ⟨o, ho, h1⟩ := hu
    rw [ha] at ho; cases ho
    replace h1 : hdr.rc = 1 := h1
    exact ⟨by rw [(hsame h1).1], by simp [h1]⟩

/-! ## The array copy and the array and string `ensure_exclusive`, composed -/

/-- After `lean_ensure_exclusive_array`, the result is exclusive and the
caller's references are sound with the argument's reference replaced by
the result's: what a following in-place write needs. -/
example {E : RuntimeEnv} {V V' : AllocView} {rd rd' : ByteReader} {ext : Nat → Nat} {a r : Nat}
    {hdr : ObjHdr} {cap : Nat} {elems : List Nat} (hV : V.WF rd) (hS : RCSoundMT V.heap ext)
    (hext : 1 ≤ ext a) (ha : V.heap a = some (hdr, .array cap elems))
    (h : ArrayEnsureExclusive E a V rd (.ok (r, V', rd'))) :
    V'.WF rd' ∧ Uniq V'.heap r ∧
      RCSoundMT V'.heap (fun x => (if V.heap x = none then 0 else ext x - single a x) + single r x) ∧
      1 ≤ (fun x => (if V.heap x = none then 0 else ext x - single a x) + single r x) r := by
  obtain ⟨hW, hB, ⟨hdr', cap', hr, hrc, -⟩, -⟩ := ArrayEnsureExclusive.facts hV hS hext ha h
  refine ⟨hW, ⟨_, hr, hrc⟩, hS.of_rcBalanced hB fun x => ?_, by simp⟩
  by_cases hx : x = a
  · subst hx; simpa using hext
  · simp [single_ne hx]

/-- `lean_string_ensure_exclusive` keeps the string's bytes and length
in an exclusive result. -/
example {E : RuntimeEnv} {V V' : AllocView} {rd rd' : ByteReader} {ext : Nat → Nat} {s r : Nat}
    {hdr : ObjHdr} {cap len : Nat} {data : List UInt8} (hV : V.WF rd) (hS : RCSoundMT V.heap ext)
    (hext : 1 ≤ ext s) (hs : V.heap s = some (hdr, .string cap len data))
    (h : StringEnsureExclusive E s V rd (.ok (r, V', rd'))) :
    ∃ hdr' cap', V'.heap r = some (hdr', .string cap' len data) ∧ Uniq V'.heap r := by
  obtain ⟨-, -, ⟨hdr', cap', hr, hrc, -⟩, -⟩ := StringEnsureExclusive.facts hV hS hext hs h
  exact ⟨hdr', cap', hr, _, hr, hrc⟩

/-- The expanding copy, in its domain: the copy has the doubled
capacity `(cap + 1) * 2`, and a live object outside the argument's reach
is unchanged, on either path. -/
example {E : RuntimeEnv} {V V' : AllocView} {rd rd' : ByteReader} {ext own : Nat → Nat}
    {a r k : Nat} {ok : Obj} (hV : V.WF rd) (hpre : CopyExpandArrayPre ext own a true V)
    (hk : V.heap k = some ok) (hnk : ¬ Reachable V.heap (· = a) k)
    (h : CopyExpandArray E a true V rd (.ok (r, V', rd'))) :
    (∃ hdr cap elems, V.heap a = some (hdr, .array cap elems) ∧
      V'.heap r = some (copyArrayObj hdr ((cap + 1) * 2) elems)) ∧ V'.heap k = some ok := by
  obtain ⟨hdr, cap, elems, ha, -, hB, hr, hF, -⟩ := CopyExpandArray.facts_of_pre hV hpre h
  refine ⟨⟨hdr, cap, elems, ha, hr⟩, ?_⟩
  rcases hF k (fun hc => hc.elim hnk (by rw [hk]; simp)) with e | e
  · rw [e, hk]
  · obtain ⟨S, S', -, -, -, hfr, -⟩ := hB
    have hdc := (hfr k ok hk e).1
    refine absurd ?_ hnk
    clear hfr hk e hnk
    induction hdc with
    | root h =>
      rename_i x
      by_cases hx : x = a
      · exact .root hx
      · simp [single, hx] at h
    | child _ hb hr ih => exact .edge ih hb hr

/-- An `Array String` representation moves to the expanding copy and to
`ensure_exclusive`'s result. -/
example {E : RuntimeEnv} {V V' : AllocView} {rd rd' : ByteReader} {ext own : Nat → Nat}
    {a r : Nat} {expand : Bool} {xs : Array String} (hV : V.WF rd)
    (hpre : CopyExpandArrayPre ext own a expand V)
    (h : CopyExpandArray E a expand V rd (.ok (r, V', rd'))) (hx : IsArray V.heap a xs) :
    IsArray V'.heap r xs :=
  CopyExpandArray.isArray hV hpre h hx

example {E : RuntimeEnv} {V V' : AllocView} {rd rd' : ByteReader} {ext : Nat → Nat}
    {a r : Nat} {xs : Array (Array Nat)} (hV : V.WF rd) (hS : RCSoundMT V.heap ext)
    (hext : 1 ≤ ext a) (h : ArrayEnsureExclusive E a V rd (.ok (r, V', rd')))
    (hx : IsArray V.heap a xs) : IsArray V'.heap r xs :=
  ArrayEnsureExclusive.isArray hV hS hext h hx

/-- The copies compose: the result of an expanding copy, at count 1, has
the block record a second expanding copy's exclusive path needs. -/
example {E : RuntimeEnv} {V V' : AllocView} {rd rd' : ByteReader} {ext own : Nat → Nat}
    {a r : Nat} {expand : Bool} (hV : V.WF rd) (hpre : CopyExpandArrayPre ext own a expand V)
    (h : CopyExpandArray E a expand V rd (.ok (r, V', rd'))) :
    ∀ o, V'.heap r = some o → o.1.rc = 1 → (r, o.extent) ∈ V'.blocks := by
  obtain ⟨hdr, cap, elems, -, -, -, hr, -, -, hbl, -⟩ := CopyExpandArray.facts_of_pre hV hpre h
  intro o ho _
  rw [hr] at ho; cases ho; exact hbl

/-- Two expanding copies of an `Array String` in a row: the first copy's
result, owned by the caller, is in the second copy's domain
(`CopyExpandArray.dropPre_result`, which needs every element's block
record to survive the first copy, and the storage conditions of what
the argument reaches, which `DropPre` asks only of what the argument's
drop can free), and the representation moves through both. -/
example {E : RuntimeEnv} {V V' V'' : AllocView} {rd rd' rd'' : ByteReader} {ext own : Nat → Nat}
    {a r r₂ : Nat} {expand expand₂ : Bool} {xs : Array String} (hV : V.WF rd)
    (hpre : CopyExpandArrayPre ext own a expand V)
    (hdp : ∀ c, Reachable V.heap (· = a) c → ∀ o, V.heap c = some o →
      (rcKind o.1.rc).logical.isSome →
        AllocBacked V c o ∧ Packable c ∧ ∀ size fs, o.2 ≠ .sealed .task size fs)
    (h : CopyExpandArray E a expand V rd (.ok (r, V', rd'))) (hpk : Packable r)
    (hsize : ∀ hdr cap elems, V'.heap r = some (hdr, .array cap elems) →
      Layout.arrayDataOff + 8 * expandCap cap expand₂ < 2 ^ 64)
    (h₂ : CopyExpandArray E r expand₂ V' rd' (.ok (r₂, V'', rd''))) (hx : IsArray V.heap a xs) :
    IsArray V''.heap r₂ xs := by
  obtain ⟨hdr, cap, elems, -, hW, hB, hr, -, hrn, -⟩ := CopyExpandArray.facts_of_pre hV hpre h
  obtain ⟨-, ⟨hS, hle, hown⟩, -⟩ := id hpre
  have hS' := hS.of_rcBalanced hB fun x => by
    by_cases hx : x = a
    · subst hx; have := hle x; simp only [single_self]; omega
    · simp [single_ne hx]
  have hpre₂ : CopyExpandArrayPre _ (single r) r expand₂ V' :=
    ⟨⟨_, _, _, hr, hsize _ _ _ hr⟩, CopyExpandArray.dropPre_result hV hpre hdp h hpk
      ⟨hS', fun q => by
        by_cases hq : q = r
        · subst hq; simp [hrn]
        · simp [single_ne hq], by simp⟩⟩
  exact CopyExpandArray.isArray hW hpre₂ h₂ (CopyExpandArray.isArray hV hpre h hx)

/-- The ensure-exclusive reuse path is only in the domain for an owned
reference: a borrowed array at count 1 is outside it. -/
example (ext : Nat → Nat) (a : Nat) (V : AllocView) :
    ¬ SarrayEnsureExclusivePre ext (fun _ => 0) a V ∧
    ¬ StringEnsureExclusivePre ext (fun _ => 0) a V ∧
    ¬ ArrayEnsureExclusivePre ext (fun _ => 0) a V :=
  ⟨fun h => absurd h.1.2.2 (by simp), fun h => absurd h.1.2.2 (by simp),
    fun h => absurd h.1.2.2 (by simp)⟩

end LeanObjectModelTests
