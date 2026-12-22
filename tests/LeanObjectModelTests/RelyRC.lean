/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.GlobalInv

/-!
# Other threads' RC steps as interference, on a small heap

Non-vacuity of `EnvRC` and of `Interleaved.reads_valueAt`'s hypotheses:
a call holding one reference to a shared `UInt64` box reads it while
another thread commits a pending drop, acquires a reference and commits
its increment. Every step is an `EnvRC` step (global invariant, headroom
bound, the call's protection), the run is a `Rely` run, and a reader of
the box's footprint (the safe-publication premise) sees `7` at the end;
the box stays multi-threaded with at least the call's reference. This
is non-vacuity of the heap-level statement: `EnvRC` takes each step's RC
state afresh, and a separate example shows the states chain through the
global invariant's step lemmas.
-/

namespace LeanObjectModelTests.RelyRC

open LeanObjectModel LeanObjectModelTests.GlobalInv

/-- The address profile these tests are stated at: `aarch64_va48`, whose
top (`2 ^ 48`) is the bound the tests were written against. -/
private abbrev A : AddrProfile := .aarch64_va48

/-- A box of `7` at `0x40`, with the multi-threaded count `rc`. -/
def box (rc : Int) : Obj := (⟨rc, 16, 0, 0⟩, .ctor [] (leBytes 8 7))

def l (rc : Int) : List (Nat × Obj) := [(0x40, box rc)]

/-- The heap at entry: the count is `-3`, three references: the call's,
another thread's, and one the other thread has released whose add of 1
is pending. -/
abbrev H₀ : LeanHeap := .ofList (l (-3))

/-- The call holds one reference. -/
def hc : Nat → Nat := heldOf [(0x40, 1)]

theorem setRc_l (rc rc' : Int) : (LeanHeap.ofList (l rc)).setRc 0x40 rc' = .ofList (l rc') := by
  funext a
  by_cases h : a = 0x40
  · subst h; simp [LeanHeap.setRc, LeanHeap.ofList, l, box]
  · have hb : (a == 0x40) = false := beq_false_of_ne h
    simp [LeanHeap.setRc, LeanHeap.ofList, l, h, List.lookup, hb]

theorem mem_l {rc : Int} {a : Nat} {o : Obj} (h : LeanHeap.ofList (l rc) a = some o) :
    a = 0x40 ∧ o = box rc := by
  by_cases ha : a = 0x40
  · subst ha; simp [LeanHeap.ofList, l] at h; exact ⟨rfl, h.symm⟩
  · have hb : (a == 0x40) = false := beq_false_of_ne ha
    simp [LeanHeap.ofList, l, List.lookup, hb] at h

/-- What the call reads: the box, and nothing else. -/
theorem footprint {a : Nat} (h : Footprint H₀ 0x40 a) : a = 0x40 := by
  induction h with
  | root h => exact h.1
  | edge _ ho hb ih =>
    subst ih
    simp [LeanHeap.ofList, l, box] at ho
    subst ho
    simp [ObjBody.refs, ObjBody.fields] at hb

theorem protects (rc : Int) (held : List (Nat × Nat)) (L : List InFlight)
    (h : 1 + acquiring L 0x40 + staleTo L 0x40 + resetDown L 0x40 ≤
      heldOf held 0x40 + L.count (.skippedDrop 0x40) + L.count (.ghost 0x40) + resetUp L 0x40)
    {a : Nat} {o : Obj}
    (ha : Footprint H₀ 0x40 a) (_ : LeanHeap.ofList (l rc) a = some o) :
    a ∉ ([] : List Nat) ∧ (o.1.rc = 0 ∨ Protects (.ofList (l rc)) (heldOf held) hc L a) := by
  obtain rfl := footprint ha
  refine ⟨by simp, Or.inr ⟨[0x40], ⟨by simp, fun b hb => ?_⟩, ?_⟩⟩
  · exact (mem_l (Option.isSome_iff_exists.mp hb).choose_spec).1 ▸ List.mem_singleton_self _
  · have : edgesFrom (LeanHeap.ofList (l rc)) [0x40] 0x40 = 0 := by
      simp [edgesFrom, LeanHeap.ofList, l, box, ObjBody.refs, ObjBody.fields]
    rw [this]; simpa [hc, heldOf] using h

/-- The other thread's pending drop commits: `-3` becomes `-2`. -/
theorem step₁ : EnvRC (Footprint H₀ 0x40) hc H₀ (.ofList (l (-2))) := by
  refine ⟨heldOf [(0x40, 2)], [.decPending 0x40], [], globalCount_of_check (by decide),
    fun a o ha haD hrc hst => ?_, fun a o ha ho => protects _ _ _ (by decide) ha ho, ?_⟩
  · obtain ⟨rfl, rfl⟩ := mem_l ha
    exact ⟨by decide, fun h => by revert h; decide⟩
  · have e : (box (-3)).1.rc + 1 = -2 := by decide
    rw [← setRc_l (-3) (-2), ← e]
    exact .commitDec (H := LeanHeap.ofList (l (-3))) (a := 0x40) (L₀ := []) (o := box (-3)) (.refl _) rfl
      (by decide) (by decide)

/-- It acquires a reference: held from its check, its atomic add pending.
No count is written. The step starts from the state before the
acquisition: two references held, nothing in flight. -/
theorem step₂ : EnvRC (Footprint H₀ 0x40) hc (.ofList (l (-2))) (.ofList (l (-2))) := by
  refine ⟨heldOf [(0x40, 2)], [], [], globalCount_of_check (by decide),
    fun a o ha haD hrc hst => ?_, fun a o ha ho => protects _ _ _ (by decide) ha ho, .noWrite⟩
  obtain ⟨rfl, rfl⟩ := mem_l ha
  exact ⟨by decide, fun h => by revert h; decide⟩

/-- Its increment commits, one atomic add (`fetch_sub` of 1): `-2`
becomes `-3`. -/
theorem step₃ : EnvRC (Footprint H₀ 0x40) hc (.ofList (l (-2))) H₀ := by
  refine ⟨heldOf [(0x40, 3)], [] ++ List.replicate 1 (.incPending 0x40), [],
    globalCount_of_check (by decide), fun a o ha haD hrc hst => ?_,
    fun a o ha ho => protects _ _ _ (by decide) ha ho, ?_⟩
  · obtain ⟨rfl, rfl⟩ := mem_l ha
    exact ⟨by decide, fun h => by revert h; decide⟩
  · have e : wrap32 ((box (-2)).1.rc - (1 : Nat)) = -3 := by decide
    show RCEnvStep _ _ _ (LeanHeap.ofList (l (-3)))
    rw [← setRc_l (-2) (-3), ← e]
    exact .commitInc (H := LeanHeap.ofList (l (-2))) (a := 0x40) (L₀ := []) (o := box (-2)) (.refl _) rfl (by decide)
      (by decide) (by decide)

/-- The run: the drop commits, the call reads, the other thread acquires
and commits its increment. -/
theorem run : Interleaved (fun H₁ H₂ => H₂ = H₁) (EnvRC (Footprint H₀ 0x40) hc) H₀ H₀ :=
  .env step₁ (.own rfl (.env step₂ (.env step₃ (.done _))))

/-- The safe-publication premise, satisfied: a reader holding the box's
tag byte and payload. -/
def view : ByteReader := fun x =>
  if x = 0x47 then some 0 else if 0x48 ≤ x ∧ x < 0x50 then (leBytes 8 7)[x - 0x48]? else none

theorem footOf₀ : H₀.footOf 0x40 = H₀ := by
  funext a
  unfold LeanHeap.footOf
  by_cases h : a = 0x40
  · subst h
    have hf : Footprint H₀ 0x40 0x40 := Reachable.root ⟨rfl, by decide⟩
    simp [hf]
  · have : H₀ a = none := by
      cases hH : H₀ a with
      | none => rfl
      | some o => exact absurd (mem_l hH).1 h
    split <;> simp [this]

theorem published : SafelyPublished A H₀ 0x40 view := by
  unfold SafelyPublished; rw [footOf₀]
  exact EncodesViewList.toView (S := [0x40]) (by decide) (by decide) fun _ h => .inl (by simp [h])

theorem boxed₀ : LeanRepr.boxed H₀ (7 : UInt64) 0x40 :=
  ⟨by decide, (box (-3)).1, rfl, rfl, rfl⟩

/-- The theorem applies: the call reads `7`, and the box stays
multi-threaded, not exclusive, with its reference. -/
example : ValueAt A view 0x40 (7 : UInt64) ∧ LeanRepr.boxed H₀ (7 : UInt64) 0x40 ∧
    (box (-3)).1.rc < 0 ∧ (box (-3)).1.rc ≠ 1 ∧ (hc 0x40 : Int) ≤ -(box (-3)).1.rc := by
  obtain ⟨hv, hb, hk⟩ := Interleaved.reads_valueAt run boxed₀ published
  obtain ⟨h1, h2, h3⟩ := hk (by decide) _ _ rfl rfl (by decide) (by decide)
  exact ⟨hv, hb, h1, h2, h3 (by decide)⟩

/-- The ledgers the steps' witnesses use are the ones the global
invariant's step lemmas carry: the drop's commit (`commitDec_mt`) from
the entry state, then the acquisition (`acquire`), give the state the
increment's commit starts from (`EnvRC` itself chooses each step's state
afresh). -/
example : GlobalCount (.ofList (l (-2))) (fun c => heldOf [(0x40, 2)] c + if c = 0x40 then 1 else 0)
    ([] ++ List.replicate 1 (.incPending 0x40)) [] := by
  have h1 := (globalCount_of_check (l := l (-3)) (hl := [(0x40, 2)]) (L := [.decPending 0x40])
    (D := []) (by decide)).commitDec_mt (L := []) (o := box (-3)) rfl (by decide) (by decide)
  have e : (box (-3)).1.rc + 1 = -2 := by decide
  rw [e, setRc_l] at h1
  exact h1.acquire (by simp) rfl 1 (.incPending 0x40) rfl rfl rfl

/-- And each step is a `Rely` step, the intermediate heap included. -/
example : Rely (Footprint H₀ 0x40) hc H₀ (.ofList (l (-2))) := step₁.rely

end LeanObjectModelTests.RelyRC
