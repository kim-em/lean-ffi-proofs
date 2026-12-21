/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.GlobalInv
import LeanObjectModelTests.Closure
import LeanObjectModelTests.BigNum
import LeanObjectModelTests.RelySkips

/-!
# The closure and big-number contracts as global steps, on small heaps

The step lemmas of `ClosureGlobal.lean` and `BigNumGlobal.lean`, with
their domains discharged on the fixtures of the closure and big-number
tests:
- `fix_args` of `snd'`'s exclusive closure (`snd_under`'s run): the
  invariant after it, the fresh closure held and the old one not, no
  entry added;
- `apply_oversat`'s retire of the identity's exclusive closure;
- the release of a shared closure whose fixed argument has a tracked
  count: a run of it (`shared_release_run`), and, for any run, the
  increment skips nothing and the invariant holds after it with the
  drop's skips alone;
- `lean_big_int_to_nat` returning its big argument: no entry, the
  reference passed on;
- a fresh number result admits no skip: the fabricated pair of
  `RelySkips`'s tests is rejected.
-/

namespace LeanObjectModelTests.ClosureGlobal

open LeanObjectModel LeanObjectModelTests LeanObjectModelTests.GlobalInv

private abbrev A : AddrProfile := .aarch64_va48

/-! ## `fix_args` of an exclusive closure -/

/-- `snd_under`'s `fix_args`: a fresh closure at 0x100 holding
`lean_box(0)`, the old closure freed. -/
theorem snd_fixArgs (E : RuntimeEnv A) (hE : E.Fresh 0x100 32) (rd : ByteReader) :
    FixArgs E 0x40 [box 0] sndView rd
      (.ok (0x100, (sndView.addObj 0x100 sndPartial).freeObj 0x40,
        writeBytes rd 0x100 sndPartial.encode)) := by
  have ho : sndView.heap 0x40 = some (⟨1, 0, 0, Layout.tagClosure⟩, .closure 0x2000 2 []) := rfl
  have he : sndPartial.extent = 32 := by decide
  have hlen : sndPartial.encode.length ≤ 32 := he ▸ Obj.encode_length_le (by decide)
  refine ⟨⟨1, 0, 0, Layout.tagClosure⟩, 0x2000, 2, [], ho, ?_, writeBytes rd 0x100 sndPartial.encode,
    ?_, ?_, ?_⟩
  · show sndView.FreshBlock E sndPartial.extent 0x100
    rw [he]
    refine ⟨by decide, hE, by decide, ?_, by simp [sndView], ?_⟩
    · intro a o h
      by_cases ha : a = 0x40
      · subst ha; rw [ho] at h; cases h; decide
      · simp only [sndView, sndClosure, LeanHeap.ofList, List.lookup] at h
        split at h
        · simp_all
        · cases h
    · intro b hb; simp only [sndView, List.mem_singleton] at hb; subst hb; decide
  · show WritesOnly rd _ 0x100 sndPartial.extent
    rw [he]; exact fun x hx => writeBytes_writesOnly rd 0x100 sndPartial.encode x (by omega)
  · show ObjAt A _ 0x100 sndPartial
    exact ObjAt.of_encode (by decide) (by decide) (by decide) (writeBytes_bytesAt _ _ _)
  · show ReleaseClosure 0x40 (sndView.addObj 0x100 sndPartial) _ _ _
    refine ⟨⟨1, 0, 0, Layout.tagClosure⟩, 0x2000, 2, [], by simp [AllocView.addObj, LeanHeap.set, ho], ?_⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    exact ⟨(⟨1, 0, 0, Layout.tagClosure⟩, .closure 0x2000 2 []), 24,
      by simp [AllocView.addObj, LeanHeap.set, ho], by simp [AllocView.addObj, sndView], rfl,
      fun _ _ => rfl⟩

/-- The owner holds the one reference to `snd'`'s closure, with nothing in
flight. -/
theorem snd_inv : GlobalInv sndView (heldOf [(0x40, 1)]) [] [] :=
  ⟨globalCount_of_check (l := sndList) (by decide), fun _ h => nomatch h⟩

/-- `fix_args` keeps the invariant: the owner then holds the fresh
closure and not the old one, and no entry is added (the old closure was
exclusive). -/
example (E : RuntimeEnv A) (hE : E.Fresh 0x100 32) (rd : ByteReader) :
    GlobalInv ((sndView.addObj 0x100 sndPartial).freeObj 0x40) (single 0x100) [] [] := by
  have hf : ([box 0].filter fun w => !decide (IsScalar w)) = [] := by decide
  obtain ⟨hdr, fn, ar, fixed, ho, -, L₂, h1, -, hG⟩ := FixArgs.globalInv snd_inv
    (fun c o hc => Obj.extent_ge (sndView_wf.1.objAt hc).2.1)
    (fun c => by
      rw [hf]
      by_cases h : c = 0x40
      · subst h; decide
      · simp [single, h])
    (fun _ _ _ => ⟨StaleOnly.nil _, fun _ h => nomatch h⟩)
    (fun hdr fn ar fixed ho h1 => by
      rw [show sndView.heap 0x40 = some (⟨1, 0, 0, Layout.tagClosure⟩, .closure 0x2000 2 []) from rfl]
        at ho
      cases ho; exact absurd rfl h1)
    (snd_fixArgs E hE rd)
  rw [show sndView.heap 0x40 = some (⟨1, 0, 0, Layout.tagClosure⟩, .closure 0x2000 2 []) from rfl]
    at ho
  cases ho
  rw [h1 rfl, hf] at hG
  have e : (fun c => heldOf [(0x40, 1)] c + single 0x100 c - List.count c [] - single 0x40 c) =
      single 0x100 := funext fun c => by
    by_cases h : c = 0x40
    · subst h; decide
    · have hb : (c == 0x40) = false := by simpa using h
      simp [heldOf, List.lookup, single, h, hb]
  rw [e] at hG; simpa using hG

/-! ## `apply_oversat`'s retire -/

/-- The identity's exclusive closure, retired before its code runs: the
invariant holds with the owner's reference consumed, no entry added. -/
example (rd : ByteReader) :
    GlobalInv (idView.retire 0x40 24) (fun c => heldOf [(0x40, 1)] c - single 0x40 c) [] [] := by
  have hG : GlobalInv idView (heldOf [(0x40, 1)]) [] [] :=
    ⟨globalCount_of_check (l := idList) (by decide), fun _ h => nomatch h⟩
  have := OverCall.globalInv_retire (rd := rd) (rd₀ := rd) (n := 24) (V₀ := idView.retire 0x40 24) hG
    (show idView.heap 0x40 = some (⟨1, 0, 0, Layout.tagClosure⟩, .closure 0x1000 1 []) from rfl) rfl
    (by decide) (StaleOnly.nil _) (fun _ h => nomatch h)
    (by simp [OverCall, idView, Obj.extent, Layout.closureObjsOff])
  have hr : (ObjBody.closure 0x1000 1 []).refs = [] := rfl
  simpa [hr] using this

/-! ## The release of a shared closure -/

/-- A shared closure at 0x100 (count 2, both references held) with one
fixed argument, the object at 0x200 (count 1, the closure's edge). -/
def sharedList : List (Nat × Obj) :=
  [(0x100, (⟨2, 0, 1, Layout.tagClosure⟩, .closure 0x1000 2 [0x200])),
    (0x200, (⟨1, 8, 0, 0⟩, .ctor [] []))]

def sharedView : AllocView := ⟨.ofList sharedList, [], [(0x100, 32), (0x200, 8)]⟩

def sharedHeld : List (Nat × Nat) := [(0x100, 2)]

theorem shared_inv : GlobalInv sharedView (heldOf sharedHeld) [] [] :=
  ⟨globalCount_of_check (l := sharedList) (by decide), fun _ h => nomatch h⟩

/-- Whatever the release's run, its increment of the fixed argument (at
the tracked count 1) skips nothing, and the invariant holds after it with
the fixed argument's reference the thread's, one of the closure's
consumed, and only the drop's skips added. -/
theorem shared_release {V' : AllocView} {rd rd' : ByteReader}
    (hr : ReleaseClosure 0x100 sharedView rd V' rd') :
    ∃ L₄, DropSkips (sharedView.heap.incEach [0x200]) V'.heap 0x100 L₄ ∧
      GlobalInv V' (fun c => heldOf sharedHeld c + [0x200].count c - single 0x100 c) L₄ [] := by
  have ho : sharedView.heap 0x100 =
      some (⟨2, 0, 1, Layout.tagClosure⟩, .closure 0x1000 2 [0x200]) := rfl
  have hrefs : (ObjBody.closure 0x1000 2 [0x200]).refs = [0x200] := by decide
  obtain ⟨o, ho', L₂, -, h2, hG⟩ := ReleaseClosure.globalInv shared_inv (by decide)
    (fun _ _ _ => ⟨StaleOnly.nil _, fun _ h => nomatch h⟩)
    (fun o ho' _ => by
      rw [ho] at ho'; cases ho'
      refine ⟨fun w hw => ?_, DropLedgerOK.nil _ _⟩
      rw [hrefs, List.mem_singleton] at hw; subst hw
      exact ⟨List.not_mem_nil, _, rfl, by unfold RcRange; decide⟩) hr
  rw [ho] at ho'; cases ho'
  obtain ⟨L₃, L₄, hI, hD, rfl⟩ := h2 (by decide)
  rw [hrefs] at hI hD hG
  have h0 : L₃ = [] := by
    refine List.eq_nil_iff_forall_not_mem.mpr fun x hx => ?_
    obtain ⟨c, rfl⟩ := hI.1 x hx
    have hc := hI.2 c
    have hpos := List.count_pos_iff.mpr hx
    by_cases h : c = 0x200
    · subst h
      have hk : incEachSkipped 1 ([0x200].count 0x200) = 0 := by decide
      rw [show sharedView.heap 0x200 = some (⟨1, 8, 0, 0⟩, .ctor [] []) from rfl] at hc
      simp only [Option.map_some, Option.getD_some] at hc
      rw [hk] at hc; omega
    · have h0 : [0x200].count c = 0 :=
        List.count_eq_zero_of_not_mem (by rw [List.mem_singleton]; exact h)
      rw [h0] at hc
      cases hH : sharedView.heap c with
      | none => rw [hH] at hc; simp at hc; omega
      | some o => rw [hH] at hc; simp [incEachSkipped] at hc; omega
  subst h0
  exact ⟨L₄, hD, by simpa using hG⟩

/-- The view after the release's increment: the fixed argument at 2. -/
def sharedInc : AllocView :=
  { sharedView with heap := fun c => (sharedView.heap c).map fun o =>
      ({ o.1 with rc := incIter o.1.rc ([0x200].count c) }, o.2) }

/-- A run of the shared release: the fixed argument incremented to 2,
then the closure dropped to 1. -/
theorem shared_release_run (rd : ByteReader) :
    ReleaseClosure 0x100 sharedView rd
      { sharedInc with heap := sharedInc.heap.setRc 0x100 1 }
      (writeBytes (writeBytes rd 0x200 (rcBytes 2)) 0x100 (rcBytes 1)) := by
  have ho : sharedView.heap 0x100 =
      some (⟨2, 0, 1, Layout.tagClosure⟩, .closure 0x1000 2 [0x200]) := rfl
  refine ⟨⟨2, 0, 1, Layout.tagClosure⟩, 0x1000, 2, [0x200], ho, ?_⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide))]
  have hrefs : (ObjBody.closure 0x1000 2 [0x200]).refs = [0x200] := by decide
  rw [hrefs]
  refine ⟨sharedInc, writeBytes rd 0x200 (rcBytes 2), ⟨rfl, fun x hx => ?_, fun c o hc hne => ?_⟩, ?_⟩
  · exact writeBytes_writesOnly rd 0x200 (rcBytes 2) x
      (by have := hx 0x200 (⟨1, 8, 0, 0⟩, .ctor [] []) rfl (by decide); simpa [rcBytes] using this)
  · by_cases h : c = 0x200
    · subst h
      rw [show sharedView.heap 0x200 = some (⟨1, 8, 0, 0⟩, .ctor [] []) from rfl] at hc
      cases hc; exact writeBytes_bytesAt _ _ _
    · have h0 : [0x200].count c = 0 :=
        List.count_eq_zero_of_not_mem (by rw [List.mem_singleton]; exact h)
      rw [h0] at hne; exact absurd rfl hne
  · have h1 : sharedInc.heap 0x100 =
        some (⟨2, 0, 1, Layout.tagClosure⟩, .closure 0x1000 2 [0x200]) := by
      simp [sharedInc, ho, incIter]
    refine ⟨_, h1, ?_⟩
    simp only [decRef_st (show (1 : Int) < 2 by decide)]
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide))]
    exact ⟨_, h1, rfl, fun x hx => writeBytes_writesOnly _ 0x100 (rcBytes 1) x
      (by simpa [rcBytes] using hx), writeBytes_bytesAt _ _ _⟩

/-- The shared release has a run, so `shared_release`'s conclusion is
reached. -/
example (rd : ByteReader) : ∃ V' rd', ReleaseClosure 0x100 sharedView rd V' rd' ∧
    ∃ L₄, DropSkips (sharedView.heap.incEach [0x200]) V'.heap 0x100 L₄ ∧
      GlobalInv V' (fun c => heldOf sharedHeld c + [0x200].count c - single 0x100 c) L₄ [] :=
  ⟨_, _, shared_release_run rd, shared_release (shared_release_run rd)⟩

/-! ## A big-number conversion -/

/-- `lean_big_int_to_nat` returning `2 ^ 64` (`bigIntToNat_satisfiable`):
no entry added, the reference passed on to the result. -/
example (rd : ByteReader) :
    GlobalInv (ownedView int64Obj) (heldOf [(0x40, 1)]) [] [] := by
  have hG : GlobalInv (ownedView int64Obj) (heldOf [(0x40, 1)]) [] [] :=
    ⟨globalCount_of_check (l := [(0x40, int64Obj)]) (by decide), fun _ h => nomatch h⟩
  obtain ⟨L₂, -, h2, hG'⟩ := BigIntToNat.globalInv hG (by decide) (by decide) (fun _ _ _ => DropLedgerOK.nil _ _)
    (bigIntToNat_satisfiable rd).1
  obtain ⟨-, rfl⟩ := h2 (by decide)
  have e : (fun c => heldOf [(0x40, 1)] c + (if IsScalar 0x40 then 0 else single 0x40 c) -
      single 0x40 c) = heldOf [(0x40, 1)] := funext fun c => by
    simp only [show ¬ IsScalar 0x40 by decide, ite_false, Nat.add_sub_cancel]
  rw [e] at hG'; simpa using hG'

/-- A fresh result's skips: none. `BigResult.globalInv`'s `IncEachSkips`
on `[r]`, for an `r` with no object before, rejects every nonempty list,
the fabricated pair among them. -/
example (H : LeanHeap) (r : Nat) (hr : H r = none) :
    ¬ IncEachSkips H [r] (LeanObjectModelTests.RelySkips.fake r) := fun h =>
  LeanObjectModelTests.RelySkips.fake_ne_nil r (IncEachSkips.of_none hr h)

end LeanObjectModelTests.ClosureGlobal
