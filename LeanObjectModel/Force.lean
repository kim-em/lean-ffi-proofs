/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.Closure

/-!
# Forcing a thunk, and waiting on a completed task (milestone 5)

`lean_thunk_get(t)` (lean.h:1744-1748, inline) returns `m_value` when it
is set (`ThunkGet`, in `Closure.lean`) and otherwise calls
`lean_thunk_get_core(t)` (v4.38.0-rc1, object.cpp:550-584), which:
1. exchanges `m_closure` (offset 16) with null;
2. when the closure `c` it took is not null, notes whether `t` is shared
   (`!is_unshared(t)`, object.cpp:545-548: `m_rc > 0 || m_rc <=
   LEAN_RC_STUCK_ST`), calls `lean_apply_1(c, lean_box(0))`, which
   consumes `c` (the reference the thunk held, now the call's), calls
   `mark_mt(r)` on the result when `t` is shared after the call, stores
   `r` in `m_value` (offset 8), handing it the call's reference, and
   returns `r` borrowed;
3. when `c` is null, spins until another thread (or an enclosing
   evaluation of the same thunk) sets `m_value`.

`ThunkForce` is the contract of step 2 for a thunk that stays owned by
one thread (`Unshared`, before and after the call): the single-threaded
forcing path. `ThunkForcePre` is its domain: in a view consistent with
the bytes, an unforced thunk with a
closure, of any count, whose application is within `ApplyPre` once
the thunk's slot is cleared (the reference to `c` passing from the heap
to the invocation), and whose every return leaves the thunk in place,
still unforced, with its tag, `m_other` and an unshared count, and
returns a non-null value. Outside it, and so outside every contract
here:
- forcing an unforced thunk shared between threads (multi-threaded or
  persistent count, before or after the call; a forced shared thunk is
  `ThunkGet`'s, in `ThunkGetAnyPre`): its forcing calls `mark_mt` on the result
  and, if another thread forces it concurrently, step 3 waits for that
  thread to publish `m_value`, which changes an owning heap edge, not an
  RC field; this needs the interference model's rely for thunks (`Rely`
  excludes forcing a protected thunk) and a progress premise for the
  other thread (PLAN.md, *Runtime contracts*, the
  `lean_apply_*`/`lean_thunk_get_core`/`lean_task_get` row);
- step 3 in one thread (re-entrant forcing of a thunk from its own
  closure), which spins forever;
- a thunk closure that is not saturated by one argument (`ApplyPre`).

`ThunkGetAny` is `lean_thunk_get` on either kind, `ThunkGetOwn`
`lean_thunk_get_own` (lean.h:1751-1755, `Thunk.get`), which increments
the result.

`IoWait` is `lean_io_wait(t)` (io.cpp:1667-1669), that is
`lean_task_get_own(t)` (lean.h:1800-1805: `lean_task_get`, `lean_inc` of
the value, `lean_dec` of the task), on a completed task, and only when
that drop does not delete the task (`DropPre` excludes task deletion).
Waiting on a pending task (`task_manager::wait_for`) is outside every
domain: an encoded task is a completed one (`m_imp` null), and a pending
task completes when another thread writes its `m_value`, which needs
the same rely and progress premise, for the task manager's workers.
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile}

/-- `is_unshared` (object.cpp:545-548): a single-threaded count, or one
overflowed from a single-threaded count (`LEAN_RC_STUCK_ST` and below).
Multi-threaded, sticky and persistent (0) counts are shared. -/
def Unshared (rc : Int) : Prop := 0 < rc ∨ rc ≤ Layout.rcStuckSt

instance (rc : Int) : Decidable (Unshared rc) := inferInstanceAs (Decidable (_ ∨ _))

/-- The view with the thunk at `t` given the header `hdr`, struct size
`size`, value slot `v` and closure slot `c`. -/
def AllocView.setThunk (V : AllocView) (t : Nat) (hdr : ObjHdr) (size v c : Nat) : AllocView :=
  { V with heap := V.heap.set t (hdr, .sealed .thunk size [v, c]) }

/-- Clearing a thunk's closure slot (`m_closure`, offset 16) keeps the
view consistent: the thunk's other bytes are unchanged and its slots now
read the value and null. -/
theorem AllocView.WF.clearThunkSlot {V : AllocView} {rd rd₁ : ByteReader} {t : Nat} {hdr : ObjHdr}
    {size v c : Nat} (hV : V.WF A rd) (ht : V.heap t = some (hdr, .sealed .thunk size [v, c]))
    (hw : WritesOnly rd rd₁ (t + 16) 8) (hz : WordAt rd₁ (t + 16) 0) :
    (V.setThunk t hdr size v 0).WF A rd₁ := by
  obtain ⟨haddr, hwf, hhdr, hbody⟩ := hV.1.objAt ht
  have hsz : size = 24 := hwf.2.2.2.2.2.2.2.2.1
  subst hsz
  have hag : Agree rd rd₁ t 16 := fun x _ hx => hw x (.inl (by omega))
  have hwo : WritesOnly rd rd₁ t (Obj.extent (hdr, .sealed .thunk 24 [v, c])) := fun x hx =>
    hw x (by simp only [Obj.extent] at hx; omega)
  refine hV.replace ht rfl hwo ⟨haddr, ?_, ?_, ?_⟩ (fun r hr => ?_)
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hwf
    refine ⟨h1, h2, h3, h4, h5, fun w hw' => ?_, h7⟩
    simp only [ObjBody.fields, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl
    · exact h6 _ (by simp [ObjBody.fields])
    · simp [addrSpace]
  · exact BytesAt.frame hag (Nat.le_refl _) (by simp [hdrBytes, rcBytes, leBytes]) hhdr
  · have hb : WordsAt rd (t + 8) [v, c] := hbody
    simp only [BodyAt, WordsAt, wordBytes, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hb ⊢
    rw [BytesAt.append] at hb ⊢
    refine ⟨BytesAt.frame hag (by omega) (by simp [leBytes]) hb.1, ?_⟩
    have : t + 8 + (leBytes 8 v).length = t + 16 := by simp [leBytes]
    rw [this]; exact hz
  · have : r ∈ (ObjBody.sealed .thunk 24 [v, c]).refs := by
      simp only [ObjBody.refs, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      rcases hr with ⟨rfl | rfl, h⟩
      · exact ⟨.inl rfl, h⟩
      · simp at h
    exact hV.1.2.1 t _ ht r this

/-! ## Forcing -/

/-- `lean_thunk_get_core(t)` (object.cpp:550-584) on an unforced thunk
whose closure slot holds `c`, on the single-threaded path: `m_closure`
is cleared (the reference to `c` passes to the invocation), then
`lean_apply_1(c, lean_box(0))` runs with the thunk unforced and
closure-less; on a return `r`, the thunk's `m_value` becomes `r` (the
call's reference to `r` passes to the thunk) and `r` is returned,
borrowed. The thunk's header is the one the call leaves (its count may
have changed while the code ran). -/
def ThunkForce (S : CodeSpecs) (E : RuntimeEnv A) (t : Nat) (V : AllocView) (rd : ByteReader)
    (out : Outcome (Nat × AllocView × ByteReader)) : Prop :=
  ∃ hdr size c, V.heap t = some (hdr, .sealed .thunk size [0, c]) ∧ c ≠ 0 ∧
    ∃ rd₁, WritesOnly rd rd₁ (t + 16) 8 ∧ WordAt rd₁ (t + 16) 0 ∧
      match out with
      | .abort => Apply1 S E c (box 0) (V.setThunk t hdr size 0 0) rd₁ .abort
      | .ok (r, V', rd') => ∃ V₂ rd₂ hdr₂,
          Apply1 S E c (box 0) (V.setThunk t hdr size 0 0) rd₁ (.ok (r, V₂, rd₂)) ∧
          V₂.heap t = some (hdr₂, .sealed .thunk size [0, 0]) ∧
          V' = V₂.setThunk t hdr₂ size r 0 ∧ WritesOnly rd₂ rd' (t + 8) 8 ∧ WordAt rd' (t + 8) r

/-- `ThunkForce`'s domain: in a view consistent with the bytes (so the
closure slot `lean_thunk_get_core` exchanges holds `c`), an unforced
thunk with a closure `c`, owned by
one thread (`Unshared`), the closure of any count (`ReleaseClosure.entryOK`
proves from `ApplyPre`'s caller entry state, `ApplyPre.entryOK`, that
the release a return makes keeps what its captures reach), held by a reference outside the heap that the
application is not given (`1 ≤ ext t`; the application owns only `c`,
and `c` does not reach the thunk), so that the code, which meets the
runtime effect contract a call would (PLAN.md, the closure-argument
premise), cannot drop the thunk's last reference and free it while it
runs; such that, after its closure slot is cleared,
`lean_apply_1(c, lean_box(0))` is in `ApplyPre` (the reference to `c`
that the thunk held now the invocation's, owned), and every return of it
is non-null and leaves the thunk where it was, unforced, with its tag
and `m_other`, and owned by one thread, so that the runtime neither
calls `mark_mt` on the result nor waits.

The contracts describe the ends of a call. A code that forces the same
thunk again (re-entrant forcing) spins in `lean_thunk_get_core`'s wait
loop and has no end, so `ThunkForce` claims nothing for it; it is a code
outside the closure-argument premise (PLAN.md: a closure's application
forces no unforced thunk), and a consumer relying on termination needs
that premise. -/
def ThunkForcePre (S : CodeSpecs) (E : RuntimeEnv A) (ext own : Nat → Nat) (t : Nat) (V : AllocView)
    (rd : ByteReader) : Prop :=
  V.WF A rd ∧ ∃ hdr size c, V.heap t = some (hdr, .sealed .thunk size [0, c]) ∧ c ≠ 0 ∧ Unshared hdr.rc ∧
    1 ≤ ext t ∧ (∀ q, Reachable V.heap (· = c) q → q ≠ t) ∧
    ∀ rd₁, WritesOnly rd rd₁ (t + 16) 8 → WordAt rd₁ (t + 16) 0 →
      ApplyPre A S (fun q => ext q + single c q) (fun q => own q + single c q) c [box 0]
        (V.setThunk t hdr size 0 0) rd₁ ∧
      ∀ r V₂ rd₂, Apply1 S E c (box 0) (V.setThunk t hdr size 0 0) rd₁ (.ok (r, V₂, rd₂)) →
        r ≠ 0 ∧ ∃ hdr₂, V₂.heap t = some (hdr₂, .sealed .thunk size [0, 0]) ∧
          hdr₂.tag = hdr.tag ∧ hdr₂.other = hdr.other ∧ Unshared hdr₂.rc

/-- `lean_thunk_get(t)` (lean.h:1744-1748): the value of a forced thunk,
or the forcing of an unforced one. -/
def ThunkGetAny (S : CodeSpecs) (E : RuntimeEnv A) (t : Nat) (V : AllocView) (rd : ByteReader)
    (out : Outcome (Nat × AllocView × ByteReader)) : Prop :=
  ∃ hdr size v c, V.heap t = some (hdr, .sealed .thunk size [v, c]) ∧
    if v = 0 then ThunkForce S E t V rd out else ThunkGet t V rd out

/-- `lean_thunk_get`'s domain: a forced thunk, or one in `ThunkForce`'s. -/
def ThunkGetAnyPre (S : CodeSpecs) (E : RuntimeEnv A) (ext own : Nat → Nat) (t : Nat)
    (V : AllocView) (rd : ByteReader) : Prop :=
  ThunkGetPre t V ∨ ThunkForcePre S E ext own t V rd

/-- `lean_thunk_get_own(t)` (lean.h:1751-1755, `Thunk.get`):
`lean_thunk_get`, then `lean_inc` of the result, which is returned
owned. -/
def ThunkGetOwn (S : CodeSpecs) (E : RuntimeEnv A) (t : Nat) (V : AllocView) (rd : ByteReader) :
    Outcome (Nat × AllocView × ByteReader) → Prop
  | .abort => ThunkGetAny S E t V rd .abort
  | .ok (r, V', rd') => ∃ V₁ rd₁, ThunkGetAny S E t V rd (.ok (r, V₁, rd₁)) ∧
      Inc r V₁ rd₁ (.ok (V', rd'))

/-- An unforced thunk at `w` whose closure represents `g : Unit → α`
(`IsFun` under the environment with no globals, whose code so declares
none: `ThunkForcePre`'s caller has none). Its
value, once forced, represents `g ()`. This is a
representation, shape-local like `IsFun`: nothing here constrains a
count, the thunk's or its closure's. `ThunkForcePre` is what excludes a
shared thunk from the forcing domain. -/
def IsUnforcedThunk (E : RuntimeEnv A) {α : Type} [LeanRepr α] (S : CodeSpecs) (H : LeanHeap) (w : Nat)
    (g : Unit → α) : Prop :=
  IsObjPtr w ∧ ∃ hdr size c, H w = some (hdr, .sealed .thunk size [0, c]) ∧
    hdr.tag = Layout.tagThunk ∧ IsFun E S .none H c g

/-! ## Waiting on a completed task -/

/-- `lean_io_wait(t)` (io.cpp:1667-1669), `lean_task_get_own(t)`
(lean.h:1800-1805), on a completed task: its value `v`, incremented and
returned owned, then the task's reference dropped. -/
def IoWait (t : Nat) (V : AllocView) (rd : ByteReader) :
    Outcome (Nat × AllocView × ByteReader) → Prop
  | .abort => False
  | .ok (r, V', rd') => ∃ V₁ rd₁ V₂ rd₂, TaskGet t V rd (.ok (r, V₁, rd₁)) ∧
      Inc r V₁ rd₁ (.ok (V₂, rd₂)) ∧ DecRef t V₂ rd₂ (.ok (V', rd'))

/-- `IoWait`'s domain: the invocation owns its reference to a completed
task, whose value is a live object (or a tagged scalar) other than the
task, and whose count the drop leaves without deleting the task. -/
def IoWaitPre (ext own : Nat → Nat) (t : Nat) (V : AllocView) : Prop :=
  OwnsRef V ext own t ∧ ∃ hdr size v, V.heap t = some (hdr, .sealed .task size [v]) ∧ v ≠ 0 ∧
    v ≠ t ∧ (¬ IsScalar v → (V.heap v).isSome) ∧ (decRef hdr.rc).isSome

/-! ## Facts -/

/-- A tagged scalar's footprint is empty. -/
theorem Footprint.not_isScalar {H : LeanHeap} {w a : Nat} (h : Footprint H w a) : ¬ IsScalar w := by
  induction h with
  | root h => exact h.1 ▸ h.2
  | edge _ _ _ ih => exact ih

theorem AllocView.setThunk_heap_self (V : AllocView) (t : Nat) (hdr : ObjHdr) (size v c : Nat) :
    (V.setThunk t hdr size v c).heap t = some (hdr, .sealed .thunk size [v, c]) := by
  simp [AllocView.setThunk, LeanHeap.set]

theorem AllocView.setThunk_heap_ne (V : AllocView) {t a : Nat} (hdr : ObjHdr) (size v c : Nat)
    (h : a ≠ t) : (V.setThunk t hdr size v c).heap a = V.heap a := by
  simp [AllocView.setThunk, LeanHeap.set, h]

/-- Storing a forced thunk's value changes no object a local
representation that avoids the thunk reads. -/
theorem AllocView.setThunk_boxed {α : Type} [LeanRepr α] [LeanRepr.Local α] {V : AllocView}
    {t : Nat} {hdr : ObjHdr} {size v c w : Nat} {x : α} (hfp : ∀ a, Footprint V.heap w a → a ≠ t)
    (hx : LeanRepr.boxed V.heap x w) : LeanRepr.boxed (V.setThunk t hdr size v c).heap x w :=
  LeanRepr.Local.frame (fun a ha => by
    simp [SameShape, AllocView.setThunk_heap_ne V hdr size v c (hfp a ha)]) hx

/-- Forcing an unforced thunk whose closure represents `g` returns a
representation of `g ()` (in the state the closure's code returns), and
leaves the thunk forced with that value. When the value's footprint
avoids the thunk (as it does unless the value reaches the thunk
itself), it still represents `g ()` once stored, and the thunk is
forced to it. -/
theorem thunkForce_correct {α : Type} [LeanRepr α] [LeanRepr.Local α] {S : CodeSpecs}
    {E : RuntimeEnv A} {ext own : Nat → Nat} {V V' : AllocView} {rd rd' : ByteReader} {t r : Nat}
    {g : Unit → α} (ht : IsUnforcedThunk E S V.heap t g) (hpre : ThunkForcePre S E ext own t V rd)
    (h : ThunkForce S E t V rd (.ok (r, V', rd'))) :
    ∃ (V₂ : AllocView) (hdr₂ : ObjHdr) (size : Nat), V' = V₂.setThunk t hdr₂ size r 0 ∧
      V₂.heap t = some (hdr₂, .sealed .thunk size [0, 0]) ∧ LeanRepr.boxed V₂.heap (g ()) r ∧
      ((∀ a, Footprint V₂.heap r a → a ≠ t) →
        LeanRepr.boxed V'.heap (g ()) r ∧ IsForcedThunk V'.heap t (g ())) := by
  obtain ⟨hp, hdr, size, c, hth, htag, hf⟩ := ht
  obtain ⟨hdr', size', c', hth', -, rd₁, hw1, hz1, V₂, rd₂, hdr₂, happ, ht2, rfl, -, -⟩ := h
  rw [hth] at hth'; cases hth'
  obtain ⟨-, hdrp, sizep, cp, hthp, -, -, -, hpre', hpre⟩ := hpre
  rw [hth] at hthp; cases hthp
  obtain ⟨hr0, hdr₃, ht3, htag3, -, -⟩ := (hpre rd₁ hw1 hz1).2 r V₂ rd₂ happ
  rw [ht2] at ht3; cases ht3
  have hct : c ≠ t := by
    intro e; subst e
    obtain ⟨-, hdrc, fn, fixed, spec, Cap, hΓr, hc, -⟩ := hf.unfold
    rw [hth] at hc; cases hc
  have hc0 := AllocView.setThunk_heap_ne V hdr size 0 0 hct
  have hf' : IsFun E S .none (V.setThunk t hdr size 0 0).heap c g :=
    IsFun.frame (fun a ha => by
      have hat : a ≠ t := hpre' a (Reachable.mono_roots (fun x hx => hx.1) ha)
      simp [SameShape, AllocView.setThunk_heap_ne V hdr size 0 0 hat]) hf
  have hx : LeanRepr.boxed V₂.heap (g ()) r := by
    exact apply1_correct (α := Unit) hf' trivial rfl (hpre rd₁ hw1 hz1).1 happ
  refine ⟨V₂, hdr₂, size, rfl, ht2, hx, fun hfp => ?_⟩
  have hx' := AllocView.setThunk_boxed (hdr := hdr₂) (size := size) (v := r) (c := 0) hfp hx
  exact ⟨hx', hp, hdr₂, size, r, 0, AllocView.setThunk_heap_self _ _ _ _ _ _, htag3.trans htag,
    hr0, hx'⟩

/-- `lean_thunk_get` on a thunk that is forced to `g ()`, or unforced
with a closure representing `g` and in `ThunkForce`'s domain, returns a
representation of `g ()`, in the state the forcing leaves before the
value is stored (`V` itself for a forced thunk); and, when the value's
footprint avoids the thunk, after it too, with the thunk forced to
`g ()`. -/
theorem thunkGetAny_correct {α : Type} [LeanRepr α] [LeanRepr.Local α] {S : CodeSpecs}
    {E : RuntimeEnv A} {ext own : Nat → Nat} {V V' : AllocView} {rd rd' : ByteReader} {t r : Nat}
    {g : Unit → α}
    (ht : IsForcedThunk V.heap t (g ()) ∨ (IsUnforcedThunk E S V.heap t g ∧ ThunkForcePre S E ext own t V rd))
    (h : ThunkGetAny S E t V rd (.ok (r, V', rd'))) :
    ∃ V₂ : AllocView, LeanRepr.boxed V₂.heap (g ()) r ∧
      ((∀ a, Footprint V₂.heap r a → a ≠ t) →
        LeanRepr.boxed V'.heap (g ()) r ∧ IsForcedThunk V'.heap t (g ())) := by
  obtain ⟨hdr, size, v, c, hth, h⟩ := h
  rcases ht with ht | ⟨ht, hpre⟩
  · obtain ⟨-, hdr', size', v', c', hth', -, hv, -⟩ := id ht
    rw [hth] at hth'; cases hth'
    rw [ite_eq_right_of_eq_false _ _ (eq_false hv)] at h
    obtain ⟨hx, rfl, rfl⟩ := thunkGet_correct ht h
    exact ⟨_, hx, fun _ => ⟨hx, ht⟩⟩
  · obtain ⟨-, hdr', size', c', hth', -⟩ := id ht
    rw [hth] at hth'; cases hth'
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)] at h
    obtain ⟨V₂, -, -, -, -, hx, hfin⟩ := thunkForce_correct ht hpre h
    exact ⟨V₂, hx, hfin⟩

/-- An increment changes only a count. -/
theorem Inc.sameShape {w : Nat} {V V' : AllocView} {rd rd' : ByteReader}
    (h : Inc w V rd (.ok (V', rd'))) (a : Nat) : SameShape V.heap V'.heap a := by
  simp only [Inc] at h
  split at h
  · obtain ⟨rfl, -⟩ := h; rfl
  · obtain ⟨o, -, rfl, -, -⟩ := h
    simp only [SameShape, LeanHeap.setRc]; split
    · subst a; cases V.heap w <;> rfl
    · rfl

/-- `lean_io_wait` on a completed task whose value represents `x`
returns that representation, owned, after the increment and the drop,
which change only counts. -/
theorem ioWait_correct {α : Type} [LeanRepr α] [LeanRepr.Local α] {ext own : Nat → Nat}
    {V V' : AllocView} {rd rd' : ByteReader} {t r : Nat} {x : α} (ht : IsCompletedTask V.heap t x)
    (hpre : IoWaitPre ext own t V) (h : IoWait t V rd (.ok (r, V', rd'))) :
    LeanRepr.boxed V'.heap x r ∧ r ≠ 0 ∧ ∀ a, SameShape V.heap V'.heap a := by
  obtain ⟨V₁, rd₁, V₂, rd₂, hget, hinc, hdec⟩ := h
  obtain ⟨-, hdr, size, v, hth, -, hv0, -⟩ := id ht
  obtain ⟨hx, rfl, rfl⟩ := taskGet_correct ht hget
  obtain ⟨hdr', size', hth', hr0, -, -⟩ := hget
  rw [hth] at hth'; cases hth'
  obtain ⟨-, hdrp, sizep, vp, hthp, -, hvt, -, hdr0⟩ := hpre
  rw [hth] at hthp; cases hthp
  have hs1 := Inc.sameShape hinc
  -- the increment does not touch the task: its count is still `hdr.rc`
  have ht2 : V₂.heap t = some (hdr, .sealed .task size [r]) := by
    simp only [Inc] at hinc
    split at hinc
    · obtain ⟨rfl, -⟩ := hinc; exact hth
    · obtain ⟨o, -, rfl, -, -⟩ := hinc
      simp [LeanHeap.setRc, Ne.symm hvt, hth]
  obtain ⟨o, ho, hd⟩ := hdec
  rw [ht2] at ho; cases ho
  obtain ⟨rc', hrc'⟩ := Option.isSome_iff_exists.mp hdr0
  simp only [hrc'] at hd
  have hs2 : ∀ a, SameShape V₂.heap V'.heap a := by
    split at hd
    · obtain ⟨rfl, -⟩ := hd; exact fun _ => rfl
    · obtain ⟨o', -, rfl, -, -⟩ := hd
      intro a
      simp only [SameShape, LeanHeap.setRc]; split
      · subst a; cases V₂.heap t <;> rfl
      · rfl
  have hs : ∀ a, SameShape V₁.heap V'.heap a := fun a => (hs1 a).trans (hs2 a)
  exact ⟨LeanRepr.Local.frame (fun a _ => hs a) hx, hr0, hs⟩

theorem writeRc_exists (rd : ByteReader) (a : Nat) (rc : Int) :
    ∃ rd', WritesOnly rd rd' a 4 ∧ BytesAt rd' a (rcBytes rc) := by
  refine ⟨writeBytes rd a (rcBytes rc), ?_, writeBytes_bytesAt rd a (rcBytes rc)⟩
  have := writeBytes_writesOnly rd a (rcBytes rc)
  simpa [rcBytes] using this

/-- A completed task in `IoWait`'s domain has an actual return: the
contract is satisfiable there. -/
theorem ioWait_satisfiable {ext own : Nat → Nat} {V : AllocView} {rd : ByteReader} {t : Nat}
    (hpre : IoWaitPre ext own t V) : ∃ r V' rd', IoWait t V rd (.ok (r, V', rd')) := by
  obtain ⟨-, hdr, size, v, hth, hv0, hvt, hlive, hdr0⟩ := hpre
  -- the increment
  have hinc : ∃ V₂ rd₂, Inc v V rd (.ok (V₂, rd₂)) ∧
      V₂.heap t = some (hdr, .sealed .task size [v]) := by
    by_cases hs : IsScalar v
    · exact ⟨V, rd, by simp [Inc, hs], hth⟩
    · obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp (hlive hs)
      obtain ⟨rd₂, hw, hb⟩ := writeRc_exists rd v (incRefN o.1.rc 1)
      refine ⟨{ V with heap := V.heap.setRc v (incRefN o.1.rc 1) }, rd₂, ?_, ?_⟩
      · simp only [Inc, hs, ite_false]
        exact ⟨o, ho, rfl, hw, hb⟩
      · simp [LeanHeap.setRc, Ne.symm hvt, hth]
  obtain ⟨V₂, rd₂, hinc, ht2⟩ := hinc
  obtain ⟨rc', hrc'⟩ := Option.isSome_iff_exists.mp hdr0
  have hdec : ∃ V' rd', DecRef t V₂ rd₂ (.ok (V', rd')) := by
    by_cases he : rc' = hdr.rc
    · exact ⟨V₂, rd₂, ⟨_, ht2, by simp [hrc', he]⟩⟩
    · obtain ⟨rd', hw, hb⟩ := writeRc_exists rd₂ t rc'
      exact ⟨_, rd', ⟨_, ht2, by
        simp only [hrc', he, ite_false]
        exact ⟨_, ht2, rfl, hw, hb⟩⟩⟩
  obtain ⟨V', rd', hdec⟩ := hdec
  exact ⟨v, V', rd', V, rd, V₂, rd₂, ⟨hdr, size, hth, hv0, rfl, rfl⟩, hinc, hdec⟩

end LeanObjectModel
