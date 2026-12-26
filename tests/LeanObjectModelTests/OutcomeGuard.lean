/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.GlobalInv
import LeanObjectModelTests.CallRules
import LeanObjectModelTests.OwnForceSharedWinner

/-!
# `ownRunPrivate`'s outcome guard is needed (GUARD2-TEST)

`ThunkForceShared.ownRunPrivate` asks the application's continuation
`ResultPrivate` only at the outcome its `happ` selects
(`fun w u => w = r → u.g.V = V₂ → u.g.rd = rd₂ → ResultPrivate Q hf w u`).
This file shows that asking it at every outcome strictly strengthens the
premise: for a closure whose code has two successful executions, one
returning `lean_box(0)` and one returning an object that is not private,
the unguarded `ApplyDom` premise is false while the guarded one holds and
`ownRunPrivate` applies. The test separates the outcomes by the return
word alone (`w = r`); it shows no separate need for the guard's view and
byte equalities.

The caller is `OwnForceSharedMore`'s winner forcing of a shared thunk
`T` (`0x40`, its shared closure `F` at `0x80`, of one argument, applied
to `lean_box(0)`), its frame also holding an unshared constructor `Y`
(`0xC0`, count `1`) whose one field is an unshared `q` (`0x100`, count
`1`, held only through that field), protected (`Q₀ = {q}`, `Q = Q₀ ∪ {T}`).
`F`'s code declares `Y` a global (`CodeSpec.globals`) and has two
executions from the entry `[box 0]`:

- (i) no operation, returning `lean_box(0)`;
- (ii) a `retain` of `Y`, returning `Y`.

Both are legal under the formal contracts (`gLegal`): `CodeSpec.globals`
is an address predicate, and naming `Y` makes it a root of
`CallState.Reads`, so `SCallPost` admits the retain; among other threads,
the caller's frame reference to `Y` meets `LiftStepOK`'s global-root
condition, and `Y` is not of `Q` (even `LiftEntry.roots` admits a
caller-held global). This is a fact about the formal contracts and
synthetic `CodeSpec`s, not a claim about compiled Lean: the fixture gives
`Y` no actual global binding, and Lean's module initializer marks the
globals it initializes persistent (`lean_mark_persistent`, emitted by
the C backend); which states a declared global can be in when a code
reads it is GLOBALS-INIT's question (STATUS).

At (ii)'s end `Y` is unshared and its `MarkSet` contains `q`, which is of
`Q`, so the unguarded premise `ApplyDom … (ResultPrivate Q caller) …` is
refuted (`unguarded_false`, an instance of
`ApplyDom.unguarded_false_of_field`), while the guarded one holds
(`hdomG`) and `ownRunPrivate` applies with `happ` selecting (i).
`OutcomeGuardMixed.lean` does the same at the walk's finish of
`mixedRunApplyPrivate`.

**Why the guard is needed.** `ApplyDomP`'s `.exact` case asks
`ILiftsAtP`: the code's `LegalI`, and for each successful execution
`ILiftsP` over its events, ending idle with the continuation. `ILiftsP`'s
`.own` case asks the call idle, `LiftStepOK`, and the rest after each
record of skips. `LiftStepOK`'s increment clause checks every declared
global root (held, or persistent off the deletion list) and restricts
the count of an object of `Q` only at the incremented object: there is no entry-wide check of
what the entry reads, as `LiftEntry.protect` and `LiftAt`'s `protect`
make (every object of `Q₀` the entry reads, through its references or
its declared globals, persistent). `ILiftsP` proved directly (`hdomG`)
therefore admits (ii). The sequential route does not: `CodeLiftsAt`
asks `LiftEntry` of every successful execution with an operation, and
fails for the whole spec at this entry (`no_liftEntry`); `IRun.iLifts`,
a sufficient condition for `ILiftsP`, has its `LiftAt` premise fail for
(ii)'s trace for the same reason (the empty trace (i) does not reach it).
-/

namespace LeanObjectModelTests.OutcomeGuard

open LeanObjectModel LeanObjectModelTests LeanObjectModelTests.GlobalInv

private abbrev A : AddrProfile := .aarch64_va48

def tHdr : ObjHdr := ⟨-2, 24, 0, Layout.tagThunk⟩
def T : Obj := (tHdr, .sealed .thunk 24 [0, 0x80])

def fHdr : ObjHdr := ⟨-2, 0, 0, Layout.tagClosure⟩

/-- The closure, multi-threaded, of `gSpec`'s code of one argument: two
references, `T`'s closure slot and another thread's. -/
def F : Obj := (fHdr, .closure 0x1000 1 [])

/-- The caller's unshared constructor, its one field `q`. -/
def Y : Obj := (⟨1, 16, 1, 0⟩, .ctor [0x100] [])

/-- The protected unshared object, held only through `Y`'s field. -/
def Qo : Obj := (⟨1, 8, 0, 0⟩, .ctor [] [])

def l : List (Nat × Obj) := [(0x40, T), (0x80, F), (0xC0, Y), (0x100, Qo)]

def V : AllocView := ⟨.ofList l, [], [(0x40, 24), (0x80, 24), (0xC0, 16), (0x100, 8)]⟩

def rd : ByteReader := readerOf l

/-- The threads' references: two to `T`, the caller's frame's and
another thread's; one to `F`, another thread's; one to `Y`, the caller's
frame's. -/
def held : Nat → Nat := heldOf [(0x40, 2), (0x80, 1), (0xC0, 1)]

def caller : Nat → Nat := heldOf [(0x40, 1), (0xC0, 1)]

/-- The protected objects before the forcing: `q`. -/
def Q₀ : Nat → Prop := (· = 0x100)

/-- The protected objects of the forcing: `q` and `T`. -/
def Q : Nat → Prop := fun a => Q₀ a ∨ a = 0x40

def σ : RunState := ⟨⟨V, rd, held, [], [], [], [], [], [], []⟩, fun _ => 0, fun _ => False, fun _ => False, none⟩

theorem l_some {c : Nat} {o : Obj} (h : LeanHeap.ofList l c = some o) :
    (c = 0x40 ∧ o = T) ∨ (c = 0x80 ∧ o = F) ∨ (c = 0xC0 ∧ o = Y) ∨ (c = 0x100 ∧ o = Qo) := by
  simp only [l, LeanHeap.ofList, List.lookup] at h
  split at h
  · next he => cases h; exact .inl ⟨by simpa using he, rfl⟩
  · split at h
    · next he => cases h; exact .inr (.inl ⟨by simpa using he, rfl⟩)
    · split at h
      · next he => cases h; exact .inr (.inr (.inl ⟨by simpa using he, rfl⟩))
      · split at h
        · next he => cases h; exact .inr (.inr (.inr ⟨by simpa using he, rfl⟩))
        · cases h

/-- What owning edges reach of `q` at the start is a root, or reached
from `Y`, a root: `Y` alone has an edge to `q`, and none has one to `Y`. -/
theorem reach_q {L : List InFlight} {P roots : Nat → Prop}
    (h : OwnedReach (LeanHeap.ofList l) L P roots 0x100) : roots 0x100 ∨ roots 0xC0 := by
  cases h with
  | root h => exact .inl h
  | @edge y _ o hy ho hlt _ =>
    have hpos : 0 < o.2.refs.count 0x100 := by omega
    rcases l_some ho with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨rfl, rfl⟩ | ⟨-, rfl⟩
    · exact absurd hpos (by decide)
    · exact absurd hpos (by decide)
    · cases hy with
      | root h => exact .inr h
      | @edge z _ oz _ hoz hlt' _ =>
        have hpos' : 0 < oz.2.refs.count 0xC0 := by omega
        rcases l_some hoz with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> exact absurd hpos' (by decide)
    · exact absurd hpos (by decide)

theorem wf : V.WF A rd := by
  refine ⟨encodes_readerOf (by decide) (by decide), List.nodup_nil, (fun _ h => nomatch h), by decide,
    fun b hb => ?_, HeapListOK.readerOf_within (by decide)⟩
  have key : ∀ b ∈ V.blocks, ((LeanHeap.ofList l b.1).any fun o => decide (o.extent ≤ b.2)) ∧
      (∀ p ∈ l, p.1 ≠ b.1 → b.1 + b.2 ≤ p.1 ∨ p.1 + p.2.extent ≤ b.1) ∧ ObjAddrOK A b.1 b.2 := by
    decide
  obtain ⟨k1, k2, k3⟩ := key b hb
  unfold AllocView.BlockOK
  refine ⟨?_, fun c oc hc hne => k2 (c, oc) (mem_of_lookup hc) hne, fun q hq => ?_, k3⟩
  · cases hH : LeanHeap.ofList l b.1 with
    | none => rw [hH] at k1; cases k1
    | some o => rw [hH] at k1; exact ⟨o, hH, by simpa using k1⟩
  · simp [V] at hq

theorem caller_le (q : Nat) : caller q ≤ held q := by
  by_cases e : q = 0x40
  · subst e; decide
  by_cases e' : q = 0xC0
  · subst e'; decide
  · simp [caller, heldOf, List.lookup, beq_false_of_ne e, beq_false_of_ne e']

/-- The discipline protecting `q`: present, off the deletion list, at a
positive count (so retained by nothing), and beyond the other threads'
and the deletions' reach (`reach_q`: neither `q` nor `Y` is a root of
`Accessible`, the caller's frame holding all of `Y`'s references). -/
theorem disc₀ : Discipline Q₀ caller σ where
  noCallLoan _ h := by cases h <;> first | rfl | (rename_i h'; cases h')
  inv := show GlobalInv V held [] [] from
    ⟨globalCount_of_check (l := l) (by decide), fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => by
    show 0 + caller q ≤ held q; have := caller_le q; omega
  committed := RunState.committed_of_nil rfl fun q => by
    show 0 + caller q ≤ held q; have := caller_le q; omega
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList l
  present a ha := by have e : a = 0x100 := ha; subst e; rfl
  notDeleting _ _ h := by cases h
  retained a o ha ho hlt := by
    have e : a = 0x100 := ha
    subst e
    rw [show σ.g.V.heap 0x100 = some Qo from rfl] at ho
    cases ho; exact absurd hlt (by decide)
  owned a o ha _ _ := by
    have e : a = 0x100 := ha
    subst e
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases reach_q h with (h | ⟨⟨o', ho', h0⟩, -⟩) | (h | ⟨⟨o', ho', h0⟩, -⟩)
      · exact absurd h (by decide)
      · rw [show σ.g.V.heap 0x100 = some Qo from rfl] at ho'
        cases ho'; exact absurd h0 (by decide)
      · exact absurd h (by decide)
      · rw [show σ.g.V.heap 0xC0 = some Y from rfl] at ho'
        cases ho'; exact absurd h0 (by decide)
    · rcases reach_q h with h | h <;> cases h
  staleSource _ _ h := absurd h (by simp [σ])
  deletions := .empty rfl rfl
  tokens := ⟨fun _ h => (by cases h), fun _ h => (by rcases h with h | h <;> cases h)⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  pendingEdge := .of_nil rfl fun _ _ => by simp [σ]
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne

/-- `T` protected too (`Discipline.protect`). -/
theorem disc : Discipline Q caller σ :=
  disc₀.protect (by decide) (GState.callIdle_nil rfl) fun o ho => by cases ho; decide

theorem laid : σ.Laid A caller := wf.laid.laidOff

theorem toks : σ.g.TokensOK := by
  refine ⟨List.nodup_nil, ?_, ?_, ?_⟩ <;> intro b hb <;> simp [σ, V] at hb

/-! ## The code: two executions -/

/-- `F`'s code, reading the declared global `Y`: (i) returns its
argument `lean_box(0)` with no operation; (ii) retains `Y` (`lean_inc`)
and returns it. -/
def gSpec : CodeSpec where
  Pre _ _ _ := True
  Exec args V rd obs
    | .ok (r, V', rd') =>
      (args = [box 0] ∧ r = box 0 ∧ obs = ⟨[], none⟩ ∧ V' = V ∧ rd' = rd) ∨
      (args = [box 0] ∧ r = 0xC0 ∧ ∃ o, V.heap 0xC0 = some o ∧
        V' = { V with heap := V.heap.setRc 0xC0 (incRefN o.1.rc 1) } ∧
        rd' = writeBytes rd 0xC0 (rcBytes (incRefN o.1.rc 1)) ∧
        obs = CallObs.toI ⟨[⟨V', rd', fun q => argRefs args q + if q = 0xC0 then 1 else 0, [], []⟩], none⟩)
    | .abort => False
  globals := (· = 0xC0)

def gSpecs : CodeSpecs := fun fn => if fn = 0x1000 then some gSpec else none

theorem argRefs_box (q : Nat) : argRefs [box 0] q = 0 := by
  simp only [argRefs]
  split
  · rfl
  · next h => exact List.count_eq_zero.mpr fun hm => h ((List.mem_singleton.mp hm) ▸ box_isScalar 0)

theorem argRefs_box_res : argRefs [box 0] = resultRefs (box 0) := funext fun q => by
  rw [argRefs_box]
  simp [resultRefs, box_isScalar]

/-- The entry at `[box 0]` holds nothing. -/
theorem entry_held (V : AllocView) (rd : ByteReader) (a : Nat) :
    ¬ 0 < (CallState.entry ([] ++ [box 0]) V rd).held a := by
  show ¬ 0 < argRefs [box 0] a
  rw [argRefs_box]
  exact Nat.lt_irrefl 0

/-- Both executions are legal runs at the entry `[box 0]`: (i) the empty
run returning the argument, (ii) one `retain` of the declared global. -/
theorem gLegal (E : RuntimeEnv A) (V : AllocView) (rd : ByteReader) : gSpec.Legal E [box 0] V rd := by
  intro obs out hx
  cases out with
  | abort => exact hx.elim
  | ok res =>
    obtain ⟨r, V', rd'⟩ := res
    rcases hx with ⟨-, rfl, rfl, rfl, rfl⟩ | ⟨-, rfl, o, ho, rfl, rfl, rfl⟩
    · refine ⟨⟨⟨by unfold addrSpace; decide, rfl, _, .nil _, rfl, rfl, argRefs_box_res, rfl, rfl⟩, trivial,
        fun _ h => nomatch h⟩, ?_⟩
      rw [show (⟨[], none⟩ : ICallObs) = (⟨[], none⟩ : CallObs).toI from rfl, CallObs.toI_demand]
      exact Nat.le_refl 0
    · refine ⟨CallPost.sCallPost ⟨by unfold addrSpace; decide, rfl, _,
        .step (.retain (a := 0xC0) (n := 1) (.root (.inr rfl)) (by unfold addrSpace; decide)
          ⟨o, ho, rfl, fun x hx => writeBytes_writesOnly rd 0xC0 _ x (by simpa [rcBytes] using hx),
            writeBytes_bytesAt _ _ _⟩) (.refl _), rfl, rfl, ?_, rfl, rfl⟩, ?_⟩
      · funext q
        simp only [argRefs_box, resultRefs]
        by_cases hq : q = 0xC0
        · subst hq; simp [IsScalar]
        · simp [hq]
      · simp [CallObs.toI_demand, CallObs.demand, CallObs.requests, CallState.grants, CallState.grant,
          CallState.entry]

/-! ## The claim and the release -/

def rd₁ : ByteReader := writeBytes rd 0x50 (leBytes 8 0)

theorem hw₁ : WritesOnly rd rd₁ (0x40 + 16) 8 := fun x hx =>
  writeBytes_writesOnly rd 0x50 (leBytes 8 0) x (by simpa using hx)

theorem hz₁ : WordAt rd₁ (0x40 + 16) 0 := writeBytes_bytesAt _ _ _

def σ₁ : RunState := σ.thunkClaim 0x40 tHdr 24 0x80 rd₁

theorem hQ₀ : ∀ a, (fun a => Q a ∧ a ≠ 0x40) a → Q a := fun _ h => h.1

theorem hM : ∀ a, Q a → ¬ (Q a ∧ a ≠ 0x40) → 0 < caller a := fun a hq hn => by
  have : a = 0x40 := Classical.byContradiction fun e => hn ⟨hq, e⟩
  subst this; decide

theorem claim : OwnStepM A [] (fun a => Q a ∧ a ≠ 0x40) Q caller (fun _ => 0) (argRefs [0x80]) σ σ₁ :=
  OwnStepM.thunkClaimShared (A := A) σ disc laid (by decide) rfl (by decide) (by decide) hw₁ hz₁
    (GState.callIdle_nil rfl)

theorem disc₁ : Discipline Q caller σ₁ := (claim.discipline_mut hQ₀ hM disc).2.1

theorem laid₁ : σ₁.Laid A caller := claim.laid (disc.mono hQ₀) laid

theorem toks₁ : σ₁.g.TokensOK := claim.tokens laid toks

theorem σ₁_F : σ₁.g.V.heap 0x80 = some F := by decide

theorem nil_view (W : AllocView) : W = { W with heap := fun c => (W.heap c).map fun o =>
    ({ o.1 with rc := incIter o.1.rc (([] : List Nat).count c) }, o.2) } := by
  cases W with
  | mk heap pending blocks =>
    congr 1; funext c; cases h : heap c <;> simp [h, incIter]

/-- The view after the release's drop of `F` (`-2` to `-1`). -/
def Vr : AllocView := { σ₁.g.V with heap := σ₁.g.V.heap.setRc 0x80 (-1) }

def rdr : ByteReader := writeBytes rd₁ 0x80 (rcBytes (-1))

theorem hdecF : DecRef 0x80 σ₁.g.V rd₁ (.ok (Vr, rdr)) := by
  refine ⟨_, σ₁_F, ?_⟩
  simp only [F, fHdr, show decRef (-2) = some (-1) by decide]
  simp only [show ¬ ((-1 : Int) = -2) by decide, ↓reduceIte]
  exact ⟨_, σ₁_F, rfl, fun x hx => writeBytes_writesOnly _ 0x80 (rcBytes (-1)) x
    (by simpa [rcBytes] using hx), writeBytes_bytesAt _ _ _⟩

theorem hrel : ReleaseClosure 0x80 σ₁.g.V rd₁ Vr rdr :=
  ⟨fHdr, 0x1000, 1, [], σ₁_F, by
    rw [iteF (show ¬ fHdr.rc = 1 by decide)]
    have e : (ObjBody.closure 0x1000 1 []).refs = [] := by decide
    rw [e]
    exact ⟨σ₁.g.V, rd₁, ⟨nil_view _, fun _ _ => rfl, fun c o _ hne => absurd rfl hne⟩, hdecF⟩⟩

theorem Vr_Y : Vr.heap 0xC0 = some Y := by decide

theorem Vr_q : Vr.heap 0x100 = some Qo := by decide

/-- (ii)'s view: `Y` retained, at `2`. -/
def V₂ : AllocView := { Vr with heap := Vr.heap.setRc 0xC0 (incRefN Y.1.rc 1) }

def rd₂ : ByteReader := writeBytes rdr 0xC0 (rcBytes (incRefN Y.1.rc 1))

def Y₂ : Obj := (⟨2, 16, 1, 0⟩, .ctor [0x100] [])

theorem V₂_Y : V₂.heap 0xC0 = some Y₂ := by decide

theorem V₂_q : V₂.heap 0x100 = some Qo := by decide

/-- The application selecting (i): `lean_box(0)` returned. -/
theorem happ (E : RuntimeEnv A) : Apply1 gSpecs E 0x80 (box 0) σ₁.g.V rd₁ (.ok (box 0, Vr, rdr)) := by
  refine ⟨by simp, ?_⟩
  simp only [ApplyAux]
  rw [iteF (show ¬ IsScalar 0x80 by decide)]
  refine ⟨fHdr, 0x1000, 1, [], σ₁_F, ?_⟩
  simp only [show applyCase ([] : List Nat).length 1 [box 0].length = .exact by decide]
  exact ⟨gSpec, rfl, Vr, rdr, hrel, trivial, ⟨[], none⟩, .inl ⟨rfl, rfl, rfl, rfl, rfl⟩⟩

/-- The application selecting (ii): `Y` retained and returned. -/
theorem happ₂ (E : RuntimeEnv A) : Apply1 gSpecs E 0x80 (box 0) σ₁.g.V rd₁ (.ok (0xC0, V₂, rd₂)) := by
  refine ⟨by simp, ?_⟩
  simp only [ApplyAux]
  rw [iteF (show ¬ IsScalar 0x80 by decide)]
  refine ⟨fHdr, 0x1000, 1, [], σ₁_F, ?_⟩
  simp only [show applyCase ([] : List Nat).length 1 [box 0].length = .exact by decide]
  exact ⟨gSpec, rfl, Vr, rdr, hrel, trivial, _, .inr ⟨rfl, rfl, Y, Vr_Y, rfl, rfl, rfl⟩⟩

/-! ## (ii)'s outcome refutes the unguarded continuation -/

theorem argRefs_F (q : Nat) : argRefs (0x80 :: [box 0]) q = argRefs [0x80] q := by
  rw [show (0x80 : Nat) :: [box 0] = [0x80] ++ [box 0] from rfl, argRefs_append,
    LeanObjectModel.argRefs_singleton (box 0)]
  simp [resultRefs, box_isScalar]

theorem args_le (q : Nat) : argRefs (0x80 :: [box 0]) q ≤ σ₁.mine q := by
  rw [argRefs_F]
  show argRefs [0x80] q ≤ 0 + argRefs [0x80] q
  omega

/-- **The unguarded continuation's domain is false**
(`ApplyDom.unguarded_false_of_field` at outcome (ii), `happ₂`): with
`ResultPrivate` asked at every outcome, `Y` is returned unshared at `V₂`
with the unshared field `q`, of `Q`, in its `MarkSet`. -/
theorem unguarded_false (E : RuntimeEnv A) :
    ¬ ApplyDom A [] Q Q caller gSpecs E (ResultPrivate Q caller) 2 σ₁ 0x80 [box 0] :=
  ApplyDom.unguarded_false_of_field (A := A) (happ₂ E).2 disc₁ laid₁ toks₁ (GState.callIdle_nil rfl)
    args_le (by decide) V₂_Y (by decide) (by decide) V₂_q (by decide) (.inl rfl)

/-- **The sequential contract fails at this entry**: at any callee entry
at the release's view, `LiftEntry`'s `protect` fails, `q` (of `Q`, at
count 1) being reachable (`CallState.Reads`) from the declared global
`Y`; the retain changes only `Y`'s count. `CodeLiftsAt` asks `LiftEntry`
of every successful execution with an operation, so (ii) makes it fail
for the whole spec at this entry, whatever the continuation. -/
theorem no_liftEntry {hf : Nat → Nat} {κ : RunState} (hV : κ.g.V = Vr) :
    ¬ LiftEntry A Q hf gSpec.globals κ [box 0] := fun h => by
  have hr : (CallState.entry [box 0] κ.g.V κ.g.rd).Reads gSpec.globals 0x100 :=
    .edge (.root (.inr rfl)) (show κ.g.V.heap 0xC0 = some Y by rw [hV]; exact Vr_Y) (by decide)
  exact absurd (h.protect 0x100 hr (.inl rfl) Qo (by rw [hV]; exact Vr_q)) (by decide)

/-! ## The guarded continuation holds -/

/-- The continuation `ownRunPrivate` asks, guarded by outcome (i). -/
abbrev Pg : Nat → RunState → Prop := fun w u =>
  w = box 0 → u.g.V = Vr → u.g.rd = rdr → ResultPrivate Q caller w u

/-- **The guarded domain, at any state with `F` at `0x80`** whose
caller's frame holds `Y` and where `Y` is not protected: the shared
release's (as `OwnForceSharedMore`'s), and the code's contract among
other threads (`ILiftsAtP`) proved directly: (i) ends at once,
`lean_box(0)` private; (ii)'s one operation meets `LiftStepOK` (the
global held by the caller's frame, `Y` not of `Q`; the entry holds
nothing, so the drop, write and free clauses are vacuous), and its end
asks nothing (`0xC0 ≠ box 0`). Used here at the claimed state and by
`OutcomeGuardMixed.lean` at the walk's finish. -/
theorem hdomAt (E : RuntimeEnv A) {Q : Nat → Prop} {hf : Nat → Nat} (σ : RunState)
    (hF : σ.g.V.heap 0x80 = some F) (hY : 0 < hf 0xC0) (hQY : ¬ Q 0xC0) {V' : AllocView}
    {rd' : ByteReader} :
    ApplyDom A [] Q Q hf gSpecs E
      (fun w u => w = box 0 → u.g.V = V' → u.g.rd = rd' → ResultPrivate Q hf w u) 2 σ 0x80 [box 0] := by
  simp only [ApplyDom, ApplyDomP]
  rw [iteF (show ¬ IsScalar 0x80 by decide)]
  intro hdr fn ar fixed ho
  rw [hF] at ho
  cases ho
  simp only [show applyCase ([] : List Nat).length 1 [box 0].length = .exact by decide]
  refine ⟨⟨fun h => absurd h (by decide), fun _ => ⟨fun w hw _ => by simp [ObjBody.refs, ObjBody.fields] at hw,
      fun _ => by decide,
      fun h => absurd h (OwnForceSharedWinner.no_exhaust (o := F)
        (by rw [show (ObjBody.closure 0x1000 1 []).refs = [] by decide, LeanHeap.incEach_nil]; exact hF)
        (by decide) _)⟩⟩,
    fun spec hS Vc rdc _ s₁ _ => ?_⟩
  simp only [gSpecs, ↓reduceIte, Option.some.injEq] at hS
  subst hS
  intro _ _ _ hidle _ _ _ _ _
  refine ⟨(gLegal E Vc rdc).legalI (fun _ _ _ _ _ => Iff.rfl), fun io g W rdw hex => ?_⟩
  rcases hex with ⟨-, rfl, rfl, rfl, rfl⟩ | ⟨-, rfl, o, ho, rfl, rfl, rfl⟩
  · exact ⟨hidle, fun _ _ _ => .inl (box_isScalar 0)⟩
  · refine ⟨hidle, ⟨fun a n _ _ hh => ⟨fun q hq => .inl ?_, fun hQa _ _ => ?_⟩,
      fun a ha => absurd ha (entry_held Vc rdc a),
      fun a _ _ ha => absurd ha (entry_held Vc rdc a),
      fun a _ ha => absurd ha (entry_held Vc rdc a)⟩,
      fun _ _ _ _ _ => ⟨hidle, fun h => absurd h (by decide)⟩⟩
    · have hq' : q = 0xC0 := hq
      subst hq'
      show 0 < argRefs ([] ++ [box 0]) 0xC0 + (hf 0xC0 + (s₁.mine 0xC0 - argRefs ([] ++ [box 0]) 0xC0))
      omega
    · by_cases ha : (0xC0 : Nat) = a
      · subst ha; exact absurd hQa hQY
      · have e := congrFun hh 0xC0
        have e' : argRefs [box 0] 0xC0 + 1 = argRefs [box 0] 0xC0 + 0 := by
          simpa only [CallState.entry, List.nil_append, ha, ↓reduceIte] using e
        omega

/-- The guarded domain at the claimed state. -/
theorem hdomG (E : RuntimeEnv A) : ApplyDom A [] Q Q caller gSpecs E Pg 2 σ₁ 0x80 [box 0] :=
  hdomAt E σ₁ σ₁_F (by decide) (by simp [Q, Q₀])

/-- **`ThunkForceShared.ownRunPrivate` with the two-outcome code**: the
winner's forcing of `T`, `happ` selecting (i), the guarded domain
`hdomG`; `T` ends forced to `lean_box(0)`, a winner's outcome. -/
example (E : RuntimeEnv A) : ∃ (c p : Nat → Nat) (u : RunState),
    GRun (OwnStepM A [] (fun a => Q a ∧ a ≠ 0x40) Q caller) (OtherStep A [] Q caller) c p σ u ∧
      u.mine = σ.mine ∧ (∃ hdr₂, u.g.V.heap 0x40 = some (hdr₂, .sealed .thunk 24 [box 0, 0])) ∧
      Discipline Q caller u ∧ u.Laid A caller ∧
      ThunkForceShared.Outcome A [] Q caller gSpecs E 0x40 (box 0) σ u := by
  obtain ⟨c, p, u, h, hm, hT, hd, hl, -, -, hO⟩ :=
    ThunkForceShared.ownRunPrivate (A := A) σ disc laid toks (GState.callIdle_nil rfl) (.inr rfl)
      (by decide) rfl (by decide) (by decide) hw₁ hz₁ (happ E) (hdomG E) (fun _ => by decide)
  exact ⟨c, p, u, h, hm, hT, hd, hl, hO⟩

end LeanObjectModelTests.OutcomeGuard
