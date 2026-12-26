/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.GlobalInv
import LeanObjectModelTests.CallRules
import LeanObjectModelTests.OwnForceSharedWinner

/-!
# The winner's forcing of a shared thunk to a scalar, on a small heap

Non-vacuity of `ThunkForceShared.winnerRun` and `ThunkForceShared.ownRun`
for a scalar result: a multi-threaded unforced thunk `T` (`0x40`, count
`-2`: one reference the caller's frame's, one another thread's),
protected by `Discipline.protect` from a discipline protecting nothing,
its multi-threaded closure `F` (`0x80`, count `-2`: the thunk's edge and
another thread's reference, as `lean_mark_mt` of `T` leaves it) of an
identity code applied to `lean_box(0)`. The run is the claim
(`OwnStepM.thunkClaimShared`), the application (`ApplyAux.nestRun`, `F`
not exclusive: no fixed argument to increment, `F` dropped to `-1`, the
other thread's reference left, `lean_box(0)` returned), and the
publication (`OwnStepM.thunkValueShared`), whose `hpub` is vacuous
(`lean_box(0)` is no reference). `T` ends forced to `lean_box(0)` at its
count, `F` live at `-1`, the call holding what it held. From the
closure's contract (`ownRun`, no marking: a scalar result, `MarkPhase`'s
other-threads-only alternative with the empty run) the run is a
forcing's winner outcome (`Outcome`); so it is from `ownRunPrivate`,
the marking derived from the scalar's privacy.
-/

namespace LeanObjectModelTests.OwnForceSharedMore

open LeanObjectModel LeanObjectModelTests LeanObjectModelTests.GlobalInv

private abbrev A : AddrProfile := .aarch64_va48

namespace Scalar

def tHdr : ObjHdr := ⟨-2, 24, 0, Layout.tagThunk⟩
def T : Obj := (tHdr, .sealed .thunk 24 [0, 0x80])

def fHdr : ObjHdr := ⟨-2, 0, 0, Layout.tagClosure⟩

/-- The closure, multi-threaded, of an identity code of one argument:
two references, `T`'s closure slot and another thread's. -/
def F : Obj := (fHdr, .closure 0x1000 1 [])

def l : List (Nat × Obj) := [(0x40, T), (0x80, F)]

def V : AllocView := ⟨.ofList l, [], [(0x40, 24), (0x80, 24)]⟩

def rd : ByteReader := readerOf l

/-- The threads' references: two to `T`, the caller's frame's and
another thread's; one to `F`, another thread's. -/
def held : Nat → Nat := heldOf [(0x40, 2), (0x80, 1)]

def caller : Nat → Nat := heldOf [(0x40, 1)]

/-- The protected objects before the forcing: none. -/
def Q₀ : Nat → Prop := fun _ => False

/-- The protected objects of the forcing: `T`. -/
def Q : Nat → Prop := fun a => Q₀ a ∨ a = 0x40

def σ : RunState := ⟨⟨V, rd, held, [], [], [], [], [], [], []⟩, fun _ => 0, fun _ => False, fun _ => False, none⟩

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
  · simp [caller, heldOf, List.lookup, beq_false_of_ne e]

/-- The discipline protecting nothing. -/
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
  present _ h := h.elim
  notDeleting _ h := h.elim
  retained _ _ h := h.elim
  owned _ _ h := h.elim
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

/-- `T` protected (`Discipline.protect`). -/
theorem disc : Discipline Q caller σ :=
  disc₀.protect (by decide) (GState.callIdle_nil rfl) fun o ho => by cases ho; decide

theorem laid : σ.Laid A caller := wf.laid.laidOff

theorem toks : σ.g.TokensOK := by
  refine ⟨List.nodup_nil, ?_, ?_, ?_⟩ <;> intro b hb <;> simp [σ, V] at hb

/-- An identity code of one argument, with no step. -/
def iSpec : CodeSpec where
  Pre _ _ _ := True
  Exec args V rd obs
    | .ok (r, V', rd') => obs = ⟨[], none⟩ ∧ args = [r] ∧ V' = V ∧ rd' = rd
    | .abort => False

def iSpecs : CodeSpecs := fun fn => if fn = 0x1000 then some iSpec else none

/-! ## The claim -/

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

/-! ## The application of `F`, a shared closure -/

/-- The release's increments of `F`'s fixed arguments, none, change
nothing. -/
theorem nil_view (W : AllocView) : W = { W with heap := fun c => (W.heap c).map fun o =>
    ({ o.1 with rc := incIter o.1.rc (([] : List Nat).count c) }, o.2) } := by
  cases W with
  | mk heap pending blocks =>
    congr 1; funext c; cases h : heap c <;> simp [h, incIter]

/-- The view after the release's drop of `F` (`lean_dec_ref`, `-2` to
`-1`: another thread's reference remains). -/
def Vr : AllocView := { σ₁.g.V with heap := σ₁.g.V.heap.setRc 0x80 (-1) }

def rdr : ByteReader := writeBytes rd₁ 0x80 (rcBytes (-1))

def F₁ : Obj := (⟨-1, 0, 0, Layout.tagClosure⟩, .closure 0x1000 1 [])

theorem hdecF : DecRef 0x80 σ₁.g.V rd₁ (.ok (Vr, rdr)) := by
  refine ⟨_, σ₁_F, ?_⟩
  simp only [F, fHdr, show decRef (-2) = some (-1) by decide]
  simp only [show ¬ ((-1 : Int) = -2) by decide, ↓reduceIte]
  exact ⟨_, σ₁_F, rfl, fun x hx => writeBytes_writesOnly _ 0x80 (rcBytes (-1)) x
    (by simpa [rcBytes] using hx), writeBytes_bytesAt _ _ _⟩

/-- `F` released on the shared path (`ReleaseClosure`, its count not 1):
no fixed argument to increment, then `F` dropped. -/
theorem hrel : ReleaseClosure 0x80 σ₁.g.V rd₁ Vr rdr :=
  ⟨fHdr, 0x1000, 1, [], σ₁_F, by
    rw [iteF (show ¬ fHdr.rc = 1 by decide)]
    have e : (ObjBody.closure 0x1000 1 []).refs = [] := by decide
    rw [e]
    exact ⟨σ₁.g.V, rd₁, ⟨nil_view _, fun _ _ => rfl, fun c o _ hne => absurd rfl hne⟩, hdecF⟩⟩

theorem Vr_F : Vr.heap 0x80 = some F₁ := by decide

theorem Vr_T : Vr.heap 0x40 = some (tHdr, .sealed .thunk 24 [0, 0]) := by decide

theorem happ (E : RuntimeEnv A) : Apply1 iSpecs E 0x80 (box 0) σ₁.g.V rd₁ (.ok (box 0, Vr, rdr)) := by
  refine ⟨by simp, ?_⟩
  simp only [ApplyAux]
  rw [iteF (show ¬ IsScalar 0x80 by decide)]
  refine ⟨fHdr, 0x1000, 1, [], σ₁_F, ?_⟩
  simp only [show applyCase ([] : List Nat).length 1 [box 0].length = .exact by decide]
  exact ⟨iSpec, rfl, Vr, rdr, hrel, trivial, ⟨[], none⟩, rfl, rfl, rfl, rfl⟩

/-- The application's domain at the claimed state: the shared release's
(`F` at `-2`, unprotected, capturing nothing, its drop exhausting
nothing), the code's run the empty one, the argument `lean_box(0)` its
result. -/
theorem hdom (E : RuntimeEnv A) {P : Nat → RunState → Prop} (hP : ∀ u, P (box 0) u) :
    ApplyDom A [] Q Q caller iSpecs E P 2 σ₁ 0x80 [box 0] := by
  simp only [ApplyDom, ApplyDomP]
  rw [iteF (show ¬ IsScalar 0x80 by decide)]
  intro hdr fn ar fixed ho
  rw [σ₁_F] at ho
  cases ho
  simp only [show applyCase ([] : List Nat).length 1 [box 0].length = .exact by decide]
  refine ⟨⟨fun h => absurd h (by decide), fun _ => ⟨fun w hw _ => by simp [ObjBody.refs, ObjBody.fields] at hw, fun _ => by decide,
      fun h => absurd h (OwnForceSharedWinner.no_exhaust (o := F) (by decide) (by decide) _)⟩⟩,
    fun spec hS Vc rdc' _ s₁ _ => ?_⟩
  simp only [iSpecs, ↓reduceIte, Option.some.injEq] at hS
  subst hS
  have ha : argRefs ([] ++ [box 0]) = resultRefs (box 0) := funext fun q => by
    simp only [List.nil_append, argRefs, resultRefs, List.count_singleton]
    by_cases hs : IsScalar q
    · simp [hs, box_isScalar]
    · have hb : q ≠ box 0 := fun e => hs (e ▸ box_isScalar 0)
      simp [hs, box_isScalar, Ne.symm hb]
  refine OwnForceSharedWinner.liftsReturn (box 0) (by decide) ha (fun obs out h => ?_)
    (Nat.le_refl 0) (hP _)
  match out, h with
  | .ok (r, W, rdw), ⟨h0, hg, h1, h2⟩ =>
    have hg' : [] ++ [box 0] = [r] := hg
    simp only [List.nil_append, List.cons.injEq, and_true] at hg'
    subst h0 hg' h1 h2; exact ⟨rfl, rfl⟩

theorem argRefs_F (q : Nat) : argRefs (0x80 :: [box 0]) q = argRefs [0x80] q := by
  rw [show (0x80 : Nat) :: [box 0] = [0x80] ++ [box 0] from rfl, argRefs_append,
    LeanObjectModel.argRefs_singleton (box 0)]
  simp [resultRefs, box_isScalar]

def rd' : ByteReader := writeBytes rdr 0x48 (leBytes 8 (box 0))

/-- **The winner's forcing of the shared `T` to `lean_box(0)`**
(`ThunkForceShared.winnerRun`): the claim, the application of `F`
(`ApplyAux.nestRun`, its shared release), the publication of the
scalar, `hpub` vacuous (`¬ 0 < argRefs [box 0] (box 0)`). `T` ends
`[box 0, 0]` at count `-2`, `F` live at `-1` (the other thread's
reference), the call holding what it held, in a laid-out state of the
discipline. -/
example (E : RuntimeEnv A) : ∃ (c p : Nat → Nat) (u : RunState),
    GRun (OwnStepM A [] (fun a => Q a ∧ a ≠ 0x40) Q caller) (OtherStep A [] Q caller) c p σ u ∧
      u.mine = σ.mine ∧ u.g.V.heap 0x40 = some (tHdr, .sealed .thunk 24 [box 0, 0]) ∧
      u.g.V.heap 0x80 = some F₁ ∧ Discipline Q caller u ∧ u.Laid A caller := by
  obtain ⟨c₂, p₂, u, hrun, huV, hurd, hum, -, hui, -⟩ :=
    ApplyAux.nestRun (A := A) (fun _ h => h) (fun _ h h' => absurd h h') 2
      σ₁ (happ E).2 (hdom E (P := fun _ _ => True) fun _ => trivial) disc₁ laid₁ toks₁
      (GState.callIdle_nil rfl)
      (fun q => by
        rw [argRefs_F]
        show argRefs [0x80] q ≤ 0 + argRefs [0x80] q
        omega)
  have hmu : ∀ q, u.mine q = σ.mine q + resultRefs (box 0) q := fun q => by
    have := hum q
    rw [argRefs_F] at this
    show u.mine q = 0 + resultRefs (box 0) q
    change u.mine q + argRefs [0x80] q = (0 + argRefs [0x80] q) + resultRefs (box 0) q at this
    omega
  obtain ⟨c, p, hdr₂, ht2, -, hgrun, hmine, hT, hdu, hlu, -, -⟩ :=
    ThunkForceShared.winnerRun (A := A) σ disc laid toks (GState.callIdle_nil rfl) (.inr rfl)
      (by decide) rfl (by decide) (by decide) hw₁ hz₁ hrun.of_above hmu hui (fun _ => by decide)
      (fun h => absurd h (by decide))
      (rd' := rd') (by rw [hurd]; exact fun x hx => writeBytes_writesOnly rdr 0x48 _ x (by simpa using hx))
      (writeBytes_bytesAt _ _ _)
  have e : hdr₂ = tHdr := by
    rw [huV, Vr_T] at ht2
    cases ht2; rfl
  subst e
  refine ⟨c, p, _, hgrun, hmine, hT, ?_, hdu, hlu⟩
  show (u.g.V.setThunk 0x40 tHdr 24 (box 0) 0).heap 0x80 = some F₁
  rw [huV]; decide

/-- **The same forcing from the closure's contract, its outcome**
(`ThunkForceShared.ownRun`): `F`'s application (`happ`, its shared
release, in its domain), then no marking (a scalar result: `MarkPhase`'s
other-threads-only alternative, the empty run; `hpub` vacuous), then the
store; `T` ends `[box 0, 0]`, the call holding what it held, in a
laid-out state of the discipline, and the run is a forcing's winner
outcome (`Outcome`, its first alternative). -/
example (E : RuntimeEnv A) : ∃ (c p : Nat → Nat) (u : RunState),
    GRun (OwnStepM A [] (fun a => Q a ∧ a ≠ 0x40) Q caller) (OtherStep A [] Q caller) c p σ u ∧
      u.mine = σ.mine ∧ (∃ hdr₂, u.g.V.heap 0x40 = some (hdr₂, .sealed .thunk 24 [box 0, 0])) ∧
      Discipline Q caller u ∧ u.Laid A caller ∧
      ThunkForceShared.Outcome A [] Q caller iSpecs E 0x40 (box 0) σ u := by
  obtain ⟨c, p, u, h, hm, hT, hd, hl, -, -, hO⟩ :=
    ThunkForceShared.ownRun (A := A) σ disc laid toks (GState.callIdle_nil rfl) (.inr rfl)
      (by decide) rfl (by decide) (by decide) hw₁ hz₁ (happ E) (hdom E fun _ => trivial)
      (fun _ => by decide)
      (fun u₀ _ _ _ _ _ _ _ =>
        ⟨u₀, .inl ⟨⟨_, _, .done _⟩, .inl (box_isScalar 0)⟩, rfl, fun h => absurd h (by decide)⟩)
  refine ⟨c, p, u, h, hm, hT, hd, hl, hO⟩

/-- **The same, the marking derived** (`ThunkForceShared.ownRunPrivate`):
the application's continuation is the result's privacy at the selected
outcome, here a scalar's (`ResultPrivate`'s first case); no marking
premise. -/
example (E : RuntimeEnv A) : ∃ (c p : Nat → Nat) (u : RunState),
    GRun (OwnStepM A [] (fun a => Q a ∧ a ≠ 0x40) Q caller) (OtherStep A [] Q caller) c p σ u ∧
      u.mine = σ.mine ∧ (∃ hdr₂, u.g.V.heap 0x40 = some (hdr₂, .sealed .thunk 24 [box 0, 0])) ∧
      Discipline Q caller u ∧ u.Laid A caller ∧
      ThunkForceShared.Outcome A [] Q caller iSpecs E 0x40 (box 0) σ u := by
  obtain ⟨c, p, u, h, hm, hT, hd, hl, -, -, hO⟩ :=
    ThunkForceShared.ownRunPrivate (A := A) σ disc laid toks (GState.callIdle_nil rfl) (.inr rfl)
      (by decide) rfl (by decide) (by decide) hw₁ hz₁ (happ E)
      (hdom E fun _ _ _ _ => .inl (box_isScalar 0)) (fun _ => by decide)
  refine ⟨c, p, u, h, hm, hT, hd, hl, hO⟩

end Scalar

end LeanObjectModelTests.OwnForceSharedMore
