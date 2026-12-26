/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.GlobalInv

/-!
# Tests for the gcd call's provenance (`LeanObjectModel/GcdProv.lean`)

A matched prefix of `lean_nat_gcd t t`, from the start of the real word
of a completed skeleton (`expands`, the value `2 ^ 63`, the least heap
`Nat`, one limb), at an entry meeting every premise of
`GcdTraceOn.holders_charged`: the entry (`entry₀`), the discipline at no
writer of the call's (`disc`), `Q t` and the call holding none of `t`.
`t` is persistent (count 0) and the caller holds one reference to it.
- **The prefix's three own edges are the runtime's steps and the word's
  actions** (`prefix_spine`):
  - two retains of `t` at count 0, `lean_inc_ref`'s no-op
    (`OwnStepS.prim`, `GcdIncOp`'s `.skip`; `retain_own`, `step₁`,
    `step₂`);
  - the state pair's adoption with both slots `t`, from its raw block,
    the call's token, whose bytes were written before it
    (`OwnStepS.alloc`, `AllocStep.adopt`, `adoptState`; `adopt_own`,
    `step₃`).
- **The aliased pair charges two unspent logged retains**
  (`alias_prefix`). The proof runs the invariants from the entry
  (`GcdInvCore.start`, `TempRunOn.Good.start`, `GcdChargedCuts.of_inv`)
  to the adoption's cut and applies `GcdCharged.alias` there.
- **Non-vacuity at a cut that is not the end** (`holder_prefix`): that cut
  holds a tracked holder, the pair, and `GcdCharged.holder_pos` charges
  its slots.

The entry's state, discipline, reader and word (`sN`, `s₀`, `wf₀`, `disc`,
`entry₀`, `expands`) are named for reuse by a full-trace witness. No full
`GcdTraceOn` trace is built here: the loop body and the exit await a
full-trace witness.
-/

namespace LeanObjectModelTests.GcdProv

open LeanObjectModel
open LeanObjectModelTests.GlobalInv (heldOf Check globalCount_of_check)

private abbrev A : AddrProfile := .aarch64_va48

/-! ## The entry -/

/-- The tracked operand `t`, at `0x40`. -/
abbrev t : Nat := 0x40

/-- `t`'s object: `2 ^ 63`, the least heap `Nat`, one limb, persistent (count 0). -/
def tObj : Obj := (⟨0, objectCsSz, 1, Layout.tagScalarArray⟩, .sarray 8 (bigNatBytes (2 ^ 63)))

/-- The operands of `lean_nat_gcd t t`, `a` tracked. -/
def gA : GcdArgs := ⟨t, t, 2 ^ 63, 2 ^ 63, .a⟩

/-- The state pair's header and object: `.ctor [t, t] []`, 24 bytes. -/
def hP : ObjHdr := ⟨1, 24, 2, 0⟩
def pairTT : Obj := (hP, .ctor [t, t] [])

def l₀ : List (Nat × Obj) := [(t, tObj)]

/-- The view: `t` in its block, the pair's block `(0x1000, 24)` pending. -/
def V₀ : AllocView := ⟨.ofList l₀, [(0x1000, 24)], [(t, tObj.extent)]⟩

/-- The bytes: `t` encoded, and the pair's initialization already written
in its raw block. -/
def l₁ : List (Nat × Obj) := [(t, tObj), (0x1000, pairTT)]
def rd₀ : ByteReader := readerOf l₁

/-- The protected objects and the caller's holdings: `t`, one reference. -/
abbrev Q : Nat → Prop := (· = t)
abbrev hf : Nat → Nat := heldOf [(t, 1)]

/-- The states before the adoption: the call holding `n` references to
`t`, the caller one, the pair's raw block the call's token, nothing in
flight. -/
def sN (n : Nat) : RunState :=
  ⟨⟨V₀, rd₀, heldOf [(t, n + 1)], [], [], [], [(0x1000, 24)], [], [], []⟩, heldOf [(t, n)],
    (· = (0x1000, 24)), fun _ => False, none⟩

/-- The entry state: the call holding none of `t`. -/
abbrev s₀ : RunState := sN 0

theorem nd₀ : (l₀.map (·.1)).Nodup := by decide

theorem tObj_extent : tObj.extent = 32 := by decide

/-- **The entry's view is consistent with its bytes.** -/
theorem wf₀ : V₀.WF A rd₀ := by
  have hnd₁ : (l₁.map (·.1)).Nodup := by decide
  have hl₁ : HeapListOK A l₁ := by decide
  have hl₀ : HeapListOK A l₀ := by decide
  have hlk : ∀ {a o}, (V₀.heap a = some o) → a = t ∧ o = tObj := fun {a o} h => by
    have := (lookup_eq_some_iff nd₀).1 h
    simp only [l₀, List.mem_singleton, Prod.mk.injEq] at this
    exact this
  refine ⟨(encodes_ofList_iff nd₀ _).mpr ⟨fun p hp => ?_, hl₀.2.1, hl₀.2.2⟩, by decide,
    fun b hb => ?_, by decide, fun b hb => ?_, hl₁.readerOf_within⟩
  · obtain ⟨hok, hwf, hen⟩ := hl₀.1 p hp
    have hp₁ : p ∈ l₁ := by simp only [l₀, List.mem_singleton] at hp; subst hp; simp [l₁]
    exact .of_encode hok hwf hen
      (readerOf_bytesAt hnd₁ (fun q hq => (hl₁.1 q hq).2.1) hl₁.2.2 hp₁)
  · simp only [V₀, List.mem_singleton] at hb
    subst hb
    refine ⟨by decide, by decide, fun a o h => ?_, fun c hc hne => by simp_all [V₀]⟩
    obtain ⟨rfl, rfl⟩ := hlk h
    rw [tObj_extent]; decide
  · simp only [V₀, List.mem_singleton] at hb
    subst hb
    refine ⟨⟨tObj, rfl, by rw [tObj_extent]; exact Nat.le_refl _⟩, fun c oc hc hne => ?_, fun q hq => ?_, by decide⟩
    · exact absurd (hlk hc).1 hne
    · simp only [V₀, List.mem_singleton] at hq; subst hq; rw [tObj_extent]; decide

/-- **The entry**: `t` the `Nat` `2 ^ 63`, nothing of the call's in flight. -/
theorem entry₀ : GcdEntry 0 gA s₀ := by
  have hN : IsNat s₀.g.V.heap t (2 ^ 63) := by
    unfold IsNat
    simp only [show ¬ SmallNat (2 ^ 63) from by decide, ↓reduceIte]
    exact ⟨⟨by decide, _, _, rfl, rfl, rfl⟩, by decide⟩
  exact ⟨by simp [ClosedEntry, GState.releasers, sN], by simp [sN], hN, hN⟩

/-- The word: one division and the exit. -/
def word : List GcdAct :=
  [.inc .refA .skip, .inc .refB .skip, .adoptState, .retireState, .freeState, .inc .divY .skip,
    .dec .divY .whole, .dec .divX .whole, .bindRes, .retireRes, .dec .quot .whole, .initSlot0,
    .readopt, .inc .st0 .skip, .retireFinal, .dec .fin0 .whole, .retireZero, .linkZero,
    .freeFinal, .freeZero]

theorem expands : GcdExpands (2 ^ 63) (2 ^ 63) [] word :=
  ⟨3, _, rfl, .cons (.retainA .skip) <| .cons (.retainB .skip) <| .cons .adoptState <|
    .cons .retireState <| .cons .freeState <| .cons (.retainDiv .skip) <|
    .cons (.dropDivisor .whole) <| .cons (.dropDividend .whole) <| .cons .publishScratch <|
    .cons .retireResult <| .cons (.dropQuot .whole) <| .cons .initSlot0 <| .cons .readoptResult <|
    .cons (.retainResult .skip) <| .cons .retireFinal <| .cons (.dropFinal0 .whole) <|
    .cons .retireZero <| .cons .linkZero <| .cons .freeFinal <| .cons .freeZero .nil⟩

/-! ## The discipline at the entry -/

theorem held_le (q : Nat) : s₀.mine q + hf q ≤ s₀.g.held q := by
  show heldOf [(t, 0)] q + heldOf [(t, 1)] q ≤ heldOf [(t, 1)] q
  by_cases h : q = t
  · subst h; decide
  · simp [heldOf, List.lookup, beq_false_of_ne h]

theorem callAcc : CallAccessible hf s₀ t := .root (.inl (by decide))
theorem tl : s₀.ThreadLocal hf := RunState.threadLocal_of_ofList l₀

/-- **The discipline at the entry**: `t` persistent, reached by the
caller's reference; the pair's raw block the call's token. -/
theorem disc₀ : Discipline Q hf s₀ where
  noCallLoan _ h := by cases h
  inv := show GlobalInv V₀ (heldOf [(t, 1)]) [] [] from
    ⟨globalCount_of_check (l := l₀) (hl := [(t, 1)]) (by decide), fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl held_le
  committed := RunState.committed_of_nil rfl held_le
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList l₀
  threadLocal := tl
  present a ha := by subst ha; rfl
  notDeleting _ _ h := by cases h
  retained a o ha ho h := by subst ha; cases ho; exact absurd h (by decide)
  owned a o ha ho hu := by subst ha; cases ho; exact absurd hu (by decide)
  staleSource _ _ h := absurd h (by simp [sN])
  pendingEdge := .of_nil (by simp [sN]) fun _ _ => by simp [sN]
  deletions := .empty rfl rfl
  tokens := ⟨fun _ _ h => h, fun b h => by
    rcases h with h | h
    · subst h; simp [sN]
    · exact h.elim⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne

theorem disc : DisciplineS Q (fun _ => False) hf [] s₀ := (DisciplineS.iff_nil rfl).mpr disc₀

/-! ## The two retains of `t`, at count 0 -/

/-- `heldOf [(t, n + 1)]` is `heldOf [(t, n)]` and one more reference to `t`. -/
theorem heldOf_succ (n : Nat) : heldOf [(t, n + 1)] = fun q => heldOf [(t, n)] q + single t q - 0 := by
  funext q
  by_cases h : q = t
  · subst h; simp [heldOf, single, List.lookup]
  · simp [heldOf, single, List.lookup, h, beq_false_of_ne h]

theorem incRefN_zero : incRefN 0 1 = 0 := by decide

/-- **`lean_inc_ref` of the persistent `t` writes and changes nothing.** -/
theorem inc_t : IncRefN t 1 V₀ rd₀ (.ok (V₀, rd₀)) := by
  obtain ⟨o, ho, -, -, hb, -⟩ := wf₀.countWordAt (c := t) (o := tObj) rfl
  cases ho
  refine ⟨tObj, rfl, ?_, fun _ _ => rfl, ?_⟩
  · show V₀ = { V₀ with heap := V₀.heap.setRc t (incRefN 0 1) }
    rw [incRefN_zero]
    cases hV : V₀ with
    | mk H P B =>
      have hH : H = V₀.heap := by rw [hV]
      congr 1
      funext c
      by_cases h : c = t
      · subst h; rw [hH]; rfl
      · simp [LeanHeap.setRc, h]
  · show BytesAt rd₀ t (rcBytes (incRefN 0 1))
    rw [incRefN_zero]; exact hb

/-- **The retain at count 0 is a whole primitive of its domain**, the
invariant after it given. -/
theorem retain_env (n : Nat) (hinv : (sN (n + 1)).g.Inv) :
    EnvPrimX A (fun _ => 0) (single t) (sN n).g (sN (n + 1)).g :=
  ⟨.incRefN (o := tObj) List.not_mem_nil rfl (by unfold RcRange; decide) (wf₀.countWordAt rfl)
      (fun o ho hne => by cases ho; exact absurd incRefN_zero hne) (by decide) (.inr (by decide))
      inc_t,
    heldOf_succ (n + 1), rfl, hinv, rfl, rfl, rfl, rfl, rfl⟩

/-- **The retain is an own edge of the call** (`OwnStepS.prim`): `t` reached by
the caller's reference, its count left at 0. -/
theorem retain_own (n : Nat) (hinv : (sN (n + 1)).g.Inv) (W : List Nat) (Ψ : RetPolicy) :
    OwnE_R A Ψ Q Q 0 hf W .idle (fun _ => 0) (single t) (sN n) (sN (n + 1)) .idle :=
  .inl ⟨rfl, rfl, .prim (retain_env n hinv) (fun _ _ _ _ _ => rfl) (fun _ => Nat.zero_le _)
    (heldOf_succ n) (fun x hx => by
      have hx : x = t := by
        rcases hx with hx | hx
        · exact absurd rfl hx
        · exact Classical.byContradiction fun h => by simp [single, h] at hx
      rw [hx]; exact .inr (.root (.inl (by simp [sN, heldOf, List.lookup]))))
    rfl rfl (GState.callIdle_nil rfl) rfl rfl⟩

theorem inv₁ : (sN 1).g.Inv :=
  ⟨globalCount_of_check (l := l₀) (hl := [(t, 2)]) (by decide), fun _ h => by cases h⟩
theorem inv₂ : (sN 2).g.Inv :=
  ⟨globalCount_of_check (l := l₀) (hl := [(t, 3)]) (by decide), fun _ h => by cases h⟩

/-- The cursors: the word's start, then `a`'s and `b`'s references
resolved. -/
def c₀ : GcdCursor := GcdCursor.start word
def c₁ : GcdCursor := { c₀.afterRc gA t true .refA with rest := word.drop 1 }
def c₂ : GcdCursor := { c₁.afterRc gA t true .refB with rest := word.drop 2 }

/-- **The first retain is `GcdStep`'s `inc refA skip`.** -/
theorem step₁ (W : List Nat) :
    GcdStep A Q 0 hf gA W .idle (fun _ => 0) (single t) (sN 0) (sN 1) .idle c₀ c₁ :=
  ⟨by unfold GcdRoles; decide, .inl ⟨[], .inc .refA .skip, c₀, rfl, rfl, rfl, t, rfl,
    ⟨rfl, rfl, fun _ => rfl, fun _ => rfl, retain_env 0 inv₁, ⟨tObj, rfl, .inl rfl⟩, inc_t⟩, rfl⟩⟩

/-- **The second retain is `GcdStep`'s `inc refB skip`**: `b`'s reference, the
same address. -/
theorem step₂ (W : List Nat) :
    GcdStep A Q 0 hf gA W .idle (fun _ => 0) (single t) (sN 1) (sN 2) .idle c₁ c₂ :=
  ⟨by unfold GcdRoles; decide, .inl ⟨[], .inc .refB .skip, c₁, rfl, rfl, rfl, t, rfl,
    ⟨rfl, rfl, fun _ => rfl, fun _ => rfl, retain_env 1 inv₂, ⟨tObj, rfl, .inl rfl⟩, inc_t⟩, rfl⟩⟩

/-! ## The state pair adopted with both slots `t` -/

/-- After the adoption: the pair published at `0x1000`, the call's two
references to `t` moved into its slots, its own reference to the pair
gained, the raw block consumed. -/
def V₃ : AllocView := V₀.publish 0x1000 pairTT
def raw₃ : List (Nat × Nat) := [(0x1000, 24)].erase (0x1000, 24)
def s₃ : RunState :=
  ⟨⟨V₃, rd₀, fun q => heldOf [(t, 3)] q + single 0x1000 q - pairTT.2.refs.count q, [], [], [],
      raw₃, [], [], []⟩,
    fun q => heldOf [(t, 2)] q + single 0x1000 q - pairTT.2.refs.count q,
    fun b => (b = (0x1000, 24) ∨ b ∉ [(0x1000, 24)] ++ []) ∧ b ∈ raw₃ ++ [], fun _ => False, none⟩

def c₃ : GcdCursor :=
  { c₂ with rest := word.drop 3, ra := none, rb := none, st := some (.live 0x1000 t t) }

theorem pairTT_extent : pairTT.extent = 24 := by decide

theorem refs_le (n : Nat) (hn : 2 ≤ n) (q : Nat) : pairTT.2.refs.count q ≤ heldOf [(t, n)] q := by
  by_cases h : q = t
  · subst h
    have e : pairTT.2.refs.count t = 2 := by decide
    rw [e]; simp [heldOf, List.lookup]; omega
  · rw [List.count_eq_zero.2]
    · exact Nat.zero_le _
    · intro hm
      have hm' : q ∈ ([t, t] : List Nat).filter (fun w => !decide (IsScalar w)) := hm
      have : q ∈ [t, t] := List.filter_sublist.subset hm'
      simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at this
      exact h this

/-- **The allocator's adoption of `[t, t]` at `0x1000`** (`AllocStep.adopt`). -/
theorem adopt_alloc :
    AllocStep A (fun q => pairTT.2.refs.count q) (single 0x1000) (sN 2).g s₃.g :=
  .adopt (by rw [pairTT_extent]; exact List.mem_singleton_self _)
    (by rw [pairTT_extent]; exact List.mem_singleton_self _) rfl (by decide) rfl (refs_le 3 (by omega))
    rfl rfl rfl rfl rfl rfl (by rw [pairTT_extent]; rfl) rfl trivial

/-- The pair's bytes, written before its adoption, encode it. -/
theorem pair_objAt : ObjAt A rd₀ 0x1000 pairTT := by
  have hnd₁ : (l₁.map (·.1)).Nodup := by decide
  have hl₁ : HeapListOK A l₁ := by decide
  have hm : ((0x1000 : Nat), pairTT) ∈ l₁ := by simp [l₁]
  obtain ⟨hok, hwf, hen⟩ := hl₁.1 _ hm
  exact .of_encode hok hwf hen (readerOf_bytesAt hnd₁ (fun q hq => (hl₁.1 q hq).2.1) hl₁.2.2 hm)

/-- **The adoption is an own edge of the call** (`OwnStepS.alloc`): its raw
block the call's token, the pair encoded where it stands. -/
theorem adopt_own (W : List Nat) (Ψ : RetPolicy) :
    OwnE_R A Ψ Q Q 0 hf W .idle (fun q => pairTT.2.refs.count q) (single 0x1000) (sN 2) s₃ .idle :=
  .inl ⟨rfl, rfl, .alloc adopt_alloc (refs_le 2 (by omega)) rfl
    (fun b hb hn => by
      simp only [sN, List.append_nil, List.mem_singleton] at hb
      exact absurd hb hn)
    rfl rfl
    (fun x o h0 h1 => by
      have hx : x = 0x1000 := Classical.byContradiction fun hne => by
        simp only [s₃, V₃, AllocView.publish, hne, ↓reduceIte] at h1
        rw [show (sN 2).g.V.heap x = V₀.heap x from rfl, h1] at h0; cases h0
      subst hx
      simp only [s₃, V₃, AllocView.publish, ↓reduceIte, Option.some.injEq] at h1
      subst h1
      refine .inl ⟨pair_objAt, fun objs sc he y hy1 hy2 => ?_⟩
      cases he
      rw [pairTT_extent] at hy2
      simp [Layout.ctorObjsOff] at hy1
      omega)
    (fun x o hx _ _ => by subst hx; rfl)
    rfl (GState.callIdle_nil rfl) rfl rfl rfl⟩

/-- **The adoption is `GcdStep`'s `adoptState`**: the state bound live, both
slots `t`. -/
theorem step₃ (W : List Nat) :
    GcdStep A Q 0 hf gA W .idle (fun q => pairTT.2.refs.count q) (single 0x1000) (sN 2) s₃ .idle
      c₂ c₃ :=
  ⟨by unfold GcdRoles; decide, .inl ⟨[], .adoptState, c₂, rfl, rfl, rfl, rfl, rfl, rfl,
    fun _ hb => by simp [c₂, c₁, c₀, GcdCursor.rawBlocks, GcdPair.block, GcdCursor.start,
      GcdCursor.afterRc] at hb,
    0x1000, t, t, hP, rfl, rfl, by decide,
    fun b hb hx => by
      have e : gA.heapOps ++ c₂.liveAddrs = [t, t, t, t] := by decide
      rw [e] at hb
      simp_all,
    ⟨adopt_alloc, rfl, rfl⟩, rfl, rfl⟩⟩

/-! ## The matched prefix, and the provenance at its end -/

/-- The prefix: the two retains of `t` and the state's adoption. -/
def tr : List RunStep :=
  [⟨true, fun _ => 0, single t, sN 1⟩, ⟨true, fun _ => 0, single t, sN 2⟩,
    ⟨true, fun q => pairTT.2.refs.count q, single 0x1000, s₃⟩]

theorem noCheck (s : RunState) (h : s.g.pend = []) (tid a : Nat) :
    ¬ 0 < s.g.pend.count (.staleCheck tid a) := by simp [h]

theorem noWriter (s : RunState) (h : s.g.pend = []) (W : List Nat) :
    ¬ ∃ w ∈ s.g.writers, w.dst ∈ W := by
  rintro ⟨w, hw, -⟩; simp [GState.writers, h] at hw

/-- **The gcd call's spine over the prefix**, from the start of the real
`gcd t t` word at the entry: three own edges (`GcdOwnE`), each the
runtime's step and the word's next action. -/
theorem prefix_spine (Ψ : RetPolicy) :
    GRunS.SeqOn A Ψ (PhaseR × GcdCursor) (GcdOwnE A Ψ Q Q 0 hf gA) (GcdEnvE 0) Q (fun _ => False)
      0 hf [] (.idle, c₀) s₀ tr (.idle, c₃) := by
  have e₁ : GcdOwnE A Ψ Q Q 0 hf gA [] (.idle, c₀) (fun _ => 0) (single t) (sN 0) (sN 1)
      (.idle, c₁) := ⟨retain_own 0 inv₁ _ Ψ, step₁ _⟩
  have e₂ : GcdOwnE A Ψ Q Q 0 hf gA ((sN 0).g.callW [] (sN 1).g) (.idle, c₁) (fun _ => 0)
      (single t) (sN 1) (sN 2) (.idle, c₂) := ⟨retain_own 1 inv₂ _ Ψ, step₂ _⟩
  have e₃ : GcdOwnE A Ψ Q Q 0 hf gA ((sN 1).g.callW ((sN 0).g.callW [] (sN 1).g) (sN 2).g)
      (.idle, c₂) (fun q => pairTT.2.refs.count q) (single 0x1000) (sN 2) s₃ (.idle, c₃) :=
    ⟨adopt_own _ Ψ, step₃ _⟩
  have hc : ∀ (s : RunState), s.g.pend = [] → ∀ a, ¬ 0 < s.g.pend.count (.staleCheck 0 a) :=
    fun s h a => noCheck s h 0 a
  exact .own e₁ (fun a h => absurd h (hc _ rfl a)) (fun h => absurd h (noWriter _ rfl _))
    (fun h => absurd h (noWriter _ rfl _)) <|
    .own e₂ (fun a h => absurd h (hc _ rfl a)) (fun h => absurd h (noWriter _ rfl _))
    (fun h => absurd h (noWriter _ rfl _)) <|
    .own e₃ (fun a h => absurd h (hc _ rfl a)) (fun h => absurd h (noWriter _ rfl _))
    (fun h => absurd h (noWriter _ rfl _)) <| .done _ _ _

/-- The charged spine carries the provenance to its end. -/
theorem charged_end {Ψ : RetPolicy} {Q : Nat → Prop} {tid : Nat} {hf : Nat → Nat} {g : GcdArgs}
    {t : Nat} {W : List Nat} {x xₑ : PhaseR × GcdCursor × List TempEv} {s : RunState}
    {tr : List RunStep}
    (h : GRunS.SeqOn A Ψ (PhaseR × GcdCursor × List TempEv) (GcdChargedOwnE A Ψ Q tid hf g t)
      (GcdChargedEnvE tid g t) Q (fun _ => False) tid hf W x s tr xₑ)
    (hc : GcdCharged g t W x s) : GcdCharged g t (GRunS.endW W s tr) xₑ (RunStep.last s tr) := by
  induction h with
  | done => exact hc
  | own step _ _ _ _ ih => exact ih step.2.2.2
  | env _ frame _ ih => exact ih frame.2.2.2

/-- **The aliased state pair charges two unspent logged retains** on a
matched prefix of `gcd t t`: from the entry's discipline and invariant
(`GcdInvCore.start`, `TempRunOn.Good.start`), the charged spine over the
prefix (`GcdChargedCuts.of_inv`), its provenance at the adoption's cut,
and `GcdCharged.alias` there. -/
theorem alias_prefix (Ψ : RetPolicy) :
    ∃ log, GcdCharged gA t [] (.idle, c₃, log) s₃ ∧ 2 ≤ tempExcess (log.map TempEv.kind) := by
  have ht : gA.target = some t := by decide
  obtain ⟨hI₀, hT₀⟩ := GcdInvCore.start (Q := Q) (hf := hf) entry₀ expands disc ht (by decide)
  have hG₀ : TempRunOn.Good Q (fun _ => False) hf t scalarInv [] s₀ (gcdT gA t c₀ s₀) [] := by
    rw [show c₀ = GcdCursor.start word from rfl, hT₀]
    exact TempRunOn.Good.start disc ((scalarFill_ok (A := A) (Ψ := Ψ) (Q₀ := Q) (tid := 0)
      (Φ := PhaseR) (relOf := relOfR)).init disc)
  obtain ⟨log, hc, -⟩ := GcdChargedCuts.of_inv (Q := Q) (hf := hf) entry₀ ht (show Q t from rfl) (prefix_spine Ψ) [] hI₀ hG₀
  have he := charged_end hc (GcdCharged.of_good hI₀ hG₀)
  have hW : GRunS.endW [] s₀ tr = [] := he.1
  rw [hW] at he
  refine ⟨[] ++ log, he, he.alias (GcdEntry.target_not_scalar entry₀ ht) rfl (h := hP) ?_⟩
  rfl

/-- **Non-vacuity at a cut that is not the end**: the adoption's cut holds a
tracked holder, the state pair at `0x1000`, with words of the call still
to run; `GcdCharged.holder_pos` charges its two slots there. -/
theorem holder_prefix (Ψ : RetPolicy) :
    gcdHolders t c₃ = [0x1000] ∧ c₃.rest ≠ [] ∧
      ∃ log, GcdCharged gA t [] (.idle, c₃, log) s₃ ∧
        ((if t = t then 1 else 0) + (if t = t then 1 else 0) : Int) ≤
          tempExcess (log.map TempEv.kind) := by
  refine ⟨by decide, by decide, ?_⟩
  obtain ⟨log, he, -⟩ := alias_prefix Ψ
  exact ⟨log, he, he.holder_pos (GcdEntry.target_not_scalar entry₀ (by decide)) rfl (.inl rfl)
    (h := hP) rfl⟩

end LeanObjectModelTests.GcdProv
