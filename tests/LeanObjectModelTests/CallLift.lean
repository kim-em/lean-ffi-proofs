/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.GlobalInv
import LeanObjectModelTests.CallRules
import LeanObjectModelTests.CallCheck

/-!
# The lift of a call's operations: what its domain asks, on small heaps

The domain of an operation lifted to the call's own steps
(`LiftStepOK`, `CallLift.lean`), and the conditions on the call's entry
it follows from (`LiftEntry`), on small heaps: each clause of the domain
is exercised by a legal operation (`CallStep`) from a laid-out lifted
state of the discipline with well-formed tokens, where the clause fails,
at an entry where the matching entry condition fails (the ledger
premise `reads` at the pending acquisition, an entry outside the
discipline, `κP_not_disc`; `protect` at the protected
string and the shared protected constructor; `roots` at the global
another thread holds; `storage` at the constructor with no allocator
record, the oversized block and the child at `2 ^ 48`); `ranges` fails
at an object past `m_rc`'s range the call does not read, a check of the
field alone. The write's `¬ Q` and `StaleOnly` clauses and the retain's
`Q` clause have no fixture of their own (the free's and the drop's are
the same conditions).

- **A pending acquisition without a lender** (`incPending`: count
  `1 = 2 - 1`), an entry outside the discipline (its `pendWF`,
  `κP_not_disc`): a drop of the string at count 1 there meets the drop's
  clause, which no longer reads the ledger (`κP_dropClause`, tied to
  `LiftStepOK` by projection), and fails `LiftStepOK` only through the
  free's `StaleOnly` (the drop and the free reach the same call state);
  a free of it there fails the free's `StaleOnly` clause.
- **No run of own steps reaches the lifted next state**, for any skips
  recorded, since every such run keeps the discipline (`GRun.call`):
  - a free and a drop of a string the caller protects (`Q`), held by
    the call alone, the free's `¬ Q` clause and the drop's
    `DropTouches` clause: the lifted next state has an object of `Q`
    gone (`Discipline.present`).
- **The clause is not implied** by the discipline, the layout, the
  tokens and the operation's rules, at a legal operation (no own step
  of the lift's takes it, the own rule asking the same):
  - a retain of a declared global another thread alone holds (the
    retain's roots clause: the call reads it through no reference it or
    its caller holds);
  - a drop freeing a constructor with no allocator record (the drop's
    backing clause);
  - a drop freeing, through the deletion worklist, a child at `2 ^ 48`
    on `aarch64_va52` (the drop's packability clause);
  - a free of a string whose recorded block is larger than its extent
    (`FreeObject` frees any block at its base; the free's
    `AllocBacked` clause, the sized free's size).
- **A rule before KEEPS, now in the domain**: a rewrite taking out the
  reference to a multi-threaded object the caller protects and holds
  fails the write's clause before KEEPS (over every slot and owning
  edge, which implies the frame-independent stable-slot `UpdateKeepQ`;
  both fail here, `write_keepQ_fails`); the domain no longer asks it:
  the rewrite meets `LiftStepOK` (`write_gate`) and lifts
  (`write_lifts_run`, `write_lifts`), its retention derived from its
  object's exclusivity.
- **A lift in the domain**: the drop of a string the call alone holds,
  a run of own steps to the lifted next state (`CallStep.liftOwn`), and
  from its entry, every entry condition met, with no per-step premise
  (`LegalRun.liftOwn_entry`).
- **A write keeps a string's UTF-8** (`CallStep.write`'s premise): the
  empty string at capacity 2 rewritten to `"a"` is a legal write; to the
  byte `0xFF`, which is no UTF-8, every other premise holds and the
  UTF-8 one fails, and the replay's check (`utf8KeptB`) rejects it.
-/

namespace LeanObjectModelTests.CallLift

open LeanObjectModel LeanObjectModelTests LeanObjectModelTests.GlobalInv

private abbrev A : AddrProfile := .aarch64_va48

/-! ## Shared facts -/

/-- A run of the call's own steps from a state of the discipline keeps
it: a state where an object is gone that a thread holds is reached by
none. -/
theorem no_run_held {Q : Nat → Prop} {hf : Nat → Nat} {σ τ : RunState} {a : Nat}
    (hd : Discipline Q hf σ) (h0 : τ.g.V.heap a = none) (hh : τ.g.held a ≠ 0) :
    ¬ ∃ c p, GRun (OwnStep A [] Q hf) (OtherStep A [] Q hf) c p σ τ := fun ⟨_, _, hr⟩ => by
  obtain ⟨S, -, -, -, -, hU, -⟩ := (hr.call hd).2.1.1
  exact hh (hU a (.inr h0)).1

/-- Nor a state where an object of `Q` is gone. -/
theorem no_run_present {Q : Nat → Prop} {hf : Nat → Nat} {σ τ : RunState} {a : Nat}
    (hd : Discipline Q hf σ) (hQ : Q a) (h0 : τ.g.V.heap a = none) :
    ¬ ∃ c p, GRun (OwnStep A [] Q hf) (OtherStep A [] Q hf) c p σ τ := fun ⟨_, _, hr⟩ => by
  have := (hr.call hd).1.present a hQ
  rw [h0] at this; cases this

/-- A string at count 1 is the whole of what a drop of it exhausts. -/
theorem str_exhausts {V : AllocView} (h : V.heap 0x40 = some (strObj 1)) :
    DropExhausts V.heap 0x40 0x40 :=
  .mk (n := 1) [] h (by decide) List.nodup_nil (fun _ h => nomatch h) (by simp [edgesFrom])

/-- The call's one reference, to the string. -/
theorem argRefs_le {n : Nat} (hn : 1 ≤ n) (q : Nat) : argRefs [0x40] q ≤ heldOf [(0x40, n)] q := by
  by_cases e : q = 0x40
  · subst e; simp [argRefs, heldOf, IsScalar]; omega
  · simp [argRefs, Ne.symm e]

theorem argRefs_ne {q : Nat} (e : q ≠ 0x40) : argRefs [0x40] q = 0 := by
  simp [argRefs, Ne.symm e]

theorem str_backed : AllocBacked (strView 1) 0x40 (strObj 1) := by
  show (0x40, (strObj 1).extent) ∈ [(0x40, 33)]
  rw [strObj_extent]; exact List.mem_cons_self

/-- The string's bytes. -/
def rd₁ : ByteReader := readerOf [(0x40, strObj 1)]

/-- The string freed: no object, no block. -/
def V₀ : AllocView := { strView 1 with heap := fun _ => none, blocks := (strView 1).blocks.filter fun b => b.1 ∉ [0x40] }

theorem str_del : Deletion (strView 1).heap 0x40 [0x40] (fun _ => none) where
  nodup := by decide
  head := rfl
  lifo := ⟨1, by decide⟩
  order := by
    intro i hi
    simp only [List.length_singleton, Nat.lt_one_iff] at hi; subst hi
    refine ⟨strObj 1, rfl, ?_⟩
    simp [edgesFrom, strObj]; decide
  freed _ _ := rfl
  survivors c o hc hcF := absurd (strView_heap 1 c o hc).1 (by simpa using hcF)
  absent _ _ := rfl

/-- `lean_dec_ref` of the string at count 1 frees it. -/
theorem str_drop : DecRef 0x40 (strView 1) rd₁ (.ok (V₀, rd₁)) :=
  ⟨strObj 1, rfl, by
    show ∃ F H', Deletion (strView 1).heap 0x40 F H' ∧ _ ∧ _
    exact ⟨[0x40], fun _ => none, str_del, rfl, fun _ _ _ _ => rfl, fun _ _ _ _ h => by cases h⟩⟩

/-- `lean_free_object` of the string frees it and its block. -/
theorem str_free : FreeObject 0x40 (strView 1) rd₁ (.ok ((strView 1).freeObj 0x40, rd₁)) :=
  ⟨strObj 1, 33, rfl, by simp [strView], rfl, fun _ _ => rfl⟩

theorem str_taskFree : TaskFree (strView 1).heap 0x40 :=
  taskFree_of fun c o ho size fs => by obtain ⟨-, rfl⟩ := strView_heap 1 c o ho; nofun

theorem str_tokens (g : GState) (hr : g.raw = []) (hv : g.resv = []) (hp : g.V.pending = [])
    (mine hf) {cw : Option Nat} : (RunState.mk g mine (fun _ => False) hf cw).g.TokensOK := by
  refine ⟨by simp [hr, hv], ?_, ?_, ?_⟩ <;> intro b hb <;> simp [hr, hv, hp] at hb

/-- The call at its entry `CallState.entry [0x40] (strView 1) rd₁`. -/
def s₀ : CallState := CallState.entry [0x40] (strView 1) rd₁

/-- After the drop. -/
def t₀ : CallState := ⟨V₀, rd₁, fun q => s₀.held q - if q = 0x40 then 1 else 0, [], []⟩

/-- After the free. -/
def t₁ : CallState :=
  ⟨(strView 1).freeObj 0x40, rd₁,
    fun q => s₀.held q - (if q = 0x40 then 1 else 0) + (strObj 1).2.refs.count q, [], []⟩

theorem s₀_drop (E : RuntimeEnv A) (G : Nat → Prop) : CallStep E G s₀ t₀ :=
  .drop (by decide) str_taskFree str_drop

theorem s₀_free (E : RuntimeEnv A) (G : Nat → Prop) : CallStep E G s₀ t₁ :=
  .free (o := strObj 1) (by decide) rfl rfl trivial str_free

/-! ## A pending acquisition: the drop's ledger clause and the free's `StaleOnly`

The string at count 1; the call holds one reference, another thread the
other, whose increment is pending (`incPending`): `1 = 2 - 1`. The drop
and the free are legal for the call, which holds the count's one
reference; each frees the string another thread holds. The pending
acquisition has no lender (nothing records what the thread acquires
from), so the state is outside the discipline (`Discipline.pendWF`): a
recorded lender keeps the count above the call's references
(`Discipline.noSrcless_of_exhausts`), and the steps' ledger clauses are
then the discipline's at a pending increment. -/

/-- The call's entry: all threads hold two references, the call one. -/
def κP : RunState :=
  ⟨⟨strView 1, rd₁, heldOf [(0x40, 2)], [.incPending 0x40], [], [], [], [], [], []⟩, argRefs [0x40],
    fun _ => False, fun _ => False, none⟩

theorem κP_lift : κP.lift [] s₀ = κP :=
  RunState.lift_entry rfl (argRefs_le (by decide)) fun _ h => h

/-- Outside the discipline: the pending acquisition has no operation in
flight, no lender. -/
theorem κP_not_disc : ¬ Discipline (fun _ => False) (fun _ => 0) κP := fun h =>
  absurd (h.pendWF.ledger 0x40) (by simp [κP, GState.pendAcq])

theorem κP_laid : κP.Laid A (fun _ => 0) := (strView_wf 1 (by decide)).laid.laidOff

theorem κP_tokens : κP.g.TokensOK := str_tokens _ rfl rfl rfl _ _

/-- **A pending acquisition without a lender is the discipline's to
reject**: the drop is legal and its lifted entry laid out with
well-formed tokens, and the pending acquisition is an entry about the
string it exhausts without a source; the drop's domain (`LiftStepOK`)
asks nothing of the ledger (`Discipline.src_of_exhausts` gives it of a
state of the discipline), and the entry is outside the discipline
(`κP_not_disc`, its `pendWF`). -/
example (E : RuntimeEnv A) (G : Nat → Prop) :
    CallStep E G s₀ t₀ ∧ ¬ Discipline (fun _ => False) (fun _ => 0) (κP.lift [] s₀) ∧
      (κP.lift [] s₀).Laid A (fun _ => 0) ∧ (κP.lift [] s₀).g.TokensOK ∧
      InFlight.incPending 0x40 ∈ (κP.lift [] s₀).g.L := by
  rw [κP_lift]
  exact ⟨s₀_drop E G, κP_not_disc, κP_laid, κP_tokens, by simp [κP]⟩

/-- The drop's clause of `LiftStepOK` for this transition, written out:
it does not mention the lifted state, so not its ledger. -/
def κP_dropClause : Prop :=
  ∀ a, 0 < s₀.held a → DecRef a s₀.view s₀.bytes (.ok (t₀.view, t₀.bytes)) →
    t₀.held = (fun q => s₀.held q - if q = a then 1 else 0) →
    (∀ c, DropExhausts s₀.view.heap a c → ∀ o, s₀.view.heap c = some o →
      AllocBacked s₀.view c o ∧ (c ≠ a → Packable c)) ∧
    (∀ x o, (fun _ => False) x → s₀.view.heap x = some o → 0 < o.1.rc →
      ¬ DropTouches s₀.view.heap a x)

/-- **The same drop meets the drop's clause** at `κP`: the clause is
`LiftStepOK`'s second component there (the projection checks that, so a
ledger conjunct about `κP`'s sourceless entry would not typecheck), and
it holds: what the drop frees is allocator-backed and packable, and
nothing is protected. `LiftStepOK` as a whole still fails at `κP` for
this transition, through the free's `StaleOnly` (the string's drop at
count 1 and its free reach the same call state, below). -/
example (G : Nat → Prop) :
    (LiftStepOK (fun _ => False) (fun _ => 0) G (κP.lift [] s₀) s₀ t₀ → κP_dropClause) ∧
      κP_dropClause :=
  ⟨fun h => h.2.1, fun _ _ _ _ =>
    ⟨fun c _ o ho => by
      obtain ⟨rfl, rfl⟩ := strView_heap 1 c o ho
      exact ⟨str_backed, fun _ => by unfold Packable; decide⟩,
     fun _ _ h => h.elim⟩⟩

/-- **The free's `StaleOnly` clause, at the same state**: the free legal
at count 1, the pending acquisition an entry about the string that is
not `stale`. -/
example (E : RuntimeEnv A) (G : Nat → Prop) :
    CallStep E G s₀ t₁ ∧ ¬ LiftStepOK (fun _ => False) (fun _ => 0) G (κP.lift [] s₀) s₀ t₁ := by
  rw [κP_lift]
  refine ⟨s₀_free E G, fun h => ?_⟩
  have := (h.2.2.2 0x40 (strObj 1) (by decide) rfl rfl str_free rfl).2.1 (.incPending 0x40)
    (by simp [κP]) rfl
  simp [InFlight.src] at this

/-! ## A protected string: the free's `¬ Q` and the drop's `DropTouches`

The string at count 1, protected by the caller (`Q`), held by the call
alone: no other thread reaches it. A callee that frees or drops it is
legal; the caller's protected object is then gone. -/

def κQ : RunState :=
  ⟨⟨strView 1, rd₁, argRefs [0x40], [], [], [], [], [], [], []⟩, argRefs [0x40],
    fun _ => False, fun _ => False, none⟩

def Qs : Nat → Prop := (· = 0x40)

theorem κQ_lift : κQ.lift [] s₀ = κQ :=
  RunState.lift_entry rfl (fun _ => Nat.le_refl _) fun _ h => h

/-- No owning path from no root, in the string's heap (it has no edges). -/
theorem str_noReach {L : List InFlight} {P R : Nat → Prop} (hR : ∀ r, ¬ R r) {x : Nat} :
    ¬ OwnedReach (strView 1).heap L P R x := by
  intro h
  induction h with
  | root h => exact hR _ h
  | edge _ ho hlt _ _ =>
    obtain ⟨-, rfl⟩ := strView_heap 1 _ _ ho
    simp [strObj, ObjBody.refs, ObjBody.fields] at hlt

theorem str_rc {r : Nat} {o : Obj} (h : (strView 1).heap r = some o) : o.1.rc = 1 := by
  obtain ⟨-, rfl⟩ := strView_heap 1 _ _ h; rfl

theorem κQ_disc : Discipline Qs (fun _ => 0) κQ where
  noCallLoan _ h := by cases h
  inv := by
    show GlobalInv (strView 1) (argRefs [0x40]) [] []
    have e : argRefs [0x40] = heldOf [(0x40, 1)] := funext fun q => by
      by_cases e : q = 0x40
      · subst e; decide
      · rw [argRefs_ne e]; simp [heldOf, e]
    rw [e]; exact ⟨globalCount_of_check (l := [(0x40, strObj 1)]) (by decide), fun _ h => nomatch h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun _ => Nat.le_refl _
  committed := RunState.committed_of_nil rfl fun _ => Nat.le_refl _
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList _
  present a ha := by subst ha; rfl
  notDeleting _ _ h := by cases h
  retained _ o _ ho h := absurd (str_rc ho) (by intro e; rw [e] at h; exact absurd h (by decide))
  owned _ _ _ _ _ := ⟨str_noReach fun r hr => hr.elim (fun h => by simp [κQ] at h <;> omega)
      fun ⟨⟨_, ho, h0⟩, _⟩ => absurd (str_rc ho) (by rw [h0]; decide),
    str_noReach fun _ h => by cases h⟩
  staleSource _ _ h := absurd h (by simp [κQ])
  pendingEdge := .of_nil (by simp [κQ]) fun _ _ => by simp [κQ]
  deletions := .empty rfl rfl
  tokens := ⟨fun _ h => (by cases h), fun _ h => (by rcases h with h | h <;> cases h)⟩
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

theorem κQ_laid : κQ.Laid A (fun _ => 0) := (strView_wf 1 (by decide)).laid.laidOff

theorem κQ_tokens : κQ.g.TokensOK := str_tokens _ rfl rfl rfl _ _

/-- **The free's `¬ Q` clause is needed**: the free of the protected
string is legal, its lifted entry a laid-out state of the discipline
with well-formed tokens, and no run of own steps reaches the lifted next
state, where it is gone. -/
example (E : RuntimeEnv A) (G : Nat → Prop) :
    CallStep E G s₀ t₁ ∧ Discipline Qs (fun _ => 0) (κQ.lift [] s₀) ∧
      (κQ.lift [] s₀).Laid A (fun _ => 0) ∧ (κQ.lift [] s₀).g.TokensOK ∧
      ¬ LiftStepOK Qs (fun _ => 0) G (κQ.lift [] s₀) s₀ t₁ ∧
      ∀ K, ¬ ∃ c p, GRun (OwnStep A [] Qs (fun _ => 0)) (OtherStep A [] Qs (fun _ => 0))
        c p (κQ.lift [] s₀) (κQ.lift K t₁) := by
  rw [κQ_lift]
  exact ⟨s₀_free E G, κQ_disc, κQ_laid, κQ_tokens,
    fun h => (h.2.2.2 0x40 (strObj 1) (by decide) rfl rfl str_free rfl).1 rfl,
    fun K => no_run_present (a := 0x40) κQ_disc rfl
      (by simp [RunState.lift, RunState.liftIn, t₁, AllocView.freeObj, LeanHeap.erase])⟩

/-- **The drop's `DropTouches` clause is needed**: the drop of the
protected string is legal, and no run of own steps reaches the lifted
next state. -/
example (E : RuntimeEnv A) (G : Nat → Prop) :
    CallStep E G s₀ t₀ ∧ ¬ LiftStepOK Qs (fun _ => 0) G (κQ.lift [] s₀) s₀ t₀ ∧
      ∀ K, ¬ ∃ c p, GRun (OwnStep A [] Qs (fun _ => 0)) (OtherStep A [] Qs (fun _ => 0))
        c p (κQ.lift [] s₀) (κQ.lift K t₀) := by
  rw [κQ_lift]
  exact ⟨s₀_drop E G,
    fun h => (h.2.1 0x40 (by decide) str_drop rfl).2 0x40 (strObj 1) rfl rfl (by decide) (.inl rfl),
    fun K => no_run_present (a := 0x40) κQ_disc rfl rfl⟩

/-! ## A lift in the domain

The string held by the call alone, protected by no one: its drop's
domain holds, and the drop is a run of own steps to the lifted next
state. -/

theorem κQ_disc₀ : Discipline (fun _ => False) (fun _ => 0) κQ where
  noCallLoan _ h := by cases h
  inv := κQ_disc.inv
  markHeld_le := κQ_disc.markHeld_le
  committed := κQ_disc.committed
  pendWF := κQ_disc.pendWF
  pendPublic := κQ_disc.pendPublic
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList _
  present _ h := h.elim
  notDeleting _ _ h := by cases h
  retained _ _ h := h.elim
  owned _ _ h := h.elim
  staleSource := κQ_disc.staleSource
  pendingEdge := κQ_disc.pendingEdge
  deletions := κQ_disc.deletions
  tokens := κQ_disc.tokens
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked := κQ_disc.marked
  reservedLive := κQ_disc.reservedLive
  disjoint := κQ_disc.disjoint
  reservedPrivate := κQ_disc.reservedPrivate
  markedShared := κQ_disc.markedShared
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne

example (E : RuntimeEnv A) (G : Nat → Prop) :
    ∃ K₂, CallStepSkips s₀ t₀ K₂ ∧ ∃ c p, ∀ {Qm : Nat → Prop} {env : (Nat → Nat) → (Nat → Nat) → RunState → RunState → Prop},
      GRun (OwnStepM A [] (fun _ => False) Qm (fun _ => 0)) env c p (κQ.lift [] s₀)
        (κQ.lift ([] ++ K₂) t₀) := by
  have hd : Discipline (fun _ => False) (fun _ => 0) (κQ.lift [] s₀) := by rw [κQ_lift]; exact κQ_disc₀
  have hl : (κQ.lift [] s₀).Laid A (fun _ => 0) := by rw [κQ_lift]; exact κQ_laid
  have ht : (κQ.lift [] s₀).g.TokensOK := by rw [κQ_lift]; exact κQ_tokens
  refine (s₀_drop E G).liftOwn (GState.callIdle_nil rfl) hd hl ht ⟨?_, ?_, ?_, ?_⟩
  · intro a n _ hi _
    obtain ⟨o, ho, hV, -⟩ := hi
    obtain ⟨rfl, -⟩ := strView_heap 1 a o ho
    have := congrArg (fun V : AllocView => V.heap 0x40) hV
    simp [t₀, V₀, LeanHeap.setRc, ho] at this
  · intro a _ _ _
    refine ⟨?_, ?_⟩
    · intro c _ o ho
      obtain ⟨rfl, rfl⟩ := strView_heap 1 c o ho
      exact ⟨str_backed, fun _ => by unfold Packable; decide⟩
    · intro _ _ h; exact h.elim
  · intro a o o' _ _ _ hV
    have := congrArg (fun V : AllocView => V.heap a) hV
    simp [t₀, V₀, LeanHeap.set] at this
  · intro a o _ ho _ _ _
    refine ⟨id, by rw [κQ_lift]; exact StaleOnly.nil _, ?_⟩
    obtain ⟨rfl, rfl⟩ := strView_heap 1 a o ho
    exact str_backed

/-! ## Clauses no state of the discipline implies

From a laid-out state of the discipline with well-formed tokens, a legal
operation whose clause fails: the discipline, the layout, the tokens and
the operation's rules do not give it. -/

/-- **The discipline at a state with nothing in flight**: no deletion,
marking, token, `stale` or attributed entry, the call's references and
its caller's frame `hf` within the held ones, what `Q` protects present,
not being deleted, at a negative count retained by the frame and at an
unshared one out of the other threads' reach, and what the call reaches
single-threaded the thread's alone (`htl`). -/
theorem disc_gen {Q : Nat → Prop} {g : GState} {mine hf : Nat → Nat} (hinv : g.Inv)
    (hle : ∀ q, mine q + hf q ≤ g.held q)
    (hD : g.D = []) (hdels : g.dels = []) (hm : g.marks = [])
    (hst : ∀ y x, g.L.count (.stale y x) = 0) (he : ∀ r a, g.L.count (.edgeInc r a) = 0)
    (hpres : ∀ a, Q a → (g.V.heap a).isSome)
    (hret : ∀ a o, Q a → g.V.heap a = some o → o.1.rc < 0 → StableReach hf g a)
    (hown : ∀ a o, Q a → g.V.heap a = some o → isUnshared o.1.rc = true →
      ¬ Accessible hf ⟨g, mine, fun _ => False, fun _ => False, none⟩ a ∧
        ¬ DelAccess ⟨g, mine, fun _ => False, fun _ => False, none⟩ a)
    (hp : g.pend = [] := by rfl)
    (hi : ∀ a, g.L.count (.incPending a) = 0 := by intro a; first | rfl | simp)
    (hlw : g.LedgerWF := by exact GState.ledgerWF_of_clean)
    (hsc : g.SharedClosed := by exact GState.sharedClosed_of_ofList _)
    (htl : RunState.ThreadLocal hf ⟨g, mine, fun _ => False, fun _ => False, none⟩ := by
      first | exact RunState.threadLocal_of_allShared _ | exact RunState.threadLocal_of_ofList _) :
    Discipline Q hf ⟨g, mine, fun _ => False, fun _ => False, none⟩ where
  inv := hinv
  markHeld_le := RunState.markHeld_le_of_nil hm hle
  committed := RunState.committed_of_nil hm hle hp hi
  pendWF := GState.PendingWF.nil hp hi (by rw [hdels]; rfl) (by rw [hm]; rfl)
  pendPublic := GState.pendPublic_nil hp
  ledgerWF := hlw
  winNotQ := GState.winNotQ_of_nil hp
  sharedClosed := hsc
  threadLocal := htl
  noCallLoan op h := by rw [hp] at h; cases h
  present := hpres
  notDeleting a _ := by show a ∉ g.D; rw [hD]; exact List.not_mem_nil
  retained := hret
  owned := hown
  staleSource y x h := absurd (hst y x) (Nat.pos_iff_ne_zero.mp h)
  pendingEdge := .of_nil hp he
  deletions := .empty hD hdels
  tokens := ⟨fun _ h => h.elim, fun _ h => (by rcases h with h | h <;> exact h.elim)⟩
  reserved _ h := absurd h (GState.not_reserved_nil hm _)
  marked _ h := by rw [hm] at h; cases h
  reservedLive _ h := absurd h (GState.not_reserved_nil hm _)
  disjoint := by rw [hm]; exact List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil hm _)
  markedShared _ h := absurd h (GState.not_marked_nil hm _)
  markedHidden _ h := absurd h (GState.not_marked_nil hm _)
  callParked := (GState.callIdle_nil hm).callParked_le _
  callMark := (GState.callIdle_nil hm).callMark
  callOne := (GState.callIdle_nil hm).callOne

/-- The discipline for nothing protected, the caller holding nothing, at
a state with no deletion, marking, token, `stale` or attributed entry,
what the call reaches single-threaded the thread's alone (`htl`: not
implied by the rest, `LeanObjectModelTests.ThreadLocal.count2_not_threadLocal`,
an object at count 2 the call and another thread hold one reference
each to): `disc_gen` at `Q = ⊥` and the frame `0`. -/
theorem disc_of {g : GState} {mine : Nat → Nat} (hinv : g.Inv) (hle : ∀ q, mine q ≤ g.held q)
    (hD : g.D = []) (hdels : g.dels = []) (hm : g.marks = [])
    (hst : ∀ y x, g.L.count (.stale y x) = 0) (he : ∀ r a, g.L.count (.edgeInc r a) = 0)
    (hp : g.pend = [] := by rfl)
    (hi : ∀ a, g.L.count (.incPending a) = 0 := by intro a; first | rfl | simp)
    (hlw : g.LedgerWF := by exact GState.ledgerWF_of_clean)
    (hsc : g.SharedClosed := by exact GState.sharedClosed_of_ofList _)
    (htl : RunState.ThreadLocal (fun _ => 0) ⟨g, mine, fun _ => False, fun _ => False, none⟩ := by
      first | exact RunState.threadLocal_of_allShared _ | exact RunState.threadLocal_of_ofList _) :
    Discipline (fun _ => False) (fun _ => 0) ⟨g, mine, fun _ => False, fun _ => False, none⟩ :=
  disc_gen hinv (fun q => hle q) hD hdels hm hst he (fun _ h => h.elim) (fun _ _ h => h.elim)
    (fun _ _ h => h.elim) hp hi hlw hsc htl

theorem single_heap {a c : Nat} {o o' : Obj} (h : LeanHeap.ofList [(a, o)] c = some o') :
    c = a ∧ o' = o := by
  simp only [LeanHeap.ofList, List.lookup] at h
  split at h
  · next he => cases h; exact ⟨by simpa using he, rfl⟩
  · cases h

/-! ### A retain's roots: a global another thread alone holds

The string a declared global (`G`), held by another thread alone: the
call reads it (`CallState.Reads`) through no reference it or its caller
holds, and it is not persistent. -/

def κR : RunState :=
  ⟨⟨strView 1, rd₁, heldOf [(0x40, 1)], [], [], [], [], [], [], []⟩, argRefs [], fun _ => False, fun _ => False, none⟩

def sR : CallState := CallState.entry [] (strView 1) rd₁

/-- After `lean_inc_ref_n(0x40, 1)`. -/
def tR : CallState :=
  ⟨{ strView 1 with heap := (strView 1).heap.setRc 0x40 (incRefN (strObj 1).1.rc 1) },
    writeBytes rd₁ 0x40 (rcBytes (incRefN (strObj 1).1.rc 1)), fun q => sR.held q + if q = 0x40 then 1 else 0,
    [], []⟩

theorem argRefs_nil (q : Nat) : argRefs [] q = 0 := by simp [argRefs]

theorem κR_lift : κR.lift [] sR = κR :=
  RunState.lift_entry rfl (fun q => by rw [show κR.mine q = 0 from argRefs_nil q]; exact Nat.zero_le _)
    fun _ h => h

theorem sR_inc : IncRefN 0x40 1 sR.view sR.bytes (.ok (tR.view, tR.bytes)) :=
  ⟨strObj 1, rfl, rfl,
    fun x hx => writeBytes_writesOnly rd₁ 0x40 _ x (by simpa [rcBytes] using hx), writeBytes_bytesAt _ _ _⟩

/-- **The retain's roots clause is not implied**: the retain of the
global is legal, its lifted entry a laid-out state of the discipline
with well-formed tokens, and the global is held by neither the call nor
its caller, nor persistent. -/
example (E : RuntimeEnv A) :
    CallStep E (· = 0x40) sR tR ∧ Discipline (fun _ => False) (fun _ => 0) (κR.lift [] sR) ∧
      (κR.lift [] sR).Laid A (fun _ => 0) ∧ (κR.lift [] sR).g.TokensOK ∧
      ¬ LiftStepOK (fun _ => False) (fun _ => 0) (· = 0x40) (κR.lift [] sR) sR tR := by
  rw [κR_lift]
  refine ⟨.retain (.root (.inr rfl)) (by decide) sR_inc,
    disc_of ⟨globalCount_of_check (l := [(0x40, strObj 1)]) (by decide), fun _ h => nomatch h⟩
      (fun q => by rw [argRefs_nil]; exact Nat.zero_le _) rfl rfl rfl
      (fun _ _ => rfl) (fun _ _ => rfl),
    (strView_wf 1 (by decide)).laid.laidOff, str_tokens _ rfl rfl rfl _ _, fun h => ?_⟩
  rcases (h.1 0x40 1 (.root (.inr rfl)) sR_inc rfl).1 0x40 rfl with h | ⟨⟨o, ho, h0⟩, -⟩
  · simp [sR, CallState.entry, argRefs_nil] at h
  · rw [str_rc ho] at h0; cases h0

/-! ### A drop's backing: a constructor with no allocator record -/

/-- A constructor of no fields at count 1, and a view holding it at
`0x40` with no block recorded for it. -/
def ctorObj : Obj := (⟨1, 8, 0, 0⟩, .ctor [] [])

def VB : AllocView := ⟨.ofList [(0x40, ctorObj)], [], []⟩

def rdB : ByteReader := readerOf [(0x40, ctorObj)]

theorem VB_wf : VB.WF A rdB := by
  have hok : HeapListOK A [(0x40, ctorObj)] := by decide
  exact ⟨encodes_readerOf (by simp) hok, List.nodup_nil, (fun _ h => nomatch h), List.nodup_nil,
    (fun _ h => nomatch h), hok.readerOf_within⟩

def VB₀ : AllocView := { VB with heap := fun _ => none, blocks := VB.blocks.filter fun b => b.1 ∉ [0x40] }

theorem VB_del : Deletion VB.heap 0x40 [0x40] (fun _ => none) where
  nodup := by decide
  head := rfl
  lifo := ⟨1, by decide⟩
  order := by
    intro i hi
    simp only [List.length_singleton, Nat.lt_one_iff] at hi; subst hi
    refine ⟨ctorObj, rfl, ?_⟩
    simp [edgesFrom, ctorObj]; decide
  freed _ _ := rfl
  survivors c o hc hcF := absurd (single_heap hc).1 (by simpa using hcF)
  absent _ _ := rfl

theorem VB_drop : DecRef 0x40 VB rdB (.ok (VB₀, rdB)) :=
  ⟨ctorObj, rfl, by
    show ∃ F H', Deletion VB.heap 0x40 F H' ∧ _ ∧ _
    exact ⟨[0x40], fun _ => none, VB_del, rfl, fun _ _ _ _ => rfl, fun _ _ _ _ h => by cases h⟩⟩

def κB : RunState :=
  ⟨⟨VB, rdB, heldOf [(0x40, 1)], [], [], [], [], [], [], []⟩, argRefs [0x40], fun _ => False, fun _ => False, none⟩

def sB : CallState := CallState.entry [0x40] VB rdB

def tB : CallState := ⟨VB₀, rdB, fun q => sB.held q - if q = 0x40 then 1 else 0, [], []⟩

theorem κB_lift : κB.lift [] sB = κB :=
  RunState.lift_entry rfl (argRefs_le (by decide)) fun _ h => h

/-- **The drop's backing clause is not implied**: the drop of the
constructor is legal (`DropBy` frees it), its lifted entry a laid-out
state of the discipline with well-formed tokens, and what it frees has
no allocator record. -/
example (E : RuntimeEnv A) (G : Nat → Prop) :
    CallStep E G sB tB ∧ Discipline (fun _ => False) (fun _ => 0) (κB.lift [] sB) ∧
      (κB.lift [] sB).Laid A (fun _ => 0) ∧ (κB.lift [] sB).g.TokensOK ∧
      ¬ LiftStepOK (fun _ => False) (fun _ => 0) G (κB.lift [] sB) sB tB := by
  rw [κB_lift]
  refine ⟨.drop (by decide)
      (taskFree_of fun c o ho size fs => by obtain ⟨-, rfl⟩ := single_heap ho; nofun) VB_drop,
    disc_of ⟨globalCount_of_check (l := [(0x40, ctorObj)]) (by decide), fun _ h => nomatch h⟩
      (argRefs_le (by decide)) rfl rfl rfl (fun _ _ => rfl) (fun _ _ => rfl),
    VB_wf.laid.laidOff, str_tokens _ rfl rfl rfl _ _, fun h => ?_⟩
  obtain ⟨n, hn⟩ := ((h.2.1 0x40 (by decide) VB_drop rfl).1 0x40
    (.mk (n := 1) [] rfl (by decide) List.nodup_nil (fun _ h => nomatch h) (by simp [edgesFrom]))
    ctorObj rfl).1
  cases hn

/-! ### A free's `AllocBacked`: a block larger than the extent

The string at count 1 in a block of 64 bytes, larger than its extent of
33: `FreeObject` frees the block at its base, but `lean_free_object`
frees a string with the size its header gives, its extent. -/

def VA : AllocView := ⟨.ofList [(0x40, strObj 1)], [], [(0x40, 64)]⟩

theorem VA_wf : VA.WF A rd₁ := by
  have hok : HeapListOK A [(0x40, strObj 1)] := by decide
  refine ⟨encodes_readerOf (by simp) hok, List.nodup_nil, (fun _ h => nomatch h), by simp [VA],
    fun b hb => ?_, hok.readerOf_within⟩
  simp only [VA, List.mem_singleton] at hb; subst hb
  refine ⟨⟨strObj 1, by simp [VA, LeanHeap.ofList], by rw [strObj_extent]; decide⟩,
    fun c oc hc hne => absurd (single_heap hc).1 hne, (fun _ h => nomatch h), by decide⟩

def κA : RunState :=
  ⟨⟨VA, rd₁, heldOf [(0x40, 1)], [], [], [], [], [], [], []⟩, argRefs [0x40], fun _ => False, fun _ => False, none⟩

def sA : CallState := CallState.entry [0x40] VA rd₁

def tA : CallState :=
  ⟨VA.freeObj 0x40, rd₁, fun q => sA.held q - (if q = 0x40 then 1 else 0) + (strObj 1).2.refs.count q, [], []⟩

theorem κA_lift : κA.lift [] sA = κA :=
  RunState.lift_entry rfl (argRefs_le (by decide)) fun _ h => h

theorem VA_free : FreeObject 0x40 VA rd₁ (.ok (VA.freeObj 0x40, rd₁)) :=
  ⟨strObj 1, 64, rfl, by simp [VA], rfl, fun _ _ => rfl⟩

/-- **The free's `AllocBacked` clause is not implied**: the free is
legal, its lifted entry a laid-out state of the discipline with
well-formed tokens, and the string's block is not of its extent. -/
example (E : RuntimeEnv A) (G : Nat → Prop) :
    CallStep E G sA tA ∧ Discipline (fun _ => False) (fun _ => 0) (κA.lift [] sA) ∧
      (κA.lift [] sA).Laid A (fun _ => 0) ∧ (κA.lift [] sA).g.TokensOK ∧
      ¬ LiftStepOK (fun _ => False) (fun _ => 0) G (κA.lift [] sA) sA tA := by
  rw [κA_lift]
  refine ⟨.free (o := strObj 1) (by decide) rfl rfl trivial VA_free,
    disc_of ⟨globalCount_of_check (l := [(0x40, strObj 1)]) (by decide), fun _ h => nomatch h⟩
      (argRefs_le (by decide)) rfl rfl rfl (fun _ _ => rfl) (fun _ _ => rfl),
    VA_wf.laid.laidOff, str_tokens _ rfl rfl rfl _ _, fun h => ?_⟩
  have := (h.2.2.2 0x40 (strObj 1) (by decide) rfl rfl VA_free rfl).2.2
  revert this; show (0x40, (strObj 1).extent) ∉ [(0x40, 64)]
  rw [strObj_extent]; decide

/-! ### A write's retention: the last edge on an owning path to a shared protected object

The constructor `kO` at `0x40`, held by the call alone, has the one field
`0x80`, a multi-threaded constructor at count 2 that the caller
protects (`Q`) and holds directly. The call rewrites `kO`'s field to a
scalar, taking its reference to `0x80`: the caller still retains
`0x80`. Before KEEPS the lift's write clause asked the rule over every
slot and owning edge (stronger than the stable-slot `UpdateKeepQ`, which
it implies, `UpdateAct.keepQ_of_refs`), and here both fail, as the
constructor's field is a stable slot pointing straight at the protected
object; both rules are frame-independent (`write_keepQ_fails`). Since
KEEPS the domain asks neither: the write is an own step
(`write_lifts`), its retention (`UpdateKeeps`) derived from the
object's exclusivity, and the caller keeps retaining `0x80` through its
own reference. -/

def kB : Obj := (⟨-2, 8, 0, 0⟩, .ctor [] [])

def kO : Obj := (⟨1, 16, 1, 0⟩, .ctor [0x80] [])

def kO' : Obj := (⟨1, 16, 1, 0⟩, .ctor [box 0] [])

def kl : List (Nat × Obj) := [(0x80, kB), (0x40, kO)]

def kV : AllocView := ⟨.ofList kl, [], [(0x40, 16), (0x80, 8)]⟩

def krd : ByteReader := readerOf kl

def krd' : ByteReader := readerOf [(0x80, kB), (0x40, kO')]

def kQ : Nat → Prop := (· = 0x80)

def khf : Nat → Nat := single 0x80

def κK : RunState :=
  ⟨⟨kV, krd, heldOf [(0x40, 1), (0x80, 1)], [], [], [], [], [], [], []⟩, argRefs [0x40],
    fun _ => False, fun _ => False, none⟩

def sK : CallState := CallState.entry [0x40] kV krd

def tK : CallState :=
  ⟨{ kV with heap := kV.heap.set 0x40 kO' }, krd',
    fun q => sK.held q + kO.2.refs.count q - kO'.2.refs.count q, [], []⟩

theorem kV_heap {c : Nat} {o : Obj} (h : kV.heap c = some o) :
    (c = 0x80 ∧ o = kB) ∨ (c = 0x40 ∧ o = kO) := by
  have := mem_of_lookup h
  simp only [kl, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this
  exact this

theorem kV_wf : kV.WF A krd := by
  have hok : HeapListOK A kl := by decide
  refine ⟨encodes_readerOf (by decide) hok, List.nodup_nil, (fun _ h => nomatch h), by decide,
    fun b hb => ?_, hok.readerOf_within⟩
  have key : ∀ b ∈ kV.blocks, ((LeanHeap.ofList kl b.1).any fun o => decide (o.extent ≤ b.2)) ∧
      (∀ p ∈ kl, p.1 ≠ b.1 → b.1 + b.2 ≤ p.1 ∨ p.1 + p.2.extent ≤ b.1) ∧ ObjAddrOK A b.1 b.2 := by
    decide
  obtain ⟨k1, k2, k3⟩ := key b hb
  unfold AllocView.BlockOK
  refine ⟨?_, fun c oc hc hne => k2 (c, oc) (mem_of_lookup hc) hne, fun q hq => ?_, k3⟩
  · cases hH : LeanHeap.ofList kl b.1 with
    | none => rw [hH] at k1; cases k1
    | some o => rw [hH] at k1; exact ⟨o, hH, by simpa using k1⟩
  · simp [kV] at hq

theorem κK_lift : κK.lift [] sK = κK :=
  RunState.lift_entry rfl (fun q => by
    by_cases e : q = 0x40
    · subst e; decide
    · rw [show κK.mine q = 0 from argRefs_ne e]; exact Nat.zero_le _) fun _ h => h

theorem κK_disc : Discipline kQ khf κK where
  noCallLoan _ h := by cases h
  inv := ⟨globalCount_of_check (l := kl) (by decide), fun _ h => nomatch h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => by
    show argRefs [0x40] q + single 0x80 q ≤ heldOf [(0x40, 1), (0x80, 1)] q
    by_cases e1 : q = 0x40
    · subst e1; decide
    by_cases e2 : q = 0x80
    · subst e2; decide
    · rw [argRefs_ne e1]; simp [single, heldOf, e2]
  committed := RunState.committed_of_nil rfl fun q => by
    show argRefs [0x40] q + single 0x80 q ≤ heldOf [(0x40, 1), (0x80, 1)] q
    by_cases e1 : q = 0x40
    · subst e1; decide
    by_cases e2 : q = 0x80
    · subst e2; decide
    · rw [argRefs_ne e1]; simp [single, heldOf, e2]
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList kl
  present a ha := by subst ha; rfl
  notDeleting _ _ h := by cases h
  retained a _ ha _ _ := by subst ha; exact .root (by decide)
  owned a o ha ho h := by
    subst ha
    rcases kV_heap ho with ⟨-, rfl⟩ | ⟨e, -⟩
    · exact absurd h (by decide)
    · exact absurd e (by decide)
  staleSource _ _ h := absurd h (by simp [κK])
  pendingEdge := .of_nil (by simp [κK]) fun _ _ => by simp [κK]
  deletions := .empty rfl rfl
  tokens := ⟨fun _ h => (by cases h), fun _ h => (by rcases h with h | h <;> cases h)⟩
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

theorem kO'_refs : kO'.2.refs = [] := by decide

theorem k_writes : WritesOnly krd krd' 0x40 kO.extent := by
  intro x hx
  have l1 : kO.encode.length = 16 := by decide
  have l2 : kO'.encode.length = 16 := by decide
  have ex : kO.extent = 16 := by decide
  rw [ex] at hx
  have e1 : decide (0x40 ≤ x ∧ x < 0x40 + kO.encode.length) = false := by
    rw [l1]; simp only [decide_eq_false_iff_not, not_and]; omega
  have e2 : decide (0x40 ≤ x ∧ x < 0x40 + kO'.encode.length) = false := by
    rw [l2]; simp only [decide_eq_false_iff_not, not_and]; omega
  simp only [krd, krd', kl, readerOf, List.find?_cons, e1, e2]

theorem sK_write (E : RuntimeEnv A) (G : Nat → Prop) : CallStep E G sK tK :=
  .write (o := kO) (o' := kO') (by decide) rfl rfl rfl (by decide) ⟨rfl, rfl, rfl⟩ ⟨16, List.mem_cons_self⟩
    (fun _ _ h => by cases h) (by rw [kO'_refs]; nofun)
    (fun q => by rw [kO'_refs]; exact Nat.zero_le _) k_writes (by decide)
    (fun objs sc h x h1 h2 => by
      cases h
      have : kO'.extent = 16 := by decide
      simp only [List.length_singleton, List.length_nil] at h1
      rw [this] at h2; simp [Layout.ctorObjsOff] at h1; omega)
    (fun _ _ _ _ _ _ h => nomatch h)

/-- **The write fails the frame-independent rules**: the rewrite is
legal, its lifted entry a laid-out state of the discipline with
well-formed tokens, and the reference it takes out reaches the shared
protected `0x80` (it is `0x80`), so it fails the write clause the
domain (`LiftStepOK`) asked before KEEPS (the rule over every slot and
owning edge) and the stable-slot rule `UpdateKeepQ` (the statement
before KEEPS, `¬ LiftStepOK`, restated with the old clause named). -/
theorem write_keepQ_fails (E : RuntimeEnv A) (G : Nat → Prop) :
    CallStep E G sK tK ∧ Discipline kQ khf (κK.lift [] sK) ∧
      (κK.lift [] sK).Laid A khf ∧ (κK.lift [] sK).g.TokensOK ∧
      ¬ (∀ u, 0 < kO.2.refs.count u → kO'.2.refs.count u = 0 → ∀ b ob, kQ b →
        sK.view.heap b = some ob → ob.1.rc < 0 →
        ¬ OwnedReach (κK.lift [] sK).g.logHeap (κK.lift [] sK).g.L (fun _ => True) (· = u) b) ∧
      ¬ UpdateKeepQ kQ (κK.lift [] sK).g kO kO' := by
  rw [κK_lift]
  refine ⟨sK_write E G, κK_disc, kV_wf.laid.laidOff, str_tokens _ rfl rfl rfl _ _, fun h => ?_, fun h => ?_⟩
  · exact h 0x80 (by decide) (by rw [kO'_refs]; rfl) 0x80 kB rfl rfl (by decide) (.root rfl)
  · exact h 0x80 (by decide) (by decide) 0x80 kB rfl rfl (by decide) (.root rfl)

/-- **The write lifts**: the rewrite, which fails the rules before KEEPS
(`write_keepQ_fails`), is the call's own in-place update from its lifted
entry, at any marking check `Qm` and policy `Ψ`, the retention it keeps
(`UpdateKeeps`) derived from the object's exclusivity
(`CallStep.liftWriteOp`). Through the domain: `write_gate`,
`write_lifts_run`. -/
theorem write_lifts {Ψ : RetPolicy} {Qm : Nat → Prop} :
    OwnStepM A Ψ kQ Qm khf (fun q => kO'.2.refs.count q - kO.2.refs.count q)
      (fun q => kO.2.refs.count q - kO'.2.refs.count q) (κK.lift [] sK)
      (κK.liftIn [] ⟨{ sK.view with heap := sK.view.heap.set 0x40 kO' }, krd',
        fun q => sK.held q + kO.2.refs.count q - kO'.2.refs.count q, sK.raw, sK.resv⟩
        (sK.raw ++ κK.g.raw) (sK.resv ++ κK.g.resv)) := by
  have hd : Discipline kQ khf (κK.lift [] sK) := by rw [κK_lift]; exact κK_disc
  exact CallStep.liftWriteOp (GState.callIdle_nil rfl) (by decide) rfl rfl rfl (by decide)
    ⟨rfl, rfl, rfl⟩ (by rw [kO'_refs]; nofun) (fun q => by rw [kO'_refs]; exact Nat.zero_le _)
    k_writes (by decide)
    (fun objs sc h x h1 h2 => by
      cases h
      have : kO'.extent = 16 := by decide
      simp only [List.length_singleton, List.length_nil] at h1
      rw [this] at h2; simp [Layout.ctorObjsOff] at h1; omega)
    hd (fun h => nomatch h) (StaleOnly.nil _) (fun _ _ _ _ _ _ h => nomatch h)

/-- **The widened gate admits the write**: the rewrite is in the domain
(`LiftStepOK`) at its lifted entry: its object is not of `Q` and has no
ledger entry; the gate's other clauses are about other transitions
(the holdings or the view rule them out). -/
theorem write_gate (G : Nat → Prop) : LiftStepOK kQ khf G (κK.lift [] sK) sK tK := by
  have h40 : tK.view.heap 0x40 = some kO' := by simp [tK, LeanHeap.set]
  have hs80 : sK.held 0x80 = 0 := by decide
  have hs40 : sK.held 0x40 = 1 := by decide
  have ht80 : tK.held 0x80 = 1 := by decide
  have ht40 : tK.held 0x40 = 1 := by decide
  refine ⟨fun a n _ hI hh => ?_, fun a _ _ hh => ?_, fun a o o' _ ho h1 _ _ _ => ?_,
    fun a o _ ho h1 _ hh => ?_⟩
  · by_cases ha : a = 0x80
    · subst ha
      obtain ⟨o, -, hV, -⟩ := hI
      have e := congrArg (fun V : AllocView => V.heap 0x40) hV
      simp only [h40, LeanHeap.setRc, Nat.reduceEqDiff, ↓reduceIte] at e
      exact absurd e (by decide)
    · have e := congrFun hh 0x80
      rw [ht80, hs80] at e
      simp [Ne.symm ha] at e
  · have e := congrFun hh 0x80
    rw [ht80, hs80] at e
    simp at e
  · rcases kV_heap ho with ⟨rfl, rfl⟩ | ⟨rfl, -⟩
    · exact absurd h1 (by decide)
    · exact ⟨fun h => (nomatch h), StaleOnly.nil _⟩
  · rcases kV_heap ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd h1 (by decide)
    · have e := congrFun hh 0x40
      rw [ht40, hs40] at e
      exact absurd e (by decide)

/-- **The rewrite lifts through the gate**: in the domain
(`write_gate`), the legal write is a run of the call's own steps from
its lifted entry to the lifted next state (`CallStep.liftOwn`). -/
theorem write_lifts_run {Ψ : RetPolicy} (E : RuntimeEnv A) (G : Nat → Prop) :
    ∃ K₂, CallStepSkips sK tK K₂ ∧ ∃ c p, ∀ {Qm : Nat → Prop}
      {env : (Nat → Nat) → (Nat → Nat) → RunState → RunState → Prop},
      GRun (OwnStepM A Ψ kQ Qm khf) env c p (κK.lift [] sK) (κK.lift ([] ++ K₂) tK) := by
  have hd : Discipline kQ khf (κK.lift [] sK) := by rw [κK_lift]; exact κK_disc
  have hl : (κK.lift [] sK).Laid A khf := by rw [κK_lift]; exact kV_wf.laid.laidOff
  have ht : (κK.lift [] sK).g.TokensOK := by rw [κK_lift]; exact str_tokens _ rfl rfl rfl _ _
  exact CallStep.liftOwn (GState.callIdle_nil rfl) (sK_write E G) hd hl ht (write_gate G)

/-! ### A drop's packability: a child at `2 ^ 48` on `aarch64_va52`

A constructor at `0x40`, held by the call alone, whose one field is a
constructor at `2 ^ 48` it alone references, both at count 1: the drop
frees both (`DropBy`), the child through the deletion worklist, whose
links keep 48 bits; the child is not packable. -/

private abbrev A52 : AddrProfile := .aarch64_va52

def pC : Obj := (⟨1, 8, 0, 0⟩, .ctor [] [])

def pP : Obj := (⟨1, 16, 1, 0⟩, .ctor [2 ^ 48] [])

def pl : List (Nat × Obj) := [(0x40, pP), (2 ^ 48, pC)]

def pV : AllocView := ⟨.ofList pl, [], [(0x40, 16), (2 ^ 48, 8)]⟩

def prd : ByteReader := readerOf pl

def pV₀ : AllocView := { pV with heap := fun _ => none, blocks := pV.blocks.filter fun b => b.1 ∉ [0x40, 2 ^ 48] }

theorem pV_heap {c : Nat} {o : Obj} (h : pV.heap c = some o) :
    (c = 0x40 ∧ o = pP) ∨ (c = 2 ^ 48 ∧ o = pC) := by
  have := mem_of_lookup h
  simp only [pl, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this
  exact this

theorem pV_wf : pV.WF A52 prd := by
  have hok : HeapListOK A52 pl := by decide
  refine ⟨encodes_readerOf (by decide) hok, List.nodup_nil, (fun _ h => nomatch h), by decide,
    fun b hb => ?_, hok.readerOf_within⟩
  have key : ∀ b ∈ pV.blocks, ((LeanHeap.ofList pl b.1).any fun o => decide (o.extent ≤ b.2)) ∧
      (∀ p ∈ pl, p.1 ≠ b.1 → b.1 + b.2 ≤ p.1 ∨ p.1 + p.2.extent ≤ b.1) ∧ ObjAddrOK A52 b.1 b.2 := by
    decide
  obtain ⟨k1, k2, k3⟩ := key b hb
  unfold AllocView.BlockOK
  refine ⟨?_, fun c oc hc hne => k2 (c, oc) (mem_of_lookup hc) hne, fun q hq => ?_, k3⟩
  · cases hH : LeanHeap.ofList pl b.1 with
    | none => rw [hH] at k1; cases k1
    | some o => rw [hH] at k1; exact ⟨o, hH, by simpa using k1⟩
  · simp [pV] at hq

theorem p_del : Deletion pV.heap 0x40 [0x40, 2 ^ 48] (fun _ => none) where
  nodup := by decide
  head := rfl
  lifo := ⟨2, by decide⟩
  order := by
    intro i hi
    rcases i with _ | _ | i
    · exact ⟨pP, rfl, by simp [edgesFrom]; decide⟩
    · exact ⟨pC, rfl, by simp [edgesFrom]; decide⟩
    · exact absurd hi (by simp)
  freed _ _ := rfl
  survivors c o hc hcF := by
    rcases pV_heap hc with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp at hcF
  absent _ _ := rfl

theorem p_drop : DecRef 0x40 pV prd (.ok (pV₀, prd)) :=
  ⟨pP, rfl, by
    show ∃ F H', Deletion pV.heap 0x40 F H' ∧ _ ∧ _
    exact ⟨[0x40, 2 ^ 48], fun _ => none, p_del, rfl, fun _ _ _ _ => rfl, fun _ _ _ _ h => by cases h⟩⟩

def κV : RunState :=
  ⟨⟨pV, prd, heldOf [(0x40, 1)], [], [], [], [], [], [], []⟩, argRefs [0x40], fun _ => False, fun _ => False, none⟩

def sV : CallState := CallState.entry [0x40] pV prd

def tV : CallState := ⟨pV₀, prd, fun q => sV.held q - if q = 0x40 then 1 else 0, [], []⟩

theorem κV_lift : κV.lift [] sV = κV :=
  RunState.lift_entry rfl (argRefs_le (by decide)) fun _ h => h

/-- **The drop's packability clause is not implied**: the drop is legal,
its lifted entry a laid-out state of the discipline with well-formed
tokens on `aarch64_va52`, and the child it frees through the worklist is
at `2 ^ 48`. -/
example (E : RuntimeEnv A52) (G : Nat → Prop) :
    CallStep E G sV tV ∧ Discipline (fun _ => False) (fun _ => 0) (κV.lift [] sV) ∧
      (κV.lift [] sV).Laid A52 (fun _ => 0) ∧ (κV.lift [] sV).g.TokensOK ∧
      ¬ LiftStepOK (fun _ => False) (fun _ => 0) G (κV.lift [] sV) sV tV := by
  rw [κV_lift]
  refine ⟨.drop (by decide)
      (taskFree_of fun c o ho size fs => by rcases pV_heap ho with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> nofun) p_drop,
    disc_of ⟨globalCount_of_check (l := pl) (by decide), fun _ h => nomatch h⟩
      (argRefs_le (by decide)) rfl rfl rfl (fun _ _ => rfl) (fun _ _ => rfl),
    pV_wf.laid.laidOff, str_tokens _ rfl rfl rfl _ _, fun h => ?_⟩
  have hP : DropExhausts pV.heap 0x40 0x40 :=
    .mk (n := 1) [] rfl (by decide) List.nodup_nil (fun _ h => nomatch h) (by simp [edgesFrom])
  have hC : DropExhausts pV.heap 0x40 (2 ^ 48) :=
    .mk (n := 1) [0x40] rfl (by decide) (by decide)
      (fun b hb => by obtain rfl := List.mem_singleton.mp hb; exact hP) (by simp [edgesFrom]; decide)
  have := ((h.2.1 0x40 (by decide) p_drop rfl).1 (2 ^ 48) hC pC rfl).2 (by decide)
  exact absurd this (by unfold Packable; decide)

/-! ## The entry's conditions

Each clause of `LiftEntry` fails at the entry of the fixture above that
exercises it, so `LegalRun.liftOwn_entry` asks it; where all hold, the
drop's run lifts from the entry with no per-step premise. -/

/-- The ledger premise (`reads`): the pending acquisition is an entry
about the string the call reads, at a tracked count, from no source,
and nothing keeps the string (`Kept`): its references outside the call
and the ledger cancel (`1 + -1`), and no object has an edge to it. -/
example (G : Nat → Prop) : ¬ LiftEntry A (fun _ => False) (fun _ => 0) G κP [0x40] := fun h => by
  have hr := h.reads.target (.incPending 0x40) (by simp [κP]) 0x40 (.root (.inl (by decide))) rfl
    (strObj 1) rfl (by decide)
  rcases hr with hs | hk
  · simp [InFlight.src] at hs
  · cases hk with
    | root _ hb => revert hb; decide
    | untracked ho hl => cases ho; revert hl; decide
    | edge _ hoy hlt _ _ =>
      obtain ⟨-, rfl⟩ := strView_heap 1 _ _ hoy
      have e : (strObj 1).2.refs = [] := rfl
      simp [e] at hlt

/-- No object of `Q` read but a persistent one (`protect`): the call
holds the protected string. -/
example (G : Nat → Prop) : ¬ LiftEntry A Qs (fun _ => 0) G κQ [0x40] := fun h =>
  absurd (h.protect 0x40 (.root (.inl (by decide))) rfl (strObj 1) rfl) (by decide)

/-- The globals rooted (`roots`): the global is another thread's, at
count 1. -/
example : ¬ LiftEntry A (fun _ => False) (fun _ => 0) (· = 0x40) κR [] := fun h => by
  rcases h.roots 0x40 rfl with h | ⟨⟨o, ho, h0⟩, -⟩
  · exact absurd h (by decide)
  · obtain ⟨-, rfl⟩ := strView_heap 1 _ _ ho; exact absurd h0 (by decide)

/-- The storage of what the call reads (`storage`): the constructor has
no allocator record. -/
example (G : Nat → Prop) : ¬ LiftEntry A (fun _ => False) (fun _ => 0) G κB [0x40] := fun h => by
  obtain ⟨n, hn⟩ := (h.storage 0x40 (.root (.inl (by decide))) ctorObj rfl (by decide)).1
  cases hn

/-- Nor here: the string's recorded block is larger than its extent. -/
example (G : Nat → Prop) : ¬ LiftEntry A (fun _ => False) (fun _ => 0) G κA [0x40] := fun h =>
  absurd (h.storage 0x40 (.root (.inl (by decide))) (strObj 1) rfl (by decide)).1
    (show ¬ (0x40, 33) ∈ [(0x40, 64)] by decide)

/-- Nor here: the child the call reads is at `2 ^ 48`, not packable. -/
example (G : Nat → Prop) : ¬ LiftEntry A52 (fun _ => False) (fun _ => 0) G κV [0x40] := fun h =>
  absurd (h.storage (2 ^ 48) (.edge (.root (.inl (by decide))) (show pV.heap 0x40 = some pP by decide)
    (by decide)) pC (by decide) (by decide)).2 (by unfold Packable; decide)

/-- No object of `Q` read but a persistent one (`protect`): the call
reads the multi-threaded protected constructor through its own. -/
example (G : Nat → Prop) : ¬ LiftEntry A kQ khf G κK [0x40] := fun h =>
  absurd (h.protect 0x80 (.edge (.root (.inl (by decide))) (show kV.heap 0x40 = some kO by decide)
    (by decide)) rfl kB (by decide)) (by decide)

/-- The counts in range (`ranges`): an object at `2 ^ 31`, past `m_rc`'s
range (`INT_MAX`), which no encoding holds, so only an object the call
does not read can have it (the layout need not encode such an object):
here a string at `0x80` beside the call's argument, which the call
neither holds nor reaches, its bytes not laid out. A check of the field
alone: the fixture is not shown a state of the discipline (no reference
accounts for the hidden object's count), and no legal operation is run
from it. The condition is the global invariant's form
(`CallGlobal.objs`), asked of every object. -/
def κO : RunState :=
  ⟨⟨⟨.ofList [(0x40, strObj 1), (0x80, strObj (2 ^ 31))], [], [(0x40, 33), (0x80, 33)]⟩, rd₁,
      heldOf [(0x40, 1)], [], [], [], [], [], [], []⟩, argRefs [0x40], fun _ => False, fun _ => False, none⟩

example (G : Nat → Prop) : ¬ LiftEntry A (fun _ => False) (fun _ => 0) G κO [0x40] := fun h =>
  absurd (h.ranges 0x80 (strObj (2 ^ 31)) rfl) (by unfold RcRange; decide)

/-- **The entry's conditions hold at the string held by the call alone,
protected by no one**, and its drop's run lifts from the entry
(`LegalRun.liftOwn_entry`), the domain derived. -/
example (E : RuntimeEnv A) : ∃ K, TraceSkips s₀ [t₀] K ∧ ∃ c p, ∀ {Qm : Nat → Prop} {env : (Nat → Nat) → (Nat → Nat) → RunState → RunState → Prop},
    GRun (OwnStepM A [] (fun _ => False) Qm (fun _ => 0)) env c p κQ (κQ.lift K t₀) := by
  have he : LiftEntry A (fun _ => False) (fun _ => 0) (fun _ => False) κQ [0x40] := by
    refine ⟨CallReads.nil, fun c hc o ho _ => ?_,
      fun _ h => h.elim, fun _ _ h => h.elim, fun c o ho => ?_⟩
    · obtain ⟨rfl, rfl⟩ := strView_heap 1 c o ho
      exact ⟨str_backed, by unfold Packable; decide⟩
    · obtain ⟨-, rfl⟩ := strView_heap 1 c o ho; exact ⟨by decide, by decide⟩
  have hr : LegalRun E (fun _ => False) (CallState.entry [0x40] κQ.g.V κQ.g.rd) [t₀] t₀ :=
    .step (s₀_drop E _) (.refl _)
  exact hr.liftOwn_entry κQ_disc₀ κQ_laid κQ_tokens (GState.callIdle_nil rfl) rfl (fun _ h => h)
    fun _ => he

/-! ## A write keeps a string's UTF-8

`CallStep.write` asks a string valid as UTF-8 with its length its
characters' count to stay so. The empty string at capacity 2 (a byte
and the terminator), held by the call at count 1, rewritten in place:
to `"a"`, a legal write; to the byte `0xFF` at length 1, no UTF-8,
which differs from it in that byte alone, every other premise of the
write met, and the UTF-8 one not; the replay's check (`CallCheck`'s
`utf8KeptB`) accepts the first and rejects the second. -/

def u₀ : Obj := (⟨1, 0, 0, Layout.tagString⟩, .string 2 0 [])

def uA : Obj := (⟨1, 0, 0, Layout.tagString⟩, .string 2 1 [97])

def uB : Obj := (⟨1, 0, 0, Layout.tagString⟩, .string 2 1 [0xFF])

def Vu : AllocView := ⟨.ofList [(0x40, u₀)], [], [(0x40, u₀.extent)]⟩

def su : CallState := CallState.entry [0x40] Vu (readerOf [(0x40, u₀)])

/-- After the rewrite to `o'`. -/
def tu (o' : Obj) : CallState :=
  ⟨{ Vu with heap := Vu.heap.set 0x40 o' }, readerOf [(0x40, o')],
    fun q => su.held q + u₀.2.refs.count q - o'.2.refs.count q, [], []⟩

/-- Rewriting one object's encoding by another, both within its
extent, writes only that extent. -/
theorem writes_one {p : Nat} {o o' : Obj} (h1 : o.encode.length ≤ o.extent)
    (h2 : o'.encode.length ≤ o.extent) :
    WritesOnly (readerOf [(p, o)]) (readerOf [(p, o')]) p o.extent := by
  intro x hx
  have e1 : decide (p ≤ x ∧ x < p + o.encode.length) = false := by
    simp only [decide_eq_false_iff_not, not_and]; omega
  have e2 : decide (p ≤ x ∧ x < p + o'.encode.length) = false := by
    simp only [decide_eq_false_iff_not, not_and]; omega
  simp only [readerOf, List.find?_cons, e1, e2]

theorem uA_refs : uA.2.refs = [] := by decide

theorem uB_refs : uB.2.refs = [] := by decide

theorem u_write (E : RuntimeEnv A) (G : Nat → Prop) : CallStep E G su (tu uA) :=
  .write (o := u₀) (o' := uA) (by decide) rfl rfl rfl (by decide) ⟨rfl, .inl rfl⟩
    (show (0x40, uA.extent) ∈ [(0x40, u₀.extent)] by decide) (fun _ _ h => by cases h)
    (by rw [uA_refs]; nofun) (fun q => by rw [uA_refs]; exact Nat.zero_le _)
    (writes_one (by decide) (by decide)) (by decide)
    (fun _ _ h => by cases h)
    (fun _ _ _ _ _ _ h h' _ => by cases h; cases h'; decide)

/-- The malformed rewrite meets every premise of the write but the
UTF-8 one. -/
example : 0 < su.held 0x40 ∧ Vu.heap 0x40 = some u₀ ∧ uB.1.rc = 1 ∧ uB.extent = u₀.extent ∧
    InPlace u₀ uB ∧ AllocBacked Vu 0x40 uB ∧ (∀ size fs, uB.2 ≠ .sealed .task size fs) ∧
    0x40 ∉ uB.2.refs ∧ (∀ q, uB.2.refs.count q ≤ su.held q + u₀.2.refs.count q) ∧
    WritesOnly su.bytes (readerOf [(0x40, uB)]) 0x40 u₀.extent ∧
    ObjAt A (readerOf [(0x40, uB)]) 0x40 uB ∧ ZeroPadded (readerOf [(0x40, uB)]) 0x40 uB ∧
    ¬ ∀ cap len data cap' len' data', u₀.2 = .string cap len data →
      uB.2 = .string cap' len' data' → Utf8Length data len → Utf8Length data' len' :=
  ⟨(by decide), rfl, rfl, (by decide), ⟨rfl, .inl rfl⟩,
    (show (0x40, uB.extent) ∈ [(0x40, u₀.extent)] by decide), (fun _ _ h => by cases h),
    (by rw [uB_refs]; nofun), (fun q => by rw [uB_refs]; exact Nat.zero_le _),
    writes_one (by decide) (by decide), (by decide),
    (fun _ _ h => by cases h),
    fun h => absurd (h _ _ _ _ _ _ rfl rfl (by decide)) (by decide)⟩

example : CallCheck.utf8KeptB u₀ uB = false ∧ CallCheck.utf8KeptB u₀ uA = true := by decide

end LeanObjectModelTests.CallLift
