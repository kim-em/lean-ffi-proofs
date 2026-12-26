/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.OwnRuns
public import LeanObjectModel.RelyAccess

/-!
# A legal call run as the call's own steps (milestone 5)

A call's operations (`CallStep`, `CallRules.lean`) lifted, one by one,
to own steps of the ownership discipline (`OwnStep`, `RelySteps.lean`),
sequentially: from a callee's entry state `κ` (`RunState.callee`, say),
the call state `s` reached with the skips `K` recorded is the run state
`κ.lift K s` (`RunState.lift`): the view and bytes `s`'s, the threads'
references those outside the call (`κ`'s less the call's at entry) and
the call's, the ledger `κ`'s followed by `K`, the call's tokens `s`'s raw
and reserved blocks, in front of `κ`'s, and the caller's tokens `κ`'s.

- **One operation** (`CallStep.liftOwn`): from a lifted state of the
  discipline, laid out, with well-formed tokens, no marking of the
  call's own in progress (`GState.CallIdle`, which every lifted state
  has once `κ` has it: the lift keeps `κ`'s markings), an operation in its
  domain (`LiftStepOK`) is a run of own steps to the lifted next state,
  its skips those the operation records (`CallStepSkips`): a retain as
  `Prim.incRefN`, a drop as `Prim.decRef` (`OwnStep.decRefRun_skips`),
  a free as `Prim.freeObject`, a write in place as an `OwnStepM.update`
  rewriting the whole object (`UpdateAct.rewrite`), and the storage
  operations as allocator steps (`AllocStep`). The run is one of
  `OwnStepM A Ψ Q Qm hf` for every `Qm` (the protected set only the call's
  own marking, `OwnStepM.walk`, checks, which no operation lifts to) and
  among any other threads' steps (it has none), so a mixed run's own
  steps, protecting `Q₀` with the discipline's `Q` as `Qm`, are its
  instance at `Q := Q₀` (`ApplyAux.nestRunMut`).
- **The domain** (`LiftStepOK`) is what neither the discipline nor the
  layout nor the operation rules give, each clause an implication from
  its operation's transition, as `StepLedgerOK`'s are: a retain's roots
  (a declared global the call reads from is held by the call or its
  caller, or persistent and not being deleted) and no single-threaded
  object of the caller's protected `Q` incremented; a drop's allocator
  backing and packability of what it can free, and no single-threaded
  object of `Q` touched (its ledger condition, every entry about what it
  can exhaust with a source, is the discipline's,
  `Discipline.src_of_exhausts`, and from the entry's conditions
  `CallReads.dropSrc_of_entry`); a write's and a
  free's object not of `Q`, with only `stale` entries about it
  (`StaleOnly`: a count of 1 and the call's reference do not make it
  exclusive while another thread's increment of it is pending), a
  free's object allocator-backed (a write's retention, `OwnStepM.update`'s
  `UpdateKeeps`, follows from its object's exclusivity,
  `CallStep.liftWriteOp`; before KEEPS the domain asked a write's lost
  references be on no owning path to a multi-threaded object of `Q`).
- **The domain from the entry** (`LiftEntry`, `LiftStepOK.of_entry`):
  each clause follows, at every state of the run, from conditions on
  the call's entry alone, which the run keeps: the ledger premise
  (`CallReads`), the storage of what the call reads (`DropStorage`), the
  declared globals rooted for the call, no object of `Q` read but a
  persistent one, and the counts in range; what a later state reads its
  entry read or is fresh (`StepBack`), and no operation changes a
  persistent object (`CallStep.keep_persistent`).
  `tests/LeanObjectModelTests/CallLift.lean` has each entry condition
  fail at a fixture's entry (the counts' range at an object past
  `m_rc`'s range, which only an object the call does not read could
  have) and, for all but that one, a legal operation outside the domain,
  from a laid-out lifted state of the discipline with well-formed
  tokens (but for the ledger premise's, whose entry, a pending
  acquisition without a lender, is outside the discipline), at an entry
  where that condition fails (a retain's roots; a
  drop's backing and packability; a free's backing, `StaleOnly`
  and `¬ Q`; a drop's `DropTouches`); for the ledger
  premise and the protection of `Q`, one from which no run of own steps
  reaches the lifted next state at all. The retain's `Q` clause and the
  write's `¬ Q` and `StaleOnly` follow from the same conditions and
  have no fixture of their own. The rewrite whose `keepQ` the domain
  asked before KEEPS still fails `LiftEntry.protect` at its entry, but
  meets the per-step gate (`write_gate`) and lifts (`write_lifts_run`).
- **A run** (`LegalRun.liftOwn`, `LegalRun.liftOwn_entry`): a legal run
  from an entry meeting those conditions (`LiftEntry`; none asked of a
  run with no operation) is a run of own steps to the lifted last
  state, with the skips its steps record (`TraceSkips`).
- **A code's sequential contract** (`CodeLiftsAt`, `OwnApply.lean`):
  at the entry the application builds, the code's legality
  (`CodeSpec.Legal`), the entry's conditions for each observed execution
  with an operation, and what the application asks after the code at
  each lifted return state; for a code no other thread interferes with,
  it gives its contract among other threads (`CodeLiftsAt.iLiftsAt`),
  and so the code's run (`CodeRunsAt`) as a theorem.
- **The lift with the global token lists given** (`RunState.liftIn`,
  `CallStep.liftOwnIn`): the run state of a call whose raw and reserved
  blocks are among the global lists `R` and `Rv`, wherever another
  thread's allocator steps have put them; each operation lifts to the
  lists as it leaves them (`tokNext`), and `RunState.lift`, the call's
  blocks in front of the entry's, is the case `CallStep.liftOwn` keeps
  (`CallStep.tokNext_app`). A call's run among other threads lifts
  through it (`CallLiftI.lean`).
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile} {Ψ : RetPolicy}

/-! ## The lifted state -/

/-- **The run state of a call at the call state `s` among the global
storage tokens `R` (raw) and `Rv` (reserved)**, from `κ` (whose call
held `κ.mine`), with the skips `K` recorded since: the global state
`κ.g` with `s`'s view and bytes, the threads' references outside the
call (`κ.g.held - κ.mine`) and the call's (`s.held`), the ledger
`κ.g.L ++ K`, and the token lists `R` and `Rv`, in which the call's raw
and reserved blocks are listed (where, the other threads' allocations
decide); the call holding `s.held` and the tokens of `s.raw` and
`s.resv`, its caller `κ.hfTok`. Another thread's step changes `κ.g`'s
part (`ILifts`): it is a lift again from the state it leaves. -/
def RunState.liftIn (κ : RunState) (K : List InFlight) (s : CallState) (R Rv : List (Nat × Nat)) :
    RunState :=
  ⟨⟨s.view, s.bytes, fun q => κ.g.held q - κ.mine q + s.held q, κ.g.L ++ K, κ.g.D, κ.g.dels,
      R, Rv, κ.g.marks, κ.g.pend⟩,
    s.held, fun b => b ∈ s.raw ++ s.resv, κ.hfTok, κ.callWin⟩

/-- **The global token list after an operation of the call's** that
takes the call's tokens from `r` to `r'`, from `R`: the call's new
tokens in front, the ones it gave up taken out (the order an
allocation's `AllocStep` prepends and a free or an adoption erases in:
`tokNext_cons`, `tokNext_erase`, `tokNext_same`). -/
def tokNext (r r' R : List (Nat × Nat)) : List (Nat × Nat) :=
  r'.filter (fun b => decide (b ∉ r)) ++ R.filter (fun b => decide (b ∈ r → b ∈ r'))

/-- **The run state of a call at the call state `s`**, entered at `κ`
(where it held `κ.mine`, no token of its own), with the skips `K`
recorded since: the global state `κ.g` with `s`'s view and bytes, the
threads' references outside the call (`κ.g.held - κ.mine`) and the
call's (`s.held`), the ledger `κ.g.L ++ K`, and the call's raw and
reserved blocks in front of `κ`'s; the call holding `s.held` and the
tokens of `s.raw` and `s.resv`, its caller `κ.hfTok`. -/
def RunState.lift (κ : RunState) (K : List InFlight) (s : CallState) : RunState :=
  κ.liftIn K s (s.raw ++ κ.g.raw) (s.resv ++ κ.g.resv)

/-- The lift of the entry state, with no skip, is the entry run state,
when the call holds there what the entry state holds, among the threads'
references, and no token. -/
theorem RunState.lift_entry {κ : RunState} {args : List Nat} (hm : κ.mine = argRefs args)
    (hle : ∀ q, κ.mine q ≤ κ.g.held q) (hmt : ∀ b, ¬ κ.mineTok b) :
    κ.lift [] (CallState.entry args κ.g.V κ.g.rd) = κ := by
  obtain ⟨⟨V, rd, held, L, D, dels, raw, resv, marks, pend⟩, mine, mt, ht⟩ := κ
  simp only at hm hle hmt
  subst hm
  simp only [RunState.lift, RunState.liftIn, CallState.entry, List.append_nil, List.nil_append, RunState.mk.injEq,
    GState.mk.injEq, true_and, and_true]
  refine ⟨funext fun q => by have := hle q; omega, funext fun b => propext ?_⟩
  simp only [List.not_mem_nil, false_iff]; exact hmt b

/-- A state is the lift of `t` among the token lists `R` and `Rv` once its
fields are. -/
theorem RunState.eq_lift {κ σ : RunState} {K : List InFlight} {t : CallState} {R Rv : List (Nat × Nat)}
    (hV : σ.g.V = t.view) (hrd : σ.g.rd = t.bytes)
    (hheld : ∀ q, σ.g.held q = κ.g.held q - κ.mine q + t.held q) (hL : σ.g.L = κ.g.L ++ K)
    (hD : σ.g.D = κ.g.D) (hdels : σ.g.dels = κ.g.dels) (hraw : σ.g.raw = R)
    (hresv : σ.g.resv = Rv) (hmarks : σ.g.marks = κ.g.marks)
    (hpend : σ.g.pend = κ.g.pend)
    (hmine : ∀ q, σ.mine q = t.held q) (hmt : ∀ b, σ.mineTok b ↔ b ∈ t.raw ++ t.resv)
    (hhf : σ.hfTok = κ.hfTok) (hcw : σ.callWin = κ.callWin) : σ = κ.liftIn K t R Rv := by
  obtain ⟨⟨V, rd, held, L, D, dels, raw, resv, marks, pend⟩, mine, mt, ht, cw⟩ := σ
  simp only at hV hrd hheld hL hD hdels hraw hresv hmarks hpend hmine hmt hhf hcw
  subst hV hrd hL hD hdels hraw hresv hmarks hpend hhf hcw
  simp only [RunState.liftIn, RunState.mk.injEq, GState.mk.injEq, true_and, and_true]
  exact ⟨funext hheld, funext hmine, funext fun b => propext (hmt b)⟩

/-- A run ending at a state with the fields of a lift ends at the lift. -/
theorem GRun.lift_end {own env : (Nat → Nat) → (Nat → Nat) → RunState → RunState → Prop}
    {c p : Nat → Nat} {σ₀ σ : RunState} (h : GRun own env c p σ₀ σ) {κ : RunState}
    {K : List InFlight} {t : CallState} {R Rv : List (Nat × Nat)}
    (hV : σ.g.V = t.view) (hrd : σ.g.rd = t.bytes)
    (hheld : ∀ q, σ.g.held q = κ.g.held q - κ.mine q + t.held q) (hL : σ.g.L = κ.g.L ++ K)
    (hD : σ.g.D = κ.g.D) (hdels : σ.g.dels = κ.g.dels) (hraw : σ.g.raw = R)
    (hresv : σ.g.resv = Rv) (hmarks : σ.g.marks = κ.g.marks)
    (hpend : σ.g.pend = κ.g.pend)
    (hmine : ∀ q, σ.mine q = t.held q) (hmt : ∀ b, σ.mineTok b ↔ b ∈ t.raw ++ t.resv)
    (hhf : σ.hfTok = κ.hfTok) (hcw : σ.callWin = κ.callWin) : GRun own env c p σ₀ (κ.liftIn K t R Rv) :=
  RunState.eq_lift hV hrd hheld hL hD hdels hraw hresv hmarks hpend hmine hmt hhf hcw ▸ h

/-! ## The domain of one operation -/

/-- **What an operation of a call asks to be one of the call's own
steps** at the run state `σ` its call state `s` lifts to, toward `t`
(for the caller's protected objects `Q`, its frame `hf` and the call's
declared globals `G`), beyond the operation rules, the discipline and
the layout; each clause an implication from its operation's transition:
- a retain (`lean_inc_ref_n`) of `a`: every declared global is held by
  the call or its caller, or persistent and not being deleted (so what
  the call reads it reaches, `CallState.Reads.callAccessible_of_discipline`),
  and `a` is no single-threaded object of `Q`;
- a drop (`lean_dec_ref`) of `a`: what it can free is allocator-backed
  and, but the root, packable (the worklist's links), and it touches no
  single-threaded object of `Q`;
- an in-place write of `a` (the object or a byte of its extent
  changing): `a` is not of `Q`, and every entry about it is a `stale`
  edge (`StaleOnly`, so it is exclusive). What the write keeps of each
  level's retention is not asked: an exclusive object has no other
  reference and no owning edge into it, so no level the update checks
  (a frame holding no more of `a` than the call's, which holds none, the
  call's reference being the only one) has a stable path through it,
  and `OwnStepM.update`'s `UpdateKeeps` follows (on a stack every level
  is checked, `UpdateKeeps.iff_keeps`; an unchecked level of an
  arbitrary policy naming `a` as a root may lose a path through it)
  (`CallStep.liftWriteOp`, `StableReach.of_exclusive`). Before KEEPS this
  clause also asked that a reference the write loses the last slot to
  reach no multi-threaded object of `Q` by owning edges;
- a free (`lean_free_object`) of `a` at count 1: `a` is not of `Q`,
  `StaleOnly`, and allocator-backed (`AllocBacked`).
The storage operations ask nothing. -/
def LiftStepOK (Q : Nat → Prop) (hf : Nat → Nat) (G : Nat → Prop) (σ : RunState)
    (s t : CallState) : Prop :=
  (∀ a n, s.Reads G a → IncRefN a n s.view s.bytes (.ok (t.view, t.bytes)) →
    t.held = (fun q => s.held q + if q = a then n else 0) →
    (∀ q, G q → 0 < s.held q + hf q ∨ (∃ o, s.view.heap q = some o ∧ o.1.rc = 0) ∧ q ∉ σ.g.D) ∧
    (Q a → ∀ o, s.view.heap a = some o → o.1.rc ≤ 0)) ∧
  (∀ a, 0 < s.held a → DecRef a s.view s.bytes (.ok (t.view, t.bytes)) →
    t.held = (fun q => s.held q - if q = a then 1 else 0) →
    (∀ c, DropExhausts s.view.heap a c → ∀ o, s.view.heap c = some o →
      AllocBacked s.view c o ∧ (c ≠ a → Packable c)) ∧
    (∀ x o, Q x → s.view.heap x = some o → 0 < o.1.rc → ¬ DropTouches s.view.heap a x)) ∧
  (∀ a o o', 0 < s.held a → s.view.heap a = some o → o.1.rc = 1 →
    t.view = { s.view with heap := s.view.heap.set a o' } →
    t.held = (fun q => s.held q + o.2.refs.count q - o'.2.refs.count q) →
    (o' ≠ o ∨ t.bytes ≠ s.bytes) →
    ¬ Q a ∧ StaleOnly σ.g.L a) ∧
  (∀ a o, 0 < s.held a → s.view.heap a = some o → o.1.rc = 1 →
    FreeObject a s.view s.bytes (.ok (t.view, t.bytes)) →
    t.held = (fun q => s.held q - (if q = a then 1 else 0) + o.2.refs.count q) →
    ¬ Q a ∧ StaleOnly σ.g.L a ∧ AllocBacked s.view a o)

/-! ## One operation -/

/-- One own step, then nothing: a run. -/
theorem GRun.one {Q Qm : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState} {env : (Nat → Nat) → (Nat → Nat) → RunState → RunState → Prop}
    (h : OwnStepM A Ψ Q Qm hf c p s s') : GRun (OwnStepM A Ψ Q Qm hf) env c p s s' :=
  (GRun.own h (.done _)).cast (fun _ => by simp) (fun _ => by simp)

section Lift

variable {Q : Nat → Prop} {hf : Nat → Nat} {κ : RunState} {K : List InFlight} {s t : CallState}
  {Qm : Nat → Prop} {R Rv : List (Nat × Nat)}

/-- **A storage operation of the call as an allocator step between
lifted states**, the global token lists `R`, `Rv` before it and `R'`,
`Rv'` after: the call's tokens after it are those of the global ones
that were the call's or new (`hiff`), every other token keeps its
records, its pending record and its bytes, and an object it adds is
encoded and zero-padded. -/
theorem OwnStep.liftAlloc {c p : Nat → Nat} {R' Rv' : List (Nat × Nat)} (hidle : κ.g.CallIdle)
    (K' : List InFlight) (hst : AllocStep A c p (κ.liftIn K s R Rv).g (κ.liftIn K' t R' Rv').g)
    (hiff : ∀ b, b ∈ t.raw ++ t.resv ↔ (b ∈ s.raw ++ s.resv ∨ b ∉ R ++ Rv) ∧ b ∈ R' ++ Rv')
    (hpend : ∀ b ∈ R ++ Rv, b ∉ s.raw ++ s.resv →
      (R' ++ Rv').count b = (R ++ Rv).count b ∧ t.view.pending.count b = s.view.pending.count b ∧
        ∀ x, b.1 ≤ x → x < b.1 + b.2 → t.bytes x = s.bytes x)
    (hc : ∀ q, c q ≤ s.held q) (hm : t.held = fun q => s.held q + p q - c q)
    (hreads : ∀ x o, s.view.heap x = none → t.view.heap x = some o →
      ObjAt A t.bytes x o ∧ ZeroPadded t.bytes x o)
    (hstQ : ∀ x o, Q x → s.view.heap x = some o → 0 < o.1.rc → t.view.heap x = s.view.heap x) :
    OwnStepM A Ψ Q Qm hf c p (κ.liftIn K s R Rv) (κ.liftIn K' t R' Rv') :=
  .alloc hst hc hm hpend (funext fun b => propext (hiff b)) rfl hreads hstQ rfl hidle rfl

/-- A token of the call's at a lifted state is pending in its view. -/
theorem lift_pending {b : Nat × Nat} (ht : (κ.liftIn K s R Rv).g.TokensOK) (hb : b ∈ R ∨ b ∈ Rv) :
    b ∈ s.view.pending :=
  ht.2.1 b (by rcases hb with hb | hb <;> simp [RunState.liftIn, hb])

/-- Two pending blocks of a laid-out view are apart. -/
theorem lift_apart {hf : Nat → Nat} {σ : RunState} (hl : σ.Laid A hf) {b c : Nat × Nat}
    (hb : b ∈ σ.g.V.pending) (hc : c ∈ σ.g.V.pending) (hne : b ≠ c) :
    c.1 + c.2 ≤ b.1 ∨ b.1 + b.2 ≤ c.1 :=
  (hl.2.2.1 c hc).2.2.2 b hb hne

/-- A fresh block of a laid-out lifted state's view is no token. -/
theorem lift_fresh {n p : Nat} (ht : (κ.liftIn K s R Rv).g.TokensOK) (hn : 0 < n)
    (hap : s.view.Apart p n) : (p, n) ∉ R ++ Rv := fun hm => by
  rcases hap.2.1 _ (ht.2.1 _ hm) with e | e <;> simp at e <;> omega

end Lift

/-! ## The global token lists after an operation -/

/-- `tokNext` of no change. -/
theorem tokNext_same (r R : List (Nat × Nat)) : tokNext r r R = R := by
  have e1 : r.filter (fun b => decide (b ∉ r)) = [] :=
    List.filter_eq_nil_iff.mpr fun a ha => by simp [ha]
  rw [tokNext, e1, List.nil_append]
  exact List.filter_eq_self.mpr fun a _ => by simp

/-- `tokNext` of a new token. -/
theorem tokNext_cons {r R : List (Nat × Nat)} {x : Nat × Nat} (hx : x ∉ r) :
    tokNext r (x :: r) R = x :: R := by
  have e1 : r.filter (fun b => decide (b ∉ r)) = [] :=
    List.filter_eq_nil_iff.mpr fun a ha => by simp [ha]
  rw [tokNext, List.filter_cons_of_pos (by simpa using hx), e1, List.cons_append, List.nil_append]
  congr 1
  exact List.filter_eq_self.mpr fun a _ => by
    simp only [List.mem_cons, decide_eq_true_eq]; exact fun h => .inr h

/-- `tokNext` of a token taken out. -/
theorem tokNext_erase {r R : List (Nat × Nat)} {x : Nat × Nat} (hr : r.Nodup) (hR : R.Nodup)
    (hx : x ∈ r) : tokNext r (r.erase x) R = R.erase x := by
  have e1 : (r.erase x).filter (fun b => decide (b ∉ r)) = [] :=
    List.filter_eq_nil_iff.mpr fun a ha => by simp [List.mem_of_mem_erase ha]
  rw [tokNext, e1, List.nil_append, hR.erase_eq_filter]
  refine List.filter_congr fun b _ => ?_
  by_cases hb : b ∈ r
  · by_cases e : b = x
    · subst e; simp [hb, hr.mem_erase_iff]
    · simp [hb, hr.mem_erase_iff, e]
  · have : b ≠ x := fun e => hb (e ▸ hx)
    simp [hb, this]

section Ops

variable {Q : Nat → Prop} {hf : Nat → Nat} {κ : RunState} {K : List InFlight} {s : CallState}
  {Qm : Nat → Prop} {R Rv : List (Nat × Nat)}

theorem CallStep.liftAllocOp {E : RuntimeEnv A} {n p : Nat} {V' : AllocView} {rd' : ByteReader}
    (hidle : κ.g.CallIdle) (hR : ∀ b ∈ s.raw, b ∈ R) (hRv : ∀ b ∈ s.resv, b ∈ Rv)
    (hp : Packable p) (hmx : n ≤ mallocMax) (hA : s.view.Allocated E s.bytes n p V' rd')
    (ht : (κ.liftIn K s R Rv).g.TokensOK) :
    OwnStepM A Ψ Q Qm hf (fun _ => 0) (fun _ => 0) (κ.liftIn K s R Rv)
      (κ.liftIn K ⟨V', rd', s.held, (p, n) :: s.raw, s.resv⟩ ((p, n) :: R) Rv) := by
  obtain ⟨hn, -, hok, hap, rfl, hw⟩ := hA
  have hfr := lift_fresh ht hn hap
  refine OwnStep.liftAlloc hidle K (.alloc hn hok hap rfl hw rfl rfl rfl rfl rfl rfl hp hmx)
    (fun b => ?_) (fun b hb hn' => ⟨?_, ?_, fun x h1 h2 => hw x ?_⟩) (fun _ => Nat.zero_le _)
    (funext fun _ => rfl) (fun x _ h h' => by simp only at h'; rw [h] at h'; cases h')
    (fun _ _ _ _ _ => rfl)
  · by_cases e : b = (p, n)
    · subst e; simp only [List.cons_append, List.mem_cons, true_or, hfr, not_false_eq_true,
        or_true, and_self]
    · simp only [List.cons_append, List.mem_cons, e, false_or, List.mem_append]
      constructor
      · rintro (h | h)
        · exact ⟨.inl (.inl h), .inl (hR b h)⟩
        · exact ⟨.inl (.inr h), .inr (hRv b h)⟩
      · rintro ⟨h | h, h'⟩
        · exact h
        · exact absurd (by simpa using h') h
  · have e : b ≠ (p, n) := fun e => hfr (e ▸ hb)
    simp [Ne.symm e]
  · have e : b ≠ (p, n) := fun e => hfr (e ▸ hb)
    simp [Ne.symm e]
  · rcases hap.2.1 b (ht.2.1 b hb) with e | e <;> omega

theorem CallStep.liftReserveOp {E : RuntimeEnv A} {p : Nat} {V' : AllocView} {rd' : ByteReader}
    (hidle : κ.g.CallIdle) (hR : ∀ b ∈ s.raw, b ∈ R) (hRv : ∀ b ∈ s.resv, b ∈ Rv)
    (hRes : s.view.Reserved E s.bytes (miMallocExtent 0) p V' rd')
    (ht : (κ.liftIn K s R Rv).g.TokensOK) :
    OwnStepM A Ψ Q Qm hf (fun _ => 0) (fun _ => 0) (κ.liftIn K s R Rv)
      (κ.liftIn K ⟨V', rd', s.held, s.raw, (p, miMallocExtent 0) :: s.resv⟩ R
        ((p, miMallocExtent 0) :: Rv)) := by
  obtain ⟨hn, -, hok, hap, rfl, hw⟩ := hRes
  have hfr := lift_fresh ht hn hap
  refine OwnStep.liftAlloc hidle K (.reserve hok hap rfl hw rfl rfl rfl rfl rfl rfl)
    (fun b => ?_) (fun b hb hn' => ⟨?_, ?_, fun x h1 h2 => hw x ?_⟩) (fun _ => Nat.zero_le _)
    (funext fun _ => rfl) (fun x _ h h' => by simp only at h'; rw [h] at h'; cases h')
    (fun _ _ _ _ _ => rfl)
  · by_cases e : b = (p, miMallocExtent 0)
    · subst e
      simp only [List.mem_append, List.mem_cons, true_or, or_true, and_true, true_iff]
      exact .inr (by simpa using hfr)
    · simp only [List.mem_append, List.mem_cons, e, false_or]
      constructor
      · rintro (h | h)
        · exact ⟨.inl (.inl h), .inl (hR b h)⟩
        · exact ⟨.inl (.inr h), .inr (hRv b h)⟩
      · rintro ⟨h | h, h'⟩
        · exact h
        · exact absurd h' h
  · have e : b ≠ (p, miMallocExtent 0) := fun e => hfr (e ▸ hb)
    simp [Ne.symm e]
  · have e : b ≠ (p, miMallocExtent 0) := fun e => hfr (e ▸ hb)
    simp [Ne.symm e]
  · rcases hap.2.1 b (ht.2.1 b hb) with e | e <;> omega

/-- The call's tokens are the global ones it holds: membership is kept. -/
theorem lift_iff_same {R Rv : List (Nat × Nat)} {r v : List (Nat × Nat)} (hR : ∀ b ∈ r, b ∈ R)
    (hRv : ∀ b ∈ v, b ∈ Rv) (b : Nat × Nat) :
    b ∈ r ++ v ↔ (b ∈ r ++ v ∨ b ∉ R ++ Rv) ∧ b ∈ R ++ Rv := by
  simp only [List.mem_append]
  constructor
  · rintro (h | h)
    · exact ⟨.inl (.inl h), .inl (hR b h)⟩
    · exact ⟨.inl (.inr h), .inr (hRv b h)⟩
  · rintro ⟨h | h, h'⟩
    · exact h
    · exact absurd h' h

theorem CallStep.liftInitOp {p n q m : Nat} {rd' : ByteReader} (hidle : κ.g.CallIdle)
    (hR : ∀ b ∈ s.raw, b ∈ R) (hRv : ∀ b ∈ s.resv, b ∈ Rv)
    (hb : (p, n) ∈ s.raw) (h1 : p ≤ q)
    (h2 : q + m ≤ p + n) (hw : WritesOnly s.bytes rd' q m) (hl : (κ.liftIn K s R Rv).Laid A hf)
    (ht : (κ.liftIn K s R Rv).g.TokensOK) :
    OwnStepM A Ψ Q Qm hf (fun _ => 0) (fun _ => 0) (κ.liftIn K s R Rv)
      (κ.liftIn K ⟨s.view, rd', s.held, s.raw, s.resv⟩ R Rv) := by
  have hpn := lift_pending ht (.inl (hR _ hb))
  refine OwnStep.liftAlloc hidle K (.init (hR _ hb) hpn h1 h2 rfl hw rfl rfl rfl rfl rfl rfl)
    (lift_iff_same hR hRv) (fun b hb' hn => ⟨rfl, rfl, fun x h3 h4 => hw x ?_⟩)
    (fun _ => Nat.zero_le _)
    (funext fun _ => rfl) (fun x _ h h' => by simp only at h'; rw [h] at h'; cases h')
    (fun _ _ _ _ _ => rfl)
  have hne : b ≠ (p, n) := fun e => hn (e ▸ List.mem_append_left _ hb)
  rcases lift_apart hl (ht.2.1 b hb') hpn hne with e | e <;> omega

/-- Taking a token of the call's out of the global lists. -/
theorem lift_iff_erase {R Rv r v : List (Nat × Nat)} {x : Nat × Nat}
    (hnd : (R ++ Rv).Nodup) (hR : ∀ b ∈ r, b ∈ R) (hRv : ∀ b ∈ v, b ∈ Rv) (hrv : (r ++ v).Nodup)
    (b : Nat × Nat) :
    b ∈ r.erase x ++ v.erase x ↔ (b ∈ r ++ v ∨ b ∉ R ++ Rv) ∧ b ∈ R.erase x ++ Rv.erase x := by
  have hRn := (List.nodup_append.mp hnd).1
  have hRvn := (List.nodup_append.mp hnd).2.1
  have hrn := (List.nodup_append.mp hrv).1
  have hvn := (List.nodup_append.mp hrv).2.1
  simp only [List.mem_append, hRn.mem_erase_iff, hRvn.mem_erase_iff, hrn.mem_erase_iff,
    hvn.mem_erase_iff]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨.inl (.inl h2), .inl ⟨h1, hR b h2⟩⟩
    · exact ⟨.inl (.inr h2), .inr ⟨h1, hRv b h2⟩⟩
  · rintro ⟨(h | h) | h, (⟨h1, h2⟩ | ⟨h1, h2⟩)⟩
    · exact .inl ⟨h1, h⟩
    · exact .inl ⟨h1, h⟩
    · exact .inr ⟨h1, h⟩
    · exact .inr ⟨h1, h⟩
    · exact absurd (.inl h2) h
    · exact absurd (.inr h2) h

/-- The other tokens' counts after a token of the call's is taken out. -/
theorem lift_count_erase {R Rv r v : List (Nat × Nat)} {x b : Nat × Nat} (hx : x ∈ r ∨ x ∈ v)
    (hb : b ∉ r ++ v) : (R.erase x ++ Rv.erase x).count b = (R ++ Rv).count b := by
  have hne : b ≠ x := fun e => hb (e ▸ List.mem_append.mpr hx)
  simp only [List.count_append, List.count_erase_of_ne hne]

theorem CallStep.liftFreeRawOp {p n : Nat} {rd' : ByteReader} (hidle : κ.g.CallIdle)
    (hR : ∀ b ∈ s.raw, b ∈ R) (hRv : ∀ b ∈ s.resv, b ∈ Rv) (hrv : (s.raw ++ s.resv).Nodup)
    (hb : (p, n) ∈ s.raw)
    (hw : WritesOnly s.bytes rd' p n) (hl : (κ.liftIn K s R Rv).Laid A hf)
    (ht : (κ.liftIn K s R Rv).g.TokensOK) :
    OwnStepM A Ψ Q Qm hf (fun _ => 0) (fun _ => 0) (κ.liftIn K s R Rv)
      (κ.liftIn K ⟨{ s.view with pending := s.view.pending.erase (p, n) }, rd', s.held,
        s.raw.erase (p, n), s.resv⟩ (R.erase (p, n)) (Rv.erase (p, n))) := by
  have hpn := lift_pending ht (.inl (hR _ hb))
  have hnr : (p, n) ∉ s.resv := fun hm =>
    (List.nodup_append.mp hrv).2.2 _ hb _ hm rfl
  refine OwnStep.liftAlloc hidle K (.free (.inl (hR _ hb)) hpn rfl hw rfl rfl rfl rfl rfl rfl)
    (fun b => ?_) (fun b hb' hn => ⟨lift_count_erase (.inl hb) hn, ?_, fun x h3 h4 => hw x ?_⟩)
    (fun _ => Nat.zero_le _)
    (funext fun _ => rfl) (fun x _ h h' => by simp only at h'; rw [h] at h'; cases h')
    (fun _ _ _ _ _ => rfl)
  · have := lift_iff_erase ht.1 hR hRv hrv (x := (p, n)) b
    rwa [List.erase_of_not_mem hnr] at this
  · have hne : b ≠ (p, n) := fun e => hn (e ▸ List.mem_append_left _ hb)
    exact List.count_erase_of_ne hne
  · have hne : b ≠ (p, n) := fun e => hn (e ▸ List.mem_append_left _ hb)
    rcases lift_apart hl (ht.2.1 b hb') hpn hne with e | e <;> omega

theorem CallStep.liftFreeReservedOp {p n : Nat} {rd' : ByteReader} (hidle : κ.g.CallIdle)
    (hR : ∀ b ∈ s.raw, b ∈ R) (hRv : ∀ b ∈ s.resv, b ∈ Rv) (hrv : (s.raw ++ s.resv).Nodup)
    (hb : (p, n) ∈ s.resv)
    (hw : WritesOnly s.bytes rd' p n) (hl : (κ.liftIn K s R Rv).Laid A hf)
    (ht : (κ.liftIn K s R Rv).g.TokensOK) :
    OwnStepM A Ψ Q Qm hf (fun _ => 0) (fun _ => 0) (κ.liftIn K s R Rv)
      (κ.liftIn K ⟨{ s.view with pending := s.view.pending.erase (p, n) }, rd', s.held, s.raw,
        s.resv.erase (p, n)⟩ (R.erase (p, n)) (Rv.erase (p, n))) := by
  have hpn := lift_pending ht (.inr (hRv _ hb))
  have hnr : (p, n) ∉ s.raw := fun hm =>
    (List.nodup_append.mp hrv).2.2 _ hm _ hb rfl
  refine OwnStep.liftAlloc hidle K (.free (.inr (hRv _ hb)) hpn rfl hw rfl rfl rfl rfl rfl rfl)
    (fun b => ?_) (fun b hb' hn => ⟨lift_count_erase (.inr hb) hn, ?_, fun x h3 h4 => hw x ?_⟩)
    (fun _ => Nat.zero_le _)
    (funext fun _ => rfl) (fun x _ h h' => by simp only at h'; rw [h] at h'; cases h')
    (fun _ _ _ _ _ => rfl)
  · have := lift_iff_erase ht.1 hR hRv hrv (x := (p, n)) b
    rwa [List.erase_of_not_mem hnr] at this
  · have hne : b ≠ (p, n) := fun e => hn (e ▸ List.mem_append_right _ hb)
    exact List.count_erase_of_ne hne
  · have hne : b ≠ (p, n) := fun e => hn (e ▸ List.mem_append_right _ hb)
    rcases lift_apart hl (ht.2.1 b hb') hpn hne with e | e <;> omega

theorem CallStep.liftPublishOp {p : Nat} {o : Obj} (hidle : κ.g.CallIdle)
    (hR : ∀ b ∈ s.raw, b ∈ R) (hRv : ∀ b ∈ s.resv, b ∈ Rv) (hrv : (s.raw ++ s.resv).Nodup)
    (hb : (p, o.extent) ∈ s.raw)
    (hobj : ObjAt A s.bytes p o) (h1 : o.1.rc = 1) (hah : AllocHeader o) (hz : ZeroPadded s.bytes p o)
    (hle : ∀ q, o.2.refs.count q ≤ s.held q) (hl : (κ.liftIn K s R Rv).Laid A hf)
    (ht : (κ.liftIn K s R Rv).g.TokensOK) :
    s.view.heap p = none ∧ ∀ {Qm : Nat → Prop},
      OwnStepM A Ψ Q Qm hf (fun q => o.2.refs.count q) (single p) (κ.liftIn K s R Rv)
      (κ.liftIn K ⟨s.view.publish p o, s.bytes,
        fun q => s.held q - o.2.refs.count q + if q = p then 1 else 0, s.raw.erase (p, o.extent),
        s.resv⟩ (R.erase (p, o.extent)) Rv) := by
  have hpn := lift_pending ht (.inl (hR _ hb))
  have hnr : (p, o.extent) ∉ s.resv := fun hm =>
    (List.nodup_append.mp hrv).2.2 _ hb _ hm rfl
  have hnRv : (p, o.extent) ∉ Rv := fun hm =>
    (List.nodup_append.mp ht.1).2.2 _ (hR _ hb) _ hm rfl
  have hr0 : s.view.heap p = none := by
    cases e : s.view.heap p with
    | none => rfl
    | some o₁ =>
      have := (hl.2.2.1 _ hpn).2.2.1 p o₁ e
      have := (hl.2.2.1 _ hpn).1
      have := (hl.1.ok e).2
      simp only at *; omega
  refine ⟨hr0, OwnStep.liftAlloc hidle K (.adopt (hR _ hb) hpn hr0 hobj.2.1 h1
      (fun q => by have := hle q; simp only [RunState.liftIn]; omega) rfl rfl
      (funext fun q => by
        have := hle q; simp only [RunState.liftIn, single]; split <;> omega) rfl rfl rfl
      rfl rfl hah)
    (fun b => ?_) (fun b hb' hn => ⟨?_, ?_, fun _ _ _ => rfl⟩) hle
    (funext fun q => by have := hle q; simp only [single]; split <;> omega)
    (fun x o' h h' => ?_) (fun x o' _ h _ => ?_)⟩
  · have := lift_iff_erase ht.1 hR hRv hrv (x := (p, o.extent)) b
    simp only [RunState.liftIn] at this
    rwa [List.erase_of_not_mem hnr, List.erase_of_not_mem hnRv] at this
  · have := lift_count_erase (R := R) (Rv := Rv) (.inl hb) hn
    rwa [List.erase_of_not_mem hnRv] at this
  · have hne : b ≠ (p, o.extent) := fun e => hn (e ▸ List.mem_append_left _ hb)
    exact List.count_erase_of_ne hne
  · simp only [AllocView.publish] at h'
    split at h'
    · rename_i e; subst e; cases h'; exact ⟨hobj, hz⟩
    · rw [h] at h'; cases h'
  · have hx : x ≠ p := fun e => by subst e; rw [hr0] at h; cases h
    simp [AllocView.publish, hx]

end Ops

section Refs

variable {Q : Nat → Prop} {hf : Nat → Nat} {κ : RunState} {K : List InFlight} {s : CallState}
  {Qm : Nat → Prop} {R Rv : List (Nat × Nat)}

/-- **A retain as `Prim.incRefN`.**
At a general run index `P`; `CallStep.liftRetainOp` is its instance at `P = ⊥`. -/
theorem CallStep.liftRetainOpP {Pw : Nat → Prop} {G : Nat → Prop} {a n : Nat} {V' : AllocView} {rd' : ByteReader}
    (hidle : κ.g.CallIdle)
    (hr : s.Reads G a) (hn : n < addrSpace) (hi : IncRefN a n s.view s.bytes (.ok (V', rd')))
    (hd : DisciplineP Q Pw hf (κ.liftIn K s R Rv)) (hl : (κ.liftIn K s R Rv).Laid A hf)
    (hroots : ∀ q, G q → 0 < s.held q + hf q ∨ (∃ o, s.view.heap q = some o ∧ o.1.rc = 0) ∧
      q ∉ (κ.liftIn K s R Rv).g.D)
    (hQ : Q a → ∀ o, s.view.heap a = some o → o.1.rc ≤ 0) :
    ∃ o, s.view.heap a = some o ∧ ∀ {Qm : Nat → Prop},
      OwnStepM A Ψ Q Qm hf (fun _ => 0) (fun q => if q = a then n else 0) (κ.liftIn K s R Rv)
        (κ.liftIn (K ++ List.replicate (incSkipped o.1.rc n) (.skippedInc a))
          ⟨V', rd', fun q => s.held q + if q = a then n else 0, s.raw, s.resv⟩ R Rv) := by
  obtain ⟨hca, haD⟩ := CallState.Reads.callAccessible_of_disciplineP (s := κ.liftIn K s R Rv) hd rfl
    (fun q hq => hq.elim (fun h => .inl (by simp only [RunState.liftIn]; omega))
      fun h => hroots q h) hr
  have hcw : ∀ o, s.view.heap a = some o → CountWordAt A s.view s.bytes a := fun o ho =>
    AllocView.LaidOff.countWordAt hl ho fun h => h.elim haD fun hn => hn hca.visible
  obtain ⟨o, ho, hG⟩ := hd.inv.incRefN haD (fun o (ho : s.view.heap a = some o) => by
    obtain ⟨o₁, ho₁, -, hrr, -⟩ := hcw o ho; rw [ho] at ho₁; cases ho₁; exact hrr) hi
  replace ho : s.view.heap a = some o := ho
  have hcwo := hcw o ho
  have hrr : RcRange o.1.rc := by
    obtain ⟨o₁, ho₁, -, hrr, -⟩ := hcw o ho; rw [ho] at ho₁; cases ho₁; exact hrr
  refine ⟨o, ho, fun {Qm} => ?_⟩
  have hprim : Prim A (fun _ => 0) (fun q => if q = a then n else 0) (κ.liftIn K s R Rv).g V' rd'
      ((κ.g.L ++ K) ++ List.replicate (incSkipped o.1.rc n) (.skippedInc a)) :=
    .incRefN haD ho hrr hcwo (fun _ _ _ => AllocView.LaidOff.countApart hl ho) hn hi
  have hV' := hi
  obtain ⟨o₂, ho₂, rfl, -, -⟩ := hV'
  rw [ho] at ho₂; cases ho₂
  rw [List.append_assoc] at hprim
  refine OwnPrimStep.ownStep ⟨⟨hprim, funext fun q => by simp only [RunState.liftIn]; split <;> omega,
    rfl, ?_, rfl, rfl, rfl, rfl, rfl⟩, fun x ox hq (hx : s.view.heap x = some ox) hpos => ?_, fun _ => Nat.zero_le _,
    funext fun q => by simp [RunState.liftIn], fun _ x hx => ?_, rfl, rfl, hidle⟩
  · simpa only [GState.Inv, RunState.liftIn, List.append_assoc, Nat.add_assoc] using hG
  · by_cases e : x = a
    · subst e; rw [ho] at hx; cases hx; exact absurd (hQ hq o ho) (by omega)
    · simp [RunState.liftIn, LeanHeap.setRc, e]
  · by_cases e : x = a
    · subst e; exact hca
    · simp [e] at hx

/-- **A retain as `Prim.incRefN`.** -/
theorem CallStep.liftRetainOp {G : Nat → Prop} {a n : Nat} {V' : AllocView} {rd' : ByteReader}
    (hidle : κ.g.CallIdle)
    (hr : s.Reads G a) (hn : n < addrSpace) (hi : IncRefN a n s.view s.bytes (.ok (V', rd')))
    (hd : Discipline Q hf (κ.liftIn K s R Rv)) (hl : (κ.liftIn K s R Rv).Laid A hf)
    (hroots : ∀ q, G q → 0 < s.held q + hf q ∨ (∃ o, s.view.heap q = some o ∧ o.1.rc = 0) ∧
      q ∉ (κ.liftIn K s R Rv).g.D)
    (hQ : Q a → ∀ o, s.view.heap a = some o → o.1.rc ≤ 0) :
    ∃ o, s.view.heap a = some o ∧ ∀ {Qm : Nat → Prop},
      OwnStepM A Ψ Q Qm hf (fun _ => 0) (fun q => if q = a then n else 0) (κ.liftIn K s R Rv)
        (κ.liftIn (K ++ List.replicate (incSkipped o.1.rc n) (.skippedInc a))
          ⟨V', rd', fun q => s.held q + if q = a then n else 0, s.raw, s.resv⟩ R Rv) :=
  CallStep.liftRetainOpP hidle hr hn hi hd hl hroots hQ

end Refs

/-- An in-place change of kind (`InPlace`) of an object at count 1 is
under the runtime's update guard. -/
theorem InPlace.guard {o o' : Obj} (hip : InPlace o o') (h1 : o.1.rc = 1) : o.UpdateGuard := by
  obtain ⟨hdr, b⟩ := o
  obtain ⟨hdr', b'⟩ := o'
  obtain ⟨-, hm⟩ := hip
  unfold Obj.UpdateGuard
  cases b <;> cases b' <;> simp_all

section Refs2

variable {Q : Nat → Prop} {hf : Nat → Nat} {κ : RunState} {K : List InFlight} {s : CallState}
  {Qm : Nat → Prop} {R Rv : List (Nat × Nat)}

/-- **A drop as `Prim.decRef`** (`OwnStep.decRefRun_skips`), its skips
`DropSkips`'. At a general run index `P`; `CallStep.liftDropOpIdle` is its instance at `P = ⊥`. -/
theorem CallStep.liftDropOpIdleP {Pw : Nat → Prop} {a : Nat} {V' : AllocView} {rd' : ByteReader} (hidle : κ.g.CallIdle)
    (hh : 0 < s.held a)
    (hT : TaskFree s.view.heap a) (hdec : DecRef a s.view s.bytes (.ok (V', rd')))
    (hd : DisciplineP Q Pw hf (κ.liftIn K s R Rv)) (hl : (κ.liftIn K s R Rv).Laid A hf)
    (hfr : ∀ c, DropExhausts s.view.heap a c → ∀ o, s.view.heap c = some o →
      AllocBacked s.view c o ∧ (c ≠ a → Packable c))
    (hQd : ∀ x o, Q x → s.view.heap x = some o → 0 < o.1.rc → ¬ DropTouches s.view.heap a x) :
    ∃ L₂, DropSkips s.view.heap V'.heap a L₂ ∧ ∀ {Qm : Nat → Prop} {env : (Nat → Nat) → (Nat → Nat) → RunState → RunState → Prop},
      GRun (fun c p s s' => OwnStepM A Ψ Q Qm hf c p s s' ∧ s.g.CallIdle ∧ s'.g.CallIdle) env
        (single a) (fun _ => 0) (κ.liftIn K s R Rv)
        (κ.liftIn (K ++ L₂) ⟨V', rd', fun q => s.held q - if q = a then 1 else 0, s.raw, s.resv⟩ R Rv) := by
  have ha : 1 ≤ (κ.liftIn K s R Rv).mine a := hh
  obtain ⟨L₂, hS, hrun⟩ := OwnStep.decRefRun_skipsIdle (Q := Q) (hf := hf)
    (κ.liftIn K s R Rv) (hd.dropPreGlobal hl ha fun c hc o ho =>
      ⟨(hfr c hc o ho).1, (hfr c hc o ho).2, hT c hc.reachable o ho (hc.tracked ho)⟩) hdec ha
    (fun x ox hq hx hpos => DecRef.heap_eq_of_not_touches hdec (hQd x ox hq hx hpos)) hidle
  refine ⟨L₂, hS, fun {Qm env} => hrun.lift_end rfl rfl (fun q => ?_) (List.append_assoc _ _ _) rfl rfl rfl rfl rfl rfl
    (fun q => ?_) (fun _ => Iff.rfl) rfl rfl⟩
  · simp only [RunState.liftIn, single]
    by_cases e : q = a
    · rw [e]; simp only [ite_true]; omega
    · simp only [e, ite_false]; omega
  · simp only [RunState.liftIn, single]

/-- **A drop as `Prim.decRef`** (`OwnStep.decRefRun_skips`), its skips
`DropSkips`'. -/
theorem CallStep.liftDropOpIdle {a : Nat} {V' : AllocView} {rd' : ByteReader} (hidle : κ.g.CallIdle)
    (hh : 0 < s.held a)
    (hT : TaskFree s.view.heap a) (hdec : DecRef a s.view s.bytes (.ok (V', rd')))
    (hd : Discipline Q hf (κ.liftIn K s R Rv)) (hl : (κ.liftIn K s R Rv).Laid A hf)
    (hfr : ∀ c, DropExhausts s.view.heap a c → ∀ o, s.view.heap c = some o →
      AllocBacked s.view c o ∧ (c ≠ a → Packable c))
    (hQd : ∀ x o, Q x → s.view.heap x = some o → 0 < o.1.rc → ¬ DropTouches s.view.heap a x) :
    ∃ L₂, DropSkips s.view.heap V'.heap a L₂ ∧ ∀ {Qm : Nat → Prop} {env : (Nat → Nat) → (Nat → Nat) → RunState → RunState → Prop},
      GRun (fun c p s s' => OwnStepM A Ψ Q Qm hf c p s s' ∧ s.g.CallIdle ∧ s'.g.CallIdle) env
        (single a) (fun _ => 0) (κ.liftIn K s R Rv)
        (κ.liftIn (K ++ L₂) ⟨V', rd', fun q => s.held q - if q = a then 1 else 0, s.raw, s.resv⟩ R Rv) :=
  CallStep.liftDropOpIdleP hidle hh hT hdec hd hl hfr hQd

/-- `CallStep.liftDropOpIdle` without the idle states. -/
theorem CallStep.liftDropOp {a : Nat} {V' : AllocView} {rd' : ByteReader} (hidle : κ.g.CallIdle)
    (hh : 0 < s.held a)
    (hT : TaskFree s.view.heap a) (hdec : DecRef a s.view s.bytes (.ok (V', rd')))
    (hd : Discipline Q hf (κ.liftIn K s R Rv)) (hl : (κ.liftIn K s R Rv).Laid A hf)
    (hfr : ∀ c, DropExhausts s.view.heap a c → ∀ o, s.view.heap c = some o →
      AllocBacked s.view c o ∧ (c ≠ a → Packable c))
    (hQd : ∀ x o, Q x → s.view.heap x = some o → 0 < o.1.rc → ¬ DropTouches s.view.heap a x) :
    ∃ L₂, DropSkips s.view.heap V'.heap a L₂ ∧ ∀ {Qm : Nat → Prop} {env : (Nat → Nat) → (Nat → Nat) → RunState → RunState → Prop},
      GRun (OwnStepM A Ψ Q Qm hf) env (single a) (fun _ => 0) (κ.liftIn K s R Rv)
        (κ.liftIn (K ++ L₂) ⟨V', rd', fun q => s.held q - if q = a then 1 else 0, s.raw, s.resv⟩ R Rv) :=
  let ⟨L₂, hS, h⟩ := CallStep.liftDropOpIdle (Ψ := Ψ) hidle hh hT hdec hd hl hfr hQd
  ⟨L₂, hS, fun {Qm env} => (h (Qm := Qm) (env := env)).ofIdle⟩

/-- **A free as `Prim.freeObject`**: no ledger entry is from the object
(`Discipline.noSrc_of_mine`), so its references come out whole and the
ledger is kept. At a general run index `P`; `CallStep.liftFreeOp` is its instance at `P = ⊥`. -/
theorem CallStep.liftFreeOpP {Pw : Nat → Prop} {a : Nat} {o : Obj} {V' : AllocView} {rd' : ByteReader}
    (hidle : κ.g.CallIdle)
    (hh : 0 < s.held a) (ho : s.view.heap a = some o) (h1 : o.1.rc = 1) (hk : FreeObjectKind o.2)
    (hfo : FreeObject a s.view s.bytes (.ok (V', rd'))) (hd : DisciplineP Q Pw hf (κ.liftIn K s R Rv))
    (hl : (κ.liftIn K s R Rv).Laid A hf) (hQa : ¬ Q a) (hso : StaleOnly (κ.liftIn K s R Rv).g.L a)
    (hab : AllocBacked s.view a o) :
    OwnStepM A Ψ Q Qm hf (single a) (fun q => o.2.refs.count q) (κ.liftIn K s R Rv)
      (κ.liftIn K ⟨V', rd', fun q => s.held q - (if q = a then 1 else 0) + o.2.refs.count q, s.raw,
        s.resv⟩ R Rv) := by
  have ha : 1 ≤ (κ.liftIn K s R Rv).mine a := hh
  have hpre := hd.freeObjectPreGlobal hl ha ho h1 hk hab hso
  obtain ⟨op', hop', -, -, hG⟩ := hpre.freeObject hfo
  have hop'' : s.view.heap a = some op' := hop'
  rw [ho] at hop''; cases hop''
  have hsrc := hd.noSrc_of_mine ha
  have hst0 : ∀ x, (κ.liftIn K s R Rv).g.L.count (.stale a x) = 0 := fun x =>
    List.count_eq_zero.mpr fun hm => hsrc _ hm rfl
  have hflt : ((κ.liftIn K s R Rv).g.L.filter fun x => x.src ≠ some a) = (κ.liftIn K s R Rv).g.L :=
    List.filter_eq_self.mpr fun x hx => by simpa using hsrc x hx
  have hprim := Prim.freeObject hpre ho hfo
  simp only [hst0, Nat.sub_zero, hflt] at hprim hG
  have hV' := hfo
  obtain ⟨-, -, -, -, rfl, -⟩ := hV'
  have heq : (fun q => κ.g.held q - κ.mine q + (s.held q - (if q = a then 1 else 0) +
      o.2.refs.count q)) = fun q => (κ.g.held q - κ.mine q + s.held q) + o.2.refs.count q -
      single a q := funext fun q => by
    simp only [single]
    by_cases e : q = a
    · rw [e]; simp only [ite_true]; omega
    · simp only [e, ite_false]; omega
  refine OwnPrimStep.ownStep ⟨⟨hprim, heq, rfl, ?_, rfl, rfl, rfl, rfl, rfl⟩,
    fun x ox hq (hx : s.view.heap x = some ox) _ => ?_, single_le_of_one_le ha, ?_,
    fun h0 => absurd (h0 a) (by simp), rfl, rfl, hidle⟩
  · show GlobalInv _ (fun q => κ.g.held q - κ.mine q + (s.held q - (if q = a then 1 else 0) +
      o.2.refs.count q)) _ _
    rw [heq]; exact hG
  · have hxa : x ≠ a := fun e => hQa (e ▸ hq)
    simp [RunState.liftIn, AllocView.freeObj, LeanHeap.erase, hxa]
  · funext q
    simp only [RunState.liftIn, single]
    by_cases e : q = a
    · rw [e]; simp only [ite_true]; omega
    · simp only [e, ite_false]; omega

/-- **A free as `Prim.freeObject`**: no ledger entry is from the object
(`Discipline.noSrc_of_mine`), so its references come out whole and the
ledger is kept. -/
theorem CallStep.liftFreeOp {a : Nat} {o : Obj} {V' : AllocView} {rd' : ByteReader}
    (hidle : κ.g.CallIdle)
    (hh : 0 < s.held a) (ho : s.view.heap a = some o) (h1 : o.1.rc = 1) (hk : FreeObjectKind o.2)
    (hfo : FreeObject a s.view s.bytes (.ok (V', rd'))) (hd : Discipline Q hf (κ.liftIn K s R Rv))
    (hl : (κ.liftIn K s R Rv).Laid A hf) (hQa : ¬ Q a) (hso : StaleOnly (κ.liftIn K s R Rv).g.L a)
    (hab : AllocBacked s.view a o) :
    OwnStepM A Ψ Q Qm hf (single a) (fun q => o.2.refs.count q) (κ.liftIn K s R Rv)
      (κ.liftIn K ⟨V', rd', fun q => s.held q - (if q = a then 1 else 0) + o.2.refs.count q, s.raw,
        s.resv⟩ R Rv) :=
  CallStep.liftFreeOpP hidle hh ho h1 hk hfo hd hl hQa hso hab

/-- **A write in place as `OwnStepM.update`**, the whole object rewritten
(`UpdateAct.rewrite`): exclusive, for its only entries are `stale` ones
(`GlobalInv.exclusive`), so private to the call.
At a general run index `P`; `CallStep.liftWriteOp` is its instance at `P = ⊥`. -/
theorem CallStep.liftWriteOpP {Pw : Nat → Prop} {a : Nat} {o o' : Obj} {rd' : ByteReader} (hidle : κ.g.CallIdle)
    (hh : 0 < s.held a)
    (ho : s.view.heap a = some o) (h1 : o.1.rc = 1) (h1' : o'.1.rc = 1) (he : o'.extent = o.extent)
    (hip : InPlace o o') (hna : a ∉ o'.2.refs)
    (hle : ∀ q, o'.2.refs.count q ≤ s.held q + o.2.refs.count q)
    (hw : WritesOnly s.bytes rd' a o.extent) (hobj : ObjAt A rd' a o') (hz : ZeroPadded rd' a o')
    (hd : DisciplineP Q Pw hf (κ.liftIn K s R Rv)) (hQa : ¬ Q a) (hso : StaleOnly (κ.liftIn K s R Rv).g.L a)
    (hutf : ∀ cap len data cap' len' data', o.2 = .string cap len data →
      o'.2 = .string cap' len' data' → Utf8Length data len → Utf8Length data' len') :
    OwnStepM A Ψ Q Qm hf (fun q => o'.2.refs.count q - o.2.refs.count q)
      (fun q => o.2.refs.count q - o'.2.refs.count q) (κ.liftIn K s R Rv)
      (κ.liftIn K ⟨{ s.view with heap := s.view.heap.set a o' }, rd',
        fun q => s.held q + o.2.refs.count q - o'.2.refs.count q, s.raw, s.resv⟩ R Rv) := by
  have ha : 1 ≤ (κ.liftIn K s R Rv).mine a := hh
  have hex := hd.inv.exclusive (own := (κ.liftIn K s R Rv).mine) (fun q => by have := hd.held_ge q; omega)
    ha hso ho h1
  have hca : o'.2.refs.count a = 0 := List.count_eq_zero.mpr hna
  have haD : a ∉ (κ.liftIn K s R Rv).g.D :=
    (hd.inv.1.held_live (a := a) (by have := hd.held_ge a; omega)).1
  refine .update ⟨ho, .rewrite hip (by rw [h1', h1]) he hobj.2.1 hutf, hip.guard h1, hQa, haD,
      fun z => List.count_eq_zero.mpr fun hm => hd.noSrc_of_mine ha _ hm rfl,
      fun q => by have := hle q; simp only [RunState.liftIn]; omega,
      by have := hd.held_ge a; simp only [RunState.liftIn] at this ⊢; omega, rfl,
      funext fun q => by have := hle q; simp only [RunState.liftIn]; omega, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, hw, fun _ => hobj, fun _ => hz⟩
    (.inl (by simp only [hca]; omega)) ⟨hex.not_accessible, hex.not_delAccess hd.inv.1⟩
    (fun q => by have := hle q; simp only [RunState.liftIn]; omega)
    (funext fun q => by have := hle q; simp only [RunState.liftIn]; omega) rfl rfl hidle ?_
  -- the object is exclusive: the frame holds no reference to it (the call's is its one), so
  -- no level the update checks does, and no edge leads into it, not even a window's saved
  -- word (a window saves a shared word), so no level's stable path runs through it
  intro P R' _ hR' b ob _ _ _ hr
  have hf0 : hf a = 0 := by
    have := hd.held_ge a; have := hex.2.2.1; simp only [RunState.liftIn] at *; omega
  refine StableReach.of_exclusive (R := R') (y := a) (g := (κ.liftIn K s R Rv).g) (by omega) (fun z oz hz => ?_)
    (fun z hz => ?_) ?_ hr
  · obtain ⟨o₀, ho₀, -, hc⟩ := GState.logHeap_count_le hz
    have hs1 := ObjBody.stable_count_le oz.2 a
    have h2 := hc a
    have h3 := hex.2.2.2.2.2 z o₀ ho₀
    have h4 : (if (κ.liftIn K s R Rv).g.getWin z = some a ∧ ¬ IsScalar a then 1 else 0) = 0 := by
      split
      · rename_i hw
        obtain ⟨o₁, ho₁, hsh⟩ := hd.pendWF.winWord_shared hw.1 hw.2
        have : (κ.liftIn K s R Rv).g.V.heap a = some o := ho
        rw [this] at ho₁; cases ho₁
        rw [h1] at hsh; exact absurd hsh (by decide)
      · rfl
    rw [h4] at h2; omega
  · unfold GState.logHeap GState.getWin
    simp [RunState.liftIn, LeanHeap.set, hz]
  · rfl

/-- **A write in place as `OwnStepM.update`**, the whole object rewritten
(`UpdateAct.rewrite`): exclusive, for its only entries are `stale` ones
(`GlobalInv.exclusive`), so private to the call. -/
theorem CallStep.liftWriteOp {a : Nat} {o o' : Obj} {rd' : ByteReader} (hidle : κ.g.CallIdle)
    (hh : 0 < s.held a)
    (ho : s.view.heap a = some o) (h1 : o.1.rc = 1) (h1' : o'.1.rc = 1) (he : o'.extent = o.extent)
    (hip : InPlace o o') (hna : a ∉ o'.2.refs)
    (hle : ∀ q, o'.2.refs.count q ≤ s.held q + o.2.refs.count q)
    (hw : WritesOnly s.bytes rd' a o.extent) (hobj : ObjAt A rd' a o') (hz : ZeroPadded rd' a o')
    (hd : Discipline Q hf (κ.liftIn K s R Rv)) (hQa : ¬ Q a) (hso : StaleOnly (κ.liftIn K s R Rv).g.L a)
    (hutf : ∀ cap len data cap' len' data', o.2 = .string cap len data →
      o'.2 = .string cap' len' data' → Utf8Length data len → Utf8Length data' len') :
    OwnStepM A Ψ Q Qm hf (fun q => o'.2.refs.count q - o.2.refs.count q)
      (fun q => o.2.refs.count q - o'.2.refs.count q) (κ.liftIn K s R Rv)
      (κ.liftIn K ⟨{ s.view with heap := s.view.heap.set a o' }, rd',
        fun q => s.held q + o.2.refs.count q - o'.2.refs.count q, s.raw, s.resv⟩ R Rv) :=
  CallStep.liftWriteOpP hidle hh ho h1 h1' he hip hna hle hw hobj hz hd hQa hso hutf

end Refs2

/-! ## One operation, and a run -/

section Run

variable {Q : Nat → Prop} {hf : Nat → Nat} {κ : RunState} {E : RuntimeEnv A} {G : Nat → Prop}

/-- **Each operation of a call is a run of the call's own steps** from
the state where it runs, lifted with the global token lists `R` and
`Rv` (the call's raw and reserved blocks among them, its tokens
duplicate-free), to the next state lifted with those lists as the
operation leaves them (`tokNext`), in a laid-out state of the discipline
with well-formed tokens, `κ`'s own marking idle (so every lifted
state's), under its domain (`LiftStepOK`), the ledger gaining the skips
the operation records (`CallStepSkips`).
At a general run index `P`; `CallStep.liftOwnInIdle` is its instance at `P = ⊥`. -/
theorem CallStep.liftOwnInIdleP {Pw : Nat → Prop} {K : List InFlight} {s t : CallState} {R Rv : List (Nat × Nat)}
    (hidle : κ.g.CallIdle) (hR : ∀ b ∈ s.raw, b ∈ R) (hRv : ∀ b ∈ s.resv, b ∈ Rv)
    (hrv : (s.raw ++ s.resv).Nodup) (h : CallStep E G s t)
    (hd : DisciplineP Q Pw hf (κ.liftIn K s R Rv)) (hl : (κ.liftIn K s R Rv).Laid A hf)
    (ht : (κ.liftIn K s R Rv).g.TokensOK) (hdom : LiftStepOK Q hf G (κ.liftIn K s R Rv) s t) :
    ∃ K₂, CallStepSkips s t K₂ ∧ ∃ c p, ∀ {Qm : Nat → Prop} {env : (Nat → Nat) → (Nat → Nat) → RunState → RunState → Prop},
      GRun (fun c p s s' => OwnStepM A Ψ Q Qm hf c p s s' ∧ s.g.CallIdle ∧ s'.g.CallIdle) env c p
        (κ.liftIn K s R Rv)
        (κ.liftIn (K ++ K₂) t (tokNext s.raw t.raw R) (tokNext s.resv t.resv Rv)) := by
  obtain ⟨hdR, hdD, hdW, hdF⟩ := hdom
  have hnd : (R ++ Rv).Nodup := ht.1
  have hRn : R.Nodup := (List.nodup_append.mp hnd).1
  have hRvn : Rv.Nodup := (List.nodup_append.mp hnd).2.1
  have hrn : s.raw.Nodup := (List.nodup_append.mp hrv).1
  have hvn : s.resv.Nodup := (List.nodup_append.mp hrv).2.1
  cases h with
  | retain hr hn hi =>
    obtain ⟨hroots, hQ⟩ := hdR _ _ hr hi rfl
    obtain ⟨o, ho, hst⟩ := CallStep.liftRetainOpP hidle hr hn hi hd hl hroots hQ
    dsimp only; rw [tokNext_same, tokNext_same]
    exact ⟨_, .inl ⟨_, _, o, ho, hi, fun _ => rfl, rfl⟩, _, _, GRun.oneIdle hst hidle hidle⟩
  | drop hh hT hdec =>
    obtain ⟨hfr, hQd⟩ := hdD _ hh hdec rfl
    obtain ⟨L₂, hS, hrun⟩ := CallStep.liftDropOpIdleP hidle hh hT hdec hd hl hfr hQd
    dsimp only; rw [tokNext_same, tokNext_same]
    exact ⟨L₂, .inr (.inl ⟨_, hh, hdec, fun _ => rfl, hS⟩), _, _, hrun⟩
  | alloc hp _ hmx hA =>
    have hfr := lift_fresh ht hA.1 hA.2.2.2.1
    have hx : (_, _) ∉ s.raw := fun hm => hfr (List.mem_append_left _ (hR _ hm))
    refine ⟨[], .inr (.inr (.inl ⟨rfl, by rw [hA.2.2.2.2.1], rfl⟩)), fun _ => 0, fun _ => 0, ?_⟩
    dsimp only; rw [List.append_nil, tokNext_cons hx, tokNext_same]
    exact GRun.oneIdle (CallStep.liftAllocOp hidle hR hRv hp hmx hA ht) hidle hidle
  | init hb h1 h2 hw =>
    refine ⟨[], .inr (.inr (.inl ⟨rfl, rfl, rfl⟩)), fun _ => 0, fun _ => 0, ?_⟩
    dsimp only; rw [List.append_nil, tokNext_same, tokNext_same]
    exact GRun.oneIdle (CallStep.liftInitOp hidle hR hRv hb h1 h2 hw hl ht) hidle hidle
  | @publish p o hr ho h1 hah hz _ hle =>
    obtain ⟨hr0, hst⟩ := CallStep.liftPublishOp hidle hR hRv hrv hr ho h1 hah hz hle hl ht
    refine ⟨[], .inr (.inr (.inr (.inl ⟨rfl, p, o, hr0, rfl, fun _ => rfl⟩))),
      fun q => o.2.refs.count q, single p, ?_⟩
    dsimp only; rw [List.append_nil, tokNext_erase hrn hRn hr, tokNext_same]; exact GRun.oneIdle hst hidle hidle
  | @write a o o' rd' hh ho h1 h1' he hip _ _ hna hle hw hobj hz hutf =>
    by_cases hc : o' ≠ o ∨ rd' ≠ s.bytes
    · obtain ⟨hQa, hso⟩ := hdW a o o' hh ho h1 rfl rfl hc
      refine ⟨[], .inr (.inr (.inr (.inr (.inl ⟨rfl, a, o, o', ho, h1, rfl, fun _ => rfl⟩)))),
        fun q => o'.2.refs.count q - o.2.refs.count q, fun q => o.2.refs.count q - o'.2.refs.count q, ?_⟩
      dsimp only; rw [List.append_nil, tokNext_same, tokNext_same]
      exact GRun.oneIdle (CallStep.liftWriteOpP hidle hh ho h1 h1' he hip hna hle hw hobj hz hd hQa hso hutf) hidle hidle
    · simp only [ne_eq, not_or, Classical.not_not] at hc
      obtain ⟨rfl, rfl⟩ := hc
      have hset : s.view.heap.set a o' = s.view.heap := funext fun c => by
        rw [LeanHeap.set_apply]; split
        · rename_i e; subst e; exact ho.symm
        · rfl
      refine ⟨[], .inr (.inr (.inl ⟨rfl, hset, funext fun q => by simp⟩)), fun _ => 0, fun _ => 0,
        (GRun.done (κ.liftIn K s R Rv)).lift_end (by simp only [RunState.liftIn, hset]) rfl (fun q => by
          simp only [RunState.liftIn]; omega) (by simp [RunState.liftIn]) rfl rfl
          (tokNext_same _ _).symm (tokNext_same _ _).symm rfl rfl
          (fun q => by simp [RunState.liftIn]) (fun _ => Iff.rfl) rfl rfl⟩
  | @free a o _ _ hh ho h1 hk hfo =>
    obtain ⟨hQa, hso, hab⟩ := hdF _ _ hh ho h1 hfo rfl
    have hV := hfo
    obtain ⟨-, -, -, -, hV', -⟩ := hV
    refine ⟨[], .inr (.inr (.inr (.inr (.inr ⟨rfl, a, o, ho, h1, by rw [hV']; rfl,
      fun _ => rfl⟩)))), single a, fun q => o.2.refs.count q, ?_⟩
    dsimp only; rw [List.append_nil, tokNext_same, tokNext_same]
    exact GRun.oneIdle (CallStep.liftFreeOpP hidle hh ho h1 hk hfo hd hl hQa hso hab) hidle hidle
  | @freeRaw p n _ hb hw =>
    have hnv : (p, n) ∉ Rv := fun hm =>
      (List.nodup_append.mp hnd).2.2 _ (hR _ hb) _ hm rfl
    refine ⟨[], .inr (.inr (.inl ⟨rfl, rfl, rfl⟩)), fun _ => 0, fun _ => 0, ?_⟩
    dsimp only; rw [List.append_nil, tokNext_erase hrn hRn hb, tokNext_same]
    intro Qm _
    have hst := CallStep.liftFreeRawOp (Ψ := Ψ) (Q := Q) (Qm := Qm) hidle hR hRv hrv hb hw hl ht
    rw [List.erase_of_not_mem hnv] at hst
    exact GRun.oneIdle hst hidle hidle
  | @freeReserved p n _ hb hw =>
    have hnr : (p, n) ∉ R := fun hm =>
      (List.nodup_append.mp hnd).2.2 _ hm _ (hRv _ hb) rfl
    refine ⟨[], .inr (.inr (.inl ⟨rfl, rfl, rfl⟩)), fun _ => 0, fun _ => 0, ?_⟩
    dsimp only; rw [List.append_nil, tokNext_same, tokNext_erase hvn hRvn hb]
    intro Qm _
    have hst := CallStep.liftFreeReservedOp (Ψ := Ψ) (Q := Q) (Qm := Qm) hidle hR hRv hrv hb hw hl ht
    rw [List.erase_of_not_mem hnr] at hst
    exact GRun.oneIdle hst hidle hidle
  | reserve hRes =>
    have hfr := lift_fresh ht hRes.1 hRes.2.2.2.1
    have hx : (_, _) ∉ s.resv := fun hm => hfr (List.mem_append_right _ (hRv _ hm))
    refine ⟨[], .inr (.inr (.inl ⟨rfl, by rw [hRes.2.2.2.2.1], rfl⟩)), fun _ => 0, fun _ => 0, ?_⟩
    dsimp only; rw [List.append_nil, tokNext_same, tokNext_cons hx]
    exact GRun.oneIdle (CallStep.liftReserveOp hidle hR hRv hRes ht) hidle hidle

/-- **Each operation of a call is a run of the call's own steps** from
the state where it runs, lifted with the global token lists `R` and
`Rv` (the call's raw and reserved blocks among them, its tokens
duplicate-free), to the next state lifted with those lists as the
operation leaves them (`tokNext`), in a laid-out state of the discipline
with well-formed tokens, `κ`'s own marking idle (so every lifted
state's), under its domain (`LiftStepOK`), the ledger gaining the skips
the operation records (`CallStepSkips`). -/
theorem CallStep.liftOwnInIdle {K : List InFlight} {s t : CallState} {R Rv : List (Nat × Nat)}
    (hidle : κ.g.CallIdle) (hR : ∀ b ∈ s.raw, b ∈ R) (hRv : ∀ b ∈ s.resv, b ∈ Rv)
    (hrv : (s.raw ++ s.resv).Nodup) (h : CallStep E G s t)
    (hd : Discipline Q hf (κ.liftIn K s R Rv)) (hl : (κ.liftIn K s R Rv).Laid A hf)
    (ht : (κ.liftIn K s R Rv).g.TokensOK) (hdom : LiftStepOK Q hf G (κ.liftIn K s R Rv) s t) :
    ∃ K₂, CallStepSkips s t K₂ ∧ ∃ c p, ∀ {Qm : Nat → Prop} {env : (Nat → Nat) → (Nat → Nat) → RunState → RunState → Prop},
      GRun (fun c p s s' => OwnStepM A Ψ Q Qm hf c p s s' ∧ s.g.CallIdle ∧ s'.g.CallIdle) env c p
        (κ.liftIn K s R Rv)
        (κ.liftIn (K ++ K₂) t (tokNext s.raw t.raw R) (tokNext s.resv t.resv Rv)) :=
  CallStep.liftOwnInIdleP hidle hR hRv hrv h hd hl ht hdom

/-- `CallStep.liftOwnInIdle` without the idle states.
At a general run index `P`; `CallStep.liftOwnIn` is its instance at `P = ⊥`. -/
theorem CallStep.liftOwnInP {Pw : Nat → Prop} {K : List InFlight} {s t : CallState} {R Rv : List (Nat × Nat)}
    (hidle : κ.g.CallIdle) (hR : ∀ b ∈ s.raw, b ∈ R) (hRv : ∀ b ∈ s.resv, b ∈ Rv)
    (hrv : (s.raw ++ s.resv).Nodup) (h : CallStep E G s t)
    (hd : DisciplineP Q Pw hf (κ.liftIn K s R Rv)) (hl : (κ.liftIn K s R Rv).Laid A hf)
    (ht : (κ.liftIn K s R Rv).g.TokensOK) (hdom : LiftStepOK Q hf G (κ.liftIn K s R Rv) s t) :
    ∃ K₂, CallStepSkips s t K₂ ∧ ∃ c p, ∀ {Qm : Nat → Prop} {env : (Nat → Nat) → (Nat → Nat) → RunState → RunState → Prop},
      GRun (OwnStepM A Ψ Q Qm hf) env c p (κ.liftIn K s R Rv)
        (κ.liftIn (K ++ K₂) t (tokNext s.raw t.raw R) (tokNext s.resv t.resv Rv)) :=
  let ⟨K₂, hS, c, p, h⟩ := CallStep.liftOwnInIdleP (Ψ := Ψ) hidle hR hRv hrv h hd hl ht hdom
  ⟨K₂, hS, c, p, fun {Qm env} => (h (Qm := Qm) (env := env)).ofIdle⟩

/-- `CallStep.liftOwnInIdle` without the idle states. -/
theorem CallStep.liftOwnIn {K : List InFlight} {s t : CallState} {R Rv : List (Nat × Nat)}
    (hidle : κ.g.CallIdle) (hR : ∀ b ∈ s.raw, b ∈ R) (hRv : ∀ b ∈ s.resv, b ∈ Rv)
    (hrv : (s.raw ++ s.resv).Nodup) (h : CallStep E G s t)
    (hd : Discipline Q hf (κ.liftIn K s R Rv)) (hl : (κ.liftIn K s R Rv).Laid A hf)
    (ht : (κ.liftIn K s R Rv).g.TokensOK) (hdom : LiftStepOK Q hf G (κ.liftIn K s R Rv) s t) :
    ∃ K₂, CallStepSkips s t K₂ ∧ ∃ c p, ∀ {Qm : Nat → Prop} {env : (Nat → Nat) → (Nat → Nat) → RunState → RunState → Prop},
      GRun (OwnStepM A Ψ Q Qm hf) env c p (κ.liftIn K s R Rv)
        (κ.liftIn (K ++ K₂) t (tokNext s.raw t.raw R) (tokNext s.resv t.resv Rv)) :=
  CallStep.liftOwnInP hidle hR hRv hrv h hd hl ht hdom

/-- The global token lists after an operation of a call whose tokens are
in front of the others' (`X` and `Y`): the call's new ones in front of
the same others. -/
theorem CallStep.tokNext_app {K : List InFlight} {s t : CallState} {X Y : List (Nat × Nat)}
    (h : CallStep E G s t) (ht : (κ.liftIn K s (s.raw ++ X) (s.resv ++ Y)).g.TokensOK) :
    tokNext s.raw t.raw (s.raw ++ X) = t.raw ++ X ∧
      tokNext s.resv t.resv (s.resv ++ Y) = t.resv ++ Y := by
  have hnd : (s.raw ++ X ++ (s.resv ++ Y)).Nodup := ht.1
  have h1 : (s.raw ++ X).Nodup := (List.nodup_append.mp hnd).1
  have h2 : (s.resv ++ Y).Nodup := (List.nodup_append.mp hnd).2.1
  have hrn : s.raw.Nodup := (List.nodup_append.mp h1).1
  have hvn : s.resv.Nodup := (List.nodup_append.mp h2).1
  cases h with
  | alloc _ _ _ hA =>
    have hfr := lift_fresh ht hA.1 hA.2.2.2.1
    have hx : (_, _) ∉ s.raw := fun hm =>
      hfr (List.mem_append_left _ (List.mem_append_left _ hm))
    exact ⟨tokNext_cons hx, tokNext_same _ _⟩
  | reserve hRes =>
    have hfr := lift_fresh ht hRes.1 hRes.2.2.2.1
    have hx : (_, _) ∉ s.resv := fun hm =>
      hfr (List.mem_append_right _ (List.mem_append_left _ hm))
    exact ⟨tokNext_same _ _, tokNext_cons hx⟩
  | publish hr =>
    exact ⟨(tokNext_erase hrn h1 hr).trans (List.erase_append_left _ hr), tokNext_same _ _⟩
  | freeRaw hb =>
    exact ⟨(tokNext_erase hrn h1 hb).trans (List.erase_append_left _ hb), tokNext_same _ _⟩
  | freeReserved hb =>
    exact ⟨tokNext_same _ _, (tokNext_erase hvn h2 hb).trans (List.erase_append_left _ hb)⟩
  | retain | drop | init | write | free => exact ⟨tokNext_same _ _, tokNext_same _ _⟩

/-- **Each operation of a call is a run of the call's own steps** from
the lifted state where it runs to the lifted next state, in a laid-out
state of the discipline with well-formed tokens, `κ`'s own marking idle
(so every lifted state's), under its domain
(`LiftStepOK`), the ledger gaining the skips the operation records
(`CallStepSkips`). -/
theorem CallStep.liftOwn {K : List InFlight} {s t : CallState} (hidle : κ.g.CallIdle)
    (h : CallStep E G s t)
    (hd : Discipline Q hf (κ.lift K s)) (hl : (κ.lift K s).Laid A hf)
    (ht : (κ.lift K s).g.TokensOK) (hdom : LiftStepOK Q hf G (κ.lift K s) s t) :
    ∃ K₂, CallStepSkips s t K₂ ∧ ∃ c p, ∀ {Qm : Nat → Prop} {env : (Nat → Nat) → (Nat → Nat) → RunState → RunState → Prop},
      GRun (OwnStepM A Ψ Q Qm hf) env c p (κ.lift K s) (κ.lift (K ++ K₂) t) := by
  have hnd : (s.raw ++ κ.g.raw ++ (s.resv ++ κ.g.resv)).Nodup := ht.1
  have hrv : (s.raw ++ s.resv).Nodup :=
    (List.Sublist.append (List.sublist_append_left _ _) (List.sublist_append_left _ _)).nodup hnd
  obtain ⟨K₂, hS, c, p, hrun⟩ := CallStep.liftOwnIn hidle (fun _ hb => List.mem_append_left _ hb)
    (fun _ hb => List.mem_append_left _ hb) hrv h hd hl ht hdom
  obtain ⟨e1, e2⟩ := CallStep.tokNext_app h ht
  refine ⟨K₂, hS, c, p, fun {Qm env} => ?_⟩
  have := hrun (Qm := Qm) (env := env)
  rw [e1, e2] at this
  exact this

end Run

/-! ## A run, from the call's entry -/

section Entry

variable {Q : Nat → Prop} {hf : Nat → Nat} {κ : RunState} {E : RuntimeEnv A} {G : Nat → Prop}

/-- **No operation of a call removes a persistent object or changes its
count**: a retain of one leaves its count (`incRefN_zero`), a drop of
one does nothing (`DecRef.keep_untracked`), a write or a free is of an
object at count 1, and a publication at an address with no object. -/
theorem CallStep.keep_persistent {ext : Nat → Nat} {L K : List InFlight} {D : List Nat}
    {s t : CallState} (h : CallStep E G s t) (hC : CallGlobal ext L D s K) {c : Nat} {o : Obj}
    (hc : s.view.heap c = some o) (h0 : o.1.rc = 0) :
    ∃ o', t.view.heap c = some o' ∧ o'.1.rc = 0 := by
  cases h with
  | @retain a n _ _ _ _ hi =>
    obtain ⟨oa, ha, rfl, -⟩ := hi
    by_cases e : c = a
    · subst e; rw [ha] at hc; cases hc
      refine ⟨({ o.1 with rc := incRefN o.1.rc n }, o.2), by simp [LeanHeap.setRc, ha], ?_⟩
      show incRefN o.1.rc n = 0
      rw [h0]; exact incRefN_zero n
    · exact ⟨o, by simp only [LeanHeap.setRc, e, ite_false]; exact hc, h0⟩
  | drop _ _ hd => exact ⟨o, hd.keep_untracked hc (logical_none_iff.mpr (.inl h0)), h0⟩
  | alloc _ _ _ ha =>
    obtain ⟨-, -, -, -, rfl, -⟩ := ha
    exact ⟨o, hc, h0⟩
  | init => exact ⟨o, hc, h0⟩
  | @publish p o₁ hraw =>
    have hcp : c ≠ p := fun e => by rw [e, hC.raw_free _ hraw] at hc; cases hc
    exact ⟨o, by simp [AllocView.publish, hcp, hc], h0⟩
  | @write a oa _ _ _ ha h1 =>
    have hca : c ≠ a := fun e => by subst e; rw [ha] at hc; cases hc; omega
    exact ⟨o, by simp [LeanHeap.set, hca, hc], h0⟩
  | @free a oa _ _ _ ha h1 _ hfo =>
    obtain ⟨_, _, -, -, rfl, -⟩ := hfo
    have hca : c ≠ a := fun e => by subst e; rw [ha] at hc; cases hc; omega
    exact ⟨o, by simp [AllocView.freeObj, LeanHeap.erase, hca, hc], h0⟩
  | freeRaw => exact ⟨o, hc, h0⟩
  | reserve hr =>
    obtain ⟨-, -, -, -, rfl, -⟩ := hr
    exact ⟨o, hc, h0⟩
  | freeReserved => exact ⟨o, hc, h0⟩

/-- **The skips an operation records are at untracked counts after it**
(`UntrackedSkips`): a retain's, at the count its `lean_inc_ref_n` froze
(`incRefN_le_stickyDrop`), a drop's (`DecRef.skips_untracked`). -/
theorem CallStepSkips.untracked {s t : CallState} {K : List InFlight}
    (hr : ∀ c o, s.view.heap c = some o → RcRange o.1.rc) (h : CallStepSkips s t K) :
    UntrackedSkips t.view.heap K := by
  rcases h with ⟨a, n, o, ho, hi, -, rfl⟩ | ⟨a, -, hd, -, hS⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
  · obtain ⟨o₁, ho₁, hV, -⟩ := hi
    rw [ho] at ho₁; cases ho₁
    have hra := hr a o ho
    intro x hx
    obtain ⟨hpos, rfl⟩ := List.mem_replicate.mp hx
    refine ⟨⟨a, .inl rfl⟩, ({ o.1 with rc := LeanObjectModel.incRefN o.1.rc n }, o.2),
      by rw [hV]; show (s.view.heap.setRc a _) a = _; simp [LeanHeap.setRc, ho],
      logical_none_iff.mpr (.inr (incRefN_le_stickyDrop hra (by omega))), ?_⟩
    show (rawCount (LeanObjectModel.incRefN o.1.rc n)).isSome
    unfold incSkipped at hpos
    split at hpos
    · next h2 => simp [h2]
    · omega
  · exact DecRef.skips_untracked hd hS
  all_goals exact UntrackedSkips.nil _

/-- **What a call's entry asks for its legal run to be a run of its own
steps** (trusted, docs/TRUST.md), from the callee state `κ` (frame
`hf`, protected objects `Q`) at which it is entered with the arguments
`xs` and the declared globals `G`, beyond the discipline, the layout and
the tokens: each operation's domain where it runs (`LiftStepOK`) follows
(`LiftStepOK.of_entry`), so no per-step premise remains. Each clause is one
of the domain's that the entry alone does not give
(`tests/LeanObjectModelTests/CallLift.lean` has each fail at a
fixture's entry and, but `ranges`, a legal operation there, from a
state of the discipline (but `reads`', outside it, `κP_not_disc`), laid
out, with well-formed tokens, outside the domain clause it gives):
- `reads`, the ledger premise (`CallReads`) with the threads' references
  outside the call (`κ.g.held - κ.mine`) as its base: no entry discounts
  an edge of an object the call reads, the attributed increments are
  backed by their edges, and every entry about one at a tracked count is
  a `stale` edge or about a kept object (`Kept`), so no drop of the call
  exhausts an object another thread's pending increment is on (`κP`),
  and a write's or a free's object has only `stale` entries; the
  discipline gives it, given the globals' roots (`Discipline.callReads`);
- `storage`, the storage of what the call reads (`DropStorage`, as
  `CallState.ReadsLaid` has it; its layout part the discipline and the
  layout give, what the call reads being `Visible` and not being
  deleted): every object the call reads at a tracked count
  allocator-backed and packable, so what a drop or a free reaches is
  storage the allocator handed out (`κB`, `κA`) at an address the
  deletion worklist can link (`κV`);
- `roots`, the declared globals rooted for the call: each held by the
  caller or persistent and not being deleted, so what the call reads it
  reaches (`CallState.Reads.callAccessible_of_discipline`; a global only
  another thread holds is not, `κR`);
- `protect`, no object of `Q` the call reads but a persistent one: so no
  operation changes a single-threaded one (`κQ`), nor loses an owning
  path to a multi-threaded one (`κK`);
- `ranges`, every count in `m_rc`'s range, as an encoded object's is
  (`CallGlobal.objs`; the objects the call does not read need not be
  encoded, so one may be past it, `κO`).
Every later state of the run keeps them: what it reads, its entry read
or is fresh (`StepBack`, `CallStep.callGlobal`), no operation changes a
persistent object (`CallStep.keep_persistent`), and an object of `Q` is
present (`Discipline.present`), so not fresh.

The conditions are sufficient, not exact: they ask of everything the
call can read what only the objects its run touches need. Legal runs
whose every step meets `LiftStepOK` fail them, for example a callee
returning an object of `Q` it never changes beside a drop of another
argument (`protect`), and the
drop freeing a leaf
root at `2 ^ 48` on `aarch64_va52`, which the deletion helper receives
directly and never enqueues (`storage`). Such runs still lift step by
step (`CallStep.liftOwn`, each step's `LiftStepOK` asked where it runs),
but not through `LegalRun.liftOwn_entry`, and `CodeLiftsAt`, which asks
`LiftEntry`, does not admit them (`ILiftsAt`, which asks each step's
`LiftStepOK` where it runs, does). An entry at which another thread has
a get window open is admitted (NOWIN): no clause of `LiftStepOK` reads
retention since KEEPS (GETWIN-1 had asked no window open, as the
write's clause then read retention with the window's word in its ref,
`GState.logHeap`, which `protect`, about what the call reads in the
heap, does not cover). -/
structure LiftEntry (A : AddrProfile) (Q : Nat → Prop) (hf : Nat → Nat) (G : Nat → Prop)
    (κ : RunState) (xs : List Nat) : Prop where
  reads : CallReads G (fun q => κ.g.held q - κ.mine q) κ.g.L κ.g.D
    (CallState.entry xs κ.g.V κ.g.rd)
  storage : DropStorage κ.g.V (fun q => 0 < argRefs xs q ∨ G q)
  roots : ∀ g, G g → 0 < hf g ∨ (∃ o, κ.g.V.heap g = some o ∧ o.1.rc = 0) ∧ g ∉ κ.g.D
  protect : ∀ c, (CallState.entry xs κ.g.V κ.g.rd).Reads G c → Q c → ∀ o,
    κ.g.V.heap c = some o → o.1.rc = 0
  ranges : ∀ c o, κ.g.V.heap c = some o → RcRange o.1.rc

/-- Every object of a chain of owning edges is allocated: each is the
source of an owning edge, to the next or, the last, to its target. -/
theorem GState.ChainTo.present {g : GState} {chain : List Nat} {a : Nat} (h : g.ChainTo chain a) :
    ∀ y ∈ chain, ∃ o, g.V.heap y = some o := by
  obtain ⟨-, -, hch, src, hlast, hsrc⟩ := h
  intro y hy
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
  by_cases hk1 : k + 1 < chain.length
  · obtain ⟨o, ho, -⟩ := hch k chain[k] chain[k + 1] (List.getElem?_eq_getElem hk)
      (List.getElem?_eq_getElem hk1)
    exact ⟨o, ho⟩
  · have e : k = chain.length - 1 := by omega
    have : chain.getLast? = some chain[k] := by
      rw [List.getLast?_eq_getElem?, ← e, List.getElem?_eq_getElem hk]
    rw [hlast] at this; cases this
    obtain ⟨o, ho, -⟩ := hsrc
    exact ⟨o, ho⟩

/-- **A tracked object's balance** on a prefix `L` of the ledger, with
the threads' references outside the call as the base: with no skipped
acquisition and no undercounting reset of it on `L`, its lenders'
parked references and its credits are within it (`Discipline.committed`,
the suffix's acquisitions only adding slack).
At a general run index `P`; `Discipline.keptBalance_le` is its instance at `P = ⊥`. -/
theorem DisciplineP.keptBalance_le {Pw : Nat → Prop} {L K : List InFlight} (hd : DisciplineP Q Pw hf κ)
    (hL : κ.g.L = L ++ K) {y : Nat} (h1 : L.count (.skippedInc y) = 0) (h2 : resetDown L y = 0) :
    ((κ.g.pendHeld y + L.count (.decPending y) + L.count (.skippedDrop y) +
      L.count (.ghost y) + resetUp L y : Nat) : Int) ≤
      keptBalance (fun q => κ.g.held q - κ.mine q) L y := by
  have hc := hd.committed y
  rw [hL, List.count_append] at hc
  unfold keptBalance; rw [ledgerAt_eq_counts]; unfold acquiring
  rw [h1, h2]; simp only []; omega

/-- **A tracked object's balance** on a prefix `L` of the ledger, with
the threads' references outside the call as the base: with no skipped
acquisition and no undercounting reset of it on `L`, its lenders'
parked references and its credits are within it (`Discipline.committed`,
the suffix's acquisitions only adding slack). -/
theorem Discipline.keptBalance_le {L K : List InFlight} (hd : Discipline Q hf κ)
    (hL : κ.g.L = L ++ K) {y : Nat} (h1 : L.count (.skippedInc y) = 0) (h2 : resetDown L y = 0) :
    ((κ.g.pendHeld y + L.count (.decPending y) + L.count (.skippedDrop y) +
      L.count (.ghost y) + resetUp L y : Nat) : Int) ≤
      keptBalance (fun q => κ.g.held q - κ.mine q) L y :=
  DisciplineP.keptBalance_le hd hL h1 h2

/-- **An owning edge from a kept object keeps its target** (`Kept.edge`),
allocated and off the deletion list, on a prefix `L` of the ledger:
when tracked, with no skipped acquisition and no undercounting reset of
it on `L` (`Discipline.keptBalance_le`).
At a general run index `P`; `Discipline.kept_edge` is its instance at `P = ⊥`. -/
theorem DisciplineP.kept_edge {Pw : Nat → Prop} {L K : List InFlight} (hd : DisciplineP Q Pw hf κ)
    (hL : κ.g.L = L ++ K) {y x : Nat} {ox : Obj}
    (hy : Kept (fun q => κ.g.held q - κ.mine q) L κ.g.D κ.g.V.heap y) (he : κ.g.OwnsEdge y x)
    (hxD : x ∉ κ.g.D) (hox : κ.g.V.heap x = some ox)
    (hneg : (rcKind ox.1.rc).logical.isSome → L.count (.skippedInc x) = 0 ∧ resetDown L x = 0) :
    Kept (fun q => κ.g.held q - κ.mine q) L κ.g.D κ.g.V.heap x := by
  obtain ⟨oy, hoy, hlt⟩ := he
  rw [hL, List.count_append, List.count_append] at hlt
  cases hl : (rcKind ox.1.rc).logical with
  | none => exact .untracked hox hl
  | some n =>
    have hn := hneg (by rw [hl]; rfl)
    have := hd.keptBalance_le hL hn.1 hn.2
    exact .edge hy hoy (by omega) hxD (by omega)

/-- **An owning edge from a kept object keeps its target** (`Kept.edge`),
allocated and off the deletion list, on a prefix `L` of the ledger:
when tracked, with no skipped acquisition and no undercounting reset of
it on `L` (`Discipline.keptBalance_le`). -/
theorem Discipline.kept_edge {L K : List InFlight} (hd : Discipline Q hf κ)
    (hL : κ.g.L = L ++ K) {y x : Nat} {ox : Obj}
    (hy : Kept (fun q => κ.g.held q - κ.mine q) L κ.g.D κ.g.V.heap y) (he : κ.g.OwnsEdge y x)
    (hxD : x ∉ κ.g.D) (hox : κ.g.V.heap x = some ox)
    (hneg : (rcKind ox.1.rc).logical.isSome → L.count (.skippedInc x) = 0 ∧ resetDown L x = 0) :
    Kept (fun q => κ.g.held q - κ.mine q) L κ.g.D κ.g.V.heap x :=
  DisciplineP.kept_edge hd hL hy he hxD hox hneg

/-- **No tracked object is undercounted on a part of the ledger**
(`Discipline.ledgerWF`): no skipped acquisition of it, and no reset
lowering its count.
At a general run index `P`; `Discipline.noUndercount_of_tracked` is its instance at `P = ⊥`. -/
theorem DisciplineP.noUndercount_of_tracked {Pw : Nat → Prop} {L K : List InFlight} (hd : DisciplineP Q Pw hf κ)
    (hL : κ.g.L = L ++ K) {y : Nat} {o : Obj} (ho : κ.g.V.heap y = some o)
    (ht : (rcKind o.1.rc).logical.isSome) :
    L.count (.skippedInc y) = 0 ∧ resetDown L y = 0 := by
  have hmem : ∀ x ∈ L, x ∈ κ.g.L := fun x hx => by rw [hL]; exact List.mem_append_left _ hx
  have hn : ¬ Undercounts κ.g.L y := fun hu => by
    rw [hd.ledgerWF.undercount y o ho hu] at ht; cases ht
  exact ⟨List.count_eq_zero.mpr fun hx => hn (.inl (hmem _ hx)),
    resetDown_eq_zero fun d hx => Classical.byContradiction fun h => hn (.inr ⟨d, by omega, hmem _ hx⟩)⟩

/-- **No tracked object is undercounted on a part of the ledger**
(`Discipline.ledgerWF`): no skipped acquisition of it, and no reset
lowering its count. -/
theorem Discipline.noUndercount_of_tracked {L K : List InFlight} (hd : Discipline Q hf κ)
    (hL : κ.g.L = L ++ K) {y : Nat} {o : Obj} (ho : κ.g.V.heap y = some o)
    (ht : (rcKind o.1.rc).logical.isSome) :
    L.count (.skippedInc y) = 0 ∧ resetDown L y = 0 :=
  DisciplineP.noUndercount_of_tracked hd hL ho ht

/-- No `reset` of weight 0 is on a part of the ledger (`Discipline.ledgerWF`).
At a general run index `P`; `Discipline.no_zero_reset` is its instance at `P = ⊥`. -/
theorem DisciplineP.no_zero_reset {Pw : Nat → Prop} {L K : List InFlight} (hd : DisciplineP Q Pw hf κ)
    (hL : κ.g.L = L ++ K) (c : Nat) : InFlight.reset c 0 ∉ L := fun hx =>
  hd.ledgerWF.resetNonzero c 0 (by rw [hL]; exact List.mem_append_left _ hx) rfl

/-- No `reset` of weight 0 is on a part of the ledger (`Discipline.ledgerWF`). -/
theorem Discipline.no_zero_reset {L K : List InFlight} (hd : Discipline Q hf κ)
    (hL : κ.g.L = L ++ K) (c : Nat) : InFlight.reset c 0 ∉ L :=
  DisciplineP.no_zero_reset hd hL c

/-- **The attributed increments' keeping, from the writers' lender
records** (what was the premise `hedge` of `Discipline.callReads_at`,
`callReads_lift` and `callReads`, dropped in D2e, those lemmas now
deriving it through `Discipline.hedge_kept`): at a call's state, as there, every attributed increment's
target the call reads at a tracked count is kept, given no skipped
acquisition or undercounting reset (on `L`) of a tracked object the call
reads or a writer's node (its copy's source). The target's writer's
lender (`PendingEdgesWF.edgeLender`, `EdgeWriter.WF.lend`) is its
destination or its copy's source, with an owning edge to the target,
off the deletion list and parked by the writer, so a funded root when
tracked (`Discipline.committed`); a destination has no negative
correction (`EdgeWriter.WF.noNeg`).
At a general run index `P`; `Discipline.hedge_of_writers_held` is its instance at `P = ⊥`. -/
theorem DisciplineP.hedge_of_writers_held {Pw : Nat → Prop} {L K : List InFlight} {s : CallState} (hd : DisciplineP Q Pw hf κ)
    (hL : κ.g.L = L ++ K) (hV : s.view = κ.g.V) (hheld : s.held = κ.mine)
    (hroots : ∀ g, G g → 0 < s.held g + hf g ∨ (∃ o, κ.g.V.heap g = some o ∧ o.1.rc = 0) ∧ g ∉ κ.g.D)
    (hneg : ∀ y o, κ.g.V.heap y = some o → (rcKind o.1.rc).logical.isSome →
      (s.Reads G y ∨ ∃ w ∈ κ.g.writers, y ∈ w.nodes) →
      L.count (.skippedInc y) = 0 ∧ resetDown L y = 0) :
    ∀ r c o, InFlight.edgeInc r c ∈ L → s.Reads G c → κ.g.V.heap c = some o →
      (rcKind o.1.rc).logical.isSome →
      Kept (fun q => κ.g.held q - κ.mine q) L κ.g.D κ.g.V.heap c := by
  intro r c o hx hc ho _
  have hle : ∀ q, κ.mine q ≤ κ.g.held q := fun q => by have := hd.held_ge q; omega
  have hcD : c ∉ κ.g.D := (CallState.Reads.callAccessible_of_disciplineP hd (by rw [hV])
      (fun q hq => hq.elim (fun h => .inl (by rw [hheld] at h; omega))
        fun h => (hroots q h).imp (fun h => by rw [hheld] at h; omega) id) hc).2
  have hmem : ∀ x ∈ L, x ∈ κ.g.L := fun x hx => by rw [hL]; exact List.mem_append_left _ hx
  obtain ⟨w, hw, y, hy, hown⟩ := hd.pendingEdge.edgeLender (r := r) (a := c) (by
    rw [hL, List.count_append]; have := List.count_pos_iff.mpr hx; omega)
  have hop := GState.writer_mem hw
  have hyn : y = w.dst ∨ y ∈ w.nodes :=
    hy.imp_right fun h => by simp [EdgeWriter.nodes, h]
  have hyD : y ∉ κ.g.D := by
    rcases hyn with rfl | hyn
    · exact (hd.pendingEdge.wf w hw).notD
    · exact (hd.pendWF.lender _ hop y hyn).1
  have hpk : 1 ≤ κ.g.pendHeld y := by
    rcases hyn with rfl | hyn
    · have h1 := PendingOp.parked_le_pendHeld hop w.dst
      have h2 := EdgeWriter.parked_dst w
      simp only [PendingOp.parked] at h1; omega
    · exact GState.pendHeld_writerNode hop hyn
  -- no negative correction of the lender: a destination's by `noNeg`, a node's by `hneg`
  have hny : ∀ oy, κ.g.V.heap y = some oy → (rcKind oy.1.rc).logical.isSome →
      L.count (.skippedInc y) = 0 ∧ resetDown L y = 0 := fun oy hoy ht => by
    rcases hyn with rfl | hyn
    · have hnn := (hd.pendingEdge.wf w hw).noNeg
      refine ⟨List.count_eq_zero.mpr fun hx => ?_, resetDown_eq_zero fun d hx => ?_⟩
      · rcases hnn _ (hmem _ hx) rfl with h | h
        · cases h
        · simp [InFlight.weight] at h
      · rcases hnn _ (hmem _ hx) rfl with h | h
        · cases h
        · exact h
    · exact hneg y oy hoy ht (.inr ⟨w, hw, hyn⟩)
  obtain ⟨oy, hoy, -⟩ := id hown
  have hky : Kept (fun q => κ.g.held q - κ.mine q) L κ.g.D κ.g.V.heap y := by
    cases hl : (rcKind oy.1.rc).logical with
    | none => exact .untracked hoy hl
    | some n =>
      have hn := hny oy hoy (by rw [hl]; rfl)
      have := hd.keptBalance_le hL hn.1 hn.2
      exact .root hyD (by omega)
  exact hd.kept_edge hL hky hown hcD ho fun ht => hneg c o ho ht (.inl hc)

/-- **The attributed increments' keeping, from the writers' lender
records** (what was the premise `hedge` of `Discipline.callReads_at`,
`callReads_lift` and `callReads`, dropped in D2e, those lemmas now
deriving it through `Discipline.hedge_kept`): at a call's state, as there, every attributed increment's
target the call reads at a tracked count is kept, given no skipped
acquisition or undercounting reset (on `L`) of a tracked object the call
reads or a writer's node (its copy's source). The target's writer's
lender (`PendingEdgesWF.edgeLender`, `EdgeWriter.WF.lend`) is its
destination or its copy's source, with an owning edge to the target,
off the deletion list and parked by the writer, so a funded root when
tracked (`Discipline.committed`); a destination has no negative
correction (`EdgeWriter.WF.noNeg`). -/
theorem Discipline.hedge_of_writers_held {L K : List InFlight} {s : CallState} (hd : Discipline Q hf κ)
    (hL : κ.g.L = L ++ K) (hV : s.view = κ.g.V) (hheld : s.held = κ.mine)
    (hroots : ∀ g, G g → 0 < s.held g + hf g ∨ (∃ o, κ.g.V.heap g = some o ∧ o.1.rc = 0) ∧ g ∉ κ.g.D)
    (hneg : ∀ y o, κ.g.V.heap y = some o → (rcKind o.1.rc).logical.isSome →
      (s.Reads G y ∨ ∃ w ∈ κ.g.writers, y ∈ w.nodes) →
      L.count (.skippedInc y) = 0 ∧ resetDown L y = 0) :
    ∀ r c o, InFlight.edgeInc r c ∈ L → s.Reads G c → κ.g.V.heap c = some o →
      (rcKind o.1.rc).logical.isSome →
      Kept (fun q => κ.g.held q - κ.mine q) L κ.g.D κ.g.V.heap c :=
  fun x0 x1 x2 x3 => DisciplineP.hedge_of_writers_held hd hL hV hheld hroots hneg x0 x1 x2 x3

/-- `Discipline.hedge_of_writers_held` with the globals rooted by the
caller's frame alone. -/
theorem Discipline.hedge_of_writers {L K : List InFlight} {s : CallState} (hd : Discipline Q hf κ)
    (hL : κ.g.L = L ++ K) (hV : s.view = κ.g.V) (hheld : s.held = κ.mine)
    (hroots : ∀ g, G g → 0 < hf g ∨ (∃ o, κ.g.V.heap g = some o ∧ o.1.rc = 0) ∧ g ∉ κ.g.D)
    (hneg : ∀ y o, κ.g.V.heap y = some o → (rcKind o.1.rc).logical.isSome →
      (s.Reads G y ∨ ∃ w ∈ κ.g.writers, y ∈ w.nodes) →
      L.count (.skippedInc y) = 0 ∧ resetDown L y = 0) :
    ∀ r c o, InFlight.edgeInc r c ∈ L → s.Reads G c → κ.g.V.heap c = some o →
      (rcKind o.1.rc).logical.isSome →
      Kept (fun q => κ.g.held q - κ.mine q) L κ.g.D κ.g.V.heap c :=
  hd.hedge_of_writers_held hL hV hheld (fun g hg => (hroots g hg).imp_left fun h => by omega) hneg

/-- **Every attributed increment's tracked target the call reads is kept**,
at a call's state of the discipline: `Discipline.hedge_of_writers`, no
tracked object being undercounted (`Discipline.noUndercount_of_tracked`).
At a general run index `P`; `Discipline.hedge_kept` is its instance at `P = ⊥`. -/
theorem DisciplineP.hedge_kept {Pw : Nat → Prop} {L K : List InFlight} {s : CallState} (hd : DisciplineP Q Pw hf κ)
    (hL : κ.g.L = L ++ K) (hV : s.view = κ.g.V) (hheld : s.held = κ.mine)
    (hroots : ∀ g, G g → 0 < s.held g + hf g ∨ (∃ o, κ.g.V.heap g = some o ∧ o.1.rc = 0) ∧ g ∉ κ.g.D) :
    ∀ r c o, InFlight.edgeInc r c ∈ L → s.Reads G c → κ.g.V.heap c = some o →
      (rcKind o.1.rc).logical.isSome →
      Kept (fun q => κ.g.held q - κ.mine q) L κ.g.D κ.g.V.heap c :=
  hd.hedge_of_writers_held hL hV hheld hroots fun _ _ ho ht _ => hd.noUndercount_of_tracked hL ho ht

/-- **Every attributed increment's tracked target the call reads is kept**,
at a call's state of the discipline: `Discipline.hedge_of_writers`, no
tracked object being undercounted (`Discipline.noUndercount_of_tracked`). -/
theorem Discipline.hedge_kept {L K : List InFlight} {s : CallState} (hd : Discipline Q hf κ)
    (hL : κ.g.L = L ++ K) (hV : s.view = κ.g.V) (hheld : s.held = κ.mine)
    (hroots : ∀ g, G g → 0 < s.held g + hf g ∨ (∃ o, κ.g.V.heap g = some o ∧ o.1.rc = 0) ∧ g ∉ κ.g.D) :
    ∀ r c o, InFlight.edgeInc r c ∈ L → s.Reads G c → κ.g.V.heap c = some o →
      (rcKind o.1.rc).logical.isSome →
      Kept (fun q => κ.g.held q - κ.mine q) L κ.g.D κ.g.V.heap c :=
  fun x0 x1 x2 x3 => DisciplineP.hedge_kept hd hL hV hheld hroots x0 x1 x2 x3

/-- **The ledger premise at a call's state, from the discipline**
(`CallReads`, `LiftEntry.reads`), at a state `κ` whose view is the
call's state's, whose call holds what that state holds, and whose
ledger is `L` followed by `K` (the entries the premise is about first,
then others, such as the skips a run records), with the threads'
references outside the call (`κ.g.held - κ.mine`) as the base: no entry discounts an edge
of what the call reads, which is visible (`Discipline.noStale`,
`Discipline.pendingEdge`); the attributed increments are backed by their
edges (`Discipline.pendingEdge`); and every entry without a source about
an object the call reads at a tracked count is about a kept one
(`Kept`): a credit (`decPending`, `skippedDrop`, `ghost`, a positive
`reset`) or a lender's parked reference raises the balance to one
(`Discipline.committed`), and a lender's chain of owning edges
(`Discipline.pendWF`) keeps the target from its parked or persistent
first object. The call's globals are rooted (`hroots`): held by the
call or its caller, or persistent and off the deletion list.

No tracked object is undercounted and no `reset` has weight 0
(`Discipline.ledgerWF`, at every object: `Discipline.noUndercount_of_tracked`,
`Discipline.no_zero_reset`), so the balances count no negative correction;
and every attributed increment's target the call reads at a tracked count is
kept, by the writer's lender records (`Discipline.hedge_kept`): the
writer's slot backs it, but its own entry cancels that edge in the count,
so the target may be held by the call's references alone, and the writer's
parked destination or copy's source keeps it.
At a general run index `P`; `Discipline.callReads_at` is its instance at `P = ⊥`. -/
theorem DisciplineP.callReads_at {Pw : Nat → Prop} {L K : List InFlight} {s : CallState} (hd : DisciplineP Q Pw hf κ)
    (hL : κ.g.L = L ++ K) (hV : s.view = κ.g.V) (hheld : s.held = κ.mine)
    (hroots : ∀ g, G g → 0 < s.held g + hf g ∨ (∃ o, κ.g.V.heap g = some o ∧ o.1.rc = 0) ∧ g ∉ κ.g.D) :
    CallReads G (fun q => κ.g.held q - κ.mine q) L κ.g.D s := by
  -- no tracked object is undercounted, no reset is of weight 0, and the attributed
  -- increments' targets are kept (`Discipline.ledgerWF`)
  have hneg : ∀ y o, κ.g.V.heap y = some o → (rcKind o.1.rc).logical.isSome →
      L.count (.skippedInc y) = 0 ∧ resetDown L y = 0 := fun _ _ ho ht =>
    hd.noUndercount_of_tracked hL ho ht
  have hedge := hd.hedge_kept hL hV hheld hroots
  have hle : ∀ q, κ.mine q ≤ κ.g.held q := fun q => by have := hd.held_ge q; omega
  have hacc : ∀ c, s.Reads G c →
      CallAccessible hf κ c ∧ c ∉ κ.g.D := fun c hc =>
    CallState.Reads.callAccessible_of_disciplineP hd (by rw [hV])
      (fun q hq => hq.elim (fun h => .inl (by rw [hheld] at h; omega))
        fun h => (hroots q h).imp (fun h => by rw [hheld] at h; omega) id) hc
  -- the balance of a tracked object: its lenders' parked references and its credits
  have hbal : ∀ y o, κ.g.V.heap y = some o → (rcKind o.1.rc).logical.isSome →
      (s.Reads G y ∨ ∃ a n l, PendingOp.acquire a n l ∈ κ.g.pend ∧
        s.Reads G a ∧
        (∃ oa, κ.g.V.heap a = some oa ∧ (rcKind oa.1.rc).logical.isSome) ∧ y ∈ l.nodes) →
      ((κ.g.pendHeld y + L.count (.decPending y) + L.count (.skippedDrop y) +
        L.count (.ghost y) + resetUp L y : Nat) : Int) ≤
        keptBalance (fun q => κ.g.held q - κ.mine q) L y := fun y o ho ht _ =>
    hd.keptBalance_le hL (hneg y o ho ht).1 (hneg y o ho ht).2
  -- an owning edge from a kept object keeps an allocated one off the deletion list
  have hstep : ∀ y x ox, Kept (fun q => κ.g.held q - κ.mine q) L κ.g.D κ.g.V.heap y →
      κ.g.OwnsEdge y x → x ∉ κ.g.D → κ.g.V.heap x = some ox →
      (s.Reads G x ∨ ∃ a n l, PendingOp.acquire a n l ∈ κ.g.pend ∧
        s.Reads G a ∧
        (∃ oa, κ.g.V.heap a = some oa ∧ (rcKind oa.1.rc).logical.isSome) ∧ x ∈ l.nodes) →
      Kept (fun q => κ.g.held q - κ.mine q) L κ.g.D κ.g.V.heap x :=
    fun _ x ox hy he hxD hox _ =>
      hd.kept_edge hL hy he hxD hox fun ht => hneg x ox hox ht
  -- a lender's chain keeps its target
  have hchain : ∀ c ox (l : Lender), l.nodes ≠ [] → l.OK κ.g c →
      (∀ y ∈ l.nodes, ∃ a n l, PendingOp.acquire a n l ∈ κ.g.pend ∧
        s.Reads G a ∧
        (∃ oa, κ.g.V.heap a = some oa ∧ (rcKind oa.1.rc).logical.isSome) ∧ y ∈ l.nodes) →
      s.Reads G c →
      (∀ h0 : 0 < l.nodes.length, l.parkedAt l.nodes[0] = 1 → 1 ≤ κ.g.pendHeld l.nodes[0]) →
      c ∉ κ.g.D → κ.g.V.heap c = some ox →
      Kept (fun q => κ.g.held q - κ.mine q) L κ.g.D κ.g.V.heap c := by
    intro c ox l hn hok hnode hcr hpk hcD hox
    obtain ⟨hct, hroot⟩ := hok.chain hn
    have hpres := hct.present
    obtain ⟨-, hD, hch, src, hlast, hsrc⟩ := hct
    have hall : ∀ y ∈ l.nodes, Kept (fun q => κ.g.held q - κ.mine q) L κ.g.D κ.g.V.heap y := by
      refine chain_forall (fun h0 => ?_) (fun k hk ih => ?_)
      · obtain ⟨o, ho⟩ := hpres _ (List.getElem_mem h0)
        rcases hroot with hp | hp
        · cases hl : (rcKind o.1.rc).logical with
          | none => exact .untracked ho hl
          | some n =>
            have := hbal _ o ho (by rw [hl]; rfl) (.inr (hnode _ (List.getElem_mem h0)))
            have := hpk h0 (hp h0)
            exact .root (hD _ (List.getElem_mem h0)) (by omega)
        · obtain ⟨o', ho', h0'⟩ := hp h0
          exact .untracked ho' (by rw [h0']; rfl)
      · obtain ⟨o, ho⟩ := hpres _ (List.getElem_mem hk)
        exact hstep _ _ o ih (hch k _ _ (by simp) (by simp)) (hD _ (List.getElem_mem hk)) ho
          (.inr (hnode _ (List.getElem_mem hk)))
    exact hstep src c ox (hall src (List.mem_of_getLast? hlast)) hsrc hcD hox (.inl hcr)
  refine ⟨fun x hx c hc => ?_, fun r b hp => by
      obtain ⟨o, ho, hle'⟩ := (hd.pendingEdge.edge_le r b (by rw [hL, List.count_append]; omega)).2.2.2
      rw [hL, List.count_append, List.count_append] at hle'
      exact ⟨o, by rw [hV]; exact ho, by omega⟩,
    fun x hx c hc ht o ho htr => ?_⟩
  · have hv := (hacc c hc).1.visible
    refine ⟨fun h => ?_, fun b e => ?_⟩
    · cases x with
      | stale y b =>
        simp only [InFlight.src, Option.some.injEq] at h; subst h
        have := hd.noStale hv b; rw [hL, List.count_append] at this; have := List.count_pos_iff.mpr hx; omega
      | _ => simp [InFlight.src] at h
    · subst e; exact (hd.pendingEdge.edge_le c b (by
      rw [hL, List.count_append]; have := List.count_pos_iff.mpr hx; omega)).2.2.1 hv
  rw [hV] at ho ⊢
  have hcD := (hacc c hc).2
  have hb := hbal c o ho htr (.inl hc)
  obtain ⟨h1, h2⟩ := hneg c o ho htr
  cases x with
  | stale y b => exact .inl rfl
  | edgeInc r b =>
    simp only [InFlight.target] at ht; subst ht; exact .inr (hedge r b o hx hc ho htr)
  | skippedInc b =>
    simp only [InFlight.target] at ht; subst ht
    exact absurd (List.count_pos_iff.mpr hx) (by omega)
  | decPending b =>
    simp only [InFlight.target] at ht; subst ht
    have := List.count_pos_iff.mpr hx; exact .inr (.root hcD (by omega))
  | skippedDrop b =>
    simp only [InFlight.target] at ht; subst ht
    have := List.count_pos_iff.mpr hx; exact .inr (.root hcD (by omega))
  | ghost b =>
    simp only [InFlight.target] at ht; subst ht
    have := List.count_pos_iff.mpr hx; exact .inr (.root hcD (by omega))
  | reset b d =>
    simp only [InFlight.target] at ht; subst ht
    have hu := resetUp_ge_of_mem hx
    have hdn := resetDown_ge_of_mem hx
    by_cases hd0 : d = 0
    · subst hd0; exact absurd hx (hd.no_zero_reset hL b)
    exact .inr (.root hcD (by omega))
  | incPending b =>
    simp only [InFlight.target] at ht; subst ht
    rcases hd.pendWF.acquire_of_pending (a := b) (by
      rw [hL, List.count_append]; have := List.count_pos_iff.mpr hx; omega) with
      ⟨n, l, hl⟩ | ⟨y, l, hl, hs⟩
    rotate_left
    · -- a get window's checked increment: the window parks the slot's reference
      have := PendingOp.parked_le_pendHeld hl b
      simp only [PendingOp.parked, hs, and_self, not_false_eq_true, ↓reduceIte, reduceCtorEq] at this
      exact .inr (.root hcD (by omega))
    have hok := (hd.pendWF.lender _ hl).2.1
    have hpk : ∀ q, l.parkedAt q ≤ κ.g.pendHeld q := fun q => by
      have := PendingOp.parked_le_pendHeld hl q; simpa only [PendingOp.parked] using this
    cases l with
    | parked q =>
      have e : q = b := hok
      subst e
      have := hpk q; simp only [Lender.parkedAt, ite_true] at this
      exact .inr (.root hcD (by omega))
    | slot chain =>
      exact .inr (hchain b o (.slot chain) hok.1 hok (fun y hy => ⟨_, _, _, hl, hc, ⟨o, ho, htr⟩, hy⟩) hc
        (fun h0 h => by have := hpk (Lender.slot chain).nodes[0]; omega) hcD ho)
    | persistent chain =>
      exact .inr (hchain b o (.persistent chain) hok.1.1 hok (fun y hy => ⟨_, _, _, hl, hc, ⟨o, ho, htr⟩, hy⟩) hc
        (fun h0 h => by have := hpk (Lender.persistent chain).nodes[0]; omega) hcD ho)
    | call chain => simp only [Lender.OK] at hok

/-- **The ledger premise at a call's state, from the discipline**
(`CallReads`, `LiftEntry.reads`), at a state `κ` whose view is the
call's state's, whose call holds what that state holds, and whose
ledger is `L` followed by `K` (the entries the premise is about first,
then others, such as the skips a run records), with the threads'
references outside the call (`κ.g.held - κ.mine`) as the base: no entry discounts an edge
of what the call reads, which is visible (`Discipline.noStale`,
`Discipline.pendingEdge`); the attributed increments are backed by their
edges (`Discipline.pendingEdge`); and every entry without a source about
an object the call reads at a tracked count is about a kept one
(`Kept`): a credit (`decPending`, `skippedDrop`, `ghost`, a positive
`reset`) or a lender's parked reference raises the balance to one
(`Discipline.committed`), and a lender's chain of owning edges
(`Discipline.pendWF`) keeps the target from its parked or persistent
first object. The call's globals are rooted (`hroots`): held by the
call or its caller, or persistent and off the deletion list.

No tracked object is undercounted and no `reset` has weight 0
(`Discipline.ledgerWF`, at every object: `Discipline.noUndercount_of_tracked`,
`Discipline.no_zero_reset`), so the balances count no negative correction;
and every attributed increment's target the call reads at a tracked count is
kept, by the writer's lender records (`Discipline.hedge_kept`): the
writer's slot backs it, but its own entry cancels that edge in the count,
so the target may be held by the call's references alone, and the writer's
parked destination or copy's source keeps it. -/
theorem Discipline.callReads_at {L K : List InFlight} {s : CallState} (hd : Discipline Q hf κ)
    (hL : κ.g.L = L ++ K) (hV : s.view = κ.g.V) (hheld : s.held = κ.mine)
    (hroots : ∀ g, G g → 0 < s.held g + hf g ∨ (∃ o, κ.g.V.heap g = some o ∧ o.1.rc = 0) ∧ g ∉ κ.g.D) :
    CallReads G (fun q => κ.g.held q - κ.mine q) L κ.g.D s :=
  DisciplineP.callReads_at hd hL hV hheld hroots

/-- **The ledger premise at a lifted state of a call** (`RunState.lift`:
the anchor `κ`'s ledger followed by the skips `K` the run records, the
call's state `s`), from the discipline there, its globals rooted
(`hroots`: held by the caller, or persistent and off the deletion list):
the lift's references
outside the call are `κ`'s (`κ.g.held - κ.mine`), so the base is
unchanged; the premise is concluded on `κ`'s ledger, not the lift's.
It asks nothing of the other threads' steps, and is not preserved by
them as stated (its base is the anchor's): at a state reached through
one, re-anchored as a lift (`RunState.eq_lift`), it applies again from
the discipline the step keeps (`OtherStep.discipline`) once `hroots`
holds there, which a code's run among other threads' steps is to use
(STATUS.md, item A3d). -/
theorem Discipline.callReads_lift {K : List InFlight} {s : CallState}
    (hd : Discipline Q hf (κ.lift K s))
    (hroots : ∀ g, G g → 0 < hf g ∨ (∃ o, s.view.heap g = some o ∧ o.1.rc = 0) ∧ g ∉ κ.g.D) :
    CallReads G (fun q => κ.g.held q - κ.mine q) κ.g.L κ.g.D s := by
  have hB : (fun q => (κ.lift K s).g.held q - (κ.lift K s).mine q) =
      fun q => κ.g.held q - κ.mine q :=
    funext fun q => by simp only [RunState.lift, RunState.liftIn]; omega
  have h := Discipline.callReads_at (κ := κ.lift K s) (L := κ.g.L) (K := K) hd rfl rfl rfl
    (fun g hg => (hroots g hg).imp_left fun h => by omega)
  rwa [hB] at h

/-- **The ledger premise at a call's entry, from the discipline**
(`LiftEntry.reads`): `Discipline.callReads_at` with no skip, the call's
state the entry state, holding the call's references. -/
theorem Discipline.callReads {xs : List Nat} (hd : Discipline Q hf κ) (hm : κ.mine = argRefs xs)

    (hroots : ∀ g, G g → 0 < hf g ∨ (∃ o, κ.g.V.heap g = some o ∧ o.1.rc = 0) ∧ g ∉ κ.g.D) :
    CallReads G (fun q => κ.g.held q - κ.mine q) κ.g.L κ.g.D (CallState.entry xs κ.g.V κ.g.rd) :=
  hd.callReads_at (K := []) (List.append_nil _).symm rfl hm.symm
    (fun g hg => (hroots g hg).imp_left fun h => by omega)

/-- What the call reads from something it reads, it reads. -/
theorem CallState.Reads.of_reach {s : CallState} {u b : Nat} (hu : s.Reads G u)
    (h : Reachable s.view.heap (· = u) b) : s.Reads G b :=
  h.lift (P := s.Reads G) (fun x (e : x = u) => e ▸ hu) fun _ _ _ ha hb ih => .edge ih ha hb

/-- **The domain of an operation, from the entry's conditions carried to
the state where it runs**: at a state over the global invariant (with
the threads' references outside the call `κ.g.held - κ.mine` and the
skips `K`, which the discipline at the lifted state gives), the ledger
premise, the storage of what the call reads, its globals rooted and no
object of `Q` it reads but a persistent one. -/
theorem LiftStepOK.of_entry {K : List InFlight} {s t : CallState}
    (hC : CallGlobal (fun q => κ.g.held q - κ.mine q) κ.g.L κ.g.D s K)
    (hR : CallReads G (fun q => κ.g.held q - κ.mine q) κ.g.L κ.g.D s)
    (hW : s.ReadsLaid A G [])
    (hroots : ∀ g, G g → 0 < hf g ∨ (∃ o, s.view.heap g = some o ∧ o.1.rc = 0) ∧ g ∉ κ.g.D)
    (hP : ∀ c, s.Reads G c → Q c → ∀ o, s.view.heap c = some o → o.1.rc = 0) :
    LiftStepOK Q hf G (κ.lift K s) s t := by
  have held : ∀ {a}, 0 < s.held a → s.Reads G a := fun h => .root (.inl h)
  refine ⟨fun a n hr _ _ => ⟨fun q hq => (hroots q hq).imp (fun h => by omega) id,
      fun hq o ho => by rw [hP a hr hq o ho]; exact Int.le_refl 0⟩,
    fun a ha _ _ => ⟨fun c hE o ho => ?_, fun x o hq ho hpos hT => ?_⟩,
    fun a o o' ha ho h1 _ _ _ => ⟨fun hq => ?_, ?_⟩,
    fun a o ha ho h1 _ _ => ⟨fun hq => ?_, ?_, ?_⟩⟩
  · have hr : s.Reads G c := (held ha).of_reach hE.reachable
    obtain ⟨h1, h2⟩ := hW.storage c hr o ho (hE.tracked ho)
    exact ⟨h1, fun _ => h2⟩
  · have := hP x ((held ha).of_reach hT.reachable) hq o ho; omega
  · have := hP a (held ha) hq o ho; omega
  · exact hC.skips.staleOnly ho (by rw [h1]; decide) (hC.exclusiveOK (fun _ => Nat.le_refl _) hR ha ho h1).1
  · have := hP a (held ha) hq o ho; omega
  · exact hC.skips.staleOnly ho (by rw [h1]; decide) (hC.exclusiveOK (fun _ => Nat.le_refl _) hR ha ho h1).1
  · exact (hW.storage a (held ha) o ho (by rw [h1]; decide)).1

/-- **A drop's ledger guarantee, from the entry's conditions carried to
the state where it runs** (no longer a clause of `LiftStepOK`, which a
state of the discipline gives through `Discipline.src_of_exhausts`): at
a state over the global invariant with the ledger premise, every ledger
entry about an object a drop of something the call holds can exhaust has
a source (`CallGlobal.dropLedgerOK`, `UntrackedSkips.dropLedgerOK`). -/
theorem CallReads.dropSrc_of_entry {K : List InFlight} {s : CallState}
    (hC : CallGlobal (fun q => κ.g.held q - κ.mine q) κ.g.L κ.g.D s K)
    (hR : CallReads G (fun q => κ.g.held q - κ.mine q) κ.g.L κ.g.D s) {a : Nat} (ha : 0 < s.held a) :
    ∀ x ∈ (κ.lift K s).g.L, ∀ c, DropExhausts s.view.heap a c → x.target = c → x.src.isSome :=
  fun x hx c hE e =>
    ((hC.skips.dropLedgerOK (hC.dropLedgerOK (fun _ => Nat.le_refl _) hR ha)) x hx c hE).1 e

/-- **Each operation's ledger condition** (`StepLedgerOK`), where it
runs, from the same conditions and the discipline at the lifted state:
what a retain reads the call reaches, so it is not being deleted
(`CallState.Reads.callAccessible_of_discipline`).
At a general run index `P`; `StepLedgerOK.of_entry` is its instance at `P = ⊥`. -/
theorem StepLedgerOK.of_entryP {Pw : Nat → Prop} {K : List InFlight} {s t : CallState} {R Rv : List (Nat × Nat)}
    (hd : DisciplineP Q Pw hf (κ.liftIn K s R Rv))
    (hC : CallGlobal (fun q => κ.g.held q - κ.mine q) κ.g.L κ.g.D s K)
    (hR : CallReads G (fun q => κ.g.held q - κ.mine q) κ.g.L κ.g.D s)
    (hroots : ∀ g, G g → 0 < hf g ∨ (∃ o, s.view.heap g = some o ∧ o.1.rc = 0) ∧ g ∉ κ.g.D) :
    StepLedgerOK G κ.g.L κ.g.D s t :=
  ⟨fun _ _ hr _ _ => (CallState.Reads.callAccessible_of_disciplineP (s := κ.liftIn K s R Rv) hd rfl
      (fun q hq => hq.elim (fun h => .inl (by simp only [RunState.liftIn]; omega))
        fun h => (hroots q h).imp (fun h => by simp only [RunState.liftIn]; omega) id) hr).2,
    fun _ ha _ _ => hC.dropLedgerOK (fun _ => Nat.le_refl _) hR ha,
    fun _ _ ha ho h1 _ => hC.exclusiveOK (fun _ => Nat.le_refl _) hR ha ho h1⟩

/-- **Each operation's ledger condition** (`StepLedgerOK`), where it
runs, from the same conditions and the discipline at the lifted state:
what a retain reads the call reaches, so it is not being deleted
(`CallState.Reads.callAccessible_of_discipline`). -/
theorem StepLedgerOK.of_entry {K : List InFlight} {s t : CallState} {R Rv : List (Nat × Nat)}
    (hd : Discipline Q hf (κ.liftIn K s R Rv))
    (hC : CallGlobal (fun q => κ.g.held q - κ.mine q) κ.g.L κ.g.D s K)
    (hR : CallReads G (fun q => κ.g.held q - κ.mine q) κ.g.L κ.g.D s)
    (hroots : ∀ g, G g → 0 < hf g ∨ (∃ o, s.view.heap g = some o ∧ o.1.rc = 0) ∧ g ∉ κ.g.D) :
    StepLedgerOK G κ.g.L κ.g.D s t :=
  StepLedgerOK.of_entryP hd hC hR hroots

/-- **A legal run is a run of the call's own steps, from the entry's
conditions carried to the state where it starts**: in the discipline
at the lifted state, laid out, with well-formed tokens, over the global
invariant with the skips the lift records, the ledger premise, the
storage of what the call reads, the globals rooted and no object of `Q`
read but a persistent one; each operation in its domain
(`LiftStepOK.of_entry`) lifts (`CallStep.liftOwn`), and the conditions
carry over to the next state (`CallStep.callGlobal`, `CallReads.next`,
`CallStep.readsLaid`, `CallStep.keep_persistent`). -/
theorem LegalRun.liftOwn (hidle : κ.g.CallIdle)
    {s u : CallState} {tr : List CallState} (h : LegalRun E G s tr u) :
    ∀ {K : List InFlight}, Discipline Q hf (κ.lift K s) → (κ.lift K s).Laid A hf →
      (κ.lift K s).g.TokensOK → CallGlobal (fun q => κ.g.held q - κ.mine q) κ.g.L κ.g.D s K →
      CallReads G (fun q => κ.g.held q - κ.mine q) κ.g.L κ.g.D s → s.ReadsLaid A G [] →
      (∀ g, G g → 0 < hf g ∨ (∃ o, s.view.heap g = some o ∧ o.1.rc = 0) ∧ g ∉ κ.g.D) →
      (∀ c, s.Reads G c → Q c → ∀ o, s.view.heap c = some o → o.1.rc = 0) →
      ∃ K₂, TraceSkips s tr K₂ ∧ ∃ c p, ∀ {Qm : Nat → Prop} {env : (Nat → Nat) → (Nat → Nat) → RunState → RunState → Prop},
        GRun (OwnStepM A Ψ Q Qm hf) env c p (κ.lift K s) (κ.lift (K ++ K₂) u) := by
  induction h with
  | refl s =>
    exact fun _ _ _ _ _ _ _ _ =>
      ⟨[], .nil s, fun _ => 0, fun _ => 0, fun {_ _} => by rw [List.append_nil]; exact .done _⟩
  | @step s t tr u hs _ ih =>
    intro K hd hl ht hC hR hW hroots hP
    obtain ⟨K₁, hk₁, c, p, hr₁⟩ := hs.liftOwn hidle hd hl ht (LiftStepOK.of_entry hC hR hW hroots hP)
    have hr₁' := hr₁ (Qm := Q) (env := OtherStep A Ψ Q hf)
    obtain ⟨hd', -⟩ := hr₁'.call hd
    obtain ⟨Kc, -, hC', hb⟩ := hs.callGlobal (G := G) (fun _ h => h)
      (StepLedgerOK.of_entry hd hC hR hroots) hC
    have hC₁ : CallGlobal (fun q => κ.g.held q - κ.mine q) κ.g.L κ.g.D t (K ++ K₁) :=
      { hC' with
        inv := hd'.inv
        skips := UntrackedSkips.append (fun x hx => hC'.skips x (List.mem_append_left _ hx))
          (hk₁.untracked fun c o ho => (hC.objs c o ho).1) }
    have hkeep := fun {c o} (hc : s.view.heap c = some o) (h0 : o.1.rc = 0) =>
      hs.keep_persistent hC hc h0
    obtain ⟨K₂, hk₂, c', p', hr₂⟩ := ih (hr₁'.call hd).1 (hr₁'.laid hd hl) (hr₁'.tokens hd hl ht) hC₁
      (CallReads.next hC (fun _ => Nat.le_refl _) hR hb (hs.keeps hC)) (hs.readsLaid hW hC hb)
      (fun g hg => (hroots g hg).imp_right fun ⟨⟨o, ho, h0⟩, hD⟩ => ⟨hkeep ho h0, hD⟩)
      (fun x hx hq o' ho' => by
        rcases hb.1 x hx with hx' | hn
        · obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp (hd.present x hq)
          obtain ⟨o'', ho'', h0⟩ := hkeep ho (hP x hx' hq o ho)
          rw [ho'] at ho''; cases ho''; exact h0
        · have := hd.present x hq; simp only [RunState.lift, RunState.liftIn] at this; rw [hn] at this; cases this)
    refine ⟨K₁ ++ K₂, .cons hk₁ hk₂, fun q => c q + c' q, fun q => p q + p' q, fun {_ _} => ?_⟩
    rw [← List.append_assoc]; exact hr₁.append hr₂

/-- **A legal run from the call's entry is a run of its own steps from
the entry run state**: from `κ`, in the discipline, laid out, with
well-formed tokens, holding the arguments' references and no storage
token (the entry state the lift of the call's entry state with no skip
is, `RunState.lift_entry`), under the entry's conditions (`LiftEntry`)
when the run has an operation, to the lifted last state, the ledger
`κ`'s followed by the run's skips. -/
theorem LegalRun.liftOwn_entry {xs : List Nat} {tr : List CallState} {u : CallState}
    (h : LegalRun E G (CallState.entry xs κ.g.V κ.g.rd) tr u) (hd : Discipline Q hf κ)
    (hl : κ.Laid A hf) (ht : κ.g.TokensOK) (hidle : κ.g.CallIdle) (hm : κ.mine = argRefs xs)
    (hmt : ∀ b, ¬ κ.mineTok b) (he : tr ≠ [] → LiftEntry A Q hf G κ xs) :
    ∃ K, TraceSkips (CallState.entry xs κ.g.V κ.g.rd) tr K ∧ ∃ c p, ∀ {Qm : Nat → Prop} {env : (Nat → Nat) → (Nat → Nat) → RunState → RunState → Prop},
      GRun (OwnStepM A Ψ Q Qm hf) env c p κ (κ.lift K u) := by
  have hle : ∀ q, κ.mine q ≤ κ.g.held q := fun q => by have := hd.held_ge q; omega
  have he₀ : κ.lift [] (CallState.entry xs κ.g.V κ.g.rd) = κ := RunState.lift_entry hm hle hmt
  cases tr with
  | nil =>
    cases h
    exact ⟨[], .nil _, fun _ => 0, fun _ => 0, fun {_ _} => by rw [he₀]; exact .done κ⟩
  | cons t tr =>
  have he := he (List.cons_ne_nil t tr)
  have hR := he.reads
  have hW : (CallState.entry xs κ.g.V κ.g.rd).ReadsLaid A G [] := by
    refine ⟨⟨fun a => a ∈ κ.g.D ∨ ¬ Visible hf κ a, hl, fun c o hc _ hx => ?_⟩, he.storage,
      (fun _ h => by cases h), (fun _ h => by cases h)⟩
    obtain ⟨hca, hcD⟩ := CallState.Reads.callAccessible_of_discipline hd rfl
      (fun q hq => hq.elim (fun h => .inl (by simp only [CallState.entry, ← hm] at h; omega))
        fun h => (he.roots q h).imp (fun h => by omega) id) hc
    exact hx.elim hcD fun hv => hv hca.visible
  have hC : CallGlobal (fun q => κ.g.held q - κ.mine q) κ.g.L κ.g.D
      (CallState.entry xs κ.g.V κ.g.rd) [] := by
    refine CallGlobal.entry ?_ (UntrackedSkips.nil _) fun c o ho =>
      ⟨he.ranges c o ho, by have := (hl.1.ok ho).2; omega⟩
    have hi := hd.inv
    rw [List.append_nil]
    refine GlobalInv.congr_held hi fun q => ?_
    rw [← hm]; have := hle q; omega
  obtain ⟨K, hK, c, p, hr⟩ := h.liftOwn (Q := Q) (hf := hf) (κ := κ) hidle (K := [])
    (by rw [he₀]; exact hd) (by rw [he₀]; exact hl) (by rw [he₀]; exact ht) hC hR hW
    he.roots he.protect
  rw [he₀, List.nil_append] at hr
  exact ⟨K, hK, c, p, hr⟩

end Entry

/-! ### Dot names at `P = ⊥` (SC-2)

This file's lemmas used with dot notation on a merged name that is an
`abbrev` of a `P`-indexed definition at `P = ⊥`, restated in the `P`
namespace at their merged types, so the dot name resolves on a
hypothesis of the unfolded type too. A later theorem at a general `P`
(SC-2P) takes the name in place of its entry here. -/

/-- `Discipline.callReads` under the dot name of `DisciplineP`, at `P = ⊥`. -/
theorem DisciplineP.callReads : type_of% @Discipline.callReads := @Discipline.callReads

/-- `Discipline.callReads_lift` under the dot name of `DisciplineP`, at `P = ⊥`. -/
theorem DisciplineP.callReads_lift : type_of% @Discipline.callReads_lift := @Discipline.callReads_lift

/-- `Discipline.hedge_of_writers` under the dot name of `DisciplineP`, at `P = ⊥`. -/
theorem DisciplineP.hedge_of_writers : type_of% @Discipline.hedge_of_writers := @Discipline.hedge_of_writers

end LeanObjectModel
