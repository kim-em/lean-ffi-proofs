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
  discipline, laid out, with well-formed tokens, an operation in its
  domain (`LiftStepOK`) is a run of own steps to the lifted next state,
  its skips those the operation records (`CallStepSkips`): a retain as
  `Prim.incRefN`, a drop as `Prim.decRef` (`OwnStep.decRefRun_skips`),
  a free as `Prim.freeObject`, a write in place as an `OwnStep.update`
  rewriting the whole object (`UpdateAct.rewrite`), and the storage
  operations as allocator steps (`AllocStep`).
- **The domain** (`LiftStepOK`) is what neither the discipline nor the
  layout nor the operation rules give, each clause an implication from
  its operation's transition, as `StepLedgerOK`'s are: a retain's roots
  (a declared global the call reads from is held by the call or its
  caller, or persistent and not being deleted) and no single-threaded
  object of the caller's protected `Q` incremented; a drop's ledger
  condition on what it can exhaust (an entry about one is a `stale`
  edge), the allocator backing and the packability of what it can
  free, and no single-threaded object of `Q` touched; a write's and a
  free's object not of `Q`, with only `stale` entries about it
  (`StaleOnly`: a count of 1 and the call's reference do not make it
  exclusive while another thread's increment of it is pending), a
  free's object allocator-backed, and a write's lost references on no
  owning path to a multi-threaded object of `Q` (`UpdateStep.keepQ`).
  `tests/LeanObjectModelTests/CallLift.lean` exercises each: a legal
  operation outside it, from a laid-out lifted state of the discipline
  with well-formed tokens; for the drop's ledger clause, the free's
  `StaleOnly` and the protection of `Q`, one from which no run of own
  steps reaches the lifted next state at all.
- **A run** (`LegalRun.liftOwn`): a legal run each of whose steps is in
  its domain at the state the lift reaches (`LiftRunOK`, over every
  ledger the earlier steps may record) is a run of own steps to the
  lifted last state, with the skips its steps record (`TraceSkips`).
- **A code's run tied to its contract** (`CodeLiftsAt`, and
  `CodeLiftsAt.codeRunsAt`): at the entry the application builds, the
  code's legality (`CodeSpec.Legal`), each observed execution's steps
  in their domains, and what the application asks after the code at
  each lifted return state give the code's run (`CodeRunsAt`) as a
  theorem.
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile}

/-! ## The lifted state -/

/-- **The run state of a call at the call state `s`**, entered at `κ`
(where it held `κ.mine`, no token of its own), with the skips `K`
recorded since: the global state `κ.g` with `s`'s view and bytes, the
threads' references outside the call (`κ.g.held - κ.mine`) and the
call's (`s.held`), the ledger `κ.g.L ++ K`, and the call's raw and
reserved blocks in front of `κ`'s; the call holding `s.held` and the
tokens of `s.raw` and `s.resv`, its caller `κ.hfTok`. -/
def RunState.lift (κ : RunState) (K : List InFlight) (s : CallState) : RunState :=
  ⟨⟨s.view, s.bytes, fun q => κ.g.held q - κ.mine q + s.held q, κ.g.L ++ K, κ.g.D, κ.g.dels,
      s.raw ++ κ.g.raw, s.resv ++ κ.g.resv, κ.g.marks⟩,
    s.held, fun b => b ∈ s.raw ++ s.resv, κ.hfTok⟩

/-- The lift of the entry state, with no skip, is the entry run state,
when the call holds there what the entry state holds, among the threads'
references, and no token. -/
theorem RunState.lift_entry {κ : RunState} {args : List Nat} (hm : κ.mine = argRefs args)
    (hle : ∀ q, κ.mine q ≤ κ.g.held q) (hmt : ∀ b, ¬ κ.mineTok b) :
    κ.lift [] (CallState.entry args κ.g.V κ.g.rd) = κ := by
  obtain ⟨⟨V, rd, held, L, D, dels, raw, resv, marks⟩, mine, mt, ht⟩ := κ
  simp only at hm hle hmt
  subst hm
  simp only [RunState.lift, CallState.entry, List.append_nil, List.nil_append, RunState.mk.injEq,
    GState.mk.injEq, true_and, and_true]
  refine ⟨funext fun q => by have := hle q; omega, funext fun b => propext ?_⟩
  simp only [List.not_mem_nil, false_iff]; exact hmt b

/-- A state is the lift of `t` once its fields are. -/
theorem RunState.eq_lift {κ σ : RunState} {K : List InFlight} {t : CallState}
    (hV : σ.g.V = t.view) (hrd : σ.g.rd = t.bytes)
    (hheld : ∀ q, σ.g.held q = κ.g.held q - κ.mine q + t.held q) (hL : σ.g.L = κ.g.L ++ K)
    (hD : σ.g.D = κ.g.D) (hdels : σ.g.dels = κ.g.dels) (hraw : σ.g.raw = t.raw ++ κ.g.raw)
    (hresv : σ.g.resv = t.resv ++ κ.g.resv) (hmarks : σ.g.marks = κ.g.marks)
    (hmine : ∀ q, σ.mine q = t.held q) (hmt : ∀ b, σ.mineTok b ↔ b ∈ t.raw ++ t.resv)
    (hhf : σ.hfTok = κ.hfTok) : σ = κ.lift K t := by
  obtain ⟨⟨V, rd, held, L, D, dels, raw, resv, marks⟩, mine, mt, ht⟩ := σ
  simp only at hV hrd hheld hL hD hdels hraw hresv hmarks hmine hmt hhf
  subst hV hrd hL hD hdels hraw hresv hmarks hhf
  simp only [RunState.lift, RunState.mk.injEq, GState.mk.injEq, true_and, and_true]
  exact ⟨funext hheld, funext hmine, funext fun b => propext (hmt b)⟩

/-- A run ending at a state with the fields of a lift ends at the lift. -/
theorem GRun.lift_end {own env : (Nat → Nat) → (Nat → Nat) → RunState → RunState → Prop}
    {c p : Nat → Nat} {σ₀ σ : RunState} (h : GRun own env c p σ₀ σ) {κ : RunState}
    {K : List InFlight} {t : CallState}
    (hV : σ.g.V = t.view) (hrd : σ.g.rd = t.bytes)
    (hheld : ∀ q, σ.g.held q = κ.g.held q - κ.mine q + t.held q) (hL : σ.g.L = κ.g.L ++ K)
    (hD : σ.g.D = κ.g.D) (hdels : σ.g.dels = κ.g.dels) (hraw : σ.g.raw = t.raw ++ κ.g.raw)
    (hresv : σ.g.resv = t.resv ++ κ.g.resv) (hmarks : σ.g.marks = κ.g.marks)
    (hmine : ∀ q, σ.mine q = t.held q) (hmt : ∀ b, σ.mineTok b ↔ b ∈ t.raw ++ t.resv)
    (hhf : σ.hfTok = κ.hfTok) : GRun own env c p σ₀ (κ.lift K t) :=
  RunState.eq_lift hV hrd hheld hL hD hdels hraw hresv hmarks hmine hmt hhf ▸ h

/-- The tokens of a lifted state: an allocator step whose new tokens
are the call's before it or no token at all leaves the call's tokens
those of the next call state; and leaves every other token's count. -/
theorem lift_tokens {r v R S r' v' : List (Nat × Nat)} (hnd : ((r ++ R) ++ (v ++ S)).Nodup)
    (hnew : ∀ b ∈ r' ++ v', b ∈ r ++ v ∨ b ∉ (r ++ R) ++ (v ++ S)) :
    (∀ b, ((b ∈ r ++ v ∨ b ∉ (r ++ R) ++ (v ++ S)) ∧ b ∈ (r' ++ R) ++ (v' ++ S)) ↔
      b ∈ r' ++ v') ∧
    ∀ b, b ∈ (r ++ R) ++ (v ++ S) → b ∉ r ++ v →
      ((r' ++ R) ++ (v' ++ S)).count b = ((r ++ R) ++ (v ++ S)).count b := by
  have hc := List.nodup_iff_count.mp hnd
  have two : ∀ b, b ∈ r ++ v → b ∈ R ++ S → False := fun b h1 h2 => by
    have := hc b
    simp only [List.count_append] at this
    simp only [List.mem_append] at h1 h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
      have := List.count_pos_iff.mpr h1 <;> have := List.count_pos_iff.mpr h2 <;> omega
  refine ⟨fun b => ⟨fun ⟨h1, h2⟩ => ?_, fun h => ⟨hnew b h, ?_⟩⟩, fun b hb hn => ?_⟩
  · simp only [List.mem_append] at h2 ⊢
    rcases h2 with (h2 | h2) | (h2 | h2)
    · exact .inl h2
    · rcases h1 with h1 | h1
      · exact (two b h1 (List.mem_append_left _ h2)).elim
      · exact (h1 (by simp [h2])).elim
    · exact .inr h2
    · rcases h1 with h1 | h1
      · exact (two b h1 (List.mem_append_right _ h2)).elim
      · exact (h1 (by simp [h2])).elim
  · simp only [List.mem_append] at h ⊢
    rcases h with h | h
    · exact .inl (.inl h)
    · exact .inr (.inl h)
  · have h0 : ∀ l, (l = r' ∨ l = v') → l.count b = 0 := fun l hl => by
      refine List.count_eq_zero.mpr fun hm => ?_
      rcases hnew b (by rcases hl with rfl | rfl <;> simp [hm]) with h | h
      · exact hn h
      · exact h hb
    have h0' : ∀ l, (l = r ∨ l = v) → l.count b = 0 := fun l hl =>
      List.count_eq_zero.mpr fun hm => hn (by rcases hl with rfl | rfl <;> simp [hm])
    simp only [List.count_append, h0 r' (.inl rfl), h0 v' (.inr rfl), h0' r (.inl rfl),
      h0' v (.inr rfl)]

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
- a drop (`lean_dec_ref`) of `a`: every ledger entry about an object it
  can exhaust is a `stale` edge, what it can free is allocator-backed
  and, but the root, packable (the worklist's links), and it touches no
  single-threaded object of `Q`;
- an in-place write of `a` (the object or a byte of its extent
  changing): `a` is not of `Q`, every entry about it is a `stale` edge
  (`StaleOnly`, so it is exclusive), and a reference it loses the last
  slot to reaches no multi-threaded object of `Q` by owning edges
  (`UpdateStep.keepQ`), and a string valid as UTF-8 with its length its
  characters' count stays so (`Utf8Length`, as the runtime's in-place
  string updates keep it, `UpdateAct.rewrite`);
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
    (∀ x ∈ σ.g.L, ∀ c, DropExhausts s.view.heap a c → x.target = c → x.src.isSome) ∧
    (∀ c, DropExhausts s.view.heap a c → ∀ o, s.view.heap c = some o →
      AllocBacked s.view c o ∧ (c ≠ a → Packable c)) ∧
    (∀ x o, Q x → s.view.heap x = some o → 0 < o.1.rc → ¬ DropTouches s.view.heap a x)) ∧
  (∀ a o o', 0 < s.held a → s.view.heap a = some o → o.1.rc = 1 →
    t.view = { s.view with heap := s.view.heap.set a o' } →
    t.held = (fun q => s.held q + o.2.refs.count q - o'.2.refs.count q) →
    (o' ≠ o ∨ t.bytes ≠ s.bytes) →
    ¬ Q a ∧ StaleOnly σ.g.L a ∧
    (∀ u, 0 < o.2.refs.count u → o'.2.refs.count u = 0 → ∀ b ob, Q b → s.view.heap b = some ob →
      ob.1.rc < 0 → ¬ OwnedReach s.view.heap σ.g.L (fun _ => True) (· = u) b) ∧
    (∀ cap len data cap' len' data', o.2 = .string cap len data → o'.2 = .string cap' len' data' →
      Utf8Length data len → Utf8Length data' len')) ∧
  (∀ a o, 0 < s.held a → s.view.heap a = some o → o.1.rc = 1 →
    FreeObject a s.view s.bytes (.ok (t.view, t.bytes)) →
    t.held = (fun q => s.held q - (if q = a then 1 else 0) + o.2.refs.count q) →
    ¬ Q a ∧ StaleOnly σ.g.L a ∧ AllocBacked s.view a o)

/-! ## One operation -/

section Lift

variable {Q : Nat → Prop} {hf : Nat → Nat} {κ : RunState} {K : List InFlight} {s t : CallState}

/-- **A storage operation of the call as an allocator step between
lifted states**: the step's new tokens are the call's or fresh, every
other token keeps its pending record and its bytes, and an object it
adds is encoded and zero-padded. -/
theorem OwnStep.liftAlloc {c p : Nat → Nat} (K' : List InFlight)
    (hst : AllocStep A c p (κ.lift K s).g (κ.lift K' t).g) (ht : (κ.lift K s).g.TokensOK)
    (hnew : ∀ b ∈ t.raw ++ t.resv, b ∈ s.raw ++ s.resv ∨
      b ∉ (s.raw ++ κ.g.raw) ++ (s.resv ++ κ.g.resv))
    (hpend : ∀ b ∈ (s.raw ++ κ.g.raw) ++ (s.resv ++ κ.g.resv), b ∉ s.raw ++ s.resv →
      t.view.pending.count b = s.view.pending.count b ∧
        ∀ x, b.1 ≤ x → x < b.1 + b.2 → t.bytes x = s.bytes x)
    (hc : ∀ q, c q ≤ s.held q) (hm : t.held = fun q => s.held q + p q - c q)
    (hreads : ∀ x o, s.view.heap x = none → t.view.heap x = some o →
      ObjAt A t.bytes x o ∧ ZeroPadded t.bytes x o)
    (hstQ : ∀ x o, Q x → s.view.heap x = some o → 0 < o.1.rc → t.view.heap x = s.view.heap x) :
    OwnStep A Q hf c p (κ.lift K s) (κ.lift K' t) := by
  obtain ⟨hiff, hcnt⟩ := lift_tokens ht.1 hnew
  refine .alloc hst hc hm (fun b hb hn => ⟨hcnt b hb hn, (hpend b hb hn).1, (hpend b hb hn).2⟩)
    (funext fun b => propext (hiff b).symm) rfl hreads hstQ rfl

/-- A pending block of the call's lifted state is pending in its view. -/
theorem lift_pending {b : Nat × Nat} (ht : (κ.lift K s).g.TokensOK) (hb : b ∈ s.raw ∨ b ∈ s.resv) :
    b ∈ s.view.pending :=
  ht.2.1 b (by rcases hb with hb | hb <;> simp [RunState.lift, hb])

/-- Two pending blocks of a laid-out view are apart. -/
theorem lift_apart {hf : Nat → Nat} {σ : RunState} (hl : σ.Laid A hf) {b c : Nat × Nat}
    (hb : b ∈ σ.g.V.pending) (hc : c ∈ σ.g.V.pending) (hne : b ≠ c) :
    c.1 + c.2 ≤ b.1 ∨ b.1 + b.2 ≤ c.1 :=
  (hl.2.2.1 c hc).2.2.2 b hb hne

/-- A fresh block of a laid-out lifted state's view is no token. -/
theorem lift_fresh {n p : Nat} (ht : (κ.lift K s).g.TokensOK) (hn : 0 < n) (hap : s.view.Apart p n) :
    (p, n) ∉ (s.raw ++ κ.g.raw) ++ (s.resv ++ κ.g.resv) := fun hm => by
  rcases hap.2.1 _ (ht.2.1 _ hm) with e | e <;> simp at e <;> omega

end Lift

/-- One own step, then nothing: a run. -/
theorem GRun.one {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : OwnStep A Q hf c p s s') : GRun (OwnStep A Q hf) (OtherStep A Q hf) c p s s' :=
  (GRun.own h (.done _)).cast (fun _ => by simp) (fun _ => by simp)

section Ops

variable {Q : Nat → Prop} {hf : Nat → Nat} {κ : RunState} {K : List InFlight} {s : CallState}

theorem CallStep.liftAllocOp {E : RuntimeEnv A} {n p : Nat} {V' : AllocView} {rd' : ByteReader}
    (hp : Packable p) (hmx : n ≤ mallocMax) (hA : s.view.Allocated E s.bytes n p V' rd')
    (ht : (κ.lift K s).g.TokensOK) :
    OwnStep A Q hf (fun _ => 0) (fun _ => 0) (κ.lift K s)
      (κ.lift K ⟨V', rd', s.held, (p, n) :: s.raw, s.resv⟩) := by
  obtain ⟨hn, -, hok, hap, rfl, hw⟩ := hA
  have hfr := lift_fresh ht hn hap
  refine OwnStep.liftAlloc K (.alloc hn hok hap rfl hw rfl rfl rfl rfl rfl rfl hp hmx) ht
    (fun b hb => ?_) (fun b hb _ => ⟨?_, fun x h1 h2 => hw x ?_⟩) (fun _ => Nat.zero_le _)
    (funext fun _ => rfl) (fun x _ h h' => by simp only at h'; rw [h] at h'; cases h')
    (fun _ _ _ _ _ => rfl)
  · by_cases e : b = (p, n)
    · exact .inr (e ▸ hfr)
    · simp only [List.cons_append, List.mem_cons, e, false_or] at hb; exact .inl hb
  · have e : b ≠ (p, n) := fun e => hfr (e ▸ hb)
    simp [Ne.symm e]
  · rcases hap.2.1 b (ht.2.1 b hb) with e | e <;> omega

theorem CallStep.liftReserveOp {E : RuntimeEnv A} {p : Nat} {V' : AllocView} {rd' : ByteReader}
    (hR : s.view.Reserved E s.bytes (miMallocExtent 0) p V' rd') (ht : (κ.lift K s).g.TokensOK) :
    OwnStep A Q hf (fun _ => 0) (fun _ => 0) (κ.lift K s)
      (κ.lift K ⟨V', rd', s.held, s.raw, (p, miMallocExtent 0) :: s.resv⟩) := by
  obtain ⟨hn, -, hok, hap, rfl, hw⟩ := hR
  have hfr := lift_fresh ht hn hap
  refine OwnStep.liftAlloc K (.reserve hok hap rfl hw rfl rfl rfl rfl rfl rfl) ht
    (fun b hb => ?_) (fun b hb _ => ⟨?_, fun x h1 h2 => hw x ?_⟩) (fun _ => Nat.zero_le _)
    (funext fun _ => rfl) (fun x _ h h' => by simp only at h'; rw [h] at h'; cases h')
    (fun _ _ _ _ _ => rfl)
  · by_cases e : b = (p, miMallocExtent 0)
    · exact .inr (e ▸ hfr)
    · simp only [List.mem_append, List.mem_cons, e, false_or] at hb; exact .inl (List.mem_append.mpr hb)
  · have e : b ≠ (p, miMallocExtent 0) := fun e => hfr (e ▸ hb)
    simp [Ne.symm e]
  · rcases hap.2.1 b (ht.2.1 b hb) with e | e <;> omega

theorem CallStep.liftInitOp {p n q m : Nat} {rd' : ByteReader} (hb : (p, n) ∈ s.raw) (h1 : p ≤ q)
    (h2 : q + m ≤ p + n) (hw : WritesOnly s.bytes rd' q m) (hl : (κ.lift K s).Laid A hf)
    (ht : (κ.lift K s).g.TokensOK) :
    OwnStep A Q hf (fun _ => 0) (fun _ => 0) (κ.lift K s) (κ.lift K ⟨s.view, rd', s.held, s.raw, s.resv⟩) := by
  have hpn := lift_pending ht (.inl hb)
  refine OwnStep.liftAlloc K (.init (List.mem_append_left _ hb) hpn h1 h2 rfl hw rfl rfl rfl rfl rfl rfl)
    ht (fun b hb => .inl hb) (fun b hb' hn => ⟨rfl, fun x h3 h4 => hw x ?_⟩) (fun _ => Nat.zero_le _)
    (funext fun _ => rfl) (fun x _ h h' => by simp only at h'; rw [h] at h'; cases h')
    (fun _ _ _ _ _ => rfl)
  have hne : b ≠ (p, n) := fun e => hn (e ▸ List.mem_append_left _ hb)
  rcases lift_apart hl (ht.2.1 b hb') hpn hne with e | e <;> omega

theorem CallStep.liftFreeRawOp {p n : Nat} {rd' : ByteReader} (hb : (p, n) ∈ s.raw)
    (hw : WritesOnly s.bytes rd' p n) (hl : (κ.lift K s).Laid A hf) (ht : (κ.lift K s).g.TokensOK) :
    OwnStep A Q hf (fun _ => 0) (fun _ => 0) (κ.lift K s)
      (κ.lift K ⟨{ s.view with pending := s.view.pending.erase (p, n) }, rd', s.held,
        s.raw.erase (p, n), s.resv⟩) := by
  have hpn := lift_pending ht (.inl hb)
  have hnr : (p, n) ∉ s.resv ++ κ.g.resv := fun hm => by
    have := List.nodup_iff_count.mp ht.1 (p, n)
    have h1 := List.count_pos_iff.mpr hb; have h2 := List.count_pos_iff.mpr hm
    simp only [RunState.lift, List.count_append] at this h2; omega
  refine OwnStep.liftAlloc K (.free (.inl (List.mem_append_left _ hb)) hpn rfl hw rfl rfl rfl rfl
      (List.erase_append_left _ hb).symm (List.erase_of_not_mem hnr).symm) ht
    (fun b hb => .inl ?_) (fun b hb' hn => ⟨?_, fun x h3 h4 => hw x ?_⟩) (fun _ => Nat.zero_le _)
    (funext fun _ => rfl) (fun x _ h h' => by simp only at h'; rw [h] at h'; cases h')
    (fun _ _ _ _ _ => rfl)
  · rcases List.mem_append.mp hb with hb | hb
    · exact List.mem_append_left _ (List.mem_of_mem_erase hb)
    · exact List.mem_append_right _ hb
  · have hne : b ≠ (p, n) := fun e => hn (e ▸ List.mem_append_left _ hb)
    exact List.count_erase_of_ne hne
  · have hne : b ≠ (p, n) := fun e => hn (e ▸ List.mem_append_left _ hb)
    rcases lift_apart hl (ht.2.1 b hb') hpn hne with e | e <;> omega

theorem CallStep.liftFreeReservedOp {p n : Nat} {rd' : ByteReader} (hb : (p, n) ∈ s.resv)
    (hw : WritesOnly s.bytes rd' p n) (hl : (κ.lift K s).Laid A hf) (ht : (κ.lift K s).g.TokensOK) :
    OwnStep A Q hf (fun _ => 0) (fun _ => 0) (κ.lift K s)
      (κ.lift K ⟨{ s.view with pending := s.view.pending.erase (p, n) }, rd', s.held, s.raw,
        s.resv.erase (p, n)⟩) := by
  have hpn := lift_pending ht (.inr hb)
  have hnr : (p, n) ∉ s.raw ++ κ.g.raw := fun hm => by
    have := List.nodup_iff_count.mp ht.1 (p, n)
    have h1 := List.count_pos_iff.mpr hb; have h2 := List.count_pos_iff.mpr hm
    simp only [RunState.lift, List.count_append] at this h2; omega
  refine OwnStep.liftAlloc K (.free (.inr (List.mem_append_left _ hb)) hpn rfl hw rfl rfl rfl rfl
      (List.erase_of_not_mem hnr).symm (List.erase_append_left _ hb).symm) ht
    (fun b hb => .inl ?_) (fun b hb' hn => ⟨?_, fun x h3 h4 => hw x ?_⟩) (fun _ => Nat.zero_le _)
    (funext fun _ => rfl) (fun x _ h h' => by simp only at h'; rw [h] at h'; cases h')
    (fun _ _ _ _ _ => rfl)
  · rcases List.mem_append.mp hb with hb | hb
    · exact List.mem_append_left _ hb
    · exact List.mem_append_right _ (List.mem_of_mem_erase hb)
  · have hne : b ≠ (p, n) := fun e => hn (e ▸ List.mem_append_right _ hb)
    exact List.count_erase_of_ne hne
  · have hne : b ≠ (p, n) := fun e => hn (e ▸ List.mem_append_right _ hb)
    rcases lift_apart hl (ht.2.1 b hb') hpn hne with e | e <;> omega

theorem CallStep.liftPublishOp {p : Nat} {o : Obj} (hb : (p, o.extent) ∈ s.raw)
    (hobj : ObjAt A s.bytes p o) (h1 : o.1.rc = 1) (hah : AllocHeader o) (hz : ZeroPadded s.bytes p o)
    (hle : ∀ q, o.2.refs.count q ≤ s.held q) (hl : (κ.lift K s).Laid A hf)
    (ht : (κ.lift K s).g.TokensOK) :
    s.view.heap p = none ∧ OwnStep A Q hf (fun q => o.2.refs.count q) (single p) (κ.lift K s)
      (κ.lift K ⟨s.view.publish p o, s.bytes,
        fun q => s.held q - o.2.refs.count q + if q = p then 1 else 0, s.raw.erase (p, o.extent),
        s.resv⟩) := by
  have hpn := lift_pending ht (.inl hb)
  have hr0 : s.view.heap p = none := by
    cases e : s.view.heap p with
    | none => rfl
    | some o₁ =>
      have := (hl.2.2.1 _ hpn).2.2.1 p o₁ e
      have := (hl.2.2.1 _ hpn).1
      have := (hl.1.ok e).2
      simp only at *; omega
  refine ⟨hr0, OwnStep.liftAlloc K (.adopt (List.mem_append_left _ hb) hpn hr0 hobj.2.1 h1
      (fun q => by have := hle q; simp only [RunState.lift]; omega) rfl rfl
      (funext fun q => by
        have := hle q; simp only [RunState.lift, single]; split <;> omega) rfl rfl rfl
      (List.erase_append_left _ hb).symm rfl hah) ht
    (fun b hb => .inl ?_) (fun b hb' hn => ⟨?_, fun _ _ _ => rfl⟩) hle
    (funext fun q => by have := hle q; simp only [single]; split <;> omega)
    (fun x o' h h' => ?_) (fun x o' _ h _ => ?_)⟩
  · rcases List.mem_append.mp hb with hb | hb
    · exact List.mem_append_left _ (List.mem_of_mem_erase hb)
    · exact List.mem_append_right _ hb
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

/-- **A retain as `Prim.incRefN`.** -/
theorem CallStep.liftRetainOp {G : Nat → Prop} {a n : Nat} {V' : AllocView} {rd' : ByteReader}
    (hr : s.Reads G a) (hn : n < addrSpace) (hi : IncRefN a n s.view s.bytes (.ok (V', rd')))
    (hd : Discipline Q hf (κ.lift K s)) (hl : (κ.lift K s).Laid A hf)
    (hroots : ∀ q, G q → 0 < s.held q + hf q ∨ (∃ o, s.view.heap q = some o ∧ o.1.rc = 0) ∧
      q ∉ (κ.lift K s).g.D)
    (hQ : Q a → ∀ o, s.view.heap a = some o → o.1.rc ≤ 0) :
    ∃ o, s.view.heap a = some o ∧
      OwnStep A Q hf (fun _ => 0) (fun q => if q = a then n else 0) (κ.lift K s)
        (κ.lift (K ++ List.replicate (incSkipped o.1.rc n) (.skippedInc a))
          ⟨V', rd', fun q => s.held q + if q = a then n else 0, s.raw, s.resv⟩) := by
  obtain ⟨hca, haD⟩ := CallState.Reads.callAccessible_of_discipline (s := κ.lift K s) hd rfl
    (fun q hq => hq.elim (fun h => .inl (by simp only [RunState.lift]; omega))
      fun h => hroots q h) hr
  have hcw : ∀ o, s.view.heap a = some o → CountWordAt A s.view s.bytes a := fun o ho =>
    AllocView.LaidOff.countWordAt hl ho fun h => h.elim haD fun hn => hn hca.visible
  obtain ⟨o, ho, hG⟩ := hd.inv.incRefN haD (fun o (ho : s.view.heap a = some o) => by
    obtain ⟨o₁, ho₁, -, hrr, -⟩ := hcw o ho; rw [ho] at ho₁; cases ho₁; exact hrr) hi
  replace ho : s.view.heap a = some o := ho
  have hcwo := hcw o ho
  have hrr : RcRange o.1.rc := by
    obtain ⟨o₁, ho₁, -, hrr, -⟩ := hcw o ho; rw [ho] at ho₁; cases ho₁; exact hrr
  refine ⟨o, ho, ?_⟩
  have hprim : Prim A (fun _ => 0) (fun q => if q = a then n else 0) (κ.lift K s).g V' rd'
      ((κ.g.L ++ K) ++ List.replicate (incSkipped o.1.rc n) (.skippedInc a)) :=
    .incRefN haD ho hrr hcwo (fun _ _ _ => AllocView.LaidOff.countApart hl ho) hn hi
  have hV' := hi
  obtain ⟨o₂, ho₂, rfl, -, -⟩ := hV'
  rw [ho] at ho₂; cases ho₂
  rw [List.append_assoc] at hprim
  refine OwnPrimStep.ownStep ⟨⟨hprim, funext fun q => by simp only [RunState.lift]; split <;> omega,
    rfl, ?_, rfl, rfl, rfl, rfl⟩, fun x ox hq (hx : s.view.heap x = some ox) hpos => ?_, fun _ => Nat.zero_le _,
    funext fun q => by simp [RunState.lift], fun _ x hx => ?_, rfl, rfl⟩
  · simpa only [GState.Inv, RunState.lift, List.append_assoc, Nat.add_assoc] using hG
  · by_cases e : x = a
    · subst e; rw [ho] at hx; cases hx; exact absurd (hQ hq o ho) (by omega)
    · simp [RunState.lift, LeanHeap.setRc, e]
  · by_cases e : x = a
    · subst e; exact hca
    · simp [e] at hx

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

/-- **A drop as `Prim.decRef`** (`OwnStep.decRefRun_skips`), its skips
`DropSkips`'. -/
theorem CallStep.liftDropOp {a : Nat} {V' : AllocView} {rd' : ByteReader} (hh : 0 < s.held a)
    (hT : TaskFree s.view.heap a) (hdec : DecRef a s.view s.bytes (.ok (V', rd')))
    (hd : Discipline Q hf (κ.lift K s)) (hl : (κ.lift K s).Laid A hf)
    (hL : ∀ x ∈ (κ.lift K s).g.L, ∀ c, DropExhausts s.view.heap a c → x.target = c → x.src.isSome)
    (hfr : ∀ c, DropExhausts s.view.heap a c → ∀ o, s.view.heap c = some o →
      AllocBacked s.view c o ∧ (c ≠ a → Packable c))
    (hQd : ∀ x o, Q x → s.view.heap x = some o → 0 < o.1.rc → ¬ DropTouches s.view.heap a x) :
    ∃ L₂, DropSkips s.view.heap V'.heap a L₂ ∧
      GRun (OwnStep A Q hf) (OtherStep A Q hf) (single a) (fun _ => 0) (κ.lift K s)
        (κ.lift (K ++ L₂) ⟨V', rd', fun q => s.held q - if q = a then 1 else 0, s.raw, s.resv⟩) := by
  have ha : 1 ≤ (κ.lift K s).mine a := hh
  obtain ⟨L₂, hS, hrun⟩ := OwnStep.decRefRun_skips (Q := Q) (hf := hf) (env := OtherStep A Q hf)
    (κ.lift K s) (hd.dropPreGlobal hl ha hL fun c hc o ho =>
      ⟨(hfr c hc o ho).1, (hfr c hc o ho).2, hT c hc.reachable o ho (hc.tracked ho)⟩) hdec ha
    fun x ox hq hx hpos => DecRef.heap_eq_of_not_touches hdec (hQd x ox hq hx hpos)
  refine ⟨L₂, hS, hrun.lift_end rfl rfl (fun q => ?_) (List.append_assoc _ _ _) rfl rfl rfl rfl rfl
    (fun q => ?_) (fun _ => Iff.rfl) rfl⟩
  · simp only [RunState.lift, single]
    by_cases e : q = a
    · rw [e]; simp only [ite_true]; omega
    · simp only [e, ite_false]; omega
  · simp only [RunState.lift, single]

/-- **A free as `Prim.freeObject`**: no ledger entry is from the object
(`Discipline.noSrc_of_mine`), so its references come out whole and the
ledger is kept. -/
theorem CallStep.liftFreeOp {a : Nat} {o : Obj} {V' : AllocView} {rd' : ByteReader}
    (hh : 0 < s.held a) (ho : s.view.heap a = some o) (h1 : o.1.rc = 1) (hk : FreeObjectKind o.2)
    (hfo : FreeObject a s.view s.bytes (.ok (V', rd'))) (hd : Discipline Q hf (κ.lift K s))
    (hl : (κ.lift K s).Laid A hf) (hQa : ¬ Q a) (hso : StaleOnly (κ.lift K s).g.L a)
    (hab : AllocBacked s.view a o) :
    OwnStep A Q hf (single a) (fun q => o.2.refs.count q) (κ.lift K s)
      (κ.lift K ⟨V', rd', fun q => s.held q - (if q = a then 1 else 0) + o.2.refs.count q, s.raw,
        s.resv⟩) := by
  have ha : 1 ≤ (κ.lift K s).mine a := hh
  have hpre := hd.freeObjectPreGlobal hl ha ho h1 hk hab hso
  obtain ⟨op', hop', -, -, hG⟩ := hpre.freeObject hfo
  have hop'' : s.view.heap a = some op' := hop'
  rw [ho] at hop''; cases hop''
  have hsrc := hd.noSrc_of_mine ha
  have hst0 : ∀ x, (κ.lift K s).g.L.count (.stale a x) = 0 := fun x =>
    List.count_eq_zero.mpr fun hm => hsrc _ hm rfl
  have hflt : ((κ.lift K s).g.L.filter fun x => x.src ≠ some a) = (κ.lift K s).g.L :=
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
  refine OwnPrimStep.ownStep ⟨⟨hprim, heq, rfl, ?_, rfl, rfl, rfl, rfl⟩,
    fun x ox hq (hx : s.view.heap x = some ox) _ => ?_, single_le_of_one_le ha, ?_,
    fun h0 => absurd (h0 a) (by simp), rfl, rfl⟩
  · show GlobalInv _ (fun q => κ.g.held q - κ.mine q + (s.held q - (if q = a then 1 else 0) +
      o.2.refs.count q)) _ _
    rw [heq]; exact hG
  · have hxa : x ≠ a := fun e => hQa (e ▸ hq)
    simp [RunState.lift, AllocView.freeObj, LeanHeap.erase, hxa]
  · funext q
    simp only [RunState.lift, single]
    by_cases e : q = a
    · rw [e]; simp only [ite_true]; omega
    · simp only [e, ite_false]; omega

/-- **A write in place as `OwnStep.update`**, the whole object rewritten
(`UpdateAct.rewrite`): exclusive, for its only entries are `stale` ones
(`GlobalInv.exclusive`), so private to the call. -/
theorem CallStep.liftWriteOp {a : Nat} {o o' : Obj} {rd' : ByteReader} (hh : 0 < s.held a)
    (ho : s.view.heap a = some o) (h1 : o.1.rc = 1) (h1' : o'.1.rc = 1) (he : o'.extent = o.extent)
    (hip : InPlace o o') (hna : a ∉ o'.2.refs)
    (hle : ∀ q, o'.2.refs.count q ≤ s.held q + o.2.refs.count q)
    (hw : WritesOnly s.bytes rd' a o.extent) (hobj : ObjAt A rd' a o') (hz : ZeroPadded rd' a o')
    (hd : Discipline Q hf (κ.lift K s)) (hQa : ¬ Q a) (hso : StaleOnly (κ.lift K s).g.L a)
    (hkeep : ∀ u, 0 < o.2.refs.count u → o'.2.refs.count u = 0 → ∀ b ob, Q b →
      s.view.heap b = some ob → ob.1.rc < 0 →
      ¬ OwnedReach s.view.heap (κ.lift K s).g.L (fun _ => True) (· = u) b)
    (hutf : ∀ cap len data cap' len' data', o.2 = .string cap len data →
      o'.2 = .string cap' len' data' → Utf8Length data len → Utf8Length data' len') :
    OwnStep A Q hf (fun q => o'.2.refs.count q - o.2.refs.count q)
      (fun q => o.2.refs.count q - o'.2.refs.count q) (κ.lift K s)
      (κ.lift K ⟨{ s.view with heap := s.view.heap.set a o' }, rd',
        fun q => s.held q + o.2.refs.count q - o'.2.refs.count q, s.raw, s.resv⟩) := by
  have ha : 1 ≤ (κ.lift K s).mine a := hh
  have hex := hd.inv.exclusive (own := (κ.lift K s).mine) (fun q => by have := hd.held_ge q; omega)
    ha hso ho h1
  have hca : o'.2.refs.count a = 0 := List.count_eq_zero.mpr hna
  have haD : a ∉ (κ.lift K s).g.D :=
    (hd.inv.1.held_live (a := a) (by have := hd.held_ge a; omega)).1
  refine .update ⟨ho, .rewrite hip (by rw [h1', h1]) he hobj.2.1 hutf, hip.guard h1, hQa, haD,
      fun z => List.count_eq_zero.mpr fun hm => hd.noSrc_of_mine ha _ hm rfl,
      fun u hp hu b ob hq hb hneg => hkeep u (by omega) hu b ob hq hb hneg,
      fun q => by have := hle q; simp only [RunState.lift]; omega,
      by have := hd.held_ge a; simp only [RunState.lift] at this ⊢; omega, rfl,
      funext fun q => by have := hle q; simp only [RunState.lift]; omega, rfl, rfl, rfl, rfl, rfl,
      rfl, hw, fun _ => hobj, fun _ => hz⟩
    (.inl (by simp only [hca]; omega)) ⟨hex.not_accessible, hex.not_delAccess hd.inv.1⟩
    (fun q => by have := hle q; simp only [RunState.lift]; omega)
    (funext fun q => by have := hle q; simp only [RunState.lift]; omega) rfl rfl

end Refs2

/-! ## One operation, and a run -/

section Run

variable {Q : Nat → Prop} {hf : Nat → Nat} {κ : RunState} {E : RuntimeEnv A} {G : Nat → Prop}

/-- **Each operation of a call is a run of the call's own steps** from
the lifted state where it runs to the lifted next state, in a laid-out
state of the discipline with well-formed tokens, under its domain
(`LiftStepOK`), the ledger gaining the skips the operation records
(`CallStepSkips`). -/
theorem CallStep.liftOwn {K : List InFlight} {s t : CallState} (h : CallStep E G s t)
    (hd : Discipline Q hf (κ.lift K s)) (hl : (κ.lift K s).Laid A hf)
    (ht : (κ.lift K s).g.TokensOK) (hdom : LiftStepOK Q hf G (κ.lift K s) s t) :
    ∃ K₂, CallStepSkips s t K₂ ∧ ∃ c p,
      GRun (OwnStep A Q hf) (OtherStep A Q hf) c p (κ.lift K s) (κ.lift (K ++ K₂) t) := by
  obtain ⟨hdR, hdD, hdW, hdF⟩ := hdom
  cases h with
  | retain hr hn hi =>
    obtain ⟨hroots, hQ⟩ := hdR _ _ hr hi rfl
    obtain ⟨o, ho, hst⟩ := CallStep.liftRetainOp hr hn hi hd hl hroots hQ
    exact ⟨_, .inl ⟨_, _, o, ho, hi, fun _ => rfl, rfl⟩, _, _, GRun.one hst⟩
  | drop hh hT hdec =>
    obtain ⟨hL, hfr, hQd⟩ := hdD _ hh hdec rfl
    obtain ⟨L₂, hS, hrun⟩ := CallStep.liftDropOp hh hT hdec hd hl hL hfr hQd
    exact ⟨L₂, .inr (.inl ⟨_, hh, hdec, fun _ => rfl, hS⟩), _, _, hrun⟩
  | alloc hp _ hmx hA =>
    refine ⟨[], .inr (.inr (.inl ⟨rfl, by rw [hA.2.2.2.2.1], rfl⟩)), fun _ => 0, fun _ => 0, ?_⟩
    rw [List.append_nil]; exact GRun.one (CallStep.liftAllocOp hp hmx hA ht)
  | init hb h1 h2 hw =>
    refine ⟨[], .inr (.inr (.inl ⟨rfl, rfl, rfl⟩)), fun _ => 0, fun _ => 0, ?_⟩
    rw [List.append_nil]; exact GRun.one (CallStep.liftInitOp hb h1 h2 hw hl ht)
  | @publish p o hr ho h1 hah hz _ hle =>
    obtain ⟨hr0, hst⟩ := CallStep.liftPublishOp hr ho h1 hah hz hle hl ht
    refine ⟨[], .inr (.inr (.inr (.inl ⟨rfl, p, o, hr0, rfl, fun _ => rfl⟩))),
      fun q => o.2.refs.count q, single p, ?_⟩
    rw [List.append_nil]; exact GRun.one hst
  | @write a o o' rd' hh ho h1 h1' he hip _ _ hna hle hw hobj hz =>
    by_cases hc : o' ≠ o ∨ rd' ≠ s.bytes
    · obtain ⟨hQa, hso, hkeep, hutf⟩ := hdW a o o' hh ho h1 rfl rfl hc
      refine ⟨[], .inr (.inr (.inr (.inr (.inl ⟨rfl, a, o, o', ho, h1, rfl, fun _ => rfl⟩)))),
        fun q => o'.2.refs.count q - o.2.refs.count q, fun q => o.2.refs.count q - o'.2.refs.count q, ?_⟩
      rw [List.append_nil]
      exact GRun.one (CallStep.liftWriteOp hh ho h1 h1' he hip hna hle hw hobj hz hd hQa hso hkeep hutf)
    · simp only [ne_eq, not_or, Classical.not_not] at hc
      obtain ⟨rfl, rfl⟩ := hc
      have hset : s.view.heap.set a o' = s.view.heap := funext fun c => by
        rw [LeanHeap.set_apply]; split
        · rename_i e; subst e; exact ho.symm
        · rfl
      refine ⟨[], .inr (.inr (.inl ⟨rfl, hset, funext fun q => by simp⟩)), fun _ => 0, fun _ => 0,
        (GRun.done (κ.lift K s)).lift_end (by simp only [RunState.lift, hset]) rfl (fun q => by
          simp only [RunState.lift]; omega) (by simp [RunState.lift]) rfl rfl rfl rfl rfl
          (fun q => by simp [RunState.lift]) (fun _ => Iff.rfl) rfl⟩
  | @free a o _ _ hh ho h1 hk hfo =>
    obtain ⟨hQa, hso, hab⟩ := hdF _ _ hh ho h1 hfo rfl
    have hV := hfo
    obtain ⟨-, -, -, -, hV', -⟩ := hV
    refine ⟨[], .inr (.inr (.inr (.inr (.inr ⟨rfl, a, o, ho, h1, by rw [hV']; rfl,
      fun _ => rfl⟩)))), single a, fun q => o.2.refs.count q, ?_⟩
    rw [List.append_nil]; exact GRun.one (CallStep.liftFreeOp hh ho h1 hk hfo hd hl hQa hso hab)
  | freeRaw hb hw =>
    refine ⟨[], .inr (.inr (.inl ⟨rfl, rfl, rfl⟩)), fun _ => 0, fun _ => 0, ?_⟩
    rw [List.append_nil]; exact GRun.one (CallStep.liftFreeRawOp hb hw hl ht)
  | reserve hR =>
    refine ⟨[], .inr (.inr (.inl ⟨rfl, by rw [hR.2.2.2.2.1], rfl⟩)), fun _ => 0, fun _ => 0, ?_⟩
    rw [List.append_nil]; exact GRun.one (CallStep.liftReserveOp hR ht)
  | freeReserved hb hw =>
    refine ⟨[], .inr (.inr (.inl ⟨rfl, rfl, rfl⟩)), fun _ => 0, fun _ => 0, ?_⟩
    rw [List.append_nil]; exact GRun.one (CallStep.liftFreeReservedOp hb hw hl ht)

/-- **The domains of a run's operations**, from the state `s` with the
skips `K` recorded, along the states `tr`: each step's (`LiftStepOK`) at
the lifted state where it runs, for every ledger the steps before it
may record (`CallStepSkips` relates a step to its skips, not uniquely:
a drop's are a multiset). -/
def LiftRunOK (Q : Nat → Prop) (hf : Nat → Nat) (G : Nat → Prop) (κ : RunState) :
    List InFlight → CallState → List CallState → Prop
  | _, _, [] => True
  | K, s, t :: tr => LiftStepOK Q hf G (κ.lift K s) s t ∧
      ∀ K₂, CallStepSkips s t K₂ → LiftRunOK Q hf G κ (K ++ K₂) t tr

/-- **A legal run is a run of the call's own steps**, from a laid-out
lifted state of the discipline with well-formed tokens, each operation
in its domain where it runs (`LiftRunOK`): to the lifted last state,
the ledger gaining the skips the run records (`TraceSkips`). -/
theorem LegalRun.liftOwn {s u : CallState} {tr : List CallState} (h : LegalRun E G s tr u) :
    ∀ {K : List InFlight}, Discipline Q hf (κ.lift K s) → (κ.lift K s).Laid A hf →
      (κ.lift K s).g.TokensOK → LiftRunOK Q hf G κ K s tr →
      ∃ K₂, TraceSkips s tr K₂ ∧ ∃ c p,
        GRun (OwnStep A Q hf) (OtherStep A Q hf) c p (κ.lift K s) (κ.lift (K ++ K₂) u) := by
  induction h with
  | refl s => exact fun _ _ _ _ => ⟨[], .nil s, fun _ => 0, fun _ => 0, by rw [List.append_nil]; exact .done _⟩
  | step hs _ ih =>
    intro K hd hl ht hok
    obtain ⟨K₁, hk₁, c, p, hr₁⟩ := hs.liftOwn hd hl ht hok.1
    obtain ⟨K₂, hk₂, c', p', hr₂⟩ := ih (hr₁.call hd).1 (hr₁.laid hd hl) (hr₁.tokens hd hl ht)
      (hok.2 K₁ hk₁)
    refine ⟨K₁ ++ K₂, .cons hk₁ hk₂, fun q => c q + c' q, fun q => p q + p' q, ?_⟩
    rw [← List.append_assoc]; exact hr₁.append hr₂

/-- **A legal run from the call's entry is a run of its own steps from
the entry run state**: from `κ`, in the discipline, laid out, with
well-formed tokens, holding the arguments' references and no storage
token (the entry state the lift of the call's entry state with no skip
is, `RunState.lift_entry`), each operation in its domain where it runs
(`LiftRunOK`), to the lifted last state, the ledger `κ`'s followed by
the run's skips. -/
theorem LegalRun.liftOwn_entry {xs : List Nat} {tr : List CallState} {u : CallState}
    (h : LegalRun E G (CallState.entry xs κ.g.V κ.g.rd) tr u) (hd : Discipline Q hf κ)
    (hl : κ.Laid A hf) (ht : κ.g.TokensOK) (hm : κ.mine = argRefs xs) (hmt : ∀ b, ¬ κ.mineTok b)
    (hok : LiftRunOK Q hf G κ [] (CallState.entry xs κ.g.V κ.g.rd) tr) :
    ∃ K, TraceSkips (CallState.entry xs κ.g.V κ.g.rd) tr K ∧ ∃ c p,
      GRun (OwnStep A Q hf) (OtherStep A Q hf) c p κ (κ.lift K u) := by
  have he : κ.lift [] (CallState.entry xs κ.g.V κ.g.rd) = κ :=
    RunState.lift_entry hm (fun q => by have := hd.held_ge q; omega) hmt
  obtain ⟨K, hK, c, p, hr⟩ := h.liftOwn (Q := Q) (hf := hf) (κ := κ) (K := [])
    (by rw [he]; exact hd) (by rw [he]; exact hl) (by rw [he]; exact ht) hok
  rw [he, List.nil_append] at hr
  exact ⟨K, hK, c, p, hr⟩

end Run

end LeanObjectModel
