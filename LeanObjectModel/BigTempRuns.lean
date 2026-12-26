/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.BigTempLive
public import LeanObjectModel.OwnRuns

/-!
# The big-number contracts' runs among temporaries and other threads (milestone 5)

`OwnRuns.lean` realizes the big-number contracts as runs of the call's
own steps (`SharedBig.ownRun`, `BigResult.ownRun`), a temporary
reference not a step of theirs. Here those runs are placed in a labelled
run (`TempRun`, `BigTempLive.lean`): the call's temporary steps on an
argument `a` and other threads' steps around them. A contract's
run consumes no reference (`c = 0`), so each of its steps is a `TempRun`
step (`TempRun.ofGRun`), and leaves every object it produces no
reference to as it is (`OwnStep.heap_keep`): the call's holders, in
which it has stored temporaries before the contract, are carried through
it (the result, which the contract produces a reference to, is no
holder); no contract's run stores a temporary. Runs compose
(`TempRun.append`). So the run of a
big-number call at a live shared count, temporaries and other threads'
steps before and after the contract's steps, its result's `lean_inc`
among the contract's steps, is a labelled run, and at its end
(`TempRun.boundary`) the ledger is `L₀ ++ T`, `L₀` holding the contract's
entries (the result's increment's skips) and the other threads', and the
invariant holds exactly when with `T`'s residue `R` in its place: the
contract's ledger with the temporaries' skips that do not cancel
accounted. `R` is signed and the end is any prefix of the call's: a
`skippedInc` of a temporary still open counts in it as much as a
`skippedDrop` of a drop that skipped after its increment wrote (the
leaked-increment reading, `R` all `skippedDrop`s, is for a closed log
and needs the counts' history, which a labelled run supplies:
`TempRun.boundary_sign`, `BigTempSign.lean`). The
contract's own segment is uninterrupted here (`BigResult.ownRun`): other
threads' steps inside it are not covered, and the contract is not shown
to hold with them (another thread's increment of a shared result between
the scratch work and the return's retain changes the count the
contract's entry view fixes). `TempRun.ofGRun` and `TempRun.append`
compose segments each separately justified, and do not supply those
proofs; the corollaries below state the common shape, the temporaries
around the contract.
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile} {Ψ : RetPolicy} {Q : Nat → Prop} {hf : Nat → Nat} {a : Nat}

/-- Labelled runs compose, their logs concatenated, the holders and open
temporaries at the first's end those at the second's start. -/
theorem TempRun.append {s₀ s₁ s₂ : RunState} {S₀ S₁ S₂ : List Nat} {n₀ n₁ n₂ : Nat}
    {l l' : List (Bool × Int)}
    (h₁ : TempRun A Ψ Q hf a s₀ S₀ n₀ l S₁ n₁ s₁) (h₂ : TempRun A Ψ Q hf a s₁ S₁ n₁ l' S₂ n₂ s₂) :
    TempRun A Ψ Q hf a s₀ S₀ n₀ (l ++ l') S₂ n₂ s₂ := by
  induction h₂ with
  | done => simpa using h₁
  | inc _ hs hc hp ho hH hL ih => rw [← List.append_assoc]; exact .inc ih hs hc hp ho hH hL
  | dec _ hs hc hp ho hH hL ih => rw [← List.append_assoc]; exact .dec ih hs hc hp ho hH hL
  | own _ hs hc hfr ih => exact .own ih hs hc hfr
  | env _ hs ih => exact .env ih hs
  | store _ hs h0 h1 h2 h3 h4 h5 h6 h7 h8 hk h9 h10 ih =>
    exact .store ih hs h0 h1 h2 h3 h4 h5 h6 h7 h8 hk h9 h10
  | retire _ hs h1 h2 h3 h4 h5 h6 ih => exact .retire ih hs h1 h2 h3 h4 h5 h6
  | dropStored _ hs h1 h2 h3 h4 h5 hk h6 h7 h8 h9 ih =>
    rw [← List.append_assoc]; exact .dropStored ih hs h1 h2 h3 h4 h5 hk h6 h7 h8 h9

/-- **A run of the call's own steps and other threads' that consumes no
reference, and produces none to a holder, extends a labelled run**, its
log, holders and open temporaries unchanged: its own steps are the `own`
kind (none consumes a reference, so each leaves every object it
produces no reference to as it is, `OwnStep.heap_keep`: the holders
among them, which its own steps protect, `Q'`, so that none updates one
in place), the others `env`. -/
theorem TempRun.ofGRun {Q' : Nat → Prop} {c p : Nat → Nat} {s₀ s s' : RunState}
    {S₀ S : List Nat} {n₀ n : Nat} {log : List (Bool × Int)}
    (hQ : ∀ x, Q x → Q' x) (hS : ∀ q ∈ S, Q' q)
    (h : GRun (OwnStep A Ψ Q' hf) (OtherStep A Ψ Q hf) c p s s') (hc : ∀ y, c y = 0)
    (hp : ∀ q ∈ S, p q = 0)
    (h₀ : TempRun A Ψ Q hf a s₀ S₀ n₀ log S n s) : TempRun A Ψ Q hf a s₀ S₀ n₀ log S n s' := by
  induction h with
  | done => exact h₀
  | @own c₁ p₁ c' p' _ _ _ hs _ ih =>
    have hc₁ : ∀ y, c₁ y = 0 := fun y => by have := hc y; simp only at this; omega
    have hp₁ : ∀ q ∈ S, p₁ q = 0 := fun q hq => by have := hp q hq; simp only at this; omega
    exact ih (fun y => by have := hc y; simp only at this; omega)
      (fun q hq => by have := hp q hq; simp only at this; omega)
      (.own h₀ ((hs.mono hQ).monoM hQ) (hc₁ a) fun q hq =>
        ⟨hc₁ q, hp₁ q hq, hs.heap_keep hc₁ (hp₁ q hq) (hS q hq)⟩)
  | env hs _ ih => exact ih hc hp (.env h₀ hs)

/-- **`SharedBig` among temporaries and other threads**: after a
labelled run to `s`, the contract's run (`SharedBig.ownRun`, scratch and
the result's `lean_inc`) extends it, the log unchanged; the result's
increment's skips are in the ledger `L'` with the rest. -/
theorem SharedBig.tempRun {E : RuntimeEnv A} {s₀ s : RunState} {S₀ S : List Nat} {n₀ n : Nat}
    {log : List (Bool × Int)}
    {bytes : List UInt8} {share : List Nat} {r : Nat} {V' : AllocView} {rd' : ByteReader}
    (h₀ : TempRun A Ψ Q hf a s₀ S₀ n₀ log S n s) (hrS : r ∉ S)
    (h : SharedBig E bytes share s.g.V s.g.rd r V' rd')
    (hinv : s.g.Inv) (hidle : s.g.CallIdle)
    (hr : r ∉ s.g.D ∧ CountWordAt A s.g.V s.g.rd r ∧ s.g.V.CountApart r ∧ CallAccessible hf s r ∧
      (Q r → ∀ o, s.g.V.heap r = some o → o.1.rc ≤ 0)) :
    ∃ L', TempRun A Ψ Q hf a s₀ S₀ n₀ log S n
      ⟨⟨V', rd', fun q => s.g.held q + single r q, L', s.g.D, s.g.dels, s.g.raw, s.g.resv, s.g.marks, s.g.pend⟩,
        fun q => s.mine q + single r q, s.mineTok, s.hfTok, s.callWin⟩ := by
  obtain ⟨L', hrun⟩ := SharedBig.ownRun (Q := fun x => Q x ∨ x ∈ S) (hf := hf)
    (env := OtherStep A Ψ Q hf) s h hinv hidle
    ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, fun hq => hq.elim hr.2.2.2.2 fun hm => absurd hm hrS⟩
  exact ⟨L', TempRun.ofGRun (fun _ => .inl) (fun _ => .inr) hrun.anyM (fun _ => rfl)
    (fun q hq => single_ne fun e => hrS (e ▸ hq)) h₀⟩

/-- **`BigResult` among temporaries and other threads**: after a
labelled run to `s`, the contract's run (`BigResult.ownRun`) extends it,
the log unchanged. -/
theorem BigResult.tempRun {E : RuntimeEnv A} {small : Prop} [Decidable small] {w : Nat}
    {bytes : List UInt8} {share : List Nat} {s₀ s : RunState} {S₀ S : List Nat} {n₀ n : Nat}
    {log : List (Bool × Int)} {r : Nat}
    {V' : AllocView} {rd' : ByteReader} (h₀ : TempRun A Ψ Q hf a s₀ S₀ n₀ log S n s) (hrS : r ∉ S)
    (h : BigResult E small w bytes share s.g.V s.g.rd (.ok (r, V', rd')))
    (hE : NewBig E bytes s.g.V s.g.rd r V' rd' → ∀ o, V'.heap r = some o →
      Packable r ∧ o.extent ≤ mallocMax)
    (hinv : s.g.Inv) (hidle : s.g.CallIdle) (ht : s.g.TokensOK) (hext : ∀ c oc, s.g.V.heap c = some oc → 8 ≤ oc.extent)
    (hsh : SharedBig E bytes share s.g.V s.g.rd r V' rd' → r ∉ s.g.D ∧ CountWordAt A s.g.V s.g.rd r ∧
      s.g.V.CountApart r ∧ CallAccessible hf s r ∧ (Q r → ∀ o, s.g.V.heap r = some o → o.1.rc ≤ 0)) :
    ∃ (p : Nat → Nat) (L' : List InFlight) (mt : Nat × Nat → Prop),
      (small → r = w ∧ p = fun _ => 0) ∧ (¬ small → p = single r) ∧
      TempRun A Ψ Q hf a s₀ S₀ n₀ log S n
        ⟨⟨V', rd', fun q => s.g.held q + p q, L', s.g.D, s.g.dels, s.g.raw, s.g.resv, s.g.marks, s.g.pend⟩,
          fun q => s.mine q + p q, mt, s.hfTok, s.callWin⟩ := by
  obtain ⟨p, L', mt, h1, h2, -, -, hrun⟩ :=
    BigResult.ownRun (Q := fun x => Q x ∨ x ∈ S) (hf := hf) (env := OtherStep A Ψ Q hf) s h hE
      hinv hidle ht hext fun hb => let hr := hsh hb
        ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, fun hq => hq.elim hr.2.2.2.2 fun hm => absurd hm hrS⟩
  refine ⟨p, L', mt, h1, h2, TempRun.ofGRun (fun _ => .inl) (fun _ => .inr) hrun.anyM (fun _ => rfl)
    (fun q hq => ?_) h₀⟩
  by_cases hs : small
  · rw [(h1 hs).2]
  · rw [h2 hs]; exact single_ne fun e => hrS (e ▸ hq)

/-- **A big-number result at a live shared count, its temporaries'
residue accounted**: temporaries and other threads' steps to `s`, the
result's contract (`BigResult`) to its end state `s₁`, then any
temporaries and other threads' steps to `s₂`, from a state of the
ownership discipline, `a` protected, the whole log a `TempWord`. At `s₂`
the ledger is `L₀ ++ T`, `L₀` holding the contract's entries (the
result's increment's skips) and the other threads', and the invariant
holds exactly when with `T`'s residue `R` in its place: the skipped drops
beyond the skipped increments (the increments leaked to the sticky-drop
band) or the reverse (`TempRun.boundary`). It is a ledger statement:
`s₂` is any later state of the labelled run (a prefix of the call's when
temporaries are still open), and the suffix's own steps may act on the
result as on anything but `a`. -/
theorem BigResult.tempBoundary {E : RuntimeEnv A} {small : Prop} [Decidable small] {w : Nat}
    {bytes : List UInt8} {share : List Nat} {s₀ s : RunState} {S : List Nat} {n : Nat}
    {l₁ : List (Bool × Int)} {r : Nat}
    {V' : AllocView} {rd' : ByteReader} (hd : Discipline Q hf s₀) (hQ : Q a)
    (h₀ : TempRun A Ψ Q hf a s₀ [] 0 l₁ S n s) (hrS : r ∉ S)
    (h : BigResult E small w bytes share s.g.V s.g.rd (.ok (r, V', rd')))
    (hE : NewBig E bytes s.g.V s.g.rd r V' rd' → ∀ o, V'.heap r = some o →
      Packable r ∧ o.extent ≤ mallocMax)
    (hinv : s.g.Inv) (hidle : s.g.CallIdle) (ht : s.g.TokensOK) (hext : ∀ c oc, s.g.V.heap c = some oc → 8 ≤ oc.extent)
    (hsh : SharedBig E bytes share s.g.V s.g.rd r V' rd' → r ∉ s.g.D ∧ CountWordAt A s.g.V s.g.rd r ∧
      s.g.V.CountApart r ∧ CallAccessible hf s r ∧ (Q r → ∀ o, s.g.V.heap r = some o → o.1.rc ≤ 0)) :
    ∃ (p : Nat → Nat) (L' : List InFlight) (mt : Nat × Nat → Prop),
      (small → r = w ∧ p = fun _ => 0) ∧ (¬ small → p = single r) ∧
      let s₁ : RunState := ⟨⟨V', rd', fun q => s.g.held q + p q, L', s.g.D, s.g.dels, s.g.raw, s.g.resv, s.g.marks, s.g.pend⟩,
        fun q => s.mine q + p q, mt, s.hfTok, s.callWin⟩
      TempRun A Ψ Q hf a s₀ [] 0 l₁ S n s₁ ∧
      ∀ (s₂ : RunState) (S₂ : List Nat) (n₂ : Nat) (l₂ : List (Bool × Int)),
        TempRun A Ψ Q hf a s₁ S n l₂ S₂ n₂ s₂ →
        TempWord ((l₁ ++ l₂).map Prod.fst) →
        ∃ L₀, s₂.g.L.Perm (L₀ ++ tempLogSkips a (l₁ ++ l₂)) ∧
          let i := (tempLogSkips a (l₁ ++ l₂)).count (.skippedInc a)
          let d := (tempLogSkips a (l₁ ++ l₂)).count (.skippedDrop a)
          let R := List.replicate (i - min i d) (InFlight.skippedInc a) ++
            List.replicate (d - min i d) (InFlight.skippedDrop a)
          (s₂.g.Inv ↔ GlobalInv s₂.g.V s₂.g.held (L₀ ++ R) s₂.g.D) ∧
          (∀ S, Headroom s₂.g.V.heap s₂.g.L s₂.g.D S → Headroom s₂.g.V.heap (L₀ ++ R) s₂.g.D S) ∧
          (∀ b, DropLedgerOK s₂.g.L s₂.g.V.heap b → DropLedgerOK (L₀ ++ R) s₂.g.V.heap b) ∧
          ledgerAt R a = (d : Int) - i := by
  obtain ⟨p, L', mt, h1, h2, h₁⟩ := BigResult.tempRun h₀ hrS h hE hinv hidle ht hext hsh
  exact ⟨p, L', mt, h1, h2, h₁, fun s₂ S₂ n₂ l₂ h₂ hw => (h₁.append h₂).boundary hd hQ hw⟩

end LeanObjectModel
