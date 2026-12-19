/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
/-
The call-in bridge for bodies with locals, relative to an invariant:
`C.CImplementsFrom L E (EnvClosed ∧ Inv)` from an `Exec` proof of the
body that reaches a return in some activation of the function (a block
binds its locals in the activation, `AllocLocals`) and re-establishes
`Inv` in the memory the return leaves.

`cImplements_of_exec` (`Bridge.lean`) proves `CImplements`, whose
invariant is `EnvClosed` alone. A body that declares a local cannot meet
it at lvcc 00d3b2ff: entering the local's block is undefined unless the
memory after the allocation has a consistent placement (`AllocLocals`,
`Step.blockUB`, VerifiedCCSpec/C/Step.lean:562, 1375), and an
arbitrary entry memory (`MInv`, `EnvClosed`) can record a placement
constraint (`Mem.constraints`) on the block the local will get that no
placement meets once it is allocated; `CallInTotal.safe` excuses only
the environment's placement fallback. `LffiBridge.Logic.ConsBelow`
(constraints about allocated blocks only) excludes those memories; it is
the `Inv` the examples use.
-/
import LffiBridge.Bridge

namespace LffiBridge

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Sem VerifiedCC.Logic

variable {L : Linked} {E : EnvSpec}

/-- **The return a body with locals reaches**: `RetOK`, in an activation
of the same function and unit as `a` (blocks bind their locals in it),
and with `Inv` of the memory once the scopes are freed. -/
def RetIn (Inv : Mem → Prop) (a : Act) (stk : List Frame) (n : Nat) (P : AbiVal → Mem → Prop) (st : State) : Prop :=
  ∃ (x : Int) (k : Cont) (a₁ : Act) (m : Mem), st = .ret (.int x) k a₁ stk m ∧ a₁.fn = a.fn ∧ a₁.unit = a.unit ∧
    MInv (m.freeAll k.scopes) ∧ (m.freeAll k.scopes).EnvClosed ∧ Inv (m.freeAll k.scopes) ∧
    P (abiInt n x) (m.freeAll k.scopes)

theorem not_retIn_wrong {Inv a stk n P} : ¬ RetIn Inv a stk n P .wrong := fun ⟨_, _, _, _, h, _⟩ => by cases h
theorem not_retIn_halted {Inv a stk n P} : ¬ RetIn Inv a stk n P .halted := fun ⟨_, _, _, _, h, _⟩ => by cases h
theorem not_retIn_trapped {Inv a stk n P} : ¬ RetIn Inv a stk n P .trapped := fun ⟨_, _, _, _, h, _⟩ => by cases h

theorem retFacts_of {a a₁ : Act} {n : Nat} (hf : RetFacts L a n) (h : a₁.fn = a.fn) : RetFacts L a₁ n := by
  unfold RetFacts; rw [h]; exact hf

/-- `body_cases`, for `RetIn`. -/
theorem body_cases_in {Inv : Mem → Prop} {log : List Event} {a : Act} {n : Nat} {stk : List Frame}
    {P : AbiVal → Mem → Prop} {s₀ : State} (hs : CallerStack stk) (hf : RetFacts L a n)
    (hE : Exec L E log (RetIn Inv a stk n P) s₀) {t c} (h : Star (openLTS L E) (s₀, log) t c) :
    (t = [] ∧ c.2 = log ∧ Exec L E log (RetIn Inv a stk n P) c.1) ∨
      ∃ (x : Int) (k : Cont) (m : Mem) (sn : Snapshot) (t' : List Event), t = .retOut (some (abiInt n x)) sn :: t' ∧
        MInv (m.freeAll k.scopes) ∧ (m.freeAll k.scopes).EnvClosed ∧ Inv (m.freeAll k.scopes) ∧
        P (abiInt n x) (m.freeAll k.scopes) ∧
        Star (openLTS L E) (.wait (recordEv stk (.retOut (some (abiInt n x)) sn)) (m.freeAll k.scopes),
          log ++ [.retOut (some (abiInt n x)) sn]) t' c := by
  rcases hE.star h with h' | ⟨c₁, -, hc₁, hq, hst⟩
  · exact .inl h'
  · obtain ⟨x, k, a₁, m, he, hfn, hun, hw, hc, hi, hp⟩ := hq
    cases hst with
    | refl => exact .inl ⟨rfl, hc₁, .done ⟨x, k, a₁, m, he, hfn, hun, hw, hc, hi, hp⟩⟩
    | @step _ c₂ _ l tr hstep hrest =>
      have h1 := hstep.1
      rw [he] at h1
      obtain ⟨sn, rfl, hs'⟩ := ret_step hs (retFacts_of hf hfn) hc h1
      have hc₂ : c₂ = (.wait (recordEv stk (.retOut (some (abiInt n x)) sn)) (m.freeAll k.scopes),
          log ++ [.retOut (some (abiInt n x)) sn]) := Prod.ext hs' (by rw [hstep.2, hc₁]; rfl)
      exact .inr ⟨x, k, m, sn, tr, rfl, hw, hc, hi, hp, hc₂ ▸ hrest⟩

/-- **What the bridge asks of a body, relative to `Inv`**: `BodyOK`,
from entries whose memory after the call's operations also satisfies
`Inv`, reaching `RetIn Inv`. -/
def BodyOKIn (Inv : Mem → Prop) (L : Linked) (E : EnvSpec) (spec : CallSpec) (u : Nat) (d : FunctionDecl)
    (body : FunctionBody) (n : Nat) : Prop :=
  ∀ (stk : List Frame) (m : Mem) (log : List Event) (fa : Nat) (args : List AbiVal) (ops : List EnvOp) (m₁ m₂ : Mem)
    (vs : List Val) (a' : Act) (m₃ : Mem) (bs : List BlockId), CallerStack stk → MInv m₁ → m₁.EnvClosed → Inv m₁ →
    m.EnvOps E.imageArea ops m₁ → spec.pre ⟨log, args, ops, m.envView⟩ →
    OfAbiList L.target (L.comps u) (L.enums u) m₁ (body.params.toList.map (·.incoming.ty.nonAtomic)) args m₂ vs →
    BindParams L (Act.start u d body) m₂ body.params.toList vs a' m₃ bs →
    Exec L E (log ++ [.callIn fa args ops])
      (RetIn Inv a' (recordEv stk (.callIn fa args ops)) n (PostOf spec ⟨log, args, ops, m.envView⟩))
      (.stmt body.body (.endBlock bs .stop) a' (recordEv stk (.callIn fa args ops)) m₃)

/-- `call_cases`, for `BodyOKIn`. -/
theorem call_cases_in {Inv : Mem → Prop} {spec : CallSpec} {sym : Sym} {u : Nat} {d : FunctionDecl}
    {body : FunctionBody} {n : Nat}
    (hdefs : L.funDefs sym = [(u, d, body)]) (hvol : hasVolParam body = false) (hf : RetFacts L (Act.start u d body) n)
    (hB : BodyOKIn Inv L E spec u d body n)
    {stk m log fa args ops} (hs : CallerStack stk) (hw : MInv m)
    (hinv : ∀ m₁, m.EnvOps E.imageArea ops m₁ → m₁.EnvClosed ∧ Inv m₁) (hsa : SymAddr L E m ops sym fa)
    (hp : spec.pre ⟨log, args, ops, m.envView⟩) (had : CallAdmits L E m fa args ops)
    {t c} (h : Star (openLTS L E) (.wait stk m, log) (.callIn fa args ops :: t) c) :
    (t = [] ∧ (c.1 = .envWrong ∨ c.1 = .wrong)) ∨
      ∃ a', RetFacts L a' n ∧
        ((t = [] ∧ c.2 = log ++ [.callIn fa args ops] ∧ Exec L E (log ++ [.callIn fa args ops])
          (RetIn Inv a' (recordEv stk (.callIn fa args ops)) n (PostOf spec ⟨log, args, ops, m.envView⟩)) c.1) ∨
        ∃ (x : Int) (k : Cont) (m' : Mem) (sn : Snapshot) (t' : List Event), t = .retOut (some (abiInt n x)) sn :: t' ∧
          MInv (m'.freeAll k.scopes) ∧ (m'.freeAll k.scopes).EnvClosed ∧ Inv (m'.freeAll k.scopes) ∧
          PostOf spec ⟨log, args, ops, m.envView⟩ (abiInt n x) (m'.freeAll k.scopes) ∧
          Star (openLTS L E) (.wait (recordEv (recordEv stk (.callIn fa args ops)) (.retOut (some (abiInt n x)) sn))
            (m'.freeAll k.scopes), log ++ [.callIn fa args ops] ++ [.retOut (some (abiInt n x)) sn]) t' c) := by
  obtain ⟨s₁, h1, hrest⟩ := wait_first h
  rcases entry_step hdefs hsa hvol had h1 with he | ⟨he, -⟩ | ⟨m₁, m₂, vs, a', m₃, bs, hops, hd, hb, he⟩
  · subst he; obtain ⟨rfl, rfl⟩ := dead_star hrest (.inr (.inl rfl)); exact .inl ⟨rfl, .inl rfl⟩
  · subst he; obtain ⟨rfl, rfl⟩ := dead_star hrest (.inr (.inr (.inr rfl))); exact .inl ⟨rfl, .inr rfl⟩
  · subst he
    have hw₁ := (VerifiedCC.Proof.CStep.envOps_pres hops hw).1
    have hE := hB stk m log fa args ops m₁ m₂ vs a' m₃ bs hs hw₁ (hinv _ hops).1 (hinv _ hops).2 hops hp hd hb
    obtain ⟨hfn, -⟩ := bindParams_act hb
    have hf' : RetFacts L a' n := by unfold RetFacts; rw [hfn]; exact hf
    exact .inr ⟨a', hf', body_cases_in (callerStack_recordEv hs _) hf' hE hrest⟩

/-- **The call-in bridge, relative to an invariant `Inv`.** For a
function `sym` with one definition `(u, d, body)` in `L`, no volatile
parameter, not `_Noreturn`, and an integer result of `n` bytes, a
`BodyOKIn Inv` proof of its body proves `CImplementsFrom` with the
invariant `EnvClosed ∧ Inv`: from every admitted entry whose memory
after the call's operations is closed and satisfies `Inv`, the call is
totally correct, and every return leaves a memory that is again closed
and satisfies `Inv` (the body makes no call out, so nothing yields). -/
theorem cImplementsFrom_of_exec {Inv : Mem → Prop} {spec : CallSpec} {sym : Sym} {u : Nat} {d : FunctionDecl}
    {body : FunctionBody} {n : Nat}
    (hdefs : L.funDefs sym = [(u, d, body)]) (hvol : hasVolParam body = false)
    (hf : RetFacts L (Act.start u d body) n) (hB : BodyOKIn Inv L E spec u d body n) :
    CImplementsFrom L E (fun m => m.EnvClosed ∧ Inv m) sym spec := by
  intro stk m log fa args ops hs hw hinv hsa _ hp had
  have cases := fun {t c} (h : Star (openLTS L E) (.wait stk m, log) (.callIn fa args ops :: t) c) =>
    call_cases_in hdefs hvol hf hB hs hw hinv hsa hp had h
  have hs' := callerStack_recordEv hs (.callIn fa args ops)
  have hK := VerifiedCC.Proof.CallSpec.keepsInv_envClosed (L := L) (E := E) stk m log fa args ops
  refine ⟨⟨?safe, ?noStuck, ?ret, ?halt, ?trap, ?total⟩, ?yield, ?kret⟩
  case safe =>
    intro t c₀ l c h hst ⟨t', ht, hin⟩ hub
    have hw' : c.1 = .wrong := by rcases c with ⟨s, _⟩; cases s <;> simp [openLTS] at hub; rfl
    cases t with
    | nil =>
      cases l with
      | none => simp at ht
      | some e =>
        simp only [List.nil_append, Option.toList_some, List.cons.injEq] at ht
        obtain ⟨rfl, rfl⟩ := ht
        have h1 := hst.1
        rcases wait_silent h rfl rfl with h0 | h0 <;> rw [h0] at h1
        · rcases entry_step hdefs hsa hvol had h1 with he | ⟨-, hfl, hn⟩ | ⟨_, _, _, _, _, _, -, -, -, he⟩
          · rw [hw'] at he; cases he
          · exact ⟨stk, m, _, ops, h0, rfl, rfl, hfl, hn⟩
          · rw [hw'] at he; cases he
        · exact (no_step_trapped h1).elim
    | cons x t₁ =>
      simp only [List.cons_append, List.cons.injEq] at ht
      obtain ⟨rfl, rfl⟩ := ht
      have h1 := hst.1
      rcases cases h with ⟨-, he | he⟩ | ⟨a', hf', ⟨-, hlog, hE⟩ | ⟨_, _, _, sn, t'', rfl, -⟩⟩
      · rw [he] at h1; exact (no_step_envWrong h1).elim
      · rw [he] at h1; exact (no_step_wrong h1).elim
      · rw [hlog] at h1
        by_cases hq : RetIn Inv a' (recordEv stk (.callIn fa args ops)) n
            (PostOf spec ⟨log, args, ops, m.envView⟩) c₀.1
        · obtain ⟨x, k, a₁, m', he, hfn, -, -, hc, -⟩ := hq
          rw [he] at h1
          obtain ⟨_, -, hs''⟩ := ret_step hs' (retFacts_of hf' hfn) hc h1
          rw [hw'] at hs''; cases hs''
        · cases hE with
          | done h => exact absurd h hq
          | step _ hl hn =>
            have := hl _ _ h1; subst this
            exact ((hn _ h1).not_wrong (by rw [hw']; exact not_retIn_wrong) hw').elim
      · exact absurd hin (by simpa using not_inCall_ret (t := t'' ++ l.toList))
  case noStuck =>
    intro t c h hin hst
    rcases cases h with ⟨-, he | he⟩ | ⟨a', hf', ⟨-, hlog, hE⟩ | ⟨_, _, _, _, _, rfl, -⟩⟩
    · exact hst.2.2.2.1 (by simp [openLTS, he])
    · exact hst.2.1 (by simp [openLTS, he])
    · by_cases hq : RetIn Inv a' (recordEv stk (.callIn fa args ops)) n
          (PostOf spec ⟨log, args, ops, m.envView⟩) c.1
      · obtain ⟨x, k, a₁, m', he, hfn, -, hw', hc, -⟩ := hq
        obtain ⟨l, s', hst'⟩ := ret_has_step (E := E) (log := c.2) (x := x) hs' (retFacts_of hf' hfn) hw' hc
        exact hst.2.2.2.2.2 l (s', c.2 ++ l.toList) ⟨by rw [he]; exact hst', rfl⟩
      · obtain ⟨s', hst'⟩ := exec_has_step hE hq
        exact hst.2.2.2.2.2 none (s', c.2) ⟨by rw [hlog]; exact hst', by simp⟩
    · exact absurd hin not_inCall_ret
  case ret =>
    intro t r sn c stk' m' h hd hc
    rcases cases h with ⟨ht, -⟩ | ⟨a', -, ⟨ht, -⟩ | ⟨x, k, m'', sn', t', ht, -, -, -, hpost, hrest⟩⟩
    · simp at ht
    · simp at ht
    · cases t with
      | nil =>
        have ht' : [Event.retOut r sn] = _ := ht
        simp only [List.cons.injEq, Event.retOut.injEq] at ht'
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := ht'
        rcases wait_silent hrest rfl rfl with h' | h' <;> rw [hc] at h'
        · cases h'; exact hpost _
        · cases h'
      | cons y t =>
        obtain ⟨rfl, -⟩ := List.cons.inj ht; simp [invDepth] at hd
  case halt =>
    intro t c h hin hc
    rcases cases h with ⟨-, he | he⟩ | ⟨a', -, ⟨-, -, hE⟩ | ⟨_, _, _, _, _, rfl, -⟩⟩
    · rw [hc] at he; cases he
    · rw [hc] at he; cases he
    · rw [hc] at hE
      obtain ⟨_, h'⟩ := exec_has_step hE not_retIn_halted
      exact (no_step_halted h').elim
    · exact absurd hin not_inCall_ret
  case trap =>
    intro t c h hin hc
    rcases cases h with ⟨-, he | he⟩ | ⟨a', -, ⟨-, -, hE⟩ | ⟨_, _, _, _, _, rfl, -⟩⟩
    · rw [hc] at he; cases he
    · rw [hc] at he; cases he
    · rw [hc] at hE
      obtain ⟨_, h'⟩ := exec_has_step hE not_retIn_trapped
      exact (no_step_trapped h').elim
    · exact absurd hin not_inCall_ret
  case total =>
    intro c₁ h x hin _
    rcases cases h with ⟨-, he | he⟩ | ⟨a', hf', ⟨-, hlog, hE⟩ | ⟨_, _, _, _, _, ht, -⟩⟩
    · have h0 := (x.steps 0).1; rw [x.start, he] at h0; exact no_step_envWrong h0
    · have h0 := (x.steps 0).1; rw [x.start, he] at h0; exact no_step_wrong h0
    · obtain ⟨j, hq, htr⟩ := exec_inf_silent x _ hE 0 (by rw [x.start, ← hlog]) x.traceUpTo_zero
      obtain ⟨y, k, a₁, m', he, hfn, -, -, hc, -⟩ := hq
      have hj := (x.steps j).1
      rw [he] at hj
      obtain ⟨sn, hl, -⟩ := ret_step hs' (retFacts_of hf' hfn) hc hj
      exact absurd (hin (j + 1)) (by rw [x.traceUpTo_succ, htr, hl]; exact not_inCall_ret)
    · simp at ht
  case yield =>
    -- No event inside the call yields: before the return there is none,
    -- and a `retOut` does not.
    intro t ev c stk' m' h hin hy hc
    refine ⟨hK.yield t ev c stk' m' h hin hy hc, ?_⟩
    rcases cases h with ⟨ht, -⟩ | ⟨a', -, ⟨ht, -⟩ | ⟨_, _, _, _, t', ht, -⟩⟩
    · simp at ht
    · simp at ht
    · cases t with
      | nil =>
        have ht' : [ev] = _ := ht
        simp only [List.cons.injEq] at ht'
        rw [ht'.1] at hy; exact hy.elim
      | cons y t =>
        obtain ⟨rfl, -⟩ := List.cons.inj ht; exact absurd hin not_inCall_ret
  case kret =>
    intro t r sn c stk' m' h hd hc
    refine ⟨hK.ret t r sn c stk' m' h hd hc, ?_⟩
    rcases cases h with ⟨ht, -⟩ | ⟨a', -, ⟨ht, -⟩ | ⟨x, k, m'', sn', t', ht, -, -, hi, -, hrest⟩⟩
    · simp at ht
    · simp at ht
    · cases t with
      | nil =>
        have ht' : [Event.retOut r sn] = _ := ht
        simp only [List.cons.injEq, Event.retOut.injEq] at ht'
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := ht'
        rcases wait_silent hrest rfl rfl with h' | h' <;> rw [hc] at h'
        · cases h'; exact hi
        · cases h'
      | cons y t =>
        obtain ⟨rfl, -⟩ := List.cons.inj ht; simp [invDepth] at hd

end LffiBridge
