/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.CallLiftI

/-!
# The lift among other threads with shared protected objects read (IRUN-BUILD-1)

`LiftAt` (trusted) asks that every object of `Q₀` the call reads be at
count 0, persistent. A shared object of `Q₀` that another thread
reaches can be read by the call after another thread's step at a
negative count: a get window's saved word put back into a ref the call
reads (`PendStep.getClose`), or another thread's `Ref.set` of a
reference it holds into one
(`tests/LeanObjectModelTests/IRunBuild.lean`). No restart is then at
`LiftAt`, though the call's operations are within their domains:
`LiftStepOK` asks of an object of `Q` only `rc ≤ 0` for a retain, a
positive count untouched by a drop, and none written or freed at count 1.

`LiftAtLe` and `IRestartsPLe` (trusted) are `LiftAt` and `IRestartsP`
with that clause at `rc ≤ 0`, the rest unchanged; `LiftAt.le` and
`IRestartsP.le` coerce the old forms. `IRun.iLiftsLe` is `IRun.iLiftsP`
from them, its domains from `LiftStepOK.of_entryLe`, what the call
reads of `Q₀` carried at `rc ≤ 0` along its operations
(`CallStep.keep_nonpos`); `IRun.iLiftsP_of_le` recovers `IRun.iLiftsP`.
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile} {Ψ : RetPolicy}

/-! ## A count kept at most 0 -/

/-- **A heap move of the runtime's count primitives keeps a count at
most 0 so** (`RCMove`): a persistent object is untouched, a
multi-threaded count stays negative. -/
theorem RCMove.nonpos {H H' : LeanHeap} {f : Nat → Prop} (hm : RCMove H H' f) {c : Nat} {o o' : Obj}
    (hc : H c = some o) (h0 : o.1.rc ≤ 0) (hc' : H' c = some o') : o'.1.rc ≤ 0 := by
  by_cases hz : o.1.rc = 0
  · have e := hm.2.1 c o hc hz
    rw [e, hc] at hc'; cases hc'; exact h0
  · have := ((hm.2.2 c o o' hc hc').2 (by omega)).1; omega

section Entry

variable {Q : Nat → Prop} {hf : Nat → Nat} {κ : RunState} {E : RuntimeEnv A} {G : Nat → Prop}

/-- **No operation of a call raises a count at most 0 above it**: a
retain or a drop is a heap move of the count primitives
(`IncRefN.rcMove`, `DecRef.rcMove`), a write or a free is of an object at
count 1, a publication at an address with no object, and the rest
change no object. -/
theorem CallStep.keep_nonpos {ext : Nat → Nat} {L K : List InFlight} {D : List Nat}
    {s t : CallState} (h : CallStep E G s t) (hC : CallGlobal ext L D s K) {c : Nat} {o o' : Obj}
    (hc : s.view.heap c = some o) (h0 : o.1.rc ≤ 0) (hc' : t.view.heap c = some o') :
    o'.1.rc ≤ 0 := by
  suffices H : t.view.heap c = s.view.heap c ∨ RCMove s.view.heap t.view.heap (fun _ => False) by
    rcases H with e | hm
    · rw [e, hc] at hc'; cases hc'; exact h0
    · exact hm.nonpos hc h0 hc'
  cases h with
  | @retain a n _ _ _ _ hi => exact .inr hi.rcMove
  | drop _ _ hd => exact .inr hd.rcMove
  | alloc _ _ _ ha =>
    obtain ⟨-, -, -, -, rfl, -⟩ := ha
    exact .inl rfl
  | init => exact .inl rfl
  | @publish p o₁ hraw =>
    have hcp : c ≠ p := fun e => by rw [e, hC.raw_free _ hraw] at hc; cases hc
    exact .inl (by simp [AllocView.publish, hcp])
  | @write a oa _ _ _ ha h1 =>
    have hca : c ≠ a := fun e => by subst e; rw [ha] at hc; cases hc; omega
    exact .inl (by simp [LeanHeap.set, hca])
  | @free a oa _ _ _ ha h1 _ hfo =>
    obtain ⟨_, _, -, -, rfl, -⟩ := hfo
    have hca : c ≠ a := fun e => by subst e; rw [ha] at hc; cases hc; omega
    exact .inl (by simp [AllocView.freeObj, LeanHeap.erase, hca])
  | freeRaw => exact .inl rfl
  | reserve hr =>
    obtain ⟨-, -, -, -, rfl, -⟩ := hr
    exact .inl rfl
  | freeReserved => exact .inl rfl

/-- **Each operation's domain from the conditions carried to it**, what
the call reads of `Q` at most at count 0 (`LiftStepOK.of_entry` with
its last premise at `rc ≤ 0`, all `LiftStepOK` uses of it): a retain of
an object of `Q` asks `rc ≤ 0`, a drop touches no object of `Q` at a
positive count, and none at count 1 is written or freed. -/
theorem LiftStepOK.of_entryLe {K : List InFlight} {s t : CallState}
    (hC : CallGlobal (fun q => κ.g.held q - κ.mine q) κ.g.L κ.g.D s K)
    (hR : CallReads G (fun q => κ.g.held q - κ.mine q) κ.g.L κ.g.D s)
    (hW : s.ReadsLaid A G [])
    (hroots : ∀ g, G g → 0 < hf g ∨ (∃ o, s.view.heap g = some o ∧ o.1.rc = 0) ∧ g ∉ κ.g.D)
    (hP : ∀ c, s.Reads G c → Q c → ∀ o, s.view.heap c = some o → o.1.rc ≤ 0) :
    LiftStepOK Q hf G (κ.lift K s) s t := by
  have held : ∀ {a}, 0 < s.held a → s.Reads G a := fun h => .root (.inl h)
  refine ⟨fun a n hr _ _ => ⟨fun q hq => (hroots q hq).imp (fun h => by omega) id,
      fun hq o ho => hP a hr hq o ho⟩,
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

end Entry

/-! ## The lift's conditions, what the call reads of `Q₀` at most at count 0 -/

/-- **The lift's conditions at a state, a shared protected object read**
(trusted, docs/TRUST.md): `LiftAt` with its `protect` clause at
`rc ≤ 0`, what the call reads in `Q` persistent or multi-threaded (a
shared object of the caller's another thread reaches, a window's saved
word put back or another thread's stored reference, included), its other
clauses `LiftAt`'s: the ledger premise (`CallReads`), every object at a
tracked count the call reaches allocator-backed and packable
(`DropStorage`), its globals rooted, and every count in range. -/
structure LiftAtLe (Q : Nat → Prop) (hf : Nat → Nat) (G : Nat → Prop) (σ : RunState) (s : CallState) :
    Prop where
  reads : CallReads G (fun q => σ.g.held q - σ.mine q) σ.g.L σ.g.D s
  storage : DropStorage s.view (fun q => 0 < s.held q ∨ G q)
  roots : ∀ g, G g → 0 < hf g ∨ (∃ o, s.view.heap g = some o ∧ o.1.rc = 0) ∧ g ∉ σ.g.D
  protect : ∀ c, s.Reads G c → Q c → ∀ o, s.view.heap c = some o → o.1.rc ≤ 0
  ranges : ∀ c o, s.view.heap c = some o → RcRange o.1.rc

/-- `LiftAt` gives `LiftAtLe`: a count 0 is at most 0. -/
theorem LiftAt.le {Q : Nat → Prop} {hf : Nat → Nat} {G : Nat → Prop} {σ : RunState} {s : CallState}
    (h : LiftAt Q hf G σ s) : LiftAtLe Q hf G σ s :=
  ⟨h.reads, h.storage, h.roots, fun c hc hq o ho => by have := h.protect c hc hq o ho; omega, h.ranges⟩

/-- **What the lift asks after each other threads' change, and at the
end, a shared protected object read** (trusted, docs/TRUST.md):
`IRestartsP` with `LiftAtLe` for `LiftAt` at each restart where an
operation of the call's follows, every other clause `IRestartsP`'s: after
an operation, for each record of skips it may leave, the rest at the
lift of `σ` to its next state; after an other threads' event, for every
step of theirs (`OtherStepP`, at `Q`) from `σ` to a state at its view and
bytes, of the discipline, laid out, with well-formed tokens and at the
call's state, the lift's conditions there (`LiftAtLe`, at `Q₀`) when an
operation follows, and the rest; at a mark, its domain (`MarkDom`) and,
at the end of every mark segment leaving its view and bytes, the same;
at a ref exchange, the ref outside `Q₀`, the call's globals rooted,
`RefSwapDom`, and at its lifted next state the same; `Fin` at the end. -/
def IRestartsPLe (A : AddrProfile) (Ψ : RetPolicy) (Q₀ Q P : Nat → Prop) (hf : Nat → Nat) (G : Nat → Prop)
    (Fin : RunState → CallState → Prop) : RunState → CallState → List CallEvent → Prop
  | σ, s, [] => Fin σ s
  | σ, s, .own t :: evs => ∀ K₂, CallStepSkips s t K₂ →
      DisciplineP Q P hf (σ.liftIn K₂ t (tokNext s.raw t.raw σ.g.raw) (tokNext s.resv t.resv σ.g.resv)) →
      (σ.liftIn K₂ t (tokNext s.raw t.raw σ.g.raw) (tokNext s.resv t.resv σ.g.resv)).Laid A hf →
      (σ.liftIn K₂ t (tokNext s.raw t.raw σ.g.raw) (tokNext s.resv t.resv σ.g.resv)).g.TokensOK →
      IRestartsPLe A Ψ Q₀ Q P hf G Fin
        (σ.liftIn K₂ t (tokNext s.raw t.raw σ.g.raw) (tokNext s.resv t.resv σ.g.resv)) t evs
  | σ, s, .env V rd :: evs => ∀ c p σ', OtherStepP A Ψ Q P hf c p σ σ' → σ'.g.V = V → σ'.g.rd = rd →
      DisciplineP Q P hf σ' → σ'.Laid A hf → σ'.g.TokensOK → σ'.At (s.withView V rd) →
        (∀ t evs', evs = .own t :: evs' → LiftAtLe Q₀ hf G σ' (s.withView V rd)) ∧
          IRestartsPLe A Ψ Q₀ Q P hf G Fin σ' (s.withView V rd) evs
  | σ, s, .mark w reqs V rd :: evs => MarkDom Q₀ σ.g.V.heap w ∧
      ∀ τ, MarkSegmentP A Ψ Q₀ Q P hf w reqs σ τ → τ.g.V = V → τ.g.rd = rd →
        DisciplineP Q P hf τ → τ.Laid A hf → τ.g.TokensOK → τ.At (s.withView V rd) →
          (∀ t evs', evs = .own t :: evs' → LiftAtLe Q₀ hf G τ (s.withView V rd)) ∧
            IRestartsPLe A Ψ Q₀ Q P hf G Fin τ (s.withView V rd) evs
  | σ, s, .refSwap k x t :: evs => ¬ Q₀ x ∧
      (∀ g, G g → 0 < hf g ∨ (∃ o, s.view.heap g = some o ∧ o.1.rc = 0) ∧ g ∉ σ.g.D) ∧
      RefSwapDom Ψ Q hf s.held σ k x t ∧
      (DisciplineP Q P hf (σ.liftIn [] t σ.g.raw σ.g.resv) → (σ.liftIn [] t σ.g.raw σ.g.resv).Laid A hf →
        (σ.liftIn [] t σ.g.raw σ.g.resv).g.TokensOK → (σ.liftIn [] t σ.g.raw σ.g.resv).At t →
          (∀ t' evs', evs = .own t' :: evs' → LiftAtLe Q₀ hf G (σ.liftIn [] t σ.g.raw σ.g.resv) t) ∧
            IRestartsPLe A Ψ Q₀ Q P hf G Fin (σ.liftIn [] t σ.g.raw σ.g.resv) t evs)

/-- `IRestartsPLe` with no slot of an object of `Q` written by the other
threads (`P = ⊥`). -/
abbrev IRestartsLe (A : AddrProfile) (Ψ : RetPolicy) (Q₀ Q : Nat → Prop) (hf : Nat → Nat) (G : Nat → Prop)
    (Fin : RunState → CallState → Prop) : RunState → CallState → List CallEvent → Prop :=
  IRestartsPLe A Ψ Q₀ Q (fun _ => False) hf G Fin

section Restart

variable {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {E : RuntimeEnv A} {G : Nat → Prop}
  {Fin : RunState → CallState → Prop}

/-- `IRestartsP` gives `IRestartsPLe`: each `LiftAt` it asks gives
`LiftAtLe` (`LiftAt.le`). -/
theorem IRestartsP.le {Pw : Nat → Prop} :
    ∀ {evs : List CallEvent} {σ : RunState} {s : CallState},
      IRestartsP A Ψ Q₀ Q Pw hf G Fin σ s evs → IRestartsPLe A Ψ Q₀ Q Pw hf G Fin σ s evs
  | [], _, _, h => h
  | .own _ :: _, _, _, h => by
    unfold IRestartsP at h; unfold IRestartsPLe
    exact fun K₂ hk hd hl ht => IRestartsP.le (h K₂ hk hd hl ht)
  | .env _ _ :: _, _, _, h => by
    unfold IRestartsP at h; unfold IRestartsPLe
    intro c p σ' hO hV hrd hd hl ht hA
    obtain ⟨h1, h2⟩ := h c p σ' hO hV hrd hd hl ht hA
    exact ⟨fun t evs' he => (h1 t evs' he).le, IRestartsP.le h2⟩
  | .mark _ _ _ _ :: _, _, _, h => by
    unfold IRestartsP at h; unfold IRestartsPLe
    refine ⟨h.1, fun τ hS hV hrd hd hl ht hA => ?_⟩
    obtain ⟨h1, h2⟩ := h.2 τ hS hV hrd hd hl ht hA
    exact ⟨fun t evs' he => (h1 t evs' he).le, IRestartsP.le h2⟩
  | .refSwap _ _ _ :: _, _, _, h => by
    unfold IRestartsP at h; unfold IRestartsPLe
    obtain ⟨hnQ, hroots, hdom, hk⟩ := h
    refine ⟨hnQ, hroots, hdom, fun hd hl ht hA => ?_⟩
    obtain ⟨h1, h2⟩ := hk hd hl ht hA
    exact ⟨fun t evs' he => (h1 t evs' he).le, IRestartsP.le h2⟩

/-- `LiftAtLe.readsLaidP`: what the call reads laid out, as
`LiftAt.readsLaidP`, which uses no `protect`. -/
theorem LiftAtLe.readsLaidP {Pw : Nat → Prop} {σ : RunState} {s : CallState} (hd : DisciplineP Q Pw hf σ)
    (hl : σ.Laid A hf) (ha : σ.At s) (h : LiftAtLe Q₀ hf G σ s) (hpk : ∀ b ∈ s.raw, Packable b.1) :
    s.ReadsLaid A G [] :=
  LiftAt.readsLaidP (Q₀ := fun _ => False) hd hl ha
    ⟨h.reads, h.storage, h.roots, fun _ _ hq => hq.elim, h.ranges⟩ hpk

/-- **A run among other threads' changes meets what the lift asks, a
shared protected object read**, from a lift `κ.liftIn K s R Rv` of its
state `s` under the lift's conditions carried there, what the call reads
of `Q₀` at most at count 0 (as `IRun.iLifts_inP`): each operation's
domain from them (`LiftStepOK.of_entryLe`), the conditions carried to
its lifted next state (`CallStep.keep_nonpos` for what it reads of
`Q₀`); after an other threads' change, a mark or a ref exchange,
restarted at the state it leaves with what `IRestartsPLe` asks there. -/
theorem IRun.iLiftsLe_in {Pw : Nat → Prop} (hQ₀ : ∀ a, Q₀ a → Q a) {s u : CallState} {evs : List CallEvent}
    (h : IRun E G s evs u) :
    ∀ {κ : RunState} {K : List InFlight} {R Rv : List (Nat × Nat)},
      ((∃ e ∈ evs, ∀ V rd, e ≠ CallEvent.env V rd) → κ.g.CallIdle) →
      (κ.liftIn K s R Rv).At s → DisciplineP Q Pw hf (κ.liftIn K s R Rv) →
      (κ.liftIn K s R Rv).g.TokensOK → ((∃ t, CallEvent.own t ∈ evs) → ∀ b ∈ s.raw, Packable b.1) →
      (∀ t evs', evs = .own t :: evs' →
        CallGlobal (fun q => κ.g.held q - κ.mine q) κ.g.L κ.g.D s K ∧
        CallReads G (fun q => κ.g.held q - κ.mine q) κ.g.L κ.g.D s ∧ s.ReadsLaid A G [] ∧
        (∀ g, G g → 0 < hf g ∨ (∃ o, s.view.heap g = some o ∧ o.1.rc = 0) ∧ g ∉ κ.g.D) ∧
        (∀ c, s.Reads G c → Q₀ c → ∀ o, s.view.heap c = some o → o.1.rc ≤ 0)) →
      IRestartsPLe A Ψ Q₀ Q Pw hf G Fin (κ.liftIn K s R Rv) s evs →
      ILiftsP A Ψ Q₀ Q Pw hf G Fin (κ.liftIn K s R Rv) s evs := by
  induction h with
  | nil s => intro κ K R Rv _ _ _ _ _ _ hI; exact hI
  | @own s t u evs hs _ ih =>
    intro κ K R Rv hidle hA hd ht _ hB hI
    obtain ⟨hC, hR, hW, hroots, hP⟩ := hB t evs rfl
    have hidle := hidle ⟨.own t, List.mem_cons_self, fun _ _ h => nomatch h⟩
    refine ⟨hidle, LiftStepOK.of_entryLe hC hR hW hroots hP, fun K₁ hk₁ hd₁ hl₁ ht₁ => ?_⟩
    have hnd := hs.nodup_next hA.raw hA.resv hA.nodup ht
    have hA₁ := hA.liftIn_next (K₂ := K₁) hnd
    have hI₁ := hI K₁ hk₁ hd₁ hl₁ ht₁
    have e : (κ.liftIn K s R Rv).liftIn K₁ t (tokNext s.raw t.raw (κ.liftIn K s R Rv).g.raw)
        (tokNext s.resv t.resv (κ.liftIn K s R Rv).g.resv) =
        κ.liftIn (K ++ K₁) t (tokNext s.raw t.raw R) (tokNext s.resv t.resv Rv) :=
      RunState.liftIn_liftIn _ _ _ _ _ _ _ _ _
    rw [e] at hd₁ ht₁ hA₁ hI₁ ⊢
    have hd₀ := hd.mono hQ₀
    obtain ⟨Kc, -, hC', hb⟩ := hs.callGlobal (G := G) (fun _ h => h)
      (StepLedgerOK.of_entryP hd₀ hC hR hroots) hC
    have hC₁ : CallGlobal (fun q => κ.g.held q - κ.mine q) κ.g.L κ.g.D t (K ++ K₁) :=
      { hC' with
        inv := hd₁.inv
        skips := UntrackedSkips.append (fun x hx => hC'.skips x (List.mem_append_left _ hx))
          (hk₁.untracked fun c o ho => (hC.objs c o ho).1) }
    have hkeep := fun {c o} (hc : s.view.heap c = some o) (h0 : o.1.rc = 0) =>
      hs.keep_persistent hC hc h0
    have hW₁ := hs.readsLaid hW hC hb
    refine ih (fun _ => hidle) hA₁ hd₁ ht₁ (fun _ => hW₁.raw_packable) (fun _ _ _ =>
      ⟨hC₁, CallReads.next hC (fun _ => Nat.le_refl _) hR hb (hs.keeps hC), hW₁,
        fun g hg => (hroots g hg).imp_right fun ⟨⟨o, ho, h0⟩, hD⟩ => ⟨hkeep ho h0, hD⟩,
        (fun x hx hq o' ho' => by
          rcases hb.1 x hx with hx' | hn
          · obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp (hd₀.present x hq)
            exact hs.keep_nonpos hC ho (hP x hx' hq o ho) ho'
          · have := hd₀.present x hq
            simp only [RunState.liftIn] at this; rw [hn] at this; cases this)⟩) hI₁
  | @env s u V rd evs _ ih =>
    intro κ K R Rv hidle hA hd ht hpk _ hI c p σ' hO hV hrd hd' hl' ht'
    have hA' : σ'.At (s.withView V rd) :=
      ⟨hV, hrd, by rw [hO.mine_eq]; exact hA.mine, by rw [hO.mineTok_eq]; exact hA.mineTok,
        fun b hb => (OtherStepP.tok_mem hO ((hA.mineTok b).mpr (List.mem_append_left _ hb))).1 (hA.raw b hb),
        fun b hb => (OtherStepP.tok_mem hO ((hA.mineTok b).mpr (List.mem_append_right _ hb))).2 (hA.resv b hb),
        hA.nodup⟩
    obtain ⟨hLA, hI'⟩ := hI c p σ' hO hV hrd hd' hl' ht' hA'
    have hidle' : (∃ e ∈ evs, ∀ V rd, e ≠ CallEvent.env V rd) → σ'.g.CallIdle := fun ⟨e, he, hne⟩ =>
      GState.callIdle_of_filter (by
        rw [hO.callMarks]
        exact List.filter_eq_nil_iff.mpr fun r hr => by
          simp [hidle ⟨e, List.mem_cons_of_mem _ he, hne⟩ r hr])
    have hpk' : (∃ t, CallEvent.own t ∈ evs) → ∀ b ∈ (s.withView V rd).raw, Packable b.1 :=
      fun ⟨t, ht⟩ => hpk ⟨t, List.mem_cons_of_mem _ ht⟩
    have e := hA'.eq_liftIn fun q => by have := hd'.held_ge q; omega
    have := ih (κ := σ') (K := []) (R := σ'.g.raw) (Rv := σ'.g.resv) hidle' (by rw [e]; exact hA')
      (by rw [e]; exact hd') (by rw [e]; exact ht') hpk' (fun t evs' he =>
        have hL := hLA t evs' he
        have hpk := hpk' ⟨t, by rw [he]; exact List.mem_cons_self⟩
        ⟨CallGlobal.of_atP hd' hl' ht' hA' hL.ranges, hL.reads, hL.readsLaidP hd' hl' hA' hpk, hL.roots,
          hL.protect⟩) (by rw [e]; exact hI')
    rwa [e] at this
  | @mark s u w reqs V rd evs _ _ _ _ _ _ ih =>
    intro κ K R Rv hidle hA _ _ hpk _ hI
    obtain ⟨hdom, hI⟩ := hI
    refine ⟨hidle ⟨_, List.mem_cons_self, fun _ _ h => nomatch h⟩, hdom, fun τ hS hV hrd hd' hl' ht' => ?_⟩
    have hA' : τ.At (s.withView V rd) := MarkSegmentP.at hS hA hV hrd
    obtain ⟨hLA, hI'⟩ := hI τ hS hV hrd hd' hl' ht' hA'
    have hidle' : (∃ e ∈ evs, ∀ V rd, e ≠ CallEvent.env V rd) → τ.g.CallIdle := fun _ => hS.2.1
    have hpk' : (∃ t, CallEvent.own t ∈ evs) → ∀ b ∈ (s.withView V rd).raw, Packable b.1 :=
      fun ⟨t, ht⟩ => hpk ⟨t, List.mem_cons_of_mem _ ht⟩
    have e := hA'.eq_liftIn fun q => by have := hd'.held_ge q; omega
    have := ih (κ := τ) (K := []) (R := τ.g.raw) (Rv := τ.g.resv) hidle' (by rw [e]; exact hA')
      (by rw [e]; exact hd') (by rw [e]; exact ht') hpk' (fun t evs' he =>
        have hL := hLA t evs' he
        have hpk := hpk' ⟨t, by rw [he]; exact List.mem_cons_self⟩
        ⟨CallGlobal.of_atP hd' hl' ht' hA' hL.ranges, hL.reads, hL.readsLaidP hd' hl' hA' hpk, hL.roots,
          hL.protect⟩) (by rw [e]; exact hI')
    rwa [e] at this
  | @refSwap s t u k x evs hs _ ih =>
    intro κ K R Rv hidle₀ hA hd _ hpk _ hI
    obtain ⟨hnQ, hroots, hdom, hk⟩ := hI
    have hidle : (κ.liftIn K s R Rv).g.CallIdle :=
      hidle₀ ⟨_, List.mem_cons_self, fun _ _ h => nomatch h⟩
    -- the exchanged ref is read, so reached by the call and off the deletion list
    have hrx : s.Reads G x := by obtain ⟨_, _, _, _, _, hx, -⟩ := hs; exact hx
    obtain ⟨hreach, hnD⟩ := hrx.callAccessible_of_disciplineP hd (by rw [hA.view]) (fun q hq =>
      hq.elim (fun h => .inl (by rw [hA.mine]; omega)) fun h' =>
        (hroots q h').imp (fun h => by omega) fun h => by rw [hA.view]; exact h)
    refine ⟨hidle, hnQ, hnD, hd.noStale hreach.visible, hreach, by rw [hA.mine]; exact hdom,
      fun hd' hl' ht' => ?_⟩
    obtain ⟨e1, e2⟩ := hs.lists
    have hA' := hA.liftIn_same e1 e2
    obtain ⟨hLA, hI'⟩ := hk hd' hl' ht' hA'
    have hidle' : (∃ e ∈ evs, ∀ V rd, e ≠ CallEvent.env V rd) →
        ((κ.liftIn K s R Rv).liftIn [] t (κ.liftIn K s R Rv).g.raw (κ.liftIn K s R Rv).g.resv).g.CallIdle :=
      fun _ => hidle
    have hpk' : (∃ t', CallEvent.own t' ∈ evs) → ∀ b ∈ t.raw, Packable b.1 :=
      fun ⟨t', ht'⟩ => by rw [e1]; exact hpk ⟨t', List.mem_cons_of_mem _ ht'⟩
    have e := hA'.eq_liftIn fun q => by have := hd'.held_ge q; omega
    have := ih (κ := (κ.liftIn K s R Rv).liftIn [] t (κ.liftIn K s R Rv).g.raw (κ.liftIn K s R Rv).g.resv)
      (K := []) (R := ((κ.liftIn K s R Rv).liftIn [] t (κ.liftIn K s R Rv).g.raw
        (κ.liftIn K s R Rv).g.resv).g.raw)
      (Rv := ((κ.liftIn K s R Rv).liftIn [] t (κ.liftIn K s R Rv).g.raw
        (κ.liftIn K s R Rv).g.resv).g.resv) hidle' (by rw [e]; exact hA')
      (by rw [e]; exact hd') (by rw [e]; exact ht') hpk' (fun t' evs' he =>
        have hL := hLA t' evs' he
        have hpk := hpk' ⟨t', by rw [he]; exact List.mem_cons_self⟩
        ⟨CallGlobal.of_atP hd' hl' ht' hA' hL.ranges, hL.reads, hL.readsLaidP hd' hl' hA' hpk, hL.roots,
          hL.protect⟩) (by rw [e]; exact hI')
    rwa [e] at this

/-- **A run among other threads' changes meets what the lift asks, a
shared protected object read** (IRUN-BUILD-1): `IRun.iLiftsP` with
`LiftAtLe` and `IRestartsPLe` for `LiftAt` and `IRestartsP`, what the
call reads of `Q₀` at each restart persistent or multi-threaded
(`IRun.iLiftsLe_in` from `σ`, its own anchor). -/
theorem IRun.iLiftsLe {Pw : Nat → Prop} (hQ₀ : ∀ a, Q₀ a → Q a) {s u : CallState} {evs : List CallEvent}
    (h : IRun E G s evs u) {σ : RunState} (ha : σ.At s) (hd : DisciplineP Q Pw hf σ) (hl : σ.Laid A hf)
    (ht : σ.g.TokensOK) (hidle : (∃ e ∈ evs, ∀ V rd, e ≠ CallEvent.env V rd) → σ.g.CallIdle)
    (hL : ∀ t evs', evs = .own t :: evs' → LiftAtLe Q₀ hf G σ s)
    (hpk : (∃ t, CallEvent.own t ∈ evs) → ∀ b ∈ s.raw, Packable b.1)
    (hI : IRestartsPLe A Ψ Q₀ Q Pw hf G Fin σ s evs) :
    ILiftsP A Ψ Q₀ Q Pw hf G Fin σ s evs := by
  have e := ha.eq_liftIn fun q => by have := hd.held_ge q; omega
  have := h.iLiftsLe_in (Ψ := Ψ) (Fin := Fin) hQ₀ (κ := σ) (K := []) (R := σ.g.raw) (Rv := σ.g.resv) hidle
    (by rw [e]; exact ha) (by rw [e]; exact hd) (by rw [e]; exact ht) hpk (fun t evs' he =>
      have hL := hL t evs' he
      have hpk := hpk ⟨t, by rw [he]; exact List.mem_cons_self⟩
      ⟨CallGlobal.of_atP hd hl ht ha hL.ranges, hL.reads, hL.readsLaidP hd hl ha hpk, hL.roots, hL.protect⟩)
    (by rw [e]; exact hI)
  rwa [e] at this

/-- `IRun.iLiftsLe` at `P = ⊥` (`ILifts`). -/
theorem IRun.iLiftsLe₀ (hQ₀ : ∀ a, Q₀ a → Q a) {s u : CallState} {evs : List CallEvent}
    (h : IRun E G s evs u) {σ : RunState} (ha : σ.At s) (hd : Discipline Q hf σ) (hl : σ.Laid A hf)
    (ht : σ.g.TokensOK) (hidle : (∃ e ∈ evs, ∀ V rd, e ≠ CallEvent.env V rd) → σ.g.CallIdle)
    (hL : ∀ t evs', evs = .own t :: evs' → LiftAtLe Q₀ hf G σ s)
    (hpk : (∃ t, CallEvent.own t ∈ evs) → ∀ b ∈ s.raw, Packable b.1)
    (hI : IRestartsLe A Ψ Q₀ Q hf G Fin σ s evs) :
    ILifts A Ψ Q₀ Q hf G Fin σ s evs :=
  IRun.iLiftsLe hQ₀ h ha hd hl ht hidle hL hpk hI

/-- **`IRun.iLiftsP` recovered** from `IRun.iLiftsLe`: its premises
coerced (`LiftAt.le`, `IRestartsP.le`). -/
theorem IRun.iLiftsP_of_le {Pw : Nat → Prop} (hQ₀ : ∀ a, Q₀ a → Q a) {s u : CallState}
    {evs : List CallEvent} (h : IRun E G s evs u) {σ : RunState} (ha : σ.At s) (hd : DisciplineP Q Pw hf σ)
    (hl : σ.Laid A hf) (ht : σ.g.TokensOK) (hidle : (∃ e ∈ evs, ∀ V rd, e ≠ CallEvent.env V rd) → σ.g.CallIdle)
    (hL : ∀ t evs', evs = .own t :: evs' → LiftAt Q₀ hf G σ s)
    (hpk : (∃ t, CallEvent.own t ∈ evs) → ∀ b ∈ s.raw, Packable b.1)
    (hI : IRestartsP A Ψ Q₀ Q Pw hf G Fin σ s evs) :
    ILiftsP A Ψ Q₀ Q Pw hf G Fin σ s evs :=
  IRun.iLiftsLe hQ₀ h ha hd hl ht hidle (fun t evs' he => (hL t evs' he).le) hpk hI.le

end Restart

end LeanObjectModel
