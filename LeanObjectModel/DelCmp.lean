/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.DelQuietBytes

/-!
# The comparison over interleaved runs (DEL-INTERLEAVED-CMP)

Not trusted (docs/TRUST.md, *Not trusted*): theorems only; no definition
of a step or a run changed.

One theorem, `SeqRD.cmp_landing`, gives on one walk of a sequenced
interleaved run (`SeqRD`) from the call's deletion start what the three
parts give separately:

- the frame (DEL-CMP-FRAME): each own loop edge is the call's loop step at
  the spine's cursor (`DelWalk.loop_at`, `DelWalk.loop_cursor`), the exit
  edge its exit at the cursor (`DelWalk.finish_at`, `DelWalk.finish_cursor`),
  and each other thread's edge its step (`OtherStepT`), its frame on the
  call's releases (`RelFrame`) and the edit it admits with the cursor after
  it (`DelWalk.env_at`);
- the account (DEL-CMP-ACCOUNT): `SeqRD.window_acct`'s conclusion, the cut
  invariants, the account at every cut over the erased spine, and the exit's
  frees and claims;
- the landing (DEL-CMP-QUIET): against each `.ok` outcome of the atomic
  drop at the split start, its deletion, its bytes (`DeletionBytes`) and its
  skips (`DropSkips`), and, where the walk reaches its exit and is quiet on
  the deletion's support for the counts, the counts' result
  (`DelWalk.quiet`), the ledger's rows about the support where it is quiet
  for the ledger too (`DelWalk.quiet_ledger`), and, for every byte set it is
  quiet on, the bytes off the freed storage (`DelWalk.quiet_bytes`) and the
  survivors' count words (`DelWalk.quiet_countWord`).

Every other thread's edge of the window is accounted for on the split
trace, by its step, its frame and an edit with the cursor after it; the
atomic side is one `.ok` outcome at the split start, with no placement among
the other threads' steps. The account is over the spine with its run
indices and edits erased, and two walks from one state over one trace, from
cursors holding the same root run, have equal erased accounts at every cut
(`DelWalk.account_erase`), so it depends on no run index; each edit
witnesses the deletion list's change and the cursor's move, and equal runs
can admit more than one; the cursor and frame facts are about the walk the
theorem gives. Where the walk reaches its exit and is quiet on the support
for the counts (`QuietCount`), the outcome is matched on: the frees, in
order, each entry lifetime ended at the exit; each survivor of the support,
which keeps its entry lifetime, with the landing's heap entry and block
membership; where it is also quiet for the ledger (`QuietLedger`), the
ledger's rows mentioning an address of the support, both sides filtered by
address (a row at a reused address of the support included), up to order;
and, for a byte set `R` it is quiet on (`QuietBytes`), the bytes of `R` off
the freed objects' entry extents and entry blocks, and the count word of
each survivor of the support whose four bytes are in `R`. Nothing else is
asserted (STATUS.md, DEL-INTERLEAVED-CMP, for the tests showing where more
fails).
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile}
variable {Ψ : RetPolicy} {Q₀ Q P : Nat → Prop} {tid : Nat} {hf : Nat → Nat}

/-! ## The edges of a walk -/

section Edges

variable {d : Bool} {i : Nat} {s : RunState} {tr : List RunStep} {sp : List DelEdge}

/-- The exit's index is the spine's cursor before it. -/
theorem DelWalk.finish_cursor (h : DelWalk A Ψ Q P tid hf d i s tr sp) :
    ∀ {k j : Nat}, sp[k]? = some (.finish j) → j = cursorOf i (sp.take k) := by
  induction h with
  | stop => intro k _ hk; simp at hk
  | finish =>
    intro k _ hk
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, DelEdge.finish.injEq] at hk
      subst hk
      simp [cursorOf]
    | succ k => simp at hk
  | loop _ _ ih =>
    intro k _ hk
    cases k with
    | zero => simp at hk
    | succ k => simpa [cursorOf, DelEdge.cursorStep] using ih (by simpa using hk)
  | env _ _ _ _ _ ih =>
    intro k _ hk
    cases k with
    | zero => simp at hk
    | succ k => simpa [cursorOf, DelEdge.cursorStep] using ih (by simpa using hk)

/-- **Another thread's edge of a walk** (not trusted): the spine's edge `k`
records another thread's step of the trace, between cuts `k` and `k + 1`
(`OtherStepT`), its frame on the call's releases (`RelFrame`) and an edit
the records' change admits (`DelsEdit.Apply`), with the cursor after it
the edit's image of the cursor before it. -/
theorem DelWalk.env_at (h : DelWalk A Ψ Q P tid hf d i s tr sp) :
    ∀ {k : Nat} {e : DelsEdit} {i₁ : Nat}, sp[k]? = some (.env e i₁) →
      ∃ c p : Nat → Nat, tr[k]? = some ⟨false, c, p, cutAt s tr (k + 1)⟩ ∧
        (∃ cw, OtherStepT A Ψ Q P tid cw hf c p (cutAt s tr k) (cutAt s tr (k + 1))) ∧
        RelFrame tid (cutAt s tr k) (cutAt s tr (k + 1)) ∧
        e.Apply (cutAt s tr k).g.dels (cutAt s tr (k + 1)).g.dels ∧
        e.cursor (cursorOf i (sp.take k)) = some i₁ := by
  induction h with
  | stop => intro k _ _ hk; simp at hk
  | finish => intro k _ _ hk; cases k <;> simp at hk
  | loop _ _ ih =>
    intro k _ _ hk
    cases k with
    | zero => simp at hk
    | succ k =>
      simpa [cutAt, RunStep.last, cursorOf, DelEdge.cursorStep] using ih (by simpa using hk)
  | env ho hr ha hc _ ih =>
    intro k _ _ hk
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, DelEdge.env.injEq] at hk
      obtain ⟨rfl, rfl⟩ := hk
      exact ⟨_, _, rfl, ho, hr, ha, hc⟩
    | succ k =>
      simpa [cutAt, RunStep.last, cursorOf, DelEdge.cursorStep] using ih (by simpa using hk)

end Edges

/-! ## The comparison -/

section Cmp

variable {a : Nat} {c p : Nat → Nat} {s s₁ : RunState}

/-- **The comparison over interleaved runs** (not trusted): a sequenced
run (`SeqRD`) of the call from an open release of `a` to its deletion start
(`h₀`) and on from there (`h₁`), other threads' steps interleaved, under
`SeqRD.window_acct`'s premises and the atomic drop in its domain at the
split start (`hpre`), has one walk (`DelWalk`, from cursor `0`) over a
prefix of the run, with its spine, the rest of the run from `idle` where the
walk reaches the exit, and, on that walk:

- **the frame**: each own loop edge is the call's loop step at the spine's
  cursor, the exit edge the call's exit at the cursor, and each other
  thread's edge a step of the trace (`OtherStepT`), its frame on the call's
  releases (`RelFrame`) and an edit with the cursor after it;
- **the account**: the cut invariant at every cut, at the deletion phase
  of the spine's cursor before the exit and at `idle` after it, the account
  (`AccountAt`) at every cut over the erased spine, and at the exit the
  frees, the root then each activated source, and the claims, up to order,
  the activations;
- **the landing**: against each `.ok` outcome `(VA, rdA)` of the atomic
  drop at the split start, its deletion of `F` to `HA`, its view, its bytes
  (`DeletionBytes`) and its skips `L₂` (`DropSkips`); where the walk
  reaches its exit and is quiet on the support (`quietT`) for the counts
  (`QuietCount`): the counts' result (`QuietCountResult`: the frees are
  `F`, the support's survivors keep their entry lifetimes with `VA`'s
  objects and blocks), where it is quiet for the ledger too
  (`QuietLedger`) the exit's rows about the support are, up to order, the
  start's followed by `L₂`'s, and for every byte set `R` it is quiet on
  (`QuietBytes`) the exit's bytes on `R` off the freed storage are `rdA`'s
  and each survivor of the support with its count word in `R` holds `VA`'s
  count there. -/
theorem SeqRD.cmp_landing {W : List Nat} {rcT : Int} {temp : Bool} {tr : List RunStep}
    {φₑ : PhaseRD}
    (h₀ : SeqRD A Ψ Q₀ Q P tid hf W (.base (.rel a rcT temp)) s [⟨true, c, p, s₁⟩] (.del a 0))
    (h₁ : SeqRD A Ψ Q₀ Q P tid hf (GRunS.endW W s [⟨true, c, p, s₁⟩]) (.del a 0) s₁ tr φₑ)
    (hQ₀ : ∀ a, Q₀ a → Q a) (hM : ∀ a, Q a → ¬ Q₀ a → 0 < hf a) (Ex : List RunStep → List Nat)
    (hbase : ∀ pre post c' p' u₁ ψ ψ₁,
      (⟨true, c, p, s₁⟩ :: tr : List RunStep) = pre ++ ⟨true, c', p', u₁⟩ :: post →
      OwnE_R A Ψ Q₀ Q tid hf (GRunS.endW W s pre) ψ c' p' (RunStep.last s pre) u₁ ψ₁ →
      OwnLayOb A hf (Ex pre) (Ex (pre ++ [⟨true, c', p', u₁⟩])) (RunStep.last s pre) u₁)
    (hdel : ∀ pre post c' p' u₁,
      (⟨true, c, p, s₁⟩ :: tr : List RunStep) = pre ++ ⟨true, c', p', u₁⟩ :: post →
      OwnDelEdge A tid c' p' (RunStep.last s pre) u₁ → Ex (pre ++ [⟨true, c', p', u₁⟩]) = Ex pre)
    (henv : ∀ pre post c' p' u₁,
      (⟨true, c, p, s₁⟩ :: tr : List RunStep) = pre ++ ⟨false, c', p', u₁⟩ :: post →
      Ex (pre ++ [⟨false, c', p', u₁⟩]) = Ex pre)
    (hcut : PhaseCut A Q P tid hf (Ex []) W (.base (.rel a rcT temp)) s)
    (hpre : DropPreGlobal A s.g.held (single a) s.g.L s.g.D a s.g.V s.g.rd) :
    OwnDelStart A tid a c p s s₁ ∧ s₁.g.dels[0]? = some ⟨some (a, 0), [], none⟩ ∧
      ∃ (d : Bool) (tr₁ tr₂ : List RunStep) (sp : List DelEdge), tr = tr₁ ++ tr₂ ∧
        DelWalk A Ψ Q P tid hf d 0 s₁ tr₁ sp ∧
        ((d = false ∧ tr₂ = []) ∨
          (d = true ∧ SeqRD A Ψ Q₀ Q P tid hf (GRunS.endW W s (⟨true, c, p, s₁⟩ :: tr₁)) (.base .idle)
            (RunStep.last s₁ tr₁) tr₂ φₑ)) ∧
        -- the frame
        (∀ k j act, sp[k]? = some (.loop j act) →
          j = cursorOf 0 (sp.take k) ∧ OwnDelLoop A tid j act (cutAt s₁ tr₁ k) (cutAt s₁ tr₁ (k + 1))) ∧
        (∀ k j, sp[k]? = some (.finish j) →
          j = cursorOf 0 (sp.take k) ∧ OwnDelFinish A tid j (cutAt s₁ tr₁ k) (cutAt s₁ tr₁ (k + 1))) ∧
        (∀ k e i₁, sp[k]? = some (.env e i₁) →
          ∃ c' p' : Nat → Nat, tr₁[k]? = some ⟨false, c', p', cutAt s₁ tr₁ (k + 1)⟩ ∧
            (∃ cw, OtherStepT A Ψ Q P tid cw hf c' p' (cutAt s₁ tr₁ k) (cutAt s₁ tr₁ (k + 1))) ∧
            RelFrame tid (cutAt s₁ tr₁ k) (cutAt s₁ tr₁ (k + 1)) ∧
            e.Apply (cutAt s₁ tr₁ k).g.dels (cutAt s₁ tr₁ (k + 1)).g.dels ∧
            e.cursor (cursorOf 0 (sp.take k)) = some i₁) ∧
        -- the account
        (∀ k ≤ tr₁.length, ∃ E W φ, PhaseCut A Q P tid hf E W φ (cutAt s₁ tr₁ k)) ∧
        (∀ k, (∀ e ∈ sp.take k, e.isFinish = false) →
          PhaseCut A Q P tid hf (Ex (⟨true, c, p, s₁⟩ :: tr₁.take k))
            (GRunS.endW W s (⟨true, c, p, s₁⟩ :: tr₁.take k)) (.del a (cursorOf 0 (sp.take k)))
            (cutAt s₁ tr₁ k)) ∧
        (d = true →
          PhaseCut A Q P tid hf (Ex (⟨true, c, p, s₁⟩ :: tr₁)) (GRunS.endW W s (⟨true, c, p, s₁⟩ :: tr₁))
            (.base .idle) (RunStep.last s₁ tr₁)) ∧
        (∀ k ≤ tr₁.length, AccountAt s₁ tr₁ a (sp.map DelEdge.erase) k) ∧
        (d = true →
          (spineActs (sp.map DelEdge.erase)).filterMap DelAct.freeOf? =
              a :: (spineActs (sp.map DelEdge.erase)).filterMap DelAct.activates? ∧
            ((spineActs (sp.map DelEdge.erase)).filterMap DelAct.claims?).Perm
              ((spineActs (sp.map DelEdge.erase)).filterMap DelAct.activates?)) ∧
        -- the landing
        (∀ (VA : AllocView) (rdA : ByteReader),
          DecRefCold a s.g.V s.g.rd (.ok (VA, rdA)) →
          ∃ (F : List Nat) (HA : LeanHeap) (L₂ : List InFlight),
            Deletion s.g.V.heap a F HA ∧
            VA = { s.g.V with heap := HA, blocks := s.g.V.blocks.filter fun b => b.1 ∉ F } ∧
            DeletionBytes s.g.V.blocks s.g.V.heap HA F s.g.rd rdA ∧
            DropSkips s.g.V.heap HA a L₂ ∧
            (d = true → QuietCount s₁ tr₁ sp (quietT s.g.V.heap F) →
              QuietCountResult s₁ tr₁ sp (quietT s.g.V.heap F) F VA ∧
              (QuietLedger s₁ tr₁ sp (quietT s.g.V.heap F) →
                ((RunStep.last s₁ tr₁).g.L.filter (InFlight.mentions (quietT s.g.V.heap F))).Perm
                  ((s.g.L ++ L₂).filter (InFlight.mentions (quietT s.g.V.heap F)))) ∧
              ∀ R : Nat → Prop, QuietBytes s₁ tr₁ sp R →
                (∀ x, R x → ¬ freedStore s.g.V.heap s.g.V.blocks F x →
                  (RunStep.last s₁ tr₁).g.rd x = rdA x) ∧
                ∀ x (o : Obj), quietT s.g.V.heap F x = true → HA x = some o → (∀ i < 4, R (x + i)) →
                  BytesAt (RunStep.last s₁ tr₁).g.rd x (rcBytes o.1.rc))) := by
  obtain ⟨hst, hr₀, d, tr₁, tr₂, sp, htr, hw, hend, hcuts, hdcut, hidle, hacc, hexit⟩ :=
    SeqRD.window_acct h₀ h₁ hQ₀ hM Ex hbase hdel henv hcut
  refine ⟨hst, hr₀, d, tr₁, tr₂, sp, htr, hw, hend,
    fun k j act hk => ⟨hw.loop_cursor hk, hw.loop_at hk⟩,
    fun k j hk => ⟨hw.finish_cursor hk, hw.finish_at hk⟩,
    fun k e i₁ hk => hw.env_at hk, hcuts, hdcut, hidle, hacc, hexit, fun VA rdA hcold => ?_⟩
  obtain ⟨o, ho, hrc⟩ : ∃ o : Obj, s.g.V.heap a = some o ∧ o.1.rc = -1 := by
    cases hst with
    | start _ obj rc => exact ⟨_, obj, rc⟩
  obtain ⟨L₂, hsk, -⟩ := hpre.decRefCold_skips (fun o' ho' => by
    rw [ho] at ho'; cases ho'; exact .inr (by rw [hrc]; decide)) hcold
  obtain ⟨o', ho', hm⟩ := hcold
  rw [ho] at ho'; cases ho'
  have h1 : decRefCold o.1.rc = none := by rw [hrc]; decide
  rw [h1] at hm
  obtain ⟨F, HA, hD, hVA, hDB⟩ := hm
  have hS : DropSkips s.g.V.heap HA a L₂ := by subst hVA; exact hsk
  refine ⟨F, HA, L₂, hD, hVA, hDB, hS, fun hd hq => ?_⟩
  subst hd
  subst hVA
  exact ⟨hw.quiet hst hpre hD hq, fun hl => hw.quiet_ledger hst hpre hD hS hq hl,
    fun R hb => ⟨hw.quiet_bytes hst hpre hD hDB hq hb,
      fun x o hxT hx hR => hw.quiet_countWord hst hpre hD hq hb hxT hx hR⟩⟩

end Cmp

end LeanObjectModel
