/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.CallSummary

/-!
# Nested calls under the operation rules (their second stage)

A call the code makes directly to other code that obeys the rules, once
it has the callee's argument tokens in hand, needs no rule of its own:
the callee's legal run, from the callee's entry, with the caller's
other tokens, raw blocks and reserved blocks carried alongside (`CallState.lift`), is a
legal run of the caller (`LegalRun.lift`). This lifts the code's run
only: an application through `lean_apply_*` also consumes and releases
the closure (`ReleaseClosure`), whose projection onto the rules (a
`free`, or the captures' retains and a `drop`) is not derived here. So a caller that passes the callee one reference per
occurrence of each non-scalar argument word, from the tokens it holds,
reaches by a legal run the state the callee returns, holding its other
tokens and the result's (`CallPost.nest`); an abort of the callee is
the end of a legal prefix of the caller (`CallPost.nest_abort`).

Nothing here is trusted: it is a consequence of the rules' shape.
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile}

/-- A callee's state seen from its caller: the caller's other tokens
`rest`, raw blocks `rraw` and reserved blocks `rresv` alongside the
callee's. -/
def CallState.lift (rest : Nat → Nat) (rraw rresv : List (Nat × Nat)) (s : CallState) : CallState :=
  ⟨s.view, s.bytes, fun q => rest q + s.held q, s.raw ++ rraw, s.resv ++ rresv⟩

theorem CallStep.cast {E : RuntimeEnv A} {G : Nat → Prop} {s t t' : CallState} (h : CallStep E G s t)
    (e : t = t') : CallStep E G s t' := e ▸ h

/-- Every operation of the callee is one of the caller's, with more
globals readable. -/
theorem CallStep.lift {E : RuntimeEnv A} {G G' : Nat → Prop} (hG : ∀ q, G q → G' q) {s s' : CallState}
    (h : CallStep E G s s') (rest : Nat → Nat) (rraw rresv : List (Nat × Nat)) :
    CallStep E G' (s.lift rest rraw rresv) (s'.lift rest rraw rresv) := by
  cases h with
  | retain hr hn hi =>
    refine (CallStep.retain (s := s.lift rest rraw rresv)
      (hr.mono_roots fun q hq => hq.imp (fun h => by simp only [CallState.lift]; omega) (hG q)) hn hi).cast ?_
    simp only [CallState.lift, CallState.mk.injEq, true_and, and_true]
    funext q; omega
  | drop hh hT hd =>
    refine (CallStep.drop (s := s.lift rest rraw rresv) (by simp only [CallState.lift]; omega) hT hd).cast ?_
    simp only [CallState.lift, CallState.mk.injEq, true_and, and_true]
    funext q; split <;> subst_vars <;> omega
  | alloc hp hn hm hA => exact .alloc hp hn hm hA
  | init hb hq hm hw => exact .init (List.mem_append_left _ hb) hq hm hw
  | publish hr ho h1 hh hz hnt hle =>
    refine (CallStep.publish (s := s.lift rest rraw rresv) (List.mem_append_left _ hr) ho h1 hh hz hnt
      fun q => by have := hle q; simp only [CallState.lift]; omega).cast ?_
    simp only [CallState.lift, CallState.mk.injEq, true_and, List.erase_append_left _ hr, and_true]
    funext q; have := hle q; omega
  | write hh ha h1 h1' he hip hab hnt hself hle hw ho' hz hu =>
    refine (CallStep.write (s := s.lift rest rraw rresv) (by simp only [CallState.lift]; omega) ha h1 h1' he
      hip hab hnt hself (fun q => by have := hle q; simp only [CallState.lift]; omega) hw ho' hz hu).cast ?_
    simp only [CallState.lift, CallState.mk.injEq, true_and, and_true]
    funext q; have := hle q; omega
  | free hh ha h1 hk hf =>
    refine (CallStep.free (s := s.lift rest rraw rresv) (by simp only [CallState.lift]; omega) ha h1 hk
      hf).cast ?_
    simp only [CallState.lift, CallState.mk.injEq, true_and, and_true]
    funext q; split <;> subst_vars <;> omega
  | freeRaw hb hw =>
    refine (CallStep.freeRaw (s := s.lift rest rraw rresv) (List.mem_append_left _ hb) hw).cast ?_
    simp only [CallState.lift, List.erase_append_left _ hb]
  | reserve h => exact .reserve h
  | freeReserved hb hw =>
    refine (CallStep.freeReserved (s := s.lift rest rraw rresv) (List.mem_append_left _ hb) hw).cast ?_
    simp only [CallState.lift, List.erase_append_left _ hb]

/-- A callee's legal run is a legal run of its caller. -/
theorem LegalRun.lift {E : RuntimeEnv A} {G G' : Nat → Prop} (hG : ∀ q, G q → G' q)
    {s s' : CallState} {tr : List CallState} (h : LegalRun E G s tr s') (rest : Nat → Nat)
    (rraw rresv : List (Nat × Nat)) :
    LegalRun E G' (s.lift rest rraw rresv) (tr.map (CallState.lift rest rraw rresv)) (s'.lift rest rraw rresv) := by
  induction h with
  | refl => exact .refl _
  | step hs _ ih => exact .step (hs.lift hG rest rraw rresv) ih

/-- The caller's state is the lift of the callee's entry state, when the
caller holds the arguments' references. -/
theorem CallState.entry_lift {s : CallState} {args : List Nat} (hle : ∀ q, argRefs args q ≤ s.held q) :
    (CallState.entry args s.view s.bytes).lift (fun q => s.held q - argRefs args q) s.raw s.resv = s := by
  obtain ⟨V, rd, held, raw, resv⟩ := s
  simp only [CallState.lift, CallState.entry, List.nil_append, CallState.mk.injEq, true_and, and_true]
  funext q; have := hle q; simp only at this; omega

/-- **A nested call** (the operation rules' second stage): a caller holding a
reference per occurrence of each non-scalar argument word calls code
that returns `r` under the rules; its run, from the caller's state, is
a legal run of the caller to the returned state, the arguments'
references spent and the result's held, through the callee's observed
states lifted (`CallState.lift`). -/
theorem CallPost.nest {E : RuntimeEnv A} {G G' : Nat → Prop} {P : CallPolicy} (hG : ∀ q, G q → G' q)
    {s : CallState} {args : List Nat} {obs : CallObs} {r : Nat} {V' : AllocView} {rd' : ByteReader}
    (hle : ∀ q, argRefs args q ≤ s.held q)
    (h : CallPost E G P args s.view s.bytes obs (.ok (r, V', rd'))) :
    LegalRun E G' s (obs.states.map (CallState.lift (fun q => s.held q - argRefs args q) s.raw s.resv))
      ⟨V', rd', fun q => s.held q - argRefs args q + resultRefs r q, s.raw, s.resv⟩ := by
  obtain ⟨-, -, t, hrun, hv, hb, hh, hr, hs⟩ := h
  have := hrun.lift hG (fun q => s.held q - argRefs args q) s.raw s.resv
  rw [CallState.entry_lift hle] at this
  have e : t.lift (fun q => s.held q - argRefs args q) s.raw s.resv =
      ⟨V', rd', fun q => s.held q - argRefs args q + resultRefs r q, s.raw, s.resv⟩ := by
    simp only [CallState.lift, hv, hb, hh, hr, hs, List.nil_append]
  exact e ▸ this

/-- An abort of a nested call ends a legal prefix of the caller: the
callee's observed states lifted, ending at the lift of the state its
run reached. -/
theorem CallPost.nest_abort {E : RuntimeEnv A} {G G' : Nat → Prop} {P : CallPolicy}
    (hG : ∀ q, G q → G' q) {s : CallState} {args : List Nat} {obs : CallObs}
    (hle : ∀ q, argRefs args q ≤ s.held q) (h : CallPost E G P args s.view s.bytes obs .abort) :
    ∃ t, LegalRun E G (CallState.entry args s.view s.bytes) obs.states t ∧
      LegalRun E G' s (obs.states.map (CallState.lift (fun q => s.held q - argRefs args q) s.raw s.resv))
        (t.lift (fun q => s.held q - argRefs args q) s.raw s.resv) := by
  obtain ⟨⟨t, hrun⟩, -⟩ := h
  have := hrun.lift hG (fun q => s.held q - argRefs args q) s.raw s.resv
  rw [CallState.entry_lift hle] at this
  exact ⟨t, hrun, this⟩

/-! ## Nested calls with marks (SEQMARK)

The same for a callee observed as events: its own operations, marks and
ref exchanges, and other threads' changes, each as the caller's. -/

/-- A callee's event seen from its caller: its states lifted
(`CallState.lift`); a change of view and bytes, other threads' or a
mark's, as it is. -/
def CallEvent.lift (rest : Nat → Nat) (rraw rresv : List (Nat × Nat)) : CallEvent → CallEvent
  | .own t => .own (t.lift rest rraw rresv)
  | .env V rd => .env V rd
  | .mark w reqs V rd => .mark w reqs V rd
  | .refSwap k x t => .refSwap k x (t.lift rest rraw rresv)

theorem CallState.lift_withView (rest : Nat → Nat) (rraw rresv : List (Nat × Nat)) (s : CallState)
    (V : AllocView) (rd : ByteReader) :
    (s.withView V rd).lift rest rraw rresv = (s.lift rest rraw rresv).withView V rd := rfl

theorem CallEvent.next_lift (rest : Nat → Nat) (rraw rresv : List (Nat × Nat)) (s : CallState)
    (e : CallEvent) :
    (e.lift rest rraw rresv).next (s.lift rest rraw rresv) = (e.next s).lift rest rraw rresv := by
  cases e <;> rfl

/-- The lifted events' states are the callee's lifted. -/
theorem CallEvent.states_lift (rest : Nat → Nat) (rraw rresv : List (Nat × Nat)) (s : CallState)
    (evs : List CallEvent) :
    CallEvent.states (s.lift rest rraw rresv) (evs.map (CallEvent.lift rest rraw rresv)) =
      (CallEvent.states s evs).map (CallState.lift rest rraw rresv) := by
  induction evs generalizing s with
  | nil => rfl
  | cons e evs ih => simp only [List.map_cons, CallEvent.states, CallEvent.next_lift, ih]

/-- A callee's mark's growth requests and blocks granted are the
caller's: the events' requests are kept by the lift. -/
theorem CallEvent.requests_lift (rest : Nat → Nat) (rraw rresv : List (Nat × Nat)) (s : CallState)
    (evs : List CallEvent) :
    CallEvent.requests (s.lift rest rraw rresv) (evs.map (CallEvent.lift rest rraw rresv)) =
      CallEvent.requests s evs := by
  induction evs generalizing s with
  | nil => rfl
  | cons e evs ih =>
    simp only [List.map_cons, CallEvent.requests, CallEvent.next_lift, ih]
    congr 1
    cases e with
    | own t =>
      simp only [CallEvent.lift, CallEvent.request, CallState.grant, CallState.lift, List.length_append]
      cases ht : t.raw with
      | nil => simp only [List.nil_append, List.length_nil]; simp; omega
      | cons b l =>
        by_cases hc : l = s.raw
        · subst hc
          have h1 : s.raw.length + 1 + rraw.length = s.raw.length + rraw.length + 1 := by omega
          simp [h1]
        · have hc' : l ++ rraw ≠ s.raw ++ rraw := fun e => hc (List.append_cancel_right e)
          simp [hc, hc']
    | _ => rfl

/-- A callee's ref exchange is one of its caller's, with more globals
readable. -/
theorem RefSwapEffect.lift {G G' : Nat → Prop} (hG : ∀ q, G q → G' q) {k : RefOp} {s t : CallState}
    {x : Nat} (h : RefSwapEffect A G k s x t) (rest : Nat → Nat) (rraw rresv : List (Nat × Nat)) :
    RefSwapEffect A G' k (s.lift rest rraw rresv) x (t.lift rest rraw rresv) := by
  obtain ⟨o, size, v, v', rd', hr, ho, hb, hvw, hpath, hle, hw, hat, rfl⟩ := h
  refine ⟨o, size, v, v', rd', hr.mono_roots fun q hq => hq.imp
    (fun h => by simp only [CallState.lift]; omega) (hG q), ho, hb, hvw, hpath,
    fun q => by have := hle q; simp only [CallState.lift]; omega, hw, hat, ?_⟩
  simp only [CallState.lift, CallState.mk.injEq, true_and, and_true]
  funext q; have := hle q; omega

/-- **A callee's run among other threads' changes is its caller's**
(`LegalRun.lift`), with more globals readable. -/
theorem IRun.lift {E : RuntimeEnv A} {G G' : Nat → Prop} (hG : ∀ q, G q → G' q)
    {s s' : CallState} {evs : List CallEvent} (h : IRun E G s evs s') (rest : Nat → Nat)
    (rraw rresv : List (Nat × Nat)) :
    IRun E G' (s.lift rest rraw rresv) (evs.map (CallEvent.lift rest rraw rresv))
      (s'.lift rest rraw rresv) := by
  induction h with
  | nil => exact .nil _
  | own hs _ ih => exact .own (hs.lift hG rest rraw rresv) ih
  | env _ ih => exact .env ih
  | mark hw hlt hpre hsh hret _ ih =>
    exact .mark (hw.imp id fun h => by simp only [CallState.lift]; omega) hlt hpre hsh hret ih
  | refSwap hx _ ih => exact .refSwap (hx.lift hG rest rraw rresv) ih

/-- The lift keeps a sequential observation sequential: each mark is
judged on the view and bytes alone. -/
theorem CallEvent.Seq.lift {s : CallState} {evs : List CallEvent} (h : CallEvent.Seq s evs)
    (rest : Nat → Nat) (rraw rresv : List (Nat × Nat)) :
    CallEvent.Seq (s.lift rest rraw rresv) (evs.map (CallEvent.lift rest rraw rresv)) := by
  induction evs generalizing s with
  | nil => trivial
  | cons e evs ih =>
    cases e with
    | own t => exact ih h
    | env _ _ => exact h.elim
    | mark w reqs V rd => exact ⟨h.1, ih h.2⟩
    | refSwap _ _ _ => exact h.elim

/-- And a sequential observation with ref exchanges (`CallEvent.Seq.lift`):
an exchange restricts nothing beyond the run. -/
theorem CallEvent.SeqX.lift {s : CallState} {evs : List CallEvent} (h : CallEvent.SeqX s evs)
    (rest : Nat → Nat) (rraw rresv : List (Nat × Nat)) :
    CallEvent.SeqX (s.lift rest rraw rresv) (evs.map (CallEvent.lift rest rraw rresv)) := by
  induction evs generalizing s with
  | nil => trivial
  | cons e evs ih =>
    cases e with
    | own t => exact ih h
    | env _ _ => exact h.elim
    | mark w reqs V rd => exact ⟨h.1, ih h.2⟩
    | refSwap _ _ t => exact ih h

/-- **A nested call with marks** (`CallPost.nest`): a caller holding a
reference per occurrence of each non-scalar argument word calls code
that returns `r`, observed as events; its run, from the caller's state,
is a run of the caller's to the returned state through the callee's
events lifted, itself sequential. -/
theorem SCallPost.nest {E : RuntimeEnv A} {G G' : Nat → Prop} {P : CallPolicy} (hG : ∀ q, G q → G' q)
    {s : CallState} {args : List Nat} {io : ICallObs} {r : Nat} {V' : AllocView} {rd' : ByteReader}
    (hle : ∀ q, argRefs args q ≤ s.held q)
    (h : SCallPost E G P args s.view s.bytes io (.ok (r, V', rd'))) :
    IRun E G' s (io.events.map (CallEvent.lift (fun q => s.held q - argRefs args q) s.raw s.resv))
      ⟨V', rd', fun q => s.held q - argRefs args q + resultRefs r q, s.raw, s.resv⟩ ∧
    CallEvent.Seq s (io.events.map (CallEvent.lift (fun q => s.held q - argRefs args q) s.raw s.resv)) := by
  obtain ⟨⟨-, -, t, hrun, hv, hb, hh, hr, hs⟩, hseq, -⟩ := h
  have := hrun.lift hG (fun q => s.held q - argRefs args q) s.raw s.resv
  have hseq' := hseq.lift (fun q => s.held q - argRefs args q) s.raw s.resv
  rw [CallState.entry_lift hle] at this hseq'
  have e : t.lift (fun q => s.held q - argRefs args q) s.raw s.resv =
      ⟨V', rd', fun q => s.held q - argRefs args q + resultRefs r q, s.raw, s.resv⟩ := by
    simp only [CallState.lift, hv, hb, hh, hr, hs, List.nil_append]
  exact ⟨e ▸ this, hseq'⟩

/-- A lift keeps where an end is permitted: it adds held references and
blocks, and keeps the view and bytes. -/
theorem ICallEnd.Permitted.lift {P : CallPolicy} {s : CallState} {e : ICallEnd}
    (h : e.Permitted A P s) (rest : Nat → Nat) (rraw rresv : List (Nat × Nat)) :
    e.Permitted A P (s.lift rest rraw rresv) := by
  cases e with
  | ordinary why => exact h
  | markFailed w prior n V rd =>
    obtain ⟨hw, h1, h2, h3⟩ := h
    exact ⟨hw.imp_right fun hw => by simp only [CallState.lift]; omega, h1, h2, h3⟩

/-- A lift keeps a sequential end, which reads only the view and bytes. -/
theorem ICallEnd.Seq.lift {s : CallState} {e : ICallEnd} (h : e.Seq s) (rest : Nat → Nat)
    (rraw rresv : List (Nat × Nat)) : e.Seq (s.lift rest rraw rresv) := by
  cases e with
  | ordinary why => trivial
  | markFailed w prior n V rd => exact h

/-- An abort of a nested call with marks ends a prefix of the caller's
run (`CallPost.nest_abort`): the callee's events lifted, ending at the
lift of the state its run reached, where its end is permitted and
sequential, as at the callee's. -/
theorem SCallPost.nest_abort {E : RuntimeEnv A} {G G' : Nat → Prop} {P : CallPolicy}
    (hG : ∀ q, G q → G' q) {s : CallState} {args : List Nat} {io : ICallObs}
    (hle : ∀ q, argRefs args q ≤ s.held q) (h : SCallPost E G P args s.view s.bytes io .abort) :
    ∃ t, IRun E G (CallState.entry args s.view s.bytes) io.events t ∧
      (∃ e, io.ending = some e ∧ e.Permitted A P t ∧
        e.Permitted A P (t.lift (fun q => s.held q - argRefs args q) s.raw s.resv) ∧
        e.Seq (t.lift (fun q => s.held q - argRefs args q) s.raw s.resv)) ∧
      IRun E G' s (io.events.map (CallEvent.lift (fun q => s.held q - argRefs args q) s.raw s.resv))
        (t.lift (fun q => s.held q - argRefs args q) s.raw s.resv) ∧
      CallEvent.Seq s (io.events.map (CallEvent.lift (fun q => s.held q - argRefs args q) s.raw s.resv)) := by
  obtain ⟨⟨t, hrun, e, he, hp⟩, hseq, hend⟩ := h
  have := hrun.lift hG (fun q => s.held q - argRefs args q) s.raw s.resv
  have hseq' := hseq.lift (fun q => s.held q - argRefs args q) s.raw s.resv
  rw [CallState.entry_lift hle] at this hseq'
  have hes := hend e he
  rw [hrun.after] at hes
  exact ⟨t, hrun, ⟨e, he, hp, hp.lift _ _ _, hes.lift _ _ _⟩, this, hseq'⟩

/-! ## Nested calls with ref exchanges (REFST-APPLY) -/

/-- **A nested call with ref exchanges** (`SCallPost.nest`): the callee's
run, its exchanges among its events, lifted into the caller's, itself
sequential with exchanges. -/
theorem SCallPostX.nest {E : RuntimeEnv A} {G G' : Nat → Prop} {P : CallPolicy} (hG : ∀ q, G q → G' q)
    {s : CallState} {args : List Nat} {io : ICallObs} {r : Nat} {V' : AllocView} {rd' : ByteReader}
    (hle : ∀ q, argRefs args q ≤ s.held q)
    (h : SCallPostX E G P args s.view s.bytes io (.ok (r, V', rd'))) :
    IRun E G' s (io.events.map (CallEvent.lift (fun q => s.held q - argRefs args q) s.raw s.resv))
      ⟨V', rd', fun q => s.held q - argRefs args q + resultRefs r q, s.raw, s.resv⟩ ∧
    CallEvent.SeqX s (io.events.map (CallEvent.lift (fun q => s.held q - argRefs args q) s.raw s.resv)) := by
  obtain ⟨⟨-, -, t, hrun, hv, hb, hh, hr, hs⟩, hseq, -⟩ := h
  have := hrun.lift hG (fun q => s.held q - argRefs args q) s.raw s.resv
  have hseq' := hseq.lift (fun q => s.held q - argRefs args q) s.raw s.resv
  rw [CallState.entry_lift hle] at this hseq'
  have e : t.lift (fun q => s.held q - argRefs args q) s.raw s.resv =
      ⟨V', rd', fun q => s.held q - argRefs args q + resultRefs r q, s.raw, s.resv⟩ := by
    simp only [CallState.lift, hv, hb, hh, hr, hs, List.nil_append]
  exact ⟨e ▸ this, hseq'⟩

/-- An abort of a nested call with ref exchanges ends a prefix of the
caller's run (`SCallPost.nest_abort`). -/
theorem SCallPostX.nest_abort {E : RuntimeEnv A} {G G' : Nat → Prop} {P : CallPolicy}
    (hG : ∀ q, G q → G' q) {s : CallState} {args : List Nat} {io : ICallObs}
    (hle : ∀ q, argRefs args q ≤ s.held q) (h : SCallPostX E G P args s.view s.bytes io .abort) :
    ∃ t, IRun E G (CallState.entry args s.view s.bytes) io.events t ∧
      (∃ e, io.ending = some e ∧ e.Permitted A P t ∧
        e.Permitted A P (t.lift (fun q => s.held q - argRefs args q) s.raw s.resv) ∧
        e.Seq (t.lift (fun q => s.held q - argRefs args q) s.raw s.resv)) ∧
      IRun E G' s (io.events.map (CallEvent.lift (fun q => s.held q - argRefs args q) s.raw s.resv))
        (t.lift (fun q => s.held q - argRefs args q) s.raw s.resv) ∧
      CallEvent.SeqX s (io.events.map (CallEvent.lift (fun q => s.held q - argRefs args q) s.raw s.resv)) := by
  obtain ⟨⟨t, hrun, e, he, hp⟩, hseq, hend⟩ := h
  have := hrun.lift hG (fun q => s.held q - argRefs args q) s.raw s.resv
  have hseq' := hseq.lift (fun q => s.held q - argRefs args q) s.raw s.resv
  rw [CallState.entry_lift hle] at this hseq'
  have hes := hend e he
  rw [hrun.after] at hes
  exact ⟨t, hrun, ⟨e, he, hp, hp.lift _ _ _, hes.lift _ _ _⟩, this, hseq'⟩

end LeanObjectModel
