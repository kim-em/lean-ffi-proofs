/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.DecGrammar
public import LeanObjectModel.SeqWF
public import LeanObjectModel.SeqSim

/-!
# The decimal split path's embedding (OPSPLIT 3, OP3-5)

Not trusted (docs/TRUST.md, *Not trusted*): definitions that are proof
devices or conclusions' shapes, and lemmas. `DecTraceOn.embed_disc`: a
trace of the decimal split path (`DecTraceOn`, `DecGrammar.lean`) from a
disciplined state embeds in a labelled temporary run (`TempRunOn`), its
log the matched actions' events (`DecProv`), and `DecTraceOn.sign` gives
its boundary sign (`DecSign`), under the discipline alone.
`DecTraceOn.embed` adds, from a laid-out state with well-formed tokens,
the spine at well-formed cuts (`DecCuts`, `DecCutWF`).

The cut's well-formedness is the discipline, the layout with the fill
bracket (`DecLaid`: the fill destination, between its adoption and its
writer's start, exempt from being encoded, the call's exclusively) and
well-formed tokens; the other threads' edges keep it (`DecCutWF.env`),
and so do the call's own (`DecCutWF.own`). The simulation (`DecSim`)
carries the cursor invariant (`DecInv`) with it.
-/

@[expose] public section

namespace LeanObjectModel
variable {A : AddrProfile}

/-! ## The layout with the fill bracket -/

/-- The fill destination exempt from being encoded (not trusted): between
its adoption and its writer's start. -/
def DecCursor.exempt (cur : DecCursor) : List Nat :=
  match cur.fill with
  | some (.allocated d _) => [d]
  | _ => []

/-- **The decimal run's layout** at cursor `cur` (not trusted): laid out,
except that between the fill destination's adoption and its writer's start
(`cur.fill = some (.allocated d n)`) the destination `d` is exempt. It is
the adopted empty array, held by the call exclusively (`CallExcl`), and
its size word already reads `n`. -/
def DecLaid (A : AddrProfile) (hf : Nat → Nat) (cur : DecCursor) (s : RunState) : Prop :=
  s.LaidE A hf cur.exempt ∧ (∀ d ∈ cur.exempt, CallExcl s d) ∧
    ∀ d n, cur.fill = some (.allocated d n) → WordAt s.g.rd (d + Layout.offSize) n

/-- **The decimal run's well-formedness at a cut** (not trusted):
discipline, layout (with the fill bracket) and well-formed tokens. -/
def DecCutWF (A : AddrProfile) (Q : Nat → Prop) (hf : Nat → Nat) (W : List Nat)
    (cur : DecCursor) (s : RunState) : Prop :=
  DisciplineS Q (fun _ => False) hf W s ∧ DecLaid A hf cur s ∧ s.g.TokensOK

theorem DecCursor.exempt_start (word : List DecAct) : (DecCursor.start word).exempt = [] := rfl

theorem DecLaid.start {hf : Nat → Nat} {word : List DecAct} {s : RunState} :
    DecLaid A hf (DecCursor.start word) s ↔ s.Laid A hf := by
  refine ⟨fun h => RunState.LaidE.nil_iff.1 h.1, fun h => ⟨RunState.LaidE.nil_iff.2 h, nofun, nofun⟩⟩

theorem DecCursor.mem_exempt {cur : DecCursor} {d : Nat} :
    d ∈ cur.exempt ↔ ∃ n, cur.fill = some (.allocated d n) := by
  unfold DecCursor.exempt
  split
  · next d' n h => simp [h, eq_comm]
  · next h => simp only [List.not_mem_nil, false_iff]; rintro ⟨n, e⟩; exact h d n e

/-- A size word at an offset inside an array the step leaves alone. -/
theorem WordAt.of_unchanged {s s' : GState} {d n : Nat} {h : ObjHdr} {cap : Nat}
    (hb : s.V.heap d = some (h, .array cap [])) (hc : ¬ s.Changed s' d)
    (hw : WordAt s.rd (d + Layout.offSize) n) : WordAt s'.rd (d + Layout.offSize) n := by
  have hag : Agree s.rd s'.rd d (Obj.extent (h, ObjBody.array cap [])) :=
    Classical.byContradiction fun hn => hc (.inr ⟨_, hb, hn⟩)
  exact BytesAt.frameOff hag (by simp [Obj.extent, Layout.offSize, Layout.arrayDataOff]; omega) hw

/-- **Another thread's step keeps the decimal run's cut well formed**, the
cursor kept: the discipline (`DisciplineS.otherStepT`), the layout with
the fill bracket and the tokens (`OtherStepT.laidE`), the destination's
size word (its bytes left alone, `OtherStepT.excl_frame`). -/
theorem DecCutWF.env {Ψ : RetPolicy} {Q : Nat → Prop} {tid : Nat} {hf : Nat → Nat} {W : List Nat}
    {cur : DecCursor} {c p : Nat → Nat} {s s' : RunState}
    (h : OtherStepT A Ψ Q (fun _ => False) tid (· ∈ W) hf c p s s')
    (hw : DecCutWF A Q hf W cur s) : DecCutWF A Q hf (s'.g.keepW W) cur s' := by
  obtain ⟨hd, ⟨hV, hx, hn⟩, ht⟩ := hw
  obtain ⟨hx', hV', ht'⟩ := h.laidE hd hx hV ht
  refine ⟨hd.otherStepT h, ⟨hV', hx', fun d n hf' => ?_⟩, ht'⟩
  have hdE : d ∈ cur.exempt := DecCursor.mem_exempt.2 ⟨n, hf'⟩
  obtain ⟨h₀, cap, -, hb, -⟩ := hV.2 d hdE
  exact WordAt.of_unchanged hb (fun hc => h.excl_frame hd (hx d hdE) (.inl hc)) (hn d n hf')
/-- The temporary events of one action at the state before it (not
trusted): a retain's (`TempEv.ofInc` at the count found, a stale skip's,
a landing's), a drop's (a whole one's at the count found, a split one's
at its check's), nothing for the others. -/
def DecAct.ev (a : Nat) (s : RunState) (φ' : PhaseR) : DecAct → List TempEv
  | .incImm | .incSkip => match s.g.V.heap a with
    | some o => [TempEv.ofInc o.1.rc]
    | none => []
  | .incStale => [.inc true]
  | .incLand => [.inc false]
  | .decWhole _ => match s.g.V.heap a with
    | some o => [.dec o.1.rc]
    | none => []
  | .relCheck _ => match φ' with
    | .rel _ rcT _ => [.dec rcT]
    | .idle => []
  | _ => []

/-- The events of one own edge of the split path (not trusted): its
action's, if it consumed one. -/
def DecStepEv (a : Nat) (s : RunState) (φ' : PhaseR) (cur cur' : DecCursor) : List TempEv :=
  match cur.rest with
  | act :: rest => if cur'.rest = rest ∧ cur'.rest ≠ cur.rest then act.ev a s φ' else []
  | [] => []

/-- **The log is the matched actions' events, in order** (not trusted):
the split path's spine (`DecOwnE`, `DecEnvE`) with the log carried along,
each own edge appending its action's events (`DecStepEv`). -/
def DecProv (A : AddrProfile) (Ψ : RetPolicy) (Q₀ Q : Nat → Prop) (tid : Nat) (hf : Nat → Nat)
    (a : Nat) (s₀ : RunState) (tr : List RunStep) (word : List DecAct) (log : List TempEv) : Prop :=
  GRunS.SeqOn A Ψ (PhaseR × DecCursor × List TempEv)
    (fun W x c p s s' x' => DecOwnE A Ψ Q₀ Q tid a hf W (x.1, x.2.1) c p s s' (x'.1, x'.2.1) ∧
      x'.2.2 = x.2.2 ++ DecStepEv a s x'.1 x.2.1 x'.2.1)
    (fun W x c p s s' x' => DecEnvE tid W (x.1, x.2.1) c p s s' (x'.1, x'.2.1) ∧ x'.2.2 = x.2.2)
    Q (fun _ => False) tid hf [] (.idle, DecCursor.start word, []) s₀ tr
    (.idle, DecCursor.start [], log)

/-- The embedding's conclusion for one log (not trusted). -/
def DecEmbedded (A : AddrProfile) (Ψ : RetPolicy) (Q : Nat → Prop) (tid : Nat) (hf : Nat → Nat)
    (a : Nat) (s₀ : RunState) (tr : List RunStep) (word : List DecAct) (log : List TempEv) : Prop :=
  TempRunOn A Ψ Q Q (fun _ => False) tid hf a PhaseR (OwnE_R A Ψ Q Q tid hf) (EnvE_R tid) relOfR
      Unit (ScalarFillLab A) [] (.idle, ⟨0, [], false, ()⟩, []) s₀ tr (.idle, ⟨0, [], false, ()⟩, log) ∧
    DecProv A Ψ Q Q tid hf a s₀ tr word log ∧ tempExcess (log.map TempEv.kind) = 0 ∧
    GRunS.endW [] s₀ tr = [] ∧ (RunStep.last s₀ tr).mine a = 0 ∧
    ClosedEntry tid (RunStep.last s₀ tr).g ∧ ∀ b, .staleCheck tid b ∉ (RunStep.last s₀ tr).g.pend

/-- `TempRunOn.boundary_sign`'s conclusion at `E = []` for one log (not
trusted). Generic in the tracked object `a`: it reads only `a`, the
trace's end and the log, so the gcd call's embedding uses it at its
tracked operand (`GcdTraceOn.sign`). -/
def DecSign (a : Nat) (s₀ : RunState) (tr : List RunStep) (log : List TempEv) : Prop :=
  let s := RunStep.last s₀ tr
  let T := tempEvSkips a log
  let i := T.count (.skippedInc a)
  let d := T.count (.skippedDrop a)
  let R := List.replicate (d - i) (InFlight.skippedDrop a)
  SkipsOrdered a (log.map TempEv.toLog) ∧ i ≤ d ∧
    ∃ Lrest, s.g.L.Perm (Lrest ++ T) ∧
      (s.g.Inv ↔ GlobalInv s.g.V s.g.held (Lrest ++ R) s.g.D) ∧ ledgerAt R a = (d : Int) - i

/-! ## The word's shape -/

/-- The change of the call's references to `a` an action makes (not
trusted). -/
def DecAct.weight : DecAct → Int
  | .incImm | .incSkip | .incStale | .incLand => 1
  | .decWhole _ | .relCheck _ | .adoptPair _ => -1
  | .retirePair => 1
  | _ => 0

/-- The change of the call's references to `a` an event makes (not
trusted). -/
def DecEv.weight : DecEv → Int
  | .retainA _ => 1
  | .dropA _ => -1
  | .adoptPair _ => -1
  | .retirePair _ => 1
  | _ => 0

/-- The weight of a word (not trusted). -/
def decWordW (l : List DecAct) : Int := (l.map DecAct.weight).sum

/-- The weight of an event list (not trusted). -/
def decEvsW (l : List DecEv) : Int := (l.map DecEv.weight).sum

theorem decWordW_append (l l' : List DecAct) : decWordW (l ++ l') = decWordW l + decWordW l' := by
  simp [decWordW, List.sum_append]

theorem decWordW_cons (x : DecAct) (l : List DecAct) : decWordW (x :: l) = x.weight + decWordW l := by
  simp [decWordW]

theorem decEvsW_append (l l' : List DecEv) : decEvsW (l ++ l') = decEvsW l + decEvsW l' := by
  simp [decEvsW, List.sum_append]

theorem decEvsW_cons (x : DecEv) (l : List DecEv) : decEvsW (x :: l) = x.weight + decEvsW l := by
  simp [decEvsW]

theorem decWordW_replicate_store (n : Nat) : decWordW (List.replicate n .fillStore) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, decWordW_cons, ih]; rfl

theorem DecEvExp.weight {e : DecEv} {acts : List DecAct} (h : DecEvExp e acts) :
    decWordW acts = e.weight := by
  cases h with
  | fill n =>
    rw [decWordW_append, decWordW_cons, decWordW_cons, decWordW_replicate_store]; rfl
  | _ => rfl

theorem DecEvsExp.weight {es : List DecEv} {w : List DecAct} (h : DecEvsExp es w) :
    decWordW w = decEvsW es := by
  induction h with
  | nil => rfl
  | cons he _ ih => rw [decWordW_append, he.weight, ih, decEvsW_cons]

theorem decLeaf_weight (x len acc : Nat) (tr : Bool) :
    decEvsW (decRecSkel.decLeaf x len acc tr).1 = if tr then -1 else 0 := by
  cases tr <;> rfl

theorem decRecSkel_weight (pows : List Nat) :
    ∀ i x len acc tr, decEvsW (decRecSkel pows i x len acc tr).1 = if tr then -1 else 0
  | 0, x, len, acc, tr => decLeaf_weight x len acc tr
  | i + 1, x, len, acc, tr => by
    simp only [decRecSkel]
    split
    · split
      · have ih := decRecSkel_weight pows i (x % pows.getD i 0) len acc tr
        cases tr
        · simpa using ih
        · simp only [ite_true]
          rw [show ∀ l : List DecEv, ([DecEv.allocZero, .adoptPair .basecaseLt, .retainZero,
              .retainA .remProj, .retirePair .basecaseLt, .dropZeroSlot, .dropA .pairSlot1,
              .freePair .basecaseLt, .dropZeroProj] ++ l) = _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ ::
              _ :: l from fun _ => rfl]
          simp only [decEvsW_cons, ih, ite_true]
          rfl
      · rw [decEvsW_append, decEvsW_append, decRecSkel_weight, decRecSkel_weight]
        cases tr <;> rfl
    · exact decLeaf_weight x len acc tr

theorem decSkel_weight (x : Nat) : decEvsW (decSkel x) = 0 := by
  simp only [decSkel, decEvsW_cons, decRecSkel_weight]
  rfl

theorem DecExpands.weight {x : Nat} {word : List DecAct} (h : DecExpands x word) :
    decWordW word = 0 := by
  rw [DecEvsExp.weight h, decSkel_weight]

/-- A word in which every split retain's landing directly follows its
check, and a check is never last (not trusted). -/
def DecLandOK : List DecAct → Prop
  | [] => True
  | [x] => x ≠ .incCheck
  | x :: y :: r => (y = .incLand ↔ x = .incCheck) ∧ DecLandOK (y :: r)

theorem DecLandOK.tail {x : DecAct} {r : List DecAct} (h : DecLandOK (x :: r)) : DecLandOK r := by
  cases r with
  | nil => trivial
  | cons y r => exact h.2

theorem DecLandOK.next {x y : DecAct} {r : List DecAct} (h : DecLandOK (x :: y :: r)) :
    (y = .incLand ↔ x = .incCheck) := h.1

theorem DecLandOK.last {x : DecAct} (h : DecLandOK [x]) : x ≠ .incCheck := h

theorem DecLandOK.append {l l' : List DecAct} (h : DecLandOK l) (h' : DecLandOK l')
    (hl : l ≠ []) (hh : l'.head? ≠ some .incLand) : DecLandOK (l ++ l') := by
  induction l with
  | nil => exact absurd rfl hl
  | cons x r ih =>
    cases r with
    | nil =>
      cases l' with
      | nil => exact h
      | cons y r' =>
        refine ⟨⟨fun e => absurd (by subst e; rfl) hh, fun e => absurd e h⟩, h'⟩
    | cons y r =>
      exact ⟨h.1, ih h.2 (List.cons_ne_nil _ _)⟩

theorem DecLandOK.of_plain {l : List DecAct} (h : ∀ x ∈ l, x ≠ .incCheck ∧ x ≠ .incLand) :
    DecLandOK l := by
  induction l with
  | nil => trivial
  | cons x r ih =>
    have ih' := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    cases r with
    | nil => exact (h x (List.mem_cons_self ..)).1
    | cons y r =>
      exact ⟨⟨fun e => absurd e (h y (by simp)).2, fun e => absurd e (h x (by simp)).1⟩, ih'⟩

theorem DecEvExp.landOK {e : DecEv} {acts : List DecAct} (h : DecEvExp e acts) :
    DecLandOK acts ∧ acts ≠ [] ∧ acts.head? ≠ some .incLand := by
  cases h with
  | fill n =>
    refine ⟨DecLandOK.of_plain fun x hx => ?_, by simp, by simp⟩
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_replicate] at hx
    rcases hx with rfl | rfl | ⟨-, rfl⟩ | hx
    · exact ⟨nofun, nofun⟩
    · exact ⟨nofun, nofun⟩
    · exact ⟨nofun, nofun⟩
    · simp at hx; subst hx; exact ⟨nofun, nofun⟩
  | retSplit => exact ⟨⟨⟨fun _ => rfl, fun _ => rfl⟩, nofun⟩, List.cons_ne_nil _ _, by simp⟩
  | dropSplit => exact ⟨⟨⟨nofun, nofun⟩, nofun⟩, List.cons_ne_nil _ _, by simp⟩
  | _ => exact ⟨nofun, List.cons_ne_nil _ _, by simp⟩

theorem DecEvsExp.landOK {es : List DecEv} {w : List DecAct} (h : DecEvsExp es w) :
    DecLandOK w ∧ w.head? ≠ some .incLand := by
  induction h with
  | nil => exact ⟨trivial, by simp⟩
  | @cons e es acts rest he _ ih =>
    obtain ⟨h1, h2, h3⟩ := he.landOK
    refine ⟨h1.append ih.1 h2 ih.2, ?_⟩
    cases acts with
    | nil => exact absurd rfl h2
    | cons x r => simpa using h3

/-- A word in which every fill destination's adoption is followed by its
start, its stores and its finish (not trusted). -/
def DecFillOK : List DecAct → Prop
  | [] => True
  | .fillAlloc n :: r =>
    (∃ r', r = .fillStart :: (List.replicate n .fillStore ++ .fillFinish :: r')) ∧ DecFillOK r
  | _ :: r => DecFillOK r

theorem DecFillOK.tail {x : DecAct} {r : List DecAct} (h : DecFillOK (x :: r)) : DecFillOK r := by
  cases x <;> first | exact h | exact h.2

theorem DecFillOK.append_of {l l' : List DecAct} (hl : ∀ x ∈ l, ∀ n, x ≠ .fillAlloc n)
    (h' : DecFillOK l') : DecFillOK (l ++ l') := by
  induction l with
  | nil => exact h'
  | cons x r ih =>
    have ih' := ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
    cases x with
    | fillAlloc n => exact absurd rfl (hl _ (List.mem_cons_self ..) n)
    | _ => exact ih'

theorem DecEvsExp.fillOK {es : List DecEv} {w : List DecAct} (h : DecEvsExp es w) :
    DecFillOK w := by
  induction h with
  | nil => trivial
  | @cons e es acts rest he _ ih =>
    cases he with
    | fill n =>
      refine ⟨⟨rest, by simp⟩, ?_⟩
      show DecFillOK (DecAct.fillStart :: (List.replicate n .fillStore ++ [.fillFinish]) ++ rest)
      refine DecFillOK.append_of ?_ ih
      intro x hx m
      simp only [List.mem_cons, List.mem_append, List.mem_replicate] at hx
      rcases hx with rfl | ⟨-, rfl⟩ | hx
      · nofun
      · nofun
      · simp at hx; subst hx; nofun
    | _ => exact DecFillOK.append_of (by simp) ih



/-! ## Step facts -/

section Facts

variable {A : AddrProfile}

theorem MarkSplit.raw_eq' {Q : Nat → Prop} {g g' : GState} (h : MarkSplit A Q g g') :
    g'.raw = g.raw := by
  cases h <;> assumption

/-- An operation's step that changes no record but writers' and no writer
record in flight before it is a start: it keeps the view and the raw
blocks. -/
theorem PendStepX.freshOnly {c p : Nat → Nat} {g g' : GState} (step : PendStepX A c p g g')
    (hno : ∀ op, (∀ w, op ≠ .writer w) → g'.pend.count op = g.pend.count op)
    (hold : ∀ w, .writer w ∈ g.pend → g'.pend.count (.writer w) = g.pend.count (.writer w)) :
    g'.V = g.V ∧ g'.raw = g.raw := by
  have hmap0 : ∀ (l : List PendingOp) (x y : PendingOp), y ≠ x →
      (l.map fun op => if op = x then y else op).count x = 0 := fun l x y hxy =>
    List.count_eq_zero.mpr fun hm => by
      obtain ⟨b, -, e⟩ := List.mem_map.mp hm
      by_cases hb : b = x
      · simp only [hb, ↓reduceIte] at e; exact hxy e
      · simp only [hb, ↓reduceIte] at e
  cases step with
  | start _ _ _ _ _ _ _ _ _ _ _ _ _ _ hV _ _ _ _ hraw => exact ⟨hV, hraw⟩
  | @store _ _ w h cap xs a hmem _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp =>
    have := hold w hmem
    rw [hp, hmap0 _ _ _ (fun e => EdgeWriter.stored_ne w a (PendingOp.writer.inj e))] at this
    have := List.count_pos_iff.mpr hmem; omega
  | @finish _ _ w o hmem _ _ _ _ _ _ _ _ _ _ _ _ _ hp =>
    have := hold w hmem
    rw [hp, List.count_erase_self] at this; have := List.count_pos_iff.mpr hmem; omega
  | @begin _ _ a n l _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp _ _ =>
    have := hno (.acquire a n l) fun _ e => by cases e
    rw [hp] at this; simp at this
  | @commit _ _ a n l _ _ hmem _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp =>
    have := hno (.acquire a n l) fun _ e => by cases e
    rw [hp, List.count_erase_self] at this; have := List.count_pos_iff.mpr hmem; omega
  | @getOpen _ _ x v _ _ l _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp _ _ =>
    have := hno (.refGet x v .open l) fun _ e => by cases e
    rw [hp] at this; simp at this
  | @getInc _ _ x v l hmem _ _ _ _ _ _ _ _ hp =>
    have := hno (.refGet x v .open l) fun _ e => by cases e
    rw [hp, hmap0 _ _ _ (by simp)] at this; have := List.count_pos_iff.mpr hmem; omega
  | @getCheck _ _ x v l _ hmem _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp =>
    have := hno (.refGet x v .open l) fun _ e => by cases e
    rw [hp, hmap0 _ _ _ (by simp)] at this; have := List.count_pos_iff.mpr hmem; omega
  | @getCommit _ _ x v l _ _ hmem _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp =>
    have := hno (.refGet x v .checked l) fun _ e => by cases e
    rw [hp, hmap0 _ _ _ (by simp)] at this; have := List.count_pos_iff.mpr hmem; omega
  | @getSkip _ _ x v l _ hmem _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp =>
    have := hno (.refGet x v .open l) fun _ e => by cases e
    rw [hp, hmap0 _ _ _ (by simp)] at this; have := List.count_pos_iff.mpr hmem; omega
  | @getClose _ _ x v _ _ l hmem _ _ _ _ _ _ _ _ _ _ _ _ hp _ _ _ _ =>
    have := hno (.refGet x v .incd l) fun _ e => by cases e
    rw [hp, List.count_erase_self] at this; have := List.count_pos_iff.mpr hmem; omega
  | @relCheck _ _ t a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp =>
    have := hno (.release t a) fun _ e => by cases e
    rw [hp] at this; simp at this
  | @relCommit _ _ t a _ hmem _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp =>
    have := hno (.release t a) fun _ e => by cases e
    rw [hp, List.count_erase_self] at this; have := List.count_pos_iff.mpr hmem; omega
  | @relAbort _ _ t a hmem _ _ _ _ _ _ _ _ _ _ hp =>
    have := hno (.release t a) fun _ e => by cases e
    rw [hp, List.count_erase_self] at this; have := List.count_pos_iff.mpr hmem; omega
  | @staleCheck _ _ t a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp =>
    have := hno (.staleCheck t a) fun _ e => by cases e
    rw [hp] at this; simp at this

/-- An allocator step consuming and producing nothing keeps the heap. -/
theorem AllocStep.heap_of_zero {c p : Nat → Nat} {g g' : GState} (h : AllocStep A c p g g')
    (hc : ∀ q, c q = 0) (hp : ∀ q, p q = 0) : g'.V.heap = g.V.heap := by
  funext x
  rcases h.heap x with e | ⟨-, -, -, -, -, e⟩ | ⟨-, -, -, -, e, -⟩
  · exact e
  · have := hp x; rw [e] at this; simp [single] at this
  · have := hc x; rw [e] at this; simp [single] at this

/-- An own edge at the empty index that keeps the writers is no writer
edge. -/
theorem WriterEdge.not_nil_of_writers {tid : Nat} {s s' : RunState}
    (hw : s'.g.writers = s.g.writers) : ¬ WriterEdge tid [] s s' := by
  have hl : ∀ g : GState, liveWriters [] g = [] := fun g => by simp [liveWriters]
  rintro (h | ⟨h, -⟩)
  · apply h
    rw [GState.callW_nil (by rw [hw]; exact fun w hw' => List.mem_map_of_mem hw'), hl, hl]
  · exact h (hl _)

/-- At the empty index, an own edge that is no writer edge starts no
writer of the call's: the successor index is empty. -/
theorem WriterEdge.callW_nil_of_not {tid : Nat} {s s' : RunState}
    (hnw : ¬ WriterEdge tid [] s s') : s.g.callW [] s'.g = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro d hd
  have hd' := hd
  simp only [GState.callW, List.mem_filter, List.mem_map] at hd'
  obtain ⟨⟨w, hw, rfl⟩, -⟩ := hd'
  apply hnw
  refine .inl fun e => ?_
  have : w ∈ liveWriters (s.g.callW [] s'.g) s'.g := mem_liveWriters.mpr ⟨hw, hd⟩
  rw [e] at this
  simp [liveWriters] at this

variable {Ψ : RetPolicy} {Q : Nat → Prop} {tid : Nat} {hf : Nat → Nat}

/-- **A get is no allocator action changing the heap or the raw blocks**:
its open and close rewrite an allocated ref's slot, which an allocator
action neither keeps nor allocates nor frees; its advance moves a count,
which it does not either, and keeps the raw blocks. -/
theorem OwnGet.not_allocStep {Q : Nat → Prop} {tid : Nat} {cw : Nat → Prop} {hf c p c' p' : Nat → Nat}
    {s s' : RunState} {x w : Nat} (g : OwnGet A Q tid cw hf c p s s' x w)
    (ha : AllocStep A c' p' s.g s'.g)
    (hX : s'.g.V.heap ≠ s.g.V.heap ∨ (s'.g.raw ≠ s.g.raw ∧ ∀ q, p q = 0)) : False := by
  obtain ⟨cg, pg, hps⟩ := g.step
  rcases g.phase with ⟨-, -, -, l, e, -⟩ | ⟨-, -, -, l, b, b', hm, hadv, e, -⟩ | ⟨-, -, -, l, hm, e, -⟩
  · obtain ⟨hh, size, hx, hw0, -, -, -, -, -, -, hV, -⟩ := hps.open_inv e
    have e' : s'.g.V.heap x = some (hh, .sealed .ref size [0]) := by rw [hV]; simp [LeanHeap.set]
    rcases ha.heap x with e₁ | ⟨e₁, -⟩ | ⟨o, -, e₁, -⟩
    · rw [e', hx] at e₁; simp at e₁; omega
    · rw [hx] at e₁; cases e₁
    · rw [e'] at e₁; cases e₁
  · obtain ⟨-, hmv, hlive, -, -, -, -, -, hraw, -⟩ := hps.adv_facts hm hadv e
    rcases hX with hX | ⟨hX, -⟩
    · apply hX; funext y
      rcases ha.heap y with e₁ | ⟨e₁, o, e₂, -⟩ | ⟨o, e₁, e₂, -⟩
      · exact e₁
      · rw [hmv.1 y e₁ id] at e₂; cases e₂
      · obtain ⟨o', ho'⟩ := hlive y o e₁; rw [e₂] at ho'; cases ho'
    · exact hX hraw
  · obtain ⟨hh, size, hx, -, hw0, -, hV, -⟩ := hps.close_inv hm e
    have e' : s'.g.V.heap x = some (hh, .sealed .ref size [w]) := by rw [hV]; simp [LeanHeap.set]
    rcases ha.heap x with e₁ | ⟨e₁, -⟩ | ⟨o, -, e₁, -⟩
    · rw [e', hx] at e₁; simp at e₁; omega
    · rw [hx] at e₁; cases e₁
    · rw [e'] at e₁; cases e₁

/-- **An allocator action of the split path at the empty index**: an
adoption or retirement (the heap changes) or a free consuming and
producing nothing (the raw blocks change). The own step is no writer edge
and keeps the operations in flight and the markings: no other own step
fits, a marking's split step keeping the raw blocks and consuming
nothing, an opened check, a stale skip or a writer's start changing
neither heap nor raw blocks, a landing needing a check in flight. -/
theorem OwnStepS.allocAct {c p : Nat → Nat} {s s' : RunState}
    (h : OwnStepS A Ψ Q Q tid (fun d => d ∈ [] ∨ d ∈ s.g.callW [] s'.g) hf c p s s')
    (ha : AllocStep A c p s.g s'.g)
    (hX : s'.g.V.heap ≠ s.g.V.heap ∨ (s'.g.raw ≠ s.g.raw ∧ ∀ q, p q = 0))
    (hnc : ∀ b, .staleCheck tid b ∉ s.g.pend) :
    ¬ WriterEdge tid [] s s' ∧ s'.g.pend = s.g.pend ∧ s'.g.marks = s.g.marks := by
  have fin : s'.g.pend = s.g.pend → s'.g.marks = s.g.marks →
      ¬ WriterEdge tid [] s s' ∧ s'.g.pend = s.g.pend ∧ s'.g.marks = s.g.marks := fun hp hm =>
    ⟨WriterEdge.not_nil_of_writers (by unfold GState.writers; rw [hp]), hp, hm⟩
  have oldNotCall : ∀ w : EdgeWriter, .writer w ∈ s.g.pend →
      ¬ (w.dst ∈ ([] : List Nat) ∨ w.dst ∈ s.g.callW [] s'.g) := fun w hw hc => by
    rcases hc with hc | hc
    · cases hc
    · simp only [GState.callW, List.mem_filter, List.mem_map, decide_eq_true_eq] at hc
      rcases hc.2 with hc | hc
      · cases hc
      · exact hc ⟨w, GState.mem_writers_iff.mpr hw, rfl⟩
  have hheap0 : (∀ q, c q = 0) → (∀ q, p q = 0) → s'.g.V.heap = s.g.V.heap :=
    fun hc hp => ha.heap_of_zero hc hp
  cases h with
  | prim step => exact fin step.2.2.2.2.2.2.2.2 step.2.2.2.2.2.2.2.1
  | alloc _ _ _ _ _ _ _ _ marks _ pend => exact fin pend marks
  | update step => exact fin step.pend step.marks
  | thunk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ marks _ _ _ _ _ _ pend =>
    exact fin pend marks
  | refx h => exact fin h.pend h.marks
  | walk step _ _ _ _ _ _ c0 p0 =>
    exfalso
    subst c0 p0
    rcases hX with hX | ⟨hX, -⟩
    · exact hX (hheap0 (fun _ => rfl) (fun _ => rfl))
    · exact hX (MarkSplit.raw_eq' step)
  | @check b step rec =>
    exfalso
    have e := (step.check_frame rec).1
    rcases hX with hX | ⟨hX, -⟩
    · exact hX (by rw [e])
    · exact hX (by rw [e])
  | land step => exact absurd (CheckedLand.staleCheck_mem step) (hnc _)
  | get g => exact (g.not_allocStep ha hX).elim
  | @staleSkip b n step hc hp =>
    exfalso
    obtain ⟨hH, -, -, -, -, hraw, -⟩ := step.facts
    rcases hX with hX | ⟨-, hp0⟩
    · exact hX hH
    · have := hp0 b; rw [hp] at this; simp at this; have := step.1; omega
  | writer step own =>
    exfalso
    obtain ⟨hV, hraw⟩ := step.freshOnly
      (fun op hop => Classical.byContradiction fun hne => by
        obtain ⟨w, rfl, -⟩ := own op hne; exact hop w rfl)
      (fun w hw => Classical.byContradiction fun hne => by
        obtain ⟨w', e, hc⟩ := own _ hne
        cases e; exact oldNotCall w hw hc)
    rcases hX with hX | ⟨hX, -⟩
    · exact hX (by rw [hV])
    · exact hX hraw
  | writerSettle step own =>
    obtain ⟨⟨hm, -, -⟩, -⟩ := step
    exact absurd own (oldNotCall _ hm)
  | writerLand step own =>
    obtain ⟨⟨hm, -, -⟩, -⟩ := step
    exact absurd own (oldNotCall _ hm)

end Facts

section Facts2

variable {A : AddrProfile}

theorem single_eq_of {a b : Nat} (h : single b a = 1) : b = a := by
  refine Classical.byContradiction fun hne => ?_
  rw [single_ne (Ne.symm hne)] at h; cases h

theorem LeanHeap.setRc_ne' {H : LeanHeap} {a x : Nat} {rc : Int} (h : x ≠ a) :
    H.setRc a rc x = H x := by simp [LeanHeap.setRc, h]

theorem LeanHeap.setRc_self' {H : LeanHeap} {a : Nat} {rc : Int} {o : Obj} (h : H a = some o) :
    H.setRc a rc a = some ({ o.1 with rc := rc }, o.2) := by simp [LeanHeap.setRc, h]

theorem IncRefN.heap_ne {z n : Nat} {V V' : AllocView} {rd rd' : ByteReader}
    (h : IncRefN z n V rd (.ok (V', rd'))) {x : Nat} (hx : x ≠ z) : V'.heap x = V.heap x := by
  obtain ⟨o, -, rfl, -, -⟩ := h
  exact LeanHeap.setRc_ne' hx

theorem IncRefN.heap_self {z n : Nat} {V V' : AllocView} {rd rd' : ByteReader}
    (h : IncRefN z n V rd (.ok (V', rd'))) : (V'.heap z).isSome = (V.heap z).isSome := by
  obtain ⟨o, ho, rfl, -, -⟩ := h
  simp [LeanHeap.setRc, ho]

theorem DecRefLive.heap_ne {z : Nat} {V V' : AllocView} {rd rd' : ByteReader}
    (h : DecRefLive z V rd (.ok (V', rd'))) {x : Nat} (hx : x ≠ z) : V'.heap x = V.heap x := by
  obtain ⟨-, -, -, -, o, -, rfl, -, -⟩ := h
  exact LeanHeap.setRc_ne' hx

/-- **A whole decrement that does not free `a`**, as `PrimX`: a live
decrement, or a whole or cold one whose skips are the single entry the
count it found asks (`DropSkips`' first arm: a deletion frees `a`), its
ledger `tempEntry`'s; no other primitive consumes `a` alone and keeps it. -/
theorem PrimX.decWhole {c p : Nat → Nat} {s : GState} {V' : AllocView} {rd' : ByteReader}
    {L' : List InFlight} {a : Nat} {o : Obj} {rc' : Int} (hP : PrimX A c p s V' rd' L')
    (hc : ∀ q, c q = single a q) (hp : ∀ q, p q = 0) (ho : s.V.heap a = some o)
    (hd : LeanObjectModel.decRef o.1.rc = some rc') (hH : V'.heap = s.V.heap.setRc a rc') :
    L' = s.L ++ tempEntry a o.1.rc false := by
  rw [tempEntry_dec a hd]
  have hsome : V'.heap a = some ({ o.1 with rc := rc' }, o.2) := by
    rw [hH]; exact LeanHeap.setRc_self' ho
  have ha : ∀ {b : Nat}, single b a = 1 → b = a := single_eq_of
  have notDel : ∀ {F : List Nat}, Deletion s.V.heap a F V'.heap → False := fun hD => by
    have := hD.freed a hD.root_mem; rw [hsome] at this; cases this
  cases hP with
  | incRefN => have := hc a; simp at this
  | @decRefLive _ b o' rc'' _ _ _ ho' hd' =>
    obtain rfl := ha (by rw [hc a, single_self])
    rw [ho] at ho'; cases ho'
    rw [hd] at hd'; cases hd'
    rfl
  | @decRef _ _ b _ _ L₂ _ _ _ hsk =>
    obtain rfl := ha (by rw [hc a, single_self])
    rcases hsk with ⟨o₁, o₂, h₁, h₂, hL⟩ | ⟨F, hD, -⟩
    · rw [ho] at h₁; cases h₁
      rw [hsome] at h₂; cases h₂
      rw [hL]
    · exact (notDel hD).elim
  | @decRefCold _ _ b _ _ L₂ _ _ _ _ hsk =>
    obtain rfl := ha (by rw [hc a, single_self])
    rcases hsk with ⟨o₁, o₂, h₁, h₂, hL⟩ | ⟨F, hD, -⟩
    · rw [ho] at h₁; cases h₁
      rw [hsome] at h₂; cases h₂
      rw [hL]
    · exact (notDel hD).elim
  | @freeObject _ _ b _ _ _ _ _ hf =>
    obtain rfl := ha (by rw [hc a, single_self])
    obtain ⟨-, -, -, -, hV, -⟩ := hf
    rw [hV] at hsome; simp [AllocView.freeObj, LeanHeap.erase] at hsome
  | @miFree _ _ b _ _ _ _ hpre _ hf =>
    obtain rfl := ha (by rw [hc a, single_self])
    rcases hf with ⟨n, hn, -, -⟩ | ⟨-, -, -, -, hV, -⟩
    · exact absurd rfl (hpre.2.2 _ hn)
    · rw [hV] at hsome; simp [AllocView.freeObj, LeanHeap.erase] at hsome
  | @copySarray _ _ _ _ _ r => have := hp r; simp at this
  | @copyString _ _ _ _ _ r => have := hp r; simp at this
  | @copyArray _ _ _ _ r => have := hp r; simp at this
  | @sarrayEnsure _ _ _ _ r => have := hp r; simp at this
  | @stringEnsure _ _ _ _ r => have := hp r; simp at this
  | @arrayEnsure _ _ _ _ r => have := hp r; simp at this
  | scratch => have := hc a; simp at this

/-- **An adoption at `q`**: it consumes the new object's references, produces
the one to it, and changes no other heap entry. -/
theorem DecAdopts.facts {c p : Nat → Nat} {s s' : RunState} {q : Nat} {o : Obj}
    (h : DecAdopts A c p s s' q o) :
    (∀ y, c y = o.2.refs.count y) ∧ (∀ y, p y = single q y) ∧ o.1.rc = 1 ∧
      ∀ x, x ≠ q → s'.g.V.heap x = s.g.V.heap x := by
  obtain ⟨hA, h0, h1⟩ := h
  cases hA with
  | @adopt _ _ r o' _ _ _ _ hrc _ hV =>
    have hH : s'.g.V.heap = s.g.V.heap.set r o' := by rw [hV]; rfl
    have hq : q = r := Classical.byContradiction fun hne => by
      rw [hH] at h1; simp [LeanHeap.set, hne, h0] at h1
    subst hq
    rw [hH] at h1; simp [LeanHeap.set] at h1; subst h1
    exact ⟨fun _ => rfl, fun _ => rfl, hrc, fun x hx => by rw [hH]; simp [LeanHeap.set, hx]⟩
  | retire _ _ _ _ _ _ hV =>
    rw [hV] at h1; simp [AllocView.retire, LeanHeap.erase] at h1
    rw [h0] at h1; exact absurd h1.2 nofun
  | alloc _ _ _ hV => rw [hV] at h1; rw [h0] at h1; cases h1
  | reserve _ _ hV => rw [hV] at h1; rw [h0] at h1; cases h1
  | init _ _ _ _ hV => rw [hV] at h1; rw [h0] at h1; cases h1
  | free _ _ hV => rw [hV] at h1; rw [h0] at h1; cases h1

/-- **A retirement at `q`**: it consumes the reference to it, produces its
references, and changes no other heap entry. -/
theorem AllocStep.retire_facts {c p : Nat → Nat} {s s' : GState} {q : Nat} {o : Obj}
    (h : AllocStep A c p s s') (h0 : s.V.heap q = some o) (h1 : s'.V.heap q = none) :
    (∀ y, c y = single q y) ∧ (∀ y, p y = o.2.refs.count y) ∧
      ∀ x, x ≠ q → s'.V.heap x = s.V.heap x := by
  cases h with
  | @retire _ _ r o' ho' _ _ _ _ _ hV =>
    have hH : s'.V.heap = s.V.heap.erase r := by rw [hV]; rfl
    have hq : q = r := Classical.byContradiction fun hne => by
      rw [hH] at h1; simp [LeanHeap.erase, hne, h0] at h1
    subst hq
    rw [h0] at ho'; cases ho'
    exact ⟨fun _ => rfl, fun _ => rfl, fun x hx => by rw [hH]; simp [LeanHeap.erase, hx]⟩
  | @adopt _ _ r o' _ _ _ _ _ _ hV =>
    have hH : s'.V.heap = s.V.heap.set r o' := by rw [hV]; rfl
    rw [hH] at h1; simp only [LeanHeap.set] at h1
    split at h1
    · cases h1
    · rw [h0] at h1; cases h1
  | alloc _ _ _ hV => rw [hV] at h1; rw [h0] at h1; cases h1
  | reserve _ _ hV => rw [hV] at h1; rw [h0] at h1; cases h1
  | init _ _ _ _ hV => rw [hV] at h1; rw [h0] at h1; cases h1
  | free _ _ hV => rw [hV] at h1; rw [h0] at h1; cases h1

/-- Another thread's edge leaving the call's releases alone keeps the call
closed. -/
theorem RelFrame.closedEntry {tid : Nat} {s s₁ : RunState} (hfr : RelFrame tid s s₁)
    (h : ClosedEntry tid s.g) : ClosedEntry tid s₁.g := by
  intro hm
  apply h
  simp only [GState.releasers, List.mem_append, List.mem_filterMap] at hm ⊢
  rcases hm with (⟨op, hop, e⟩ | ⟨r, hr, e⟩) | ⟨r, hr, e⟩
  · cases op <;> simp [PendingOp.releaser?] at e
    subst e
    rename_i b
    have := (hfr b).1
    exact .inl (.inl ⟨_, List.count_pos_iff.mp (this ▸ List.count_pos_iff.mpr hop), rfl⟩)
  · obtain ⟨⟨t, b⟩, hrel, rfl⟩ : ∃ x, r.rel = some x ∧ x.1 = tid := by
      simp only [DelRun.releaser?, Option.map_eq_some_iff] at e; exact e
    have h2 := (hfr b).2.1
    have hp : 0 < s₁.g.dels.countP (fun r => decide (r.rel = some (t, b))) :=
      List.countP_pos_iff.mpr ⟨r, hr, by simp [hrel]⟩
    rw [h2] at hp
    obtain ⟨r', hr', e'⟩ := List.countP_pos_iff.mp hp
    simp only [decide_eq_true_eq] at e'
    exact .inl (.inr ⟨r', hr', by simp [DelRun.releaser?, e']⟩)
  · obtain ⟨⟨t, b⟩, hrel, rfl⟩ : ∃ x, r.rel = some x ∧ x.1 = tid := by
      simp only [Marking.releaser?, Option.map_eq_some_iff] at e; exact e
    have h2 := (hfr b).2.2
    have hp : 0 < s₁.g.marks.countP (fun r => decide (r.rel = some (t, b))) :=
      List.countP_pos_iff.mpr ⟨r, hr, by simp [hrel]⟩
    rw [h2] at hp
    obtain ⟨r', hr', e'⟩ := List.countP_pos_iff.mp hp
    simp only [decide_eq_true_eq] at e'
    exact .inr ⟨r', hr', by simp [Marking.releaser?, e']⟩

/-- Another thread's edge leaving the call's releases alone keeps its
release records. -/
theorem RelFrame.mem_release {tid a : Nat} {s s₁ : RunState} (hfr : RelFrame tid s s₁)
    (h : .release tid a ∈ s.g.pend) : .release tid a ∈ s₁.g.pend :=
  List.count_pos_iff.mp ((hfr a).1 ▸ List.count_pos_iff.mpr h)

/-- **The landing closes the call**: its release record was its only
release in flight (`PendingWF.relNodup`). -/
theorem OwnRel.commit_closed {tid : Nat} {hf : Nat → Nat} {W : List Nat} {b : Nat}
    {c p : Nat → Nat} {s s₁ : RunState} (h : OwnRel A tid hf W (.commit b) c p s s₁)
    (hnd : s.g.releasers.Nodup) : ClosedEntry tid s₁.g := by
  cases h with
  | commit rec _ _ _ _ _ _ _ _ _ _ _ dels _ _ marks pend =>
    intro hm
    have hperm : s.g.pend.Perm (.release tid b :: s.g.pend.erase (.release tid b)) :=
      List.perm_cons_erase rec
    have hp2 : s.g.releasers.Perm (tid :: s₁.g.releasers) := by
      unfold GState.releasers
      rw [pend, dels, marks]
      have := (hperm.filterMap PendingOp.releaser?)
      simp only [List.filterMap_cons, PendingOp.releaser?] at this
      exact (this.append_right _).append_right _
    exact (List.nodup_cons.mp (hp2.nodup_iff.mp hnd)).1 hm

end Facts2

/-! ## The call's raw tokens across other threads' steps -/

theorem EnvStepX.raw_or {Ψ : RetPolicy} {Q P : Nat → Prop} {hf c p : Nat → Nat} {s s' : GState}
    (h : EnvStepX A Ψ Q P hf c p s s') : s'.raw = s.raw ∨ AllocStep A c p s s' := by
  cases h with
  | prim h => exact .inl h.2.2.2.2.2.1
  | staleSkip h => exact .inl h.facts.2.2.2.2.2.1
  | land h => exact .inl h.facts.2.2.2.2.2.2.1
  | writerSettle h => exact .inl h.facts.2.2.2.2.2.2.1
  | writerLand h => exact .inl h.facts.2.2.2.2.2.2.1
  | walk h => exact .inl h.raw_eq'
  | update h => exact .inl h.raw
  | cleanup h =>
    refine .inl ?_
    cases h with
    | spendLive _ _ _ hp => exact hp.2.2.2.2.2.1
    | spendDel _ _ _ _ hraw => exact hraw
    | release _ _ _ _ e => rw [e]
    | erase _ _ _ _ _ e => rw [e]
    | spendCheck _ _ _ _ _ _ _ _ _ _ _ _ e => rw [e]
    | spendCommit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hraw => exact hraw
    | spendAbort _ _ _ _ e => rw [e]
  | pending h => exact .inl (by cases h <;> assumption)
  | alloc h => exact .inr h
  | _ => exact .inl (by assumption)

/-- An allocator step keeping a block's token count among the raw blocks
and reservations keeps it raw. -/
theorem AllocStep.raw_mem {c p : Nat → Nat} {s s' : GState} (h : AllocStep A c p s s') {b : Nat × Nat}
    (hc : (s'.raw ++ s'.resv).count b = (s.raw ++ s.resv).count b) (hb : b ∈ s.raw) : b ∈ s'.raw := by
  have hpos : 0 < s.raw.count b := List.count_pos_iff.mpr hb
  cases h with
  | alloc _ _ _ _ _ _ _ _ _ hr => rw [hr]; exact List.mem_cons_of_mem _ hb
  | reserve _ _ _ _ _ _ _ _ hr => rw [hr]; exact hb
  | init _ _ _ _ _ _ _ _ _ _ hr => rw [hr]; exact hb
  | retire _ _ _ _ _ _ _ _ _ _ _ _ hr => rw [hr]; exact List.mem_cons_of_mem _ hb
  | @adopt _ _ q o _ _ _ _ _ _ _ _ _ _ _ _ hr hs =>
    rw [hr]
    by_cases e : b = (q, o.extent)
    · subst e
      rw [hr, hs, List.count_append, List.count_append, List.count_erase_self] at hc; omega
    · exact (List.mem_erase_of_ne e).mpr hb
  | @free _ _ q n _ _ _ _ _ _ _ _ hr hs =>
    rw [hr]
    by_cases e : b = (q, n)
    · subst e
      rw [hr, hs, List.count_append, List.count_append, List.count_erase_self,
        List.count_erase_self] at hc; omega
    · exact (List.mem_erase_of_ne e).mpr hb

/-- **Other threads' steps leave the call's raw tokens raw**: their count
among the raw blocks and reservations is kept (`OtherStepT.tokens`), and
no step but an allocator one changes the raw blocks. -/
theorem OtherStepT.raw_mem {Ψ : RetPolicy} {Q P : Nat → Prop} {t : Nat} {cw : Nat → Prop}
    {hf c p : Nat → Nat} {s s' : RunState} (h : OtherStepT A Ψ Q P t cw hf c p s s')
    {b : Nat × Nat} (hm : s.mineTok b) (hb : b ∈ s.g.raw) : b ∈ s'.g.raw := by
  rcases h.step.raw_or with e | ha
  · rw [e]; exact hb
  · exact ha.raw_mem (h.tokens b (.inl hm)).1 hb

/-- **The call's own steps keep its tokens** that are still raw or
reserved after them. -/
theorem OwnStepS.mineTok_keep {Ψ : RetPolicy} {Q₀ Q : Nat → Prop} {tid : Nat} {cw : Nat → Prop} [DecidablePred cw]
    {hf c p : Nat → Nat} {s s' : RunState} (h : OwnStepS A Ψ Q₀ Q tid cw hf c p s s')
    {b : Nat × Nat} (hm : s.mineTok b) (hb : b ∈ s'.g.raw ++ s'.g.resv) : s'.mineTok b := by
  cases h with
  | alloc =>
    rw [‹s'.mineTok = fun b => (s.mineTok b ∨ b ∉ s.g.raw ++ s.g.resv) ∧ b ∈ s'.g.raw ++ s'.g.resv›]
    exact ⟨.inl hm, hb⟩
  | refx h => rw [h.mineTok]; exact hm
  | get g => rw [g.mineTok]; exact hm
  | _ => rw [‹s'.mineTok = s.mineTok›]; exact hm

/-- **A retirement's block** (the allocation-to-retirement backing fact):
an allocator step taking `q` from the heap is a retirement of `q`'s
recorded block `(q, o.extent)`, which it makes a raw pending block of the
thread's. -/
theorem AllocStep.retire_block {c p : Nat → Nat} {s s' : GState} {q : Nat} {o : Obj}
    (h : AllocStep A c p s s') (h0 : s.V.heap q = some o) (h1 : s'.V.heap q = none) :
    (q, o.extent) ∈ s.V.blocks ∧ s'.V = s.V.retire q o.extent ∧
      s'.raw = (q, o.extent) :: s.raw ∧ s'.resv = s.resv := by
  cases h with
  | @retire _ _ r o' ho' _ _ hb _ _ hV _ _ _ _ _ hraw hresv =>
    have hH : s'.V.heap = s.V.heap.erase r := by rw [hV]; rfl
    have hq : q = r := Classical.byContradiction fun hne => by
      rw [hH] at h1; simp [LeanHeap.erase, hne, h0] at h1
    subst hq
    rw [h0] at ho'; cases ho'
    exact ⟨hb, hV, hraw, hresv⟩
  | @adopt _ _ r o' _ _ _ _ _ _ hV =>
    have hH : s'.V.heap = s.V.heap.set r o' := by rw [hV]; rfl
    rw [hH] at h1; simp only [LeanHeap.set] at h1
    split at h1
    · cases h1
    · rw [h0] at h1; cases h1
  | alloc _ _ _ hV => rw [hV] at h1; rw [h0] at h1; cases h1
  | reserve _ _ hV => rw [hV] at h1; rw [h0] at h1; cases h1
  | init _ _ _ _ hV => rw [hV] at h1; rw [h0] at h1; cases h1
  | free _ _ hV => rw [hV] at h1; rw [h0] at h1; cases h1

/-! ## From the embedding to the sign -/

theorem callWriterEntries_nil (g : GState) : callWriterEntries [] g = [] := by
  have : liveWriters [] g = [] := List.filter_eq_nil_iff.mpr fun _ _ => by simp
  simp [callWriterEntries, this]

theorem DecEmbedded.sign {Ψ : RetPolicy} {Q : Nat → Prop} {tid : Nat} {hf : Nat → Nat}
    {a : Nat} {s₀ : RunState} {tr : List RunStep} {word : List DecAct} {log : List TempEv}
    (he : DecEmbedded A Ψ Q tid hf a s₀ tr word log)
    (hd : DisciplineS Q (fun _ => False) hf [] s₀) (ha : Q a) : DecSign a s₀ tr log := by
  obtain ⟨ht, -, h0, hW, -⟩ := he
  have := TempRunOn.boundary_sign (scalarFill_ok (A := A)) (fun _ h => h)
    (fun _ h hn => absurd h hn) ha ht hd h0
  simp only [hW, callWriterEntries_nil, List.append_nil] at this
  exact this

/-! ## The simulation: a cursor invariant carried along the spine -/

section Sim

variable {Ψ : RetPolicy} {Q₀ Q : Nat → Prop} {tid : Nat} {hf : Nat → Nat} {a : Nat}

/-- The split path's spine with the log carried along (`DecProv`'s, at any
ends). -/
abbrev DecProvOn (A : AddrProfile) (Ψ : RetPolicy) (Q₀ Q : Nat → Prop) (tid : Nat)
    (hf : Nat → Nat) (a : Nat) :
    List Nat → PhaseR × DecCursor × List TempEv → RunState → List RunStep →
      PhaseR × DecCursor × List TempEv → Prop :=
  GRunS.SeqOn A Ψ (PhaseR × DecCursor × List TempEv)
    (fun W x c p s s' x' => DecOwnE A Ψ Q₀ Q tid a hf W (x.1, x.2.1) c p s s' (x'.1, x'.2.1) ∧
      x'.2.2 = x.2.2 ++ DecStepEv a s x'.1 x.2.1 x'.2.1)
    (fun W x c p s s' x' => DecEnvE tid W (x.1, x.2.1) c p s s' (x'.1, x'.2.1) ∧ x'.2.2 = x.2.2)
    Q (fun _ => False) tid hf

/-- **The simulation** (a proof device): an invariant `I` on the spine's
cuts, kept by its own edges, each labelled at the accounting `T` reads
off the cut with the action's events, and by the other threads' edges,
`T` kept, gives the labelled temporary run and the log-carrying spine
together, with the same log, and the invariant at the end. -/
theorem DecSim (I : List Nat → PhaseR × DecCursor → RunState → Prop)
    (T : DecCursor → RunState → TempPh Unit)
    (hown : ∀ {W : List Nat} {x x' : PhaseR × DecCursor} {c p : Nat → Nat} {s s' : RunState},
      I W x s → DecOwnE A Ψ Q₀ Q tid a hf W x c p s s' x' → OwnGuards tid W s s' →
      I (s.g.callW W s'.g) x' s' ∧
      TempLabel A Ψ Q₀ Q tid hf a PhaseR Unit relOfR (ScalarFillLab A) W x.1 c p s s' x'.1
        (T x.2 s) (T x'.2 s') (DecStepEv a s x'.1 x.2 x'.2))
    (henv : ∀ {W : List Nat} {x x' : PhaseR × DecCursor} {c p : Nat → Nat} {s s' : RunState},
      I W x s → OtherStepT A Ψ Q (fun _ => False) tid (· ∈ W) hf c p s s' →
      DecEnvE tid W x c p s s' x' → I (s'.g.keepW W) x' s' ∧ T x'.2 s' = T x.2 s)
    {W : List Nat} {x xₑ : PhaseR × DecCursor} {s : RunState} {tr : List RunStep}
    (h : GRunS.SeqOn A Ψ (PhaseR × DecCursor) (DecOwnE A Ψ Q₀ Q tid a hf) (DecEnvE tid) Q
      (fun _ => False) tid hf W x s tr xₑ) (hI : I W x s) (log : List TempEv) :
    ∃ logR,
      TempRunOn A Ψ Q₀ Q (fun _ => False) tid hf a PhaseR (OwnE_R A Ψ Q₀ Q tid hf) (EnvE_R tid)
        relOfR Unit (ScalarFillLab A) W (x.1, T x.2 s, log) s tr
        (xₑ.1, T xₑ.2 (RunStep.last s tr), log ++ logR) ∧
      DecProvOn A Ψ Q₀ Q tid hf a W (x.1, x.2, log) s tr (xₑ.1, xₑ.2, log ++ logR) ∧
      I (GRunS.endW W s tr) xₑ (RunStep.last s tr) := by
  exact SeqSim (DecOwnE A Ψ Q₀ Q tid a hf) (DecEnvE tid) (DecStepEv a) (fun h => h.1) (fun h => h.1)
    I T hown henv h hI log

end Sim

/-! ## The embedding from a simulation invariant -/

/-- **The embedding from a simulation invariant** (a proof device): an
invariant `I` as `DecSim` takes, holding at the trace's start, whose
accounting is closed there, and which at the end (`.idle`, the word done)
closes the index, the accounting, the call's references to `a` and its
releases and checks. -/
theorem DecTraceOn.embed_of {Ψ : RetPolicy} {Q : Nat → Prop} {tid : Nat} {hf : Nat → Nat}
    {a x r : Nat} {s₀ : RunState} {tr : List RunStep} {word : List DecAct}
    (hg : DecTraceOn A Ψ Q Q tid hf a x r s₀ tr word)
    (hd : DisciplineS Q (fun _ => False) hf [] s₀) (ha : Q a)
    (I : List Nat → PhaseR × DecCursor → RunState → Prop)
    (T : DecCursor → RunState → TempPh Unit)
    (hown : ∀ {W : List Nat} {x x' : PhaseR × DecCursor} {c p : Nat → Nat} {s s' : RunState},
      I W x s → DecOwnE A Ψ Q Q tid a hf W x c p s s' x' → OwnGuards tid W s s' →
      I (s.g.callW W s'.g) x' s' ∧
      TempLabel A Ψ Q Q tid hf a PhaseR Unit relOfR (ScalarFillLab A) W x.1 c p s s' x'.1
        (T x.2 s) (T x'.2 s') (DecStepEv a s x'.1 x.2 x'.2))
    (henv : ∀ {W : List Nat} {x x' : PhaseR × DecCursor} {c p : Nat → Nat} {s s' : RunState},
      I W x s → OtherStepT A Ψ Q (fun _ => False) tid (· ∈ W) hf c p s s' →
      DecEnvE tid W x c p s s' x' → I (s'.g.keepW W) x' s' ∧ T x'.2 s' = T x.2 s)
    (hI₀ : I [] (.idle, DecCursor.start word) s₀) (hT₀ : T (DecCursor.start word) s₀ = ⟨0, [], false, ()⟩)
    (hend : ∀ {W : List Nat} {s : RunState}, I W (.idle, DecCursor.start []) s →
      W = [] ∧ T (DecCursor.start []) s = ⟨0, [], false, ()⟩ ∧ s.mine a = 0 ∧
      ClosedEntry tid s.g ∧ ∀ b, .staleCheck tid b ∉ s.g.pend) :
    ∃ log, DecEmbedded A Ψ Q tid hf a s₀ tr word log := by
  obtain ⟨-, -, hs, -⟩ := hg
  obtain ⟨log, ht, hp, hIe⟩ := DecSim I T hown henv hs hI₀ []
  obtain ⟨hW, hTe, hm, hc, hk⟩ := hend hIe
  simp only [List.nil_append, hT₀, hTe] at ht hp
  refine ⟨log, ht, hp, ?_, hW, hm, hc, hk⟩
  have hG := ht.prefix (scalarFill_ok (A := A)) (fun _ h => h) (fun _ h hn => absurd h hn) ha
    (TempRunOn.Good.start hd ((scalarFill_ok (A := A) (Ψ := Ψ) (Q₀ := Q) (tid := tid) (Φ := PhaseR) (relOf := relOfR)).init hd))
  have := hG.stock
  simp only [WrInv.stock, scalarInv_mass, edgesFrom_nil] at this
  rw [← this]; rfl

/-! ## Releasers along the call's own non-release edges -/

theorem GState.releasers_of_pendRel {g g' : GState}
    (hp : g'.pend.filterMap PendingOp.releaser? = g.pend.filterMap PendingOp.releaser?)
    (hd : g'.dels = g.dels) (hm : g'.marks = g.marks) : g'.releasers = g.releasers := by
  unfold GState.releasers; rw [hp, hd, hm]

theorem PendingOp.releasers_map_writer (l : List PendingOp) (w w' : EdgeWriter) :
    (l.map fun op => if op = .writer w then .writer w' else op).filterMap PendingOp.releaser? =
      l.filterMap PendingOp.releaser? := by
  induction l with
  | nil => rfl
  | cons op l ih =>
    have e : (if op = .writer w then PendingOp.writer w' else op).releaser? = op.releaser? := by
      split
      · rename_i h; subst h; rfl
      · rfl
    simp only [List.map_cons, List.filterMap_cons, e, ih]

theorem PendingOp.releasers_erase_writer (l : List PendingOp) (w : EdgeWriter) :
    (l.erase (.writer w)).filterMap PendingOp.releaser? = l.filterMap PendingOp.releaser? := by
  induction l with
  | nil => rfl
  | cons op l ih =>
    by_cases h : op = .writer w
    · subst h; simp only [List.erase_cons_head, List.filterMap_cons]; rfl
    · rw [List.erase_cons_tail (by simpa using h)]
      simp only [List.filterMap_cons, ih]

theorem PendStepX.dels_marks {c p : Nat → Nat} {g g' : GState} (h : PendStepX A c p g g') :
    g'.dels = g.dels ∧ g'.marks = g.marks := by
  cases h <;> exact ⟨by assumption, by assumption⟩

/-! ## The cursor invariant -/

/-- The holders of the temporary accounting (a proof device): the
cursor's live pair, which holds one of the call's references to `a`. -/
def decPairS (cur : DecCursor) : List Nat :=
  match cur.pair with
  | some (.live _ q _) => [q]
  | _ => []

/-- The temporary accounting at a cut (a proof device): every reference
of the call's to `a` a temporary, the live pair the holder, a split
retain open exactly when its landing is next. -/
def decTemp (a : Nat) (cur : DecCursor) (s : RunState) : TempPh Unit :=
  ⟨s.mine a, decPairS cur, decide (cur.rest.head? = some .incLand), ()⟩

/-- The release phase's invariant (a proof device): idle, no release of
the call's in flight. -/
def DecRelInv (tid : Nat) (s : RunState) : PhaseR → Prop
  | .idle => ClosedEntry tid s.g
  | .rel _ _ _ => True

/-- A retired pair's block is the call's raw token (a proof device). -/
def DecRetTok (cur : DecCursor) (s : RunState) : Prop :=
  ∀ site q e, cur.pair = some (.retired site q e) → s.mineTok (q, e) ∧ (q, e) ∈ s.g.raw

/-- **The cursor invariant's core** (a proof device): the word's shape and
accounting, the fill's and the index's phases, the checks, the releases
and the retired block. `DecInv` adds the bound zero's and fill's shapes. -/
structure DecInvCore (Q : Nat → Prop) (hf : Nat → Nat) (tid a : Nat) (W : List Nat)
    (x : PhaseR × DecCursor) (s : RunState) : Prop where
  disc : DisciplineS Q (fun _ => False) hf W s
  scalar : ¬ IsScalar a
  land : DecLandOK x.2.rest
  fillW : DecFillOK x.2.rest
  mineW : (s.mine a : Int) + decWordW x.2.rest = 0
  alloc : ∀ d n, x.2.fill = some (.allocated d n) →
    ∃ r, x.2.rest = .fillStart :: (List.replicate n .fillStore ++ .fillFinish :: r)
  started : ∀ d n k, x.2.fill = some (.started d n k) →
    k ≤ n ∧ ∃ r, x.2.rest = List.replicate (n - k) .fillStore ++ .fillFinish :: r
  idx : ∀ d ∈ W, ∃ n k, x.2.fill = some (.started d n k)
  checks : ∀ b, s.g.pend.count (.staleCheck tid b) =
    if b = a ∧ x.2.rest.head? = some .incLand then 1 else 0
  rel : DecRelInv tid s x.1
  retired : DecRetTok x.2 s

theorem DecInvCore.env {Ψ : RetPolicy} {Q : Nat → Prop} {tid : Nat} {hf : Nat → Nat} {a : Nat}
    {W : List Nat} {x x' : PhaseR × DecCursor} {c p : Nat → Nat} {s s' : RunState}
    (hI : DecInvCore Q hf tid a W x s) (h : OtherStepT A Ψ Q (fun _ => False) tid (· ∈ W) hf c p s s')
    (hf' : DecEnvE tid W x c p s s' x') :
    DecInvCore Q hf tid a (s'.g.keepW W) x' s' ∧ decTemp a x'.2 s' = decTemp a x.2 s := by
  obtain ⟨⟨hφ, hfr⟩, hc⟩ := hf'
  have hm := h.mine_eq
  refine ⟨⟨hI.disc.otherStepT h, hI.scalar, hc ▸ hI.land, hc ▸ hI.fillW, ?_, hc ▸ hI.alloc,
    hc ▸ hI.started, fun d hd => ?_, fun b => ?_, ?_, fun site q e hp => ?_⟩, ?_⟩
  · rw [hm, hc]; exact hI.mineW
  · simp only [GState.keepW, List.mem_filter, decide_eq_true_eq] at hd
    rw [hc]; exact hI.idx d hd.2
  · rw [h.callChecks, hc]; exact hI.checks b
  · have hr := hI.rel
    rw [hφ]
    revert hr
    cases x.1 with
    | idle => exact hfr.closedEntry
    | rel b rcT t => exact fun _ => trivial
  · rw [hc] at hp
    obtain ⟨h1, h2⟩ := hI.retired site q e hp
    exact ⟨by rw [h.mineTok_eq]; exact h1, h.raw_mem h1 h2⟩
  · simp only [decTemp, hm, hc]

theorem DecInvCore.start {Q : Nat → Prop} {tid : Nat} {hf : Nat → Nat} {a x : Nat}
    {s₀ : RunState} {word : List DecAct} (he : DecEntry tid a x s₀) (hx : DecExpands x word)
    (hd : DisciplineS Q (fun _ => False) hf [] s₀) (hmine : s₀.mine a = 0) :
    DecInvCore Q hf tid a [] (.idle, DecCursor.start word) s₀ ∧
      decTemp a (DecCursor.start word) s₀ = ⟨0, [], false, ()⟩ := by
  obtain ⟨hc, hk, -, hs, -⟩ := he
  obtain ⟨hl, hh⟩ := DecEvsExp.landOK hx
  refine ⟨⟨hd, hs, hl, DecEvsExp.fillOK hx, ?_, nofun, nofun, nofun, fun b => ?_, hc, nofun⟩, ?_⟩
  · simp only [DecCursor.start, hmine, DecExpands.weight hx]; rfl
  · have : (DecCursor.start word).rest.head? ≠ some .incLand := hh
    rw [ite_eq_right_iff.mpr (fun h => absurd h.2 this)]
    exact List.count_eq_zero.mpr (hk b)
  · have : decide ((DecCursor.start word).rest.head? = some DecAct.incLand) = false :=
      decide_eq_false hh
    simp only [decTemp, this, hmine]; rfl

theorem DecInvCore.finish {Q : Nat → Prop} {tid : Nat} {hf : Nat → Nat} {a : Nat}
    {W : List Nat} {s : RunState} (hI : DecInvCore Q hf tid a W (.idle, DecCursor.start []) s) :
    W = [] ∧ decTemp a (DecCursor.start []) s = ⟨0, [], false, ()⟩ ∧ s.mine a = 0 ∧
      ClosedEntry tid s.g ∧ ∀ b, .staleCheck tid b ∉ s.g.pend := by
  have hm : s.mine a = 0 := by
    have := hI.mineW; simp only [DecCursor.start, decWordW, List.map_nil, List.sum_nil] at this; omega
  refine ⟨List.eq_nil_iff_forall_not_mem.mpr fun d hd => ?_, ?_, hm, hI.rel, fun b hb => ?_⟩
  · obtain ⟨n, k, h⟩ := hI.idx d hd; cases h
  · simp [decTemp, decPairS, DecCursor.start, hm]
  · have := hI.checks b
    simp only [DecCursor.start, List.head?_nil, reduceCtorEq, and_false, ite_false] at this
    exact List.count_eq_zero.mp this hb

theorem DecRetTok.keep {cur cur' : DecCursor} {s s' : RunState} (h : DecRetTok cur s)
    (hp : cur'.pair = cur.pair) (hm : ∀ b, s.mineTok b → b ∈ s'.g.raw → s'.mineTok b)
    (hraw : ∀ b, b ∈ s.g.raw → b ∈ s'.g.raw) : DecRetTok cur' s' := fun site q e he => by
  rw [hp] at he
  obtain ⟨h1, h2⟩ := h site q e he
  exact ⟨hm _ h1 (hraw _ h2), hraw _ h2⟩

theorem DecRetTok.of_seq {Ψ : RetPolicy} {Q : Nat → Prop} {tid : Nat} {hf : Nat → Nat} {W : List Nat}
    {c p : Nat → Nat} {cur cur' : DecCursor} {s s' : RunState} (h : DecRetTok cur s)
    (hseq : GRunS.seqOwn A Ψ Q Q tid hf W () c p s s' ()) (hp : cur'.pair = cur.pair)
    (hraw : s'.g.raw = s.g.raw) : DecRetTok cur' s' :=
  h.keep hp (fun _ hb hr => hseq.mineTok_keep hb (List.mem_append_left _ hr))
    (fun _ hb => by rw [hraw]; exact hb)

/-! ## Generic facts of one own edge -/

theorem DecStepEv.of_action {a : Nat} {s : RunState} {φ' : PhaseR} {cur cur' : DecCursor}
    {act : DecAct} (h : cur.rest = act :: cur'.rest) :
    DecStepEv a s φ' cur cur' = act.ev a s φ' := by
  unfold DecStepEv
  rw [h]
  exact ite_eq_left_of_eq_true _ _ (eq_true ⟨rfl, fun e => by
    have := congrArg List.length e; simp at this⟩)

theorem DecStepEv.of_same {a : Nat} {s : RunState} {φ' : PhaseR} {cur : DecCursor} :
    DecStepEv a s φ' cur cur = [] := by
  unfold DecStepEv
  split
  · exact ite_eq_right_of_eq_false _ _ (eq_false fun h => h.2 rfl)
  · rfl

section Inv

variable {Q : Nat → Prop} {hf : Nat → Nat} {tid a : Nat} {W : List Nat} {φ : PhaseR}
  {cur : DecCursor} {s : RunState}

theorem DecInvCore.W_nil (hI : DecInvCore Q hf tid a W (φ, cur) s)
    (h : ∀ d n k, cur.fill ≠ some (.started d n k)) : W = [] :=
  List.eq_nil_iff_forall_not_mem.mpr fun d hd => by
    obtain ⟨n, k, e⟩ := hI.idx d hd; exact h _ _ _ e

theorem DecInvCore.not_started (hI : DecInvCore Q hf tid a W (φ, cur) s) {act : DecAct} {r : List DecAct}
    (hr : cur.rest = act :: r) (h1 : act ≠ .fillStore) (h2 : act ≠ .fillFinish) :
    ∀ d n k, cur.fill ≠ some (.started d n k) := fun d n k e => by
  obtain ⟨-, r', hr'⟩ := hI.started d n k e
  rw [hr] at hr'
  cases hnk : n - k with
  | zero => rw [hnk] at hr'; simp at hr'; exact h2 hr'.1
  | succ m => rw [hnk] at hr'; simp [List.replicate_succ] at hr'; exact h1 hr'.1

theorem DecInvCore.fill_none (hI : DecInvCore Q hf tid a W (φ, cur) s) {act : DecAct} {r : List DecAct}
    (hr : cur.rest = act :: r) (h0 : act ≠ .fillStart) (h1 : act ≠ .fillStore)
    (h2 : act ≠ .fillFinish) : cur.fill = none := by
  match e : cur.fill with
  | none => rfl
  | some (.allocated d n) =>
    obtain ⟨r', hr'⟩ := hI.alloc d n e
    rw [hr] at hr'; exact absurd (List.cons.inj hr').1 h0
  | some (.started d n k) => exact absurd e (hI.not_started hr h1 h2 d n k)

/-- At the next action, the checks' count after it, for an action that is
no split retain's check and keeps the call's checks. -/
theorem DecInvCore.checks_next (hI : DecInvCore Q hf tid a W (φ, cur) s) {act : DecAct} {r : List DecAct}
    (hr : cur.rest = act :: r) (hact : act ≠ .incCheck) (hl : act ≠ .incLand) {s' : RunState}
    (hk : ∀ b, s'.g.pend.count (.staleCheck tid b) = s.g.pend.count (.staleCheck tid b)) :
    ∀ b, s'.g.pend.count (.staleCheck tid b) = if b = a ∧ r.head? = some .incLand then 1 else 0 := by
  intro b
  rw [hk, hI.checks b, hr]
  have hn : r.head? ≠ some .incLand := by
    have := hI.land; rw [hr] at this
    match r, this with
    | [], _ => simp
    | y :: r, h => simpa using fun e => hact (h.1.mp e)
  simp [hl, hn]

end Inv

section Inv2

variable {Q : Nat → Prop} {hf : Nat → Nat} {tid a : Nat} {W : List Nat} {φ : PhaseR}
  {cur : DecCursor} {s : RunState}

/-- The word's bookkeeping after an action whose change of the call's
references to `a` is its weight. -/
theorem DecInvCore.words_next (hI : DecInvCore Q hf tid a W (φ, cur) s) {act : DecAct} {cur' : DecCursor}
    (hr : cur.rest = act :: cur'.rest) {s' : RunState}
    (hm : (s'.mine a : Int) = s.mine a + act.weight) :
    DecLandOK cur'.rest ∧ DecFillOK cur'.rest ∧ (s'.mine a : Int) + decWordW cur'.rest = 0 := by
  have hl := hI.land; have hf := hI.fillW; have hw := hI.mineW
  simp only [hr] at hl hf hw
  rw [decWordW_cons] at hw
  exact ⟨hl.tail, hf.tail, by omega⟩

/-- The next action's successor is no landing unless it is a split
retain's check. -/
theorem DecInvCore.next_head (hI : DecInvCore Q hf tid a W (φ, cur) s) {act : DecAct} {r : List DecAct}
    (hr : cur.rest = act :: r) (hact : act ≠ .incCheck) : r.head? ≠ some .incLand := by
  have := hI.land; rw [hr] at this
  match r, this with
  | [], _ => simp
  | y :: r, h => simpa using fun e => hact (h.1.mp e)

end Inv2

/-! ## A writer's start -/

theorem PendStepX.start_fresh {c p : Nat → Nat} {g g' : GState} {w : EdgeWriter}
    (h : PendStepX A c p g g') (rec : g'.pend = .writer w :: g.pend) :
    ∀ w' ∈ g.writers, w'.dst ≠ w.dst := by
  have hl := congrArg List.length rec
  simp only [List.length_cons] at hl
  cases h
  case start =>
    have key : ∀ w₁ : EdgeWriter, g'.pend = .writer w₁ :: g.pend →
        (∀ w' ∈ g.writers, w'.dst ≠ w₁.dst) → ∀ w' ∈ g.writers, w'.dst ≠ w.dst :=
      fun w₁ h1 h2 => by
        rw [h1] at rec
        simp only [List.cons.injEq, PendingOp.writer.injEq] at rec
        rw [← rec.1]; exact h2
    exact key _ (by assumption) (by assumption)
  all_goals exfalso
  all_goals first
    | (simp_all only [List.cons.injEq, reduceCtorEq]; done)
    | (simp_all only; have e := congrArg List.length rec
       simp only [List.length_map, List.length_cons] at e; omega)
    | (simp_all only; have e := congrArg List.length rec
       simp only [List.length_erase, List.length_cons] at e; split at e <;> omega)

theorem GState.mem_callW_start {g g' : GState} {W : List Nat} {w : EdgeWriter}
    (rec : g'.pend = .writer w :: g.pend) (fresh : ∀ w' ∈ g.writers, w'.dst ≠ w.dst) :
    w.dst ∈ g.callW W g' := by
  unfold GState.callW
  rw [List.mem_filter]
  refine ⟨?_, ?_⟩
  · unfold GState.writers; rw [rec]
    simp [PendingOp.writer?]
  · simp only [decide_eq_true_eq]
    refine .inr fun hm => ?_
    obtain ⟨w', hw', e⟩ := List.mem_map.mp hm
    exact fresh w' hw' e

theorem GState.callW_sub {g g' : GState} {W : List Nat}
    (h : ∀ w ∈ g'.writers, w.dst ∈ g.writers.map (·.dst)) : ∀ d ∈ g.callW W g', d ∈ W := by
  intro d hd
  unfold GState.callW at hd
  simp only [List.mem_filter, decide_eq_true_eq, List.mem_map] at hd
  obtain ⟨⟨w, hw, rfl⟩, hW | hn⟩ := hd
  · exact hW
  · exact absurd (List.mem_map.mp (h w hw)) hn

theorem GState.writers_map_dst {g g' : GState} {w w' : EdgeWriter} (hd : w'.dst = w.dst)
    (rec : g'.pend = g.pend.map fun op => if op = .writer w then .writer w' else op) :
    ∀ x ∈ g'.writers, x.dst ∈ g.writers.map (·.dst) := by
  intro x hx
  unfold GState.writers at hx
  rw [rec, PendingOp.writers_map] at hx
  obtain ⟨y, hy, e⟩ := List.mem_map.mp hx
  refine List.mem_map.mpr ⟨y, hy, ?_⟩
  by_cases h : y = w
  · subst h; simp at e; rw [← e, hd]
  · simp [h] at e; rw [e]

/-- After a finish of the only writer at its destination, none of the
call's writers is left at an index within that destination. -/
theorem GState.callW_finish {g g' : GState} {W : List Nat} {w : EdgeWriter}
    (rec : g'.pend = g.pend.erase (.writer w)) (hm : .writer w ∈ g.pend)
    (hc : g.writers.countP (fun x => x.dst == w.dst) = 1) (hW : ∀ d ∈ W, d = w.dst) :
    g.callW W g' = [] := by
  have hw : w ∈ g.writers := GState.mem_writers_iff.mpr hm
  have hwr : g'.writers = g.writers.erase w := by
    unfold GState.writers; rw [rec]; exact PendingOp.writers_erase_writer w g.pend
  have h0 : (g.writers.erase w).countP (fun x => x.dst == w.dst) = 0 := by
    have := (List.perm_cons_erase hw).countP_eq (fun x => x.dst == w.dst)
    rw [hc, List.countP_cons] at this
    simp only [beq_self_eq_true, ite_true] at this; omega
  unfold GState.callW
  rw [List.filter_eq_nil_iff]
  intro d hd
  rw [hwr] at hd
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
  have hne : x.dst ≠ w.dst := fun e =>
    absurd h0 (Nat.ne_of_gt (List.countP_pos_iff.mpr ⟨x, hx, by simp [e]⟩))
  have hxo : x.dst ∈ g.writers.map (·.dst) := List.mem_map_of_mem (List.mem_of_mem_erase hx)
  simp only [decide_eq_true_eq, not_or]
  exact ⟨fun h => hne (hW _ h), fun h => h hxo⟩

/-! ## Builders for one action -/

theorem OwnE_R.idle_seqOwn {Ψ : RetPolicy} {Q₀ Q : Nat → Prop} {tid : Nat} {hf : Nat → Nat}
    {W : List Nat} {c p : Nat → Nat} {s s' : RunState}
    (h : OwnE_R A Ψ Q₀ Q tid hf W .idle c p s s' .idle) :
    GRunS.seqOwn A Ψ Q₀ Q tid hf W () c p s s' () := by
  rcases h with ⟨-, -, h⟩ | ⟨_, _, _, -, e, -⟩ | ⟨_, _, _, e, -⟩
  · exact h
  · cases e
  · cases e

section Build

variable {Q : Nat → Prop} {hf : Nat → Nat} {tid a : Nat} {W : List Nat}
  {cur cur' : DecCursor} {s s' : RunState}

/-- The invariant after an idle action that binds no fill and is neither
part of a split retain: the index empty, the fill unbound, the checks and
the release closure kept. -/
theorem DecInvCore.plain {φ : PhaseR} (hI : DecInvCore Q hf tid a W (φ, cur) s) {act : DecAct}
    (hr : cur.rest = act :: cur'.rest) (hfill' : cur'.fill = none)
    (hd' : DisciplineS Q (fun _ => False) hf [] s')
    (hm : (s'.mine a : Int) = s.mine a + act.weight)
    (hk : ∀ b, s'.g.pend.count (.staleCheck tid b) =
      if b = a ∧ cur'.rest.head? = some .incLand then 1 else 0)
    {φ' : PhaseR} (hc : DecRelInv tid s' φ') (hret : DecRetTok cur' s') :
    DecInvCore Q hf tid a [] (φ', cur') s' := by
  obtain ⟨hl, hfw, hw⟩ := hI.words_next hr hm
  refine ⟨hd', hI.scalar, hl, hfw, hw, fun d n e => ?_, fun d n k e => ?_, nofun, hk, hc, hret⟩
  · rw [hfill'] at e; cases e
  · rw [hfill'] at e; cases e

/-- The index is empty before an action that is no fill's start, store or
finish. -/
theorem DecInvCore.W_nil_of_act {φ : PhaseR} (hI : DecInvCore Q hf tid a W (φ, cur) s) {act : DecAct} {r : List DecAct}
    (hr : cur.rest = act :: r) (h0 : act ≠ .fillStart) (h1 : act ≠ .fillStore)
    (h2 : act ≠ .fillFinish) : W = [] :=
  hI.W_nil fun d n k e => by rw [hI.fill_none hr h0 h1 h2] at e; cases e

variable {Ψ : RetPolicy} {c p : Nat → Nat}

theorem decTemp_inc_false {act : DecAct} {r : List DecAct} (hr : cur.rest = act :: r) (h : act ≠ .incLand) :
    decide (cur.rest.head? = some DecAct.incLand) = false := by
  rw [hr]; simpa using h

/-- **A whole increment of `a`** (`incImm`, `incSkip`): `AtomicTempLabel.incImm`. -/
theorem DecInvCore.arm_inc (hI : DecInvCore Q hf tid a W (.idle, cur) s) {act : DecAct}
    (hact : act = .incImm ∨ act = .incSkip) (hr : cur.rest = act :: cur'.rest)
    (hown : OwnE_R A Ψ Q Q tid hf W .idle c p s s' .idle)
    (hpair : cur'.pair = cur.pair) (hfill' : cur'.fill = cur.fill)
    (hc0 : ∀ q, c q = 0) (hp1 : ∀ q, p q = single a q) (hE : EnvPrimX A c p s.g s'.g)
    (ho : ∃ o, s.g.V.heap a = some o) :
    DecInvCore Q hf tid a (s.g.callW W s'.g) (.idle, cur') s' ∧
      TempLabel A Ψ Q Q tid hf a PhaseR Unit relOfR (ScalarFillLab A) W .idle c p s s' .idle
        (decTemp a cur s) (decTemp a cur' s') (DecStepEv a s .idle cur cur') := by
  have ha3 : act ≠ .incCheck := by rcases hact with rfl | rfl <;> nofun
  have ha4 : act ≠ .incLand := by rcases hact with rfl | rfl <;> nofun
  have hW : W = [] := hI.W_nil_of_act hr (by rcases hact with rfl | rfl <;> nofun)
    (by rcases hact with rfl | rfl <;> nofun) (by rcases hact with rfl | rfl <;> nofun)
  subst hW
  have hseq := hown.idle_seqOwn
  have hpend : s'.g.pend = s.g.pend := hE.2.2.2.2.2.2.2.2
  have hnw : ¬ WriterEdge tid [] s s' :=
    WriterEdge.not_nil_of_writers (by unfold GState.writers; rw [hpend])
  have hcw := WriterEdge.callW_nil_of_not hnw
  have hd' := SeqR.own_disc (Or.inl ⟨rfl, rfl, hseq⟩) hI.disc (fun _ h => h) (fun _ h hn => absurd h hn)
  rw [hcw] at hd' ⊢
  have hmine := hseq.notW_mine hnw
  have hma : s'.mine a = s.mine a + 1 := by rw [hmine]; simp [hc0 a, hp1 a]
  have hfn : cur.fill = none := hI.fill_none hr (by rcases hact with rfl | rfl <;> nofun)
    (by rcases hact with rfl | rfl <;> nofun) (by rcases hact with rfl | rfl <;> nofun)
  obtain ⟨o, ho⟩ := ho
  refine ⟨hI.plain hr (by rw [hfill', hfn]) hd'
    (by rw [hma]; rcases hact with rfl | rfl <;> simp [DecAct.weight])
    (hI.checks_next hr ha3 ha4 fun b => by rw [hpend])
    (φ' := .idle) (by
      have hrel := hI.rel
      have : s'.g.releasers = s.g.releasers :=
        GState.releasers_congr hpend hE.2.2.2.2.1 (by rw [hE.2.2.2.2.2.2.2.1])
      show ClosedEntry tid s'.g; unfold ClosedEntry; rw [this]; exact hrel)
    (hI.retired.of_seq hseq hpair hE.2.2.2.2.2.1), ?_⟩
  have hev : DecStepEv a s .idle cur cur' = [TempEv.ofInc o.1.rc] := by
    rw [DecStepEv.of_action hr]; rcases hact with rfl | rfl <;> simp [DecAct.ev, ho]
  have ht : decTemp a cur s = ⟨s.mine a, decPairS cur, false, ()⟩ := by
    simp only [decTemp, decTemp_inc_false hr ha4]
  have ht' : decTemp a cur' s' = ⟨s.mine a + 1, decPairS cur, false, ()⟩ := by
    simp only [decTemp, hma, decPairS, hpair, decide_eq_false (hI.next_head hr ha3)]
  rw [hev, ht, ht']
  exact .atomic rfl rfl hnw (.incImm hseq hE hc0 hp1 ho)

end Build

/-! ## The arms on `a` -/

theorem DecRoles.not_pairS {a : Nat} {cur : DecCursor} (h : DecRoles a cur) : a ∉ decPairS cur := by
  intro hm
  have hnd := (List.nodup_cons.mp h.1).1
  apply hnd
  unfold decPairS at hm
  split at hm
  · rename_i site q m e
    simp only [List.mem_singleton] at hm; subst hm
    unfold DecCursor.addrs DecCursor.liveAddrs
    rw [e]; cases site <;> simp
  · cases hm

section ArmsA

variable {Q : Nat → Prop} {hf : Nat → Nat} {tid a : Nat} {W : List Nat}
  {cur cur' : DecCursor} {s s' : RunState} {Ψ : RetPolicy} {c p : Nat → Nat}

theorem DecRelInv.idle_of {s s' : RunState} (h : s'.g.releasers = s.g.releasers)
    (hc : DecRelInv tid s .idle) : DecRelInv tid s' .idle := by
  show tid ∉ s'.g.releasers; rw [h]; exact hc

/-- **A stale skip** (`incStale`): `AtomicTempLabel.incStale`. -/
theorem DecInvCore.arm_stale (hI : DecInvCore Q hf tid a W (.idle, cur) s)
    (hr : cur.rest = .incStale :: cur'.rest)
    (hown : OwnE_R A Ψ Q Q tid hf W .idle c p s s' .idle)
    (hpair : cur'.pair = cur.pair) (hfill' : cur'.fill = cur.fill)
    (hc0 : ∀ q, c q = 0) (hp1 : ∀ q, p q = single a q) (hS : StaleSkip A a 1 s.g s'.g) :
    DecInvCore Q hf tid a (s.g.callW W s'.g) (.idle, cur') s' ∧
      TempLabel A Ψ Q Q tid hf a PhaseR Unit relOfR (ScalarFillLab A) W .idle c p s s' .idle
        (decTemp a cur s) (decTemp a cur' s') (DecStepEv a s .idle cur cur') := by
  have hW : W = [] := hI.W_nil_of_act hr nofun nofun nofun
  subst hW
  have hseq := hown.idle_seqOwn
  have hpend : s'.g.pend = s.g.pend := hS.facts.2.2.2.2.2.2.2.2
  have hnw : ¬ WriterEdge tid [] s s' := WriterEdge.not_nil_of_writers hS.writers
  have hcw := WriterEdge.callW_nil_of_not hnw
  have hd' := SeqR.own_disc (Or.inl ⟨rfl, rfl, hseq⟩) hI.disc (fun _ h => h) (fun _ h hn => absurd h hn)
  rw [hcw] at hd' ⊢
  have hma : s'.mine a = s.mine a + 1 := by rw [hseq.notW_mine hnw]; simp [hc0 a, hp1 a]
  have hfn : cur.fill = none := hI.fill_none hr nofun nofun nofun
  refine ⟨hI.plain hr (by rw [hfill', hfn]) hd' (by rw [hma]; simp [DecAct.weight])
    (hI.checks_next hr nofun nofun fun b => by rw [hpend])
    (DecRelInv.idle_of hS.releasers hI.rel) (hI.retired.of_seq hseq hpair hS.facts.2.2.2.2.2.1), ?_⟩
  have hev : DecStepEv a s .idle cur cur' = [.inc true] := by
    rw [DecStepEv.of_action hr]; rfl
  have ht : decTemp a cur s = ⟨s.mine a, decPairS cur, false, ()⟩ := by
    simp only [decTemp, decTemp_inc_false hr (act := .incStale) nofun]
  have ht' : decTemp a cur' s' = ⟨s.mine a + 1, decPairS cur, false, ()⟩ := by
    simp only [decTemp, hma, decPairS, hpair, decide_eq_false (hI.next_head hr nofun)]
  rw [hev, ht, ht']
  exact .atomic rfl rfl hnw (.incStale hseq hS hc0 hp1)

/-- **A split retain's check** (`incCheck`): `AtomicTempLabel.incCheck`. -/
theorem DecInvCore.arm_check (hI : DecInvCore Q hf tid a W (.idle, cur) s)
    (hr : cur.rest = .incCheck :: cur'.rest)
    (hown : OwnE_R A Ψ Q Q tid hf W .idle c p s s' .idle)
    (hpair : cur'.pair = cur.pair) (hfill' : cur'.fill = cur.fill)
    (hP : PendStepX A c p s.g s'.g) (hrec : s'.g.pend = .staleCheck tid a :: s.g.pend) :
    DecInvCore Q hf tid a (s.g.callW W s'.g) (.idle, cur') s' ∧
      TempLabel A Ψ Q Q tid hf a PhaseR Unit relOfR (ScalarFillLab A) W .idle c p s s' .idle
        (decTemp a cur s) (decTemp a cur' s') (DecStepEv a s .idle cur cur') := by
  have hW : W = [] := hI.W_nil_of_act hr nofun nofun nofun
  subst hW
  have hseq := hown.idle_seqOwn
  have hwr : s'.g.writers = s.g.writers := by
    unfold GState.writers; rw [hrec]; exact List.filterMap_cons_none rfl
  have hnw : ¬ WriterEdge tid [] s s' := WriterEdge.not_nil_of_writers hwr
  have hcw := WriterEdge.callW_nil_of_not hnw
  have hd' := SeqR.own_disc (Or.inl ⟨rfl, rfl, hseq⟩) hI.disc (fun _ h => h) (fun _ h hn => absurd h hn)
  rw [hcw] at hd' ⊢
  obtain ⟨rfl, rfl⟩ := hP.check_cp hrec
  have hma : s'.mine a = s.mine a := by rw [hseq.notW_mine hnw]; simp
  have hfn : cur.fill = none := hI.fill_none hr nofun nofun nofun
  have hnext : cur'.rest.head? = some .incLand := by
    have := hI.land; rw [hr] at this
    match h : cur'.rest, this with
    | [], h' => exact absurd rfl h'
    | y :: r, h' => simp only [List.head?_cons]; rw [h'.1.mpr rfl]
  have hframe := (hP.check_frame hrec).1
  refine ⟨hI.plain hr (by rw [hfill', hfn]) hd' (by rw [hma]; simp [DecAct.weight]) (fun b => ?_)
    (DecRelInv.idle_of ?_ hI.rel) ?_, ?_⟩
  · rw [hrec, List.count_cons, hI.checks b, hr]
    by_cases hb : b = a
    · subst hb; simp [hnext]
    · simp [hb, Ne.symm hb]
  · apply GState.releasers_of_pendRel _ (by rw [hframe]) (by rw [hframe])
    rw [hrec]; exact List.filterMap_cons_none rfl
  · exact hI.retired.of_seq hseq hpair (by rw [hframe])
  have hev : DecStepEv a s .idle cur cur' = [] := by
    rw [DecStepEv.of_action hr]; rfl
  have ht : decTemp a cur s = ⟨s.mine a, decPairS cur, false, ()⟩ := by
    simp only [decTemp, decTemp_inc_false hr (act := .incCheck) nofun]
  have ht' : decTemp a cur' s' = ⟨s.mine a, decPairS cur, true, ()⟩ := by
    simp only [decTemp, hma, decPairS, hpair, hnext, decide_true]
  rw [hev, ht, ht']
  exact .atomic rfl rfl hnw (.incCheck hseq hP hrec)

/-- **A split retain's landing** (`incLand`): `AtomicTempLabel.incLand`. -/
theorem DecInvCore.arm_land (hI : DecInvCore Q hf tid a W (.idle, cur) s)
    (hr : cur.rest = .incLand :: cur'.rest)
    (hown : OwnE_R A Ψ Q Q tid hf W .idle c p s s' .idle)
    (hpair : cur'.pair = cur.pair) (hfill' : cur'.fill = cur.fill)
    (hc0 : ∀ q, c q = 0) (hp1 : ∀ q, p q = single a q) (hL : CheckedLand A tid a 1 s.g s'.g) :
    DecInvCore Q hf tid a (s.g.callW W s'.g) (.idle, cur') s' ∧
      TempLabel A Ψ Q Q tid hf a PhaseR Unit relOfR (ScalarFillLab A) W .idle c p s s' .idle
        (decTemp a cur s) (decTemp a cur' s') (DecStepEv a s .idle cur cur') := by
  have hW : W = [] := hI.W_nil_of_act hr nofun nofun nofun
  subst hW
  have hseq := hown.idle_seqOwn
  have hnw : ¬ WriterEdge tid [] s s' := WriterEdge.not_nil_of_writers hL.writers
  have hcw := WriterEdge.callW_nil_of_not hnw
  have hd' := SeqR.own_disc (Or.inl ⟨rfl, rfl, hseq⟩) hI.disc (fun _ h => h) (fun _ h hn => absurd h hn)
  rw [hcw] at hd' ⊢
  have hma : s'.mine a = s.mine a + 1 := by rw [hseq.notW_mine hnw]; simp [hc0 a, hp1 a]
  have hfn : cur.fill = none := hI.fill_none hr nofun nofun nofun
  have hnext := hI.next_head hr (act := .incLand) nofun
  refine ⟨hI.plain hr (by rw [hfill', hfn]) hd' (by rw [hma]; simp [DecAct.weight]) (fun b => ?_)
    (DecRelInv.idle_of hL.releasers hI.rel)
    (hI.retired.of_seq hseq hpair hL.facts.2.2.2.2.2.2.1), ?_⟩
  · have hb := hI.checks b
    rw [hr] at hb
    rw [hL.facts.2.2.2.2.2.2.2.2.2, List.count_erase, hb]
    by_cases hba : b = a
    · subst hba; simp [hnext]
    · simp [hba, Ne.symm hba, hnext]
  have hev : DecStepEv a s .idle cur cur' = [.inc false] := by
    rw [DecStepEv.of_action hr]; rfl
  have ht : decTemp a cur s = ⟨s.mine a, decPairS cur, true, ()⟩ := by
    simp only [decTemp, hr, List.head?_cons, decide_true]
  have ht' : decTemp a cur' s' = ⟨s.mine a + 1, decPairS cur, false, ()⟩ := by
    simp only [decTemp, hma, decPairS, hpair, decide_eq_false hnext]
  rw [hev, ht, ht']
  exact .atomic rfl rfl hnw (.incLand hseq hL hc0 hp1)

end ArmsA

section ArmsB

variable {Q : Nat → Prop} {hf : Nat → Nat} {tid a : Nat} {W : List Nat}
  {cur cur' : DecCursor} {s s' : RunState} {Ψ : RetPolicy} {c p : Nat → Nat}

theorem PendingOp.count_staleCheck_cons_release (t b t' x : Nat) (l : List PendingOp) :
    (PendingOp.release t' x :: l).count (.staleCheck t b) = l.count (.staleCheck t b) := by
  simp

theorem PendingOp.count_staleCheck_erase_release (t b t' x : Nat) (l : List PendingOp) :
    (l.erase (.release t' x)).count (.staleCheck t b) = l.count (.staleCheck t b) := by
  rw [List.count_erase]; simp

/-- **A whole drop of `a` that does not free it** (`decWhole`): `AtomicTempLabel.dec`. -/
theorem DecInvCore.arm_dec (hI : DecInvCore Q hf tid a W (.idle, cur) s) {site : DecDropSite}
    (hr : cur.rest = .decWhole site :: cur'.rest)
    (hown : OwnE_R A Ψ Q Q tid hf W .idle c p s s' .idle)
    (hpair : cur'.pair = cur.pair) (hfill' : cur'.fill = cur.fill)
    (hc1 : ∀ q, c q = single a q) (hp0 : ∀ q, p q = 0) (hE : EnvPrimX A c p s.g s'.g)
    {o : Obj} {rc' : Int} (ho : s.g.V.heap a = some o) (hdr : decRef o.1.rc = some rc')
    (hH : s'.g.V.heap = s.g.V.heap.setRc a rc') :
    DecInvCore Q hf tid a (s.g.callW W s'.g) (.idle, cur') s' ∧
      TempLabel A Ψ Q Q tid hf a PhaseR Unit relOfR (ScalarFillLab A) W .idle c p s s' .idle
        (decTemp a cur s) (decTemp a cur' s') (DecStepEv a s .idle cur cur') := by
  have hW : W = [] := hI.W_nil_of_act hr nofun nofun nofun
  subst hW
  have hseq := hown.idle_seqOwn
  have hpend : s'.g.pend = s.g.pend := hE.2.2.2.2.2.2.2.2
  have hnw : ¬ WriterEdge tid [] s s' :=
    WriterEdge.not_nil_of_writers (by unfold GState.writers; rw [hpend])
  have hcw := WriterEdge.callW_nil_of_not hnw
  have hd' := SeqR.own_disc (Or.inl ⟨rfl, rfl, hseq⟩) hI.disc (fun _ h => h) (fun _ h hn => absurd h hn)
  rw [hcw] at hd' ⊢
  have hcons := hseq.notW_consumed hnw a
  rw [hc1 a, single_self] at hcons
  have hma : s.mine a = s'.mine a + 1 := by
    rw [hseq.notW_mine hnw]; simp [hc1 a, hp0 a]; omega
  have hfn : cur.fill = none := hI.fill_none hr nofun nofun nofun
  refine ⟨hI.plain hr (by rw [hfill', hfn]) hd' (by rw [hma]; simp only [DecAct.weight]; push_cast; omega)
    (hI.checks_next hr nofun nofun fun b => by rw [hpend])
    (DecRelInv.idle_of (GState.releasers_congr hpend hE.2.2.2.2.1 (by rw [hE.2.2.2.2.2.2.2.1]))
      hI.rel) (hI.retired.of_seq hseq hpair hE.2.2.2.2.2.1), ?_⟩
  have hev : DecStepEv a s .idle cur cur' = [.dec o.1.rc] := by
    rw [DecStepEv.of_action hr]; simp [DecAct.ev, ho]
  have ht : decTemp a cur s = ⟨s'.mine a + 1, decPairS cur, false, ()⟩ := by
    simp only [decTemp, hma, decTemp_inc_false hr (act := .decWhole site) nofun]
  have ht' : decTemp a cur' s' = ⟨s'.mine a, decPairS cur, false, ()⟩ := by
    simp only [decTemp, decPairS, hpair, decide_eq_false (hI.next_head hr nofun)]
  rw [hev, ht, ht']
  exact .atomic rfl rfl hnw (.dec hseq hc1 hp0 ho ⟨rc', hdr, hH⟩
    (PrimX.decWhole hE.1 hc1 hp0 ho hdr hH))

/-- **A split release's check on `a`** (`relCheck`): `TempLabel.relCheck`, tagged. -/
theorem DecInvCore.arm_relCheck (hI : DecInvCore Q hf tid a W (.idle, cur) s) {site : DecDropSite}
    (hr : cur.rest = .relCheck site :: cur'.rest) {rcT : Int}
    (hown : OwnE_R A Ψ Q Q tid hf W .idle c p s s' (.rel a rcT true))
    (hR : OwnRel A tid hf W (.check a rcT) c p s s')
    (hpair : cur'.pair = cur.pair) (hfill' : cur'.fill = cur.fill) (hS : a ∉ decPairS cur) :
    DecInvCore Q hf tid a (s.g.callW W s'.g) (.rel a rcT true, cur') s' ∧
      TempLabel A Ψ Q Q tid hf a PhaseR Unit relOfR (ScalarFillLab A) W .idle c p s s'
        (.rel a rcT true) (decTemp a cur s) (decTemp a cur' s')
        (DecStepEv a s (.rel a rcT true) cur cur') := by
  have hW : W = [] := hI.W_nil_of_act hr nofun nofun nofun
  subst hW
  have hd' := SeqR.own_disc hown hI.disc (fun _ h => h) (fun _ h hn => absurd h hn)
  have hcw : s.g.callW [] s'.g = [] := GState.callW_nil (by
    rw [hR.writers_eq]; exact fun w hw => List.mem_map_of_mem hw)
  rw [hcw] at hd' ⊢
  have hfn : cur.fill = none := hI.fill_none hr nofun nofun nofun
  obtain ⟨hma, hpend, hraw, hmt⟩ : s.mine a = s'.mine a + 1 ∧ s'.g.pend = .release tid a :: s.g.pend ∧
      s'.g.raw = s.g.raw ∧ s'.mineTok = s.mineTok := by
    cases hR with
    | check _ _ _ _ _ _ _ _ _ _ _ _ _ _ raw _ _ pend owned mine _ _ _ mineTok =>
      rw [mine]; exact ⟨by simp only [single_self]; omega, pend, raw, mineTok⟩
  refine ⟨hI.plain hr (by rw [hfill', hfn]) hd' (by rw [hma]; simp only [DecAct.weight]; push_cast; omega)
    (hI.checks_next hr nofun nofun fun b => by
      rw [hpend, PendingOp.count_staleCheck_cons_release]) (φ' := .rel a rcT true) trivial
    (hI.retired.keep hpair (fun _ hb _ => by rw [hmt]; exact hb) (fun _ hb => by rw [hraw]; exact hb)), ?_⟩
  have hev : DecStepEv a s (.rel a rcT true) cur cur' = [.dec rcT] := by
    rw [DecStepEv.of_action hr]; rfl
  have ht : decTemp a cur s = ⟨s'.mine a + 1, decPairS cur, false, ()⟩ := by
    simp only [decTemp, hma, decTemp_inc_false hr (act := .relCheck site) nofun]
  have ht' : decTemp a cur' s' = ⟨s'.mine a, decPairS cur, false, ()⟩ := by
    simp only [decTemp, decPairS, hpair, decide_eq_false (hI.next_head hr nofun)]
  rw [hev, ht, ht']
  exact .relCheck hR rfl rfl hS rfl rfl rfl rfl (fun _ => ⟨rfl, rfl, rfl⟩) nofun

/-- **A split release's landing on `a`** (`relLand`): `TempLabel.relLand`. -/
theorem DecInvCore.arm_relLand {rcT : Int} (hI : DecInvCore Q hf tid a W (.rel a rcT true, cur) s)
    (hr : cur.rest = .relLand :: cur'.rest)
    (hown : OwnE_R A Ψ Q Q tid hf W (.rel a rcT true) c p s s' .idle)
    (hR : OwnRel A tid hf W (.commit a) c p s s')
    (hpair : cur'.pair = cur.pair) (hfill' : cur'.fill = cur.fill) (hS : a ∉ decPairS cur) :
    DecInvCore Q hf tid a (s.g.callW W s'.g) (.idle, cur') s' ∧
      TempLabel A Ψ Q Q tid hf a PhaseR Unit relOfR (ScalarFillLab A) W (.rel a rcT true) c p s s'
        .idle (decTemp a cur s) (decTemp a cur' s') (DecStepEv a s .idle cur cur') := by
  have hW : W = [] := hI.W_nil_of_act hr nofun nofun nofun
  subst hW
  have hd' := SeqR.own_disc hown hI.disc (fun _ h => h) (fun _ h hn => absurd h hn)
  have hcw : s.g.callW [] s'.g = [] := GState.callW_nil (by
    rw [hR.writers_eq]; exact fun w hw => List.mem_map_of_mem hw)
  rw [hcw] at hd' ⊢
  have hfn : cur.fill = none := hI.fill_none hr nofun nofun nofun
  obtain ⟨hma, hpend, hraw, hmt⟩ : s'.mine a = s.mine a ∧ s'.g.pend = s.g.pend.erase (.release tid a) ∧
      s'.g.raw = s.g.raw ∧ s'.mineTok = s.mineTok := by
    cases hR with
    | commit _ _ _ _ _ _ _ _ _ _ _ _ _ raw _ _ pend mine _ mineTok => rw [mine]; exact ⟨rfl, pend, raw, mineTok⟩
  refine ⟨hI.plain hr (by rw [hfill', hfn]) hd' (by rw [hma]; simp [DecAct.weight])
    (hI.checks_next hr nofun nofun fun b => by
      rw [hpend, PendingOp.count_staleCheck_erase_release])
    (hR.commit_closed hI.disc.pendWF.relNodup)
    (hI.retired.keep hpair (fun _ hb _ => by rw [hmt]; exact hb) (fun _ hb => by rw [hraw]; exact hb)), ?_⟩
  have hev : DecStepEv a s .idle cur cur' = [] := by
    rw [DecStepEv.of_action hr]; rfl
  have ht : decTemp a cur' s' = decTemp a cur s := by
    simp only [decTemp, hma, decPairS, hpair, decide_eq_false (hI.next_head hr nofun),
      decTemp_inc_false hr (act := .relLand) nofun]
  rw [hev, ht]
  exact .relLand rfl rfl (fun _ => rfl) hS (decTemp_inc_false hr (act := .relLand) nofun) (.inl hR)

end ArmsB

/-! ## The ordinary own edges -/

section ArmsOwn

variable {Q : Nat → Prop} {hf : Nat → Nat} {tid a : Nat} {W : List Nat}
  {cur cur' : DecCursor} {s s' : RunState} {Ψ : RetPolicy} {c p : Nat → Nat}

/-- **An ordinary own action** (an allocation, a pair's free, the zero's
counts): `TempLabel.own`, the accounting kept. -/
theorem DecInvCore.arm_own (hI : DecInvCore Q hf tid a W (.idle, cur) s) {act : DecAct}
    (hr : cur.rest = act :: cur'.rest) (h0 : act ≠ .fillStart) (h1 : act ≠ .fillStore)
    (h2 : act ≠ .fillFinish) (h3 : act ≠ .incCheck) (h4 : act ≠ .incLand) (hw0 : act.weight = 0)
    (hev0 : ∀ φ', act.ev a s φ' = [])
    (hown : OwnE_R A Ψ Q Q tid hf W .idle c p s s' .idle)
    (hfill' : cur'.fill = none ∨ ∃ d n, act = .fillAlloc n ∧ cur'.fill = some (.allocated d n))
    (hnw : W = [] → ¬ WriterEdge tid [] s s')
    (hk : ∀ b, s'.g.pend.count (.staleCheck tid b) = s.g.pend.count (.staleCheck tid b))
    (hrel : s'.g.releasers = s.g.releasers)
    (hS : decPairS cur' = decPairS cur) (hma : s'.mine a = s.mine a) (hca : c a = 0)
    (hhold : ∀ q ∈ decPairS cur, c q = 0 ∧ p q = 0 ∧ s'.g.V.heap q = s.g.V.heap q)
    (hret : DecRetTok cur' s') :
    DecInvCore Q hf tid a (s.g.callW W s'.g) (.idle, cur') s' ∧
      TempLabel A Ψ Q Q tid hf a PhaseR Unit relOfR (ScalarFillLab A) W .idle c p s s' .idle
        (decTemp a cur s) (decTemp a cur' s') (DecStepEv a s .idle cur cur') := by
  have hW : W = [] := hI.W_nil_of_act hr h0 h1 h2
  subst hW
  have hnw := hnw rfl
  have hseq := hown.idle_seqOwn
  have hcw := WriterEdge.callW_nil_of_not hnw
  have hd' := SeqR.own_disc (Or.inl ⟨rfl, rfl, hseq⟩) hI.disc (fun _ h => h) (fun _ h hn => absurd h hn)
  rw [hcw] at hd' ⊢
  obtain ⟨hl, hfw, hww⟩ := hI.words_next hr (s' := s') (by rw [hma, hw0]; simp)
  have hck := hI.checks_next hr h3 h4 hk
  have hinv : DecInvCore Q hf tid a [] (.idle, cur') s' := by
    refine ⟨hd', hI.scalar, hl, hfw, hww, fun d n e => ?_, fun d n k e => ?_, nofun, hck,
      DecRelInv.idle_of hrel hI.rel, hret⟩
    · rcases hfill' with e' | ⟨d', n', rfl, e'⟩
      · rw [e'] at e; cases e
      · rw [e'] at e; cases e
        have := hI.fillW; rw [hr] at this
        exact this.1
    · rcases hfill' with e' | ⟨d', n', rfl, e'⟩ <;> (rw [e'] at e; cases e)
  refine ⟨hinv, ?_⟩
  have hev : DecStepEv a s .idle cur cur' = [] := by rw [DecStepEv.of_action hr]; exact hev0 _
  have ht : decTemp a cur' s' = decTemp a cur s := by
    simp only [decTemp, hma, hS, decide_eq_false (hI.next_head hr h3), decTemp_inc_false hr h4]
  rw [hev, ht]
  exact .own rfl rfl hnw hseq (by simp only [decTemp]; omega) (decTemp_inc_false hr h4) hhold

/-- **A private own edge**: `TempLabel.own`, the cursor and the accounting kept. -/
theorem DecInvCore.arm_priv (hI : DecInvCore Q hf tid a W (.idle, cur) s)
    (hnl : ∀ rest, cur.rest ≠ .incLand :: rest)
    (hns : ∀ dst n done, cur.fill ≠ some (.started dst n done))
    (hown : OwnE_R A Ψ Q Q tid hf W .idle c p s s' .idle)
    (hnw : ¬ WriterEdge tid W s s') (hpend : s'.g.pend = s.g.pend)
    (hdm : s'.g.dels = s.g.dels ∧ s'.g.marks = s.g.marks)
    (hma : s'.mine a = s.mine a) (hca : c a = 0)
    (hhold : ∀ q ∈ decPairS cur, c q = 0 ∧ p q = 0 ∧ s'.g.V.heap q = s.g.V.heap q)
    (hret : DecRetTok cur s') :
    DecInvCore Q hf tid a (s.g.callW W s'.g) (.idle, cur) s' ∧
      TempLabel A Ψ Q Q tid hf a PhaseR Unit relOfR (ScalarFillLab A) W .idle c p s s' .idle
        (decTemp a cur s) (decTemp a cur s') (DecStepEv a s .idle cur cur) := by
  have hW : W = [] := hI.W_nil hns
  subst hW
  have hseq := hown.idle_seqOwn
  have hcw := WriterEdge.callW_nil_of_not hnw
  have hd' := SeqR.own_disc (Or.inl ⟨rfl, rfl, hseq⟩) hI.disc (fun _ h => h) (fun _ h hn => absurd h hn)
  rw [hcw] at hd' ⊢
  have hinc : decide (cur.rest.head? = some DecAct.incLand) = false := by
    apply decide_eq_false
    intro h
    match e : cur.rest, h with
    | y :: r, h' => simp at h'; subst h'; exact hnl r e
  refine ⟨⟨hd', hI.scalar, hI.land, hI.fillW, by rw [hma]; exact hI.mineW, hI.alloc, hI.started,
    nofun, fun b => by rw [hpend]; exact hI.checks b,
    DecRelInv.idle_of (GState.releasers_congr hpend hdm.1 (by rw [hdm.2])) hI.rel, hret⟩, ?_⟩
  have ht : decTemp a cur s' = decTemp a cur s := by simp only [decTemp, hma]
  rw [DecStepEv.of_same, ht]
  exact .own rfl rfl hnw hseq (by simp only [decTemp]; omega) hinc hhold

end ArmsOwn

/-! ## The pair's adoption and retirement -/

section ArmsPair

variable {Q : Nat → Prop} {hf : Nat → Nat} {tid a : Nat} {W : List Nat} {φ : PhaseR}
  {cur cur' : DecCursor} {s s' : RunState} {Ψ : RetPolicy} {c p : Nat → Nat}

theorem DecInvCore.noCheck_of (hI : DecInvCore Q hf tid a W (φ, cur) s) {act : DecAct} {r : List DecAct}
    (hr : cur.rest = act :: r) (h4 : act ≠ .incLand) : ∀ b, .staleCheck tid b ∉ s.g.pend := by
  intro b hb
  have := hI.checks b
  rw [hr] at this
  simp [h4] at this
  exact List.count_eq_zero.mp this hb

/-- **The pair's adoption** (`adoptPair`): `AtomicTempLabel.store`, the
pair the new holder of one of the call's references to `a`. -/
theorem DecInvCore.arm_store (hI : DecInvCore Q hf tid a W (.idle, cur) s) {site : DecPairSite}
    (hr : cur.rest = .adoptPair site :: cur'.rest)
    (hown : OwnE_R A Ψ Q Q tid hf W .idle c p s s' .idle)
    (hfill' : cur'.fill = cur.fill) (hp0 : cur.pair = none) {q m : Nat}
    (hp1 : cur'.pair = some (.live site q m)) (hqa : q ≠ a) {o' : Obj}
    (hD : DecAdopts A c p s s' q o') (hcnt : o'.2.refs.count a = 1) :
    DecInvCore Q hf tid a (s.g.callW W s'.g) (.idle, cur') s' ∧
      TempLabel A Ψ Q Q tid hf a PhaseR Unit relOfR (ScalarFillLab A) W .idle c p s s' .idle
        (decTemp a cur s) (decTemp a cur' s') (DecStepEv a s .idle cur cur') := by
  have hW : W = [] := hI.W_nil_of_act hr nofun nofun nofun
  subst hW
  have hseq := hown.idle_seqOwn
  obtain ⟨hcf, hpf, -, -⟩ := hD.facts
  obtain ⟨hA, hq0, hq1⟩ := hD
  obtain ⟨hnw, hpend, hmarks⟩ := OwnStepS.allocAct hseq hA
    (.inl fun e => by rw [e, hq0] at hq1; cases hq1) (hI.noCheck_of hr nofun)
  have hcw := WriterEdge.callW_nil_of_not hnw
  have hd' := SeqR.own_disc (Or.inl ⟨rfl, rfl, hseq⟩) hI.disc (fun _ h => h) (fun _ h hn => absurd h hn)
  rw [hcw] at hd' ⊢
  have hcons := hseq.notW_consumed hnw a
  rw [hcf a, hcnt] at hcons
  have hma : s.mine a = s'.mine a + 1 := by
    rw [hseq.notW_mine hnw]; simp only []; rw [hcf a, hpf a, hcnt, single_ne (Ne.symm hqa)]; omega
  have hfn : cur.fill = none := hI.fill_none hr nofun nofun nofun
  refine ⟨hI.plain hr (by rw [hfill', hfn]) hd' (by rw [hma]; simp only [DecAct.weight]; push_cast; omega)
    (hI.checks_next hr nofun nofun fun b => by rw [hpend])
    (DecRelInv.idle_of (GState.releasers_congr hpend hA.kept.2.2 (by rw [hmarks])) hI.rel)
    (fun site q' e he => by rw [hp1] at he; cases he), ?_⟩
  have hev : DecStepEv a s .idle cur cur' = [] := by rw [DecStepEv.of_action hr]; rfl
  have ht : decTemp a cur s = ⟨s'.mine a + 1, [], false, ()⟩ := by
    simp only [decTemp, hma, decPairS, hp0, decTemp_inc_false hr (act := .adoptPair site) nofun]
  have ht' : decTemp a cur' s' = ⟨s'.mine a, [q], false, ()⟩ := by
    simp only [decTemp, decPairS, hp1, decide_eq_false (hI.next_head hr nofun)]
  rw [hev, ht, ht']
  exact .atomic rfl rfl hnw (.store (k := 1) hseq hA hqa hq0 hq1 hcnt Nat.one_pos nofun)

/-- **The pair's retirement** (`retirePair`): `AtomicTempLabel.retire`, its
reference to `a` back among the call's. -/
theorem DecInvCore.arm_retire (hI : DecInvCore Q hf tid a W (.idle, cur) s)
    (hr : cur.rest = .retirePair :: cur'.rest)
    (hown : OwnE_R A Ψ Q Q tid hf W .idle c p s s' .idle)
    (hfill' : cur'.fill = cur.fill) {site : DecPairSite} {q m e : Nat}
    (hp0 : cur.pair = some (.live site q m)) (hp1 : cur'.pair = some (.retired site q e))
    (hqa : q ≠ a) (hA : AllocStep A c p s.g s'.g) {o : Obj} (ho : s.g.V.heap q = some o)
    (ho' : s'.g.V.heap q = none) (hcnt : o.2.refs.count a = 1) (hmt : s'.mineTok (q, e))
    (hrw : (q, e) ∈ s'.g.raw) :
    DecInvCore Q hf tid a (s.g.callW W s'.g) (.idle, cur') s' ∧
      TempLabel A Ψ Q Q tid hf a PhaseR Unit relOfR (ScalarFillLab A) W .idle c p s s' .idle
        (decTemp a cur s) (decTemp a cur' s') (DecStepEv a s .idle cur cur') := by
  have hW : W = [] := hI.W_nil_of_act hr nofun nofun nofun
  subst hW
  have hseq := hown.idle_seqOwn
  obtain ⟨hcf, hpf, -⟩ := hA.retire_facts ho ho'
  obtain ⟨hnw, hpend, hmarks⟩ := OwnStepS.allocAct hseq hA
    (.inl fun e => by rw [e, ho] at ho'; cases ho') (hI.noCheck_of hr nofun)
  have hcw := WriterEdge.callW_nil_of_not hnw
  have hd' := SeqR.own_disc (Or.inl ⟨rfl, rfl, hseq⟩) hI.disc (fun _ h => h) (fun _ h hn => absurd h hn)
  rw [hcw] at hd' ⊢
  have hma : s'.mine a = s.mine a + 1 := by
    rw [hseq.notW_mine hnw]; simp only []; rw [hcf a, hpf a, hcnt, single_ne (Ne.symm hqa)]; omega
  have hfn : cur.fill = none := hI.fill_none hr nofun nofun nofun
  refine ⟨hI.plain hr (by rw [hfill', hfn]) hd' (by rw [hma]; simp only [DecAct.weight]; push_cast; omega)
    (hI.checks_next hr nofun nofun fun b => by rw [hpend])
    (DecRelInv.idle_of (GState.releasers_congr hpend hA.kept.2.2 (by rw [hmarks])) hI.rel)
    (fun site' q' e' he => by
      rw [hp1] at he; cases he; exact ⟨hmt, hrw⟩), ?_⟩
  have hev : DecStepEv a s .idle cur cur' = [] := by rw [DecStepEv.of_action hr]; rfl
  have ht : decTemp a cur s = ⟨s.mine a, [q], false, ()⟩ := by
    simp only [decTemp, decPairS, hp0, decTemp_inc_false hr (act := .retirePair) nofun]
  have ht' : decTemp a cur' s' = ⟨s.mine a + o.2.refs.count a, [q].erase q, false, ()⟩ := by
    simp only [decTemp, decPairS, hp1, hma, hcnt, decide_eq_false (hI.next_head hr nofun),
      List.erase_cons_head]
  rw [hev, ht, ht']
  exact .atomic rfl rfl hnw (.retire hseq (List.mem_singleton_self q) hcf ho ho' hpf
    (fun q' hq' hne => absurd (List.mem_singleton.mp hq') hne))

end ArmsPair

/-! ## The fill's writer edges -/

theorem GState.callW_nil_start {g g' : GState} {w : EdgeWriter}
    (rec : g'.pend = .writer w :: g.pend) : ∀ d ∈ g.callW [] g', d = w.dst := by
  intro d hd
  unfold GState.callW at hd
  simp only [List.mem_filter, List.mem_map, decide_eq_true_eq, List.not_mem_nil, false_or] at hd
  obtain ⟨⟨x, hx, rfl⟩, hn⟩ := hd
  unfold GState.writers at hx
  rw [rec] at hx
  simp only [List.filterMap_cons, PendingOp.writer?] at hx
  rcases List.mem_cons.mp hx with rfl | hx
  · rfl
  · exact absurd ⟨x, hx, rfl⟩ hn

theorem decFillW_stored (dst n k : Nat) :
    (decFillW dst n k).stored (box 0) = decFillW dst n (k + 1) := by
  simp [EdgeWriter.stored, decFillW, EdgeWriter.owes, box_isScalar]

section ArmsFill

variable {Q : Nat → Prop} {hf : Nat → Nat} {tid a : Nat} {W : List Nat} {φ : PhaseR}
  {cur cur' : DecCursor} {s s' : RunState} {Ψ : RetPolicy} {c p : Nat → Nat}

/-- The call's references to `a` across a fill step of the scalar zero
fill, `a` not its destination. -/
theorem DecInvCore.fill_mine (hI : DecInvCore Q hf tid a W (φ, cur) s)
    (hseq : GRunS.seqOwn A Ψ Q Q tid hf W () c p s s' ()) {w : EdgeWriter}
    (hF : FillForm W w (box 0) s.g s'.g) (hP : PendStepX A c p s.g s'.g)
    (hop : w.op = .fill (box 0)) (hout : w.out = []) (hda : w.dst ≠ a) :
    s'.mine a = s.mine a := by
  have hm := OwnStepS.mine_of_fillForm hseq hI.disc hF hout
  have hk := hF.callPark hop (box_isScalar 0) (fun d => d ∈ W ∨ d ∈ s.g.callW W s'.g)
    (q := a) (Ne.symm hda)
  obtain ⟨hc0, hp0, -⟩ := hP.fillForm hF hop (box_isScalar 0)
  rw [hm]; simp only []; rw [hk, hc0 a, hp0 a]; omega

end ArmsFill

/-! ## Wiring the ordinary arms -/

section ArmsWire

variable {Q : Nat → Prop} {hf : Nat → Nat} {tid a : Nat} {W : List Nat}
  {cur cur' : DecCursor} {s s' : RunState} {Ψ : RetPolicy} {c p : Nat → Nat}

theorem decPairS_live {cur : DecCursor} {q : Nat} (h : q ∈ decPairS cur) :
    q ∈ cur.liveAddrs := by
  unfold decPairS at h
  split at h
  · rename_i site q' m e
    simp only [List.mem_singleton] at h; subst h
    unfold DecCursor.liveAddrs; rw [e]; cases site <;> simp
  · cases h

theorem decPairS_of_live {cur : DecCursor} {site : DecPairSite} {q m : Nat}
    (h : cur.pair = some (.live site q m)) : decPairS cur = [q] := by
  simp only [decPairS, h]

theorem decPairS_of_retired {cur : DecCursor} {site : DecPairSite} {q e : Nat}
    (h : cur.pair = some (.retired site q e)) : decPairS cur = [] := by
  simp only [decPairS, h]

theorem decPairS_of_none {cur : DecCursor} (h : cur.pair = none) : decPairS cur = [] := by
  simp only [decPairS, h]

/-- The live pair and the bound zero are apart. -/
theorem DecRoles.pair_ne_zero {cur : DecCursor} (h : DecRoles a cur) {site : DecPairSite}
    {q m z : Nat} (hp : cur.pair = some (.live site q m)) (hz : cur.zero = some z) : q ≠ z := by
  have hnd := (List.nodup_cons.mp h.1).2
  unfold DecCursor.addrs DecCursor.liveAddrs at hnd
  rw [hp, hz] at hnd
  rintro rfl
  cases site <;> simp [List.nodup_append] at hnd <;> simp_all

/-- The live pair's mate is apart from `a`. -/
theorem DecRoles.mate_ne {cur : DecCursor} (h : DecRoles a cur) {site : DecPairSite}
    {q m : Nat} (hp : cur.pair = some (.live site q m)) : m ≠ a ∧ q ≠ a := by
  have hnd := List.nodup_cons.mp h.1
  have hq : q ∈ cur.addrs := by
    unfold DecCursor.addrs DecCursor.liveAddrs; rw [hp]; cases site <;> simp
  refine ⟨?_, fun e => hnd.1 (e ▸ hq)⟩
  cases site with
  | basecaseLt =>
    have hz := h.2.2 q m hp
    have : m ∈ cur.addrs := by unfold DecCursor.addrs DecCursor.liveAddrs; rw [hz]; simp
    exact fun e => hnd.1 (e ▸ this)
  | chunksLoop =>
    have : m ∈ cur.addrs := by unfold DecCursor.addrs DecCursor.liveAddrs; rw [hp]; simp
    exact fun e => hnd.1 (e ▸ this)

/-- A pair's fields hold `a` once. -/
theorem DecRoles.fields_count {cur : DecCursor} (h : DecRoles a cur) {site : DecPairSite}
    {q m : Nat} (hp : cur.pair = some (.live site q m)) : (site.fields a m).count a = 1 := by
  have hm := (h.mate_ne hp).1
  cases site <;> simp [DecPairSite.fields, hm]

/-- A retired pair's block kept keeps it the call's raw token. -/
theorem DecRetTok.of_kept {cur cur' : DecCursor} {s s' : RunState} (h : DecRetTok cur s)
    (hp : cur'.pair = cur.pair) (hk : DecRetiredKept cur s s') : DecRetTok cur' s' :=
  fun site q e he => by
    rw [hp] at he
    obtain ⟨h1, h2⟩ := h site q e he
    obtain ⟨hc, -, hm, -⟩ := hk site q e he
    exact ⟨hm.mpr h1, List.count_pos_iff.mp (hc ▸ List.count_pos_iff.mpr h2)⟩

/-- **An ordinary own action, its kept objects**: `arm_own` from the
grammar's `DecKeepsBut` and an unchanged operation list. -/
theorem DecInvCore.arm_kept (hI : DecInvCore Q hf tid a W (.idle, cur) s) {act : DecAct}
    (hr : cur.rest = act :: cur'.rest) (h0 : act ≠ .fillStart) (h1 : act ≠ .fillStore)
    (h2 : act ≠ .fillFinish) (h3 : act ≠ .incCheck) (h4 : act ≠ .incLand) (hw0 : act.weight = 0)
    (hev0 : ∀ φ', act.ev a s φ' = [])
    (hown : OwnE_R A Ψ Q Q tid hf W .idle c p s s' .idle)
    (hfill' : cur'.fill = none ∨ ∃ d n, act = .fillAlloc n ∧ cur'.fill = some (.allocated d n))
    (hnw : W = [] → ¬ WriterEdge tid [] s s')
    (hpend : s'.g.pend = s.g.pend) (hdels : s'.g.dels = s.g.dels) (hmarks : s'.g.marks = s.g.marks)
    {ex : List Nat} (hkb : DecKeepsBut a cur ex c p s s') (hax : a ∉ ex)
    (hqx : ∀ q ∈ decPairS cur, q ∉ ex)
    (hS : decPairS cur' = decPairS cur) (hret : DecRetTok cur' s') :
    DecInvCore Q hf tid a (s.g.callW W s'.g) (.idle, cur') s' ∧
      TempLabel A Ψ Q Q tid hf a PhaseR Unit relOfR (ScalarFillLab A) W .idle c p s s' .idle
        (decTemp a cur s) (decTemp a cur' s') (DecStepEv a s .idle cur cur') := by
  obtain ⟨hca, -, -, hma, -⟩ := hkb a List.mem_cons_self hax
  exact hI.arm_own hr h0 h1 h2 h3 h4 hw0 hev0 hown hfill' hnw (fun b => by rw [hpend])
    (GState.releasers_congr hpend hdels (by rw [hmarks])) hS hma hca
    (fun q hq => by
      obtain ⟨h1, h2, h3, -⟩ := hkb q (List.mem_cons_of_mem _ (decPairS_live hq)) (hqx q hq)
      exact ⟨h1, h2, h3⟩) hret

/-- **An allocator action of the grammar's** (`accAlloc`, `zeroAlloc`,
`fillAlloc`): the step adopts a fresh object, so it is the call's own
allocator step, no writer edge. -/
theorem DecInvCore.arm_adopt (hI : DecInvCore Q hf tid a W (.idle, cur) s) {act : DecAct}
    (hr : cur.rest = act :: cur'.rest) (h0 : act ≠ .fillStart) (h1 : act ≠ .fillStore)
    (h2 : act ≠ .fillFinish) (h3 : act ≠ .incCheck) (h4 : act ≠ .incLand) (hw0 : act.weight = 0)
    (hev0 : ∀ φ', act.ev a s φ' = [])
    (hown : OwnE_R A Ψ Q Q tid hf W .idle c p s s' .idle)
    (hfill' : cur'.fill = none ∨ ∃ d n, act = .fillAlloc n ∧ cur'.fill = some (.allocated d n))
    {q : Nat} {o : Obj} (hD : DecAdopts A c p s s' q o)
    (hkb : DecKeepsBut a cur [] c p s s') (hp : cur'.pair = cur.pair)
    (hk : DecRetiredKept cur s s') :
    DecInvCore Q hf tid a (s.g.callW W s'.g) (.idle, cur') s' ∧
      TempLabel A Ψ Q Q tid hf a PhaseR Unit relOfR (ScalarFillLab A) W .idle c p s s' .idle
        (decTemp a cur s) (decTemp a cur' s') (DecStepEv a s .idle cur cur') := by
  have hW : W = [] := hI.W_nil_of_act hr h0 h1 h2
  subst hW
  obtain ⟨hA, hq0, hq1⟩ := hD
  obtain ⟨hnw, hpend, hmarks⟩ := OwnStepS.allocAct hown.idle_seqOwn hA
    (.inl fun e => by rw [e, hq0] at hq1; cases hq1) (hI.noCheck_of hr h4)
  exact hI.arm_kept hr h0 h1 h2 h3 h4 hw0 hev0 hown hfill' (fun _ => hnw) hpend hA.kept.2.2 hmarks
    hkb (List.not_mem_nil) (fun _ _ => List.not_mem_nil) (by simp only [decPairS, hp])
    (hI.retired.of_kept hp hk)

/-- **A zero count primitive** (`zeroInc`, `zeroDecSlot`, `zeroDecProj`):
a whole primitive on the bound zero, the operation list kept. -/
theorem DecInvCore.arm_zero (hI : DecInvCore Q hf tid a W (.idle, cur) s) (hR : DecRoles a cur) {act : DecAct}
    (hr : cur.rest = act :: cur'.rest) (h0 : act ≠ .fillStart) (h1 : act ≠ .fillStore)
    (h2 : act ≠ .fillFinish) (h3 : act ≠ .incCheck) (h4 : act ≠ .incLand) (hw0 : act.weight = 0)
    (hev0 : ∀ φ', act.ev a s φ' = [])
    (hown : OwnE_R A Ψ Q Q tid hf W .idle c p s s' .idle)
    (hfill' : cur'.fill = cur.fill) (hp : cur'.pair = cur.pair) (hk : DecRetiredKept cur s s')
    {z : Nat} (hz : cur.zero = some z) (hza : z ≠ a)
    (hkb : DecKeepsBut a cur [z] c p s s') (hX : EnvPrimX A c p s.g s'.g) :
    DecInvCore Q hf tid a (s.g.callW W s'.g) (.idle, cur') s' ∧
      TempLabel A Ψ Q Q tid hf a PhaseR Unit relOfR (ScalarFillLab A) W .idle c p s s' .idle
        (decTemp a cur s) (decTemp a cur' s') (DecStepEv a s .idle cur cur') := by
  have hpend : s'.g.pend = s.g.pend := hX.2.2.2.2.2.2.2.2
  have hmarks : s'.g.marks = s.g.marks := hX.2.2.2.2.2.2.2.1
  have hdels : s'.g.dels = s.g.dels := hX.2.2.2.2.1
  refine hI.arm_kept hr h0 h1 h2 h3 h4 hw0 hev0 hown
    (.inl (by rw [hfill', hI.fill_none hr h0 h1 h2])) (fun _ => WriterEdge.not_nil_of_writers
      (by unfold GState.writers; rw [hpend])) hpend hdels hmarks hkb
    (fun h => hza (List.mem_singleton.mp h).symm) (fun q hq hqz => ?_) (by simp only [decPairS, hp])
    (hI.retired.of_kept hp hk)
  rw [List.mem_singleton] at hqz; subst hqz
  unfold decPairS at hq
  split at hq
  · rename_i site q' m e
    rw [List.mem_singleton] at hq
    exact hR.pair_ne_zero e hz hq.symm
  · cases hq

/-- **The retired pair's free** (`freePair`): its block leaves the raw
tokens and the view's pending list, an allocator step of the call's. -/
theorem DecInvCore.arm_free (hI : DecInvCore Q hf tid a W (.idle, cur) s)
    (hr : cur.rest = .freePair :: cur'.rest)
    (hown : OwnE_R A Ψ Q Q tid hf W .idle c p s s' .idle)
    (hfill' : cur'.fill = cur.fill) (hp' : cur'.pair = none) (hA : AllocStep A c p s.g s'.g)
    (hp0 : ∀ q, p q = 0) (hkb : DecKeepsBut a cur [] c p s s')
    {site : DecPairSite} {q e : Nat} (hp : cur.pair = some (.retired site q e))
    (hraw : s'.g.raw = s.g.raw.erase (q, e)) :
    DecInvCore Q hf tid a (s.g.callW W s'.g) (.idle, cur') s' ∧
      TempLabel A Ψ Q Q tid hf a PhaseR Unit relOfR (ScalarFillLab A) W .idle c p s s' .idle
        (decTemp a cur s) (decTemp a cur' s') (DecStepEv a s .idle cur cur') := by
  have hW : W = [] := hI.W_nil_of_act hr nofun nofun nofun
  subst hW
  have hmem := (hI.retired site q e hp).2
  have hne : s'.g.raw ≠ s.g.raw := fun h => by
    have := congrArg List.length (hraw.symm.trans h)
    rw [List.length_erase_of_mem hmem] at this
    have := List.length_pos_of_mem hmem
    omega
  obtain ⟨hnw, hpend, hmarks⟩ := OwnStepS.allocAct hown.idle_seqOwn hA
    (.inr ⟨hne, hp0⟩) (hI.noCheck_of hr nofun)
  exact hI.arm_kept hr nofun nofun nofun nofun nofun rfl (fun _ => rfl) hown
    (.inl (by rw [hfill', hI.fill_none hr nofun nofun nofun])) (fun _ => hnw) hpend hA.kept.2.2 hmarks
    hkb (List.not_mem_nil) (fun _ _ => List.not_mem_nil)
    (by rw [decPairS_of_none hp', decPairS_of_retired hp])
    (fun site' q' e' he => by rw [hp'] at he; cases he)

end ArmsWire

/-! ## The fill's writer arms -/

section ArmsFillW

variable {Q : Nat → Prop} {hf : Nat → Nat} {tid a : Nat} {W : List Nat}
  {cur cur' : DecCursor} {s s' : RunState} {Ψ : RetPolicy} {c p : Nat → Nat}

theorem count_mapIte_other {α : Type} [DecidableEq α] (l : List α) {x y z : α} (hx : z ≠ x)
    (hy : z ≠ y) : (l.map fun e => if e = x then y else e).count z = l.count z := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    simp only [List.map_cons, List.count_cons, ih]
    by_cases h : e = x
    · subst h; simp [Ne.symm hx, Ne.symm hy]
    · simp [h]

/-- A writer's destination is the only one in flight at it. -/
theorem DecInvCore.writer_unique {φ : PhaseR} {x : DecCursor} (hI : DecInvCore Q hf tid a W (φ, x) s)
    {w : EdgeWriter} (hw : w ∈ s.g.writers) :
    s.g.writers.countP (fun x => x.dst == w.dst) = 1 := by
  have hnd := hI.disc.pendingEdge.dsts
  have h1 := List.nodup_iff_count.mp hnd w.dst
  have h2 := List.count_pos_iff.mpr (List.mem_map_of_mem (f := (·.dst)) hw)
  rw [List.count, List.countP_map] at h1 h2
  exact Nat.le_antisymm h1 h2

theorem DecRoles.fill_alloc_not_pairS (hR : DecRoles a cur) {d n : Nat}
    (hfl : cur.fill = some (.allocated d n)) : d ∉ decPairS cur := by
  have hnd := (List.nodup_cons.mp hR.1).2
  unfold DecCursor.addrs DecCursor.liveAddrs at hnd
  rw [hfl] at hnd
  unfold decPairS
  split
  · rename_i site q m e
    rw [e] at hnd
    rintro hq; rw [List.mem_singleton] at hq; subst hq
    cases site <;> simp [List.nodup_append] at hnd <;> simp_all
  · exact List.not_mem_nil

theorem DecRoles.fill_started_not_pairS (hR : DecRoles a cur) {d n k : Nat}
    (hfl : cur.fill = some (.started d n k)) : d ∉ decPairS cur := by
  have hnd := (List.nodup_cons.mp hR.1).2
  unfold DecCursor.addrs DecCursor.liveAddrs at hnd
  rw [hfl] at hnd
  unfold decPairS
  split
  · rename_i site q m e
    rw [e] at hnd
    rintro hq; rw [List.mem_singleton] at hq; subst hq
    cases site <;> simp [List.nodup_append] at hnd <;> simp_all
  · exact List.not_mem_nil

/-- **A fill step's label**: `TempLabel.writer` from `ScalarFillLab`, the
accounting kept. -/
theorem decFillLabel (hown : OwnE_R A Ψ Q Q tid hf W .idle c p s s' .idle)
    {act : DecAct} (hr : cur.rest = act :: cur'.rest) (hev : ∀ φ', act.ev a s φ' = [])
    (hinc : decide (cur.rest.head? = some .incLand) = false)
    (ht : decTemp a cur' s' = decTemp a cur s)
    (hL : ScalarFillLab A a W PhaseR.idle c p s s' PhaseR.idle (decTemp a cur s) (decTemp a cur s) []) :
    TempLabel A Ψ Q Q tid hf a PhaseR Unit relOfR (ScalarFillLab A) W .idle c p s s' .idle
      (decTemp a cur s) (decTemp a cur' s') (DecStepEv a s .idle cur cur') := by
  rw [DecStepEv.of_action hr, hev, ht]
  exact .writer rfl rfl (ScalarFillLab.writerEdge (A := A) (tid := tid) (φ := ()) (φ' := ()) hL) hown.idle_seqOwn hinc hinc hL nofun

theorem decFill_inc {cur : DecCursor} {act : DecAct} {r : List DecAct}
    (hr : cur.rest = act :: r) (h : act ≠ .incLand) :
    decide (cur.rest.head? = some .incLand) = false := by
  rw [hr]; simp [h]

/-- **The fill's start** (`fillStart`). -/
theorem DecInvCore.arm_fillStart (hI : DecInvCore Q hf tid a W (.idle, cur) s) (hR : DecRoles a cur)
    (hr : cur.rest = .fillStart :: cur'.rest)
    (hown : OwnE_R A Ψ Q Q tid hf W .idle c p s s' .idle)
    (hp : cur'.pair = cur.pair) (hk : DecRetiredKept cur s s') {dst n : Nat}
    (hfa : cur.fill = some (.allocated dst n)) (hfs : cur'.fill = some (.started dst n 0))
    (hda : dst ≠ a) (hP : PendStepX A c p s.g s'.g)
    (hrec : s'.g.pend = .writer (decFillW dst n 0) :: s.g.pend) :
    DecInvCore Q hf tid a (s.g.callW W s'.g) (.idle, cur') s' ∧
      TempLabel A Ψ Q Q tid hf a PhaseR Unit relOfR (ScalarFillLab A) W .idle c p s s' .idle
        (decTemp a cur s) (decTemp a cur' s') (DecStepEv a s .idle cur cur') := by
  have hW : W = [] := hI.W_nil fun d n' k e => by rw [hfa] at e; cases e
  subst hW
  have hseq := hown.idle_seqOwn
  have fresh := hP.start_fresh hrec
  have hmem : dst ∈ s.g.callW [] s'.g := GState.mem_callW_start hrec fresh
  have hF : FillForm [] (decFillW dst n 0) (box 0) s.g s'.g := .inl ⟨rfl, hmem, hrec⟩
  have hma := hI.fill_mine hseq hF hP rfl rfl hda
  have hinc := decFill_inc hr (act := .fillStart) nofun
  have ht : decTemp a cur' s' = decTemp a cur s := by
    simp only [decTemp, hma, decPairS, hp, decide_eq_false (hI.next_head hr nofun), hinc]
  have hns := hR.fill_alloc_not_pairS hfa
  have hL : ScalarFillLab A a [] PhaseR.idle c p s s' PhaseR.idle (decTemp a cur s) (decTemp a cur s) [] :=
    ⟨rfl, rfl, hP, decFillW dst n 0, box 0, rfl, box_isScalar 0, rfl, hda, hns, .inl ⟨rfl, hmem, hrec⟩⟩
  refine ⟨?_, decFillLabel hown hr (fun _ => rfl) hinc ht hL⟩
  obtain ⟨hl, hfw, hww⟩ := hI.words_next hr (s' := s') (by rw [hma]; simp [DecAct.weight])
  obtain ⟨hdl, hml⟩ := hP.dels_marks
  have hck : ∀ b, s'.g.pend.count (.staleCheck tid b) = s.g.pend.count (.staleCheck tid b) := by
    intro b; rw [hrec, List.count_cons]; simp
  refine ⟨SeqR.own_disc hown hI.disc (fun _ h => h) (fun _ h hn => absurd h hn), hI.scalar, hl, hfw, hww,
    (fun d n' e => by rw [hfs] at e; cases e), fun d n' k e => ?_, fun d hd => ?_,
    hI.checks_next hr nofun nofun hck,
    DecRelInv.idle_of (GState.releasers_of_pendRel (by rw [hrec, List.filterMap_cons]; rfl) hdl hml)
      hI.rel, hI.retired.of_kept hp hk⟩
  · rw [hfs] at e; cases e
    obtain ⟨r, hr'⟩ := hI.alloc dst n hfa
    rw [hr] at hr'
    refine ⟨Nat.zero_le _, r, ?_⟩
    rw [(List.cons.inj hr').2]; simp
  · rw [GState.callW_nil_start hrec d hd]; exact ⟨n, 0, hfs⟩

/-- **A fill's store** (`fillStore`). -/
theorem DecInvCore.arm_fillStore (hI : DecInvCore Q hf tid a W (.idle, cur) s) (hR : DecRoles a cur)
    (hr : cur.rest = .fillStore :: cur'.rest)
    (hown : OwnE_R A Ψ Q Q tid hf W .idle c p s s' .idle)
    (hp : cur'.pair = cur.pair) (hk : DecRetiredKept cur s s') {dst n done : Nat}
    (hfa : cur.fill = some (.started dst n done)) (hfs : cur'.fill = some (.started dst n (done + 1)))
    (hlt : done < n) (hdW : dst ∈ W) (hda : dst ≠ a) (hP : PendStepX A c p s.g s'.g)
    (hin : .writer (decFillW dst n done) ∈ s.g.pend)
    (hrec : s'.g.pend = s.g.pend.map fun op =>
      if op = .writer (decFillW dst n done) then .writer (decFillW dst n (done + 1)) else op) :
    DecInvCore Q hf tid a (s.g.callW W s'.g) (.idle, cur') s' ∧
      TempLabel A Ψ Q Q tid hf a PhaseR Unit relOfR (ScalarFillLab A) W .idle c p s s' .idle
        (decTemp a cur s) (decTemp a cur' s') (DecStepEv a s .idle cur cur') := by
  have hseq := hown.idle_seqOwn
  have hrec' : s'.g.pend = s.g.pend.map fun op =>
      if op = .writer (decFillW dst n done) then .writer ((decFillW dst n done).stored (box 0)) else op := by
    rw [decFillW_stored]; exact hrec
  have hF : FillForm W (decFillW dst n done) (box 0) s.g s'.g := .inr (.inl ⟨hin, hdW, hlt, hrec'⟩)
  have hma := hI.fill_mine hseq hF hP rfl rfl hda
  have hinc := decFill_inc hr (act := .fillStore) nofun
  have ht : decTemp a cur' s' = decTemp a cur s := by
    simp only [decTemp, hma, decPairS, hp, decide_eq_false (hI.next_head hr nofun), hinc]
  have hns := hR.fill_started_not_pairS hfa
  have hL : ScalarFillLab A a W PhaseR.idle c p s s' PhaseR.idle (decTemp a cur s) (decTemp a cur s) [] :=
    ⟨rfl, rfl, hP, decFillW dst n done, box 0, rfl, box_isScalar 0, rfl, hda, hns,
      .inr (.inl ⟨hin, hdW, hlt, hrec'⟩)⟩
  refine ⟨?_, decFillLabel hown hr (fun _ => rfl) hinc ht hL⟩
  obtain ⟨hl, hfw, hww⟩ := hI.words_next hr (s' := s') (by rw [hma]; simp [DecAct.weight])
  obtain ⟨hdl, hml⟩ := hP.dels_marks
  have hck : ∀ b, s'.g.pend.count (.staleCheck tid b) = s.g.pend.count (.staleCheck tid b) := by
    intro b; rw [hrec]
    exact count_mapIte_other _ (fun e => by cases e) (fun e => by cases e)
  have hsub := GState.callW_sub (W := W) (GState.writers_map_dst (w := decFillW dst n done) (w' := decFillW dst n (done + 1)) rfl hrec)
  refine ⟨SeqR.own_disc hown hI.disc (fun _ h => h) (fun _ h hn => absurd h hn), hI.scalar, hl, hfw, hww,
    (fun d n' e => by rw [hfs] at e; cases e), fun d n' k e => ?_, fun d hd => ?_,
    hI.checks_next hr nofun nofun hck,
    DecRelInv.idle_of (GState.releasers_of_pendRel (by rw [hrec, PendingOp.releasers_map_writer]) hdl hml)
      hI.rel, hI.retired.of_kept hp hk⟩
  · rw [hfs] at e; cases e
    obtain ⟨-, r, hr'⟩ := hI.started dst n done hfa
    rw [hr] at hr'
    refine ⟨hlt, r, ?_⟩
    have hnd : n - done = (n - (done + 1)) + 1 := by omega
    rw [hnd, List.replicate_succ, List.cons_append] at hr'
    exact (List.cons.inj hr').2
  · obtain ⟨n', k', e⟩ := hI.idx d (hsub d hd)
    rw [hfa] at e; cases e
    exact ⟨n, done + 1, hfs⟩

/-- **The fill's finish** (`fillFinish`). -/
theorem DecInvCore.arm_fillFinish (hI : DecInvCore Q hf tid a W (.idle, cur) s) (hR : DecRoles a cur)
    (hr : cur.rest = .fillFinish :: cur'.rest)
    (hown : OwnE_R A Ψ Q Q tid hf W .idle c p s s' .idle)
    (hp : cur'.pair = cur.pair) (hk : DecRetiredKept cur s s') {dst n : Nat}
    (hfa : cur.fill = some (.started dst n n)) (hfs : cur'.fill = none)
    (hdW : dst ∈ W) (hda : dst ≠ a) (hP : PendStepX A c p s.g s'.g)
    (hin : .writer (decFillW dst n n) ∈ s.g.pend)
    (hrec : s'.g.pend = s.g.pend.erase (.writer (decFillW dst n n))) :
    DecInvCore Q hf tid a (s.g.callW W s'.g) (.idle, cur') s' ∧
      TempLabel A Ψ Q Q tid hf a PhaseR Unit relOfR (ScalarFillLab A) W .idle c p s s' .idle
        (decTemp a cur s) (decTemp a cur' s') (DecStepEv a s .idle cur cur') := by
  have hseq := hown.idle_seqOwn
  have hF : FillForm W (decFillW dst n n) (box 0) s.g s'.g := .inr (.inr ⟨hin, hdW, rfl, hrec⟩)
  have hma := hI.fill_mine hseq hF hP rfl rfl hda
  have hinc := decFill_inc hr (act := .fillFinish) nofun
  have ht : decTemp a cur' s' = decTemp a cur s := by
    simp only [decTemp, hma, decPairS, hp, decide_eq_false (hI.next_head hr nofun), hinc]
  have hns := hR.fill_started_not_pairS hfa
  have hL : ScalarFillLab A a W PhaseR.idle c p s s' PhaseR.idle (decTemp a cur s) (decTemp a cur s) [] :=
    ⟨rfl, rfl, hP, decFillW dst n n, box 0, rfl, box_isScalar 0, rfl, hda, hns,
      .inr (.inr ⟨hin, hdW, rfl, hrec⟩)⟩
  refine ⟨?_, decFillLabel hown hr (fun _ => rfl) hinc ht hL⟩
  have hcw : s.g.callW W s'.g = [] :=
    GState.callW_finish hrec hin (hI.writer_unique (GState.mem_writers_iff.mpr hin)) fun d hd => by
      obtain ⟨n', k', e⟩ := hI.idx d hd
      rw [hfa] at e; cases e; rfl
  rw [hcw]
  obtain ⟨hdl, hml⟩ := hP.dels_marks
  have hck : ∀ b, s'.g.pend.count (.staleCheck tid b) = s.g.pend.count (.staleCheck tid b) := by
    intro b; rw [hrec]; exact List.count_erase_of_ne (fun e => by cases e)
  have hd' := SeqR.own_disc hown hI.disc (fun _ h => h) (fun _ h hn => absurd h hn)
  rw [hcw] at hd'
  exact hI.plain hr hfs hd' (by rw [hma]; simp [DecAct.weight]) (hI.checks_next hr nofun nofun hck)
    (DecRelInv.idle_of (GState.releasers_of_pendRel (by rw [hrec, PendingOp.releasers_erase_writer]) hdl hml)
      hI.rel) (hI.retired.of_kept hp hk)

end ArmsFillW

/-! ## The own edges: the dispatcher -/

section ArmsAll

variable {Q : Nat → Prop} {hf : Nat → Nat} {tid a : Nat} {W : List Nat}
  {s s' : RunState} {Ψ : RetPolicy} {c p : Nat → Nat}

theorem ctor_refs_count {fs : List Nat} {sc : List UInt8} {a : Nat} (ha : ¬ IsScalar a) :
    (ObjBody.ctor fs sc).refs.count a = fs.count a := by
  simp [ObjBody.refs, ObjBody.fields, List.count_filter, ha]

theorem DecPrivForm.dels_marks {Q₀ : Nat → Prop} (h : DecPrivForm A Q₀ c p s s') :
    s'.g.dels = s.g.dels ∧ s'.g.marks = s.g.marks := by
  rcases h with ⟨hA, -, hm, -⟩ | ⟨y, o, o', hU, -⟩ | ⟨hX, -⟩
  · exact ⟨hA.kept.2.2, hm⟩
  · exact ⟨hU.dels, hU.marks⟩
  · exact ⟨hX.2.2.2.2.1, hX.2.2.2.2.2.2.2.1⟩

/-- **Every own edge of the split path** carries the cursor invariant and
is labelled at the accounting the cursor reads. -/
theorem DecInvCore.own {x x' : PhaseR × DecCursor} (hI : DecInvCore Q hf tid a W x s)
    (h : DecOwnE A Ψ Q Q tid a hf W x c p s s' x') :
    DecInvCore Q hf tid a (s.g.callW W s'.g) x' s' ∧
      TempLabel A Ψ Q Q tid hf a PhaseR Unit relOfR (ScalarFillLab A) W x.1 c p s s' x'.1
        (decTemp a x.2 s) (decTemp a x'.2 s') (DecStepEv a s x'.1 x.2 x'.2) := by
  obtain ⟨φ, cur⟩ := x
  obtain ⟨φ', cur'⟩ := x'
  obtain ⟨hown, hR, hstep⟩ := h
  simp only at hown hR hstep hI ⊢
  rcases hstep with ⟨act, hr, hop⟩ | ⟨rfl, rfl, rfl, hpv⟩
  · cases act with
    | incImm =>
      obtain ⟨rfl, rfl, -, hpair, -, hfill, hc0, hp1, hE, ⟨o, ho, -⟩, -⟩ := hop
      exact hI.arm_inc (.inl rfl) hr hown hpair hfill hc0 hp1 hE ⟨o, ho⟩
    | incSkip =>
      obtain ⟨rfl, rfl, -, hpair, -, hfill, hc0, hp1, hE, ⟨o, ho, -⟩, -⟩ := hop
      exact hI.arm_inc (.inr rfl) hr hown hpair hfill hc0 hp1 hE ⟨o, ho⟩
    | incStale =>
      obtain ⟨rfl, rfl, -, hpair, -, hfill, hc0, hp1, hS⟩ := hop
      exact hI.arm_stale hr hown hpair hfill hc0 hp1 hS
    | incCheck =>
      obtain ⟨rfl, rfl, -, hpair, -, hfill, hP, hrec⟩ := hop
      exact hI.arm_check hr hown hpair hfill hP hrec
    | incLand =>
      obtain ⟨rfl, rfl, -, hpair, -, hfill, hc0, hp1, hL⟩ := hop
      exact hI.arm_land hr hown hpair hfill hc0 hp1 hL
    | decWhole site =>
      obtain ⟨rfl, rfl, -, hpair, -, hfill, hc1, hp0, hE, o, rc', ho, hdr, -, hH⟩ := hop
      exact hI.arm_dec hr hown hpair hfill hc1 hp0 hE ho hdr hH
    | relCheck site =>
      obtain ⟨⟨rcT, rfl, rfl, hRel⟩, -, hpair, -, hfill⟩ := hop
      exact hI.arm_relCheck hr hown hRel hpair hfill hR.not_pairS
    | relLand =>
      obtain ⟨⟨rcT, rfl, rfl, hRel⟩, -, hpair, -, hfill⟩ := hop
      exact hI.arm_relLand hr hown hRel hpair hfill hR.not_pairS
    | accAlloc =>
      obtain ⟨rfl, rfl, -, hpair, -, hfill, hkb, hk, r, h, -, -, hD, -⟩ := hop
      exact hI.arm_adopt hr nofun nofun nofun nofun nofun rfl (fun _ => rfl) hown
        (.inl (by rw [hfill, hI.fill_none hr nofun nofun nofun])) hD hkb hpair hk
    | zeroAlloc =>
      obtain ⟨rfl, rfl, -, -, hpair, hfill, hkb, hk, z, h, -, -, hD, -⟩ := hop
      exact hI.arm_adopt hr nofun nofun nofun nofun nofun rfl (fun _ => rfl) hown
        (.inl (by rw [hfill, hI.fill_none hr nofun nofun nofun])) hD hkb hpair hk
    | adoptPair site =>
      cases site with
      | basecaseLt =>
        obtain ⟨rfl, rfl, hp0, -, -, hfill, q, z, h, -, hza, hp1, hq, -, hD, -⟩ := hop
        have hqa : q ≠ a := fun e => hq (e ▸ List.mem_cons_self)
        exact hI.arm_store hr hown hfill hp0 hp1 hqa hD (by
          rw [ctor_refs_count hI.scalar]; simp [hza])
      | chunksLoop =>
        obtain ⟨rfl, rfl, hp0, -, -, hfill, q, r, h, -, hra, hp1, hq, -, hD, -⟩ := hop
        have hqa : q ≠ a := fun e => hq (e ▸ List.mem_cons_self)
        exact hI.arm_store hr hown hfill hp0 hp1 hqa hD (by
          rw [ctor_refs_count hI.scalar]; simp [hra])
    | retirePair =>
      obtain ⟨rfl, rfl, -, -, hfill, hA, site, q, m, o, hp0, hp1, hqa, ho, -, hbody, ho', hmt, -⟩ := hop
      have hcnt : o.2.refs.count a = 1 := by
        rw [hbody, ctor_refs_count hI.scalar]; exact hR.fields_count hp0
      exact hI.arm_retire hr hown hfill hp0 hp1 hqa hA ho ho' hcnt hmt
        (by rw [(hA.retire_block ho ho').2.2.1]; exact List.mem_cons_self)
    | freePair =>
      obtain ⟨rfl, rfl, -, -, hfill, hp', hA, -, hp0, -, hkb, site, q, e, hp, hraw, -⟩ := hop
      exact hI.arm_free hr hown hfill hp' hA hp0 hkb hp hraw
    | zeroInc =>
      obtain ⟨rfl, rfl, -, hpair, -, hfill, hk, z, o, hz, hza, hkb, -, -, hX, -⟩ := hop
      exact hI.arm_zero hR hr nofun nofun nofun nofun nofun rfl (fun _ => rfl) hown hfill hpair hk
        hz hza hkb hX
    | zeroDecSlot =>
      obtain ⟨rfl, rfl, -, hpair, -, hfill, hk, z, o, hz, hza, hkb, -, -, hX, -⟩ := hop
      exact hI.arm_zero hR hr nofun nofun nofun nofun nofun rfl (fun _ => rfl) hown hfill hpair hk
        hz hza hkb hX
    | zeroDecProj =>
      obtain ⟨rfl, rfl, -, -, hpair, -, hfill, hk, z, o, hz, hza, hkb, -, -, hX, -⟩ := hop
      exact hI.arm_zero hR hr nofun nofun nofun nofun nofun rfl (fun _ => rfl) hown hfill hpair hk
        hz hza hkb hX
    | fillAlloc n =>
      obtain ⟨rfl, rfl, -, -, hpair, -, hkb, hk, dst, h, hfl, -, hD, -⟩ := hop
      exact hI.arm_adopt hr nofun nofun nofun nofun nofun rfl (fun _ => rfl) hown
        (.inr ⟨dst, n, rfl, hfl⟩) hD hkb hpair hk
    | fillStart =>
      obtain ⟨rfl, rfl, -, hpair, -, hk, dst, n, hfa, hfs, hda, -, hP, hrec⟩ := hop
      exact hI.arm_fillStart hR hr hown hpair hk hfa hfs hda hP hrec
    | fillStore =>
      obtain ⟨rfl, rfl, -, hpair, -, dst, n, done, hfa, hfs, hlt, hdW, hda, -, hk, hin, hP, hrec⟩ := hop
      exact hI.arm_fillStore hR hr hown hpair hk hfa hfs hlt hdW hda hP hin hrec
    | fillFinish =>
      obtain ⟨rfl, rfl, -, hpair, -, hfs, hk, dst, n, hfa, hdW, hda, -, hin, hP, hrec⟩ := hop
      exact hI.arm_fillFinish hR hr hown hpair hk hfa hfs hdW hda hP hin hrec
  · obtain ⟨hnl, hns, hform, hnw, hpend, hkb, hk, -⟩ := hpv
    obtain ⟨hca, -, -, hma, -⟩ := hkb a List.mem_cons_self List.not_mem_nil
    exact hI.arm_priv (fun r => (hnl r).1) (fun _ _ _ h => by rw [hns] at h; cases h) hown hnw hpend hform.dels_marks hma hca
      (fun q hq => by
        obtain ⟨h1, h2, h3, -⟩ := hkb q (List.mem_cons_of_mem _ (decPairS_live hq)) List.not_mem_nil
        exact ⟨h1, h2, h3⟩) (hI.retired.of_kept rfl hk)

end ArmsAll

/-! ## The fill bracket across the call's own edges

Not trusted (docs/TRUST.md, *Not trusted*): lemmas. -/

section DecLaidOwn

variable {Q : Nat → Prop} {hf : Nat → Nat} {tid a : Nat} {W : List Nat}
  {s s' : RunState} {Ψ : RetPolicy} {c p : Nat → Nat}

theorem PendStepX.raw_eq {g g' : GState} (h : PendStepX A c p g g') : g'.raw = g.raw := by
  cases h <;> assumption

/-- An allocator step making an object at a fresh address changes the raw
tokens: it is an adoption, which takes the block's token. -/
theorem AllocStep.raw_ne_of_new {g g' : GState} {q : Nat} {o : Obj} (h : AllocStep A c p g g')
    (h0 : g.V.heap q = none) (h1 : g'.V.heap q = some o) : g'.raw ≠ g.raw := by
  cases h with
  | alloc _ _ _ hV => rw [hV] at h1; exact absurd (h1.symm.trans h0) (by simp)
  | reserve _ _ hV => rw [hV] at h1; exact absurd (h1.symm.trans h0) (by simp)
  | init _ _ _ _ hV => rw [hV] at h1; exact absurd (h1.symm.trans h0) (by simp)
  | free _ _ hV => rw [hV] at h1; exact absurd (h1.symm.trans h0) (by simp)
  | @retire _ _ r _ _ _ _ _ _ _ hV =>
    rw [hV] at h1
    by_cases e : q = r
    · subst e; simp [AllocView.retire, LeanHeap.erase] at h1
    · simp [AllocView.retire, LeanHeap.erase, e, h0] at h1
  | adopt hraw _ _ _ _ _ _ _ _ _ _ _ hr =>
    intro e
    have hl := congrArg List.length (hr.symm.trans e)
    rw [List.length_erase_of_mem hraw] at hl
    have := List.length_pos_of_mem hraw
    omega

/-- An own step keeps the markings or the raw tokens. -/
theorem OwnStepS.marks_or {Q₀ Qm : Nat → Prop} {cw : Nat → Prop} [DecidablePred cw]
    (h : OwnStepS A Ψ Q₀ Qm tid cw hf c p s s') :
    s'.g.marks = s.g.marks ∨ s'.g.raw = s.g.raw := by
  cases h with
  | prim step => exact .inl step.2.2.2.2.2.2.2.1
  | alloc _ _ _ _ _ _ _ _ marks => exact .inl marks
  | update step => exact .inl step.marks
  | thunk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ marks => exact .inl marks
  | refx h => exact .inl h.marks
  | walk step => exact .inr (MarkSplit.raw_eq' step)
  | check step => exact .inr step.raw_eq
  | land step => exact .inr step.facts.2.2.2.2.2.2.1
  | staleSkip step => exact .inr step.facts.2.2.2.2.2.1
  | writer step => exact .inr step.raw_eq
  | get g => obtain ⟨_, _, step⟩ := g.step; exact .inr step.raw_eq
  | writerSettle step => exact .inr step.facts.2.2.2.2.2.2.1
  | writerLand step => exact .inr step.facts.2.2.2.2.2.2.1

/-- An idle own edge adopting a fresh object keeps the markings. -/
theorem OwnE_R.marks_of_adopt {Q₀ : Nat → Prop} {φ φ' : PhaseR} {b : Nat} {o : Obj}
    (hown : OwnE_R A Ψ Q₀ Q tid hf W φ c p s s' φ') (hφ : φ = .idle) (hφ' : φ' = .idle)
    (hA : AllocStep A c p s.g s'.g) (h0 : s.g.V.heap b = none) (h1 : s'.g.V.heap b = some o) :
    s'.g.marks = s.g.marks := by
  rcases hown with ⟨-, -, hs⟩ | ⟨_, _, _, -, e, -⟩ | ⟨_, _, _, e, -, -⟩
  · exact (OwnStepS.marks_or hs).resolve_right (hA.raw_ne_of_new h0 h1)
  · exact nomatch hφ'.symm.trans e
  · exact nomatch hφ.symm.trans e

/-- An empty array whose bytes encoded it before a write confined to its
size word, the size word reading what it read, is encoded. -/
theorem ObjAt.of_sizeWord {rd₀ rd : ByteReader} {x n : Nat} {o : Obj} (hobj : ObjAt A rd₀ x o)
    (hwo : WritesOnly rd₀ rd (x + Layout.offSize) 8) (h₀ : WordAt rd₀ (x + Layout.offSize) n)
    (h₁ : WordAt rd (x + Layout.offSize) n) : ObjAt A rd x o := by
  refine hobj.frame fun y _ _ => ?_
  by_cases hy : x + Layout.offSize ≤ y ∧ y < x + Layout.offSize + 8
  · obtain ⟨i, rfl⟩ : ∃ i, y = x + Layout.offSize + i := ⟨y - (x + Layout.offSize), by omega⟩
    have hi : i < (leBytes 8 n).length := by rw [leBytes_length]; omega
    rw [h₀ i hi, h₁ i hi]
  · exact hwo y (by omega)

/-- **The fill's finish is the only finish** of the decimal path's own
edges, and it makes only its destination newly visible. -/
theorem DecStep.finish_only {φ φ' : PhaseR} {cur cur' : DecCursor}
    (hI : DecInvCore Q hf tid a W (φ, cur) s)
    (hown : OwnE_R A Ψ Q Q tid hf W φ c p s s' φ')
    (hstep : DecStep A Q tid a hf W φ c p s s' φ' cur cur') :
    ∀ w, .writer w ∈ s.g.pend → s'.g.pend = s.g.pend.erase (.writer w) →
      ∀ b, Visible hf s' b → ¬ Visible hf s b → b = w.dst := by
  intro w hw hrec b hv hnv
  have hdst := OwnE_R.finish_dst hown hI.disc hw hrec
  obtain ⟨n, k, hfill⟩ := hI.idx _ hdst
  rcases hstep.2 with ⟨act, hr, hop⟩ | ⟨-, -, -, hpv⟩
  · obtain ⟨-, r, hrest⟩ := hI.started _ _ _ hfill
    simp only at hrest
    rw [hrest] at hr
    have hact : act = .fillStore ∨ act = .fillFinish := by
      cases e : n - k with
      | zero => rw [e] at hr; simp at hr; exact .inr hr.1.symm
      | succ m => rw [e, List.replicate_succ] at hr; simp at hr; exact .inl hr.1.symm
    rcases hact with rfl | rfl
    · obtain ⟨-, -, -, -, -, dst, n', done, -, -, -, -, -, -, -, -, -, hmap⟩ := hop
      exfalso
      have h1 := congrArg List.length hmap
      rw [hrec, List.length_erase_of_mem hw, List.length_map] at h1
      have := List.length_pos_of_mem hw
      omega
    · obtain ⟨-, -, -, -, -, -, -, dst, n', -, -, -, -, -, -, hfin⟩ := hop
      have hwe : w = decFillW dst n' n' := by
        refine Classical.byContradiction fun hne => ?_
        have hb : (PendingOp.writer (decFillW dst n' n') == PendingOp.writer w) = false :=
          beq_eq_false_iff_ne.mpr fun e => hne (by injection e with e; exact e.symm)
        have hc := congrArg (List.count (PendingOp.writer w)) (hrec.symm.trans hfin)
        rw [List.count_erase, List.count_erase, hb, beq_self_eq_true] at hc
        have := List.count_pos_iff.mpr hw
        simp at hc
        omega
      subst hwe
      exact PendStepX.finish_scalar_newVisible (v := box 0) hI.disc hown hw hrec rfl
        (box_isScalar 0) b hv hnv
  · rw [hpv.2.1] at hfill; cases hfill

/-- **The exempt destination stays hidden or exempt**: an action at an
adopted fill destination is its writer's start, after which the
destination is a writer's, hidden (`PendingEdgesWF.hidden`); a private
edge keeps the cursor. -/
theorem DecStep.exempt_hidden {φ φ' : PhaseR} {cur cur' : DecCursor} {W' : List Nat}
    (hI : DecInvCore Q hf tid a W (φ, cur) s) (hd' : DisciplineS Q (fun _ => False) hf W' s')
    (hstep : DecStep A Q tid a hf W φ c p s s' φ' cur cur') :
    ∀ b, b ∈ cur.exempt → (s'.g.V.heap b).isSome → b ∉ s'.g.D → Visible hf s' b →
      b ∈ cur'.exempt := by
  intro b hb _ _ hv
  obtain ⟨n, hfill⟩ := DecCursor.mem_exempt.1 hb
  obtain ⟨r, hrest⟩ := hI.alloc _ _ hfill
  simp only at hrest
  rcases hstep.2 with ⟨act, hr, hop⟩ | ⟨-, -, e, -⟩
  · rw [hrest] at hr
    obtain ⟨rfl, -⟩ := List.cons.inj hr
    obtain ⟨-, -, -, -, -, -, dst, n', hf1, -, -, -, -, hpend⟩ := hop
    rw [hfill] at hf1
    simp only [Option.some.injEq, DecFill.allocated.injEq] at hf1
    obtain ⟨rfl, rfl⟩ := hf1
    refine absurd hv (hd'.pendingEdge.hidden (decFillW b n 0) ?_)
    simp [GState.writers, hpend, PendingOp.writer?]
  · rw [e]; exact hb

/-- **The decimal path's fresh objects are encoded**, but the fill
destination, adopted size first, which the cursor then exempts. An
adoption leaving its size word ahead takes a raw token, so it is the
step of an action adopting (or of a private allocation, encoded); the
accumulator's, of capacity 0, is encoded, its size word 0 as before. -/
theorem DecStep.fresh_laid {φ φ' : PhaseR} {cur cur' : DecCursor} {X : Nat → Prop}
    (hI : DecInvCore Q hf tid a W (φ, cur) s)
    (hown : OwnE_R A Ψ Q Q tid hf W φ c p s s' φ')
    (hstep : DecStep A Q tid a hf W φ c p s s' φ' cur cur') (hV : s.g.V.LaidOff A X s.g.rd) :
    ∀ b o, s.g.V.heap b = none → s'.g.V.heap b = some o →
      ObjAt A s'.g.rd b o ∨ b ∈ cur'.exempt := by
  intro b o h0 h1
  rcases OwnE_R.fresh hown hI.disc hV b o h0 h1 with hob |
      ⟨hA, hφ, hφ', -, cap, rd₀, ho2, ⟨n₀, hn₀, hwd⟩, hwo, hobj, -⟩
  · exact .inl hob
  have hraw := hA.raw_ne_of_new h0 h1
  have hpb : p b = 1 := by rw [(hA.adopt_new h0 h1).2.2.1 b]; exact single_self b
  have hheap := (hA.adopt_new h0 h1).2.2.2.1
  -- the adopted object of an action adopting at `q` is `b`'s
  have hq : ∀ {q : Nat} {o' : Obj}, DecAdopts A c p s s' q o' → q = b ∧ o = o' := by
    intro q o' hAd
    have hpq := hAd.facts.2.1 b
    rw [hpb] at hpq
    have e : b = q := Classical.byContradiction fun hne => by rw [single_ne hne] at hpq; omega
    subst e
    rw [hAd.2.2] at h1
    exact ⟨rfl, (Option.some.inj h1).symm⟩
  rcases hstep.2 with ⟨act, -, hop⟩ | ⟨-, -, -, hpv⟩
  · cases act with
    | incImm =>
      obtain ⟨-, -, -, -, -, -, -, -, hE, -⟩ := hop; exact absurd hE.2.2.2.2.2.1 hraw
    | incSkip =>
      obtain ⟨-, -, -, -, -, -, -, -, hE, -⟩ := hop; exact absurd hE.2.2.2.2.2.1 hraw
    | incStale =>
      obtain ⟨-, -, -, -, -, -, -, -, hS⟩ := hop; exact absurd hS.facts.2.2.2.2.2.1 hraw
    | incCheck =>
      obtain ⟨-, -, -, -, -, -, hX, -⟩ := hop; exact absurd hX.raw_eq hraw
    | incLand =>
      obtain ⟨-, -, -, -, -, -, -, -, hL⟩ := hop; exact absurd hL.facts.2.2.2.2.2.2.1 hraw
    | decWhole =>
      obtain ⟨-, -, -, -, -, -, -, hp0, -⟩ := hop; have := hp0 b; omega
    | relCheck =>
      obtain ⟨⟨_, -, e, -⟩, -⟩ := hop; exact nomatch hφ'.symm.trans e
    | relLand =>
      obtain ⟨⟨_, e, -⟩, -⟩ := hop; exact nomatch hφ.symm.trans e
    | accAlloc =>
      obtain ⟨-, -, -, -, -, -, -, -, r, hh, -, -, hAd, -⟩ := hop
      obtain ⟨rfl, rfl⟩ := hq hAd
      obtain rfl : cap = 0 := by simp only [ObjBody.array.injEq] at ho2; exact ho2.1.symm
      obtain rfl : n₀ = 0 := by omega
      exact .inl (ObjAt.of_sizeWord hobj hwo hobj.2.2.2.1 hwd)
    | zeroAlloc =>
      obtain ⟨-, -, -, -, -, -, -, -, z, hh, -, -, hAd, -⟩ := hop
      obtain ⟨rfl, rfl⟩ := hq hAd
      cases ho2
    | adoptPair site =>
      cases site with
      | basecaseLt =>
        obtain ⟨-, -, -, -, -, -, q, z, hh, -, -, -, -, -, hAd, -⟩ := hop
        obtain ⟨rfl, rfl⟩ := hq hAd
        cases ho2
      | chunksLoop =>
        obtain ⟨-, -, -, -, -, -, q, r, hh, -, -, -, -, -, hAd, -⟩ := hop
        obtain ⟨rfl, rfl⟩ := hq hAd
        cases ho2
    | retirePair =>
      obtain ⟨-, -, -, -, -, -, site, q, m, oq, -, -, -, hoq, -, -, hq', -⟩ := hop
      have hne : q ≠ b := by rintro rfl; rw [h0] at hoq; cases hoq
      rw [hheap q hne, hoq] at hq'
      cases hq'
    | freePair =>
      obtain ⟨-, -, -, -, -, -, -, -, hp0, -⟩ := hop; have := hp0 b; omega
    | zeroInc =>
      obtain ⟨-, -, -, -, -, -, -, z, oz, -, -, -, -, -, hE, -⟩ := hop
      exact absurd hE.2.2.2.2.2.1 hraw
    | zeroDecSlot =>
      obtain ⟨-, -, -, -, -, -, -, z, oz, -, -, -, -, -, hE, -⟩ := hop
      exact absurd hE.2.2.2.2.2.1 hraw
    | zeroDecProj =>
      obtain ⟨-, -, -, -, -, -, -, -, z, oz, -, -, -, -, -, hE, -⟩ := hop
      exact absurd hE.2.2.2.2.2.1 hraw
    | fillAlloc n =>
      obtain ⟨-, -, -, -, -, -, -, -, dst, hh, hf', -, hAd, -⟩ := hop
      obtain ⟨rfl, rfl⟩ := hq hAd
      exact .inr (DecCursor.mem_exempt.2 ⟨n, hf'⟩)
    | fillStart =>
      obtain ⟨-, -, -, -, -, -, dst, n, -, -, -, -, hX, -⟩ := hop
      exact absurd hX.raw_eq hraw
    | fillStore =>
      obtain ⟨-, -, -, -, -, dst, n, done, -, -, -, -, -, -, -, -, hX, -⟩ := hop
      exact absurd hX.raw_eq hraw
    | fillFinish =>
      obtain ⟨-, -, -, -, -, -, -, dst, n, -, -, -, -, -, hX, -⟩ := hop
      exact absurd hX.raw_eq hraw
  · rcases hpv.2.2.1 with ⟨-, -, -, hobj'⟩ | ⟨y, oy, oy', hU, -⟩ | ⟨hX, -⟩
    · exact .inl (hobj' b o h0 h1)
    · exact absurd hU.raw hraw
    · exact absurd hX.2.2.2.2.2.1 hraw

/-- An exclusively held object an edge leaves alone (`DecKeeps`), the
markings kept, stays exclusively held. -/
theorem CallExcl.of_keeps {d : Nat} (hx : CallExcl s d) (hk : DecKeeps c p s s' d)
    (hmk : s'.g.marks = s.g.marks) : CallExcl s' d := by
  obtain ⟨-, -, hh, hm, hhd, -, hL⟩ := hk
  refine ⟨by rw [hh]; exact hx.obj, by rw [hm]; exact hx.mine, by rw [hhd]; exact hx.held,
    fun e he ht => ?_, ?_⟩
  · have hmem : e ∈ s'.g.L.filter (fun e => decide (e.target = d)) :=
      List.mem_filter.2 ⟨he, by simp [ht]⟩
    rw [hL] at hmem
    exact hx.noNeg e (List.mem_filter.1 hmem).1 ht
  · unfold GState.Reserved; rw [hmk]; exact hx.notRes

/-- **The fill bracket at the cursor after an own edge**: a private edge
leaves the exempt destination alone; the destination's adoption makes it
exclusively the call's, an empty array whose size word reads its size;
no other action leaves the destination adopted but not started. -/
theorem DecStep.exempt_after {φ φ' : PhaseR} {cur cur' : DecCursor}
    (hI : DecInvCore Q hf tid a W (φ, cur) s)
    (hown : OwnE_R A Ψ Q Q tid hf W φ c p s s' φ')
    (hstep : DecStep A Q tid a hf W φ c p s s' φ' cur cur') (hL : DecLaid A hf cur s) :
    ∀ d n, cur'.fill = some (.allocated d n) →
      (∃ h cap rd₀, s'.g.V.heap d = some (h, .array cap []) ∧
        WritesOnly rd₀ s'.g.rd (d + Layout.offSize) 8 ∧ ObjAt A rd₀ d (h, .array cap []) ∧
        ZeroPadded rd₀ d (h, .array cap [])) ∧
      CallExcl s' d ∧ WordAt s'.g.rd (d + Layout.offSize) n := by
  intro d n hf'
  have hd := hI.disc
  obtain ⟨hV, hx, hn⟩ := hL
  rcases hstep.2 with ⟨act, hr, hop⟩ | ⟨-, -, rfl, hpv⟩
  · have hnot : cur'.fill = cur.fill → act = .fillStart := fun hfc => by
      obtain ⟨r, hrest⟩ := hI.alloc d n (hfc ▸ hf')
      simp only at hrest
      rw [hrest] at hr
      exact (List.cons.inj hr).1.symm
    cases act with
    | fillAlloc n₁ =>
      obtain ⟨hφ, hφ', -, -, -, -, -, -, dst, hh, hf2, -, hAd, -, -, hwd⟩ := hop
      rw [hf2] at hf'
      simp only [Option.some.injEq, DecFill.allocated.injEq] at hf'
      obtain ⟨rfl, rfl⟩ := hf'
      have hfac := hAd.facts
      obtain ⟨hA, h0, h1⟩ := hAd
      have hmk := OwnE_R.marks_of_adopt hown hφ hφ' hA h0 h1
      have hU := hd.inv.1.unref (.inr h0)
      have mine0 : s.mine dst = 0 := by have := hd.markHeld_le dst; have := hU.1; omega
      have hc0 : c dst = 0 := by rw [hfac.1 dst]; exact array_nil_refs_count _ _
      have hp1 : p dst = 1 := by rw [hfac.2.1 dst]; exact single_self _
      refine ⟨?_, ⟨⟨_, h1, hfac.2.2.1⟩, ?_, ?_, fun e he ht => ?_, ?_⟩, hwd⟩
      · rcases OwnE_R.fresh hown hd hV.1 dst _ h0 h1 with hob |
            ⟨-, -, -, -, cap, rd₀, -, -, hwo, hobj, hzp⟩
        · exact ⟨hh, _, s'.g.rd, h1, fun _ _ => rfl, hob, fun _ _ e => nomatch e⟩
        · exact ⟨hh, _, rd₀, h1, hwo, hobj, hzp⟩
      · rw [OwnE_R.mine_fresh hown hd h0 h1, mine0, hp1, hc0]
      · rw [hA.held dst, hU.1, hp1, hc0]
      · rw [hA.kept.1] at he
        exact .inl (hU.2.1 e he ht)
      · rintro ⟨r, hr', hm⟩
        have := hd.reservedLive dst ⟨r, hmk ▸ hr', hm⟩
        rw [h0] at this
        cases this
    | fillStart =>
      obtain ⟨-, -, -, -, -, -, dst, n', -, hf2, -⟩ := hop
      rw [hf2] at hf'; simp at hf'
    | fillStore =>
      obtain ⟨-, -, -, -, -, dst, n', done, -, hf2, -⟩ := hop
      rw [hf2] at hf'; simp at hf'
    | fillFinish =>
      obtain ⟨-, -, -, -, -, hf2, -⟩ := hop
      rw [hf2] at hf'; simp at hf'
    | adoptPair site =>
      cases site <;> exact absurd (hnot hop.2.2.2.2.2.1) (fun e => nomatch e)
    | _ =>
      exact absurd (hnot (by
        first
          | exact hop.2.2.2.2
          | exact hop.2.2.2.2.1
          | exact hop.2.2.2.2.2.1
          | exact hop.2.2.2.2.2.2.1)) (fun e => nomatch e)
  · have hdE : d ∈ cur'.exempt := DecCursor.mem_exempt.2 ⟨n, hf'⟩
    have hk : DecKeeps c p s s' d :=
      hpv.2.2.2.2.2.1 d (List.mem_cons_of_mem _ (by simp [DecCursor.liveAddrs, hf']))
        (List.not_mem_nil)
    have hmk := (DecPrivForm.dels_marks hpv.2.2.1).2
    obtain ⟨h₀, cap, rd₀, hbd, hw₀, hobj₀, hzp₀⟩ := hV.2 d hdE
    have hag : Agree s.g.rd s'.g.rd d (Obj.extent (h₀, ObjBody.array cap [])) :=
      fun y h1 h2 => hk.2.2.2.2.2.1 _ hbd y h1 h2
    obtain ⟨rd₁, h1, h2, h3⟩ := exemptArray_transport hag ⟨rd₀, hw₀, hobj₀, hzp₀⟩
    refine ⟨⟨h₀, cap, rd₁, by rw [hk.2.2.1]; exact hbd, h1, h2, h3⟩, (hx d hdE).of_keeps hk hmk, ?_⟩
    exact BytesAt.frameOff hag (by simp [Obj.extent, Layout.offSize, Layout.arrayDataOff]; omega)
      (hn d n hf')

/-- **The call's own edge keeps the decimal run's cut well formed**, the
cursor moved by the edge: the discipline (`DecInvCore.own`), the tokens
(`OwnE_R.tokens`), the layout with the fill bracket (`OwnE_R.laidY`,
its premises `DecStep.exempt_hidden`, `DecStep.fresh_laid`,
`DecStep.finish_only`; the bracket `DecStep.exempt_after`). -/
theorem DecCutWF.own_core {x x' : PhaseR × DecCursor} (hI : DecInvCore Q hf tid a W x s)
    (hw : DecCutWF A Q hf W x.2 s) (h : DecOwnE A Ψ Q Q tid a hf W x c p s s' x') :
    DecCutWF A Q hf (s.g.callW W s'.g) x'.2 s' := by
  have hd' := (hI.own h).1.disc
  obtain ⟨φ, cur⟩ := x
  obtain ⟨φ', cur'⟩ := x'
  obtain ⟨hown, hstep⟩ := h
  obtain ⟨hd, hL, ht⟩ := hw
  have key := DecStep.exempt_after hI hown hstep hL
  obtain ⟨hV, -, -⟩ := hL
  refine ⟨hd', ⟨⟨?_, fun d hd => ?_⟩, fun d hd => ?_, fun d n e => (key d n e).2.2⟩,
    OwnE_R.tokens hown hd hV.1 ht⟩
  · exact OwnE_R.laidY hown hd (fun _ h => h) (fun _ h h' => absurd h h') hV.1
      (DecStep.exempt_hidden hI hd' hstep) (DecStep.fresh_laid hI hown hstep hV.1)
      (fun w hw hrec b _ _ hv hnv hne => absurd (DecStep.finish_only hI hown hstep w hw hrec b hv hnv) hne)
  · obtain ⟨n, e⟩ := DecCursor.mem_exempt.1 hd; exact (key d n e).1
  · obtain ⟨n, e⟩ := DecCursor.mem_exempt.1 hd; exact (key d n e).2.1

end DecLaidOwn


/-! ## The bound zero's and fill's shapes

Not trusted (docs/TRUST.md, *Not trusted*): definitions that are proof
devices, and lemmas. The cursor invariant carries the bound zero's object
shape from its adoption until its last drop, and the fill destination's
capacity and size word through its adoption and its writer's run. -/

section DecShapes

variable {Ψ : RetPolicy} {Q P : Nat → Prop} {hf : Nat → Nat}

/-- **How the call holds the bound zero** (a proof device): at a positive
count, reserved by no marking, its count covered by the call's references,
or, while the zero pair holds it, by the call's references and the pair's
slot, the pair itself the call's, at a positive count and unreserved. -/
def DecZeroHeld (cur : DecCursor) (s : RunState) (z : Nat) : Prop :=
  ∃ o, s.g.V.heap z = some o ∧ 0 < o.1.rc ∧ ¬ s.g.Reserved z ∧
    (o.1.rc ≤ s.mine z ∨ ∃ q oq, cur.pair = some (.live .basecaseLt q z) ∧
      s.g.V.heap q = some oq ∧ 0 < oq.1.rc ∧ ¬ s.g.Reserved q ∧ 1 ≤ s.mine q ∧
      0 < oq.2.refs.count z ∧ o.1.rc ≤ s.mine z + 1)

/-- **The cursor invariant** (a proof device): its core (`DecInvCore`),
the bound zero's shape (`zeroShape`: the empty one-byte scalar array
`zeroAlloc` adopts) and how the call holds it (`zeroHeld`), and the fill
destination's shape (`fillShape`: an array of capacity `n` whose size word
reads `n`), exclusively the call's while adopted (`fillExcl`), its writer
record in flight while started (`fillPend`). -/
structure DecInv (Q : Nat → Prop) (hf : Nat → Nat) (tid a : Nat) (W : List Nat)
    (x : PhaseR × DecCursor) (s : RunState) : Prop extends DecInvCore Q hf tid a W x s where
  zeroShape : ∀ z, x.2.zero = some z → ∃ o, s.g.V.heap z = some o ∧ o.2 = .sarray 0 [] ∧
    o.1.tag = Layout.tagScalarArray ∧ o.1.other = 1
  zeroHeld : ∀ z, x.2.zero = some z → DecZeroHeld x.2 s z
  fillShape : ∀ d n, (x.2.fill = some (.allocated d n) ∨ ∃ k, x.2.fill = some (.started d n k)) →
    ∃ h xs, s.g.V.heap d = some (h, .array n xs) ∧ WordAt s.g.rd (d + Layout.offSize) n
  fillExcl : ∀ d n, x.2.fill = some (.allocated d n) → CallExcl s d
  fillPend : ∀ d n k, x.2.fill = some (.started d n k) →
    .writer (decFillW d n k) ∈ s.g.pend ∧ d ∈ W

/-- A size word at an offset inside an array the step leaves alone. -/
theorem WordAt.of_unchanged_array {s s' : GState} {d n : Nat} {h : ObjHdr} {cap : Nat}
    {xs : List Nat} (hb : s.V.heap d = some (h, .array cap xs)) (hc : ¬ s.Changed s' d)
    (hw : WordAt s.rd (d + Layout.offSize) n) : WordAt s'.rd (d + Layout.offSize) n := by
  have hag : Agree s.rd s'.rd d (Obj.extent (h, ObjBody.array cap xs)) :=
    Classical.byContradiction fun hn => hc (.inr ⟨_, hb, hn⟩)
  exact BytesAt.frameOff hag (by simp [Obj.extent, Layout.offSize, Layout.arrayDataOff]; omega) hw

/-- **Another thread's step leaves alone an unshared object the call
reaches**, reserved by no marking (`OtherStepT.excl_frame`, the reach any
of the call's, its writers' roots included). -/
theorem OtherStepT.frame_reach {W : List Nat} {t : Nat} {c p : Nat → Nat} {s s' : RunState}
    (h : OtherStepT A Ψ Q P t (· ∈ W) hf c p s s') (hd : DisciplineS Q P hf W s) {d : Nat}
    {o : Obj}
    (hca : CallAccessibleR hf (fun r => ∃ w ∈ s.g.writers, w.dst ∈ W ∧ (PendingOp.writer w).Root r)
      s d)
    (ho : s.g.V.heap d = some o) (hu : isUnshared o.1.rc = true) (hres : ¬ s.g.Reserved d) :
    ¬ (s.g.Changed s'.g d ∨ 0 < p d) := by
  have htl := hd.threadLocalX d o hca ho hu
  have hX := s.g.callPark_le_pendHeld W
  intro hc
  rcases h.access d hc with h0 | ha | ⟨-, hda⟩ | ⟨-, hr⟩ | ⟨-, hpr⟩ | ⟨-, op, hop, hne, hro⟩
  · rw [ho] at h0; cases h0
  · exact htl.1 (ha.accessibleX hX)
  · exact htl.2 hda
  · exact hres hr
  · exact htl.1 (hpr.trans_roots fun r hr => .root (.inl (by
      have := hd.committed r; have := hX r; omega)))
  · exact htl.1 (GState.OpReach.accessibleX hd.pendWF hd.committed hop
      (fun w e hW => hne (e ▸ h.callWriters w hW))
      (Bool.eq_false_iff.mpr fun ht => hne (h.noCallLoan op ht)) hro)

/-- **Another thread's step keeps an object the call holds exclusively**
(`OtherStepP.excl_keep`, through `OtherStepT.legacy`). -/
theorem OtherStepT.excl_keep {W : List Nat} {t : Nat} {c p : Nat → Nat} {s s' : RunState}
    (h : OtherStepT A Ψ Q P t (· ∈ W) hf c p s s') (hd : DisciplineS Q P hf W s)
    {d : Nat} (hx : CallExcl s d) : CallExcl s' d := by
  have hkeep : ∀ w : EdgeWriter, w.dst ∈ W → s'.g.pend.count (.writer w) = s.g.pend.count (.writer w) :=
    fun w hw => h.callWriters w hw
  have hwf : ∀ w ∈ s.g.writers, w.dst ∉ s.g.D ∧ ¬ s.g.Reserved w.dst := fun w hw =>
    ⟨(hd.pendingEdge.wf w hw).notD, (hd.pendingEdge.wf w hw).notReserved⟩
  rcases h.legacy hwf with hP | ⟨s₂, hcw₂, hP₁, hP₂, t', b, he⟩ | ⟨t', w, b, k, -, hl⟩
  · exact hP.excl_keep hd hkeep hx
  · have hc : ∀ w : EdgeWriter, s'.g.pend.count (.writer w) = s₂.g.pend.count (.writer w) := fun w => by
      rw [he, List.count_erase]; simp
    have hk₁ : ∀ w : EdgeWriter, w.dst ∈ W → s₂.g.pend.count (.writer w) = s.g.pend.count (.writer w) :=
      fun w hw => by rw [← hc w]; exact hkeep w hw
    obtain ⟨⟨-, hd₂, -⟩, -⟩ := hd.legacy_split h hcw₂ hP₁ hP₂ he
    exact hP₂.excl_keep hd₂ (fun w _ => hc w) (hP₁.excl_keep hd hk₁ hx)
  · have hfr := h.excl_frame hd hx
    obtain ⟨-, -, hheld, -, hmk, -, -, -, -, -⟩ := hl.facts
    obtain ⟨o, ho, hrc⟩ := hx.obj
    have hheap : s'.g.V.heap d = s.g.V.heap d :=
      Classical.byContradiction fun hne => hfr (.inl (.inl hne))
    exact ⟨⟨o, by rw [hheap]; exact ho, hrc⟩, by rw [h.mine_eq]; exact hx.mine,
      by rw [hheld]; exact hx.held, fun y hy hya => hx.noNeg y (hl.mem_L hy) hya,
      fun hr => hx.notRes (by unfold GState.Reserved at hr ⊢; rw [hmk] at hr; exact hr)⟩

/-- The pair holding the zero, the call's, owns its slot to it: no `stale`
entry from a visible object off the deletion list (`staleSource`). -/
theorem DecZeroHeld.callAccessible {W : List Nat} {cur : DecCursor} {s : RunState} {z : Nat}
    (hd : DisciplineS Q P hf W s) (hz : DecZeroHeld cur s z) : CallAccessible hf s z := by
  obtain ⟨o, -, hrc, -, h1 | ⟨q, oq, -, hq, -, -, hmq, hcnt, -⟩⟩ := hz
  · exact .root (.inl (by omega))
  · have hqD : q ∉ s.g.D := (hd.inv.1.held_live (a := q) (by have := hd.markHeld_le q; omega)).1
    have hst : s.g.L.count (.stale q z) = 0 := Nat.eq_zero_of_not_pos fun hp =>
      (hd.staleSource q z hp).elim hqD fun hv => hv (.root (.inl (by omega)))
    exact .edge (.root (.inl (by omega))) hq (by rw [hst]; exact hcnt) trivial

/-- **Another thread's step keeps how the call holds the zero**, and the
zero's heap entry. -/
theorem DecZeroHeld.env {W : List Nat} {t : Nat} {c p : Nat → Nat} {s s' : RunState}
    {cur : DecCursor} {z : Nat}
    (h : OtherStepT A Ψ Q P t (· ∈ W) hf c p s s') (hd : DisciplineS Q P hf W s)
    (hz : DecZeroHeld cur s z) : DecZeroHeld cur s' z ∧ s'.g.V.heap z = s.g.V.heap z := by
  have hca := hz.callAccessible hd
  obtain ⟨o, ho, hrc, hres, hcase⟩ := hz
  have keep : ∀ {b : Nat} {ob : Obj}, CallAccessible hf s b → s.g.V.heap b = some ob →
      0 < ob.1.rc → ¬ s.g.Reserved b →
      s'.g.V.heap b = s.g.V.heap b ∧ ¬ s'.g.Reserved b := fun {b ob} hcb hb hrb hnb => by
    have hu : isUnshared ob.1.rc = true := by simp [isUnshared, hrb]
    have hfr := h.frame_reach hd (CallAccessibleR.of_call hcb) hb hu hnb
    exact ⟨Classical.byContradiction fun hne => hfr (.inl (.inl hne)),
      fun hr => h.newReserved b hr hnb hcb.visible⟩
  obtain ⟨hz', hrz⟩ := keep hca ho hrc hres
  have hm := h.mine_eq
  refine ⟨⟨o, by rw [hz']; exact ho, hrc, hrz, ?_⟩, hz'⟩
  rcases hcase with h1 | ⟨q, oq, hp, hq, hrq, hresq, hmq, hcnt, hle⟩
  · exact .inl (by rw [hm]; exact h1)
  · obtain ⟨hq', hrq'⟩ := keep (.root (.inl (by omega))) hq hrq hresq
    exact .inr ⟨q, oq, hp, by rw [hq']; exact hq, hrq, hrq', by rw [hm]; exact hmq, hcnt,
      by rw [hm]; exact hle⟩

/-- **Another thread's step keeps the cursor invariant**: its core
(`DecInvCore.env`), the zero's (`DecZeroHeld.env`), the adopted fill
destination's (`OtherStepT.excl_keep`, `OtherStepT.excl_frame`), the
started one's (its writer's destination, `OtherStepT.frame_reach`). -/
theorem DecInv.env {tid a : Nat} {W : List Nat} {x x' : PhaseR × DecCursor} {c p : Nat → Nat}
    {s s' : RunState}
    (hI : DecInv Q hf tid a W x s) (h : OtherStepT A Ψ Q (fun _ => False) tid (· ∈ W) hf c p s s')
    (hf' : DecEnvE tid W x c p s s' x') :
    DecInv Q hf tid a (s'.g.keepW W) x' s' ∧ decTemp a x'.2 s' = decTemp a x.2 s := by
  obtain ⟨hC, hT⟩ := hI.toDecInvCore.env h hf'
  have hc : x'.2 = x.2 := hf'.2
  have hd := hI.disc
  refine ⟨DecInv.mk hC (fun z hz => ?_) (fun z hz => ?_) (fun d n hfl => ?_)
    (fun d n hfl => ?_) (fun d n k hfl => ?_), hT⟩
  · rw [hc] at hz
    rw [(DecZeroHeld.env h hd (hI.zeroHeld z hz)).2]; exact hI.zeroShape z hz
  · rw [hc] at hz ⊢
    exact (DecZeroHeld.env h hd (hI.zeroHeld z hz)).1
  · rw [hc] at hfl
    obtain ⟨hh, xs, hb, hw⟩ := hI.fillShape d n hfl
    have hfr : ¬ s.g.Changed s'.g d := by
      rcases hfl with hfl | ⟨k, hfl⟩
      · exact fun hch => h.excl_frame hd (hI.fillExcl d n hfl) (.inl hch)
      · obtain ⟨hmem, hdW⟩ := hI.fillPend d n k hfl
        have hwm : decFillW d n k ∈ s.g.writers := List.mem_filterMap.2 ⟨_, hmem, rfl⟩
        have hwf := hd.pendingEdge.wf _ hwm
        have hroot : (PendingOp.writer (decFillW d n k)).Root d :=
          .inl (Nat.lt_of_lt_of_le Nat.zero_lt_one (decFillW d n k).parked_dst)
        exact fun hch => h.frame_reach hd (.root (.inr ⟨_, hwm, hdW, hroot⟩)) hb
          (by rw [hwf.rc _ hb]; decide) hwf.notReserved (.inl hch)
    have hheap : s'.g.V.heap d = s.g.V.heap d :=
      Classical.byContradiction fun hne => hfr (.inl hne)
    exact ⟨hh, xs, by rw [hheap]; exact hb, WordAt.of_unchanged_array hb hfr hw⟩
  · rw [hc] at hfl
    exact h.excl_keep hd (hI.fillExcl d n hfl)
  · rw [hc] at hfl
    obtain ⟨hmem, hdW⟩ := hI.fillPend d n k hfl
    have hmem' : PendingOp.writer (decFillW d n k) ∈ s'.g.pend :=
      List.count_pos_iff.mp (by rw [h.callWriters _ hdW]; exact List.count_pos_iff.mpr hmem)
    refine ⟨hmem', ?_⟩
    simp only [GState.keepW, List.mem_filter, List.mem_map, decide_eq_true_eq]
    exact ⟨⟨decFillW d n k, List.mem_filterMap.2 ⟨_, hmem', rfl⟩, rfl⟩, hdW⟩

end DecShapes

/-! ## The shapes across the call's own edges

Not trusted (docs/TRUST.md, *Not trusted*): definitions that are proof
devices, and lemmas. -/

section DecShapesOwn

variable {Q : Nat → Prop} {hf : Nat → Nat} {tid a : Nat} {W : List Nat}
  {s s' : RunState} {Ψ : RetPolicy} {c p : Nat → Nat}

/-- The bound zero's shape and how the call holds it (a proof device). -/
def DecZeroOK (cur : DecCursor) (s : RunState) (z : Nat) : Prop :=
  (∃ o, s.g.V.heap z = some o ∧ o.2 = .sarray 0 [] ∧ o.1.tag = Layout.tagScalarArray ∧
    o.1.other = 1) ∧ DecZeroHeld cur s z

theorem DecCursor.zero_mem_addrs {cur : DecCursor} {z : Nat} (h : cur.zero = some z) :
    z ∈ cur.liveAddrs ∧ z ∈ cur.addrs := by
  have : z ∈ cur.liveAddrs := by unfold DecCursor.liveAddrs; rw [h]; simp
  exact ⟨this, List.mem_append_left _ this⟩

theorem DecCursor.pair_mem_addrs {cur : DecCursor} {site : DecPairSite} {q m : Nat}
    (h : cur.pair = some (.live site q m)) : q ∈ cur.liveAddrs := by
  unfold DecCursor.liveAddrs; rw [h]; cases site <;> simp

theorem DecCursor.fill_mem_addrs {cur : DecCursor} {d n : Nat}
    (h : cur.fill = some (.allocated d n) ∨ ∃ k, cur.fill = some (.started d n k)) :
    d ∈ cur.liveAddrs := by
  unfold DecCursor.liveAddrs; rcases h with h | ⟨k, h⟩ <;> rw [h] <;> simp

theorem DecRoles.count_le {cur : DecCursor} (h : DecRoles a cur) (x : Nat) :
    (a :: cur.addrs).count x ≤ 1 :=
  List.nodup_iff_count.mp h.1 x

theorem DecRoles.zero_ne_a {cur : DecCursor} (h : DecRoles a cur) {z : Nat}
    (hz : cur.zero = some z) : z ≠ a := by
  rintro rfl
  exact (List.nodup_cons.mp h.1).1 (DecCursor.zero_mem_addrs hz).2

theorem DecRoles.zero_ne_acc {cur : DecCursor} (h : DecRoles a cur) {z r : Nat}
    (hz : cur.zero = some z) (hr : cur.acc = some r) : z ≠ r := by
  rintro rfl
  have hc := h.count_le z
  unfold DecCursor.addrs DecCursor.liveAddrs at hc
  rw [hz, hr] at hc
  simp [List.count_append, List.count_cons] at hc
  omega

theorem DecRoles.zero_ne_mate {cur : DecCursor} (h : DecRoles a cur) {z q m : Nat}
    (hz : cur.zero = some z) (hp : cur.pair = some (.live .chunksLoop q m)) : z ≠ m := by
  rintro rfl
  have hc := h.count_le z
  unfold DecCursor.addrs DecCursor.liveAddrs at hc
  rw [hz, hp] at hc
  simp [List.count_append, List.count_cons] at hc
  omega

theorem DecRoles.zero_ne_fill {cur : DecCursor} (h : DecRoles a cur) {z d n : Nat}
    (hz : cur.zero = some z)
    (hd : cur.fill = some (.allocated d n) ∨ ∃ k, cur.fill = some (.started d n k)) : z ≠ d := by
  rintro rfl
  have hc := h.count_le z
  unfold DecCursor.addrs DecCursor.liveAddrs at hc
  rcases hd with hd | ⟨k, hd⟩ <;> rw [hz, hd] at hc <;> simp [List.count_append, List.count_cons] at hc <;>
    omega

theorem DecRoles.pair_ne_fill {cur : DecCursor} (h : DecRoles a cur) {site : DecPairSite} {q m d n : Nat}
    (hp : cur.pair = some (.live site q m))
    (hd : cur.fill = some (.allocated d n) ∨ ∃ k, cur.fill = some (.started d n k)) : q ≠ d := by
  rintro rfl
  have hc := h.count_le q
  unfold DecCursor.addrs DecCursor.liveAddrs at hc
  rcases hd with hd | ⟨k, hd⟩ <;> rw [hp, hd] at hc <;> cases site <;>
    simp [List.count_append, List.count_cons] at hc <;> omega

theorem DecKeepsBut.lite {cur : DecCursor} {ex : List Nat} (hkb : DecKeepsBut a cur ex c p s s')
    {b : Nat} (hb : b ∈ cur.liveAddrs) (hx : b ∉ ex) :
    s'.g.V.heap b = s.g.V.heap b ∧ s'.mine b = s.mine b := by
  obtain ⟨-, -, h1, h2, -⟩ := hkb b (List.mem_cons_of_mem _ hb) hx
  exact ⟨h1, h2⟩

theorem DecInv.zeroOK {φ : PhaseR} {cur : DecCursor} (hI : DecInv Q hf tid a W (φ, cur) s) {z : Nat}
    (hz : cur.zero = some z) : DecZeroOK cur s z :=
  ⟨hI.zeroShape z hz, hI.zeroHeld z hz⟩

/-- The zero and its holding pair left alone, the markings kept: the zero
kept. -/
theorem DecZeroOK.keep {cur cur' : DecCursor} {z : Nat} (hz : DecZeroOK cur s z)
    (hmk : s'.g.marks = s.g.marks)
    (hpair : ∀ q, cur.pair = some (.live .basecaseLt q z) → cur'.pair = cur.pair)
    (hk : ∀ b, (b = z ∨ cur.pair = some (.live .basecaseLt b z)) →
      s'.g.V.heap b = s.g.V.heap b ∧ s'.mine b = s.mine b) : DecZeroOK cur' s' z := by
  have hres : ∀ b, ¬ s.g.Reserved b → ¬ s'.g.Reserved b := fun b hb hr =>
    hb (by unfold GState.Reserved at hr ⊢; rw [hmk] at hr; exact hr)
  obtain ⟨⟨o₀, ho₀, hsh⟩, o, ho, hrc, hnr, hcase⟩ := hz
  obtain ⟨hzh, hzm⟩ := hk z (.inl rfl)
  refine ⟨⟨o₀, by rw [hzh]; exact ho₀, hsh⟩, o, by rw [hzh]; exact ho, hrc, hres z hnr, ?_⟩
  rcases hcase with h1 | ⟨q, oq, hp, hq, hrq, hnq, hmq, hcnt, hle⟩
  · exact .inl (by rw [hzm]; exact h1)
  · obtain ⟨hqh, hqm⟩ := hk q (.inr hp)
    exact .inr ⟨q, oq, by rw [hpair q hp]; exact hp, by rw [hqh]; exact hq, hrq, hres q hnq,
      by rw [hqm]; exact hmq, hcnt, by rw [hzm]; exact hle⟩

/-- An own edge changing the raw tokens at idle phases keeps the markings. -/
theorem OwnE_R.marks_of_raw {Q₀ : Nat → Prop} {φ φ' : PhaseR}
    (hown : OwnE_R A Ψ Q₀ Q tid hf W φ c p s s' φ') (hφ : φ = .idle) (hφ' : φ' = .idle)
    (hraw : s'.g.raw ≠ s.g.raw) : s'.g.marks = s.g.marks := by
  rcases hown with ⟨-, -, hs⟩ | ⟨_, _, _, -, e, -⟩ | ⟨_, _, _, e, -, -⟩
  · exact (OwnStepS.marks_or hs).resolve_right hraw
  · exact nomatch hφ'.symm.trans e
  · exact nomatch hφ.symm.trans e

/-- **The call's own edges keep the markings**: no action of the decimal
path's, nor a private edge, starts or advances a marking. -/
theorem DecStep.marks {φ φ' : PhaseR} {cur cur' : DecCursor}
    (hI : DecInvCore Q hf tid a W (φ, cur) s)
    (hown : OwnE_R A Ψ Q Q tid hf W φ c p s s' φ')
    (hstep : DecStep A Q tid a hf W φ c p s s' φ' cur cur') : s'.g.marks = s.g.marks := by
  rcases hstep.2 with ⟨act, hr, hop⟩ | ⟨-, -, -, hpv⟩
  · cases act with
    | incImm => exact hop.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1
    | incSkip => exact hop.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1
    | incStale => exact hop.2.2.2.2.2.2.2.2.facts.2.2.2.1
    | incCheck => exact hop.2.2.2.2.2.2.1.dels_marks.2
    | incLand => exact hop.2.2.2.2.2.2.2.2.facts.2.2.2.2.1
    | decWhole => exact hop.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1
    | relCheck => obtain ⟨⟨_, -, -, hR⟩, -⟩ := hop; cases hR; assumption
    | relLand => obtain ⟨⟨_, -, -, hR⟩, -⟩ := hop; cases hR; assumption
    | accAlloc =>
      obtain ⟨hφ, hφ', -, -, -, -, -, -, r, h, -, -, ⟨hA, h0, h1⟩, -⟩ := hop
      exact OwnE_R.marks_of_adopt hown hφ hφ' hA h0 h1
    | zeroAlloc =>
      obtain ⟨hφ, hφ', -, -, -, -, -, -, z, h, -, -, ⟨hA, h0, h1⟩, -⟩ := hop
      exact OwnE_R.marks_of_adopt hown hφ hφ' hA h0 h1
    | adoptPair site =>
      cases site with
      | basecaseLt =>
        obtain ⟨hφ, hφ', -, -, -, -, q, z, h, -, -, -, -, -, ⟨hA, h0, h1⟩, -⟩ := hop
        exact OwnE_R.marks_of_adopt hown hφ hφ' hA h0 h1
      | chunksLoop =>
        obtain ⟨hφ, hφ', -, -, -, -, q, r, h, -, -, -, -, -, ⟨hA, h0, h1⟩, -⟩ := hop
        exact OwnE_R.marks_of_adopt hown hφ hφ' hA h0 h1
    | retirePair =>
      obtain ⟨hφ, hφ', -, -, -, hA, site, q, m, o, -, -, -, ho, -, -, ho', -⟩ := hop
      refine OwnE_R.marks_of_raw hown hφ hφ' fun e => ?_
      have hb := (hA.retire_block ho ho').2.2.1
      have := congrArg List.length (hb.symm.trans e)
      simp at this
    | freePair =>
      obtain ⟨hφ, hφ', -, -, -, -, -, -, -, -, -, site, q, e, hp, hraw, -⟩ := hop
      have hmem := (hI.retired site q e hp).2
      refine OwnE_R.marks_of_raw hown hφ hφ' fun h => ?_
      have := congrArg List.length (hraw.symm.trans h)
      rw [List.length_erase_of_mem hmem] at this
      have := List.length_pos_of_mem hmem
      omega
    | zeroInc =>
      obtain ⟨-, -, -, -, -, -, -, z, o, -, -, -, -, -, hX, -⟩ := hop
      exact hX.2.2.2.2.2.2.2.1
    | zeroDecSlot =>
      obtain ⟨-, -, -, -, -, -, -, z, o, -, -, -, -, -, hX, -⟩ := hop
      exact hX.2.2.2.2.2.2.2.1
    | zeroDecProj =>
      obtain ⟨-, -, -, -, -, -, -, -, z, o, -, -, -, -, -, hX, -⟩ := hop
      exact hX.2.2.2.2.2.2.2.1
    | fillAlloc n =>
      obtain ⟨hφ, hφ', -, -, -, -, -, -, dst, h, -, -, ⟨hA, h0, h1⟩, -⟩ := hop
      exact OwnE_R.marks_of_adopt hown hφ hφ' hA h0 h1
    | fillStart =>
      obtain ⟨-, -, -, -, -, -, dst, n, -, -, -, -, hP, -⟩ := hop
      exact hP.dels_marks.2
    | fillStore =>
      obtain ⟨-, -, -, -, -, dst, n, done, -, -, -, -, -, -, -, -, hP, -⟩ := hop
      exact hP.dels_marks.2
    | fillFinish =>
      obtain ⟨-, -, -, -, -, -, -, dst, n, -, -, -, -, -, hP, -⟩ := hop
      exact hP.dels_marks.2
  · exact (DecPrivForm.dels_marks hpv.2.2.1).2

/-- The references of the call's at an idle own edge keeping the writers,
at the empty index. -/
theorem OwnE_R.mine_of_writers (hown : OwnE_R A Ψ Q Q tid hf [] .idle c p s s' .idle)
    (hw : s'.g.writers = s.g.writers) : s'.mine = fun q => s.mine q + p q - c q :=
  hown.idle_seqOwn.notW_mine (WriterEdge.not_nil_of_writers hw)

/-- **The bound zero after an own edge**: its shape and how the call holds
it. An action on `a` alone leaves every other object's entry and
holdings; an action naming bound objects keeps the others
(`DecKeepsBut`); the zero's adoption makes it the call's, at a count
of 1; the pair's adoption moves one of the call's references to the zero
into the pair; the pair's retirement moves it back; the zero's
increment and slot drop move its count and the call's references
together. -/
theorem DecStep.zero_after {φ φ' : PhaseR} {cur cur' : DecCursor}
    (hI : DecInv Q hf tid a W (φ, cur) s)
    (hown : OwnE_R A Ψ Q Q tid hf W φ c p s s' φ')
    (hstep : DecStep A Q tid a hf W φ c p s s' φ' cur cur') (hmk : s'.g.marks = s.g.marks) :
    ∀ z, cur'.zero = some z → DecZeroOK cur' s' z := by
  intro z hz'
  have hR := hstep.1
  have hd := hI.disc
  have hres : ∀ b, ¬ s.g.Reserved b → ¬ s'.g.Reserved b := fun b hb hr =>
    hb (by unfold GState.Reserved at hr ⊢; rw [hmk] at hr; exact hr)
  have hfresh : ∀ b, s.g.V.heap b = none → ¬ s'.g.Reserved b := fun b h0 hr => by
    have := hd.reservedLive b (by unfold GState.Reserved at hr ⊢; rw [hmk] at hr; exact hr)
    rw [h0] at this; cases this
  -- an edge keeping the zero's and its pair's entries and holdings
  have keepB : ∀ {ex : List Nat}, cur.zero = some z →
      (∀ q, cur.pair = some (.live .basecaseLt q z) → cur'.pair = cur.pair) →
      DecKeepsBut a cur ex c p s s' → z ∉ ex →
      (∀ q, cur.pair = some (.live .basecaseLt q z) → q ∉ ex) → DecZeroOK cur' s' z :=
    fun {ex} hz hp hkb hzx hqx => (hI.zeroOK hz).keep hmk hp fun b hb => by
      rcases hb with rfl | hb
      · exact hkb.lite (DecCursor.zero_mem_addrs hz).1 hzx
      · exact hkb.lite (DecCursor.pair_mem_addrs hb) (hqx b hb)
  -- an action on `a` alone
  have keepA : cur'.zero = cur.zero → cur'.pair = cur.pair →
      (∀ b, b ≠ a → s'.g.V.heap b = s.g.V.heap b ∧ s'.mine b = s.mine b) →
      DecZeroOK cur' s' z := fun hzc hpc hk => by
    have hz : cur.zero = some z := hzc ▸ hz'
    refine (hI.zeroOK hz).keep hmk (fun _ _ => hpc) fun b hb => hk b ?_
    rcases hb with rfl | hb
    · exact hR.zero_ne_a hz
    · exact (hR.mate_ne hb).2
  rcases hstep.2 with ⟨act, hr, hop⟩ | ⟨-, -, rfl, hpv⟩
  · cases act with
    | incImm =>
      obtain ⟨rfl, rfl, -, hpair, hzero, -, hc0, hp1, hE, -, hinc⟩ := hop
      have hW : W = [] := hI.W_nil_of_act hr nofun nofun nofun
      subst hW
      have hm := hown.mine_of_writers (by unfold GState.writers; rw [hE.2.2.2.2.2.2.2.2])
      exact keepA hzero hpair fun b hb => ⟨hinc.heap_ne hb, by rw [hm]; simp [hc0, hp1, single_ne hb]⟩
    | incSkip =>
      obtain ⟨rfl, rfl, -, hpair, hzero, -, hc0, hp1, hE, -, hinc⟩ := hop
      have hW : W = [] := hI.W_nil_of_act hr nofun nofun nofun
      subst hW
      have hm := hown.mine_of_writers (by unfold GState.writers; rw [hE.2.2.2.2.2.2.2.2])
      exact keepA hzero hpair fun b hb => ⟨hinc.heap_ne hb, by rw [hm]; simp [hc0, hp1, single_ne hb]⟩
    | incStale =>
      obtain ⟨rfl, rfl, -, hpair, hzero, -, hc0, hp1, hS⟩ := hop
      have hW : W = [] := hI.W_nil_of_act hr nofun nofun nofun
      subst hW
      have hm := hown.mine_of_writers hS.writers
      exact keepA hzero hpair fun b hb => ⟨by rw [hS.facts.1], by rw [hm]; simp [hc0, hp1, single_ne hb]⟩
    | incCheck =>
      obtain ⟨rfl, rfl, -, hpair, hzero, -, hP, hrec⟩ := hop
      have hW : W = [] := hI.W_nil_of_act hr nofun nofun nofun
      subst hW
      have hwr : s'.g.writers = s.g.writers := by
        unfold GState.writers; rw [hrec]; exact List.filterMap_cons_none rfl
      have hm := hown.mine_of_writers hwr
      obtain ⟨rfl, rfl⟩ := hP.check_cp hrec
      have hframe := (hP.check_frame hrec).1
      exact keepA hzero hpair fun b hb => ⟨by rw [hframe], by rw [hm]; simp⟩
    | incLand =>
      obtain ⟨rfl, rfl, -, hpair, hzero, -, hc0, hp1, hL⟩ := hop
      have hW : W = [] := hI.W_nil_of_act hr nofun nofun nofun
      subst hW
      have hm := hown.mine_of_writers hL.writers
      exact keepA hzero hpair fun b hb => ⟨hL.facts.1 b hb, by rw [hm]; simp [hc0, hp1, single_ne hb]⟩
    | decWhole site =>
      obtain ⟨rfl, rfl, -, hpair, hzero, -, hc1, hp0, hE, o, rc', -, -, -, hH⟩ := hop
      have hW : W = [] := hI.W_nil_of_act hr nofun nofun nofun
      subst hW
      have hm := hown.mine_of_writers (by unfold GState.writers; rw [hE.2.2.2.2.2.2.2.2])
      exact keepA hzero hpair fun b hb => ⟨by rw [hH]; exact LeanHeap.setRc_ne' hb,
        by rw [hm]; simp [hc1, hp0, single_ne hb]⟩
    | relCheck site =>
      obtain ⟨⟨rcT, -, -, hRel⟩, -, hpair, hzero, -⟩ := hop
      have e := hRel.check_eq
      exact keepA hzero hpair fun b hb => by rw [e]; exact ⟨rfl, by simp [single_ne hb]⟩
    | relLand =>
      obtain ⟨⟨rcT, -, -, hRel⟩, -, hpair, hzero, -⟩ := hop
      cases hRel with
      | commit _ _ _ _ _ _ _ _ hu _ _ _ _ _ _ _ _ hm =>
        obtain ⟨o, -, hV, -⟩ := hu
        exact keepA hzero hpair fun b hb => ⟨by rw [hV]; exact LeanHeap.setRc_ne' hb, by rw [hm]⟩
    | accAlloc =>
      obtain ⟨-, -, -, hpair, hzero, -, hkb, -⟩ := hop
      exact keepB (hzero ▸ hz') (fun _ _ => hpair) hkb List.not_mem_nil (fun _ _ => List.not_mem_nil)
    | zeroAlloc =>
      obtain ⟨rfl, rfl, -, -, hpair, -, -, -, z₀, h, hz0, hzn, hD, hoth, htag⟩ := hop
      rw [hz0] at hz'; obtain rfl : z₀ = z := Option.some.inj hz'
      have hW : W = [] := hI.W_nil_of_act hr nofun nofun nofun
      subst hW
      have hfac := hD.facts
      obtain ⟨hA, h0, h1⟩ := hD
      have hmz := OwnE_R.mine_fresh hown hd h0 h1
      have hc0 : c z₀ = 0 := by rw [hfac.1 z₀]; simp [ObjBody.refs, ObjBody.fields]
      have hp1 : p z₀ = 1 := by rw [hfac.2.1 z₀]; exact single_self _
      refine ⟨⟨_, h1, rfl, htag, hoth⟩, _, h1, by rw [hfac.2.2.1]; decide, hfresh z₀ h0, .inl ?_⟩
      rw [hfac.2.2.1, hmz, hc0, hp1]; omega
    | adoptPair site =>
      cases site with
      | basecaseLt =>
        obtain ⟨rfl, rfl, hp0, -, hzero, -, q, z₀, h, hz0, hza, hp1, hq, -, hD, -⟩ := hop
        have hz : cur.zero = some z := hzero ▸ hz'
        rw [hz] at hz0; cases hz0
        have hW : W = [] := hI.W_nil_of_act hr nofun nofun nofun
        subst hW
        have hfac := hD.facts
        obtain ⟨hA, h0, h1⟩ := hD
        obtain ⟨hnw, -, -⟩ := OwnStepS.allocAct hown.idle_seqOwn hA
          (.inl fun e => by rw [e, h0] at h1; cases h1) (hI.noCheck_of hr nofun)
        have hm := hown.idle_seqOwn.notW_mine hnw
        have hzq : z ≠ q := fun e => hq (e ▸ List.mem_cons_of_mem _ (DecCursor.zero_mem_addrs hz).2)
        have hqa : q ≠ a := fun e => hq (e ▸ List.mem_cons_self)
        have hzs : ¬ IsScalar z := hR.2.1 z (List.mem_cons_of_mem _ (DecCursor.zero_mem_addrs hz).2)
        have hcz : (ObjBody.ctor [z, a] []).refs.count z = 1 := by
          rw [ctor_refs_count hzs]; simp [Ne.symm hza]
        have hcq : (ObjBody.ctor [z, a] []).refs.count q = 0 :=
          List.count_eq_zero.mpr fun hm' => by
            simp only [ObjBody.refs, ObjBody.fields, List.mem_filter] at hm'
            simp at hm'
            rcases hm'.1 with e | e
            · exact hzq e.symm
            · exact hqa e
        obtain ⟨⟨o₀, ho₀, hsh⟩, o, ho, hrc, hnr, hcase⟩ := hI.zeroOK hz
        have hle : o.1.rc ≤ s.mine z := by
          rcases hcase with h | ⟨_, _, e, -⟩
          · exact h
          · rw [hp0] at e; cases e
        have hzh : s'.g.V.heap z = s.g.V.heap z := hfac.2.2.2 z hzq
        have hmz : s'.mine z = s.mine z - 1 := by
          rw [hm]; simp only [hfac.1 z, hfac.2.1 z, hcz, single_ne hzq]; omega
        have hmq : s'.mine q = s.mine q + 1 := by
          rw [hm]; simp only [hfac.1 q, hfac.2.1 q, hcq, single_self]; omega
        refine ⟨⟨o₀, by rw [hzh]; exact ho₀, hsh⟩, o, by rw [hzh]; exact ho, hrc, hres z hnr,
          .inr ⟨q, _, hp1, h1, by rw [hfac.2.2.1]; decide, hfresh q h0, by omega, by rw [hcz]; decide,
            by rw [hmz]; omega⟩⟩
      | chunksLoop =>
        obtain ⟨-, -, hp0, -, hzero, -, q, r, h, hacc, -, -, -, hkb, -⟩ := hop
        have hz : cur.zero = some z := hzero ▸ hz'
        refine keepB hz (fun q' e => by rw [hp0] at e; cases e) hkb ?_ (fun q' e => by
          rw [hp0] at e; cases e)
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨hR.zero_ne_a hz, hR.zero_ne_acc hz hacc⟩
    | retirePair =>
      obtain ⟨rfl, rfl, -, hzero, -, hA, site, q, m, o, hp0, hp1, hqa, ho, -, hbody, ho', -, hkb⟩ := hop
      have hz : cur.zero = some z := hzero ▸ hz'
      have hqz : q ≠ z := hR.pair_ne_zero hp0 hz
      cases site with
      | chunksLoop =>
        refine keepB hz (fun q' e => by rw [hp0] at e; cases e) hkb ?_ (fun q' e => by
          rw [hp0] at e; cases e)
        simp only [DecPairSite.fields, List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨hqz.symm, hR.zero_ne_a hz, hR.zero_ne_mate hz hp0⟩
      | basecaseLt =>
        have hmz' : cur.zero = some m := hR.2.2 q m hp0
        rw [hz] at hmz'; cases hmz'
        have hW : W = [] := hI.W_nil_of_act hr nofun nofun nofun
        subst hW
        have hfac := hA.retire_facts ho ho'
        obtain ⟨hnw, -, -⟩ := OwnStepS.allocAct hown.idle_seqOwn hA
          (.inl fun e => by rw [e, ho] at ho'; cases ho') (hI.noCheck_of hr nofun)
        have hm := hown.idle_seqOwn.notW_mine hnw
        have hza := hR.zero_ne_a hz
        have hzs : ¬ IsScalar z := hR.2.1 z (List.mem_cons_of_mem _ (DecCursor.zero_mem_addrs hz).2)
        have hcz : o.2.refs.count z = 1 := by
          rw [hbody, ctor_refs_count hzs]; simp [DecPairSite.fields, Ne.symm hza]
        have hzh : s'.g.V.heap z = s.g.V.heap z := hfac.2.2 z hqz.symm
        have hmz : s'.mine z = s.mine z + 1 := by
          rw [hm]; simp only [hfac.1 z, hfac.2.1 z, hcz, single_ne hqz.symm]; omega
        obtain ⟨⟨o₀, ho₀, hsh⟩, oz, hoz, hrc, hnr, hcase⟩ := hI.zeroOK hz
        refine ⟨⟨o₀, by rw [hzh]; exact ho₀, hsh⟩, oz, by rw [hzh]; exact hoz, hrc, hres z hnr,
          .inl ?_⟩
        rw [hmz]
        rcases hcase with h1 | ⟨-, -, -, -, -, -, -, -, hle⟩
        · push_cast; omega
        · push_cast; exact hle
    | freePair =>
      obtain ⟨-, -, -, hzero, -, -, -, -, -, -, hkb, site, q, e, hp, -⟩ := hop
      exact keepB (hzero ▸ hz') (fun q' e' => by rw [hp] at e'; cases e') hkb List.not_mem_nil
        (fun _ _ => List.not_mem_nil)
    | zeroInc =>
      obtain ⟨rfl, rfl, -, hpair, hzero, -, -, z₀, o, hz0, hza, hkb, hc0, hp1, hX, ho, hrc1, hinc⟩ := hop
      have hz : cur.zero = some z := hzero ▸ hz'
      rw [hz] at hz0; cases hz0
      have hW : W = [] := hI.W_nil_of_act hr nofun nofun nofun
      subst hW
      have hm := hown.mine_of_writers (by unfold GState.writers; rw [hX.2.2.2.2.2.2.2.2])
      have hmz : s'.mine z = s.mine z + 1 := by rw [hm]; simp [hc0, hp1]
      obtain ⟨o', ho', hV, -⟩ := hinc
      rw [ho] at ho'; cases ho'
      have hzh : s'.g.V.heap z = some ({ o.1 with rc := incRefN o.1.rc 1 }, o.2) := by
        rw [hV]; exact LeanHeap.setRc_self' ho
      have hrc2 : incRefN o.1.rc 1 = 2 := by rw [hrc1]; decide
      obtain ⟨⟨o₀, ho₀, hsh⟩, oz, hoz, -, hnr, hcase⟩ := hI.zeroOK hz
      rw [ho] at ho₀ hoz; cases ho₀; cases hoz
      refine ⟨⟨_, hzh, hsh.1, hsh.2.1, hsh.2.2⟩, _, hzh, by simp only [hrc2]; decide, hres z hnr, ?_⟩
      simp only [hrc2]
      rcases hcase with h1 | ⟨q, oq, hp, hq, hrq, hnq, hmq, hcnt, -⟩
      · exact .inl (by rw [hmz]; rw [hrc1] at h1; push_cast; omega)
      · have hqz : q ≠ z := hR.pair_ne_zero hp hz
        obtain ⟨hqh, hqm⟩ := hkb.lite (DecCursor.pair_mem_addrs hp)
          (fun e => hqz (List.mem_singleton.mp e))
        exact .inr ⟨q, oq, by rw [hpair]; exact hp, by rw [hqh]; exact hq, hrq, hres q hnq,
          by rw [hqm]; exact hmq, hcnt, by rw [hmz]; push_cast; omega⟩
    | zeroDecSlot =>
      obtain ⟨rfl, rfl, -, hpair, hzero, -, -, z₀, o, hz0, hza, hkb, hc1, hp0, hX, ho, hrc2, hdec⟩ := hop
      have hz : cur.zero = some z := hzero ▸ hz'
      rw [hz] at hz0; cases hz0
      have hW : W = [] := hI.W_nil_of_act hr nofun nofun nofun
      subst hW
      have hpend := hX.2.2.2.2.2.2.2.2
      have hnw : ¬ WriterEdge tid [] s s' :=
        WriterEdge.not_nil_of_writers (by unfold GState.writers; rw [hpend])
      have hm := hown.idle_seqOwn.notW_mine hnw
      have hcons := hown.idle_seqOwn.notW_consumed hnw z
      rw [hc1 z, single_self] at hcons
      have hmz : s'.mine z = s.mine z - 1 := by rw [hm]; simp [hc1, hp0]
      obtain ⟨o', rc', ho', hdr, o'', ho'', hV, -⟩ := hdec
      rw [ho] at ho' ho''; cases ho'; cases ho''
      rw [hrc2] at hdr
      have hrc' : rc' = 1 := by
        have : decRef 2 = some 1 := by decide
        rw [this] at hdr; cases hdr; rfl
      subst hrc'
      have hzh : s'.g.V.heap z = some ({ o.1 with rc := 1 }, o.2) := by
        rw [hV]; exact LeanHeap.setRc_self' ho
      obtain ⟨⟨o₀, ho₀, hsh⟩, oz, hoz, -, hnr, hcase⟩ := hI.zeroOK hz
      rw [ho] at ho₀ hoz; cases ho₀; cases hoz
      refine ⟨⟨_, hzh, hsh.1, hsh.2.1, hsh.2.2⟩, _, hzh, by simp, hres z hnr, ?_⟩
      rcases hcase with h1 | ⟨q, oq, hp, hq, hrq, hnq, hmq, hcnt, hle⟩
      · exact .inl (by rw [hmz]; rw [hrc2] at h1; show (1 : Int) ≤ _; push_cast; omega)
      · have hqz : q ≠ z := hR.pair_ne_zero hp hz
        obtain ⟨hqh, hqm⟩ := hkb.lite (DecCursor.pair_mem_addrs hp)
          (fun e => hqz (List.mem_singleton.mp e))
        exact .inr ⟨q, oq, by rw [hpair]; exact hp, by rw [hqh]; exact hq, hrq, hres q hnq,
          by rw [hqm]; exact hmq, hcnt, by rw [hmz]; show (1 : Int) ≤ _; push_cast; omega⟩
    | zeroDecProj =>
      obtain ⟨-, -, -, -, -, hzero, -⟩ := hop
      rw [hzero] at hz'; cases hz'
    | fillAlloc n =>
      obtain ⟨-, -, -, -, hpair, hzero, hkb, -⟩ := hop
      exact keepB (hzero ▸ hz') (fun _ _ => hpair) hkb List.not_mem_nil (fun _ _ => List.not_mem_nil)
    | fillStart =>
      obtain ⟨-, -, -, hpair, hzero, -, dst, n, hfa, -, -, hkb, -⟩ := hop
      have hz : cur.zero = some z := hzero ▸ hz'
      exact keepB hz (fun _ _ => hpair) hkb
        (fun e => hR.zero_ne_fill hz (.inl hfa) (List.mem_singleton.mp e))
        (fun q hq e => hR.pair_ne_fill hq (.inl hfa) (List.mem_singleton.mp e))
    | fillStore =>
      obtain ⟨-, -, -, hpair, hzero, dst, n, done, hfa, -, -, -, -, hkb, -⟩ := hop
      have hz : cur.zero = some z := hzero ▸ hz'
      exact keepB hz (fun _ _ => hpair) hkb
        (fun e => hR.zero_ne_fill hz (.inr ⟨_, hfa⟩) (List.mem_singleton.mp e))
        (fun q hq e => hR.pair_ne_fill hq (.inr ⟨_, hfa⟩) (List.mem_singleton.mp e))
    | fillFinish =>
      obtain ⟨-, -, -, hpair, hzero, -, -, dst, n, hfa, -, -, hkb, -⟩ := hop
      have hz : cur.zero = some z := hzero ▸ hz'
      exact keepB hz (fun _ _ => hpair) hkb
        (fun e => hR.zero_ne_fill hz (.inr ⟨_, hfa⟩) (List.mem_singleton.mp e))
        (fun q hq e => hR.pair_ne_fill hq (.inr ⟨_, hfa⟩) (List.mem_singleton.mp e))
  · exact keepB hz' (fun _ _ => rfl) hpv.2.2.2.2.2.1 List.not_mem_nil (fun _ _ => List.not_mem_nil)

end DecShapesOwn

/-! ## The fill's shape across the call's own edges, and the invariant

Not trusted (docs/TRUST.md, *Not trusted*): lemmas. -/

section DecShapesFill

variable {Q : Nat → Prop} {hf : Nat → Nat} {tid a : Nat} {W : List Nat}
  {s s' : RunState} {Ψ : RetPolicy} {c p : Nat → Nat}

/-- **A fill's step keeps its destination's capacity and size word**: the
start writes the size word, a store an element slot past it, the finish
nothing. -/
theorem PendStepX.fill_dst {g g' : GState} {W : List Nat} {w : EdgeWriter} {v : Nat}
    (step : PendStepX A c p g g') (hF : FillForm W w v g g') {h : ObjHdr} {cap : Nat}
    {xs : List Nat} (hb : g.V.heap w.dst = some (h, .array cap xs))
    (hw : WordAt g.rd (w.dst + Layout.offSize) w.size) :
    ∃ xs', g'.V.heap w.dst = some (h, .array cap xs') ∧
      WordAt g'.rd (w.dst + Layout.offSize) w.size := by
  have hno := hF.count_other
  cases step with
  | @start _ _ w₁ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hV _ _ _ _ _ _ _ hpend _ hwd =>
    have e : w₁ = w := by
      rcases hF with ⟨-, -, hp⟩ | ⟨hm, -, -, hp⟩ | ⟨hm, -, -, hp⟩
      · rw [hp] at hpend
        simp only [List.cons.injEq, PendingOp.writer.injEq] at hpend
        exact hpend.1.symm
      · have := congrArg List.length (hp.symm.trans hpend); simp at this
      · have := congrArg List.length (hp.symm.trans hpend)
        rw [List.length_erase_of_mem hm] at this
        simp only [List.length_cons] at this
        omega
    subst e
    exact ⟨xs, by rw [hV]; exact hb, hwd⟩
  | @store _ _ w₁ h₁ cap₁ xs₁ a₁ hmem _ hdst _ _ _ _ _ hV _ _ _ _ _ _ _ hpend hwo _ _ _ _ _ =>
    have e : w₁ = w := by
      rcases hF with ⟨-, -, hp⟩ | ⟨-, -, -, hp⟩ | ⟨hm', -, -, hp⟩
      · have := congrArg List.length (hp.symm.trans hpend); simp at this
      · refine Classical.byContradiction fun hne => ?_
        have h1 := count_mapIte_le g.pend (x := .writer w) (y := .writer (w.stored v))
          (z := .writer w₁) (fun h => hne (PendingOp.writer.inj h))
        have h0 := count_mapIte_self g.pend (x := .writer w₁) (y := .writer (w₁.stored a₁))
          (fun h => w₁.stored_ne a₁ (PendingOp.writer.inj h))
        rw [← hp, hpend] at h1
        have := List.count_pos_iff.mpr hmem; omega
      · have := congrArg List.length (hp.symm.trans hpend)
        rw [List.length_erase_of_mem hm', List.length_map] at this
        have := List.length_pos_of_mem hm'; omega
    subst e
    rw [hb] at hdst; cases hdst
    refine ⟨xs ++ [a₁], by rw [hV]; simp [LeanHeap.set], fun i hi => ?_⟩
    have hi' : i < 8 := by have := hi; rw [leBytes_length] at this; exact this
    rw [hwo _ (.inl (by simp only [Layout.offSize, Layout.arrayDataOff]; omega))]
    exact hw i hi
  | finish _ _ _ _ _ hV hrd =>
    exact ⟨xs, by rw [hV]; exact hb, by rw [hrd]; exact hw⟩
  | @begin _ _ a n l _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp _ _ =>
    have := hno (.acquire a n l) fun _ e => by cases e
    rw [hp] at this; simp at this
  | @commit _ _ a n l _ _ hmem _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp =>
    have := hno (.acquire a n l) fun _ e => by cases e
    rw [hp, List.count_erase_self] at this; have := List.count_pos_iff.mpr hmem; omega
  | @getOpen _ _ x v' _ _ l _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp _ _ =>
    have := hno (.refGet x v' .open l) fun _ e => by cases e
    rw [hp] at this; simp at this
  | @getInc _ _ x v' l hmem _ _ _ _ _ _ _ _ hp =>
    have := hno (.refGet x v' .open l) fun _ e => by cases e
    rw [hp, count_mapIte_self _ (by simp)] at this; have := List.count_pos_iff.mpr hmem; omega
  | @getCheck _ _ x v' l _ hmem _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp =>
    have := hno (.refGet x v' .open l) fun _ e => by cases e
    rw [hp, count_mapIte_self _ (by simp)] at this; have := List.count_pos_iff.mpr hmem; omega
  | @getCommit _ _ x v' l _ _ hmem _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp =>
    have := hno (.refGet x v' .checked l) fun _ e => by cases e
    rw [hp, count_mapIte_self _ (by simp)] at this; have := List.count_pos_iff.mpr hmem; omega
  | @getSkip _ _ x v' l _ hmem _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp =>
    have := hno (.refGet x v' .open l) fun _ e => by cases e
    rw [hp, count_mapIte_self _ (by simp)] at this; have := List.count_pos_iff.mpr hmem; omega
  | @getClose _ _ x v' _ _ l hmem _ _ _ _ _ _ _ _ _ _ _ _ hp _ _ _ _ =>
    have := hno (.refGet x v' .incd l) fun _ e => by cases e
    rw [hp, List.count_erase_self] at this; have := List.count_pos_iff.mpr hmem; omega
  | @relCheck _ _ t a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp =>
    have := hno (.release t a) fun _ e => by cases e
    rw [hp] at this; simp at this
  | @relCommit _ _ t a _ hmem _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp =>
    have := hno (.release t a) fun _ e => by cases e
    rw [hp, List.count_erase_self] at this; have := List.count_pos_iff.mpr hmem; omega
  | @relAbort _ _ t a hmem _ _ _ _ _ _ _ _ _ _ hp =>
    have := hno (.release t a) fun _ e => by cases e
    rw [hp, List.count_erase_self] at this; have := List.count_pos_iff.mpr hmem; omega
  | @staleCheck _ _ t a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp =>
    have := hno (.staleCheck t a) fun _ e => by cases e
    rw [hp] at this; simp at this

/-- **The fill destination after an own edge**: its shape, exclusively the
call's while adopted, its writer in flight while started. The adoption
makes it the call's at a count of 1 (as `DecStep.exempt_after`); the
start and the stores keep its capacity and size word
(`PendStepX.fill_dst`); no other edge binds it. -/
theorem DecStep.fill_after {φ φ' : PhaseR} {cur cur' : DecCursor}
    (hI : DecInv Q hf tid a W (φ, cur) s)
    (hown : OwnE_R A Ψ Q Q tid hf W φ c p s s' φ')
    (hstep : DecStep A Q tid a hf W φ c p s s' φ' cur cur') :
    (∀ d n, (cur'.fill = some (.allocated d n) ∨ ∃ k, cur'.fill = some (.started d n k)) →
      ∃ h xs, s'.g.V.heap d = some (h, .array n xs) ∧ WordAt s'.g.rd (d + Layout.offSize) n) ∧
    (∀ d n, cur'.fill = some (.allocated d n) → CallExcl s' d) ∧
    (∀ d n k, cur'.fill = some (.started d n k) →
      .writer (decFillW d n k) ∈ s'.g.pend ∧ d ∈ s.g.callW W s'.g) := by
  have hd := hI.disc
  have vac : cur'.fill = none →
      (∀ d n, (cur'.fill = some (.allocated d n) ∨ ∃ k, cur'.fill = some (.started d n k)) →
        ∃ h xs, s'.g.V.heap d = some (h, .array n xs) ∧ WordAt s'.g.rd (d + Layout.offSize) n) ∧
      (∀ d n, cur'.fill = some (.allocated d n) → CallExcl s' d) ∧
      (∀ d n k, cur'.fill = some (.started d n k) →
        .writer (decFillW d n k) ∈ s'.g.pend ∧ d ∈ s.g.callW W s'.g) := fun h0 => by
    refine ⟨fun d n h => ?_, fun d n h => ?_, fun d n k h => ?_⟩
    · rcases h with h | ⟨k, h⟩ <;> rw [h0] at h <;> cases h
    · rw [h0] at h; cases h
    · rw [h0] at h; cases h
  rcases hstep.2 with ⟨act, hr, hop⟩ | ⟨-, -, rfl, hpv⟩
  · have hsame : cur'.fill = cur.fill → act ≠ .fillStart → act ≠ .fillStore → act ≠ .fillFinish →
        cur'.fill = none := fun e h0 h1 h2 => by rw [e, hI.fill_none hr h0 h1 h2]
    cases act with
    | fillAlloc n₁ =>
      obtain ⟨hφ, hφ', -, -, -, -, -, -, dst, hh, hf2, -, hAd, -, -, hwd⟩ := hop
      have hfac := hAd.facts
      obtain ⟨hA, h0, h1⟩ := hAd
      have hmk := OwnE_R.marks_of_adopt hown hφ hφ' hA h0 h1
      have hU := hd.inv.1.unref (.inr h0)
      have mine0 : s.mine dst = 0 := by have := hd.markHeld_le dst; have := hU.1; omega
      have hc0 : c dst = 0 := by rw [hfac.1 dst]; exact array_nil_refs_count _ _
      have hp1 : p dst = 1 := by rw [hfac.2.1 dst]; exact single_self _
      have hx : CallExcl s' dst := by
        refine ⟨⟨_, h1, hfac.2.2.1⟩, ?_, ?_, fun e he ht => ?_, ?_⟩
        · rw [OwnE_R.mine_fresh hown hd h0 h1, mine0, hp1, hc0]
        · rw [hA.held dst, hU.1, hp1, hc0]
        · rw [hA.kept.1] at he
          exact .inl (hU.2.1 e he ht)
        · rintro ⟨r, hr', hm⟩
          have := hd.reservedLive dst ⟨r, hmk ▸ hr', hm⟩
          rw [h0] at this
          cases this
      refine ⟨fun d n h => ?_, fun d n h => ?_, fun d n k h => ?_⟩
      · rcases h with h | ⟨k, h⟩ <;> rw [hf2] at h <;> cases h
        exact ⟨hh, [], h1, hwd⟩
      · rw [hf2] at h; cases h; exact hx
      · rw [hf2] at h; cases h
    | fillStart =>
      obtain ⟨-, -, -, -, -, -, dst, n, hfa, hfs, -, -, hP, hrec⟩ := hop
      have fresh := hP.start_fresh hrec
      have hmem : dst ∈ s.g.callW W s'.g := GState.mem_callW_start hrec fresh
      have hF : FillForm W (decFillW dst n 0) (box 0) s.g s'.g := .inl ⟨rfl, hmem, hrec⟩
      obtain ⟨hh, xs, hb, hw⟩ := hI.fillShape dst n (.inl hfa)
      obtain ⟨xs', hb', hw'⟩ := hP.fill_dst hF hb hw
      refine ⟨fun d n' h => ?_, fun d n' h => ?_, fun d n' k h => ?_⟩
      · rcases h with h | ⟨k, h⟩ <;> rw [hfs] at h <;> cases h
        exact ⟨hh, xs', hb', hw'⟩
      · rw [hfs] at h; cases h
      · rw [hfs] at h; cases h
        exact ⟨by rw [hrec]; exact List.mem_cons_self, hmem⟩
    | fillStore =>
      obtain ⟨-, -, -, -, -, dst, n, done, hfa, hfs, hlt, hdW, -, -, -, hin, hP, hrec⟩ := hop
      have hrec' : s'.g.pend = s.g.pend.map fun op =>
          if op = .writer (decFillW dst n done) then .writer ((decFillW dst n done).stored (box 0))
          else op := by
        rw [decFillW_stored]; exact hrec
      have hF : FillForm W (decFillW dst n done) (box 0) s.g s'.g := .inr (.inl ⟨hin, hdW, hlt, hrec'⟩)
      obtain ⟨hh, xs, hb, hw⟩ := hI.fillShape dst n (.inr ⟨_, hfa⟩)
      obtain ⟨xs', hb', hw'⟩ := hP.fill_dst hF hb hw
      have hmem' : PendingOp.writer (decFillW dst n (done + 1)) ∈ s'.g.pend := by
        rw [hrec]; exact List.mem_map.mpr ⟨_, hin, by simp⟩
      have hcw : dst ∈ s.g.callW W s'.g := by
        unfold GState.callW
        rw [List.mem_filter]
        exact ⟨List.mem_map.mpr ⟨decFillW dst n (done + 1),
          List.mem_filterMap.2 ⟨_, hmem', rfl⟩, rfl⟩, by simp [hdW]⟩
      refine ⟨fun d n' h => ?_, fun d n' h => ?_, fun d n' k h => ?_⟩
      · rcases h with h | ⟨k, h⟩ <;> rw [hfs] at h <;> cases h
        exact ⟨hh, xs', hb', hw'⟩
      · rw [hfs] at h; cases h
      · rw [hfs] at h; cases h
        exact ⟨hmem', hcw⟩
    | fillFinish => exact vac hop.2.2.2.2.2.1
    | adoptPair site =>
      cases site <;> exact vac (hsame hop.2.2.2.2.2.1 nofun nofun nofun)
    | _ =>
      exact vac (hsame (by
        first
          | exact hop.2.2.2.2
          | exact hop.2.2.2.2.1
          | exact hop.2.2.2.2.2.1
          | exact hop.2.2.2.2.2.2.1) nofun nofun nofun)
  · exact vac hpv.2.1

end DecShapesFill

/-! ## The cursor invariant across the call's own edges -/

section DecInvOwn

variable {Q : Nat → Prop} {hf : Nat → Nat} {tid a : Nat} {W : List Nat}
  {s s' : RunState} {Ψ : RetPolicy} {c p : Nat → Nat}

/-- **Every own edge of the split path** carries the cursor invariant
(its core, `DecInvCore.own`; the zero's, `DecStep.zero_after`; the
fill's, `DecStep.fill_after`) and is labelled at the accounting the
cursor reads. -/
theorem DecInv.own {x x' : PhaseR × DecCursor} (hI : DecInv Q hf tid a W x s)
    (h : DecOwnE A Ψ Q Q tid a hf W x c p s s' x') :
    DecInv Q hf tid a (s.g.callW W s'.g) x' s' ∧
      TempLabel A Ψ Q Q tid hf a PhaseR Unit relOfR (ScalarFillLab A) W x.1 c p s s' x'.1
        (decTemp a x.2 s) (decTemp a x'.2 s') (DecStepEv a s x'.1 x.2 x'.2) := by
  obtain ⟨hC, hL⟩ := hI.toDecInvCore.own h
  obtain ⟨φ, cur⟩ := x
  obtain ⟨φ', cur'⟩ := x'
  obtain ⟨hown, hstep⟩ := h
  have hmk := DecStep.marks hI.toDecInvCore hown hstep
  have hz := DecStep.zero_after hI hown hstep hmk
  obtain ⟨hf1, hf2, hf3⟩ := DecStep.fill_after hI hown hstep
  exact ⟨DecInv.mk hC (fun z h => (hz z h).1) (fun z h => (hz z h).2) hf1 hf2 hf3, hL⟩

theorem DecInv.start {x : Nat} {s₀ : RunState} {word : List DecAct} (he : DecEntry tid a x s₀)
    (hx : DecExpands x word) (hd : DisciplineS Q (fun _ => False) hf [] s₀) (hmine : s₀.mine a = 0) :
    DecInv Q hf tid a [] (.idle, DecCursor.start word) s₀ ∧
      decTemp a (DecCursor.start word) s₀ = ⟨0, [], false, ()⟩ := by
  obtain ⟨hC, hT⟩ := DecInvCore.start (Q := Q) (hf := hf) he hx hd hmine
  refine ⟨DecInv.mk hC (fun _ h => nomatch h) (fun _ h => nomatch h) (fun _ _ h => ?_)
    (fun _ _ h => nomatch h) (fun _ _ _ h => nomatch h), hT⟩
  rcases h with h | ⟨_, h⟩ <;> exact nomatch h

theorem DecInv.finish {s : RunState} (hI : DecInv Q hf tid a W (.idle, DecCursor.start []) s) :
    W = [] ∧ decTemp a (DecCursor.start []) s = ⟨0, [], false, ()⟩ ∧ s.mine a = 0 ∧
      ClosedEntry tid s.g ∧ ∀ b, .staleCheck tid b ∉ s.g.pend :=
  hI.toDecInvCore.finish

/-- **The call's own edge keeps the decimal run's cut well formed**
(`DecCutWF.own_core`, from the invariant's core). -/
theorem DecCutWF.own {x x' : PhaseR × DecCursor} (hI : DecInv Q hf tid a W x s)
    (hw : DecCutWF A Q hf W x.2 s) (h : DecOwnE A Ψ Q Q tid a hf W x c p s s' x') :
    DecCutWF A Q hf (s.g.callW W s'.g) x'.2 s' :=
  DecCutWF.own_core hI.toDecInvCore hw h

end DecInvOwn
/-! ## The embedding, discipline alone -/

/-- **The split path embeds, under the discipline alone**: the labelled
temporary run, the log-carrying spine, the log's excess zero, and the end
closed. The invariant is the cursor's (`DecInv`). -/
theorem DecTraceOn.embed_disc {Ψ : RetPolicy} {Q : Nat → Prop} {tid : Nat} {hf : Nat → Nat}
    {a x r : Nat} {s₀ : RunState} {tr : List RunStep} {word : List DecAct}
    (hg : DecTraceOn A Ψ Q Q tid hf a x r s₀ tr word)
    (hd : DisciplineS Q (fun _ => False) hf [] s₀) (ha : Q a) (hmine : s₀.mine a = 0) :
    ∃ log, DecEmbedded A Ψ Q tid hf a s₀ tr word log := by
  obtain ⟨hI₀, hT₀⟩ := DecInv.start (Q := Q) (hf := hf) hg.1 hg.2.1 hd hmine
  exact DecTraceOn.embed_of hg hd ha (DecInv Q hf tid a) (decTemp a) (fun hI h _ => hI.own h)
    (fun hI h hf' => hI.env h hf') hI₀ hT₀ (fun hI => hI.finish)

/-! ## The cuts well formed -/

/-- **The split path's spine at well-formed cuts** (not trusted): the
spine (`DecOwnE`, `DecEnvE`), the cut well formed (`DecCutWF`, at the
spine's writer index and cursor) before and after every edge. -/
def DecCuts (A : AddrProfile) (Ψ : RetPolicy) (Q : Nat → Prop) (tid : Nat) (hf : Nat → Nat)
    (a : Nat) (s₀ : RunState) (tr : List RunStep) (word : List DecAct) : Prop :=
  GRunS.SeqOn A Ψ (PhaseR × DecCursor)
    (fun W x c p s s' x' => DecCutWF A Q hf W x.2 s ∧ DecOwnE A Ψ Q Q tid a hf W x c p s s' x' ∧
      DecCutWF A Q hf (s.g.callW W s'.g) x'.2 s')
    (fun W x c p s s' x' => DecCutWF A Q hf W x.2 s ∧ DecEnvE tid W x c p s s' x' ∧
      DecCutWF A Q hf (s'.g.keepW W) x'.2 s')
    Q (fun _ => False) tid hf [] (.idle, DecCursor.start word) s₀ tr (.idle, DecCursor.start [])

/-- The spine from a cut where the cursor invariant holds and the cut is
well formed is at well-formed cuts throughout: `DecCutWF.own`,
`DecCutWF.env`, the invariant carried by `DecInv.own`, `DecInv.env`. -/
theorem DecCuts.of_inv {Ψ : RetPolicy} {Q : Nat → Prop} {tid : Nat} {hf : Nat → Nat} {a : Nat}
    {W : List Nat} {x xₑ : PhaseR × DecCursor} {s : RunState} {tr : List RunStep}
    (h : GRunS.SeqOn A Ψ (PhaseR × DecCursor) (DecOwnE A Ψ Q Q tid a hf) (DecEnvE tid) Q
      (fun _ => False) tid hf W x s tr xₑ)
    (hI : DecInv Q hf tid a W x s) (hc : DecCutWF A Q hf W x.2 s) :
    GRunS.SeqOn A Ψ (PhaseR × DecCursor)
      (fun W x c p s s' x' => DecCutWF A Q hf W x.2 s ∧ DecOwnE A Ψ Q Q tid a hf W x c p s s' x' ∧
        DecCutWF A Q hf (s.g.callW W s'.g) x'.2 s')
      (fun W x c p s s' x' => DecCutWF A Q hf W x.2 s ∧ DecEnvE tid W x c p s s' x' ∧
        DecCutWF A Q hf (s'.g.keepW W) x'.2 s')
      Q (fun _ => False) tid hf W x s tr xₑ := by
  induction h with
  | done W x s => exact .done _ _ _
  | @own W x x₁ xₑ c p s s₁ tr step seqCheck seqWriter seqSlot _ ih =>
    have hc' := DecCutWF.own hI hc step
    exact .own ⟨hc, step, hc'⟩ seqCheck seqWriter seqSlot (ih (hI.own step).1 hc')
  | @env W x x₁ xₑ c p s s₁ tr step frame _ ih =>
    have hI' := (hI.env step frame).1
    have hc' : DecCutWF A Q hf (s₁.g.keepW W) x₁.2 s₁ := by
      rw [frame.2]; exact DecCutWF.env step hc
    exact .env step ⟨hc, frame, hc'⟩ (ih hI' hc')

/-! ## The embedding -/

/-- **The split path embeds at well-formed cuts**: under the discipline,
the layout with the fill bracket (`DecLaid`, at the start the layout) and
well-formed tokens at the start, the embedding under the discipline alone
(`DecTraceOn.embed_disc`) and the spine at well-formed cuts
(`DecCuts.of_inv`). -/
theorem DecTraceOn.embed {Ψ : RetPolicy} {Q : Nat → Prop} {tid : Nat} {hf : Nat → Nat}
    {a x r : Nat} {s₀ : RunState} {tr : List RunStep} {word : List DecAct}
    (hg : DecTraceOn A Ψ Q Q tid hf a x r s₀ tr word)
    (hd : DisciplineS Q (fun _ => False) hf [] s₀) (hL : DecLaid A hf (DecCursor.start word) s₀)
    (hT : s₀.g.TokensOK) (ha : Q a) (hmine : s₀.mine a = 0) :
    ∃ log, DecEmbedded A Ψ Q tid hf a s₀ tr word log ∧ DecCuts A Ψ Q tid hf a s₀ tr word := by
  obtain ⟨log, he⟩ := DecTraceOn.embed_disc hg hd ha hmine
  obtain ⟨hI₀, -⟩ := DecInv.start (Q := Q) (hf := hf) hg.1 hg.2.1 hd hmine
  exact ⟨log, he, DecCuts.of_inv hg.2.2.1 hI₀ ⟨hd, hL, hT⟩⟩

/-- **The split path's sign, under the discipline alone**: its embedding
(`DecTraceOn.embed_disc`) and `DecEmbedded.sign`. -/
theorem DecTraceOn.sign {Ψ : RetPolicy} {Q : Nat → Prop} {tid : Nat} {hf : Nat → Nat}
    {a x r : Nat} {s₀ : RunState} {tr : List RunStep} {word : List DecAct}
    (hg : DecTraceOn A Ψ Q Q tid hf a x r s₀ tr word)
    (hd : DisciplineS Q (fun _ => False) hf [] s₀) (ha : Q a) (hmine : s₀.mine a = 0) :
    ∃ log, DecEmbedded A Ψ Q tid hf a s₀ tr word log ∧ DecSign a s₀ tr log := by
  obtain ⟨log, he⟩ := DecTraceOn.embed_disc hg hd ha hmine
  exact ⟨log, he, he.sign hd ha⟩

end LeanObjectModel
