/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.RelySteps
public import LeanObjectModel.BigNumGlobal
public import LeanObjectModel.FixArgsEntry
public import LeanObjectModel.ApplyGlobal
public import LeanObjectModel.CallGlobal
public import LeanObjectModel.RelyPublish
public import LeanObjectModel.RelyAccounting

/-!
# The closure and big-number contracts as runs of the call's own steps (milestone 5)

Each contract below is realized by a run of the call's own steps
(a `GRun` among any other threads' steps, `env`), from a run state whose
view and bytes are the contract's start to one whose view and bytes are
its end, with the call's references updated by what the contract
consumes and produces. No step of these runs is a marking walk, so each
is stated at the strongest marking check, `OwnStepM A Ψ Q (fun _ => True) hf`,
and is one at every check `Qm` (`GRun.anyM`): at `Q`, a run of
`OwnStep A Ψ Q hf`, whose discipline facts the proofs use; at a caller's
larger set, of which `Q` protects only part, a run of the shape
`GRun.callMut` takes, so a phase can touch an object the caller lends
the call to update in place:

- a fresh object (`NewObj`, `NewBig`, `StringResult`): scratch storage
  written (`Prim.scratch`), a block allocated (`AllocStep.alloc`, the
  call's new token), its bytes written (`AllocStep.init`) and the block
  adopted as the object (`AllocStep.adopt`), whose end view is the
  contract's `V.addObj r o` (`AllocView.publish_allocated`);
- `IncEach` as one `lean_inc_ref` per element (`OwnStep.incEachRun`),
  each an `IncRefN` primitive, and `SharedBig` (scratch, then the
  result's increment) and `BigResult` (a small result, a fresh big
  number or a shared one);
- `ReleaseClosure`: an exclusive closure freed (`Prim.freeObject`), a
  shared one's fixed arguments incremented and the closure dropped
  (`Prim.decRef` with its deletion; `OwnStep.decRefRun`);
- `OverCall` and `OverReturn`: the release before the call; or an
  exclusive closure retired (`OwnStep.retireRun`, `AllocStep.retire`, one
  atomic step, with no ledger entry from it by the discipline,
  `Discipline.noSrc_of_mine`) and its block freed after the call
  (`AllocStep.free`, the call's token); or a shared one's fixed arguments
  incremented and the closure dropped after the call;
- `DecodeDecimalLit`: the drop of the string, then the number and the
  `some` cell, fresh;
- `FixArgs` in the runtime's order (apply.cpp:13-37): the closure's block
  allocated and its header and fixed arguments written
  (`OwnStep.allocInitRun`), `f` released while the block is pending, then
  the new arguments written (`OwnStep.initRun`) and the block adopted
  (`OwnStep.adoptRun`). The
  contract states the release with the closure added; with the block
  pending the release is the same (`ReleaseClosure.toPending`): the
  deletion loop never reaches the fresh address, which no object the
  drop can exhaust refers to (`Deletion.of_set`, `delLoop_set`).

Each run's primitives' domains are derived at the states they run in
(but for the shared-number branch of `BigResult.ownRun`, stated over the
global invariant alone, derived by `BigResult.ownRun_of_discipline`, and `OverReturn.ownRun`'s shared drop, which
takes `DropPreGlobal`, derived by `OverCall.nestRun` at the code's end)
from the discipline and the layout there (`Discipline.dropPreGlobal`,
`Discipline.freeObjectPreGlobal`, `Discipline.incDomain`: what the call
reaches is visible, off the deletion list, so encoded, its count word
readable and apart, not an external object), but for what neither
says, which is asked at the contract's start: for a drop, that what it
can free is allocator-backed (its ledger half, no entry about what it
can exhaust without a source, being the discipline's,
`Discipline.src_of_exhausts`), packable unless it is the root and not a
task, and that it touches no protected single-threaded object; for an
exclusive free, `StaleOnly` and allocator backing; for an increment,
that it is of no protected single-threaded object. Where the contract
fixes what a drop can exhaust, these are asked of that alone: a shared
closure's drop after its fixed arguments' increments exhausts only the
closure (`DropExhausts.eq_of_incEach_refs`), a string's only the string
(`DropExhausts.eq_of_refs_nil`), and what a drop does not touch it
leaves as it was (`DecRef.heap_eq_of_not_touches`). A fresh object's
allocator bounds are asked of the block the call allocates, named by
the contract's end view, but where its encoding bounds its size.
The big-number runs decompose the call-level contracts, in the
contracts' own order and storage abstraction: a temporary block is
scratch storage (`ScratchOnly`, as the contracts state it), and a
result's blocks are fresh where the contract allocates them
(`DecodeDecimalLit` takes the drop first, though the runtime may reuse
the scan's cell); a temporary reference is not a step of theirs. That
erasing the temporaries is sound is proved only for an argument frozen
through the call, under the trusted interference assumption for
big-number calls (`BigTempQuiet`, through `BigTempQuiet.project`,
`BigTemp.lean`), which concerns the finer model's window of states, not
these lemmas' states, so is not a premise of theirs. At a live shared
count, which other threads can carry into the sticky-drop band between a
temporary's increment and its drop, the pair does not cancel: the drop's
`skippedDrop` accounts for the leaked increment, and the erasure holds up
to that residue (`BigTempLive.lean`); `BigTempRuns.lean` places these
runs among the temporaries and other threads' steps (`BigResult.tempBoundary`).
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile} {Ψ : RetPolicy}

/-- A run's consumed and produced references are functions: pointwise
equal ones give the same run. -/
theorem GRun.cast {own env : (Nat → Nat) → (Nat → Nat) → RunState → RunState → Prop}
    {c p c' p' : Nat → Nat} {s s' : RunState} (h : GRun own env c p s s')
    (hc : ∀ q, c q = c' q) (hp : ∀ q, p q = p' q) : GRun own env c' p' s s' := by
  rw [← funext hc, ← funext hp]; exact h

/-- A byte inside a range apart from the view is apart from it. -/
theorem AllocView.Apart.point {V : AllocView} {p n x : Nat} (h : V.Apart p n) (h1 : p ≤ x)
    (h2 : x < p + n) : V.Apart x 1 :=
  ⟨fun a o ha => (h.1 a o ha).imp (fun _ => by omega) (fun _ => by omega),
    fun b hb => (h.2.1 b hb).imp (fun _ => by omega) (fun _ => by omega),
    fun b hb => (h.2.2 b hb).imp (fun _ => by omega) (fun _ => by omega)⟩

/-- Scratch storage (`ScratchOnly`) is what `Prim.scratch` writes: bytes
apart from the view, in the address space. -/
theorem ScratchOnly.scratch {E : RuntimeEnv A} {V : AllocView} {rd rd' : ByteReader}
    (h : ScratchOnly E V rd rd') : ∀ x, rd' x ≠ rd x → V.Apart x 1 ∧ x < A.top := fun x hx => by
  obtain ⟨p, n, hF, hap, h1, h2⟩ := h x hx
  have := E.fresh_ok p n hF
  unfold AddrProfile.RangeOK at this
  exact ⟨hap.point h1 h2, by omega⟩

/-- **The call writes scratch storage** as its own step: no count, body,
ledger entry or token changes. -/
theorem OwnStep.scratch {Q Qm : Nat → Prop} {hf : Nat → Nat} {E : RuntimeEnv A} (s : RunState)
    {rd₁ : ByteReader} (hinv : s.g.Inv) (hidle : s.g.CallIdle) (hsc : ScratchOnly E s.g.V s.g.rd rd₁) :
    OwnStepM A Ψ Q Qm hf (fun _ => 0) (fun _ => 0) s
      { s with g := { s.g with rd := rd₁ } } :=
  .prim ⟨.scratch hsc.scratch, by funext q; simp, rfl, hinv, rfl, rfl, rfl, rfl, rfl⟩
    (fun _ _ _ _ _ => rfl) (fun _ => Nat.zero_le _) (by funext q; simp)
    (fun x hx => by rcases hx with h | h; exact absurd rfl h; exact absurd h (Nat.lt_irrefl 0))
    rfl rfl hidle

/-- **A fresh object as the call's own steps**: from a state of the
global invariant with well-formed tokens, scratch storage written
(`ScratchOnly`), a fresh block (`FreshBlock`) allocated as the call's
new token, its bytes written (`WritesOnly`) and the block adopted as the
object `o`, encoded where it stands, its padding zero, at a count of 1,
holding references the call holds (they move into its slots). The end
state is the contract's: the view `V.addObj r o`, the bytes `rd'`, the
call holding the reference to `r` instead of `o`'s, every token as
before (the new one spent). The grant is packable (`Packable r`, as
any is in a profile no wider than `2 ^ 48`, `RuntimeEnv.packable_of_le`)
and within `mallocMax`, as `AllocStep.alloc` asks and `FreshBlock` does
not say: premises about this grant alone, not the environment's every
grant. -/
theorem OwnStep.freshRun {Q : Nat → Prop} {hf : Nat → Nat}
    {env : (Nat → Nat) → (Nat → Nat) → RunState → RunState → Prop} {E : RuntimeEnv A}
    (s : RunState) {o : Obj} {r : Nat} {rd₁ rd' : ByteReader}
    (hE : Packable r) (hmx : o.extent ≤ mallocMax) (hinv : s.g.Inv) (hidle : s.g.CallIdle) (ht : s.g.TokensOK)
    (hext : ∀ c oc, s.g.V.heap c = some oc → 8 ≤ oc.extent)
    (hfb : s.g.V.FreshBlock E o.extent r) (hsc : ScratchOnly E s.g.V s.g.rd rd₁)
    (hw : WritesOnly rd₁ rd' r o.extent) (hobj : ObjAt A rd' r o) (hz : ZeroPadded rd' r o)
    (hrc : o.1.rc = 1) (hah : AllocHeader o)
    (hrefs : ∀ q, o.2.refs.count q ≤ s.mine q) (hrh : ∀ q, o.2.refs.count q ≤ s.g.held q) :
    ∃ mt : Nat × Nat → Prop, (∀ b, mt b ↔ s.mineTok b ∧ b ∈ s.g.raw ++ s.g.resv) ∧
      GRun (OwnStepM A Ψ Q (fun _ => True) hf) env (fun q => o.2.refs.count q) (single r) s
        ⟨⟨s.g.V.addObj r o, rd', fun q => s.g.held q + single r q - o.2.refs.count q, s.g.L, s.g.D,
          s.g.dels, s.g.raw, s.g.resv, s.g.marks, s.g.pend⟩, fun q => s.mine q + single r q - o.2.refs.count q, mt,
          s.hfTok, s.callWin⟩ := by
  have hr0 : s.g.V.heap r = none := hfb.heap_none hext
  obtain ⟨hn, hF, hok, hap⟩ := hfb
  have hnot : (r, o.extent) ∉ s.g.raw ++ s.g.resv := fun hm => by
    rcases hap.2.1 _ (ht.2.1 _ hm) with e | e <;> simp at e <;> omega
  have hne : ∀ b, b ∈ s.g.raw ++ s.g.resv → b ≠ (r, o.extent) := fun b hb e => hnot (e ▸ hb)
  have hcnt : ∀ b, b ≠ (r, o.extent) → ∀ l : List (Nat × Nat), ((r, o.extent) :: l).count b = l.count b :=
    fun b hb l => by simp [Ne.symm hb]
  -- the states
  let s₁ : RunState := { s with g := { s.g with rd := rd₁ } }
  let V₂ : AllocView := { s.g.V with pending := (r, o.extent) :: s.g.V.pending }
  let s₂ : RunState := ⟨{ s.g with V := V₂, rd := rd₁, raw := (r, o.extent) :: s.g.raw }, s.mine,
    fun b => (s₁.mineTok b ∨ b ∉ s₁.g.raw ++ s₁.g.resv) ∧ b ∈ (r, o.extent) :: s.g.raw ++ s.g.resv,
    s.hfTok, s.callWin⟩
  let s₃ : RunState := ⟨{ s₂.g with rd := rd' }, s.mine,
    fun b => (s₂.mineTok b ∨ b ∉ s₂.g.raw ++ s₂.g.resv) ∧ b ∈ s₂.g.raw ++ s₂.g.resv, s.hfTok, s.callWin⟩
  let mt := fun b => (s₃.mineTok b ∨ b ∉ s₃.g.raw ++ s₃.g.resv) ∧ b ∈ s.g.raw ++ s.g.resv
  have hm₂ : s₂.mineTok (r, o.extent) := ⟨.inr hnot, List.mem_cons_self⟩
  have hm₃ : s₃.mineTok (r, o.extent) := ⟨.inl hm₂, List.mem_cons_self⟩
  refine ⟨mt, fun b => ?_, ?_⟩
  · constructor
    · rintro ⟨h₃ | h₃, hb⟩
      · obtain ⟨h₂ | h₂, -⟩ := h₃
        · obtain ⟨h₁ | h₁, -⟩ := h₂
          · exact ⟨h₁, hb⟩
          · exact absurd hb h₁
        · exact absurd (List.mem_cons_of_mem _ hb) h₂
      · exact absurd (List.mem_cons_of_mem _ hb) h₃
    · rintro ⟨h₁, hb⟩
      exact ⟨.inl ⟨.inl ⟨.inl h₁, List.mem_cons_of_mem _ hb⟩, List.mem_cons_of_mem _ hb⟩, hb⟩
  have st₁ : OwnStepM A Ψ Q (fun _ => True) hf (fun _ => 0) (fun _ => 0) s s₁ := OwnStep.scratch s hinv hidle hsc
  have st₂ : OwnStepM A Ψ Q (fun _ => True) hf (fun _ => 0) (fun _ => 0) s₁ s₂ :=
    .alloc (.alloc hn hok hap rfl (fun _ _ => rfl) rfl rfl rfl rfl rfl rfl
        hE hmx)
      (fun _ => Nat.zero_le _) (funext fun _ => rfl)
      (fun b hb _ => ⟨hcnt b (hne b hb) _, hcnt b (hne b hb) _, fun _ _ _ => rfl⟩) rfl rfl
      (fun x _ h h' => by simp only [s₁, s₂, V₂] at h h'; rw [h] at h'; cases h')
      (fun _ _ _ _ _ => rfl) rfl hidle rfl
  have st₃ : OwnStepM A Ψ Q (fun _ => True) hf (fun _ => 0) (fun _ => 0) s₂ s₃ :=
    .alloc (.init (p := r) (n := o.extent) (q := r) (m := o.extent) List.mem_cons_self
        List.mem_cons_self (Nat.le_refl _) (Nat.le_refl _) rfl hw rfl rfl rfl rfl rfl rfl)
      (fun _ => Nat.zero_le _) (funext fun _ => rfl)
      (fun b hb hnm => by
        have hb' : b ≠ (r, o.extent) := fun e => hnm (e ▸ hm₂)
        have hbs : b ∈ s.g.raw ++ s.g.resv := by
          simp only [s₂, List.cons_append, List.mem_cons] at hb
          exact hb.resolve_left hb'
        exact ⟨rfl, rfl, fun x h1 h2 => hw x (by rcases hap.2.1 b (ht.2.1 b hbs) with e | e <;> omega)⟩)
      rfl rfl
      (fun x _ h h' => by simp only [s₂, s₃, V₂] at h h'; rw [h] at h'; cases h')
      (fun _ _ _ _ _ => rfl) rfl hidle rfl
  have st₄ : OwnStepM A Ψ Q (fun _ => True) hf (fun q => o.2.refs.count q) (single r) s₃
      ⟨⟨s.g.V.addObj r o, rd', fun q => s.g.held q + single r q - o.2.refs.count q, s.g.L, s.g.D,
        s.g.dels, s.g.raw, s.g.resv, s.g.marks, s.g.pend⟩, fun q => s.mine q + single r q - o.2.refs.count q, mt,
        s.hfTok, s.callWin⟩ :=
    .alloc (.adopt List.mem_cons_self List.mem_cons_self hr0 hobj.2.1 hrc
        hrh (AllocView.publish_allocated _ _ _).symm rfl rfl
        rfl rfl rfl (List.erase_cons_head _ _).symm rfl hah)
      hrefs rfl
      (fun b hb hnm => by
        have hb' : b ≠ (r, o.extent) := fun e => hnm (e ▸ hm₃)
        refine ⟨(hcnt b hb' _).symm, ?_, fun _ _ _ => rfl⟩
        simp only [s₃, s₂, V₂, AllocView.addObj]
        exact (hcnt b hb' _).symm)
      rfl rfl
      (fun x o' h h' => by
        simp only [s₃, s₂, V₂, AllocView.addObj, LeanHeap.set] at h h'
        split at h'
        · rename_i e; subst e; cases h'; exact ⟨hobj, hz⟩
        · rw [h] at h'; cases h')
      (fun x o' _ h _ => by
        have hx : x ≠ r := fun e => by subst e; simp only [s₃, s₂, V₂] at h; rw [hr0] at h; cases h
        simp [s₃, s₂, V₂, AllocView.addObj, LeanHeap.set, hx]) rfl hidle rfl
  exact (GRun.own st₁ (.own st₂ (.own st₃ (.own st₄ (.done _))))).cast (fun q => by simp)
    (fun q => by simp)

/-! ## Increments, one `lean_inc` at a time -/

theorem incIter_succ' (rc : Int) (m : Nat) : incIter rc (m + 1) = incIter (incRefN rc 1) m := by
  induction m with
  | zero => rfl
  | succ m ih => show incRefN (incIter rc (m + 1)) 1 = incRefN (incIter (incRefN rc 1) m) 1; rw [ih]

/-- A count no greater than 0 stays so across an increment. -/
theorem incRefN_one_nonpos {rc : Int} (hr : RcRange rc) (h : rc ≤ 0) : incRefN rc 1 ≤ 0 := by
  unfold incRefN
  split
  · next hn => simp [Layout.rcIncMax] at hn
  · split
    · omega
    · split
      · next hu =>
        simp only [isUnstuckMt, Bool.and_eq_true, decide_eq_true_eq] at hu
        simp only [RcRange, Layout.intMin, Layout.intMax] at hr
        simp only [Layout.rcSticky, Layout.intMin] at hu
        simp only [wrap32]; omega
      · exact h

theorem Obj.extent_withRc (o : Obj) (rc : Int) : Obj.extent ({ o.1 with rc }, o.2) = o.extent := by
  obtain ⟨h, b⟩ := o; cases b <;> rfl

theorem iteT {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : c) : (if c then a else b) = a := by
  simp [h]

theorem iteF {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) : (if c then a else b) = b := by
  simp [h]

/-- A count update keeps a count word apart. -/
theorem AllocView.CountApart.setRc {V : AllocView} {c a : Nat} {rc : Int} (h : V.CountApart c) :
    ({ V with heap := V.heap.setRc a rc } : AllocView).CountApart c := by
  refine ⟨fun d od hd hne => ?_, h.2.1, h.2.2⟩
  simp only [LeanHeap.setRc] at hd
  split at hd
  · rename_i e; subst e
    cases hV : V.heap d with
    | none => rw [hV] at hd; cases hd
    | some o => rw [hV] at hd; cases hd; rw [Obj.extent_withRc]; exact h.1 d o hV hne
  · exact h.1 d od hd hne

/-- What the call reaches it still reaches after a step that keeps every
object's references and persistence, adds no `stale` entry, and takes
none of the call's references. -/
theorem CallAccessible.keep {hf : Nat → Nat} {s s₁ : RunState}
    (hH : ∀ y o, s.g.V.heap y = some o → ∃ o', s₁.g.V.heap y = some o' ∧ o'.2.refs = o.2.refs ∧
      (o.1.rc = 0 → o'.1.rc = 0))
    (hL : ∀ y x, s₁.g.L.count (.stale y x) ≤ s.g.L.count (.stale y x))
    (hm : ∀ q, s.mine q ≤ s₁.mine q) (hD : s₁.g.D = s.g.D) {x : Nat} (h : CallAccessible hf s x) :
    CallAccessible hf s₁ x := by
  induction h with
  | root hr =>
    rcases hr with hr | ⟨⟨o, ho, h0⟩, hrD⟩
    · exact .root (.inl (by have := hm ‹_›; omega))
    · obtain ⟨o', ho', -, h0'⟩ := hH _ _ ho
      exact .root (.inr ⟨⟨o', ho', h0' h0⟩, by rw [hD]; exact hrD⟩)
  | edge _ ho hlt hP ih =>
    obtain ⟨o', ho', he, -⟩ := hH _ _ ho
    exact .edge ih ho' (by rw [he]; exact Nat.lt_of_le_of_lt (hL _ _) hlt) hP

/-! ## Runs whose own steps are an idle call's

A run of own steps each taken from and to a state at which the call's
own marking is idle (`fun c p s s' => own c p s s' ∧ s.g.CallIdle ∧
s'.g.CallIdle`): no step of it is one of the call's `lean_mark_mt`
(`OwnStepM.walk` from an idle state is a start, after which the call is
not idle). The phases' runs and a code's operations lifted from
`CallStep` are such runs (their `…Idle` forms), so their composite is
(`ApplyAux.nestRunIdle`): the call's own marking reserves and marks
nothing along it (`GRun.callMutIdle`; for the reservations, `TRun.idle_posts` with
`GState.CallIdle.not_callReserved` and `Discipline.reserved`). -/

/-- Forgetting that the call is idle. -/
theorem GRun.ofIdle {own env : (Nat → Nat) → (Nat → Nat) → RunState → RunState → Prop}
    {c p : Nat → Nat} {s s' : RunState}
    (h : GRun (fun c p s s' => own c p s s' ∧ s.g.CallIdle ∧ s'.g.CallIdle) env c p s s') :
    GRun own env c p s s' :=
  h.mono (fun _ _ _ _ h => h.1) (fun _ _ _ _ h => h)

/-- One own step of an idle call to an idle state, then nothing. -/
theorem GRun.oneIdle {own env : (Nat → Nat) → (Nat → Nat) → RunState → RunState → Prop}
    {c p : Nat → Nat} {s s' : RunState} (h : own c p s s') (hi : s.g.CallIdle)
    (hi' : s'.g.CallIdle) :
    GRun (fun c p s s' => own c p s s' ∧ s.g.CallIdle ∧ s'.g.CallIdle) env c p s s' :=
  (GRun.own ⟨h, hi, hi'⟩ (.done _)).cast (fun _ => by simp) (fun _ => by simp)

/-- The skips `lean_inc` of each of `ws` in turn records from the heap
`H`, in order: the `i`-th, `lean_inc_ref` of 1 on the count it finds
(the earlier ones' increments applied, `LeanHeap.setRc`), records
`incSkipped rc 1` entries `skippedInc` (`Prim.incRefN`); one on an
address with no object records none. The list `OwnStep.incEachRun`'s
run leaves, exactly; up to order these are `IncEachSkips`. -/
def incEachList (H : LeanHeap) : List Nat → List InFlight
  | [] => []
  | w :: ws => match H w with
    | some o => List.replicate (incSkipped o.1.rc 1) (.skippedInc w) ++
        incEachList (H.setRc w (incRefN o.1.rc 1)) ws
    | none => incEachList H ws

/-- **`lean_inc` of each of `ws` as the call's own steps**, one
`lean_inc_ref` (`Prim.incRefN` of 1) per element in turn, as the
runtime increments a closure's fixed arguments: from a state of the
global invariant, each element off the deletion list, its count word
readable (`CountWordAt`) and apart from everything else
(`AllocView.CountApart`), reached by the call (`CallAccessible`), and not
a single-threaded object of `Q`. The run ends at `IncEach`'s view and
bytes (`incIter`, the counts after one increment per occurrence), the
call holding one more reference per occurrence, the ledger gaining the
increments' skips in order (`incEachList`). Its own steps are an idle call's, to idle states. -/
theorem OwnStep.incEachRunIdle {Q : Nat → Prop} {hf : Nat → Nat}
    {env : (Nat → Nat) → (Nat → Nat) → RunState → RunState → Prop} :
    ∀ (ws : List Nat) (s : RunState) {V' : AllocView} {rd' : ByteReader},
      IncEach ws s.g.V s.g.rd V' rd' → s.g.Inv → s.g.CallIdle →
      (∀ w ∈ ws, w ∉ s.g.D ∧ CountWordAt A s.g.V s.g.rd w ∧ s.g.V.CountApart w ∧
        CallAccessible hf s w ∧ (Q w → ∀ o, s.g.V.heap w = some o → o.1.rc ≤ 0)) →
      ∃ K, K = incEachList s.g.V.heap ws ∧ UntrackedSkips V'.heap K ∧
        GlobalInv V' (fun q => s.g.held q + ws.count q) (s.g.L ++ K) s.g.D ∧
        GRun (fun c p u u' => OwnStepM A Ψ Q (fun _ => True) hf c p u u' ∧ u.g.CallIdle ∧ u'.g.CallIdle)
          env (fun _ => 0) (fun q => ws.count q) s
        ⟨⟨V', rd', fun q => s.g.held q + ws.count q, s.g.L ++ K, s.g.D, s.g.dels, s.g.raw, s.g.resv, s.g.marks, s.g.pend⟩,
          fun q => s.mine q + ws.count q, s.mineTok, s.hfTok, s.callWin⟩
  | [], s, V', rd', h, hinv, _, _ => by
    obtain ⟨hV, hb, -⟩ := h
    have hV' : V' = s.g.V := by
      rw [hV]
      have : (fun c => (s.g.V.heap c).map fun o =>
          (({ o.1 with rc := incIter o.1.rc (([] : List Nat).count c) } : ObjHdr), o.2)) = s.g.V.heap :=
        funext fun c => by cases s.g.V.heap c <;> rfl
      rw [this]
    have hrd : rd' = s.g.rd := funext fun x => hb x fun c o _ hne => absurd rfl hne
    subst hV' hrd
    refine ⟨[], rfl, fun x hx => by simp at hx, by simpa [GState.Inv] using hinv, ?_⟩
    simp only [List.append_nil]
    exact (GRun.done s).cast (fun _ => rfl) (fun _ => by simp)
  | w :: ws, s, V', rd', h, hinv, hidle, hws => by
    obtain ⟨hwD, hcw, hca, hacc, hQ⟩ := hws w List.mem_cons_self
    obtain ⟨o, ho, hok, hrr, hbytes, hhdr, -⟩ := hcw
    let rc₁ := incRefN o.1.rc 1
    let V₁ : AllocView := { s.g.V with heap := s.g.V.heap.setRc w rc₁ }
    let rd₁ := writeBytes s.g.rd w (rcBytes rc₁)
    have hwo : WritesOnly s.g.rd rd₁ w 4 := by
      have := writeBytes_writesOnly s.g.rd w (rcBytes rc₁); rwa [rcBytes_length] at this
    have hinc : IncRefN w 1 s.g.V s.g.rd (.ok (V₁, rd₁)) :=
      ⟨o, ho, rfl, hwo, writeBytes_bytesAt _ _ _⟩
    obtain ⟨o', ho', hG⟩ := hinv.incRefN hwD (fun o₁ h₁ => by rw [ho] at h₁; cases h₁; exact hrr) hinc
    rw [ho] at ho'; cases ho'
    have hV₁ : ∀ c, V₁.heap c = if c = w then some ({ o.1 with rc := rc₁ }, o.2) else s.g.V.heap c :=
      fun c => by
        by_cases e : c = w
        · subst e; simp [V₁, LeanHeap.setRc, ho]
        · simp [V₁, LeanHeap.setRc, e]
    let s₁ : RunState := ⟨⟨V₁, rd₁, fun q => s.g.held q + (if q = w then 1 else 0),
      s.g.L ++ List.replicate (incSkipped o.1.rc 1) (.skippedInc w), s.g.D, s.g.dels, s.g.raw,
      s.g.resv, s.g.marks, s.g.pend⟩, fun q => s.mine q + (if q = w then 1 else 0), s.mineTok, s.hfTok, s.callWin⟩
    have hinv₁ : s₁.g.Inv := by simpa [GState.Inv] using hG
    have hst₁ : OwnStepM A Ψ Q (fun _ => True) hf (fun _ => 0) (fun q => if q = w then 1 else 0) s s₁ :=
      OwnPrimStep.ownStep ⟨⟨.incRefN hwD ho hrr ⟨o, ho, hok, hrr, hbytes, hhdr, fun _ => hca⟩
          (fun _ _ _ => hca) (by decide) hinc, rfl, rfl, hinv₁, rfl, rfl, rfl, rfl, rfl⟩,
        fun x ox hq hx hpos => by
          by_cases e : x = w
          · subst e; rw [ho] at hx; cases hx; exact absurd (hQ hq o ho) (by omega)
          · show V₁.heap x = _; rw [hV₁]; simp [e],
        fun _ => Nat.zero_le _, rfl,
        fun _ x hx => by
          by_cases e : x = w
          · subst e; exact hacc
          · simp [e] at hx,
        rfl, rfl, hidle⟩
    -- the word of `w` is apart from every other object with a count word
    have hfar : ∀ c oc, s.g.V.heap c = some oc → c ≠ w → 4 ≤ oc.extent → ∀ x, w ≤ x → x < w + 4 →
        x < c ∨ c + 4 ≤ x := fun c oc hc hne h4 x h1 h2 => by
      rcases hca.1 c oc hc hne with e | e <;> omega
    have hrd₁ : ∀ x, rd₁ x = if w ≤ x ∧ x < w + 4 then (rcBytes rc₁)[x - w]? else s.g.rd x := fun x => by
      simp only [rd₁, writeBytes, rcBytes_length]
    have hext : ∀ c ∈ w :: ws, ∀ oc, s.g.V.heap c = some oc → 4 ≤ oc.extent := fun c hc oc h => by
      obtain ⟨-, ⟨oc', hoc', -, -, -, hh, -⟩, -⟩ := hws c hc
      rw [h] at hoc'; cases hoc'; simp [Layout.hdrSize] at hh; omega
    obtain ⟨hVe, hout, hin⟩ := h
    have hdisj : ∀ x, w ≤ x → x < w + 4 → ∀ c oc, s.g.V.heap c = some oc → c ≠ w →
        incIter oc.1.rc ((w :: ws).count c) ≠ oc.1.rc → x < c ∨ c + 4 ≤ x :=
      fun x h1 h2 c oc hc e hne => by
        have hmem : c ∈ w :: ws := by
          refine Classical.byContradiction fun hm => ?_
          rw [List.count_eq_zero.mpr hm] at hne; exact hne rfl
        exact hfar c oc hc e (hext c hmem oc hc) x h1 h2
    have hIE : IncEach ws V₁ rd₁ V' rd' := by
      refine ⟨?_, fun x hx => ?_, fun c oc hc hne => ?_⟩
      · rw [hVe]
        simp only [V₁]
        congr 1
        funext c
        by_cases e : c = w
        · subst e; simp [LeanHeap.setRc, ho, incIter_succ', rc₁]
        · simp [LeanHeap.setRc, e, Ne.symm e]
      · by_cases hxw : w ≤ x ∧ x < w + 4
        · have hw₁ : incIter rc₁ (ws.count w) = rc₁ := by
            refine Classical.byContradiction fun hne => ?_
            rcases hx w ({ o.1 with rc := rc₁ }, o.2) (by rw [hV₁]; simp) hne with e | e <;> omega
          have hfin : incIter o.1.rc ((w :: ws).count w) = rc₁ := by
            rw [List.count_cons_self, incIter_succ']; exact hw₁
          rw [hrd₁, iteT hxw]
          by_cases hch : rc₁ = o.1.rc
          · have : rd' x = s.g.rd x := hout x fun c oc hc hne => by
              by_cases e : c = w
              · subst e; rw [ho] at hc; cases hc; exact absurd (hfin.trans hch) hne
              · exact hdisj x hxw.1 hxw.2 c oc hc e hne
            rw [this]
            have hb := hbytes (x - w) (by rw [rcBytes_length]; omega)
            rw [show w + (x - w) = x by omega] at hb
            rw [hb, hch, List.getElem?_eq_getElem]
          · have hb := hin w o ho (by rw [hfin]; exact hch)
            rw [hfin] at hb
            have := hb (x - w) (by rw [rcBytes_length]; omega)
            rw [show w + (x - w) = x by omega] at this
            rw [this, List.getElem?_eq_getElem]
        · rw [hrd₁, iteF hxw]
          exact hout x fun c oc hc hne => by
            by_cases e : c = w
            · subst e; omega
            · exact hx c oc (by rw [hV₁, iteF e]; exact hc)
                (by simpa [List.count_cons, Ne.symm e] using hne)
      · by_cases e : c = w
        · subst e
          rw [hV₁, iteT rfl] at hc; cases hc
          have hfin : incIter o.1.rc ((c :: ws).count c) = incIter rc₁ (ws.count c) := by
            rw [List.count_cons_self, incIter_succ']
          by_cases hch : incIter rc₁ (ws.count c) = o.1.rc
          · rw [hch]
            intro i hi
            rw [hout (c + i) fun c' oc hc' hne' => by
              by_cases e' : c' = c
              · subst e'; rw [ho] at hc'; cases hc'; exact absurd (hfin.trans hch) hne'
              · exact hdisj (c + i) (by omega) (by rw [rcBytes_length] at hi; omega) c' oc hc' e' hne']
            exact hbytes i hi
          · have := hin c o ho (by rw [hfin]; exact hch); rwa [hfin] at this
        · rw [hV₁, iteF e] at hc
          have := hin c oc hc (by simpa [List.count_cons, Ne.symm e] using hne)
          simpa [List.count_cons, Ne.symm e] using this
    have hws₁ : ∀ w' ∈ ws, w' ∉ s₁.g.D ∧ CountWordAt A s₁.g.V s₁.g.rd w' ∧ s₁.g.V.CountApart w' ∧
        CallAccessible hf s₁ w' ∧ (Q w' → ∀ o, s₁.g.V.heap w' = some o → o.1.rc ≤ 0) := by
      intro w' hm
      obtain ⟨hD', ⟨o₂, ho₂, hok₂, hrr₂, hb₂, hh₂, hcap₂⟩, hca₂, hacc₂, hQ₂⟩ :=
        hws w' (List.mem_cons_of_mem _ hm)
      refine ⟨hD', ?_, hca₂.setRc, hacc₂.keep (s₁ := s₁) (fun y oy hy => ?_) (fun y x => ?_)
        (fun q => Nat.le_add_right (s.mine q) _) rfl, fun hq o₃ ho₃ => ?_⟩
      · by_cases e : w' = w
        · subst e; rw [ho] at ho₂; cases ho₂
          refine ⟨({ o.1 with rc := rc₁ }, o.2), ?_, hok, incRefN_one_range hrr,
            writeBytes_bytesAt s.g.rd w' (rcBytes rc₁), by rw [Obj.extent_withRc]; exact hhdr,
            fun _ => hca.setRc⟩
          show V₁.heap w' = _
          rw [hV₁, iteT rfl]
        · refine ⟨o₂, by show V₁.heap w' = _; rw [hV₁, iteF e]; exact ho₂, hok₂, hrr₂,
            fun i hi => ?_, hh₂, fun h => (hcap₂ h).setRc⟩
          rw [rcBytes_length] at hi
          show rd₁ (w' + i) = _
          rw [hrd₁, iteF (by
            have := hca.1 w' o₂ ho₂ e
            simp only [Layout.hdrSize] at hh₂; omega)]
          exact hb₂ i (by rw [rcBytes_length]; exact hi)
      · by_cases e : y = w
        · subst e; rw [ho] at hy; cases hy
          refine ⟨({ o.1 with rc := rc₁ }, o.2), ?_, rfl, fun h0 => ?_⟩
          · show V₁.heap y = _; rw [hV₁, iteT rfl]
          · show incRefN o.1.rc 1 = 0; rw [h0, incRefN_zero]
        · exact ⟨oy, by show V₁.heap y = _; rw [hV₁, iteF e]; exact hy, rfl, id⟩
      · simp [s₁, List.count_append, List.count_replicate]
      · by_cases e : w' = w
        · subst e
          have : V₁.heap w' = _ := hV₁ w'
          rw [iteT rfl] at this
          rw [show s₁.g.V.heap w' = V₁.heap w' from rfl, this] at ho₃; cases ho₃
          exact incRefN_one_nonpos hrr (hQ hq o ho)
        · exact hQ₂ hq o₃ (by
            have : V₁.heap w' = _ := hV₁ w'
            rw [iteF e] at this
            rw [← this]; exact ho₃)
    obtain ⟨K₂, hK₂e, hK₂, hG₂, hrun⟩ :=
      OwnStep.incEachRunIdle (Q := Q) (hf := hf) (env := env) ws s₁ hIE hinv₁ hidle hws₁
    -- the first increment's skips, on untracked counts, stay so
    obtain ⟨o₀, ho₀, -, hK₁, -⟩ := GlobalInv.incRefN_skips (K := []) (by simpa [GState.Inv] using hinv)
      (fun x hx => by simp at hx) hwD (fun o₁ h₁ => by rw [ho] at h₁; cases h₁; exact hrr) hinc
    rw [ho] at ho₀; cases ho₀
    simp only [List.nil_append] at hK₁
    have hK₁' : UntrackedSkips V'.heap (List.replicate (incSkipped o.1.rc 1) (.skippedInc w)) :=
      hK₁.mono fun c oc hc hu hraw => by
        have hV'c : V'.heap c = (V₁.heap c).map fun o' =>
            (({ o'.1 with rc := incIter o'.1.rc (ws.count c) } : ObjHdr), o'.2) := by
          rw [hIE.1]
        rw [hV'c, hc]
        by_cases hm : c ∈ ws
        · have hrc : RcRange oc.1.rc := by
            obtain ⟨-, ⟨oc', hoc', -, hr', -⟩, -⟩ := hws₁ c hm
            rw [show s₁.g.V.heap c = V₁.heap c from rfl, hc] at hoc'; cases hoc'; exact hr'
          obtain ⟨h1, h2⟩ := incIter_raw_untracked hrc hu hraw (ws.count c)
          exact ⟨_, rfl, h2, h1⟩
        · refine ⟨_, rfl, ?_, ?_⟩ <;> rw [List.count_eq_zero.mpr hm]
          · exact hu
          · exact hraw
    refine ⟨List.replicate (incSkipped o.1.rc 1) (.skippedInc w) ++ K₂,
      by rw [hK₂e]; simp only [incEachList, ho]; rfl, hK₁'.append hK₂, ?_, ?_⟩
    · have hc : ∀ q, s₁.g.held q + ws.count q = s.g.held q + (w :: ws).count q := fun q => by
        by_cases e : q = w
        · subst e; simp [s₁]; omega
        · simp [s₁, e, Ne.symm e]
      have := hG₂; simp only [hc, s₁, List.append_assoc] at this; exact this
    have e : (⟨⟨V', rd', fun q => s₁.g.held q + ws.count q, s₁.g.L ++ K₂, s₁.g.D, s₁.g.dels, s₁.g.raw,
        s₁.g.resv, s₁.g.marks, s₁.g.pend⟩, fun q => s₁.mine q + ws.count q, s₁.mineTok, s₁.hfTok, s₁.callWin⟩ : RunState) =
        ⟨⟨V', rd', fun q => s.g.held q + (w :: ws).count q,
          s.g.L ++ (List.replicate (incSkipped o.1.rc 1) (.skippedInc w) ++ K₂), s.g.D, s.g.dels,
          s.g.raw, s.g.resv, s.g.marks, s.g.pend⟩, fun q => s.mine q + (w :: ws).count q, s.mineTok, s.hfTok, s.callWin⟩ := by
      have hc : ∀ q, (if q = w then 1 else 0) + ws.count q = (w :: ws).count q := fun q => by
        by_cases e : q = w
        · subst e; simp; omega
        · simp [e, Ne.symm e]
      simp only [s₁, RunState.mk.injEq, GState.mk.injEq, true_and, and_true, List.append_assoc]
      exact ⟨funext fun q => by rw [← hc q]; omega, funext fun q => by rw [← hc q]; omega⟩
    rw [← e]
    exact (GRun.own ⟨hst₁, hidle, hidle⟩ hrun).cast (fun _ => rfl) (fun q => by
      by_cases e : q = w
      · subst e; simp; omega
      · simp [e, Ne.symm e])

/-- `OwnStep.incEachRunIdle` without the idle states. -/
theorem OwnStep.incEachRun {Q : Nat → Prop} {hf : Nat → Nat}
    {env : (Nat → Nat) → (Nat → Nat) → RunState → RunState → Prop} :
    ∀ (ws : List Nat) (s : RunState) {V' : AllocView} {rd' : ByteReader},
      IncEach ws s.g.V s.g.rd V' rd' → s.g.Inv → s.g.CallIdle →
      (∀ w ∈ ws, w ∉ s.g.D ∧ CountWordAt A s.g.V s.g.rd w ∧ s.g.V.CountApart w ∧
        CallAccessible hf s w ∧ (Q w → ∀ o, s.g.V.heap w = some o → o.1.rc ≤ 0)) →
      ∃ K, K = incEachList s.g.V.heap ws ∧ UntrackedSkips V'.heap K ∧
        GlobalInv V' (fun q => s.g.held q + ws.count q) (s.g.L ++ K) s.g.D ∧
        GRun (OwnStepM A Ψ Q (fun _ => True) hf) env (fun _ => 0) (fun q => ws.count q) s
        ⟨⟨V', rd', fun q => s.g.held q + ws.count q, s.g.L ++ K, s.g.D, s.g.dels, s.g.raw, s.g.resv, s.g.marks, s.g.pend⟩,
          fun q => s.mine q + ws.count q, s.mineTok, s.hfTok, s.callWin⟩ :=
  fun ws s _ _ h hinv hidle hws =>
    let ⟨K, hK, hU, hG, hr⟩ := OwnStep.incEachRunIdle (Ψ := Ψ) (Q := Q) (hf := hf) (env := env) ws s h hinv hidle hws
    ⟨K, hK, hU, hG, hr.ofIdle⟩

/-! ## Fresh results -/

/-- An object of no constructor kind has no padding to zero. -/
theorem ZeroPadded.of_not_ctor {rd : ByteReader} {p : Nat} {o : Obj}
    (h : ∀ objs sc, o.2 ≠ .ctor objs sc) : ZeroPadded rd p o :=
  fun objs sc he => absurd he (h objs sc)

/-- **`NewObj` as the call's own steps** (`OwnStep.freshRun`): the
contract's fresh object, at a count of 1 with the header the allocator
leaves (`AllocHeader`), its padding zero, holding references the call
holds. -/
theorem NewObj.ownRun {Q : Nat → Prop} {hf : Nat → Nat}
    {env : (Nat → Nat) → (Nat → Nat) → RunState → RunState → Prop} {E : RuntimeEnv A}
    (s : RunState) {o : Obj} {r : Nat} {V' : AllocView} {rd' : ByteReader}
    (h : NewObj E o s.g.V s.g.rd r V' rd')
    (hE : Packable r) (hmx : o.extent ≤ mallocMax) (hinv : s.g.Inv) (hidle : s.g.CallIdle) (ht : s.g.TokensOK)
    (hext : ∀ c oc, s.g.V.heap c = some oc → 8 ≤ oc.extent)
    (hz : ZeroPadded rd' r o) (hrc : o.1.rc = 1) (hah : AllocHeader o)
    (hrefs : ∀ q, o.2.refs.count q ≤ s.mine q) (hrh : ∀ q, o.2.refs.count q ≤ s.g.held q) :
    ∃ mt : Nat × Nat → Prop, (∀ b, mt b ↔ s.mineTok b ∧ b ∈ s.g.raw ++ s.g.resv) ∧
      GRun (OwnStepM A Ψ Q (fun _ => True) hf) env (fun q => o.2.refs.count q) (single r) s
        ⟨⟨V', rd', fun q => s.g.held q + single r q - o.2.refs.count q, s.g.L, s.g.D,
          s.g.dels, s.g.raw, s.g.resv, s.g.marks, s.g.pend⟩, fun q => s.mine q + single r q - o.2.refs.count q, mt,
          s.hfTok, s.callWin⟩ := by
  obtain ⟨hfb, rd₁, hsc, hw, hobj, rfl⟩ := h
  exact OwnStep.freshRun s hE hmx hinv hidle ht hext hfb hsc hw hobj hz hrc hah hrefs hrh

/-- `NewObj.ownRun` for an object with no references: the call gains
the reference to it. -/
theorem NewObj.ownRun_nil {Q : Nat → Prop} {hf : Nat → Nat}
    {env : (Nat → Nat) → (Nat → Nat) → RunState → RunState → Prop} {E : RuntimeEnv A}
    (s : RunState) {o : Obj} {r : Nat} {V' : AllocView} {rd' : ByteReader}
    (h : NewObj E o s.g.V s.g.rd r V' rd')
    (hE : Packable r) (hmx : o.extent ≤ mallocMax) (hinv : s.g.Inv) (hidle : s.g.CallIdle) (ht : s.g.TokensOK)
    (hext : ∀ c oc, s.g.V.heap c = some oc → 8 ≤ oc.extent)
    (hz : ZeroPadded rd' r o) (hrc : o.1.rc = 1) (hah : AllocHeader o) (hnil : o.2.refs = []) :
    ∃ mt : Nat × Nat → Prop, (∀ b, mt b ↔ s.mineTok b ∧ b ∈ s.g.raw ++ s.g.resv) ∧
      GRun (OwnStepM A Ψ Q (fun _ => True) hf) env (fun _ => 0) (single r) s
        ⟨⟨V', rd', fun q => s.g.held q + single r q, s.g.L, s.g.D,
          s.g.dels, s.g.raw, s.g.resv, s.g.marks, s.g.pend⟩, fun q => s.mine q + single r q, mt, s.hfTok, s.callWin⟩ := by
  obtain ⟨mt, hmt, hrun⟩ := h.ownRun (Q := Q) (hf := hf) (env := env) s hE hmx hinv hidle ht hext hz hrc hah
    (fun q => by rw [hnil]; exact Nat.zero_le _) (fun q => by rw [hnil]; exact Nat.zero_le _)
  exact ⟨mt, hmt, by simpa only [hnil, List.count_nil, Nat.sub_zero] using hrun⟩

/-- `lean_alloc_object`'s big number as the call's own steps, its grant's bounds
asked of the object it adds (named by the end view). -/
theorem NewBig.ownRun {Q : Nat → Prop} {hf : Nat → Nat}
    {env : (Nat → Nat) → (Nat → Nat) → RunState → RunState → Prop} {E : RuntimeEnv A}
    (s : RunState) {bytes : List UInt8} {r : Nat} {V' : AllocView} {rd' : ByteReader}
    (h : NewBig E bytes s.g.V s.g.rd r V' rd')
    (hE : ∀ o, V'.heap r = some o → Packable r ∧ o.extent ≤ mallocMax) (hinv : s.g.Inv)
    (hidle : s.g.CallIdle) (ht : s.g.TokensOK)
    (hext : ∀ c oc, s.g.V.heap c = some oc → 8 ≤ oc.extent) :
    ∃ mt : Nat × Nat → Prop, (∀ b, mt b ↔ s.mineTok b ∧ b ∈ s.g.raw ++ s.g.resv) ∧
      GRun (OwnStepM A Ψ Q (fun _ => True) hf) env (fun _ => 0) (single r) s
        ⟨⟨V', rd', fun q => s.g.held q + single r q, s.g.L, s.g.D,
          s.g.dels, s.g.raw, s.g.resv, s.g.marks, s.g.pend⟩, fun q => s.mine q + single r q, mt, s.hfTok, s.callWin⟩ := by
  obtain ⟨-, other, cap, -, hfb, rd₁, hsc, hw, hobj, rfl⟩ := h
  have hE' := hE (bigObj other cap bytes) (by simp [AllocView.addObj, LeanHeap.set])
  exact NewObj.ownRun_nil s ⟨hfb, rd₁, hsc, hw, hobj, rfl⟩ hE'.1 hE'.2 hinv hidle ht hext
    (ZeroPadded.of_not_ctor fun _ _ h => by simp [bigObj] at h) rfl rfl rfl

/-- A fresh string (`StringResult`) as the call's own steps. -/
theorem StringResult.ownRun {Q : Nat → Prop} {hf : Nat → Nat}
    {env : (Nat → Nat) → (Nat → Nat) → RunState → RunState → Prop} {E : RuntimeEnv A}
    (s : RunState) {str : String} {r : Nat} {V' : AllocView} {rd' : ByteReader}
    (h : StringResult E str s.g.V s.g.rd (.ok (r, V', rd')))
    (hE : ∀ o, V'.heap r = some o → Packable r ∧ o.extent ≤ mallocMax) (hinv : s.g.Inv)
    (hidle : s.g.CallIdle) (ht : s.g.TokensOK)
    (hext : ∀ c oc, s.g.V.heap c = some oc → 8 ≤ oc.extent) :
    ∃ mt : Nat × Nat → Prop, (∀ b, mt b ↔ s.mineTok b ∧ b ∈ s.g.raw ++ s.g.resv) ∧
      GRun (OwnStepM A Ψ Q (fun _ => True) hf) env (fun _ => 0) (single r) s
        ⟨⟨V', rd', fun q => s.g.held q + single r q, s.g.L, s.g.D,
          s.g.dels, s.g.raw, s.g.resv, s.g.marks, s.g.pend⟩, fun q => s.mine q + single r q, mt, s.hfTok, s.callWin⟩ := by
  obtain ⟨cap, -, hn⟩ := h
  have hE' := hE (strObj cap str) (by
    obtain ⟨-, -, -, -, -, hV'⟩ := hn; rw [hV']; simp [AllocView.addObj, LeanHeap.set])
  exact NewObj.ownRun_nil s hn hE'.1 hE'.2 hinv hidle ht hext
    (ZeroPadded.of_not_ctor fun _ _ h => by simp [strObj] at h) rfl ⟨rfl, .inl rfl⟩ rfl

/-- Scratch storage keeps a count word: it is apart from every object. -/
theorem CountWordAt.of_scratch {E : RuntimeEnv A} {V : AllocView} {rd rd₁ : ByteReader} {c : Nat}
    (h : CountWordAt A V rd c) (hsc : ScratchOnly E V rd rd₁) : CountWordAt A V rd₁ c := by
  obtain ⟨o, ho, hok, hr, hb, hh, hca⟩ := h
  refine ⟨o, ho, hok, hr, fun i hi => ?_, hh, hca⟩
  have hi4 : i < 4 := by rw [rcBytes_length] at hi; exact hi
  have : rd₁ (c + i) = rd (c + i) := Classical.byContradiction fun hne => by
    obtain ⟨hap, -⟩ := hsc.scratch _ hne
    simp only [Layout.hdrSize] at hh
    rcases hap.1 c o ho with e | e <;> omega
  rw [this]; exact hb i hi

/-- **`SharedBig` as the call's own steps**: scratch storage, then the
result's `lean_inc` (`OwnStep.incEachRun`), the result an argument the
call reaches. -/
theorem SharedBig.ownRun {Q : Nat → Prop} {hf : Nat → Nat}
    {env : (Nat → Nat) → (Nat → Nat) → RunState → RunState → Prop} {E : RuntimeEnv A}
    (s : RunState) {bytes : List UInt8} {share : List Nat} {r : Nat} {V' : AllocView}
    {rd' : ByteReader} (h : SharedBig E bytes share s.g.V s.g.rd r V' rd') (hinv : s.g.Inv)
    (hidle : s.g.CallIdle)
    (hr : r ∉ s.g.D ∧ CountWordAt A s.g.V s.g.rd r ∧ s.g.V.CountApart r ∧ CallAccessible hf s r ∧
      (Q r → ∀ o, s.g.V.heap r = some o → o.1.rc ≤ 0)) :
    ∃ L', GRun (OwnStepM A Ψ Q (fun _ => True) hf) env (fun _ => 0) (single r) s
      ⟨⟨V', rd', fun q => s.g.held q + single r q, L', s.g.D, s.g.dels, s.g.raw, s.g.resv, s.g.marks, s.g.pend⟩,
        fun q => s.mine q + single r q, s.mineTok, s.hfTok, s.callWin⟩ := by
  obtain ⟨-, -, rd₁, hsc, hinc⟩ := h
  obtain ⟨hrD, hcw, hca, hacc, hQ⟩ := hr
  have e : ∀ q, [r].count q = single r q := fun q => by
    by_cases e : q = r
    · subst e; simp
    · simp [single_ne e, Ne.symm e]
  obtain ⟨K, -, -, -, hrun⟩ := OwnStep.incEachRun (Q := Q) (hf := hf) (env := env) [r]
    { s with g := { s.g with rd := rd₁ } } hinc hinv hidle (fun w hw => by
      simp only [List.mem_singleton] at hw; subst hw
      exact ⟨hrD, hcw.of_scratch hsc, hca, hacc, hQ⟩)
  refine ⟨s.g.L ++ K, ?_⟩
  have hs : (⟨⟨V', rd', fun q => s.g.held q + [r].count q, s.g.L ++ K, s.g.D, s.g.dels, s.g.raw, s.g.resv, s.g.marks, s.g.pend⟩,
      fun q => s.mine q + [r].count q, s.mineTok, s.hfTok, s.callWin⟩ : RunState) =
      ⟨⟨V', rd', fun q => s.g.held q + single r q, s.g.L ++ K, s.g.D, s.g.dels, s.g.raw, s.g.resv, s.g.marks, s.g.pend⟩,
        fun q => s.mine q + single r q, s.mineTok, s.hfTok, s.callWin⟩ := by
    simp only [e]
  rw [← hs]
  exact (GRun.own (OwnStep.scratch s hinv hidle hsc) hrun).cast (fun _ => rfl) fun q => by rw [e]; simp

/-- **A number result (`BigResult`) as the call's own steps**: a small
one is scratch storage alone, a fresh big number `NewBig.ownRun`, an
argument holding the bytes `SharedBig.ownRun`; the call holds the
result's reference after it, but for a boxed scalar. The grant's bounds
(`OwnStep.freshRun`) are asked only of a fresh result, the increment's
domain only of a shared one. -/
theorem BigResult.ownRun {Q : Nat → Prop} {hf : Nat → Nat}
    {env : (Nat → Nat) → (Nat → Nat) → RunState → RunState → Prop} {E : RuntimeEnv A}
    {small : Prop} [Decidable small] {w : Nat} {bytes : List UInt8} {share : List Nat}
    (s : RunState) {r : Nat} {V' : AllocView} {rd' : ByteReader}
    (h : BigResult E small w bytes share s.g.V s.g.rd (.ok (r, V', rd')))
    (hE : NewBig E bytes s.g.V s.g.rd r V' rd' → ∀ o, V'.heap r = some o →
      Packable r ∧ o.extent ≤ mallocMax) (hinv : s.g.Inv) (hidle : s.g.CallIdle) (ht : s.g.TokensOK)
    (hext : ∀ c oc, s.g.V.heap c = some oc → 8 ≤ oc.extent)
    (hsh : SharedBig E bytes share s.g.V s.g.rd r V' rd' → r ∉ s.g.D ∧ CountWordAt A s.g.V s.g.rd r ∧ s.g.V.CountApart r ∧
      CallAccessible hf s r ∧ (Q r → ∀ o, s.g.V.heap r = some o → o.1.rc ≤ 0)) :
    ∃ (p : Nat → Nat) (L' : List InFlight) (mt : Nat × Nat → Prop),
      (small → r = w ∧ p = fun _ => 0) ∧ (¬ small → p = single r) ∧
      (∀ b, mt b → s.mineTok b) ∧ (∀ b, s.mineTok b → b ∈ s.g.raw ++ s.g.resv → mt b) ∧
      GRun (OwnStepM A Ψ Q (fun _ => True) hf) env (fun _ => 0) p s
        ⟨⟨V', rd', fun q => s.g.held q + p q, L', s.g.D, s.g.dels, s.g.raw, s.g.resv, s.g.marks, s.g.pend⟩,
          fun q => s.mine q + p q, mt, s.hfTok, s.callWin⟩ := by
  by_cases hs : small
  · simp only [BigResult, hs, ↓reduceIte] at h
    obtain ⟨rfl, rfl, hsc⟩ := h
    exact ⟨fun _ => 0, s.g.L, s.mineTok, fun _ => ⟨rfl, rfl⟩, fun h => absurd hs h, fun _ => id,
      fun _ h _ => h, (GRun.own (OwnStep.scratch s hinv hidle hsc) (.done _)).cast (fun _ => rfl)
        fun _ => rfl⟩
  · simp only [BigResult, hs, ↓reduceIte] at h
    rcases h with h | h
    · obtain ⟨mt, hmt, hrun⟩ := NewBig.ownRun (Q := Q) (hf := hf) (env := env) s h (hE h) hinv hidle ht hext
      exact ⟨single r, s.g.L, mt, fun h => absurd h hs, fun _ => rfl, fun b h => ((hmt b).1 h).1,
        fun b h hb => (hmt b).2 ⟨h, hb⟩, hrun⟩
    · obtain ⟨L', hrun⟩ := SharedBig.ownRun (Q := Q) (hf := hf) (env := env) s h hinv hidle
        (hsh h)
      exact ⟨single r, L', s.mineTok, fun h => absurd h hs, fun _ => rfl, fun _ => id,
        fun _ h _ => h, hrun⟩

/-! ## The release of a closure -/

/-- Skips of untracked counts are about no object a drop can exhaust. -/
theorem DropLedgerOK.append_untrackedSkips {L K : List InFlight} {H : LeanHeap} {a : Nat}
    (h : DropLedgerOK L H a) (hK : UntrackedSkips H K) : DropLedgerOK (L ++ K) H a := by
  intro x hx c hc
  rcases List.mem_append.mp hx with hx | hx
  · exact h x hx c hc
  · refine ⟨fun e => ?_, by rw [hK.src hx]; simp⟩
    obtain ⟨-, o, ho, hu, -⟩ := hK x hx
    rw [e] at ho
    cases hc with
    | mk R ho' hn' _ _ _ => rw [ho] at ho'; cases ho'; rw [hu] at hn'; cases hn'

/-- In the discipline, no ledger entry is from an object the call holds:
it is visible, and, held, not being deleted (`Discipline.staleSource`).
At a general run index `P`; `Discipline.noSrc_of_mine` is its instance at `P = ⊥`. -/
theorem DisciplineP.noSrc_of_mine {Pw : Nat → Prop} {Q : Nat → Prop} {hf : Nat → Nat} {s : RunState}
    (hd : DisciplineP Q Pw hf s) {p : Nat} (hp : 1 ≤ s.mine p) : ∀ x ∈ s.g.L, x.src ≠ some p := by
  have hpD : p ∉ s.g.D := fun hD => by
    have := (hd.inv.1.unref (.inl hD)).1
    have := hd.held_ge p
    omega
  intro x hx e
  cases x with
  | stale y z =>
    simp only [InFlight.src, Option.some.injEq] at e; subst e
    rcases hd.staleSource y z (List.count_pos_iff.mpr hx) with h | h
    · exact hpD h
    · exact h (.root (.inl (by omega)))
  | _ => simp [InFlight.src] at e

/-- In the discipline, no ledger entry is from an object the call holds:
it is visible, and, held, not being deleted (`Discipline.staleSource`). -/
theorem Discipline.noSrc_of_mine {Q : Nat → Prop} {hf : Nat → Nat} {s : RunState}
    (hd : Discipline Q hf s) {p : Nat} (hp : 1 ≤ s.mine p) : ∀ x ∈ s.g.L, x.src ≠ some p :=
  DisciplineP.noSrc_of_mine hd hp

/-- In the discipline, laid out, an object the call holds is encoded:
it is visible and not being deleted.
At a general run index `P`; `Discipline.objAt_of_mine` is its instance at `P = ⊥`. -/
theorem DisciplineP.objAt_of_mine {Pw : Nat → Prop} {Q : Nat → Prop} {hf : Nat → Nat} {s : RunState}
    (hd : DisciplineP Q Pw hf s) (hl : s.Laid A hf) {p : Nat} (hp : 1 ≤ s.mine p) {o : Obj}
    (ho : s.g.V.heap p = some o) : ObjAt A s.g.rd p o := by
  have hpD : p ∉ s.g.D := fun hD => by
    have := (hd.inv.1.unref (.inl hD)).1
    have := hd.held_ge p
    omega
  exact hl.1.objAt ho fun h => h.elim hpD fun hn => hn (.root (.inl (by omega)))

/-- In the discipline, laid out, an object the call holds is encoded:
it is visible and not being deleted. -/
theorem Discipline.objAt_of_mine {Q : Nat → Prop} {hf : Nat → Nat} {s : RunState}
    (hd : Discipline Q hf s) (hl : s.Laid A hf) {p : Nat} (hp : 1 ≤ s.mine p) {o : Obj}
    (ho : s.g.V.heap p = some o) : ObjAt A s.g.rd p o :=
  DisciplineP.objAt_of_mine hd hl hp ho

/-- A run of the call's own steps alone is a run among any other steps. -/
theorem GRun.ofOwn {own env : (Nat → Nat) → (Nat → Nat) → RunState → RunState → Prop}
    {c p : Nat → Nat} {s s' : RunState} (h : GRun own (fun _ _ _ _ => False) c p s s') :
    GRun own env c p s s' :=
  h.mono (fun _ _ _ _ h => h) (fun _ _ _ _ h => h.elim)

/-- **A run of own steps whose marking checks every object is one for
any check.** The runs of `OwnRuns`' phases have no marking walk, so they
are stated at the strongest check, `OwnStepM A Ψ Q (fun _ => True) hf`;
this gives each at any `Qm`: at `Q`, `OwnStep A Ψ Q hf`, for the
discipline's facts, and at a caller's `Q` above the phase's `Q₀`, a run
of `GRun.callMut`'s. -/
theorem GRun.anyM {Q Qm : Nat → Prop} {hf : Nat → Nat}
    {env : (Nat → Nat) → (Nat → Nat) → RunState → RunState → Prop}
    {c p : Nat → Nat} {s s' : RunState} (h : GRun (OwnStepM A Ψ Q (fun _ => True) hf) env c p s s') :
    GRun (OwnStepM A Ψ Q Qm hf) env c p s s' :=
  h.mono (fun _ _ _ _ h => h.monoM fun _ _ => trivial) (fun _ _ _ _ h => h)

/-! ## Runs whose own steps keep a floor on the call's references

A run of own steps each followed by a state at which the call holds at
least `B` (`fun c p s s' => own c p s s' ∧ ∀ q, B q ≤ s'.mine q`): what
a caller keeps of its references through a phase or a nested call. A
run of the call's own steps consuming `c` keeps `s.mine - c`
(`GRun.above`); a nested callee's keeps what its caller kept
(`GRun.nestAbove`, `OwnNest.lean`); along its trace, every own step's state is above
`B` (`TRun.above_posts`). -/

theorem GRun.above {own env : (Nat → Nat) → (Nat → Nat) → RunState → RunState → Prop}
    {B c p : Nat → Nat} {s s' : RunState}
    (hown : ∀ c p s s', own c p s s' → ∀ q, s'.mine q + c q = s.mine q + p q)
    (henv : ∀ c p s s', env c p s s' → s'.mine = s.mine) (h : GRun own env c p s s')
    (hB : ∀ q, B q ≤ s.mine q - c q) :
    GRun (fun c p s s' => own c p s s' ∧ ∀ q, B q ≤ s'.mine q) env c p s s' := by
  revert hB
  induction h with
  | done => exact fun _ => .done _
  | @own c₁ p₁ c' p' s s₁ s₂ hs _ ih =>
    intro hB
    have e := hown _ _ _ _ hs
    refine .own ⟨hs, fun q => ?_⟩ (ih fun q => ?_)
    · have := hB q; have := e q; simp only at *; omega
    · have := hB q; have := e q; simp only at *; omega
  | env hs _ ih => exact fun hB => .env hs (ih (by rw [henv _ _ _ _ hs]; exact hB))

/-- `GRun.above` for the call's own steps among other threads'. -/
theorem GRun.aboveM {Q₀ Qm Q : Nat → Prop} {hf B c p : Nat → Nat} {s s' : RunState}
    (h : GRun (OwnStepM A Ψ Q₀ Qm hf) (OtherStep A Ψ Q hf) c p s s')
    (hB : ∀ q, B q ≤ s.mine q - c q) :
    GRun (fun c p s s' => OwnStepM A Ψ Q₀ Qm hf c p s s' ∧ ∀ q, B q ≤ s'.mine q)
      (OtherStep A Ψ Q hf) c p s s' :=
  h.above (fun _ _ _ _ hs q => by
      have := hs.consumed q; rw [hs.mine_eq]; simp only; omega)
    (fun _ _ _ _ hs => hs.mine_eq) hB

/-- A lower floor is kept. -/
theorem GRun.above_mono {own env : (Nat → Nat) → (Nat → Nat) → RunState → RunState → Prop}
    {B B' c p : Nat → Nat} {s s' : RunState} (hB : ∀ q, B' q ≤ B q)
    (h : GRun (fun c p s s' => own c p s s' ∧ ∀ q, B q ≤ s'.mine q) env c p s s') :
    GRun (fun c p s s' => own c p s s' ∧ ∀ q, B' q ≤ s'.mine q) env c p s s' :=
  h.mono (fun _ _ _ _ h => ⟨h.1, fun q => Nat.le_trans (hB q) (h.2 q)⟩) (fun _ _ _ _ h => h)

/-- Forgetting the floor. -/
theorem GRun.of_above {own env : (Nat → Nat) → (Nat → Nat) → RunState → RunState → Prop}
    {B c p : Nat → Nat} {s s' : RunState}
    (h : GRun (fun c p s s' => own c p s s' ∧ ∀ q, B q ≤ s'.mine q) env c p s s') :
    GRun own env c p s s' :=
  h.mono (fun _ _ _ _ h => h.1) (fun _ _ _ _ h => h)

/-- A run whose own steps' states are above `B` along its trace keeps
the floor. -/
theorem TRun.toAbove {own env : (Nat → Nat) → (Nat → Nat) → RunState → RunState → Prop}
    {B c p : Nat → Nat} {tr : List RunStep} {s s' : RunState} (h : TRun own env tr c p s s')
    (hB : ∀ st ∈ tr, st.own = true → ∀ q, B q ≤ st.post.mine q) :
    GRun (fun c p s s' => own c p s s' ∧ ∀ q, B q ≤ s'.mine q) env c p s s' := by
  induction h with
  | done => exact .done _
  | own hs _ ih =>
    exact .own ⟨hs, hB _ List.mem_cons_self rfl⟩ (ih fun st hst => hB st (List.mem_cons_of_mem _ hst))
  | env hs _ ih => exact .env hs (ih fun st hst => hB st (List.mem_cons_of_mem _ hst))

/-- Along the trace of a run that keeps a floor, every own step's state
is above it. -/
theorem TRun.above_posts {own env : (Nat → Nat) → (Nat → Nat) → RunState → RunState → Prop}
    {B c p : Nat → Nat} {tr : List RunStep} {s s' : RunState}
    (h : TRun (fun c p s s' => own c p s s' ∧ ∀ q, B q ≤ s'.mine q) env tr c p s s') :
    TRun own env tr c p s s' ∧ ∀ st ∈ tr, st.own = true → ∀ q, B q ≤ st.post.mine q := by
  induction h with
  | done => exact ⟨.done _, fun _ h => nomatch h⟩
  | own hs _ ih =>
    refine ⟨.own hs.1 ih.1, fun st hst ho => ?_⟩
    rcases List.mem_cons.mp hst with rfl | hm
    · exact hs.2
    · exact ih.2 st hm ho
  | env hs _ ih =>
    refine ⟨.env hs ih.1, fun st hst ho => ?_⟩
    rcases List.mem_cons.mp hst with rfl | hm
    · cases ho
    · exact ih.2 st hm ho

/-- `GRun.anyM` for a run keeping a floor. -/
theorem GRun.anyM_above {Q Qm : Nat → Prop} {hf B : Nat → Nat}
    {env : (Nat → Nat) → (Nat → Nat) → RunState → RunState → Prop}
    {c p : Nat → Nat} {s s' : RunState}
    (h : GRun (fun c p s s' => OwnStepM A Ψ Q (fun _ => True) hf c p s s' ∧ ∀ q, B q ≤ s'.mine q)
      env c p s s') :
    GRun (fun c p s s' => OwnStepM A Ψ Q Qm hf c p s s' ∧ ∀ q, B q ≤ s'.mine q) env c p s s' :=
  h.mono (fun _ _ _ _ h => ⟨h.1.monoM fun _ _ => trivial, h.2⟩) (fun _ _ _ _ h => h)

/-- `GRun.anyM` for an idle call's run. -/
theorem GRun.anyMIdle {Q Qm : Nat → Prop} {hf : Nat → Nat}
    {env : (Nat → Nat) → (Nat → Nat) → RunState → RunState → Prop}
    {c p : Nat → Nat} {s s' : RunState}
    (h : GRun (fun c p s s' => OwnStepM A Ψ Q (fun _ => True) hf c p s s' ∧ s.g.CallIdle ∧
      s'.g.CallIdle) env c p s s') :
    GRun (fun c p s s' => OwnStepM A Ψ Q Qm hf c p s s' ∧ s.g.CallIdle ∧ s'.g.CallIdle)
      env c p s s' :=
  h.mono (fun _ _ _ _ h => ⟨h.1.monoM fun _ _ => trivial, h.2⟩) (fun _ _ _ _ h => h)

/-- `GRun.aboveM` for an idle call's run. -/
theorem GRun.aboveMIdle {Q₀ Qm Q : Nat → Prop} {hf B c p : Nat → Nat} {s s' : RunState}
    (h : GRun (fun c p s s' => OwnStepM A Ψ Q₀ Qm hf c p s s' ∧ s.g.CallIdle ∧ s'.g.CallIdle)
      (OtherStep A Ψ Q hf) c p s s')
    (hB : ∀ q, B q ≤ s.mine q - c q) :
    GRun (fun c p s s' => (OwnStepM A Ψ Q₀ Qm hf c p s s' ∧ s.g.CallIdle ∧ s'.g.CallIdle) ∧
        ∀ q, B q ≤ s'.mine q)
      (OtherStep A Ψ Q hf) c p s s' :=
  h.above (fun _ _ _ _ hs q => by
      have := hs.1.consumed q; rw [hs.1.mine_eq]; simp only; omega)
    (fun _ _ _ _ hs => hs.mine_eq) hB

/-- `GRun.anyM_above` for an idle call's run. -/
theorem GRun.anyM_aboveIdle {Q Qm : Nat → Prop} {hf B : Nat → Nat}
    {env : (Nat → Nat) → (Nat → Nat) → RunState → RunState → Prop}
    {c p : Nat → Nat} {s s' : RunState}
    (h : GRun (fun c p s s' => (OwnStepM A Ψ Q (fun _ => True) hf c p s s' ∧ s.g.CallIdle ∧
      s'.g.CallIdle) ∧ ∀ q, B q ≤ s'.mine q) env c p s s') :
    GRun (fun c p s s' => (OwnStepM A Ψ Q Qm hf c p s s' ∧ s.g.CallIdle ∧ s'.g.CallIdle) ∧
      ∀ q, B q ≤ s'.mine q) env c p s s' :=
  h.mono (fun _ _ _ _ h => ⟨⟨h.1.1.monoM fun _ _ => trivial, h.1.2⟩, h.2⟩) (fun _ _ _ _ h => h)

/-- Another thread's step keeps the call idle. -/
theorem OtherStep.idle {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : OtherStep A Ψ Q hf c p s s') (hi : s.g.CallIdle) : s'.g.CallIdle :=
  GState.callIdle_of_filter (by
    rw [h.callMarks]; exact List.filter_eq_nil_iff.mpr fun r hr => by simp [hi r hr])

/-- Along the trace of an idle call's run, every own step's state is idle. -/
theorem TRun.idle_posts {own env : (Nat → Nat) → (Nat → Nat) → RunState → RunState → Prop}
    {c p : Nat → Nat} {tr : List RunStep} {s s' : RunState}
    (h : TRun (fun c p s s' => own c p s s' ∧ s.g.CallIdle ∧ s'.g.CallIdle) env tr c p s s') :
    TRun own env tr c p s s' ∧ ∀ st ∈ tr, st.own = true → st.post.g.CallIdle := by
  induction h with
  | done => exact ⟨.done _, fun _ h => nomatch h⟩
  | own hs _ ih =>
    refine ⟨.own hs.1 ih.1, fun st hst ho => ?_⟩
    rcases List.mem_cons.mp hst with rfl | hm
    · exact hs.2.2
    · exact ih.2 st hm ho
  | env hs _ ih =>
    refine ⟨.env hs ih.1, fun st hst ho => ?_⟩
    rcases List.mem_cons.mp hst with rfl | hm
    · cases ho
    · exact ih.2 st hm ho

/-- A run from an idle state whose other threads' steps keep the call idle
and along whose trace every own step's state is idle is an idle call's run. -/
theorem TRun.toIdle {own env : (Nat → Nat) → (Nat → Nat) → RunState → RunState → Prop}
    {c p : Nat → Nat} {tr : List RunStep} {s s' : RunState} (h : TRun own env tr c p s s')
    (henv : ∀ c p u u', env c p u u' → u.g.CallIdle → u'.g.CallIdle) (hs : s.g.CallIdle)
    (hpost : ∀ st ∈ tr, st.own = true → st.post.g.CallIdle) :
    TRun (fun c p s s' => own c p s s' ∧ s.g.CallIdle ∧ s'.g.CallIdle) env tr c p s s' := by
  induction h with
  | done => exact .done _
  | own hst _ ih =>
    have h₁ := hpost _ List.mem_cons_self rfl
    exact .own ⟨hst, hs, h₁⟩ (ih h₁ fun st hm => hpost st (List.mem_cons_of_mem _ hm))
  | env hst _ ih =>
    exact .env hst (ih (henv _ _ _ _ hst hs) fun st hm => hpost st (List.mem_cons_of_mem _ hm))

/-- `single f` is within the call's references when it holds `f`. -/
theorem single_le_of_one_le {m : Nat → Nat} {f : Nat} (h : 1 ≤ m f) : ∀ q, single f q ≤ m q :=
  fun q => by
    by_cases e : q = f
    · subst e; simpa using h
    · simp [single_ne e]

/-- In the discipline, what an object the call holds refers to is
reached by the call: no stale entry discounts its edges
(`Discipline.noSrc_of_mine`). -/
theorem Discipline.callAccessible_ref {Q : Nat → Prop} {hf : Nat → Nat} {s : RunState}
    (hd : Discipline Q hf s) {f : Nat} (hf1 : 1 ≤ s.mine f) {o : Obj}
    (ho : s.g.V.heap f = some o) {w : Nat} (hw : w ∈ o.2.refs) : CallAccessible hf s w := by
  have hst0 : s.g.L.count (.stale f w) = 0 :=
    List.count_eq_zero.mpr fun hm => hd.noSrc_of_mine hf1 _ hm rfl
  refine .edge (.root (.inl (by omega))) ho ?_ trivial
  rw [hst0]; exact List.count_pos_iff.mpr hw

/-! ## The domains a laid-out state of the discipline gives

From a state of the discipline laid out (`RunState.Laid`), what a call
reaches is visible and off the deletion list, so encoded in the bytes:
its count word is readable and apart from everything else
(`AllocView.LaidOff.countWordAt`), and, for a drop of a reference the
call holds, every count the drop touches and every object it can free
is visible (`Discipline.visible_of_touches`), so the drop's domain
over the global invariant (`DropPreGlobal`) holds but for what the
layout and the discipline do not say: that no ledger entry about an
object the drop can free is one without a source (a pending
increment, a skip or a correction), and that what it can free is
allocator-backed, packable unless it is the root, and neither a task nor
an external object (`Discipline.dropPreGlobal`). Likewise an exclusive
free's (`Discipline.freeObjectPreGlobal`). -/

/-- In a laid-out view, the count word of an object is apart from every
other object, every pending block and every block at another address. -/
theorem AllocView.LaidOff.countApart {X : Nat → Prop} {V : AllocView} {rd : ByteReader}
    {c : Nat} {o : Obj} (hV : V.LaidOff A X rd) (ho : V.heap c = some o) : V.CountApart c := by
  have h8 := (hV.1.ok ho).2
  refine ⟨fun d od hd hne => ?_, fun q hq => ?_, fun b hb hne => ?_⟩
  · rcases hV.1.2.2 c d o od ho hd (Ne.symm hne) with h | h <;> omega
  · rcases (hV.2.2.1 q hq).2.2.1 c o ho with h | h <;> omega
  · rcases (hV.2.2.2.2.1 b hb).2.1 c o ho (Ne.symm hne) with h | h <;> omega

/-- In a laid-out view, an object off the exceptions has a readable count
word, apart from everything else: its header encodes its count, in
`m_rc`'s range (`Obj.WF`). -/
theorem AllocView.LaidOff.countWordAt {X : Nat → Prop} {V : AllocView} {rd : ByteReader}
    {c : Nat} {o : Obj} (hV : V.LaidOff A X rd) (ho : V.heap c = some o) (hX : ¬ X c) :
    CountWordAt A V rd c := by
  have hobj := hV.1.objAt ho hX
  obtain ⟨hok, h8⟩ := hV.1.ok ho
  have hwf := hobj.2.1
  obtain ⟨hdr, b⟩ := o
  unfold Obj.WF at hwf
  exact ⟨_, ho, ⟨hok.1, hok.2.1, by have := hok.2.2; simp only [Layout.hdrSize]; omega⟩,
    ⟨hwf.1, hwf.2.1⟩, hobj.rcBytes, by simp only [Layout.hdrSize]; omega,
    fun _ => hV.countApart ho⟩

/-- In the discipline, every count the drop of a reference the call holds
touches is visible.
At a general run index `P`; `Discipline.visible_of_touches` is its instance at `P = ⊥`. -/
theorem DisciplineP.visible_of_touches {Pw : Nat → Prop} {Q : Nat → Prop} {hf : Nat → Nat} {s : RunState}
    (hd : DisciplineP Q Pw hf s) {a : Nat} (ha : 1 ≤ s.mine a) {H : LeanHeap}
    (hH : ∀ b ob, H b = some ob → ∃ ob', s.g.V.heap b = some ob' ∧ ob'.2 = ob.2) {c : Nat}
    (h : DropTouches H a c) : Visible hf s c := by
  rcases h with rfl | ⟨b, ob, hb, hob, hm⟩
  · exact .root (.inl (by omega))
  · have hv := hd.visible_of_exhausts ha hH hb
    obtain ⟨ob', hob', he⟩ := hH b ob hob
    refine .edge hv hob' ?_ trivial
    rw [hd.noStale hv, he]; exact List.count_pos_iff.mpr hm

/-- In the discipline, every count the drop of a reference the call holds
touches is visible. -/
theorem Discipline.visible_of_touches {Q : Nat → Prop} {hf : Nat → Nat} {s : RunState}
    (hd : Discipline Q hf s) {a : Nat} (ha : 1 ≤ s.mine a) {H : LeanHeap}
    (hH : ∀ b ob, H b = some ob → ∃ ob', s.g.V.heap b = some ob' ∧ ob'.2 = ob.2) {c : Nat}
    (h : DropTouches H a c) : Visible hf s c :=
  DisciplineP.visible_of_touches hd ha hH h

/-- The identity's bodies: a state's heap has its own bodies. -/
theorem sameBodies_refl (H : LeanHeap) :
    ∀ b ob, H b = some ob → ∃ ob', H b = some ob' ∧ ob'.2 = ob.2 :=
  fun _ ob h => ⟨ob, h, rfl⟩

/-- Increments keep the bodies. -/
theorem sameBodies_incEach (H : LeanHeap) (ws : List Nat) :
    ∀ b ob, H.incEach ws b = some ob → ∃ ob', H b = some ob' ∧ ob'.2 = ob.2 := fun _ _ h => by
  obtain ⟨o, ho, rfl⟩ := LeanHeap.incEach_some h; exact ⟨o, ho, rfl⟩

theorem edgesFrom_eq_zero {H : LeanHeap} {S : List Nat} {c : Nat}
    (h : ∀ b ∈ S, ∀ ob, H b = some ob → ob.2.refs.count c = 0) : edgesFrom H S c = 0 := by
  induction S with
  | nil => rfl
  | cons b S ih =>
    rw [edgesFrom_cons, ih fun b' hb' => h b' (List.mem_cons_of_mem _ hb')]
    cases hb : H b with
    | none => rfl
    | some ob => simp [h b List.mem_cons_self ob hb]

/-- **A drop that exhausts only its root**: when every other object's
tracked count exceeds the root's edges to it, the least fixpoint of
`DropExhausts` is the root alone (an object before it in the worklist
can only be the root). -/
theorem DropExhausts.eq_root {H : LeanHeap} {a c : Nat}
    (hroot : ∀ c, c ≠ a → ∀ o n, H c = some o → (rcKind o.1.rc).logical = some n →
      ((H a).map fun oa => oa.2.refs.count c).getD 0 < n)
    (h : DropExhausts H a c) : c = a := by
  induction h with
  | @mk c o n R ho hn hnd _ hle ih =>
    by_cases hca : c = a
    · exact hca
    exfalso
    have hE : edgesFrom H R c ≤ ((H a).map fun oa => oa.2.refs.count c).getD 0 := by
      rcases R with _ | ⟨b₁, _ | ⟨b₂, R⟩⟩
      · simp [edgesFrom]
      · rw [ih b₁ List.mem_cons_self]; simp [edgesFrom]
      · exfalso
        have e1 := ih b₁ List.mem_cons_self
        have e2 := ih b₂ (List.mem_cons_of_mem _ List.mem_cons_self)
        exact (List.nodup_cons.mp hnd).1 (by rw [e1, ← e2]; exact List.mem_cons_self)
    have := hroot c hca o n ho hn
    simp only [hca, ite_false, Nat.add_zero] at hle
    omega

/-- **After the increments of an object's references, its drop exhausts
only it**: each other object's tracked count is its old one, positive,
plus the root's edges to it. -/
theorem DropExhausts.eq_of_incEach_refs {H : LeanHeap} {a c : Nat} {oa : Obj}
    (ha : H a = some oa) (hrange : ∀ c ∈ oa.2.refs, ∀ o, H c = some o → RcRange o.1.rc)
    (h : DropExhausts (H.incEach oa.2.refs) a c) : c = a := by
  refine DropExhausts.eq_root (fun c _ o n hco hn => ?_) h
  rw [LeanHeap.incEach_of_some ha]
  obtain ⟨o₀, ho₀, rfl⟩ := LeanHeap.incEach_some hco
  simp only [Option.map_some, Option.getD_some]
  by_cases hm : c ∈ oa.2.refs
  · obtain ⟨n₀, hn₀, e⟩ := (incIter_countStep (hrange c hm o₀ ho₀) _).1.logical hn
    have hpos : 0 < n₀ := by rcases rcKind_logical_iff.mp hn₀ with h | h <;> omega
    omega
  · rw [List.count_eq_zero.mpr hm] at hn ⊢
    rcases rcKind_logical_iff.mp hn with h | h <;> omega

/-- **A drop of an object with no references exhausts only it.** -/
theorem DropExhausts.eq_of_refs_nil {H : LeanHeap} {a c : Nat} {oa : Obj}
    (ha : H a = some oa) (hr : oa.2.refs = []) (h : DropExhausts H a c) : c = a :=
  DropExhausts.eq_root (fun _ _ _ n _ hn => by
    rw [ha]; simp only [hr, Option.map_some, Option.getD_some, List.count_nil]
    rcases rcKind_logical_iff.mp hn with h | h <;> omega) h

/-- **A drop leaves what it does not touch as it was**: an object neither
the root nor referred to by one the drop can exhaust keeps its count
(no freed object has an edge to it) and is not freed. -/
theorem DecRef.heap_eq_of_not_touches {V V' : AllocView} {rd rd' : ByteReader} {a x : Nat}
    (h : DecRef a V rd (.ok (V', rd'))) (hx : ¬ DropTouches V.heap a x) :
    V'.heap x = V.heap x := by
  have hxa : x ≠ a := fun e => hx (.inl e)
  obtain ⟨o, ho, h⟩ := h
  split at h
  · split at h
    · obtain ⟨rfl, rfl⟩ := h; rfl
    · obtain ⟨o₀, -, rfl, -, -⟩ := h
      simp [LeanHeap.setRc, hxa]
  · obtain ⟨F, H', hD, rfl, -⟩ := h
    have hxF : x ∉ F := fun hm => hx (hD.dropExhausts hm).touches
    show H' x = V.heap x
    cases h₀ : V.heap x with
    | none => exact hD.absent x h₀
    | some o₀ =>
      obtain ⟨rc', hk, h'⟩ := hD.survivors x o₀ h₀ hxF
      have e0 : edgesFrom V.heap F x = 0 := edgesFrom_eq_zero fun b hb ob hob =>
        List.count_eq_zero.mpr fun hm => hx (.inr ⟨b, ob, hD.dropExhausts hb, hob, hm⟩)
      rw [e0] at hk; cases hk
      rw [h']

/-- **The drop's domain from the discipline and a layout with exceptions
the drop does not reach** (`DisciplineP.dropPreGlobal`'s argument): the
layout but for objects `X`, none of which owning edges reach from `a`;
everything else as there. -/
theorem DisciplineP.dropPreGlobal_laidOff {Pw : Nat → Prop} {Q : Nat → Prop} {hf : Nat → Nat}
    {s : RunState} {X : Nat → Prop} (hd : DisciplineP Q Pw hf s) (hl : s.g.V.LaidOff A X s.g.rd)
    {a : Nat} (ha : 1 ≤ s.mine a)
    (hX : ∀ c, OwnedReach s.g.V.heap s.g.L (fun _ => True) (· = a) c → ¬ X c)
    (hfr : ∀ c, DropExhausts s.g.V.heap a c → ∀ o, s.g.V.heap c = some o →
      AllocBacked s.g.V c o ∧ (c ≠ a → Packable c) ∧ ∀ size fs, o.2 ≠ .sealed .task size fs) :
    DropPreGlobal A s.g.held s.mine s.g.L s.g.D a s.g.V s.g.rd := by
  have hH := sameBodies_refl s.g.V.heap
  have hlive := fun {x} (hv : Visible hf s x) => Visible.live hd.inv.1 hd.held_ge hv
  have hsrc : ∀ x ∈ s.g.L, ∀ c, DropExhausts s.g.V.heap a c → x.target = c → x.src.isSome :=
    fun x hx c hc ht => hd.src_of_exhausts ha hc x hx ht
  have hLed : DropLedgerOK s.g.L s.g.V.heap a :=
    fun x hx c hc => ⟨hsrc x hx c hc, hd.noSrc_of_visible (hd.visible_of_exhausts ha hH hc) x hx⟩
  refine ⟨hd.inv, fun q => by have := hd.held_ge q; omega, ha, hLed,
    fun c hc => ?_, fun c hc o ho => ?_⟩
  · have hv := hd.visible_of_touches ha hH hc
    obtain ⟨hs, -⟩ := hlive hv
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp hs
    exact AllocView.LaidOff.countWordAt hl ho (hX c (hc.ownedReach hLed))
  · obtain ⟨hab, hpk, hkind⟩ := hfr c hc o ho
    have hobj := hl.1.objAt ho (hX c (hc.ownedReach hLed))
    exact ⟨hobj, hab, hpk, fun size fs => ⟨hkind size fs, hobj.not_external size fs⟩,
      fun n hn => ⟨hl.2.2.2.2.1 _ hn, AllocView.soleBlock_of_blockOK hl.2.2.2.1 hl.2.2.2.2.1 hn⟩⟩

/-- **The drop's domain from the discipline and the layout.** In a
laid-out state of the discipline, for a reference to `a` the call holds,
the drop's domain over the global invariant (`DropPreGlobal`) holds
given only what neither says: what the drop can free is
allocator-backed, packable unless it is the root, and not a task
(`hfr`). Its ledger half (`DropLedgerOK`) is the discipline's: every
entry about an object the drop can exhaust has a source
(`Discipline.src_of_exhausts`: a pending increment has a lender the drop
does not exhaust, an attributed increment (`edgeInc`) an owning edge
from its writer's parked destination or source, a positive entry leaves
the count above the drop's, and no such object is undercounted nor has
a zero reset, `Discipline.ledgerWF`), none from such an object
(`Discipline.noSrc_of_visible`). The counts it touches are readable and
apart (`AllocView.LaidOff.countWordAt`), what it can free encoded (so
not an external object, `ObjAt.not_external`), its blocks valid and sole
(the layout's).
At a general run index `P`; `Discipline.dropPreGlobal` is its instance at `P = ⊥`. -/
theorem DisciplineP.dropPreGlobal {Pw : Nat → Prop} {Q : Nat → Prop} {hf : Nat → Nat} {s : RunState}
    (hd : DisciplineP Q Pw hf s) (hl : s.Laid A hf) {a : Nat} (ha : 1 ≤ s.mine a)
    (hfr : ∀ c, DropExhausts s.g.V.heap a c → ∀ o, s.g.V.heap c = some o →
      AllocBacked s.g.V c o ∧ (c ≠ a → Packable c) ∧ ∀ size fs, o.2 ≠ .sealed .task size fs) :
    DropPreGlobal A s.g.held s.mine s.g.L s.g.D a s.g.V s.g.rd :=
  hd.dropPreGlobal_laidOff hl ha (fun c hc => by
    have hv : Visible hf s c := hc.trans_roots fun r e => .root (.inl (by subst e; omega))
    exact fun h => h.elim (Visible.live hd.inv.1 hd.held_ge hv).2 fun hn => hn hv) hfr

/-- **The drop's domain from the discipline and the layout.** In a
laid-out state of the discipline, for a reference to `a` the call holds,
the drop's domain over the global invariant (`DropPreGlobal`) holds
given only what neither says: what the drop can free is
allocator-backed, packable unless it is the root, and not a task
(`hfr`). Its ledger half (`DropLedgerOK`) is the discipline's: every
entry about an object the drop can exhaust has a source
(`Discipline.src_of_exhausts`: a pending increment has a lender the drop
does not exhaust, an attributed increment (`edgeInc`) an owning edge
from its writer's parked destination or source, a positive entry leaves
the count above the drop's, and no such object is undercounted nor has
a zero reset, `Discipline.ledgerWF`), none from such an object
(`Discipline.noSrc_of_visible`). The counts it touches are readable and
apart (`AllocView.LaidOff.countWordAt`), what it can free encoded (so
not an external object, `ObjAt.not_external`), its blocks valid and sole
(the layout's). -/
theorem Discipline.dropPreGlobal {Q : Nat → Prop} {hf : Nat → Nat} {s : RunState}
    (hd : Discipline Q hf s) (hl : s.Laid A hf) {a : Nat} (ha : 1 ≤ s.mine a)
    (hfr : ∀ c, DropExhausts s.g.V.heap a c → ∀ o, s.g.V.heap c = some o →
      AllocBacked s.g.V c o ∧ (c ≠ a → Packable c) ∧ ∀ size fs, o.2 ≠ .sealed .task size fs) :
    DropPreGlobal A s.g.held s.mine s.g.L s.g.D a s.g.V s.g.rd :=
  DisciplineP.dropPreGlobal hd hl ha hfr

/-- **An exclusive free's domain from the discipline and the layout.** In
a laid-out state of the discipline, for an object the call holds at a
count of 1, of a kind `lean_free_object` frees: its domain over the
global invariant (`FreeObjectPreGlobal`) holds given that every ledger
entry about it is a `stale` one (`StaleOnly`) and that it is
allocator-backed with the size the free derives; its block valid and
sole, and its encoding, are the layout's.
At a general run index `P`; `Discipline.freeObjectPreGlobal` is its instance at `P = ⊥`. -/
theorem DisciplineP.freeObjectPreGlobal {Pw : Nat → Prop} {Q : Nat → Prop} {hf : Nat → Nat} {s : RunState}
    (hd : DisciplineP Q Pw hf s) (hl : s.Laid A hf) {p : Nat} (hp : 1 ≤ s.mine p) {o : Obj}
    (ho : s.g.V.heap p = some o) (hrc : o.1.rc = 1) (hk : FreeObjectKind o.2)
    (hab : AllocBacked s.g.V p o) (hso : StaleOnly s.g.L p) :
    FreeObjectPreGlobal A s.g.V s.g.held s.mine s.g.L s.g.D p s.g.rd := by
  obtain ⟨n, hn⟩ := hab.block
  exact ⟨⟨hd.inv, fun q => by have := hd.held_ge q; omega, hp, hso,
    ⟨n, hn, hl.2.2.2.2.1 _ hn, AllocView.soleBlock_of_blockOK hl.2.2.2.1 hl.2.2.2.2.1 hn⟩,
    o, ho, hrc⟩, o, ho, hk, hab, hd.objAt_of_mine hl hp ho⟩

/-- **An exclusive free's domain from the discipline and the layout.** In
a laid-out state of the discipline, for an object the call holds at a
count of 1, of a kind `lean_free_object` frees: its domain over the
global invariant (`FreeObjectPreGlobal`) holds given that every ledger
entry about it is a `stale` one (`StaleOnly`) and that it is
allocator-backed with the size the free derives; its block valid and
sole, and its encoding, are the layout's. -/
theorem Discipline.freeObjectPreGlobal {Q : Nat → Prop} {hf : Nat → Nat} {s : RunState}
    (hd : Discipline Q hf s) (hl : s.Laid A hf) {p : Nat} (hp : 1 ≤ s.mine p) {o : Obj}
    (ho : s.g.V.heap p = some o) (hrc : o.1.rc = 1) (hk : FreeObjectKind o.2)
    (hab : AllocBacked s.g.V p o) (hso : StaleOnly s.g.L p) :
    FreeObjectPreGlobal A s.g.V s.g.held s.mine s.g.L s.g.D p s.g.rd :=
  DisciplineP.freeObjectPreGlobal hd hl hp ho hrc hk hab hso

/-- In a laid-out state of the discipline, what an object the call holds
refers to is off the deletion list, and its count word is readable and
apart: the increments' domain (`OwnStep.incEachRun`) but for `Q`. -/
theorem Discipline.incDomain {Q : Nat → Prop} {hf : Nat → Nat} {s : RunState}
    (hd : Discipline Q hf s) (hl : s.Laid A hf) {f : Nat} (hf1 : 1 ≤ s.mine f) {o : Obj}
    (ho : s.g.V.heap f = some o) {w : Nat} (hw : w ∈ o.2.refs) :
    w ∉ s.g.D ∧ CountWordAt A s.g.V s.g.rd w ∧ s.g.V.CountApart w ∧ CallAccessible hf s w := by
  have hca := hd.callAccessible_ref hf1 ho hw
  have hv := hca.visible
  obtain ⟨hs, hD⟩ := Visible.live hd.inv.1 hd.held_ge hv
  obtain ⟨ow, how⟩ := Option.isSome_iff_exists.mp hs
  exact ⟨hD, AllocView.LaidOff.countWordAt hl how fun h => h.elim hD fun hn => hn hv, AllocView.LaidOff.countApart hl how, hca⟩

/-- In a laid-out state of the discipline, an object the call holds is
off the deletion list, and its count word is readable and apart: an
increment's domain (`OwnStep.incEachRun`) of the root, but for `Q`. -/
theorem Discipline.incDomain_root {Q : Nat → Prop} {hf : Nat → Nat} {s : RunState}
    (hd : Discipline Q hf s) (hl : s.Laid A hf) {w : Nat} (hw : 1 ≤ s.mine w) :
    w ∉ s.g.D ∧ CountWordAt A s.g.V s.g.rd w ∧ s.g.V.CountApart w ∧ CallAccessible hf s w := by
  have hca : CallAccessible hf s w := .root (.inl (by omega))
  have hv := hca.visible
  obtain ⟨hs, hD⟩ := Visible.live hd.inv.1 hd.held_ge hv
  obtain ⟨ow, how⟩ := Option.isSome_iff_exists.mp hs
  exact ⟨hD, AllocView.LaidOff.countWordAt hl how fun h => h.elim hD fun hn => hn hv,
    AllocView.LaidOff.countApart hl how, hca⟩

/-- **`BigResult` as the call's own steps, its domain derived**: from a
laid-out state of the discipline in which, when the result is a shared
argument (`SharedBig`), the call holds it, the shared-number increment's
domain holds (`Discipline.incDomain_root`), but for its not being a
single-threaded protected object (`hQ`: such an increment is outside
`OwnStep`, which changes no single-threaded object of `Q`). -/
theorem BigResult.ownRun_of_discipline {Q : Nat → Prop} {hf : Nat → Nat}
    {env : (Nat → Nat) → (Nat → Nat) → RunState → RunState → Prop} {E : RuntimeEnv A}
    {small : Prop} [Decidable small] {w : Nat} {bytes : List UInt8} {share : List Nat}
    (s : RunState) {r : Nat} {V' : AllocView} {rd' : ByteReader}
    (h : BigResult E small w bytes share s.g.V s.g.rd (.ok (r, V', rd')))
    (hE : NewBig E bytes s.g.V s.g.rd r V' rd' → ∀ o, V'.heap r = some o →
      Packable r ∧ o.extent ≤ mallocMax) (hd : Discipline Q hf s) (hl : s.Laid A hf)
    (hidle : s.g.CallIdle) (ht : s.g.TokensOK)
    (hshare : SharedBig E bytes share s.g.V s.g.rd r V' rd' → 1 ≤ s.mine r)
    (hQ : SharedBig E bytes share s.g.V s.g.rd r V' rd' → Q r → ∀ o, s.g.V.heap r = some o →
      o.1.rc ≤ 0) :
    ∃ (p : Nat → Nat) (L' : List InFlight) (mt : Nat × Nat → Prop),
      (small → r = w ∧ p = fun _ => 0) ∧ (¬ small → p = single r) ∧
      (∀ b, mt b → s.mineTok b) ∧ (∀ b, s.mineTok b → b ∈ s.g.raw ++ s.g.resv → mt b) ∧
      GRun (OwnStepM A Ψ Q (fun _ => True) hf) env (fun _ => 0) p s
        ⟨⟨V', rd', fun q => s.g.held q + p q, L', s.g.D, s.g.dels, s.g.raw, s.g.resv, s.g.marks, s.g.pend⟩,
          fun q => s.mine q + p q, mt, s.hfTok, s.callWin⟩ :=
  BigResult.ownRun s h hE hd.inv hidle ht (fun _ _ hc => (hl.1.ok hc).2) fun hs =>
    let ⟨h1, h2, h3, h4⟩ := hd.incDomain_root hl (hshare hs)
    ⟨h1, h2, h3, h4, hQ hs⟩

/-- `incIter` keeps a count at most 0 at most 0. -/
theorem incIter_nonpos {rc : Int} (hr : RcRange rc) (h : rc ≤ 0) : ∀ k, incIter rc k ≤ 0
  | 0 => h
  | k + 1 => incRefN_one_nonpos (incIter_countStep hr k).2 (incIter_nonpos hr h k)

/-- A count the increments of `ws` change is of an element of `ws`. -/
theorem incEach_eq_of_not_mem {H : LeanHeap} {ws : List Nat} {x : Nat} (hx : x ∉ ws) :
    H.incEach ws x = H x := by
  simp only [LeanHeap.incEach, List.count_eq_zero_of_not_mem hx, incIter]
  cases H x <;> rfl

/-- The skips `ReleaseClosure` of `f` records from the heap `H` to `H'`,
exactly what its own steps' ledger gains (`ReleaseClosure.ownRun`): for
an exclusive closure, freed (`lean_free_object`), none; for a shared one,
the increments' of its references in order (`incEachList`), then the
drop's on the heap after them (`DropSkips`, as `Prim.decRef` admits
them). -/
def ReleaseSkips (H H' : LeanHeap) (f : Nat) (K : List InFlight) : Prop :=
  ∃ o, H f = some o ∧ (o.1.rc = 1 → K = []) ∧
    (o.1.rc ≠ 1 → ∃ L₂, K = incEachList H o.2.refs ++ L₂ ∧ DropSkips (H.incEach o.2.refs) H' f L₂)

/-- **`ReleaseClosure` as the call's own steps**, from a laid-out state of
the discipline in which the call holds `f`: an exclusive closure freed
(`Prim.freeObject`, its fixed arguments' references the call's: no
`stale` entry is from `f`, `Discipline.noSrc_of_mine`), a shared one's
fixed arguments incremented one `lean_inc` at a time
(`OwnStep.incEachRun`, reached through `f`'s owning edges) and `f`
dropped (`Prim.decRef`, its deletion included) on the contract's own
intermediate view. The closure is encoded in the bytes
(`Discipline.objAt_of_mine`, in the conclusion): the fixed arguments the
increments and the drop act on are the words `apply.cpp` loads from its
slots. The domains are derived where the steps run, from the discipline
and the layout there: the free's (`Discipline.freeObjectPreGlobal`), the
increments' count words (`Discipline.incDomain`) and, after the
increments, the drop's (`Discipline.dropPreGlobal`, at the state the
increments' run reaches, `GRun.call`, `GRun.laid`). What remains is asked
at the contract's start: for the exclusive free, that every entry about
`f` is a `stale` one and that `f` is allocator-backed and not protected;
for the shared path, that no protected fixed argument, nor `f` if
protected, is a single-threaded one (an increment or the drop would
change it), and, if the drop can exhaust `f` on the heap after the
increments (`H₁`, on which the contract's drop runs), that `f` is
allocator-backed (its ledger entries are the discipline's,
`Discipline.src_of_exhausts`). After
the increments the drop exhausts only `f`
(`DropExhausts.eq_of_incEach_refs`: each fixed argument's count is its
old, positive, one plus `f`'s edges to it), so it frees nothing else,
and it leaves every object it does not touch as it was
(`DecRef.heap_eq_of_not_touches`): no single-threaded object of `Q`. Its own steps are an idle call's, to idle states. -/
theorem ReleaseClosure.ownRunIdle {Q : Nat → Prop} {hf : Nat → Nat}
    {env : (Nat → Nat) → (Nat → Nat) → RunState → RunState → Prop}
    (s : RunState) {f : Nat} {V' : AllocView} {rd' : ByteReader}
    (h : ReleaseClosure f s.g.V s.g.rd V' rd') (hd : Discipline Q hf s) (hl : s.Laid A hf)
    (hidle : s.g.CallIdle) (hf1 : 1 ≤ s.mine f)
    (hex : ∀ o, s.g.V.heap f = some o → o.1.rc = 1 →
      StaleOnly s.g.L f ∧ AllocBacked s.g.V f o ∧ ¬ Q f)
    (hsh : ∀ o, s.g.V.heap f = some o → o.1.rc ≠ 1 →
      (∀ w ∈ o.2.refs, Q w → ∀ ow, s.g.V.heap w = some ow → ow.1.rc ≤ 0) ∧ (Q f → o.1.rc ≤ 0) ∧
      (DropExhausts (s.g.V.heap.incEach o.2.refs) f f → AllocBacked s.g.V f o)) :
    ∃ o, s.g.V.heap f = some o ∧ ObjAt A s.g.rd f o ∧ ∃ K, ReleaseSkips s.g.V.heap V'.heap f K ∧
      GRun (fun c p u u' => OwnStepM A Ψ Q (fun _ => True) hf c p u u' ∧ u.g.CallIdle ∧ u'.g.CallIdle)
        env (single f)
      (fun q => o.2.refs.count q) s
      ⟨⟨V', rd', fun q => s.g.held q + o.2.refs.count q - single f q, s.g.L ++ K, s.g.D, s.g.dels,
        s.g.raw, s.g.resv, s.g.marks, s.g.pend⟩, fun q => s.mine q + o.2.refs.count q - single f q, s.mineTok,
        s.hfTok, s.callWin⟩ := by
  have hinv := hd.inv
  have hsrc := hd.noSrc_of_mine hf1
  have hst0 : ∀ x, s.g.L.count (.stale f x) = 0 := fun x =>
    List.count_eq_zero.mpr fun hm => hsrc _ hm rfl
  have hcf : ∀ q, single f q ≤ s.mine q := single_le_of_one_le hf1
  obtain ⟨hdr, fn, ar, fixed, ho, hif⟩ := h
  refine ⟨_, ho, hd.objAt_of_mine hl hf1 ho, ?_⟩
  by_cases h1 : hdr.rc = 1
  · rw [iteT h1] at hif
    obtain ⟨hso, hab, hQf⟩ := hex _ ho h1
    have hpre := hd.freeObjectPreGlobal hl hf1 ho h1 trivial hab hso
    obtain ⟨op', hop', -, -, hG⟩ := hpre.freeObject hif
    rw [ho] at hop'; cases hop'
    have hown : OwnStepM A Ψ Q (fun _ => True) hf (single f)
        (fun q => (ObjBody.closure fn ar fixed).refs.count q - s.g.L.count (.stale f q)) s
        ⟨⟨V', rd', fun q => s.g.held q + ((ObjBody.closure fn ar fixed).refs.count q -
            s.g.L.count (.stale f q)) - single f q, s.g.L.filter fun x => x.src ≠ some f, s.g.D,
          s.g.dels, s.g.raw, s.g.resv, s.g.marks, s.g.pend⟩,
          fun q => s.mine q + ((ObjBody.closure fn ar fixed).refs.count q -
            s.g.L.count (.stale f q)) - single f q, s.mineTok, s.hfTok, s.callWin⟩ :=
      OwnPrimStep.ownStep ⟨⟨.freeObject hpre ho hif, rfl, rfl, hG, rfl, rfl, rfl, rfl, rfl⟩,
        fun x ox hq hx _ => by
          have hxf : x ≠ f := fun e => hQf (e ▸ hq)
          obtain ⟨-, -, -, -, rfl, -⟩ := hif
          simp [AllocView.freeObj, LeanHeap.erase, hxf], hcf, rfl,
        fun h0 => absurd (h0 f) (by simp), rfl, rfl, hidle⟩
    have hflt : (s.g.L.filter fun x => x.src ≠ some f) = s.g.L ++ [] := by
      rw [List.append_nil]; exact List.filter_eq_self.mpr fun x hx => by simpa using hsrc x hx
    simp only [hst0, Nat.sub_zero, hflt] at hown
    exact ⟨[], ⟨_, ho, fun _ => rfl, fun h => absurd h1 h⟩,
      (GRun.own ⟨hown, hidle, hidle⟩ (.done _)).cast (fun _ => rfl) (fun _ => rfl)⟩
  · rw [iteF h1] at hif
    obtain ⟨V₂, rd₂, hinc, hdec⟩ := hif
    obtain ⟨hQw, hQf', hfx⟩ := hsh _ ho h1
    let refs := (ObjBody.closure fn ar fixed).refs
    have hrange : ∀ c ∈ (hdr, ObjBody.closure fn ar fixed).2.refs, ∀ oc, s.g.V.heap c = some oc →
        RcRange oc.1.rc := fun c hc oc hoc => by
      obtain ⟨o₁, ho₁, -, hrg, -⟩ := (hd.incDomain hl hf1 ho hc).2.1
      rw [hoc] at ho₁; cases ho₁; exact hrg
    have hroot : ∀ {c}, DropExhausts (s.g.V.heap.incEach refs) f c → c = f := fun hc =>
      DropExhausts.eq_of_incEach_refs ho hrange hc
    obtain ⟨K, hKe, hK, hG₂, hrun₁⟩ := OwnStep.incEachRunIdle (Ψ := Ψ) (Q := Q) (hf := hf)
      (env := fun _ _ _ _ => False) _ s hinc hinv hidle
      fun w hw => by
        obtain ⟨hwD, hcw, hca, hacc⟩ := hd.incDomain hl hf1 ho hw
        exact ⟨hwD, hcw, hca, hacc, hQw w hw⟩
    have hV₂ : V₂.heap = s.g.V.heap.incEach refs := by rw [hinc.1]; rfl
    have hB₂ : V₂.blocks = s.g.V.blocks := by rw [hinc.1]
    let s₁ : RunState := ⟨⟨V₂, rd₂, fun q => s.g.held q + refs.count q, s.g.L ++ K, s.g.D,
      s.g.dels, s.g.raw, s.g.resv, s.g.marks, s.g.pend⟩, fun q => s.mine q + refs.count q, s.mineTok, s.hfTok, s.callWin⟩
    have hd₁ : Discipline Q hf s₁ := ((hrun₁.ofIdle.anyM.ofOwn (env := OtherStep A Ψ Q hf)).call hd).1
    have hl₁ : s₁.Laid A hf := (hrun₁.ofIdle.anyM.ofOwn (env := OtherStep A Ψ Q hf)).laid hd hl
    have hdom : DropPreGlobal A s₁.g.held s₁.mine s₁.g.L s₁.g.D f s₁.g.V s₁.g.rd := by
      refine hd₁.dropPreGlobal hl₁ (by simp only [s₁]; omega) fun c hc oc hoc => ?_
      · have hc' : DropExhausts (s.g.V.heap.incEach refs) f c := by
          have : s₁.g.V.heap = s.g.V.heap.incEach refs := hV₂
          rw [← this]; exact hc
        have hoc' : s.g.V.heap.incEach refs c = some oc := by rw [← hV₂]; exact hoc
        obtain ⟨o₀, ho₀, rfl⟩ := LeanHeap.incEach_some hoc'
        obtain rfl := hroot hc'
        rw [ho] at ho₀; cases ho₀
        refine ⟨(hfx hc').transfer rfl (Obj.extent_withRc _ _) fun n hn => ?_,
          fun h => absurd rfl h, fun size fs h => by cases h⟩
        show (c, n) ∈ V₂.blocks; rw [hB₂]; exact hn
    obtain ⟨L₂, hS, hL₂, hG, -⟩ := hdom.decRef_skips hdec
    have hc₁ : ∀ q, single f q ≤ s₁.mine q := fun q => Nat.le_trans (hcf q) (Nat.le_add_right _ _)
    have hst₂ : ∀ x ox, Q x → V₂.heap x = some ox → 0 < ox.1.rc → V'.heap x = V₂.heap x :=
      fun x ox hq hx hpos => by
        have hxr : x ∉ refs := fun hm => by
          rw [hV₂] at hx
          obtain ⟨o₀, ho₀, rfl⟩ := LeanHeap.incEach_some hx
          have hr0 := hQw x hm hq o₀ ho₀
          have hrr := (hl.1.ok ho₀).2
          have hcw := (hd.incDomain hl hf1 ho hm).2.1
          obtain ⟨o₁, ho₁, -, hrg, -⟩ := hcw
          rw [ho₀] at ho₁; cases ho₁
          have := incIter_nonpos hrg hr0 (refs.count x)
          simp only at hpos; omega
        have hxf : x ≠ f := fun e => by
          rw [e] at hq hx
          rw [hV₂, LeanHeap.incEach_of_some ho] at hx; cases hx
          have := incIter_nonpos (Obj.rcRange (hd.objAt_of_mine hl hf1 ho).2.1) (hQf' hq)
            (refs.count f)
          simp only at hpos this; omega
        refine DecRef.heap_eq_of_not_touches hdec ?_
        rintro (e | ⟨b, ob, hb, hob, hm⟩)
        · exact hxf e
        · have hb' : DropExhausts (s.g.V.heap.incEach refs) f b := by rw [← hV₂]; exact hb
          obtain rfl := hroot hb'
          rw [hV₂, LeanHeap.incEach_of_some ho] at hob; cases hob
          exact hxr hm
    have hown : OwnStepM A Ψ Q (fun _ => True) hf (single f) (fun _ => 0) s₁
        ⟨⟨V', rd', fun q => s₁.g.held q + 0 - single f q, s₁.g.L ++ L₂, s₁.g.D, s₁.g.dels,
          s₁.g.raw, s₁.g.resv, s₁.g.marks, s₁.g.pend⟩, fun q => s₁.mine q + 0 - single f q, s₁.mineTok, s₁.hfTok, s₁.callWin⟩ :=
      OwnPrimStep.ownStep ⟨⟨.decRef hdom hdec hL₂ hS, rfl, rfl, by simpa [GState.Inv] using hG,
        rfl, rfl, rfl, rfl, rfl⟩, fun x ox hq hx hpos => hst₂ x ox hq hx hpos, hc₁, rfl,
        fun h0 => absurd (h0 f) (by simp), rfl, rfl, hidle⟩
    refine ⟨K ++ L₂, ⟨_, ho, fun h => absurd h h1, fun _ => ⟨L₂, hKe ▸ rfl, by
      rw [← hV₂]; exact hS⟩⟩, ?_⟩
    simp only [s₁, List.append_assoc] at hown
    exact ((hrun₁.ofOwn (env := env)).append (.own ⟨hown, hidle, hidle⟩ (.done _))).cast (fun q => by simp)
      (fun q => by simp)

/-- `ReleaseClosure.ownRunIdle` without the idle states. -/
theorem ReleaseClosure.ownRun {Q : Nat → Prop} {hf : Nat → Nat}
    {env : (Nat → Nat) → (Nat → Nat) → RunState → RunState → Prop}
    (s : RunState) {f : Nat} {V' : AllocView} {rd' : ByteReader}
    (h : ReleaseClosure f s.g.V s.g.rd V' rd') (hd : Discipline Q hf s) (hl : s.Laid A hf)
    (hidle : s.g.CallIdle) (hf1 : 1 ≤ s.mine f)
    (hex : ∀ o, s.g.V.heap f = some o → o.1.rc = 1 →
      StaleOnly s.g.L f ∧ AllocBacked s.g.V f o ∧ ¬ Q f)
    (hsh : ∀ o, s.g.V.heap f = some o → o.1.rc ≠ 1 →
      (∀ w ∈ o.2.refs, Q w → ∀ ow, s.g.V.heap w = some ow → ow.1.rc ≤ 0) ∧ (Q f → o.1.rc ≤ 0) ∧
      (DropExhausts (s.g.V.heap.incEach o.2.refs) f f → AllocBacked s.g.V f o)) :
    ∃ o, s.g.V.heap f = some o ∧ ObjAt A s.g.rd f o ∧ ∃ K, ReleaseSkips s.g.V.heap V'.heap f K ∧
      GRun (OwnStepM A Ψ Q (fun _ => True) hf) env (single f)
      (fun q => o.2.refs.count q) s
      ⟨⟨V', rd', fun q => s.g.held q + o.2.refs.count q - single f q, s.g.L ++ K, s.g.D, s.g.dels,
        s.g.raw, s.g.resv, s.g.marks, s.g.pend⟩, fun q => s.mine q + o.2.refs.count q - single f q, s.mineTok,
        s.hfTok, s.callWin⟩ :=
  let ⟨o, ho, hoa, K, hK, hr⟩ := ReleaseClosure.ownRunIdle (Ψ := Ψ) (env := env) s h hd hl hidle hf1 hex hsh
  ⟨o, ho, hoa, K, hK, hr.ofIdle⟩

/-! ## Over-application: the call and the return -/

/-- **A drop of a reference the call holds, as one own step, its ledger
named**: the entry's, then the drop's skips (`DropSkips`); `OwnStep.decRefRun`
forgets them. The step is the idle call's, to an idle state (the marks kept). -/
theorem OwnStep.decRefRun_skipsIdle {Q : Nat → Prop} {hf : Nat → Nat}
    (s : RunState) {f : Nat} {V' : AllocView} {rd' : ByteReader}
    (hdom : DropPreGlobal A s.g.held s.mine s.g.L s.g.D f s.g.V s.g.rd)
    (hdec : DecRef f s.g.V s.g.rd (.ok (V', rd'))) (hf1 : 1 ≤ s.mine f)
    (hst : ∀ x ox, Q x → s.g.V.heap x = some ox → 0 < ox.1.rc → V'.heap x = s.g.V.heap x)
    (hidle : s.g.CallIdle) :
    ∃ L₂, DropSkips s.g.V.heap V'.heap f L₂ ∧ ∀ {Qm : Nat → Prop}
      {env : (Nat → Nat) → (Nat → Nat) → RunState → RunState → Prop},
      GRun (fun c p s s' => OwnStepM A Ψ Q Qm hf c p s s' ∧ s.g.CallIdle ∧ s'.g.CallIdle) env
        (single f) (fun _ => 0) s
      ⟨⟨V', rd', fun q => s.g.held q - single f q, s.g.L ++ L₂, s.g.D, s.g.dels, s.g.raw, s.g.resv,
        s.g.marks, s.g.pend⟩, fun q => s.mine q - single f q, s.mineTok, s.hfTok, s.callWin⟩ := by
  obtain ⟨L₂, hS, hL₂, hG, -⟩ := hdom.decRef_skips hdec
  refine ⟨L₂, hS, fun {Qm env} => ?_⟩
  have hown : OwnStepM A Ψ Q Qm hf (single f) (fun _ => 0) s
      ⟨⟨V', rd', fun q => s.g.held q + 0 - single f q, s.g.L ++ L₂, s.g.D, s.g.dels,
        s.g.raw, s.g.resv, s.g.marks, s.g.pend⟩, fun q => s.mine q + 0 - single f q, s.mineTok, s.hfTok, s.callWin⟩ :=
    OwnPrimStep.ownStep ⟨⟨.decRef hdom hdec hL₂ hS, rfl, rfl, by simpa [GState.Inv] using hG,
      rfl, rfl, rfl, rfl, rfl⟩, hst, single_le_of_one_le hf1, rfl,
      fun h0 => absurd (h0 f) (by simp), rfl, rfl, hidle⟩
  exact (GRun.own ⟨hown, hidle, hidle⟩ (.done _)).cast (fun _ => rfl) (fun _ => rfl)

/-- `OwnStep.decRefRun_skipsIdle` without the idle states. -/
theorem OwnStep.decRefRun_skips {Q : Nat → Prop} {hf : Nat → Nat}
    (s : RunState) {f : Nat} {V' : AllocView} {rd' : ByteReader}
    (hdom : DropPreGlobal A s.g.held s.mine s.g.L s.g.D f s.g.V s.g.rd)
    (hdec : DecRef f s.g.V s.g.rd (.ok (V', rd'))) (hf1 : 1 ≤ s.mine f)
    (hst : ∀ x ox, Q x → s.g.V.heap x = some ox → 0 < ox.1.rc → V'.heap x = s.g.V.heap x)
    (hidle : s.g.CallIdle) :
    ∃ L₂, DropSkips s.g.V.heap V'.heap f L₂ ∧ ∀ {Qm : Nat → Prop}
      {env : (Nat → Nat) → (Nat → Nat) → RunState → RunState → Prop},
      GRun (OwnStepM A Ψ Q Qm hf) env (single f) (fun _ => 0) s
      ⟨⟨V', rd', fun q => s.g.held q - single f q, s.g.L ++ L₂, s.g.D, s.g.dels, s.g.raw, s.g.resv,
        s.g.marks, s.g.pend⟩, fun q => s.mine q - single f q, s.mineTok, s.hfTok, s.callWin⟩ :=
  let ⟨L₂, hS, h⟩ := OwnStep.decRefRun_skipsIdle (Ψ := Ψ) (Q := Q) (hf := hf) s hdom hdec hf1 hst hidle
  ⟨L₂, hS, fun {Qm env} => (h (Qm := Qm) (env := env)).ofIdle⟩

/-- **`lean_dec_ref` of an object the call holds, as one own step**
(`Prim.decRef`, its deletion included), in the drop's domain over the
global invariant, changing no single-threaded object of `Q`. -/
theorem OwnStep.decRefRun {Q : Nat → Prop} {hf : Nat → Nat}
    {env : (Nat → Nat) → (Nat → Nat) → RunState → RunState → Prop}
    (s : RunState) {f : Nat} {V' : AllocView} {rd' : ByteReader}
    (hdom : DropPreGlobal A s.g.held s.mine s.g.L s.g.D f s.g.V s.g.rd)
    (hdec : DecRef f s.g.V s.g.rd (.ok (V', rd'))) (hf1 : 1 ≤ s.mine f)
    (hst : ∀ x ox, Q x → s.g.V.heap x = some ox → 0 < ox.1.rc → V'.heap x = s.g.V.heap x)
    (hidle : s.g.CallIdle) :
    ∃ L', GRun (OwnStepM A Ψ Q (fun _ => True) hf) env (single f) (fun _ => 0) s
      ⟨⟨V', rd', fun q => s.g.held q - single f q, L', s.g.D, s.g.dels, s.g.raw, s.g.resv, s.g.marks, s.g.pend⟩,
        fun q => s.mine q - single f q, s.mineTok, s.hfTok, s.callWin⟩ :=
  let ⟨_, _, h⟩ := OwnStep.decRefRun_skips (Q := Q) (hf := hf) s hdom hdec hf1 hst hidle
  ⟨_, h⟩

/-- **An exclusive object the call holds retired, as one own step**
(`AllocStep.retire`): its block becomes the call's raw token, the call's
reference to it traded for its references. No ledger entry is from it
(`Discipline.noSrc_of_mine`); every entry about it is a stale one
(`StaleOnly`, a premise); it is not protected (`¬ Q f`). Its own steps are an idle call's, to idle states. -/
theorem OwnStep.retireRunIdle {Q : Nat → Prop} {hf : Nat → Nat} {X : Nat → Prop}
    {env : (Nat → Nat) → (Nat → Nat) → RunState → RunState → Prop}
    (s : RunState) {f : Nat} {o : Obj} (hd : Discipline Q hf s)
    (hl : s.g.V.LaidOff A X s.g.rd) (ht : s.g.TokensOK) (ho : s.g.V.heap f = some o)
    (hrc : o.1.rc = 1)
    (hb : (f, o.extent) ∈ s.g.V.blocks) (hso : StaleOnly s.g.L f) (hf1 : 1 ≤ s.mine f)
    (hQf : ¬ Q f) (hobj : ObjAt A s.g.rd f o) (hidle : s.g.CallIdle) :
    GRun (fun c p u u' => OwnStepM A Ψ Q (fun _ => True) hf c p u u' ∧ u.g.CallIdle ∧ u'.g.CallIdle) env (single f)
      (fun q => o.2.refs.count q) s
      ⟨⟨s.g.V.retire f o.extent, s.g.rd, fun q => s.g.held q + o.2.refs.count q - single f q,
        s.g.L, s.g.D, s.g.dels, (f, o.extent) :: s.g.raw, s.g.resv, s.g.marks, s.g.pend⟩,
        fun q => s.mine q + o.2.refs.count q - single f q,
        fun b => (s.mineTok b ∨ b ∉ s.g.raw ++ s.g.resv) ∧ b ∈ (f, o.extent) :: s.g.raw ++ s.g.resv,
        s.hfTok, s.callWin⟩ := by
  have hnp := (hl.retire ho hb).2
  have hh := hd.held_ge f
  refine .own ⟨.alloc (.retire ho hrc (by omega) hb hso (hd.noSrc_of_mine hf1) rfl rfl rfl rfl rfl
      rfl rfl rfl hobj) (single_le_of_one_le hf1) rfl (fun b hb' _ => ?_) rfl rfl
      (fun x o' h h' => ?_) (fun x o' hq h _ => ?_) rfl hidle rfl, hidle, hidle⟩ (.done _)
  · have hne : b ≠ (f, o.extent) := fun e => by subst e; exact hnp (ht.2.1 _ hb')
    exact ⟨by simp [Ne.symm hne], by simp [AllocView.retire, Ne.symm hne], fun _ _ _ => rfl⟩
  · simp only [AllocView.retire, LeanHeap.erase] at h'
    split at h'
    · cases h'
    · rw [h] at h'; cases h'
  · have hxf : x ≠ f := fun e => hQf (e ▸ hq)
    simp [AllocView.retire, LeanHeap.erase, hxf]

/-- `OwnStep.retireRunIdle` without the idle states. -/
theorem OwnStep.retireRun {Q : Nat → Prop} {hf : Nat → Nat} {X : Nat → Prop}
    {env : (Nat → Nat) → (Nat → Nat) → RunState → RunState → Prop}
    (s : RunState) {f : Nat} {o : Obj} (hd : Discipline Q hf s)
    (hl : s.g.V.LaidOff A X s.g.rd) (ht : s.g.TokensOK) (ho : s.g.V.heap f = some o)
    (hrc : o.1.rc = 1)
    (hb : (f, o.extent) ∈ s.g.V.blocks) (hso : StaleOnly s.g.L f) (hf1 : 1 ≤ s.mine f)
    (hQf : ¬ Q f) (hobj : ObjAt A s.g.rd f o) (hidle : s.g.CallIdle) :
    GRun (OwnStepM A Ψ Q (fun _ => True) hf) env (single f) (fun q => o.2.refs.count q) s
      ⟨⟨s.g.V.retire f o.extent, s.g.rd, fun q => s.g.held q + o.2.refs.count q - single f q,
        s.g.L, s.g.D, s.g.dels, (f, o.extent) :: s.g.raw, s.g.resv, s.g.marks, s.g.pend⟩,
        fun q => s.mine q + o.2.refs.count q - single f q,
        fun b => (s.mineTok b ∨ b ∉ s.g.raw ++ s.g.resv) ∧ b ∈ (f, o.extent) :: s.g.raw ++ s.g.resv,
        s.hfTok, s.callWin⟩ :=
  (OwnStep.retireRunIdle (Ψ := Ψ) (env := env) s hd hl ht ho hrc hb hso hf1 hQf hobj hidle).ofIdle

/-- The skips `OverCall` of `f` records from the heap `H` to `H'`,
exactly what its own steps' ledger gains (`OverCall.ownRun`): through
`lean_apply_m` the release's (`ReleaseSkips`); through `apply_oversat`,
for an exclusive `f`, retired, none, and for a shared one the
increments' of its references in order (`incEachList`). -/
def OverSkips (rf : Bool) (H H' : LeanHeap) (f : Nat) (K : List InFlight) : Prop :=
  if rf then ReleaseSkips H H' f K
  else ∃ o, H f = some o ∧ K = if o.1.rc = 1 then [] else incEachList H o.2.refs

/-- **`OverCall` as the call's own steps**, from a state of the
discipline in which the call holds the closure `f`: through
`lean_apply_m`, its release (`ReleaseClosure.ownRun`); through
`apply_oversat`, an exclusive `f` retired (`OwnStep.retireRun`, its
block the call's new raw token), a shared one's fixed arguments
incremented (`OwnStep.incEachRun`). The call consumes its reference to
`f` but for a shared `f` through `apply_oversat` (dropped after the
call, `OverReturn.ownRun`), and gains the fixed arguments' references.
Its domains are derived as `ReleaseClosure.ownRun`'s, the rest asked at
the start; through `apply_oversat` an exclusive `f`'s retired block is
the call's token (`mt (f, n)`).
The state is laid out (`RunState.Laid`): the closure, which the call
holds, is visible and off the deletion list, so encoded in the bytes,
and the arm its ghost count selects is the one `lean_is_exclusive`
reads. Its own steps are an idle call's, to idle states. -/
theorem OverCall.ownRunIdle {Q : Nat → Prop} {hf : Nat → Nat}
    {env : (Nat → Nat) → (Nat → Nat) → RunState → RunState → Prop}
    (s : RunState) {rf : Bool} {f : Nat} {hdr : ObjHdr} {fn ar : Nat} {fixed : List Nat} {n : Nat}
    {V₀ : AllocView} {rd₀ : ByteReader}
    (h : OverCall rf f hdr fn ar fixed n s.g.V s.g.rd V₀ rd₀)
    (ho : s.g.V.heap f = some (hdr, .closure fn ar fixed))
    (hd : Discipline Q hf s) (hf1 : 1 ≤ s.mine f)
    (hl : s.Laid A hf) (ht : s.g.TokensOK) (hidle : s.g.CallIdle)
    (hQf : hdr.rc = 1 → ¬ Q f)
    (hex : hdr.rc = 1 → StaleOnly s.g.L f ∧
      (rf = true → AllocBacked s.g.V f (hdr, .closure fn ar fixed)))
    (hws : hdr.rc ≠ 1 → ∀ w ∈ (ObjBody.closure fn ar fixed).refs,
      Q w → ∀ ow, s.g.V.heap w = some ow → ow.1.rc ≤ 0)
    (hdrop : rf = true → hdr.rc ≠ 1 → (Q f → hdr.rc ≤ 0) ∧
      (DropExhausts (s.g.V.heap.incEach (ObjBody.closure fn ar fixed).refs) f f →
        AllocBacked s.g.V f (hdr, .closure fn ar fixed))) :
    ∃ (c : Nat → Nat) (L' : List InFlight) (raw' : List (Nat × Nat)) (mt : Nat × Nat → Prop),
      (c = if rf = true ∨ hdr.rc = 1 then single f else fun _ => 0) ∧
      (∃ K, L' = s.g.L ++ K ∧ OverSkips rf s.g.V.heap V₀.heap f K ∧
        (rf = false → UntrackedSkips V₀.heap K)) ∧
      ((¬ (rf = false ∧ hdr.rc = 1) ∧ raw' = s.g.raw ∧ mt = s.mineTok) ∨
        (rf = false ∧ hdr.rc = 1 ∧ raw' = (f, n) :: s.g.raw ∧
          mt = fun b => (s.mineTok b ∨ b ∉ s.g.raw ++ s.g.resv) ∧ b ∈ (f, n) :: s.g.raw ++ s.g.resv)) ∧
      (rf = false → hdr.rc = 1 → mt (f, n)) ∧
      GRun (fun c p u u' => OwnStepM A Ψ Q (fun _ => True) hf c p u u' ∧ u.g.CallIdle ∧ u'.g.CallIdle) env c
        (fun q => (ObjBody.closure fn ar fixed).refs.count q) s
        ⟨⟨V₀, rd₀, fun q => s.g.held q + (ObjBody.closure fn ar fixed).refs.count q - c q, L',
          s.g.D, s.g.dels, raw', s.g.resv, s.g.marks, s.g.pend⟩,
          fun q => s.mine q + (ObjBody.closure fn ar fixed).refs.count q - c q, mt, s.hfTok, s.callWin⟩ := by
  unfold OverCall at h
  cases rf with
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨o, ho', -, K, hK, hrun⟩ := ReleaseClosure.ownRunIdle (Q := Q) (hf := hf) (env := env) s h hd hl
      hidle hf1
      (fun o ho' h1 => by
        rw [ho] at ho'; cases ho'
        exact ⟨(hex h1).1, (hex h1).2 rfl, hQf h1⟩)
      (fun o ho' h1 => by
        rw [ho] at ho'; cases ho'
        exact ⟨hws h1, hdrop rfl h1⟩)
    rw [ho] at ho'; cases ho'
    exact ⟨single f, s.g.L ++ K, s.g.raw, s.mineTok, by simp, ⟨K, rfl, hK, fun h => by cases h⟩,
      .inl ⟨fun h => (nomatch h.1), rfl, rfl⟩,
      (fun h => by cases h), hrun⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    by_cases h1 : hdr.rc = 1
    · rw [iteT h1] at h
      obtain ⟨hb, rfl, rfl, rfl⟩ := h
      have hnp := (AllocView.LaidOff.retire hl ho hb).2
      exact ⟨single f, s.g.L, _, _, by simp [h1],
        ⟨[], by simp, ⟨_, ho, by simp [h1]⟩, fun _ => UntrackedSkips.nil _⟩, .inr ⟨rfl, h1, rfl, rfl⟩,
        fun _ _ => ⟨.inr fun hm => hnp (ht.2.1 _ hm), List.mem_cons_self⟩,
        OwnStep.retireRunIdle s hd hl ht ho h1 hb (hex h1).1 hf1 (hQf h1) (hd.objAt_of_mine hl hf1 ho)
          hidle⟩
    · rw [iteF h1] at h
      obtain ⟨K, hKe, hK, -, hrun⟩ := OwnStep.incEachRunIdle (Q := Q) (hf := hf) (env := env) _ s h hd.inv
        hidle
        fun w hw => by
          obtain ⟨hwD, hcw, hca, hacc⟩ := hd.incDomain hl hf1 ho hw
          exact ⟨hwD, hcw, hca, hacc, hws h1 w hw⟩
      exact ⟨fun _ => 0, s.g.L ++ K, s.g.raw, s.mineTok, by simp [h1],
        ⟨K, rfl, ⟨_, ho, by simp [h1, hKe]⟩, fun _ => hK⟩,
        .inl ⟨fun h => h1 h.2, rfl, rfl⟩,
        fun _ h => absurd h h1, hrun⟩

/-- `OverCall.ownRunIdle` without the idle states. -/
theorem OverCall.ownRun {Q : Nat → Prop} {hf : Nat → Nat}
    {env : (Nat → Nat) → (Nat → Nat) → RunState → RunState → Prop}
    (s : RunState) {rf : Bool} {f : Nat} {hdr : ObjHdr} {fn ar : Nat} {fixed : List Nat} {n : Nat}
    {V₀ : AllocView} {rd₀ : ByteReader}
    (h : OverCall rf f hdr fn ar fixed n s.g.V s.g.rd V₀ rd₀)
    (ho : s.g.V.heap f = some (hdr, .closure fn ar fixed))
    (hd : Discipline Q hf s) (hf1 : 1 ≤ s.mine f)
    (hl : s.Laid A hf) (ht : s.g.TokensOK) (hidle : s.g.CallIdle)
    (hQf : hdr.rc = 1 → ¬ Q f)
    (hex : hdr.rc = 1 → StaleOnly s.g.L f ∧
      (rf = true → AllocBacked s.g.V f (hdr, .closure fn ar fixed)))
    (hws : hdr.rc ≠ 1 → ∀ w ∈ (ObjBody.closure fn ar fixed).refs,
      Q w → ∀ ow, s.g.V.heap w = some ow → ow.1.rc ≤ 0)
    (hdrop : rf = true → hdr.rc ≠ 1 → (Q f → hdr.rc ≤ 0) ∧
      (DropExhausts (s.g.V.heap.incEach (ObjBody.closure fn ar fixed).refs) f f →
        AllocBacked s.g.V f (hdr, .closure fn ar fixed))) :
    ∃ (c : Nat → Nat) (L' : List InFlight) (raw' : List (Nat × Nat)) (mt : Nat × Nat → Prop),
      (c = if rf = true ∨ hdr.rc = 1 then single f else fun _ => 0) ∧
      (∃ K, L' = s.g.L ++ K ∧ OverSkips rf s.g.V.heap V₀.heap f K ∧
        (rf = false → UntrackedSkips V₀.heap K)) ∧
      ((¬ (rf = false ∧ hdr.rc = 1) ∧ raw' = s.g.raw ∧ mt = s.mineTok) ∨
        (rf = false ∧ hdr.rc = 1 ∧ raw' = (f, n) :: s.g.raw ∧
          mt = fun b => (s.mineTok b ∨ b ∉ s.g.raw ++ s.g.resv) ∧ b ∈ (f, n) :: s.g.raw ++ s.g.resv)) ∧
      (rf = false → hdr.rc = 1 → mt (f, n)) ∧
      GRun (OwnStepM A Ψ Q (fun _ => True) hf) env c (fun q => (ObjBody.closure fn ar fixed).refs.count q) s
        ⟨⟨V₀, rd₀, fun q => s.g.held q + (ObjBody.closure fn ar fixed).refs.count q - c q, L',
          s.g.D, s.g.dels, raw', s.g.resv, s.g.marks, s.g.pend⟩,
          fun q => s.mine q + (ObjBody.closure fn ar fixed).refs.count q - c q, mt, s.hfTok, s.callWin⟩ :=
  let ⟨c, L', raw', mt, hc, hK, hr, hm, h⟩ := OverCall.ownRunIdle (Ψ := Ψ) (env := env) s h ho hd hf1 hl ht hidle hQf hex hws hdrop
  ⟨c, L', raw', mt, hc, hK, hr, hm, h.ofIdle⟩

/-- **`OverReturn` as the call's own steps**: nothing through
`lean_apply_m`; through `apply_oversat`, an exclusive `f`'s retired block
freed (`AllocStep.free`, the call's token, `OverCall.ownRun`'s), a shared
`f` dropped (`OwnStep.decRefRun_skips`), the ledger the entry's and,
for the drop, its skips (`DropSkips`). For the runtime's reading,
`lean_free_object` reading the closure's tag and size, `rd₀` must be the
bytes at `OverCall`'s retirement (where the closure was encoded,
`AllocStep.retire`'s `ObjAt`): this lemma takes any token of the
call's with the bytes `rd₀` names, and links to no `OverCall`. Its own steps are an idle call's, to idle states. -/
theorem OverReturn.ownRunIdle {Q : Nat → Prop} {hf : Nat → Nat}
    {env : (Nat → Nat) → (Nat → Nat) → RunState → RunState → Prop}
    (s : RunState) {rf : Bool} {f : Nat} {hdr : ObjHdr} {n : Nat} {rd₀ : ByteReader}
    {V' : AllocView} {rd' : ByteReader}
    (h : OverReturn rf f hdr n rd₀ s.g.V s.g.rd V' rd')
    (hl : s.Laid A hf) (ht : s.g.TokensOK) (hidle : s.g.CallIdle)
    (htok : rf = false → hdr.rc = 1 → s.mineTok (f, n))
    (hsh : rf = false → hdr.rc ≠ 1 → 1 ≤ s.mine f ∧
      DropPreGlobal A s.g.held s.mine s.g.L s.g.D f s.g.V s.g.rd ∧
      ∀ x ox, Q x → s.g.V.heap x = some ox → 0 < ox.1.rc → V'.heap x = s.g.V.heap x) :
    ∃ (c : Nat → Nat) (L' : List InFlight) (raw' resv' : List (Nat × Nat)) (mt : Nat × Nat → Prop),
      (c = if rf = false ∧ hdr.rc ≠ 1 then single f else fun _ => 0) ∧
      ((¬ (rf = false ∧ hdr.rc = 1) ∧ raw' = s.g.raw ∧ resv' = s.g.resv ∧ mt = s.mineTok) ∨
        (rf = false ∧ hdr.rc = 1 ∧ raw' = s.g.raw.erase (f, n) ∧ resv' = s.g.resv.erase (f, n) ∧
          mt = fun b => (s.mineTok b ∨ b ∉ s.g.raw ++ s.g.resv) ∧ b ∈ raw' ++ resv')) ∧
      (rf = false ∧ hdr.rc ≠ 1 → ∃ L₂, L' = s.g.L ++ L₂ ∧ DropSkips s.g.V.heap V'.heap f L₂) ∧
      (¬ (rf = false ∧ hdr.rc ≠ 1) → L' = s.g.L) ∧
      GRun (fun c p u u' => OwnStepM A Ψ Q (fun _ => True) hf c p u u' ∧ u.g.CallIdle ∧ u'.g.CallIdle) env c (fun _ => 0) s
        ⟨⟨V', rd', fun q => s.g.held q - c q, L', s.g.D, s.g.dels, raw', resv', s.g.marks, s.g.pend⟩,
          fun q => s.mine q - c q, mt, s.hfTok, s.callWin⟩ := by
  unfold OverReturn at h
  cases rf with
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨fun _ => 0, s.g.L, s.g.raw, s.g.resv, s.mineTok, by simp,
      .inl ⟨fun h => (nomatch h.1), rfl, rfl, rfl⟩,
      fun h => (nomatch h.1), fun _ => rfl, (GRun.done s).cast (fun _ => rfl) (fun _ => rfl)⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    by_cases h1 : hdr.rc = 1
    · rw [iteT h1] at h
      obtain ⟨hp, -, rfl, hw⟩ := h
      have hm := htok rfl h1
      have hrr := ht.2.2.2 _ hp
      have hpend := hl.2.2.1
      refine ⟨fun _ => 0, s.g.L, _, _, _, by simp [h1], .inr ⟨rfl, h1, rfl, rfl, rfl⟩,
        fun h => absurd h1 h.2, fun _ => rfl, .own ⟨.alloc (.free (List.mem_append.mp hrr) hp rfl hw rfl rfl rfl rfl rfl rfl)
          (fun _ => Nat.zero_le _) rfl (fun b hb hnm => ?_) rfl rfl
          (fun x o h h' => by simp only at h'; rw [h] at h'; cases h') (fun _ _ _ _ _ => rfl) rfl
          hidle rfl, hidle, hidle⟩ (.done _)⟩
      have hne : b ≠ (f, n) := fun e => hnm (e ▸ hm)
      refine ⟨by simp [List.count_append, List.count_erase, Ne.symm hne], by
        simp [List.count_erase, Ne.symm hne], fun x h1 h2 => hw x ?_⟩
      have hbp := ht.2.1 b hb
      rcases (hpend (f, n) hp).2.2.2 b hbp hne with e | e
      · exact .inr (by simp only at e h1 ⊢; omega)
      · exact .inl (by simp only at e h2 ⊢; omega)
    · rw [iteF h1] at h
      obtain ⟨hf1, hdom, hst⟩ := hsh rfl h1
      obtain ⟨L₂, hS, hrun⟩ := OwnStep.decRefRun_skipsIdle (Q := Q) (hf := hf) s hdom h hf1 hst hidle
      exact ⟨single f, _, s.g.raw, s.g.resv, s.mineTok, by simp [h1], .inl ⟨fun h => h1 h.2, rfl, rfl, rfl⟩,
        fun _ => ⟨L₂, rfl, hS⟩, fun h => absurd ⟨rfl, h1⟩ h, hrun.cast (fun _ => rfl) (fun _ => rfl)⟩

/-- `OverReturn.ownRunIdle` without the idle states. -/
theorem OverReturn.ownRun {Q : Nat → Prop} {hf : Nat → Nat}
    {env : (Nat → Nat) → (Nat → Nat) → RunState → RunState → Prop}
    (s : RunState) {rf : Bool} {f : Nat} {hdr : ObjHdr} {n : Nat} {rd₀ : ByteReader}
    {V' : AllocView} {rd' : ByteReader}
    (h : OverReturn rf f hdr n rd₀ s.g.V s.g.rd V' rd')
    (hl : s.Laid A hf) (ht : s.g.TokensOK) (hidle : s.g.CallIdle)
    (htok : rf = false → hdr.rc = 1 → s.mineTok (f, n))
    (hsh : rf = false → hdr.rc ≠ 1 → 1 ≤ s.mine f ∧
      DropPreGlobal A s.g.held s.mine s.g.L s.g.D f s.g.V s.g.rd ∧
      ∀ x ox, Q x → s.g.V.heap x = some ox → 0 < ox.1.rc → V'.heap x = s.g.V.heap x) :
    ∃ (c : Nat → Nat) (L' : List InFlight) (raw' resv' : List (Nat × Nat)) (mt : Nat × Nat → Prop),
      (c = if rf = false ∧ hdr.rc ≠ 1 then single f else fun _ => 0) ∧
      ((¬ (rf = false ∧ hdr.rc = 1) ∧ raw' = s.g.raw ∧ resv' = s.g.resv ∧ mt = s.mineTok) ∨
        (rf = false ∧ hdr.rc = 1 ∧ raw' = s.g.raw.erase (f, n) ∧ resv' = s.g.resv.erase (f, n) ∧
          mt = fun b => (s.mineTok b ∨ b ∉ s.g.raw ++ s.g.resv) ∧ b ∈ raw' ++ resv')) ∧
      (rf = false ∧ hdr.rc ≠ 1 → ∃ L₂, L' = s.g.L ++ L₂ ∧ DropSkips s.g.V.heap V'.heap f L₂) ∧
      (¬ (rf = false ∧ hdr.rc ≠ 1) → L' = s.g.L) ∧
      GRun (OwnStepM A Ψ Q (fun _ => True) hf) env c (fun _ => 0) s
        ⟨⟨V', rd', fun q => s.g.held q - c q, L', s.g.D, s.g.dels, raw', resv', s.g.marks, s.g.pend⟩,
          fun q => s.mine q - c q, mt, s.hfTok, s.callWin⟩ :=
  let ⟨c, L', raw', resv', mt, hc, hr, hL, hL', h⟩ := OverReturn.ownRunIdle (Ψ := Ψ) (Q := Q) (env := env) s h hl ht hidle htok hsh
  ⟨c, L', raw', resv', mt, hc, hr, hL, hL', h.ofIdle⟩

/-! ## Composing runs of the call's own steps -/

/-- A run's end state with pointwise equal counts. -/
theorem GRun.congrEnd {own env : (Nat → Nat) → (Nat → Nat) → RunState → RunState → Prop}
    {c p : Nat → Nat} {s : RunState} {V : AllocView} {rd : ByteReader} {held held' mine mine' : Nat → Nat}
    {L : List InFlight} {D : List Nat} {dels : List DelRun} {raw resv : List (Nat × Nat)}
    {marks : List Marking} {pend : List PendingOp} {mt ht : Nat × Nat → Prop} {cw : Option Nat}
    (h : GRun own env c p s ⟨⟨V, rd, held, L, D, dels, raw, resv, marks, pend⟩, mine, mt, ht, cw⟩)
    (hh : ∀ q, held q = held' q) (hm : ∀ q, mine q = mine' q) :
    GRun own env c p s ⟨⟨V, rd, held', L, D, dels, raw, resv, marks, pend⟩, mine', mt, ht, cw⟩ := by
  rw [← funext hh, ← funext hm]; exact h

/-- **Along a run of the call's own steps**, from a state of the
discipline laid out with well-formed tokens: the discipline, the layout
and the tokens hold at its end, every object at least a header long. -/
theorem GRun.ownFacts {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : GRun (OwnStep A Ψ Q hf) (fun _ _ _ _ => False) c p s s') (hd : Discipline Q hf s)
    (hl : s.Laid A hf) (ht : s.g.TokensOK) :
    Discipline Q hf s' ∧ s'.Laid A hf ∧ s'.g.TokensOK ∧
      ∀ x o, s'.g.V.heap x = some o → 8 ≤ o.extent := by
  have h' : GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) c p s s' := h.ofOwn
  have hl' := h'.laid hd hl
  exact ⟨(h'.call hd).1, hl', h'.tokens hd hl ht, fun x o hx => (hl'.1.ok hx).2⟩

/-! ## Decimal literals -/

/-- **`DecodeDecimalLit` as the call's own steps**, from a state of the
discipline laid out with well-formed tokens, in which the call holds the
string `a`: for no literal, `a` dropped (`OwnStep.decRefRun`); for one,
scratch storage written (`Prim.scratch`), `a` dropped, the value's number
(`BigResult.ownRun`, a fresh one) and a fresh `some` constructor holding
it (`NewObj.ownRun`, the value's reference moved into its slot, `k`).
The drop's domain is derived at the bytes after the scratch storage
(`Discipline.dropPreGlobal`): a string has no references, so the drop
exhausts and touches only it (`DropExhausts.eq_of_refs_nil`), and what
is asked at the start is about the string alone: if the drop can
exhaust it, that it is allocator-backed (`hfr`), and that it is not a
single-threaded protected object (`hQa`); the drop's ledger half is the
discipline's (`Discipline.dropPreGlobal`). The allocator's bounds are asked of the blocks the call
allocates, which the end view names: the result cell `r`
(`V'.heap r = some (ctorObj 1 [w])`, its extent bound derived) and, for
a big value, the number `w` it holds; for no literal (`r = box 0`, no
object) the premise is vacuous. -/
theorem DecodeDecimalLit.ownRun {Q : Nat → Prop} {hf : Nat → Nat}
    {env : (Nat → Nat) → (Nat → Nat) → RunState → RunState → Prop} {E : RuntimeEnv A}
    (s : RunState) {a r : Nat} {V' : AllocView} {rd' : ByteReader}
    (h : DecodeDecimalLit E a s.g.V s.g.rd (.ok (r, V', rd')))
    (hE : ∀ w, V'.heap r = some (ctorObj 1 [w]) → Packable r ∧
      (¬ IsScalar w → ∀ ow, V'.heap w = some ow → Packable w ∧ ow.extent ≤ mallocMax))
    (hd : Discipline Q hf s) (hl : s.Laid A hf) (ht : s.g.TokensOK) (hidle : s.g.CallIdle)
    (ha1 : 1 ≤ s.mine a)
    (hfr : ∀ o, s.g.V.heap a = some o → DropExhausts s.g.V.heap a a → AllocBacked s.g.V a o)
    (hQa : Q a → ∀ o, s.g.V.heap a = some o → o.1.rc ≤ 0) :
    ∃ (k : Nat → Nat) (L' : List InFlight) (mt : Nat × Nat → Prop),
      (∀ b, mt b → s.mineTok b) ∧ (∀ b, s.mineTok b → b ∈ s.g.raw ++ s.g.resv → mt b) ∧
      GRun (OwnStepM A Ψ Q (fun _ => True) hf) env (fun q => single a q + k q)
        (fun q => k q + if IsScalar r then 0 else single r q) s
        ⟨⟨V', rd', fun q => s.g.held q + (if IsScalar r then 0 else single r q) - single a q, L',
          s.g.D, s.g.dels, s.g.raw, s.g.resv, s.g.marks, s.g.pend⟩,
          fun q => s.mine q + (if IsScalar r then 0 else single r q) - single a q, mt, s.hfTok, s.callWin⟩ := by
  have hca := single_le_of_one_le ha1
  have hha : ∀ q, single a q ≤ s.g.held q := fun q => by have := hd.held_ge q; have := hca q; omega
  obtain ⟨str, hstr, hm⟩ := h
  -- the string has no references: its drop exhausts and touches only it
  obtain ⟨-, hdra, cap, hoa, -⟩ := hstr
  have hroot : ∀ {c}, DropExhausts s.g.V.heap a c → c = a := fun hc =>
    DropExhausts.eq_of_refs_nil hoa (by simp [ObjBody.refs, ObjBody.fields]) hc
  have hfr' : ∀ c, DropExhausts s.g.V.heap a c → ∀ o, s.g.V.heap c = some o →
      AllocBacked s.g.V c o ∧ (c ≠ a → Packable c) ∧ ∀ size fs, o.2 ≠ .sealed .task size fs :=
    fun c hc o ho => by
      obtain rfl := hroot hc
      exact ⟨hfr o ho hc, fun h => absurd rfl h, fun _ _ h => by rw [hoa] at ho; cases ho; cases h⟩
  have hst : ∀ rd₀ V₁ rd₁, DecRef a s.g.V rd₀ (.ok (V₁, rd₁)) →
      ∀ x ox, Q x → s.g.V.heap x = some ox → 0 < ox.1.rc → V₁.heap x = s.g.V.heap x :=
    fun _ _ _ hdec x ox hq hx hpos => DecRef.heap_eq_of_not_touches hdec (by
      rintro (e | ⟨b, ob, hb, hob, hm⟩)
      · rw [e] at hq hx; have := hQa hq ox hx; omega
      · obtain rfl := hroot hb
        rw [hoa] at hob; cases hob; simp [ObjBody.refs, ObjBody.fields] at hm)
  split at hm
  · obtain ⟨rfl, hdec⟩ := hm
    have hdom := hd.dropPreGlobal hl ha1 hfr'
    obtain ⟨L', hrun⟩ := OwnStep.decRefRun (Q := Q) (hf := hf) (env := env) s hdom hdec ha1
      (hst _ _ _ hdec) hidle
    refine ⟨fun _ => 0, L', s.mineTok, fun _ => id, fun _ h _ => h, ?_⟩
    exact (hrun.cast (fun _ => rfl) (fun q => by simp [box_isScalar])).congrEnd
      (fun q => by simp [box_isScalar]) (fun q => by simp [box_isScalar])
  · rename_i n _
    obtain ⟨rd₀, V₁, rd₁, hsc, hdec, w, V₂, rd₂, hres, hobj⟩ := hm
    have hrs : ¬ IsScalar r := by have := hobj.1.2.2.1.2.1; unfold IsScalar; omega
    have hV'r : V'.heap r = some (ctorObj 1 [w]) := by
      obtain ⟨-, -, -, -, -, hV'⟩ := hobj; rw [hV']; simp [AllocView.addObj, LeanHeap.set]
    obtain ⟨hEr, hEw⟩ := hE w hV'r
    have hmxr : (ctorObj 1 [w]).extent ≤ mallocMax := by
      simp [ctorObj, Obj.extent, ctorSize, align8, mallocMax, Layout.ctorObjsOff]
    let s₁ : RunState := { s with g := { s.g with rd := rd₀ } }
    have r₁ : GRun (OwnStepM A Ψ Q (fun _ => True) hf) (fun _ _ _ _ => False) (fun _ => 0) (fun _ => 0) s s₁ :=
      (GRun.own (OwnStep.scratch s hd.inv hidle hsc) (.done _)).cast (fun _ => rfl) (fun _ => rfl)
    obtain ⟨hd₁, hl₁, ht₁, -⟩ := r₁.anyM.ownFacts hd hl ht
    have hdom := hd₁.dropPreGlobal hl₁ ha1 hfr'
    obtain ⟨L₂, r₂⟩ := OwnStep.decRefRun (Ψ := Ψ) (Q := Q) (hf := hf) (env := fun _ _ _ _ => False) s₁
      hdom hdec ha1 (hst _ _ _ hdec) hidle
    let s₂ : RunState := ⟨⟨V₁, rd₁, fun q => s.g.held q - single a q, L₂, s.g.D, s.g.dels, s.g.raw,
      s.g.resv, s.g.marks, s.g.pend⟩, fun q => s.mine q - single a q, s.mineTok, s.hfTok, s.callWin⟩
    obtain ⟨hd₂, hl₂, ht₂, hext₂⟩ := r₂.anyM (Ψ := Ψ).ownFacts (Ψ := Ψ) hd₁ hl₁ ht₁
    obtain ⟨p, L₃, mt₃, hsm, hbg, hmt₁, hmt₂, r₃⟩ := BigResult.ownRun (Ψ := Ψ) (Q := Q) (hf := hf)
      (env := fun _ _ _ _ => False) (share := []) s₂ hres
      (fun hnb o hwo => by
        obtain ⟨-, other, cap, -, hfbw, -, -, -, hobjw, hV₂⟩ := hnb
        have h8 : 8 ≤ o.extent := by
          rw [hV₂] at hwo; simp [AllocView.addObj, LeanHeap.set] at hwo; subst hwo
          exact Obj.extent_ge hobjw.2.1
        have hwr : w ≠ r := fun e => by
          subst e; have := hobj.1.2.2.2.1 w o hwo; have := hobj.1.1; omega
        have hws : ¬ IsScalar w := by have := hfbw.2.2.1.2.1; unfold IsScalar; omega
        refine hEw hws o ?_
        obtain ⟨-, -, -, -, -, hV'⟩ := hobj; rw [hV']; simpa [AllocView.addObj, LeanHeap.set, hwr] using hwo)
      hd₂.inv hidle ht₂ hext₂
      (fun h => absurd h.1 (by simp))
    let s₃ : RunState := ⟨⟨V₂, rd₂, fun q => s₂.g.held q + p q, L₃, s.g.D, s.g.dels, s.g.raw,
      s.g.resv, s.g.marks, s.g.pend⟩, fun q => s₂.mine q + p q, mt₃, s.hfTok, s.callWin⟩
    obtain ⟨hd₃, -, ht₃, hext₃⟩ := r₃.anyM (Ψ := Ψ).ownFacts (Ψ := Ψ) hd₂ hl₂ ht₂
    have hrefs : ∀ c, (ctorObj 1 [w]).2.refs.count c = if IsScalar w then 0 else single w c :=
      fun c => by
        by_cases hw : IsScalar w
        · simp [ctorObj, ObjBody.refs, ObjBody.fields, hw]
        · simp only [ctorObj, ObjBody.refs, ObjBody.fields, hw, ite_false]
          simp [hw, count_singleton_single]
    have hpw : ∀ q, p q = if IsScalar w then 0 else single w q := fun q => by
      by_cases hs : SmallNat n
      · obtain ⟨rfl, rfl⟩ := hsm hs; simp [box_isScalar]
      · rw [hbg hs]
        have hw : ¬ IsScalar w := fun hw => by
          have hres' := hres
          simp only [NatResultFrom, BigResult, hs, ↓reduceIte] at hres'
          rcases hres' with ⟨-, _, _, -, hfb, -⟩ | hsh
          · have := hfb.2.2.1.2.1; unfold IsScalar at hw; omega
          · exact absurd hsh.1 (by simp)
        simp [hw]
    have hrn : V₂.heap r = none := hobj.1.heap_none hext₃
    obtain ⟨mt₄, hmt₄, r₄⟩ := NewObj.ownRun (Q := Q) (hf := hf) (env := fun _ _ _ _ => False) s₃
      hobj hEr hmxr hd₃.inv hidle ht₃ hext₃
      (fun objs sc ho x h1 h2 => by
        simp only [ctorObj, Obj.extent, ObjBody.ctor.injEq] at ho h2
        obtain ⟨rfl, rfl⟩ := ho
        simp [Layout.ctorObjsOff, align8] at h1 h2; omega)
      rfl trivial
      (fun q => by
        rw [hrefs]; show _ ≤ s.mine q - single a q + p q; rw [hpw]; split <;> omega)
      (fun q => by
        rw [hrefs]; show _ ≤ s.g.held q - single a q + p q; rw [hpw]; split <;> omega)
    refine ⟨fun q => if IsScalar w then 0 else single w q, L₃, mt₄,
      fun b hb => hmt₁ b ((hmt₄ b).1 hb).1, fun b hb hr => (hmt₄ b).2 ⟨hmt₂ b hb hr, hr⟩, ?_⟩
    have := (r₁.append (r₂.append (r₃.append r₄))).ofOwn (env := env)
    refine (this.cast (fun q => ?_) (fun q => ?_)).congrEnd (fun q => ?_) (fun q => ?_)
    · rw [hrefs]; simp
    · rw [hpw]; simp [hrs]
    · show s.g.held q - single a q + p q + single r q - _ = _
      rw [hrefs, hpw]; have := hha q; simp only [hrs, ite_false]; split <;> omega
    · show s.mine q - single a q + p q + single r q - _ = _
      rw [hrefs, hpw]; have := hca q; simp only [hrs, ite_false]; split <;> omega

/-! ## A fresh block pending through a release

`fix_args` allocates its closure's block, writes it, releases `f`, and
only then returns the closure: the release runs while the block is
pending, not yet an object. The contract states the release on the view
with the closure added (`V.addObj r o`); on a view where its block is
pending instead, the release is the same, provided no object the drop
can exhaust refers to `r` (the deletion loop then never reaches `r`). -/

theorem decChildren_congr {r : Nat} : ∀ (cs : List Nat) (cnt cnt' : Nat → Int) (todo : List Nat),
    r ∉ cs → (∀ x, x ≠ r → cnt x = cnt' x) →
    (decChildren cnt todo cs).2 = (decChildren cnt' todo cs).2 ∧
      (∀ x, x ≠ r → (decChildren cnt todo cs).1 x = (decChildren cnt' todo cs).1 x) ∧
      (r ∉ todo → r ∉ (decChildren cnt todo cs).2)
  | [], _, _, _, _, h => ⟨rfl, h, id⟩
  | c :: cs, cnt, cnt', todo, hr, h => by
    have hc : c ≠ r := fun e => hr (e ▸ List.mem_cons_self)
    have hr' : r ∉ cs := fun hm => hr (List.mem_cons_of_mem _ hm)
    simp only [decChildren, h c hc]
    cases hd : decRef (cnt' c) with
    | some v =>
      exact decChildren_congr cs _ _ todo hr' fun x hx => by
        split
        · rfl
        · exact h x hx
    | none =>
      have := decChildren_congr cs cnt cnt' (c :: todo) hr' h
      exact ⟨this.1, this.2.1, fun ht => this.2.2 (by simp [Ne.symm hc, ht])⟩

/-- The deletion loop with an object `R` added at an address `r` no
freed object refers to, and that the loop does not start at, frees the
same objects. -/
theorem delLoop_set {H : LeanHeap} {r : Nat} {R : Obj} (hr : H r = none) :
    ∀ (fuel : Nat) (cnt cnt' : Nat → Int) (o : Nat) (todo F : List Nat),
      (∀ x, x ≠ r → cnt x = cnt' x) → o ≠ r → r ∉ todo →
      (∀ c ∈ F, ∀ oc, H c = some oc → r ∉ oc.2.refs) →
      delLoop (H.set r R) fuel cnt o todo = some F → delLoop H fuel cnt' o todo = some F
  | 0, _, _, _, _, _, _, _, _, _, h => by simp [delLoop] at h
  | fuel + 1, cnt, cnt', o, todo, F, hc, ho, ht, hF, h => by
    have hset : (H.set r R) o = H o := by simp [LeanHeap.set, ho]
    simp only [delLoop, hset] at h ⊢
    cases hob : H o with
    | none => simp [hob] at h
    | some ob =>
      simp only [hob, bind, Option.bind] at h ⊢
      have hoF : o ∈ F := by
        split at h
        · cases h; exact List.mem_cons_self
        · obtain ⟨F', -, rfl⟩ := Option.map_eq_some_iff.mp h; exact List.mem_cons_self
      have hrd : r ∉ delRefs ob.2 := by
        have := hF o hoF ob hob
        unfold delRefs; split <;> simpa using this
      obtain ⟨e2, e1, e3⟩ := decChildren_congr (delRefs ob.2) cnt cnt' todo hrd hc
      have ht' := e3 ht
      generalize decChildren cnt todo (delRefs ob.2) = d at h e1 e2 ht'
      generalize decChildren cnt' todo (delRefs ob.2) = d' at e1 e2 ⊢
      obtain ⟨k, l⟩ := d
      obtain ⟨k', l'⟩ := d'
      simp only at e1 e2 ht' h ⊢
      subst e2
      cases l with
      | nil => exact h
      | cons o' rest =>
        simp only at h ⊢
        obtain ⟨F', hF', rfl⟩ := Option.map_eq_some_iff.mp h
        have ho' : o' ≠ r := fun e => ht' (e ▸ List.mem_cons_self)
        have hrest : r ∉ rest := fun hm => ht' (List.mem_cons_of_mem _ hm)
        rw [delLoop_set hr fuel k k' o' rest F' e1 ho' hrest
          (fun c hc => hF c (List.mem_cons_of_mem _ hc)) hF']
        rfl

theorem edgesFrom_set_off {H : LeanHeap} {S : List Nat} {r : Nat} {R : Obj} (hS : ∀ b ∈ S, b ≠ r)
    (c : Nat) : edgesFrom (H.set r R) S c = edgesFrom H S c :=
  edgesFrom_congr (fun b hb => by simp [LeanHeap.set, hS b hb]) c

/-- What a drop can exhaust with an object `R` at count 1 added at an
address `r` that no object the drop can exhaust without it refers to:
the same objects, never `r`. -/
theorem DropExhausts.of_set {H : LeanHeap} {a r : Nat} {R : Obj} (hr : H r = none)
    (hR : R.1.rc = 1) (hra : r ≠ a)
    (hno : ∀ b, DropExhausts H a b → ∀ ob, H b = some ob → ob.2.refs.count r = 0) {c : Nat}
    (h : DropExhausts (H.set r R) a c) : c ≠ r ∧ DropExhausts H a c := by
  induction h with
  | @mk c o n Rl hc hn hnd _ hle ih =>
    have hRl : ∀ b ∈ Rl, b ≠ r := fun b hb => (ih b hb).1
    rw [edgesFrom_set_off hRl] at hle
    by_cases e : c = r
    · subst e
      simp only [LeanHeap.set, ite_true, Option.some.injEq] at hc
      subst hc
      rw [hR] at hn
      have hn1 : n = 1 := by simp [rcKind, RcKind.logical] at hn; omega
      rw [edgesFrom_eq_zero fun b hb ob hob => hno b (ih b hb).2 ob hob] at hle
      simp [hra] at hle; omega
    · refine ⟨e, .mk Rl (by simpa [LeanHeap.set, e] using hc) hn hnd (fun b hb => (ih b hb).2) hle⟩

/-- **A deletion with a fresh object beside it**: with `R` (count 1)
added at `r`, an address no object the drop can exhaust refers to, the
deletion from `a ≠ r` frees the same objects, not `r`, and leaves `R`
as it is. -/
theorem Deletion.of_set {H H'' : LeanHeap} {a r : Nat} {R : Obj} {F : List Nat}
    (hD : Deletion (H.set r R) a F H'') (hr : H r = none) (hR : R.1.rc = 1) (hra : r ≠ a)
    (hno : ∀ b, DropExhausts H a b → ∀ ob, H b = some ob → ob.2.refs.count r = 0) :
    r ∉ F ∧ H'' r = some R ∧ Deletion H a F (H''.erase r) := by
  have hFx : ∀ c ∈ F, c ≠ r ∧ DropExhausts H a c := fun c hc =>
    DropExhausts.of_set hr hR hra hno (hD.dropExhausts hc)
  have hrF : r ∉ F := fun hm => (hFx r hm).1 rfl
  have hFr : ∀ c ∈ F, c ≠ r := fun c hc => (hFx c hc).1
  have hsetne : ∀ c, c ≠ r → (H.set r R) c = H c := fun c hc => by simp [LeanHeap.set, hc]
  have hnoF : ∀ c ∈ F, ∀ oc, H c = some oc → r ∉ oc.2.refs := fun c hc oc hoc hm => by
    have := hno c (hFx c hc).2 oc hoc; have := List.count_pos_iff.mpr hm; omega
  refine ⟨hrF, ?_, ⟨hD.nodup, hD.head, ?_, ?_, ?_, ?_, ?_⟩⟩
  · obtain ⟨rc', hdec, hH⟩ := hD.survivors r R (by simp [LeanHeap.set]) hrF
    rw [edgesFrom_set_off hFr, edgesFrom_eq_zero fun b hb ob hob => hno b (hFx b hb).2 ob hob] at hdec
    simp only [decN, Option.some.injEq] at hdec
    subst hdec
    rw [hH]
  · obtain ⟨fuel, hl⟩ := hD.lifo
    refine ⟨fuel, delLoop_set hr fuel _ _ a [] F (fun x hx => by simp [LeanHeap.set, hx]) (Ne.symm hra)
      (by simp) hnoF hl⟩
  · intro i hi
    obtain ⟨o, ho, hd⟩ := hD.order i hi
    refine ⟨o, by rwa [hsetne _ (hFr _ (List.getElem_mem hi))] at ho, ?_⟩
    rwa [edgesFrom_set_off fun c hc => hFr c (List.mem_of_mem_take hc)] at hd
  · intro c hc; simp [LeanHeap.erase, hD.freed c hc]
  · intro c o hc hcF
    have hcr : c ≠ r := fun e => by rw [e, hr] at hc; cases hc
    obtain ⟨rc', h1, h2⟩ := hD.survivors c o (by rw [hsetne c hcr]; exact hc) hcF
    exact ⟨rc', by rwa [edgesFrom_set_off hFr] at h1, by simp [LeanHeap.erase, hcr, h2]⟩
  · intro c hc
    by_cases e : c = r
    · simp [LeanHeap.erase, e]
    · simp only [LeanHeap.erase, e, ite_false]; exact hD.absent c (by rw [hsetne c e]; exact hc)

/-- `lean_free_object` of `f` on the view with a fresh object at `r` is
the same free on the view with `r`'s block pending instead. -/
theorem FreeObject.toPending {U V' : AllocView} {rd rd' : ByteReader} {f r : Nat} {R : Obj}
    (hrf : r ≠ f) (hap : U.Apart r R.extent)
    (h : FreeObject f (U.addObj r R) rd (.ok (V', rd'))) :
    V' = (U.freeObj f).addObj r R ∧ Agree rd rd' r R.extent ∧
      FreeObject f { U with pending := (r, R.extent) :: U.pending } rd
        (.ok ({ U.freeObj f with pending := (r, R.extent) :: (U.freeObj f).pending }, rd')) := by
  obtain ⟨of, n, hof, hn, rfl, hw⟩ := h
  have hof' : U.heap f = some of := by
    simpa [AllocView.addObj, LeanHeap.set, Ne.symm hrf] using hof
  have hn' : (f, n) ∈ U.blocks := by
    simp only [AllocView.addObj, List.mem_cons, Prod.mk.injEq] at hn
    rcases hn with ⟨e, -⟩ | hn
    · exact absurd e (Ne.symm hrf)
    · exact hn
  have hdis := hap.2.2 _ hn'
  refine ⟨?_, fun x h1 h2 => hw x (by simp only at hdis; omega), ⟨of, n, hof', hn', rfl, hw⟩⟩
  cases U
  simp only [AllocView.freeObj, AllocView.addObj, AllocView.mk.injEq, true_and]
  refine ⟨?_, ?_⟩
  · funext c
    simp only [LeanHeap.erase, LeanHeap.set]
    by_cases hcf : c = f
    · subst hcf; simp [Ne.symm hrf]
    · simp [hcf]
  · simp [hrf]

/-- `lean_inc` of each of `ws`, none of them `r`, on the view with a
fresh object at `r` is the same increments on the view with `r`'s block
pending instead. -/
theorem IncEach.toPending {U V₂ : AllocView} {rd rd₂ : ByteReader} {r : Nat} {R : Obj}
    {ws : List Nat} (hr : U.heap r = none) (hcnt : ws.count r = 0) (hap : U.Apart r R.extent)
    (hext : ∀ c o, U.heap c = some o → 8 ≤ o.extent)
    (h : IncEach ws (U.addObj r R) rd V₂ rd₂) :
    ∃ U₂ : AllocView, V₂ = U₂.addObj r R ∧ U₂.pending = U.pending ∧ U₂.blocks = U.blocks ∧
      U₂.heap = U.heap.incEach ws ∧ Agree rd rd₂ r R.extent ∧
      IncEach ws { U with pending := (r, R.extent) :: U.pending } rd
        { U₂ with pending := (r, R.extent) :: U₂.pending } rd₂ := by
  obtain ⟨rfl, hw₂, hrc₂⟩ := h
  have hcr : ∀ c oc, U.heap c = some oc → c ≠ r := fun c oc hc e => by
    subst e; rw [hr] at hc; cases hc
  have hadd : ∀ c oc, U.heap c = some oc → (U.addObj r R).heap c = some oc := fun c oc hc => by
    simp [AllocView.addObj, LeanHeap.set, hcr c oc hc, hc]
  refine ⟨{ U with heap := U.heap.incEach ws }, ?_, rfl, rfl, rfl, fun x h1 h2 => ?_,
    ⟨rfl, fun x hx => hw₂ x fun c oc hc hne => ?_, fun c oc hc hne => hrc₂ c oc (hadd c oc hc) hne⟩⟩
  · cases U
    simp only [AllocView.addObj, AllocView.mk.injEq, and_true]
    funext c
    by_cases hc' : c = r
    · subst hc'
      simp [LeanHeap.set, hcnt, incIter]
    · simp [LeanHeap.set, hc', LeanHeap.incEach]
  · refine hw₂ x fun c oc hc hne => ?_
    by_cases e : c = r
    · subst e
      simp only [AllocView.addObj, LeanHeap.set, ite_true, Option.some.injEq] at hc
      subst hc; rw [hcnt] at hne; exact absurd rfl hne
    · have hc₀ : U.heap c = some oc := by simpa [AllocView.addObj, LeanHeap.set, e] using hc
      have := hap.1 c oc hc₀; have := hext c oc hc₀; omega
  · by_cases e : c = r
    · subst e
      simp only [AllocView.addObj, LeanHeap.set, ite_true, Option.some.injEq] at hc
      subst hc; rw [hcnt] at hne; exact absurd rfl hne
    · exact hx c oc (by simpa [AllocView.addObj, LeanHeap.set, e] using hc) hne

/-- `lean_dec_ref` of `f` on the view with a fresh object `R` (count 1)
at `r` is the same drop on the view with `r`'s block pending instead,
when no object the drop can exhaust refers to `r`: the deletion frees
the same objects (`Deletion.of_set`). -/
theorem DecRef.toPending {U V' : AllocView} {rd rd' : ByteReader} {f r : Nat} {R : Obj}
    (hr : U.heap r = Option.none) (hR : R.1.rc = 1) (hrf : r ≠ f) (hap : U.Apart r R.extent)
    (hext : ∀ c o, U.heap c = some o → 8 ≤ o.extent)
    (hno : ∀ b, DropExhausts U.heap f b → ∀ ob, U.heap b = some ob → ob.2.refs.count r = 0)
    (h : DecRef f (U.addObj r R) rd (.ok (V', rd'))) :
    ∃ U' : AllocView, V' = U'.addObj r R ∧ U'.pending = U.pending ∧ U'.heap r = Option.none ∧
      Agree rd rd' r R.extent ∧
      DecRef f { U with pending := (r, R.extent) :: U.pending } rd
        (.ok ({ U' with pending := (r, R.extent) :: U'.pending }, rd')) := by
  obtain ⟨o, ho, hm⟩ := h
  have ho' : U.heap f = some o := by simpa [AllocView.addObj, LeanHeap.set, Ne.symm hrf] using ho
  have hfa := hap.1 f o ho'
  have hf8 := hext f o ho'
  cases hd : decRef o.1.rc with
  | some rc' =>
    rw [hd] at hm
    simp only at hm
    by_cases he : rc' = o.1.rc
    · rw [iteT he] at hm
      obtain ⟨rfl, rfl⟩ := hm
      exact ⟨U, rfl, rfl, hr, fun _ _ _ => rfl, o, ho', by rw [hd]; simp [he]⟩
    · rw [iteF he] at hm
      obtain ⟨o₁, ho₁, rfl, hw, hb⟩ := hm
      rw [ho] at ho₁; cases ho₁
      refine ⟨{ U with heap := U.heap.setRc f rc' }, ?_, rfl, ?_, fun x h1 h2 => hw x (by omega),
        o, ho', ?_⟩
      · cases U
        simp only [AllocView.addObj, AllocView.mk.injEq, and_true]
        funext c
        simp only [LeanHeap.setRc, LeanHeap.set]
        by_cases e : c = r
        · subst e; simp [hrf]
        · by_cases e' : c = f
          · subst e'; simp [e]
          · simp [e, e']
      · simp [LeanHeap.setRc, hrf, hr]
      · rw [hd]; simp only [iteF he]
        exact ⟨o, ho', rfl, hw, hb⟩
  | none =>
    rw [hd] at hm
    obtain ⟨F, H'', hD, rfl, hbytes⟩ := hm
    have hset : (U.addObj r R).heap = U.heap.set r R := rfl
    rw [hset] at hD
    obtain ⟨hrF, hH'', hD'⟩ := hD.of_set hr hR hrf hno
    have hFU : ∀ c ∈ F, ∃ oc, U.heap c = some oc := fun c hc => hD'.mem_live hc
    refine ⟨{ U with heap := H''.erase r, blocks := U.blocks.filter fun b => b.1 ∉ F }, ?_, rfl,
      by simp [LeanHeap.erase], ?_, o, ho', ?_⟩
    · cases U
      simp only [AllocView.addObj, AllocView.mk.injEq, true_and]
      refine ⟨?_, ?_⟩
      · funext c
        simp only [LeanHeap.set, LeanHeap.erase]
        by_cases e : c = r
        · subst e; simp [hH'']
        · simp [e]
      · simp [hrF]
    · intro x h1 h2
      refine hbytes.1 x (fun c hc oc hoc => ?_) (fun c hc n hn => ?_) (fun c oc oc' hoc hoc' hne => ?_)
      · have hcr : c ≠ r := fun e => hrF (e ▸ hc)
        have hoc₀ : U.heap c = some oc := by simpa [hset, LeanHeap.set, hcr] using hoc
        have := hap.1 c oc hoc₀; omega
      · have hcr : c ≠ r := fun e => hrF (e ▸ hc)
        simp only [AllocView.addObj, List.mem_cons, Prod.mk.injEq] at hn
        rcases hn with ⟨e, -⟩ | hn
        · exact absurd e hcr
        · have := hap.2.2 _ hn; simp only at this; omega
      · by_cases e : c = r
        · subst e
          simp only [hset, LeanHeap.set, ite_true, Option.some.injEq] at hoc
          subst hoc; rw [hH''] at hoc'; cases hoc'; exact absurd rfl hne
        · have hoc₀ : U.heap c = some oc := by simpa [hset, LeanHeap.set, e] using hoc
          have := hap.1 c oc hoc₀; have := hext c oc hoc₀; omega
    · rw [hd]
      refine ⟨F, H''.erase r, hD', rfl, ?_, ?_⟩
      · intro x h1 h2 h3
        refine hbytes.1 x (fun c hc oc hoc => ?_) (fun c hc n hn => ?_) (fun c oc oc' hoc hoc' hne => ?_)
        · have hcr : c ≠ r := fun e => hrF (e ▸ hc)
          exact h1 c hc oc (by simpa [hset, LeanHeap.set, hcr] using hoc)
        · have hcr : c ≠ r := fun e => hrF (e ▸ hc)
          simp only [AllocView.addObj, List.mem_cons, Prod.mk.injEq] at hn
          rcases hn with ⟨e, -⟩ | hn
          · exact absurd e hcr
          · exact h2 c hc n hn
        · by_cases e : c = r
          · subst e
            simp only [hset, LeanHeap.set, ite_true, Option.some.injEq] at hoc
            subst hoc; rw [hH''] at hoc'; cases hoc'; exact absurd rfl hne
          · exact h3 c oc oc' (by simpa [hset, LeanHeap.set, e] using hoc)
              (by simpa [LeanHeap.erase, e] using hoc') hne
      · intro c oc oc' hoc hoc' hne
        have e : c ≠ r := fun e => by subst e; rw [hr] at hoc; cases hoc
        exact hbytes.2 c oc oc' (by simpa [hset, LeanHeap.set, e] using hoc)
          (by simpa [LeanHeap.erase, e] using hoc') hne

/-- **`ReleaseClosure` with a fresh block pending**: the release of `f`
on the view with a fresh object `R` (count 1) at `r` is the same release
on the view with `r`'s block pending instead, when `f` does not refer to
`r` and no object the drop of a shared `f` can exhaust, after the
increments, does. Its bytes in `r`'s block are kept. -/
theorem ReleaseClosure.toPending {U V' : AllocView} {rd rd' : ByteReader} {f r : Nat} {R : Obj}
    (hr : U.heap r = Option.none) (hR : R.1.rc = 1) (hrf : r ≠ f) (hap : U.Apart r R.extent)
    (hext : ∀ c o, U.heap c = some o → 8 ≤ o.extent)
    (hnf : ∀ of, U.heap f = some of → of.2.refs.count r = 0)
    (hno : ∀ of, U.heap f = some of → of.1.rc ≠ 1 → ∀ b, DropExhausts (U.heap.incEach of.2.refs) f b →
      ∀ ob, U.heap b = some ob → ob.2.refs.count r = 0)
    (h : ReleaseClosure f (U.addObj r R) rd V' rd') :
    ∃ U' : AllocView, V' = U'.addObj r R ∧ U'.pending = U.pending ∧ U'.heap r = Option.none ∧
      Agree rd rd' r R.extent ∧
      ReleaseClosure f { U with pending := (r, R.extent) :: U.pending } rd
        { U' with pending := (r, R.extent) :: U'.pending } rd' := by
  obtain ⟨hdr, fn, ar, fixed, ho, hif⟩ := h
  have ho' : U.heap f = some (hdr, .closure fn ar fixed) := by
    simpa [AllocView.addObj, LeanHeap.set, Ne.symm hrf] using ho
  by_cases h1 : hdr.rc = 1
  · rw [iteT h1] at hif
    obtain ⟨rfl, hag, hfree⟩ := FreeObject.toPending hrf hap hif
    exact ⟨U.freeObj f, rfl, rfl, by simp [AllocView.freeObj, LeanHeap.erase, hrf, hr], hag,
      hdr, fn, ar, fixed, ho', by rw [iteT h1]; exact hfree⟩
  · rw [iteF h1] at hif
    obtain ⟨V₂, rd₂, hinc, hdec⟩ := hif
    obtain ⟨U₂, rfl, hp₂, hb₂, hh₂, hag₂, hinc'⟩ :=
      IncEach.toPending hr (hnf _ ho') hap hext hinc
    have hsome : ∀ c o, U₂.heap c = some o → ∃ o₀, U.heap c = some o₀ ∧ o.2 = o₀.2 ∧
        o.extent = o₀.extent := fun c o hc => by
      rw [hh₂] at hc
      obtain ⟨hd, b, h0, rfl⟩ := incHeap_some hc
      exact ⟨_, h0, rfl, Obj.extent_withRc (hd, b) _⟩
    have hr₂ : U₂.heap r = Option.none := by rw [hh₂]; simp [LeanHeap.incEach, hr]
    have hap₂ : U₂.Apart r R.extent :=
      ⟨fun a o ha => by obtain ⟨o₀, h0, -, he⟩ := hsome a o ha; rw [he]; exact hap.1 a o₀ h0,
        by rw [hp₂]; exact hap.2.1, by rw [hb₂]; exact hap.2.2⟩
    have hext₂ : ∀ c o, U₂.heap c = some o → 8 ≤ o.extent := fun c o hc => by
      obtain ⟨o₀, h0, -, he⟩ := hsome c o hc; rw [he]; exact hext c o₀ h0
    have hno₂ : ∀ b, DropExhausts U₂.heap f b → ∀ ob, U₂.heap b = some ob →
        ob.2.refs.count r = 0 := fun b hb ob hob => by
      obtain ⟨o₀, h0, e, -⟩ := hsome b ob hob
      rw [e]; rw [hh₂] at hb; exact hno _ ho' h1 b hb o₀ h0
    obtain ⟨U', rfl, hp', hr', hag', hdec'⟩ := DecRef.toPending hr₂ hR hrf hap₂ hext₂ hno₂ hdec
    refine ⟨U', rfl, by rw [hp', hp₂], hr', fun x h1 h2 => by rw [hag' x h1 h2, hag₂ x h1 h2],
      hdr, fn, ar, fixed, ho', ?_⟩
    rw [iteF h1]
    exact ⟨_, rd₂, hinc', hdec'⟩

/-! ## `fix_args` in the runtime's order -/

/-- **A fresh block allocated and written, as the call's own steps**
(`AllocStep.alloc`, then `AllocStep.init`): the block is pending, the
call's new raw token. Its own steps are an idle call's, to idle states. -/
theorem OwnStep.allocInitRunIdle {Q : Nat → Prop} {hf : Nat → Nat}
    {env : (Nat → Nat) → (Nat → Nat) → RunState → RunState → Prop} {E : RuntimeEnv A}
    (s : RunState) {n r : Nat} {rd₁ : ByteReader}
    (hE : Packable r) (hmx : n ≤ mallocMax) (ht : s.g.TokensOK) (hidle : s.g.CallIdle)
    (hfb : s.g.V.FreshBlock E n r) (hw : WritesOnly s.g.rd rd₁ r n) :
    ∃ mt : Nat × Nat → Prop,
      (∀ b, mt b ↔ (s.mineTok b ∨ b ∉ s.g.raw ++ s.g.resv) ∧ b ∈ (r, n) :: s.g.raw ++ s.g.resv) ∧
      GRun (fun c p u u' => OwnStepM A Ψ Q (fun _ => True) hf c p u u' ∧ u.g.CallIdle ∧ u'.g.CallIdle) env
        (fun _ => 0) (fun _ => 0) s
        ⟨⟨⟨s.g.V.heap, (r, n) :: s.g.V.pending, s.g.V.blocks⟩, rd₁, s.g.held, s.g.L, s.g.D,
          s.g.dels, (r, n) :: s.g.raw, s.g.resv, s.g.marks, s.g.pend⟩, s.mine, mt, s.hfTok, s.callWin⟩ := by
  obtain ⟨hn, hF, hok, hap⟩ := hfb
  have hnot : (r, n) ∉ s.g.raw ++ s.g.resv := fun hm => by
    rcases hap.2.1 _ (ht.2.1 _ hm) with e | e <;> simp at e <;> omega
  have hne : ∀ b, b ∈ s.g.raw ++ s.g.resv → b ≠ (r, n) := fun b hb e => hnot (e ▸ hb)
  have hcnt : ∀ b, b ≠ (r, n) → ∀ l : List (Nat × Nat), ((r, n) :: l).count b = l.count b :=
    fun b hb l => by simp [Ne.symm hb]
  let V₂ : AllocView := { s.g.V with pending := (r, n) :: s.g.V.pending }
  let m₂ : Nat × Nat → Prop := fun b =>
    (s.mineTok b ∨ b ∉ s.g.raw ++ s.g.resv) ∧ b ∈ (r, n) :: s.g.raw ++ s.g.resv
  let s₂ : RunState := ⟨{ s.g with V := V₂, raw := (r, n) :: s.g.raw }, s.mine, m₂, s.hfTok, s.callWin⟩
  have hm₂ : s₂.mineTok (r, n) := ⟨.inr hnot, List.mem_cons_self⟩
  refine ⟨fun b => (m₂ b ∨ b ∉ s₂.g.raw ++ s₂.g.resv) ∧ b ∈ s₂.g.raw ++ s₂.g.resv, fun b =>
    ⟨fun ⟨h, hb⟩ => h.elim id (fun h => absurd hb h), fun h => ⟨.inl h, h.2⟩⟩, ?_⟩
  have st₂ : OwnStepM A Ψ Q (fun _ => True) hf (fun _ => 0) (fun _ => 0) s s₂ :=
    .alloc (.alloc hn hok hap rfl (fun _ _ => rfl) rfl rfl rfl rfl rfl rfl
        hE hmx)
      (fun _ => Nat.zero_le _) (funext fun _ => rfl)
      (fun b hb _ => ⟨hcnt b (hne b hb) _, hcnt b (hne b hb) _, fun _ _ _ => rfl⟩) rfl rfl
      (fun x _ h h' => by simp only [s₂, V₂] at h h'; rw [h] at h'; cases h')
      (fun _ _ _ _ _ => rfl) rfl hidle rfl
  have st₃ : OwnStepM A Ψ Q (fun _ => True) hf (fun _ => 0) (fun _ => 0) s₂
      ⟨{ s.g with V := V₂, rd := rd₁, raw := (r, n) :: s.g.raw }, s.mine,
        fun b => (m₂ b ∨ b ∉ s₂.g.raw ++ s₂.g.resv) ∧ b ∈ s₂.g.raw ++ s₂.g.resv, s.hfTok, s.callWin⟩ :=
    .alloc (.init (p := r) (n := n) (q := r) (m := n) List.mem_cons_self
        List.mem_cons_self (Nat.le_refl _) (Nat.le_refl _) rfl hw rfl rfl rfl rfl rfl rfl)
      (fun _ => Nat.zero_le _) (funext fun _ => rfl)
      (fun b hb hnm => by
        have hb' : b ≠ (r, n) := fun e => hnm (e ▸ hm₂)
        have hbs : b ∈ s.g.raw ++ s.g.resv := by
          simp only [s₂, List.cons_append, List.mem_cons] at hb
          exact hb.resolve_left hb'
        exact ⟨rfl, rfl, fun x h1 h2 => hw x (by rcases hap.2.1 b (ht.2.1 b hbs) with e | e <;> omega)⟩)
      rfl rfl
      (fun x _ h h' => by simp only [s₂, V₂] at h h'; rw [h] at h'; cases h')
      (fun _ _ _ _ _ => rfl) rfl hidle rfl
  exact (GRun.own ⟨st₂, hidle, hidle⟩ (.own ⟨st₃, hidle, hidle⟩ (.done _))).cast (fun _ => rfl) (fun _ => rfl)

/-- `OwnStep.allocInitRunIdle` without the idle states. -/
theorem OwnStep.allocInitRun {Q : Nat → Prop} {hf : Nat → Nat}
    {env : (Nat → Nat) → (Nat → Nat) → RunState → RunState → Prop} {E : RuntimeEnv A}
    (s : RunState) {n r : Nat} {rd₁ : ByteReader}
    (hE : Packable r) (hmx : n ≤ mallocMax) (ht : s.g.TokensOK) (hidle : s.g.CallIdle)
    (hfb : s.g.V.FreshBlock E n r) (hw : WritesOnly s.g.rd rd₁ r n) :
    ∃ mt : Nat × Nat → Prop,
      (∀ b, mt b ↔ (s.mineTok b ∨ b ∉ s.g.raw ++ s.g.resv) ∧ b ∈ (r, n) :: s.g.raw ++ s.g.resv) ∧
      GRun (OwnStepM A Ψ Q (fun _ => True) hf) env (fun _ => 0) (fun _ => 0) s
        ⟨⟨⟨s.g.V.heap, (r, n) :: s.g.V.pending, s.g.V.blocks⟩, rd₁, s.g.held, s.g.L, s.g.D,
          s.g.dels, (r, n) :: s.g.raw, s.g.resv, s.g.marks, s.g.pend⟩, s.mine, mt, s.hfTok, s.callWin⟩ :=
  let ⟨mt, hmt, h⟩ := OwnStep.allocInitRunIdle (Ψ := Ψ) (Q := Q) (hf := hf) (env := env) s hE hmx ht hidle hfb hw
  ⟨mt, hmt, h.ofIdle⟩

/-- **A pending block of the call's adopted as an object, as one own
step** (`AllocStep.adopt`): the block's token spent, the object's
references moved into its slots, the call holding the one to it. Its own steps are an idle call's, to idle states. -/
theorem OwnStep.adoptRunIdle {Q : Nat → Prop} {hf : Nat → Nat}
    {env : (Nat → Nat) → (Nat → Nat) → RunState → RunState → Prop}
    (s : RunState) {W : AllocView} {r : Nat} {o : Obj}
    (hV : s.g.V = { W with pending := (r, o.extent) :: W.pending })
    (hraw : (r, o.extent) ∈ s.g.raw) (hmt : s.mineTok (r, o.extent)) (hr0 : W.heap r = Option.none)
    (hobj : ObjAt A s.g.rd r o) (hz : ZeroPadded s.g.rd r o) (hrc : o.1.rc = 1) (hah : AllocHeader o)
    (hrefs : ∀ q, o.2.refs.count q ≤ s.mine q) (hrh : ∀ q, o.2.refs.count q ≤ s.g.held q)
    (hidle : s.g.CallIdle) :
    GRun (fun c p u u' => OwnStepM A Ψ Q (fun _ => True) hf c p u u' ∧ u.g.CallIdle ∧ u'.g.CallIdle) env
      (fun q => o.2.refs.count q) (single r) s
      ⟨⟨W.addObj r o, s.g.rd, fun q => s.g.held q + single r q - o.2.refs.count q, s.g.L, s.g.D,
        s.g.dels, s.g.raw.erase (r, o.extent), s.g.resv, s.g.marks, s.g.pend⟩,
        fun q => s.mine q + single r q - o.2.refs.count q,
        fun b => (s.mineTok b ∨ b ∉ s.g.raw ++ s.g.resv) ∧ b ∈ s.g.raw.erase (r, o.extent) ++ s.g.resv,
        s.hfTok, s.callWin⟩ := by
  have hpend : (r, o.extent) ∈ s.g.V.pending := by rw [hV]; exact List.mem_cons_self
  have hr0' : s.g.V.heap r = Option.none := by rw [hV]; exact hr0
  refine .own ⟨.alloc (.adopt hraw hpend hr0' hobj.2.1 hrc hrh
      (by rw [hV]; exact (AllocView.publish_allocated _ _ _).symm) rfl rfl rfl rfl rfl rfl rfl hah)
    hrefs rfl (fun b hb hnm => ?_) rfl rfl (fun x o' h h' => ?_) (fun x o' _ h _ => ?_) rfl hidle rfl, hidle, hidle⟩
    (.done _)
  · have hb' : b ≠ (r, o.extent) := fun e => hnm (e ▸ hmt)
    refine ⟨by simp [List.count_append, List.count_erase, Ne.symm hb'], ?_, fun _ _ _ => rfl⟩
    rw [hV]; simp [AllocView.addObj, Ne.symm hb']
  · simp only [AllocView.addObj, LeanHeap.set] at h'
    split at h'
    · rename_i e; subst e; cases h'; exact ⟨hobj, hz⟩
    · rw [hV] at h; rw [h] at h'; cases h'
  · have hx : x ≠ r := fun e => by subst e; rw [hr0'] at h; cases h
    rw [hV] at h ⊢
    simp [AllocView.addObj, LeanHeap.set, hx]

/-- `OwnStep.adoptRunIdle` without the idle states. -/
theorem OwnStep.adoptRun {Q : Nat → Prop} {hf : Nat → Nat}
    {env : (Nat → Nat) → (Nat → Nat) → RunState → RunState → Prop}
    (s : RunState) {W : AllocView} {r : Nat} {o : Obj}
    (hV : s.g.V = { W with pending := (r, o.extent) :: W.pending })
    (hraw : (r, o.extent) ∈ s.g.raw) (hmt : s.mineTok (r, o.extent)) (hr0 : W.heap r = Option.none)
    (hobj : ObjAt A s.g.rd r o) (hz : ZeroPadded s.g.rd r o) (hrc : o.1.rc = 1) (hah : AllocHeader o)
    (hrefs : ∀ q, o.2.refs.count q ≤ s.mine q) (hrh : ∀ q, o.2.refs.count q ≤ s.g.held q)
    (hidle : s.g.CallIdle) :
    GRun (OwnStepM A Ψ Q (fun _ => True) hf) env (fun q => o.2.refs.count q) (single r) s
      ⟨⟨W.addObj r o, s.g.rd, fun q => s.g.held q + single r q - o.2.refs.count q, s.g.L, s.g.D,
        s.g.dels, s.g.raw.erase (r, o.extent), s.g.resv, s.g.marks, s.g.pend⟩,
        fun q => s.mine q + single r q - o.2.refs.count q,
        fun b => (s.mineTok b ∨ b ∉ s.g.raw ++ s.g.resv) ∧ b ∈ s.g.raw.erase (r, o.extent) ++ s.g.resv,
        s.hfTok, s.callWin⟩ :=
  (OwnStep.adoptRunIdle (Ψ := Ψ) (Q := Q) (hf := hf) (env := env) s hV hraw hmt hr0 hobj hz hrc hah hrefs hrh hidle).ofIdle

/-! A release reads and writes no byte of a range apart from every
object and allocator block: from bytes differing from its own only in
that range, it is the same release, ending at its end bytes outside the
range and the start bytes inside. -/

theorem FreeObject.reframe {V V' : AllocView} {rd rdA rd' : ByteReader} {f p m : Nat}
    (hagr : ∀ x, (x < p ∨ p + m ≤ x) → rdA x = rd x)
    (h : FreeObject f V rd (.ok (V', rd'))) :
    FreeObject f V rdA (.ok (V', fun x => if p ≤ x ∧ x < p + m then rdA x else rd' x)) := by
  obtain ⟨o, n, ho, hn, rfl, hw⟩ := h
  refine ⟨o, n, ho, hn, rfl, fun x hx => ?_⟩
  dsimp only; split
  · rfl
  · rw [hw x hx, hagr x (by omega)]

theorem IncEach.reframe {ws : List Nat} {V V' : AllocView} {rd rdA rd' : ByteReader} {p m : Nat}
    (hobj : ∀ a o, V.heap a = some o → p + m ≤ a ∨ a + 4 ≤ p)
    (hagr : ∀ x, (x < p ∨ p + m ≤ x) → rdA x = rd x)
    (h : IncEach ws V rd V' rd') :
    IncEach ws V rdA V' (fun x => if p ≤ x ∧ x < p + m then rdA x else rd' x) := by
  obtain ⟨hV, hw, hb⟩ := h
  refine ⟨hV, fun x hx => ?_, fun c o hc hne i hi => ?_⟩
  · dsimp only; split
    · rfl
    · rw [hw x hx, hagr x (by omega)]
  · have hlen : (rcBytes (incIter o.1.rc (ws.count c))).length = 4 := by simp [rcBytes]
    have := hobj c o hc
    dsimp only
    rw [iteF (by omega)]
    exact hb c o hc hne i hi

theorem DecRef.reframe {V V' : AllocView} {rd rdA rd' : ByteReader} {f p m : Nat}
    (hobj : ∀ a o, V.heap a = some o → p + m ≤ a ∨ a + 4 ≤ p)
    (hagr : ∀ x, (x < p ∨ p + m ≤ x) → rdA x = rd x)
    (h : DecRef f V rd (.ok (V', rd'))) :
    DecRef f V rdA (.ok (V', fun x => if p ≤ x ∧ x < p + m then rdA x else rd' x)) := by
  obtain ⟨o, ho, hm⟩ := h
  refine ⟨o, ho, ?_⟩
  have hfo := hobj f o ho
  cases hd : decRef o.1.rc with
  | some rc' =>
    rw [hd] at hm
    simp only at hm ⊢
    by_cases he : rc' = o.1.rc
    · rw [iteT he] at hm ⊢
      obtain ⟨rfl, rfl⟩ := hm
      refine ⟨rfl, funext fun x => ?_⟩
      split
      · rfl
      · exact (hagr x (by omega)).symm
    · rw [iteF he] at hm ⊢
      obtain ⟨o₁, ho₁, rfl, hw, hb⟩ := hm
      refine ⟨o₁, ho₁, rfl, fun x hx => ?_, fun i hi => ?_⟩
      · dsimp only; split
        · rfl
        · rw [hw x hx, hagr x (by omega)]
      · have hlen : (rcBytes ((fun _ => rc') o₁.1.rc)).length = 4 := by simp [rcBytes]
        dsimp only
        rw [iteF (by omega)]
        exact hb i hi
  | none =>
    rw [hd] at hm
    simp only at hm ⊢
    obtain ⟨F, H', hD, rfl, hb1, hb2⟩ := hm
    refine ⟨F, H', hD, rfl, fun x h1 h2 h3 => ?_, fun c oc oc' hc hc' hne i hi => ?_⟩
    · dsimp only; split
      · rfl
      · rw [hb1 x h1 h2 h3, hagr x (by omega)]
    · have hlen : (rcBytes oc'.1.rc).length = 4 := by simp [rcBytes]
      have := hobj c oc hc
      dsimp only
      rw [iteF (by omega)]
      exact hb2 c oc oc' hc hc' hne i hi

/-- **A release from bytes differing in a range apart from every
object** (`fix_args`'s new arguments' slots, written after the release):
the same release, ending at its end bytes outside the range and the
start bytes inside. -/
theorem ReleaseClosure.reframe {f : Nat} {V V' : AllocView} {rd rdA rd' : ByteReader} {p m : Nat}
    (hobj : ∀ a o, V.heap a = some o → p + m ≤ a ∨ a + o.extent ≤ p)
    (hext : ∀ a o, V.heap a = some o → 8 ≤ o.extent)
    (hagr : ∀ x, (x < p ∨ p + m ≤ x) → rdA x = rd x)
    (h : ReleaseClosure f V rd V' rd') :
    ReleaseClosure f V rdA V' (fun x => if p ≤ x ∧ x < p + m then rdA x else rd' x) := by
  have hobj4 : ∀ a o, V.heap a = some o → p + m ≤ a ∨ a + 4 ≤ p := fun a o ha => by
    have := hobj a o ha; have := hext a o ha; omega
  obtain ⟨hdr, fn, ar, fixed, ho, hif⟩ := h
  refine ⟨hdr, fn, ar, fixed, ho, ?_⟩
  by_cases h1 : hdr.rc = 1
  · rw [iteT h1] at hif ⊢; exact hif.reframe hagr
  · rw [iteF h1] at hif ⊢
    obtain ⟨V₂, rd₂, hinc, hdec⟩ := hif
    have hinc' := hinc.reframe hobj4 hagr
    have hobj₂ : ∀ a o, V₂.heap a = some o → p + m ≤ a ∨ a + 4 ≤ p := fun a o ha => by
      rw [hinc.1] at ha
      obtain ⟨hd, b, h0, rfl⟩ := incHeap_some ha
      exact hobj4 a _ h0
    have hdec' := hdec.reframe (rdA := fun x => if p ≤ x ∧ x < p + m then rdA x else rd₂ x) hobj₂
      fun x hx => iteF (by omega)
    refine ⟨V₂, _, hinc', ?_⟩
    have e : (fun x => if p ≤ x ∧ x < p + m then
        (fun x => if p ≤ x ∧ x < p + m then rdA x else rd₂ x) x else rd' x) =
        fun x => if p ≤ x ∧ x < p + m then rdA x else rd' x := funext fun x => by
      dsimp only; split <;> simp_all
    rw [e] at hdec'; exact hdec'

/-- **A write inside one of the call's pending raw blocks, as one own
step** (`AllocStep.init`): the block's token stays the call's. Its own steps are an idle call's, to idle states. -/
theorem OwnStep.initRunIdle {Q : Nat → Prop} {hf : Nat → Nat}
    {env : (Nat → Nat) → (Nat → Nat) → RunState → RunState → Prop}
    (s : RunState) {r n q m : Nat} {rd' : ByteReader}
    (hraw : (r, n) ∈ s.g.raw) (hpend : (r, n) ∈ s.g.V.pending) (hmt : s.mineTok (r, n))
    (h1 : r ≤ q) (h2 : q + m ≤ r + n) (hw : WritesOnly s.g.rd rd' q m)
    (hap : ∀ b ∈ s.g.raw ++ s.g.resv, b ≠ (r, n) → b.1 + b.2 ≤ r ∨ r + n ≤ b.1)
    (hidle : s.g.CallIdle) :
    GRun (fun c p u u' => OwnStepM A Ψ Q (fun _ => True) hf c p u u' ∧ u.g.CallIdle ∧ u'.g.CallIdle) env
      (fun _ => 0) (fun _ => 0) s
      ⟨{ s.g with rd := rd' }, s.mine,
        fun b => (s.mineTok b ∨ b ∉ s.g.raw ++ s.g.resv) ∧ b ∈ s.g.raw ++ s.g.resv, s.hfTok, s.callWin⟩ :=
  (GRun.own ⟨.alloc (.init hraw hpend h1 h2 rfl hw rfl rfl rfl rfl rfl rfl)
      (fun _ => Nat.zero_le _) (funext fun _ => rfl)
      (fun b hb hnm => by
        have hb' : b ≠ (r, n) := fun e => hnm (e ▸ hmt)
        exact ⟨rfl, rfl, fun x h3 h4 => hw x (by rcases hap b hb hb' with e | e <;> omega)⟩)
      rfl rfl
      (fun x _ h h' => by simp only at h h'; rw [h] at h'; cases h')
      (fun _ _ _ _ _ => rfl) rfl hidle rfl, hidle, hidle⟩ (.done _)).cast (fun _ => rfl) (fun _ => rfl)

/-- `OwnStep.initRunIdle` without the idle states. -/
theorem OwnStep.initRun {Q : Nat → Prop} {hf : Nat → Nat}
    {env : (Nat → Nat) → (Nat → Nat) → RunState → RunState → Prop}
    (s : RunState) {r n q m : Nat} {rd' : ByteReader}
    (hraw : (r, n) ∈ s.g.raw) (hpend : (r, n) ∈ s.g.V.pending) (hmt : s.mineTok (r, n))
    (h1 : r ≤ q) (h2 : q + m ≤ r + n) (hw : WritesOnly s.g.rd rd' q m)
    (hap : ∀ b ∈ s.g.raw ++ s.g.resv, b ≠ (r, n) → b.1 + b.2 ≤ r ∨ r + n ≤ b.1)
    (hidle : s.g.CallIdle) :
    GRun (OwnStepM A Ψ Q (fun _ => True) hf) env (fun _ => 0) (fun _ => 0) s
      ⟨{ s.g with rd := rd' }, s.mine,
        fun b => (s.mineTok b ∨ b ∉ s.g.raw ++ s.g.resv) ∧ b ∈ s.g.raw ++ s.g.resv, s.hfTok, s.callWin⟩ :=
  (OwnStep.initRunIdle (Ψ := Ψ) (Q := Q) (hf := hf) (env := env) s hraw hpend hmt h1 h2 hw hap hidle).ofIdle

/-- **`fix_args` as the call's own steps, in the runtime's order**
(apply.cpp:13-37): the fresh closure's block allocated and its header
and fixed arguments written (`OwnStep.allocInitRun`), then `f` released
while the block is pending (`ReleaseClosure.ownRun`, on the release the
contract states with the closure added, moved to the pending block by
`ReleaseClosure.toPending` and to bytes without the new arguments by
`ReleaseClosure.reframe`), then the new arguments written
(`OwnStep.initRun`) and the block adopted as the closure
(`OwnStep.adoptRun`), the fixed arguments' references (the release's)
and the new arguments' moved into its slots. The stores into the call's
own pending block are grouped on their side of the release: a shared
`f`'s copy of each fixed argument, interleaved with its `lean_inc` in
the runtime, is made before the increments, a reordering of writes to a
block no other step reads or writes. From a state of the
discipline laid out with well-formed tokens, in which the call holds `f`
and the arguments. The release's domain is derived at the state it
runs in, with the block pending and its header and fixed arguments
written (`ReleaseClosure.ownRun`, from the discipline and the layout
there), from what `ReleaseClosure.ownRun` asks, stated at the start
(the heap, the ledger and the blocks are the same with the block
pending); `r` needs none: no `stale` entry is from `f`, nor from what the drop
can exhaust (`Discipline.noSrc_of_visible`, what it can exhaust being
visible), so none of them refers to the fresh address
(`Unreferenced`). Of the grant's bounds only `Packable r` is asked: the
closure's extent is within `mallocMax`, its arity below `2 ^ 16`
(`Obj.WF`, the encoded closure's). Its own steps are an idle call's, to idle states. -/
theorem FixArgs.ownRunIdle {Q : Nat → Prop} {hf : Nat → Nat}
    {env : (Nat → Nat) → (Nat → Nat) → RunState → RunState → Prop} {E : RuntimeEnv A}
    (s : RunState) {f : Nat} {args : List Nat} {r : Nat} {V' : AllocView} {rd' : ByteReader}
    (h : FixArgs E f args s.g.V s.g.rd (.ok (r, V', rd')))
    (hE : Packable r) (hd : Discipline Q hf s)
    (hl : s.Laid A hf) (ht : s.g.TokensOK) (hidle : s.g.CallIdle)
    (hargs : ∀ q, argRefs args q + single f q ≤ s.mine q)
    (hrel : ∀ hdr fn ar fixed, s.g.V.heap f = some (hdr, .closure fn ar fixed) →
      (hdr.rc = 1 → StaleOnly s.g.L f ∧ AllocBacked s.g.V f (hdr, .closure fn ar fixed) ∧ ¬ Q f) ∧
      (hdr.rc ≠ 1 →
        (∀ w ∈ (ObjBody.closure fn ar fixed).refs, Q w → ∀ ow, s.g.V.heap w = some ow → ow.1.rc ≤ 0) ∧
        (Q f → hdr.rc ≤ 0) ∧
        (DropExhausts (s.g.V.heap.incEach (ObjBody.closure fn ar fixed).refs) f f →
          AllocBacked s.g.V f (hdr, .closure fn ar fixed)))) :
    ∃ hdr fn ar fixed, s.g.V.heap f = some (hdr, .closure fn ar fixed) ∧
      ∃ (K : List InFlight) (mt : Nat × Nat → Prop),
        ReleaseSkips s.g.V.heap (V'.heap.erase r) f K ∧
        (∀ b, mt b ↔ s.mineTok b ∧ b ∈ s.g.raw ++ s.g.resv) ∧
        GRun (fun c₀ p₀ u₀ u₁ => (OwnStepM A Ψ Q (fun _ => True) hf c₀ p₀ u₀ u₁ ∧ u₀.g.CallIdle ∧
            u₁.g.CallIdle) ∧ ∀ q, s.mine q - single f q - argRefs args q ≤ u₁.mine q) env
          (fun q => single f q + argRefs (fixed ++ args) q)
          (fun q => argRefs fixed q + single r q) s
          ⟨⟨V', rd', fun q => s.g.held q + single r q - single f q - argRefs args q, s.g.L ++ K, s.g.D,
            s.g.dels, s.g.raw, s.g.resv, s.g.marks, s.g.pend⟩,
            fun q => s.mine q + single r q - single f q - argRefs args q, mt, s.hfTok, s.callWin⟩ := by
  obtain ⟨hdr, fn, ar, fixed, ho, hfb, rd₁, hw, hobj, hrc⟩ := h
  refine ⟨hdr, fn, ar, fixed, ho, ?_⟩
  have hf1 : 1 ≤ s.mine f := by have := hargs f; simp at this; omega
  have hext : ∀ c o, s.g.V.heap c = some o → 8 ≤ o.extent := fun c o hc => (hl.1.ok hc).2
  have hr0 : s.g.V.heap r = Option.none := hfb.heap_none hext
  have hrf : r ≠ f := fun e => by rw [← e, hr0] at ho; cases ho
  -- the new arguments' slots, written after the release
  have hextR : (fixArgsObj fn ar (fixed ++ args)).extent =
      Layout.closureObjsOff + 8 * fixed.length + 8 * args.length := by
    simp [fixArgsObj, Obj.extent]; omega
  let pA := r + Layout.closureObjsOff + 8 * fixed.length
  let mA := 8 * args.length
  let rdA : ByteReader := fun x => if pA ≤ x ∧ x < pA + mA then s.g.rd x else rd₁ x
  have hwA : WritesOnly s.g.rd rdA r (fixArgsObj fn ar (fixed ++ args)).extent := fun x hx => by
    show (if pA ≤ x ∧ x < pA + mA then s.g.rd x else rd₁ x) = _
    rw [iteF (by simp only [pA, mA]; omega)]; exact hw x hx
  have hunr := hd.inv.1.unref (.inr hr0)
  have hsrc := hd.noSrc_of_mine hf1
  have hnf : ∀ of, s.g.V.heap f = some of → of.2.refs.count r = 0 := fun of hof => by
    rw [hunr.2.2 f of hof]; exact List.count_eq_zero.mpr fun hm => hsrc _ hm rfl
  have hno : ∀ of, s.g.V.heap f = some of → of.1.rc ≠ 1 → ∀ b,
      DropExhausts (s.g.V.heap.incEach of.2.refs) f b → ∀ ob, s.g.V.heap b = some ob →
        ob.2.refs.count r = 0 := by
    intro of _ _ b hb ob hob
    have hv := hd.visible_of_exhausts hf1 (sameBodies_incEach _ _) hb
    rw [hunr.2.2 b ob hob]
    exact List.count_eq_zero.mpr fun hm => hd.noSrc_of_visible hv _ hm rfl
  obtain ⟨U', rfl, -, hr', hag, hrel₁⟩ :=
    ReleaseClosure.toPending hr0 rfl hrf hfb.2.2.2 hext hnf hno hrc
  have hrel' := ReleaseClosure.reframe (h := hrel₁) (rdA := rdA) (p := pA) (m := mA)
    (V := ⟨s.g.V.heap, (r, (fixArgsObj fn ar (fixed ++ args)).extent) :: s.g.V.pending,
      s.g.V.blocks⟩)
    (fun a o ha => by
      have := hfb.2.2.2.1 a o ha; simp only [pA, mA]; rw [hextR] at this; omega)
    hext (fun x hx => iteF (by omega))
  -- the block allocated, its header and fixed arguments written; its size
  -- within the allocator's bound, the closure's arity below `2 ^ 16`
  have hmx : (fixArgsObj fn ar (fixed ++ args)).extent ≤ mallocMax := by
    have hwf := hobj.2.1
    simp only [fixArgsObj, Obj.WF] at hwf
    obtain ⟨-, -, -, -, -, -, -, -, har, hlt⟩ := hwf
    rw [hextR]; simp only [List.length_append] at hlt
    simp only [mallocMax, Layout.closureObjsOff]; omega
  have hnot : (r, (fixArgsObj fn ar (fixed ++ args)).extent) ∉ s.g.raw ++ s.g.resv := fun hm => by
    have := hfb.1; have := hfb.2.2.2.2.1 _ (ht.2.1 _ hm); simp at this; omega
  obtain ⟨mt₂, hmt₂, r₁⟩ := OwnStep.allocInitRunIdle (Q := Q) (hf := hf) (env := fun _ _ _ _ => False)
    s hE hmx ht hidle hfb hwA
  obtain ⟨hd₂, hl₂, -, -⟩ := r₁.ofIdle.anyM.ownFacts hd hl ht
  -- the release, the block pending
  obtain ⟨o, ho₂, -, K, hKS, r₂⟩ := ReleaseClosure.ownRunIdle (env := fun _ _ _ _ => False) _ hrel' hd₂ hl₂
    hidle hf1
    (fun o ho' h1 => by
      have ho'' : s.g.V.heap f = some o := ho'
      rw [ho] at ho''; cases ho''
      exact (hrel hdr fn ar fixed ho).1 h1)
    (fun o ho' h1 => by
      have ho'' : s.g.V.heap f = some o := ho'
      rw [ho] at ho''; cases ho''
      exact (hrel hdr fn ar fixed ho).2 h1)
  have ho₂' : s.g.V.heap f = some o := ho₂
  rw [ho] at ho₂'; cases ho₂'
  dsimp only at r₂
  -- the new arguments written
  have hmt₂r : mt₂ (r, (fixArgsObj fn ar (fixed ++ args)).extent) :=
    (hmt₂ _).2 ⟨.inr hnot, List.mem_cons_self⟩
  have r₃ := OwnStep.initRunIdle (Ψ := Ψ) (A := A) (Q := Q) (hf := hf) (env := fun _ _ _ _ => False)
    (q := pA) (m := mA) (rd' := rd')
    ⟨⟨{ U' with pending := (r, (fixArgsObj fn ar (fixed ++ args)).extent) :: U'.pending },
      fun x => if pA ≤ x ∧ x < pA + mA then rdA x else rd' x,
      fun q => s.g.held q + (ObjBody.closure fn ar fixed).refs.count q - single f q, s.g.L ++ K, s.g.D,
      s.g.dels, (r, (fixArgsObj fn ar (fixed ++ args)).extent) :: s.g.raw, s.g.resv, s.g.marks, s.g.pend⟩,
      fun q => s.mine q + (ObjBody.closure fn ar fixed).refs.count q - single f q, mt₂, s.hfTok, s.callWin⟩
    List.mem_cons_self List.mem_cons_self hmt₂r (by simp only [pA]; omega)
    (by simp only [pA, mA]; omega)
    (fun x hx => by show rd' x = if pA ≤ x ∧ x < pA + mA then rdA x else rd' x; rw [iteF (by omega)])
    (fun b hb hne => by
      have hb' : b ∈ s.g.raw ++ s.g.resv := by
        simp only [List.cons_append, List.mem_cons] at hb; exact hb.resolve_left hne
      have := hfb.2.2.2.2.1 _ (ht.2.1 _ hb'); omega) hidle
  -- the block adopted
  have hcl : ∀ q, (ObjBody.closure fn ar fixed).refs.count q = argRefs fixed q :=
    fixArgsObj_refs_count fn ar fixed
  have hR : ∀ q, (fixArgsObj fn ar (fixed ++ args)).2.refs.count q =
      argRefs fixed q + argRefs args q := fun q => by
    rw [fixArgsObj_refs_count, argRefs_append]
  have hhm := hd.held_ge
  let mt₃ : Nat × Nat → Prop := fun b =>
    (mt₂ b ∨ b ∉ (r, (fixArgsObj fn ar (fixed ++ args)).extent) :: s.g.raw ++ s.g.resv) ∧
      b ∈ (r, (fixArgsObj fn ar (fixed ++ args)).extent) :: s.g.raw ++ s.g.resv
  have r₄ := OwnStep.adoptRunIdle (Ψ := Ψ) (Q := Q) (hf := hf) (env := fun _ _ _ _ => False)
    ⟨⟨{ U' with pending := (r, (fixArgsObj fn ar (fixed ++ args)).extent) :: U'.pending }, rd',
      fun q => s.g.held q + (ObjBody.closure fn ar fixed).refs.count q - single f q, s.g.L ++ K, s.g.D,
      s.g.dels, (r, (fixArgsObj fn ar (fixed ++ args)).extent) :: s.g.raw, s.g.resv, s.g.marks, s.g.pend⟩,
      fun q => s.mine q + (ObjBody.closure fn ar fixed).refs.count q - single f q, mt₃, s.hfTok, s.callWin⟩
    rfl List.mem_cons_self ⟨.inl hmt₂r, List.mem_cons_self⟩ hr'
    (hobj.frame hag) (ZeroPadded.of_not_ctor fun _ _ h => by simp [fixArgsObj] at h) rfl ⟨rfl, rfl⟩
    (fun q => by
      show _ ≤ s.mine q + _ - single f q
      rw [hR, hcl]; have := hargs q; omega)
    (fun q => by
      show _ ≤ s.g.held q + _ - single f q
      rw [hR, hcl]; have := hargs q; have := hhm q; omega) hidle
  have hUe : (U'.addObj r (fixArgsObj fn ar (fixed ++ args))).heap.erase r = U'.heap := funext fun c => by
    by_cases e : c = r
    · rw [e]; simp only [LeanHeap.erase, ↓reduceIte]; exact hr'.symm
    · simp only [LeanHeap.erase, AllocView.addObj, LeanHeap.set, e, ↓reduceIte]
  refine ⟨K, fun b => (mt₃ b ∨ b ∉ (r, (fixArgsObj fn ar (fixed ++ args)).extent) :: s.g.raw ++
      s.g.resv) ∧ b ∈ s.g.raw ++ s.g.resv, by rw [hUe]; exact hKS, fun b => ⟨fun ⟨h₃, hb⟩ => ?_, fun ⟨h₁, hb⟩ =>
      ⟨.inl ⟨.inl ((hmt₂ b).2 ⟨.inl h₁, List.mem_cons_of_mem _ hb⟩), List.mem_cons_of_mem _ hb⟩, hb⟩⟩, ?_⟩
  · have hb' := List.mem_cons_of_mem (r, (fixArgsObj fn ar (fixed ++ args)).extent) hb
    rcases h₃ with ⟨h₂ | h₂, -⟩ | h₃
    · rcases ((hmt₂ b).1 h₂).1 with h | h
      · exact ⟨h, hb⟩
      · exact absurd hb h
    · exact absurd hb' h₂
    · exact absurd hb' h₃
  -- the call keeps all but `f` and the arguments: the release's increments
  -- come before the adoption consumes the fixed arguments
  have hown : ∀ c p (u u' : RunState), (OwnStepM A Ψ Q (fun _ => True) hf c p u u' ∧ u.g.CallIdle ∧
      u'.g.CallIdle) → ∀ q, u'.mine q + c q = u.mine q + p q := fun _ _ _ _ hs q => by
    have := hs.1.consumed q; rw [hs.1.mine_eq]; simp only; omega
  have hA₁ := (r₁.append (r₂.append r₃)).above hown (fun _ _ _ _ h => h.elim)
    (B := fun q => s.mine q - single f q - argRefs args q) fun q => by omega
  have hA₂ := r₄.above hown (fun _ _ _ _ h => h.elim)
    (B := fun q => s.mine q - single f q - argRefs args q) fun q => by
      show _ ≤ s.mine q + _ - single f q - _
      rw [hR, hcl]; have := hargs q; omega
  have := (hA₁.append hA₂).ofOwn (env := env)
  rw [List.erase_cons_head] at this
  refine (this.cast (fun q => ?_) (fun q => ?_)).congrEnd (fun q => ?_) (fun q => ?_)
  · rw [fixArgsObj_refs_count]; simp
  · rw [hcl]; simp
  · show s.g.held q + _ - single f q + single r q - _ = _
    rw [hR, hcl]; have := hargs q; have := hhm q; omega
  · show s.mine q + _ - single f q + single r q - _ = _
    rw [hR, hcl]; have := hargs q; omega

/-- `FixArgs.ownRunIdle` without the idle states. -/
theorem FixArgs.ownRun {Q : Nat → Prop} {hf : Nat → Nat}
    {env : (Nat → Nat) → (Nat → Nat) → RunState → RunState → Prop} {E : RuntimeEnv A}
    (s : RunState) {f : Nat} {args : List Nat} {r : Nat} {V' : AllocView} {rd' : ByteReader}
    (h : FixArgs E f args s.g.V s.g.rd (.ok (r, V', rd')))
    (hE : Packable r) (hd : Discipline Q hf s)
    (hl : s.Laid A hf) (ht : s.g.TokensOK) (hidle : s.g.CallIdle)
    (hargs : ∀ q, argRefs args q + single f q ≤ s.mine q)
    (hrel : ∀ hdr fn ar fixed, s.g.V.heap f = some (hdr, .closure fn ar fixed) →
      (hdr.rc = 1 → StaleOnly s.g.L f ∧ AllocBacked s.g.V f (hdr, .closure fn ar fixed) ∧ ¬ Q f) ∧
      (hdr.rc ≠ 1 →
        (∀ w ∈ (ObjBody.closure fn ar fixed).refs, Q w → ∀ ow, s.g.V.heap w = some ow → ow.1.rc ≤ 0) ∧
        (Q f → hdr.rc ≤ 0) ∧
        (DropExhausts (s.g.V.heap.incEach (ObjBody.closure fn ar fixed).refs) f f →
          AllocBacked s.g.V f (hdr, .closure fn ar fixed)))) :
    ∃ hdr fn ar fixed, s.g.V.heap f = some (hdr, .closure fn ar fixed) ∧
      ∃ (K : List InFlight) (mt : Nat × Nat → Prop),
        ReleaseSkips s.g.V.heap (V'.heap.erase r) f K ∧
        (∀ b, mt b ↔ s.mineTok b ∧ b ∈ s.g.raw ++ s.g.resv) ∧
        GRun (fun c₀ p₀ u₀ u₁ => OwnStepM A Ψ Q (fun _ => True) hf c₀ p₀ u₀ u₁ ∧
            ∀ q, s.mine q - single f q - argRefs args q ≤ u₁.mine q) env
          (fun q => single f q + argRefs (fixed ++ args) q)
          (fun q => argRefs fixed q + single r q) s
          ⟨⟨V', rd', fun q => s.g.held q + single r q - single f q - argRefs args q, s.g.L ++ K, s.g.D,
            s.g.dels, s.g.raw, s.g.resv, s.g.marks, s.g.pend⟩,
            fun q => s.mine q + single r q - single f q - argRefs args q, mt, s.hfTok, s.callWin⟩ :=
  let ⟨hdr, fn, ar, fixed, ho, K, mt, hK, hmt, h⟩ := FixArgs.ownRunIdle (Ψ := Ψ) (env := env) s h hE hd hl ht hidle hargs hrel
  ⟨hdr, fn, ar, fixed, ho, K, mt, hK, hmt, h.mono (fun _ _ _ _ h => ⟨h.1.1, h.2⟩) (fun _ _ _ _ h => h)⟩

/-! ### Dot names at `P = ⊥` (SC-2)

This file's lemmas used with dot notation on a merged name that is an
`abbrev` of a `P`-indexed definition at `P = ⊥`, restated in the `P`
namespace at their merged types, so the dot name resolves on a
hypothesis of the unfolded type too. A later theorem at a general `P`
(SC-2P) takes the name in place of its entry here. -/

/-- `OtherStep.idle` under the dot name of `OtherStepP`, at `P = ⊥`. -/
theorem OtherStepP.idle : type_of% @OtherStep.idle := @OtherStep.idle

/-- `Discipline.callAccessible_ref` under the dot name of `DisciplineP`, at `P = ⊥`. -/
theorem DisciplineP.callAccessible_ref : type_of% @Discipline.callAccessible_ref := @Discipline.callAccessible_ref

/-- `Discipline.incDomain` under the dot name of `DisciplineP`, at `P = ⊥`. -/
theorem DisciplineP.incDomain : type_of% @Discipline.incDomain := @Discipline.incDomain

/-- `Discipline.incDomain_root` under the dot name of `DisciplineP`, at `P = ⊥`. -/
theorem DisciplineP.incDomain_root : type_of% @Discipline.incDomain_root := @Discipline.incDomain_root

end LeanObjectModel
