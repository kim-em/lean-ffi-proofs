/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.DelQuiet

/-!
# The quiet corollary for the bytes (DEL-CMP-QUIET)

Not trusted (docs/TRUST.md, *Not trusted*): a premise on the other threads'
edges and lemmas over it; no definition of a step or a run changed.

Against an `.ok` outcome of the atomic drop at the split start, whose
deletion frees `F` from the entry heap `H₀` and whose bytes are `rdA`
(`DeletionBytes`), the bytes `DeletionBytes` leaves unspecified are the
freed objects' storage, their entry extents and the entry blocks recorded at
them (`freedStore`). Where each other thread's edge of a walk reaching its exit keeps,
at each address of the support whose entry lifetime is live before it, the
heap entry, the membership of the deletion set and the blocks recorded there
(`QuietCount`), and every byte of a client set `R` (`QuietBytes`), the exit's bytes on `R` off the freed storage are `rdA`'s
(`DelWalk.quiet_bytes`), and each object of the support the landing keeps,
the four bytes of its count word in `R`, holds the landing's count at the
exit (`DelWalk.quiet_countWord`, which does not ask for `DeletionBytes`). The
proof carries, along the cuts, the entry bytes on `R` off the freed storage
and off the survivors' count words, and each survivor's current count, while
the cut's heap has an object at its address, on the bytes of its word in `R`
off the freed storage (`QuietBytesInv`): the call's own steps write only a count word of the
support (a survivor's, with its new count, or a freed object's), a freed
object's header (a claim's link) and a freed object's block (a free). At a
walk with no other threads' edges the premises are vacuous:
`OwnDelRunOnly.bytes_final` has the own-only run's bytes, which
`DelSameResult` does not compare.
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile}
variable {Ψ : RetPolicy} {Q₀ Q P : Nat → Prop} {tid : Nat} {hf : Nat → Nat}

/-! ## The freed storage and the premise -/

/-- **The landing's freed storage** (not trusted): a byte in the entry
extent of an object the landing frees, or in an entry block recorded at
one. What `DeletionBytes`' first clause excludes besides the changed
survivors' count words. -/
def freedStore (H₀ : LeanHeap) (blocks₀ : List (Nat × Nat)) (F : List Nat) (x : Nat) : Prop :=
  ∃ c ∈ F, (∃ o, H₀ c = some o ∧ c ≤ x ∧ x < c + o.extent) ∨
    (∃ n, (c, n) ∈ blocks₀ ∧ c ≤ x ∧ x < c + n)

/-- **The other threads' edges are quiet on `R` for the bytes** (not
trusted): each other thread's edge of the spine `sp` over the trace `tr`
from `s` keeps every byte of the client set `R`. The corollaries ask it of
all of `R`, freed storage included; a caller whose other threads reuse freed
storage narrows `R` to `R x ∧ ¬ freedStore H₀ B₀ F x`, with the same
conclusion. -/
def QuietBytes (s : RunState) (tr : List RunStep) (sp : List DelEdge) (R : Nat → Prop) : Prop :=
  ∀ m e i₁, sp[m]? = some (.env e i₁) → ∀ x, R x →
    (cutAt s tr (m + 1)).g.rd x = (cutAt s tr m).g.rd x

/-- Another thread's edges are quiet on any bytes where there are none. -/
theorem QuietBytes.of_noenv {s : RunState} {tr : List RunStep} {sp : List DelEdge}
    {R : Nat → Prop} (h : ∀ e ∈ sp, ∀ ed i₁, e ≠ .env ed i₁) : QuietBytes s tr sp R :=
  fun _ e i₁ hm => (h _ (List.mem_of_getElem? hm) e i₁ rfl).elim

/-! ## The support's count words at the split start -/

section Entry

variable {s : RunState} {a : Nat}

/-- **Every address of the support has a count word at the split start**
(not trusted): a freed object's, as what the drop exhausts
(`DropExhausts.touches`), a referenced one's, as a freed object's referent;
both by the drop's domain (`DropCountWords`). -/
theorem quietT_countWordAt
    (hpre : DropPreGlobal A s.g.held (single a) s.g.L s.g.D a s.g.V s.g.rd)
    {F : List Nat} {HA : LeanHeap} (hD : Deletion s.g.V.heap a F HA) {x : Nat}
    (hx : quietT s.g.V.heap F x = true) : CountWordAt A s.g.V s.g.rd x := by
  obtain ⟨-, -, -, -, hcw, -⟩ := hpre
  by_cases hxF : x ∈ F
  · exact hcw x (hD.dropExhausts hxF).touches
  · have hpos : 0 < edgesFrom s.g.V.heap F x := by simpa [quietT, hxF] using hx
    obtain ⟨b, hbF, ob, hob, hxr⟩ := exists_of_edgesFrom_pos hpos
    exact hcw x (.inr ⟨b, ob, hD.dropExhausts hbF, hob, hxr⟩)

/-- A freed object's header is freed storage. -/
theorem freedStore_header
    (hpre : DropPreGlobal A s.g.held (single a) s.g.L s.g.D a s.g.V s.g.rd)
    {F : List Nat} {HA : LeanHeap} (hD : Deletion s.g.V.heap a F HA) {w : Nat} (hw : w ∈ F)
    (y : Nat) (h1 : w ≤ y) (h2 : y < w + 8) : freedStore s.g.V.heap s.g.V.blocks F y := by
  obtain ⟨o, ho, -, -, -, hext, -⟩ := quietT_countWordAt hpre hD (x := w) (by simp [quietT, hw])
  have : 8 ≤ o.extent := hext
  exact ⟨w, hw, .inl ⟨o, ho, h1, by omega⟩⟩

/-- A survivor's address is a header's, eight-aligned. -/
theorem quietT_align
    (hpre : DropPreGlobal A s.g.held (single a) s.g.L s.g.D a s.g.V s.g.rd)
    {F : List Nat} {HA : LeanHeap} (hD : Deletion s.g.V.heap a F HA) {w : Nat}
    (hw : quietT s.g.V.heap F w = true) : w % 8 = 0 := by
  obtain ⟨-, -, hao, -⟩ := quietT_countWordAt hpre hD hw
  exact hao.2.1

/-- **A survivor's count word is not freed storage** (not trusted): every
entry block recorded at a freed object (each valid, `DropFrees`) covers its
extent and is apart from every other entry object, whose header it would
otherwise overlap. -/
theorem not_freedStore_word
    (hpre : DropPreGlobal A s.g.held (single a) s.g.L s.g.D a s.g.V s.g.rd)
    {F : List Nat} {HA : LeanHeap} (hD : Deletion s.g.V.heap a F HA) {w : Nat}
    (hwT : quietT s.g.V.heap F w = true) (hwF : w ∉ F) {i : Nat} (hi : i < 4) :
    ¬ freedStore s.g.V.heap s.g.V.blocks F (w + i) := by
  obtain ⟨ow, how, -, -, -, hext, -⟩ := quietT_countWordAt hpre hD hwT
  have hext' : 8 ≤ ow.extent := hext
  have hfr := hpre.2.2.2.2.2
  rintro ⟨c, hcF, hc⟩
  have hcw : w ≠ c := fun e => hwF (e ▸ hcF)
  obtain ⟨oc, hoc⟩ := hD.mem_live hcF
  obtain ⟨-, hab, -, -, hbl⟩ := hfr c (hD.dropExhausts hcF) oc hoc
  have apart : ∀ n, (c, n) ∈ s.g.V.blocks → c + n ≤ w ∨ w + ow.extent ≤ c := fun n hn =>
    (hbl n hn).1.2.1 w ow how hcw
  rcases hc with ⟨o, ho, h1, h2⟩ | ⟨n, hn, h1, h2⟩
  · rw [hoc] at ho; cases ho
    obtain ⟨n, hn⟩ := hab.block
    obtain ⟨⟨⟨o', ho', hle⟩, -⟩, -⟩ := hbl n hn
    rw [hoc] at ho'; cases ho'
    have := apart n hn
    omega
  · have := apart n hn
    omega

end Entry

/-! ## The byte invariant -/

/-- **The bytes of a cut against the split start's** (not trusted): every
byte of `R` off the freed storage and off every survivor's count word is
`rd₀`'s; every byte of `R` off the freed storage in a survivor's count word,
while the cut's heap has an object there, holds that byte of that object's
count. A survivor is an address of the
support (`quietT`) the landing does not free. -/
def QuietBytesInv (H₀ : LeanHeap) (B₀ : List (Nat × Nat)) (F : List Nat) (rd₀ : ByteReader)
    (R : Nat → Prop) (g : GState) : Prop :=
  (∀ x, R x → ¬ freedStore H₀ B₀ F x →
      (∀ w, quietT H₀ F w = true → w ∉ F → x < w ∨ w + 4 ≤ x) → g.rd x = rd₀ x) ∧
  ∀ w o i, quietT H₀ F w = true → w ∉ F → g.V.heap w = some o → i < 4 → R (w + i) →
    ¬ freedStore H₀ B₀ F (w + i) → g.rd (w + i) = (rcBytes o.1.rc)[i]?

section Inv

variable {H₀ : LeanHeap} {B₀ : List (Nat × Nat)} {F : List Nat} {rd₀ : ByteReader}
  {R : Nat → Prop} {g g' : GState}

/-- A state keeping the survivors' heap entries and the bytes of `R` off
the freed storage keeps the invariant. -/
theorem QuietBytesInv.keep (hI : QuietBytesInv H₀ B₀ F rd₀ R g)
    (hH : ∀ w, quietT H₀ F w = true → w ∉ F → g'.V.heap w = g.V.heap w)
    (hrd : ∀ x, ¬ freedStore H₀ B₀ F x → R x → g'.rd x = g.rd x) :
    QuietBytesInv H₀ B₀ F rd₀ R g' :=
  ⟨fun x hR hx hout => by rw [hrd x hx hR]; exact hI.1 x hR hx hout,
    fun w o i hwT hwF hw hi hR hx => by
      rw [hrd _ hx hR]
      exact hI.2 w o i hwT hwF (by rw [← hH w hwT hwF]; exact hw) hi hR hx⟩

/-- A count update at an address of the support keeps the invariant: a
freed object's word is freed storage; a survivor's word then holds its new
count; every other survivor's word is apart, both eight-aligned. -/
theorem QuietBytesInv.rcUpdate {f : Int → Int} {w : Nat} (hI : QuietBytesInv H₀ B₀ F rd₀ R g)
    (hup : RcUpdate f w g.V g.rd g'.V g'.rd) (hw8 : w % 8 = 0)
    (hS8 : ∀ v, quietT H₀ F v = true → v ∉ F → v % 8 = 0) (hwT : quietT H₀ F w = true)
    (hF8 : ∀ v ∈ F, ∀ y, v ≤ y → y < v + 8 → freedStore H₀ B₀ F y) :
    QuietBytesInv H₀ B₀ F rd₀ R g' := by
  obtain ⟨o, ho, hV, hwo, hby⟩ := hup
  refine ⟨fun x hR hx hout => ?_, fun v ov i hvT hvF hv hi hR hx => ?_⟩
  · by_cases hin : w ≤ x ∧ x < w + 4
    · by_cases hwF : w ∈ F
      · exact absurd (hF8 w hwF x hin.1 (by omega)) hx
      · have := hout w hwT hwF
        omega
    · rw [hwo x (by omega)]
      exact hI.1 x hR hx hout
  · by_cases hvw : v = w
    · subst hvw
      rw [hV] at hv
      simp only [LeanHeap.setRc, ite_true, ho, Option.map_some, Option.some.injEq] at hv
      subst hv
      rw [hby i (by rw [rcBytes_length]; exact hi)]
      exact (List.getElem?_eq_getElem _).symm
    · have hv8 := hS8 v hvT hvF
      rw [hwo (v + i) (by omega)]
      refine hI.2 v ov i hvT hvF ?_ hi hR hx
      rw [hV] at hv
      simpa [LeanHeap.setRc, hvw] using hv

/-- **A loop step keeps the invariant** (not trusted), given what the walk
knows of it: the child it reads is in the support, a child it claims and an
object it frees are freed by the landing, a freed object's blocks are entry
blocks; the survivors are eight-aligned and the freed objects' headers freed
storage. -/
theorem QuietBytesInv.step {act : DelAct} {c : Nat → Nat} (hI : QuietBytesInv H₀ B₀ F rd₀ R g)
    (h : DelStepAt A act c g g') (hloop : act.isLoop = true) (hV : g'.V = act.viewAfter g.V)
    (hS8 : ∀ v, quietT H₀ F v = true → v ∉ F → v % 8 = 0)
    (hF8 : ∀ v ∈ F, ∀ y, v ≤ y → y < v + 8 → freedStore H₀ B₀ F y)
    (hrd : ∀ w, act.reads? = some w → quietT H₀ F w = true)
    (hcl : ∀ w, act.claims? = some w → w ∈ F)
    (hfr : ∀ b, act.freeOf? = some b → b ∈ F ∧ ∀ n, (b, n) ∈ g.V.blocks → (b, n) ∈ B₀) :
    QuietBytesInv H₀ B₀ F rd₀ R g' := by
  have hro : ∀ x, ¬ act.WritesAt g.V x → g'.rd x = g.rd x := fun x hx => h.rd_off hx
  cases h with
  | start => simp [DelAct.isLoop] at hloop
  | finish => simp [DelAct.isLoop] at hloop
  | @plainLive _ _ _ _ _ _ w _ _ _ _ _ _ _ _ _ _ hcw _ hup _ _ _ _ _ =>
    obtain ⟨_, -, hao, -⟩ := hcw
    exact hI.rcUpdate hup hao.2.1 hS8 (hrd w rfl) hF8
  | @commit _ _ _ _ _ _ w _ _ _ _ _ _ _ _ _ _ _ hcw _ hup _ _ _ _ _ =>
    obtain ⟨_, -, hao, -⟩ := hcw
    exact hI.rcUpdate hup hao.2.1 hS8 (hrd w rfl) hF8
  | @finalST _ _ _ _ _ _ w =>
    refine hI.keep (fun _ _ _ => by rw [hV]; rfl) fun x hx _ => hro x fun hw => ?_
    simp only [DelAct.WritesAt] at hw
    exact hx (hF8 w (hcl w rfl) x hw.1 (by omega))
  | @finalMT _ _ _ _ _ _ w =>
    refine hI.keep (fun _ _ _ => by rw [hV]; rfl) fun x hx _ => hro x fun hw => ?_
    simp only [DelAct.WritesAt] at hw
    exact hx (hF8 w (hcl w rfl) x hw.1 (by omega))
  | @free _ _ _ _ b =>
    obtain ⟨hbF, hbB⟩ := hfr b rfl
    refine hI.keep (fun w _ hwF => ?_) fun x hx _ => hro x fun hw => ?_
    · have hwb : w ≠ b := fun e => hwF (e ▸ hbF)
      rw [hV]
      simp [DelAct.viewAfter, AllocView.freeObj, LeanHeap.erase, hwb]
    · simp only [DelAct.WritesAt] at hw
      obtain ⟨n, hn, h1, h2⟩ := hw
      exact hx ⟨b, hbF, .inr ⟨n, hbB n hn, h1, h2⟩⟩
  | skip =>
    exact hI.keep (fun _ _ _ => by rw [hV]; rfl) fun x _ _ => hro x (by simp [DelAct.WritesAt])
  | check =>
    exact hI.keep (fun _ _ _ => by rw [hV]; rfl) fun x _ _ => hro x (by simp [DelAct.WritesAt])
  | pop =>
    exact hI.keep (fun _ _ _ => by rw [hV]; rfl) fun x _ _ => hro x (by simp [DelAct.WritesAt])

end Inv

/-! ## Along the walk -/

section Walk

variable {a : Nat} {c p : Nat → Nat} {s s₁ : RunState} {tr : List RunStep} {sp : List DelEdge}

/-- The run a free acts on has the freed object active. -/
theorem DelStepAt.free_active {c' : Nat → Nat} {g g' : GState} {i t b : Nat}
    (h : DelStepAt A (.free i t b) c' g g') :
    ∃ r k, g.dels[i]? = some r ∧ r.active = some (b, k) := by
  cases h with
  | free hr ha => exact ⟨_, _, hr, ha⟩

/-- A child a label claims is a node of the run after it. -/
theorem DelAct.claims_mem_nodes {act : DelAct} {r : DelRun} {w : Nat}
    (h : act.claims? = some w) : w ∈ (act.runAfter r).nodes := by
  cases act <;> simp [DelAct.claims?] at h <;> subst h <;> simp [DelAct.runAfter, DelRun.nodes]

/-- The split start carries the invariant. -/
theorem QuietBytesInv.start (hs : OwnDelStart A tid a c p s s₁)
    (hpre : DropPreGlobal A s.g.held (single a) s.g.L s.g.D a s.g.V s.g.rd)
    {F : List Nat} {HA : LeanHeap} (hD : Deletion s.g.V.heap a F HA) {R : Nat → Prop} :
    QuietBytesInv s.g.V.heap s.g.V.blocks F s.g.rd R s₁.g := by
  obtain ⟨-, -, -, -, hV, -, -, -, -, -, -, hrd⟩ := hs.frameAt
  have hoff : ∀ x, ¬ freedStore s.g.V.heap s.g.V.blocks F x → s₁.g.rd x = s.g.rd x :=
    fun x hx => hrd x (Classical.byContradiction fun hn =>
      hx (freedStore_header hpre hD hD.root_mem x (by omega) (by omega)))
  refine ⟨fun x _ hx _ => hoff x hx, fun w o i hwT _ hw hi _ hx => ?_⟩
  rw [hoff _ hx]
  obtain ⟨o', ho', -, -, hby, -⟩ := quietT_countWordAt hpre hD hwT
  rw [hV] at hw
  rw [hw] at ho'; cases ho'
  rw [hby i (by rw [rcBytes_length]; exact hi)]
  exact (List.getElem?_eq_getElem _).symm

/-- **The byte invariant at every cut of a quiet walk to its exit** (not
trusted). -/
theorem DelWalk.bytes_at (hs : OwnDelStart A tid a c p s s₁)
    (hw : DelWalk A Ψ Q P tid hf true 0 s₁ tr sp)
    (hpre : DropPreGlobal A s.g.held (single a) s.g.L s.g.D a s.g.V s.g.rd)
    {F : List Nat} {HA : LeanHeap} (hD : Deletion s.g.V.heap a F HA)
    (hq : QuietCount s₁ tr sp (quietT s.g.V.heap F))
    {R : Nat → Prop} (hb : QuietBytes s₁ tr sp R) :
    ∀ m, m ≤ tr.length →
      QuietBytesInv s.g.V.heap s.g.V.blocks F s.g.rd R (cutAt s₁ tr m).g := by
  obtain ⟨k, hlen, htrlen, hk, hpref, -⟩ := hw.finish_pos
  have hres := hw.quiet hs hpre hD hq
  have hsurv : ∀ w, quietT s.g.V.heap F w = true → w ∉ F → ∀ j, j ≤ tr.length →
      liveAt s₁ tr w j = some 0 := fun w hT hF _ hj =>
    liveAt_zero_le hj (hres.2.2.1 w hT hF).1
  have hS8 : ∀ v, quietT s.g.V.heap F v = true → v ∉ F → v % 8 = 0 :=
    fun _ hv _ => quietT_align hpre hD hv
  have hF8 : ∀ v ∈ F, ∀ y, v ≤ y → y < v + 8 → freedStore s.g.V.heap s.g.V.blocks F y :=
    fun _ hv => freedStore_header hpre hD hv
  obtain ⟨N, hN₀⟩ := hD.lifo
  have hN : delLoop s.g.V.heap N (delCnt₀ s.g.V.heap) a [] = some F := hN₀
  intro m
  induction m with
  | zero => intro _; rw [cutAt_zero]; exact QuietBytesInv.start hs hpre hD
  | succ m ih =>
    intro hm
    have hI := ih (by omega)
    obtain ⟨e, he⟩ : ∃ e, sp[m]? = some e := ⟨sp[m], List.getElem?_eq_getElem (by omega)⟩
    cases e with
    | loop j act =>
      have hmk : m < k := by
        have : m ≠ k := fun h => by subst h; rw [hk] at he; cases he
        omega
      have hfin' : ∀ e ∈ sp.take m, e.isFinish = false := fun e h' =>
        hpref e (List.take_subset_take_left _ (by omega) h')
      have htk := take_succ_of_getElem? he
      have hfin'' : ∀ e ∈ sp.take (m + 1), e.isFinish = false := fun e h' => by
        rw [htk] at h'
        rcases List.mem_append.mp h' with h' | h'
        · exact hfin' e h'
        · simp only [List.mem_singleton] at h'; subst h'; rfl
      have hl := hw.loop_at he
      obtain ⟨hat, -, hloop, hstep, -⟩ := hl
      obtain ⟨_, -, -, hV, -⟩ := (hw.loop_at he).effect
      have hPm := hw.proj_at hs hpre hD hq m (by omega) hfin'
      have hj := hw.loop_cursor he
      have hr := hw.run_at hs.runInv.run m hfin'
      rw [← hj] at hr
      refine hI.step hstep hloop hV hS8 hF8
        (fun w hw' => (hw.reads_entry hpre hD he hr hPm (.inr hw')).1) (fun w hw' => ?_)
        (fun b hb' => ?_)
      · have hP1 := hw.proj_at hs hpre hD hq (m + 1) (by omega) hfin''
        rw [htk, runOf_snoc] at hP1
        exact hP1.nodes_sub hN w (DelAct.claims_mem_nodes hw')
      · cases act with
        | free i t b' =>
          simp only [DelAct.freeOf?, Option.some.injEq] at hb'
          subst hb'
          obtain ⟨r', k', hr', ha⟩ := hstep.free_active
          simp only [DelAct.idx] at hat
          subst hat
          rw [hr] at hr'; cases hr'
          have hbn : b' ∈ (runOf ⟨some (a, 0), [], none⟩ (sp.take m)).nodes := by
            rw [DelRun.nodes_of_active ha]; exact List.mem_cons_self
          obtain ⟨hbT, hbl⟩ := hPm.node_live hbn
          refine ⟨hPm.nodes_sub hN b' hbn, fun n hn => ?_⟩
          have := (hw.blocks_keep hq hbT m (by omega) hbl (n := n)).mp hn
          rwa [hs.view_eq] at this
        | _ => simp [DelAct.freeOf?] at hb'
    | env e' i₁ =>
      exact hI.keep (fun w hT hF => (hq m e' i₁ he w hT (hsurv w hT hF m (by omega))).1)
        fun x _ hR => hb m e' i₁ he x hR
    | finish j =>
      obtain ⟨-, -, hV, hrd, -⟩ := (hw.finish_at he).frameAt
      exact hI.keep (fun _ _ _ => by rw [hV]) fun _ _ _ => by rw [hrd]

end Walk

/-! ## The quiet corollary for the bytes -/

section Quiet

variable {a : Nat} {c p : Nat → Nat} {s s₁ : RunState} {tr : List RunStep} {sp : List DelEdge}

/-- A survivor whose count the landing changes is in the support: no
reference from `F`, no drop, its count kept. -/
theorem Deletion.changed_quietT {H₀ HA : LeanHeap} {F : List Nat} (hD : Deletion H₀ a F HA)
    {x : Nat} {o o' : Obj} (ho : H₀ x = some o) (ho' : HA x = some o')
    (hne : o'.1.rc ≠ o.1.rc) : quietT H₀ F x = true ∧ x ∉ F := by
  have hxF : x ∉ F := fun h => by rw [hD.freed x h] at ho'; cases ho'
  refine ⟨?_, hxF⟩
  obtain ⟨rc', hdec, hx'⟩ := hD.survivors x o ho hxF
  rw [ho'] at hx'; cases hx'
  cases e : edgesFrom H₀ F x with
  | zero =>
    rw [e] at hdec
    simp only [decN, Option.some.injEq] at hdec
    exact absurd hdec.symm hne
  | succ n => simp [quietT, e]

/-- **The quiet corollary for the bytes** (not trusted): a walk of the
call's split deletion that reaches its exit, against an atomic drop's
deletion at the split start (`DropPreGlobal`) with its bytes
(`DeletionBytes`, to `rdA`), quiet on the deletion's support for the counts
and on the client set `R` for the bytes, ends with `rdA`'s bytes at every
byte of `R` off the landing's freed storage. -/
theorem DelWalk.quiet_bytes (hs : OwnDelStart A tid a c p s s₁)
    (hw : DelWalk A Ψ Q P tid hf true 0 s₁ tr sp)
    (hpre : DropPreGlobal A s.g.held (single a) s.g.L s.g.D a s.g.V s.g.rd)
    {F : List Nat} {HA : LeanHeap} (hD : Deletion s.g.V.heap a F HA) {rdA : ByteReader}
    (hDB : DeletionBytes s.g.V.blocks s.g.V.heap HA F s.g.rd rdA)
    (hq : QuietCount s₁ tr sp (quietT s.g.V.heap F))
    {R : Nat → Prop} (hb : QuietBytes s₁ tr sp R) :
    ∀ x, R x → ¬ freedStore s.g.V.heap s.g.V.blocks F x →
      (RunStep.last s₁ tr).g.rd x = rdA x := by
  intro x hR hx
  have hI := hw.bytes_at hs hpre hD hq hb tr.length (Nat.le_refl _)
  rw [cutAt_length] at hI
  have hres := hw.quiet hs hpre hD hq
  have hHA : ∀ w, quietT s.g.V.heap F w = true → w ∉ F →
      (RunStep.last s₁ tr).g.V.heap w = HA w := fun w hT hF => (hres.2.2.1 w hT hF).2.1
  obtain ⟨hB1, hB2⟩ := hDB
  by_cases hc : ∃ c o o', s.g.V.heap c = some o ∧ HA c = some o' ∧ o'.1.rc ≠ o.1.rc ∧
      c ≤ x ∧ x < c + 4
  · obtain ⟨c, o, o', hc, hc', hne, h1, h2⟩ := hc
    obtain ⟨hcT, hcF⟩ := hD.changed_quietT hc hc' hne
    have hx' : c + (x - c) = x := by omega
    have e1 := hI.2 c o' (x - c) hcT hcF (by rw [hHA c hcT hcF]; exact hc') (by omega)
      (by rw [hx']; exact hR) (by rw [hx']; exact hx)
    have e2 := hB2 c o o' hc hc' hne (x - c) (by rw [rcBytes_length]; omega)
    rw [hx'] at e1 e2
    rw [e1, e2]
    exact List.getElem?_eq_getElem _
  · have hA : rdA x = s.g.rd x := by
      refine hB1 x (fun c hcF o hco => ?_) (fun c hcF n hn => ?_) (fun c o o' hco hco' hne => ?_)
      · exact Classical.byContradiction fun hn =>
          hx ⟨c, hcF, .inl ⟨o, hco, by omega, by omega⟩⟩
      · exact Classical.byContradiction fun hn' =>
          hx ⟨c, hcF, .inr ⟨n, hn, by omega, by omega⟩⟩
      · exact Classical.byContradiction fun hn =>
          hc ⟨c, o, o', hco, hco', hne, by omega, by omega⟩
    rw [hA]
    by_cases hwx : ∃ w, quietT s.g.V.heap F w = true ∧ w ∉ F ∧ w ≤ x ∧ x < w + 4
    · obtain ⟨w, hwT, hwF, h1, h2⟩ := hwx
      obtain ⟨o, ho, -, -, hby, -⟩ := quietT_countWordAt hpre hD hwT
      obtain ⟨rc', -, hw'⟩ := hD.survivors w o ho hwF
      have hx' : w + (x - w) = x := by omega
      have e1 := hI.2 w _ (x - w) hwT hwF (by rw [hHA w hwT hwF]; exact hw') (by omega)
        (by rw [hx']; exact hR) (by rw [hx']; exact hx)
      have hrc : rc' = o.1.rc := Classical.byContradiction fun hne =>
        hc ⟨w, o, _, ho, hw', hne, h1, h2⟩
      have e2 := hby (x - w) (by rw [rcBytes_length]; omega)
      rw [hx'] at e1 e2
      rw [e1, e2, hrc]
      exact List.getElem?_eq_getElem _
    · exact hI.1 x hR hx fun w hT hF => Classical.byContradiction fun hn =>
        hwx ⟨w, hT, hF, by omega, by omega⟩

/-- **The survivors' count words at the exit** (not trusted): under the
premises of `DelWalk.quiet_bytes` but the atomic drop's bytes
(`DeletionBytes`), `QuietBytes` on `R` kept, each object of the support the
landing keeps, the four bytes of its count word in `R`, holds the landing's
count at the exit, changed or not; its word is not freed storage
(`not_freedStore_word`). -/
theorem DelWalk.quiet_countWord (hs : OwnDelStart A tid a c p s s₁)
    (hw : DelWalk A Ψ Q P tid hf true 0 s₁ tr sp)
    (hpre : DropPreGlobal A s.g.held (single a) s.g.L s.g.D a s.g.V s.g.rd)
    {F : List Nat} {HA : LeanHeap} (hD : Deletion s.g.V.heap a F HA)
    (hq : QuietCount s₁ tr sp (quietT s.g.V.heap F))
    {R : Nat → Prop} (hb : QuietBytes s₁ tr sp R)
    {x : Nat} {o : Obj} (hxT : quietT s.g.V.heap F x = true) (hx : HA x = some o)
    (hR : ∀ i < 4, R (x + i)) :
    BytesAt (RunStep.last s₁ tr).g.rd x (rcBytes o.1.rc) := by
  have hxF : x ∉ F := fun h => by rw [hD.freed x h] at hx; cases hx
  have hI := hw.bytes_at hs hpre hD hq hb tr.length (Nat.le_refl _)
  rw [cutAt_length] at hI
  have hres := hw.quiet hs hpre hD hq
  intro i hi
  rw [rcBytes_length] at hi
  rw [hI.2 x o i hxT hxF (by rw [(hres.2.2.1 x hxT hxF).2.1]; exact hx) hi (hR i hi)
    (not_freedStore_word hpre hD hxT hxF hi)]
  exact List.getElem?_eq_getElem _

end Quiet

/-! ## The sequenced window -/

section Window

variable {a : Nat} {c p : Nat → Nat} {s s₁ : RunState}

/-- **The sequenced window, with the bytes** (not trusted):
`SeqRD.window_quiet`'s conclusion, each `.ok` outcome's bytes `rdA`
added: its deletion's bytes (`DeletionBytes`), and, where the walk reaches
its exit and is quiet for the counts, for every byte set `R` it is quiet
on, the exit's bytes on `R` off the freed storage are `rdA`'s. -/
theorem SeqRD.window_quiet_bytes {W : List Nat} {rcT : Int} {temp : Bool} {tr : List RunStep}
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
    OwnDelStart A tid a c p s s₁ ∧
      ∃ (d : Bool) (tr₁ tr₂ : List RunStep) (sp : List DelEdge),
        tr = tr₁ ++ tr₂ ∧
        DelWalk A Ψ Q P tid hf d 0 s₁ tr₁ sp ∧
        ((d = false ∧ tr₂ = []) ∨
          (d = true ∧
            SeqRD A Ψ Q₀ Q P tid hf
              (GRunS.endW W s (⟨true, c, p, s₁⟩ :: tr₁)) (.base .idle)
              (RunStep.last s₁ tr₁) tr₂ φₑ)) ∧
        (∀ (VA : AllocView) (rdA : ByteReader),
          DecRefCold a s.g.V s.g.rd (.ok (VA, rdA)) →
          ∃ (F : List Nat) (HA : LeanHeap),
            Deletion s.g.V.heap a F HA ∧
            VA = { s.g.V with heap := HA, blocks := s.g.V.blocks.filter fun b => b.1 ∉ F } ∧
            DeletionBytes s.g.V.blocks s.g.V.heap HA F s.g.rd rdA ∧
            (d = true → QuietCount s₁ tr₁ sp (quietT s.g.V.heap F) →
              QuietCountResult s₁ tr₁ sp (quietT s.g.V.heap F) F VA ∧
              ∀ R : Nat → Prop, QuietBytes s₁ tr₁ sp R →
                ∀ x, R x → ¬ freedStore s.g.V.heap s.g.V.blocks F x →
                  (RunStep.last s₁ tr₁).g.rd x = rdA x)) := by
  obtain ⟨hst, -, d, tr₁, tr₂, sp, htr, hw, hend, -⟩ :=
    SeqRD.window_acct h₀ h₁ hQ₀ hM Ex hbase hdel henv hcut
  refine ⟨hst, d, tr₁, tr₂, sp, htr, hw, hend, fun VA rdA hcold => ?_⟩
  obtain ⟨o, ho, hrc⟩ : ∃ o : Obj, s.g.V.heap a = some o ∧ o.1.rc = -1 := by
    cases hst with
    | start _ obj rc => exact ⟨_, obj, rc⟩
  obtain ⟨o', ho', hm⟩ := hcold
  rw [ho] at ho'; cases ho'
  have h1 : decRefCold o.1.rc = none := by rw [hrc]; decide
  rw [h1] at hm
  obtain ⟨F, HA, hD, hVA, hDB⟩ := hm
  refine ⟨F, HA, hD, hVA, hDB, fun hd hq => ?_⟩
  subst hd
  subst hVA
  exact ⟨hw.quiet hst hpre hD hq, fun R hb => hw.quiet_bytes hst hpre hD hDB hq hb⟩

end Window

/-! ## The own-only runs -/

/-- **The own-only run's bytes** (not trusted): `DelSameResult` compares no
bytes; a run of the call's split deletion with no other thread's edge ends
with the atomic landing's bytes everywhere off the landing's freed storage
(`DelWalk.quiet_bytes` on the run as a walk, `OwnDelRunOnly.toWalk`, both
premises vacuous). -/
theorem OwnDelRunOnly.bytes_final {hf : Nat → Nat} {W : List Nat}
    {c p : Nat → Nat} {tid a : Nat} {s sA sB : RunState} {tr : List (DelAct × RunState)}
    (h : OwnDelRunOnly A tid a s tr sB) (hA : OwnRel A tid hf W (.final a) c p s sA) :
    ∃ F, Deletion s.g.V.heap a F sA.g.V.heap ∧
      ∀ x, ¬ freedStore s.g.V.heap s.g.V.blocks F x → sB.g.rd x = sA.g.rd x := by
  obtain ⟨F, H', hD, hH, hDB, hpre⟩ : ∃ F H', Deletion s.g.V.heap a F H' ∧
      sA.g.V.heap = H' ∧ DeletionBytes s.g.V.blocks s.g.V.heap H' F s.g.rd sA.g.rd ∧
      DropPreGlobal A s.g.held (single a) s.g.L s.g.D a s.g.V s.g.rd := by
    cases hA with
    | @final _ _ _ o L₂ _ obj rc pre cold _ skips L =>
      obtain ⟨o', ho', hm⟩ := cold
      rw [obj] at ho'; cases ho'
      have h1 : decRefCold o.1.rc = none := by rw [rc]; decide
      rw [h1] at hm
      obtain ⟨F, H', hD, hV, hDB⟩ := hm
      exact ⟨F, H', hD, by rw [hV], hDB, pre⟩
  obtain ⟨_, _, s₁, trW, sp, hs, hw, hlast, hne, -, -⟩ := h.toWalk [] (fun _ => True) (fun _ => True) hf
  refine ⟨F, by rw [hH]; exact hD, fun x hx => ?_⟩
  rw [← hlast]
  exact hw.quiet_bytes hs hpre hD hDB (QuietCount.of_noenv hne) (QuietBytes.of_noenv hne)
    (R := fun _ => True) x trivial hx

end LeanObjectModel
