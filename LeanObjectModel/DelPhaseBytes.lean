/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.DelPhaseEnv
public import LeanObjectModel.SeqWF

/-!
# The bytes the call's run reads (DEL-INTERLEAVED-PHASE)

What the call's own deletion steps read of its run's nodes, as the loop's
reads are modelled (`RunBytes`, through `DelScanRead` and `DelFreeRead`):
the active object's bytes from its cursor on, each queued object's from
its first slot with its top two header bytes readable, and the worklist's
links. The slots the loop skips (boxed scalars, null optional slots,
`delSlots`) are not among them, nor a child's count word. They are kept across every edge of the call's deletion.

- **Reads inside the node's storage**: what the loop reads of a node
  (`DelScanRead`, `DelFreeRead`) lies in its extent past its low six
  header bytes (`NodeBytes.frame`), and a link in its low six bytes. So
  bytes agreeing over the extent past the low six keep the node's reads
  (a write of the low six bytes alone among them), and bytes agreeing
  over the low six keep its link (`LinkChain.frame`); a write of the low
  six bytes can replace the link.
- **Other threads' steps** (`OtherStepT.runBytes`): a node of the run is
  being deleted, held by no thread, so of the step's access classes
  (`OtherStepT.access`) only a deletion's step may change it
  (`OtherStepT.changed_D`); a deletion's step keeps every surviving node
  of the deletion list, entry and bytes: it writes a child's count word or
  link, off the list and apart, or frees its own active node in its block
  (`DelStep.keep_D`). A queued node is no run's active one: not
  another run's (`GState.DelShape.node_unique`) nor its own run's
  (`GState.DelShape.active_not_todo`), so not freed.
- **The call's loop steps** (`OwnDelLoop.runBytes`) and **its start**
  (`OwnDelStart.runBytes`): a child's count update or link write is apart
  from the nodes; the object a push or the start takes into the deletion
  is at `-1`, shared, unmarked and off the list, so visible, and not an
  exempt array (one held exclusively, at 1), so encoded.

Nothing here is trusted: definitions of the invariant and theorems.
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile}

/-- What the deletion loop reads of a node from slot `k` on: each slot's drop and the free. -/
def NodeBytes (rd : ByteReader) (a : Nat) (o : Obj) (k : Nat) : Prop :=
  ∀ j, k ≤ j → DelScanRead rd a o j ∧ DelFreeRead rd a o j

/-- The worklist's links: each queued object's low six header bytes link the next, or null. -/
def LinkChain (rd : ByteReader) : List Nat → Prop
  | [] => True
  | t :: rest => LinkAt rd t (rest.head?.getD 0) ∧ LinkChain rd rest

/-- **The bytes the call's run reads**, as the loop's reads are modelled (`DelScanRead`,
`DelFreeRead`, so not the slots `delSlots` skips): the active object's from its cursor; each
queued object's from its first slot, with its top two header bytes readable; the links. -/
def RunBytes (g : GState) (r : DelRun) : Prop :=
  (∀ a k o, r.active = some (a, k) → g.V.heap a = some o → NodeBytes g.rd a o k) ∧
  (∀ t ∈ r.todo, ∀ o, g.V.heap t = some o →
    NodeBytes g.rd t o 0 ∧ ∀ j < 2, (g.rd (t + Layout.offOther + j)).isSome) ∧
  LinkChain g.rd r.todo

/-! ## What the loop reads lies in the node's storage -/

/-- A read from offset `off ≥ 6` inside the agreed span past the low six bytes. -/
theorem BytesAt.frame6 {rd rd' : ByteReader} {a n off : Nat} {bs : List UInt8}
    (h : BytesAt rd (a + off) bs) (hag : Agree rd rd' (a + 6) (n - 6)) (h6 : 6 ≤ off)
    (hle : off + bs.length ≤ n) : BytesAt rd' (a + off) bs :=
  h.frame hag (by omega) (by omega)

theorem DelHead.frame {rd rd' : ByteReader} {a : Nat} {o : Obj} (hwf : o.WF)
    (hag : Agree rd rd' (a + 6) (o.extent - 6)) (h : DelHead rd a o) : DelHead rd' a o := by
  have h8 := Obj.extent_ge hwf
  obtain ⟨hd, b⟩ := o
  cases b with
  | ctor objs sc =>
    exact BytesAt.frame6 h hag (by decide) (by simp only [Layout.offOther, List.length_cons, List.length_nil]; omega)
  | array cap elems =>
    simp only [Obj.extent, Layout.arrayDataOff] at hag
    exact ⟨BytesAt.frame6 h.1 hag (by decide) (by simp only [Layout.offTag, List.length_cons, List.length_nil]; omega),
      BytesAt.frame6 h.2 hag (by decide) (by simp only [Layout.offSize, leBytes_length]; omega)⟩
  | closure fn ar fs =>
    simp only [Obj.extent, Layout.closureObjsOff] at hag
    exact ⟨BytesAt.frame6 h.1 hag (by decide) (by simp only [Layout.offTag, List.length_cons, List.length_nil]; omega),
      BytesAt.frame6 h.2 hag (by decide) (by simp only [Layout.offNumFixed, leBytes_length]; omega)⟩
  | sarray cap data =>
    exact BytesAt.frame6 h hag (by decide) (by simp only [Layout.offTag, List.length_cons, List.length_nil]; omega)
  | string cap len data =>
    exact BytesAt.frame6 h hag (by decide) (by simp only [Layout.offTag, List.length_cons, List.length_nil]; omega)
  | sealed k size fs =>
    exact BytesAt.frame6 h hag (by decide) (by simp only [Layout.offTag, List.length_cons, List.length_nil]; omega)

theorem DelSizeAt.frame {rd rd' : ByteReader} {a : Nat} {o : Obj} (hwf : o.WF)
    (hag : Agree rd rd' (a + 6) (o.extent - 6)) (h : DelSizeAt rd a o) : DelSizeAt rd' a o := by
  have h8 := Obj.extent_ge hwf
  obtain ⟨hd, b⟩ := o
  cases b with
  | ctor => trivial
  | array cap elems =>
    simp only [Obj.extent, Layout.arrayDataOff] at hag
    exact BytesAt.frame6 h hag (by decide) (by simp only [Layout.offCapacity, leBytes_length]; omega)
  | sarray cap data =>
    simp only [Obj.extent, Layout.sarrayDataOff] at hag
    exact ⟨BytesAt.frame6 h.1 hag (by decide) (by simp only [Layout.offOther, List.length_cons, List.length_nil]; omega),
      BytesAt.frame6 h.2 hag (by decide) (by simp only [Layout.offCapacity, leBytes_length]; omega)⟩
  | string cap len data =>
    simp only [Obj.extent, Layout.stringDataOff] at hag
    exact BytesAt.frame6 h hag (by decide) (by simp only [Layout.offCapacity, leBytes_length]; omega)
  | closure fn ar fs =>
    simp only [Obj.extent, Layout.closureObjsOff] at hag
    exact BytesAt.frame6 h hag (by decide) (by simp only [Layout.offNumFixed, leBytes_length]; omega)
  | sealed => trivial

/-- A slot the deletion loop drops lies in the body, inside the extent. -/
theorem delSlots_bound {a : Nat} {o : Obj} (hwf : o.WF) {x w : Nat} (h : (x, w) ∈ delSlots a o.2) :
    a + 8 ≤ x ∧ x + 8 ≤ a + o.extent := by
  obtain ⟨i, hi, rfl⟩ := delSlots_mem h
  have hlt := (List.getElem?_eq_some_iff.mp hi).1
  obtain ⟨hd, b⟩ := o
  cases b with
  | ctor objs sc =>
    simp only [ObjBody.fields] at hlt
    simp only [slotBase, Obj.extent, Layout.ctorObjsOff]
    have := align8_ge (8 + 8 * objs.length + sc.length)
    omega
  | array cap elems =>
    simp only [Obj.WF] at hwf
    obtain ⟨-, -, -, -, -, -, -, hle⟩ := hwf
    simp only [ObjBody.fields] at hlt
    simp only [slotBase, Obj.extent, Layout.arrayDataOff]
    omega
  | sarray => simp [ObjBody.fields] at hlt
  | string => simp [ObjBody.fields] at hlt
  | closure fn ar fs =>
    simp only [ObjBody.fields] at hlt
    simp only [slotBase, Obj.extent, Layout.closureObjsOff]
    omega
  | sealed k size fs =>
    simp only [Obj.WF] at hwf
    obtain ⟨-, -, -, -, -, -, -, -, hsz, -, hsl⟩ := hwf
    simp only [ObjBody.fields] at hlt
    simp only [slotBase, Obj.extent]
    cases k <;> simp only [OpaqueKind.fixedSize, OpaqueKind.slots] at hsz hsl <;> omega

theorem DelScanRead.frame {rd rd' : ByteReader} {a : Nat} {o : Obj} {k : Nat}
    (hag : Agree rd rd' (a + 6) (o.extent - 6)) (h : DelScanRead rd a o k) :
    DelScanRead rd' a o k := by
  refine ⟨h.1, fun hk => (h.2.1 hk).frame h.1 hag, fun x w hk => ?_⟩
  have hb := delSlots_bound h.1 (List.mem_of_getElem? hk)
  exact BytesAt.frame hag (by omega) (by simp only [leBytes_length]; omega) (h.2.2 x w hk)

theorem DelFreeRead.frame {rd rd' : ByteReader} {a : Nat} {o : Obj} {k : Nat}
    (hag : Agree rd rd' (a + 6) (o.extent - 6)) (h : DelFreeRead rd a o k) :
    DelFreeRead rd' a o k :=
  ⟨h.1, fun hk => (h.2.1 hk).frame h.1 hag, h.2.2.frame h.1 hag⟩

/-- **What the loop reads of a node is kept by bytes agreeing past its low six bytes.** -/
theorem NodeBytes.frame {rd rd' : ByteReader} {a : Nat} {o : Obj} {k : Nat}
    (hag : Agree rd rd' (a + 6) (o.extent - 6)) (h : NodeBytes rd a o k) : NodeBytes rd' a o k :=
  fun j hj => ⟨(h j hj).1.frame hag, (h j hj).2.frame hag⟩

theorem NodeBytes.mono {rd : ByteReader} {a : Nat} {o : Obj} {k k' : Nat} (h : NodeBytes rd a o k)
    (hk : k ≤ k') : NodeBytes rd a o k' :=
  fun j hj => h j (by omega)

/-- An encoded object is what the loop reads of it, from any slot. -/
theorem ObjAt.nodeBytes {rd : ByteReader} {a : Nat} {o : Obj} (h : ObjAt A rd a o) (k : Nat) :
    NodeBytes rd a o k :=
  fun j _ => ⟨h.delScanRead j, h.delFreeRead j⟩

/-- Bytes agreeing over the extent agree past the low six bytes. -/
theorem Agree.past6 {rd rd' : ByteReader} {a n : Nat} (h : Agree rd rd' a n) :
    Agree rd rd' (a + 6) (n - 6) :=
  fun x h1 h2 => h x (by omega) (by omega)

/-- A write of the low six bytes leaves the rest. -/
theorem WritesOnly.past6 {rd rd' : ByteReader} {a m n : Nat} (hw : WritesOnly rd rd' a m)
    (hm : m ≤ 6) : Agree rd rd' (a + 6) n :=
  fun x h1 _ => hw x (.inr (by omega))

theorem LinkChain.frame {rd rd' : ByteReader} :
    ∀ {l : List Nat}, LinkChain rd l → (∀ t ∈ l, Agree rd rd' t 6) → LinkChain rd' l
  | [], _, _ => trivial
  | t :: rest, hc, hag =>
    ⟨BytesAt.frame (hag t List.mem_cons_self) (Nat.le_refl _)
        (by simp only [leBytes_length]; omega) hc.1,
      LinkChain.frame hc.2 fun u hu => hag u (List.mem_cons_of_mem _ hu)⟩

/-! ## The run's bytes across a frame -/

/-- **The run's bytes kept**: each node allocated after as before, its bytes agreeing over
its extent, and each queued node still allocated. -/
theorem RunBytes.keep {g g' : GState} {r : DelRun} (hB : RunBytes g r)
    (hkeep : ∀ a ∈ r.nodes, ∀ o', g'.V.heap a = some o' →
      g.V.heap a = some o' ∧ Agree g.rd g'.rd a o'.extent)
    (hq : ∀ t ∈ r.todo, ∃ o, g'.V.heap t = some o) : RunBytes g' r := by
  obtain ⟨hA, hQ, hL⟩ := hB
  have hmA : ∀ a k, r.active = some (a, k) → a ∈ r.nodes := fun a k ha => by
    simp [DelRun.nodes, ha]
  have hmQ : ∀ t ∈ r.todo, t ∈ r.nodes := fun t ht => List.mem_append_right _ ht
  refine ⟨fun a k o' ha ho' => ?_, fun t ht o' ho' => ?_, ?_⟩
  · obtain ⟨ho, hag⟩ := hkeep a (hmA a k ha) o' ho'
    exact (hA a k o' ha ho).frame hag.past6
  · obtain ⟨ho, hag⟩ := hkeep t (hmQ t ht) o' ho'
    obtain ⟨hn, htop⟩ := hQ t ht o' ho
    have h8 := Obj.extent_ge (hn 0 (Nat.le_refl _)).1.1
    refine ⟨hn.frame hag.past6, fun j hj => ?_⟩
    rw [hag _ (by omega) (by simp only [Layout.offOther]; omega)]
    exact htop j hj
  · refine hL.frame fun t ht => ?_
    obtain ⟨o', ho'⟩ := hq t ht
    obtain ⟨ho, hag⟩ := hkeep t (hmQ t ht) o' ho'
    have h8 := Obj.extent_ge ((hQ t ht o' ho).1 0 (Nat.le_refl _)).1.1
    exact fun x h1 h2 => hag x h1 (by omega)

/-- The cursor one slot on. -/
theorem RunBytes.advance {g : GState} {r : DelRun} {a k : Nat} (hB : RunBytes g r)
    (ha : r.active = some (a, k)) (x : Option (Nat × Nat)) :
    RunBytes g ⟨some (a, k + 1), r.todo, x⟩ := by
  refine ⟨fun a' k' o ha' ho => ?_, hB.2.1, hB.2.2⟩
  simp only [Option.some.injEq, Prod.mk.injEq] at ha'
  obtain ⟨rfl, rfl⟩ := ha'
  exact (hB.1 a k o ha ho).mono (Nat.le_succ k)

/-- The cursor one slot on, and the child pushed: its bytes from its first slot, its top
bytes readable, its link to the old head. -/
theorem RunBytes.push {g : GState} {r : DelRun} {a k w : Nat} (hB : RunBytes g r)
    (ha : r.active = some (a, k))
    (hw : ∀ o, g.V.heap w = some o → NodeBytes g.rd w o 0 ∧
      ∀ j < 2, (g.rd (w + Layout.offOther + j)).isSome)
    (hl : LinkAt g.rd w (r.todo.head?.getD 0)) (x : Option (Nat × Nat)) :
    RunBytes g ⟨some (a, k + 1), w :: r.todo, x⟩ := by
  refine ⟨(hB.advance ha x).1, fun t ht o ho => ?_, ⟨hl, hB.2.2⟩⟩
  rcases List.mem_cons.mp ht with rfl | ht
  · exact hw o ho
  · exact hB.2.1 t ht o ho

/-- The active node dropped. -/
theorem RunBytes.drop {g : GState} {r : DelRun} (hB : RunBytes g r) (x : Option (Nat × Nat)) :
    RunBytes g ⟨none, r.todo, x⟩ :=
  ⟨fun _ _ _ ha => (by cases ha), hB.2.1, hB.2.2⟩

/-- The head popped, active at its first slot. -/
theorem RunBytes.pop {g : GState} {r : DelRun} {t : Nat} {rest : List Nat} (hB : RunBytes g r)
    (ht : r.todo = t :: rest) (x : Option (Nat × Nat)) : RunBytes g ⟨some (t, 0), rest, x⟩ := by
  obtain ⟨-, hQ, hL⟩ := hB
  rw [ht] at hQ hL
  refine ⟨fun a k o ha ho => ?_, fun u hu o ho => hQ u (List.mem_cons_of_mem _ hu) o ho, hL.2⟩
  simp only [Option.some.injEq, Prod.mk.injEq] at ha
  obtain ⟨rfl, rfl⟩ := ha
  exact (hQ _ List.mem_cons_self o ho).1

/-! ## The deletion list's nodes -/

theorem nodup_flatMap_of_mem {α : Type} (f : α → List Nat) :
    ∀ {l : List α} {r : α}, r ∈ l → (l.flatMap f).Nodup → (f r).Nodup
  | b :: l, r, hr, hnd => by
    rw [List.flatMap_cons] at hnd
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hnd.sublist (List.sublist_append_left _ _)
    · exact nodup_flatMap_of_mem f hr (hnd.sublist (List.sublist_append_right _ _))

theorem flatMap_idx_unique {α : Type} (f : α → List Nat) {x : Nat} :
    ∀ {l : List α} {i j : Nat} {r r' : α}, (l.flatMap f).Nodup → l[i]? = some r →
      l[j]? = some r' → x ∈ f r → x ∈ f r' → i = j
  | [], _, _, _, _, _, h, _, _, _ => by simp at h
  | _ :: _, 0, 0, _, _, _, _, _, _, _ => rfl
  | b :: l, 0, j + 1, r, r', hnd, hi, hj, hx, hx' => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
    subst hi
    rw [List.flatMap_cons] at hnd
    have h1 : 0 < (f b).count x := List.count_pos_iff.mpr hx
    have h2 : 0 < (l.flatMap f).count x :=
      List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨r', List.mem_of_getElem? (by simpa using hj), hx'⟩)
    have := List.nodup_iff_count.mp hnd x
    rw [List.count_append] at this
    omega
  | b :: l, i + 1, 0, r, r', hnd, hi, hj, hx, hx' => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
    subst hj
    rw [List.flatMap_cons] at hnd
    have h1 : 0 < (f b).count x := List.count_pos_iff.mpr hx'
    have h2 : 0 < (l.flatMap f).count x :=
      List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨r, List.mem_of_getElem? (by simpa using hi), hx⟩)
    have := List.nodup_iff_count.mp hnd x
    rw [List.count_append] at this
    omega
  | b :: l, i + 1, j + 1, r, r', hnd, hi, hj, hx, hx' => by
    rw [List.flatMap_cons] at hnd
    exact congrArg (· + 1) (flatMap_idx_unique f (hnd.sublist (List.sublist_append_right _ _))
      (by simpa using hi) (by simpa using hj) hx hx')

/-- The deletions' nodes, listed, are distinct. -/
theorem GState.DelShape.nodup {g : GState} (hinv : g.Inv) (hsh : g.DelShape) :
    (g.dels.flatMap DelRun.nodes).Nodup := by
  obtain ⟨_, _, _, hnd, _⟩ := hinv.1
  exact hsh.perm.nodup_iff.mp hnd

/-- **A node is one run's**: two runs sharing a node are at one index. -/
theorem GState.DelShape.node_unique {g : GState} (hinv : g.Inv) (hsh : g.DelShape) {i j : Nat}
    {r r' : DelRun} (hi : g.dels[i]? = some r) (hj : g.dels[j]? = some r') {x : Nat}
    (hx : x ∈ r.nodes) (hx' : x ∈ r'.nodes) : i = j :=
  flatMap_idx_unique DelRun.nodes (hsh.nodup hinv) hi hj hx hx'

/-- A run's active node is none of its queued ones. -/
theorem GState.DelShape.active_not_todo {g : GState} (hinv : g.Inv) (hsh : g.DelShape)
    {r : DelRun} (hr : r ∈ g.dels) {a k : Nat} (ha : r.active = some (a, k)) : a ∉ r.todo := by
  have hnd := nodup_flatMap_of_mem DelRun.nodes hr (hsh.nodup hinv)
  simp only [DelRun.nodes, ha, Option.map_some, Option.toList_some, List.singleton_append] at hnd
  exact (List.nodup_cons.mp hnd).1

/-- An object being deleted is reached by an owning edge from nothing: an owning reach to it
starts at it. -/
theorem OwnedReach.root_of_D {H : LeanHeap} {held : Nat → Nat} {L : List InFlight} {D : List Nat}
    {P roots : Nat → Prop} (hG : GlobalCount H held L D) {a : Nat} (ha : a ∈ D)
    (h : OwnedReach H L P roots a) : roots a := by
  cases h with
  | root h => exact h
  | edge _ ho hlt _ => exact absurd ha (hG.owning_live ho hlt).2

/-- A write of at most a header's bytes into one object leaves every other's storage. -/
theorem agree_of_writes_apart {X : Nat → Prop} {H : LeanHeap} {rd rd' : ByteReader}
    (hlay : H.LaidOff A X rd) {x y n : Nat} {ox oy : Obj} (hx : H x = some ox) (hy : H y = some oy)
    (hne : x ≠ y) (hn : n ≤ 8) (hw : WritesOnly rd rd' y n) : Agree rd rd' x ox.extent :=
  fun z h1 h2 => hw z (by
    have := (hlay.2.1 y oy hy).2
    rcases hlay.2.2 x y ox oy hx hy hne with h | h <;> omega)

/-- The child at an active node's slot is off the deletion list. -/
theorem GState.DelShape.child_notD {g : GState} (hinv : g.Inv) (hsh : g.DelShape) {i a k w : Nat}
    {r : DelRun} {o : Obj} (hr : g.dels[i]? = some r) (ha : r.active = some (a, k))
    (ho : g.V.heap a = some o) (hw : (delRefs o.2)[k]? = some w) : w ∉ g.D :=
  (hinv.1.owning_live ho (hsh.owning hr ha ho hw)).2

/-! ## A deletion step keeps what it does not free -/

/-- **A deletion step keeps every surviving object of the deletion list**, its entry and its
bytes: it writes a child's count word or link, off the list, apart from it, or frees the
active node of its run in that node's block. -/
theorem DelStep.keep_D {X : Nat → Prop} {c : Nat → Nat} {s s' : GState} (h : DelStep A c s s')
    (hinv : s.Inv) (hsh : s.DelShape) (hlay : s.V.LaidOff A X s.rd) {a : Nat} (ha : a ∈ s.D)
    {o' : Obj} (ho' : s'.V.heap a = some o') :
    s.V.heap a = some o' ∧ Agree s.rd s'.rd a o'.extent := by
  have hL := hlay.1
  cases h with
  | @start _ _ b ob hob hbD _ _ _ _ _ _ _ hV hw =>
    rw [hV] at ho'
    exact ⟨ho', agree_of_writes_apart hL ho' hob (fun e => hbD (e ▸ ha)) (by omega) hw⟩
  | @scanLive _ _ i a₀ k w r o₀ ow rc' hr ha₀ ho₀ hw _ hwo _ _ hup =>
    obtain ⟨ow', hwo', hV', hw4, -⟩ := hup
    have hne : a ≠ w := fun e => hsh.child_notD hinv hr ha₀ ho₀ hw (e ▸ ha)
    rw [hV'] at ho'
    simp only [LeanHeap.setRc, hne, ↓reduceIte] at ho'
    exact ⟨ho', agree_of_writes_apart hL ho' hwo hne (by omega) hw4⟩
  | @scanFinal _ _ i a₀ k w r o₀ ow hr ha₀ ho₀ hw _ hwo _ _ _ _ _ _ _ _ hV hw6 =>
    have hne : a ≠ w := fun e => hsh.child_notD hinv hr ha₀ ho₀ hw (e ▸ ha)
    rw [hV] at ho'
    exact ⟨ho', agree_of_writes_apart hL ho' hwo hne (by omega) hw6⟩
  | scanCheck _ _ _ _ _ _ _ _ _ _ _ _ hV hrd =>
    rw [hV] at ho'; exact ⟨ho', fun x _ _ => by rw [hrd]⟩
  | @scanCommit _ _ i a₀ k w t r o₀ ow hr ha₀ _ ho₀ hw hwo _ _ _ _ hup =>
    obtain ⟨ow', hwo', hV', hw4, -⟩ := hup
    have hne : a ≠ w := fun e => hsh.child_notD hinv hr ha₀ ho₀ hw (e ▸ ha)
    rw [hV'] at ho'
    simp only [LeanHeap.setRc, hne, ↓reduceIte] at ho'
    exact ⟨ho', agree_of_writes_apart hL ho' hwo hne (by omega) hw4⟩
  | scanAbort _ _ _ hV hrd => rw [hV] at ho'; exact ⟨ho', fun x _ _ => by rw [hrd]⟩
  | @free _ _ i p k r op _ _ _ _ _ _ hf =>
    obtain ⟨o₁, n, -, hn, hV', hw⟩ := hf
    rw [hV'] at ho'
    have hne : a ≠ p := fun e => by
      subst e; simp [AllocView.freeObj, LeanHeap.erase] at ho'
    simp only [AllocView.freeObj, LeanHeap.erase, hne, ↓reduceIte] at ho'
    refine ⟨ho', fun z h1 h2 => hw z ?_⟩
    rcases (hlay.2.2.2.2.1 _ hn).2.1 a o' ho' hne with h | h <;> omega
  | pop _ _ _ _ hV hrd => rw [hV] at ho'; exact ⟨ho', fun x _ _ => by rw [hrd]⟩
  | finish _ hV hrd => rw [hV] at ho'; exact ⟨ho', fun x _ _ => by rw [hrd]⟩

/-- A deletion step frees only the active node of a run. -/
theorem DelStep.freed_active {c : Nat → Nat} {s s' : GState} (h : DelStep A c s s') {x : Nat}
    {o : Obj} (ho : s.V.heap x = some o) (h0 : s'.V.heap x = none) :
    ∃ (j : Nat) (rj : DelRun) (k : Nat), s.dels[j]? = some rj ∧ rj.active = some (x, k) := by
  cases h with
  | start _ _ _ _ _ _ _ _ _ hV => rw [hV, ho] at h0; cases h0
  | @scanLive _ _ i a k w r o₁ ow rc' _ _ _ _ _ hwo _ _ hup =>
    obtain ⟨ow', hwo', hV', -, -⟩ := hup
    rw [hV'] at h0
    by_cases e : x = w
    · subst e; simp [LeanHeap.setRc, hwo] at h0
    · simp [LeanHeap.setRc, e, ho] at h0
  | scanFinal _ _ _ _ _ _ _ _ _ _ _ _ _ _ hV => rw [hV, ho] at h0; cases h0
  | scanCheck _ _ _ _ _ _ _ _ _ _ _ _ hV => rw [hV, ho] at h0; cases h0
  | @scanCommit _ _ i a k w t r o₁ ow _ _ _ _ _ hwo _ _ _ _ hup =>
    obtain ⟨ow', hwo', hV', -, -⟩ := hup
    rw [hV'] at h0
    by_cases e : x = w
    · subst e; simp [LeanHeap.setRc, hwo] at h0
    · simp [LeanHeap.setRc, e, ho] at h0
  | scanAbort _ _ _ hV => rw [hV, ho] at h0; cases h0
  | @free _ _ i a k r o₁ hr ha _ _ _ _ hf =>
    obtain ⟨o', n, -, -, hV', -⟩ := hf
    by_cases e : x = a
    · subst e; exact ⟨i, r, k, hr, ha⟩
    · rw [hV'] at h0; simp [AllocView.freeObj, LeanHeap.erase, e, ho] at h0
  | pop _ _ _ _ hV => rw [hV, ho] at h0; cases h0
  | finish _ hV => rw [hV, ho] at h0; cases h0

/-! ## Other threads' steps -/

section Other

variable {Ψ : RetPolicy} {Q P : Nat → Prop} {tid : Nat} {cw : Nat → Prop} {hf c p : Nat → Nat}
  {W : List Nat}

/-- **Another thread's step changes an object being deleted only by a deletion's step**: such
an object is allocated, held by no thread, reached by owning edges from nothing, reserved by
no marking, and no root of an operation in flight. -/
theorem OtherStepT.changed_D {s s' : RunState} (h : OtherStepT A Ψ Q P tid cw hf c p s s')
    (hd : DisciplineS Q P hf W s) {a : Nat} (ha : a ∈ s.g.D) (hch : s.g.Changed s'.g a) :
    DelStep A c s.g s'.g := by
  have hG := hd.inv.1
  have h0 : s.g.held a = 0 := (hG.unref (.inl ha)).1
  rcases h.access a (.inl hch) with hn | hoa | ⟨hdl, -⟩ | ⟨-, hres⟩ | ⟨-, hpk⟩ | ⟨-, op, hop, hne, hx⟩
  · obtain ⟨o, ho⟩ := hG.deleting_live ha
    rw [ho] at hn; cases hn
  · rcases hoa.root_of_D hG ha with hlt | ⟨-, hD⟩
    · omega
    · exact absurd ha hD
  · exact hdl
  · exact absurd ha (hd.reserved a hres).2.2
  · have := hpk.root_of_D hG ha
    have := hd.markHeld_le a
    omega
  · have hroot := (GState.OpReach.pendReach hop hx
      (Bool.eq_false_iff.mpr fun ht => hne (h.noCallLoan op ht))).root_of_D hG ha
    rcases GState.PendRoot.live (m := fun q => s.mine q + hf q) hG hd.pendWF
      (fun q => by have := hd.committed q; omega) hroot with hpos | ⟨-, hD⟩
    · omega
    · exact absurd ha hD

/-- **Another thread's step keeps every surviving object of the deletion list**, its entry and
its bytes. -/
theorem OtherStepT.keep_D {X : Nat → Prop} {s s' : RunState} (h : OtherStepT A Ψ Q P tid cw hf c p s s')
    (hd : DisciplineS Q P hf W s) (hlay : s.g.V.LaidOff A X s.g.rd) {a : Nat} (ha : a ∈ s.g.D)
    {o' : Obj} (ho' : s'.g.V.heap a = some o') :
    s.g.V.heap a = some o' ∧ Agree s.g.rd s'.g.rd a o'.extent := by
  by_cases hch : s.g.Changed s'.g a
  · exact (h.changed_D hd ha hch).keep_D hd.inv hd.deletions hlay ha ho'
  · have e : s'.g.V.heap a = s.g.V.heap a := Classical.byContradiction fun hne => hch (.inl hne)
    refine ⟨by rw [← e]; exact ho', Classical.byContradiction fun hna => hch (.inr ?_)⟩
    exact ⟨o', by rw [← e]; exact ho', hna⟩

/-- **The bytes of a run's surviving nodes are kept by another thread's step**: its nodes are
being deleted, so only a deletion's step may change them (`OtherStepT.changed_D`), which keeps
every node it does not free (`DelStep.keep_D`) and frees a run's active node alone, none of
the run's queued ones (`GState.DelShape.node_unique` for another run's,
`GState.DelShape.active_not_todo` for its own). Nothing here ties `r` to the call: if
the step frees `r`'s active node, the result's active part, guarded by the post-state's heap,
says nothing of it. For the call's run, `PhaseCut.env` has the cursor edit and the post-state's
discipline, by which the active node survives. -/
theorem OtherStepT.runBytes {E : List Nat} {s s' : RunState}
    (h : OtherStepT A Ψ Q P tid cw hf c p s s') (hd : DisciplineS Q P hf W s)
    (hlay : s.LaidE A hf E) {i : Nat} {r : DelRun} (hr : s.g.dels[i]? = some r)
    (hB : RunBytes s.g r) : RunBytes s'.g r := by
  have hrm := List.mem_of_getElem? hr
  have hinv := hd.inv
  have hsh := hd.deletions
  refine hB.keep (fun a ha o' ho' => h.keep_D hd hlay.1 (DelRun.mem_D hsh hrm ha) ho')
    fun t ht => ?_
  have htD := DelRun.mem_D hsh hrm (List.mem_append_right _ ht)
  obtain ⟨o, ho⟩ := hinv.1.deleting_live htD
  cases h' : s'.g.V.heap t with
  | some o' => exact ⟨o', rfl⟩
  | none =>
    exfalso
    have hch : s.g.Changed s'.g t := .inl (by rw [h', ho]; nofun)
    obtain ⟨j, rj, k, hj, hak⟩ := (h.changed_D hd htD hch).freed_active ho h'
    have e := hsh.node_unique hinv hj hr (by simp [DelRun.nodes, hak])
      (List.mem_append_right _ ht)
    subst e
    rw [hr] at hj; cases hj
    exact hsh.active_not_todo hinv hrm hak ht

end Other

/-! ## The call's own steps -/

section Own

variable {Q P : Nat → Prop} {hf : Nat → Nat}

/-- An object at `-1`, shared, unmarked and off the deletion list, is encoded in a state laid
out but for exempt objects each held exclusively, at 1. -/
theorem RunState.LaidE.objAt_neg {E : List Nat} {s : RunState} (hlay : s.LaidE A hf E)
    (hx : ∀ d ∈ E, CallExcl s d) {w : Nat} {o : Obj} (ho : s.g.V.heap w = some o)
    (hrc : o.1.rc = -1) (hm : ¬ s.g.Marked w) (hD : w ∉ s.g.D) : ObjAt A s.g.rd w o := by
  refine hlay.1.1.objAt ho fun hX => ?_
  rcases hX with hX | hX | hX
  · exact hD hX
  · exact hX (.root (.inr ⟨⟨o, ho, by rw [hrc]; decide, .inr hm⟩, hD⟩))
  · obtain ⟨o₁, ho₁, h1⟩ := (hx w hX).obj
    rw [ho] at ho₁; cases ho₁
    rw [hrc] at h1; cases h1

/-- **The call's loop step keeps the bytes its run reads**, at the run after it: a count
update (`skip` writes none, `commit` the child's count word) or a link write (`finalMT`, the
child's low six bytes) is apart from the nodes, the child off the deletion list; the child
`finalMT` queues is at `-1`, shared and unmarked (`RunPublic`) and off the list, so encoded;
`free` frees the active node in its block, none of the queued ones; `pop` makes the head
active at its first slot. The single-threaded arms are not the call's (`DelPhaseShape.noST`). -/
theorem OwnDelLoop.runBytes {W E : List Nat} {tid a i : Nat} {act : DelAct} {s s₁ : RunState}
    (h : OwnDelLoop A tid i act s s₁) (hs : DelPhaseShape Q P tid hf W a i s)
    (hd : DisciplineS Q P hf W s) (hlay : s.LaidE A hf E) (hx : ∀ d ∈ E, CallExcl s d)
    {r r₁ : DelRun} (hr : s.g.dels[i]? = some r) (hr₁ : s₁.g.dels[i]? = some r₁)
    (hpub : RunPublic s.g r) (hB : RunBytes s.g r) : RunBytes s₁.g r₁ := by
  have hnost := hs.noST h
  obtain ⟨hat, -, hloop, hstep, -⟩ := h
  have hinv := hd.inv
  have hsh := hd.deletions
  have hL := hlay.1.1
  have hrm := List.mem_of_getElem? hr
  have hi : i < s.g.dels.length := (List.getElem?_eq_some_iff.mp hr).1
  have hset : ∀ X, s₁.g.dels = s.g.dels.set i X → r₁ = X := fun X e => by
    rw [e, List.getElem?_set_self hi] at hr₁
    exact (Option.some.inj hr₁).symm
  generalize (fun _ => 0 : Nat → Nat) = c₀ at hstep
  cases hstep with
  | start => simp [DelAct.isLoop] at hloop
  | @plainLive _ _ i' tid' a' k w => exact absurd rfl (hnost.1 i' tid' a' k w)
  | @finalST _ _ i' tid' a' k w => exact absurd rfl (hnost.2 i' tid' a' k w)
  | @skip _ _ i' tid' a' k w r' o ow rc hr' ha _ _ _ _ _ _ _ _ _ _ hV hrd _ _ _ hdl =>
    simp only [DelAct.idx] at hat; subst hat
    rw [hr] at hr'; cases hr'
    rw [hset _ hdl]
    refine (hB.keep (fun b _ o' ho' => ⟨by rw [← hV]; exact ho', fun x _ _ => by rw [hrd]⟩)
      fun t ht => ?_).advance ha none
    obtain ⟨o₁, ho₁⟩ := hinv.1.deleting_live
      (DelRun.mem_D hsh hrm (List.mem_append_right _ ht))
    exact ⟨o₁, by rw [hV]; exact ho₁⟩
  | @check _ _ i' tid' a' k w r' o ow rc hr' _ _ _ _ _ _ _ _ _ _ _ _ _ hV hrd _ _ _ hdl =>
    simp only [DelAct.idx] at hat; subst hat
    rw [hr] at hr'; cases hr'
    rw [hset _ hdl]
    exact hB.keep (fun b _ o' ho' => ⟨by rw [← hV]; exact ho', fun x _ _ => by rw [hrd]⟩)
      fun t ht => by
        obtain ⟨o₁, ho₁⟩ := hinv.1.deleting_live
          (DelRun.mem_D hsh hrm (List.mem_append_right _ ht))
        exact ⟨o₁, by rw [hV]; exact ho₁⟩
  | @commit _ _ i' tid' a' k w r' o ow hr' ha _ ho hw hwo _ _ _ _ hup _ _ _ hdl =>
    simp only [DelAct.idx] at hat; subst hat
    rw [hr] at hr'; cases hr'
    rw [hset _ hdl]
    obtain ⟨ow', hwo', hV', hw4, -⟩ := hup
    have hwD := hsh.child_notD hinv hr ha ho hw
    have hkeep : ∀ b ∈ r.nodes, ∀ o', s₁.g.V.heap b = some o' →
        s.g.V.heap b = some o' ∧ Agree s.g.rd s₁.g.rd b o'.extent := fun b hb o' ho' => by
      have hne : b ≠ w := fun e => hwD (e ▸ DelRun.mem_D hsh hrm hb)
      rw [hV'] at ho'
      simp only [LeanHeap.setRc, hne, ↓reduceIte] at ho'
      exact ⟨ho', agree_of_writes_apart hL ho' hwo hne (by omega) hw4⟩
    refine (hB.keep hkeep fun t ht => ?_).advance ha none
    have htD := DelRun.mem_D hsh hrm (List.mem_append_right _ ht)
    obtain ⟨o₁, ho₁⟩ := hinv.1.deleting_live htD
    have hne : t ≠ w := fun e => hwD (e ▸ htD)
    exact ⟨o₁, by rw [hV']; simp only [LeanHeap.setRc, hne, ↓reduceIte]; exact ho₁⟩
  | @finalMT _ _ i' tid' a' k w r' o ow hr' ha _ ho hw _ hwo _ hrc _ _ _ _ _ _ hV hw6 hlink _ _ _
      hdl htop =>
    simp only [DelAct.idx] at hat; subst hat
    rw [hr] at hr'; cases hr'
    rw [hset _ hdl]
    have hwD := hsh.child_notD hinv hr ha ho hw
    have hkeep : ∀ b ∈ r.nodes, ∀ o', s₁.g.V.heap b = some o' →
        s.g.V.heap b = some o' ∧ Agree s.g.rd s₁.g.rd b o'.extent := fun b hb o' ho' => by
      have hne : b ≠ w := fun e => hwD (e ▸ DelRun.mem_D hsh hrm hb)
      rw [hV] at ho'
      exact ⟨ho', agree_of_writes_apart hL ho' hwo hne (by omega) hw6⟩
    have hB₁ := hB.keep hkeep fun t ht => by
      obtain ⟨o₁, ho₁⟩ := hinv.1.deleting_live
        (DelRun.mem_D hsh hrm (List.mem_append_right _ ht))
      exact ⟨o₁, by rw [hV]; exact ho₁⟩
    have hm := (hpub w (.slot ha ho (Nat.le_refl _) hw)).2.1
    have hobj := hlay.objAt_neg hx hwo hrc hm hwD
    refine hB₁.push ha (fun o₁ ho₁ => ?_) hlink none
    rw [hV, hwo] at ho₁; cases ho₁
    refine ⟨(hobj.nodeBytes 0).frame (hw6.past6 (Nat.le_refl _)), fun j hj => ?_⟩
    rw [hw6 _ (.inr (by simp only [Layout.offOther]; omega))]
    exact htop j hj
  | @free _ _ i' tid' a' k r' o hr' ha _ ho _ _ _ _ hf _ _ _ hdl =>
    simp only [DelAct.idx] at hat; subst hat
    rw [hr] at hr'; cases hr'
    rw [hset _ hdl]
    obtain ⟨o₁, n, -, hn, hV', hw⟩ := hf
    have hkeep : ∀ b ∈ r.nodes, ∀ o', s₁.g.V.heap b = some o' →
        s.g.V.heap b = some o' ∧ Agree s.g.rd s₁.g.rd b o'.extent := fun b _ o' ho' => by
      rw [hV'] at ho'
      have hne : b ≠ a' := fun e => by
        subst e; simp [AllocView.freeObj, LeanHeap.erase] at ho'
      simp only [AllocView.freeObj, LeanHeap.erase, hne, ↓reduceIte] at ho'
      refine ⟨ho', fun z h1 h2 => hw z ?_⟩
      rcases (hlay.1.2.2.2.2.1 _ hn).2.1 b o' ho' hne with h | h <;> omega
    refine (hB.keep hkeep fun t ht => ?_).drop none
    have htD := DelRun.mem_D hsh hrm (List.mem_append_right _ ht)
    obtain ⟨o₂, ho₂⟩ := hinv.1.deleting_live htD
    have hne : t ≠ a' := fun e => hsh.active_not_todo hinv hrm ha (e ▸ ht)
    exact ⟨o₂, by rw [hV']; simp only [AllocView.freeObj, LeanHeap.erase, hne, ↓reduceIte]; exact ho₂⟩
  | @pop _ _ i' tid' t r' rest hr' _ _ ht _ hV hrd _ _ _ hdl =>
    simp only [DelAct.idx] at hat; subst hat
    rw [hr] at hr'; cases hr'
    rw [hset _ hdl]
    refine (hB.keep (fun b _ o' ho' => ⟨by rw [← hV]; exact ho', fun x _ _ => by rw [hrd]⟩)
      fun u hu => ?_).pop ht none
    obtain ⟨o₁, ho₁⟩ := hinv.1.deleting_live
      (DelRun.mem_D hsh hrm (List.mem_append_right _ hu))
    exact ⟨o₁, by rw [hV]; exact ho₁⟩
  | finish => simp [DelAct.isLoop] at hloop

/-- **The split start's run reads the root's bytes**: the root, at `-1`, is shared, exposed by
the call's release record so unmarked (`DisciplineS.pendPublic`), and off the deletion list,
so encoded; the start writes its count word alone. -/
theorem OwnDelStart.runBytes {W E : List Nat} {tid a : Nat} {c p : Nat → Nat} {s s₁ : RunState}
    (h : OwnDelStart A tid a c p s s₁) (hd : DisciplineS Q P hf W s) (hlay : s.LaidE A hf E)
    (hx : ∀ d ∈ E, CallExcl s d) : RunBytes s₁.g ⟨some (a, 0), [], none⟩ := by
  cases h with
  | start hrec obj rc _ step =>
  cases step with
  | start _ haD _ _ _ _ _ _ _ hV hw4 =>
  rename_i o _
  have hpa : 1 ≤ s.g.pendHeld a := by
    have := GState.pendHeld_erase_release hrec a; simp [single] at this; omega
  have hm := (hd.pendPublic a (.root (.inl hpa))).1
  have hobj := hlay.objAt_neg hx obj rc hm haD
  refine ⟨fun a' k o' ha' ho' => ?_, fun t ht => (by cases ht), trivial⟩
  simp only [Option.some.injEq, Prod.mk.injEq] at ha'
  obtain ⟨rfl, rfl⟩ := ha'
  rw [hV, obj] at ho'; cases ho'
  exact (hobj.nodeBytes 0).frame (hw4.past6 (by omega))

end Own

end LeanObjectModel
