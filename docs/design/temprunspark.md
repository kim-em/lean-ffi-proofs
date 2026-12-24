# TEMPRUNS-PARK: pointer temporaries through the call's writers (design)

Design only. Nothing here is implemented. The definitions named below as trusted would be new trusted text, so they need Kim's review before they are written. The owner is Interference (STATUS.md, TEMPRUNS-PARK). Names are as of the commit that added this file.

## The gap

`TempRunOn` (`LeanObjectModel/TempRunOn.lean`, trusted) labels a call's temporary references to a tracked object `a` along a run over `GRunS.SeqOn`. Its writer edges are labelled by a writer label family (`WrLabel`, TempRunOn.lean:173; the `writer` arm of `TempLabel`, 227-232), whose accounting is the writer component `TempPh.wr` (72).

The only family today is the scalar fill (`ScalarFillLab`, 255-263), which admits writer edges of a scalar fill by their shape, not by the calling function. It is meant for `chunksPadded`'s `Array.replicate`, the one writer on the surveyed big-number paths; that call's embedding as a `TempRunOn` run is done, for `toDecimal`'s split path (OP3-5-WRITERS-DEC: `LeanObjectModel/DecEmbed.lean`, over the trace grammar of `LeanObjectModel/DecGrammar.lean`; STATUS.md). A writer edge that carries a pointer temporary of `a` has no label. Two writers have such edges:
- `lean_mk_array` of a pointer value `v` (object.cpp:2402-2422). For `sz ≥ 1` the first slot takes the owned argument's reference, and the rest are owed and settled by `lean_inc_n(v, sz - 1)` (2413-2420; only for `sz > 1`). For `sz = 0` no slot is stored and the runtime drops `v` (2416-2417).
- the shared path of `lean_copy_expand_array` (2439-2445). It parks its owned reference to the source array (`EdgeWriter.parked`, RelySteps.lean:763-769) and drops it after the loop (2444). Each element is read borrowed from the source and retained for its destination slot (2440-2443), so each copied pointer slot is owed and settled by its own `lean_inc` (a scalar element's `lean_inc` does nothing, lean.h:756, and `EdgeWriter.owes` excludes it, RelySteps.lean:3965-3972). A copied slot to `a` is a new reference, not one the call already held.

## The writer family

One new family plugs into the merged interface. No merged definition or theorem statement changes, subject to G1 below.

Trusted (labels, as `ScalarFillLab` is):
- `PtrWriter`, `PtrWr`: the writer component. A live writer's destination, whether its new references to `a` are enrolled as temporaries, a park tag (the writer parks a tagged temporary of `a`), and its funded slot indices.
- `PtrWriterLab : WrLabel Φ PtrWr`: one arm for each writer edge, each selected by its `PendStepX` or settlement effect.
- `ptrSettleEvents`: a settlement's log, one retain per newly funded tracked slot, with skips taken from the step's actual ledger effect.

Untrusted (proof devices, as `scalarInv` and `scalarFill_ok` are, TempRunOnProofs.lean:1066, 1089):
- `ptrInv (a : Nat) : WrInv PtrWr`: the inventory, for the tracked object `a`. Tagged parks plus funded physical slot indices (`WrInv`, TempRunOnProofs.lean:89).
- `ptrWriter_ok : WrLabOK … (ptrInv a) none`: the family's obligations (TempRunOnProofs.lean:148), including exact slot coverage at the handoff (`Handoff`, 126).

How each writer edge moves the accounting:

| Edge | Effect |
|---|---|
| start (`PendStepX.start`) | Choose enrollment: a fill of `v = a` is enrolled exactly when its argument park is tagged (so a fill cannot enroll its later slots while leaving its first, moved reference spare); a copy chooses enrollment for all its new references to `a`, and separately whether its source park is tagged (only if `src = a`). A tagged park moves one open temporary from `n` (so `n ≥ 1`); an untagged park of `a` must be a spare reference (`n + w.parked a ≤ s.mine a`, the open temporaries still among the call's after the park). Nothing the call holds as a holder is parked (`∀ q ∈ S, w.parked q = 0`): a fill whose argument, or a copy whose source, is a holder parks the call's only reference to it, which neither keeps it a `Holder` nor may drop it from `S` (`WrLabOK.writer`, TempRunOnProofs.lean:169-170), so that input is outside the family. No events. |
| store | An enrolled fill's first store moves the tagged park to funded slot 0. Later pointer stores create debts. No events. |
| passed check | Nothing moves. No events. |
| unchecked settlement (`WriterSettle`, EnvStepX.lean:433) | Only for an enrolled writer and a settlement on `a`: fund the settled slots and log one retain each, with skips from the step's ledger effect. Otherwise nothing moves and nothing is logged. |
| checked landing (`WriterLand`, EnvStepX.lean:451) | Only for an enrolled writer and a batch on `a`: fund the batch and log one write each. Otherwise nothing. |
| finish | Return a tagged park to `n`. An enrolled writer with funded slots hands its destination to the holders `S`, its funded slots exactly its slots to `a`; an unenrolled one hands nothing. No events. A zero-length fill's tagged park returns to `n` here, and the runtime's following `lean_dec(v)`, like a copy's `lean_dec` of its source, comes after the finish with its own label: an atomic or `own` whole drop, or, where the embedding keeps `lean_dec_ref_cold`'s test and add apart (object.cpp:469-476), a split release (`relCheck`, `relLand`, TempRunOn.lean:233-246). |

The run's stock is `n` plus the holders' references to `a`, the tagged parks and the funded slots. Outstanding debts contribute nothing. `TempRunOn.prefix` and `TempRunOn.boundary_sign` (TempRunOnSign.lean:385, 465) apply unchanged. `boundary_sign`'s `E` (`callWriterEntries`, TempRunOn.lean:315) is the outstanding slot debts of all the call's live writers, so a closed log can coexist with `E` nonempty.

## Choices for Kim

1. **One live writer of the call's at a time.** The pinned runtime runs both writer loops consecutively on the calling thread, with no closure call inside either. `GRunS.Seq` admits a fill start followed by a copy start, though, so a singleton component loses model coverage. The alternative is a list of writers keyed by destination, recording the writer's destination at the check if the contract must pair a check with its writer.
2. **Whole-destination enrollment.** A writer either enrolls all its new references to `a` or none. It cannot express a destination that mixes a temporary and a spare reference to `a`, for example a copy of `[a, a]` whose slot 0 is scratch and whose slot 1 is kept. This is the same kind of mix as `lean_nat_gcd a a` (docs/TRUST.md, the `TempRunOn` row). It is acceptable if the consumer proves its holders' references to `a` are all temporaries. Supporting a mix past the finish would need holders that count slots.
3. **An independent source park tag.** For a copy with `src = a`, one park bit per writer tracks the owned source reference until finish, independently of the enrollment.

## Open points

- **G1: a holder's in-place update.** After a shared-path copy's finish hands the destination to `S`, `lean_array_push`'s append writes into it (object.cpp:2466-2472). `TempLabel.own` requires the holders' heap entries unchanged (TempRunOn.lean:221-226), and no atomic arm updates a holder in place, so an append taken as one `OwnStepS.update` edge can't be labelled after the handoff. A finer trace may avoid this with the existing labels: the fresh exclusive array retired, written and re-adopted at the same capacity (`retire`, `store`). Whether the consumer's trace can take that form is for the consumer to show. If it must use the single update edge, the fix is a new arm or a holder-update rule in the trusted `TempLabel`, which would need Kim's review.
- **G2: a check without a selectable batch.** `EdgeWriter.CheckReady` (OtherStepT.lean:70-71) asks for an owed slot holding the target, and a fill's stores done. It does not ensure a batch that `WriterSel` and `WriterPre` (EnvStepX.lean:402-411) can land for that writer: a resumed copy with two debts, one on the target, passes it, but the copy itself has no landing. The check record does not name its writer, so another live writer with an eligible batch on the same target could retire it. Either the one-debt property comes from an embedding that starts at the call's entry, or the passed-check arm requires a `WriterPre` batch with `k ≤ Layout.rcIncMax`.

## Size and staging

The estimate is roughly 550-850 lines of Lean for the definitions and generic proofs, plus 250-450 lines of tests reusing the existing writer fixtures. The first consumer's embedding comes on top of that.

The hardest lemma is the finish handoff: the funded slots exactly the destination's slots to `a`, carried through stores, batched settlements and interference, with the old holders framed.

Staging:
1. Review the trusted labels and the three choices with Kim.
2. Land the family, `ptrWriter_ok` and its tests together.
3. Land the triggering consumer's embedding, which closes the item.
