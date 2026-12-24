# TEMPRUNS-PARK: pointer temporaries through the call's writers (design)

Design only. Nothing here is implemented. The definitions named below as trusted would be new trusted text, so they need Kim's review before they are written. The owner is Interference (STATUS.md, TEMPRUNS-PARK). Names are as of the commit that added this file.

## The gap

`TempRunOn` (`LeanObjectModel/TempRunOn.lean`, trusted) labels a call's temporary references to a tracked object `a` along a run over `GRunS.SeqOn`. Its writer edges are labelled by a writer label family (`WrLabel`, TempRunOn.lean:173; the `writer` arm of `TempLabel`, 227-232), whose accounting is the writer component `TempPh.wr` (68).

The only family today is the scalar fill (`ScalarFillLab`, 255). It covers `chunksPadded`'s `Array.replicate`, the one writer on the surveyed big-number paths. A call that hands a pointer temporary of `a` to an object-array writer has no label. Two writers do this:
- `lean_mk_array` of a pointer value: the first slot takes the argument's reference, and the rest are owed and settled by `lean_inc_n(v, sz - 1)` (object.cpp:2402-2422);
- the shared path of `lean_copy_expand_array`: each copied slot is owed and settled by its own `lean_inc` (object.cpp:2424-2446).

## The writer family

One new family plugs into the merged interface. No merged definition or theorem statement changes, subject to G1 below.

Trusted (labels, as `ScalarFillLab` is):
- `PtrWriter`, `PtrWr`: the writer component. A live writer's destination, whether its new references to `a` are enrolled as temporaries, a park tag (the writer parks a tagged temporary of `a`), and its funded slot indices.
- `PtrWriterLab : WrLabel Φ PtrWr`: one arm for each writer edge, each selected by its `PendStepX` or settlement effect.
- `ptrSettleEvents`: a settlement's log, one retain per newly funded tracked slot, with skips taken from the step's actual ledger effect.

Untrusted (proof devices, as `scalarInv` and `scalarFill_ok` are, TempRunOnProofs.lean:1066, 1089):
- `ptrInv : WrInv PtrWr`: the inventory. Tagged parks plus funded physical slot indices (`WrInv`, TempRunOnProofs.lean:89).
- `ptrWriter_ok : WrLabOK … (ptrInv a) none`: the family's obligations (TempRunOnProofs.lean:148), including exact slot coverage at the handoff (`Handoff`, 126).

How each writer edge moves the accounting:

| Edge | Effect |
|---|---|
| start (`PendStepX.start`) | If tagged, one unit moves from the direct temporaries `n` to the park. No events. |
| store | A fill's first store moves the tagged park to funded slot 0. Later pointer stores create debts. No events. |
| passed check | Nothing moves. No events. |
| unchecked settlement (`WriterSettle`, EnvStepX.lean:433) | Fund the settled slots. Log one retain each, with skips from the step's ledger effect. |
| checked landing (`WriterLand`, EnvStepX.lean:451) | Fund the selected batch. Log one write each. |
| finish | Return the tag to `n`. Hand the destination to the holders `S`, its funded slots exactly its slots to `a`. No events. |

The run's stock is `n` plus the holders' references to `a`, the tagged parks and the funded slots. Outstanding debts contribute nothing. `TempRunOn.prefix` and `TempRunOn.boundary_sign` (TempRunOnSign.lean:385, 465) apply unchanged. Their `E` (`callWriterEntries`, TempRunOn.lean:315) is the outstanding slot debts of all the call's live writers, so a closed log can coexist with `E` nonempty.

## Choices for Kim

1. **One live writer of the call's at a time.** The pinned runtime runs both writer loops consecutively on the calling thread, with no closure call inside either. `GRunS.Seq` admits a fill start followed by a copy start, though, so a singleton component loses model coverage. The alternative is a list of writers keyed by destination, recording the writer's destination at the check if the contract must pair a check with its writer.
2. **Whole-destination enrollment.** A writer either enrolls all its new references to `a` or none. It cannot express a destination that mixes a temporary and a spare reference to `a`, for example a copy of `[a, a]` whose slot 0 is scratch and whose slot 1 is kept. This is the same kind of mix as `lean_nat_gcd a a` (docs/TRUST.md, the `TempRunOn` row). It is acceptable if the consumer proves its holders' references to `a` are all temporaries. Supporting a mix past the finish would need holders that count slots.
3. **An independent source park tag.** For a copy with `src = a`, one park bit per writer tracks the owned source reference until finish, independently of the enrollment.

## Open points

- **G1: a holder's in-place update.** After a shared-path copy's finish hands the destination to `S`, `lean_array_push`'s append writes into it (object.cpp:2466-2472). `TempLabel.own` requires the holders' heap entries unchanged (TempRunOn.lean:221-226), and no atomic arm updates a holder in place, so the push can't be labelled after the handoff. A fix is a new arm or a holder-update rule in the trusted `TempLabel`, which would need Kim's review.
- **G2: a check without a selectable batch.** `EdgeWriter.CheckReady` (OtherStepT.lean:70-71) asks for an owed slot holding the target, and a fill's stores done. It does not ensure a batch that `WriterSel` and `WriterPre` (EnvStepX.lean:402-411) can land: a resumed copy with two debts passes it but has no landing. Either the one-debt property comes from an embedding that starts at the call's entry, or the passed-check arm requires a `WriterPre` batch with `k ≤ Layout.rcIncMax`.

## Size and staging

The estimate is roughly 550-850 lines of Lean for the definitions and generic proofs, plus 250-450 lines of tests reusing the existing writer fixtures. The first consumer's embedding comes on top of that.

The hardest lemma is the finish handoff: the funded slots exactly the destination's slots to `a`, carried through stores, batched settlements and interference, with the old holders framed.

Staging:
1. Review the trusted labels and the three choices with Kim.
2. Land the family, `ptrWriter_ok` and its tests together.
3. Land the triggering consumer's embedding, which closes the item.
