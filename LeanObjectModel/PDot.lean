/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.ApplyIRun
public import LeanObjectModel.BigTemp
public import LeanObjectModel.BigTempHolders
public import LeanObjectModel.BigTempLive
public import LeanObjectModel.CallLift
public import LeanObjectModel.CallLiftI
public import LeanObjectModel.MarkMtCall
public import LeanObjectModel.MarkMtTrack
public import LeanObjectModel.MarkPublish
public import LeanObjectModel.OwnApply
public import LeanObjectModel.OwnForce
public import LeanObjectModel.OwnForceMixed
public import LeanObjectModel.OwnForceShared
public import LeanObjectModel.OwnNest
public import LeanObjectModel.OwnRuns
public import LeanObjectModel.OwnedFootprint
public import LeanObjectModel.RelyAccess
public import LeanObjectModel.RelyPublish
public import LeanObjectModel.RelySteps

/-!
# Dot names on the `P`-indexed definitions at `P = ⊥` (SC-2)

The merged names `OtherStep`, `Discipline`, `ILifts`, `ILiftTrace`,
`MarkSegment`, `MarkFailSegment`, `CodeRunsAt`, `CodeLiftsAt`,
`ILiftsAt`, `ApplyGapTrace` and the rest are `abbrev`s of their `P`
forms at `P = ⊥`. A hypothesis whose type is the `P` form (from
unfolding a `P`-indexed definition: `cases`, `induction`, `obtain`)
looks up dot names in the `P` namespace. Each merged lemma used with dot
notation on one of these types, proved at `P = ⊥` only, is restated here
under the `P` namespace, at its merged type, so `h.facts` and the like
resolve either way. Where a lemma is later proved at a general `P`
(SC-2P), that theorem takes the name and its entry here goes.
-/

@[expose] public section

namespace LeanObjectModel

/-- `OtherStep.busy` under the dot name of `OtherStepP` at `P = ⊥`. -/
theorem OtherStepP.busy : type_of% @OtherStep.busy := @OtherStep.busy

/-- `OtherStep.closureKept` under the dot name of `OtherStepP` at `P = ⊥`. -/
theorem OtherStepP.closureKept : type_of% @OtherStep.closureKept := @OtherStep.closureKept

/-- `OtherStep.count_le` under the dot name of `OtherStepP` at `P = ⊥`. -/
theorem OtherStepP.count_le : type_of% @OtherStep.count_le := @OtherStep.count_le

/-- `OtherStep.frameBody` under the dot name of `OtherStepP` at `P = ⊥`. -/
theorem OtherStepP.frameBody : type_of% @OtherStep.frameBody := @OtherStep.frameBody

/-- `OtherStep.frozenBound` under the dot name of `OtherStepP` at `P = ⊥`. -/
theorem OtherStepP.frozenBound : type_of% @OtherStep.frozenBound := @OtherStep.frozenBound

/-- `OtherStep.idle` under the dot name of `OtherStepP` at `P = ⊥`. -/
theorem OtherStepP.idle : type_of% @OtherStep.idle := @OtherStep.idle

/-- `OtherStep.keepHolder` under the dot name of `OtherStepP` at `P = ⊥`. -/
theorem OtherStepP.keepHolder : type_of% @OtherStep.keepHolder := @OtherStep.keepHolder

/-- `OtherStep.keeps_protected` under the dot name of `OtherStepP` at `P = ⊥`. -/
theorem OtherStepP.keeps_protected : type_of% @OtherStep.keeps_protected := @OtherStep.keeps_protected

/-- `OtherStep.keeps_reserved` under the dot name of `OtherStepP` at `P = ⊥`. -/
theorem OtherStepP.keeps_reserved : type_of% @OtherStep.keeps_reserved := @OtherStep.keeps_reserved

/-- `OtherStep.keeps_unreached` under the dot name of `OtherStepP` at `P = ⊥`. -/
theorem OtherStepP.keeps_unreached : type_of% @OtherStep.keeps_unreached := @OtherStep.keeps_unreached

/-- `OtherStep.laid` under the dot name of `OtherStepP` at `P = ⊥`. -/
theorem OtherStepP.laid : type_of% @OtherStep.laid := @OtherStep.laid

/-- `OtherStep.ledgerClean` under the dot name of `OtherStepP` at `P = ⊥`. -/
theorem OtherStepP.ledgerClean : type_of% @OtherStep.ledgerClean := @OtherStep.ledgerClean

/-- `OtherStep.loanLive` under the dot name of `OtherStepP` at `P = ⊥`. -/
theorem OtherStepP.loanLive : type_of% @OtherStep.loanLive := @OtherStep.loanLive

/-- `OtherStep.markMtCall` under the dot name of `OtherStepP` at `P = ⊥`. -/
theorem OtherStepP.markMtCall : type_of% @OtherStep.markMtCall := @OtherStep.markMtCall

/-- `OtherStep.markMtTrack` under the dot name of `OtherStepP` at `P = ⊥`. -/
theorem OtherStepP.markMtTrack : type_of% @OtherStep.markMtTrack := @OtherStep.markMtTrack

/-- `OtherStep.mono` under the dot name of `OtherStepP` at `P = ⊥`. -/
theorem OtherStepP.mono : type_of% @OtherStep.mono := @OtherStep.mono

/-- `OtherStep.resume` under the dot name of `OtherStepP` at `P = ⊥`. -/
theorem OtherStepP.resume : type_of% @OtherStep.resume := @OtherStep.resume

/-- `OtherStep.stale` under the dot name of `OtherStepP` at `P = ⊥`. -/
theorem OtherStepP.stale : type_of% @OtherStep.stale := @OtherStep.stale

/-- `OtherStep.tok_mem` under the dot name of `OtherStepP` at `P = ⊥`. -/
theorem OtherStepP.tok_mem : type_of% @OtherStep.tok_mem := @OtherStep.tok_mem

/-- `OtherStep.unreached` under the dot name of `OtherStepP` at `P = ⊥`. -/
theorem OtherStepP.unreached : type_of% @OtherStep.unreached := @OtherStep.unreached

/-- `OtherStep.unshared_eq` under the dot name of `OtherStepP` at `P = ⊥`. -/
theorem OtherStepP.unshared_eq : type_of% @OtherStep.unshared_eq := @OtherStep.unshared_eq

/-- `Discipline.callAccessible_ref` under the dot name of `DisciplineP` at `P = ⊥`. -/
theorem DisciplineP.callAccessible_ref : type_of% @Discipline.callAccessible_ref := @Discipline.callAccessible_ref

/-- `Discipline.callReads` under the dot name of `DisciplineP` at `P = ⊥`. -/
theorem DisciplineP.callReads : type_of% @Discipline.callReads := @Discipline.callReads

/-- `Discipline.callReads_at` under the dot name of `DisciplineP` at `P = ⊥`. -/
theorem DisciplineP.callReads_at : type_of% @Discipline.callReads_at := @Discipline.callReads_at

/-- `Discipline.callReads_lift` under the dot name of `DisciplineP` at `P = ⊥`. -/
theorem DisciplineP.callReads_lift : type_of% @Discipline.callReads_lift := @Discipline.callReads_lift

/-- `Discipline.callReads_of_at` under the dot name of `DisciplineP` at `P = ⊥`. -/
theorem DisciplineP.callReads_of_at : type_of% @Discipline.callReads_of_at := @Discipline.callReads_of_at

/-- `Discipline.callee` under the dot name of `DisciplineP` at `P = ⊥`. -/
theorem DisciplineP.callee : type_of% @Discipline.callee := @Discipline.callee

/-- `Discipline.dropPreGlobal` under the dot name of `DisciplineP` at `P = ⊥`. -/
theorem DisciplineP.dropPreGlobal : type_of% @Discipline.dropPreGlobal := @Discipline.dropPreGlobal

/-- `Discipline.footClean` under the dot name of `DisciplineP` at `P = ⊥`. -/
theorem DisciplineP.footClean : type_of% @Discipline.footClean := @Discipline.footClean

/-- `Discipline.footEncodes_visible` under the dot name of `DisciplineP` at `P = ⊥`. -/
theorem DisciplineP.footEncodes_visible : type_of% @Discipline.footEncodes_visible := @Discipline.footEncodes_visible

/-- `Discipline.footprint_visible` under the dot name of `DisciplineP` at `P = ⊥`. -/
theorem DisciplineP.footprint_visible : type_of% @Discipline.footprint_visible := @Discipline.footprint_visible

/-- `Discipline.freeObjectPreGlobal` under the dot name of `DisciplineP` at `P = ⊥`. -/
theorem DisciplineP.freeObjectPreGlobal : type_of% @Discipline.freeObjectPreGlobal := @Discipline.freeObjectPreGlobal

/-- `Discipline.hedge_kept` under the dot name of `DisciplineP` at `P = ⊥`. -/
theorem DisciplineP.hedge_kept : type_of% @Discipline.hedge_kept := @Discipline.hedge_kept

/-- `Discipline.hedge_of_writers` under the dot name of `DisciplineP` at `P = ⊥`. -/
theorem DisciplineP.hedge_of_writers : type_of% @Discipline.hedge_of_writers := @Discipline.hedge_of_writers

/-- `Discipline.hedge_of_writers_held` under the dot name of `DisciplineP` at `P = ⊥`. -/
theorem DisciplineP.hedge_of_writers_held : type_of% @Discipline.hedge_of_writers_held := @Discipline.hedge_of_writers_held

/-- `Discipline.held_clean` under the dot name of `DisciplineP` at `P = ⊥`. -/
theorem DisciplineP.held_clean : type_of% @Discipline.held_clean := @Discipline.held_clean

/-- `Discipline.incDomain` under the dot name of `DisciplineP` at `P = ⊥`. -/
theorem DisciplineP.incDomain : type_of% @Discipline.incDomain := @Discipline.incDomain

/-- `Discipline.incDomain_held` under the dot name of `DisciplineP` at `P = ⊥`. -/
theorem DisciplineP.incDomain_held : type_of% @Discipline.incDomain_held := @Discipline.incDomain_held

/-- `Discipline.incDomain_root` under the dot name of `DisciplineP` at `P = ⊥`. -/
theorem DisciplineP.incDomain_root : type_of% @Discipline.incDomain_root := @Discipline.incDomain_root

/-- `Discipline.keptBalance_le` under the dot name of `DisciplineP` at `P = ⊥`. -/
theorem DisciplineP.keptBalance_le : type_of% @Discipline.keptBalance_le := @Discipline.keptBalance_le

/-- `Discipline.kept_edge` under the dot name of `DisciplineP` at `P = ⊥`. -/
theorem DisciplineP.kept_edge : type_of% @Discipline.kept_edge := @Discipline.kept_edge

/-- `Discipline.markPre` under the dot name of `DisciplineP` at `P = ⊥`. -/
theorem DisciplineP.markPre : type_of% @Discipline.markPre := @Discipline.markPre

/-- `Discipline.mono` under the dot name of `DisciplineP` at `P = ⊥`. -/
theorem DisciplineP.mono : type_of% @Discipline.mono := @Discipline.mono

/-- `Discipline.noSrc_of_mine` under the dot name of `DisciplineP` at `P = ⊥`. -/
theorem DisciplineP.noSrc_of_mine : type_of% @Discipline.noSrc_of_mine := @Discipline.noSrc_of_mine

/-- `Discipline.noUndercount_of_tracked` under the dot name of `DisciplineP` at `P = ⊥`. -/
theorem DisciplineP.noUndercount_of_tracked : type_of% @Discipline.noUndercount_of_tracked := @Discipline.noUndercount_of_tracked

/-- `Discipline.no_zero_reset` under the dot name of `DisciplineP` at `P = ⊥`. -/
theorem DisciplineP.no_zero_reset : type_of% @Discipline.no_zero_reset := @Discipline.no_zero_reset

/-- `Discipline.objAt_of_mine` under the dot name of `DisciplineP` at `P = ⊥`. -/
theorem DisciplineP.objAt_of_mine : type_of% @Discipline.objAt_of_mine := @Discipline.objAt_of_mine

/-- `Discipline.ownedFootprint_iff` under the dot name of `DisciplineP` at `P = ⊥`. -/
theorem DisciplineP.ownedFootprint_iff : type_of% @Discipline.ownedFootprint_iff := @Discipline.ownedFootprint_iff

/-- `Discipline.protect` under the dot name of `DisciplineP` at `P = ⊥`. -/
theorem DisciplineP.protect : type_of% @Discipline.protect := @Discipline.protect

/-- `Discipline.protect_nonzero` under the dot name of `DisciplineP` at `P = ⊥`. -/
theorem DisciplineP.protect_nonzero : type_of% @Discipline.protect_nonzero := @Discipline.protect_nonzero

/-- `Discipline.protected_seen` under the dot name of `DisciplineP` at `P = ⊥`. -/
theorem DisciplineP.protected_seen : type_of% @Discipline.protected_seen := @Discipline.protected_seen

/-- `Discipline.reach_shared` under the dot name of `DisciplineP` at `P = ⊥`. -/
theorem DisciplineP.reach_shared : type_of% @Discipline.reach_shared := @Discipline.reach_shared

/-- `Discipline.visible_of_touches` under the dot name of `DisciplineP` at `P = ⊥`. -/
theorem DisciplineP.visible_of_touches : type_of% @Discipline.visible_of_touches := @Discipline.visible_of_touches

/-- `ILifts.fin` under the dot name of `ILiftsP` at `P = ⊥`. -/
theorem ILiftsP.fin : type_of% @ILifts.fin := @ILifts.fin

/-- `ILifts.run` under the dot name of `ILiftsP` at `P = ⊥`. -/
theorem ILiftsP.run : type_of% @ILifts.run := @ILifts.run

/-- `ILifts.trace` under the dot name of `ILiftsP` at `P = ⊥`. -/
theorem ILiftsP.trace : type_of% @ILifts.trace := @ILifts.trace

/-- `ILifts.traceIdle` under the dot name of `ILiftsP` at `P = ⊥`. -/
theorem ILiftsP.traceIdle : type_of% @ILifts.traceIdle := @ILifts.traceIdle

/-- `ILiftTrace.grun` under the dot name of `ILiftTraceP` at `P = ⊥`. -/
theorem ILiftTraceP.grun : type_of% @ILiftTrace.grun := @ILiftTrace.grun

/-- `ILiftTrace.grun_own` under the dot name of `ILiftTraceP` at `P = ⊥`. -/
theorem ILiftTraceP.grun_own : type_of% @ILiftTrace.grun_own := @ILiftTrace.grun_own

/-- `MarkSegment.at` under the dot name of `MarkSegmentP` at `P = ⊥`. -/
theorem MarkSegmentP.at : type_of% @MarkSegment.at := @MarkSegment.at

/-- `MarkSegment.grun` under the dot name of `MarkSegmentP` at `P = ⊥`. -/
theorem MarkSegmentP.grun : type_of% @MarkSegment.grun := @MarkSegment.grun

/-- `MarkSegment.iRun` under the dot name of `MarkSegmentP` at `P = ⊥`. -/
theorem MarkSegmentP.iRun : type_of% @MarkSegment.iRun := @MarkSegment.iRun

/-- `MarkSegment.ret` under the dot name of `MarkSegmentP` at `P = ⊥`. -/
theorem MarkSegmentP.ret : type_of% @MarkSegment.ret := @MarkSegment.ret

/-- `MarkFailSegment.permitted` under the dot name of `MarkFailSegmentP` at `P = ⊥`. -/
theorem MarkFailSegmentP.permitted : type_of% @MarkFailSegment.permitted := @MarkFailSegment.permitted

/-- `CodeRunsAt.run` under the dot name of `CodeRunsAtP` at `P = ⊥`. -/
theorem CodeRunsAtP.run : type_of% @CodeRunsAt.run := @CodeRunsAt.run

/-- `CodeLiftsAt.codeRunsAt` under the dot name of `CodeLiftsAtP` at `P = ⊥`. -/
theorem CodeLiftsAtP.codeRunsAt : type_of% @CodeLiftsAt.codeRunsAt := @CodeLiftsAt.codeRunsAt

/-- `CodeLiftsAt.iLiftsAt` under the dot name of `CodeLiftsAtP` at `P = ⊥`. -/
theorem CodeLiftsAtP.iLiftsAt : type_of% @CodeLiftsAt.iLiftsAt := @CodeLiftsAt.iLiftsAt

/-- `ILiftsAt.codeRunIdle` under the dot name of `ILiftsAtP` at `P = ⊥`. -/
theorem ILiftsAtP.codeRunIdle : type_of% @ILiftsAt.codeRunIdle := @ILiftsAt.codeRunIdle

/-- `ILiftsAt.codeRunsAt` under the dot name of `ILiftsAtP` at `P = ⊥`. -/
theorem ILiftsAtP.codeRunsAt : type_of% @ILiftsAt.codeRunsAt := @ILiftsAt.codeRunsAt

/-- `ApplyGapTrace.facts` under the dot name of `ApplyGapTraceP` at `P = ⊥`. -/
theorem ApplyGapTraceP.facts : type_of% @ApplyGapTrace.facts := @ApplyGapTrace.facts

/-- `ApplyGapTrace.tokKept` under the dot name of `ApplyGapTraceP` at `P = ⊥`. -/
theorem ApplyGapTraceP.tokKept : type_of% @ApplyGapTrace.tokKept := @ApplyGapTrace.tokKept

end LeanObjectModel
