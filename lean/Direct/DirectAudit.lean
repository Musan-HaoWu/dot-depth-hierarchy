import V6ChainMachine
import V6Witness
import V6Eventual
import V6Gap
import V6Product
import V6Precision
import V6Splitting
import V6Annotation
import V6Tags
import V6Rows
import V6Table
import V6Forest
import V6Size
import V6Counterexample
import DirectRateResult
import DirectVisits
import DirectConclusion
import DirectFamilies
import DirectPower
import DirectRanges
import Lean.Util.CollectAxioms

/- This audit checks the direct lemmas. It never supplies a decision procedure. -/
open Lean
namespace DirectAudit
def checkedNames : Array Name := #[
    `Direct.SplitSystem.uniform, `Direct.failedTests, `Direct.families,
    `Direct.minimal, `DirectTests.Finite.Rates.compare_next, `DirectTests.Finite.Rates.split_grade,
    `Direct.Graded.Frame.universal, `Direct.Graded.Frame.oneTree, `Direct.Graded.Frame.singleRoot,
    `Direct.Graded.Frame.valid, `Direct.Graded.Frame.compress, `Direct.Graded.Frame.refineFrom,
    `Direct.Graded.Frame.choose, `Direct.Graded.Frame.allGrades, `Direct.Graded.Frame.read_univ,
    `Direct.Graded.Frame.recover, `Direct.Graded.Frame.constant_round, `Direct.Graded.Frame.test_height,
    `Direct.Limits.System.readSaturated, `Direct.Limits.System.decorate, `Direct.Limits.System.singleTest,
    `Direct.Limits.System.jointRoot, `Direct.Limits.System.commonAbove, `Direct.Limits.System.sound,
    `Direct.Limits.Levels.treeMiddle, `Direct.Limits.Levels.treeInputs, `Direct.Limits.Levels.treeRealization,
    `Direct.Limits.Levels.supplyTree_step, `Direct.Limits.Levels.treeWitness, `Direct.Limits.Levels.supplyTree_project,
    `Direct.Limits.RealData.finite, `Direct.Limits.RealData.oldVariants, `Direct.Variant.readings,
    `Direct.Variant.position, `DirectTests.byAtoms, `Direct.Graded.Frame.fixedRoot,
    `Direct.Graded.Frame.readings_iff, `Direct.Graded.Frame.pathBound, `Direct.Graded.Frame.outerBound,
    `Direct.Graded.Frame.pinnedTest, `Direct.Graded.Frame.forest_iff, `Direct.Graded.Frame.cell_iff,
    `Direct.Graded.Frame.cell_congr, `Direct.Graded.Frame.evaluate_iff, `Direct.Graded.Frame.table_covers,
    `Direct.Graded.Frame.table_size, `Direct.Graded.Counterexample.incompatible, `Direct.Graded.Counterexample.fails_refinement,
    `Direct.Graded.retag_sized, `Direct.Graded.unretag, `Direct.Limits.System.allReadings,
    `Direct.Limits.System.allLevels, `Direct.Limits.System.allTemplates, `Direct.Limits.System.tuple_iff,
    `Direct.Limits.System.separating_iff, `Direct.Limits.System.allRowTests, `Direct.Limits.Levels.supplyTree_spec,
    `Direct.Limits.Levels.supplyTree_iff, `Direct.Limits.Levels.supplyTree_read, `Direct.Limits.Levels.supplyTree_of_real,
    `Direct.Limits.QuotientData.models_iff_tagged, `Direct.Limits.QuotientData.eraseTrue, `Direct.Limits.QuotientData.forgetReal,
    `Direct.Limits.QuotientData.forgetWide, `Direct.Limits.QuotientData.jointRead, `Direct.Limits.erase_reads_iff,
    `Direct.Limits.erase_wf, `DirectTests.Finite.nested, `Direct.Visits.binaryHeight,
    `Direct.Visits.height, `Direct.Visits.tree, `Direct.Visits.splitLetters,
    `Direct.Limits.System.Cuts.splitOnQuotients, `Direct.Limits.Task.splitList, `TCS178.foldPieces,
    `TCS178.listPieces, `TCS178.manyCover, `Direct.Limits.Slice.cardinality,
    `Direct.Limits.Stage.idempotentPreimage, `Direct.Limits.Stage.observationEquality, `Direct.Limits.Task.splitPower,
    `Direct.Limits.Task.lifted, `Direct.View.classes, `Direct.View.classOrder,
    `Direct.View.build, `Direct.Limits.Space.canonical, `Direct.Limits.Space.align,
    `Direct.Aligned.maps, `Direct.Limits.Stage.replaceAt, `Direct.Tower.covers_trans,
    `Direct.Tower.visible_eq, `Direct.Requests.price, `Direct.Requests.lettersAF,
    `Direct.Selection.letters, `Direct.Selection.badIntervals, `Direct.Tower.eventual_reference,
    `Direct.Tower.descending, `DirectTests.Precision.interleave, `DirectTests.Precision.gapRect,
    `DirectTests.Precision.polyRect, `DirectTests.Precision.polyClosed, `DirectTests.Precision.shuffle,
    `DirectTests.Precision.poly_ops, `DirectTests.Finite.sharedTable, `DirectTests.Finite.concreteMoves,
    `DirectTests.Finite.stateMoves, `DirectTests.Finite.smallMoves, `DirectTests.Finite.imageRows_pr,
    `DirectTests.Finite.imageRow_iff, `DirectTests.Finite.fullRows, `DirectTests.Finite.ClassTable.pairs,
    `DirectTests.Finite.ClassTable.cover, `DirectTests.Finite.ClassTable.tuple, `DirectTests.Finite.Rates.restrict_pr,
    `DirectTests.Finite.Rates.read_restrict, `DirectTests.Finite.Rates.add_cons, `DirectTests.Finite.Rates.action_pr,
    `DirectTests.Finite.Rates.action_eval, `DirectTests.Finite.Rates.monoidTransfer, `DirectTests.Finite.Rates.transferStable,
    `DirectTests.Finite.Rates.quotient_split, `DirectTests.Finite.Rates.coverage, `DirectTests.Finite.Rates.parity,
    `Direct.Tower.covers_refl, `Direct.Tower.covers_reverse, `TCS178.zeroCoord,
    `TCS178.partition, `TCS178.Blocks.partition, `TCS178.packLayout,
    `TCS178.piecesBound, `Direct.Limits.System.Cuts.fiberAt, `Direct.Limits.System.Cuts.jointSplitAt,
    `Direct.Limits.Stage.splitJoint, `Direct.Limits.Stage.firstOccurrence, `Direct.Limits.Stage.obsStable,
    `Direct.Limits.Task.coverGenerators, `Direct.Limits.Task.uniformCoverage, `Direct.Limits.Stage.truthLift,
    `Direct.Tower.covers_iff, `Direct.Limits.Levels.mask_iff, `Direct.Limits.System.chainCriterion,
    `Direct.Limits.System.chainsOfTransfer, `DirectTests.Finite.ordered_transfer, `DirectTests.Finite.large,
    `DirectTests.singletonPower, `DirectTests.Finite.computed_transfer, `DirectTests.Finite.state_transfer,
    `DirectTests.Finite.Rates.generators_correct, `DirectTests.eventualPowers, `Direct.Limits.admRestrict,
    `Direct.Limits.Stage.obsMono, `Direct.Tower.covers_down, `Direct.Colour.simon_linear,
    `Direct.Colour.Green.byClass, `Direct.Colour.Green.seat_count, `Direct.Colour.Green.Walk.start,
    `Direct.Colour.Green.Chain.path, `Direct.Colour.Green.Segment.loops, `Direct.Colour.boundedHeight,
    `Direct.Limits.oldSize, `Direct.Limits.stride_le, `Direct.Limits.Task.forest,
    `Direct.Limits.Task.combine, `Direct.Limits.Task.step, `Direct.Limits.System.uniformAdjoin,
    `Direct.Limits.Levels.liftOneAt, `Direct.Tower.addAt, `DirectTests.Finite.Rates.tableAt_comp,
    `DirectTests.Finite.Rates.tableAt_spec, `DirectTests.Finite.Rates.height_pr, `DirectTests.Finite.Rates.fac_pr,
    `DirectTests.Finite.Rates.pieces_pr, `DirectTests.Finite.Rates.layers_pr, `DirectTests.Finite.Rates.oldMass_pr,
    `DirectTests.Finite.Rates.points_comp, `DirectTests.Finite.Rates.values_comp, `DirectTests.Finite.Rates.radius_comp,
    `DirectTests.Finite.Rates.count_comp, `DirectTests.Finite.Rates.slots_comp, `DirectTests.Finite.Rates.theta_comp,
    `DirectTests.Finite.Rates.minimum_comp, `DirectTests.Finite.Rates.next_comp, `DirectTests.Finite.Rates.iter_comp,
    `DirectTests.Finite.Rates.split_comp, `DirectTests.Finite.Rates.power_comp, `DirectTests.Finite.Rates.rounds_comp,
    `DirectTests.Finite.Rates.cover_comp, `DirectTests.Finite.Rates.single_comp, `DirectTests.Finite.Rates.rate_comp,
    `DirectTests.Finite.Rates.add_comp, `DirectTests.Finite.Rates.points_eq, `DirectTests.Finite.Rates.radius_eq,
    `DirectTests.Finite.Rates.count_eq, `DirectTests.Finite.Rates.slots_eq, `DirectTests.Finite.Rates.theta_eq,
    `DirectTests.Finite.Rates.minimum_eq, `DirectTests.Finite.Rates.next_eq, `DirectTests.Finite.Rates.iter_eq,
    `DirectTests.Finite.Rates.split_eq, `DirectTests.Finite.Rates.power_eq, `DirectTests.Finite.Rates.rounds_eq,
    `DirectTests.Finite.Rates.cover_eq, `DirectTests.Finite.Rates.single_eq, `DirectTests.Finite.Rates.mass_eq,
    `DirectTests.Finite.Rates.rate_eq, `DirectTests.Finite.Rates.add_eq, `DirectTests.Finite.Rates.inputBound_comp,
    `DirectTests.Finite.Rates.parameter_comp, `DirectTests.Finite.Rates.parameter_eq, `DirectTests.Finite.Rates.split_large,
    `DirectTests.Finite.Rates.split_empty, `DirectTests.Finite.Rates.byHeight_comp, `DirectTests.Finite.Rates.cover_by_height,
    `DirectTests.Finite.Rates.split_correct, `DirectTests.Finite.Rates.cover_correct, `DirectTests.Finite.Rates.single_correct,
    `DirectTests.Finite.Rates.add_correct, `DirectTests.Finite.Rates.uniform, `DirectTests.Finite.Rates.revised,
    `DirectTests.Finite.chart_iff, `DirectTests.Finite.test_pr, `DirectTests.Finite.finiteKernel,
    `DirectTests.Finite.refinement, `DirectTests.Finite.equiv_iff, `DirectTests.Finite.equiv_pr,
    `DirectTests.Finite.representatives, `DirectTests.Finite.reps_length, `DirectTests.Finite.table_computable,
    `DirectTests.Finite.rows_eq, `DirectTests.Finite.alphabet_spec, `DirectTests.Finite.names_spec,
    `DirectTests.Finite.threshold_pr, `DirectTests.Finite.threshold_eq, `DirectTests.Finite.numeric_semi,
    `DirectTests.Finite.bound_eq, `DirectTests.Finite.attempt_iff, `DirectTests.Finite.mono_iff,
    `DirectTests.Finite.prod_iff, `DirectTests.Finite.map_iff, `DirectTests.Finite.real_iff,
    `DirectTests.Finite.conv_ok, `DirectTests.Finite.up_ok, `DirectTests.Finite.enlarge_ok,
    `DirectTests.Finite.idem_iff, `DirectTests.Finite.joint_sound, `DirectTests.Finite.joint_complete,
    `DirectTests.Finite.jobs_pr, `DirectTests.Finite.ready_model, `DirectTests.Finite.one_iff,
    `DirectTests.Finite.checkAt_iff, `DirectTests.Finite.checkAt_pr, `DirectTests.Finite.canonical_peak,
    `DirectTests.Finite.row_iff, `DirectTests.Finite.run_iff, `DirectTests.Finite.pass_iff,
    `DirectTests.Finite.fail_iff, `DirectTests.Finite.inner_done, `DirectTests.Finite.uniform_test,
    `DirectTests.Finite.tail_exists, `DirectTests.Finite.successful_tail, `DirectTests.Finite.batch_computable,
    `DirectTests.Finite.first_batch, `DirectTests.Finite.ordered_reports, `DirectTests.Finite.ordered_member,
    `DirectTests.Finite.full_computable, `DirectTests.Finite.uniform_machine, `TCS500.Atlas.TCS6561,
    `Direct.Limits.System.treeScanIff, `Direct.Limits.System.treeCertificate, `DirectTests.pointlikeIff,
    `DirectTests.coverIff, `Direct.Limits.Operator.fixed, `Direct.Limits.Stage.row,
    `Direct.Limits.Stage.closedSound, `Direct.Limits.Stage.closedComplete, `Direct.Limits.Stage.saturation,
    `Direct.params_iff, `Direct.Limits.System.jobIff, `Direct.Limits.System.scanIff,
    `Direct.Tower.finiteVector, `DirectTests.Presentation.correct, `DirectTests.trialSound,
    `DirectTests.trialTotal, `Direct.Limits.constantBlock, `Direct.Limits.System.transferOfChains,
    `Direct.Limits.Stage.isolated, `Direct.Limits.System.stable, `Direct.Limits.System.criterion,
    `DirectTests.Precision.exact_insertion, `DirectTests.Precision.sound, `DirectTests.Quotients.recover_cut,
    `DirectTests.cut, `DirectTests.insertRel, `DirectTests.reaches,
    `DirectTests.certifiedSound, `DirectTests.correct, `DirectTests.checkPrim,
    `Direct.Limits.Stage.expandSeen, `Direct.fromLeaves, `Direct.simon,
    `Direct.Limits.facPower, `Direct.Limits.raiseIdem, `Direct.Limits.Task.expanded,
    `Direct.Limits.Task.generated, `Direct.Limits.Task.extend, `Direct.Limits.Task.adjoin,
    `Direct.Limits.System.singleGrade, `Direct.Limits.System.oneGrade, `Direct.Limits.System.certificate,
    `Direct.Limits.counts, `Direct.Limits.Exact.grow, `Direct.Limits.Exact.tables,
    `Direct.Limits.System.Cuts.slot, `Direct.Limits.System.Cuts.splitMany, `Direct.Limits.units,
    `Direct.Limits.Slice.pool, `Direct.Limits.Slice.mul, `Direct.Limits.fixLift,
    `Direct.Limits.Stage.preimage, `Direct.Limits.Stage.lowerObservation, `Direct.Limits.Stage.stationary,
    `Direct.Limits.Levels.chain, `Direct.Cost.factorWeights, `Direct.Cost.trimmed,
    `Direct.Insert.dropInsert, `Direct.Insert.pair, `Direct.Limits.RealData.expansion,
    `Direct.Limits.Levels.realization, `Direct.Limits.Levels.sufficiency, `Direct.Tower.search,
    `Direct.Limits.Levels.base, `Direct.Limits.Levels.project, `Direct.Limits.Levels.offers,
    `Direct.Limits.Levels.existsCertificate, `Direct.Limits.Levels.describe, `Direct.Limits.Levels.listGuard,
    `Direct.Limits.Levels.middle, `Direct.View.unfoldTree, `Direct.Limits.Stage.jointAdm,
    `Direct.Limits.Stage.trueGood, `Direct.Limits.Space.unbounded, `Direct.Limits.Stage.fixedModel,
    `Direct.Limits.Stage.allChange, `Direct.Limits.Stage.base, `Direct.Tower.oneChoice,
    `Direct.Tower.allGuards, `Direct.Tower.witness, `Direct.Read.product,
    `Direct.Read.lift, `Direct.Order.closed, `Direct.Order.assemble,
    `Direct.factor, `Direct.Limits.diagMul, `Direct.Limits.lift_product,
    `Direct.Limits.true_label, `Direct.Limits.full, `Direct.Limits.Stage.supply_iff,
    `Direct.Pool.diagrams_ok, `Direct.Limits.Stage.splitSlot, `Direct.Visits.binary,
    `Direct.Colour.once, `Direct.Universal.finite_test, `Direct.Universal.point_test,
    `Direct.Rose.kruskal, `Direct.Tower.add, `Direct.Requests.recover,
    `Direct.Requests.records, `Direct.Tower.reference, `Direct.Tower.certificate,
    `DirectTests.jobCriterion, `Direct.Limits.System.pure_iff, `TCS178.jointAbsorb,
    `TCS178.reset, `Direct.Limits.Stage.projectModel, `Direct.Limits.Stage.Projection.cover,
    `Direct.Limits.System.Cuts.splitTwo, `Direct.Limits.Stage.stepsRank, `DirectTests.Finite.table_semi,
    `DirectTests.Finite.trial_semi, `Direct.Limits.Stage.seenLift, `Direct.Limits.Task.atomic,
    `Direct.Limits.Task.restore, `Direct.Limits.Task.before, `DirectTests.Precision.polyUnion,
    `DirectTests.Finite.selected_total, `DirectTests.Finite.selected_semi, `Direct.Order.atRoot,
    `Direct.Limits.Task.later, `Direct.Limits.Slice.power, `Direct.Limits.Task.preSum,
    `DirectTests.Finite.finer, `DirectTests.Finite.preserves, `DirectTests.Finite.zero,
    `DirectTests.Finite.empty, `DirectTests.Finite.πmul, `DirectTests.Finite.πβ,
    `Direct.Variant.root, `Direct.Variant.factors, `Direct.Variant.truncated,
    `Direct.Variant.label, `Direct.Variant.family, `Direct.Variant.childLists,
    `Direct.Limits.RealData.oldList, `DirectTests.Finite.positiveTests, `Direct.Limits.Levels.inputs,
    `Direct.Limits.System.output, `Direct.Limits.System.commonAnnotation, `Direct.Graded.Frame.erase_annotated,
    `Direct.Graded.Frame.read_annotated, `Direct.Graded.Frame.annotated_size, `Direct.SplitSystem.exactHeight,
    `DirectTests.Finite.readsGrade, `DirectTests.Finite.gradeMoves, `DirectTests.Finite.stateCriterion,
    `DirectTests.Finite.gradeTable, `DirectTests.Finite.computeLast, `DirectTests.Finite.simultaneousTables,
    `TCS178.Blocks.partitionLayout, `Direct.Products.Tower.uniformCoverage, `Direct.Products.Tower.threshold_ge,
    `Direct.Limits.Gap.obstruction, `Direct.Limits.Gap.strict, `Direct.Limits.Levels.eventual_reference,
    `DirectTests.Finite.commonRows, `DirectTests.Finite.gradeImage, `Direct.commonWitness,
    `Direct.commonWitnessIn, `Direct.witnessProduct, `Direct.Order.guardInsertion,
    `Direct.Limits.Task.combineProducts, `Direct.Products.Tower.onGenerated, `Direct.Products.Tower.scheduled,
    `TCS178.oldPower, `TCS178.readyMul, `Direct.Limits.Task.combineByForest,
    `Direct.Graded.Template.colorNode_wf, `Direct.Graded.Template.colorNode_forest, `Direct.Graded.Frame.colorList,
    `Direct.Graded.Frame.recoverColors, `Direct.Graded.Frame.repeatedChain, `Direct.Limits.QuotientData.erase_colorSlots,
    `Direct.Limits.QuotientData.read_colorSlots, `Direct.Limits.QuotientData.chainSlots, `Direct.Limits.System.topChain,
    `Direct.Limits.System.chainSufficiency, `DirectTests.certifiedByChain, `DirectTests.correctByChain,
    `DirectTests.Finite.chainReports, `DirectTests.Finite.chainCriterionJob, `DirectTests.Finite.memberByChain,
    `DirectTests.Finite.fullByChain, `DirectTests.Finite.uniformByChain, `TCS500.Atlas.TCS6561ByChain]

set_option maxHeartbeats 90000000 in
run_cmd do
  let env ← getEnv
  for m in env.header.moduleNames do
    if #[`DDBase,`DDConstruction,`DDSound,`EndToEnd,`Audit].contains m then
      throwError "unexpected legacy module {m}"
  let names := checkedNames
  let allowed := #[`propext,`Classical.choice,`Quot.sound]
  for n in names do
    let some (.thmInfo _) := env.find? n | throwError "not a theorem {n}"
    for a in ← collectAxioms n do
      unless allowed.contains a do throwError "unexpected axiom {a} in {n}"
  logInfo m!"Verified {names.size} direct results. The project is self-contained relative to Mathlib."
end DirectAudit
