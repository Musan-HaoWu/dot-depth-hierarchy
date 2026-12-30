import DirectAudit
import Lean.Util.CollectAxioms

open Lean
namespace ChapterCheck

private partial def visit (env : Environment) (c : Name) : StateM NameSet Unit := do
  if (← get).contains c then return
  let some idx := env.getModuleIdxFor? c | return
  let mod := env.header.moduleNames[idx.toNat]!
  unless mod == `TCS178 || mod.toString.startsWith "Direct" || mod.toString.startsWith "V6" do return
  modify (·.insert c)
  let go (e : Expr) := e.getUsedConstants.forM (visit env)
  match env.checked.get.find? c with
  | some (.defnInfo v) => go v.value
  | some (.thmInfo v) => go v.value
  | some (.opaqueInfo v) => go v.value
  | some _ => pure ()
  | none => pure ()

set_option maxHeartbeats 90000000 in
run_cmd do
  let env ← getEnv
  let required := #[
      `Direct.SplitSystem.uniform, `Direct.failedTests, `Direct.families,
      `Direct.minimal, `Direct.Visits.binaryHeight, `Direct.Visits.height,
      `Direct.Visits.tree, `Direct.Visits.splitLetters, `Direct.Visits.binary,
      `Direct.Limits.System.Cuts.splitMany, `Direct.Limits.System.Cuts.splitOnQuotients, `Direct.Limits.Slice.cardinality,
      `Direct.Limits.Stage.idempotentPreimage, `Direct.Limits.Stage.observationEquality, `Direct.Limits.Task.splitPower,
      `Direct.Limits.Task.lifted, `Direct.View.classes, `Direct.View.classOrder,
      `Direct.View.build, `Direct.View.unfoldTree, `Direct.Limits.Space.canonical,
      `Direct.Limits.Space.align, `Direct.Aligned.maps, `Direct.Limits.Stage.allChange,
      `Direct.Limits.Stage.replaceAt, `Direct.Tower.covers_trans, `Direct.Tower.visible_eq,
      `Direct.Requests.price, `Direct.Requests.recover, `Direct.Requests.lettersAF,
      `Direct.Selection.letters, `Direct.Selection.badIntervals, `Direct.Tower.eventual_reference,
      `Direct.Tower.descending, `Direct.Tower.certificate, `TCS178.Blocks.partition,
      `Direct.Limits.System.Cuts.fiberAt, `Direct.Limits.System.Cuts.jointSplitAt, `Direct.Limits.Stage.splitJoint,
      `Direct.Limits.Stage.firstOccurrence, `Direct.Limits.Stage.obsStable, `Direct.Limits.Stage.stationary,
      `Direct.Limits.Task.coverGenerators, `Direct.Limits.Task.uniformCoverage, `Direct.Limits.Task.generated,
      `Direct.Limits.Stage.truthLift, `Direct.Tower.covers_iff, `Direct.Tower.covers_down,
      `Direct.Universal.point_test, `Direct.Limits.Levels.mask_iff, `Direct.Limits.System.uniformAdjoin,
      `Direct.Limits.Task.extend, `Direct.Limits.Task.combine, `Direct.Limits.oldSize,
      `Direct.Colour.simon_linear, `Direct.Colour.Green.byClass, `Direct.Colour.Green.seat_count,
      `Direct.Colour.Green.Walk.start, `Direct.Colour.Green.Chain.path, `Direct.Colour.Green.Segment.loops,
      `Direct.Tower.addAt, `Direct.Limits.Levels.liftOneAt, `Direct.Limits.System.oneGrade,
      `Direct.Limits.System.certificate, `Direct.Limits.System.treeCertificate, `Direct.Universal.finite_test,
      `Direct.Limits.System.scanIff, `Direct.Limits.Stage.saturation, `Direct.Limits.Stage.fixedModel,
      `Direct.Limits.Stage.supply_iff, `Direct.Limits.Stage.expandSeen, `Direct.Limits.raiseIdem,
      `Direct.Limits.facPower, `Direct.Tower.reference, `Direct.Rose.kruskal,
      `Direct.Requests.records, `Direct.Limits.Task.combineProducts, `Direct.Products.Tower.onGenerated,
      `Direct.Products.Tower.scheduled, `Direct.Products.Tower.uniformCoverage, `TCS178.oldPower,
      `TCS178.readyMul]
  let suff := #[`Direct.Graded.Frame.universal, `Direct.Graded.Frame.oneTree, `Direct.Graded.Frame.singleRoot,
      `Direct.Graded.Frame.valid, `Direct.Graded.Frame.compress, `Direct.Graded.Frame.refineFrom,
      `Direct.Graded.Frame.choose, `Direct.Graded.Frame.allGrades, `Direct.Graded.Frame.read_univ,
      `Direct.Graded.Frame.recover, `Direct.Graded.Frame.constant_round, `Direct.Graded.Frame.test_height,
      `Direct.Limits.System.singleTest, `Direct.Limits.System.jointRoot, `Direct.Limits.System.commonAbove,
      `Direct.Limits.System.sound, `Direct.Limits.Levels.treeMiddle, `Direct.Limits.Levels.treeInputs,
      `Direct.Limits.Levels.treeRealization, `Direct.Limits.Levels.supplyTree_step, `Direct.Limits.Levels.treeWitness,
      `Direct.Limits.Levels.supplyTree_project, `Direct.Limits.RealData.finite, `Direct.Limits.RealData.oldVariants,
      `Direct.Variant.readings, `Direct.Variant.position, `DirectTests.byAtoms,
      `Direct.commonWitness, `Direct.commonWitnessIn, `Direct.witnessProduct,
      `Direct.Order.guardInsertion, `Direct.Limits.System.commonAnnotation, `Direct.Graded.Frame.read_annotated,
      `Direct.Graded.Frame.erase_annotated]
  let roots := #[`DirectTests.Finite.ordered_reports, `DirectTests.trialTotal,
      `TCS500.Atlas.TCS6561, `DirectTests.Finite.uniform_machine]
  let mut fixed : NameSet := {}
  let mut prefixed : NameSet := {}
  for c in roots do
    let deps := ((visit env c).run {}).2
    if c == `TCS500.Atlas.TCS6561 then fixed := deps
    if c == `DirectTests.Finite.uniform_machine then prefixed := deps
    let more := if c == `DirectTests.trialTotal then #[] else suff
    let endChecks := if c == `DirectTests.Finite.ordered_reports then #[`DirectTests.Precision.exact_insertion] else #[]
    let machine := if c == `TCS500.Atlas.TCS6561 || c == `DirectTests.Finite.uniform_machine then
      #[`DirectTests.Precision.interleave, `DirectTests.Precision.gapRect, `DirectTests.Precision.polyRect,
      `DirectTests.Precision.polyClosed, `DirectTests.Precision.shuffle, `DirectTests.Precision.poly_ops,
      `DirectTests.Finite.sharedTable, `DirectTests.Finite.concreteMoves, `DirectTests.Finite.stateMoves,
      `DirectTests.Finite.smallMoves, `DirectTests.Finite.imageRows_pr, `DirectTests.Finite.imageRow_iff,
      `DirectTests.Finite.fullRows, `DirectTests.Finite.ClassTable.pairs, `DirectTests.Finite.ClassTable.cover,
      `DirectTests.Finite.ClassTable.tuple, `DirectTests.pointlikeIff, `DirectTests.coverIff,
        `DirectTests.trialTotal, `DirectTests.checkPrim, `LanguageBase.AtlasMachine.compile,
        `DirectTests.Finite.ordered_transfer, `DirectTests.Finite.large, `DirectTests.singletonPower,
        `DirectTests.Finite.chart_iff,
        `DirectTests.Finite.refinement,
        `DirectTests.Finite.equiv_iff,
        `DirectTests.Finite.reps_full,
        `DirectTests.Finite.rows_eq,
        `DirectTests.Finite.names_spec,
        `DirectTests.Finite.threshold_pr,
        `DirectTests.Finite.bound_eq,
        `DirectTests.Finite.mono_iff,
        `DirectTests.Finite.prod_iff,
        `DirectTests.Finite.map_iff,
        `DirectTests.Finite.real_iff,
        `DirectTests.Finite.joint_sound,
        `DirectTests.Finite.joint_complete,
        `DirectTests.Finite.jobs_pr,
        `DirectTests.Finite.ready_model,
        `DirectTests.Finite.one_iff,
        `DirectTests.Finite.checkAt_iff,
        `DirectTests.Finite.checkAt_pr,
        `DirectTests.Finite.run_iff,
        `DirectTests.Finite.uniform_test,
        `DirectTests.Finite.first_batch,
        `DirectTests.Finite.ordered_reports,
         `DirectTests.Finite.ordered_member, `DirectTests.jobCriterion, `Direct.Limits.System.criterion, `DirectTests.Finite.nested,
        `TCS178.zeroCoord, `Direct.Limits.full, `DirectTests.Precision.exact_insertion] else #[]
    let stages := required ++ more ++ endChecks ++ machine
    for i in stages do
      unless deps.contains i do throwError "Missing proof dependency {i} in {c}"
    logInfo m!"{c} depends on all {stages.size} selected declarations {stages}"
  let combined := `DirectTests.Finite.Rates.revised
  let deps := ((visit env combined).run {}).2
  let rates := #[`DirectTests.Finite.Rates.minimum_comp, `DirectTests.Finite.Rates.byHeight_comp,
      `DirectTests.Finite.table_computable, `DirectTests.Finite.Rates.restrict_pr, `DirectTests.Finite.Rates.read_restrict, `DirectTests.Finite.Rates.add_cons,
      `DirectTests.Finite.Rates.action_pr, `DirectTests.Finite.Rates.action_eval, `DirectTests.Finite.Rates.monoidTransfer,
      `DirectTests.Finite.Rates.transferStable, `DirectTests.Finite.sharedTable, `DirectTests.Finite.Rates.quotient_split,
      `DirectTests.Finite.Rates.coverage, `DirectTests.Finite.Rates.parity, `DirectTests.eventualPowers,
      `Direct.Limits.admRestrict, `Direct.Tower.covers_refl, `Direct.Tower.covers_reverse,
      `DirectTests.Finite.computed_transfer, `DirectTests.Finite.state_transfer,
      `Direct.Limits.System.stable, `DirectTests.Finite.Rates.generators_correct,
      `Direct.Limits.Task.uniformCoverage, `Direct.Tower.covers_iff,
      `TCS500.Atlas.TCS6561, `DirectTests.Finite.uniform_machine,
      `DirectTests.Finite.Rates.uniform, `DirectTests.Finite.Rates.parameter_comp,
      `DirectTests.Finite.Rates.parameter_eq, `DirectTests.Finite.Rates.cover_by_height,
      `DirectTests.Finite.Rates.split_comp, `DirectTests.Finite.Rates.split_correct,
      `DirectTests.Finite.Rates.split_empty, `DirectTests.Finite.Rates.split_large,
      `DirectTests.Finite.Rates.cover_comp, `DirectTests.Finite.Rates.cover_correct,
      `DirectTests.Finite.Rates.inputBound_comp, `DirectTests.Finite.Rates.single_correct,
      `DirectTests.Finite.Rates.add_comp, `DirectTests.Finite.Rates.add_correct,
      `DirectTests.Finite.Rates.single_eq, `DirectTests.Finite.Rates.add_eq,
      `DirectTests.Finite.Rates.compare_next, `DirectTests.Finite.Rates.split_grade,
      `DirectTests.Finite.Rates.slots_eq, `DirectTests.Finite.Rates.points_eq,
      `DirectTests.Finite.Rates.height_pr, `DirectTests.Finite.Rates.fac_pr,
      `Direct.Limits.System.uniformAdjoin, `Direct.Tower.addAt]
  for i in rates do
    unless deps.contains i do throwError "Missing quantitative dependency {i}"
  logInfo m!"{combined} depends on all {rates.size} selected declarations {rates}"
  -- Companion results (including the independent template API) are audited separately.
  let retired := #[`TCS178.commonRoot, `TCS178.insertChild, `TCS178.manyCover, `Direct.Limits.Task.forest,
      `Direct.Limits.System.chainCriterion, `Direct.Limits.System.transferOfChains, `Direct.Limits.System.soundBySimulation,
      `Direct.Limits.System.simulator, `Direct.Limits.Levels.sufficiency, `Direct.Limits.Levels.chain,
      `Direct.Limits.Levels.middle, `Direct.Limits.Levels.inputs, `Direct.Limits.Levels.realization,
      `Direct.Tower.oneChoice, `Direct.Tower.witness, `Direct.guardDescription,
      `Direct.chooseRoot, `Direct.Wide]
  for (c,uses) in [(`TCS500.Atlas.TCS6561,fixed),(`DirectTests.Finite.uniform_machine,prefixed)] do
    for n in retired do
      if uses.contains n then throwError "Unexpected legacy dependency {n} in {c}"
    logInfo m!"{c} uses universal trees and avoids the previous sufficiency proofs."
  -- Section 5.7 reaches exactly the same two decision statements.
  -- Its top-grade test must use direct reading and avoid the branching proof.
  let short := #[
    `DirectTests.Finite.memberByChain, `DirectTests.Finite.chainReports,
    `DirectTests.Finite.first_batch, `DirectTests.trialTotal, `DirectTests.certifiedByChain,
    `Direct.Limits.System.chainSufficiency, `Direct.Limits.System.topChain,
    `Direct.Limits.QuotientData.chainSlots, `Direct.Limits.QuotientData.read_colorSlots,
    `Direct.Graded.Frame.repeatedChain, `Direct.Graded.Frame.recoverColors,
    `Direct.Graded.Frame.constant_round, `Direct.Limits.Levels.treeRealization,
    `Direct.Limits.Levels.treeWitness, `Direct.commonWitness, `Direct.Order.guardInsertion,
    `Direct.Limits.RealData.finite, `DirectTests.byAtoms, `LanguageBase.AtlasMachine.compile]
  for c in [`TCS500.Atlas.TCS6561ByChain, `DirectTests.Finite.uniformByChain] do
    let used := ((visit env c).run {}).2
    for n in required ++ short do
      unless used.contains n do throwError "Missing chain dependency {n} in {c}"
    for n in retired ++ #[`Direct.Limits.System.sound, `Direct.Limits.System.jointRoot,
        `Direct.Limits.System.singleTest, `Direct.Graded.Frame.singleRoot, `Direct.Graded.Frame.universal,
        `Direct.Limits.System.commonAnnotation, `DirectTests.Finite.ordered_member] do
      if used.contains n then throwError "Dependency {n} leaks into the separate chain proof {c}"
    logInfo m!"{c} uses the repeated top-grade chain independently of the branching proof."
  let focused := #[
    (`Direct.Order.assemble, #[`Direct.commonWitness, `Direct.Order.guardInsertion]),
    (`Direct.Limits.System.singleTest, #[`Direct.Limits.System.commonAnnotation, `Direct.Graded.Frame.read_annotated]),
    (`Direct.Products.Tower.uniformCoverage, #[`TCS178.Blocks.partition, `Direct.Colour.simon_linear]),
    (`DirectTests.Finite.simultaneousTables, #[`DirectTests.Finite.computeLast,
      `Direct.Limits.System.allLevels, `Direct.Limits.System.jointRoot, `DirectTests.Finite.readsGrade,
      `DirectTests.Finite.gradeMoves, `DirectTests.Finite.gradeTable, `DirectTests.Finite.stateCriterion,
      `DirectTests.Finite.ClassTable.tuple, `DirectTests.Finite.ClassTable.cover]),
    (`Direct.Limits.System.jointRoot, #[`Direct.Graded.Frame.singleRoot, `Direct.Limits.System.singleTest,
      `Direct.Limits.Levels.treeRealization, `Direct.Limits.RealData.finite]),
    (`Direct.Visits.binary, #[`Direct.SplitSystem.uniform, `Direct.Visits.binaryHeight, `Direct.Visits.height,
      `Direct.Visits.tree, `Direct.Visits.splitLetters]),
    (`Direct.View.demandAF, #[`Direct.Rose.kruskal, `Direct.minimal, `Direct.families,
      `Direct.failedTests]),
    (`Direct.Limits.Task.forest, #[`Direct.simon, `Direct.Colour.once, `Direct.Colour.interpret,
      `Direct.Colour.simon_linear, `Direct.Colour.boundedHeight, `Direct.Limits.oldSize,
      `Direct.Limits.stride_le, `TCS178.uniformCover]),
    (`Direct.Colour.simon_linear, #[`Direct.Colour.Green.byClass, `Direct.Colour.Green.scan,
      `Direct.Colour.Green.Chain.bound, `Direct.Colour.Green.Chain.path,
      `Direct.Colour.Green.Walk.start, `Direct.Colour.Green.Walk.bound,
      `Direct.Colour.Green.Segment.loops, `Direct.Colour.Green.seat_count]),
    (`Direct.Limits.RealData.expansion, #[`Direct.Limits.RealData.oldList,
      `Direct.Limits.RealData.oldVariants, `Direct.Variant.readings, `Direct.Variant.factors,
      `Direct.Variant.truncated, `Direct.Insert.pair, `Direct.Order.assemble]),
    (`Direct.Limits.System.sound, #[`Direct.Limits.System.commonAbove, `Direct.Limits.System.jointRoot]),
    (`Direct.Limits.Task.uniformCoverage, #[`Direct.Limits.Task.combineProducts, `Direct.Products.Tower.uniformCoverage,
      `TCS178.Blocks.partition, `Direct.Limits.System.Cuts.splitOnQuotients, `Direct.Visits.tree,
      `Direct.Visits.splitLetters, `Direct.Limits.Stage.idempotentPreimage,
      `Direct.Limits.Stage.observationEquality, `Direct.Limits.Slice.cardinality]),
    (`Direct.Limits.Task.extend, #[`Direct.Limits.Task.uniformCoverage,`Direct.Limits.Task.splitPower,
      `Direct.Limits.facPower,`Direct.Limits.raiseIdem]),
    (`Direct.Limits.Stage.base, #[`Direct.Limits.Space.align,`Direct.Limits.Space.canonical,
      `Direct.View.classes,`Direct.Aligned.maps,`Direct.Limits.Stage.truthLift]),
    (`Direct.Requests.records, #[`Direct.Requests.recover,`Direct.Requests.price,`Direct.Tower.addAt,
      `Direct.Selection.letters, `Direct.Rose.kruskal]),
    (`Direct.Tower.reference, #[`Direct.Selection.badIntervals,`Direct.Tower.eventual_reference,`Direct.Requests.records]),
    (`Direct.Tower.certificate, #[`Direct.Tower.descending,`Direct.Tower.reference,`Direct.Tower.add,
      `Direct.Tower.addAt,`Direct.Tower.visible_eq]),
    (`DirectTests.Finite.Rates.add_correct, #[`DirectTests.Finite.Rates.add_eq,
      `DirectTests.Finite.Rates.read_restrict,`Direct.Tower.addAt,`Direct.Limits.System.singleGrade]),
    (`DirectTests.Finite.sharedTable, #[`DirectTests.Finite.ordered_transfer,`DirectTests.Finite.fullRows,
      `DirectTests.Finite.ClassTable.tuple,`DirectTests.coverIff,`DirectTests.pointlikeIff]),
    (`DirectTests.coverIff, #[`DirectTests.pointlikeIff]),
    (`DirectTests.Finite.Rates.uniform, #[`DirectTests.Finite.Rates.minimum_comp,
      `DirectTests.Finite.Rates.byHeight_comp, `DirectTests.Finite.Rates.add_comp,
      `DirectTests.Finite.Rates.inputBound_comp, `DirectTests.Finite.table_computable]),
    (`DirectTests.Finite.ordered_member, #[`DirectTests.Finite.ordered_reports,
      `DirectTests.Finite.sharedTable, `DirectTests.jobCriterion, `Direct.Limits.System.criterion])]
  for (c,need) in focused do
    let actual := ((visit env c).run {}).2
    for n in need do
      unless actual.contains n do throwError "Missing local dependency {n} in {c}"
    logInfo m!"{c} uses {need.size} required intermediate results {need}"
  let splits := ((visit env `DirectTests.Finite.Rates.split).run {}).2
  for n in #[`DirectTests.Finite.Rates.slots, `DirectTests.Finite.Rates.count] do
    if splits.contains n then throwError "Unexpected diagram size dependency {n}"
  for n in #[`TCS178.sameRequests,`TCS178.stabilization,`TCS178.generatorPower,`TCS178.oneTree,
      `TCS178.finiteRealization,`Direct.Limits.Top.change,`Direct.View.replaceSlots,
      `Direct.Requests.select,`DirectTests.searchOfTrial,`DirectTests.atlasOfTrial,
      `DirectTests.atlasOfSearch,`DirectTests.Finite.decision,
      `DirectTests.prepares, `DirectTests.pairPresentation, `Direct.Limits.System.uniformTransfer,
      `Direct.Limits.System.uniformCriterion, `DirectTests.large, `DirectTests.instantiated,
      `DirectTests.finiteTransfer, `DirectTests.dfaCriterion, `DirectTests.existsCertified,
      `DirectTests.report, `DirectTests.atlasCriterion, `Direct.Limits.System.allChains,
      `Direct.Limits.System.chains, `Direct.Limits.System.Cuts.splitPoint, `Direct.Limits.Levels.uniformChains,
      `Direct.Order.guard, `Direct.Limits.Stage.jointProject, `Direct.Observation.lowered_split,
      `Direct.Observation.block, `DirectTests.standard, `DirectTests.system, `DirectTests.order, `Direct.Observation.FM, `Direct.Order.pin,
      `Direct.Colour.depth, `Direct.Colour.Rules, `Direct.Colour.Rules.all_words,
      `Direct.Colour.Rules.induction_step, `Direct.Colour.colourTrees] do
    if (env.find? n).isSome then throwError "Obsolete proof remains: {n}"
  logInfo "Checked absence of obsolete alternative proofs."
  for n in deps.toList do
    let some (.thmInfo _) := env.find? n | continue
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx.toNat]!
    if n.toString.contains "._" || n.toString.startsWith "_" then continue
    let kind := if n == combined then "root" else
      if fixed.contains n then (if prefixed.contains n then "both" else "fixed")
      else if prefixed.contains n then "uniform" else "companion"
    let audit := if DirectAudit.checkedNames.contains n then "audit" else "local"
    logInfo m!"PROOF {mod} {n} {kind} {audit}"
end ChapterCheck

-- Check the numerical definition as well as the dependencies of the proof.
example (x : DirectTests.Input) (i n k : Nat) :
    DirectTests.Finite.Rates.next x i n k =
      max k n + 1 + 2 * DirectTests.Finite.Rates.points x (max k n + 1) + 1 := rfl
#check Direct.Graded.Frame.universal
#print axioms Direct.Graded.Frame.universal
#print axioms Direct.Graded.Frame.singleRoot
#print axioms Direct.Limits.System.commonAnnotation
#print axioms Direct.Limits.System.allTemplates
#print axioms Direct.SplitSystem.uniform
#print axioms DirectTests.Finite.simultaneousTables
#check Direct.Limits.System.jointRoot
#print axioms Direct.Limits.System.jointRoot
example (n : Nat) : Direct.Colour.height n = 3 * n := rfl
example (b : Nat) : Direct.Limits.pieces b = b * (2 * 2^b + 1) + 2^b := rfl
example (p h t b : Nat) : Direct.Limits.layers p h t b =
    (3 * (p * (t+1)^(h+1))) * max 1 (Direct.Limits.pieces b - 1) := rfl
example (C : Type) [Monoid C] [Finite C] :
    Direct.Colour.ForestBound C (3 * Nat.card C) := Direct.Colour.simon_linear C
#check Direct.Colour.simon_linear
#print axioms Direct.Colour.simon_linear
#check DirectTests.Finite.Rates.revised
#print axioms DirectTests.Finite.Rates.revised
#check DirectTests.Finite.ordered_reports
#check DirectTests.trialTotal
#check DirectTests.trialSound
#check DirectTests.Finite.uniform_test
#check DirectTests.Finite.first_batch
#check DirectTests.Finite.uniform_machine
#check TCS500.Atlas.TCS6561
example : AtlasA.TCS6561 := TCS500.Atlas.TCS6561
example : AtlasA.TCS6561 := TCS500.Atlas.TCS6561ByChain
example : AtlasA.Recursive DirectTests.Finite.fullLanguage := DirectTests.Finite.uniformByChain
#print axioms TCS500.Atlas.TCS6561ByChain
#print axioms DirectTests.Finite.uniformByChain
#print axioms Direct.Limits.System.chainSufficiency
#print axioms TCS500.Atlas.TCS6561
#print axioms DirectTests.Finite.uniform_machine

-- The two entries share a path of direct theorem references down to the factorization forest bound.
-- Every consecutive pair must occur in the proof body, with no type-only edges.
run_cmd do
  let env ← getEnv
  let common := [`DirectTests.Finite.ordered_member, `DirectTests.Finite.ordered_reports,
    `DirectTests.Finite.sharedTable, `DirectTests.Finite.ordered_transfer,
    `DirectTests.Finite.first_batch, `DirectTests.Finite.batch_exists,
    `DirectTests.Finite.successful_tail, `DirectTests.trialTotal,
    `Direct.Limits.System.certificate, `Direct.Limits.System.oneGrade,
    `Direct.Limits.System.singleGrade, `Direct.Limits.Task.adjoin,
    `Direct.Limits.System.uniformAdjoin, `Direct.Limits.Task.extend,
    `Direct.Limits.Task.step, `Direct.Limits.Task.uniformCoverage,
    `Direct.Limits.Task.combine, `Direct.Limits.Task.combineProducts,
    `Direct.Products.Tower.onGenerated, `Direct.Products.Tower.uniformCoverage,
    `Direct.Colour.simon_linear]
  for path in [`TCS500.Atlas.TCS6561 :: common,
      `DirectTests.Finite.uniform_machine :: `DirectTests.Finite.full_computable :: common] do
    for (a,b) in path.zip (path.drop 1) do
      let some (.thmInfo v) := env.checked.get.find? a | throwError "Not a theorem: {a}"
      unless v.value.getUsedConstants.contains b do throwError "Missing direct edge from {a} to {b}"
    logInfo m!"Linear height, {path.length - 1} direct proof edges: {path}"
