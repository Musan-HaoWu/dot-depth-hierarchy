import DirectAudit
import Lean.Util.CollectAxioms

open Lean
namespace ChapterCheck

private partial def visit (env : Environment) (c : Name) : StateM NameSet Unit := do
  if (← get).contains c then return
  let some idx := env.getModuleIdxFor? c | return
  let mod := env.header.moduleNames[idx.toNat]!
  unless DirectAudit.projectModule mod do return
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
  let shared := #[
    `Direct.Graded.Frame.normalize, `Direct.Graded.Frame.free,
    `Direct.Rows.Table.sound, `Direct.Limits.System.singleTest,
    `Direct.Limits.System.readSaturated, `Direct.Lifting.Binary.uniform,
    `Direct.Lifting.Rule.lift, `Direct.Limits.System.Cuts.splitCut,
    `Direct.Limits.Stage.splitSlot, `TCS178.jointSplit,
    `Direct.Limits.Stage.idealHeight, `TCS178.TwoSided.rise,
    `Direct.Ranked.Rules.uniform, `Direct.Products.Tower.uniformCoverage,
    `Direct.Products.balancedDemand, `Direct.Products.alternatingPieces,
    `Direct.Products.singlePieces, `Direct.Products.absorb_power,
    `Direct.Products.score_gain, `Direct.Limits.readyCorrection,
    `Direct.Limits.Task.combineProducts,
    `Direct.Requests.stability, `Direct.View.treeStability,
    `Direct.Resolution.select, `Direct.Tower.continuations,
    `Direct.Tower.certificate]
  let base := `DirectTests.Finite.Query.arbitrary_base
  for root in #[`TCS500.Atlas.TCS6561, `DirectTests.Finite.uniform_machine,
      `DirectTests.Finite.membership, `DirectTests.Finite.covering, base] do
    let some (.thmInfo _) := env.find? root | throwError "Expected theorem {root}"
    let body := ((visit env root).run ∅).2
    let extra := if root == base then #[
      `DirectTests.Finite.Query.finite_tests, `DirectTests.Finite.Query.decide,
      `DirectTests.Finite.right_action, `Direct.Words.Base.presentation] else #[]
    for requiredName in shared ++ extra do
      let some (.thmInfo _) := env.find? requiredName | throwError "Expected theorem {requiredName}"
      unless body.contains requiredName do throwError "{root} does not use {requiredName}"
      logInfo m!"Proof path from {root} to {requiredName}"
    logInfo m!"Body checks passed for {root}"

end ChapterCheck
