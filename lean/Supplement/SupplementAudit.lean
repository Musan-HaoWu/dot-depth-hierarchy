import TreeStability
import ParityExample
import Lean.Util.CollectAxioms

/-! Supplemental arguments in Sections 1.5 and 4.5.
Neither is an assumption of the decision machine. -/
open Lean
namespace SupplementAudit

def checkedNames : Array Name := #[
  `DirectTests.Finite.ParityDFA.colors,
  `DirectTests.Finite.ParityDFA.col_a,
  `DirectTests.Finite.ParityDFA.col_mul,
  `DirectTests.Finite.ParityDFA.col_one,
  `DirectTests.Finite.ParityDFA.col_empty,
  `DirectTests.Finite.ParityDFA.col_state,
  `DirectTests.Finite.ParityDFA.refine,
  `DirectTests.Finite.ParityDFA.image_word,
  `DirectTests.Finite.ParityDFA.image_mul,
  `DirectTests.Finite.ParityDFA.sizes,
  `DirectTests.Finite.ParityDFA.y_eq,
  `DirectTests.Finite.ParityDFA.strictAt,
  `DirectTests.Finite.ParityDFA.ordinary,
  `DirectTests.Finite.ParityDFA.parityGap,
  `DirectTests.Finite.ParityPowers.adjacent,
  `Direct.Limits.ParityStage.real,
  `Direct.Limits.ParityStage.mul,
  `Direct.Limits.ParityStage.truncate,
  `Direct.Limits.ParityStage.fits,
  `Direct.Limits.ParityStage.diagonal,
  `Direct.Limits.ParityStage.legal,
  `Direct.Limits.ParityStage.noZero,
  `Direct.Limits.ParityStage.noRepair,
  `Direct.Limits.ParityStage.obstruction,
  `Direct.Limits.ParityStage.strict,
  `Direct.Graded.Stability.combine,
  `Direct.Graded.Stability.eq_AF,
  `Direct.Graded.Stability.stabilize,
  `Direct.Graded.Stability.joinRoot,
  `Direct.Graded.Stability.layer_sound,
  `Direct.Graded.Stability.matchAF,
  `Direct.Graded.Stability.rootAF,
  `Direct.Graded.Stability.downward,
  `Direct.Graded.Stability.abstractTransfer,
  `Direct.Limits.System.byStability]

private partial def visit (env : Environment) (c : Name) : StateM NameSet Unit := do
  if (← get).contains c then return
  let some idx := env.getModuleIdxFor? c | return
  let name := env.header.moduleNames[idx.toNat]!.toString
  unless ["Direct","Tree","Stable","V6","TCS178","Parity"].any (fun p => name.startsWith p) do return
  modify (·.insert c)
  let go (e : Expr) := e.getUsedConstants.forM (visit env)
  match env.checked.get.find? c with
  | some (.defnInfo v) => go v.value
  | some (.thmInfo v) => go v.value
  | some (.opaqueInfo v) => go v.value
  | _ => pure ()

set_option maxHeartbeats 90000000 in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext,`Classical.choice,`Quot.sound]
  for n in checkedNames do
    let some (.thmInfo _) := env.find? n | throwError "Not a theorem {n}"
    for a in ← collectAxioms n do
      unless allowed.contains a do throwError "Unexpected axiom {a} in {n}"
  let short := ((visit env `Direct.Limits.System.byStability).run {}).2
  for n in #[`Direct.Graded.Stability.stabilize, `Direct.Graded.Stability.matchAF,
      `Direct.Graded.Stability.joinRoot, `Direct.Graded.Stability.layer_sound,
      `Direct.Rose.kruskal, `Direct.families, `Direct.Limits.System.projectReal] do
    unless short.contains n do throwError "Missing dependency in the stability proof: {n}"
  for n in #[`Direct.Limits.System.certificate, `Direct.Limits.System.jointRoot,
      `Direct.Limits.System.singleTest, `Direct.Graded.Frame.universal,
      `Direct.Limits.System.topChain, `Direct.Tower.eventual_reference] do
    if short.contains n then throwError "Unexpected dependency in the stability proof: {n}"
  let exampleProof := ((visit env `DirectTests.Finite.ParityDFA.parityGap).run {}).2
  for n in #[`DirectTests.Finite.ParityDFA.refine, `DirectTests.Finite.ParityPowers.adjacent,
      `Direct.Limits.ParityStage.obstruction, `Direct.Limits.ParityStage.noRepair,
      `DirectTests.Finite.ParityDFA.ordinary, `Direct.Limits.QuotientData.eraseTrue,
      `Direct.Limits.full, `TCS178.zeroCoord] do
    unless exampleProof.contains n do throwError "Missing dependency in the parity example: {n}"
  logInfo m!"Verified {checkedNames.size} supplementary results and both proof paths."
end SupplementAudit
