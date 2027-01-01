import V7Application
import DirectRateResult
import V7SharpMonoid
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-! The statement is the one in the two vendored definition files.
Audit the transitive axioms of every declaration in the local imports,
including generated declarations and the two definition files. -/
example : AtlasA.TCS6561 := TCS500.Atlas.TCS6561

#print axioms TCS500.Atlas.TCS6561
#print axioms DirectTests.Finite.uniform_machine
#print axioms DirectTests.Finite.membership
#print axioms DirectTests.Finite.covering
#print axioms DirectTests.Finite.Query.arbitrary_base
#print axioms DirectTests.Finite.Query.finite_tests
#print axioms DirectTests.Finite.Query.decide
#print axioms DirectTests.Finite.Rates.uniform
#print axioms Direct.Products.powerTrigger
#print axioms Direct.Products.Tower.uniformCoverage
#print axioms Direct.Limits.Task.combineProducts
#print axioms Direct.Lifting.Binary.uniform
#print axioms Direct.Lifting.Sharp.Point.sharp
#print axioms Direct.Rows.Table.sound
#print axioms Direct.View.treeStability
#print axioms Direct.Tower.continuations
#print axioms Direct.Resolution.maxima

open Lean
namespace DirectAudit

def projectModule (m : Name) : Bool :=
  m == `TCS178 || ["Direct", "Graded", "V7", "Definitions."].any (m.toString.startsWith ·)

set_option maxHeartbeats 150000000 in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext,`Classical.choice,`Quot.sound]
  let mut modules : Nat := 0
  let mut declarations : Nat := 0
  let mut thms : Nat := 0
  for i in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    unless projectModule m do continue
    modules := modules + 1
    for v in env.header.moduleData[i]!.constants do
      declarations := declarations + 1
      if let .thmInfo _ := v then thms := thms + 1
      if let .axiomInfo _ := v then throwError "local axiom {v.name} in {m}"
      for a in ← collectAxioms v.name do
        unless allowed.contains a do throwError "unexpected axiom {a} in {v.name} ({m})"
  logInfo m!"Axiom check passed for {modules} imported project modules, {declarations} declarations including {thms} theorem entries (generated declarations included)."

end DirectAudit
