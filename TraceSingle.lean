import DotDepth
import Lean.Util.CollectAxioms

/- Downstream inspection only. No declaration from this file is used by the proof.
   The traversal reads the checked environment without consulting the per-module
   axiom cache. It neither elaborates a replacement target nor replays the kernel. -/

open Lean

namespace RefereeKernel

private def owner (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]!
  | none => Name.anonymous

private def deps (ci : ConstantInfo) : Array Name :=
  let base := ci.type.getUsedConstants
  match ci with
  | .defnInfo d => base ++ d.value.getUsedConstants
  | .thmInfo t => base ++ t.value.getUsedConstants
  | .opaqueInfo o => base ++ o.value.getUsedConstants
  | .inductInfo i => base ++ i.all.toArray ++ i.ctors.toArray
  | .ctorInfo c => base.push c.induct
  | .recInfo r =>
    r.rules.foldl (fun acc rule => (acc.push rule.ctor) ++ rule.rhs.getUsedConstants)
      (base ++ r.all.toArray)
  | _ => base

set_option maxHeartbeats 8000000 in
run_cmd do
  let env ← getEnv
  let checked := env.checked.get
  let endName := `TreeCertificate.tcs6561
  let some (.thmInfo sol) := checked.find? endName | throwError "expected a theorem"
  unless sol.levelParams.isEmpty && sol.type == mkConst `AtlasA.TCS6561 do
    throwError "endpoint is not exactly the closed named target"
  unless sol.value == mkApp (mkConst `TreeCertificate.Target.official)
      (mkConst `TreeCertificate.AtlasMachine.compile) do
    throwError "unexpected proof term"
  for (decl, src) in [
    (endName, `DotDepth),
    (`AtlasA.TCS6561, `Definitions.hex_ec.hex_7f.Def_TCS500_A_Automata), (`AtlasA.dotDepth, `Definitions.hex_ec.hex_7f.Def_TCS500_A_Automata),
    (`AtlasA.marked, `Definitions.hex_ec.hex_7f.Def_TCS500_A_Automata), (`AtlasA.DFA.code, `Definitions.hex_ec.hex_7f.Def_TCS500_A_Automata),
    (`AtlasA.DFA.accepts, `Definitions.hex_ec.hex_7f.Def_TCS500_A_Automata), (`AtlasA.Recursive, `Definitions.hex_59.hex_d0.Def_TCS500_A_Foundations),
    (`AtlasA.Class, `Definitions.hex_59.hex_d0.Def_TCS500_A_Foundations), (`AtlasA.TM.exec, `Definitions.hex_59.hex_d0.Def_TCS500_A_Foundations),
    (`AtlasA.Deterministic, `Definitions.hex_59.hex_d0.Def_TCS500_A_Foundations)] do
    unless owner env decl == src do throwError "wrong owner for {decl}"
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut queue := #[endName]
  let mut seen : NameHashSet := {}
  let mut mods : NameSet := {}
  let mut axs : NameSet := {}
  let mut group : NameSet := {}
  let mut count : Nat := 0
  let mut cursor := 0
  for _ in [:500000] do
    if cursor == queue.size then break
    let n := queue[cursor]!
    cursor := cursor + 1
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := checked.find? n | throwError "unresolved constant {n}"
    if ci.isUnsafe || ci.isPartial then throwError "unsafe/partial {n}"
    if ci.isAxiom then
      unless allowed.contains n do throwError "unexpected axiom {n}"
      axs := axs.insert n
    let src := owner env n
    if src.isAnonymous then throwError "missing owner for {n}"
    mods := mods.insert src
    if (`Definitions).isPrefixOf src then group := group.insert src
    if (`TreeCertificate).isPrefixOf n then count := count + 1
    for d in deps ci do
      unless seen.contains d do queue := queue.push d
  unless cursor == queue.size do throwError "traversal bound reached"
  for decl in [`TreeCertificate.Verdict.all_membership, `TreeCertificate.Verdict.correct,
    `TreeCertificate.Verdict.effective, `TreeCertificate.Target.member_data,
    `TreeCertificate.Target.dotDepth_iff, `TreeCertificate.Target.parse_data,
    `TreeCertificate.Target.legal_iff, `TreeCertificate.AtlasMachine.fuel_unique,
    `TreeCertificate.InputBits.exists_code, `TreeCertificate.AtlasMachine.execute_eval] do
    unless seen.contains decl do throwError "dependency absent {decl}"
  if seen.contains `AtlasA.TCS0946 then throwError "unexpected compatibility dependency"
  let direct := axs.toArray.qsort Name.lt
  let cached := (← collectAxioms endName).qsort Name.lt
  unless direct == cached do throwError "axiom scans disagree"
  logInfo m!"Exact closed target, proof term and declaration origins checked."
  logInfo m!"{seen.size} constants ({count} named under TreeCertificate), {mods.toArray.size} modules."
  logInfo m!"Definitions modules in the term closure: {group.toArray}."
  logInfo m!"Direct and cached axiom scans agree: {direct}."

end RefereeKernel
