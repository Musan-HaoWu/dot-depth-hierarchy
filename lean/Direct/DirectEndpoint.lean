import DirectReport
import DirectCompiler
open LanguageBase LanguageBase.Generation.Effective
namespace DirectTests
set_option autoImplicit false

/-- A parsed job uses the report selected before the accepting set is read. -/
theorem jobCriterion (p : Job) {r : Report}
    (t : Checked (p.1,p.2.1,p.2.2.1) r) : member p ↔ check r.2 p.2.2.2 :=
  correct (p.1,p.2.1,p.2.2.1) t p.2.2.2

#print axioms jobCriterion
end DirectTests
