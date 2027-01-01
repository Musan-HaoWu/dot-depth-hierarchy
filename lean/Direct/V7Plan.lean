import V7Machine
import DirectShortcut

namespace DirectTests.Finite
open Direct Direct.Limits
open scoped Direct.Words
set_option autoImplicit false
noncomputable section
attribute [local instance] asSem

structure Plan (x : Input) (z : ¬Small x) where
  B : Limits
  height : B.h = x.2.1
  b : B.Exact (Carrier x)

variable (x : Input) (z : ¬Small x)
def plan : Plan x z :=
  let e := counts (system x z).all x.2.1
  ⟨e.choose,e.choose_spec.1,e.choose_spec.2⟩

namespace Plan
variable {x : Input} {z : ¬Small x} (P : Plan x z)
abbrev S (_P : Plan x z) := system x z

def C : P.S.Cuts P.B.h (Fin x.1) := by
  rw [P.height]
  exact (problem x).split ⟨0,letterPresent x z⟩ x.2.1

theorem certificate : ∃ p, (P.S.levels P.b).assemble.Certificate p :=
  P.S.certificate P.b P.C (P.C.alphabet P.b)
end Plan
end
end DirectTests.Finite
