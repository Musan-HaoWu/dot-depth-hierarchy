import GradedTest
import GradedDecorate
import GradedSupplyTree

/-! The ordinary frame underlying each target quotient. -/
namespace Direct.Limits
open Graded Shape
set_option autoImplicit false
variable {M W : Type} [TCS178.Sem M] {B : Limits}

namespace QuotientData
variable (Q : QuotientData M W)

def frame : Frame Q.U M where
  img := Q.ord.img
  le := Q.ord.le
  refl := Q.ord.refl
  trans := Q.ord.trans
  points := Q.points
  complete := Q.complete

theorem real_iff (x : Q.U) (t : Concrete M) : Q.frame.Real x t ↔ Q.ord.Real x t := by
  cases t with
  | node v cs =>
    rw [Frame.Real,Order.Real]
    refine and_congr Iff.rfl (forall_congr' fun u => forall_congr' fun m =>
      exists_congr fun y => and_congr Iff.rfl (real_iff y u))
termination_by sizeOf t
decreasing_by
  have lt := List.sizeOf_lt_of_mem m
  simp_wf; subst_vars; try simp only [Rose.node.sizeOf_spec]
  omega

theorem supports_iff (x : Q.U) (t : Concrete M) :
    Q.frame.Supports x t ↔ Q.ord.Supports x t :=
  exists_congr fun y => and_congr Iff.rfl (Q.real_iff y t)

end QuotientData
end Direct.Limits
