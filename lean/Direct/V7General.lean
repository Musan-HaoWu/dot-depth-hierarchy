import V7Marked
import GradedQuotient
import DirectMain

/-! # Transfer in towers with marked cuts

The theorem uses only the laws on the quotients, cuts and generators.
It makes no reference to a language hierarchy or to a particular base.
The elementary data are independent of all bounds on templates. -/
namespace Direct.Limits.System
open TCS178
set_option autoImplicit false
variable {M W A : Type} [Sem M] [Sem W] (S : System M W)

/-- Starting at a single precision, all levels have their final class
images and every finite comparison tree transfers to every target.
The target point is chosen once, before the tree or grade is given. -/
theorem markedTransfer {h : Nat} (pos : 1 ≤ h) (C : Cuts S h A)
    (ref : S.Nested h) :
    ∃ p, 1 ≤ p ∧
      (∀ q, p ≤ q → ∀ k, 1 ≤ k → ∀ x, ∃ y, S.Common h q k x y) ∧
      ∀ i ∈ low h, S.Transfers i p ∧
        (∀ q, p ≤ q → S.InFamily i q = S.InFamily i p) ∧
        ∀ F, (∃ q, 1 ≤ q ∧ S.Decided i q F) ↔ S.Pure i p F := by
  obtain ⟨B,rfl,b⟩ := counts S.all h
  obtain ⟨p,c⟩ := S.certificate b C (C.alphabet b)
  obtain ⟨hp,all⟩ := S.allLevels b pos C.depth ref c
  exact ⟨p B.h,hp,fun _ e _ hk x => S.commonAbove b pos C.depth ref c e _ hk x,all⟩

#print axioms markedTransfer
end Direct.Limits.System
