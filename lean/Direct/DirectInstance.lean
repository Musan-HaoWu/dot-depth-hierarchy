import DirectModel
open Set LanguageBase.Generation LanguageBase.Generation.Ordinary
open LanguageBase.Generation.Effective
open scoped Pointwise
namespace DirectTests
open Precision Quotients Direct Direct.Limits
set_option autoImplicit false
noncomputable section
attribute [local instance] asSem
variable (x : Input) (a : Fin x.1) (h : 1 ≤ x.2.1)

/-- At precision k, the singleton a^k is already a grade-one test. -/
theorem singletonPower (n : ℕ) :
    {(FreeMonoid.of a)^n} ∈ H (Fin x.1) 0 (n-1) := by
  cases n with
  | zero => rw [pow_zero]; exact gap (eps 0 0)
  | succ n =>
    change {(FreeMonoid.of a)^(n+1)} ∈ H (Fin x.1) 0 n
    induction n with
    | zero => rw [pow_one]; exact marker a 0 0
    | succ n ih => simpa only [Set.singleton_mul_singleton,pow_succ] using cat ih (marker a 0 n)

end
end DirectTests
