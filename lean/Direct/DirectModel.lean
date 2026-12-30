import DirectComparison
open Set LanguageBase.Generation LanguageBase.Generation.Ordinary
open LanguageBase.Generation.Effective
open scoped Pointwise
namespace DirectTests
open Precision Quotients Direct Direct.Limits
set_option autoImplicit false
noncomputable section
variable (x : Input) (k : ℕ)
local instance asSem (M : Type) [Monoid M] : TCS178.Sem M :=
  { mul := (· * ·), assoc := mul_assoc }

abbrev β (x : Input) (k : ℕ) := (tower x k).β
def enum (T : Type) [Finite T] : List T := by
  let := Fintype.ofFinite T
  exact Finset.univ.toList
theorem enumAll {T : Type} [Finite T] (u : T) : u ∈ enum T := by
  unfold enum; simp
theorem enumLength {T : Type} [Finite T] : (enum T).length = Nat.card T := by
  let := Fintype.ofFinite T
  rw [Nat.card_eq_fintype_card]; unfold enum; simp

end
end DirectTests
