import Std
namespace Direct.Observation

def fac : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*fac n

theorem fac_pos (n : Nat) : 0 < fac n := by
  induction n with
  | zero => simp [fac]
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos _) ih

theorem fac_div {d b : Nat} (pos : 0 < d) (le : d ≤ b) : d ∣ fac b := by
  induction b with
  | zero => omega
  | succ n ih =>
    by_cases eq : d = n + 1
    · subst d; exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_left _ _)

end Direct.Observation
