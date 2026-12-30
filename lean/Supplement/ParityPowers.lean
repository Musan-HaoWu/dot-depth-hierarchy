import DirectConcrete

/-! The factorial power and its successor in the actual finite quotient.
The color map need only be multiplicative, and can forget the extra
precision-one tests kept by the default finite representation. -/

open Set LanguageBase.Generation LanguageBase.Generation.Ordinary
open LanguageBase.Generation.Effective
namespace DirectTests.Finite.ParityPowers
open Precision Quotients
set_option autoImplicit false
attribute [local instance] asSem

private theorem evenImage {X M : Type} [Monoid X] [TCS178.Sem M]
    (α : X → M) (mul : ∀ u v, α (u*v) = α u * α v)
    (b : X) (ne : α b ≠ α b * α b) (eo : (α b * α b) * α b = α b)
    {m : ℕ} (hm : 0 < m) (id : b^m * b^m = b^m) : α (b^m) = α b * α b := by
  have two (n : ℕ) (hn : 0 < n) :
      α (b^n) = α b ∨ α (b^n) = α b * α b := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases z : n = 0
      · subst n
        exact Or.inl (by rw [pow_one])
      rw [pow_succ,mul]
      rcases ih (by omega) with odd|even
      · exact Or.inr (by rw [odd])
      · exact Or.inl (by rw [even,eo])
  rcases two m hm with odd|even
  · have eq := congrArg α id
    rw [mul,odd] at eq
    exact (ne eq.symm).elim
  · exact even

/-- At every positive precision, the two adjacent powers are equivalent
at grade two. Their colors differ, since the idempotent power is even. -/
theorem adjacent (x : Input) (h : x.2.1 = 2) (a : Word x.1) (k : ℕ) (_hk : 1 ≤ k)
    {M : Type} [TCS178.Sem M] (α : (quotient x k).M → M)
    (mul : ∀ u v, α (u*v) = α u * α v)
    (ne : α (β x k a) ≠ α (β x k a) * α (β x k a))
    (eo : (α (β x k a) * α (β x k a)) * α (β x k a) = α (β x k a)) :
    let m := (Nat.card (quotient x k).M).factorial
    let v := β x k (a^m)
    let b := β x k a
    let o := α b
    let e := o*o
    v*v = v ∧ (order x k).le 2 v (v*b) ∧ (order x k).le 2 (v*b) v ∧
      α v = e ∧ α b = o := by
  intro m v b o e
  have id : v*v = v := by
    unfold v
    rw [map_pow]
    exact factorial_power b
  have c : α v = e := by
    unfold v
    rw [map_pow]
    exact evenImage α mul b ne eo (Nat.factorial_pos _) (factorial_power b)
  have hi : 2 ≤ x.2.1 := by omega
  have same := (sameB (i := 2) (n := k-1) (u := a^m) (v := a^(m+1))).mp
    (fun L p => (powers (quotient x k) a (i := 1) hi L p).symm)
  have succ : v*b = β x k (a^(m+1)) := by rw [pow_succ,map_mul]
  refine ⟨id,?_,?_,c,rfl⟩
  · rw [succ]
    exact (rel (quotient x k) hi _ _).mpr same.1
  · rw [succ]
    exact (rel (quotient x k) hi _ _).mpr same.2

#print axioms adjacent
end DirectTests.Finite.ParityPowers
