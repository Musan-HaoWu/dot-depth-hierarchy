import TCS178

/-! # Replacing one letter of an idempotent power
Only the idempotent case needs to be established on concrete quotients.
The implication between successive grades uses two copies of that point. -/
namespace Direct
open TCS178
set_option autoImplicit false
variable {X : Type} [Sem X]

/-- At idempotents, a single local implication suffices for all insertions.
No assumption of aperiodicity on the base is needed. -/
theorem contextual (R : Nat → X → X → Prop) (h : Nat)
    (refl : ∀ i x, R i x x)
    (mul : ∀ i x y a b, R i x y → R i a b → R i (x*a) (y*b))
    (base : ∀ x y, R 0 x y → R 0 y x)
    (prev : ∀ i, i+1 < h → ∀ x y, R (i+1) x y → R i x y)
    (step : ∀ i, i < h → ∀ e y, Idem e → R i e (e*y*e) → R i (e*y*e) e → R (i+1) e (e*y*e)) :
    ∀ j, j < h → ∀ v y, R j y v → ∀ n, Idem (pp v n) →
      R (j+1) (pp v (n+1)) (pp v n*y*pp v n) := by
  have special (j) (hj : j < h) (e y) (id : Idem e) (l : R j y e) :
      R (j+1) e (e*y*e) := by
    have r := mul j _ _ _ _ (mul j _ _ _ _ (refl _ e) l) (refl _ e)
    rw [show e*e=e from id,show e*e=e from id] at r
    apply step j hj e y id _ r
    induction j with
    | zero => exact base _ _ r
    | succ j ih =>
      have s := prev j hj _ _ l
      have t := prev j hj _ _ r
      exact step j (by omega) e y id (ih (by omega) s t) t
  intro j hj v y l n id
  have eq : pp v (n+n) * v = pp v n := (ppAdd v n n).trans id
  have p := mul j _ _ _ _ (refl j (pp v (n+n))) l
  rw [eq] at p
  have q := special j hj _ _ id p
  have commute (a : Nat) : v * pp v a = pp v a * v := by
    change pp v 0 * pp v a = pp v a * pp v 0
    rw [← ppAdd,← ppAdd,Nat.zero_add,Nat.add_zero]
  have z := mul (j+1) _ _ _ _ (refl _ v) q
  rw [← Sem.assoc,← Sem.assoc,commute n,
      Sem.assoc (pp v n) v,← Sem.assoc v _ y,commute (n+n),eq,
      ← Sem.assoc (pp v n) (pp v n),show pp v n * pp v n = pp v n from id] at z
  exact z

#print axioms contextual
end Direct
