import V7Product
/-! An instance with exponent two.  No choice of a new rank can
make the relation contain the first correction. -/
namespace PowerExample
open Direct.Products
set_option autoImplicit false

inductive Value
  | zero | unit | twist
  deriving DecidableEq

open Value

instance : Finite Value :=
  Set.finite_univ_iff.mp
    (Set.Finite.subset (List.finite_toSet [zero,unit,twist])
      (by intro a _; cases a <;> simp))

def times : Value → Value → Value
  | zero, _ | _, zero => zero
  | unit, x | x, unit => x
  | twist, twist => unit

instance : Monoid Value where
  mul := times
  one := unit
  one_mul := by intro a; cases a <;> rfl
  mul_one := by intro a; cases a <;> rfl
  mul_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl

instance : PartialOrder Value where
  le a b := a = zero ∨ a = b
  le_refl _ := Or.inr rfl
  le_trans := by
    rintro a b c (ha|rfl) h
    · exact .inl ha
    · exact h
  le_antisymm := by
    rintro a b (ha|ha) (hb|hb)
    all_goals first | exact ha | exact hb.symm | exact ha.trans hb.symm

def dem : ℕ → Value
  | 0 => twist
  | _+1 => zero

local instance : Monoid Unit where
  mul := fun _ _ => ()
  one := ()
  mul_assoc := by intros; rfl
  one_mul := by intro x; cases x; rfl
  mul_one := by intro x; cases x; rfl

def exampleTower : Tower Unit Unit Value 0 where
  γ := MonoidHom.id _
  Q _ := twist
  demand t _ := dem t
  base _ := rfl
  mono := by
    rintro a b c d (rfl|rfl) (rfl|rfl)
    · exact .inl rfl
    · exact .inl rfl
    · exact .inl (by cases a <;> rfl)
    · exact .inr rfl
  lower := by
    intro t p _ tp x
    cases p with
    | zero => have : t = 0 := by omega
              subst t
              exact le_rfl
    | succ p => exact .inl rfl
  σ := Nat.succ
  ge t _ := Nat.le_succ t
  split _ _ _ _ := .inl rfl
  R _ f := f = unit
  mul := by
    rintro _ _ _ _ rfl rfl
    rfl
  limit := 2
  pos := by decide
  trigger := by
    rintro e f rfl _ _
    exact ⟨2,by decide,le_rfl,by rw [pow_two]; exact rfl,by rw [pow_two]; exact rfl⟩

theorem properWeakening : exampleTower.R () unit ∧
    ¬ exampleTower.R () (unit * exampleTower.Q () * unit) ∧
      exampleTower.R () ((unit * exampleTower.Q () * unit)^2) := by
  refine ⟨rfl,?_,?_⟩
  · change twist ≠ unit
    decide
  · rw [pow_two]; rfl

theorem allProducts (xs : List Unit) (h : xs ≠ []) :
    exampleTower.Covered (exampleTower.σ^[exampleTower.steps * 3] 1) xs.prod := by
  exact exampleTower.uniformCoverage (Nat.zero_le 1) xs h
    (fun _ _ => ⟨unit,rfl,Or.inl rfl⟩)
#print axioms properWeakening
#print axioms allProducts
end PowerExample

