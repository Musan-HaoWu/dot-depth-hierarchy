import DirectConcrete

/-! The unary parity example in Section 4.5. The color map records
emptiness and the two-state parity action. The test quotient retains
additional information and therefore projects onto these three colors. -/
open LanguageBase.Generation.Effective
namespace DirectTests.Finite.ParityDFA
set_option autoImplicit false

def x : Input := (1, 2, (0, [[1],[0]]))
def a : Word x.1 := FreeMonoid.of (⟨0,by decide⟩ : Fin x.1)

inductive Color where
  | unit | odd | even
  deriving DecidableEq

instance : Fintype Color where
  elems := {.unit,.odd,.even}
  complete c := by cases c <;> simp

def o : Color := .odd
def e : Color := .even

instance : Mul Color where
  mul
    | .unit, y => y
    | x, .unit => x
    | .odd, .odd => .even
    | .even, .even => .even
    | _, _ => .odd

instance : Monoid Color where
  one := .unit
  one_mul y := by cases y <;> rfl
  mul_one y := by cases y <;> rfl
  mul_assoc y z w := by cases y <;> cases z <;> cases w <;> rfl

instance : TCS178.Sem Color where
  assoc := mul_assoc

theorem colors : o ≠ e ∧ e*o=o ∧ o*e=o ∧ o*o=e := by decide

def col (w : Word x.1) : Color := (FreeMonoid.lift fun _ : Fin x.1 => o) w

theorem col_a : col a = o := FreeMonoid.lift_eval_of _ _

theorem col_mul (u v : Word x.1) : col (u*v) = col u * col v :=
  map_mul (FreeMonoid.lift fun _ : Fin x.1 => o) u v

theorem col_one : col 1 = .unit := map_one (FreeMonoid.lift fun _ : Fin x.1 => o)

private theorem col_snoc (w : Word x.1) (b : Fin x.1) :
    col (w * FreeMonoid.of b) = col w * o := by
  rw [col_mul]
  exact congrArg (col w * ·) (FreeMonoid.lift_eval_of _ _)

theorem col_empty (w : Word x.1) : col w = .unit ↔ w = 1 := by
  induction w using word_induction with
  | nil => exact iff_of_true col_one rfl
  | snoc w b _ =>
    rw [col_snoc]
    have ne : w * FreeMonoid.of b ≠ 1 := by
      intro h
      have := congrArg FreeMonoid.length h
      simp only [FreeMonoid.length_mul,FreeMonoid.length_of,FreeMonoid.length_one] at this
      omega
    cases col w <;> simp [ne,o]

def parity : Color → ℕ
  | .odd => 1
  | _ => 0

theorem col_state (w : Word x.1) : x.2.2.eval w = parity (col w) := by
  induction w using word_induction with
  | nil => rw [col_one]; rfl
  | snoc w b ih =>
    rw [Program.eval_snoc,ih,col_snoc]
    have z : b.val = 0 := by
      have h : b.val < 1 := b.isLt
      omega
    rw [z]
    cases col w <;> rfl

theorem refine (u v : Word x.1) (eq : β x 0 u = β x 0 v) : col u = col v := by
  have state := (quotient x 0).states u v eq
  rw [col_state,col_state] at state
  have unit : col u = .unit ↔ col v = .unit := by
    rw [col_empty,col_empty,← empty x u,← empty x v,eq]
  generalize col u = c, col v = d at state unit ⊢
  cases c <;> cases d <;> simp_all [parity]

#print axioms colors
#print axioms col_mul
#print axioms refine
end DirectTests.Finite.ParityDFA
