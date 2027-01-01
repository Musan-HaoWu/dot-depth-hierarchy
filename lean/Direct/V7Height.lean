import V7Compression
import V7Ideal

/-! # The ideal height of the output monoid

The finite enumeration and the ordered semigroup structure are supplied here.
In particular the multiplication rules require no external rank function.
-/
namespace Direct.Products
open TCS178
set_option autoImplicit false

variable {B : Type} [Monoid B] [PartialOrder B]
    (mono : ∀ {a b c d : B}, a ≤ b → c ≤ d → a*c ≤ b*d)

private abbrev ordered : OrdSem B where
  assoc := mul_assoc
  refl := le_refl
  trans := le_trans
  anti := le_antisymm
  mono := mono

variable [Finite B]

private noncomputable def palette : @Palette B (ordered mono) := by
  let := Fintype.ofFinite B
  let := ordered mono
  exact {
    pool := Finset.univ.toList
    complete := by simp
    unique := Finset.nodup_toList _
    one := 1
    unit := mul_one
  }

/-- Maximum number of strict descents through idempotent-generated
principal two-sided ideals. -/
noncomputable def idealHeight : ℕ :=
  @TwoSided.height B (ordered mono) (palette mono)

/-- A chain contributes to the score of `x` when its last ideal contains `x`. -/
noncomputable def idealScore (x : B) : ℕ :=
  @TwoSided.score B (ordered mono) (palette mono) x

theorem height_le : idealHeight mono ≤ Nat.card B := by
  apply Nat.le_trans (@TwoSided.finite B (ordered mono) (palette mono))
  let := Fintype.ofFinite B
  simp [palette,Nat.card_eq_fintype_card]

theorem score_bound (x : B) : idealScore mono x ≤ idealHeight mono :=
  @TwoSided.bound B (ordered mono) (palette mono) x

theorem score_mul (x y : B) :
    max (idealScore mono x) (idealScore mono y) ≤ idealScore mono (x*y) :=
  max_le_iff.mpr (@TwoSided.mul B (ordered mono) (palette mono) x y)

theorem score_gain {f g : B} (hf : f*f=f) (hg : g*g=g)
    (fg : f*g=g) (gf : g*f=g) (ne : f ≠ g) : idealScore mono f < idealScore mono g :=
  @TwoSided.rise B (ordered mono) f g (palette mono) hf hg fg gf ne

#print axioms height_le
#print axioms score_bound
#print axioms score_mul
#print axioms score_gain
end Direct.Products
