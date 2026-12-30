import DirectRoot

/- The combinatorial part of v6. No multiplication or relation between
grades is assumed of a frame. A concrete tree carries passive numbers. -/
namespace Direct.Graded
set_option autoImplicit false
variable {M X : Type}

structure Frame (X M : Type) where
  img : X → M
  le : Nat → X → X → Prop
  refl : ∀ i x, le i x x
  trans : ∀ i x y z, le i x y → le i y z → le i x z
  points : List X
  complete : ∀ x, x ∈ points

def Good (h i : Nat) : Concrete M → Prop
  | .node v cs => v.grade = i ∧ 1 ≤ i ∧ i ≤ h ∧
      ∀ t ∈ cs, i ≤ t.root.grade ∧ Good h t.root.grade t

namespace Frame
variable (F : Frame X M)

def Real (x : X) : Concrete M → Prop
  | .node v cs => F.img x = v.image ∧
      ∀ t ∈ cs, ∃ y, F.le t.root.grade x y ∧ Real y t

def Supports (x : X) (t : Concrete M) :=
  ∃ y, F.le t.root.grade x y ∧ F.Real y t

theorem atRoot {x t} : F.Real x t ↔ F.img x = t.root.image ∧
    ∀ u ∈ t.sons, F.Supports x u := by cases t; rw [Real]; exact Iff.rfl

theorem down {x y : X} {t : Concrete M} (e : F.le t.root.grade x y) (s : F.Supports y t) :
    F.Supports x t := by
  obtain ⟨v,yv,r⟩ := s
  exact ⟨v,F.trans _ _ _ _ e yv,r⟩

end Frame
end Direct.Graded
