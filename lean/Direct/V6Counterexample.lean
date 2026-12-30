import V6Table

/-! # The three-point counterexample following Corollary 3.11

In the two-point source, both colors belong to a single class at
each grade. In the target, red occurs at a and b and blue at c.
The two class orders are {a} < {b,c} and {b} < {a,c}.
-/

namespace Direct.Graded.Counterexample
set_option autoImplicit false

inductive Point where
  | a | b | c
deriving DecidableEq

open Point

def source : Frame Bool Bool where
  img := id
  le _ _ _ := True
  refl _ _ := trivial
  trans _ _ _ _ _ _ := trivial
  points := [false,true]
  complete x := by cases x <;> simp

def rank (i : Nat) : Point → Nat
  | a => if i = 1 then 0 else 1
  | b => if i = 1 then 1 else 0
  | c => 1

def target : Frame Point Bool where
  img p := decide (p = c)
  le i x y := rank i x ≤ rank i y
  refl _ _ := Nat.le_refl _
  trans _ _ _ _ := Nat.le_trans
  points := [a,b,c]
  complete x := by cases x <;> simp

def sourceCmp : source.Comparisons where
  cmp _ _ _ := true
  spec _ _ _ := by simp [source]

def targetCmp : target.Comparisons where
  cmp i x y := decide (rank i x ≤ rank i y)
  spec _ _ _ := decide_eq_true_iff

theorem fails_refinement : ¬target.Refines 2 := by
  intro ref
  have wrong := (ref 1 2 (by decide) (by decide) (by decide) a c (by simp [target,rank])).1
  exact (by simp [target,rank] : ¬ target.le 1 c a) wrong

/-- Inclusion of all trees at both grades already holds at a itself.
No red target witnesses both inclusions of class images. -/
theorem incompatible :
    source.Covers target 2 1 false a ∧ source.Covers target 2 2 false a ∧
    ¬ ∃ y, target.img y = source.img false ∧
      ∀ i ∈ low 2, source.Palette target i false y := by
  refine ⟨?_,?_,?_⟩
  · apply (source.table_covers target sourceCmp targetCmp 2 1 (by decide) false a).mp
    decide +kernel
  · apply (source.table_covers target sourceCmp targetCmp 2 2 (by decide) false a).mp
    decide +kernel
  · rintro ⟨y,red,pal⟩
    have hc (i : Nat) (m : i ∈ low 2) : target.le i c y := by
      obtain ⟨z,_,zy,blue⟩ := pal i m true trivial trivial
      change decide (z = c) = true at blue
      rwa [of_decide_eq_true blue] at zy
    cases y with
    | a => exact (by simp [target,rank] : ¬target.le 1 c a) (hc 1 (by decide))
    | b => exact (by simp [target,rank] : ¬target.le 2 c b) (hc 2 (by decide))
    | c => exact (by decide : target.img c ≠ source.img false) red

#print axioms incompatible
#print axioms fails_refinement
end Direct.Graded.Counterexample
