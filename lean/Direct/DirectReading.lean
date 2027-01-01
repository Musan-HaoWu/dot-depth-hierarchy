import DirectRoot
namespace Direct
open Shape
set_option autoImplicit false
variable {X M : Type}

theorem BelowNode.real {V : View X (Letter M)} {k x} {a b : Dia M}
    (e : BelowNode a b) (h : V.Real k x b) : V.Real k x a := by
  induction e with
  | self => exact h
  | dive m _ ih =>
    rw [View.Real] at h
    obtain ⟨y,xy,_,cs⟩ := h
    exact ih (V.reanchor xy (cs _ m))

theorem BelowNode.all {P : List (Letter M) → Prop} {a b : Dia M}
    (e : BelowNode a b) (h : b.All P) : a.All P := by
  induction e with
  | self => exact h
  | dive m _ ih => rw [Rose.All] at h; exact ih (h.2 _ m)

namespace Tower
variable (A : Tower X (Letter M))

structure Reading (N : Params) where
  decode : Nat → M
  allowed : Nat → Letter M → Prop
  unbounded : ∀ i ∈ low A.h, ∀ k, 1 ≤ k → ∀ x d,
    (d : Dia M).All (Every (allowed i)) → (A.V i).Real k x d →
    A.r k ≤ N i → ∃ e, (A.F i).fits (N i) e ∧ (A.V i).Real k x e ∧ into A.h d e
  earlier : ∀ i ∈ low A.h, ∀ k m, 1 ≤ k → k ≤ m → ∀ x l,
    (A.V i).sup m x l → (A.V i).sup k x l
  input : ∀ i ∈ low A.h, ∀ k, 1 ≤ k → ∀ x l, allowed i l → (A.V i).sup k x l →
    (∀ j ∈ above A.h i, N j ≤ k) →
    decode (A.α x) = l.image ∧ ∃ f, A.Old i N k l.params x f ∧
        ∀ j ∈ above A.h i, ∀ t ∈ l.req j, f j t

variable {A} {p : Params}
theorem antitone (c : A.Certificate p) (i j) (lo : 1 ≤ i) (ij : i ≤ j) (hi : j ≤ A.h) :
    A.bounds p j ≤ A.bounds p i := by
  induction ij with
  | refl => exact Nat.le_refl _
  | @step j l ih =>
    have g := c.1 j (low_mem.mpr ⟨Nat.le_trans lo l,Nat.le_trans (Nat.le_succ j) hi⟩)
    have h := A.large (p j) g.1
    exact Nat.le_trans (g.2 hi) (Nat.le_trans (Nat.le_trans (Nat.le_of_lt h.1) h.2) (ih (by omega)))

end Tower
end Direct
