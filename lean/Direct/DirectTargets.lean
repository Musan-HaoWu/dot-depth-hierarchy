import DirectRealize
namespace Direct.Limits.Levels
open Shape Tower
set_option autoImplicit false
variable {M W Y : Type} [TCS178.Sem M] [TCS178.Sem Y] {B : Limits}
    (D : Levels B M W) {p : Params}

def Reversal (δ : M → Nat) :=
  ∀ k, 1 ≤ k → ∀ j ∈ low B.h, ∀ x y, (D.view j).le k x y →
    δ (D.image y) = δ (D.image x) ∧ ∀ i ∈ low (j-1), (D.view i).le k y x

structure Output (δ : M → Nat) (O : Order Y M) where
  depth : B.h ≤ O.depth
  finite : ∃ pool : List Y, ∀ y, y ∈ pool
  images : ∀ w, ∃ y, O.img y = D.image w
  zero : ∀ y v, δ (O.img y) = δ (O.img v) → O.le 0 y v

theorem rootImage {k} (x : (D.seq k).U) :
    D.image ((D.seq k).rep x) = (D.seq k).img x := by
  rw [← D.img k, (D.seq k).section_eq]

end Direct.Limits.Levels
