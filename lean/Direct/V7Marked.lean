import DirectAdjoin

/-! Any generator, including the identity, is the middle of one cut.
No isolation at a higher grade or padding alphabet is needed. -/
namespace Direct.Limits.System.Cuts
open TCS178
set_option autoImplicit false
variable {M W A : Type} [Sem M] [Sem W] {B : Limits} {S : System M W}

def alphabet (C : Cuts S B.h A) (b : B.Exact M) : Alphabet S b where
  e := C.e
  ε := C.ε
  short w := ∃ o, w = C.mark o
  first := ⟨none,C.empty.symm⟩
  letters := C.letters
  image := C.image
  padded := by
    rintro i hi r k hk _ ⟨o,rfl⟩ Q
    have h := C.splitCut b i hi r k _ hk (Nat.le_refl _) o C.ε.one C.ε.one
    dsimp only at h
    rw [C.ε.left,C.ε.right] at h
    exact h

end Direct.Limits.System.Cuts
