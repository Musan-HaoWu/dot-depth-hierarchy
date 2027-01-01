import DirectAdjoin
namespace Direct.Limits
open Classical TCS178
set_option autoImplicit false
variable {M X W : Type} [Sem M] [Sem X] {B : Limits}

variable (O : Direct.Order X M) (h : Nat)
def together (x : X) (a : M) := ∃ y, O.le h x y ∧ O.le h y x ∧ O.img y = a

namespace System
variable (S : System M W) (b : B.Exact M)
def Img (i k : Nat) (x : (S.seq k).U) (a : M) := together (S.seq k).ord i x a

def Transfers (i K : Nat) := ∀ k, 1 ≤ k → ∀ x, ∃ y, ∀ a, S.Img i K x a → S.Img i k y a

end System
end Direct.Limits
