import DirectUnfold

namespace Direct.Limits
set_option autoImplicit false
open Shape Universal
variable {M X : Type} {B : Limits}

def frame (g : B.Growing) (i : Nat) : Frame (Dia M) where
  fits := B.fits i
  le := into B.h
  mono := fitsMono g i
  trans := into_comp _

namespace Stage
variable [TCS178.Sem M] [TCS178.Sem X] {k : Nat} {α : X → M} (S : Stage B k α)

theorem trueGood (g : B.Growing) (i n x) :
    Good (frame g i) ((S.V i).Real k x) n :=
  fun t u ft fu e r => (S.down i n x t u ft e ⟨fu,r⟩).2

theorem jointGood (g : B.Growing) {n x f} (h : Joint S.laws n x f) :
    ∀ i, Good (frame g i) (f i).mem (n i) :=
  fun i t u ht _ e r => jointDown _ S.down h i t u ht e r
#print axioms jointGood
end Stage
end Direct.Limits
