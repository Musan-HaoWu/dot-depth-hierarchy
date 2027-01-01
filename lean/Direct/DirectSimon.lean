import DirectCover
import DirectForest
namespace Direct
open TCS178
set_option autoImplicit false
variable {U W Y T : Type} [Sem U] [Sem W] [OrdSem Y] [OrdSem T]

@[instance_reducible] def monoidOf {A : Type} [Sem A] (e : UnitInfo A) : Monoid A where
  mul := (· * ·)
  one := e.one
  mul_assoc := Sem.assoc
  one_mul := e.left
  mul_one := e.right

end Direct
