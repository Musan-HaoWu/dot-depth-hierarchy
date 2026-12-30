import DirectSimon
import DirectAdjoin
namespace Direct.Limits
set_option autoImplicit false
open TCS178
variable {M W A : Type} [Sem M] [Sem W] {B : Limits} {S : System M W} {b : B.Exact M}

namespace System
variable (S : System M W) (b : B.Exact M) (C : Cuts S B.h A) (a : Alphabet S b)

include C a in
theorem oneGrade : (S.levels b).One :=
  ⟨S.rate B,S.singleGrade b C a⟩

include C a in
theorem certificate : ∃ p, (S.levels b).assemble.Certificate p :=
  (S.levels b).existsCertificate (S.oneGrade b C a)

#print axioms oneGrade
#print axioms certificate
end System
end Direct.Limits
