import DirectTarget
namespace Direct
open TCS178
set_option autoImplicit false
variable {U W Y T : Type} [Sem U] [Sem W] [OrdSem Y] [OrdSem T]
instance pairSem {A B : Type} [Sem A] [Sem B] : Sem (A × B) where
  mul a b := (a.1*b.1,a.2*b.2)
  assoc _ _ _ := Prod.ext (Sem.assoc _ _ _) (Sem.assoc _ _ _)

def schedule (next : Nat → Nat) (q : Nat) : Nat → Nat
  | 0 => q
  | n+1 => next (schedule next q n)
theorem increasing (next : Nat → Nat) (grow : ∀ q, q ≤ next q) (q : Nat) {a b : Nat}
    (e : a ≤ b) : schedule next q a ≤ schedule next q b := by
  induction e with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (grow _)

end Direct
