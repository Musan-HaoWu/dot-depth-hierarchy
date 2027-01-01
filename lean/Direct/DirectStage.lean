import DirectSupply
namespace Direct.Limits
open Shape
set_option autoImplicit false
variable {M X : Type} [TCS178.Sem M] [TCS178.Sem X] {B : Limits} {k : Nat} {α : X → M}
namespace Stage
variable (S : Stage B k α)

def nextView (i : Nat) : View X (Letter M) :=
  { S.V i with sup := fun _ x l => S.Supply i x l }

def next : Stage B k α where
  V := S.nextView
  laws := {
    hom := S.laws.hom
    mono := S.laws.mono
    const := S.const
    prod := S.mul
    trunc := fun _ _ _ _ h u e x p _ _ => S.same h u e x p }
  down := by
    rintro i n x t u ht e ⟨hu,r⟩
    refine ⟨ht,(S.nextView i).copy k
      (P := B.legal B.h i n) (Q := B.legal B.h i n) ?_ e
      (all_imp _ ht.2 (fun _ q => q.2)) (all_imp _ hu.2 (fun _ q => q.2)) x r⟩
    exact fun a b ha hb ab y hy _ _ => S.same ha hb ab y hy

/-- No grades are queried at depth zero. Subsequent stages consult exactly
the fragments on strictly higher grades of the preceding stage. -/
def seed (B : Limits) (k : Nat) (α : X → M) (hom : ∀ x y, α (x*y) = α x * α y)
    (V : Nat → View X (Letter M))
    (mon : ∀ i u v w t, (V i).le k u v → (V i).le k w t → (V i).le k (u*w) (v*t)) :
    Stage B k α where
  V i := { V i with sup := fun _ _ _ => True }
  laws := {
    hom := hom
    mono := mon
    const := fun _ _ _ _ => trivial
    prod := fun _ _ _ _ _ _ _ _ _ => trivial
    trunc := fun _ _ _ _ _ _ _ _ _ => trivial }
  down := by
    rintro i n x t u ht _ _
    exact ⟨ht,View.constant _ k x t (all_imp t (allTrue t) (fun _ _ _ _ => trivial))⟩

def build (B : Limits) (k : Nat) (α : X → M) (hom : ∀ x y, α (x*y) = α x * α y)
    (V : Nat → View X (Letter M))
    (mon : ∀ i u v w t, (V i).le k u v → (V i).le k w t → (V i).le k (u*w) (v*t)) :
    Nat → Stage B k α
  | 0 => seed B k α hom V mon
  | d+1 => (build B k α hom V mon d).next
#print axioms build
end Stage
end Direct.Limits
