import V7Language
import Mathlib.Algebra.Group.End

/-! # Presenting a quotient-closed finite Boolean algebra

Right quotients act on the algebra by transformations. Left quotients
show that two words agreeing on the algebra act in exactly the same way.
-/
namespace Direct.Words
open LanguageBase.Generation LanguageBase.Generation.Ordinary Set
set_option autoImplicit false

structure Base {A : Type} (B : Languages A) : Prop where
  finite : B.Finite
  empty : ∅ ∈ B
  compl : ∀ ⦃U⦄, U ∈ B → Uᶜ ∈ B
  union : ∀ ⦃U V⦄, U ∈ B → V ∈ B → U ∪ V ∈ B
  left : ∀ (u : FreeMonoid A) ⦃U⦄, U ∈ B → {v | u*v ∈ U} ∈ B
  right : ∀ (u : FreeMonoid A) ⦃U⦄, U ∈ B → {v | v*u ∈ U} ∈ B

namespace Base
variable {A : Type} {B : Languages A} (b : Base B)
include b

theorem meet {U V} (u : U ∈ B) (v : V ∈ B) : U ∩ V ∈ B := by
  simpa using b.compl (b.union (b.compl u) (b.compl v))

def action : FreeMonoid A →* Function.End B where
  toFun w L := ⟨{v | v*w ∈ L.val},b.right w L.property⟩
  map_one' := by
    funext L
    apply Subtype.ext
    ext x
    change x * 1 ∈ L.val ↔ x ∈ L.val
    rw [mul_one]
  map_mul' u v := by
    funext L
    apply Subtype.ext
    ext x
    change x * (u*v) ∈ L.val ↔ (x*u)*v ∈ L.val
    rw [mul_assoc]

theorem kernel (u v) :
    b.action u = b.action v ↔ ∀ L ∈ B, u ∈ L ↔ v ∈ L := by
  constructor
  · intro e L l
    have q := congrArg (fun f : Function.End B => (f ⟨L,l⟩).val) e
    have g := Set.ext_iff.mp q 1
    change 1 * u ∈ L ↔ 1 * v ∈ L at g
    simpa using g
  · intro h
    funext L
    apply Subtype.ext
    ext x
    exact h _ (b.left x L.property)

theorem atom (u : FreeMonoid A) : {v | b.action u = b.action v} ∈ B := by
  have full : (univ : Lang A) ∈ B := by simpa using b.compl b.empty
  have e : {v | b.action u = b.action v} = {v | v ∈ (univ : Lang A) ∧
      ∀ L ∈ {L ∈ B | u ∈ L}, v ∈ L} := by
    ext v
    rw [mem_ofPred_eq,b.kernel]
    constructor
    · exact fun h => ⟨mem_univ _,fun _ l => (h _ l.1).mp l.2⟩
    · intro p L l
      exact ⟨fun m => p.2 L ⟨l,m⟩,fun n => by
        by_contra r
        exact p.2 Lᶜ ⟨b.compl l,r⟩ n⟩
  rw [e]
  exact meets (P := fun L => L ∈ B) full (fun _ _ => b.meet)
    (b.finite.subset (fun _ l => l.1)) (fun _ m => m.1)

/-- This applies also to a one-atom base, and to an empty alphabet. -/
theorem presentation {D : Type} (η : List A → D)
    (eq : ∀ u v : FreeMonoid A, η u.toList = η v.toList ↔ b.action u = b.action v) :
    level η 0 = B := by
  have : Finite B := b.finite
  have : Finite (Function.End B) := (inferInstance : Finite (B → B))
  ext L
  constructor
  · intro h
    let f := fun t : Function.End B => {v | t = b.action v}
    exact finite_cover (P := fun U => U ∈ B) b.empty (fun _ _ u v => b.union u v)
      (fun u => f (b.action u)) ((Set.finite_range f).subset
        (by rintro _ ⟨u,rfl⟩; exact ⟨b.action u,rfl⟩)) b.atom (fun _ => rfl)
        (fun u l v m => (h u v ((eq u v).mpr m)).mp l)
  · intro l u v q
    exact (b.kernel u v).mp ((eq u v).mp q) L l

#print axioms presentation
end Base
end Direct.Words
