import V7Language
import V7Bases

/-! # Optimal partitions over every finite quotient base

The same depth works for all grades and all choices of accepting colours.
The comparison with other partitions holds even for overlapping covers.
-/
namespace Direct.Words
open LanguageBase.Generation LanguageBase.Generation.Ordinary
open TCS178 Set
set_option autoImplicit false
variable {A M : Type}

def Cover (F : Languages A) (C : Languages A) :=
  C.Finite ∧ C ⊆ F ∧ ∀ x, ∃ U ∈ C, x ∈ U

def Optimal (α : FreeMonoid A → M) (F : Languages A) (P : Languages A) :=
  P.Finite ∧ P ⊆ F ∧ (∀ U ∈ P, U.Nonempty) ∧ (∀ x, ∃! U, U ∈ P ∧ x ∈ U) ∧
  ∀ C, Cover F C → ∀ U ∈ P, ∃ V ∈ C, α '' U ⊆ α '' V

namespace Input
variable (X : Input A M) {i n : Nat}

def color (u : FreeMonoid A) := X.α u.toList

def Dominates (i n : Nat) :=
  ∀ k x, ∃ y, X.color '' block X.η i n x ⊆ X.color '' block X.η i k y

theorem commonDepth (C : Languages A) (fin : C.Finite) (ok : C ⊆ level X.η i) :
    ∃ k, ∀ L ∈ C, Sat X.η i k L := by
  induction C,fin using Set.Finite.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert L S _ _ ih =>
    obtain ⟨p,hp⟩ := sound X.basis _ _ (ok (mem_insert _ _))
    obtain ⟨q,hq⟩ := ih (fun _ m => ok (mem_insert_of_mem _ m))
    refine ⟨max p q,?_⟩
    intro R m
    rcases mem_insert_iff.mp m with rfl|e
    · exact hp.more X.basis (Nat.le_max_left _ _)
    · exact (hq R e).more X.basis (Nat.le_max_right _ _)

variable [Finite A] [Finite M]

theorem optimal_at (tr : X.Dominates i n) :
    Optimal X.color (level X.η i) (range (block X.η i n)) := by
  have law := ((series X.basis i).law n).both
  refine ⟨X.finiteBlocks i n,?_,?_,?_,?_⟩
  · rintro _ ⟨u,rfl⟩
    exact X.complete i n _ (block_sat X.basis u)
  · rintro _ ⟨u,rfl⟩
    exact ⟨u,law.refl _⟩
  · intro x
    refine ⟨block X.η i n x,⟨⟨x,rfl⟩,law.refl _⟩,?_⟩
    rintro _ ⟨⟨u,rfl⟩,p⟩
    ext z
    exact ⟨fun g => law.trans ⟨p.2,p.1⟩ g,fun g => law.trans p g⟩
  · rintro C ⟨fin,ok,cov⟩ _ ⟨x,rfl⟩
    obtain ⟨k,g⟩ := X.commonDepth C fin ok
    obtain ⟨y,u⟩ := tr k x
    obtain ⟨V,v,q⟩ := cov y
    exact ⟨V,v,u.trans (image_mono (fun _ j => (g V v y _ j).mp q))⟩

theorem membership_at (tr : X.Dominates i n) (F : Set M) :
    X.color ⁻¹' F ∈ level X.η i ↔ Sat X.η i n (X.color ⁻¹' F) := by
  refine ⟨?_,X.complete i n _⟩
  intro h x y xy
  obtain ⟨k,s⟩ := (X.level_iff _ _).mp h
  obtain ⟨z,r⟩ := tr k x
  obtain ⟨u,a,p⟩ := r ⟨x,((series X.basis i).law n).both.refl _,rfl⟩
  obtain ⟨v,b,q⟩ := r ⟨y,xy,rfl⟩
  have t := (s z _ a).symm.trans (s z _ b)
  change X.color u ∈ F ↔ X.color v ∈ F at t
  rwa [p,q] at t

end Input
end Direct.Words
