import V7Rect

/-! # Exact identification of the integer and positive levels -/
namespace Direct.Words
open LanguageBase.Generation LanguageBase.Generation.Ordinary
open TCS178 Set DirectTests.Precision
set_option autoImplicit false
variable {A M : Type} {L : Lang A}

/-- Use one representative for each of the finitely many sets. -/
theorem finite_cover {P : Lang A → Prop} (empty : P ∅)
    (union : ∀ ⦃U V⦄, P U → P V → P (U ∪ V))
    (f : FreeMonoid A → Lang A) (fin : (range f).Finite) (good : ∀ u, P (f u))
    (self : ∀ u, u ∈ f u) (inc : ∀ u ∈ L, f u ⊆ L) : P L := by
  have eq : L = ⋃₀ (f '' L) := by
    ext x
    exact ⟨fun h => ⟨f x,⟨x,h,rfl⟩,self _⟩,by rintro ⟨_,⟨u,h,rfl⟩,m⟩; exact inc u h m⟩
  have aux {S : Set (Lang A)} (finite : S.Finite) (all : ∀ U ∈ S, P U) : P (⋃₀ S) := by
    induction S,finite using Set.Finite.induction_on with
    | empty => simpa
    | @insert a s _ _ ih =>
      rw [sUnion_insert]
      exact union (all _ (mem_insert _ _)) (ih (fun _ m => all _ (mem_insert_of_mem _ m)))
  rw [eq]
  apply aux (fin.subset (image_subset_range _ _))
  rintro _ ⟨u,_,rfl⟩
  exact good _

namespace Input
variable [Finite A] [Finite M] (X : Input A M) {i : Nat}

theorem block_level (c : X.Complete i) (n) (x : FreeMonoid A) :
    block X.η (i+1) n x ∈ level X.η (i+1) := by
  let U := up X.η (i+1) n
  let S := {V : Lang A | ∃ t, x ∉ U t ∧ V = (U t)ᶜ}
  have fin : S.Finite := by
    apply ((X.finiteUp (i+1) n).image (fun V => Vᶜ)).subset
    rintro _ ⟨t,_,rfl⟩
    exact ⟨U t,⟨t,rfl⟩,rfl⟩
  have law := (series X.basis (i+1)).law n
  have eq : block X.η (i+1) n x = {y | y ∈ U x ∧ ∀ L ∈ S, y ∈ L} := by
    ext y
    constructor
    · rintro ⟨a,b⟩
      refine ⟨a,?_⟩
      rintro _ ⟨t,h,rfl⟩ g
      exact h (law.trans g b)
    · rintro ⟨a,b⟩
      refine ⟨a,?_⟩
      by_contra g
      exact b _ ⟨y,g,rfl⟩ (law.refl _)
  rw [eq]
  apply meets (P := BoolExpr (pol (level X.η i)))
    (.atom (X.principal c n x)) (fun _ _ => BoolExpr.inter) fin
  rintro _ ⟨t,_,rfl⟩
  exact .neg (.atom (X.principal c n t))

theorem complete (i) : X.Complete i := by
  induction i with
  | zero => exact fun _ _ g u v e => g u v ⟨e,Eq.symm e⟩
  | succ i ih =>
    intro n L h
    apply finite_cover (P := BoolExpr (pol (level X.η i))) .none (fun _ _ => BoolExpr.union)
      _ (X.finiteBlocks (i+1) n) (X.block_level ih n)
    · intro u
      exact ((series X.basis (i+1)).law n).both.refl _
    · exact fun u hu v e => (h u v e).mp hu

theorem level_iff (i) (L : Lang A) :
    L ∈ level X.η i ↔ ∃ n, Sat X.η i n L :=
  ⟨sound X.basis i L,fun ⟨n,g⟩ => X.complete i n L g⟩

theorem polynomial_iff (i) (L : Lang A) :
    Polynomial (level X.η i) L ↔ ∃ n, Up X.η (i+1) n L := by
  refine ⟨pol_up X.basis (sound X.basis i),?_⟩
  rintro ⟨n,g⟩
  exact finite_cover (P := Polynomial (level X.η i)) .none (fun _ _ => Polynomial.union)
    _ (X.finiteUp (i+1) n) (X.principal (X.complete i) n)
    (fun _ => ((series X.basis (i+1)).law n).refl _) (fun u h v p => g _ v p h)

#print axioms level_iff
#print axioms polynomial_iff
end Input
end Direct.Words
