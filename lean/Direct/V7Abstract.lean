import V7Positive

/-! # The finite data required for covering

The tests use only a finite basis of neighbourhoods. In particular
the abstract criterion does not use products or comparisons of words. -/
namespace Direct.Words
open LanguageBase.Generation LanguageBase.Generation.Ordinary Set
set_option autoImplicit false
variable {A M D I : Type} {F : Languages A} {V : Neighborhood A} {p : Nat}
    {α : FreeMonoid A → M}

theorem Preserves.map (h : Preserves α V p) (f : M → D) :
    Preserves (f ∘ α) V p := by
  intro k x
  obtain ⟨y,e,g⟩ := h k x
  refine ⟨y,congrArg f e,?_⟩
  rw [Set.image_comp,Set.image_comp]
  exact image_mono g

theorem Basis.member (b : Basis F V) (closed : ∅ ∈ F ∧ ∀ ⦃U V⦄, U ∈ F → V ∈ F → U ∪ V ∈ F)
    (tr : Preserves α V p) (L : Set M) :
    α ⁻¹' L ∈ F ↔ ∀ x, α x ∈ L → α '' V p x ⊆ L := by
  constructor
  · intro l x hx
    obtain ⟨k,g⟩ := b.dense _ l
    obtain ⟨y,e,f⟩ := tr k x
    exact f.trans (image_subset_iff.mpr (g y (show α y ∈ L by rwa [e])))
  · intro a
    exact finite_cover (P := fun U => U ∈ F) closed.1 closed.2 (V p)
      (b.finite p) (b.inside p) (b.self p) (fun u l => image_subset_iff.mp (a u l))

/-- A question about covers by languages in F. Every finite cover of
the fibre of c must have a member containing every colour in S. -/
def Forced (F : Languages A) (α : FreeMonoid A → M) (c : M) (S : Set M) :=
  ∀ C : Languages A, C.Finite → C ⊆ F → (∀ x, α x = c → ∃ U ∈ C, x ∈ U) →
    ∃ U ∈ C, S ⊆ α '' U

theorem Basis.forced (b : Basis F V) (tr : Preserves α V p) (c : M) (S : Set M) :
    Forced F α c S ↔ ∃ x, α x = c ∧ S ⊆ α '' V p x := by
  constructor
  · intro e
    let C := V p '' (α ⁻¹' {c})
    have f : C.Finite := (b.finite p).subset (image_subset_range _ _)
    have ok : C ⊆ F := by rintro _ ⟨x,_,rfl⟩; exact b.inside _ _
    obtain ⟨_,⟨x,m,rfl⟩,g⟩ := e C f ok (fun y l => ⟨_,⟨y,l,rfl⟩,b.self _ _⟩)
    exact ⟨x,m,g⟩
  · rintro ⟨x,rfl,h⟩ C f ok cover
    obtain ⟨k,g⟩ := b.common f ok
    obtain ⟨y,e,l⟩ := tr k x
    obtain ⟨U,u,m⟩ := cover y e
    exact ⟨U,u,h.trans (l.trans (image_mono (g _ u _ m)))⟩

/-- It suffices to test the canonical covers at all precisions.
The root colour is held fixed, even for one-sided neighbourhoods. -/
theorem Basis.exact (b : Basis F V) (α : FreeMonoid A → M) :
    Preserves α V p ↔ ∀ c S, Forced F α c S ↔ ∃ x, α x = c ∧ S ⊆ α '' V p x := by
  refine ⟨fun h => b.forced h,?_⟩
  intro all k x
  let C := V k '' (α ⁻¹' {α x})
  have f : C.Finite := (b.finite k).subset (image_subset_range _ _)
  have ok : C ⊆ F := by rintro _ ⟨y,_,rfl⟩; exact b.inside _ _
  have force := (all (α x) (α '' V p x)).mpr ⟨x,rfl,Subset.rfl⟩
  obtain ⟨_,⟨y,m,rfl⟩,g⟩ := force C f ok (fun y l => ⟨_,⟨y,l,rfl⟩,b.self _ _⟩)
  exact ⟨y,m,g⟩

#print axioms Basis.exact
end Direct.Words
