import DirectDFA
open Set LanguageBase.Generation LanguageBase.Generation.Ordinary
open LanguageBase.Generation.Effective
namespace DirectTests
open Precision Quotients
set_option autoImplicit false
variable (x : Input) {K : ℕ} {I T : Type}

theorem common (F : Languages (Fin x.1)) (fin : F.Finite) (sub : F ⊆ basis (Fin x.1) x.2.1) :
    ∃ n, F ⊆ B (Fin x.1) x.2.1 n := by
  induction F,fin using Set.Finite.induction_on with
  | empty => exact ⟨0,empty_subset _⟩
  | @insert L F _ hf ih =>
    obtain ⟨a,e⟩ := reaches (sub (mem_insert L F))
    obtain ⟨b,g⟩ := ih ((subset_insert L F).trans sub)
    refine ⟨max a b,?_⟩
    intro U h
    rcases mem_insert_iff.mp h with rfl|m
    · exact refining x.2.1 (le_max_left a b) e
    exact refining x.2.1 (le_max_right a b) (g m)

/-- All images of one class move together. The same statement is used
for the concrete quotient, for an automaton state, and for an output map. -/
def Moves {S : Type} (K : ℕ) (α : Word x.1 → S) :=
  ∀ k, 1 ≤ k → ∀ u, ∃ v, ∀ w, agrees x K u w →
    ∃ z, agrees x k v z ∧ α z = α w

variable {S : Type} {α : Word x.1 → S}

theorem Moves.map (t : Moves x K α) (f : S → T) : Moves x K (fun w => f (α w)) := by
  intro k hk u
  obtain ⟨v,r⟩ := t k hk u
  refine ⟨v,?_⟩
  intro w e
  obtain ⟨z,h,a⟩ := r w e
  exact ⟨z,h,congrArg f a⟩

theorem pointlikeIff (t : Moves x K α) (f : S → T) (s : I → T) :
    pointlike x.2.1 (fun w => f (α w)) s ↔
    ∃ u, ∀ i, ∃ w, agrees x K u w ∧ f (α w) = s i := by
  constructor
  · intro p
    obtain ⟨w,g,e⟩ := p _ (Precision.finite _ (K-1)) (sound x.2.1 _)
    cases isEmpty_or_nonempty I with
    | inl emp => exact ⟨1,fun i => isEmptyElim i⟩
    | inr ne =>
      obtain ⟨i⟩ := ne
      exact ⟨w i,fun j => ⟨w j,e j i,g j⟩⟩
  · rintro ⟨u,g⟩ F fin sub
    obtain ⟨n,b⟩ := common x F fin sub
    obtain ⟨v,j⟩ := t (n+1) (by omega) u
    have step (i) : ∃ z, agrees x (n+1) v z ∧ f (α z) = s i := by
      obtain ⟨w,a,e⟩ := g i
      obtain ⟨z,q,d⟩ := j w a
      exact ⟨z,q,(congrArg f d).trans e⟩
    choose w q e using step
    exact ⟨w,e,fun i j L m => (q i L (b m)).trans (q j L (b m)).symm⟩

def Separating (L : Set (Word x.1)) (D : I → Set (Word x.1)) :=
  ∃ F : Languages (Fin x.1), F.Finite ∧ F ⊆ basis (Fin x.1) x.2.1 ∧ L ⊆ ⋃₀ F ∧
    ∀ U ∈ F, ∃ i, Disjoint U (D i)

theorem coverIff (t : Moves x K α) (P : Set S) (Q : I → Set S) :
    Separating x (α ⁻¹' P) (fun i => α ⁻¹' Q i) ↔
    ¬∃ u, (∃ w, agrees x K u w ∧ α w ∈ P) ∧
          ∀ i, ∃ w, agrees x K u w ∧ α w ∈ Q i := by
  constructor
  · rintro ⟨F,fin,sub,cover,miss⟩ ⟨u,⟨w,e,p⟩,hit⟩
    -- Pick the first entry from P and one further entry for every Q i.
    choose a ha qa using hit
    let values : Option I → S := fun i => i.elim (α w) (fun j => α (a j))
    have pt : pointlike x.2.1 α values := by
      apply (pointlikeIff x t id values).mpr
      refine ⟨u,?_⟩
      rintro (_|i)
      · exact ⟨w,e,rfl⟩
      · exact ⟨a i,ha i,rfl⟩
    obtain ⟨v,g,same⟩ := pt F fin sub
    have first : α (v none) ∈ P := by rw [g]; exact p
    obtain ⟨L,m,h⟩ := mem_sUnion.mp (cover first)
    obtain ⟨i,dis⟩ := miss L m
    have other : α (v (some i)) ∈ Q i := by rw [g]; exact qa i
    exact Set.disjoint_left.mp dis ((same none (some i) L m).mp h) other
  · intro no
    let G := B (Fin x.1) x.2.1 (K-1)
    have fin : G.Finite := Precision.finite _ _
    refine ⟨atom G '' (α ⁻¹' P),(atom_finite fin).subset (image_subset_range _ _),?_,?_,?_⟩
    · rintro _ ⟨u,_,rfl⟩
      exact atom_basis fin (sound _ _) u
    · exact fun w p => mem_sUnion.mpr ⟨_,⟨w,p,rfl⟩,fun _ _ => Iff.rfl⟩
    · rintro _ ⟨u,p,rfl⟩
      by_contra neg
      refine no ⟨u,⟨u,fun _ _ => Iff.rfl,p⟩,?_⟩
      intro i
      by_contra none
      exact neg ⟨i,Set.disjoint_left.mpr (fun {_} a b => none ⟨_,a,b⟩)⟩
#print axioms pointlikeIff
#print axioms coverIff
end DirectTests
