import V7Answer
import V7Ordinary

/-! # Pointlike tuples of arbitrary finite images -/
open LanguageBase.Generation LanguageBase.Generation.Ordinary
open LanguageBase.Generation.Effective Set
namespace Direct.Words
set_option autoImplicit false
variable {A M I : Type}

def Together (F : Languages A) (f : FreeMonoid A → M) (m : I → M) :=
  ∀ C : Languages A, C.Finite → C ⊆ F → ∃ w : I → FreeMonoid A,
    (∀ i, f (w i) = m i) ∧ ∀ i j, ∀ U ∈ C, w i ∈ U ↔ w j ∈ U

/-- Symmetry is needed for simultaneous agreement on arbitrary tests.
The corresponding statement about covers only needs up-sets. -/
theorem together_iff {D : Type} [Finite A] [Finite D] (X : Input A D)
    {i k : ℕ} {f : FreeMonoid A → M} (h : Preserves f (block X.η i) k) (t : I → M) :
    Together (level X.η i) f t ↔ ∃ w, ∀ j, t j ∈ f '' block X.η i k w := by
  let b := X.integer i
  constructor
  · intro test
    obtain ⟨v,hv,g⟩ := test (range (block X.η i k)) (b.finite k)
      (by rintro _ ⟨w,rfl⟩; exact b.inside _ _)
    by_cases o : Nonempty I
    · let j := o.some
      refine ⟨v j,fun l => ⟨v l,?_,hv l⟩⟩
      exact (g j l _ ⟨v j,rfl⟩).mp (b.self _ _)
    exact ⟨1,fun j => False.elim (o ⟨j⟩)⟩
  · rintro ⟨w,mem⟩ C fin ok
    obtain ⟨n,d⟩ := X.commonDepth C fin ok
    obtain ⟨v,_,incl⟩ := h n w
    have inall (j) : t j ∈ f '' block X.η i n v := incl (mem j)
    choose u l e using inall
    exact ⟨u,e,fun a b L s => (d L s v (u a) (l a)).symm.trans (d L s _ _ (l b))⟩

end Direct.Words

namespace DirectTests.Finite
open Direct
set_option autoImplicit false
variable {x : Input} {i k : ℕ} {T : List Row}

theorem Rows.tuple (rows : Rows x i true k T)
    (tr : Words.Preserves (stateOf x) (hood x i true) (k+2))
    {I M : Type} (f : ℕ → M) (t : I → M) :
    Words.Together (layer x i true) (f ∘ stateOf x) t ↔
      ∃ r ∈ T, ∀ j, ∃ v ∈ r.2, f v = t j := by
  have g : Words.Preserves (f ∘ stateOf x) (Words.block (problem x).η i) (k+2) := tr.map f
  change Words.Together (Words.level (problem x).η i) _ _ ↔ _
  rw [Words.together_iff (problem x) g]
  constructor
  · rintro ⟨u,e⟩
    obtain ⟨r,m,_,s⟩ := rows.full u
    refine ⟨r,m,fun j => ?_⟩
    obtain ⟨w,q,l⟩ := e j
    exact ⟨_,(s _).mpr ⟨w,q,rfl⟩,l⟩
  · rintro ⟨r,m,q⟩
    obtain ⟨u,_,s⟩ := rows.sound r m
    refine ⟨u,fun j => ?_⟩
    obtain ⟨v,mv,e⟩ := q j
    obtain ⟨w,g,rfl⟩ := (s v).mp mv
    exact ⟨w,g,e⟩

theorem Rows.ordinary_tuple {p : Job} (rows : Rows (ordinary p) p.2.1 true k T)
    (tr : Words.Preserves (stateOf (ordinary p)) (hood (ordinary p) p.2.1 true) (k+2))
    {I M : Type} (f : ℕ → M) (t : I → M) :
    Words.Together (basis (Fin p.1) p.2.1) (fun w : Word p.1 => f (p.2.2.1.eval w)) t ↔
      ∃ r ∈ T, ∀ j, ∃ v ∈ r.2, f v = t j := by
  have q := rows.tuple tr f t
  change Words.Together (Words.level (problem (ordinary p)).η p.2.1) _ _ ↔ _ at q
  rw [ordinary_level p] at q
  exact q

#print axioms Rows.tuple
#print axioms Rows.ordinary_tuple
end DirectTests.Finite
