import V7Chosen
import V7ModelTransfer
import V7Tuples

/-! # A single effective finite model

The output consists of the depth parameter and one representative word
per point. Colours are given by the transition actions. The primitive
recursive test reads every edge of the structure. -/
open LanguageBase.Generation LanguageBase.Generation.Ordinary
open LanguageBase.Generation.Effective Set
namespace DirectTests.Finite
open Direct Primrec
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {x : Input} {p : ℕ}

theorem Correct.exact (g : Correct x p) : (problem x).ExactModel x.2.1 p := by
  by_cases z : Small x
  · apply (problem x).trivial_model
    rcases z with l|l
    · exact .inl (by rintro ⟨a⟩; have := a.isLt; omega)
    exact .inr l
  exact (problem x).from_common ⟨0,letterPresent x z⟩ x.2.1 p (pos x z) g.positive
    (g.common z _ le_rfl)

abbrev Code := ℕ × List C

structure ValidModel (x : Input) (c : Code) : Prop where
  good : Correct x c.1
  points : reps x c.1 c.2
  exact : (problem x).ExactModel x.2.1 c.1
  tests : ∀ i, ∀ u v : Word x.1, test x i c.1 (code u) (code v) ↔
    (problem x).le c.1 i (β x c.1 u) (β x c.1 v)

theorem finite_model :
    ∃ f : Input → Code, Computable f ∧ ∀ x, ValidModel x (f x) := by
  obtain ⟨p,b,g⟩ := precision
  obtain ⟨l,c,h⟩ := representatives
  refine ⟨fun x => (p x,l (x,p x)),b.pair (c.comp (Computable.id.pair b)),
    fun x => ⟨g x,h (x,p x),(g x).exact,?_⟩⟩
  exact fun i u v => (test_iff _ _).trans ((problem x).le_ev _ _ _ _).symm

abbrev Request := Input × ℕ × Bool
def Answer (x : Input) (i : ℕ) (sym : Bool) (T : List Row) :=
  ∃ k, Rows x i sym k T ∧ Words.Preserves (stateOf x) (hood x i sym) (k+2)

theorem tables :
    ∃ f : Request → List Row, Computable f ∧ ∀ x i sym, i ≤ x.2.1 → Answer x i sym (f (x,i,sym)) := by
  obtain ⟨m,c,h⟩ := finite_model
  have g : Primrec (fun z : Request × Code =>
      z.2.2.map (imageRow z.1.1 z.1.2.1 z.1.2.2 z.2.1 z.2.2)) :=
    rows_pr (fst.comp fst) (fst.comp (snd.comp fst)) (snd.comp (snd.comp fst))
      (fst.comp snd) (snd.comp snd)
  refine ⟨_,g.to_comp.comp (Computable.id.pair (c.comp Computable.fst)),?_⟩
  intro x i b le
  exact ⟨(m x).1,rows_ok (h x).points i b,state_transfer (h x).good.languages le b⟩

theorem Answer.member {T i b} (r : Answer x i b T) (F : List ℕ) :
    accepts x.1 (x.2.2.1,F) ∈ layer x i b ↔ check T F := by
  obtain ⟨_,u,v⟩ := r
  exact u.member v F

theorem Answer.cover {T i b} (r : Answer x i b T) {I : Type} (L : Set ℕ) (H : I → Set ℕ) :
    Words.Covering (layer x i b) (stateOf x ⁻¹' L) (fun j => stateOf x ⁻¹' H j) ↔
      ∀ a ∈ T, a.1 ∈ L → ∃ j, ∀ v ∈ a.2, v ∉ H j := by
  obtain ⟨_,u,v⟩ := r
  exact u.cover v L H

theorem Answer.forced {T i b} (r : Answer x i b T) (s : ℕ) (S : Set ℕ) :
    Words.Forced (layer x i b) (stateOf x) s S ↔
      ∃ a ∈ T, a.1 = s ∧ ∀ v ∈ S, v ∈ a.2 := by
  obtain ⟨_,u,v⟩ := r
  exact u.forced v s S

theorem Answer.tuple {T i} (r : Answer x i true T) {I M : Type} (f : ℕ → M) (t : I → M) :
    Words.Together (layer x i true) (f ∘ stateOf x) t ↔
      ∃ a ∈ T, ∀ j, ∃ v ∈ a.2, f v = t j := by
  obtain ⟨_,u,v⟩ := r
  exact u.tuple v f t

#print axioms finite_model
#print axioms tables
end DirectTests.Finite
