import DirectDFA
import DirectCandidate
open Set LanguageBase.Generation LanguageBase.Generation.Ordinary
open LanguageBase.Generation.Effective
namespace DirectTests
open Precision Quotients
attribute [local instance] asSem
set_option autoImplicit false
variable (x : Input)

/-- The verifier may use any simultaneous recognizing monoids.
In particular, its output precision is not tied to unspecified choices
of automata in the existence proof for the quotient tower. -/
structure Presentation where
  M : Type
  sem : TCS178.Sem M
  S : @Direct.Limits.System M (Word x.1) sem
  nested : S.Nested x.2.1
  depth : ∀ k, 1 ≤ k → x.2.1 ≤ (S.seq k).ord.depth
  observes : ∀ u v, S.image u = S.image v → x.2.2.eval u = x.2.2.eval v
  reads : ∀ k, 1 ≤ k → ∀ u v, agrees x k u v ↔
    (S.seq k).ord.le x.2.1 ((S.seq k).eval u) ((S.seq k).eval v) ∧
    (S.seq k).ord.le x.2.1 ((S.seq k).eval v) ((S.seq k).eval u)

instance (R : Presentation x) : TCS178.Sem R.M := R.sem

theorem Presentation.correct {x : Input} (R : Presentation x) {K : ℕ}
    (p : 1 ≤ K) (t : R.S.Transfers x.2.1 K) (F : List ℕ) :
    accepts x.1 (x.2.2,F) ∈ basis (Fin x.1) x.2.1 ↔ Clean x K F := by
  let P : R.M → Prop := fun a => ∃ w, R.S.image w = a ∧ x.2.2.eval w ∈ F
  have test (w) : P (R.S.image w) ↔ x.2.2.eval w ∈ F := by
    constructor
    · rintro ⟨v,e,h⟩
      exact (R.observes _ _ e) ▸ h
    · exact fun h => ⟨w,rfl,h⟩
  have decided (k) (hk : 1 ≤ k) :
      R.S.Decided x.2.1 k P ↔
      ∀ u v, agrees x k u v → (x.2.2.eval u ∈ F ↔ x.2.2.eval v ∈ F) := by
    constructor
    · intro h u v g
      obtain ⟨a,b⟩ := (R.reads k hk u v).mp g
      exact (test u).symm.trans ((h u v a b).trans (test v))
    · intro h u v a b
      exact (test u).trans ((h u v ((R.reads k hk u v).mpr ⟨a,b⟩)).trans (test v).symm)
  rw [clean_iff,← decided K p,← R.S.pure_iff,← R.S.criterion p t,byAtoms]
  constructor
  · rintro ⟨n,h⟩
    exact ⟨n+1,Nat.succ_pos _,(decided _ (Nat.succ_pos _)).mpr h⟩
  · rintro ⟨k,hk,h⟩
    exact ⟨k-1,(decided k hk).mp h⟩

end DirectTests
