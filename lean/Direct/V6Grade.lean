import DirectConcrete
import DirectFamilies
import V6Rows

/-! Interpretation of all grades in one fixed system of quotients. -/
open LanguageBase.Generation LanguageBase.Generation.Ordinary
open LanguageBase.Generation.Effective
namespace DirectTests.Finite
open Precision Quotients Direct Direct.Limits LanguageBase
set_option autoImplicit false
set_option maxHeartbeats 1600000
attribute [local instance] asSem

/-- Change just the question asked about the DFA. -/
def atGrade (x : Input) (i : ℕ) : Input := (x.1,i,x.2.2)

variable (x : Input) {i K : ℕ}

theorem readsGrade (z : ¬ Small x) (hi : i ≤ x.2.1) (k : ℕ) (u v : Word x.1) :
    let Q := (plan x z).R.S.seq k
    agrees (atGrade x i) k u v ↔ Q.ord.le i (Q.eval u) (Q.eval v) ∧
      Q.ord.le i (Q.eval v) (Q.eval u) := by
  change v ∈ atom (B (Fin x.1) i (k-1)) u ↔
    Rel (quotient x k) i (β x k u) (β x k v) ∧ Rel (quotient x k) i (β x k v) (β x k u)
  rw [sameB,rel (quotient x k) hi u v,rel (quotient x k) hi v u]

theorem gradeMoves (z : ¬ Small x) (hi : i ≤ x.2.1)
    (t : (plan x z).R.S.Transfers i K) :
    Moves (atGrade x i) K (β x 0) := by
  let R := (plan x z).R
  intro k hk u
  obtain ⟨v,p⟩ := t k hk ((R.S.seq K).eval u)
  refine ⟨(R.S.seq k).rep v,?_⟩
  intro w g
  obtain ⟨a,b⟩ := (readsGrade x z hi K u w).mp g
  obtain ⟨y,vy,yv,m⟩ := p (R.S.image w) ⟨_,a,b,R.S.images _ _⟩
  refine ⟨(R.S.seq k).rep y,?_,?_⟩
  · apply (readsGrade x z hi _ _ _).mpr
    change (R.S.seq k).ord.le i ((R.S.seq k).eval ((R.S.seq k).rep v))
      ((R.S.seq k).eval ((R.S.seq k).rep y)) ∧
        (R.S.seq k).ord.le i ((R.S.seq k).eval ((R.S.seq k).rep y))
          ((R.S.seq k).eval ((R.S.seq k).rep v))
    rw [(R.S.seq k).onto,(R.S.seq k).onto]
    exact ⟨vy,yv⟩
  · change R.S.image _ = R.S.image w
    rw [← R.S.images k,(R.S.seq k).onto]
    exact m

theorem stateCriterion (t : Moves x K (fun w => x.2.2.eval w)) (F : List ℕ) :
    accepts x.1 (x.2.2,F) ∈ basis (Fin x.1) x.2.1 ↔
      ∀ u v, agrees x K u v → (x.2.2.eval u ∈ F ↔ x.2.2.eval v ∈ F) := by
  rw [byAtoms]
  constructor
  · rintro ⟨n,f⟩ u v g
    obtain ⟨y,r⟩ := t (n+1) (by omega) u
    obtain ⟨w,p,e⟩ := r u (fun _ _ => Iff.rfl)
    obtain ⟨z,q,d⟩ := r v g
    change w ∈ atom (B _ _ n) y at p
    change z ∈ atom (B _ _ n) y at q
    change x.2.2.eval w = x.2.2.eval u at e
    change x.2.2.eval z = x.2.2.eval v at d
    rw [← e,← d]
    exact (f y w p).symm.trans (f y z q)
  · exact fun f => ⟨K-1,f⟩

#print axioms gradeMoves
#print axioms stateCriterion
end DirectTests.Finite
