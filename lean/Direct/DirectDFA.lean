import DirectCofinal
open Set LanguageBase.Generation LanguageBase.Generation.Ordinary
open LanguageBase.Generation.Effective
namespace DirectTests
open Precision Quotients
attribute [local instance] asSem
set_option autoImplicit false
variable (x : Input) {K : ℕ}

def agrees (k : ℕ) (u v : Word x.1) :=
  v ∈ atom (B (Fin x.1) x.2.1 (k-1)) u

def Transfer (K : ℕ) :=
  ∀ k, 1 ≤ k → ∀ u, ∃ v, ∀ w, agrees x K u w →
    ∃ z, agrees x k v z ∧ β x 0 z = β x 0 w

theorem agrees_iff (k : ℕ) (u v : Word x.1) : agrees x k u v ↔
    Rel (tower x k) x.2.1 (β x k u) (β x k v) ∧
    Rel (tower x k) x.2.1 (β x k v) (β x k u) := by
  rw [agrees,sameB,rel (tower x k) le_rfl u v,rel (tower x k) le_rfl v u]

def Clean (K : ℕ) (F : List ℕ) :=
  ∀ u v : (tower x K).M,
    Rel (tower x K) x.2.1 u v → Rel (tower x K) x.2.1 v u →
      (x.2.2.eval (reprWord (tower x K) u) ∈ F ↔ x.2.2.eval (reprWord (tower x K) v) ∈ F)

theorem clean_iff (F : List ℕ) :
    Clean x K F ↔ ∀ u v, agrees x K u v → (x.2.2.eval u ∈ F ↔ x.2.2.eval v ∈ F) := by
  constructor
  · intro f u v g
    obtain ⟨r,s⟩ := (agrees_iff x K u v).mp g
    have p := f _ _ r s
    rw [(tower x K).states _ u (repr_eq _ _),(tower x K).states _ v (repr_eq _ _)] at p
    exact p
  · intro f u v r s
    apply f
    rw [agrees_iff]
    unfold β
    rw [repr_eq,repr_eq]
    exact ⟨r,s⟩

theorem classCriterion (t : Transfer x K) (F : List ℕ) :
    accepts x.1 (x.2.2,F) ∈ basis (Fin x.1) x.2.1 ↔ Clean x K F := by
  rw [clean_iff,byAtoms]
  constructor
  · rintro ⟨n,f⟩ u v g
    obtain ⟨y,r⟩ := t (n+1) (by omega) u
    obtain ⟨w,p,e⟩ := r u (fun _ _ => Iff.rfl)
    obtain ⟨z,q,d⟩ := r v g
    change w ∈ atom (B _ _ n) y at p
    change z ∈ atom (B _ _ n) y at q
    rw [← (tower x 0).states w u e,← (tower x 0).states z v d]
    exact (f y w p).symm.trans (f y z q)
  · exact fun f => ⟨K-1,f⟩

end DirectTests
