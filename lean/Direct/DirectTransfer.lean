import DirectMain
import V6Quotient
namespace Direct.Limits.System
open TCS178
set_option autoImplicit false
variable {M W : Type} [Sem M] (S : System M W) {B : Limits}

/-- The v6 proof of finite quotient transfer from the grade-one tree.
    Use the original output precision K so that the search is unchanged. -/
theorem sound (b : B.Exact M) (pos : 1 ≤ B.h)
    (depth : ∀ k, 1 ≤ k → B.h ≤ (S.seq k).ord.depth)
    (ref : S.Nested B.h) {p} (c : (S.levels b).assemble.Certificate p) :
    let K := (S.levels b).assemble.bounds p 1
    1 ≤ K ∧ S.Transfers B.h K := by
  let D := S.levels b
  have hh : B.h ∈ low B.h := low_mem.mpr ⟨pos,Nat.le_refl _⟩
  have hp := (c.1 B.h hh).1
  have big := D.big (p B.h) hp
  have pq : p B.h ≤ D.assemble.bounds p 1 :=
    Nat.le_trans (Nat.le_of_lt big.1) (Nat.le_trans big.2
      (Tower.antitone c 1 B.h (by omega) pos (Nat.le_refl _)))
  refine ⟨Nat.le_trans hp pq,?_⟩
  intro k hk x
  obtain ⟨y,a⟩ := S.commonAbove b pos depth ref c pq k hk x
  exact ⟨y,(a.2.2 _ hh).2⟩

#print axioms sound
end Direct.Limits.System
