import V7ProductInstance
namespace Direct.Limits.Task
open TCS178 TCS178.OrdSem
set_option autoImplicit false
variable {M W A : Type} [Sem M] [Sem W] {B : Limits} {S : System M W}
    {b : B.Exact M} (L : Task S b A)

theorem combine (n : Params) {v : Nat} (nv : B.mass n ≤ v) (q) (kq : L.k ≤ q) :
    let d := S.coverBound B L.j L.r L.k v q
    q ≤ d ∧ ∀ x, Generated (L.Good n q) x → L.Good n d x := by
  exact L.combineProducts n nv q kq

/-- All generators covered at q imply coverage of all joint
elements at the uniform precision d, for every m ≥ d. -/
theorem uniformCoverage (n : Params) (ok : L.OldParams n) {v : Nat} (nv : B.mass n ≤ v)
    (q) (kq : L.k ≤ q) (gens : L.CoveredGenerators n q) :
    let d := S.coverBound B L.j L.r L.k v q
    q ≤ d ∧ L.Extend n d := by
  obtain ⟨e,all⟩ := L.combine n nv q kq
  have kd := Nat.le_trans kq e
  refine ⟨e,?_⟩
  intro m dm w f jf
  obtain ⟨u,s,g⟩ := L.generated jf ok gens (Nat.le_trans e dm)
  exact L.restore kd dm s (L.fromGood (fun i _ t v => (true_label _ jf i t v).1) (all _ g))

theorem step (n : Params) (ok : L.OldParams n) {v : Nat} (nv : B.mass n ≤ v)
    (q) (kq : L.start ≤ q) (prior : L.Prior n q) :
    let d := S.coverBound B L.j L.r L.k v q
    L.start ≤ d ∧ L.Extend n d := by
  obtain ⟨qd,ext⟩ := L.uniformCoverage n ok nv q (Nat.le_trans L.start_ge kq) (L.coverGenerators kq prior)
  exact ⟨Nat.le_trans kq qd,ext⟩

theorem preSum (l : List Nat) (n : Params) (i) (m : i ∈ l) :
    (l.map n).sum < (l.map (inc n i)).sum := by
  have mono (l : List Nat) : (l.map n).sum ≤ (l.map (inc n i)).sum := by
    induction l with
    | nil => exact Nat.le_refl _
    | cons a l ih =>
      simp only [List.map_cons,List.sum_cons]
      apply Nat.add_le_add _ ih
      by_cases e : a = i
      · subst a; simp [inc,put]
      · simp [inc,put,e]
  induction l with
  | nil => contradiction
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons]
    by_cases e : a = i
    · subst a
      have h := mono l
      rw [show inc n i i = n i+1 by simp [inc,put]]
      omega
    · have q := ih ((List.mem_cons.mp m).resolve_left (Ne.symm e))
      rw [show inc n i a = n a by simp [inc,put,e]]
      omega

/-- All predecessors of any vector with mass at most v+1
have mass at most v. Hence one recursive call supplies the common threshold. -/
theorem extend (v : Nat) (n : Params) (ok : L.OldParams n) (nv : B.mass n ≤ v) :
    let d := S.single B L.j L.r L.k v
    L.start ≤ d ∧ L.Extend n d := by
  induction v generalizing n with
  | zero =>
    rw [System.single]
    apply L.step n ok nv L.start (Nat.le_refl _)
    intro i a e
    subst n
    have u := preSum _ a i (L.before ok).2.1
    unfold mass at nv
    omega
  | succ v ih =>
    rw [System.single]
    let t := S.single B L.j L.r L.k v
    have zero : B.mass (fun _ => 0) ≤ v := by simp [mass]
    have kt : L.start ≤ t := (ih _ ⟨rfl,fun _ _ => rfl⟩ zero).1
    apply L.step n ok nv (L.price t) (Nat.le_trans kt (L.price_ge t))
    intro i a e
    subst n
    have u := preSum _ a i (L.before ok).2.1
    have av : B.mass a ≤ v := by unfold mass at nv ⊢; omega
    exact ⟨t,Nat.le_trans L.start_ge kt,Nat.le_refl _,(ih _ (L.before ok).2.2 av).2⟩
#print axioms extend
end Direct.Limits.Task
