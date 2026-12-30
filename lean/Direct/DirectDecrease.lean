import DirectCost
namespace Direct.Cost
open Shape Tower
set_option autoImplicit false
variable {M : Type} (h c : Nat)
theorem factorWeights [TCS178.Sem M] {s t u : Concrete M} (e : Tree nodeMul s t u) (i) :
    weight h c s i ≤ weight h c u i ∧ weight h c t i ≤ weight h c u i := by
  cases e with
  | @node x y z xs ys zs d l =>
    have aux {a b v : List (Concrete M)} (g : Zip (Tree nodeMul) a b v)
        (sub : ∀ u ∈ v, ∀ s t, Tree nodeMul s t u → ∀ j,
          weight h c s j ≤ weight h c u j ∧ weight h c t j ≤ weight h c u j) (j) :
        peak h c a j ≤ peak h c v j ∧ peak h c b j ≤ peak h c v j := by
      induction g with
      | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
      | cons p _ ih =>
        have r := sub _ List.mem_cons_self _ _ p j
        have tail := ih (fun _ m => sub _ (List.mem_cons_of_mem _ m))
        have grade := sameGrade p
        simp only [peak,largest,List.map_cons,List.foldr_cons,grade.1,grade.2] at *
        have mx {a b c d : Nat} (p : a ≤ b) (q : c ≤ d) : max a c ≤ max b d := by omega
        split
        · exact ⟨mx r.1 tail.1,mx r.2 tail.2⟩
        · exact ⟨mx (Nat.le_refl _) tail.1,mx (Nat.le_refl _) tail.2⟩
    have r := aux l.zip (fun _ m _ _ e j => factorWeights e j)
    rw [node,node,node]
    unfold total
    rw [d.2.2.1,d.2.2.2.1]
    exact ⟨mono h c (fun _ _ _ => Nat.le_refl _) (fun j _ _ => (r j).1),
      mono h c (fun _ _ _ => Nat.le_refl _) (fun j _ _ => (r j).2)⟩
termination_by sizeOf u
decreasing_by
  have lt := List.sizeOf_lt_of_mem m
  simp_wf; subst_vars; try simp only [Rose.node.sizeOf_spec]
  omega

theorem reduce {j} {a m b v : Params} (hi : j ≤ h) (lt : b j < a j)
    (up : ∀ i, j < i → i ≤ h → b i ≤ a i)
    (maxima : ∀ i, j ≤ i → i ≤ h → v i ≤ m i) : W h c b v j < W h c a m j := by
  have z := mono h c (n := a) (m := m) (n' := b) (m' := v) (i := j+1)
    up (fun _ l => maxima _ (by omega))
  rw [step hi,step (a := a) hi]
  unfold TCS178.cost
  have r := Nat.mul_le_mul_left (c+1) (Nat.pow_le_pow_right (n := 3) (by decide) z)
  have b := maxima j (by omega) hi
  omega

theorem preset {n : Params} {cs : List (Concrete M)} {i : Nat} :
    total h c (restrictN h i n) cs (i+1) = total h c n cs (i+1) := by
  unfold total
  apply Nat.le_antisymm
  · exact mono h c (fun j l r => by rw [restrictN,if_pos (mem_above.mpr ⟨l,r⟩)]; exact Nat.le_refl _)
      (fun _ _ _ => Nat.le_refl _)
  · exact mono h c (fun j l r => by rw [restrictN,if_pos (mem_above.mpr ⟨l,r⟩)]; exact Nat.le_refl _)
      (fun _ _ _ => Nat.le_refl _)

theorem middle {j : Nat} {a m n v : Params}
    (hi : j ≤ h) (bd : n j ≤ c)
    (low : W h c (restrictN h j n) v j ≤ m j)
    {w : Params} (rest : ∀ i, j ≤ i → i ≤ h → w i ≤ v i) :
    W h c n w j < W h c a m j := by
  have top := mono h c (i := j+1) (n' := n) (n := restrictN h j n) (m' := w) (m := v)
    (fun i l r => by rw [restrictN,if_pos (mem_above.mpr ⟨l,r⟩)]; exact Nat.le_refl _)
    (fun i l => rest i (by omega))
  have r := Nat.mul_le_mul_left (c+1) (Nat.pow_le_pow_right (n := 3) (by decide) top)
  rw [step hi] at low
  rw [step hi,step (a := a) hi]
  have u := TCS178.middleDrop (N := c) (a := a j) (w := W h c a m (j+1)) low bd
  have p := rest j (by omega) hi
  unfold TCS178.cost at *
  omega

/-- The guard contributes one more exponential term at j-1.
No bound on the derivation height of the inserted state occurs. -/
theorem guard {j : Nat} {a m n v b z : Params} (hi : j ≤ h)
    (inserted : W h c n v (j+1) < W h c a m (j+1))
    (old : W h c b z (j+1) < W h c a m (j+1))
    (small : n j ≤ c) (zero : b j = 0) (peaks : z j ≤ m j)
    (only : v j ≤ W h c b z j) : W h c n v j < W h c a m j := by
  rw [step hi,zero] at only
  rw [step hi,step (a := a) hi]
  exact Nat.lt_of_le_of_lt (Nat.add_le_add_left only _)
    (TCS178.guardDrop inserted old small peaks)
#print axioms guard
end Direct.Cost
