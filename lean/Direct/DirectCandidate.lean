import DirectScan
namespace Direct
open Tower
set_option autoImplicit false
def readList (l : List Nat) : Params := fun i => l[i]?.getD 0

theorem Tower.finiteVector {X L : Type} (A : Tower X L)
    (p : Params) (c : A.Certificate p) :
    ∃ l : List Nat, l.length = A.h+1 ∧ A.Certificate (readList l) := by
  let l := (List.range (A.h+1)).map p
  let q := readList l
  have eq (j) (hj : j ≤ A.h) : q j = p j := by
    simp [q,readList,l,show j < A.h+1 by omega]
  have same (j) (hj : j ≤ A.h) : A.bounds q j = A.bounds p j := by
    rw [bounds,bounds,eq _ hj]
  refine ⟨l,by simp [l],?_,?_⟩
  · intro j m
    have hi := (low_mem.mp m).2
    change 1 ≤ q j ∧ (j < A.h → A.bounds q (j+1) ≤ q j)
    rw [eq _ hi]
    exact ⟨(c.1 j m).1,fun g => by rw [same _ g]; exact (c.1 j m).2 g⟩
  intro j m n u f old
  obtain ⟨lo,hi⟩ := low_mem.mp m
  have g : A.Old j (A.bounds p) (p j) n u f := by
    refine ⟨?_,?_⟩
    · intro i
      have b := old.1 i
      by_cases a : i ∈ above A.h j
      · rw [if_pos a]
        exact (same _ (mem_above.mp a).2) ▸ ((if_pos a).mp b)
      rw [if_neg a]
      exact (if_neg a).mp b
    · rw [← eq j hi]; exact old.2
  obtain ⟨x,y,r,e,k,t⟩ := c.2 j m n u f g
  have v : fill j n (A.bounds q) = fill j n (A.bounds p) := by
    funext i; unfold fill
    split
    next z => exact same _ (Nat.le_trans z hi)
    next => rfl
  refine ⟨x,y,?_,e,k,?_⟩
  · change A.joint (A.bounds q 1) _ (fill j n (A.bounds q)) x y
    rw [v,same _ (by omega)]; exact r
  intro i mi d ht rt
  have h := low_mem.mp mi
  apply t i mi d
  · rw [← same i (by omega)]; exact ht
  rw [← eq j hi]; exact rt
end Direct
