import DirectInsert
namespace Direct.Insert
open Tower Cost
set_option autoImplicit false
variable {M Y : Type} [TCS178.Sem M] [TCS178.Sem Y] {h j : Nat} {N n : Params}
    {f : Family M} {zs cs : List (Concrete M)} {t : Concrete M}

def Roots (O : Order Y M) (s : M) (zs : List (Concrete M)) (y : Y) :=
  O.img y = s ∧ ∀ u ∈ zs, O.Supports y u

theorem pair (O : Order Y M) {s w : M} {m : Params} {g : Family M}
    (hj : j ∈ low h) (limit : ∀ i ∈ low h, N i ≤ N 1)
    (light : weight h (N 1) t j ≤ peak h (N 1) cs j)
    (old : ∀ i, peak h (N 1) zs i ≤ peak h (N 1) cs i)
    (prior : Ready h N f zs) (bd : ∀ i ∈ low h, n i ≤ N i)
    (existsOld : O.Done s zs) (sz : Sized h N t)
    (small : ∀ i ∈ low h, m i ≤ N i) (root : Rooted h w m g j t)
    (zero : ∀ y v, O.img y = w → O.img v = s → O.le 0 y v)
    (keep : ∀ a ∈ low (j-2), ∀ u, Sized h N u → Child f a u → Child g a u)
    (guards : 1 < j → ∀ u, Sized h N u → Rooted h s n f (j-1) u → Child g (j-1) u)
    (real : ∀ ds, Ready h N g ds → total h (N 1) m ds 1 <
      total h (N 1) (TCS178.inc n j) cs 1 → O.Done w ds) :
    ∃ y v, O.Real y t ∧ Roots O s zs v ∧ O.le (j-1) y v := by
  let a := shield h j s n zs
  let vs := attach j t a zs
  have z : a.root.grade = j-1 := rfl
  obtain ⟨lo,hi⟩ := low_mem.mp hj
  have cond : Ready h N g vs := by
    intro u mem
    rcases parts.mp mem with p|⟨big,rfl⟩|⟨q,l⟩
    · have b := root.2.2.2 u p
      have k : Sized h N u := by
        cases t
        rw [Sized,Rose.All] at sz
        exact sz.2 u p
      exact ⟨b.1,k,b.2.2⟩
    · obtain ⟨b,e⟩ := capShield (s := s) hj prior bd
      exact ⟨low_mem.mpr ⟨by omega,by omega⟩,b,guards big a b e⟩
    · obtain ⟨r,b,e⟩ := prior u q
      have il := (low_mem.mp r).1
      exact ⟨r,b,keep _ (low_mem.mpr ⟨il,by omega⟩) _ b e⟩
  obtain ⟨y,im,sup⟩ := real vs cond (dropInsert hj limit light old small root)
  have ry : O.Real y t := O.atRoot.mpr ⟨im.trans root.2.1.symm,
    fun _ q => sup _ (parts.mpr (Or.inl q))⟩
  by_cases big : 1 < j
  · obtain ⟨v,yv,rv⟩ := sup a (parts.mpr (.inr (.inl ⟨big,rfl⟩)))
    have vg := O.atRoot.mp rv
    refine ⟨y,v,ry,⟨vg.1,?_⟩,yv⟩
    intro u q
    by_cases lt : u.root.grade < j-1
    · exact O.down (O.lower _ (j-1) _ _ lt yv) (sup u (parts.mpr (.inr (.inr ⟨q,lt⟩))))
    · exact vg.2 u (aboveShield.mpr ⟨q,by omega⟩)
  · obtain ⟨v,vh,oldJobs⟩ := existsOld
    exact ⟨y,v,ry,⟨vh,oldJobs⟩,by rw [show j-1 = 0 by omega]; exact zero _ _ im vh⟩
#print axioms pair
end Direct.Insert
