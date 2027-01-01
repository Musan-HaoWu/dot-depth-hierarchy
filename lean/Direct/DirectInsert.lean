import DirectSteps
namespace Direct.Insert
open Shape Tower Cost
set_option autoImplicit false
variable {M : Type} {h j : Nat} {N n : Params} {f : Family M}
    {zs cs : List (Concrete M)} {t : Concrete M}
def Ready (h : Nat) (N : Params) (f : Family M) (ds : List (Concrete M)) :=
  ∀ v ∈ ds, v.root.grade ∈ low h ∧ Sized h N v ∧ Child f v.root.grade v

def shield (h j : Nat) (s : M) (n : Params) (zs : List (Concrete M)) : Concrete M :=
  .node ⟨j-1,s,restrictN h (j-1) n⟩ (zs.filter (fun v => decide (j-1 ≤ v.root.grade)))
def attach (j : Nat) (t a : Concrete M) (zs : List (Concrete M)) :=
  t.sons ++ (if 1 < j then [a] else []) ++ zs.filter (fun v => decide (v.root.grade < j-1))

theorem parts {v a : Concrete M} :
    v ∈ attach j t a zs ↔ v ∈ t.sons ∨ (1 < j ∧ v = a) ∨ (v ∈ zs ∧ v.root.grade < j-1) := by
  unfold attach
  by_cases b : 1 < j <;> simp [b]

theorem aboveShield {s : M} {v : Concrete M} :
    v ∈ (shield h j s n zs).sons ↔ v ∈ zs ∧ j-1 ≤ v.root.grade := by
  simp [shield,Rose.sons]

theorem capShield {s : M} (hj : j ∈ low h) (old : Ready h N f zs)
    (bd : ∀ i ∈ low h, n i ≤ N i) :
    Sized h N (shield h j s n zs) ∧ Rooted h s n f (j-1) (shield h j s n zs) := by
  have jh := (low_mem.mp hj).2
  constructor
  · rw [Sized,shield,Rose.All]
    refine ⟨⟨by change j-1 ≤ h; omega,?_⟩,?_⟩
    · intro i m
      change restrictN h (j-1) n i ≤ _
      rw [restrictN,if_pos m]
      obtain ⟨l,r⟩ := mem_above.mp m
      exact bd i (low_mem.mpr ⟨by omega,r⟩)
    · exact fun _ m => (old _ (List.mem_filter.mp m).1).2.1
  · refine ⟨rfl,rfl,fun _ => Nat.le_refl _,?_⟩
    intro v m
    obtain ⟨m,e⟩ := aboveShield.mp m
    exact ⟨(old _ m).1,e,(old _ m).2.2⟩

theorem weightAt (h c : Nat) (a : Concrete M) :
    weight h c a = total h c a.root.n a.sons := by cases a; exact node _ _ _ _

theorem dropInsert {s : M} {m : Params}
    (hj : j ∈ low h) (limit : ∀ i ∈ low h, N i ≤ N 1)
    (light : weight h (N 1) t j ≤ peak h (N 1) cs j)
    (old : ∀ i, peak h (N 1) zs i ≤ peak h (N 1) cs i)
    (small : ∀ i ∈ low h, m i ≤ N i) (numbers : ∀ i, restrictN h j m i ≤ t.root.n i)
    (children : ∀ u ∈ t.sons, j ≤ u.root.grade) :
    total h (N 1) m (attach j t (shield h j s n zs) zs) 1 <
      total h (N 1) (TCS178.inc n j) cs 1 := by
  let a := shield h j s n zs
  let vs := attach j t a zs
  let b := TCS178.inc n j
  let c := N 1
  obtain ⟨lo,hi⟩ := low_mem.mp hj
  have ga : a.root.grade = j-1 := rfl
  have cap (i) (l : 1 ≤ i) (u : i ≤ h) : m i ≤ c :=
    Nat.le_trans (small _ (low_mem.mpr ⟨l,u⟩)) (limit _ (low_mem.mpr ⟨l,u⟩))
  have high (i) (l : j ≤ i) (_ : i ≤ h) : peak h c vs i ≤ peak h c t.sons i := by
    apply (peak_le _ _).mpr
    intro v mem e
    rcases parts.mp mem with q|⟨_,rfl⟩|⟨_,u⟩
    · exact atMost _ _ q e
    · omega
    · omega
  have down : total h c m vs j < total h c b cs j := by
    rw [weightAt] at light
    have weak : total h c (restrictN h j m) t.sons j ≤ total h c t.root.n t.sons j :=
      Cost.mono h c (fun i _ _ => numbers i) (fun _ _ _ => Nat.le_refl _)
    exact Cost.middle _ _ hi (cap j lo hi) (Nat.le_trans weak light) high
  by_cases first : j = 1
  · rw [first] at down; exact down
  have oldPeak (i) : peak h c a.sons i ≤ peak h c cs i :=
    Nat.le_trans ((peak_le _ _).mpr (fun _ e q => atMost _ _ (aboveShield.mp e).1 q)) (old i)
  have oldLt : total h c a.root.n a.sons j < total h c b cs j := by
    apply reduce _ _ hi
    · change restrictN h (j-1) n j < TCS178.inc n j j
      rw [restrictN,if_pos (mem_above.mpr ⟨by omega,hi⟩)]
      simp [TCS178.inc,TCS178.put]
    · intro i l r
      change restrictN h (j-1) n i ≤ TCS178.inc n j i
      simp [restrictN,mem_above,show j-1 < i by omega,r,TCS178.inc,TCS178.put,show i ≠ j by omega]
    · exact fun i _ _ => oldPeak i
  have only : peak h c vs (j-1) ≤ total h c a.root.n a.sons (j-1) := by
    apply (peak_le _ _).mpr
    intro v mem e
    rcases parts.mp mem with q|⟨_,q⟩|⟨_,u⟩
    · have z := children _ q; omega
    · subst v; rw [weightAt]; exact Nat.le_refl _
    · omega
  have za : a.root.n (j-1) = 0 := by
    change restrictN h (j-1) n (j-1) = 0
    simp [restrictN,mem_above]
  have lowDrop : total h c m vs (j-1) < total h c b cs (j-1) := by
    apply Cost.guard _ _ (by omega : j-1 ≤ h) _ _ (cap _ (by omega) (by omega)) za (oldPeak _) only
    · rw [show j-1+1 = j by omega]; exact down
    · rw [show j-1+1 = j by omega]; exact oldLt
  apply drop h c (by omega : 1 ≤ j-1) (by omega) lowDrop
  · exact fun i l u => cap i l (by omega)
  · intro i _ l
    apply (peak_le _ _).mpr
    intro v mem e
    rcases parts.mp mem with q|⟨_,rfl⟩|⟨p,_⟩
    · have z := children _ q; omega
    · omega
    · exact Nat.le_trans (atMost _ _ p e) (old i)
#print axioms dropInsert
end Direct.Insert
