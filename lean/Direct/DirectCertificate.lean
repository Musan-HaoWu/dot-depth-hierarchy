import V7Stability

/-! A compactness argument turns stabilization along a branch into one
reference level serving all future targets. Branches may stabilize at
different precisions. The finite certificate checks only the chosen row. -/
namespace Direct
set_option autoImplicit false
variable {X L : Type}

namespace Tower
variable (A : Tower X L)
def Ready (j : Nat) (N : Params) (p : Nat) :=
  1 ≤ p ∧ (j < A.h → N (j+1) ≤ p) ∧
  ∀ d, p ≤ d → ∀ n u f, A.Old j N p n u f →
    ∃ x g, A.joint d (above A.h j) n x g ∧ A.α x = A.α u ∧
      Retain (above A.h j) f g ∧ A.Covers (low j) p u d x

variable {A} (R : Requests A) (fin : A.FiniteRows) (one : A.One)
/-- The selected path depends on the input point through a single finite
tag, before the later precision or any old tuple is chosen. -/
theorem continuations (R : Requests A) (fin : A.FiniteRows) (one : A.One)
    {j : Nat} (N : Params) (lo : 1 ≤ j) (hi : j ≤ A.h) :
    ∃ b, 1 ≤ b ∧ ∀ x, ∃ z, R.P.E.Path z ∧
      ∀ p y, b ≤ p → R.P.E.tag b y = R.P.E.tag b x →
      ∀ d, 1 ≤ d → A.α (z d) = A.α y ∧ A.Covers (low j) p y d (z d) ∧
        ∀ n f, A.Old j N p n y f → ∃ g, A.joint d (above A.h j) n (z d) g ∧
          Retain (above A.h j) f g := by
  let I := above A.h j
  let J := low j
  have within : A.within J := fun _ h =>
    ⟨(low_mem.mp h).1,Nat.le_trans (low_mem.mp h).2 hi⟩
  let D (p : Nat) (y : X) (d : Nat) (x : X) :=
    A.α x = A.α y ∧ A.Covers J p y d x ∧ ∀ n f, A.Old j N p n y f →
      ∃ g, A.joint d I n x g ∧ Retain I f g
  apply R.P.E.select D
  · intro p q r x y z xy yz
    refine ⟨yz.1.trans xy.1,A.covers_trans xy.2.1 yz.2.1,?_⟩
    intro n f row
    obtain ⟨g,jg,fg⟩ := xy.2.2 n f row
    obtain ⟨k,jk,gk⟩ := yz.2.2 n g ⟨row.1,jg⟩
    exact ⟨k,jk,fun i h t a => gk _ h _ (fg _ h t a)⟩
  · intro s p y x hs sp eq
    refine ⟨R.P.color _ _ _ hs eq.symm,?_,?_⟩
    · exact A.covers_trans (A.covers_down within hs sp (A.covers_refl (p := p) (x := y)))
        (A.covers_reverse (fun i _ => R.P.le _ _ _ i hs eq.symm))
    intro n f row
    obtain ⟨g,jg,fg⟩ := A.project s p I I n n _ _ hs sp row.2 (fun _ m => ⟨m,rfl⟩)
    exact ⟨g,R.P.same _ _ _ _ _ _ hs eq jg,fg⟩
  · intro z path
    obtain ⟨u,hu,old⟩ := R.P.persistent fin path j (low_mem.mpr ⟨lo,hi⟩) N
    obtain ⟨v,hv,stable⟩ := R.P.union J within
      (fun i h => R.stability fin one i (low_mem.mpr (within i h)) z) path
    refine ⟨max u v,by omega,?_⟩
    intro d hd
    exact ⟨R.P.color _ _ _ (by omega) (path _ d (by omega) hd),
      A.covers_trans (R.P.shrink within path hv (Nat.le_max_right u v)) (stable d (by omega)),
      old _ _ (Nat.le_max_left _ _) hd⟩

theorem eventual_reference (R : Requests A) (fin : A.FiniteRows) (one : A.One)
    {j : Nat} (N : Params) (lo : 1 ≤ j) (hi : j ≤ A.h) :
    ∃ p₀, 1 ≤ p₀ ∧ ∀ p, p₀ ≤ p → A.Ready j N p := by
  obtain ⟨b,hb,all⟩ := continuations R fin one N lo hi
  refine ⟨max b (N (j+1)),by omega,?_⟩
  intro p hp
  refine ⟨by omega,fun _ => by omega,?_⟩
  intro d pd n x f g
  obtain ⟨z,_,applyAt⟩ := all x
  obtain ⟨color,tr,rows⟩ := applyAt p x (by omega) rfl d (by omega)
  obtain ⟨u,h,k⟩ := rows n f g
  exact ⟨z d,u,h,color,k,tr⟩

#print axioms continuations
#print axioms eventual_reference

include R fin one in
theorem reference {j : Nat} (N : Params) (lo : 1 ≤ j) (hi : j ≤ A.h) :
    ∃ p, A.Ready j N p := by
  obtain ⟨p,_,good⟩ := eventual_reference R fin one N lo hi
  exact ⟨p,good p (Nat.le_refl _)⟩

def bounds (A : Tower X L) (p : Params) : Params := fun i => A.θ (p i)

theorem change {N N' : Params} {j p} (h : A.Ready j N p)
    (e : ∀ i ∈ above A.h j, N' i = N i) : A.Ready j N' p := by
  refine ⟨h.1,?_,?_⟩
  · intro l
    rw [e _ (mem_above.mpr ⟨by omega,l⟩)]
    exact h.2.1 l
  · intro d le n u f m
    apply h.2.2 d le n u f
    refine ⟨?_,m.2⟩
    intro i
    have a := m.1 i
    by_cases mem : i ∈ above A.h j
    · rw [if_pos mem,e i mem] at a; exact (if_pos mem).mpr a
    · rw [if_neg mem] at a; exact (if_neg mem).mpr a

include R fin one in
theorem descending (a : Nat) (ha : a ≤ A.h) :
    ∃ p, ∀ j ∈ above A.h a, A.Ready j (A.bounds p) (p j) := by
  by_cases h : a = A.h
  · exact ⟨fun _ => 1,fun j m => False.elim (by have e := mem_above.mp m; omega)⟩
  obtain ⟨p,hp⟩ := descending (a+1) (by omega)
  obtain ⟨q,hq⟩ := reference R fin one (A.bounds p) (j := a+1) (by omega) (by omega)
  let w := fun j => if j = a+1 then q else p j
  refine ⟨w,?_⟩
  intro j m
  obtain ⟨aj,jh⟩ := mem_above.mp m
  have e (i) (mi : i ∈ above A.h j) : A.bounds w i = A.bounds p i := by
    have ji := (mem_above.mp mi).1
    simp only [bounds,w,if_neg (show i ≠ a+1 by omega)]
  apply change (N := A.bounds p) _ e
  by_cases eq : j = a+1
  · subst j; exact (show w (a+1) = q by simp [w]).symm ▸ hq
  · rw [show w j = p j from if_neg eq]
    exact hp j (mem_above.mpr ⟨by omega,jh⟩)
termination_by A.h - a
decreasing_by omega

def fill (j : Nat) (n N : Params) : Params := fun i => if i ≤ j then N i else n i

/-- Definition 4.2. The output is a *single* joint element. -/
def Certificate (A : Tower X L) (p : Params) :=
  let N := A.bounds p
  (∀ j ∈ low A.h, 1 ≤ p j ∧ (j < A.h → N (j+1) ≤ p j)) ∧
  ∀ j ∈ low A.h, ∀ n u f, A.Old j N (p j) n u f →
    ∃ x g, A.joint (N 1) (low A.h) (fill j n N) x g ∧
      A.α x = A.α u ∧ Retain (above A.h j) f g ∧ A.New (low j) N (p j) u g

include R fin one in
theorem certificate : ∃ p, A.Certificate p := by
  obtain ⟨p,b⟩ := descending R fin one 0 (Nat.zero_le _)
  let N := A.bounds p
  have ready (j) (m : j ∈ low A.h) : A.Ready j N (p j) := b j m
  have larger (i) (m : i ∈ low A.h) : p i < N i := by
    have e := A.large _ (ready i m).1
    exact Nat.lt_of_lt_of_le e.1 e.2
  have chain (i j) (lo : 1 ≤ i) (ij : i ≤ j) (jh : j ≤ A.h) : N j ≤ N i := by
    induction ij with
    | refl => exact Nat.le_refl _
    | @step j leij ih =>
      have m : j ∈ low A.h := low_mem.mpr ⟨Nat.le_trans lo leij,Nat.le_trans (Nat.le_succ j) jh⟩
      have le := (ready j m).2.1 (by omega)
      exact Nat.le_trans le (Nat.le_trans (Nat.le_of_lt (larger j m)) (ih (by omega)))
  refine ⟨p,fun j m => ⟨(ready j m).1,(ready j m).2.1⟩,?_⟩
  intro j m n u f jf
  obtain ⟨lo,hi⟩ := low_mem.mp m
  let n' := fill j n N
  have old (i) (mi : i ∈ above A.h j) : n' i = n i :=
    if_neg (Nat.not_le.mpr (mem_above.mp mi).1)
  have fresh (i) (mi : i ∈ low j) : n' i = N i := if_pos (low_mem.mp mi).2
  have pj := (ready j m).1
  have kj := Nat.le_trans (Nat.le_of_lt (larger _ m)) (chain _ _ (Nat.le_refl 1) lo hi)
  have hk : 1 ≤ N 1 := Nat.le_trans pj kj
  have ok : A.within (low j) :=
    fun _ z => ⟨(low_mem.mp z).1,Nat.le_trans (low_mem.mp z).2 hi⟩
  obtain ⟨q,kq,e⟩ := A.add one (p j) (N 1) (above A.h j) (low j) n' pj hk ok
    (above_nodup _ _) (fun i u v => Nat.not_le.mpr (mem_above.mp v).1 (low_mem.mp u).2)
    (fun i h => by rw [fresh i h]; exact chain i j (low_mem.mp h).1 (low_mem.mp h).2 hi)
  obtain ⟨x,g,jg,eq,fg,cv⟩ := (ready j m).2.2 q (Nat.le_trans kj kq) n u f jf
  obtain ⟨w,jw,gw⟩ := A.project q q (above A.h j) _ n' _ x g (by omega) (Nat.le_refl _)
    jg (fun i z => ⟨z,old i z⟩)
  obtain ⟨z,jz,wz,nz⟩ := e q x w u (Nat.le_refl _) jw cv
  obtain ⟨y,jy,zy⟩ := A.project _ _ (low A.h) _ n' n' x z hk (Nat.le_refl _) jz (by
    intro i h
    have ih := low_mem.mp h
    exact ⟨List.mem_append.mpr (by rw [low_mem,mem_above]; omega),rfl⟩)
  refine ⟨x,y,jy,eq,?_,?_⟩
  · intro i v t ht
    obtain ⟨ji,ih⟩ := mem_above.mp v
    exact zy _ (low_mem.mpr ⟨by omega,ih⟩) _ (wz _ v _ (gw _ v _ (fg _ v _ ht)))
  · intro i v t ft real
    exact zy _ (low_mem.mpr (ok i v)) _ (nz _ v t (by rw [fresh i v]; exact ft) real)

#print axioms certificate
end Tower
end Direct
