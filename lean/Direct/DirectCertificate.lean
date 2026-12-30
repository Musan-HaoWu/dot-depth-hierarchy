import DirectRecover

/-! Section 8. The search predicate does not quantify over future precisions.
The quantifier over d is eliminated by selecting the reference precisions first. -/
namespace Direct
set_option autoImplicit false
variable {X L : Type}
def low (j : Nat) := above j 0

theorem low_mem {i j} : i ∈ low j ↔ 1 ≤ i ∧ i ≤ j := mem_above

namespace Tower
variable (A : Tower X L)

def Old (j : Nat) (N : Params) (p : Nat) (n : Params) (u : X) (f : Labels L) :=
  (∀ i, if i ∈ above A.h j then n i ≤ N i else n i = 0) ∧
  A.joint p (above A.h j) n u f

def FiniteRows :=
  ∀ j N, 1 ≤ j → j ≤ A.h → ∃ c : Nat, ∃ color : Nat → Params → Labels L → Nat,
    (∀ p n u f, A.Old j N p n u f → color (A.α u) n f < c) ∧
    ∀ k p n m v u f g, A.Old j N k n v f → A.Old j N p m u g →
       color (A.α v) n f = color (A.α u) m g → A.α v = A.α u ∧ n = m ∧ f = g

/-- Lemma 8.7. The same p works for all d and all bounded old rows.
Covers quantifies over every bound in the full theory. -/
def Ready (j : Nat) (N : Params) (p : Nat) :=
  1 ≤ p ∧ (j < A.h → N (j+1) ≤ p) ∧
  ∀ d, p ≤ d → ∀ n u f, A.Old j N p n u f →
    ∃ x g, A.joint d (above A.h j) n x g ∧ A.α x = A.α u ∧
      Retain (above A.h j) f g ∧ A.Covers (low j) p u d x

variable {A} (R : Requests A) (fin : A.FiniteRows) (one : A.One)
/-- A finite type remembers the old labels which must survive. A
projection may enlarge the currently available labels. The initial
row witnessing the type is kept unchanged through that projection. -/
theorem eventual_reference (R : Requests A) (fin : A.FiniteRows) (one : A.One)
    {j : Nat} (N : Params) (lo : 1 ≤ j) (hi : j ≤ A.h) :
    ∃ p₀, 1 ≤ p₀ ∧ ∀ p, p₀ ≤ p → A.Ready j N p := by
  obtain ⟨c,color,bd,inj⟩ := fin j N lo hi
  let I := above A.h j
  let typed : Nat → X → Fin c → Prop := fun p x b =>
    ∃ k n u f, A.Old j N k n u f ∧ color (A.α u) n f = b.val ∧ A.α x = A.α u ∧
      ∃ g, A.joint p I n x g ∧ Retain I f g
  have preserve : ∀ d k, 1 ≤ d → d ≤ k → ∀ x b, typed k x b → typed d x b := by
    rintro d k hd dk x b ⟨a,n,u,f,old,eq,co,g,m,fg⟩
    obtain ⟨t,mt,gt⟩ := A.project d k I I n n x g hd dk m (fun _ z => ⟨z,rfl⟩)
    exact ⟨a,n,u,f,old,eq,co,t,mt,fun i z w h => gt i z w (fg i z w h)⟩
  have matchPair : ∀ (p d : Nat → Nat) (x : Nat → X),
      (∀ i, 1 ≤ p i) → (∀ i, p i ≤ d i) → (∀ i j, i < j → d i < p j) →
      ∃ i l, ∃ _ : i < l, A.Covers (low j) (p i) (x i) (d i) (x l) := by
    intro p d x pos pd gap
    let a := fun i => Demand.mk (p i) (d i) (x i) (pos i) (pd i)
    obtain ⟨i,l,lt,h⟩ := many (low j) (fun g => (A.V g).matchD (A.tree g))
      (fun g m => (R.records one g (low_mem.mp m).1 (Nat.le_trans (low_mem.mp m).2 hi)).2) a
    have ok : A.within (low j) :=
      fun g m => ⟨(low_mem.mp m).1,Nat.le_trans (low_mem.mp m).2 hi⟩
    exact ⟨i,l,lt,(A.covers_iff ok (pos i) (Nat.le_trans (pos i) (pd i))).mpr
      (fun g m => (h g m).resolve_left (Nat.not_le.mpr (gap i l lt)))⟩
  obtain ⟨p₀,pos,event⟩ := Selection.badIntervals (X := fun _ => X)
    (fun _ _ _ _ x => x) typed (A.Covers (low j)) preserve matchPair
  refine ⟨max p₀ (N (j+1)),Nat.le_trans pos (Nat.le_max_left _ _),?_⟩
  intro p hp
  have start := Nat.le_trans (Nat.le_max_left _ _) hp
  refine ⟨Nat.le_trans pos start,fun _ => Nat.le_trans (Nat.le_max_right _ _) hp,?_⟩
  intro d pd n u f old
  let b : Fin c := ⟨color (A.α u) n f,bd _ _ _ _ old⟩
  have m : typed p u b := ⟨p,n,u,f,old,rfl,rfl,f,old.2,fun _ _ _ h => h⟩
  obtain ⟨x,⟨k,n',u',f',old',eq,co,g,m',fg⟩,cov⟩ := event p start d pd u b m
  obtain ⟨same,rfl,rfl⟩ := inj _ _ _ _ _ _ _ _ old' old eq
  exact ⟨x,g,m',co.trans same,fg,cov⟩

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
