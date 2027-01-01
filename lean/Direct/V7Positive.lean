import V7Optimal

/-!
# One precision for Boolean and polynomial levels

At an integer level use the class of a word. At a positive level
use its principal up-set. One-node trees already transfer the latter.
-/
namespace Direct.Words
open LanguageBase.Generation LanguageBase.Generation.Ordinary
open TCS178 Set
set_option autoImplicit false
variable {A M I : Type}

abbrev Neighborhood (A : Type) := Nat → FreeMonoid A → Lang A

structure Basis (F : Languages A) (V : Neighborhood A) : Prop where
  self : ∀ n x, x ∈ V n x
  finite : ∀ n, (range (V n)).Finite
  inside : ∀ n x, V n x ∈ F
  refine : ∀ {m n}, m ≤ n → ∀ x, V n x ⊆ V m x
  dense : ∀ L ∈ F, ∃ n, ∀ x ∈ L, V n x ⊆ L

/-- The colour of the distinguished word is part of the transfer. -/
def Preserves (α : FreeMonoid A → M) (V : Neighborhood A) (p : Nat) :=
  ∀ k x, ∃ y, α y = α x ∧ α '' V p x ⊆ α '' V k y

def Covering (F : Languages A) (B : Lang A) (H : I → Lang A) :=
  ∃ C : Languages A, C.Finite ∧ C ⊆ F ∧ (∀ x ∈ B, ∃ U ∈ C, x ∈ U) ∧
    ∀ U ∈ C, ∃ i, Disjoint U (H i)

variable {F : Languages A} {V : Neighborhood A} {p : Nat} {α : FreeMonoid A → M}

theorem Basis.common (b : Basis F V) {C : Languages A} (fin : C.Finite) (ok : C ⊆ F) :
    ∃ k, ∀ L ∈ C, ∀ x ∈ L, V k x ⊆ L := by
  induction C,fin using Set.Finite.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert L S _ _ ih =>
    obtain ⟨q,hq⟩ := b.dense _ (ok (mem_insert _ _))
    obtain ⟨r,hr⟩ := ih (fun _ m => ok (mem_insert_of_mem _ m))
    refine ⟨max q r,?_⟩
    intro W w x hx
    rcases mem_insert_iff.mp w with rfl|e
    · exact (b.refine (Nat.le_max_left _ _) _).trans (hq _ hx)
    · exact (b.refine (Nat.le_max_right _ _) _).trans (hr _ e _ hx)

/-- The finite cover obtained from the input language refines every
admissible finite cover at the level of colour images. -/
theorem Basis.cover (b : Basis F V) (tr : Preserves α V p) (L : Set M) (H : I → Set M) :
    Covering F (α ⁻¹' L) (fun i => α ⁻¹' H i) ↔
      ∀ x, α x ∈ L → ∃ i, Disjoint (α '' V p x) (H i) := by
  constructor
  · rintro ⟨C,fin,ok,cov,avoid⟩ x hx
    obtain ⟨k,g⟩ := b.common fin ok
    obtain ⟨y,e,sub⟩ := tr k x
    obtain ⟨W,w,hy⟩ := cov y (show α y ∈ L by rwa [e])
    obtain ⟨i,d⟩ := avoid W w
    refine ⟨i,Set.disjoint_left.mpr ?_⟩
    intro s f h
    obtain ⟨z,l,rfl⟩ := sub f
    exact Set.disjoint_left.mp d (g _ w y hy l) h
  · intro test
    refine ⟨V p '' (α ⁻¹' L),(b.finite p).subset (image_subset_range _ _),?_,?_,?_⟩
    · rintro _ ⟨x,_,rfl⟩
      exact b.inside p x
    · exact fun x hx => ⟨_,⟨x,hx,rfl⟩,b.self _ _⟩
    · rintro _ ⟨x,hx,rfl⟩
      obtain ⟨i,g⟩ := test x hx
      exact ⟨i,Set.disjoint_left.mpr (fun z hz h => Set.disjoint_left.mp g ⟨z,hz,rfl⟩ h)⟩

namespace Input
variable [Finite A] [Finite M] (X : Input A M)

theorem integer (i) : Basis (level X.η i) (block X.η i) where
  self n _ := ((series X.basis i).law n).both.refl _
  finite := X.finiteBlocks i
  inside n u := X.complete i n _ (block_sat X.basis u)
  refine e _ _ g := ⟨(series X.basis i).down e g.1,(series X.basis i).down e g.2⟩
  dense L h := by
    obtain ⟨n,g⟩ := sound X.basis i L h
    exact ⟨n,fun x hx y q => (g x y q).mp hx⟩

theorem positive (i) : Basis (pol (level X.η i)) (up X.η (i+1)) where
  self n _ := ((series X.basis _).law n).refl _
  finite := X.finiteUp _
  inside := X.principal (X.complete i)
  refine e _ _ g := (series X.basis _).down e g
  dense L h := by
    obtain ⟨n,g⟩ := (X.polynomial_iff i L).mp h
    exact ⟨n,fun x hx y q => g x y q hx⟩

def PreservesBoth (h p : Nat) :=
  ∀ i ≤ h, Preserves X.color (block X.η i) p ∧ Preserves X.color (up X.η i) p

omit [Finite A] [Finite M] in
theorem bottom (p : Nat) : X.PreservesBoth 0 p := by
  intro i hi
  have e : i = 0 := Nat.eq_zero_of_le_zero hi
  subst i
  exact ⟨fun _ x => ⟨x,rfl,Subset.rfl⟩,fun _ x => ⟨x,rfl,Subset.rfl⟩⟩

theorem empty (a : ¬Nonempty A) (h p : Nat) : X.PreservesBoth h p := by
  have one (w : List A) : w = [] := by
    cases w with
    | nil => rfl
    | cons t _ => exact False.elim (a ⟨t⟩)
  have tr {V : Neighborhood A} {F} (b : Basis F V) : Preserves X.color V p := by
    intro k x
    refine ⟨x,rfl,image_mono ?_⟩
    intro y _
    have e : y = x := FreeMonoid.toList.injective ((one _).trans (one _).symm)
    exact e.symm ▸ b.self k x
  intro i _
  cases i with
  | zero => exact X.bottom p 0 le_rfl
  | succ i => exact ⟨tr (X.integer _),tr (X.positive _)⟩

theorem at_precision (a : A) (h p : Nat)
    (tr : ∀ k, 1 ≤ k → ∀ x, ∃ y, (X.system a h).Common h p k x y) :
    X.PreservesBoth h (p+2) := by
  intro i hi
  by_cases z : i = 0
  · subst i; exact X.bottom _ 0 le_rfl
  have hi : i ∈ low h := low_mem.mpr ⟨by omega,hi⟩
  let S := X.system a h
  have all (k) (x : FreeMonoid A) : ∃ y,
      S.Common h p (k+1) (X.ev p x.toList) y :=
    tr _ (Nat.succ_pos k) (X.ev p x.toList)
  have law := series X.basis i
  constructor
  · intro k x
    obtain ⟨y,ey,_,g⟩ := all k x
    refine ⟨FreeMonoid.ofList (X.rep y),X.forget (ey.trans (X.proj_ev (Nat.zero_le p) _)),?_⟩
    rintro _ ⟨u,⟨l,r⟩,rfl⟩
    obtain ⟨z,t,s,e⟩ := (g i hi).2 (X.ev 0 u.toList) ⟨X.ev p u.toList,(X.le_ev p _ _ _).mpr l,
      (X.le_ev p _ _ _).mpr r,X.proj_ev (Nat.zero_le p) _⟩
    exact ⟨FreeMonoid.ofList (X.rep z),
      ⟨law.down (show k ≤ k+1+2 by omega) t,law.down (show k ≤ k+1+2 by omega) s⟩,X.forget e⟩
  · intro k x
    obtain ⟨y,ey,_,g⟩ := all k x
    refine ⟨FreeMonoid.ofList (X.rep y),X.forget (ey.trans (X.proj_ev (Nat.zero_le p) _)),?_⟩
    rintro _ ⟨u,l,rfl⟩
    let t : Concrete (X.Point 0) := .node ⟨i,X.ev 0 u.toList,fun _ => 0⟩ []
    have good : Graded.Good h i t := by
      unfold t
      rw [Graded.Good]
      exact ⟨rfl,(low_mem.mp hi).1,(low_mem.mp hi).2,by simp⟩
    have r : (S.seq p).ord.Real (X.ev p u.toList) t := by
      apply ((S.seq p).ord.atRoot).mpr
      exact ⟨X.proj_ev (Nat.zero_le p) _,by intro v hv; cases hv⟩
    obtain ⟨z,s,q⟩ := (g i hi).1 t good ⟨_,(X.le_ev p i _ _).mpr l,r⟩
    exact ⟨FreeMonoid.ofList (X.rep z),
      law.down (show k ≤ k+1+2 by omega) s,X.forget ((S.seq (k+1)).ord.atRoot.mp q).1⟩

theorem both (h : Nat) : ∃ p, ∀ i ≤ h,
    Preserves X.color (block X.η i) p ∧ Preserves X.color (up X.η (i+1)) p := by
  have e : ∃ p, X.PreservesBoth (h+1) p := by
    by_cases a : Nonempty A
    · obtain ⟨p,_,tr,_⟩ := X.transfer a.some (h+1) (Nat.succ_pos _)
      exact ⟨p+2,X.at_precision a.some (h+1) p (tr p le_rfl)⟩
    exact ⟨0,X.empty a (h+1) 0⟩
  obtain ⟨p,g⟩ := e
  exact ⟨p,fun i hi => ⟨(g i (by omega)).1,(g (i+1) (by omega)).2⟩⟩

theorem positive_at {i} (tr : Preserves X.color (up X.η (i+1)) p) (L : Set M) :
    Polynomial (level X.η i) (X.color ⁻¹' L) ↔ Up X.η (i+1) p (X.color ⁻¹' L) := by
  rw [X.polynomial_iff]
  refine ⟨?_,fun g => ⟨p,g⟩⟩
  rintro ⟨k,g⟩ x y r l
  obtain ⟨u,e,t⟩ := tr k x
  obtain ⟨v,q,f⟩ := t ⟨y,r,rfl⟩
  have K : X.color v ∈ L := g u v q (show X.color u ∈ L by rwa [e])
  rwa [f] at K

omit [Finite A] [Finite M] in
theorem best {i p} (tr : Preserves X.color (block X.η i) p) : X.Dominates i p := by
  intro k x
  obtain ⟨y,_,g⟩ := tr k x
  exact ⟨y,g⟩

/-- All finite bases and finite input morphisms. The alphabet and the
grade bound may be empty and zero, respectively. -/
theorem optimal (h : Nat) :
    ∃ n, ∀ i ≤ h,
      Optimal X.color (level X.η i) (range (block X.η i n)) ∧
      ∀ F : Set M, X.color ⁻¹' F ∈ level X.η i ↔ Sat X.η i n (X.color ⁻¹' F) := by
  obtain ⟨n,d⟩ := X.both h
  exact ⟨n,fun i hi => ⟨X.optimal_at (X.best (d i hi).1),X.membership_at (X.best (d i hi).1)⟩⟩

#print axioms optimal

#print axioms both
#print axioms positive_at
#print axioms Basis.cover
end Input
end Direct.Words
