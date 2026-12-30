import DirectChartProof
open LanguageBase.Generation LanguageBase.Generation.Ordinary
open LanguageBase.Generation.Effective
namespace DirectTests.Finite
open Precision Primrec
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z]

open Set Quotients
open scoped Pointwise
variable (x : Input) (k : ℕ)

def same (u v : Word x.1) :=
  ∀ L ∈ testsAt x k, u ∈ L ↔ v ∈ L

theorem same_iff (u v : Word x.1) :
    same x k u v ↔ ∀ i ≤ x.2.1,
      Theory (pos (Fin x.1) i (k-1)) u v ∧ Theory (pos (Fin x.1) i (k-1)) v u := by
  constructor
  · intro p i hi
    apply sameB.mp
    exact fun L h => (p L (mem_iUnion₂.mpr ⟨i,mem_Iic.mpr hi,h⟩)).symm
  · intro h L m
    obtain ⟨i,e,g⟩ := mem_iUnion₂.mp m
    exact ((sameB.mpr (h i e)) L g).symm

def tests : Con (Word x.1) where
  r := same x k
  iseqv := ⟨fun _ _ _ => Iff.rfl,fun e L g => (e L g).symm,
    fun e f L g => (e L g).trans (f L g)⟩
  mul' := by
    intro s t u v e f
    apply (same_iff x k _ _).mpr
    intro i h
    obtain ⟨a,b⟩ := (same_iff x k s t).mp e i h
    obtain ⟨c,d⟩ := (same_iff x k u v).mp f i h
    exact ⟨contexts a c,contexts b d⟩

variable {x k}
theorem compose {R : Con (Word x.1)} {u v w : Word x.1}
    (p : splits R u v) (q : splits R v w) : splits R u w := by
  intro a b h
  obtain ⟨c,d,l,s,t⟩ := p a b h
  obtain ⟨i,j,e,f,g⟩ := q c d l
  exact ⟨i,j,e,R.trans s f,R.trans t g⟩

theorem composeMul {R : Con (Word x.1)} {u v w z : Word x.1}
    (r : R u v) (s : R w z)
    (p : splits R u v) (q : splits R w z) : splits R (u*w) (v*z) := by
  intro a b h
  obtain ⟨t,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := ProWords.ordinary_cuts h
  · obtain ⟨l,m,e,f,g⟩ := q t b rfl
    exact ⟨v*l,m,by rw [mul_assoc,e],R.mul r f,g⟩
  · obtain ⟨l,m,e,f,g⟩ := p a t rfl
    exact ⟨l,m*z,by rw [← mul_assoc,e],f,R.mul g s⟩

def stepCon (R : Con (Word x.1)) : Con (Word x.1) where
  r u v := R u v ∧ splits R u v ∧ splits R v u
  iseqv := by
    have h (u) : splits R u u := fun a b e => ⟨a,b,e,R.refl a,R.refl b⟩
    exact ⟨fun u => ⟨R.refl u,h u,h u⟩,fun p => ⟨R.symm p.1,p.2.2,p.2.1⟩,
      fun p q => ⟨R.trans p.1 q.1,compose p.2.1 q.2.1,compose q.2.2 p.2.2⟩⟩
  mul' := fun p q => ⟨R.mul p.1 q.1,composeMul p.1 q.1 p.2.1 q.2.1,
    composeMul (R.symm p.1) (R.symm q.1) p.2.2 q.2.2⟩

def kernel (x : Input) : ℕ → Con (Word x.1)
  | 0 => tests x 0 ⊓ Con.ker (x.2.2.trans x.1)
  | k+1 => tests x (k+1) ⊓ stepCon (x := x) (kernel x k)

theorem kernel_zero (u v : Word x.1) : kernel x 0 u v ↔
    same x 0 u v ∧ x.2.2.trans x.1 u = x.2.2.trans x.1 v := Iff.rfl
theorem kernel_succ (u v : Word x.1) : kernel x (k+1) u v ↔
    same x (k+1) u v ∧ kernel x k u v ∧
    splits (kernel x k) u v ∧ splits (kernel x k) v u := Iff.rfl

theorem tracks {u v : Word x.1} (e : kernel x k u v) :
    x.2.2.eval u = x.2.2.eval v := by
  induction k with
  | zero => rw [Program.recognized,Program.recognized (w := v),((kernel_zero _ _).mp e).2]
  | succ k ih => exact ih ((kernel_succ _ _).mp e).2.1

theorem respect {u v : Word x.1} (e : kernel x k u v) : same x k u v := by
  cases k with
  | zero => exact ((kernel_zero _ _).mp e).1
  | succ k => exact ((kernel_succ _ _).mp e).1

theorem finiteKernel (x : Input) (k : ℕ) : Finite (kernel x k).Quotient := by
  classical
  let R := kernel x k
  let w := fun u : R.Quotient => (Con.mk'_surjective (c := R) u).choose
  have eq (u) : R.mk' (w u) = u := (Con.mk'_surjective (c := R) u).choose_spec
  have lift {u v} (e : R (w u) (w v)) : u = v :=
    (eq u).symm.trans ((R.eq.mpr e).trans (eq v))
  induction k with
  | zero =>
    let q := tower x 0
    apply Finite.of_injective (fun u => (q.β (w u),x.2.2.trans x.1 (w u)))
    intro u v e
    apply lift
    exact (kernel_zero _ _).mpr ⟨q.reads _ _ (congrArg Prod.fst e),congrArg Prod.snd e⟩
  | succ k ih =>
    have : Finite (kernel x k).Quotient := by
      let D := kernel x k
      let v := fun u : D.Quotient => (Con.mk'_surjective (c := D) u).choose
      have hv (u) : D.mk' (v u) = u := (Con.mk'_surjective (c := D) u).choose_spec
      exact ih hv (fun {u t} e => (hv u).symm.trans ((D.eq.mpr e).trans (hv t)))
    let q : Q x k := ⟨(kernel x k).Quotient,(kernel x k).mk',Con.mk'_surjective,
      fun _ _ e => tracks ((kernel x k).eq.mp e),fun _ _ e => respect ((kernel x k).eq.mp e)⟩
    obtain ⟨z,h⟩ := successor q
    have f {u v} (e : z.β u = z.β v) : splits (kernel x k) u v := by
      rintro a b rfl
      have m := h _ _ e _ (.inr ⟨_,mem_range_self (q.β a),_,mem_range_self (q.β b),rfl⟩)
      obtain ⟨s,l,t,r,g⟩ := m.mp ⟨a,rfl,b,rfl,rfl⟩
      exact ⟨s,t,g,(kernel x k).eq.mp (Eq.symm l),(kernel x k).eq.mp (Eq.symm r)⟩
    apply Finite.of_injective (fun u => z.β (w u))
    intro u v e
    apply lift
    refine (kernel_succ _ _).mpr ⟨z.reads _ _ e,?_,f e,f e.symm⟩
    exact (kernel x k).eq.mp ((h _ _ e _ (.inl (mem_range_self (q.β (w v))))).mpr rfl)

noncomputable def quotient (x : Input) (k : ℕ) : Q x k :=
  letI := finiteKernel x k
  ⟨(kernel x k).Quotient,(kernel x k).mk',Con.mk'_surjective,
    fun _ _ e => tracks ((kernel x k).eq.mp e),fun _ _ e => respect ((kernel x k).eq.mp e)⟩

theorem beta_iff (x : Input) (k : ℕ) (u v) :
    (quotient x k).β u = (quotient x k).β v ↔ kernel x k u v := (kernel x k).eq

theorem refinement (x : Input) (k : ℕ) :
    Reads (quotient x (k+1)) (extras (quotient x k)) := by
  intro u v e L h
  obtain ⟨_,f,g,j⟩ := (kernel_succ _ _).mp ((beta_iff x _ _ _).mp e)
  rcases h with ⟨a,rfl⟩|⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,rfl⟩
  · change (quotient x k).β u = a ↔ (quotient x k).β v = a
    rw [(beta_iff x _ _ _).mpr f]
  have move {p q} (s : splits (kernel x k) p q)
      (m : p ∈ fibre (quotient x k) a * fibre (quotient x k) b) :
      q ∈ fibre (quotient x k) a * fibre (quotient x k) b := by
    obtain ⟨l,hl,r,hr,t⟩ := m
    obtain ⟨d,c,w,y,z⟩ := s l r t
    exact ⟨d,((beta_iff x k _ _).mpr y).symm.trans hl,
      c,((beta_iff x k _ _).mpr z).symm.trans hr,w⟩
  exact ⟨move g,move j⟩
end DirectTests.Finite
