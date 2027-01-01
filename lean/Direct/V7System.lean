import V7Points
import V7General

/-! # The finite-base tower satisfies the transfer hypotheses -/
namespace Direct.Words.Input
open TCS178 Direct.Limits
set_option autoImplicit false
noncomputable section
variable {A M : Type} (X : Input A M)

theorem all_le (k i) (x : X.Point k) : X.le k i x x :=
  ((series X.basis i).law _).refl _

theorem localInsertion (k i) (e y : X.Point k) (ie : Idem e)
    (l : X.le k i e (e*y*e)) (r : X.le k i (e*y*e) e) : X.le k (i+1) e (e*y*e) := by
  let u := X.rep e
  let v := X.rep y
  have b : X.ev k (u++v++u) = e*y*e := by rw [cat,cat]; unfold u v; rw [onto,onto]
  have p := l
  have t := r
  rw [← b,← X.onto e] at p t ⊢
  have same : X.ev k (u++u) = X.ev k u := by rw [cat]; unfold u; rw [onto]; exact ie
  exact (X.le_ev k _ u _).mpr (Words.insert X.basis
    ⟨X.eq_rel same.symm _,X.eq_rel same _⟩ ⟨(X.le_ev _ _ _ _).mp p,(X.le_ev _ _ _ _).mp t⟩)

theorem projects {k m} (km : k ≤ m) (i) (x y : X.Point m) (l : X.le m i x y) :
    X.le k i (X.proj k m x) (X.proj k m y) :=
  (X.le_ev k i _ _).mpr ((series X.basis i).down (show k+2 ≤ m+2 by omega) l)

variable [Finite A] [Finite M]

def order (h k : Nat) : Order (X.Point k) (X.Point 0) where
  img := X.proj 0 k
  mul x y := (X.proj_ev (Nat.zero_le k) (X.rep x ++ X.rep y)).trans (X.cat 0 _ _)
  le := X.le k
  refl := X.all_le k
  trans i _ _ _ a b := ((series X.basis i).law _).trans a b
  compat _ := X.compat
  lower _ _ _ _ lt g := (Words.lower lt (show rel X.η _ _ _ _ from g)).2
  depth := h
  insert j hj v y l := by
    obtain ⟨n,g⟩ := finiteIdem (enum (X.Point k)) mem_enum v
    exact ⟨n+1,n,n,contextual (X.le k) h (X.all_le k) (fun _ => X.compat)
      (fun _ _ g => Eq.symm (show X.η _ = X.η _ from g))
      (fun j _ _ _ g => (Words.lower (Nat.lt_succ_self j)
        (show rel X.η (j+1) _ _ _ from g)).1)
      (fun i _ => X.localInsertion k i) j hj v y l n g⟩

def quotient (h k : Nat) : QuotientData (X.Point 0) (List A) where
  U := X.Point k
  sem := X.sem k
  ord := X.order h k
  points := enum _
  complete := mem_enum
  unique := nodup_enum _
  eval := X.ev k
  rep := X.rep
  onto := X.onto

variable (a : A)
include a in
theorem large (k) : k < 2^(enum (X.Point k)).length := by
  let f := fun i : Fin (k+1) => X.ev k (List.replicate i.val a)
  have inject : Function.Injective f := by
    intro i j e
    have l := X.length e (by simp; omega)
    have r := X.length e.symm (by simp; omega)
    exact Fin.ext (by simp only [List.length_replicate] at l r; omega)
  let r (i : Fin (k+1)) : Fin (enum (X.Point k)).length :=
    ⟨Pool.index _ (f i),Pool.index_lt (mem_enum _)⟩
  have inj : Function.Injective r := fun i j e => inject
    (Pool.index_inj (mem_enum _) (mem_enum _) (congrArg Fin.val e))
  have g := Nat.card_le_card_of_injective r inj
  rw [Nat.card_fin,Nat.card_fin] at g
  exact Nat.lt_trans (Nat.lt_of_succ_le g) Nat.lt_two_pow_self

def system (h : Nat) : System (X.Point 0) (List A) where
  seq := X.quotient h
  values := enum _
  all := mem_enum
  first := X.ev 0 []
  image := X.ev 0
  images k := X.proj_ev (Nat.zero_le k)
  δ x := X.η (X.rep x)
  zero k _ x y := by
    change X.η (X.rep x) = X.η (X.rep y) ↔
      X.η (X.rep (X.ev 0 (X.rep x))) = X.η (X.rep (X.ev 0 (X.rep y)))
    rw [X.read (X.repr 0 _).color,X.read (X.repr 0 _).color]
  proj := X.proj
  comm _ _ _ := X.proj_ev
  mul k _ _ km u v := X.proj_ev km (X.rep u ++ X.rep v) |>.trans (X.cat k _ _)
  le _ _ _ := X.projects
  size k _ := X.large a k

theorem nested (h) : (X.system a h).Nested h := by
  intro k _ i j _ ij _ x y e
  have p := Words.lower ij (show rel X.η j (k+2) (X.rep x) (X.rep y) from e)
  exact ⟨p.2,p.1⟩

#print axioms system
end
end Direct.Words.Input
