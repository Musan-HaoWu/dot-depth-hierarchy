import DirectDiagonal
namespace Direct
open Shape
set_option autoImplicit false
variable {X L M : Type}

namespace View
variable (V : View X L)

theorem constant (k : Nat) (u : X) (t : Diagram L)
    (h : t.All (Every (V.sup k u))) : V.Real k u t := by
  cases t with
  | node a ts =>
    rw [Rose.All] at h
    rw [Real]
    exact ⟨u,V.refl _ _,fun l hl => ⟨u,⟨V.refl _ _,V.refl _ _⟩,h.1 l hl⟩,
      fun v hv => constant k u v (h.2 _ hv)⟩
termination_by sizeOf t
decreasing_by
  have lt := List.sizeOf_lt_of_mem hv
  simp_wf; subst_vars; try simp only [Rose.node.sizeOf_spec]
  omega

theorem copy (k : Nat) {r : L → L → Prop} {P Q : L → Prop}
    (supply : ∀ l b, P l → Q b → r l b → ∀ x, V.sup k x b → V.sup k x l)
    {t u : Diagram L} (m : Maps (Copy r) t u)
    (ht : t.All (Every P)) (hu : u.All (Every Q))
    (x : X) (e : V.Real k x u) : V.Real k x t := by
  induction m generalizing x with
  | dive mem _ ih =>
    rw [Rose.All] at hu
    rw [Real] at e
    obtain ⟨y,xy,_,cs⟩ := e
    exact V.reanchor xy (ih ht (hu.2 _ mem) y (cs _ mem))
  | root cp _ ih =>
    rw [Rose.All] at ht hu
    rw [Real] at e ⊢
    obtain ⟨y,xy,l,cs⟩ := e
    refine ⟨y,xy,?_,?_⟩
    · intro a ha
      obtain ⟨b,hb,f⟩ := cp a ha
      obtain ⟨z,yz,p⟩ := l b hb
      exact ⟨z,yz,supply a b (ht.1 _ ha) (hu.1 _ hb) f _ p⟩
    · intro a ha
      exact ih a ha (ht.2 _ ha) ((Rose.All.eq_1 ..).mpr hu) y
        ((Real.eq_1 ..).mpr ⟨y,V.refl _ _,l,cs⟩)

theorem times [TCS178.Sem X] (k : Nat) {z : Op L}
    (mono : ∀ u v w t, V.le k u v → V.le k w t → V.le k (u*w) (v*t))
    (prod : ∀ a b c, z a b c → ∀ x y, V.sup k x a → V.sup k y b → V.sup k (x*y) c)
    {a b c : Diagram L} (e : Tree (Zip z) a b c)
    (x y : X) (ha : V.Real k x a) (hb : V.Real k y b) : V.Real k (x*y) c := by
  cases e with
  | node l cs =>
    rw [Real] at ha hb ⊢
    obtain ⟨u,xu,lu,cu⟩ := ha
    obtain ⟨v,yv,lv,cv⟩ := hb
    refine ⟨u*v,mono _ _ _ _ xu yv,?_,?_⟩
    · intro t ht
      obtain ⟨p,hp,q,hq,w⟩ := unzip l _ ht
      obtain ⟨a,⟨ua,au⟩,pa⟩ := lu _ hp
      obtain ⟨b,⟨vb,bv⟩,qb⟩ := lv _ hq
      exact ⟨a*b,⟨mono _ _ _ _ ua vb,mono _ _ _ _ au bv⟩,prod _ _ _ w _ _ pa qb⟩
    · intro t ht
      obtain ⟨p,hp,q,hq,w⟩ := unzip cs.zip _ ht
      exact times k mono prod w u v (cu _ hp) (cv _ hq)
termination_by sizeOf c
decreasing_by
  have lt := List.sizeOf_lt_of_mem ht
  simp_wf; subst_vars; try simp only [Rose.node.sizeOf_spec]
  omega
end View

theorem all_imp {P Q : L → Prop} (t : Rose L)
    (h : t.All P) (f : ∀ l, P l → Q l) : t.All Q := by
  cases t with
  | node a ts =>
    rw [Rose.All] at h ⊢
    exact ⟨f a h.1,fun u hu => all_imp u (h.2 u hu) f⟩
termination_by sizeOf t
decreasing_by
  have lt := List.sizeOf_lt_of_mem hu
  simp_wf; subst_vars; try simp only [Rose.node.sizeOf_spec]
  omega

namespace Limits
variable [TCS178.Sem X] [TCS178.Sem M] {B : Limits}
def truth (B : Limits) (V : Nat → View X (Letter M))
    (k : Nat) (x : X) (i n : Nat) : Bag M B.h :=
  ⟨fun t => B.fits i n t ∧ (V i).Real k x t⟩

/-- The three letter-level obligations. Realizations of entire diagrams are
derived by walking the actual trees. The middle set is never guessed. -/
structure Slots (B : Limits) (V : Nat → View X (Letter M)) (k : Nat)
    (α : X → M) : Prop where
  hom : ∀ x y, α (x*y) = α x * α y
  mono : ∀ i u v w t, (V i).le k u v → (V i).le k w t → (V i).le k (u*w) (v*t)
  const : ∀ i x l, single (α x) B.h l → (V i).sup k x l
  prod : ∀ i a b c, Letter.mul B.h a b c → ∀ x y,
      (V i).sup k x a → (V i).sup k y b → (V i).sup k (x*y) c
  trunc : ∀ i d a b, B.legal B.h i (d+1) a → B.legal B.h i d b →
    Letter.cmp (min · d) B.h a b → ∀ x, (V i).sup k x b → (V i).sup k x a

variable {V : Nat → View X (Letter M)} {k : Nat} {α : X → M}

def data (s : B.Slots V k α) : TCS178.Data X Nat (Bag M B.h) where
  diag x i n := B.diag i n (α x)
  truth := B.truth V k
  lift i d := Bag.lift (B.fits i (d+1)) d
  diagMul x y i n := by rw [s.hom,B.diagMul]
  diagTrue x i n := by
    rintro t ⟨ft,st⟩
    exact ⟨ft,(V i).constant k x t (all_imp t st
      (fun _ u l m => s.const i x l (u _ m)))⟩
  truthMul x y i n := by
    rintro t ⟨a,b,z,⟨fa,ha⟩,_,hb⟩
    exact ⟨(B.shape _ _ z).1.mp fa,(V i).times k (s.mono i) (s.prod i) z x y ha hb⟩
  liftTrue x i d := by
    rintro t ⟨ft,u,⟨fu,hu⟩,m⟩
    exact ⟨ft,(V i).copy k (s.trunc i d) m
      (all_imp _ ft.2 (fun _ h => h.2)) (all_imp _ fu.2 (fun _ h => h.2)) x hu⟩
  liftMono i d := Bag.liftMono _ _
  liftMul i d := B.lift_product i d

/-- Only the deterministic full expansion rule appears in this relation. -/
def Joint (s : B.Slots V k α) := TCS178.Joint (data s)

theorem true_label (s : B.Slots V k α) {n x f} (h : Joint s n x f) (i : Nat)
    (t : Dia M) (m : (f i).mem t) : B.fits i (n i) t ∧ (V i).Real k x t :=
  TCS178.jointTrue h i t m

theorem full (s : B.Slots V k α) {n x f} (h : Joint s n x f)
    (ix : TCS178.Idem x) (fi : ∀ i, TCS178.Idem (f i)) (j : Nat) :
    let l := Bag.lift (B.fits j (n j+1)) (n j) (f j)
    let q := B.truth V k x j (n j+1)
    Joint s (TCS178.inc n j) x (TCS178.put f j (l*q*l)) ∧
      l ≤ l*q*l ∧ TCS178.Idem (l*q*l) :=
  ⟨.expand j h ix fi,TCS178.jointAbsorb h ix fi j⟩
end Limits
#print axioms Limits.full
#print axioms Limits.true_label
end Direct
