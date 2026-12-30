import DirectFinite
namespace Direct
set_option autoImplicit false
namespace View
variable {X Y L : Type} {S : View X L} {T : View Y L}
theorem transport {m k : Nat} (f : X → Y)
    (le : ∀ x y, S.le m x y → T.le k (f x) (f y))
    (sup : ∀ x l, S.sup m x l → T.sup k (f x) l)
    {t : Diagram L} {x} (h : S.Real m x t) : T.Real k (f x) t := by
  cases t with
  | node a ts =>
    rw [Real] at h ⊢
    obtain ⟨y,xy,slots,cs⟩ := h
    refine ⟨f y,le _ _ xy,?_,fun u hu => transport f le sup (cs u hu)⟩
    intro l hl
    obtain ⟨z,⟨yz,zy⟩,p⟩ := slots l hl
    exact ⟨f z,⟨le _ _ yz,le _ _ zy⟩,sup z _ p⟩
termination_by sizeOf t
decreasing_by
  have lt := List.sizeOf_lt_of_mem hu
  simp_wf; subst_vars; try simp only [Rose.node.sizeOf_spec]
  omega
end View

namespace Limits.Stage
variable {M X Y : Type} [TCS178.Sem M] [TCS178.Sem X] [TCS178.Sem Y]
  {B : Limits} {m k : Nat} {α : X → M} {β : Y → M}

structure Projection (S : Stage B m α) (T : Stage B k β) (f : X → Y) : Prop where
  order : k ≤ m
  mul : ∀ x y, f (x*y) = f x * f y
  im : ∀ x, β (f x) = α x
  le : ∀ i x y, (S.V i).le m x y → (T.V i).le k (f x) (f y)
  sup : ∀ i x l, (S.V i).sup m x l → (T.V i).sup k (f x) l

variable {S : Stage B m α} {T : Stage B k β} {f : X → Y}
  {P : List M} (yes : ∀ x, x ∈ P) (unused : ∀ i n, B.h < i → B.alphabet i n = 0)

def Projection.map (p : Projection S T f) : TCS178.Project (data S.laws) (data T.laws) where
  map := f
  mul := p.mul
  diag x i n := by
    change B.diag _ _ (α x) = B.diag _ _ (β (f x))
    rw [p.im]
  lift _ _ _ := rfl
  truth x i n t h :=
    ⟨h.1,View.transport f (p.le i) (p.sup i) h.2⟩

include yes unused in
theorem Projection.cover (p : Projection S T f) {n x b}
    (h : Joint S.laws n x b) :
    ∃ c, Joint T.laws n (f x) c ∧ TCS178.Below b c :=
  TCS178.projectCover p.map (T.periodic yes unused) h

include yes unused in
theorem Projection.extend (p : Projection S T f) :
    Projection S.next T.next f where
  order := p.order
  mul := p.mul
  im := p.im
  le := p.le
  sup := by
    intro i x l a n hl
    obtain ⟨im,old,b,jb,inc⟩ := a n hl
    obtain ⟨c,jc,bc⟩ := p.cover yes unused jb
    exact ⟨im.trans (p.im _).symm,
      fun j t ht => View.transport f (p.le j) (p.sup j) (old j t ht),c,jc,
      fun j le t ht => bc j t (inc j (Nat.le_trans le p.order) t ht)⟩

variable (α : X → M) (β : Y → M) (hα : ∀ x y, α (x*y) = α x * α y)
    (hβ : ∀ x y, β (x*y) = β x * β y)
    (V : Nat → View X (Letter M)) (W : Nat → View Y (Letter M))
    (vm : ∀ i u v w t, (V i).le m u v → (V i).le m w t → (V i).le m (u*w) (v*t))
    (wm : ∀ i u v w t, (W i).le k u v → (W i).le k w t → (W i).le k (u*w) (v*t))
    (km : k ≤ m) (mul : ∀ x y, f (x*y) = f x * f y)
    (im : ∀ x, β (f x) = α x)
    (le : ∀ i x y, (V i).le m x y → (W i).le k (f x) (f y))

include yes unused km mul im le in
theorem projectModel :
    Projection (model B m α hα V vm) (model B k β hβ W wm) f := by
  have go (d : Nat) : Projection (build B m α hα V vm d) (build B k β hβ W wm d) f := by
    induction d with
    | zero => exact ⟨km,mul,im,le,fun _ _ _ _ => trivial⟩
    | succ d ih => exact ih.extend yes unused
  exact go B.h

end Limits.Stage
end Direct
