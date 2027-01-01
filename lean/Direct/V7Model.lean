import V7Mixed

/-! # Finite trees with arbitrary changes of grade

The two labels on an incoming edge specify its grade and whether it asks
for agreement. The root has no incoming edge and ignores these fields.
-/
namespace Direct.Mixed
open Graded
set_option autoImplicit false
variable {M D X Y : Type} {h : Nat}

abbrev Tree (D : Type) := Rose (Nat × Bool × D)

def Valid (h : Nat) : Tree D → Prop
  | .node _ cs => ∀ t ∈ cs, t.root.1 ∈ low h ∧ Valid h t

structure Model (X D : Type) where
  col : X → D
  le : Nat → X → X → Prop

namespace Model
variable {A : Model X D} {B : Model Y D} {x : X} {y : Y} {t : Tree D}

def Real (A : Model X D) (x : X) : Tree D → Prop
  | .node c cs => A.col x = c.2.2 ∧ ∀ t ∈ cs, ∃ a,
      A.le t.root.1 x a ∧ (t.root.2.1 = true → A.le t.root.1 a x) ∧ Real A a t

def Accepts (A : Model X D) (t : Tree D) := ∃ x, A.Real x t

structure Simulation (A : Model X D) (B : Model Y D) (h : Nat) (R : X → Y → Prop) : Prop where
  color : ∀ x y, R x y → B.col y = A.col x
  step : ∀ x y, R x y → ∀ i ∈ low h, ∀ a, A.le i x a →
    ∃ b, B.le i y b ∧ (A.le i a x → B.le i b y) ∧ R a b

variable {R : X → Y → Prop}

theorem Simulation.tree (r : Simulation A B h R) {t : Tree D} {x : X} {y : Y}
    (v : Valid h t) (m : R x y) (a : A.Real x t) : B.Real y t := by
  cases t with
  | node c cs =>
    rw [Valid] at v
    rw [Real] at a ⊢
    refine ⟨(r.color _ _ m).trans a.1,?_⟩
    intro u l
    obtain ⟨z,e,q,g⟩ := a.2 u l
    obtain ⟨b,yb,by',p⟩ := r.step _ _ m _ (v _ l).1 _ e
    exact ⟨b,yb,fun s => by' (q s),r.tree (v _ l).2 p g⟩
termination_by sizeOf t
decreasing_by
  have lt := List.sizeOf_lt_of_mem l
  simp_wf; subst_vars; try simp only [Rose.node.sizeOf_spec]
  omega

theorem Simulation.accepts (r : Simulation A B h R) (all : ∀ x, ∃ y, R x y)
    (v : Valid h t) (a : A.Accepts t) : B.Accepts t := by
  obtain ⟨x,g⟩ := a
  obtain ⟨y,e⟩ := all x
  exact ⟨y,r.tree v e g⟩

theorem hom (f : X → Y) (c : ∀ x, B.col (f x) = A.col x)
    (e : ∀ i ∈ low h, ∀ x z, A.le i x z → B.le i (f x) (f z))
    (v : Valid h t) (a : A.Accepts t) : B.Accepts t := by
  have r : Simulation A B h (fun x y => f x = y) :=
    ⟨by rintro x _ rfl; exact c x,by
      rintro x _ rfl i m z l
      exact ⟨_,e i m _ _ l,e i m _ _,rfl⟩⟩
  exact r.accepts (fun x => ⟨_,rfl⟩) v a

end Model

def ofFrame (F : Frame X M) (f : M → D) : Model X D :=
  ⟨f ∘ F.img,F.le⟩

theorem simulation {F : Frame X M} {G : Frame Y M} (rf : F.Refines h) (rg : G.Refines h)
    (f : M → D) : (ofFrame F f).Simulation (ofFrame G f) h (F.Sim G h) :=
  ⟨fun _ _ m => congrArg f m.1,fun _ _ m _ hi _ l => m.step rf rg hi l⟩

theorem mixed {F : Frame X M} {G : Frame Y M} [Nonempty Y]
    (pos : 1 ≤ h) (rf : F.Refines h) (rg : G.Refines h)
    (solve : ∀ x t, Good h 1 t → F.Supports x t → ∃ y, G.Supports y t)
    (f : M → D) (x : X) : ∃ y, ∀ t, Valid h t → (ofFrame F f).Real x t →
        (ofFrame G f).Real y t := by
  obtain ⟨y,r⟩ := Frame.free pos rg (solve x)
  exact ⟨y,fun _ g a => (simulation rf rg f).tree g r a⟩

#print axioms mixed
end Direct.Mixed
