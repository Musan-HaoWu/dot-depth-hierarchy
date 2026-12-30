import V6Single
import DirectCriterion
/-! Simultaneous transfer through a single grade-one expansion.
    The input point can be taken at p_h itself. -/
namespace Direct.Limits
open Graded Shape
set_option autoImplicit false
variable {M W : Type} [TCS178.Sem M] {B : Limits}

namespace System
variable (S : System M W)

/-- A finite system in the paper has the forward comparison as well as
    Order.lower, which supplies the reverse one. -/
def Nested (h : Nat) :=
  ∀ k, 1 ≤ k → (S.seq k).frame.Refines h

theorem projectReal {p q : Nat} (hp : 1 ≤ p) (pq : p ≤ q)
    {x : (S.seq q).U} {t : Concrete M} (e : (S.seq q).ord.Real x t) :
    (S.seq p).ord.Real (S.proj p q x) t := by
  cases t with
  | node v cs =>
    rw [Order.Real] at e ⊢
    refine ⟨(S.preserves _ _ hp pq _).trans e.1,?_⟩
    intro t mt
    obtain ⟨y,xy,ry⟩ := e.2 t mt
    exact ⟨_,S.le _ _ hp pq _ _ _ xy,projectReal hp pq ry⟩
termination_by sizeOf t
decreasing_by
  have lt := List.sizeOf_lt_of_mem mt
  simp_wf; subst_vars; try simp only [Rose.node.sizeOf_spec]
  omega

theorem projectSupport {p q : Nat} (hp : 1 ≤ p) (pq : p ≤ q)
    {x : (S.seq q).U} {t : Concrete M} (e : (S.seq q).ord.Supports x t) :
    (S.seq p).ord.Supports (S.proj p q x) t := by
  obtain ⟨y,xy,ry⟩ := e
  exact ⟨_,S.le _ _ hp pq _ _ _ xy,S.projectReal hp pq ry⟩

/-- All four properties use the very same y. The last two quantify
    over the whole family of trees and the whole class image. -/
def Common (h q k : Nat) (x : (S.seq q).U) (y : (S.seq k).U) :=
  (S.seq k).ord.img y = (S.seq q).ord.img x ∧
  (∀ t, Frame.RootTree h t → (S.seq q).ord.Real x t → (S.seq k).ord.Real y t) ∧
  ∀ i ∈ low h,
    (∀ t, Good h i t → (S.seq q).ord.Supports x t → (S.seq k).ord.Supports y t) ∧
    ∀ a, S.Img i q x a → S.Img i k y a

variable (b : B.Exact M) (pos : 1 ≤ B.h)
  (depth : ∀ k, 1 ≤ k → B.h ≤ (S.seq k).ord.depth)
  (ref : S.Nested B.h) {p : Params} (c : (S.levels b).assemble.Certificate p)
include pos depth ref c

/-- Theorem 5.12. Only one grade-one child is needed for the finite
    realization theorem, independent of how many grades are present. -/
theorem jointRoot (k : Nat) (hk : 1 ≤ k) (x : (S.seq (p B.h)).U) :
    ∃ y, S.Common B.h (p B.h) k x y := by
  let P := S.seq (p B.h)
  let Q := S.seq k
  let _ : Nonempty Q.U := ⟨Q.eval (P.rep x)⟩
  have answer (t : Concrete M) (g : Good B.h 1 t) (w : P.frame.Supports x t) :
      ∃ y, Q.frame.Supports y t := by
    obtain ⟨y,r⟩ := S.singleTest b pos c k hk (depth k hk) x t g ((P.supports_iff x t).mp w)
    exact ⟨y,(Q.supports_iff _ _).mpr r⟩
  obtain ⟨y,im,root,f⟩ := P.frame.singleRoot Q.frame pos (ref k hk) x answer
  refine ⟨y,im,fun t g r => (Q.real_iff _ _).mp (root t g ((P.real_iff _ _).mpr r)),?_⟩
  intro i hi
  obtain ⟨sim,pal⟩ := f i hi
  refine ⟨fun t g r => (Q.supports_iff _ _).mp
    (sim t g ((P.supports_iff _ _).mpr r)),?_⟩
  rintro a ⟨z,xz,zx,iz⟩
  obtain ⟨w,yw,wy,iw⟩ := pal z xz zx
  exact ⟨w,yw,wy,iw.trans iz⟩

theorem commonAbove {q : Nat} (pq : p B.h ≤ q) (k : Nat) (hk : 1 ≤ k)
    (x : (S.seq q).U) : ∃ y, S.Common B.h q k x y := by
  have hp := (c.1 B.h (low_mem.mpr ⟨pos,Nat.le_refl _⟩)).1
  obtain ⟨y,im,r,m⟩ := S.jointRoot b pos depth ref c k hk (S.proj (p B.h) q x)
  refine ⟨y,im.trans (S.preserves _ _ hp pq x),fun t g a => r t g (S.projectReal hp pq a),?_⟩
  intro i hi
  refine ⟨fun t g a => (m i hi).1 t g (S.projectSupport hp pq a),?_⟩
  rintro a ⟨z,xz,zx,iz⟩
  exact (m i hi).2 a ⟨_,S.le _ _ hp pq i _ _ xz,S.le _ _ hp pq i _ _ zx,
    (S.preserves _ _ hp pq z).trans iz⟩

/-- Corollary 5.13. Neither the vector nor any nested number is bounded
    by the certificate here. The target need only support the readings. -/
theorem allReadings {q : Nat} (pq : p B.h ≤ q) (k : Nat) (hk : 1 ≤ k)
    (x : (S.seq q).U) :
    ∃ y, S.Common B.h q k x y ∧
      ∀ n f, Joint (((S.seq q).level B q).stage.laws) n x f →
        ∀ i ∈ low B.h, ∀ d, (f i).mem d →
          ∀ t : Concrete M, t.root.grade = i → Read t d → (S.seq k).ord.Supports y t := by
  obtain ⟨y,g⟩ := S.commonAbove b pos depth ref c pq k hk x
  refine ⟨y,g,?_⟩
  intro n f j i hi d mem t gr rd
  obtain ⟨good,w⟩ := (S.seq q).jointRead B q j hi mem gr rd
  exact (g.2.2 i hi).1 t good w

/-- The downsets of class images agree simultaneously at all positive
    grades, starting at the last reference precision (Corollary 9.3). -/
theorem allLevels :
    1 ≤ p B.h ∧ ∀ i ∈ low B.h,
    S.Transfers i (p B.h) ∧
    (∀ q, p B.h ≤ q → S.InFamily i q = S.InFamily i (p B.h)) ∧
    ∀ F, (∃ q, 1 ≤ q ∧ S.Decided i q F) ↔ S.Pure i (p B.h) F := by
  have hp := (c.1 B.h (low_mem.mpr ⟨pos,Nat.le_refl _⟩)).1
  refine ⟨hp,?_⟩
  intro i hi
  have tr : S.Transfers i (p B.h) := by
    intro k hk x
    obtain ⟨y,m⟩ := S.jointRoot b pos depth ref c k hk x
    exact ⟨y,(m.2.2 i hi).2⟩
  exact ⟨tr,fun _ a => S.stable hp tr a,S.criterion hp tr⟩

/-- The same target point supports each annotated reading and realizes the
entire template underlying each diagram, simultaneously for all vectors. -/
theorem allTemplates {q : Nat} (pq : p B.h ≤ q) (k : Nat) (hk : 1 ≤ k)
    (x : (S.seq q).U) :
    ∃ y, S.Common B.h q k x y ∧
      ∀ n f, Joint (((S.seq q).level B q).stage.laws) n x f →
        ∀ i ∈ low B.h, ∀ d, (f i).mem d →
          (S.seq k).frame.Models y (B.erase i d) ∧
            ∀ t : Concrete M, t.root.grade = i → Read t d → (S.seq k).ord.Supports y t := by
  obtain ⟨y,g,all⟩ := S.allReadings b pos depth ref c pq k hk x
  refine ⟨y,g,?_⟩
  intro n f j i hi d mem
  refine ⟨?_,all n f j i hi d mem⟩
  obtain ⟨fit,real⟩ := true_label _ j i d mem
  have wf := erase_wf (n := n i) hi fit.2
  have m := (S.seq q).eraseTrue B q (n := n i) hi (all_imp _ fit.2 (fun _ a => a.2)) real
  apply ((S.seq k).frame.readings_iff wf y).mpr
  intro t read
  have good := read.good wf
  rw [erase_grade] at good
  exact ((S.seq k).supports_iff _ _).mpr ((g.2.2 i hi).1 t good
      (((S.seq q).supports_iff _ _).mp (m.supports wf read)))

#print axioms allTemplates
#print axioms jointRoot
#print axioms allReadings
#print axioms allLevels
end System
end Direct.Limits
