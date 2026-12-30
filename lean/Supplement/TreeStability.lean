import StableAF
import TreeLayer
import TreeJoin
import V6Quotient

/-! # The non-effective transfer argument of Section 1.5

The matching relation preserves support in every target. Compare the
maximal same-grade part by the weak tree theorem, and the higher-grade
children as a finite family. No certificate, multiplication or joint
labels are needed for the abstract assertion.
-/
namespace Direct.Graded.Stability
set_option autoImplicit false
variable {M : Type}

private theorem pull {A B : Type} (f : A → B) {R : B → B → Prop} (p : AF R) :
    AF (fun a b => R (f a) (f b)) :=
  fun s => p (fun n => f (s n))

private theorem gradeBounds {h i : Nat} {s : Concrete M} (g : Good h i s) :
    1 ≤ i ∧ i ≤ h := by
  cases s
  rw [Good] at g
  exact ⟨g.2.1,g.2.2.1⟩

variable (colors : List M) (full : ∀ a, a ∈ colors)
include full

private theorem labels {R : Concrete M → Concrete M → Prop} (a : AF R) :
    AF (fun s t : M × List (Concrete M) =>
      s.1 = t.1 ∧ FamilyMatch R s.2 t.2) :=
  combine (pull Prod.fst (eq_AF colors full)) (pull Prod.snd (families a))

/-- Descend from the greatest grade. At step i+1, the root either
has that grade or already belongs to the higher part. -/
theorem matchAF (h i : Nat) : AF (Match (M := M) h i) := by
  by_cases lt : i < h
  · have higher := matchAF h (i+1)
    have same := pull (layer (M := M) (i+1)) (Rose.kruskal (labels colors full higher))
    let flag := fun s : Concrete M => decide (s.root.grade = i+1)
    have split := pull flag (eq_AF [false,true] (by intro a; cases a <;> simp))
    intro seq
    obtain ⟨a,b,ab,eq,hi,em⟩ := combine split (combine higher same) seq
    refine ⟨a,b,ab,?_⟩
    intro va vb X F x st
    have test : (seq a).root.grade = i+1 ↔ (seq b).root.grade = i+1 := by
      simpa only [flag,decide_eq_true_iff] using
        (show flag (seq a) = true ↔ flag (seq b) = true by rw [eq])
    obtain ⟨la,ga⟩ := va
    obtain ⟨lb,gb⟩ := vb
    by_cases aa : (seq a).root.grade = i+1
    · have bb := test.mp aa
      rw [aa] at ga
      rw [bb] at gb
      exact layer_sound ga gb em F x st
    · have bb := mt test.mpr aa
      exact hi ⟨by omega,ga⟩ ⟨by omega,gb⟩ F x st
  · intro seq
    refine ⟨0,1,Nat.zero_lt_one,?_⟩
    intro va
    have bound := (gradeBounds va.2).2
    exact (lt (Nat.lt_of_lt_of_le va.1 bound)).elim
termination_by h-i
decreasing_by omega

abbrev Root (M : Type) (h : Nat) := {t : Concrete M // Frame.RootTree h t}

def rootMatch {h : Nat} (s t : Root M h) :=
  s.val.root.image = t.val.root.image ∧ FamilyMatch (Match h 0) s.val.sons t.val.sons

theorem rootAF (h : Nat) : AF (rootMatch (M := M) (h := h)) :=
  pull (fun t : Root M h => (t.val.root.image,t.val.sons))
    (labels colors full (matchAF colors full h 0))

omit full in
theorem downward {X : Type} (F : Frame X M) {h : Nat} {s t : Root M h}
    (m : rootMatch s t) (x : X) (r : F.Real x t.val) : F.Real x s.val := by
  obtain ⟨img,children⟩ := F.atRoot.mp r
  refine F.atRoot.mpr ⟨img.trans m.1.symm,?_⟩
  intro u mem
  obtain ⟨v,mv,d⟩ := m.2 u mem
  have a := s.property.2 u mem
  have b := t.property.2 v mv
  exact d ⟨(gradeBounds a).1,a⟩ ⟨(gradeBounds b).1,b⟩ F x (children v mv)

/-- Existence in Section 1.5 under projection of realized trees alone. -/
theorem abstractTransfer {U : Nat → Type} (F : ∀ k, Frame (U k) M) (h : Nat)
    (proj : ∀ k l, 1 ≤ k → k ≤ l → ∀ t, Frame.RootTree h t →
      (∃ x, (F l).Real x t) → ∃ x, (F k).Real x t) :
    ∃ p, 1 ≤ p ∧ ∀ u, ∀ k, 1 ≤ k → ∃ y,
      (F k).img y = (F p).img u ∧
      (∀ t, Frame.RootTree h t → (F p).Real u t → (F k).Real y t) ∧
      ∀ i ∈ low h, (F p).Covers (F k) h i u y := by
  let P := fun k (t : Root M h) => ∃ x, (F k).Real x t.val
  have down : ∀ k s t, rootMatch s t → P k t → P k s := by
    rintro k s t m ⟨x,r⟩
    exact ⟨x,downward (F k) m x r⟩
  obtain ⟨p,hp,all⟩ := stabilize _ (rootAF colors full h) P down
    (fun k l hk kl t => proj k l hk kl t.val t.property)
  refine ⟨p,hp,?_⟩
  intro u k hk
  exact joinRoot (F p) (F k) h (fun t ht => all k hk ⟨t,ht⟩) u

end Direct.Graded.Stability

namespace Direct.Limits.System
open Graded
set_option autoImplicit false
variable {M W : Type} [TCS178.Sem M]

/-- The non-effective argument on the very same quotients used by the
certificate search. There is no termination criterion in this proof. -/
theorem byStability (S : System M W) (h : Nat) :
    ∃ p, 1 ≤ p ∧ ∀ u, ∀ k, 1 ≤ k → ∃ y,
      (S.seq k).frame.img y = (S.seq p).frame.img u ∧
      (∀ t, Frame.RootTree h t → (S.seq p).frame.Real u t → (S.seq k).frame.Real y t) ∧
      ∀ i ∈ low h, (S.seq p).frame.Covers (S.seq k).frame h i u y := by
  apply Stability.abstractTransfer S.values S.all (fun k => (S.seq k).frame) h
  rintro k l hk kl t _ ⟨x,g⟩
  exact ⟨S.proj k l x, ((S.seq k).real_iff _ _).mpr
    (S.projectReal hk kl (((S.seq l).real_iff _ _).mp g))⟩

#print axioms Graded.Stability.matchAF
#print axioms Graded.Stability.abstractTransfer
#print axioms byStability
end Direct.Limits.System
