import ParityDFA
import ParityPowers
import ParityStage
import V6Erase

/-! # The change of observation bound in the unary word quotient

The test quotient distinguishes more than the three colors of the
example. Keep its actual grade relations and project the colors through
the parity action with a separate value for the empty word.
-/
open LanguageBase.Generation LanguageBase.Generation.Ordinary
open LanguageBase.Generation.Effective
namespace DirectTests.Finite.ParityDFA
open Precision Quotients Direct Direct.Limits Direct.Graded Shape
open Direct.Limits.ParityStage
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
attribute [local instance] asSem

variable (k : ℕ)

def image (u : (quotient x k).M) : Color :=
  col (reprWord (quotient x k) u)

theorem image_word (w : Word x.1) : image k (β x k w) = col w :=
  ParityDFA.refine _ _ (finer x (Nat.zero_le k) _ _ (repr_eq _ _))

theorem image_mul (u v : (quotient x k).M) :
    image k (u*v) = image k u * image k v := by
  obtain ⟨s,rfl⟩ := (quotient x k).onto u
  obtain ⟨t,rfl⟩ := (quotient x k).onto v
  change image k (β x k s * β x k t) = image k (β x k s) * image k (β x k t)
  rw [← map_mul,image_word,image_word,image_word,col_mul]

def source : QuotientData Color (Word x.1) where
  U := (quotient x k).M
  sem := asSem _
  ord := {
    img := image k
    mul := image_mul k
    le := (order x k).le
    refl := (order x k).refl
    trans := (order x k).trans
    compat := (order x k).compat
    lower := (order x k).lower
    depth := (order x k).depth
    insert := (order x k).insert }
  points := enum _
  complete := enumAll
  unique := Finset.nodup_toList _
  eval := β x k
  rep := reprWord (quotient x k)
  onto := repr_eq (quotient x k)

def lvl (B : Limits) := (source k).level B k

/-- All sizes used in the example are the exact counts in Section 4. -/
theorem sizes : ∃ B : Limits, B.h = 2 ∧ B.Exact Color :=
  counts (P := [.unit, .even, .odd]) (by intro s; cases s <;> simp) 2

private theorem capacity {B : Limits} (h : B.h = 2) (p : B.Exact Color) (r : ℕ) :
    1 ≤ B.cap 2 r := by
  have two : 2 ∈ low B.h := low_mem.mpr ⟨by decide,by omega⟩
  obtain ⟨l,c,z⟩ := (p.active 2 two r).1
  have pos := List.length_pos_of_mem ((c.full _).mpr (atomic e 2 two r))
  rw [cap,← z]
  exact Nat.mul_pos (Nat.succ_pos _) pos

def m := (Nat.card (quotient x k).M).factorial
def v := β x k (a ^ m k)
def y := β x k (a ^ (m k + 1))

theorem y_eq : y k = v k * β x k a := by
  rw [y,v,pow_succ,map_mul]

/-- At every positive precision the semantic request holds. The zero
coordinate forbids all suppliers. One full expansion gives a supplier
at the very same point with bound one. -/
theorem strictAt {B : Limits} (hh : B.h = 2) (p : B.Exact Color) (hk : 1 ≤ k) :
    image k (v k) = e ∧ image k (y k) = o ∧
    ((lvl k B).stage.V 2).Real k (y k) (D e) ∧
    ¬ ((lvl k B).stage.V 1).sup k (y k) (request e o 0) ∧
    ((lvl k B).stage.V 1).sup k (y k) (request e o 1) ∧
    ∀ z, ¬ ((lvl k B).stage.V 1).Real k z (.node [request e o 0] []) := by
  let b := β x k a
  obtain ⟨ne,eo,oe,oo⟩ := colors
  have ib : image k b = o := (image_word k a).trans col_a
  have adj := ParityPowers.adjacent x rfl a k hk (image k) (image_mul k)
    (by change image k b ≠ image k b * image k b; rw [ib,oo]; exact ne)
    (by change image k b * image k b * image k b = image k b; rw [ib,oo,eo])
  change v k * v k = v k ∧ (order x k).le 2 (v k) (v k*b) ∧
    (order x k).le 2 (v k*b) (v k) ∧ image k (v k) = image k b * image k b ∧ _ at adj
  obtain ⟨idem,forward,back,iv,_⟩ := adj
  rw [ib,oo] at iv
  have two : 2 ∈ low B.h := low_mem.mpr ⟨by decide,by omega⟩
  have cnt := p.nonzero e 2 two
  have eq := (source k).agrees B k 2
  have f : ((lvl k B).stage.V 2).le k (v k) (v k*b) := by
    unfold lvl
    rw [eq]
    exact forward
  have g : ((lvl k B).stage.V 2).le k (v k*b) (v k) := by
    unfold lvl
    rw [eq]
    exact back
  have obs := obstruction (lvl k B).stage (lvl k B).fixed hh (capacity hh p) cnt
    (v k) b idem f g (by change image k (v k) ≠ image k b; rw [iv,ib]; exact ne.symm)
    (by change image k (v k) * image k b = image k b; rw [iv,ib,eo])
    (by change image k b * image k (v k) = image k b; rw [iv,ib,oe])
    (by change image k b * image k b = image k (v k); rw [iv,ib,oo])
  have iv' : (lvl k B).img (v k) = e := iv
  have ib' : (lvl k B).img b = o := ib
  rw [iv',ib'] at obs
  rw [y_eq]
  have iy : image k (v k*b) = o := by rw [image_mul,iv,ib,eo]
  exact ⟨iv,iy,obs.1,obs.2.1,obs.2.2,noRepair (lvl k B).stage (lvl k B).fixed hh
    (capacity hh p) cnt ne.symm⟩

/-- A direct counterexample to the converse of Lemma 4.9. The template
has one child request. After erasing its annotation, the two witnesses
are exactly the two consecutive powers from Section 4.2. -/
theorem ordinary {B : Limits} (hh : B.h = 2) (p : B.Exact Color) (hk : 1 ≤ k) :
    (source k).frame.Models (y k) (B.erase 1 (.node [request e o 0] [])) := by
  obtain ⟨_,iy,evenReal,_⟩ := strictAt k hh p hk
  have two : 2 ∈ low B.h := low_mem.mpr ⟨by decide,by omega⟩
  have fit : B.fits 2 0 (D e) := ParityStage.fits hh (capacity hh p) e 0
  have leg := all_imp (D e) fit.2 (fun _ z => z.2)
  have read : (source k).frame.Models (y k) (B.erase 2 (D e)) :=
    QuotientData.eraseTrue (source k) B k two leg evenReal
  erw [Frame.Models.eq_1 (source k).frame (y k),erase_grade,erase_slots]
  have refl := (source k).frame.refl 1 (y k)
  refine ⟨y k,refl,?_,?_⟩
  · intro s ms
    obtain ⟨t,mt,rfl⟩ := List.mem_map.mp ms
    obtain rfl := List.mem_singleton.mp mt
    refine ⟨y k,refl,refl,iy,?_⟩
    intro P hP
    obtain ⟨j,_,d,mem,rfl⟩ := eraseSlot_mem hP
    simp only [request, Letter.req] at mem
    split at mem
    · rename_i eq
      subst j
      obtain rfl := List.mem_singleton.mp mem
      exact read
    · cases mem
  · intro P hP
    obtain ⟨_,mem,_⟩ := (erase_kids _ _ _ _).mp hP
    cases mem

/-- An actual family of word quotients, with exact finite alphabets and
no hypotheses on the existence of particular colors or suppliers. -/
theorem parityGap :
    ∃ B : Limits, B.h = 2 ∧ B.Exact Color ∧ ∀ k : ℕ, 1 ≤ k →
      ((lvl k B).stage.V 2).Real k (y k) (D e) ∧
      ¬ ((lvl k B).stage.V 1).sup k (y k) (request e o 0) ∧
      ((lvl k B).stage.V 1).sup k (y k) (request e o 1) ∧
      (source k).frame.Models (y k) (B.erase 1 (.node [request e o 0] [])) ∧
      ∀ z, ¬ ((lvl k B).stage.V 1).Real k z (.node [request e o 0] []) := by
  obtain ⟨B,h,p⟩ := sizes
  refine ⟨B,h,p,?_⟩
  intro k hk
  obtain ⟨_,_,u,v,w,z⟩ := strictAt k h p hk
  exact ⟨u,v,w,ordinary k h p hk,z⟩

#print axioms parityGap
#print axioms strictAt
end
end DirectTests.Finite.ParityDFA
