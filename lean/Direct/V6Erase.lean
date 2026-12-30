import V6Compat

/-! # Forgetting annotations and transferring whole templates

The erasure keeps every slot, ordinary child and request occurrence.
Only numerical annotations are discarded. The list of higher entries
is ordered by grade, then by original list position.
-/

namespace Direct.Limits
open Graded Shape
set_option autoImplicit false
variable {M W : Type} {B : Limits}

def erase (B : Limits) (i : Nat) : Dia M → Template M
  | .node ls cs => .node i (ls.map fun l =>
      (l.image, (above B.h i).attach.flatMap fun j =>
        (l.req j.val).map fun d => erase B j.val d))
      (cs.attach.map fun c => erase B i c.val)
termination_by d => (B.h-i, sizeOf d)
decreasing_by
  · have := mem_above.mp j.property
    apply Prod.Lex.left
    omega
  · apply Prod.Lex.right
    have := List.sizeOf_lt_of_mem c.property
    simp only [Rose.node.sizeOf_spec]
    omega

theorem erase_grade (i : Nat) (d : Dia M) : (B.erase i d).grade = i := by
  cases d
  rw [erase]
  rfl

def eraseSlot (B : Limits) (i : Nat) (l : Letter M) : M × List (Template M) :=
  (l.image, (above B.h i).attach.flatMap fun j =>
    (l.req j.val).map fun d => B.erase j.val d)

theorem eraseSlot_mem {i : Nat} {l : Letter M} {P : Template M}
    (m : P ∈ (B.eraseSlot i l).2) :
    ∃ j ∈ above B.h i, ∃ d ∈ l.req j, P = B.erase j d := by
  obtain ⟨j,_,mem⟩ := List.mem_flatMap.mp m
  obtain ⟨d,h,e⟩ := List.mem_map.mp mem
  exact ⟨j.val,j.property,d,h,e.symm⟩

theorem erase_slots (i : Nat) (ls : List (Letter M)) (cs : List (Dia M)) :
    (B.erase i (.node ls cs)).slots = ls.map (B.eraseSlot i) := by
  rw [erase]
  rfl

theorem erase_kids (i : Nat) (ls : List (Letter M)) (cs : List (Dia M))
    (p : Template M) :
    p ∈ (B.erase i (.node ls cs)).kids ↔ ∃ d ∈ cs, p = B.erase i d := by
  rw [erase]
  simp [Template.kids,eq_comm]

/-- Every legal diagram erases to a finite, properly graded template. -/
theorem erase_wf {i n : Nat} {d : Dia M} (hi : i ∈ low B.h) (ok : d.All (fun ls => 0 < ls.length ∧ Every (B.legal B.h i n) ls)) :
    (B.erase i d).WF B.h := by
  cases d with
  | node ls cs =>
    rw [Rose.All] at ok
    rw [Template.WF,erase_grade,erase_slots]
    refine ⟨(low_mem.mp hi).1,(low_mem.mp hi).2,?_,?_,?_⟩
    · have h := ok.1.1
      apply List.ne_nil_of_length_pos
      rwa [List.length_map]
    · intro s ms p mp
      obtain ⟨l,m,rfl⟩ := List.mem_map.mp ms
      obtain ⟨j,hj,e,me,rfl⟩ := eraseSlot_mem mp
      obtain ⟨ij,jh⟩ := mem_above.mp hj
      rw [erase_grade]
      exact ⟨ij,erase_wf (low_mem.mpr ⟨by omega,jh⟩)
        ((B.nested _ _ (ok.1.2 _ m) j).2 _ me).2⟩
    · intro p mp
      obtain ⟨d,m,rfl⟩ := (erase_kids _ _ _ _).mp mp
      exact ⟨erase_grade _ _,erase_wf hi (ok.2 d m)⟩
termination_by (B.h-i,sizeOf d)
decreasing_by
  · apply Prod.Lex.left; omega
  · apply Prod.Lex.right
    have lt := List.sizeOf_lt_of_mem m
    simp_wf; subst_vars; try simp only [Rose.node.sizeOf_spec]
    omega

namespace QuotientData
variable [TCS178.Sem M] (Q : QuotientData M W) (B : Limits) (q : Nat)

/-- The supplier of a slot is also the witness of all entries of its
erasure. We use only the semantic part of the fixed-point equation. -/
theorem eraseTrue {n i : Nat} {x : Q.U} {d : Dia M} (hi : i ∈ low B.h)
    (legal : d.All (Every (B.legal B.h i n)))
    (real : ((Q.level B q).stage.V i).Real q x d) :
    Q.frame.Models x (B.erase i d) := by
  cases d with
  | node ls cs =>
    rw [Rose.All] at legal
    rw [View.Real.eq_1 ((Q.level B q).stage.V i) q x ls cs] at real
    obtain ⟨z,xz,slots,sub⟩ := real
    rw [Frame.Models,erase_grade,erase_slots]
    rw [Q.agrees] at xz
    refine ⟨z,xz,?_,?_⟩
    · intro s ms
      obtain ⟨l,m,rfl⟩ := List.mem_map.mp ms
      obtain ⟨y,⟨zy,yz⟩,s⟩ := slots l m
      have valid := legal.1 _ m
      obtain ⟨img,req,_⟩ := ((Q.level B q).fixed i hi n l valid y).mp s
      rw [Q.agrees] at zy yz
      refine ⟨y,zy,yz,img.symm,?_⟩
      intro t mt
      obtain ⟨j,hj,e,me,rfl⟩ := eraseSlot_mem mt
      obtain ⟨ij,jh⟩ := mem_above.mp hj
      have fit := (B.nested _ _ valid j).2 e me
      exact eraseTrue (low_mem.mpr ⟨by omega,jh⟩) (n := l.params j)
         (all_imp e fit.2 (fun _ a => a.2)) (req j e me)
    · intro p mp
      obtain ⟨e,m,rfl⟩ := (erase_kids _ _ _ _).mp mp
      exact eraseTrue hi (legal.2 e m) (sub e m)
termination_by (B.h-i,sizeOf d)
decreasing_by
  · apply Prod.Lex.left; omega
  · apply Prod.Lex.right
    have lt := List.sizeOf_lt_of_mem m
    simp_wf; subst_vars; try simp only [Rose.node.sizeOf_spec]
    omega
end QuotientData

#print axioms erase_wf
#print axioms QuotientData.eraseTrue
end Direct.Limits
