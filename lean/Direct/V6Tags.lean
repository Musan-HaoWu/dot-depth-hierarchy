import V6Erase

/-!
# Ordinary and annotated readings

An ordinary reading specifies colors and grades. It need not already carry
the annotations of the slots it visits. Retagging its occurrences supplies
exactly those annotations, independently even for repeated entries.
-/
namespace Direct.Graded.Template
set_option autoImplicit false
variable {M : Type}

theorem reads_trim (c : Nat → Nat) (P : Template M) (t : Concrete M) :
    P.Reads (trim c t) ↔ P.Reads t := by
  cases t with
  | node v cs =>
    rw [trim,Reads,Reads]
    constructor
    · rintro ⟨g,Q,b,s,m,a,k⟩
      refine ⟨g,Q,b,s,m,a,?_⟩
      intro u mu
      rcases k _ (List.mem_map_of_mem mu) with r|⟨R,mr,r⟩
      · exact Or.inl ((reads_trim c Q u).mp r)
      · exact Or.inr ⟨R,mr,(reads_trim c R u).mp r⟩
    · rintro ⟨g,Q,b,s,m,a,k⟩
      refine ⟨g,Q,b,s,m,a,?_⟩
      intro u mu
      obtain ⟨w,mw,rfl⟩ := List.mem_map.mp mu
      rcases k w mw with r|⟨R,mr,r⟩
      · exact Or.inl ((reads_trim c Q w).mpr r)
      · exact Or.inr ⟨R,mr,(reads_trim c R w).mpr r⟩
termination_by sizeOf t
decreasing_by
  all_goals
    have lt := List.sizeOf_lt_of_mem (by first | exact mw | exact mu)
    simp_wf; subst_vars; try simp only [Rose.node.sizeOf_spec]
    omega

end Direct.Graded.Template

namespace Direct.Limits
open Graded Shape
set_option autoImplicit false
variable {M : Type} {B : Limits} {i : Nat}

private theorem slot_entry {l : Letter M} {j : Nat} {d : Dia M}
    (jok : j ∈ above B.h i) (m : d ∈ l.req j) :
    B.erase j d ∈ (B.eraseSlot i l).2 :=
  List.mem_flatMap.mpr ⟨⟨j,jok⟩,List.mem_attach _ _,List.mem_map.mpr ⟨d,m,rfl⟩⟩

private theorem slot_list (B : Limits) (i : Nat) (d : Dia M) :
    (B.erase i d).slots = d.root.map (B.eraseSlot i) := by
  cases d
  exact erase_slots _ _ _

private theorem below_erase {e d : Dia M} (h : BelowNode e d) :
    (B.erase i e).Below (B.erase i d) := by
  induction h with
  | self => exact .self
  | dive m _ ih => exact .dive ((erase_kids _ _ _ _).mpr ⟨_,m,rfl⟩) ih

private theorem below_lift {P Q : Template M} {d : Dia M}
    (h : Q.Below P) (eq : P = B.erase i d) :
    ∃ e, BelowNode e d ∧ Q = B.erase i e := by
  induction h generalizing d with
  | self => exact ⟨d,.self,eq⟩
  | dive m _ ih =>
    cases d
    rw [eq] at m
    obtain ⟨e,me,k⟩ := (erase_kids _ _ _ _).mp m
    obtain ⟨u,eu,h⟩ := ih k
    exact ⟨u,.dive me eu,h⟩

/-- Dropping the requirement that the numbers agree with the selected
slot gives an ordinary reading. No restriction on the outer size is needed. -/
theorem forgetTags {i n : Nat} {d : Dia M} {t : Concrete M}
    (ok : d.All (Every (B.legal B.h i n))) (g : t.root.grade = i) (r : Read t d) :
    (B.erase i d).Reads t := by
  cases t with
  | node v cs =>
    change v.grade = i at g
    rw [Template.Reads,erase_grade]
    rw [Read] at r
    obtain ⟨e,b,l,m,rep,k⟩ := r
    have sub := b.all ok
    have valid : B.legal B.h i n l := by
      cases e
      rw [Rose.All] at sub
      exact sub.1 l m
    refine ⟨g,_,below_erase b,B.eraseSlot i l,by rw [slot_list]; exact List.mem_map_of_mem m,
      rep.1,?_⟩
    intro u mu
    rcases k u mu with ⟨eq,a⟩|⟨_,f,mf,a⟩
    · exact Or.inl (forgetTags sub (eq.trans g) a)
    · have h : u.root.grade ∈ above B.h i := by
        by_cases h : u.root.grade ∈ above B.h i
        · exact h
        rw [(emptyOutside valid h).2] at mf
        contradiction
      have fit := (B.nested _ _ valid u.root.grade).2 f mf
      exact Or.inr ⟨_,slot_entry h mf,forgetTags (i := u.root.grade) (n := l.params u.root.grade)
        (all_imp f fit.2 (fun _ x => x.2)) rfl a⟩
termination_by sizeOf t
decreasing_by
  all_goals
    have lt := List.sizeOf_lt_of_mem mu
    simp_wf; subst_vars; try simp only [Rose.node.sizeOf_spec]
    omega

private theorem retagList (p : Concrete M → Prop) (xs : List (Concrete M))
    (available : ∀ t ∈ xs, ∃ u, p u ∧ trim (fun _ => 0) u = trim (fun _ => 0) t) :
    ∃ ys, Every p ys ∧ ys.map (trim (fun _ => 0)) = xs.map (trim (fun _ => 0)) := by
  induction xs with
  | nil => exact ⟨[],by simp [Every],rfl⟩
  | cons x xs ih =>
    obtain ⟨u,pu,eq⟩ := available x List.mem_cons_self
    obtain ⟨ys,hy,eys⟩ := ih (fun t m => available t (List.mem_cons_of_mem _ m))
    refine ⟨u::ys,?_,by rw [List.map_cons,List.map_cons,eq,eys]⟩
    intro w mw
    rcases List.mem_cons.mp mw with rfl|m
    · exact pu
    · exact hy w m

/-- Each slot occurrence can be annotated independently. In particular,
two children choosing one entry can make different choices farther down. -/
theorem liftTags {i : Nat} {d : Dia M} {t : Concrete M}
    (a : (B.erase i d).Reads t) :
    ∃ u, u.root.grade = i ∧ Read u d ∧ trim (fun _ => 0) u = trim (fun _ => 0) t := by
  cases t with
  | node v cs =>
    rw [Template.Reads,erase_grade] at a
    obtain ⟨g,Q,b,s,m,im,k⟩ := a
    obtain ⟨e,ed,rfl⟩ := below_lift b rfl
    rw [slot_list] at m
    obtain ⟨l,ml,rfl⟩ := List.mem_map.mp m
    change v.image = l.image at im
    let child (u : Concrete M) := (u.root.grade = i ∧ Read u e) ∨
      (i < u.root.grade ∧ ∃ f ∈ l.req u.root.grade, Read u f)
    have available (w : Concrete M) (mw : w ∈ cs) :
        ∃ u, child u ∧ trim (fun _ => 0) u = trim (fun _ => 0) w := by
      rcases k w mw with r|⟨R,mr,r⟩
      · obtain ⟨u,gr,rd,eq⟩ := liftTags r
        exact ⟨u,Or.inl ⟨gr,rd⟩,eq⟩
      · obtain ⟨j,hj,f,mf,rfl⟩ := eraseSlot_mem mr
        obtain ⟨u,gr,rd,eq⟩ := liftTags r
        exact ⟨u,Or.inr ⟨by rw [gr]; exact (mem_above.mp hj).1,f,by rwa [gr],rd⟩,eq⟩
    obtain ⟨ys,hy,ey⟩ := retagList child cs available
    refine ⟨.node ⟨i,l.image,l.params⟩ ys,rfl,?_,?_⟩
    · rw [Read]
      exact ⟨e,ed,l,ml,⟨rfl,rfl⟩,hy⟩
    · rw [trim,trim,ey]
      simp only [g,im]
termination_by sizeOf t
decreasing_by
  all_goals
    have lt := List.sizeOf_lt_of_mem mw
    simp_wf; subst_vars; try simp only [Rose.node.sizeOf_spec]
    omega

/-- Ordinary readings are exactly the images of tagged readings under
forgetting the numbers. Equality after zeroing all numbers retains every
color, grade, branch and multiplicity. -/
theorem erase_reads_iff {n : Nat} {d : Dia M} (ok : d.All (Every (B.legal B.h i n)))
    (t : Concrete M) :
    (B.erase i d).Reads t ↔
      ∃ u, u.root.grade = i ∧ Read u d ∧ trim (fun _ => 0) u = trim (fun _ => 0) t := by
  refine ⟨liftTags,?_⟩
  rintro ⟨u,g,r,e⟩
  rw [← Template.reads_trim (fun _ => 0),← e,Template.reads_trim]
  exact forgetTags ok g r

/-- For targets, all tagged readings recover the entire ordinary template,
even when the supplying joint label does not transfer. -/
theorem QuotientData.models_iff_tagged {W : Type} [TCS178.Sem M] (Q : QuotientData M W)
    {n : Nat} {d : Dia M} (hi : i ∈ low B.h)
    (ok : d.All (fun ls => 0 < ls.length ∧ Every (B.legal B.h i n) ls)) (x : Q.U) :
    Q.frame.Models x (B.erase i d) ↔
      ∀ t : Concrete M, t.root.grade = i → Read t d → Q.ord.Supports x t := by
  rw [Q.frame.readings_iff (erase_wf hi ok)]
  have valid := all_imp _ ok (fun _ a => a.2)
  constructor
  · intro h t g r
    exact (Q.supports_iff _ _).mp (h t (forgetTags valid g r))
  · intro h t a
    obtain ⟨u,g,r,e⟩ := (erase_reads_iff valid t).mp a
    obtain ⟨y,xy,ry⟩ := h u g r
    apply (Q.supports_iff _ _).mpr
    apply Q.ord.outer t (fun _ => 0)
    rw [← e]
    exact ⟨y,by rwa [trim_grade],(Q.ord.numbers _ _).mpr ry⟩

#print axioms erase_reads_iff
#print axioms QuotientData.models_iff_tagged
end Direct.Limits
