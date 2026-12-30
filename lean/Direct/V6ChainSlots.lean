import V6Erase
import DirectRepeat

/-! # One slot per color of the top class (Section 5.7)

The source diagram has one node. Its size depends only on the class
image, independently of the number of rounds read in the target.
-/
namespace Direct.Limits.QuotientData
open Graded Shape Levels Tower
set_option autoImplicit false
variable {M W : Type} {B : Limits}

def colorSlots (ss : List M) : Dia M := .node (ss.map topLetter) []

theorem erase_colorSlots (B : Limits) (ss : List M) :
    B.erase B.h (colorSlots ss) = Template.node B.h (ss.map fun a => (a,[])) [] := by
  have empty : above B.h B.h = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro i m
    have := mem_above.mp m
    omega
  rw [colorSlots,erase]
  simp [empty,List.map_map,Function.comp_def,topLetter,Letter.image]

/-- Every visit to the sole node can reuse any of its slots. No bound
on the length or branching of the reading is needed. -/
theorem read_colorSlots (h : Nat) (ss : List M) (t : Concrete M)
    (r : (Template.node h (ss.map fun a => (a,[])) []).Reads t) :
    Read (retag h 0 t) (colorSlots ss) := by
  cases t with
  | node v cs =>
    rw [Template.Reads] at r
    obtain ⟨grade,Q,b,s,m,im,k⟩ := r
    have eq : Q = Template.node h (ss.map fun a => (a,[])) [] := by
      cases b with
      | self => rfl
      | dive m _ => cases m
    subst Q
    rw [Template.slots] at m
    obtain ⟨a,ma,rfl⟩ := List.mem_map.mp m
    rw [retag,Read]
    refine ⟨_,.self,topLetter a,List.mem_map_of_mem ma,⟨im,?_⟩,?_⟩
    · change restrictN h v.grade (fun _ => 0) = fun _ => 0
      funext i
      simp [restrictN]
    · intro u mu
      obtain ⟨w,mw,rfl⟩ := List.mem_map.mp mu
      have sub := (k w mw).resolve_right (by rintro ⟨_,m,_⟩; cases m)
      exact Or.inl ⟨(retag_grade _ _ _).trans (sub.grade.trans grade.symm),
        read_colorSlots h ss w sub⟩
termination_by sizeOf t
decreasing_by
  have lt := List.sizeOf_lt_of_mem mw
  simp_wf; subst_vars; try simp only [Rose.node.sizeOf_spec]
  omega

variable [TCS178.Sem M] (Q : QuotientData M W)

/-- The top class image is listed exactly, without duplicates. The
diagram fits and is true at every observation bound. -/
theorem chainSlots (b : B.Exact M) (pos : 1 ≤ B.h) (p n : Nat) (x : Q.U) :
    ∃ (ss : List M) (d : Dia M), ss ≠ [] ∧ ss.Nodup ∧
      (∀ s, s ∈ ss ↔ together Q.ord B.h x s) ∧ B.fits B.h n d ∧
      ((Q.level B p).stage.V B.h).Real p x d ∧
      B.erase B.h d = Template.node B.h (ss.map fun a => (a,[])) [] ∧
      ∀ t, (B.erase B.h d).Reads t → Read (retag B.h 0 t) d := by
  have hh : B.h ∈ low B.h := low_mem.mpr ⟨pos,Nat.le_refl _⟩
  obtain ⟨ls,full,sz⟩ := (b.active B.h hh n).1
  obtain ⟨ss,nd,mem⟩ := reduceList (together Q.ord B.h x) (ls.map Letter.image)
  have covers (s : M) : s ∈ ls.map Letter.image :=
    List.mem_map.mpr ⟨topLetter s,(full.full _).mpr (atomic s _ hh n),rfl⟩
  have exactList (s : M) : s ∈ ss ↔ together Q.ord B.h x s :=
    (mem s).trans (and_iff_right (covers s))
  have nx := List.ne_nil_of_mem ((exactList (Q.ord.img x)).mpr
    ⟨x,Q.ord.refl _ _,Q.ord.refl _ _,rfl⟩)
  have bound : ss.length ≤ (ls.map Letter.image).length :=
    nd.length_le_of_subset (fun a _ => covers a)
  rw [List.length_map,sz] at bound
  refine ⟨ss,colorSlots ss,nx,nd,exactList,?_,?_,erase_colorSlots _ _,?_⟩
  · constructor
    · simp only [colorSlots,slots,List.length_map,List.map_nil,List.sum_nil,Nat.add_zero,cap]
      exact Nat.le_trans bound (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    · rw [colorSlots,Rose.All]
      refine ⟨⟨by rw [List.length_map]; exact List.length_pos_iff.mpr nx,?_⟩,by simp⟩
      intro l ml
      obtain ⟨s,_,rfl⟩ := List.mem_map.mp ml
      exact atomic s _ hh n
  · rw [colorSlots,View.Real.eq_1 ((Q.level B p).stage.V B.h) p x]
    refine ⟨x,((Q.level B p).stage.V B.h).refl p x,?_,by simp⟩
    intro l ml
    obtain ⟨s,ms,rfl⟩ := List.mem_map.mp ml
    obtain ⟨y,xy,yx,rfl⟩ := (exactList s).mp ms
    refine ⟨y,?_,(Q.level B p).stage.atom B.h hh y⟩
    unfold View.Eqv
    rw [Q.agrees]
    exact ⟨xy,yx⟩
  · intro t r
    rw [erase_colorSlots] at r
    exact read_colorSlots B.h ss t r

#print axioms chainSlots
end Direct.Limits.QuotientData
