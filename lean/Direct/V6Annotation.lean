import V6Size
import V6Tags

/-! # A single annotation of the ordinary universal tree

The diagram below has the same positions as the ordinary universal tree.
All higher lists are singletons and have the same bound, recursively.
The choice of this diagram is independent of every tree to be read.
-/

namespace Direct.Graded.Frame
open Shape Tower Classical
set_option autoImplicit false
variable {M X : Type} (F : Frame X M)

noncomputable def annotated (h i r : Nat) (x : X) : Dia M :=
  .node ((F.peers i x).map fun y => Letter.mk (F.img y)
      (restrictN h i (fun _ => r))
      (fun j => if _hj : j ∈ above h i then [annotated h j r y] else []))
    ((F.succs i x).attach.map fun y => annotated h i r y.val)
termination_by (h-i, (F.succs i x).length)
decreasing_by
  · have := mem_above.mp _hj
    apply Prod.Lex.left; omega
  · exact Prod.Lex.right _ (F.drop y.property)

noncomputable def taggedSlot (h i r : Nat) (y : X) : Letter M :=
  .mk (F.img y) (restrictN h i (fun _ => r))
    (fun j => if j ∈ above h i then [F.annotated h j r y] else [])

theorem annotated_eq (h i r : Nat) (x : X) :
    F.annotated h i r x =
      .node ((F.peers i x).map (F.taggedSlot h i r))
        ((F.succs i x).map (F.annotated h i r)) := by
  rw [annotated,List.attach_map_val]
  rfl

theorem annotated_size (h i r : Nat) (x : X) :
    Shape.slots (F.annotated h i r x) = (F.univ h i x).outerSize := by
  rw [annotated_eq, Shape.slots, List.length_map, List.map_map, F.outer_eq]
  congr 2
  apply List.map_congr_left
  intro y m
  exact annotated_size h i r y
termination_by (F.succs i x).length
decreasing_by exact F.drop m

private theorem singles {A C : Type} (l : List A) (f : A → C) :
    l.flatMap (fun x => [f x]) = l.map f := by
  induction l <;> simp [*]

/-- Erasure recovers even the original order of slots, entries and children. -/
theorem erase_annotated (B : Limits) (i r : Nat) (x : X) :
    B.erase i (F.annotated B.h i r x) = F.univ B.h i x := by
  rw [annotated_eq, Limits.erase, univ]
  simp only [List.attach_map_val, List.map_map, Function.comp_def]
  refine congr (congrArg (Template.node i) ?_) ?_
  · apply List.map_congr_left
    intro y _
    simp only [taggedSlot,Letter.image,Letter.req,Subtype.property,if_true,
      List.map_singleton]
    apply congrArg (Prod.mk (F.img y))
    rw [singles (above B.h i).attach (fun j => B.erase j.val (F.annotated B.h j.val r y))]
    apply List.map_congr_left
    intro j _
    exact erase_annotated B j.val r y
  · apply List.map_congr_left
    intro y m
    exact erase_annotated B i r y
termination_by (B.h-i, (F.succs i x).length)
decreasing_by
  · have := mem_above.mp j.property
    apply Prod.Lex.left; omega
  · exact Prod.Lex.right _ (F.drop m)
end Direct.Graded.Frame

namespace Direct.Graded.Frame
open Shape Tower
set_option autoImplicit false
variable {M X : Type} (F : Frame X M)

/-- Repeated uses of the same slot read the same letter. Each child
may independently read its grade entry or stay in the current class. -/
theorem read_annotated {h i : Nat} {x : X} {t : Concrete M} (r : Nat)
    (g : Good h i t) (s : F.Supports x t) :
    Read (retag h r t) (F.annotated h i r x) := by
  cases t with
  | node v cs =>
    obtain ⟨y,xy,ry⟩ := s
    rw [Good] at g
    rw [Real] at ry
    change F.le v.grade x y at xy
    rw [g.1] at xy
    have find : ∃ z, BelowNode (F.annotated h i r z) (F.annotated h i r x) ∧ y ∈ F.peers i z := by
      by_cases e : F.le i y x
      · exact ⟨x,.self,F.peer.mpr ⟨xy,e⟩⟩
      obtain ⟨z,m,zy,yz⟩ := F.reach xy e
      refine ⟨z,?_,F.peer.mpr ⟨zy,yz⟩⟩
      rw [F.annotated_eq h i r x]
      exact .dive (List.mem_map_of_mem m) .self
    obtain ⟨z,b,m⟩ := find
    rw [retag,Read]
    refine ⟨_,b,F.taggedSlot h i r y,?_,⟨ry.1.symm,?_⟩,?_⟩
    · rw [F.annotated_eq]; exact List.mem_map_of_mem m
    · change restrictN h v.grade _ = restrictN h i _
      rw [g.1]
    intro u mu
    obtain ⟨w,mw,rfl⟩ := List.mem_map.mp mu
    obtain ⟨lo,p⟩ := g.2.2.2 w mw
    rw [retag_grade]
    change (w.root.grade = v.grade ∧ _) ∨ (v.grade < w.root.grade ∧ _)
    rw [g.1]
    have sw : F.Supports y w := ry.2 w mw
    by_cases e : w.root.grade = i
    · rw [e] at p
      exact .inl ⟨e,read_annotated r p (F.down (by rw [e]; exact (F.peer.mp m).1) sw)⟩
    have upper : w.root.grade ≤ h := by
      cases w
      rw [Good] at p
      exact p.2.2.1
    have lt : i < w.root.grade := by omega
    refine .inr ⟨lt,_,?_,read_annotated r p sw⟩
    simp only [taggedSlot,Letter.req,if_pos (mem_above.mpr ⟨lt,upper⟩),List.mem_singleton]
termination_by sizeOf t
decreasing_by all_goals
  have lt := List.sizeOf_lt_of_mem mw
  simp_wf; subst_vars; try simp only [Rose.node.sizeOf_spec]
  omega

end Direct.Graded.Frame

namespace Direct.Limits.QuotientData
open Graded Shape Tower
set_option autoImplicit false
variable {M W : Type} [TCS178.Sem M] {B : Limits} (Q : QuotientData M W)
  (b : B.Exact M) {p r i : Nat}

def trueAt (B : Limits) (p i r : Nat) (x : Q.U) (d : Dia M) : Prop :=
  B.fits i r d ∧ ((Q.level B p).stage.V i).Real p x d

include b
private theorem slot {x : Q.U} (hi : i ∈ low B.h) (large : p < r)
    (ih : ∀ j ∈ above B.h i,
      Q.trueAt B p j r x (Q.frame.annotated B.h j r x)) :
    let l := Q.frame.taggedSlot B.h i r x
    B.legal B.h i r l ∧ ((Q.level B p).stage.V i).sup p x l := by
  let l := Q.frame.taggedSlot B.h i r x
  have legal : B.legal B.h i r l := by
    apply construct hi
    · intro j out
      simp [l,Frame.taggedSlot,Letter.params,Letter.req,restrictN,out]
    intro j hj
    obtain ⟨ij,jh⟩ := mem_above.mp hj
    have jm : j ∈ low B.h := low_mem.mpr ⟨by omega,jh⟩
    simp only [l,Frame.taggedSlot,Letter.params,Letter.req,restrictN,if_pos hj,
      List.length_singleton,List.forall_mem_singleton]
    exact ⟨Nat.le_refl _,b.nonzero (Q.ord.img x) j jm _,(ih j hj).1⟩
  refine ⟨legal,((Q.level B p).fixed i hi _ _ legal x).mpr ?_⟩
  refine ⟨rfl,?_,_,TCS178.Joint.diag _ _,?_⟩
  · intro j d m
    by_cases hj : j ∈ above B.h i
    · simp only [l,Frame.taggedSlot,Letter.req,if_pos hj,List.mem_singleton] at m
      rw [m]
      exact (ih j hj).2
    · simp [l,Frame.taggedSlot,Letter.req,hj] at m
  intro j small t mt
  by_cases hj : j ∈ above B.h i
  · simp only [l,Frame.taggedSlot,Letter.params,restrictN,if_pos hj] at small
    exact False.elim (Nat.not_le.mpr large small)
  · simp [l,Frame.taggedSlot,Letter.req,hj] at mt

/-- At every node, use its own class and give each slot its own
supplier. Higher entries are made at that very point. -/
theorem annotated_true {i : Nat} (hi : i ∈ low B.h) (large : p < r)
    (room : 2^Q.points.length ≤ r) (x : Q.U) :
    Q.trueAt B p i r x (Q.frame.annotated B.h i r x) := by
  have cap : Shape.slots (Q.frame.annotated B.h i r x) ≤ B.cap i r := by
    rw [Q.frame.annotated_size]
    obtain ⟨ls,full,sz⟩ := (b.active i hi r).1
    have pos := List.length_pos_of_mem ((full.full _).mpr (atomic (Q.ord.img x) i hi r))
    have cap : r+1 ≤ B.cap i r := by
      rw [Limits.cap,← sz]
      exact Nat.le_mul_of_pos_right _ pos
    exact Nat.le_trans (Q.frame.outerBound _ _ _)
      (Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans room (Nat.le_trans (Nat.le_succ _) cap)))
  have supplied (y : Q.U) := Q.slot b (x := y) hi large (by
    intro j hj
    have up := mem_above.mp hj
    exact annotated_true (i := j) (low_mem.mpr ⟨by omega,up.2⟩) large room y)
  have sons (y : Q.U) (m : y ∈ Q.frame.succs i x) :
      Q.trueAt B p i r y (Q.frame.annotated B.h i r y) :=
    annotated_true hi large room y
  refine ⟨⟨cap,?_⟩,?_⟩
  · rw [Frame.annotated_eq,Rose.All]
    refine ⟨⟨?_,?_⟩,?_⟩
    · rw [List.length_map]
      exact List.length_pos_of_mem (Q.frame.peer.mpr
        ⟨Q.frame.refl i x,Q.frame.refl i x⟩)
    · intro l ml
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp ml
      exact (supplied y).1
    · intro d md
      obtain ⟨y,m,rfl⟩ := List.mem_map.mp md
      exact (sons y m).1.2
  · rw [Frame.annotated_eq,View.Real.eq_1 ((Q.level B p).stage.V i) p x]
    refine ⟨x,((Q.level B p).stage.V i).refl p x,?_,?_⟩
    · intro l ml
      obtain ⟨y,m,rfl⟩ := List.mem_map.mp ml
      refine ⟨y,?_,(supplied y).2⟩
      unfold View.Eqv
      rw [Q.agrees]
      exact Q.frame.peer.mp m
    · intro d md
      obtain ⟨y,m,rfl⟩ := List.mem_map.mp md
      exact ((Q.level B p).stage.V i).reanchor (by rw [Q.agrees]; exact (Q.frame.next m).1) (sons y m).2
termination_by (B.h-i,(Q.frame.succs i x).length)
decreasing_by
  · apply Prod.Lex.left; omega
  · exact Prod.Lex.right _ (Q.frame.drop m)

end Direct.Limits.QuotientData

namespace Direct.Limits.System
open Graded Shape Tower
set_option autoImplicit false
variable {M W : Type}

private theorem trim_retag (h r : Nat) (t : Concrete M) :
    trim (fun _ => 0) (retag h r t) = trim (fun _ => 0) t := by
  cases t with
  | node v cs =>
    rw [retag,trim,trim,List.map_map]
    congr 1
    apply List.map_congr_left
    intro w m
    exact trim_retag h r w
termination_by sizeOf t
decreasing_by
  have lt := List.sizeOf_lt_of_mem m
  simp_wf; subst_vars; try simp only [Rose.node.sizeOf_spec]
  omega

variable [TCS178.Sem M] {B : Limits} (S : System M W) (b : B.Exact M)

/-- Lemma 4.14. A single diagram gives the entire reading language
with a canonical annotation of every occurrence. Erasing its annotations
returns the original universal tree, including all positions. -/
theorem commonAnnotation {p i : Nat} (hp : 1 ≤ p) (hi : i ∈ low B.h) (x : (S.seq p).U) :
    let Q := S.seq p
    let D := S.levels b
    let A := Q.frame.annotated B.h i (S.r p) x
    B.fits i (S.r p) A ∧ ((Q.level B p).stage.V i).Real p x A ∧
      into B.h id A (D.saturated p i x) ∧ B.erase i A = Q.frame.univ B.h i x ∧
      ∀ t : Concrete M, (Good B.h i t ∧ Q.ord.Supports x t ↔
        t.root.grade = i ∧ Read (retag B.h (S.r p) t) A) := by
  let Q := S.seq p
  let D := S.levels b
  let A := Q.frame.annotated B.h i (S.r p) x
  have truth : Q.trueAt B p i (S.r p) x A :=
    Q.annotated_true b hi (S.size p hp) (Nat.le_refl _) x
  have erase : B.erase i A = Q.frame.univ B.h i x :=
    Q.frame.erase_annotated B i (S.r p) x
  have legal : A.All (Every (B.legal B.h i (S.r p))) :=
    all_imp _ truth.1.2 (fun _ e => e.2)
  refine ⟨truth.1,truth.2,(D.saturated_spec hp hi x).wide legal truth.2,erase,?_⟩
  intro t
  rw [← Q.supports_iff]
  constructor
  · rintro ⟨g,s⟩
    refine ⟨?_,Q.frame.read_annotated (S.r p) g s⟩
    cases t
    rw [Good] at g
    exact g.1
  · rintro ⟨g,rd⟩
    rw [← Q.frame.read_univ hi x t,← erase]
    exact (erase_reads_iff legal t).mpr
      ⟨_,(retag_grade _ _ _).trans g,rd,trim_retag _ _ _⟩

#print axioms commonAnnotation
end Direct.Limits.System
