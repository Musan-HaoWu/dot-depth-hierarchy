import V6Annotation
import V6Guard

/-! # One grade-one test at the smallest reference precision

Use the certificate at j = h with an empty old part. The new label at
grade one contains the diagram obtained in the common annotation lemma.
Only one child is needed at the fresh grade-zero root.
-/

namespace Direct.Limits.System
open Shape Tower Graded
set_option autoImplicit false
variable {M W : Type} [TCS178.Sem M] {B : Limits} (S : System M W) (b : B.Exact M)

theorem singleTest (pos : 1 ≤ B.h) {p : Params} (c : (S.levels b).assemble.Certificate p)
    (k : Nat) (hk : 1 ≤ k) (depth : B.h ≤ (S.seq k).ord.depth)
    (x : (S.seq (p B.h)).U) (t : Concrete M)
    (g : Good B.h 1 t) (sup : (S.seq (p B.h)).ord.Supports x t) :
    ∃ y, (S.seq k).ord.Supports y t := by
  let D := S.levels b
  let N := D.assemble.bounds p
  let w := (S.seq (p B.h)).rep x
  have hh : B.h ∈ low B.h := low_mem.mpr ⟨pos,Nat.le_refl _⟩
  have hp := (c.1 B.h hh).1
  have room (i) (m : i ∈ low B.h) : D.r (p B.h) ≤ N i :=
    Nat.le_trans (D.big _ hp).2 (antitone c i B.h (low_mem.mp m).1
      (low_mem.mp m).2 (Nat.le_refl _))
  have gr : t.root.grade = 1 := by cases t; rw [Good] at g; exact g.1
  have good : Good B.h t.root.grade t := by rwa [gr]
  have active : t.root.grade ∈ low B.h := low_mem.mpr (by rw [gr]; exact ⟨Nat.le_refl _,pos⟩)
  let d := (S.seq (p B.h)).frame.annotated B.h t.root.grade (S.r (p B.h)) x
  obtain ⟨fit,truth,_,_,reads⟩ := S.commonAnnotation b hp active x
  have rd := ((reads t).mp ⟨good,sup⟩).2
  have real : (D.view t.root.grade).Real (p B.h) w d := by
    apply (D.same _ _ _ _ fit).mpr
    change ((D.seq (p B.h)).stage.V t.root.grade).Real (p B.h)
      ((S.seq (p B.h)).eval ((S.seq (p B.h)).rep x)) _
    rw [(S.seq (p B.h)).onto]
    exact truth
  obtain ⟨f,old⟩ : ∃ f, D.assemble.Old B.h N (p B.h) (fun _ => 0) w f := by
    refine ⟨_,?_,_,TCS178.Joint.diag _ _,rfl⟩
    intro i
    split
    · exact Nat.zero_le _
    · rfl
  obtain ⟨z,F,joint,_,_,fresh⟩ := c.2 B.h hh _ w f old
  let n := fill B.h (fun _ => 0) N
  have bd (i) (m : i ∈ low B.h) : n i ≤ N i := by
    simp [n,fill,(low_mem.mp m).2]
  let a := retag B.h (D.r (p B.h)) t
  let T := Rose.node (Node.mk 0 (D.image z) (restrictN B.h 0 n)) [a]
  have sz : Sized B.h N T := by
    rw [Sized,show T = Rose.node _ [a] from rfl,Rose.All]
    refine ⟨⟨Nat.zero_le _,?_⟩,fun _ e => List.mem_singleton.mp e ▸ retag_sized room good⟩
    intro i m
    change restrictN B.h 0 n i ≤ _
    rw [restrictN,if_pos m]
    exact bd i m
  have rt : Rooted B.h (D.image z) n F 0 T := by
    refine ⟨rfl,rfl,rfl,?_⟩
    intro u m
    rw [List.mem_singleton.mp m]
    have same : a.root.grade = t.root.grade := retag_grade _ _ _
    rw [same]
    exact ⟨active,Nat.zero_le _,same,d,fresh _ active d
      (fitsMono D.growing _ _ _ d (room _ active) fit) real,rd⟩
  obtain ⟨y,r⟩ := D.treeRealization pos b.tables c (S.reversal b) (S.output b k hk depth)
    n z F joint bd T sz rt
  exact ⟨y,unretag (S.seq k).ord (((S.seq k).ord.atRoot.mp r).2 a List.mem_cons_self)⟩

#print axioms singleTest
end Direct.Limits.System
