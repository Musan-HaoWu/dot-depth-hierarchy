import GradedBase
import DirectQuotient

/-! # The common annotation at the source

For each higher grade use the single supplied universal diagram of that
grade. Its bound is above the precision, so the diagonal meets the joint
condition. Each ordinary child can read the same entry independently. -/

namespace Direct.Limits.Levels

open Shape Tower Classical
set_option autoImplicit false
variable {M W : Type} [TCS178.Sem M] {B : Limits} (D : Levels B M W)

/-- The fixed-bound tree. Invalid grades and precision zero are never queried. -/
noncomputable def saturated (k i : Nat) (x : (D.seq k).U) : Dia M :=
  if h : ∃ d, Top B (D.seq k).stage.V k i (D.r k) x d then
    Classical.choose h
  else .node [] []

theorem saturated_spec {k i : Nat} (hk : 1 ≤ k) (hi : i ∈ low B.h)
    (x : (D.seq k).U) :
    Top B (D.seq k).stage.V k i (D.r k) x (D.saturated k i x) := by
  have e := (D.space k hk).unbounded i hi (D.r k) (Nat.le_succ _) x
  rw [saturated,dif_pos e]
  exact Classical.choose_spec e

/-- At each active coordinate the bound is exactly the same number. -/
noncomputable def uniformLetter (k i : Nat) (x : (D.seq k).U) : Letter M :=
  .mk ((D.seq k).img x) (restrictN B.h i (fun _ => D.r k))
    (fun j => if j ∈ above B.h i then [D.saturated k j x] else [])

theorem uniformLetter_legal {k i : Nat} (hk : 1 ≤ k) (hi : i ∈ low B.h)
    (x : (D.seq k).U) :
    B.legal B.h i (D.r k) (D.uniformLetter k i x) := by
  apply construct hi
  · intro j out
    simp [uniformLetter,Letter.params,Letter.req,restrictN,out]
  intro j hj
  obtain ⟨ij,jh⟩ := mem_above.mp hj
  have jm : j ∈ low B.h := low_mem.mpr ⟨by omega,jh⟩
  simp only [uniformLetter,Letter.params,Letter.req,restrictN,if_pos hj,
    List.length_singleton,List.forall_mem_singleton]
  exact ⟨Nat.le_refl _,D.positive j jm _,(D.saturated_spec hk jm x).1⟩

theorem uniformLetter_sup {k i : Nat} (hk : 1 ≤ k) (hi : i ∈ low B.h)
    (x : (D.seq k).U) :
    ((D.seq k).stage.V i).sup k x (D.uniformLetter k i x) := by
  have legal := D.uniformLetter_legal hk hi x
  apply ((D.seq k).fixed i hi _ _ legal x).mpr
  refine ⟨rfl,?_,_,TCS178.Joint.diag _ _,?_⟩
  · intro j t mt
    by_cases hj : j ∈ above B.h i
    · obtain ⟨ij,jh⟩ := mem_above.mp hj
      have jm : j ∈ low B.h := low_mem.mpr ⟨by omega,jh⟩
      simp only [uniformLetter,Letter.req,if_pos hj,List.mem_singleton] at mt
      rw [mt]
      exact (D.saturated_spec hk jm x).2.1
    · simp [uniformLetter,Letter.req,hj] at mt
  intro j small t mt
  by_cases hj : j ∈ above B.h i
  · simp only [uniformLetter,Letter.params,restrictN,if_pos hj] at small
    exact False.elim (Nat.not_le.mpr (D.big k hk).1 small)
  · simp [uniformLetter,Letter.req,hj] at mt

end Direct.Limits.Levels

namespace Direct.Graded
open Shape Tower
set_option autoImplicit false
variable {M Y : Type}

def retag (h r : Nat) : Concrete M → Concrete M
  | .node v cs => .node { v with n := restrictN h v.grade (fun _ => r) } (cs.map (retag h r))

theorem retag_grade (h r : Nat) (t : Concrete M) :
    (retag h r t).root.grade = t.root.grade := by cases t; rw [retag]; rfl

theorem retag_sized {h r : Nat} {N : Params} {t : Concrete M}
    (room : ∀ i ∈ low h, r ≤ N i) (good : Good h t.root.grade t) :
    Sized h N (retag h r t) := by
  cases t with
  | node v cs =>
    rw [Good] at good
    rw [retag,Sized,Rose.All]
    refine ⟨⟨good.2.2.1,?_⟩,?_⟩
    · intro j hj
      change restrictN h v.grade (fun _ => r) j ≤ N j
      rw [restrictN,if_pos hj]
      obtain ⟨lt,up⟩ := mem_above.mp hj
      exact room j (low_mem.mpr ⟨by omega,up⟩)
    · intro s hs
      obtain ⟨t,mt,rfl⟩ := List.mem_map.mp hs
      exact retag_sized room (good.2.2.2 t mt).2
termination_by sizeOf t
decreasing_by
  have lt := List.sizeOf_lt_of_mem mt
  simp_wf; subst_vars; try simp only [Rose.node.sizeOf_spec]
  omega

variable [TCS178.Sem M] [TCS178.Sem Y]

theorem unretag_real (O : Order Y M) {h r} {t : Concrete M} {y}
    (e : O.Real y (retag h r t)) : O.Real y t := by
  cases t with
  | node v cs =>
    rw [retag,Order.Real] at e
    rw [Order.Real]
    refine ⟨e.1,?_⟩
    intro u m
    obtain ⟨b,le,sub⟩ := e.2 _ (List.mem_map.mpr ⟨u,m,rfl⟩)
    rw [retag_grade] at le
    exact ⟨b,le,unretag_real O sub⟩
termination_by sizeOf t
decreasing_by
  have lt := List.sizeOf_lt_of_mem m
  simp_wf; subst_vars; try simp only [Rose.node.sizeOf_spec]
  omega

theorem unretag (O : Order Y M) {h r} {t : Concrete M} {y}
    (sup : O.Supports y (retag h r t)) : O.Supports y t := by
  obtain ⟨b,le,real⟩ := sup
  rw [retag_grade] at le
  exact ⟨b,le,unretag_real O real⟩
end Direct.Graded

namespace Direct.Limits.Levels

open Shape Tower Graded
set_option autoImplicit false
variable {M W : Type} [TCS178.Sem M] {B : Limits} (D : Levels B M W)

/-- Realize a letter at the chosen point and put its own universal
tree below it for all same-grade continuations. The resulting outer
tree need not fit the slot budget. The unbounded mapping property
puts every reading into the original bounded universal tree. -/
theorem readStep {k : Nat} (hk : 1 ≤ k) (x y : (D.seq k).U)
    (v : Node M) (cs : List (Concrete M))
    (hi : v.grade ∈ low B.h)
    (xy : ((D.seq k).stage.V v.grade).le k x y)
    (im : (D.seq k).img y = v.image)
    (grades : ∀ t ∈ cs, v.grade ≤ t.root.grade ∧ t.root.grade ≤ B.h)
    (children : ∀ t ∈ cs,
      Read (retag B.h (D.r k) t) (D.saturated k t.root.grade y)) :
    Read (retag B.h (D.r k) (.node v cs)) (D.saturated k v.grade x) := by
  let l := D.uniformLetter k v.grade y
  let d := D.saturated k v.grade y
  let a := Rose.node [l] [d]
  have dy := D.saturated_spec hk hi y
  have legal : a.All (Every (B.legal B.h v.grade (D.r k))) := by
    rw [show a = Rose.node [l] [d] from rfl, Rose.All]
    exact ⟨fun _ m => (List.mem_singleton.mp m).symm ▸ D.uniformLetter_legal hk hi y,
      fun _ m => (List.mem_singleton.mp m).symm ▸ all_imp _ dy.1.2 (fun _ h => h.2)⟩
  have real : ((D.seq k).stage.V v.grade).Real k x a := by
    rw [show a = Rose.node [l] [d] from rfl, View.Real]
    refine ⟨y,xy,?_,?_⟩
    · intro L m
      rw [List.mem_singleton.mp m]
      exact ⟨y,⟨((D.seq k).stage.V v.grade).refl _ _,
        ((D.seq k).stage.V v.grade).refl _ _⟩, D.uniformLetter_sup hk hi y⟩
    · intro t m
      rw [List.mem_singleton.mp m]
      exact dy.2.1
  have reading : Read (retag B.h (D.r k) (.node v cs)) a := by
    rw [retag,Read]
    refine ⟨a,.self,l,List.mem_cons_self,⟨im.symm,fun _ => Nat.le_refl _⟩,?_⟩
    intro s hs
    obtain ⟨t,mt,rfl⟩ := List.mem_map.mp hs
    rw [retag_grade]
    have sub := children t mt
    obtain ⟨lo,up⟩ := grades t mt
    by_cases same : t.root.grade = v.grade
    · rw [same] at sub
      exact .inl ⟨same,sub.below (.dive List.mem_cons_self .self)⟩
    · have lt : v.grade < t.root.grade := by omega
      refine .inr ⟨lt,_,?_,sub⟩
      simp only [l,uniformLetter,Letter.req,if_pos (mem_above.mpr ⟨lt,up⟩),List.mem_singleton]
  have rd := reading.through ((D.saturated_spec hk hi x).wide legal real)
  exact rd
end Direct.Limits.Levels

namespace Direct.Limits.System
open Shape Tower Graded
set_option autoImplicit false
variable {M W : Type} [TCS178.Sem M] {B : Limits} (S : System M W) (b : B.Exact M)

/-- Every ordinary tree above a point is readable at the same fixed
bound, from a diagram independent of the tree and its branching. -/
theorem readSaturated {p : Nat} (hp : 1 ≤ p) (x : (S.seq p).U) (t : Concrete M)
    (graded : Good B.h t.root.grade t) (sup : (S.seq p).ord.Supports x t) :
    let D := S.levels b
    Read (retag B.h (D.r p) t) (D.saturated p t.root.grade x) := by
  let D := S.levels b
  obtain ⟨y,xy,real⟩ := sup
  cases t with
  | node v cs =>
    rw [Good] at graded
    rw [Order.Real] at real
    refine D.readStep hp x y v cs (low_mem.mpr ⟨graded.2.1,graded.2.2.1⟩) ?_ real.1 ?_ ?_
    · change (((S.seq p).level B p).stage.V v.grade).le p x y
      rw [(S.seq p).agrees]
      exact xy
    · intro u m
      obtain ⟨lo,ok⟩ := graded.2.2.2 u m
      refine ⟨lo,?_⟩
      cases u
      rw [Good] at ok
      exact ok.2.2.1
    · intro u m
      exact readSaturated hp y u (graded.2.2.2 u m).2 (real.2 u m)
termination_by sizeOf t
decreasing_by
  have lt := List.sizeOf_lt_of_mem m
  simp_wf; subst_vars; try simp only [Rose.node.sizeOf_spec]
  omega

theorem decorate {p : Nat} (hp : 1 ≤ p) (x : (S.seq p).U) (t : Concrete M)
    (graded : Good B.h t.root.grade t) (sup : (S.seq p).ord.Supports x t) :
    let D := S.levels b
    let i := t.root.grade
    ∃ d, B.fits i (D.r p) d ∧ (D.view i).Real p ((S.seq p).rep x) d ∧
      Read (retag B.h (D.r p) t) d := by
  let D := S.levels b
  have hi : t.root.grade ∈ low B.h := by
    cases t
    rw [Good] at graded
    exact low_mem.mpr ⟨graded.2.1,graded.2.2.1⟩
  have top := D.saturated_spec hp hi x
  refine ⟨_,top.1,(D.same _ _ _ _ top.1).mpr ?_,S.readSaturated b hp x t graded sup⟩
  change ((D.seq p).stage.V t.root.grade).Real p ((S.seq p).eval ((S.seq p).rep x)) _
  rw [(S.seq p).onto]
  exact top.2.1

#print axioms decorate
#print axioms Graded.retag_sized
#print axioms Graded.unretag
end Direct.Limits.System
