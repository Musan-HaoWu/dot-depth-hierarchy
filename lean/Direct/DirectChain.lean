import DirectMiddle
namespace Direct
open Shape Tower
set_option autoImplicit false
variable {M W Y : Type}

def branch (h : Nat) (s : M) : List M → Concrete M
  | [] => .node ⟨h,s,fun _ => 0⟩ []
  | a::l => .node ⟨h,s,fun _ => 0⟩ [branch h a l]

theorem branchGrade (h) (s : M) (l : List M) : (branch h s l).root.grade = h := by
  cases l <;> rfl

theorem branchSized (h N) (s : M) (l) : Sized h N (branch h s l) := by
  induction l generalizing s with
  | nil => simp [Sized,branch,Rose.All]
  | cons a l ih =>
    rw [Sized,branch,Rose.All]
    exact ⟨⟨Nat.le_refl _,fun _ _ => Nat.zero_le _⟩,fun _ e => List.mem_singleton.mp e ▸ ih a⟩

variable [TCS178.Sem M] [TCS178.Sem Y]
def Order.Chain (O : Order Y M) (h : Nat) (y : Y) : List M → Prop
  | [] => True
  | a::l => ∃ z, O.le h y z ∧ O.img z = a ∧ O.Chain h z l

theorem Order.fromBranch (O : Order Y M) (h) (s : M) (l) (y)
    (p : O.Real y (branch h s l)) : O.img y = s ∧ O.Chain h y l := by
  induction l generalizing y s with
  | nil =>
    rw [branch,Order.Real] at p
    exact ⟨p.1,trivial⟩
  | cons a l ih =>
    rw [branch,Order.Real] at p
    obtain ⟨z,e,g⟩ := p.2 _ List.mem_cons_self
    rw [branchGrade] at e
    exact ⟨p.1,z,e,ih a z g⟩

namespace Limits.Levels
variable {B : Limits} (D : Levels B M W)

def topLetter (s : M) := Letter.mk s (fun _ => 0) (fun _ => [])

theorem top (pos : 1 ≤ B.h) (N : Params) (k) (x : W) :
    allowed (B := B) N B.h (topLetter (D.image x)) ∧
    (D.view B.h).sup k x (topLetter (D.image x)) := by
  have hi : B.h ∈ low B.h := low_mem.mpr ⟨pos,Nat.le_refl _⟩
  have l : B.legal B.h B.h (N B.h) (topLetter (D.image x)) :=
    construct hi (fun _ _ => ⟨rfl,rfl⟩) (fun _ m => by have := mem_above.mp m; omega)
  refine ⟨⟨l,fun _ _ => Nat.zero_le _⟩,⟨_,l⟩,((D.seq k).fixed _ hi _ _ l _).mpr ?_⟩
  exact ⟨(D.img k x).symm,(fun _ _ m => by cases m),_,TCS178.Joint.diag _ _,(fun _ _ _ m => by cases m)⟩

def AtImage (k : Nat) (x : W) (a : M) :=
  ∃ y, (D.view B.h).Eqv k x y ∧ D.image y = a

theorem path (pos : 1 ≤ B.h) (N : Params) (k) (x : W) (s : M) (l)
    (p : ∀ a ∈ s::l, D.AtImage k x a) :
    Wide (D.view B.h) k (allowed (B := B) N B.h) x (branch B.h s l) := by
  induction l generalizing s with
  | nil =>
    obtain ⟨u,e,rfl⟩ := p s List.mem_cons_self
    obtain ⟨a,b⟩ := D.top pos N k u
    rw [branch]
    exact guardDescription a ⟨rfl,rfl⟩ e.1 b (by simp)
  | cons a l ih =>
    obtain ⟨u,e,rfl⟩ := p s List.mem_cons_self
    obtain ⟨ok,b⟩ := D.top pos N k u
    obtain ⟨d,h,r,w⟩ := ih a (fun _ m => p _ (List.mem_cons_of_mem _ m))
    rw [branch]
    refine guardDescription ok ⟨rfl,rfl⟩ e.1 b ?_
    intro t m
    rw [List.mem_singleton.mp m]
    exact .inl ⟨branchGrade _ _ _,d,h,(D.view _).reanchor e.2 r,w⟩

def Realization (N : Params) (O : Order Y M) :=
  ∀ n x f, D.relation (N 1) (low B.h) n x f →
    (∀ i ∈ low B.h, n i ≤ N i) → ∀ t, Sized B.h N t → Rooted B.h (D.image x) n f 0 t →
    ∃ y, O.Real y t

/-- The last step of v5 Section 4, conditional on its finite-realization theorem.
All demands use the same certificate witness, even for arbitrarily long lists. -/
theorem chain {p} (c : (D.assemble).Certificate p)
    (pos : 1 ≤ B.h) (O : Order Y M) (real : D.Realization ((D.assemble).bounds p) O)
    (x : W) (s : M) (l) (all : ∀ a ∈ s::l, D.AtImage ((D.assemble).bounds p 1) x a) :
    ∃ y, O.img y = s ∧ O.Chain B.h y l := by
  let A := D.assemble
  let N := A.bounds p
  let R := D.reading N s
  have hi : B.h ∈ low B.h := low_mem.mpr ⟨pos,Nat.le_refl _⟩
  obtain ⟨ok,offer⟩ := D.top pos N (N 1) x
  obtain ⟨z,g,jg,_,_,keep⟩ := witness c R B.h hi x _ ok offer
  let n := fill B.h (topLetter (D.image x)).params N
  let b := branch B.h s l
  let t := Rose.node (Node.mk 0 (D.image z) (restrictN B.h 0 n)) [b]
  have bd (i) (m : i ∈ low B.h) : n i ≤ N i := by
    simp [n,fill,(low_mem.mp m).2]
  have st : Sized B.h N t := by
    rw [Sized,show t = Rose.node _ [b] from rfl,Rose.All]
    refine ⟨⟨Nat.zero_le _,?_⟩,fun _ e => List.mem_singleton.mp e ▸ branchSized _ _ s l⟩
    intro i m
    change restrictN B.h 0 n i ≤ _
    rw [restrictN,if_pos m]
    exact bd i m
  have rt : Rooted B.h (D.image z) n g 0 t := by
    refine ⟨rfl,rfl,rfl,?_⟩
    intro u m
    rw [List.mem_singleton.mp m]
    have bg : b.root.grade = B.h := branchGrade _ _ _
    rw [bg]
    exact ⟨hi,Nat.zero_le _,bg,keep B.h hi b (D.path pos N _ x s l all)⟩
  obtain ⟨v,hv⟩ := real n z g jg bd t st rt
  obtain ⟨y,_,hy⟩ := (O.atRoot.mp hv).2 b List.mem_cons_self
  exact ⟨y,O.fromBranch _ _ _ _ hy⟩
#print axioms chain
end Limits.Levels
end Direct
