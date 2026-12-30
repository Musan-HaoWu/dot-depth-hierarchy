import V6ChainFrame
import V6ChainSlots
import V6Guard
import V6Compat

/-! Section 5.7. Sufficiency uses only the last coordinate. The proof
does not require the target refinement hypothesis of Section 5.8. -/
namespace Direct.Limits.System
open Graded Shape Tower
set_option autoImplicit false
variable {M W : Type} [TCS178.Sem M] {B : Limits}
    (S : System M W) (b : B.Exact M) (pos : 1 ≤ B.h)
    (depth : ∀ k, 1 ≤ k → B.h ≤ (S.seq k).ord.depth)
    {p : Params} (c : (S.levels b).assemble.Certificate p)
include pos depth c

/-- Transfer at the last reference precision. The repeated chain has
one occurrence of each distinct colour per round, and exactly as many
rounds as there are points of the target quotient. -/
theorem topChain : S.Transfers B.h (p B.h) := by
  intro k hk x
  let D := S.levels b
  let N := D.assemble.bounds p
  let P := S.seq (p B.h)
  let Q := S.seq k
  let w := P.rep x
  have hh : B.h ∈ low B.h := low_mem.mpr ⟨pos,Nat.le_refl _⟩
  obtain ⟨ss,d,ne,_,colors,fit,truth,erase,tag⟩ := P.chainSlots b pos (p B.h) (N B.h) x
  have real : (D.view B.h).Real (p B.h) w d := by
    apply (D.same _ _ _ _ fit).mpr
    change ((D.seq (p B.h)).stage.V B.h).Real (p B.h) (P.eval (P.rep x)) _
    rw [P.onto]
    exact truth
  have big : 1 ≤ Q.frame.points.length :=
    List.length_pos_of_mem (Q.frame.complete (Q.eval w))
  obtain ⟨t,one,g,r,_⟩ := Frame.test_height (Template.colorNode_wf hh ne) big
  change Good B.h B.h t at g
  have gr : t.root.grade = B.h := by cases t; rw [Good] at g; exact g.1
  have rd := tag t (by rw [erase]; exact r)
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
  let a := retag B.h 0 t
  let T := Rose.node (Node.mk 0 (D.image z) (restrictN B.h 0 n)) [a]
  have sz : Sized B.h N T := by
    rw [Sized,show T = Rose.node _ [a] from rfl,Rose.All]
    have gt : Good B.h t.root.grade t := by rwa [gr]
    have sa : Sized B.h N a := retag_sized (fun _ _ => Nat.zero_le _) gt
    refine ⟨⟨Nat.zero_le _,?_⟩,fun _ e => List.mem_singleton.mp e ▸ sa⟩
    intro i m
    change restrictN B.h 0 n i ≤ _
    rw [restrictN,if_pos m]
    exact bd i m
  have rt : Rooted B.h (D.image z) n F 0 T := by
    refine ⟨rfl,rfl,rfl,?_⟩
    intro u m
    rw [List.mem_singleton.mp m]
    have same : a.root.grade = B.h := (retag_grade _ _ _).trans gr
    rw [same]
    exact ⟨hh,Nat.zero_le _,same,d,fresh _ hh d fit real,rd⟩
  obtain ⟨y,e⟩ := D.treeRealization pos b.tables c (S.reversal b) (S.output b k hk (depth k hk))
    n z F joint bd T sz rt
  have sup : Q.ord.Supports y t := unretag Q.ord ((Q.ord.atRoot.mp e).2 a List.mem_cons_self)
  obtain ⟨v,_,pal⟩ := P.frame.repeatedChain Q.frame (x := x) pos colors one
    ((Q.supports_iff y t).mpr sup)
  refine ⟨v,?_⟩
  rintro s ⟨u,xu,ux,im⟩
  obtain ⟨v',a1,a2,co⟩ := pal u xu ux
  exact ⟨v',a1,a2,co.trans im⟩

/-- Theorem 5.3, both output precisions. -/
theorem chainSufficiency :
    let K := (S.levels b).assemble.bounds p 1
    1 ≤ p B.h ∧ S.Transfers B.h (p B.h) ∧ p B.h ≤ K ∧ S.Transfers B.h K := by
  let D := S.levels b
  have hh : B.h ∈ low B.h := low_mem.mpr ⟨pos,Nat.le_refl _⟩
  have hp := (c.1 B.h hh).1
  have big := D.big (p B.h) hp
  have pq : p B.h ≤ D.assemble.bounds p 1 :=
    Nat.le_trans (Nat.le_of_lt big.1) (Nat.le_trans big.2
      (antitone c 1 B.h (Nat.le_refl _) pos (Nat.le_refl _)))
  have tr := S.topChain b pos depth c
  refine ⟨hp,tr,pq,?_⟩
  intro k hk x
  obtain ⟨y,m⟩ := tr k hk (S.proj _ _ x)
  refine ⟨y,?_⟩
  rintro a ⟨z,xz,zx,iz⟩
  exact m a ⟨_,S.le _ _ hp pq B.h _ _ xz,S.le _ _ hp pq B.h _ _ zx,
    (S.preserves _ _ hp pq z).trans iz⟩

#print axioms topChain
#print axioms chainSufficiency
end Direct.Limits.System
