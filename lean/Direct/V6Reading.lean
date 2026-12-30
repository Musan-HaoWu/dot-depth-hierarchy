import V6SupplyTree
import DirectDescribe

/-! # Reading through a certificate (v6, Lemma 5.6)

An input diagram can exceed the prescribed outer bound. Each visited
slot of a bounded reading has legal parameters, and all unused slots
can be ignored. The resulting single tree survives projection.
-/
namespace Direct.Limits.Levels
open Shape Tower
set_option autoImplicit false
variable {M W : Type} [TCS178.Sem M] {B : Limits} (D : Levels B M W)
variable {k i : Nat} (hk : 1 ≤ k) (hi : i ∈ low B.h)

/-- A bounded reading of any true diagram is read directly from the
universal tree. No bound on the size or letters of the containing
diagram is required because the view supplies only legal letters. -/
theorem supplyTree_of_real (N : Params)
    (anti : ∀ j ∈ above B.h i, N j ≤ N i) {x : W} {t : Concrete M} {d : Dia M}
    (gr : t.root.grade = i) (sz : Sized B.h N t)
    (real : (D.view i).Real k x d) (rd : Read t d) :
    Read t (D.supplyTree hk hi (N i) x) := by
  cases t with
  | node v cs =>
    change v.grade = i at gr
    apply (D.supplyTree_step hk hi N x gr sz).mpr
    have triv : d.All (Every (fun _ => True)) :=
      all_imp _ (allTrue d) (fun _ _ _ _ => trivial)
    obtain ⟨y,l,_,xy,s,_,rep,_,ry,kids⟩ := rd.slot triv real
    obtain ⟨m,legal⟩ := s.1
    rw [Sized,Rose.All] at sz
    have limits (j) (mj : j ∈ above B.h i) : l.params j ≤ N j := by
      rw [← rep.2]
      exact sz.1.2 j (by rwa [gr])
    have ok : allowed (B := B) N i l := by
      refine ⟨construct hi (fun j hj => emptyOutside legal hj) ?_,limits⟩
      intro j mj
      exact ⟨Nat.le_trans (limits _ mj) (anti _ mj),(coord legal j).2,
        (B.nested _ _ legal j).2⟩
    refine ⟨y,l,xy,s,ok,rep,?_⟩
    intro t mt
    rcases kids t mt with ⟨eq,r'⟩|⟨lt,rest⟩
    · exact .inl ⟨eq.trans gr,supplyTree_of_real N anti (eq.trans gr) (sz.2 t mt) ry r'⟩
    exact .inr ⟨by omega,rest⟩
termination_by sizeOf t
decreasing_by
  have lt := List.sizeOf_lt_of_mem mt
  simp_wf; subst_vars; try simp only [Rose.node.sizeOf_spec]
  omega

/-- At fixed observation bound the same reading works at any coarser
precision and any lower anchor. -/
theorem supplyTree_project {m : Nat} (hm : 1 ≤ m) (km : k ≤ m) (n : Nat)
    {x y : W} (xy : (D.view i).le k x y) {t : Concrete M}
    (r : Read t (D.supplyTree hm hi n y)) :
    Read t (D.supplyTree hk hi n x) := by
  obtain ⟨_,ok,real,_⟩ := D.supplyTree_spec hm hi n y
  have moved := D.assemble.down i k m y _ (low_mem.mp hi).1 (low_mem.mp hi).2 hk km real
  have f := (D.view i).reanchor xy moved
  have map := (D.supplyTree_spec hk hi n x).2.2.2.2 _ ok f
  have h := r.through map
  rwa [trim_id] at h

variable {p : Params}

/-- A single joint witness includes a whole supplied universal tree
for each new grade. Old requests, including zero parameters, survive. -/
theorem treeWitness (c : D.assemble.Certificate p)
    {j : Nat} (hj : j ∈ low B.h) (u : W) (l : Letter M)
    (ok : allowed (B := B) (D.assemble.bounds p) j l)
    (s : (D.view j).sup (D.assemble.bounds p 1) u l) :
    let N := D.assemble.bounds p
    ∃ z g, D.relation (N 1) (low B.h) (fill j l.params N) z g ∧
      D.image z = l.image ∧ D.image u = l.image ∧
      (∀ a ∈ above B.h j, ∀ d ∈ l.req a, g a d) ∧
      ∀ a ∈ low j, ∀ h : a ∈ low B.h,
        g a (D.supplyTree (c.1 j hj).1 h (N a) u) := by
  let A := D.assemble
  let N := A.bounds p
  let R := D.reading N (D.image u)
  obtain ⟨lo,up⟩ := low_mem.mp hj
  obtain ⟨pos,bd⟩ := c.1 j hj
  have cost := A.large _ pos
  have pk := Nat.le_trans (Nat.le_trans (Nat.le_of_lt cost.1) cost.2)
    (antitone c 1 j (by omega) lo up)
  obtain ⟨im,f,jf,req⟩ := R.input j hj (p j) pos u l ok (R.earlier _ hj _ _ pos pk _ _ s)
    (fun a h => by
      obtain ⟨lt,ah⟩ := mem_above.mp h
      exact Nat.le_trans (antitone c (j+1) a (by omega) lt ah) (bd (by omega)))
  obtain ⟨z,g,jg,eq,keep,new⟩ := c.2 j hj l.params u f jf
  have dec (w : W) : R.decode (A.α w) = D.image w := D.decoded _ _ _
  refine ⟨z,g,jg,(dec z).symm.trans ((congrArg R.decode eq).trans im),
    (dec u).symm.trans im,fun a h d m => keep _ h _ (req _ h _ m),?_⟩
  intro a m ha
  have room : D.r (p j) ≤ N a :=
    Nat.le_trans cost.2 (antitone c a j (low_mem.mp m).1 (low_mem.mp m).2 up)
  obtain ⟨_,_,real,fit,_⟩ := D.supplyTree_spec pos ha (N a) u
  exact new _ m _ (fit (Nat.le_succ_of_le room)) real

#print axioms supplyTree_of_real
#print axioms supplyTree_project
#print axioms treeWitness
end Direct.Limits.Levels
