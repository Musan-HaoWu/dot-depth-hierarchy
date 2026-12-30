import V6Base
import DirectQuotient
import V6SupplyTree

/-!
Forgetting the joint witnesses (v6, Lemma 4.9). A reading can start at any
slot. The supplier chosen at that slot must support all the higher branches
there, even if a branch uses the same request position several times.
-/
namespace Direct.Limits.QuotientData
open Shape
set_option autoImplicit false
variable {M W : Type} [TCS178.Sem M] (Q : QuotientData M W) (B : Limits) (q : Nat)

/-- The outer tree may have arbitrary size. At a requested higher grade
the list is bounded locally, using the parameter on the current letter. -/
theorem forgetReal {n : Nat} {x : Q.U} {i : Nat} (hi : i ∈ low B.h)
    {t : Concrete M} (gr : t.root.grade = i)
    {d : Dia M} (legal : d.All (Every (B.legal B.h i n)))
    (real : ((Q.level B q).stage.V i).Real q x d) (rd : Read t d) :
    Graded.Good B.h i t ∧ Q.ord.Supports x t := by
  cases t with
  | node v cs =>
    change v.grade = i at gr
    obtain ⟨il,ih⟩ := low_mem.mp hi
    obtain ⟨y,l,e,xy,supply,valid,rep,ve,re,kids⟩ := rd.slot legal real
    obtain ⟨im,truth,_⟩ := ((Q.level B q).fixed i hi n l valid y).mp supply
    rw [Q.agrees] at xy
    have children (u : Concrete M) (m : u ∈ cs) :
        (i ≤ u.root.grade ∧ Graded.Good B.h u.root.grade u) ∧ Q.ord.Supports y u := by
      rcases kids u m with ⟨same,w⟩|⟨lt,d,hd,r⟩
      · have e := same.trans gr
        obtain ⟨ok,s⟩ := forgetReal hi e ve re w
        exact ⟨⟨Nat.le_of_eq e.symm,by rwa [e]⟩,s⟩
      · have above' : u.root.grade ∈ above B.h i := by
          by_cases h : u.root.grade ∈ above B.h i
          · exact h
          rw [(emptyOutside valid h).2] at hd
          contradiction
        obtain ⟨ij,jh⟩ := mem_above.mp above'
        have hj : u.root.grade ∈ low B.h := low_mem.mpr ⟨by omega,jh⟩
        have fit := (B.nested _ _ valid u.root.grade).2 d hd
        obtain ⟨ok,s⟩ := forgetReal (n := l.params u.root.grade) (x := y) hj
          (t := u) rfl (all_imp _ fit.2 (fun _ a => a.2)) (truth _ d hd) r
        exact ⟨⟨Nat.le_of_lt ij,ok⟩,s⟩
    rw [Graded.Good]
    refine ⟨⟨gr,il,ih,fun u m => (children u m).1⟩,y,?_,?_⟩
    · change Q.ord.le v.grade x y
      rwa [gr]
    · apply Q.ord.atRoot.mpr
      exact ⟨im.symm.trans rep.1.symm,fun u m => (children u m).2⟩
termination_by sizeOf t
decreasing_by
  all_goals
    have lt' := List.sizeOf_lt_of_mem m
    simp_wf; subst_vars; try simp only [Rose.node.sizeOf_spec]
    omega

/-- Compatibility with the existential form used in v5. -/
theorem forgetWide {n : Nat} {x : Q.U} {i : Nat} (hi : i ∈ low B.h)
    {t : Concrete M} (gr : t.root.grade = i)
    (wide : Wide ((Q.level B q).stage.V i) q (B.legal B.h i n) x t) :
    Graded.Good B.h i t ∧ Q.ord.Supports x t := by
  obtain ⟨_,legal,real,rd⟩ := wide
  exact Q.forgetReal B q hi gr legal real rd

/-- All parameters are allowed. The target semantics forgets annotations,
but the argument never changes the annotation of any selected position. -/
theorem jointRead {n : Params} {x : Q.U} {f : Nat → Bag M B.h}
    (j : Joint (Q.level B q).stage.laws n x f) {i : Nat} (hi : i ∈ low B.h)
    {t : Concrete M} {d : Dia M} (mem : (f i).mem d) (gr : t.root.grade = i)
    (rd : Read t d) : Graded.Good B.h i t ∧ Q.ord.Supports x t := by
  obtain ⟨fit,real⟩ := true_label _ j i d mem
  exact Q.forgetReal B q (n := n i) hi gr (all_imp _ fit.2 (fun _ a => a.2)) real rd

#print axioms forgetReal
#print axioms forgetWide
#print axioms jointRead
end Direct.Limits.QuotientData
