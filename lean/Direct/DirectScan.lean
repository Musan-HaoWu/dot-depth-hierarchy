import DirectBounded
namespace Direct.Limits.System
open Tower Pool Levels
set_option autoImplicit false
variable {M W : Type} [TCS178.Sem M] {B : Limits} (S : System M W) (b : B.Exact M)

theorem scanIff (p : Params) :
    S.scan b p ↔ (S.levels b).assemble.Certificate p := by
  let D := S.levels b
  let N := D.assemble.bounds p
  constructor
  · rintro ⟨pos,read⟩
    refine ⟨pos,?_⟩
    rintro j hj n u _ ⟨pn,f,jf,rfl⟩
    have hn : n ∈ parameters B.h j N := params_iff.mpr pn
    obtain ⟨bn,bf⟩ := fitsParams hn (low_mem.mp hj).2
    let y := (S.seq (p j)).eval u
    have m := (D.seq (p j)).stage.vector S.all b jf
    obtain ⟨x,_,g,_,job,eq,keep,new⟩ := read j hj n hn y (by apply (S.seq (p j)).complete) f m
      ((S.jobIff b _ bn y f).mpr jf)
    have jg := (S.jobIff b _ bf x g).mp job
    let w := (S.seq (N 1)).rep x
    have e : (S.seq (N 1)).eval w = x := (S.seq (N 1)).onto x
    refine ⟨w,mask (B := B) (low B.h) g,⟨g,?_,rfl⟩,?_,?_,?_⟩
    · change Joint _ _ ((S.seq (N 1)).eval w) g
      rw [e]; exact jg
    · apply congrArg (Pool.index S.values)
      change S.image w = S.image u
      rw [← S.images (N 1),← S.images (p j) u,e]
      exact eq
    · intro i mi t mt
      have v := mem_above.mp mi
      have ft := (true_label _ jf i t mt.2).1
      exact ⟨low_mem.mpr ⟨by omega,v.2⟩,keep i mi t (diagrams_ok S.all _ _ _ ft) mt.2⟩
    · intro i mi t fit real
      have g1 := low_mem.mp mi
      have g2 : j ≤ B.h := (low_mem.mp hj).2
      exact ⟨low_mem.mpr ⟨g1.1,by omega⟩,new i mi t (diagrams_ok S.all _ _ _ fit) fit
        ((D.same _ _ _ u fit).mp real)⟩
  · rintro ⟨pos,c⟩
    refine ⟨pos,?_⟩
    intro j hj n hn u _ f _ q
    obtain ⟨bn,bf⟩ := fitsParams hn (low_mem.mp hj).2
    have jf := (S.jobIff b _ bn u f).mp q
    let w := (S.seq (p j)).rep u
    have e : (S.seq (p j)).eval w = u := (S.seq (p j)).onto _
    have old : D.assemble.Old j N (p j) n w (mask (B := B) (above B.h j) f) := by
      refine ⟨params_iff.mp hn,f,?_,rfl⟩
      change Joint _ n ((S.seq (p j)).eval w) f
      rw [e]; exact jf
    obtain ⟨z,_,⟨g,jg,rfl⟩,im,keep,new⟩ := c j hj n w _ old
    let x := (S.seq (N 1)).eval z
    refine ⟨x,(S.seq (N 1)).complete _,g,(D.seq (N 1)).stage.vector S.all b jg,
      (S.jobIff b _ bf x g).mpr jg,?_,?_,?_⟩
    · have m := Pool.index_inj (S.all (S.image z)) (S.all (S.image w)) im
      change (S.seq (N 1)).ord.img ((S.seq (N 1)).eval z) = _
      rw [S.images,m,← S.images (p j) w,e]
    · exact fun i mi t _ h => (keep _ mi t ⟨mi,h⟩).2
    · intro i mi t _ fit r
      apply And.right (a := i ∈ low B.h)
      apply new i mi t fit
      apply (D.same _ _ _ w fit).mpr
      change ((D.seq (p j)).stage.V i).Real _ ((S.seq (p j)).eval w) t
      rw [e]; exact r
#print axioms scanIff
end Direct.Limits.System
