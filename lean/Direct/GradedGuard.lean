import GradedReading
import DirectTargets

/-! # One root for every guard, via universal readings.

All comparisons in the guard argument are now handled by the single
tree of supplied letters. The finite cost induction is unchanged.
-/
namespace Direct.Limits.Levels
open Shape Tower
set_option autoImplicit false
variable {M W Y : Type} [TCS178.Sem M] [TCS178.Sem Y] {B : Limits}
    (D : Levels B M W) {p : Params}

/-- The chosen root depends on the middle factor, before any guard is specified. -/
theorem treeMiddle (table : Tables B M) (c : (D.assemble).Certificate p)
    (δ : M → Nat) (i) (hi : i ∈ low B.h)
    {x : W} {f : Family M} {n : Params}
    (j : D.relation ((D.assemble).bounds p 1) (low B.h) n x f)
    (bd : ∀ a ∈ low B.h, n a ≤ (D.assemble).bounds p a)
    (_room : n i+1 ≤ (D.assemble).bounds p i)
    (t : Concrete M) (gr : t.root.grade = i) (sz : Sized B.h ((D.assemble).bounds p) t)
    (rd : ∃ d, B.fits i (n i+1) d ∧ (D.view i).Real ((D.assemble).bounds p 1) x d ∧ Read t d)
    (lower : ∀ y, (D.view i).le ((D.assemble).bounds p 1) x y →
       δ (D.image y) = δ (D.image x) ∧ ∀ a ∈ low (i-1), (D.view a).le ((D.assemble).bounds p 1) y x) :
    let N := (D.assemble).bounds p
    ∃ z g m, D.relation (N 1) (low B.h) m z g ∧
      (∀ a ∈ low B.h, m a ≤ N a) ∧ Rooted B.h (D.image z) m g i t ∧
      δ (D.image z) = δ (D.image x) ∧
      (∀ a ∈ low (i-2), ∀ v, Sized B.h N v → Child f a v → Child g a v) ∧
      (1 < i → ∀ v, Sized B.h N v → Rooted B.h (D.image x) n f (i-1) v → Child g (i-1) v) := by
  let A := D.assemble
  let N := A.bounds p
  let K := N 1
  obtain ⟨il,ih⟩ := low_mem.mp hi
  have hp := (c.1 i hi).1
  have pk : p i ≤ K := Nat.le_trans (Nat.le_of_lt (D.big _ hp).1)
    (Nat.le_trans (D.big _ hp).2 (antitone c 1 i (by omega) il ih))
  have hk : 1 ≤ K := Nat.le_trans hp pk
  have mono (a) (ha : a ∈ low B.h) (b) (hb : b ∈ above B.h a) : N b ≤ N a :=
    antitone c a b (low_mem.mp ha).1 (Nat.le_of_lt (mem_above.mp hb).1) (mem_above.mp hb).2
  have old (a) (ha : a ∈ low B.h) (v) (s : Sized B.h N v) (u : Child f a v) :
      Read v (D.supplyTree hk ha (N a) x) := by
    obtain ⟨e,b,m,r⟩ := u
    exact D.supplyTree_of_real hk ha N (mono a ha) e s ((D.sound j a ha).2 b m).2 r
  obtain ⟨d,_,rt,read⟩ := rd
  have w := D.supplyTree_of_real hk hi N (mono i hi) gr sz rt read
  cases t with
  | node v cs =>
    change v.grade = i at gr
    obtain ⟨y,l,xy,supply,ok,rep,kids⟩ :=
      (D.supplyTree_step hk hi N x (cs := cs) gr sz).mp w
    obtain ⟨z,g,jg,im,src,req,new⟩ := D.treeWitness c hi y l ok supply
    obtain ⟨delta,rev⟩ := lower y xy
    -- At every old anchor x' above y, project the same reading to p_i.
    have add (a) (ha : a ∈ low B.h) (ai : a ≤ i) {x' : W} (yx : (D.view a).le K y x')
        {t : Concrete M} (h : Read t (D.supplyTree hk ha (N a) x')) :
        ∃ e, g a e ∧ Read t e := by
      have m : a ∈ low i := low_mem.mpr ⟨(low_mem.mp ha).1,ai⟩
      exact ⟨_,new _ m ha,D.supplyTree_project hp ha hk pk (N a)
        ((D.view a).lower _ _ _ _ hp pk yx) h⟩
    refine ⟨z,g,_,jg,?_,?_,by rw [im,← src]; exact delta,?_,?_⟩
    · intro a ha
      unfold fill
      split
      · exact Nat.le_refl _
      · exact ok.2 a (mem_above.mpr ⟨by omega,(low_mem.mp ha).2⟩)
    · refine ⟨gr,rep.1.trans im.symm,?_,?_⟩
      · intro a
        unfold restrictN fill
        by_cases m : a ∈ above B.h i
        · rw [if_pos m,if_neg (Nat.not_le.mpr (mem_above.mp m).1)]
          exact rep.2 a
        rw [if_neg m]
        exact Nat.zero_le _
      intro u m
      rcases kids u m with ⟨eq,r⟩|⟨lt,e,me,rd⟩
      · exact ⟨eq ▸ hi,by omega,rfl,by rw [eq]; exact add i hi (Nat.le_refl _) ((D.view i).refl _ _) r⟩
      · have h : u.root.grade ≤ B.h := by
          rw [Sized,Rose.All] at sz
          have a := sz.2 u m
          cases u
          rw [Rose.All] at a
          exact a.1.1
        exact ⟨low_mem.mpr ⟨by omega,h⟩,by omega,rfl,e,req _ (mem_above.mpr ⟨lt,h⟩) _ me,rd⟩
    · intro a ma t st child
      obtain ⟨lo,up⟩ := low_mem.mp ma
      have h : a ∈ low B.h := low_mem.mpr ⟨lo,by omega⟩
      exact ⟨child.1,add a h (by omega) (rev a (low_mem.mpr ⟨lo,by omega⟩))
        (old a h t st child)⟩
    · intro big t st guard
      have h : i-1 ∈ low B.h := low_mem.mpr ⟨by omega,by omega⟩
      refine ⟨guard.1,add (i-1) h (by omega) ((D.view _).refl _ _) ?_⟩
      obtain ⟨a,okA,supA,color,nums,lists⟩ := D.listGuard table c (D.image x) j bd (i-1) h
      rw [D.decoded] at color
      cases t with
      | node node descendants =>
        obtain ⟨gi,ci,ni,all⟩ := guard
        apply (D.supplyTree_step hk h N y (v := node) (cs := descendants) gi st).mpr
        refine ⟨x,a,rev _ (low_mem.mpr ⟨by omega,by omega⟩),supA,okA,
          ⟨ci.trans color.symm,fun a => by rw [nums]; exact ni a⟩,?_⟩
        intro u mu
        obtain ⟨grade,le,child⟩ := all u mu
        by_cases eq : u.root.grade = i-1
        · rw [Sized,Rose.All] at st
          exact .inl ⟨eq,old _ h u (st.2 u mu) (eq ▸ child)⟩
        obtain ⟨_,d,mem,r⟩ := child
        exact .inr ⟨by omega,d,lists _ (mem_above.mpr ⟨by omega,(low_mem.mp grade).2⟩) d mem,r⟩

theorem treeInputs (pos : 1 ≤ B.h) (table : Tables B M) (c : (D.assemble).Certificate p)
    {δ : M → Nat} (rev : D.Reversal δ) {O : Order Y M} (out : D.Output δ O) :
    RealData (N := (D.assemble).bounds p) (D.seq ((D.assemble).bounds p 1)).stage O where
  depth := out.depth
  limit i m := antitone c 1 i (by omega) (low_mem.mp m).1 (low_mem.mp m).2
  points := out.finite
  images x := by rw [← D.rootImage x]; exact out.images _
  insert := by
    let A := D.assemble
    let K := A.bounds p 1
    have a := (c.1 1 (low_mem.mpr ⟨by omega,pos⟩)).1
    have hk : 1 ≤ K := Nat.le_trans a (Nat.le_trans
      (Nat.le_of_lt (D.big _ a).1) (D.big _ a).2)
    rintro n x b j jb hj bd t gr sz ⟨d,⟨fit,w⟩,read⟩
    obtain ⟨_,room,small⟩ := bd.before
    let u := (D.seq K).rep x
    have eu : (D.seq K).eval u = x := (D.seq K).section_eq _
    have job : D.relation K (low B.h) n u (visible B b) := by
      refine ⟨b,?_,rfl⟩
      rw [eu]; exact jb
    have real := (D.same j K (n j+1) u fit).mpr (by rw [eu]; exact w)
    obtain ⟨z,_,m,⟨g,jg,rfl⟩,size,root,im,keep,guard⟩ :=
      D.treeMiddle table c δ j hj job small.bound room t gr sz ⟨d,fit,real,read⟩
        (rev K hk j hj u)
    have xu : D.image u = (D.seq K).img x := D.rootImage x
    rw [xu] at im guard
    refine ⟨(D.seq K).eval z,g,m,jg,size,?_,?_,keep,guard⟩
    · rw [D.img]; exact root
    · intro y v a b
      apply out.zero
      rw [a,b,D.img]; exact im

/-- The finite-realization induction is discharged here; it is not an
argument of sufficiency. The same certificate applies at every output. -/
theorem treeRealization (pos : 1 ≤ B.h) (table : Tables B M) (c : (D.assemble).Certificate p)
    {δ : M → Nat} (rev : D.Reversal δ) {O : Order Y M} (out : D.Output δ O) :
    D.Realization ((D.assemble).bounds p) O := by
  rintro n x _ ⟨b,jb,rfl⟩ bd t sz rt
  have R := D.treeInputs pos table c rev out
  have h := D.img ((D.assemble).bounds p 1) x
  rw [← h] at rt
  exact R.finite jb bd t sz rt

#print axioms treeMiddle
#print axioms treeRealization
end Direct.Limits.Levels
