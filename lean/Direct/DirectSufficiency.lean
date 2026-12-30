import DirectRealize
namespace Direct.Limits.Levels
open Shape Tower
set_option autoImplicit false
variable {M W Y : Type} [TCS178.Sem M] [TCS178.Sem Y] {B : Limits}
    (D : Levels B M W) {p : Params}

def Reversal (δ : M → Nat) :=
  ∀ k, 1 ≤ k → ∀ j ∈ low B.h, ∀ x y, (D.view j).le k x y →
    δ (D.image y) = δ (D.image x) ∧ ∀ i ∈ low (j-1), (D.view i).le k y x

structure Output (δ : M → Nat) (O : Order Y M) where
  depth : B.h ≤ O.depth
  images : ∀ w, ∃ y, O.img y = D.image w
  zero : ∀ y v, δ (O.img y) = δ (O.img v) → O.le 0 y v

theorem rootImage {k} (x : (D.seq k).U) :
    D.image ((D.seq k).rep x) = (D.seq k).img x := by
  rw [← D.img k, (D.seq k).section_eq]

theorem inputs (pos : 1 ≤ B.h) (table : Tables B M) (c : (D.assemble).Certificate p)
    {δ : M → Nat} (rev : D.Reversal δ) {O : Order Y M} (out : D.Output δ O) :
    RealData (N := (D.assemble).bounds p) (D.seq ((D.assemble).bounds p 1)).stage O where
  depth := out.depth
  limit i m := antitone c 1 i (by omega) (low_mem.mp m).1 (low_mem.mp m).2
  tables := table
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
      D.middle table c δ j hj job small.bound room t gr sz ⟨d,fit,real,read⟩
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
theorem realization (pos : 1 ≤ B.h) (table : Tables B M) (c : (D.assemble).Certificate p)
    {δ : M → Nat} (rev : D.Reversal δ) {O : Order Y M} (out : D.Output δ O) :
    D.Realization ((D.assemble).bounds p) O := by
  rintro n x _ ⟨b,jb,rfl⟩ bd t sz rt
  have R := D.inputs pos table c rev out
  have h := D.img ((D.assemble).bounds p 1) x
  rw [← h] at rt
  exact R.finite jb bd t sz rt

theorem sufficiency (pos : 1 ≤ B.h) (table : Tables B M) (c : (D.assemble).Certificate p)
    {δ : M → Nat} (rev : D.Reversal δ) {O : Order Y M} (out : D.Output δ O)
    (x : W) (s : M) (l) (all : ∀ a ∈ s::l, D.AtImage ((D.assemble).bounds p 1) x a) :
    ∃ y, O.img y = s ∧ O.Chain B.h y l :=
  D.chain c pos O (D.realization pos table c rev out) x s l all

#print axioms realization
end Direct.Limits.Levels
