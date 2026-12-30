import DirectSearch

/-! # Eventual reference precisions (Section 8)

The starting precisions of bad intervals are bounded. This is stronger
than finding an arbitrarily large successful starting precision.
-/
namespace Direct.Limits.Levels
open Shape
set_option autoImplicit false
variable {M W : Type} [TCS178.Sem M] {B : Limits} (D : Levels B M W)

/-- Reference precision lemma on the actual finite quotients. The
threshold depends on j and the upper bounds, before p, d, n, u or f
are chosen. Coverage includes all observation bounds. -/
theorem eventual_reference (one : D.One) {j : Nat} (hj : j ∈ low B.h) (N : Params) :
    ∃ p₀, 1 ≤ p₀ ∧ ∀ p, p₀ ≤ p → ∀ d, p ≤ d → ∀ n : Params,
      (∀ i, if i ∈ above B.h j then n i ≤ N i else n i = 0) →
      ∀ u f, Joint (D.seq p).stage.laws n u f →
        ∃ x g, Joint (D.seq d).stage.laws n x g ∧ (D.seq d).img x = (D.seq p).img u ∧
          (∀ i ∈ above B.h j, ∀ t, (f i).mem t → (g i).mem t) ∧
          ∀ i ∈ low j, ∀ m t, B.fits i m t → ((D.seq p).stage.V i).Real p u t →
            ((D.seq d).stage.V i).Real d x t := by
  let R := Tower.requests D.all (Pool.index D.values) (fun _ _ _ e => e) D.offers
  have fin : D.assemble.FiniteRows := by
    apply Tower.rows (B := B) D.all
    intro j N p n x f h i t e
    obtain ⟨_,b,hb,rfl⟩ := h
    exact ⟨e.1,(true_label _ hb _ _ e.2).1⟩
  obtain ⟨p₀,pos,event⟩ := Tower.eventual_reference R fin (D.liftOne one) N
    (low_mem.mp hj).1 (low_mem.mp hj).2
  refine ⟨p₀,pos,?_⟩
  intro p hp d pd n bound u f jf
  let w := (D.seq p).rep u
  have ew : (D.seq p).eval w = u := (D.seq p).section_eq u
  let I := above B.h j
  have old : D.assemble.Old j N p n w (mask (B := B) I f) :=
    ⟨bound,f,by rw [ew]; exact jf,rfl⟩
  obtain ⟨v,_,⟨g,jg,rfl⟩,im,keep,cover⟩ := (event p hp).2.2 d pd _ _ _ old
  refine ⟨(D.seq d).eval v,g,jg,?_,?_,?_⟩
  · rw [← ew,D.img,D.img]
    exact Pool.index_inj (D.all _) (D.all _) im
  · exact fun i hi t h => (keep i hi t ⟨hi,h⟩).2
  · intro i hi m t fit real
    apply (D.same i d m v fit).mp
    apply cover i hi m t fit
    apply (D.same i p m w fit).mpr
    rwa [ew]

#print axioms eventual_reference
end Direct.Limits.Levels
