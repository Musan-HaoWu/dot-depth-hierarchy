import DirectCandidate
namespace Direct.Limits.System
open Tower Pool Levels Universal
set_option autoImplicit false
variable {M W : Type} [TCS178.Sem M] {B : Limits} (S : System M W) (b : B.Exact M)

/-- Appendix A, step (iii). All new coordinates are checked on the universal
tree at the reference precision. No quantification over arbitrary guards. -/
def treeScan (p : Params) :=
  let N := (S.levels b).assemble.bounds p
  (∀ j ∈ low B.h, 1 ≤ p j ∧ (j < B.h → N (j+1) ≤ p j)) ∧
  ∀ j ∈ low B.h, ∀ n ∈ parameters B.h j N, ∀ u ∈ (S.seq (p j)).points,
  ∀ f ∈ B.vectors S.values n, S.job b (p j) n u f →
    ∃ x ∈ (S.seq (N 1)).points, ∃ g ∈ B.vectors S.values (fill j n N),
      S.job b (N 1) (fill j n N) x g ∧
      (S.seq (N 1)).ord.img x = (S.seq (p j)).ord.img u ∧
      (∀ i ∈ above B.h j, ∀ t ∈ Pool.diagrams B S.values i (n i), (f i).mem t → (g i).mem t) ∧
      (∀ i ∈ low j, (g i).mem
        ((S.levels b).assemble.tree i (p j) ((S.seq (p j)).rep u)))

theorem treeScanIff (p : Params) : S.treeScan b p ↔ S.scan b p := by
  let D := S.levels b
  let A := D.assemble
  let N := A.bounds p
  have cmp (pos : ∀ j ∈ low B.h, 1 ≤ p j ∧ (j < B.h → N (j+1) ≤ p j))
      (i j) (lo : 1 ≤ i) (le : i ≤ j) (hi : j ≤ B.h) : N j ≤ N i := by
    induction le with
    | refl => exact Nat.le_refl _
    | @step j m ih =>
      have w := pos j (low_mem.mpr ⟨Nat.le_trans lo m,Nat.le_trans (Nat.le_succ j) hi⟩)
      have h := A.large _ w.1
      exact Nat.le_trans (w.2 hi)
        (Nat.le_trans (Nat.le_trans (Nat.le_of_lt h.1) h.2) (ih (Nat.le_trans (Nat.le_succ j) hi)))
  have eq (pos : ∀ j ∈ low B.h, 1 ≤ p j ∧ (j < B.h → N (j+1) ≤ p j))
      (j) (m : j ∈ low B.h) (n) (e : n ∈ parameters B.h j N)
      (u : (S.seq (p j)).U) (x : (S.seq (N 1)).U) (g)
      (q : S.job b (N 1) (fill j n N) x g) (i) (mi : i ∈ low j) :
      (g i).mem (A.tree i (p j) ((S.seq (p j)).rep u)) ↔
      ∀ t ∈ Pool.diagrams B S.values i (N i), B.fits i (N i) t →
        ((D.seq (p j)).stage.V i).Real (p j) u t → (g i).mem t := by
    obtain ⟨li,ij⟩ := low_mem.mp mi
    obtain ⟨_,jh⟩ := low_mem.mp m
    have pj := (pos j m).1
    have r : A.r (p j) ≤ N i := Nat.le_trans (A.large _ pj).2 (cmp pos i j li ij jh)
    have jg := (S.jobIff b _ (fitsParams e jh).2 _ _).mp q
    have adm := ((D.seq (N 1)).stage.jointAdm b.grow jg i).good b.grow
    rw [show fill j n N i = N i from if_pos ij] at adm
    let w := (S.seq (p j)).rep u
    have pt := finite_test (A.univ i (p j) w li (Nat.le_trans ij jh) pj) _ _ adm r
    have map (t) (h : B.fits i (N i) t) :
        (A.V i).Real (p j) w t ↔ ((D.seq (p j)).stage.V i).Real (p j) u t := by
      rw [show A.V = D.view from rfl,D.same i (p j) (N i) w h]
      change ((D.seq (p j)).stage.V i).Real _ ((S.seq (p j)).eval w) _ ↔ _
      unfold w; rw [(S.seq (p j)).onto]
    exact ⟨fun d t _ h v => pt.mpr d t h ((map t h).mpr v),
      fun f => pt.mp (fun t h v => f t (diagrams_ok S.all _ _ _ h) h ((map t h).mp v))⟩
  constructor
  · rintro ⟨pos,chk⟩
    refine ⟨pos,?_⟩
    intro j m n e u a f z r
    obtain ⟨x,c,g,d,q,im,k,h⟩ := chk j m n e u a f z r
    exact ⟨x,c,g,d,q,im,k,fun i mi => (eq pos j m n e u x g q i mi).mp (h i mi)⟩
  · rintro ⟨pos,chk⟩
    refine ⟨pos,?_⟩
    intro j m n e u a f z r
    obtain ⟨x,c,g,d,q,im,k,h⟩ := chk j m n e u a f z r
    exact ⟨x,c,g,d,q,im,k,fun i mi => (eq pos j m n e u x g q i mi).mpr (h i mi)⟩

theorem treeCertificate (p : Params) :
    S.treeScan b p ↔ (S.levels b).assemble.Certificate p :=
  (S.treeScanIff b p).trans (S.scanIff b p)
#print axioms treeCertificate
end Direct.Limits.System
