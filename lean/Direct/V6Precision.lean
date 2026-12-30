import DirectConclusion
import V6Grade

/-! A uniform precision independent of the requested grade and output sets.
The decision machine may still use the larger precision in its report. -/
open LanguageBase.Generation LanguageBase.Generation.Ordinary
open LanguageBase.Generation.Effective
namespace DirectTests.Finite
open Precision Primrec Quotients Direct Direct.Limits LanguageBase
set_option autoImplicit false
set_option maxHeartbeats 2400000
attribute [local instance] asSem

/-- Select a whole successful vector, keeping its last coordinate. -/
theorem computeLast :
    ∃ f : Input → ℕ, Computable f ∧ ∀ x, 1 ≤ f x ∧
      ∀ z : ¬ Small x, ∀ i ∈ low x.2.1, (plan x z).R.S.Transfers i (f x) := by
  let P := fun (x : Input) (d : Report × List ℕ) => Trial plan x d.2 d.1
  have total (x) : ∃ d, P x d := by
    obtain ⟨r,l,t⟩ := trialTotal plan x
    exact ⟨(r,l),t⟩
  obtain ⟨f,c,t⟩ := select_total (P := P)
    (trial_semi fst (snd.comp snd) (fst.comp snd)) total
  have pr : Primrec (fun w : Input × (Report × List ℕ) =>
      max 1 (readList w.2.2 w.1.2.1)) :=
    nat_max.comp (const 1) (read_pr (snd.comp snd) (fst.comp (snd.comp fst)))
  refine ⟨_,pr.to_comp.comp (Computable.id.pair c),fun x => ⟨le_max_left _ _,?_⟩⟩
  intro z
  rcases (t x).2 with ⟨s,_,_⟩|⟨_,hp,_,_,a,_⟩
  · exact False.elim (z s)
  let A := plan x z
  have depth : ∀ k, 1 ≤ k → A.B.h ≤ (A.R.S.seq k).ord.depth := by
    rw [A.height]
    exact A.R.depth
  have pos : 1 ≤ A.B.h := by rw [A.height]; exact hp
  have all := A.R.S.allLevels A.b pos depth (by rw [A.height]; exact A.R.nested)
    ((A.R.S.treeCertificate A.b _).mp a)
  change ∀ i ∈ low x.2.1, A.R.S.Transfers i (max 1 (readList (f x).2 x.2.1))
  rw [← A.height,max_eq_right all.1]
  exact fun i hi => (all.2 i hi).1

structure GradeTable (x : Input) (K : ℕ) (rows : List (List ℕ)) : Prop where
  images : ClassTable x K rows
  membership (F : List ℕ) :
    accepts x.1 (x.2.2,F) ∈ basis (Fin x.1) x.2.1 ↔
      ∀ r ∈ rows, ∀ a ∈ r, ∀ b ∈ r, (a ∈ F ↔ b ∈ F)
  tuples {I T : Type} (f : ℕ → T) (s : I → T) :
    pointlike x.2.1 (fun w : Word x.1 => f (x.2.2.eval w)) s ↔
    ∃ a ∈ rows, ∀ i, ∃ v ∈ a, f v = s i
  covers {I : Type} (P : Set ℕ) (Q : I → Set ℕ) :
    Separating x (fun w => x.2.2.eval w ∈ P) (fun i w => x.2.2.eval w ∈ Q i) ↔
    ¬ ∃ a ∈ rows, (∃ v ∈ a, v ∈ P) ∧ ∀ i, ∃ v ∈ a, v ∈ Q i

theorem gradeTable (x : Input) {K rows} (h : ClassTable x K rows)
    (t : Moves x K (fun w => x.2.2.eval w)) : GradeTable x K rows := by
  refine ⟨h,fun F => ?_,h.tuple x t,h.cover x t⟩
  rw [stateCriterion x t]
  constructor
  · intro test r m a ha b hb
    obtain ⟨u,g⟩ := h.1 r m
    obtain ⟨v,p,rfl⟩ := (g a).mp ha
    obtain ⟨w,q,rfl⟩ := (g b).mp hb
    exact (test u v p).symm.trans (test u w q)
  · intro test u v e
    obtain ⟨r,m,g⟩ := h.2 u
    exact test r m _ ((g _).mpr ⟨u,fun _ _ => Iff.rfl,rfl⟩) _ ((g _).mpr ⟨v,e,rfl⟩)

/-- At every lower grade, use representatives of the original quotient. -/
theorem gradeImage (x : Input) {i : ℕ} (hi : i ≤ x.2.1) {k : ℕ} {L : List C} (h : reps x k L) (u : Word x.1) (s : ℕ) :
    s ∈ imageRow (atGrade x i) k L (code u) ↔ ∃ w, agrees (atGrade x i) k u w ∧ x.2.2.eval w = s := by
  classical
  unfold imageRow
  rw [List.mem_map]
  constructor
  · rintro ⟨q,m,e⟩
    obtain ⟨mq,ok⟩ := List.mem_filter.mp m
    obtain ⟨v,rfl⟩ := (valid_iff _).mp (h.2.1 q mq)
    exact ⟨v,(agrees_code (x := atGrade x i)).mpr (of_decide_eq_true ok),(output _ v).symm.trans e⟩
  · rintro ⟨w,same,rfl⟩
    obtain ⟨v,mv,e⟩ := reps_full h w
    have g : agrees (atGrade x i) k u v := by
      intro S m
      have z : S ∈ testsAt x k := Set.mem_iUnion₂.mpr ⟨i,Set.mem_Iic.mpr hi,m⟩
      exact ((quotient x k).reads _ _ e S z).symm.trans (same S m)
    exact ⟨_,List.mem_filter.mpr ⟨mv,decide_eq_true ((agrees_code (x := atGrade x i)).mp g)⟩,
      (output _ v).trans ((quotient x k).states _ _ e).symm⟩

theorem commonRows (x : Input) {i : ℕ} (hi : i ≤ x.2.1) {k : ℕ} {L : List C} (h : reps x k L) :
    ClassTable (atGrade x i) k (L.map (imageRow (atGrade x i) k L)) := by
  constructor
  · intro r m
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp m
    obtain ⟨v,rfl⟩ := (valid_iff _).mp (h.2.1 c hc)
    exact ⟨v,gradeImage x hi h v⟩
  · intro u
    obtain ⟨v,mv,e⟩ := reps_full h u
    refine ⟨_,List.mem_map.mpr ⟨_,mv,rfl⟩,?_⟩
    intro s
    rw [gradeImage x hi h v]
    apply exists_congr
    intro w
    refine and_congr ?_ Iff.rfl
    change (∀ S ∈ B (Fin x.1) i (k-1), w ∈ S ↔ v ∈ S) ↔
      (∀ S ∈ B (Fin x.1) i (k-1), w ∈ S ↔ u ∈ S)
    apply forall_congr'
    intro S
    apply forall_congr'
    intro m
    have z : S ∈ testsAt x k := Set.mem_iUnion₂.mpr ⟨i,Set.mem_Iic.mpr hi,m⟩
    exact iff_congr Iff.rfl ((quotient x k).reads _ _ e S z).symm

/-- One computable precision for the original DFA and a computable table
    for each requested grade. The empty alphabet and grade zero are included. -/
theorem simultaneousTables :
    ∃ f : Input → ℕ, Computable f ∧
    ∃ words : Input → List C, Computable words ∧
    ∃ rows : Input × ℕ → List (List ℕ), Computable rows ∧
      ∀ x, 1 ≤ f x ∧ reps x (f x) (words x) ∧ ∀ i, i ≤ x.2.1 →
        rows (x,i) = (words x).map (imageRow (atGrade x i) (f x) (words x)) ∧
        GradeTable (atGrade x i) (f x) (rows (x,i)) := by
  obtain ⟨f,c,h⟩ := computeLast
  obtain ⟨l,d,g⟩ := representatives
  have ag : Primrec (fun w : Input × ℕ => atGrade w.1 w.2) :=
    pair (fst.comp fst) (pair snd (snd.comp (snd.comp fst)))
  have r := d.comp (Computable.id.pair c)
  have a := ag.to_comp.pair (c.comp Computable.fst)
  have q : Primrec (fun z : (Input × ℕ) × List C =>
    z.2.map (imageRow z.1.1 z.1.2 z.2)) := imageRows_pr (fst.comp fst) (snd.comp fst) snd
  refine ⟨f,c,_,r,_,q.to_comp.comp (a.pair (r.comp Computable.fst)),
    fun x => ⟨(h x).1,g (x,f x),fun i hi => ⟨rfl,?_⟩⟩⟩
  apply gradeTable _ (commonRows x hi (g (x,f x)))
  by_cases sm : Small (atGrade x i)
  · exact stateMoves _ (smallMoves _ sm _)
  have z : ¬ Small x := by unfold Small at *; simp only [atGrade] at sm; omega
  have pos : 1 ≤ i := by unfold Small at sm; simp only [atGrade] at sm; omega
  have moves := gradeMoves x z hi ((h x).2 z i (low_mem.mpr ⟨pos,hi⟩))
  intro k hk u
  obtain ⟨v,j⟩ := moves k hk u
  refine ⟨v,fun w e => ?_⟩
  obtain ⟨w',r,b⟩ := j w e
  exact ⟨w',r,(quotient x 0).states _ _ b⟩

#print axioms computeLast
#print axioms simultaneousTables
end DirectTests.Finite
