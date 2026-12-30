import DirectExecute
open LanguageBase.Generation LanguageBase.Generation.Ordinary
open LanguageBase.Generation.Effective
namespace DirectTests.Finite
open Precision Primrec
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z]
open Direct Direct.Shape Direct.Pool
open Limits

attribute [local irreducible] runAt attempt reps checkAt
theorem run_pr {x : X → Input} {p t : X → List ℕ} {j : X → ℕ} {L U V : X → List C}
    (a : Primrec x) (b : Primrec p) (c : Primrec t) (m : Primrec j)
    (l : Primrec L) (u : Primrec U) (v : Primrec V) :
    PrimrecPred fun z => runAt (x z) (p z) (t z) (j z) (L z) (U z) (V z) := by
  unfold runAt
  exact checkAt_pr (setup_pr a (read_pr b m) l u b c)
    (setup_pr a (bounds_pr b c (const 1)) l v b c) m b c

theorem performed_semi {x : X → Input} {p t : X → List ℕ} {j : X → ℕ}
    (a : Primrec x) (b : Primrec p) (c : Primrec t) (m : Primrec j) (r : Prop) :
    Semi fun z => performed (x z) (p z) (t z) (j z) r := by
  unfold performed
  apply Semi.ex
  apply Semi.ex
  apply Semi.ex
  apply Semi.prim
  have h : Primrec fun z : ((X × List C) × List C) × List C => z.1.1.1 := fst.comp (fst.comp fst)
  apply PrimrecPred.and (reps_pr (a.comp h) (const 0) (snd.comp (fst.comp fst)))
  apply PrimrecPred.and (reps_pr (a.comp h) ((read_pr b m).comp h) (snd.comp fst))
  apply PrimrecPred.and (reps_pr (a.comp h) ((bounds_pr b c (const 1)).comp h) snd)
  apply prim_iff (run_pr (a.comp h) (b.comp h) (c.comp h) (m.comp h)
    (snd.comp (fst.comp fst)) (snd.comp fst) snd)
  by_cases q : r
  · exact (Primrec.eq.comp (const 0) (const 0)).of_eq (by simp [q])
  · exact (Primrec.eq.comp (const 0) (const 1)).of_eq (by simp [q])

def pass (x : Input) (p t : List ℕ) :=
  ∀ j ∈ low x.2.1, performed x p t j True
def failTest (x : Input) (p t : List ℕ) :=
  ∃ j ∈ low x.2.1, performed x p t j False

theorem pass_iff {x p t} (a : admissible x p t) (v : nums x p t) :
    pass x p t ↔ rowsCheck x p t := by
  rw [rows_iff a.1]
  exact forall_congr' fun j => forall_congr' fun h =>
    (performed_iff a.1 a v h True).trans (by simp)
theorem fail_iff {x p t} (a : admissible x p t) (v : nums x p t) :
    failTest x p t ↔ ¬ rowsCheck x p t := by
  classical
  rw [rows_iff a.1]
  simp only [not_forall]
  constructor
  · rintro ⟨j,m,u⟩
    exact ⟨j,m,((performed_iff a.1 a v m False).mp u).mp⟩
  · rintro ⟨j,m,u⟩
    exact ⟨j,m,(performed_iff a.1 a v m False).mpr ⟨u,False.elim⟩⟩

theorem pass_semi {x : X → Input} {p t : X → List ℕ} (a : Primrec x) (b : Primrec p) (c : Primrec t) :
    Semi fun z => pass (x z) (p z) (t z) := by
  unfold pass
  apply Semi.all_mem (grades_pr (fst.comp (snd.comp a)))
  exact performed_semi (a.comp fst) (b.comp fst) (c.comp fst) snd True
theorem fail_semi {x : X → Input} {p t : X → List ℕ} (a : Primrec x) (b : Primrec p) (c : Primrec t) :
    Semi fun z => failTest (x z) (p z) (t z) := by
  unfold failTest
  apply Semi.some_mem (grades_pr (fst.comp (snd.comp a)))
  exact performed_semi (a.comp fst) (b.comp fst) (c.comp fst) snd False

theorem attempt_semi {x : X → Input} {p t : X → List ℕ} (a : Primrec x) (b : Primrec p) (c : Primrec t) :
    Semi fun z => attempt (x z) (p z) (t z) := by
  apply ((Semi.prim (admissible_pr a b c)).and ((nums_semi a b c).and (pass_semi a b c))).of_eq
  intro z
  unfold attempt
  exact and_congr_right fun h => and_congr_right fun l => pass_iff h l

theorem inner_done : Inner := attempt_semi fst (fst.comp snd) (snd.comp snd)
theorem uniform_test : FiniteTest plan := vector_test inner_done
#print axioms uniform_test
end DirectTests.Finite
