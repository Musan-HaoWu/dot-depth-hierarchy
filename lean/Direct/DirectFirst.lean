import DirectTails
open LanguageBase.Generation LanguageBase.Generation.Ordinary
open LanguageBase.Generation.Effective
namespace DirectTests.Finite
open Precision Primrec
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z]
open Direct Direct.Shape Direct.Pool
open Limits

attribute [local instance] asSem
variable {x : Input} {p t : List ℕ}

theorem same_attempt (z : ¬ Small x) {v : List ℕ} (a : nums x p t) (b : nums x p v) :
    attempt x p t ↔ attempt x p v := by
  have e := (bounds_eq z a).trans (bounds_eq z b).symm
  unfold attempt admissible rowsCheck
  rw [e,and_iff_right a,and_iff_right b]

theorem no_success :
    ¬ success x p ↔ Small x ∨ ∃ t, nums x p t ∧
      (¬admissible x p t ∨ failTest x p t) := by
  classical
  constructor
  · intro h
    by_cases z : Small x
    · exact .inl z
    obtain ⟨t,m⟩ := nums_exist z p
    refine .inr ⟨t,m,?_⟩
    by_cases a : admissible x p t
    · exact .inr ((fail_iff a m).mpr (fun e => h ⟨_,a,m,e⟩))
    exact .inl a
  · rintro h ⟨v,w⟩
    rcases h with z|⟨t,m,h⟩
    · exact w.1.1 z
    have q := (same_attempt w.1.1 w.2.1 m).mp w
    exact h.elim (fun e => e q.1) (fun e => (fail_iff q.1 m).mp e q.2.2)

theorem success_semi {x : X → Input} {p : X → List ℕ} (a : Primrec x) (b : Primrec p) :
    Semi fun z => success (x z) (p z) := by
  unfold success
  apply Semi.ex
  exact attempt_semi (a.comp fst) (b.comp fst) snd
theorem failTail_semi {x : X → Input} {p : X → List ℕ} (a : Primrec x) (b : Primrec p) :
    Semi fun z => ¬ success (x z) (p z) := by
  simp only [no_success]
  apply Semi.or (Semi.prim (small_pr a))
  apply Semi.ex
  exact (nums_semi (a.comp fst) (b.comp fst) snd).and
    ((Semi.prim (admissible_pr (a.comp fst) (b.comp fst) snd).not).or
      (fail_semi (a.comp fst) (b.comp fst) snd))

def batch (x : Input) (n : ℕ) :=
  Small x ∨ ∃ p ∈ tails x.2.1 (n+1), success x p

theorem batch_exists (x : Input) : ∃ n, batch x n := by
  by_cases z : Small x
  · exact ⟨0,.inl z⟩
  obtain ⟨n,h,e⟩ := successful_tail x z
  exact ⟨n-1,.inr (by rw [Nat.sub_add_cancel h];exact e)⟩

theorem batch_neg {x : X → Input} {n : X → ℕ} (a : Primrec x) (b : Primrec n) :
    Semi fun z => ¬ batch (x z) (n z) := by
  simp only [batch,not_or,not_exists,not_and]
  apply Semi.and (Semi.prim (small_pr a).not)
  apply Semi.all_mem (tails_pr (fst.comp (snd.comp a)) (nat_add.comp b (const 1)))
  exact failTail_semi (a.comp fst) snd

theorem batch_computable : ComputablePred (fun z : Input × ℕ => batch z.1 z.2) := by
  apply Semi.computable _ (batch_neg fst snd)
  unfold batch
  apply Semi.or (Semi.prim (small_pr fst))
  apply Semi.some_mem (tails_pr (fst.comp (snd.comp fst)) (nat_add.comp snd (const 1)))
  exact success_semi (fst.comp fst) snd

def First (x : Input) (n : ℕ) := batch x n ∧ ∀ m < n, ¬ batch x m
theorem first_batch :
    ∃ f : Input → ℕ, Computable f ∧ ∀ x, First x (f x) := by
  classical
  let yes := fun (x : Input) (n : ℕ) => decide (batch x n)
  have h : Computable₂ yes := Computable₂.mk batch_computable.decide
  let find := fun x => Nat.rfind fun n => Part.some (yes x n)
  have e : Partrec find := Partrec.rfind h.partrec
  have dom (x : Input) : (find x).Dom := by
    obtain ⟨n,g⟩ := batch_exists x
    exact Nat.rfind_dom.mpr ⟨n,by simp [yes,g],fun _ => Part.some_dom _⟩
  let f := fun x => (find x).get (dom x)
  have k (x) : f x ∈ find x := Part.get_mem _
  refine ⟨f,e.of_eq_tot k,fun x => ⟨?_,?_⟩⟩
  · have a := Nat.rfind_spec (k x)
    simpa [yes] using a
  · intro m hm
    have a := Nat.rfind_min (k x) hm
    simpa [yes] using a
#print axioms first_batch
end DirectTests.Finite
