import DirectKernelCode
open LanguageBase.Generation LanguageBase.Generation.Ordinary
open LanguageBase.Generation.Effective
namespace DirectTests.Finite
open Precision Primrec
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z]

variable {x : Input} {k d : ℕ} {u v : Word x.1}

theorem act_run {a : ℕ} (D : Program) (s : D.State) (w : Word a) :
    ((D.trans a w).act s).val = run D.step s.val w := by
  induction w using word_induction with
  | nil => rw [map_one]; rfl
  | snoc u b ih =>
    rw [run_snoc,← ih,map_mul,Program.trans,FreeMonoid.lift_eval_of]
    rfl

theorem action_iff {a : ℕ} (D : Program) (s t : Word a) :
    action D (code s) (code t) ↔ D.trans a s = D.trans a t := by
  constructor
  · intro p
    have e : (D.trans a s).act = (D.trans a t).act := by
      funext i
      apply Subtype.ext
      rw [act_run,act_run,← exec_code,← exec_code]
      exact p i.val i.property
    exact congrArg Action.mk e
  · intro e i hi
    rw [exec_code,exec_code,← act_run D (⟨i,hi⟩ : D.State),
      ← act_run D (⟨i,hi⟩ : D.State), e]

theorem testsCode_iff :
    testsCode x k (code u) (code v) ↔ same x k u v := by
  rw [same_iff]
  simp only [testsCode,Nat.lt_succ_iff,test_iff]

theorem grid_iff (hu : (code u).length ≤ d) (hv : (code v).length ≤ d) :
    (code u,code v) ∈ grid x (box x.1 d) k ↔ kernel x k u v := by
  classical
  induction k generalizing u v with
  | zero =>
    have m : (code u,code v) ∈ (box x.1 d).product (box x.1 d) := List.mem_product.mpr ⟨inside u hu,inside v hv⟩
    rw [kernel_zero]
    change (code u,code v) ∈ ((box x.1 d).product (box x.1 d)).filter
      (fun z => decide (testsCode x 0 z.1 z.2 ∧ action x.2.2 z.1 z.2)) ↔ _
    rw [List.mem_filter,decide_eq_true_eq,and_iff_right m]
    exact and_congr testsCode_iff (action_iff _ _ _)
  | succ k ih =>
    let A := box x.1 d
    let T := grid x A k
    have m : (code u,code v) ∈ A.product A :=
      List.mem_product.mpr ⟨inside u hu,inside v hv⟩
    change (code u,code v) ∈ (A.product A).filter
      (fun z => decide (checkRow x A k T z.1 z.2)) ↔ _
    rw [List.mem_filter,decide_eq_true_eq,and_iff_right m,kernel_succ,checkRow]
    dsimp only [T,A]
    rw [testsCode_iff,ih hu hv,cuts_iff (P := kernel x k) hu hv
      (fun _ _ => ih),cuts_iff (P := kernel x k) hv hu (fun _ _ => ih)]

theorem equiv_iff : equiv x k (code u) (code v) ↔
    (quotient x k).β u = (quotient x k).β v := by
  rw [beta_iff]
  exact grid_iff (by omega) (by omega)

theorem agrees_code : agrees x k u v ↔
    test x.1 x.2.1 (k-1) (code u) (code v) ∧
    test x.1 x.2.1 (k-1) (code v) (code u) := by
  rw [test_iff,test_iff,agrees,sameB]
#print axioms equiv_iff
end DirectTests.Finite
