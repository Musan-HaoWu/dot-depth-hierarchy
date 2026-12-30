import DirectTests
import DirectTransfer
open Set LanguageBase.Generation LanguageBase.Generation.Ordinary
open LanguageBase.Generation.Effective
open scoped Pointwise
namespace DirectTests
open Precision Quotients
set_option autoImplicit false
variable {A : Type} {i j n : ℕ} {u v : FreeMonoid A} {x : Input} {k : ℕ}

theorem lower (lt : i < j) (e : Theory (pos A j n) u v) :
    Theory (pos A i n) v u := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases l : i < j
    · exact ih l (descend e)
    have ij : i = j := by omega
    subst j
    have p : Theory (B A i n) u v := fun _ m => e _ (gap m)
    cases i with
    | zero => exact initial_theory.mpr (initial_theory.mp p).symm
    | succ i => exact (BoolExpr.theory.mp p).2

theorem contexts (s : Theory (pos A i n) u v) {a b : FreeMonoid A}
    (t : Theory (pos A i n) a b) : Theory (pos A i n) (u*a) (v*b) := by
  have f := context (closed_pos i n) s 1 a
  have g := context (closed_pos i n) t v 1
  rw [one_mul,one_mul] at f
  rw [mul_one,mul_one] at g
  exact f.trans g

theorem up [Finite A] (w : FreeMonoid A) (i n : ℕ) :
    {v | Theory (H A i n) w v} ∈ H A i n := by
  have fin : (H A i n).Finite := stage_fin (fun s => Precision.finite i s) n
  suffices ∀ F : Languages A, F.Finite → F ⊆ H A i n →
      {v | Theory F w v} ∈ H A i n from this _ fin Subset.rfl
  intro F p
  induction F,p using Set.Finite.induction_on with
  | empty =>
    have e : {v | Theory (∅ : Languages A) w v} = univ := by ext; simp [Theory]
    rw [e]; intro; cases n <;> exact Lat.full
  | @insert L F _ _ ih =>
    intro sub
    have r := ih (Subset.trans (subset_insert _ _) sub)
    by_cases m : w ∈ L
    · have e : {v | Theory (insert L F) w v} = L ∩ {v | Theory F w v} := by
        ext; simp [Theory,m]
      rw [e]; cases n <;> exact Lat.meet (sub (mem_insert L F)) r
    · have e : {v | Theory (insert L F) w v} = {v | Theory F w v} := by
        ext; simp [Theory,m]
      rwa [e]

theorem cut [Finite A] (i n : ℕ) (u v w : FreeMonoid A)
    (e : Theory (H A i (n+1)) (u*v) w) :
    ∃ a b, a*b = w ∧ Theory (H A i n) u a ∧ Theory (H A i n) v b := by
  obtain ⟨a,p,b,q,f⟩ := e _ (cat (up u i n) (up v i n))
    ⟨u,Theory.refl _ _,v,Theory.refl _ _,rfl⟩
  exact ⟨a,b,f,p,q⟩

def Rel (q : Q x k) (i : ℕ) (a b : q.M) :=
  if i ≤ x.2.1 then Theory (pos (Fin x.1) i (k-1)) (reprWord q a) (reprWord q b)
  else a = b

theorem rel (q : Q x k) (hi : i ≤ x.2.1) (a b : Word x.1) :
    Rel q i (q.β a) (q.β b) ↔ Theory (pos (Fin x.1) i (k-1)) a b := by
  rw [Rel,if_pos hi]
  have e := same_pos q hi le_rfl (repr_eq q (q.β a))
  have f := same_pos q hi le_rfl (repr_eq q (q.β b))
  have g := same_pos q hi le_rfl (repr_eq q (q.β a)).symm
  have l := same_pos q hi le_rfl (repr_eq q (q.β b)).symm
  exact ⟨fun p => g.trans (p.trans f),fun p => e.trans (p.trans l)⟩

theorem pp_pow {T : Type} [Monoid T] (a : T) (n : ℕ) : TCS178.pp a n = a^(n+1) := by
  induction n with
  | zero => simp [TCS178.pp]
  | succ n ih => rw [TCS178.pp,ih,pow_succ a (n+1)]

theorem insertRel (q : Q x k) (j : ℕ) (hj : j < x.2.1) (v y : q.M)
    (p : Rel q j y v) :
    ∃ n, Rel q (j+1) (TCS178.pp v n) (TCS178.pp v n*y*TCS178.pp v n) := by
  obtain ⟨u,rfl⟩ := q.onto v
  obtain ⟨w,rfl⟩ := q.onto y
  have m := Nat.factorial_pos (Nat.card q.M)
  have z := exact_insertion q hj ((rel q hj.le _ _).mp p)
  let E := u^(Nat.card q.M).factorial
  have l := (rel q hj E (E*w*E)).mpr z
  refine ⟨(Nat.card q.M).factorial-1,?_⟩
  rw [pp_pow,Nat.sub_add_cancel m]
  unfold E at l
  simpa only [map_mul,map_pow] using l
end DirectTests
