import DirectInstance
open Set LanguageBase.Generation LanguageBase.Generation.Ordinary
open LanguageBase.Generation.Effective
open scoped Pointwise
namespace DirectTests
open Precision Quotients
set_option autoImplicit false
variable {A : Type} {i n : ℕ} {u v : FreeMonoid A}

theorem sameB : v ∈ atom (B A i n) u ↔
    Theory (pos A i n) u v ∧ Theory (pos A i n) v u := by
  have t : v ∈ atom (B A i n) u ↔ Theory (B A i n) u v ∧ Theory (B A i n) v u :=
    ⟨fun p => ⟨fun L g => (p L g).mpr,fun L g => (p L g).mp⟩,
     fun p L g => ⟨p.2 L g,p.1 L g⟩⟩
  rw [t]
  cases i with
  | zero => exact Iff.rfl
  | succ i =>
    change (Theory (boolean _) u v ∧ Theory (boolean _) v u) ↔ _
    rw [BoolExpr.theory,BoolExpr.theory]
    exact ⟨fun p => p.1,fun p => ⟨p,p.symm⟩⟩

theorem byAtoms [Finite A] (L : Set (FreeMonoid A)) (i : ℕ) :
    L ∈ basis A i ↔ ∃ n, ∀ u v, v ∈ atom (B A i n) u → (u ∈ L ↔ v ∈ L) := by
  constructor
  · intro p
    obtain ⟨n,h⟩ := reaches p
    exact ⟨n,fun u v t => (t L h).symm⟩
  · rintro ⟨n,h⟩
    let F := B A i n
    have fin : F.Finite := Precision.finite i n
    have eq : L = ⋃₀ (atom F '' L) := by
      ext y
      constructor
      · exact fun e => mem_sUnion.mpr ⟨_,⟨y,e,rfl⟩,fun _ _ => Iff.rfl⟩
      · intro e
        obtain ⟨_,⟨x,m,rfl⟩,p⟩ := mem_sUnion.mp e
        exact (h x y p).mp m
    apply eq.symm ▸ basis_sUnion ((atom_finite fin).subset (image_subset_range _ _))
    rintro _ ⟨x,_,rfl⟩
    exact atom_basis fin (sound i n) x
end DirectTests

namespace DirectTests
open Precision Quotients
/-- Corollary 2.5. Right multiplication propagates equality of consecutive powers. -/
theorem eventualPowers (x : Input) {i : ℕ} (hi : i ≤ x.2.1) (X : Word x.1)
    {L : Set (Word x.1)} (h : L ∈ basis (Fin x.1) i) :
    ∃ m : ℕ, ∀ n, m ≤ n → (X^n ∈ L ↔ X^m ∈ L) := by
  obtain ⟨d,hd⟩ := reaches h
  let q := tower x (d+1)
  let m := (Nat.card q.M).factorial
  have big : 0 < m := Nat.factorial_pos _
  have step : ∀ U ∈ B (Fin x.1) i d, X^m ∈ U ↔ X^(m+1) ∈ U := by
    cases i with
    | succ i => exact powers q X hi
    | zero =>
      have z : X^m = 1 ↔ X^(m+1) = 1 := by
        rw [pow_succ]
        constructor
        · intro e
          obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt big)
          rw [hr,pow_succ] at e
          rw [(ProWords.ordinary_unit e).2,one_pow,one_mul]
        · intro e
          exact (ProWords.ordinary_unit e).1
      exact fun _ s => ⟨initial_theory.mpr z _ s, initial_theory.mpr z.symm _ s⟩
  refine ⟨m,?_⟩
  intro n mn
  induction n,mn using Nat.le_induction with
  | base => rfl
  | succ n hmn ih =>
    have pair : X^n ∈ L ↔ X^(n+1) ∈ L := by
      have p : Theory (B (Fin x.1) i d) (X^m) (X^(m+1)) := fun U u => (step U u).mp
      have r : Theory (B (Fin x.1) i d) (X^(m+1)) (X^m) := fun U u => (step U u).mpr
      have a := Precision.context (closed_B i d) p 1 (X^(n-m)) L hd
      have b := Precision.context (closed_B i d) r 1 (X^(n-m)) L hd
      have eq : m+1+(n-m) = n+1 := by omega
      simpa only [one_mul, ← pow_add, Nat.add_sub_of_le hmn,eq] using Iff.intro a b
    exact pair.symm.trans ih
#print axioms eventualPowers
end DirectTests
