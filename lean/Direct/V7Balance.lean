import V7Compression

/-!
Balanced cuts for decreasing demands. Each level of the binary
decomposition costs one application of the precision map.
-/
namespace Direct.Products
set_option autoImplicit false

theorem iter_ge (σ : ℕ → ℕ) {k : ℕ} (ge : ∀ t, k ≤ t → t ≤ σ t)
    (t d : ℕ) (kt : k ≤ t) : t ≤ σ^[d] t := by
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (ge _ (kt.trans ih))

variable {X B : Type} [Monoid X] [Monoid B] [PartialOrder B]

theorem balancedDemand (D : ℕ → X → B)
    (mono : ∀ {a b c d : B}, a ≤ b → c ≤ d → a*c ≤ b*d)
    (σ : ℕ → ℕ) {k : ℕ} (ge : ∀ t, k ≤ t → t ≤ σ t)
    (lower : ∀ t p, k ≤ t → t ≤ p → ∀ u, D p u ≤ D t u)
    (cut : ∀ t, k ≤ t → ∀ x y, D (σ t) (x*y) ≤ D t x * D t y)
    (t d : ℕ) (kt : k ≤ t)
    (xs : List X) (pos : 1 ≤ xs.length) (len : xs.length ≤ 2^d) :
    D (σ^[d] t) xs.prod ≤ (xs.map (D t)).prod := by
  induction d generalizing xs with
  | zero =>
    have exactLen : xs.length = 1 := Nat.le_antisymm (by simpa using len) pos
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp exactLen
    simp
  | succ d ih =>
    rw [Function.iterate_succ_apply']
    have low := kt.trans (iter_ge σ ge t d kt)
    have step := ge _ low
    by_cases small : xs.length ≤ 2^d
    · exact (lower _ _ low step _).trans (ih xs pos small)
    rw [Nat.pow_succ] at len
    have cap : 0 < (2:ℕ)^d := Nat.pow_pos (by decide)
    have l := ih (xs.take (2^d)) (by rw [List.length_take]; omega)
      (by rw [List.length_take]; omega)
    have r := ih (xs.drop (2^d)) (by rw [List.length_drop]; omega)
      (by rw [List.length_drop]; omega)
    have both := (cut _ low _ _).trans (mono l r)
    rwa [← List.prod_append, ← List.prod_append, ← List.map_append,
      List.take_append_drop] at both

theorem pieces_bound (l : ℕ) : 2*l+1 ≤ 2^(Nat.log2 (2*l)+1) :=
  Nat.lt_log2_self

theorem clog_three : Nat.log2 (2*1)+1 = 2 := by decide

end Direct.Products

