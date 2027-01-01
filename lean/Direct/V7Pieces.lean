import V7Compression

/-!
# Cutting a list with one idempotent colour

For a long list, alternate single entries with nonempty blocks. Each
single entry supplies one copy of the idempotent, including the copies
shared by consecutive sandwiches.
-/

namespace Direct.Products
set_option autoImplicit false

variable {X B : Type} [Monoid X] [Monoid B] [PartialOrder B]

omit [Monoid X] in
/-- Keeping every entry separate preserves an idempotent upper bound. -/
theorem singlePieces (D : X → B)
    (mono : ∀ {a b c d : B}, a ≤ b → c ≤ d → a*c ≤ b*d)
    (f : B) (hf : f*f = f) (xs : List X) (ne : xs ≠ [])
    (single : ∀ x ∈ xs, D x ≤ f) : (xs.map D).prod ≤ f := by
  induction xs with
  | nil => exact (ne rfl).elim
  | cons x xs ih =>
    have left := single x List.mem_cons_self
    by_cases h : xs = []
    · simpa [h] using left
    have right := ih h fun y hy => single y (List.mem_cons_of_mem _ hy)
    rw [List.map_cons, List.prod_cons]
    exact (mono left right).trans_eq hf

/-- Form r nonempty middle blocks between r+1 single entries. All
surplus entries can be left in the last middle block. -/
theorem alternatingPieces (D : X → B)
    (mono : ∀ {a b c d : B}, a ≤ b → c ≤ d → a*c ≤ b*d)
    (f q : B) (hf : f*f = f) (r : ℕ) (xs : List X)
    (big : 2*r+1 ≤ xs.length) (pos : 0 < r)
    (single : ∀ x ∈ xs, D x ≤ f)
    (block : ∀ ys : List X, ys ≠ [] → (∀ y ∈ ys, y ∈ xs) → D ys.prod ≤ q) :
    ∃ zs : List X, zs.prod = xs.prod ∧ zs.length = 2*r+1 ∧
      (zs.map D).prod ≤ (f*q*f)^r * f := by
  have absorb (s : ℕ) : f * ((f*q*f)^s * f) = (f*q*f)^s * f := by
    cases s with
    | zero => simpa only [pow_zero, one_mul] using hf
    | succ s =>
      rw [pow_succ']
      simp only [← mul_assoc, hf]
  induction r generalizing xs with
  | zero => omega
  | succ r ih =>
    obtain ⟨x, ys, rfl⟩ := List.exists_cons_of_ne_nil
      (List.ne_nil_of_length_pos (by omega : 0 < xs.length))
    have left := single x List.mem_cons_self
    rw [List.length_cons] at big
    rw [pow_succ', mul_assoc (f*q*f), mul_assoc (f*q) f, absorb, mul_assoc]
    have ne : ys ≠ [] := List.ne_nil_of_length_pos (by omega)
    by_cases last : r = 0
    · subst r
      obtain ⟨mid, z, rfl⟩ : ∃ mid z, ys = mid ++ [z] :=
        ⟨ys.dropLast, ys.getLast ne, (List.dropLast_append_getLast ne).symm⟩
      have nmid : mid ≠ [] := List.ne_nil_of_length_pos (by simp at big; omega)
      have middle := block mid nmid (fun y hy => by simp [hy])
      have right := single z (by simp)
      refine ⟨[x, mid.prod, z], ?_, rfl, ?_⟩
      · simp
      · simpa using mono left (mono middle right)
    obtain ⟨y, tail, rfl⟩ := List.exists_cons_of_ne_nil ne
    have middle := block [y] (by simp) (by simp)
    rw [List.prod_singleton] at middle
    have sub (a : X) (h : a ∈ tail) : a ∈ x :: y :: tail :=
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    obtain ⟨zs, eq, len, bound⟩ := ih tail (by rw [List.length_cons] at big; omega)
      (by omega) (fun a h => single a (sub a h))
      (fun l h mem => block l h (fun a ha => sub a (mem a ha)))
    refine ⟨x :: y :: zs, ?_, ?_, ?_⟩
    · simp only [List.prod_cons, eq]
    · simp only [List.length_cons, len]
      omega
    · simpa only [List.map_cons, List.prod_cons] using mono left (mono middle bound)

end Direct.Products
