import DirectRules
import TCS178

/-! Section 7.3. Factor a nonempty word by first entering its J-class,
then apply the cut bound. The empty product is handled separately. -/
namespace Direct.Colour
open Set
set_option autoImplicit false
variable {C X : Type} [Monoid C] [Monoid X] {col : X →* C} {s : Set X}
namespace Green
variable {w : C} {x y : X} {n : ℕ}

/-- A sequence of factors in the current class. Only the last factor may
also carry a nonempty suffix from a strictly higher class. -/
inductive Chain (col : X →* C) (s : Set X) (w : C) (n : ℕ) : X → Prop where
  | last {a} : Above (col a) w → Factor col s (n+2) a → Chain col s w n a
  | more {a b} : Above (col a) w → Factor col s (n+1) a →
      Chain col s w n b → Chain col s w n (a*b)

theorem Chain.lower (h : Chain col s w n x) : Above (col x) w := by
  cases h with
  | last a => exact a
  | @more a b f =>
    rw [map_mul]
    exact Above.trans (v := col a) ⟨1,col b,by simp⟩ f

/-- Scan from the left. The pending prefix u is either empty or already
has a tree from the outer induction. A new block ends at the first letter
that brings this prefix into the current class. -/
theorem scan (small : ∀ l : List X, l ≠ [] → (∀ a ∈ l, a ∈ s) →
    Above w (col l.prod) → ¬ Above (col l.prod) w → Factor col s n l.prod)
    (l u : List X) (base : ∀ a ∈ l, a ∈ s) (init : ∀ a ∈ u, a ∈ s)
    (pre : u = [] ∨ Factor col s n u.prod) (ge : Above w (col (u.prod*l.prod))) :
    Chain col s w n (u.prod*l.prod) ∨ u ++ l = [] ∨ Factor col s n (u.prod*l.prod) := by
  induction l generalizing u with
  | nil => simpa using Or.inr (a := Chain col s w n u.prod) pre
  | cons a l ih =>
    have ha := base _ List.mem_cons_self
    have rest := fun b (m : b ∈ l) => base b (List.mem_cons_of_mem _ m)
    rw [List.prod_cons,← mul_assoc] at ge ⊢
    by_cases hit : Above (col (u.prod*a)) w
    · have block : Factor col s (n+1) (u.prod*a) := by
        rcases pre with rfl|pr
        · rw [List.prod_nil,one_mul]; exact .leaf ha
        exact .two pr (.leaf ha)
      have tail : Above w (col l.prod) := by
        rw [map_mul] at ge
        exact ge.trans ⟨col (u.prod*a),1,by simp⟩
      have t := ih [] rest (by simp) (.inl rfl) (by simpa)
      simp only [List.nil_append,List.prod_nil,one_mul] at t
      left
      rcases t with h|rfl|d
      · exact .more hit block h
      · rw [List.prod_nil,mul_one]; exact .last hit (block.grow (by omega))
      · exact .last (Above.trans (v := col (u.prod*a)) (by
          rw [map_mul]; exact ⟨1,col l.prod,by simp⟩) hit) (.two block (d.grow (by omega)))
    · have hu : ∀ b ∈ u ++ [a], b ∈ s := by
        intro b hb
        rcases List.mem_append.mp hb with m|m
        · exact init _ m
        rwa [List.mem_singleton.mp m]
      have f : Factor col s n (u ++ [a]).prod := by
        apply small _ (by simp) hu
        · rw [List.prod_append,List.prod_singleton]
          rw [map_mul] at ge
          exact ge.trans ⟨1,col l.prod,by simp⟩
        · rwa [List.prod_append,List.prod_singleton]
      simpa only [List.prod_append,List.prod_singleton,List.append_assoc,List.singleton_append]
        using ih (u ++ [a]) rest hu (.inr f) (by rwa [List.prod_append,List.prod_singleton])

theorem Walk.prepend {p q r : Cut C} {I : Set (Cut C)}
    (a : Segment p q (col x)) (f : Factor col s (n+extra q) x)
    (i : q ∈ I) (h : Walk col s n I q r y) : Walk col s n I p r (x*y) := by
  induction h with
  | step g b => exact .snoc (.step a f) i g b
  | snoc _ m g b ih =>
    rw [← mul_assoc]
    exact .snoc ih m g b

variable [Finite C]

theorem Chain.path (h : Chain col s w n x) (a : C)
    (eq : a * col x = w) (ra : right a = right w) :
    (a,right (col x)) ∈ seats w ∧
    Walk col s (n+1) (seats w) (a,right (col x)) (w,∅) x := by
  induction h generalizing a with
  | @last x b f =>
    have hh : Above (col x) (a * col x) := by rwa [eq]
    obtain ⟨t,ht⟩ := stableL hh
    rw [eq] at ht
    obtain ⟨d,hd⟩ : a ∈ right w := ra ▸ memR a
    refine ⟨⟨ra,t,congrArg right ht.symm,a,by rw [← ht,eq]⟩,
      .step ⟨eq,⟨d,hd⟩,rfl,⟨t,ht⟩⟩ ?_⟩
    simpa [extra] using f
  | @more u v b f h ih =>
    rw [map_mul] at eq ⊢
    have e := eq
    rw [← mul_assoc] at e
    have g : right (a * col u) = right a := by
      obtain ⟨r,hr⟩ : a ∈ right w := ra ▸ memR a
      exact sameR ⟨_,rfl⟩ ⟨col v*r,by rw [← mul_assoc,e,hr.symm]⟩
    obtain ⟨m,path⟩ := ih (a*col u) e (g.trans ra)
    have r : right (col u*col v) = right (col u) :=
      stableR (b.trans ⟨a,1,by rw [mul_one,eq]⟩)
    have le := b.trans (show Above w (a*col u) from ⟨1,col v,by rw [one_mul,e]⟩)
    obtain ⟨t,ht⟩ := stableL le
    have leftEq : t*w = col u * col v := by rw [← e,← mul_assoc,← ht]
    obtain ⟨d,hd⟩ : a ∈ right (a*col u) := g.symm ▸ memR a
    refine ⟨⟨ra,t,congrArg right leftEq,a,by rw [leftEq,eq]⟩,?_⟩
    exact Walk.prepend ⟨rfl,⟨d,hd⟩,r.symm,⟨t,ht⟩⟩ (by rw [internal m,Nat.add_zero]; exact f) m path

/-- With two or more blocks the product is regular. Its left identity in
the same right class supplies the initial cut used by Walk.start. -/
theorem Chain.bound (h : Chain col s w n x) (eq : col x = w) :
    Factor col s (n + 3*(band w).ncard) x := by
  cases h with
  | last _ f =>
    have pos := (ncard_pos (s := band w)).2 ⟨w,self w,self w⟩
    exact f.grow (by omega)
  | @more a b u f tail =>
    have whole := eq
    rw [map_mul] at eq
    have g : right (col a * col b) = right (col a) := stableR (by rwa [eq])
    obtain ⟨r,hr⟩ : col a ∈ right w := by rw [← eq,g]; exact memR _
    obtain ⟨t,ht⟩ := stableL (x := col a) (y := col b) (by rw [eq]; exact tail.lower)
    rw [eq] at ht
    let z := w * (r*t)
    have hz : z * w = w := by
      unfold z
      rw [← mul_assoc w,← hr,mul_assoc,← ht,eq]
    have e : right z = right w := sameR ⟨_,rfl⟩ ⟨w,hz.symm⟩
    obtain ⟨valid,hp⟩ := (Chain.more u f tail).path z (by rw [whole,hz]) e
    exact hp.start valid (by simp [extra])

def upper (w : C) : Set C := {a | Above w a}

/-- Induction on the number of colours weakly above the product. Strictly
higher classes and the current class are disjoint, so their costs add. -/
theorem byClass (col : X →* C) (s : Set X) (k : ℕ)
    (l : List X) (ne : l ≠ []) (base : ∀ a ∈ l, a ∈ s)
    (size : (upper (col l.prod)).ncard ≤ k) :
    Factor col s (3*k) l.prod := by
  induction k using Nat.strong_induction_on generalizing l with
  | h k ih =>
    let w := col l.prod
    let U := upper w \ band w
    have cnt : U.ncard + (band w).ncard = (upper w).ncard :=
      ncard_sdiff_add_ncard_of_subset (fun _ m => m.1)
    have pos := (ncard_pos (s := band w)).2 ⟨w,self w,self w⟩
    change (upper w).ncard ≤ k at size
    have small (d : List X) (dn : d ≠ []) (ds : ∀ a ∈ d, a ∈ s)
        (ge : Above w (col d.prod)) (lt : ¬ Above (col d.prod) w) :
        Factor col s (3*U.ncard) d.prod := by
      apply ih U.ncard (by omega) d dn ds
      refine ncard_le_ncard ?_
      intro a ha
      exact ⟨ge.trans ha,fun m => lt (Above.trans ha m.2)⟩
    have main := scan small l [] base (by simp) (.inl rfl)
      (by simp only [List.prod_nil,one_mul]; exact self w)
    simp only [List.prod_nil,one_mul,List.nil_append] at main
    rcases main with chain|emp|f
    · exact (chain.bound rfl).grow (by omega)
    · contradiction
    exact f.grow (by omega)

end Green

def palette (C : Type) := Set.range (FreeMonoid.of : C → FreeMonoid C)
def ink (C : Type) [Monoid C] := FreeMonoid.lift (id : C → C)

/-- Exact order and multiplicities are enforced by indexing the tree by
the given word in the free monoid, rather than by its value in C. -/
def ForestBound (C : Type) [Monoid C] (H : ℕ) : Prop :=
  ∀ l : List C, l ≠ [] → Factor (ink C) (palette C) H (FreeMonoid.ofList l)

theorem simon_linear (C : Type) [Monoid C] [Finite C] :
    ForestBound C (3 * Nat.card C) := by
  intro l ne
  have h := Green.byClass (ink C) (palette C) (Nat.card C)
    (l.map FreeMonoid.of) (by simpa using ne) (by
      intro a m
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp m
      exact ⟨x,rfl⟩) (ncard_le_card _)
  have e : (l.map FreeMonoid.of).prod = FreeMonoid.ofList l := by
    clear h ne
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.map_cons,List.prod_cons,ih]
      rfl
  rwa [e] at h

omit [Monoid C] in
/-- The schedule may use a common cardinality bound for many input monoids. -/
theorem boundedHeight {N d : ℕ} (size : Nat.card C ≤ N) :
    (3 * Nat.card C) * d ≤ height N * d :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 size)

#print axioms simon_linear
end Direct.Colour
