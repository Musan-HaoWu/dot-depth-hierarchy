import DirectAF
namespace Direct.Selection
set_option autoImplicit false
theorem pigeon {A : Type} (level color : A → Nat) (c : Nat)
    (h : ∀ n, ∃ a, n ≤ level a ∧ color a < c) :
    ∃ b, ∀ n, ∃ a, n ≤ level a ∧ color a = b := by
  induction c with
  | zero =>
    obtain ⟨a,_,ha⟩ := h 0
    omega
  | succ k ih =>
    by_cases q : ∀ n, ∃ a, n ≤ level a ∧ color a = k
    · exact ⟨k,q⟩
    have t : ∃ n, ¬ ∃ a, n ≤ level a ∧ color a = k := Classical.not_forall.mp q
    obtain ⟨m,hm⟩ := t
    apply ih
    intro n
    obtain ⟨a,e,f⟩ := h (max n m)
    have ne : color a ≠ k := fun he => hm ⟨a,by omega,he⟩
    exact ⟨a,by omega,by omega⟩

theorem restrictColor (P : Nat → Prop) (h : Often P)
    (c : Nat → Nat) (b : Nat) (bd : ∀ i, P i → c i < b) :
    ∃ a, Often (fun t => P t ∧ c t = a) := by
  have u : ∀ m, ∃ t : {i // P i}, m ≤ t.val ∧ c t.val < b := by
    intro m
    obtain ⟨i,le,hi⟩ := h m
    exact ⟨⟨i,hi⟩,le,bd i hi⟩
  obtain ⟨a,f⟩ := pigeon (fun t : {i // P i} => t.val) (fun t => c t.val) b u
  refine ⟨a,?_⟩
  intro m
  obtain ⟨i,le,eq⟩ := f m
  exact ⟨i.val,le,i.property,eq⟩

end Direct.Selection

namespace Direct
set_option autoImplicit false
variable {X Y : Type}

/-- Finite observations, increasing with precision. -/
structure Resolution (X : Type) where
  tag : Nat → X → Nat
  bound : Nat → Nat
  size : ∀ p x, tag p x < bound p
  lower : ∀ p d, 1 ≤ p → p ≤ d → ∀ x y, tag d x = tag d y → tag p x = tag p y

namespace Resolution
variable (E : Resolution X)

def Path (z : Nat → X) := ∀ p d, 1 ≤ p → p ≤ d → E.tag p (z d) = E.tag p (z p)

private theorem fiber (x : Nat → X) (k) (P : Nat → Prop) (h : Often P) :
    ∃ a : X, Often (fun t => P t ∧ E.tag k (x t) = E.tag k a) := by
  obtain ⟨b,hb⟩ := Selection.restrictColor P h (fun t => E.tag k (x t))
    (E.bound k) (fun _ _ => E.size _ _)
  obtain ⟨i,_,_,e⟩ := hb 0
  exact ⟨x i,by rwa [e]⟩

/-- Diagonal extraction. At every finite precision the chosen prefix
occurs arbitrarily far along the original sequence. -/
theorem cluster (x : Nat → X) :
    ∃ z, E.Path z ∧ ∀ p, Often (fun i => E.tag p (x i) = E.tag p (z p)) := by
  let T (k : Nat) := {y : X // Often (fun i => E.tag k (x i) = E.tag k y)}
  have first : Nonempty (T 0) := by
    obtain ⟨a,h⟩ := E.fiber x 0 (fun _ => True) (fun i => ⟨i,Nat.le_refl _,trivial⟩)
    exact ⟨a,fun i => by obtain ⟨j,l,_,r⟩ := h i; exact ⟨j,l,r⟩⟩
  have step (k : Nat) (a : T k) :
      ∃ b : T (k+1), 1 ≤ k → E.tag k b.val = E.tag k a.val := by
    obtain ⟨b,h⟩ := E.fiber x (k+1) _ a.property
    refine ⟨⟨b,fun i => ?_⟩,?_⟩
    · obtain ⟨j,l,_,r⟩ := h i
      exact ⟨j,l,r⟩
    · intro hk
      obtain ⟨j,_,r,t⟩ := h 0
      exact (E.lower k _ hk (Nat.le_succ k) _ _ t).symm.trans r
  let t (i : Nat) : T i := Nat.rec (motive := T) (Classical.choice first)
    (fun k a => Classical.choose (step k a)) i
  refine ⟨fun i => (t i).val,?_,fun p => (t p).property⟩
  intro p d hp pd
  induction pd with
  | refl => rfl
  | @step d le ih =>
    exact (E.lower p d hp le _ _ (Classical.choose_spec (step d (t d))
      (Nat.le_trans hp le))).trans ih

end Resolution

/-- A decreasing finite family stabilizes. Use only a finite set of
tests, even when the extraneous ambient type is infinite. -/
theorem settle (pool : List Y) (P : Nat → Y → Prop)
    (lower : ∀ p d, 1 ≤ p → p ≤ d → ∀ y, P d y → P p y) :
    ∃ p, 1 ≤ p ∧ ∀ a d, p ≤ a → a ≤ d → ∀ y ∈ pool, P a y → P d y := by
  induction pool with
  | nil => exact ⟨1,Nat.le_refl _,by simp⟩
  | cons y ys ih =>
    obtain ⟨p,hp,f⟩ := ih
    by_cases h : ∀ d, 1 ≤ d → P d y
    · refine ⟨p,hp,?_⟩
      intro a d u v z w q
      rcases List.mem_cons.mp w with rfl|e
      · exact h d (by omega)
      exact f a d u v z e q
    obtain ⟨m,e⟩ := Classical.not_forall.mp h
    obtain ⟨hm,bad⟩ := Classical.not_imp.mp e
    refine ⟨max p m,by omega,?_⟩
    intro a d u v z w q
    rcases List.mem_cons.mp w with rfl|r
    · exact False.elim (bad (lower m a hm (by omega) _ q))
    exact f a d (by omega) v z r q

/-- Successive failures of stabilization give disjoint intervals. -/
theorem disjointFailures (P : Nat → Nat → Prop)
    (fail : ∀ p, 1 ≤ p → ∃ d, p ≤ d ∧ ¬ P p d) :
    ∃ a b : Nat → Nat, (∀ i, 1 ≤ a i ∧ a i ≤ b i ∧ ¬ P (a i) (b i)) ∧
      ∀ i j, i < j → b i < a j := by
  let d := fun p => Classical.choose (fail (p+1) (by omega))
  have ok (p) : p+1 ≤ d p ∧ ¬ P (p+1) (d p) :=
    Classical.choose_spec (fail (p+1) (by omega))
  let t := fun i : Nat => Nat.rec (motive := fun _ => Nat) 0 (fun _ x => d x) i
  have next (i) : t (i+1) = d (t i) := rfl
  have up : Incr t := climb _ (fun i => by rw [next]; exact (ok _).1)
  refine ⟨fun i => t i+1,fun i => d (t i),fun i => ⟨Nat.succ_pos (t i),ok _⟩,?_⟩
  intro i j ij
  change d (t i) < t j+1
  rw [← next]
  by_cases e : i+1 = j
  · rw [e]; omega
  have := up (i+1) j (by omega)
  omega

end Direct
