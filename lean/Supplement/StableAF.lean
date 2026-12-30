import V6Test

/-! Section 1.5. Stabilization of a decreasing family of downward closed
predicates. The only assumption on the relation is almost-fullness. -/
namespace Direct.Graded.Stability
set_option autoImplicit false

theorem combine {A : Type} {R S : A → A → Prop} (r : AF R) (s : AF S) :
    AF (fun a b => R a b ∧ S a b) := by
  intro u
  have all : ∀ T ∈ [R,S], AF T := by
    intro T m
    rcases List.mem_cons.mp m with h|m
    · exact h.symm ▸ r
    · exact (List.mem_singleton.mp m).symm ▸ s
  obtain ⟨i,j,lt,h⟩ := many [R,S] (fun T => T) all u
  exact ⟨i,j,lt,h R List.mem_cons_self,h S (List.mem_cons_of_mem _ List.mem_cons_self)⟩

theorem eq_AF {M : Type} (colors : List M) (full : ∀ a, a ∈ colors) : AF (@Eq M) := by
  intro u
  obtain ⟨i,j,lt,_,same⟩ := TCS178.collide colors u (fun _ _ => full _)
  exact ⟨i,j,lt,same⟩

/-- If no positive precision suffices, take an object lost at each
successive strict decrease. A later object still present at that drop
cannot dominate the lost object. This yields an infinite bad sequence. -/
theorem stabilize {A : Type} (R : A → A → Prop) (af : AF R) (P : Nat → A → Prop)
    (down : ∀ k s t, R s t → P k t → P k s)
    (proj : ∀ k l, 1 ≤ k → k ≤ l → ∀ t, P l t → P k t) :
    ∃ p, 1 ≤ p ∧ ∀ k, 1 ≤ k → ∀ t, P p t → P k t := by
  apply Classical.byContradiction
  intro bad
  have step (n : Nat) : ∃ k, n < k ∧ ∃ t, P (n+1) t ∧ ¬ P (k+1) t := by
    have no : ¬ ∀ k, 1 ≤ k → ∀ t, P (n+1) t → P k t :=
      fun g => bad ⟨n+1,by omega,g⟩
    obtain ⟨l,hl⟩ := Classical.not_forall.mp no
    obtain ⟨pos,fail⟩ := Classical.not_imp.mp hl
    obtain ⟨t,off⟩ := Classical.not_forall.mp fail
    obtain ⟨yes,lost⟩ := Classical.not_imp.mp off
    have lt : n+1 < l := Nat.lt_of_not_ge (fun le => lost (proj _ _ pos le t yes))
    exact ⟨l-1,by omega,t,yes,by rwa [Nat.sub_add_cancel pos]⟩
  let next := fun n => Classical.choose (step n)
  have pick (n) : n < next n ∧ ∃ t, P (n+1) t ∧ ¬ P (next n+1) t :=
    Classical.choose_spec (step n)
  let f := Nat.rec (motive := fun _ => Nat) 0 (fun _ m => next m)
  have inc : Incr f := climb f (fun i => (pick (f i)).1)
  let u := fun i => Classical.choose (pick (f i)).2
  have drop (i) : P (f i+1) (u i) ∧ ¬ P (f (i+1)+1) (u i) :=
    Classical.choose_spec (pick (f i)).2
  obtain ⟨i,j,lt,h⟩ := af u
  have le : f (i+1) ≤ f j := by
    by_cases e : i+1 = j
    · exact Nat.le_of_eq (congrArg f e)
    · exact Nat.le_of_lt (inc (i+1) j (by omega))
  exact (drop i).2 (down _ _ _ h (proj _ _ (by omega) (Nat.succ_le_succ le) _ (drop j).1))

#print axioms combine
#print axioms eq_AF
#print axioms stabilize
end Direct.Graded.Stability
