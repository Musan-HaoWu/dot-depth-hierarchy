import TCS178

/-! # A common witness in a nonempty semigroup

Use one occurrence of the chosen element for each member of the family.
An extra factor on each side keeps both contexts nonempty, including
when the semigroup has no identity.
-/

namespace Direct
set_option autoImplicit false
universe u v
variable {P : Type u} [TCS178.Sem P] {I : Type v}

/-- All requirements hold at the product l e₁ ... eₘ r. -/
theorem witnessProduct (jobs : List I) (B : I → P → Prop) (e : I → P)
    (ok : ∀ a ∈ jobs, ∀ l r, B a (l * e a * r)) (l r : P) :
    ∀ a ∈ jobs, B a (l * (jobs.map e).foldr (· * ·) r) := by
  induction jobs generalizing l with
  | nil => simp
  | cons a jobs ih =>
    intro i hi
    rw [List.map_cons,List.foldr_cons,← TCS178.Sem.assoc]
    rcases List.mem_cons.mp hi with rfl|m
    · exact ok _ List.mem_cons_self _ _
    · exact ih (fun i h => ok i (List.mem_cons_of_mem _ h)) (l * e a) i m

/-- Lemma 5.7. For each requirement a, any element in P eₐ P works.
Taking l = r = b gives b² when the list is empty. -/
theorem commonWitness [Nonempty P] (jobs : List I) (B : I → P → Prop)
    (localWitness : ∀ a ∈ jobs, ∃ e : P, ∀ l r, B a (l * e * r)) :
    ∃ w : P, ∀ a ∈ jobs, B a w := by
  classical
  obtain ⟨b⟩ := ‹Nonempty P›
  let e (a : I) := if m : a ∈ jobs then Classical.choose (localWitness a m) else b
  refine ⟨b * (jobs.map e).foldr (· * ·) b, witnessProduct jobs B e ?_ b b⟩
  intro a m
  rw [show e a = _ from dif_pos m]
  exact Classical.choose_spec (localWitness a m)

/-- The subsemigroup of possible roots need not have an identity.
Its semigroup structure uses only the supplied closure proof. -/
theorem commonWitnessIn (S : P → Prop) (nonempty : ∃ b, S b)
    (closed : ∀ a b, S a → S b → S (a*b))
    (jobs : List I) (B : I → P → Prop)
    (localWitness : ∀ a ∈ jobs, ∃ e, S e ∧ ∀ l r, S l → S r → B a (l * e * r)) :
    ∃ w, S w ∧ ∀ a ∈ jobs, B a w := by
  obtain ⟨b,hb⟩ := nonempty
  letI : Nonempty (Subtype S) := ⟨⟨b,hb⟩⟩
  letI : TCS178.Sem (Subtype S) :=
    { mul := fun x y => ⟨x.val * y.val,closed _ _ x.property y.property⟩
      assoc := fun a b c => Subtype.ext (TCS178.Sem.assoc a.val b.val c.val) }
  have point (a : I) (h : a ∈ jobs) :
      ∃ e : Subtype S, ∀ l r : Subtype S, B a (l * e * r).val := by
    obtain ⟨e,he,ok⟩ := localWitness a h
    exact ⟨⟨e,he⟩,fun l r => ok _ _ l.property r.property⟩
  obtain ⟨w,ok⟩ := commonWitness jobs (fun a (x : Subtype S) => B a x.val) point
  exact ⟨w.val,w.property,ok⟩

#print axioms witnessProduct
#print axioms commonWitness
#print axioms commonWitnessIn
end Direct
