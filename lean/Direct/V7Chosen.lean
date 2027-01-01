import DirectFirst
import V7Positive

/-! # Extracting a precision from the finite search

The output uses the last reference in the successful vector. The much
larger precision used internally to test the rows can now be discarded.
-/
open LanguageBase.Generation LanguageBase.Generation.Ordinary
open LanguageBase.Generation.Effective
namespace DirectTests.Finite
open Direct Direct.Limits Primrec
open scoped Direct.Words
set_option autoImplicit false
set_option maxHeartbeats 1200000
attribute [local instance] asSem

def selected (z : Input × ℕ) (p : List ℕ) :=
  ¬ batch z.1 z.2 ∨ Small z.1 ∨ (p ∈ tails z.1.2.1 (z.2+1) ∧ success z.1 p)

theorem selected_semi : Semi fun z : (Input × ℕ) × List ℕ => selected z.1 z.2 := by
  unfold selected
  apply Semi.or (batch_neg (fst.comp fst) (snd.comp fst))
  apply Semi.or (Semi.prim (small_pr (fst.comp fst)))
  exact (Semi.prim (mem_list.comp snd (tails_pr (fst.comp (snd.comp (fst.comp fst)))
    (nat_add.comp (snd.comp fst) (const 1))))).and (success_semi (fst.comp fst) snd)

theorem selected_total (z : Input × ℕ) : ∃ p, selected z p := by
  by_cases e : batch z.1 z.2
  · rcases e with h|⟨p,m,a⟩
    · exact ⟨[],.inr (.inl h)⟩
    · exact ⟨p,.inr (.inr ⟨m,a⟩)⟩
  · exact ⟨[],.inl e⟩

theorem choose_vector :
    ∃ f : Input → List ℕ, Computable f ∧ ∀ x, ¬Small x → success x (f x) := by
  obtain ⟨n,c,h⟩ := first_batch
  obtain ⟨r,d,u⟩ := select_total (P := selected) selected_semi selected_total
  refine ⟨fun x => r (x,n x),d.comp (Computable.id.pair c),fun x z => ?_⟩
  rcases u (x,n x) with a|a|a
  · exact False.elim (a (h x).1)
  · exact False.elim (z a)
  · exact a.2

structure Correct (x : Input) (p : ℕ) : Prop where
  positive : 1 ≤ p
  common : ∀ z : ¬Small x, ∀ q, p ≤ q → ∀ k, 1 ≤ k → ∀ u, ∃ v,
    (system x z).Common x.2.1 q k u v
  languages : (problem x).PreservesBoth x.2.1 (p+2)

def out (x : Input) (l : List ℕ) := max 1 (readList l x.2.1)

theorem valid_out (x : Input) (l : List ℕ) (ok : ¬Small x → success x l) : Correct x (out x l) := by
  have large := Nat.le_max_left 1 (readList l x.2.1)
  have common (z : ¬Small x) : ∀ q, out x l ≤ q → ∀ k, 1 ≤ k → ∀ u, ∃ v,
      (system x z).Common x.2.1 q k u v := by
    let P := plan x z
    have e : (P.S.levels P.b).assemble.Certificate (readList l) :=
      ((attempt_iff z).mp (ok z)).2
    have a : 1 ≤ P.B.h := by rw [P.height]; exact pos x z
    have g : P.S.Nested P.B.h := by
      rw [P.height]
      exact (problem x).nested ⟨0,letterPresent x z⟩ x.2.1
    have w : ∀ q, readList l P.B.h ≤ q → ∀ k, 1 ≤ k → ∀ u, ∃ v, P.S.Common P.B.h q k u v :=
      fun q h k hk u => P.S.commonAbove P.b a P.C.depth g e h k hk u
    rw [P.height] at w
    exact fun q h => w q ((Nat.le_max_right _ _).trans h)
  refine ⟨large,common,?_⟩
  by_cases z : Small x
  · rcases z with w|w
    · apply (problem x).empty
      rintro ⟨a⟩
      have := a.isLt
      omega
    · rw [w]
      exact (problem x).bottom _
  exact (problem x).at_precision ⟨0,letterPresent x z⟩ x.2.1 (out x l) (common z _ le_rfl)

theorem out_pr : Primrec (fun z : Input × List ℕ => out z.1 z.2) := by
  unfold out
  exact Primrec.nat_max.comp (const 1) (read_pr snd (fst.comp (snd.comp fst)))

private theorem post {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z]
    {P : X → Y → Prop} {Q : X → Z → Prop} (d : X → Y → Z)
    (choose : ∃ f : X → Y, Computable f ∧ ∀ x, P x (f x))
    (pr : Primrec (fun w : X × Y => d w.1 w.2))
    (pass : ∀ x y, P x y → Q x (d x y)) :
    ∃ f : X → Z, Computable f ∧ ∀ x, Q x (f x) := by
  obtain ⟨l,c,h⟩ := choose
  exact ⟨_,pr.to_comp.comp (Computable.id.pair c),fun x => pass x (l x) (h x)⟩

theorem precision :
    ∃ f : Input → ℕ, Computable f ∧ ∀ x, Correct x (f x) :=
  post (P := fun x l => ¬Small x → success x l) (Q := Correct)
    out choose_vector out_pr valid_out

#print axioms precision
end DirectTests.Finite
