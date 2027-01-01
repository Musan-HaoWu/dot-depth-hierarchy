import V7Language
import DirectWordCode

/-! # The finite base distinguishing only the empty word -/
open LanguageBase.Generation LanguageBase.Generation.Ordinary
open LanguageBase.Generation.Effective Set
namespace DirectTests.Finite
open Direct Primrec Classical
set_option autoImplicit false

def flag : Program := (1,[])
def ordinary (p : Job) : Input := (p.1,p.2.1,p.2.2.1,flag)
theorem ordinary_pr : Primrec ordinary :=
  pair fst (pair (fst.comp snd) (pair (fst.comp (snd.comp snd)) (const flag)))

theorem flag_run {a} (w : Word a) (s : ℕ) :
    run flag.step s w = if w = 1 then s else 0 := by
  induction w using word_induction with
  | nil => simp
  | snoc w b _ =>
    have n : w * FreeMonoid.of b ≠ 1 := by
      intro e
      have l := congrArg (fun z : Word a => z.toList.length) e
      simp at l
    rw [run_snoc,if_neg n]
    simp [flag,Program.step]

theorem flag_eq {a} (u v : Word a) :
    flag.trans a u = flag.trans a v ↔ (u = 1 ↔ v = 1) := by
  constructor
  · intro e
    have r := congrArg flag.output e
    rw [← Program.recognized,← Program.recognized,Program.eval,Program.eval,
      flag_run,flag_run] at r
    by_cases h : u = 1 <;> by_cases k : v = 1 <;> simp_all [flag]
  · intro e
    apply (action_iff _ _ _).mp
    intro i _
    rw [exec_code,exec_code,flag_run,flag_run]
    simp only [e]

theorem empty_base {A : Type} (L : Set (FreeMonoid A))
    (ok : ∀ u v, (u = 1 ↔ v = 1) → (u ∈ L ↔ v ∈ L)) : L ∈ initial (FreeMonoid A) := by
  have a : BoolExpr {{1}} ({1} : Set (FreeMonoid A)) := .atom rfl
  by_cases e : (1 : FreeMonoid A) ∈ L
  · by_cases s : ∃ w ∈ L, w ≠ (1 : FreeMonoid A)
    · obtain ⟨w,m,n⟩ := s
      have t : L = (∅ : Set (FreeMonoid A))ᶜ := by
        rw [compl_empty]
        apply eq_univ_of_forall
        intro u
        by_cases f : u = 1
        · rwa [f]
        exact (ok w u (iff_of_false n f)).mp m
      rw [t]
      exact BoolExpr.neg .none
    · have t : L = {1} := Subset.antisymm
        (fun u m => Classical.byContradiction (fun n => s ⟨u,m,n⟩)) (singleton_subset_iff.mpr e)
      rw [t]; exact a
  · rcases L.eq_empty_or_nonempty with h|⟨w,m⟩
    · rw [h]; exact BoolExpr.none
    · have n (u) (l : u ∈ L) : u ≠ 1 := by
        intro p; exact e (p ▸ l)
      have t : L = ({1} : Set (FreeMonoid A))ᶜ := Subset.antisymm
        (fun u l => n u l) (fun u f => (ok w u (iff_of_false (n w m) f)).mp m)
      rw [t]; exact a.neg

theorem ordinary_level (p : Job) (i : ℕ) :
    Words.level (problem (ordinary p)).η i = basis (Fin p.1) i := by
  induction i with
  | zero =>
    rw [Words.level,basis]
    apply Set.ext
    intro L
    change (∀ u v : Word p.1, name (flag.trans p.1 u) = name (flag.trans p.1 v) →
      (u ∈ L ↔ v ∈ L)) ↔ _
    simp only [name_inj.eq_iff,flag_eq]
    exact ⟨empty_base L,fun h u v e =>
      ⟨initial_theory.mpr e _ h,initial_theory.mpr e.symm _ h⟩⟩
  | succ i ih => rw [Words.level,basis,ih]; rfl

#print axioms ordinary_level
end DirectTests.Finite
