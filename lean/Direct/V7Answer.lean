import V7Abstract
import V7Rows

/-! # Reading the answers from a table -/
open LanguageBase.Generation LanguageBase.Generation.Ordinary
open LanguageBase.Generation.Effective Set
namespace DirectTests.Finite
open Direct Primrec
set_option autoImplicit false
set_option maxHeartbeats 900000
variable {x : Input} {i k : ℕ} {sym : Bool} {T : List Row}

theorem layer_closed (x : Input) (i : ℕ) (sym : Bool) :
    ∅ ∈ layer x i sym ∧ ∀ ⦃U V⦄, U ∈ layer x i sym → V ∈ layer x i sym → U ∪ V ∈ layer x i sym := by
  have z : ∅ ∈ Words.level (problem x).η 0 ∧
      ∀ ⦃U V⦄, U ∈ Words.level (problem x).η 0 → V ∈ Words.level (problem x).η 0 →
        U ∪ V ∈ Words.level (problem x).η 0 := by
    simp only [Words.level,Set.mem_ofPred_eq]
    exact ⟨fun _ _ _ => Iff.rfl,fun _ _ a b u v e => or_congr (a u v e) (b u v e)⟩
  cases i with
  | zero => cases sym <;> exact z
  | succ i =>
    cases sym
    · exact ⟨Polynomial.none,fun _ _ => Polynomial.union⟩
    · exact ⟨BoolExpr.none,fun _ _ => BoolExpr.union⟩

theorem layer_basis (x : Input) (i : ℕ) (sym : Bool) :
    Words.Basis (layer x i sym) (hood x i sym) := by
  cases sym with
  | true => exact (problem x).integer _
  | false =>
    cases i with
    | succ i => exact (problem x).positive _
    | zero =>
      have e : hood x 0 false = Words.block (problem x).η 0 := by
        funext n w
        ext u
        exact ⟨fun g => ⟨g,Eq.symm g⟩,fun g => g.1⟩
      rw [e]
      exact (problem x).integer _

theorem state_transfer (tr : (problem x).PreservesBoth x.2.1 (k+2))
    (hi : i ≤ x.2.1) (sym : Bool) :
    Words.Preserves (stateOf x) (hood x i sym) (k+2) := by
  have eq : stateOf x = (fun t : Data x => x.2.2.1.output t.1) ∘ (problem x).color :=
    funext fun w => Program.recognized _ w
  rw [eq]
  apply Words.Preserves.map
  cases sym
  · exact (tr i hi).2
  · exact (tr i hi).1

def check (T : List Row) (F : List ℕ) :=
  ∀ r ∈ T, r.1 ∈ F → ∀ v ∈ r.2, v ∈ F

theorem check_pr : PrimrecPred (fun z : List Row × List ℕ => check z.1 z.2) := by
  unfold check
  apply prim_all fst
  apply prim_imp (mem_list.comp (fst.comp snd) (snd.comp fst))
  apply prim_all (snd.comp snd)
  exact mem_list.comp snd (snd.comp (fst.comp fst))

variable (rows : Rows x i sym k T) (tr : Words.Preserves (stateOf x) (hood x i sym) (k+2))
include rows tr

theorem Rows.member (F : List ℕ) :
    accepts x.1 (x.2.2.1,F) ∈ layer x i sym ↔ check T F := by
  change stateOf x ⁻¹' {s | s ∈ F} ∈ layer x i sym ↔ _
  rw [(layer_basis x i sym).member (layer_closed _ _ _) tr]
  constructor
  · intro test r m hr v hv
    obtain ⟨w,e,s⟩ := rows.sound r m
    exact test w (show stateOf x w ∈ F by rwa [e]) ((s v).mp hv)
  · intro test w h v hv
    obtain ⟨r,m,e,s⟩ := rows.full w
    exact test r m (e ▸ (show stateOf x w ∈ F from h)) v ((s v).mpr hv)

theorem Rows.cover {I : Type} (L : Set ℕ) (H : I → Set ℕ) :
    Words.Covering (layer x i sym) (stateOf x ⁻¹' L) (fun j => stateOf x ⁻¹' H j) ↔
      ∀ r ∈ T, r.1 ∈ L → ∃ j, ∀ v ∈ r.2, v ∉ H j := by
  rw [(layer_basis x i sym).cover tr]
  constructor
  · intro test r m l
    obtain ⟨w,e,s⟩ := rows.sound r m
    obtain ⟨j,d⟩ := test w (by rwa [e])
    exact ⟨j,fun v h => disjoint_left.mp d ((s v).mp h)⟩
  · intro test w l
    obtain ⟨r,m,e,s⟩ := rows.full w
    obtain ⟨j,d⟩ := test r m (e ▸ l)
    exact ⟨j,disjoint_left.mpr (fun v h => d v ((s v).mpr h))⟩

theorem Rows.forced (c : ℕ) (S : Set ℕ) :
    Words.Forced (layer x i sym) (stateOf x) c S ↔
      ∃ r ∈ T, r.1 = c ∧ ∀ v ∈ S, v ∈ r.2 := by
  rw [(layer_basis x i sym).forced tr]
  constructor
  · rintro ⟨w,l,a⟩
    obtain ⟨r,m,e,s⟩ := rows.full w
    exact ⟨r,m,e.symm.trans l,fun v h => (s v).mpr (a h)⟩
  · rintro ⟨r,m,l,a⟩
    obtain ⟨w,e,s⟩ := rows.sound r m
    exact ⟨w,e.trans l,fun v h => (s v).mp (a v h)⟩

#print axioms Rows.member
#print axioms Rows.cover
#print axioms Rows.forced
end DirectTests.Finite
