import DirectPresentation
import DirectShortcut
import DirectCodes
open Set LanguageBase.Generation LanguageBase.Generation.Ordinary
open LanguageBase.Generation.Effective
namespace DirectTests
open Precision Quotients
attribute [local instance] asSem
set_option autoImplicit false
variable (x : Input) (K : ℕ)

def Accepted (R : Presentation x) (B : Direct.Limits) (b : B.Exact R.M) (l : List ℕ) :=
  1 ≤ x.2.1 ∧ B.h = x.2.1 ∧ l.length = x.2.1+1 ∧
  R.S.treeScan b (Direct.readList l) ∧
  K = (R.S.levels b).assemble.bounds (Direct.readList l) 1

def Certified :=
  ((x.1 = 0 ∨ x.2.1 = 0) ∧ K = 1) ∨
  ∃ (R : Presentation x) (B : Direct.Limits) (b : B.Exact R.M) (l : List ℕ),
    Accepted x K R B b l

theorem certifiedSound (p : Certified x K) :
    1 ≤ K ∧ ∀ F : List ℕ, accepts x.1 (x.2.2,F) ∈ basis (Fin x.1) x.2.1 ↔ Clean x K F := by
  rcases p with ⟨z,rfl⟩|⟨R,B,b,l,h,e,_,c,rfl⟩
  · have small : Transfer x 1 := by
      rcases z with pos|zero
      · have only (u : Word x.1) : u = 1 := by
          induction u using word_induction with
          | nil => rfl
          | snoc w a _ => have lt := a.isLt; omega
        refine fun k _ u => ⟨u,fun w _ => ⟨w,?_,rfl⟩⟩
        rw [only w,only u]
        exact fun _ _ => Iff.rfl
      refine fun k _ u => ⟨u,fun w f => ⟨w,?_,rfl⟩⟩
      unfold agrees at *
      rw [zero] at f ⊢
      exact f
    exact ⟨le_rfl,classCriterion x small⟩
  · have d : ∀ k, 1 ≤ k → B.h ≤ (R.S.seq k).ord.depth := by rw [e]; exact R.depth
    obtain ⟨k,t⟩ := R.S.sound b (by omega) d (by rw [e]; exact R.nested) ((R.S.treeCertificate b _).mp c)
    exact ⟨k,R.correct k (by rw [← e]; exact t)⟩

abbrev Table := List (ℕ × ℕ)
abbrev Report := ℕ × Table
def PairAt (s : ℕ × ℕ) :=
  ∃ u v : (tower x K).M, Rel (tower x K) x.2.1 u v ∧ Rel (tower x K) x.2.1 v u ∧
    s = (x.2.2.eval (reprWord (tower x K) u),x.2.2.eval (reprWord (tower x K) v))

def Checked (r : Report) :=
  Certified x r.1 ∧ ∀ s, s ∈ r.2 ↔ PairAt x r.1 s

def check (T : Table) (F : List ℕ) := ∀ s ∈ T, (s.1 ∈ F ↔ s.2 ∈ F)

theorem correct {r} (p : Checked x r) (F : List ℕ) :
    accepts x.1 (x.2.2,F) ∈ basis (Fin x.1) x.2.1 ↔ check r.2 F := by
  rw [(certifiedSound x r.1 p.1).2 F]
  constructor
  · intro e s m
    obtain ⟨u,v,a,b,rfl⟩ := (p.2 s).mp m
    exact e u v a b
  · intro e u v a b
    exact e _ ((p.2 _).mpr ⟨u,v,a,b,rfl⟩)

open Primrec in
theorem checkPrim : PrimrecPred (fun z : Table × List ℕ => check z.1 z.2) := by
  unfold check
  apply prim_all fst
  exact prim_iff (mem_list.comp (fst.comp snd) (snd.comp fst))
    (mem_list.comp (snd.comp snd) (snd.comp fst))

#print axioms correct
#print axioms checkPrim
end DirectTests
