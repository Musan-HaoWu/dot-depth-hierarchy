import V7Model
import V7Positive

/-! # The finite model theorem with a free root

Quantifiers over precisions follow the quantifier over the input tree.
The same model works under any further identification of colours. -/
namespace Direct.Words.Input
open Mixed LanguageBase.Generation LanguageBase.Generation.Ordinary Set
set_option autoImplicit false
noncomputable section
variable {A M D : Type} (X : Input A M) (f : M → D)

def words (n : Nat) : Model (List A) D :=
  ⟨f ∘ X.α,fun i => rel X.η i n⟩

variable [Finite A] [Finite M]
def model (h k : Nat) : Model (X.Point k) D :=
  ofFrame (X.quotient h k).frame (f ∘ X.col)

theorem model_color (h k w) : (X.model f h k).col (X.ev k w) = f (X.α w) := by
  change f (X.col (X.proj 0 k (X.ev k w))) = _
  rw [X.proj_ev (Nat.zero_le k),X.col_ev]

theorem agrees {h k} {t : Mixed.Tree D} (v : Valid h t) :
    (X.model f h k).Accepts t ↔ (X.words f (k+2)).Accepts t := by
  constructor
  · apply Model.hom X.rep _ _ v
    · intro u
      change f (X.α (X.rep u)) = (X.model f h k).col u
      rw [← X.model_color f h k (X.rep u),X.onto]
    · exact fun _ _ _ _ e => e
  · exact Model.hom (X.ev k) (X.model_color f h k)
      (fun i _ w u e => (X.le_ev k i w u).mpr e) v

def ExactModel (h p : Nat) :=
  ∀ (D : Type) (f : M → D) (t : Mixed.Tree D), Valid h t →
    ((X.model f h p).Accepts t ↔ ∀ n, (X.words f n).Accepts t)

theorem from_common (a : A) (h p) (pos : 1 ≤ h) (hp : 1 ≤ p)
    (tr : ∀ k, 1 ≤ k → ∀ u, ∃ v, (X.system a h).Common h p k u v) : X.ExactModel h p := by
  intro D f t v
  refine ⟨fun m n => ?_,fun m => (X.agrees f v).mpr (m _)⟩
  let S := X.system a h
  let F := (S.seq p).frame
  let G := (S.seq (n+1)).frame
  have ne : Nonempty (S.seq (n+1)).U := ⟨X.ev (n+1) []⟩
  have solve (u : (S.seq p).U) (b : Concrete (X.Point 0)) (g : Graded.Good h 1 b)
      (e : F.Supports u b) : ∃ z, G.Supports z b := by
    obtain ⟨z,_,_,all⟩ := tr (n+1) (Nat.succ_pos _) u
    exact ⟨z,((S.seq (n+1)).supports_iff _ _).mpr
      ((all 1 (low_mem.mpr ⟨Nat.le_refl _,pos⟩)).1 b g (((S.seq p).supports_iff _ _).mp e))⟩
  obtain ⟨x,l⟩ := m
  obtain ⟨y,g⟩ := mixed pos (X.nested a h p hp) (X.nested a h (n+1) (Nat.succ_pos _))
    solve (f ∘ X.col) x
  have atn := (X.agrees (k := n+1) f v).mp ⟨y,g t v l⟩
  exact Model.hom (A := X.words f (n+1+2)) (B := X.words f n) id (fun _ => rfl)
    (fun i _ _ _ e => (series X.basis i).down (show n ≤ n+1+2 by omega) e) v atn

theorem trivial_model {h} (small : ¬Nonempty A ∨ h = 0) (p) : X.ExactModel h p := by
  intro D f t v
  rw [X.agrees f v]
  refine ⟨fun g n => ?_,fun m => m _⟩
  apply Model.hom id _ _ v g
  · exact fun _ => rfl
  · intro i hi x y _
    rcases small with a|e
    · have nil (w : List A) : w = [] := by
        cases w with
        | nil => rfl
        | cons b _ => exact False.elim (a ⟨b⟩)
      change rel X.η i n x y
      rw [nil x,nil y]
      exact ((series X.basis i).law n).refl _
    · have := low_mem.mp hi
      omega

theorem finite_model (h) : ∃ p, 1 ≤ p ∧ X.ExactModel h p := by
  by_cases z : ¬Nonempty A ∨ h = 0
  · exact ⟨1,Nat.le_refl _,X.trivial_model z _⟩
  have a : Nonempty A := Classical.byContradiction (fun g => z (.inl g))
  have hi : 1 ≤ h := Nat.pos_of_ne_zero (fun g => z (.inr g))
  obtain ⟨p,hp,tr,_⟩ := X.transfer a.some h hi
  exact ⟨p,hp,X.from_common a.some h p hi hp (tr _ le_rfl)⟩

#print axioms finite_model
end
end Direct.Words.Input
