import V7ModelTransfer

/-!
# Arbitrary finite families of positive tests

The families in the conclusion are fixed before the colour map and the
query are given. The query contains both directed and agreement edges.
-/
namespace Direct.Words.Input
open Mixed LanguageBase.Generation LanguageBase.Generation.Ordinary Set
set_option autoImplicit false
noncomputable section
variable {A M D : Type} (X : Input A M) (f : M → D)

abbrev Tests (A : Type) := Nat → Languages A

def Allowed (h : Nat) (F : Tests A) :=
  ∀ i ∈ low h, (F i).Finite ∧ F i ⊆ pol (level X.η (i-1))

def byTests (F : Tests A) : Model (List A) D :=
  ⟨f ∘ X.α, fun i u v => ∀ L ∈ F i, FreeMonoid.ofList u ∈ L → FreeMonoid.ofList v ∈ L⟩

def families (n : Nat) : Tests A := fun i => range (up X.η i n)

theorem family_rel (n i : Nat) (u v : List A) :
    (X.byTests f (X.families n)).le i u v ↔ rel X.η i n u v := by
  let l := (series X.basis i).law n
  constructor
  · intro tests
    exact tests _ ⟨FreeMonoid.ofList u,rfl⟩ (l.refl _)
  · rintro e _ ⟨x,rfl⟩ l'
    exact l.trans l' e

theorem family_model (n : Nat) : X.byTests f (X.families n) = X.words f n := by
  have e : (X.byTests f (X.families n)).le = (X.words f n).le :=
    funext fun i => funext fun u => funext fun v => propext (X.family_rel f n i u v)
  exact congrArg (Model.mk (f ∘ X.α)) e

variable [Finite A] [Finite M]

theorem allowed (h n : Nat) : X.Allowed h (X.families n) := by
  intro i hi
  refine ⟨X.finiteUp i n,?_⟩
  rintro L ⟨x,rfl⟩
  cases i with
  | zero => have := (low_mem.mp hi).1;omega
  | succ i => exact (X.positive i).inside n x

theorem cofinal {h : Nat} {F : Tests A} (a : X.Allowed h F) :
    ∃ n, ∀ i ∈ low h, ∀ u v, (X.words f n).le i u v → (X.byTests f F).le i u v := by
  induction h with
  | zero => exact ⟨0,fun _ e => by have := low_mem.mp e;omega⟩
  | succ h ih =>
    have left : X.Allowed h F := fun i hi =>
      a i (low_mem.mpr ⟨(low_mem.mp hi).1,Nat.le.step (low_mem.mp hi).2⟩)
    obtain ⟨n,d⟩ := ih left
    obtain ⟨fin,ok⟩ := a (h+1) (low_mem.mpr ⟨Nat.succ_pos _,Nat.le_refl _⟩)
    obtain ⟨m,c⟩ := (X.positive h).common fin ok
    refine ⟨max n m,?_⟩
    intro i hi u v g
    by_cases e : i = h+1
    · subst i
      exact fun _ l b => c _ l _ b ((series X.basis _).down (Nat.le_max_right _ _) g)
    have mem : i ∈ low h := by
      have := low_mem.mp hi
      exact low_mem.mpr ⟨this.1,by omega⟩
    exact d i mem u v ((series X.basis _).down (Nat.le_max_left _ _) g)

def TestModel (h p : Nat) :=
  X.Allowed h (X.families (p+2)) ∧ ∀ (D : Type) (f : M → D) (t : Mixed.Tree D), Valid h t →
    ((X.model f h p).Accepts t ↔ (X.byTests f (X.families (p+2))).Accepts t) ∧
    ((X.model f h p).Accepts t ↔ ∀ F, X.Allowed h F → (X.byTests f F).Accepts t)

theorem by_finite_tests {h p} (a : X.ExactModel h p) : X.TestModel h p := by
  refine ⟨X.allowed _ _,?_⟩
  intro D f t v
  have e := X.agrees (k := p) f v
  rw [← X.family_model] at e
  refine ⟨e,fun b F r => ?_,fun b => e.mpr (b _ (X.allowed _ _))⟩
  obtain ⟨n,l⟩ := X.cofinal f r
  exact Model.hom (A := X.words f n) (B := X.byTests f F) id (fun _ => rfl) l v ((a D f t v).mp b n)

theorem test_model (h) : ∃ p, 1 ≤ p ∧ X.TestModel h p := by
  obtain ⟨p,hp,e⟩ := X.finite_model h
  exact ⟨p,hp,X.by_finite_tests e⟩

#print axioms test_model
end
end Direct.Words.Input
