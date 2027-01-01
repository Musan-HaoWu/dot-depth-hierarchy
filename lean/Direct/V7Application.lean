import V7BaseAlgebra
import V7Oracle
import V7Monoid

/-! # The finite model theorem with the base specified as a language class

A choice of a quotient-closed finite Boolean algebra and a morphism
fixes the input tables. With these tables the same predicate works for all
heights and queries. The finite family is chosen before the query.
-/
namespace DirectTests.Finite.Query
open Direct Set LanguageBase.Generation LanguageBase.Generation.Ordinary
open LanguageBase.Generation.Effective
set_option autoImplicit false
noncomputable section
variable {k : ℕ} {M : Type} [Monoid M] [Finite M] {B : Languages (Fin k)}

def levels (B : Languages (Fin k)) : ℕ → Languages (Fin k)
  | 0 => B
  | i+1 => boolean (pol (levels B i))

def tests (B : Languages (Fin k)) (h : ℕ) (F : Words.Input.Tests (Fin k)) :=
  ∀ i ∈ low h, (F i).Finite ∧ F i ⊆ pol (levels B (i-1))

def structureOf (α : Word k →* M) (label : M → ℕ) (F : Words.Input.Tests (Fin k)) :
    Mixed.Model (List (Fin k)) ℕ :=
  ⟨fun u => label (α (FreeMonoid.ofList u)),
    fun i u v => ∀ L ∈ F i, FreeMonoid.ofList u ∈ L → FreeMonoid.ofList v ∈ L⟩

theorem tables (b : Words.Base B) (α : Word k →* M) :
    ∃ (C D : Program) (label : M → ℕ), Function.Injective label ∧
      ∀ h F, ((problem (k,h,C,D)).Allowed h F ↔ tests B h F) ∧
        (problem (k,h,C,D)).byTests (output (k,h,C,D)) F = structureOf α label F := by
  have : Finite B := b.finite
  have : Finite (Function.End B) := (inferInstance : Finite (B → B))
  obtain ⟨C,c,inj,eval,_⟩ := right_action α
  obtain ⟨D,_,_,_,kernel⟩ := right_action b.action
  refine ⟨C,D,c,inj,?_⟩
  intro h F
  let x : Input := (k,h,C,D)
  have link (i : ℕ) : Words.level (problem x).η i = levels B i := by
    induction i with
    | zero =>
      apply b.presentation
      intro u v
      change name (D.trans k u) = name (D.trans k v) ↔ _
      exact name_inj.eq_iff.trans (kernel u v)
    | succ i ih => rw [Words.level,levels,ih]
  constructor
  · unfold Words.Input.Allowed tests
    rw [show Words.level (problem (k,h,C,D)).η = levels B from funext link]
  · have eq : output x ∘ (problem x).α = fun w => c (α (FreeMonoid.ofList w)) := by
      funext w
      exact (Program.recognized C (FreeMonoid.ofList w)).symm.trans (eval _)
    change Mixed.Model.mk (output x ∘ (problem x).α) _ = _
    rw [eq]
    rfl

theorem arbitrary_base :
    ∃ (f : Input → Code) (P : Input × ℕ → Prop), Computable f ∧ ComputablePred P ∧
      ∀ {k : ℕ} {B : Languages (Fin k)} (_ : Words.Base B)
        {M : Type} [Monoid M] [Finite M] (α : Word k →* M),
      ∃ (C D : Program) (label : M → ℕ), Function.Injective label ∧
        ∀ h, let x : Input := (k,h,C,D)
             let E := (problem x).families ((f x).1+2)
             ValidModel x (f x) ∧ tests B h E ∧ ∀ t, Mixed.Valid h t →
          (P ((k,h,C,D),number t) ↔ (structureOf α label E).Accepts t) ∧
          ((structureOf α label E).Accepts t ↔
            ∀ F, tests B h F → (structureOf α label F).Accepts t) := by
  obtain ⟨P,comp,correct⟩ := decide
  obtain ⟨f,compf,validModel⟩ := finite_tests
  refine ⟨f,P,compf,comp,?_⟩
  intro k B b M mon fin α
  obtain ⟨C,D,c,inj,link⟩ := tables b α
  refine ⟨C,D,c,inj,?_⟩
  intro h
  let x : Input := (k,h,C,D)
  obtain ⟨g,r⟩ := validModel x
  let E := (problem x).families ((f x).1+2)
  refine ⟨g,(link h E).1.mp r.1,?_⟩
  intro t valid
  have a := r.2 ℕ (output x) t valid
  have e : (structureOf α c E).Accepts t ↔
      ∀ F, tests B h F → (structureOf α c F).Accepts t := by
    rw [← (link h E).2,a.1.symm,a.2]
    exact forall_congr' (fun F => imp_congr (link h F).1 (by rw [(link h F).2]))
  exact ⟨(correct x t valid).trans (a.2.symm.trans (a.1.trans
    (by rw [(link h E).2]))),e⟩

#print axioms arbitrary_base
end
end DirectTests.Finite.Query
