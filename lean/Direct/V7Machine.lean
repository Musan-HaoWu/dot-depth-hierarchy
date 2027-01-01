import V7Bases
import DirectTests
import DirectCandidate

/-! # Concrete presentation of a finite-base problem

The second transition table supplies the names of the base classes.
Both transition functions are total, including on malformed lists.
-/
open Set LanguageBase.Generation LanguageBase.Generation.Ordinary
open LanguageBase.Generation.Effective

namespace DirectTests
open Direct Direct.Limits
set_option autoImplicit false
noncomputable section

local instance asSem (M : Type) [Monoid M] : TCS178.Sem M :=
  { mul := (· * ·), assoc := mul_assoc }

def name {T : Type} [Finite T] (x : T) : ℕ := by
  let _ := Fintype.ofFinite T
  exact (Fintype.equivFin T x).val

theorem name_inj {T : Type} [Finite T] : Function.Injective (@name T _) := by
  let _ := Fintype.ofFinite T
  exact fun _ _ e => (Fintype.equivFin T).injective (Fin.ext e)

variable (x : Input)
abbrev Data (x : Input) := Action x.2.2.1.State × Action x.2.2.2.State

def morphism : Word x.1 →* Data x :=
  (x.2.2.1.trans x.1).prod (x.2.2.2.trans x.1)

theorem compatible {T : Type} [Monoid T] (g : Word x.1 →* T) :
    Words.Compatible (fun w => g (FreeMonoid.ofList w)) := by
  intro u v s t e f
  change g (FreeMonoid.ofList u * FreeMonoid.ofList s) =
    g (FreeMonoid.ofList v * FreeMonoid.ofList t)
  dsimp only at e f
  rw [map_mul,map_mul,e,f]

def problem : Words.Input (Fin x.1) (Data x) where
  α w := morphism x (FreeMonoid.ofList w)
  kernel := compatible x (morphism x)
  η w := name (x.2.2.2.trans x.1 (FreeMonoid.ofList w))
  basis := by
    intro u v s t l r
    exact congrArg name (compatible x (x.2.2.2.trans _) (name_inj l) (name_inj r))
  read _ _ e := congrArg name (congrArg Prod.snd e)

def Small (x : Input) := x.1 = 0 ∨ x.2.1 = 0

namespace Quotients
structure Q (x : Input) (_k : ℕ) where
  M : Type
  [mon : Monoid M]
  [fin : Finite M]
  β : Word x.1 →* M
  onto : Function.Surjective β
attribute [instance] Q.mon Q.fin
end Quotients

namespace Finite
open Quotients
local instance pointMon (k : ℕ) : Monoid ((problem x).Point k) := monoidOf ((problem x).unit k)

def quotient (k : ℕ) : Q x k where
  M := (problem x).Point k
  mon := monoidOf ((problem x).unit k)
  fin := inferInstance
  β := {
    toFun w := (problem x).ev k w.toList
    map_one' := rfl
    map_mul' u v := (problem x).cat k u.toList v.toList }
  onto u := ⟨FreeMonoid.ofList ((problem x).rep u),(problem x).onto u⟩

abbrev Carrier (x : Input) := (quotient x 0).M
abbrev β (x : Input) (k : ℕ) := (quotient x k).β
def π (k m) (u : (quotient x m).M) : (quotient x k).M := (problem x).proj k m u
theorem πβ {k m} (e : k ≤ m) (u : Word x.1) : π x k m (β x m u) = β x k u :=
  (problem x).proj_ev e u.toList

def enum (T : Type) [Finite T] := Words.enum T
theorem enumAll {T : Type} [Finite T] (t : T) : t ∈ enum T := Words.mem_enum _
theorem enumLength {T : Type} [Finite T] : (enum T).length = Nat.card T := by
  let _ := Fintype.ofFinite T
  rw [Nat.card_eq_fintype_card]
  unfold enum Words.enum
  simp

def seq (k : ℕ) := (problem x).quotient x.2.1 k

theorem reads {k} {u v : Word x.1} (h : β x k u = β x k v) :
    morphism x u = morphism x v := (((problem x).test (k := k) (u := u.toList) (v := v.toList)).mp h).color

theorem πzero (a : (quotient x 0).M) : π x 0 0 a = a := (problem x).onto a

theorem letterPresent (h : ¬Small x) : 0 < x.1 :=
  Nat.pos_of_ne_zero (fun e => h (.inl e))

def system (h : ¬Small x) :=
  (problem x).system ⟨0,letterPresent x h⟩ x.2.1

theorem pos (h : ¬Small x) : 1 ≤ x.2.1 :=
  Nat.pos_of_ne_zero (fun e => h (.inr e))

end Finite
end
end DirectTests
