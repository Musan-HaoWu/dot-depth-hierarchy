import TCS178
/-
Derived from Hao Wu and Liangran Zhao, DotDepth.lean, Apache-2.0.
Source commit 01266a86f00fb88eb4fa0327baec102c4b018d7c.
The language syntax and finite automaton operations below are the
parts used by the finite-base proof. See NOTICE.md and CHANGES.md.
-/
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.Computability.TuringMachine.ToPartrec
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finite.Prod
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Submonoid.Membership
import Mathlib.Logic.Equiv.List
import Mathlib.Computability.RE
import Mathlib.Computability.Primrec.List
import Mathlib.Tactic.Choose
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.Preorder.Finite
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Data.Finite.Set
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Set.Finite.List
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Fin.Basic

/-! # Boolean closure, polynomial closure and finite automata -/

open Set
open scoped Pointwise

namespace LanguageBase.Generation

abbrev Tests (U : Type*) := Set (Set U)

variable {A U : Type*}

def Theory (F : Tests U) (x y : U) : Prop := ∀ S ∈ F, x ∈ S → y ∈ S

/-- Boolean closure, including the empty language. -/
inductive BoolExpr (F : Tests U) : Set U → Prop
  | none : BoolExpr F ∅
  | atom {S} (h : S ∈ F) : BoolExpr F S
  | neg {S} (h : BoolExpr F S) : BoolExpr F Sᶜ
  | union {S T} (s : BoolExpr F S) (t : BoolExpr F T) : BoolExpr F (S ∪ T)

def boolean (F : Tests U) : Tests U := {S | BoolExpr F S}

variable {F : Tests U} {S T : Set U}

namespace BoolExpr

theorem inter (s : BoolExpr F S) (t : BoolExpr F T) : BoolExpr F (S ∩ T) := by
  simpa only [compl_union,compl_compl] using (s.neg.union t.neg).neg

theorem theory {x y : U} : Theory (boolean F) x y ↔ Theory F x y ∧ Theory F y x := by
  constructor
  · intro h
    refine ⟨fun S hs hx => h _ (.atom hs : BoolExpr F S) hx,?_⟩
    intro S hs hy
    by_contra no
    exact (show y ∈ Sᶜ from h _ ((BoolExpr.atom hs).neg) no) hy
  · rintro ⟨xy,yx⟩ S hs
    suffices x ∈ S ↔ y ∈ S from this.mp
    change BoolExpr F S at hs
    induction hs with
    | none => exact iff_of_false id id
    | atom h => exact ⟨xy _ h,yx _ h⟩
    | neg _ ih => exact not_congr ih
    | union _ _ ih ih' => exact or_congr ih ih'

end BoolExpr

/-- Boolean closure of the empty-word singleton. -/
def initial (U : Type*) [One U] : Tests U := boolean {{1}}

theorem initial_theory [One U] {x y : U} :
    Theory (initial U) x y ↔ (x = 1 ↔ y = 1) := by
  rw [initial,BoolExpr.theory]
  simp [Theory,iff_iff_implies_and_implies]

theorem initial_cases [One U] {S : Set U} (s : S ∈ initial U) :
    S = ∅ ∨ S = {1} ∨ S = ({1} : Set U)ᶜ ∨ S = univ := by
  have eq : ∀ x y, (x = (1 : U) ↔ y = 1) → x ∈ S → y ∈ S :=
    fun _ _ h => initial_theory.mpr h _ s
  by_cases one : (1 : U) ∈ S
  · by_cases other : ∃ x ∈ S, x ≠ (1 : U)
    · obtain ⟨x,hx,ne⟩ := other
      right; right; right
      apply eq_univ_of_forall
      intro y
      by_cases hy : y = 1
      · rwa [hy]
      exact eq _ _ (iff_of_false ne hy) hx
    · exact .inr (.inl (Subset.antisymm
        (fun x hx => mem_singleton_iff.mpr (Classical.byContradiction fun ne => other ⟨x,hx,ne⟩))
        (singleton_subset_iff.mpr one)))
  · rcases S.eq_empty_or_nonempty with h | ⟨x,hx⟩
    · exact .inl h
    right; right; left
    ext y
    have ne : x ≠ 1 := fun e => one (e ▸ hx)
    exact ⟨fun hy e => one ((mem_singleton_iff.mp e) ▸ hy),
      fun hy => eq _ _ (iff_of_false ne hy) hx⟩

end LanguageBase.Generation

namespace LanguageBase.Generation.Ordinary

variable {A : Type*}

abbrev Languages (A : Type*) := Tests (FreeMonoid A)

inductive Pattern (F : Languages A) : Set (FreeMonoid A) → Prop
  | gap {S} (h : S ∈ F) : Pattern F S
  | cons {S T} (a : A) (first : S ∈ F) (rest : Pattern F T) :
      Pattern F (S * {FreeMonoid.of a} * T)

inductive Polynomial (F : Languages A) : Set (FreeMonoid A) → Prop
  | none : Polynomial F ∅
  | single {S} (h : Pattern F S) : Polynomial F S
  | union {S T} (s : Polynomial F S) (t : Polynomial F T) : Polynomial F (S ∪ T)

def pol (F : Languages A) : Languages A := {S | Polynomial F S}

def basis (A : Type*) : ℕ → Languages A
  | 0 => initial (FreeMonoid A)
  | i+1 => boolean (pol (basis A i))

variable {F : Languages A} {S T : Set (FreeMonoid A)}

theorem Pattern.mark (a : A) (s : Pattern F S) (t : Pattern F T) :
    Pattern F (S * {FreeMonoid.of a} * T) := by
  induction s with
  | gap h => exact .cons a h t
  | cons b h _ ih =>
    rw [mul_assoc,mul_assoc]
    exact .cons b h (by rwa [← mul_assoc])

theorem Polynomial.mark (a : A) (s : Polynomial F S) (t : Polynomial F T) :
    Polynomial F (S * {FreeMonoid.of a} * T) := by
  induction s with
  | none => simpa using (Polynomial.none (F := F))
  | single h =>
    induction t with
    | none => simpa using (Polynomial.none (F := F))
    | single k => exact .single (h.mark a k)
    | union _ _ ih ih' => rw [Set.mul_union]; exact .union ih ih'
  | union _ _ ih ih' =>
    rw [Set.union_mul,Set.union_mul]
    exact .union ih ih'

/-- The induction principle used by the finite automaton certificates. -/
theorem Polynomial.induct {P : Set (FreeMonoid A) → Prop}
    (empty : P ∅) (gap : ∀ L ∈ F, P L)
    (join : ∀ L R, P L → P R → P (L ∪ R))
    (mark : ∀ a : A, ∀ L R, P L → P R → P (L * {FreeMonoid.of a} * R))
    (s : Polynomial F S) : P S := by
  induction s with
  | none => exact empty
  | single h =>
    induction h with
    | gap h => exact gap _ h
    | cons a first _ ih => exact mark a _ _ (gap _ first) ih
  | union _ _ ih ih' => exact join _ _ ih ih'

end LanguageBase.Generation.Ordinary

namespace LanguageBase.Generation.Effective

abbrev Program := ℕ × List (List ℕ)
abbrev Machine := Program × List ℕ
abbrev Word (k : ℕ) := FreeMonoid (Fin k)

variable {S : Type} {k : ℕ}

theorem word_induction {A : Type*} {P : FreeMonoid A → Prop} (w : FreeMonoid A)
    (nil : P 1) (snoc : ∀ u a, P u → P (u * FreeMonoid.of a)) : P w := by
  change P (FreeMonoid.ofList w.toList)
  induction w.toList using List.reverseRecOn with
  | nil => exact nil
  | append_singleton l a ih => exact snoc _ _ ih

def run (δ : S → ℕ → S) (x : S) (w : Word k) : S :=
  w.toList.foldl (fun s a => δ s a.val) x

@[simp] theorem run_one (δ : S → ℕ → S) (x : S) :
    run δ x (1 : Word k) = x := rfl

theorem run_mul (δ : S → ℕ → S) (x : S) (u v : Word k) :
    run δ x (u*v) = run δ (run δ x u) v := by
  simp only [run,FreeMonoid.toList_mul,List.foldl_append]

@[simp] theorem run_snoc (δ : S → ℕ → S) (x : S) (u : Word k) (a : Fin k) :
    run δ x (u * FreeMonoid.of a) = δ (run δ x u) a.val := by rw [run_mul]; rfl

namespace Program

def step (D : Program) (s a : ℕ) : ℕ := ((D.2[s]?).getD [])[a]?.getD 0

def eval (D : Program) (w : Word k) : ℕ := run D.step D.1 w

def states (D : Program) : List ℕ := D.1 :: 0 :: D.2.flatten

theorem start_mem (D : Program) : D.1 ∈ D.states := List.mem_cons_self

theorem step_mem (D : Program) (s a : ℕ) : D.step s a ∈ D.states := by
  unfold step states
  cases h : D.2[s]? with
  | none => simp
  | some l =>
    simp only [Option.getD_some]
    cases g : l[a]? with
    | none => simp
    | some t =>
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_flatten.mpr ⟨l,List.mem_iff_getElem?.mpr ⟨s,h⟩,
          List.mem_iff_getElem?.mpr ⟨a,g⟩⟩))

@[simp] theorem eval_one (D : Program) : D.eval (1 : Word k) = D.1 := rfl

@[simp] theorem eval_snoc (D : Program) (u : Word k) (a : Fin k) :
    D.eval (u * FreeMonoid.of a) = D.step (D.eval u) a.val := run_snoc _ _ _ _

end Program

def accepts (k : ℕ) (D : Machine) : Set (Word k) := {w | D.1.eval w ∈ D.2}

end LanguageBase.Generation.Effective

namespace LanguageBase.Generation.ProWords

variable {A M N : Type*}

theorem ordinary_cuts {u v x y : FreeMonoid A} (eq : u*v = x*y) :
    ∃ t, (u=x*t ∧ y=t*v) ∨ (x=u*t ∧ v=t*y) := by
  have e : u.toList ++ v.toList = x.toList ++ y.toList := congrArg FreeMonoid.toList eq
  rcases List.append_eq_append_iff.mp e with ⟨l,h⟩ | ⟨l,h⟩
  · exact ⟨FreeMonoid.ofList l,.inr h⟩
  · exact ⟨FreeMonoid.ofList l,.inl h⟩

end LanguageBase.Generation.ProWords

namespace LanguageBase.Generation.Effective

variable {k : ℕ}

structure Action (S : Type) where
  act : S → S

instance {S : Type} : Monoid (Action S) where
  mul x y := ⟨fun s => y.act (x.act s)⟩
  one := ⟨id⟩
  one_mul := by intro x; rfl
  mul_one := by intro x; rfl
  mul_assoc := by intro x y z; rfl

instance {S : Type} [Finite S] : Finite (Action S) :=
  Finite.of_injective Action.act (by rintro ⟨f⟩ ⟨g⟩ h; exact congrArg Action.mk h)

namespace Program

def State (D : Program) := {s : ℕ // s ∈ D.states}

instance (D : Program) : Finite D.State := D.states.finite_toSet

def trans (D : Program) (k : ℕ) : Word k →* Action D.State :=
  FreeMonoid.lift fun a => ⟨fun s => ⟨D.step s.val a.val,D.step_mem _ _⟩⟩

def output (D : Program) (m : Action D.State) : ℕ :=
  (m.act ⟨D.1,D.start_mem⟩).val

theorem recognized (D : Program) (w : Word k) : D.eval w = D.output (D.trans k w) := by
  induction w using word_induction with
  | nil => rw [map_one]; rfl
  | snoc w a ih =>
    rw [eval_snoc,ih,map_mul,trans,FreeMonoid.lift_eval_of]
    rfl

end Program
end LanguageBase.Generation.Effective
