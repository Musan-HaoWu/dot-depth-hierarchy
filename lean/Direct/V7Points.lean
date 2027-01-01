import V7Signature
import DirectUnit
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finite.Prod

/-! # Finite quotients of cut signatures -/
namespace Direct.Words
open TCS178
set_option autoImplicit false
noncomputable section
variable {A M : Type}
scoped instance wordSem : Sem (List A) where
  mul := List.append
  assoc := List.append_assoc

def wordsUnit : UnitInfo (List A) := ⟨[],fun _ => rfl,List.append_nil⟩

instance tagFinite [Finite A] [Finite M] (n) : Finite (Tag A M n) := by
  induction n with
  | zero => exact (inferInstance : Finite M)
  | succ n ih =>
    rw [Tag]
    let _ := ih
    infer_instance

def enum (X : Type) [Finite X] : List X := by
  let _ := Fintype.ofFinite X
  exact Finset.univ.toList

theorem mem_enum {X : Type} [Finite X] (x : X) : x ∈ enum X := by
  unfold enum
  simp
theorem nodup_enum (X : Type) [Finite X] : (enum X).Nodup := Finset.nodup_toList _

/-- A colour morphism and a possibly coarser kernel specifying the base.
The numbers δ are just names of base classes. -/
structure Input (A M : Type) where
  α : List A → M
  kernel : Compatible α
  η : List A → Nat
  basis : Compatible η
  read : ∀ ⦃u v⦄, α u = α v → η u = η v

namespace Input
variable (X : Input A M) {k m i : Nat}

def Point (k : Nat) := {u : Tag A M (k+2) // ∃ w, code X.α (k+2) w = u}
instance finite [Finite A] [Finite M] (k : Nat) : Finite (X.Point k) := by unfold Point; infer_instance

def ev (k : Nat) (w : List A) : X.Point k := ⟨_,w,rfl⟩
def rep (u : X.Point k) : List A := Classical.choose u.property
theorem test {u v} : X.ev k u = X.ev k v ↔ EqAt X.α (k+2) u v :=
  ⟨fun e => congrArg Subtype.val e,fun e => Subtype.ext e⟩
theorem onto (u : X.Point k) : X.ev k (X.rep u) = u :=
  Subtype.ext (Classical.choose_spec u.property)
theorem repr (k w) : EqAt X.α (k+2) (X.rep (X.ev k w)) w := X.test.mp (X.onto _)

def times (u v : X.Point k) : X.Point k := X.ev k (X.rep u ++ X.rep v)
theorem times_ev (k u v) : X.times (X.ev k u) (X.ev k v) = X.ev k (u++v) :=
  X.test.mpr (code_ok X.kernel _ (X.repr k u) (X.repr k v))

instance sem (k : Nat) : Sem (X.Point k) where
  mul := X.times
  assoc u v w := by
    have eq (x y z : List A) : X.times (X.times (X.ev k x) (X.ev k y)) (X.ev k z) =
        X.times (X.ev k x) (X.times (X.ev k y) (X.ev k z)) := by
      rw [times_ev,times_ev,times_ev,times_ev,List.append_assoc]
    have e := eq (X.rep u) (X.rep v) (X.rep w)
    rw [X.onto,X.onto,X.onto] at e
    exact e

theorem cat (k u v) : X.ev k (u++v) = X.ev k u * X.ev k v := (X.times_ev _ _ _).symm

def col (u : X.Point k) := X.α (X.rep u)
theorem col_ev (k w) : X.col (X.ev k w) = X.α w := (X.repr k w).color

def proj (k m : Nat) (u : X.Point m) := X.ev k (X.rep u)
theorem proj_ev (le : k ≤ m) (w) : X.proj k m (X.ev m w) = X.ev k w :=
  X.test.mpr (EqAt.down (by omega : k+2 ≤ m+2) (X.repr m w))

def unit (k : Nat) : UnitInfo (X.Point k) where
  one := X.ev k []
  left u := by
    conv => lhs; arg 2; rw [← X.onto u]
    rw [← cat,List.nil_append,onto]
  right u := by
    conv => lhs; arg 1; rw [← X.onto u]
    rw [← cat,List.append_nil,onto]

theorem forget {u : X.Point k} {v} (h : X.proj 0 k u = X.ev 0 v) :
    X.α (X.rep u) = X.α v := (X.test.mp h).color

def le (k i : Nat) (u v : X.Point k) := rel X.η i (k+2) (X.rep u) (X.rep v)
theorem le_ev (k i x y) : X.le k i (X.ev k x) (X.ev k y) ↔ rel X.η i (k+2) x y := by
  have r := (series X.basis i).law (k+2)
  exact ⟨fun h => r.trans (determines X.read _ (X.repr k x).flip) (r.trans h
    (determines X.read _ (X.repr k y))),fun h => r.trans (determines X.read _ (X.repr k x))
      (r.trans h (determines X.read _ (X.repr k y).flip))⟩

theorem eq_rel {x y} (e : X.ev k x = X.ev k y) (i) : rel X.η i (k+2) x y :=
  determines X.read i (X.test.mp e)

theorem compat {k i} (a b x y : X.Point k) (p : X.le k i a b) (q : X.le k i x y) :
    X.le k i (a*x) (b*y) :=
  (X.le_ev k i _ _).mpr (((series X.basis i).law _).mul p q)

theorem length {x y} (e : X.ev k x = X.ev k y) (short : x.length ≤ k+2) : x.length ≤ y.length :=
  long ((series X.basis 1).down short (X.eq_rel e 1)) (Nat.le_refl _)

#print axioms compat
end Input
end
end Direct.Words
