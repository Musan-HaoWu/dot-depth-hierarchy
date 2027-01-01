import V7Points
import DirectTests

/-! # The polynomial and Boolean hierarchy over a finite kernel

Work with the same ordinary-word operation Polynomial as the uniform
dot-depth machine. The name of a base class is interpreted only by equality.
-/
namespace Direct.Words
open LanguageBase.Generation LanguageBase.Generation.Ordinary
open TCS178 Set DirectTests.Precision
open scoped Pointwise
set_option autoImplicit false
variable {A M D : Type} {η : List A → D}
abbrev Lang (A : Type) := Set (FreeMonoid A)

def level (η : List A → D) : Nat → Languages A
  | 0 => {L | ∀ u v : FreeMonoid A, η u.toList = η v.toList → (u ∈ L ↔ v ∈ L)}
  | i+1 => boolean (pol (level η i))

def Sat (η : List A → D) (i n : Nat) (L : Lang A) :=
  ∀ u v : FreeMonoid A, Both (rel η i n) u.toList v.toList → (u ∈ L ↔ v ∈ L)

def Up (η : List A → D) (i n : Nat) (L : Lang A) :=
  ∀ u v : FreeMonoid A, rel η i n u.toList v.toList → u ∈ L → v ∈ L

variable (ok : Compatible η) {i m n : Nat} {L R : Lang A}

include ok in
theorem Sat.more (h : Sat η i m L) (e : m ≤ n) : Sat η i n L :=
  fun x y g => h x y ⟨(series ok i).down e g.1,(series ok i).down e g.2⟩

include ok in
theorem Up.more (h : Up η i m L) (e : m ≤ n) : Up η i n L :=
  fun x y g => h x y ((series ok i).down e g)

theorem Up.sat (h : Up η i m L) : Sat η i m L :=
  fun x y g => ⟨h x y g.1,h y x g.2⟩

theorem marked (a : A) (u v : FreeMonoid A) :
    (u * FreeMonoid.of a * v).toList = join (some a) u.toList v.toList :=
  List.append_assoc _ _ _

theorem Up.mark (a : A) (p : Up η (i+1) n L) (q : Up η (i+1) n R) :
    Up η (i+1) (n+1) (L * {FreeMonoid.of a} * R) := by
  intro u v e h
  obtain ⟨x,b,y,c,rfl⟩ := mark_mem.mp h
  obtain ⟨s,t,f,l,r⟩ := cuts e _ _ _ (marked a x y)
  refine mark_mem.mpr ⟨FreeMonoid.ofList s,p _ _ l b,FreeMonoid.ofList t,q _ _ r c,?_⟩
  apply FreeMonoid.toList.injective
  exact (marked a _ _).trans f.symm

include ok in
theorem pol_up (p : ∀ L ∈ level η i, ∃ n, Sat η i n L)
    (h : Polynomial (level η i) L) : ∃ n, Up η (i+1) n L := by
  apply Polynomial.induct (P := fun L => ∃ n, Up η (i+1) n L) _ _ _ _ h
  · exact ⟨0,fun _ _ _ h => h.elim⟩
  · intro U u
    obtain ⟨n,g⟩ := p _ u
    exact ⟨n,fun x y e => (g x y (lower (Nat.lt_succ_self i) e)).mp⟩
  · rintro U V ⟨m,g⟩ ⟨n,f⟩
    exact ⟨max m n,fun x y e r =>
      r.imp (g.more ok (Nat.le_max_left m n) x y e) (f.more ok (Nat.le_max_right m n) x y e)⟩
  · rintro a U V ⟨m,g⟩ ⟨n,f⟩
    exact ⟨max m n + 1,(g.more ok (Nat.le_max_left m n)).mark a
      (f.more ok (Nat.le_max_right m n))⟩

include ok in
theorem sound (i) (L : Lang A) (h : L ∈ level η i) : ∃ n, Sat η i n L := by
  induction i generalizing L with
  | zero => exact ⟨0,fun _ _ e => h _ _ e.1⟩
  | succ i ih =>
    change BoolExpr (pol (level η i)) L at h
    induction h with
    | none => exact ⟨0,fun _ _ _ => Iff.rfl⟩
    | atom a =>
      obtain ⟨n,g⟩ := pol_up ok ih a
      exact ⟨n,g.sat⟩
    | neg _ a =>
      obtain ⟨n,g⟩ := a
      exact ⟨n,fun x y e => not_congr (g x y e)⟩
    | union _ _ a b =>
      obtain ⟨n,g⟩ := a
      obtain ⟨m,f⟩ := b
      exact ⟨max n m,fun x y e => or_congr
        (g.more ok (Nat.le_max_left _ _) x y e) (f.more ok (Nat.le_max_right _ _) x y e)⟩

def up (η : List A → D) (i n : Nat) (u : FreeMonoid A) : Lang A :=
  {v | rel η i n u.toList v.toList}
def block (η : List A → D) (i n : Nat) (u : FreeMonoid A) : Lang A :=
  {v | Both (rel η i n) u.toList v.toList}

include ok in
theorem block_sat (u : FreeMonoid A) : Sat η i n (block η i n u) := by
  have g := ((series ok i).law n).both
  exact fun _ _ e => ⟨fun r => g.trans r e,fun r => g.trans r ⟨e.2,e.1⟩⟩

theorem level_meet (g : L ∈ level η i) (f : R ∈ level η i) : L ∩ R ∈ level η i := by
  cases i with
  | zero => exact fun x y h => and_congr (g x y h) (f x y h)
  | succ i => exact BoolExpr.inter g f

namespace Input
variable [Finite A] [Finite M] (X : Input A M)

theorem finiteClasses {Z : Type} (i n : Nat) (f : FreeMonoid A → Z)
    (coh : ∀ u v, Both (rel X.η i n) u.toList v.toList → f u = f v) : (range f).Finite := by
  let d : X.Point n → Z := fun x => f (FreeMonoid.ofList (X.rep x))
  apply (Set.finite_range d).subset
  rintro _ ⟨u,rfl⟩
  have e := EqAt.down (show n ≤ n+2 by omega) (X.repr n u.toList)
  exact ⟨X.ev n u.toList,coh _ _ ⟨determines X.read _ e,determines X.read _ e.flip⟩⟩

theorem finiteBlocks (i n) : (range (block X.η i n)).Finite := by
  apply X.finiteClasses i n
  intro u v e
  ext z
  have g := ((series X.basis i).law n).both
  exact ⟨fun a => g.trans ⟨e.2,e.1⟩ a,fun a => g.trans e a⟩

theorem finiteUp (i n) : (range (up X.η i n)).Finite := by
  apply X.finiteClasses i n
  intro u v e
  ext z
  have g := (series X.basis i).law n
  exact ⟨fun a => g.trans e.2 a,fun a => g.trans e.1 a⟩

end Input
#print axioms sound
end Direct.Words
