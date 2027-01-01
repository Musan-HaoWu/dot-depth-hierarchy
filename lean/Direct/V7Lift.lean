import DirectAF

/-! # Lifting an ordered tree at bounded loss

Only a single move on one slot is given. A strict move has to spend
a unit of height. A move inside a class settles a slot without affecting
the anchor used by the children. No binary operation is assumed. -/
namespace Direct.Lifting
set_option autoImplicit false
variable {A B Z E : Type} {U : Nat → Type} {m r H : Nat}

structure Order (A : Type) where
  le : A → A → Prop
  refl : ∀ a, le a a
  trans : ∀ {a b c}, le a b → le b c → le a c

namespace Order
variable (P : Order A) (Q : Order B)
def Eqv (a b) := P.le a b ∧ P.le b a

inductive Chain : Nat → A → Prop
  | start (x) : Chain 0 x
  | rise {n x y} : Chain n x → P.le x y → ¬P.le y x → Chain (n+1) y

def Height (H) := ∀ n a, P.Chain n a → n < H

theorem mono {n a b} (c : P.Chain n a) (l : P.le a b) : P.Chain n b := by
  cases c with
  | start => exact .start _
  | rise q e f => exact .rise q (P.trans e l) (fun u => f (P.trans l u))

def prod : Order (A × B) where
  le a b := P.le a.1 b.1 ∧ Q.le a.2 b.2
  refl _ := ⟨P.refl _,Q.refl _⟩
  trans x y := ⟨P.trans x.1 y.1,Q.trans x.2 y.2⟩

theorem product_height {L R} (l : P.Height L) (r : Q.Height R) :
    (P.prod Q).Height (L+R-1) := by
  intro n x c
  have p : ∃ i j, i+j = n ∧ P.Chain i x.1 ∧ Q.Chain j x.2 := by
    induction c with
    | start => exact ⟨0,0,rfl,.start _,.start _⟩
    | @rise n a b _ u v ih =>
      obtain ⟨i,j,e,f,g⟩ := ih
      by_cases w : P.le b.1 a.1
      · exact ⟨i,j+1,by omega,P.mono f u.1,.rise g u.2 (fun z => v ⟨w,z⟩)⟩
      exact ⟨i+1,j,by omega,.rise f u.1 w,Q.mono g u.2⟩
  obtain ⟨i,j,e,f,g⟩ := p
  have := l _ _ f
  have := r _ _ g
  omega

/-- An empty list of slots is allowed. The class centre is a witness
and need not be a slot. -/
def Above (val : E → A) (x : A) : Rose (List E) → Prop
  | .node ls cs => ∃ c, P.le x c ∧ (∀ t ∈ ls, P.Eqv c (val t)) ∧ ∀ t ∈ cs, Above val c t

/-- Choose a value independently for each occurrence. All choices at
one node must be equivalent. They may be reused at its descendants. -/
def Assign (val : E → Z) (out : A → Z → Prop) (x : A) : Rose (List E) → Prop
  | .node ls cs => ∃ c, P.le x c ∧
      (∀ t ∈ ls, ∃ a, out a (val t) ∧ P.Eqv c a) ∧ ∀ t ∈ cs, Assign val out c t

theorem below {val : E → Z} {out : A → Z → Prop} {x y : A} {t}
    (l : P.le x y) (a : P.Assign val out y t) : P.Assign val out x t := by
  cases t
  rw [Assign] at a ⊢
  obtain ⟨z,e,u,v⟩ := a
  exact ⟨z,P.trans l e,u,v⟩
end Order

/-- Input labels live in Z. A working anchor at precision p has type U p
and is read in the fixed output preorder A. -/
structure Rule (U : Nat → Type) (P : Order Z) (Q : Order A) (r m : Nat) where
  read : {d : Nat} → U d → A
  ok : {d : Nat} → U d → Z → Prop
  out : A → Z → Prop
  up : ∀ {d} {a : U d} {x y}, r ≤ d → d ≤ m → ok a x → P.le x y → ok a y
  step : ∀ {d} (a : U d) z, r < d → d ≤ m → ok a z →
    ∃ b : U (d-1), Q.le (read a) (read b) ∧ ok b z ∧ out (read b) z

namespace Rule
variable {P : Order Z} {Q : Order A} (J : Rule U P Q r m)

private theorem work (height : Q.Height H) (val : E → Z)
    (t : Rose (List E)) (z : Z) (above : P.Above val z t)
    (d n : Nat) (a : U d) (dm : d ≤ m) (ok : J.ok a z) (chain : Q.Chain n (J.read a))
    (room : r+H ≤ d+n) : Q.Assign val J.out (J.read a) t := by
  have rd : r < d := by have := height _ _ chain; omega
  cases t with
  | node ls cs =>
    rw [Order.Above] at above
    obtain ⟨w,l,slots,kids⟩ := above
    have cur := J.up (Nat.le_of_lt rd) dm ok l
    by_cases more : ∃ b : U (d-1), Q.le (J.read a) (J.read b) ∧
        ¬Q.le (J.read b) (J.read a) ∧ J.ok b w
    · obtain ⟨b,u,v,e⟩ := more
      have again : P.Above val w (.node ls cs) := by
        rw [Order.Above]
        exact ⟨w,P.refl _,slots,kids⟩
      exact Q.below u (work height val _ _ again (d-1) (n+1) b (by omega) e
        (.rise chain u v) (by omega))
    rw [Order.Assign]
    refine ⟨J.read a,Q.refl _,?_,?_⟩
    · intro t h
      obtain ⟨b,u,v,e⟩ := J.step a _ rd dm (J.up (Nat.le_of_lt rd) dm cur (slots _ h).1)
      exact ⟨_,e,u,Classical.byContradiction fun q =>
        more ⟨b,u,q,J.up (by omega) (by omega) v (slots _ h).2⟩⟩
    intro t mt
    exact work height val _ _ (kids t mt) d n a dm cur chain room
termination_by (sizeOf t,d)
decreasing_by
  · subst_vars; apply Prod.Lex.right; omega
  · apply Prod.Lex.left
    have lt := List.sizeOf_lt_of_mem mt
    simp_wf; subst_vars; try simp only [Rose.node.sizeOf_spec]
    omega

theorem lift (height : Q.Height H) (enough : r+H ≤ m)
    (val : E → Z) (t : Rose (List E)) (a : U m) (z : Z)
    (ok : J.ok a z) (above : P.Above val z t) :
    Q.Assign val J.out (J.read a) t :=
  J.work height val t z above m 0 a (Nat.le_refl _) ok (.start _) enough

end Rule
#print axioms Rule.lift
#print axioms Order.product_height
end Direct.Lifting
