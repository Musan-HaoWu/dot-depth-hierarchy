import DirectTarget
namespace Direct
open TCS178
set_option autoImplicit false
variable {U W Y T : Type} [Sem U] [Sem W] [OrdSem Y] [OrdSem T]
instance pairSem {A B : Type} [Sem A] [Sem B] : Sem (A × B) where
  mul a b := (a.1*b.1,a.2*b.2)
  assoc _ _ _ := Prod.ext (Sem.assoc _ _ _) (Sem.assoc _ _ _)

inductive Generated {Z : Type} [Sem Z] (p : Z → Prop) : Z → Prop where
  | leaf {z} : p z → Generated p z
  | mul {x y} : Generated p x → Generated p y → Generated p (x*y)

def FF (W : Type) [Sem W] (M : Target U Y T) (E : UnitInfo W) (F : UnitInfo Y) (G : UnitInfo U)
    (d : Nat) :=
  ∀ D : Input M (W × Y), D.cap = d →
    (∀ x, D.old x = x.2) → D.word (E.one,F.one) = G.one →
    Covered D 0 (E.one,F.one) → ∀ x, Generated (Covered D 0) x → Covered D d x

def schedule (next : Nat → Nat) (q : Nat) : Nat → Nat
  | 0 => q
  | n+1 => next (schedule next q n)
theorem increasing (next : Nat → Nat) (grow : ∀ q, q ≤ next q) (q : Nat) {a b : Nat}
    (e : a ≤ b) : schedule next q a ≤ schedule next q b := by
  induction e with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (grow _)

theorem fromLeaves (M : Target U Y T) (E : UnitInfo W) (F : UnitInfo Y) (G : UnitInfo U)
    {h : Nat} (trees : FF W M E F G h)
    (eval : W → U) (id : eval E.one = G.one) (mul : ∀ u v, eval (u*v) = eval u * eval v)
    (k : Nat) (Q : Nat → W → T)
    (top : ∀ w, Q k w = M.Q (eval w))
    (lower : ∀ i m, k ≤ i → i ≤ m → ∀ w, Q m w ≤ Q i w)
    (next : Nat → Nat) (grow : ∀ i, i ≤ next i)
    (cut : ∀ i, k ≤ i → ∀ x y, Q (next i) (x*y) ≤ Q i x * Q i y)
    (many : ∀ i, k ≤ i → ∀ n (xs : List W), xs.length ≤ n → ∀ z,
      Q (schedule next i n) (xs.foldr (· * ·) z) ≤
        (xs.map (Q i)).foldr (· * ·) (Q i z))
    (q) (kq : k ≤ q) (C : Nat → W × Y → Prop)
    (spec : ∀ m x, C m x ↔ ∃ t, TCS178.Ready M (eval x.1) x.2 t ∧ Q m x.1 ≤ t)
    (unit : C q (E.one,F.one)) :
    q ≤ schedule next q h ∧ ∀ x, Generated (C q) x → C (schedule next q h) x := by
  let s := schedule next q
  have base (i) : k ≤ s i := Nat.le_trans kq (increasing next grow q (Nat.zero_le i))
  have coord (xs : List (W × Y)) (z : W × Y) :
      (xs.foldr (· * ·) z).1 = (xs.map Prod.fst).foldr (· * ·) z.1 := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      change a.1 * (xs.foldr (· * ·) z).1 = a.1 * _
      rw [ih]
  have plus (i n) : s (i+n) = schedule next (s i) n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change next (s (i+n)) = next (schedule next (s i) n)
      rw [ih]
  let D : Input M (W × Y) := {
    word := fun x => eval x.1
    old := Prod.snd
    wordMul := fun _ _ => mul _ _
    oldMul := fun _ _ => rfl
    demand := fun i x => Q (s i) x.1
    cap := h
    lower := fun {i j} ij _ w => lower _ _ (base i) (increasing next grow q ij) _
    base := fun x => by rw [← top]; exact lower _ _ (Nat.le_refl _) (base 0) _
    splitMany := by
      intro t d _ xs room z
      have a := many _ (base t) (d-t) (xs.map Prod.fst) (by rw [List.length_map]; omega) z.1
      rw [← plus,show t + (d-t) = d by omega,List.map_map] at a
      change Q (s d) (xs.foldr (· * ·) z).1 ≤ _
      rw [coord]
      exact a
    split := fun {i} _ x y => cut _ (base i) _ _
  }
  refine ⟨increasing next grow q (Nat.zero_le _),?_⟩
  intro x e
  apply (spec _ _).mpr
  apply trees D rfl (fun _ => rfl) id ((spec _ _).mp unit)
  induction e with
  | leaf a => exact .leaf ((spec _ _).mp a)
  | mul _ _ a b => exact .mul a b
end Direct
