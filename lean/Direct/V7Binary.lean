import V7Lift

/-! # Binary splitting with three different families of preorders

The map may be a concatenation with a prescribed middle letter. It
need not be monotone or associative. Precision is independent of the
sizes of the tree and its lists of slots. -/
namespace Direct.Lifting
set_option autoImplicit false
variable {L R Z : Nat → Type} {E : Type} {m r H K : Nat}

structure Levels (L : Nat → Type) where
  ord : ∀ p, Order (L p)
  proj : (q : Nat) → {p : Nat} → L p → L q
  same : ∀ {p} (x : L p), 1 ≤ p → proj p x = x
  comp : ∀ {r q p} (x : L p), 1 ≤ r → r ≤ q → q ≤ p → proj r (proj q x) = proj r x
  mono : ∀ {q p} {x y : L p}, 1 ≤ q → q ≤ p →
    (ord p).le x y → (ord q).le (proj q x) (proj q y)

structure Binary (A : Levels L) (B : Levels R) (C : Levels Z) where
  mul : {p : Nat} → L p → R p → Z p
  project : ∀ {q p} (x : L p) (y : R p), 1 ≤ q → q ≤ p →
    C.proj q (mul x y) = mul (A.proj q x) (B.proj q y)
  cut : ∀ {p} (x : L p) (y : R p) (z : Z p), 1 < p → (C.ord p).le (mul x y) z →
    ∃ (a : L (p-1)) (b : R (p-1)), mul a b = C.proj (p-1) z ∧
      (A.ord (p-1)).le (A.proj (p-1) x) a ∧ (B.ord (p-1)).le (B.proj (p-1) y) b

namespace Binary
variable {A : Levels L} {B : Levels R} {C : Levels Z} (J : Binary A B C)

def rule (m) (pos : 1 ≤ r) :
    Rule (fun p => L p × R p) (C.ord m) ((A.ord r).prod (B.ord r)) r m where
  read x := (A.proj r x.1,B.proj r x.2)
  ok {p} a z := (C.ord p).le (J.mul a.1 a.2) (C.proj p z)
  out a z := J.mul a.1 a.2 = C.proj r z
  up {p} _ _ _ a b e f := (C.ord p).trans e (C.mono (Nat.le_trans pos a) b f)
  step := by
    intro d a z rd dm e
    obtain ⟨b,c,f,h,k⟩ := J.cut _ _ _ (by omega) e
    have l := A.mono pos (show r ≤ d-1 by omega) h
    have u := B.mono pos (show r ≤ d-1 by omega) k
    rw [A.comp _ pos (by omega) (by omega)] at l
    rw [B.comp _ pos (by omega) (by omega)] at u
    rw [C.comp z (by omega) (by omega) dm] at f
    refine ⟨(b,c),⟨l,u⟩,?_,?_⟩
    · change (C.ord (d-1)).le (J.mul b c) _
      rw [f]; exact (C.ord _).refl _
    · change J.mul (A.proj r b) (B.proj r c) = C.proj r z
      rw [← J.project b c pos (by omega),f,C.comp _ pos (by omega) (by omega)]

theorem uniform (pos : 1 ≤ r) (l : (A.ord r).Height H) (q : (B.ord r).Height K)
    (room : r+H+K-1 ≤ m) (x : L m) (y : R m) (val : E → Z m) (t : Rose (List E))
    (above : (C.ord m).Above val (J.mul x y) t) :
    ((A.ord r).prod (B.ord r)).Assign val (fun a z => J.mul a.1 a.2 = C.proj r z)
      (A.proj r x,B.proj r y) t := by
  have := l _ _ (.start (A.proj r x))
  have := q _ _ (.start (B.proj r y))
  have h := (A.ord r).product_height (B.ord r) l q
  refine (J.rule m pos).lift h (by omega) val t (x,y) _ ?_ above
  change (C.ord m).le (J.mul x y) (C.proj m (J.mul x y))
  rw [C.same _ (by omega)]
  exact (C.ord m).refl _

#print axioms uniform
end Binary
end Direct.Lifting
