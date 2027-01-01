import V7Context

/-!
# Comparisons by cuts

A cut carries an optional distinguished letter. Its two sides are compared
at one smaller depth. There is no assumption on the multiplication in the
finite base beyond compatibility of its kernel with concatenation.
-/
namespace Direct.Words
set_option autoImplicit false
variable {A D : Type}

abbrev Relation (A : Type) := List A → List A → Prop
def Matches (R : Relation A) (x y : List A) :=
  ∀ a u v, x = join a u v → ∃ s t, y = join a s t ∧ R u s ∧ R v t

theorem match_mono {R S : Relation A} (f : ∀ u v, R u v → S u v)
    {x y} (h : Matches R x y) : Matches S x y := by
  intro a u v e
  obtain ⟨s,t,g,l,r⟩ := h a u v e
  exact ⟨s,t,g,f _ _ l,f _ _ r⟩

structure Laws (R : Relation A) : Prop where
  refl : ∀ x, R x x
  trans : ∀ {x y z}, R x y → R y z → R x z
  mul : ∀ {x y u v}, R x y → R u v → R (x++u) (y++v)

def Both (R : Relation A) (x y : List A) := R x y ∧ R y x
theorem Laws.both {R : Relation A} (r : Laws R) : Laws (Both R) where
  refl x := ⟨r.refl x,r.refl x⟩
  trans a b := ⟨r.trans a.1 b.1,r.trans b.2 a.2⟩
  mul a b := ⟨r.mul a.1 b.1,r.mul a.2 b.2⟩

structure Series (P : Nat → Relation A) : Prop where
  law : ∀ n, Laws (P n)
  prev : ∀ n x y, P (n+1) x y → P n x y

theorem Series.down {P : Nat → Relation A} (r : Series P) {n m : Nat}
    (le : n ≤ m) {x y} (h : P m x y) : P n x y := by
  induction le with
  | refl => exact h
  | step _ ih => exact ih (r.prev _ _ _ h)

/-- The positive tests one grade above P. -/
def layer (P : Nat → Relation A) : Nat → Relation A
  | 0 => Both (P 0)
  | n+1 => fun x y => Both (P (n+1)) x y ∧ Matches (layer P n) x y

theorem layer_lower (P : Nat → Relation A) (n) {x y} (h : layer P n x y) : Both (P n) x y := by
  cases n
  · exact h
  · exact h.1

theorem layer_series {P : Nat → Relation A} (p : Series P) : Series (layer P) := by
  have prev (n x y) (l : layer P (n+1) x y) : layer P n x y := by
    induction n generalizing x y with
    | zero => exact ⟨p.prev _ _ _ l.1.1,p.prev _ _ _ l.1.2⟩
    | succ n ih =>
      exact ⟨⟨p.prev _ _ _ l.1.1,p.prev _ _ _ l.1.2⟩,match_mono ih l.2⟩
  refine ⟨?_,prev⟩
  intro n
  induction n with
  | zero => exact (p.law 0).both
  | succ n ih =>
    refine ⟨fun x => ⟨(p.law _).both.refl x,fun _ u v h => ⟨u,v,h,ih.refl _,ih.refl _⟩⟩,?_,?_⟩
    · intro x y z a b
      refine ⟨(p.law _).both.trans a.1 b.1,?_⟩
      intro c u v e
      obtain ⟨w,t,g,s,r⟩ := a.2 c u v e
      obtain ⟨d,f,j,l,k⟩ := b.2 c w t g
      exact ⟨d,f,j,ih.trans s l,ih.trans r k⟩
    · intro x y s t xy st
      refine ⟨(p.law _).both.mul xy.1 st.1,?_⟩
      intro a u v e
      rcases locate e with ⟨w,q,rfl⟩|⟨w,q,rfl⟩
      · obtain ⟨d,f,rfl,l,r⟩ := xy.2 a u w q
        exact ⟨d,f++t,by simp [join],l,ih.mul r (prev n _ _ st)⟩
      · obtain ⟨d,f,rfl,l,r⟩ := st.2 a w v q
        exact ⟨y++d,f,by simp [join],ih.mul (prev n _ _ xy) l,r⟩

def rel (η : List A → D) : Nat → Nat → Relation A
  | 0 => fun _ x y => η x = η y
  | i+1 => layer (rel η i)

def Compatible (η : List A → D) :=
  ∀ ⦃x y u v⦄, η x = η y → η u = η v → η (x++u) = η (y++v)

theorem series {η : List A → D} (ok : Compatible η) (i) : Series (rel η i) := by
  induction i with
  | zero => exact ⟨fun _ => ⟨fun _ => rfl,fun a b => Eq.trans a b,fun a b => ok a b⟩,
      fun _ _ _ h => h⟩
  | succ i ih => exact layer_series ih

theorem lower {η : List A → D} {i j n} (lt : i < j) {x y} (h : rel η j n x y) :
    Both (rel η i n) x y := by
  induction j with
  | zero => omega
  | succ j ih =>
    have e := layer_lower (rel η j) n h
    by_cases q : i = j
    · exact q.symm ▸ e
    exact ih (by omega) e.1

theorem cuts {η : List A → D} {i n} {x y} (h : rel η (i+1) (n+1) x y) :
    Matches (rel η (i+1) n) x y := h.2

#print axioms series
end Direct.Words
