import V7Local

/-! # A single tower for all grades

An exact depth-n signature records the colour and the possible pairs
of signatures at each shallower cut. Equality of signatures implies
both directions of every comparison at that depth.
-/
namespace Direct.Words
set_option autoImplicit false
variable {A M D : Type} {α : List A → M} {η : List A → D}
variable {x y u v : List A} {n i : Nat}

def Tag (A M : Type) : Nat → Type
  | 0 => M
  | n+1 => Tag A M n × (Option A → Tag A M n → Tag A M n → Prop)

def code (α : List A → M) : (n : Nat) → List A → Tag A M n
  | 0 => α
  | n+1 => fun w => (code α n w,fun a p q =>
      ∃ s t, w = join a s t ∧ code α n s = p ∧ code α n t = q)

def EqAt (α : List A → M) (n : Nat) (u v : List A) := code α n u = code α n v

theorem EqAt.prev (e : EqAt α (n+1) x y) : EqAt α n x y :=
  congrArg (@Prod.fst _ _) e

theorem EqAt.cut (e : EqAt α (n+1) x y) : Matches (EqAt α n) x y := by
  intro a u v h
  have g : (code α (n+1) y).2 a (code α n u) (code α n v) := by
    rw [← show code α (n+1) x = _ from e]
    exact ⟨u,v,h,rfl,rfl⟩
  obtain ⟨s,t,p,l,r⟩ := g
  exact ⟨s,t,p,l.symm,r.symm⟩

theorem EqAt.down {m} (le : n ≤ m) (e : EqAt α m x y) : EqAt α n x y := by
  induction le with
  | refl => exact e
  | step _ ih => exact ih e.prev

theorem EqAt.color (e : EqAt α n x y) : α x = α y := EqAt.down (Nat.zero_le _) e
theorem EqAt.flip (e : EqAt α n x y) : EqAt α n y x := Eq.symm e

theorem eqAt_succ (e : EqAt α n x y)
    (l : Matches (EqAt α n) x y) (r : Matches (EqAt α n) y x) : EqAt α (n+1) x y := by
  have one {s t : List A} (h : Matches (EqAt α n) s t) (a p q)
      (g : (code α (n+1) s).2 a p q) : (code α (n+1) t).2 a p q := by
    obtain ⟨u,v,w,rfl,rfl⟩ := g
    obtain ⟨b,c,f,g,j⟩ := h a u v w
    exact ⟨b,c,f,Eq.symm g,Eq.symm j⟩
  exact Prod.ext e (funext fun a => funext fun p => funext fun q =>
    propext ⟨one l a p q,one r a p q⟩)

theorem code_ok (g : Compatible α) (n : Nat) : Compatible (code α n) := by
  induction n with
  | zero => exact g
  | succ n ih =>
    have step {a b c d} (l : EqAt α (n+1) a b) (r : EqAt α (n+1) c d) :
        Matches (EqAt α n) (a++c) (b++d) := by
      intro m u v e
      rcases locate e with ⟨w,q,rfl⟩|⟨w,q,rfl⟩
      · obtain ⟨z,t,rfl,s,f⟩ := l.cut m u w q
        exact ⟨z,t++d,by simp [join],s,ih f r.prev⟩
      · obtain ⟨z,t,rfl,s,f⟩ := r.cut m w v q
        exact ⟨b++z,t,by simp [join],ih l.prev s,f⟩
    intro x y u v l r
    change EqAt α (n+1) x y at l
    change EqAt α (n+1) u v at r
    exact eqAt_succ (ih l.prev r.prev) (step l r) (step l.flip r.flip)

theorem determines (refines : ∀ ⦃u v⦄, α u = α v → η u = η v)
    (i : Nat) (e : EqAt α n x y) : rel η i n x y := by
  induction i generalizing x y n with
  | zero => exact refines e.color
  | succ i ih =>
    induction n generalizing x y with
    | zero => exact ⟨ih e,ih e.flip⟩
    | succ n it =>
      exact ⟨⟨ih e,ih e.flip⟩,match_mono (fun _ _ h => it h) e.cut⟩

#print axioms determines
end Direct.Words
