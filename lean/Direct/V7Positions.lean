import V7Signature

/-! # It suffices to cut at letters

Matching positions already implies the previous comparison and hence all
boundary cuts. An exact set of triples determines the old signature,
even for the empty word. -/
namespace Direct.Words
set_option autoImplicit false
variable {A M D : Type} {α : List A → M} {η : List A → D}
variable {R : Relation A} {x y : List A} {i n : Nat}

def Positions (R : Relation A) (x y : List A) :=
  ∀ (a : A) u v, x = join (some a) u v →
    ∃ s t, y = join (some a) s t ∧ R u s ∧ R v t

theorem Matches.positions (h : Matches R x y) : Positions R x y :=
  fun a => h (some a)

theorem Positions.boundaries (h : Positions R x y) (r : Laws R) (xy : R x y) :
    Matches R x y := by
  intro o u v e
  cases o with
  | some a => exact h a u v e
  | none =>
    change x = u ++ v at e
    cases v with
    | nil =>
      rw [List.append_nil] at e
      exact ⟨y,[],(List.append_nil _).symm,e ▸ xy,r.refl []⟩
    | cons a v =>
      obtain ⟨s,t,f,l,g⟩ := h a u v e
      exact ⟨s,a::t,f,l,r.mul (r.refl [a]) g⟩

/-- No previous comparison appears on the right. -/
theorem at_positions (ok : Compatible η) :
    rel η (i+1) (n+1) x y ↔ Both (rel η i (n+1)) x y ∧
      Positions (rel η (i+1) n) x y := by
  have t := series ok (i+1)
  have prev := (series ok i).prev
  induction n with
  | zero =>
    refine ⟨fun h => ⟨h.1,h.2.positions⟩,fun h => ⟨h.1,h.2.boundaries (t.law 0) ?_⟩⟩
    exact ⟨prev _ _ _ h.1.1,prev _ _ _ h.1.2⟩
  | succ n ih =>
    refine ⟨fun h => ⟨h.1,h.2.positions⟩,fun h => ⟨h.1,h.2.boundaries (t.law _) (ih.mpr ?_)⟩⟩
    refine ⟨⟨prev _ _ _ h.1.1,prev _ _ _ h.1.2⟩,?_⟩
    intro a u v e
    obtain ⟨s,t',f,l,r⟩ := h.2 a u v e
    exact ⟨s,t',f,t.prev _ _ _ l,t.prev _ _ _ r⟩

/-- A nonempty word has a cut from which the previous signature
can be read by multiplication. Only the empty word has no cuts. -/
theorem exact_positions (ok : Compatible α) :
    EqAt α (n+1) x y ↔ Both (Positions (EqAt α n)) x y := by
  have r : Laws (EqAt α n) :=
    ⟨fun _ => rfl,fun a b => Eq.trans a b,fun a b => code_ok ok n a b⟩
  refine ⟨fun e => ⟨e.cut.positions,e.flip.cut.positions⟩,fun h => ?_⟩
  have e : EqAt α n x y := by
    cases x with
    | nil =>
      cases y with
      | nil => rfl
      | cons a v =>
        obtain ⟨s,t,f,_,_⟩ := h.2 a [] v rfl
        simp [join] at f
    | cons a v =>
      obtain ⟨s,t,f,l,b⟩ := h.1 a [] v rfl
      rw [f]
      exact r.mul l (r.mul (r.refl [a]) b)
  exact eqAt_succ e (h.1.boundaries r e) (h.2.boundaries r e.flip)

#print axioms at_positions
#print axioms exact_positions
end Direct.Words
