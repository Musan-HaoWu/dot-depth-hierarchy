import V7System

/-! # The common transfer precision over every finite kernel -/
namespace Direct.Words.Input
open TCS178 Direct.Limits
set_option autoImplicit false
noncomputable section
variable {A M : Type} (X : Input A M)

theorem cut {i d} (hi : 1 ≤ i) (hd : 1 < d) {m : Option A} {x y w}
    (l : X.le d i (X.ev d (join m x y)) (X.ev d w)) :
    ∃ u v, join m u v = w ∧
      X.le (d-1) i (X.ev (d-1) x) (X.ev (d-1) u) ∧
      X.le (d-1) i (X.ev (d-1) y) (X.ev (d-1) v) := by
  obtain ⟨i,rfl⟩ : ∃ t, i = t+1 := ⟨i-1,by omega⟩
  obtain ⟨d,rfl⟩ : ∃ t, d = t+1 := ⟨d-1,by omega⟩
  obtain ⟨s,t,rfl,p,q⟩ := cuts ((X.le_ev (d+1) (i+1) _ _).mp l) m x y rfl
  exact ⟨s,t,rfl,(X.le_ev d _ _ _).mpr p,(X.le_ev d _ _ _).mpr q⟩

theorem fiber (k) (o : Option A) (u v : X.Point (k+1)) (w)
    (e : X.ev (k+1) w = u*X.ev (k+1) o.toList*v) :
    ∃ x y, w = join o x y ∧ X.proj k (k+1) (X.ev (k+1) x) = X.proj k (k+1) u ∧
      X.proj k (k+1) (X.ev (k+1) y) = X.proj k (k+1) v := by
  have eq : EqAt X.α (k+2+1) (join o (X.rep u) (X.rep v)) w := by
    apply X.test.mp
    rw [join,← List.append_assoc,X.cat,X.cat,X.onto,X.onto]
    exact e.symm
  obtain ⟨s,t,g,l,r⟩ := eq.cut o (X.rep u) (X.rep v) rfl
  have km := Nat.le_succ k
  exact ⟨s,t,g,(X.proj_ev km s).trans (X.test.mpr l.flip),
    (X.proj_ev km t).trans (X.test.mpr r.flip)⟩

variable [Finite A] [Finite M] (a : A) (h : Nat)

def split : System.Cuts (X.system a h) h A where
  depth _ _ := Nat.le_refl _
  cat := X.cat
  words k := ⟨X.ev k,X.cat k,fun u => ⟨X.rep u,X.onto u⟩⟩
  e := X.unit 0
  ε := wordsUnit
  image := rfl
  mark := Option.toList
  empty := rfl
  letters := by
    intro w
    induction w with
    | nil => exact .leaf ⟨none,rfl⟩
    | cons b w ih => exact Generated.mul (x := [b]) (y := w) (.leaf ⟨some b,rfl⟩) ih
  symbol _ _ := rfl
  fiber k _ := X.fiber k
  cut := by
    intro m i hi d hd x y w l
    have eq (s r : List A) : s * m.toList * r = join m s r := List.append_assoc _ _ _
    change X.le d i (X.ev d (x * m.toList * y)) (X.ev d w) at l
    rw [eq] at l
    obtain ⟨u,v,e,p,q⟩ := X.cut (i := i) (d := d) (low_mem.mp hi).1 hd
      (m := m) (x := x) (y := y) (w := w) l
    exact ⟨u,v,(eq u v).trans e,p,q⟩

include a in
/-- Uniform in the set of accepting colours. Only the alphabet, the
input morphism and the height enter the choice of p. -/
theorem transfer (pos : 1 ≤ h) :
    ∃ p, 1 ≤ p ∧
      (∀ q, p ≤ q → ∀ k, 1 ≤ k → ∀ x, ∃ y, (X.system a h).Common h q k x y) ∧
      ∀ i ∈ low h, (X.system a h).Transfers i p ∧
        (∀ q, p ≤ q → (X.system a h).InFamily i q = (X.system a h).InFamily i p) ∧
        ∀ F, (∃ q, 1 ≤ q ∧ (X.system a h).Decided i q F) ↔ (X.system a h).Pure i p F :=
  (X.system a h).markedTransfer pos (X.split a h) (X.nested a h)

#print axioms transfer
end
end Direct.Words.Input
