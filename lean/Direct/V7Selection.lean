import DirectMatch

/-! # Two compactness principles for finite projections

A word here can be any representative. Its tag at precision p names its
image in the p-th finite set. No operation on words is needed.
-/
namespace Direct
set_option autoImplicit false
variable {X L : Type} (E : Resolution X)

/-- Each relation compares requirements at two points, possibly at
different precisions. Only transitivity and preservation under projection
are needed. The chosen paths need not pass through the points they serve. -/
theorem Resolution.select (D : Nat → X → Nat → X → Prop)
    (comp : ∀ {p q r x y z}, D p x q y → D q y r z → D p x r z)
    (proj : ∀ {p d x y}, 1 ≤ p → p ≤ d → E.tag p x = E.tag p y → D d x p y)
    (event : ∀ z, E.Path z → ∃ q, 1 ≤ q ∧ ∀ d, q ≤ d → D q (z q) d (z d)) :
    ∃ b, 1 ≤ b ∧ ∀ x, ∃ z, E.Path z ∧ ∀ p y, b ≤ p → E.tag b y = E.tag b x →
      ∀ d, 1 ≤ d → D p y d (z d) := by
  let ok (b : Nat) (x : X) := ∃ z, E.Path z ∧ ∀ p y, b ≤ p → E.tag b y = E.tag b x →
    ∀ d, 1 ≤ d → D p y d (z d)
  by_cases bad : ∀ n : Nat, ∃ x, ¬ok (n+1) x
  · let x := fun n => Classical.choose (bad n)
    obtain ⟨z,path,freq⟩ := E.cluster x
    obtain ⟨q,hq,keep⟩ := event z path
    obtain ⟨i,hi,eq⟩ := freq q q
    refine False.elim (Classical.choose_spec (bad i) ⟨z,path,?_⟩)
    intro p y hp e d hd
    apply comp (proj hq (by omega : q ≤ p) ((E.lower _ _ hq (by omega) _ _ e).trans eq))
    by_cases h : q ≤ d
    · exact keep d h
    · exact proj hd (by omega) (path d q hd (by omega))
  obtain ⟨n,h⟩ := Classical.not_forall.mp bad
  exact ⟨n+1,Nat.succ_pos _,fun x => Classical.byContradiction (fun g => h ⟨x,g⟩)⟩

/-- All late maximal profiles agree up to mutual comparison. A single
path represents each such profile at every late precision. -/
theorem Resolution.maxima (D : Nat → X → Nat → X → Prop)
    (comp : ∀ {p q r x y z}, D p x q y → D q y r z → D p x r z)
    (proj : ∀ {p d x y}, 1 ≤ p → p ≤ d → E.tag p x = E.tag p y → D d x p y)
    (event : ∀ z, E.Path z → ∃ q, 1 ≤ q ∧ ∀ d, q ≤ d → D q (z q) d (z d)) :
    ∃ b, 1 ≤ b ∧ ∀ p x, b ≤ p → (∀ y, D p x p y → D p y p x) →
      ∃ z, E.Path z ∧ ∀ d, b ≤ d → D p x d (z d) ∧ D d (z d) p x ∧
        ∀ y, D d (z d) d y → D d y d (z d) := by
  obtain ⟨b,hb,atTag⟩ := E.select D comp proj event
  refine ⟨b,hb,?_⟩
  intro p x hp top
  obtain ⟨z,path,all⟩ := atTag x
  refine ⟨z,path,?_⟩
  intro d hd
  have f := all p x hp rfl d (Nat.le_trans hb hd)
  have back (y) (g : D p x d y) : D d y p x := by
    obtain ⟨w,_,step⟩ := atTag y
    have u := step d y hd rfl p (Nat.le_trans hb hp)
    exact comp u (top _ (comp g u))
  exact ⟨f,back _ f,fun y g => comp (back y (comp f g)) f⟩

namespace View
variable (V : View X L)

/-- Supply sets can be infinite. No bound on their time of stabilization
is shared between paths. -/
def Stops (P : Nat → X → L → Prop) :=
  ∀ z, E.Path z → ∃ q, 1 ≤ q ∧ ∀ d, q ≤ d → ∀ l, P q (z q) l → P d (z d) l

theorem matchLetters
    (drop : ∀ p d x l, 1 ≤ p → p ≤ d → V.sup d x l → V.sup p x l)
    (keep : ∀ p x y l, 1 ≤ p → E.tag p x = E.tag p y → V.sup p x l → V.sup p y l)
    (stops : Stops E V.sup) : AF V.matchL := by
  intro x
  by_cases hit : ∃ n m, n < m ∧ (x m).k ≤ (x n).d
  · obtain ⟨n,m,u,v⟩ := hit
    exact ⟨n,m,u,.inl v⟩
  have grow (n) : n < (x n).k := by
    induction n with
    | zero => exact (x 0).pos
    | succ n ih =>
      have s : (x n).d < (x (n+1)).k :=
        Nat.lt_of_not_ge (fun e => hit ⟨n,n+1,Nat.lt_succ_self _,e⟩)
      have := (x n).kd
      omega
  obtain ⟨z,path,freq⟩ := E.cluster (fun i => (x i).x)
  obtain ⟨p,hp,all⟩ := stops z path
  obtain ⟨n,l,e⟩ := freq p p
  have pk := Nat.le_of_lt (Nat.lt_of_le_of_lt l (grow n))
  have a := drop _ _ _ _ hp pk (x n).offered
  have b := all (x n).d (Nat.le_trans pk (x n).kd) _ (keep _ _ _ _ hp e a)
  obtain ⟨m,lt,g⟩ := freq (x n).d (n+1)
  exact ⟨n,m,lt,.inr (keep _ _ _ _ (Nat.le_trans (x n).pos (x n).kd) g.symm b)⟩

/-- Pointwise stabilization is preserved by forming trees. The proof
also permits empty lists at outer nodes. -/
theorem treeStability
    (near : ∀ p x y, 1 ≤ p → E.tag p x = E.tag p y → V.le p x y)
    (drop : ∀ p d x l, 1 ≤ p → p ≤ d → V.sup d x l → V.sup p x l)
    (keep : ∀ p x y l, 1 ≤ p → E.tag p x = E.tag p y → V.sup p x l → V.sup p y l)
    (stops : Stops E V.sup) : Stops E V.Real := by
  have af := V.matchLetters E drop keep stops
  intro z path
  apply Classical.byContradiction
  intro h
  obtain ⟨p,d,f,g⟩ := disjointFailures
    (fun p d => ∀ t, V.Real p (z p) t → V.Real d (z d) t) (by
      intro p hp
      exact Classical.byContradiction (fun bad => h ⟨p,hp,fun d pd =>
        Classical.byContradiction (fun e => bad ⟨d,pd,e⟩)⟩))
  have missing (i : Nat) : ∃ t, V.Real (p i) (z (p i)) t ∧ ¬V.Real (d i) (z (d i)) t := by
    obtain ⟨t,t'⟩ := Classical.not_forall.mp (f i).2.2
    exact ⟨t,Classical.not_imp.mp t'⟩
  let t (i) := Classical.choose (missing i)
  have ex (i) := V.mark (p i) (d i) (f i).1 (f i).2.1 (z (p i)) (t i)
    (Classical.choose_spec (missing i)).1
  let u (i) := Classical.choose (ex i)
  have hv (i) : V.erase (u i) = t i ∧ V.Valid (p i) (d i) (z (p i)) (u i) :=
    Classical.choose_spec (ex i)
  obtain ⟨a,b,lt,m⟩ := Rose.kruskal (families af) u
  have hd := Nat.le_trans (f a).1 (f a).2.1
  apply (Classical.choose_spec (missing a)).2
  change V.Real (d a) (z (d a)) (t a)
  rw [← (hv a).1]
  exact V.reanchor (near _ _ _ hd (path _ _ hd (Nat.le_of_lt (g a b lt))).symm)
    (V.pull hd (g a b lt) m (hv a).2 (hv b).2)

#print axioms treeStability
#print axioms Resolution.select
#print axioms Resolution.maxima
end View
end Direct
