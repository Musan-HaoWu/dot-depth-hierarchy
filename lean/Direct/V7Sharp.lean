import V7Binary

/-! # The loss in the two-factor lifting theorem is sharp

The factors are fixed chains with identity projections. Write s for
the distance of a pair from the top. At precision p the result reveals
s if s < p-1 and reveals just its parity otherwise. In the preorder
the two parity symbols are equivalent, but distinct as points.
-/
namespace Direct.Lifting.Sharp
set_option autoImplicit false

def line (a : Nat) : Levels (fun _ => Fin (a+1)) where
  ord _ := ⟨(· ≤ ·),fun _ => Nat.le_refl _,fun u v => Nat.le_trans u v⟩
  proj := fun _ {_} x => x
  same _ _ := rfl
  comp _ _ _ _ := rfl
  mono _ _ h := h

theorem height (a : Nat) :
    ((line a).ord 1).Height (a+1) ∧ ¬((line a).ord 1).Height a := by
  constructor
  · intro n u c
    have le : n ≤ u.val := by
      induction c with
      | start => omega
      | @rise n x y _ _ ne ih =>
        change ¬y.val ≤ x.val at ne
        omega
    exact Nat.lt_of_le_of_lt le u.isLt
  intro small
  have up (n : Nat) (h : n ≤ a) : ((line a).ord 1).Chain n ⟨n,by omega⟩ := by
    induction n with
    | zero => exact .start _
    | succ n ih =>
      exact .rise (ih (by omega)) (Nat.le_succ n) (Nat.not_succ_le_self n)
  exact (Nat.lt_irrefl a) (small _ _ (up a (Nat.le_refl a)))

abbrev Label (p : Nat) := Fin 2 ⊕ Fin (p-1)

def shade (s : Nat) : Fin 2 := ⟨s%2,by omega⟩

def showAt (p s : Nat) : Label p :=
  if h : s < p-1 then .inr ⟨s,h⟩ else .inl (shade s)

def dist {p : Nat} : Label p → Nat
  | .inl _ => p-1
  | .inr i => i.val

theorem reveal (s p : Nat) : dist (showAt p s) = min s (p-1) := by
  unfold showAt
  split
  · rw [dist]; dsimp; omega
  · rw [dist]; omega

def forget (q : Nat) {p : Nat} : Label p → Label q
  | .inl i => .inl i
  | .inr s => showAt q s.val

theorem natural {p q : Nat} (s : Nat) (h : q ≤ p) :
    forget q (showAt p s) = showAt q s := by
  by_cases a : s < p-1
  · rw [showAt,dif_pos a]; rfl
  rw [showAt,dif_neg a,showAt,dif_neg (by omega)]
  rfl

theorem lower {p q : Nat} (z : Label p) (h : q ≤ p) :
    dist (forget q z) = min (dist z) (q-1) := by
  cases z with
  | inl i => rw [forget,dist,dist]; omega
  | inr i => rw [forget,reveal,dist]

def labels : Levels Label where
  ord _ := ⟨fun x y => dist y ≤ dist x,fun _ => Nat.le_refl _,fun u v => Nat.le_trans v u⟩
  proj := forget
  same x _ := by
    cases x with
    | inl => rfl
    | inr s => rw [forget,showAt,dif_pos s.isLt]
  comp x _ h _ := by
    cases x with
    | inl => rfl
    | inr s => exact natural s.val h
  mono {q p} {x y} _ qp h := by
    change dist y ≤ dist x at h
    change dist (forget q y) ≤ dist (forget q x)
    rw [lower _ qp,lower _ qp]
    omega

theorem onto {p q : Nat} (h : q ≤ p) (x : Label q) :
    ∃ y : Label p, labels.proj q y = x := by
  cases x with
  | inl i => exact ⟨.inl i,rfl⟩
  | inr i =>
    refine ⟨.inr ⟨i.val,by omega⟩,?_⟩
    change showAt q i.val = _
    rw [showAt,dif_pos i.isLt]

def room {a b : Nat} (x : Fin (a+1)) (y : Fin (b+1)) := (a-x.val)+(b-y.val)

theorem advance {a b : Nat} (x : Fin (a+1)) (y : Fin (b+1)) (h : 0 < room x y) :
    ∃ u v, x ≤ u ∧ y ≤ v ∧ room u v + 1 = room x y := by
  unfold room at *
  by_cases e : x.val < a
  · exact ⟨⟨x.val+1,by omega⟩,y,Nat.le_succ _,Nat.le_refl _,by dsimp; omega⟩
  exact ⟨x,⟨y.val+1,by omega⟩,Nat.le_refl _,Nat.le_succ _,by dsimp; omega⟩

theorem reach {a b : Nat} (x : Fin (a+1)) (y : Fin (b+1)) (n : Nat) (h : n ≤ room x y) :
    ∃ u v, x ≤ u ∧ y ≤ v ∧ room u v = n := by
  unfold room at *
  let u : Fin (a+1) := ⟨a-(n-(b-y.val)),by omega⟩
  let v : Fin (b+1) := ⟨b-min n (b-y.val),by omega⟩
  exact ⟨u,v,show x.val ≤ u.val by dsimp [u]; omega,show y.val ≤ v.val by dsimp [v]; omega,
    by dsimp [u,v]; omega⟩

theorem choose {p a b : Nat} (x : Fin (a+1)) (y : Fin (b+1)) (z : Label p)
    (hp : 1 < p) (step : dist z ≤ dist (showAt p (room x y))) :
    ∃ (u : Fin (a+1)) (v : Fin (b+1)),
      showAt (p-1) (room u v) = forget (p-1) z ∧ x ≤ u ∧ y ≤ v := by
  rw [reveal] at step
  cases z with
  | inr s =>
    rw [dist] at step
    obtain ⟨u,v,l,r,e⟩ := reach x y s.val (by omega)
    exact ⟨u,v,by rw [e]; rfl,l,r⟩
  | inl i =>
    rw [dist] at step
    have long : p-1 ≤ room x y := by omega
    by_cases q : shade (room x y) = i
    · exact ⟨x,y,by rw [showAt,dif_neg (by omega),q]; rfl,Nat.le_refl _,Nat.le_refl _⟩
    obtain ⟨u,v,l,r,s⟩ := advance x y (by omega)
    have e : shade (room u v) = i := by
      apply Fin.ext
      have ne : room x y % 2 ≠ i.val := fun f => q (Fin.ext f)
      change room u v % 2 = i.val
      omega
    exact ⟨u,v,by rw [showAt,dif_neg (by omega),e]; rfl,l,r⟩

def exampleMap (a b : Nat) : Binary (line a) (line b) labels where
  mul {p} x y := showAt p (room x y)
  project _ _ _ h := natural _ h
  cut {p} := choose (a := a) (b := b) (p := p)

theorem monotone {p a b : Nat} {x u : Fin (a+1)} {y v : Fin (b+1)}
    (l : x ≤ u) (r : y ≤ v) :
    (labels.ord p).le ((exampleMap a b).mul x y) ((exampleMap a b).mul u v) := by
  change dist (showAt p (room u v)) ≤ dist (showAt p (room x y))
  rw [reveal,reveal]
  unfold room
  omega

def two (p : Nat) : Rose (List (Label p)) :=
  .node [.inl 0,.inl 1] []

/-- At height sum minus two units of loss a single pair of equivalent
slots need not lift. The height of the left chain is a+1, the height
of the right chain is b+1, and the output precision is 1. -/
theorem sharp (a b : Nat) :
    let m := a+b+1
    let J := exampleMap a b
    (labels.ord m).Above id (J.mul 0 0) (two m) ∧
    ¬(((line a).ord 1).prod ((line b).ord 1)).Assign id
      (fun p z => J.mul p.1 p.2 = labels.proj 1 z) (0,0) (two m) := by
  let m := a+b+1
  let J := exampleMap a b
  constructor
  · rw [two, Order.Above]
    refine ⟨.inl 0,?_,?_,by simp⟩
    · change m-1 ≤ dist (showAt m (room (0 : Fin (a+1)) (0 : Fin (b+1))))
      have e : room (0 : Fin (a+1)) (0 : Fin (b+1)) = a+b := by simp [room]
      rw [e,reveal]; unfold m; omega
    · intro t h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl <;> exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  intro wrong
  rw [two,Order.Assign] at wrong
  obtain ⟨c,_,pairs,_⟩ := wrong
  have unique (p : Fin (a+1) × Fin (b+1))
      (s : (((line a).ord 1).prod ((line b).ord 1)).Eqv c p) : c = p :=
    Prod.ext (Fin.ext (Nat.le_antisymm s.1.1 s.2.1)) (Fin.ext (Nat.le_antisymm s.1.2 s.2.2))
  obtain ⟨u,l,x⟩ := pairs _ List.mem_cons_self
  obtain ⟨v,r,y⟩ := pairs _ (List.mem_cons_of_mem _ List.mem_cons_self)
  rw [← unique u x] at l
  rw [← unique v y] at r
  have no : (0 : Fin 2) = 1 :=
    Sum.inl.inj (show (Sum.inl 0 : Label 1) = .inl 1 from l.symm.trans r)
  exact (by decide : (0 : Fin 2) ≠ 1) no

#print axioms height
#print axioms onto
#print axioms exampleMap
#print axioms monotone
#print axioms sharp
end Direct.Lifting.Sharp
