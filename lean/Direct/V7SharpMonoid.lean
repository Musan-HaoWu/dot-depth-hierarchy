import V7Sharp

/-! # Sharpness for multiplication

Use the same chain twice. All nontrivial products of two letters
are results, and products of three nonunits vanish. At the output
precision all results belong to a single preorder class. -/
namespace Direct.Lifting.Sharp

inductive Point (a p : Nat) where
  | one | zero
  | arg (x : Fin (a+1))
  | res (z : Label p)

namespace Point
set_option autoImplicit false
variable {a p q : Nat}

theorem finite (a p) : ∃ l : List (Point a p), ∀ x, x ∈ l := by
  refine ⟨one :: zero :: ((List.finRange (a+1)).map arg ++
    (List.finRange 2).map (fun i => res (.inl i)) ++
    (List.finRange (p-1)).map (fun i => res (.inr i))),?_⟩
  intro x
  cases x with
  | res z => cases z <;> simp
  | _ => simp

def mul : Point a p → Point a p → Point a p
  | .one, x => x
  | x, .one => x
  | .arg x, .arg y => res (showAt p (room x y))
  | _, _ => zero

theorem unit (x : Point a p) : mul one x = x ∧ mul x one = x := by
  cases x <;> exact ⟨rfl,rfl⟩

theorem assoc (x y z : Point a p) : mul (mul x y) z = mul x (mul y z) := by
  cases x <;> cases y <;> cases z <;> rfl

theorem comm (x y : Point a p) : mul x y = mul y x := by
  cases x <;> cases y <;> try rfl
  simp only [mul,room,Nat.add_comm]

theorem cube (x : Point a p) (e : x ≠ one) : mul (mul x x) x = zero := by
  cases x <;> first | rfl | contradiction

def le : Point a p → Point a p → Prop
  | .one,.one | .zero,.zero => True
  | .arg x,.arg y => x ≤ y
  | .res u,.res v => (labels.ord p).le u v
  | _,_ => False

theorem refl (x : Point a p) : le x x := by
  cases x <;> first | trivial | exact Nat.le_refl _

theorem trans {x y z : Point a p} (l : le x y) (r : le y z) : le x z := by
  cases x <;> cases y <;> cases z <;> simp only [le] at l r ⊢
  all_goals first | contradiction | trivial | exact Nat.le_trans l r | exact (labels.ord _).trans l r

theorem right (x : Point a p) {y z : Point a p} (e : le y z) : le (mul x y) (mul x z) := by
  cases y <;> cases z <;> simp only [le] at e
  all_goals first | contradiction | exact refl _ | skip
  all_goals cases x <;> simp only [mul,le]
  all_goals first | trivial | exact e | exact monotone (Nat.le_refl _) e

theorem compatible {x y u v : Point a p} (l : le x u) (r : le y v) :
    le (mul x y) (mul u v) :=
  trans (right x r) (by rw [comm x,comm u]; exact right v l)

def proj (q : Nat) : Point a p → Point a q
  | .one => one
  | .zero => zero
  | .arg x => arg x
  | .res z => res (forget q z)

theorem project (x y : Point a p) (h : q ≤ p) :
    proj q (mul x y) = mul (proj q x) (proj q y) := by
  cases x <;> cases y <;> try rfl
  exact congrArg res (natural _ h)

def levels (a : Nat) : Levels (Point a) where
  ord _ := ⟨le,refl,trans⟩
  proj := fun q {_} x => proj q x
  same x h := by
    cases x <;> try rfl
    exact congrArg res (labels.same _ h)
  comp x h l r := by
    cases x <;> try rfl
    exact congrArg res (labels.comp _ h l r)
  mono {q p} {x y} h g m := by
    change le (proj q x) (proj q y)
    change le x y at m
    cases x <;> cases y <;> first | exact m | contradiction | exact labels.mono h g m

theorem surj (h : q ≤ p) (x : Point a q) :
    ∃ y : Point a p, (levels a).proj q y = x := by
  cases x with
  | one => exact ⟨one,rfl⟩
  | zero => exact ⟨zero,rfl⟩
  | arg x => exact ⟨arg x,rfl⟩
  | res z =>
    obtain ⟨w,e⟩ := onto h z
    exact ⟨res w,congrArg res e⟩

theorem cut (x y z : Point a p) (hp : 1 < p) (g : le (mul x y) z) :
    ∃ u v, mul u v = proj (p-1) z ∧ le (proj (p-1) x) u ∧ le (proj (p-1) y) v := by
  have step {u v : Point a p} (e : le u v) : le (proj (p-1) u) (proj (p-1) v) :=
    (levels a).mono (by omega) (by omega) e
  by_cases left : x = one
  · subst x
    exact ⟨one,_,(unit _).1,refl _,step g⟩
  by_cases right : y = one
  · subst y
    rw [(unit _).2] at g
    exact ⟨_,one,(unit _).2,step g,refl _⟩
  have plain (e : mul x y = zero) : mul x y = z := by
    rw [e] at g ⊢
    cases z <;> first | contradiction | rfl
  have easy (e : mul x y = zero) :
      ∃ u v, mul u v = proj (p-1) z ∧ le (proj (p-1) x) u ∧ le (proj (p-1) y) v :=
    ⟨_,_,by rw [← project _ _ (by omega),plain e],refl _,refl _⟩
  cases x <;> cases y <;> first | contradiction | exact easy rfl | skip
  case arg.arg i j =>
    cases z <;> try contradiction
    case res w =>
      obtain ⟨u,v,e,l,r⟩ := choose i j w hp g
      exact ⟨arg u,arg v,congrArg res e,l,r⟩

def operation (a : Nat) : Binary (levels a) (levels a) (levels a) where
  mul := mul
  project x y _ qp := project x y qp
  cut := cut

def rank : Point a 1 → Nat
  | .arg i => i.val
  | _ => 0

theorem increase {x y : Point a 1} (l : le x y) (r : ¬ le y x) : rank x < rank y := by
  have flat (z : Label 1) : dist z = 0 := by
    cases z with
    | inl => rfl
    | inr i => exact Fin.elim0 i
  cases x <;> cases y <;> simp only [le,rank] at l r ⊢
  all_goals first | contradiction | omega | skip
  case res.res u v =>
    change ¬dist u ≤ dist v at r
    rw [flat,flat] at r
    omega

theorem height (a : Nat) :
    ((levels a).ord 1).Height (a+1) ∧ ¬((levels a).ord 1).Height a := by
  constructor
  · intro n u c
    have e : n ≤ rank u := by
      induction c with
      | start => omega
      | rise _ l r ih => exact Nat.lt_of_le_of_lt ih (increase l r)
    apply Nat.lt_of_le_of_lt e
    cases u <;> simp only [rank] <;> omega
  intro small
  have up (n : Nat) (h : n ≤ a) : ((levels a).ord 1).Chain n (arg ⟨n,by omega⟩) := by
    induction n with
    | zero => exact .start _
    | succ n ih =>
      exact .rise (ih (by omega)) (Nat.le_succ n) (Nat.not_succ_le_self n)
  exact (Nat.lt_irrefl a) (small _ _ (up a (Nat.le_refl a)))

theorem unique {x y : Point a 1} (r : le (arg 0) x) (l : le x y) (m : le y x) : x = y := by
  cases x <;> cases y <;> simp only [le] at r l m
  all_goals first | contradiction | exact congrArg arg (Fin.ext (Nat.le_antisymm l m))

/-- The order on the reachable factors is a partial order. The two
distinct result symbols must be assigned equal factors, which is impossible. -/
theorem sharp (a : Nat) :
    let m := a+a+1
    let J := operation a
    let S := levels a
    let val := fun z : Label m => res (a := a) z
    (S.ord m).Above val (J.mul (arg 0) (arg 0)) (two m) ∧
    ¬((S.ord 1).prod (S.ord 1)).Assign val
      (fun p z => J.mul p.1 p.2 = S.proj 1 z) (arg 0,arg 0) (two m) := by
  let m := a+a+1
  constructor
  · rw [two,Order.Above]
    refine ⟨res (.inl 0),?_,?_,by simp⟩
    · change m-1 ≤ dist (showAt m (room (0 : Fin (a+1)) (0 : Fin (a+1))))
      have e : room (0 : Fin (a+1)) (0 : Fin (a+1)) = a+a := by simp [room]
      rw [e,reveal]; unfold m; omega
    · intro t h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl <;> exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  intro wrong
  rw [two,Order.Assign] at wrong
  obtain ⟨c,up,pairs,_⟩ := wrong
  have same (p : Point a 1 × Point a 1)
      (s : (((levels a).ord 1).prod ((levels a).ord 1)).Eqv c p) : c = p :=
    Prod.ext (unique up.1 s.1.1 s.2.1) (unique up.2 s.1.2 s.2.2)
  obtain ⟨u,l,x⟩ := pairs _ List.mem_cons_self
  obtain ⟨v,r,y⟩ := pairs _ (List.mem_cons_of_mem _ List.mem_cons_self)
  rw [← same u x] at l
  rw [← same v y] at r
  have no : (0 : Fin 2) = 1 :=
    Sum.inl.inj (res.inj (show (res (.inl 0) : Point a 1) = res (.inl 1) from l.symm.trans r))
  exact (by decide : (0 : Fin 2) ≠ 1) no

#print axioms finite
#print axioms assoc
#print axioms comm
#print axioms compatible
#print axioms operation
#print axioms surj
#print axioms height
#print axioms sharp
end Point
end Direct.Lifting.Sharp
