import V6Universal

/-! Bounds for the explicit unfolding. The point list may contain
duplicates. We count positions, so no decidable equality on points
or colors is assumed. -/

namespace Direct.Graded
open Classical
set_option autoImplicit false
variable {M X : Type}

namespace Template
/-- Count outer slots only, with distinct copies of shared subtrees. -/
def outerSize (P : Template M) : Nat :=
  P.slots.length + (P.kids.attach.map fun q => outerSize q.val).sum
termination_by sizeOf P
decreasing_by exact kid_smaller (Subtype.property _)

theorem outer_eq (P : Template M) :
    P.outerSize = P.slots.length + (P.kids.map outerSize).sum := by
  rw [outerSize,List.attach_map_val]

/-- Number of visited nodes in a path, including any nested entries. -/
inductive Path : Template M → Nat → Prop where
  | start {P} : Path P 1
  | next {P Q n} : Q ∈ P.kids → Path Q n → Path P (n+1)
  | higher {P Q n s} : s ∈ P.slots → Q ∈ s.2 → Path Q n → Path P (n+1)
end Template

private noncomputable def count (xs : List X) (p : X → Prop) :=
  (xs.filter fun x => decide (p x)).length

private theorem count_mono {p q : X → Prop} (xs : List X) (inc : ∀ a, p a → q a) :
    count xs p ≤ count xs q ∧
      (count xs q ≤ count xs p → ∀ a ∈ xs, q a → p a) := by
  have eq : (xs.filter fun a => decide (p a)) =
      (xs.filter fun a => decide (q a)).filter (fun a => decide (p a)) := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro a _
    by_cases pa : p a
    · simp [pa, inc a pa]
    simp [pa]
  have sub : (xs.filter fun a => decide (p a)).Sublist (xs.filter fun a => decide (q a)) :=
    eq.symm ▸ List.filter_sublist
  refine ⟨sub.length_le,?_⟩
  intro le a m h
  have k := sub.eq_of_length_le le
  have t : a ∈ xs.filter (fun a => decide (q a)) := List.mem_filter.mpr ⟨m,decide_eq_true h⟩
  rw [← k] at t
  exact of_decide_eq_true (List.mem_filter.mp t).2

private theorem count_split (xs : List X) (p q : X → Prop) :
    count xs p = count xs (fun x => p x ∧ q x) + count xs (fun x => p x ∧ ¬q x) := by
  induction xs with
  | nil => simp [count]
  | cons a xs ih =>
    have step (p : X → Prop) : count (a :: xs) p = count xs p + if p a then 1 else 0 := by
      by_cases e : p a <;> simp [count,e]
    rw [step,step,step]
    by_cases h : p a <;> by_cases k : q a <;> simp only [h,k,and_true,and_false,
      not_true_eq_false,not_false_eq_true,if_true,if_false] <;> omega

namespace Frame
variable (F : Frame X M)

private theorem strictLess {i : Nat} {x y : X} (m : y ∈ F.succs i x) :
    count F.points (F.le i y) < count F.points (F.le i x) := by
  obtain ⟨xy,ny⟩ := F.next m
  have h := count_mono (p := F.le i y) (q := F.le i x) F.points
    (fun z => F.trans i x y z xy)
  exact Nat.lt_of_not_ge (fun e => ny (h.2 e _ (F.complete x) (F.refl i x)))

private theorem rankPos (i : Nat) (x : X) : 1 ≤ count F.points (F.le i x) := by
  exact List.length_pos_of_mem (a := x)
    (List.mem_filter.mpr ⟨F.complete x,decide_eq_true (F.refl i x)⟩)

private theorem rankLe (i : Nat) (x : X) : count F.points (F.le i x) ≤ F.points.length :=
  List.length_filter_le _ _

private theorem order_succs (i : Nat) (x : X) :
    (F.succs i x).Pairwise (fun a b => ¬ F.le i b a) := by
  have ord := (Classical.choose_spec ((F.layer i).classOrder 0 F.points)).2.2
  apply List.Pairwise.filter
  apply ord.imp
  intro a b e ba
  by_cases ab : F.le i a b
  · exact e.2 ⟨ab,ba⟩
  exact e.1 ⟨ba,ab⟩

theorem outer_eq (h i : Nat) (x : X) :
    (F.univ h i x).outerSize = (F.peers i x).length +
      ((F.succs i x).map fun y => (F.univ h i y).outerSize).sum := by
  rw [Template.outer_eq,univ]
  simp only [Template.slots,Template.kids,List.length_map,List.map_map,Function.comp_def]
  rw [List.attach_map_val (f := fun y => (F.univ h i y).outerSize)]


/-- For an ordered sublist of strict successor representatives, every
later upper cone omits its first representative. The number of available
point positions therefore drops at each step of this scan. -/
private theorem successor_sum (i : Nat) (f : X → Nat)
    (ys : List X) (ord : ys.Pairwise (fun a b => ¬ F.le i b a))
    (lim : ∀ a ∈ ys, f a < 2 ^ count F.points (F.le i a))
    (available : X → Prop)
    (inc : ∀ a ∈ ys, ∀ b, F.le i a b → available b) :
    (ys.map f).sum + 2 ≤ 2 ^ (count F.points available + 1) := by
  induction ys generalizing available with
  | nil =>
    simp only [List.map_nil,List.sum_nil,Nat.zero_add,Nat.pow_succ]
    have := Nat.two_pow_pos (count F.points available)
    omega
  | cons a ys ih =>
    obtain ⟨avoid,tail⟩ := List.pairwise_cons.mp ord
    have big := Nat.pow_le_pow_right (n := 2) (by omega)
      (count_mono F.points (inc a List.mem_cons_self)).1
    have head := Nat.lt_of_lt_of_le (lim a List.mem_cons_self) big
    let rest := fun b => available b ∧ b ≠ a
    have shrink : count F.points rest < count F.points available := by
      have drop := count_mono (p := rest) (q := available) F.points (fun _ m => m.1)
      apply Nat.lt_of_not_ge
      intro e
      exact (drop.2 e a (F.complete a) (inc a List.mem_cons_self a (F.refl i a))).2 rfl
    have small := Nat.pow_le_pow_right (n := 2) (by omega) shrink
    have bound := ih tail (fun b m => lim b (List.mem_cons_of_mem _ m)) rest (by
      intro b mb c bc
      exact ⟨inc b (List.mem_cons_of_mem _ mb) c bc,fun eq => avoid b mb (eq ▸ bc)⟩)
    rw [List.map_cons,List.sum_cons,Nat.pow_succ]
    omega

private theorem slot_arithmetic {a b k : Nat} (ha : 1 ≤ a)
    (hk : k + 2 ≤ 2 ^ (b+1)) : a + k < 2 ^ (a+b) := by
  cases a with
  | zero => omega
  | succ a =>
    induction a with
    | zero => rwa [Nat.add_comm 1 b, Nat.add_comm 1 k] <;> omega
    | succ a ih =>
      have old := ih (by omega)
      rw [show (a+1+1)+b = ((a+1)+b)+1 by omega,Nat.pow_succ]
      omega

private theorem outerCone (h i : Nat) (x : X) :
    (F.univ h i x).outerSize < 2 ^ count F.points (F.le i x) := by
  let strict := fun y => F.le i x y ∧ ¬ F.le i y x
  have split : count F.points (F.le i x) = (F.peers i x).length + count F.points strict :=
    count_split F.points (F.le i x) (fun y => F.le i y x)
  rw [F.outer_eq,split]
  apply slot_arithmetic (List.length_pos_of_mem (F.peer.mpr ⟨F.refl _ _,F.refl _ _⟩))
  apply F.successor_sum i _ _ (F.order_succs i x)
  · intro y m
    exact outerCone h i y
  intro y m z yz
  obtain ⟨xy,ny⟩ := F.next m
  exact ⟨F.trans i x y z xy yz,fun zx => ny (F.trans i y z x yz zx)⟩
termination_by count F.points (F.le i x)
decreasing_by exact F.strictLess m

/-- Lemma 3.8, outer slots. -/
theorem outerBound (h i : Nat) (x : X) :
    (F.univ h i x).outerSize ≤ 2 ^ F.points.length - 1 := by
  have v := Nat.lt_of_lt_of_le (F.outerCone h i x)
    (Nat.pow_le_pow_right (n := 2) (by decide) (F.rankLe i x))
  omega

private theorem pathCone (h i : Nat) (x : X) (n : Nat)
    (path : (F.univ h i x).Path n) :
    n ≤ (h-i) * F.points.length + count F.points (F.le i x) := by
  cases path with
  | start => have := F.rankPos i x; omega
  | @next _ Q n m p =>
    obtain ⟨y,mem,rfl⟩ := (F.kids h i x _).mp m
    have r := pathCone h i y n p
    have := F.strictLess mem
    omega
  | @higher _ Q n s ms mq p =>
    obtain ⟨y,_,rfl⟩ := (F.slots h i x _).mp ms
    obtain ⟨j,_,eq⟩ := List.mem_map.mp mq
    subst Q
    have r := pathCone h j.val y n p
    have lt := mem_above.mp j.property
    have ar := Nat.mul_le_mul_right F.points.length
      (show h-j.val+1 ≤ h-i by omega)
    rw [Nat.succ_mul] at ar
    have a := F.rankLe j.val y
    have b := F.rankPos i x
    omega
termination_by n
decreasing_by all_goals omega

/-- Lemma 3.8, including paths entering higher-grade slots. -/
theorem pathBound {h i : Nat} {x : X} {n : Nat}
    (path : (F.univ h i x).Path n) :
    n ≤ (h-i+1) * F.points.length := by
  rw [Nat.succ_mul]
  exact Nat.le_trans (F.pathCone h i x n path) (Nat.add_le_add_left (F.rankLe i x) _)

#print axioms outerBound
#print axioms pathBound
end Frame
end Direct.Graded
