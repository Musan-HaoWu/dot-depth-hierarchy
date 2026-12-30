import DirectChain
namespace Direct.Cost
set_option autoImplicit false
open Shape
variable {M : Type}

def largest {A : Type} (l : List A) (f : A → Nat) := (l.map f).foldr max 0
theorem largest_le {A : Type} {l : List A} {f : A → Nat} {n : Nat} :
    largest l f ≤ n ↔ ∀ a ∈ l, f a ≤ n := by
  induction l with
  | nil => simp [largest]
  | cons a l ih => simp only [largest,List.map_cons,List.foldr_cons,Nat.max_le,List.forall_mem_cons] at *; rw [ih]

def scan (c : Nat) (a m : Params) : Nat → Nat → Nat
  | 0, _ => 0
  | d+1, i => TCS178.cost c (scan c a m d (i+1)) (a i) (m i)

def W (h c : Nat) (a m : Params) (i : Nat) := scan c a m (h+1-i) i
theorem step {h c : Nat} {a m : Params} {i} (hi : i ≤ h) :
    W h c a m i = TCS178.cost c (W h c a m (i+1)) (a i) (m i) := by
  unfold W
  rw [show h+1-i = (h+1-(i+1))+1 by omega,scan]

variable (h c : Nat)
def weight : Concrete M → Nat → Nat
  | .node v cs => W h c v.n (fun i =>
      (cs.map (fun u => if u.root.grade = i then weight u i else 0)).foldr max 0)

def peak (cs : List (Concrete M)) (i : Nat) :=
  largest cs (fun u => if u.root.grade = i then weight h c u i else 0)
def total (n : Params) (cs : List (Concrete M)) := W h c n (peak h c cs)
theorem node (v : Node M) (cs) : weight h c (.node v cs) = total h c v.n cs := by
  rw [weight]; rfl

theorem peak_le {cs : List (Concrete M)} {i n} :
    peak h c cs i ≤ n ↔ ∀ t ∈ cs, t.root.grade = i → weight h c t i ≤ n := by
  rw [peak,largest_le]
  constructor
  · intro f t m e; simpa [e] using f t m
  · intro f t m; split <;> first | exact Nat.zero_le _ | exact f t m (by assumption)

theorem atMost {cs : List (Concrete M)} {t i} (m : t ∈ cs) (e : t.root.grade = i) :
    weight h c t i ≤ peak h c cs i := (peak_le h c).mp (Nat.le_refl _) t m e

theorem mono {n n' m m' : Params} {i}
    (a : ∀ j, i ≤ j → j ≤ h → n' j ≤ n j)
    (b : ∀ j, i ≤ j → j ≤ h → m' j ≤ m j) :
    W h c n' m' i ≤ W h c n m i := by
  by_cases ih : i ≤ h
  · rw [step ih,step (a := n) ih]
    have z := mono (i := i+1) (n := n) (m := m) (n' := n') (m' := m')
      (fun _ r => a _ (by omega)) (fun _ r => b _ (by omega))
    unfold TCS178.cost
    exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide) z)) (a i (by omega) ih)) (b i (by omega) ih)
  · simp [W,show h+1-i = 0 by omega,scan]
termination_by h+1-i
decreasing_by omega

theorem trimmed (m : Nat) (t : Concrete M) (i) :
    weight h c (trim (min · m) t) i ≤ weight h c t i := by
  cases t with
  | node v cs =>
    rw [trim,node,node]
    apply mono h c (fun _ _ _ => Nat.min_le_left _ _)
    intro j _ _
    apply (peak_le h c).mpr
    intro u mu eq
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp mu
    rw [trim_grade] at eq
    exact Nat.le_trans (trimmed m s j) (atMost h c hs eq)
termination_by sizeOf t
decreasing_by
  have lt := List.sizeOf_lt_of_mem hs
  simp_wf; subst_vars; try simp only [Rose.node.sizeOf_spec]
  omega

theorem drop {n n' m m' : Params} {j} (lo : 1 ≤ j) (hi : j ≤ h)
    (a : W h c n' m' j < W h c n m j)
    (b : ∀ i, 1 ≤ i → i < j → n' i ≤ c)
    (d : ∀ i, 1 ≤ i → i < j → m' i ≤ m i) : W h c n' m' 1 < W h c n m 1 := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases e : j = 0
    · subst j; exact a
    apply ih (by omega) (by omega) _ (fun i u v => b i u (by omega))
      (fun i u v => d i u (by omega))
    rw [step (by omega : j ≤ h),step (a := n) (by omega : j ≤ h)]
    exact TCS178.propagate a (b j (by omega) (by omega)) (d j (by omega) (by omega))
#print axioms drop
end Direct.Cost
