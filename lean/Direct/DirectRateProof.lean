import DirectRateCode

/-! The numerical functions of DirectRateCode compute the bounds used by
the mathematical proof. This identification is uniform in the input DFA. -/
open LanguageBase.Generation LanguageBase.Generation.Ordinary
open LanguageBase.Generation.Effective
namespace DirectTests.Finite.Rates
open Direct Direct.Limits Quotients
attribute [local instance] asSem
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
variable {x : Input} (z : ¬ Small x) {i : ℕ}

theorem points_eq (k : ℕ) : points x k = ((plan x z).R.S.seq k).points.length := by
  rw [points,reps_length (tableAt_spec x k)]
  exact (enumLength (T := (quotient x k).M)).symm

theorem radius_eq (p : ℕ) : radius x p = (plan x z).R.S.r p := by
  rw [radius,points_eq z]; rfl

theorem count_eq (m : i ∈ low (plan x z).B.h) (n : ℕ) :
    count x i n = (plan x z).B.diagrams i n := by
  let P := plan x z
  have e : P.B.Exact (Carrier x) := P.b
  have a := tableAt_spec x 0
  have t := (names_spec (symbol_inj a) (symbols a) e m n).2
  rw [P.height] at t
  exact t

theorem slots_eq (m : i ∈ low (plan x z).B.h) (n : ℕ) :
    slots x i n = (plan x z).B.cap i n := by
  let P := plan x z
  let B := P.B
  have e : B.Exact (Carrier x) := P.b
  have a := tableAt_spec x 0
  obtain ⟨lo,hi⟩ := low_mem.mp m
  change i ≤ B.h at hi
  have w := alphabet_spec (B := B) (n := n) (E := schedule B.h n (values x) B.h)
    (symbols a) lo hi (d := B.h) (fun j v y _ t =>
      computed (symbol_inj a) (symbols a) e n B.h (by omega) y (by omega) t)
  have inj := spell_unique (B := B) (n := n) (symbol_inj a) (B.h+1) lo hi (by omega)
  have len := w.card inj ((e.active i m n).1)
  change (allSlots B.h (values x) i n).dedup.length = B.alphabet i n at len
  rw [show (allSlots B.h (values x) i n).dedup = allSlots B.h (values x) i n
    from List.dedup_eq_self.mpr (List.nodup_dedup _)] at len
  have ph : B.h = x.2.1 := P.height
  rw [ph] at len
  exact congrArg ((n+1) * ·) len

theorem theta_eq (n : ℕ) : theta x n = (plan x z).B.theta n := by
  let P := plan x z
  have e : P.B.Exact (Carrier x) := P.b
  have a := tableAt_spec x 0
  have t := threshold_eq (symbol_inj a) (symbols a) e n
  rw [P.height] at t
  exact t

theorem minimum_eq (m : i ∈ low (plan x z).B.h) (r : ℕ) :
    minimum x i r = r + 2 ^ (plan x z).B.diagrams i r := by
  rw [minimum,count_eq z m]

theorem next_eq (_m : i ∈ low (plan x z).B.h) (n k : ℕ) :
    next x i n k = System.Cuts.next (plan x z).R.S (plan x z).B i n k := by
  rw [next,points_eq z]; rfl

/-- Iteration does not reintroduce a grade parameter. -/
theorem split_grade (x : Input) (i j n k l : ℕ) :
    split x i n k l = split x j n k l := rfl

/-- Compare the two-factor precision with the earlier traversal bound.
The comparison is meaningful whenever at least one slot is allowed. -/
theorem compare_next (m : i ∈ low (plan x z).B.h) (n k : ℕ)
    (pos : 1 ≤ (plan x z).B.cap i n) :
    next x i n k ≤ max k n + 1 + (2 * points x (max k n + 1) + 1) * slots x i n := by
  rw [next,slots_eq z m, Nat.add_assoc (max k n + 1)]
  exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ pos) _

theorem iter_eq (m : i ∈ low (plan x z).B.h) (n k l : ℕ) :
    iter x i n k l = System.Cuts.bound (plan x z).R.S (plan x z).B i n k l := by
  induction l with
  | zero => rfl
  | succ l ih =>
    change next x i n (iter x i n k l) = _
    rw [next_eq z m,ih,System.Cuts.bound]

theorem split_eq (m : i ∈ low (plan x z).B.h) (n k l : ℕ) :
    split x i n k l = System.Cuts.bound (plan x z).R.S (plan x z).B i n k (l-1) :=
  iter_eq z m n k (l-1)

theorem power_eq (m : i ∈ low (plan x z).B.h) (r q : ℕ) :
    power x i r q = System.Cuts.bound (plan x z).R.S (plan x z).B i r q
      (Observation.fac (2 ^ (plan x z).B.diagrams i r)-1) := by
  rw [power,split_eq z m,count_eq z m]

theorem rounds_eq (m : i ∈ low (plan x z).B.h) (r k v : ℕ) :
    rounds x i r k v = (plan x z).R.S.rounds (plan x z).B i r k v := by
  rw [rounds,points_eq z,theta_eq z,count_eq z m,System.rounds,(plan x z).height]

theorem cover_eq (m : i ∈ low (plan x z).B.h) (r k v q : ℕ) :
    cover x i r k v q = (plan x z).R.S.coverBound (plan x z).B i r k v q := by
  rw [cover,rounds_eq z m,System.coverBound]
  generalize (plan x z).R.S.rounds (plan x z).B i r k v = a
  induction a with
  | zero => rfl
  | succ a ih =>
    change next x i r (iter x i r q a) = _
    rw [next_eq z m,ih,Direct.schedule]

theorem single_eq (m : i ∈ low (plan x z).B.h) (r k v : ℕ) :
    single x i r k v = (plan x z).R.S.single (plan x z).B i r k v := by
  induction v with
  | zero =>
    change cover x i r k 0 k = _
    rw [cover_eq z m,System.single]
  | succ v ih =>
    change cover x i r k (v+1) (power x i r (single x i r k v)) = _
    rw [cover_eq z m,power_eq z m,ih,System.single]

theorem mass_eq (u : List ℕ) (j : ℕ) :
    oldMass x.2.1 u j = (plan x z).B.mass
      (System.omitGrade (plan x z).B j (readList u)) := by
  rw [oldMass,← (plan x z).height,Limits.mass]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i m
  simp [System.omitGrade,TCS178.replaceN,m]

theorem rate_eq (m : i ∈ low (plan x z).B.h) (u : List ℕ) (p k : ℕ) :
    rate x u i p k = (plan x z).R.S.rate (plan x z).B (readList u) i p k := by
  rw [rate,single_eq z m,radius_eq z,mass_eq z]; rfl

theorem add_eq (u : List ℕ) (p k : ℕ) (I J : Grades)
    (ok : ∀ i ∈ J, i ∈ low (plan x z).B.h) :
    add x u p k I J = Tower.addBound ((plan x z).R.S.rate (plan x z).B) (readList u) p k I J := by
  induction J generalizing I with
  | nil => rfl
  | cons i J ih =>
    rw [add_cons,rate_eq z (ok _ List.mem_cons_self),read_restrict,
        ih (i::I) (fun j h => ok j (List.mem_cons_of_mem i h)),Tower.addBound]
#print axioms single_eq
#print axioms add_eq
end
end DirectTests.Finite.Rates
