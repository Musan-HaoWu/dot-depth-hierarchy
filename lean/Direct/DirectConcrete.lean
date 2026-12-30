import DirectRefinement
open LanguageBase.Generation LanguageBase.Generation.Ordinary
open LanguageBase.Generation.Effective
namespace DirectTests.Finite
open Precision Primrec
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z]

open Set Quotients Direct Direct.Limits
noncomputable section
attribute [local instance] asSem
variable (x : Input) (k : ℕ)
theorem finer {j m} (l : j ≤ m) : Refines (quotient x m) (quotient x j) := by
  induction l with
  | refl => exact fun _ _ h => h
  | @step k _ ih =>
    intro u v e
    exact ih u v ((beta_iff _ _ _ _).mpr
      ((kernel_succ _ _).mp ((beta_iff x _ _ _).mp e)).2.1)
abbrev Carrier (x : Input) := (quotient x 0).M
abbrev β (x : Input) (k : ℕ) := (quotient x k).β
def π (k m : ℕ) (a : (quotient x m).M) := β x k (reprWord (quotient x m) a)

theorem πβ {k m : ℕ} (l : k ≤ m) (w) : π x k m (β x m w) = β x k w :=
  finer x l _ _ (repr_eq _ _)
theorem πmul {k m : ℕ} (l : k ≤ m) (u v) :
    π x k m (u*v) = π x k m u * π x k m v := by
  obtain ⟨a,rfl⟩ := (quotient x m).onto u
  obtain ⟨b,rfl⟩ := (quotient x m).onto v
  change π x k m (β x m a * β x m b) = π x k m (β x m a) * π x k m (β x m b)
  rw [← map_mul,πβ x l,πβ x l,πβ x l,map_mul]

def order : Direct.Order (quotient x k).M (Carrier x) where
  img := π x 0 k
  mul := πmul x (Nat.zero_le k)
  le := Rel (quotient x k)
  refl i u := by
    unfold Rel; split
    · exact Theory.refl _ _
    · rfl
  trans i a b c := by
    unfold Rel; split
    · exact fun p q => p.trans q
    · exact fun p q => p.trans q
  compat i a b c d := by
    by_cases h : i ≤ x.2.1
    · obtain ⟨u,rfl⟩ := (quotient x k).onto a
      obtain ⟨v,rfl⟩ := (quotient x k).onto b
      obtain ⟨w,rfl⟩ := (quotient x k).onto c
      obtain ⟨z,rfl⟩ := (quotient x k).onto d
      rw [← map_mul,← map_mul,rel _ h,rel _ h,rel _ h]
      exact fun p q => contexts p q
    · simp only [Rel,if_neg h]
      rintro rfl rfl; rfl
  lower i j a b l p := by
    unfold Rel at p ⊢
    split at p
    next hj =>
      rw [if_pos (l.le.trans hj)]
      exact lower l p
    next =>
      subst b; split
      · exact Theory.refl _ _
      · rfl
  depth := x.2.1
  insert := insertRel (quotient x k)

def seq : QuotientData (Carrier x) (Word x.1) where
  U := (quotient x k).M
  sem := asSem _
  ord := order x k
  points := enum _
  complete := enumAll
  unique := Finset.nodup_toList _
  eval := β x k
  rep := reprWord (quotient x k)
  onto := repr_eq (quotient x k)

def δ (s : Carrier x) : ℕ := by
  classical
  exact if s = 1 then (0 : ℕ) else 1

theorem empty (u : Word x.1) : β x 0 u = 1 ↔ u = 1 := by
  refine ⟨fun e => ?_,fun h => h ▸ map_one _⟩
  have t := (rel (quotient x 0) (Nat.zero_le x.2.1) u 1).mp (by
    change Rel _ _ (β x 0 u) (β x 0 1)
    rw [e,map_one]
    rw [Rel,if_pos (Nat.zero_le _)]
    exact Theory.refl _ _)
  exact (initial_theory.mp t).mpr rfl

theorem zero (a b : (quotient x k).M) : Rel (quotient x k) 0 a b ↔
    δ x (π x 0 k a) = δ x (π x 0 k b) := by
  obtain ⟨u,rfl⟩ := (quotient x k).onto a
  obtain ⟨v,rfl⟩ := (quotient x k).onto b
  rw [rel _ (Nat.zero_le _)]
  change Theory (initial _) u v ↔ δ x (π x 0 k (β x k u)) = δ x (π x 0 k (β x k v))
  rw [initial_theory,πβ x (Nat.zero_le _),πβ x (Nat.zero_le _)]
  by_cases h : u = 1 <;> by_cases g : v = 1 <;> simp [δ,empty,h,g]

theorem preserves {k m} (l : k ≤ m) (i) (a b) (p : Rel (quotient x m) i a b) :
    Rel (quotient x k) i (π x k m a) (π x k m b) := by
  by_cases h : i ≤ x.2.1
  · obtain ⟨u,rfl⟩ := (quotient x m).onto a
    obtain ⟨v,rfl⟩ := (quotient x m).onto b
    change Rel _ _ (π x k m (β x m u)) (π x k m (β x m v))
    rw [πβ x l,πβ x l,rel _ h]
    rw [rel _ h] at p
    cases i with
    | zero => exact p
    | succ j => exact fun L g => p L (increasing j (Nat.sub_le_sub_right l 1) g)
  · simp only [Rel,if_neg h] at p ⊢; rw [p]
variable (a : Fin x.1) (h : 1 ≤ x.2.1)

include a h in
theorem large (k) (_hk : 1 ≤ k) : k+1 < 2^(seq x k).points.length := by
  let f := fun i : Fin (k+1) => β x k (FreeMonoid.of a ^ i.val)
  have injective : Function.Injective f := by
    intro i j eq
    have sub := sameH (quotient x k) (i := 0) h (n := k-1) le_rfl eq
    have e : FreeMonoid.of a ^ j.val = FreeMonoid.of a ^ i.val :=
      sub _ (increasing 0 (show i.val-1 ≤ k-1 by omega) (DirectTests.singletonPower x a i.val)) rfl
    have len (n : ℕ) : (FreeMonoid.of a ^ n).length = n := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ,FreeMonoid.length_mul,FreeMonoid.length_of,ih]
    have he := congrArg FreeMonoid.length e
    rw [len,len] at he
    exact Fin.ext he.symm
  have l := Nat.card_le_card_of_injective f injective
  rw [Nat.card_fin] at l
  change k+1 < 2^(enum (quotient x k).M).length
  rw [enumLength]
  exact Nat.lt_of_le_of_lt l (Nat.lt_two_pow_self)

def system : System (Carrier x) (Word x.1) where
  seq := seq x
  values := enum _
  all := enumAll
  first := 1
  image := β x 0
  images _ := πβ x (Nat.zero_le _)
  δ := δ x
  zero k _ := zero x k
  proj := π x
  comm _ _ _ := πβ x
  mul _ _ _ := πmul x
  le _ _ _ := preserves x
  size k hk := Nat.lt_trans (Nat.lt_succ_self k) (large x a h k hk)

def cutLaws : System.Cuts (system x a h) x.2.1 (Fin x.1) where
  depth _ _ := le_rfl
  cat k := map_mul (β x k)
  words k := {
    val := fun w => β x k (FreeMonoid.ofList w)
    cat := fun s t => map_mul (β x k) (FreeMonoid.ofList s) (FreeMonoid.ofList t)
    onto := fun u => by
      obtain ⟨w,rfl⟩ := (quotient x k).onto u
      exact ⟨w.toList,rfl⟩ }
  word_proj k m _ l w := πβ x l (FreeMonoid.ofList w)
  fiber := by
    intro k _ u v w e
    obtain ⟨b,c,z,p,q⟩ := recover_cut _ _ (refinement x k) u v (FreeMonoid.ofList w) e
    refine ⟨b.toList,c.toList,(congrArg FreeMonoid.toList z).trans (FreeMonoid.toList_mul _ _),?_,?_⟩
    · change π x k (k+1) (β x (k+1) b) = π x k (k+1) u
      rw [πβ x (Nat.le_succ _)]
      exact p
    · change π x k (k+1) (β x (k+1) c) = π x k (k+1) v
      rw [πβ x (Nat.le_succ _)]
      exact q
  cut := by
    intro i hi d hd u v w r
    obtain ⟨ip,ih⟩ := low_mem.mp hi
    cases i with
    | zero => omega
    | succ i =>
      have p := (rel (quotient x d) ih (u*v) w).mp r
      change Theory (H _ i (d-1)) (u*v) w at p
      rw [show d-1 = d-1-1+1 by omega] at p
      obtain ⟨b,c,t,g,l⟩ := cut i _ u v w p
      exact ⟨b,c,t,(rel (quotient x (d-1)) ih u b).mpr g,(rel (quotient x (d-1)) ih v c).mpr l⟩

def letters : Letters (system x a h) x.2.1 where
  e := ⟨1,one_mul,mul_one⟩
  ε := ⟨1,one_mul,mul_one⟩
  short w := w = 1 ∨ ∃ c, w = FreeMonoid.of c
  first := Or.inl rfl
  letters := by
    intro w
    induction w using word_induction with
    | nil => exact .leaf (.inl rfl)
    | snoc w c ih => exact .mul ih (.leaf (.inr ⟨c,rfl⟩))
  image := map_one (β x 0)
  alone := by
    intro k _ i hi w short y r
    obtain ⟨z,rfl⟩ := (quotient x k).onto y
    obtain ⟨ip,ih⟩ := low_mem.mp hi
    have p := (rel (quotient x k) ih w z).mp r
    have e : z = w := by
      cases i with
      | zero => omega
      | succ i =>
        rcases short with e|⟨c,e⟩
        · exact (show z = 1 from p _ (gap (eps i (k-1))) e).trans e.symm
        · exact (show z = FreeMonoid.of c from p _ (marker c i (k-1)) e).trans e.symm
    exact congrArg (β x k) e.symm



/-- Use each positive test exactly once. The repetition count in the chain
criterion is the length of this list plus one. -/
theorem positiveTests : (system x a h).PositiveTests x.2.1 := by
  classical
  intro k _
  have fin (i : ℕ) : (pos (Fin x.1) i (k-1)).Finite := by
    cases i with
    | zero => exact Precision.finite (A := Fin x.1) 0 (k-1)
    | succ i => exact stage_fin (prev := B (Fin x.1) i) (Precision.finite i) (k-1)
  let T := (fin x.2.1).toFinset
  refine ⟨T.toList,fun u v => ?_⟩
  change Rel (quotient x k) x.2.1 u v ↔
    ∀ L ∈ T.toList, reprWord (quotient x k) u ∈ L → reprWord (quotient x k) v ∈ L
  simp [DirectTests.Rel,Theory,T]

theorem nested : (system x a h).Nested x.2.1 := by
  intro k _ i j _ lt jh u v e
  change Rel (quotient x k) j u v at e
  change Rel (quotient x k) i v u ∧ Rel (quotient x k) i u v
  unfold DirectTests.Rel at e ⊢
  rw [if_pos jh] at e
  simp only [if_pos (lt.le.trans jh)]
  refine ⟨DirectTests.lower lt e,?_⟩
  have l := lt.le
  clear lt jh
  induction l with
  | refl => exact e
  | step _ ih => exact ih (descend e)

def presentation : Presentation x where
  M := Carrier x
  sem := asSem _
  S := system x a h
  nested := nested x a h
  depth := (cutLaws x a h).depth
  observes := (quotient x 0).states
  reads k _ u v := by
    change agrees x k u v ↔ Rel (quotient x k) x.2.1 (β x k u) (β x k v) ∧
      Rel (quotient x k) x.2.1 (β x k v) (β x k u)
    rw [agrees,sameB,rel _ le_rfl,rel _ le_rfl]

end
noncomputable section
attribute [local instance] asSem
def plan : Plans := fun x z =>
  let a : Fin x.1 := ⟨0,by unfold Small at z; omega⟩
  let h : 1 ≤ x.2.1 := by unfold Small at z; omega
  let R := presentation x a h
  let b := Direct.Limits.counts R.S.all x.2.1
  ⟨R,b.choose,b.choose_spec.1,b.choose_spec.2,
    by rw [b.choose_spec.1]; exact cutLaws x a h,
    by rw [b.choose_spec.1]; exact letters x a h⟩

theorem successful (x : Input) : ∃ r l, Trial plan x l r := trialTotal plan x
#print axioms successful
end
end DirectTests.Finite
