import DirectTower
namespace Direct
set_option autoImplicit false
variable {X L : Type}

def above (h i : Nat) := (List.range (h+1)).filter (fun j => decide (i < j))
theorem mem_above {h i j} : j ∈ above h i ↔ i < j ∧ j ≤ h := by
  simp [above]; omega
theorem above_nodup (h i) : (above h i).Nodup := List.nodup_range.filter _

open Classical in
noncomputable def part (H : Grades) (I : Nat → Prop) :=
  H.filter (fun j => decide (I j))
theorem mem_part {H I i} : i ∈ part H I ↔ i ∈ H ∧ I i := by simp [part]

structure Requests (A : Tower X L) where
  image : L → Nat
  n : L → Params
  req : L → Nat → List (Diagram L)
  legal : Nat → L → Prop
  cod : L → Nat → Nat
  eq : ∀ i l l' j, legal i l → legal i l' → j ∈ above A.h i → (cod l j = cod l' j ↔
    n l j = n l' j ∧ req l j = req l' j)
  bound : ∀ i j b, j ∈ above A.h i → ∃ c, ∀ l, legal i l → n l j < b → cod l j < c
  fit : ∀ i l, legal i l → ∀ j ∈ above A.h i, ∀ t ∈ req l j, (A.F j).fits (n l j) t
  supply : ∀ i k x l, 1 ≤ i → i ≤ A.h → 1 ≤ k →
    ((A.V i).sup k x l ↔ legal i l ∧ A.α x = image l ∧
      (∀ j ∈ above A.h i, ∀ t ∈ req l j, (A.V j).Real k x t) ∧
      ∃ f, A.joint k (above A.h i) (n l) x f ∧
        ∀ j ∈ above A.h i, n l j ≤ k → ∀ t ∈ req l j, f j t)

namespace Requests
variable {A : Tower X L} (R : Requests A)

/-- The two calls use the same visible-prefix schedule. -/
theorem price {rate : Tower.Rate} (one : A.OneAt rate) {i : Nat} (a : (A.V i).Letter)
    (p : Nat) (fixed : Nat → Prop) (hp : 1 ≤ p)
    (grow : ∀ j ∈ above A.h i, ¬ fixed j → A.θ p ≤ R.n a.l j) :
    let I := part (above A.h i) fixed
    let J := part (above A.h i) (fun j => ¬ fixed j)
    let q := Tower.addBound rate (R.n a.l) p a.d I J
    a.d ≤ q ∧ ∀ m x f u, q ≤ m → A.joint m I (R.n a.l) x f → A.Covers J p u m x →
      ∃ g, A.joint a.d (J ++ I) (R.n a.l) x g ∧ Retain I f g ∧ A.New J (R.n a.l) p u g := by
  intro I J q
  exact A.addAt one p a.d I J _ hp (Nat.le_trans a.pos a.kd)
    (fun j h => by have e := mem_above.mp (mem_part.mp h).1; exact ⟨by omega,e.2⟩)
    ((above_nodup _ _).filter _)
    (fun _ h g => (mem_part.mp h).2 (mem_part.mp g).2)
    (fun j h => grow j (mem_part.mp h).1 (mem_part.mp h).2)

/-- Lemma 8.3. Fixed requests are copied from the later joint element.
Growing requests are covered using the earlier tree at precision p. -/
theorem recover {i : Nat} (lo : 1 ≤ i) (hi : i ≤ A.h) (a b : (A.V i).Letter)
    (p : Nat) (fixed : Nat → Prop)
    (hp : 1 ≤ p) (pk : p ≤ a.k) (img : A.α a.x = A.α b.x)
    (same : ∀ j ∈ above A.h i, fixed j →
      (R.n a.l j = R.n b.l j ∧ R.req a.l j = R.req b.l j) ∧ R.n a.l j ≤ p)
    (grow : ∀ j ∈ above A.h i, ¬ fixed j → A.θ p ≤ R.n a.l j)
    {rate : Tower.Rate} (one : A.OneAt rate) :
    let q := Tower.addBound rate (R.n a.l) p a.d (part (above A.h i) fixed)
      (part (above A.h i) (fun j => ¬ fixed j))
    q < b.k → A.Covers (part (above A.h i) (fun j => ¬ fixed j)) p a.x q b.x →
      (A.V i).sup a.d b.x a.l := by
  intro q lt cov
  obtain ⟨dq,ext⟩ := R.price one a p fixed hp grow
  let H := above A.h i
  let I := part H fixed
  let J := part H (fun j => ¬ fixed j)
  have hd := Nat.le_trans a.pos a.kd
  obtain ⟨la,ea,ta,_⟩ := (R.supply _ _ _ _ lo hi a.pos).mp a.offered
  obtain ⟨_,_,_,f,jf,fb⟩ := (R.supply _ _ _ _ lo hi b.pos).mp b.offered
  obtain ⟨g,jg,fg⟩ := A.project q b.k I H (R.n a.l) (R.n b.l) b.x f
    (Nat.le_trans hd dq) (Nat.le_of_lt lt) jf (by
      intro j m
      obtain ⟨h,t⟩ := mem_part.mp m
      exact ⟨h,(same j h t).1.1⟩)
  obtain ⟨v,jv,gv,req⟩ := ext q _ g a.x (Nat.le_refl _) jg cov
  obtain ⟨w,jw,vw⟩ := A.project a.d a.d H (J ++ I) (R.n a.l) _ b.x v hd (Nat.le_refl _) jv (by
    intro j m
    refine ⟨List.mem_append.mpr ?_,rfl⟩
    by_cases u : fixed j
    · exact Or.inr (mem_part.mpr ⟨m,u⟩)
    · exact Or.inl (mem_part.mpr ⟨m,u⟩))
  have covered : ∀ j ∈ H, ∀ t ∈ R.req a.l j, w j t := by
    intro j m t ht
    apply vw j m
    by_cases u : fixed j
    · have mi : j ∈ I := mem_part.mpr ⟨m,u⟩
      obtain ⟨eq,le⟩ := same j m u
      obtain ⟨en,er⟩ := eq
      have ak := a.kd
      rw [er] at ht
      exact gv j mi t (fg j mi t (fb j m (by omega) t ht))
    · obtain ⟨ij,jh⟩ := mem_above.mp m
      exact req j (mem_part.mpr ⟨m,u⟩) t (R.fit i _ la j m t ht)
        (A.down j _ _ _ _ (by omega) jh hp pk (ta j m t ht))
  exact (R.supply _ _ _ _ lo hi hd).mpr ⟨la,img.symm.trans ea,
    fun j m t h => (A.sound _ _ _ _ _ hd jw j m).2 t (covered j m t h),
    w,jw,fun j m _ => covered j m⟩

variable (one : A.One)
include R one in
theorem lettersAF {i : Nat} (lo : 1 ≤ i) (hi : i ≤ A.h)
    (ih : ∀ j ∈ above A.h i, AF ((A.V j).matchD (A.tree j))) :
    AF (A.V i).matchL := by
  intro s
  let H := above A.h i
  let n := fun j r => if j ∈ H then R.n (s r).l j else 0
  let c := fun j r => if j ∈ H then R.cod (s r).l j else 0
  let I := fun (f : Nat → Prop) => part H f
  let J := fun (f : Nat → Prop) => part H (fun j => ¬ f j)
  obtain ⟨rate,oneAt⟩ := one
  let add := fun f p r => Tower.addBound rate (R.n (s r).l) p (s r).d (I f) (J f)
  have cost (f : Nat → Prop) p r (hp : 1 ≤ p)
      (g : ∀ j ∈ H, ¬ f j → A.θ p ≤ n j r) : (s r).d ≤ add f p r :=
    (R.price oneAt (s r) p f hp (fun j m => by have h : j ∈ H := m; simpa only [n,if_pos h] using g j m)).1
  have fin (j b) : ∃ B, ∀ r, n j r < b → c j r < B := by
    by_cases hj : j ∈ H
    · obtain ⟨B,bd⟩ := R.bound _ _ b hj
      refine ⟨B,fun r lt => ?_⟩
      simp only [c, n, if_pos hj] at lt ⊢; exact bd _ ((R.supply _ _ _ _ lo hi (s r).pos).mp (s r).offered).1 lt
    · exact ⟨1,by simp [c,hj]⟩
  apply Selection.letters H n c fin (by
    intro j u v e
    by_cases m : j ∈ H
    · simp only [n,c,if_pos m] at e ⊢
      exact ((R.eq i _ _ _
        ((R.supply _ _ _ _ lo hi (s u).pos).mp (s u).offered).1
        ((R.supply _ _ _ _ lo hi (s v).pos).mp (s v).offered).1 m).mp e).1
    · simp [n,m])
    (fun i => A.α (s i).x) (fun i => (s i).k) (fun i => (s i).d) A.θ A.card
    (fun _ => A.img _) (fun i => (s i).kd) (fun i j => (A.V _).matchL (s i) (s j))
    (fun _ _ e => Or.inl e) add cost
    (fun f p u q v => A.Covers (J f) p (s u).x q (s v).x)
  · intro f p q r ok
    let a := fun j => Demand.mk (p j) (q j) (s (r j)).x (ok j).1 (ok j).2.2
    obtain ⟨u,v,lt,h⟩ := many (J f) (fun g => (A.V g).matchD (A.tree g))
      (fun g m => ih g (mem_part.mp m).1) a
    refine ⟨u,v,lt,?_⟩
    by_cases le : p v ≤ q u
    · exact .inl le
    · have okJ : A.within (J f) := by
        intro j m
        have e := mem_above.mp (mem_part.mp m).1
        exact ⟨by omega,e.2⟩
      exact .inr ((A.covers_iff okJ (ok u).1 (Nat.le_trans (ok u).1 (ok u).2.2)).mpr
        (fun g m => (h g m).resolve_left le))
  · intro f p u v hp pk img same big lt cv
    have s' j (m : j ∈ H) := by simpa only [n,c,if_pos m] using same j m
    have b' j (m : j ∈ H) := by simpa only [n,if_pos m] using big j m
    apply Or.inr
    apply R.recover lo hi _ _ p f hp pk img _ b' oneAt lt cv
    intro j m t
    exact ⟨(R.eq i _ _ _
      ((R.supply _ _ _ _ lo hi (s u).pos).mp (s u).offered).1
      ((R.supply _ _ _ _ lo hi (s v).pos).mp (s v).offered).1 m).mp (s' j m t).1,(s' j m t).2⟩

/- Proposition 8.5. Downward induction, including the empty higher alphabet. -/
include R one in
theorem records (i : Nat) (lo : 1 ≤ i) (hi : i ≤ A.h) :
    AF (A.V i).matchL ∧ AF ((A.V i).matchD (A.tree i)) := by
  have lower : ∀ j ∈ above A.h i, AF ((A.V j).matchD (A.tree j)) := by
    intro j m
    obtain ⟨ij,jh⟩ := mem_above.mp m
    exact (records j (by omega) jh).2
  have a := R.lettersAF one lo hi lower
  exact ⟨a,(A.V i).demandAF (A.tree i)
    (fun k hk x => (A.univ i k x lo hi hk).true_tree _ (Nat.le_refl _)) a⟩
termination_by A.h - i
decreasing_by omega
#print axioms records
end Requests
end Direct
