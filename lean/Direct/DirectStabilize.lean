import DirectObserve
namespace Direct.Limits.Stage
open TCS178 TCS178.OrdSem
set_option autoImplicit false
variable {M X : Type} [Sem M] [Sem X] {B : Limits} {k r j : Nat} {α : X → M}
    {S : B.Stage k α} {n : Params} {x : X} {f : Nat → Bag M B.h}

theorem fullStep (jb : Joint S.laws n x f) (ix : Idem x) (ids : ∀ i, Idem (f i)) (i : Nat) :
    Joint S.laws (inc n i) x (put f i (G (data S.laws) n x f i)) :=
  (Limits.full S.laws jb ix ids i).1

theorem seenLift (grow : B.Growing) (jb : Joint S.laws n x f) (lo : r ≤ n j) :
    B.Same j r (put f j (L (data S.laws) n f j)) f :=
  ⟨fun i e => if_neg e,by
    rw [put,if_pos rfl]
    exact fixLift grow lo (jointDown _ S.down jb j)⟩

/-- A drop is performed on a full derivation. We keep every other
coordinate exactly, taking a power of a preimage only at expansions. -/
theorem lowerObservation (grow : B.Growing) (fin : Periodic (data S.laws))
    (P : Palette (Slice B M j r)) (jb : Joint S.laws n x f)
    (low : r + rank P (B.restrict j r (f j)) < n j) :
    ∃ g, Joint S.laws (prev n j) x g ∧ B.Same j r f g := by
  induction jb with
  | diag n x =>
    refine ⟨_,.diag _ _,fun i e => ?_,?_⟩
    · simp only [prev,put,if_neg e]
    · change B.restrict j r (B.diag j (n j) (α x)) =
        B.restrict j r (B.diag j (prev n j j) (α x))
      rw [fixDiag grow (by omega : r ≤ n j),fixDiag grow (by simp [prev,put]; omega : r ≤ prev n j j)]
  | @prod n x y a b _ _ left right =>
    simp only [Times,Slice.mul] at low
    obtain ⟨u,v⟩ := rankMul P (B.restrict j r (a j)) (B.restrict j r (b j))
    obtain ⟨s,h,p⟩ := left (by omega)
    obtain ⟨t,g,q⟩ := right (by omega)
    exact ⟨_,.prod h g,p.times q⟩
  | @lift n x b i h ih =>
    by_cases ij : i = j
    · subst i
      rw [prevSelf]
      simp only [inc,put,if_true] at low
      exact ⟨b,h,seenLift grow h (by omega)⟩
    simp only [inc,put,if_neg (Ne.symm ij)] at low
    obtain ⟨u,ju,s⟩ := ih low
    rw [prevInc ij]
    refine ⟨_,.lift i ju,?_⟩
    have eq : L (data S.laws) n b i = L (data S.laws) (prev n j) u i := by
      simp only [L,prev,put,if_neg ij,s.1 i ij]
    rw [eq]; exact s.set ij _
  | @expand n x b i h ix ids ih =>
    by_cases ij : i = j
    · subst i
      rw [prevSelf]
      simp only [inc,put,if_true] at low
      have bnd := (rankBounds P (B.restrict j r (G (data S.laws) n x b j))).1
      rcases stepsRank grow P h (by omega) ix ids with same|strict
      · exact ⟨b,h,fun _ e => if_neg e,by rw [put,if_pos rfl]; exact same.symm⟩
      obtain ⟨u,ju,s⟩ := ih (by omega)
      obtain ⟨v,jv,q,idv⟩ := preimage fin ju s ix ids
      have up := fullStep jv ix idv j
      rw [incPrev (by omega : 1 ≤ n j)] at up
      refine ⟨_,up,fun i e => by simp only [put,if_neg e,q.1 i e],?_⟩
      simp only [put,if_true]
      rw [expValue grow h (by omega),expValue grow jv (by simp [prev,put]; omega),q.2]
    simp only [inc,put,if_neg (Ne.symm ij)] at low
    obtain ⟨u,ju,s⟩ := ih low
    obtain ⟨v,jv,q,idv⟩ := preimage fin ju s ix ids
    rw [prevInc ij]
    refine ⟨_,fullStep jv ix idv i,?_⟩
    have e : G (data S.laws) n x b i = G (data S.laws) (prev n j) x v i := by
      simp only [G,L,prev,put,if_neg ij,q.1 i ij]
    rw [e]; exact q.set ij _

/-- Membership of a fixed observation at parameter a. The representative f
records every old coordinate and only its restriction at j is observed. -/
def Obs (S : B.Stage k α) (j r : Nat) (n : Params) (x : X)
    (f : Nat → Bag M B.h) (a : Nat) : Prop :=
  ∃ g, Joint S.laws (put n j a) x g ∧ B.Same j r f g

private theorem put_succ (n : Params) (j a : Nat) :
    inc (put n j a) j = put n j (a+1) := by
  funext i
  by_cases ij : i = j <;> simp [inc,put,ij]

theorem obsMono (grow : B.Growing) {a b : Nat} (ra : r ≤ a) (ab : a ≤ b)
    (hit : S.Obs j r n x f a) : S.Obs j r n x f b := by
  induction ab with
  | refl => exact hit
  | @step b ab ih =>
    obtain ⟨g,h,q⟩ := ih
    have z := seenLift (j := j) (r := r) grow h (by simpa [put] using Nat.le_trans ra ab)
    have v := TCS178.Joint.lift j h
    rw [put_succ] at v
    exact ⟨_,v,fun i t => (q.1 i t).trans (z.1 i t).symm,q.2.trans z.2.symm⟩

/-- Lemma 7.3. Lowering an observation past its first occurrence is impossible. -/
theorem firstOccurrence (grow : B.Growing) (fin : Periodic (data S.laws))
    (P : Palette (Slice B M j r)) {a : Nat}
    (hit : S.Obs j r n x f a)
    (earliest : ∀ t, r ≤ t → S.Obs j r n x f t → a ≤ t) :
    a ≤ r + rank P (B.restrict j r (f j)) := by
  apply Classical.byContradiction
  intro bad
  cases a with
  | zero => omega
  | succ t =>
    obtain ⟨g,h,q⟩ := hit
    rw [← put_succ] at h
    obtain ⟨u,h',z⟩ := lowerObservation grow fin P h (by rw [← q.2]; simp [inc,put]; omega)
    rw [prevSelf] at h'
    have prevHit : S.Obs j r n x f t :=
      ⟨u,h',fun i e => (q.1 i e).trans (z.1 i e), q.2.trans z.2⟩
    have := earliest t (by omega) prevHit
    omega

private theorem leastHit (P : Nat → Prop) {a : Nat} (h : P a) :
    ∃ d, P d ∧ ∀ t, P t → d ≤ t := by
  classical
  by_cases e : ∃ t, t < a ∧ P t
  · obtain ⟨t,lt,v⟩ := e
    exact leastHit P v
  · exact ⟨a,h,fun t v => Nat.le_of_not_lt (fun lt => e ⟨t,lt,v⟩)⟩
termination_by a
decreasing_by omega

/-- Lemma 7.3. Equality of observations, pointwise in the whole triple. -/
theorem obsStable (p : B.Exact M) (E : UnitInfo M)
    (fin : Periodic (data S.laws)) (hj : j ∈ low B.h)
    {a : Nat} (lo : r + 2^B.diagrams j r ≤ a) :
    S.Obs j r n x f a ↔ S.Obs j r n x f (r + 2^B.diagrams j r) := by
  refine ⟨?_,obsMono p.grow (Nat.le_add_right _ _) lo⟩
  intro hit
  obtain ⟨P,_⟩ := Slice.pool (r := r) p hj E
  have sz := Nat.le_of_eq (Slice.cardinality p hj P)
  obtain ⟨d,⟨rd,h⟩,least⟩ := leastHit (fun t => r ≤ t ∧ S.Obs j r n x f t)
    (a := a) ⟨Nat.le_trans (Nat.le_add_right _ _) lo,hit⟩
  have bound := firstOccurrence p.grow fin P h (fun t l u => least t ⟨l,u⟩)
  have rk := (rankBounds P (B.restrict j r (f j))).2
  exact obsMono p.grow rd (Nat.le_trans bound (Nat.add_le_add_left (Nat.le_trans rk sz) r)) h

theorem observationEquality (p : B.Exact M) (E : UnitInfo M)
    (fin : Periodic (data S.laws)) (hj : j ∈ low B.h)
    {a : Nat} (lo : r + 2^B.diagrams j r ≤ a) :
    (fun x f => S.Obs j r n x f a) =
    (fun x f => S.Obs j r n x f (r + 2^B.diagrams j r)) := by
  funext x f
  exact propext (obsStable p E fin hj lo)

/-- Expand at the next parameter, then return to the fixed one by Lemma 7.3. -/
theorem stationary (p : B.Exact M) (E : UnitInfo M)
    (fin : Periodic (data S.laws)) (h : Joint S.laws n x f)
    (ix : Idem x) (ids : ∀ i, Idem (f i))
    (hi : j ∈ low B.h) (room : r+2^B.diagrams j r ≤ n j) :
    ∃ g, Joint S.laws n x g ∧ (∀ i, i ≠ j → g i = f i) ∧
      B.restrict j r (g j) =
        B.restrict j r (f j) * B.demand S.V k j r x * B.restrict j r (f j) := by
  let v := put f j (G (data S.laws) n x f j)
  have hit : S.Obs j r n x v (n j+1) :=
    ⟨v,fullStep h ix ids j,fun _ _ => rfl,rfl⟩
  have eq := (observationEquality (n := n) p E fin hi (Nat.le.step room)).trans
    (observationEquality (n := n) p E fin hi room).symm
  have back : S.Obs j r n x v (n j) := by
    change (fun x f => S.Obs j r n x f (n j)) x v
    rw [← eq]
    exact hit
  obtain ⟨g,jg,q⟩ := back
  have e : put n j (n j) = n := by
    funext i
    by_cases ij : i = j <;> simp [put,ij]
  rw [e] at jg
  unfold v at q
  refine ⟨g,jg,fun i e => (q.1 _ e).symm.trans (if_neg e),?_⟩
  rw [← q.2,put,if_pos rfl,expValue p.grow h (Nat.le_trans (Nat.le_add_right _ _) room)]
#print axioms lowerObservation
#print axioms stationary
end Direct.Limits.Stage
