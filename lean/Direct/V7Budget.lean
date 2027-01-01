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

private theorem commute {i j : Nat} (ij : i ≠ j) (n : Params) a :
    put (inc n i) j a = inc (put n j a) i := by
  funext t
  by_cases ti : t = i
  · subst t; simp [inc,put,ij]
  by_cases tj : t = j
  · subst t; simp [inc,put,Ne.symm ij]
  simp [inc,put,ti,tj]

/-- Every derivation can be run at the cost of its visible result.
Products only increase rank. At an expansion we skip a stationary
step or pay for it with one strict rank increase. -/
theorem budget (grow : B.Growing) (fin : Periodic (data S.laws))
    (P : Palette (Slice B M j r)) (jb : Joint S.laws n x f) (lo : r ≤ n j)
    (a : Nat) (room : r + TwoSided.score P (B.restrict j r (f j)) ≤ a) :
    S.Obs j r n x f a := by
  induction jb generalizing a with
  | diag n x =>
    refine ⟨_,.diag _ _,fun i h => ?_,?_⟩
    · simp [put,data,h]
    change B.restrict j r (B.diag j (n j) (α x)) =
      B.restrict j r (B.diag j (put n j a j) (α x))
    rw [fixDiag grow lo,fixDiag grow (by simp [put]; omega : r ≤ put n j a j)]
  | @prod n x y f g _ _ left right =>
    simp only [Times,Slice.mul] at room
    obtain ⟨u,v⟩ := TwoSided.mul P (B.restrict j r (f j)) (B.restrict j r (g j))
    obtain ⟨l,h,p⟩ := left lo a (by omega)
    obtain ⟨b,t,q⟩ := right lo a (by omega)
    exact ⟨_,.prod h t,p.times q⟩
  | @lift n x b i h ih =>
    by_cases ij : i = j
    · subst i
      have eq : put (inc n j) j a = put n j a := by funext t; by_cases e : t = j <;> simp [put,inc,e]
      unfold Obs
      rw [eq]
      by_cases small : r ≤ n j
      · have d := seenLift (j := j) grow h small
        obtain ⟨g,jg,s⟩ := ih small a (by rw [← d.2]; exact room)
        exact ⟨g,jg,fun i e => (d.1 i e).trans (s.1 i e),d.2.trans s.2⟩
      · have e : inc n j = put n j r := by
          simp [inc,put] at lo
          rw [inc,show n j+1=r by omega]
        have v := TCS178.Joint.lift j h
        rw [e] at v
        exact obsMono grow (Nat.le_refl _) (by omega) ⟨_,v,fun _ _ => rfl,rfl⟩
    · simp only [put,if_neg (Ne.symm ij)] at room
      obtain ⟨g,jg,s⟩ := ih (by simpa only [inc,put,if_neg (Ne.symm ij)] using lo) a room
      unfold Obs
      rw [commute ij]
      have eq : L (data S.laws) (put n j a) g i = L (data S.laws) n b i := by
        simp only [L,put,if_neg ij,s.1 i ij]
      refine ⟨_,.lift i jg,?_⟩
      rw [eq]
      exact s.set ij _
  | @expand n x b i h ix ids ih =>
    by_cases ij : i = j
    · subst i
      have eq : put (inc n j) j a = put n j a := by
        funext t; by_cases e : t = j <;> simp [put,inc,e]
      unfold Obs
      rw [eq]
      by_cases small : r ≤ n j
      · simp only [put,if_true] at room
        rcases stepsRank grow P h small ix ids with same|rise
        · obtain ⟨g,jg,s⟩ := ih small a (by rwa [same])
          exact ⟨_,jg,fun i e => (if_neg e).trans (s.1 i e),by rw [put,if_pos rfl,← same,s.2]⟩
        obtain ⟨g,jg,s⟩ := ih small (a-1) (by omega)
        obtain ⟨v,jv,p,idv⟩ := preimage fin jg s ix ids
        have up := fullStep jv ix idv j
        rw [put_succ, Nat.sub_add_cancel (by omega : 1 ≤ a)] at up
        refine ⟨_,up,fun i e => by simp only [put,if_neg e,p.1 i e],?_⟩
        simp only [put,if_true]
        rw [expValue grow h small,expValue grow jv (by simp [put]; omega),p.2]
      · have e : inc n j = put n j r := by
          simp [inc,put] at lo
          rw [inc,show n j+1=r by omega]
        have v := fullStep h ix ids j
        rw [e] at v
        exact obsMono grow (Nat.le_refl _) (by omega) ⟨_,v,fun _ _ => rfl,rfl⟩
    · simp only [put,if_neg (Ne.symm ij)] at room
      obtain ⟨g,jg,s⟩ := ih (by simpa only [inc,put,if_neg (Ne.symm ij)] using lo) a room
      obtain ⟨v,jv,q,idv⟩ := preimage fin jg s ix ids
      unfold Obs
      rw [commute ij]
      have e : G (data S.laws) (put n j a) x v i = G (data S.laws) n x b i := by
        simp only [G,L,put,if_neg ij,q.1 i ij]
      refine ⟨_,fullStep jv ix idv i,?_⟩
      rw [e]
      exact q.set ij _

/-- At every budget from r plus the height of the strict two-sided
ideal chains on idempotents, all visible derivations have stabilized. -/
theorem idealHeight (grow : B.Growing) (fin : Periodic (data S.laws))
    (P : Palette (Slice B M j r)) (jb : Joint S.laws n x f) (lo : r ≤ n j)
    (a : Nat) (room : r + TwoSided.height P ≤ a) : S.Obs j r n x f a :=
  budget grow fin P jb lo a
    (Nat.le_trans (Nat.add_le_add_left (TwoSided.bound P _) r) room)

#print axioms idealHeight

/-- An idempotent expansion fits the same uniform allowance, even
when that allowance was already fully occupied in the input proof. -/
theorem rankedExpansion (p : B.Exact M) (E : UnitInfo M)
    (fin : Periodic (data S.laws)) (h : Joint S.laws n x f)
    (ix : Idem x) (ids : ∀ i, Idem (f i))
    (hi : j ∈ low B.h) (room : r+2^B.diagrams j r ≤ n j) :
    ∃ g, Joint S.laws n x g ∧ (∀ i, i ≠ j → g i = f i) ∧
      B.restrict j r (g j) =
        B.restrict j r (f j) * B.demand S.V k j r x * B.restrict j r (f j) := by
  obtain ⟨P,sz⟩ := Slice.pool (r := r) p hi E
  have hh := fullStep h ix ids j
  obtain ⟨g,jg,w⟩ := idealHeight p.grow fin P hh (by simp [put,inc]; omega) (n j)
    (Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (TwoSided.finite P) sz) r) room)
  have e : put (inc n j) j (n j) = n := by
    funext i
    by_cases ij : i = j <;> simp [put,inc,ij]
  rw [e] at jg
  refine ⟨g,jg,fun i e => (w.1 _ e).symm.trans (if_neg e),?_⟩
  rw [← w.2,put,if_pos rfl,expValue p.grow h (Nat.le_trans (Nat.le_add_right _ _) room)]

#print axioms budget
#print axioms rankedExpansion
end Direct.Limits.Stage
