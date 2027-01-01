import DirectLeaves
namespace Direct.Limits
open TCS178 TCS178.OrdSem
set_option autoImplicit false

/-- A strictly decreasing string of natural numbers starting below d+1
has at most d drops. -/
theorem plateau (f : Nat → Nat) (d : Nat) (small : f 0 ≤ d) :
    ∃ t, t ≤ d ∧ f t ≤ f (t+1) := by
  by_contra no
  have fall (t : Nat) (ht : t ≤ d+1) : f t + t ≤ d := by
    induction t with
    | zero => exact small
    | succ t ih =>
      have lt : f (t+1) < f t := Nat.lt_of_not_ge (fun h => no ⟨t,by omega,h⟩)
      have := ih (by omega)
      omega
  have := fall (d+1) (Nat.le_refl _)
  omega

namespace Task
variable {M W A : Type} [Sem M] [Sem W] {B : Limits} {S : System M W}
    {b : B.Exact M} (L : Task S b A)
omit [Sem W] in
theorem stabilize {q m : Nat} {w : W} (pos : 1 ≤ q) (le : q ≤ m)
    (ix : Idem ((S.seq m).eval w)) : Idem ((S.seq q).eval w) := by
  unfold Idem
  rw [← S.comm q m pos le,← S.mul q m pos le,ix]

def steps := B.diagrams L.j L.r + 1
def price (q : Nat) := System.Cuts.bound S B L.j L.r q L.steps
theorem price_ge (q) : q ≤ L.price q := System.Cuts.large _ _ _ _

/-- At an idempotent point the observations at successive cut
precisions decrease. An equal pair supplies a self-splitting set,
which survives every positive power. -/
theorem splitPower {q m : Nat} {w : W} (pos : 1 ≤ q) (le : L.price q ≤ m)
    (ix : Idem ((S.seq m).eval w)) (a : Nat) :
    L.need (L.price q) w ≤ pp (L.need q w) a := by
  let k := System.Cuts.bound S B L.j L.r q
  have up (t) : k t ≤ k (t+1) := System.Cuts.reaches _ _ _
  have ge (i j) (e : i ≤ j) : k i ≤ k j := by
    induction e with
    | refl => exact Nat.le_refl _
    | @step j _ ih => exact Nat.le_trans ih (up j)
  have first (i) : q ≤ k i := ge 0 i (Nat.zero_le _)
  let F (i) := L.need (k i) w
  have down (i j) (e : i ≤ j) : F j ≤ F i :=
    (S.levels b).lowerQ _ _ (Nat.le_trans pos (first _)) (ge i j e) _
  obtain ⟨pool,p,h⟩ := (b.active L.j L.hj L.r).2
  obtain ⟨t,ht,eq⟩ := plateau (fun i => tally pool (F i).mem) (B.diagrams L.j L.r)
    (by rw [← h]; exact List.length_filter_le _ _)
  have same : F t ≤ F (t+1) :=
    fun d u => (tallies pool (down t (t+1) (Nat.le_succ _))).2 eq d ((p.full d).mpr u.1) u
  have endp : k (t+1) ≤ L.price q := ge _ _ (Nat.succ_le_succ ht)
  have idm := stabilize (Nat.le_trans pos (first (t+1))) (Nat.le_trans endp le) ix
  have prod : F (t+1) ≤ F t * F t := by
    have e := L.cuts.splitTwo b L.j L.hj L.r (k t) (k (t+1))
      (Nat.le_trans pos (first _)) (Nat.le_refl _) w w
    have g : (S.levels b).Q L.j L.r (k (t+1)) (w*w) = F (t+1) := by
      unfold F need
      rw [Levels.pointQ,Levels.pointQ]
      have r : ((S.levels b).seq (k (t+1))).eval (w*w) =
          ((S.levels b).seq (k (t+1))).eval w := (L.cuts.cat _ w w).trans idm
      rw [r]
    rwa [g] at e
  exact trans (down t L.steps (Nat.le_succ_of_le ht))
    (repeatBelow (trans same prod) (down 0 t (Nat.zero_le _)) a)

theorem commute {i n} (ij : i ≠ L.j) : L.raiseN (inc n i) = inc (L.raiseN n) i := by
  funext t
  by_cases e : t = i
  · subst t; simp [raiseN,put,inc,ij]
  · simp [raiseN,put,inc,e]

theorem lifted {n q i w f} (ij : i ≠ L.j) (a : L.Success n q w f)
    {m} : L.Success (inc n i) q w (put f i (TCS178.L (data (L.actual m).laws) n f i)) := by
  obtain ⟨g,jg,old,obs⟩ := a
  rw [Success,L.commute ij]
  refine ⟨_,.lift i jg,?_,?_⟩
  · intro t e
    by_cases u : t = i
    · subst t
      simp only [TCS178.L,put,if_true,raiseN,if_neg ij]
      exact Bag.liftMono _ (old _ ij)
    · simpa only [put,if_neg u] using old t e
  · simpa only [put,if_neg (Ne.symm ij)] using obs

theorem periodic (m) : Periodic (data (L.actual m).laws) :=
  (L.actual m).periodic S.all (fun i n p => b.void i p n)

theorem expanded {n q i w f m} (ij : i ≠ L.j) (a : L.Success n q w f)
    (pos : L.k ≤ q) (le : L.price q ≤ m)
    (ix : Idem ((S.seq m).eval w)) (ids : ∀ t, Idem (f t)) :
    L.Success (inc n i) (L.price q) w
      (put f i (G (data (L.actual m).laws) n ((S.seq m).eval w) f i)) := by
  obtain ⟨g,jg,old,obs⟩ := a
  have km := Nat.le_trans pos (Nat.le_trans (L.price_ge _) le)
  have ik := stabilize L.pos km ix
  obtain ⟨a,iy⟩ := L.periodic _ jg
  let y := fun t => pp (g t) a
  have jy : Joint (L.actual L.k).laws (L.raiseN n) ((S.seq L.k).eval w) y := by
    exact Eq.mp (congrArg
      (fun x : (S.seq L.k).U => Joint (L.actual L.k).laws (L.raiseN n) x y)
      (ppIdem ik a)) (jointPower jg a)
  have keep (t) (e : t ≠ L.j) : f t ≤ y t := powerCover (ids t) (old t e) a
  have cov : L.need (L.price q) w ≤ y L.j :=
    trans (L.splitPower (Nat.le_trans L.pos pos) le ix a) (ppMono obs a)
  rw [Success,L.commute ij]
  refine ⟨_,Stage.fullStep jy ik iy i,?_,?_⟩
  · intro t e
    by_cases u : t = i
    · subst t
      have l : TCS178.L (data (L.actual m).laws) n f i ≤
          TCS178.L (data (L.actual L.k).laws) (L.raiseN n) y i := by
        simp only [TCS178.L,raiseN,put,if_neg ij]
        exact Bag.liftMono _ (keep i ij)
      have mid := (S.levels b).lowerQ i (n i+1) L.pos km w
      rw [Levels.pointQ,Levels.pointQ] at mid
      have h : L.raiseN n i = n i := if_neg ij
      simp only [put,if_true,G,h]
      exact mono (mono l mid) l
    · simpa only [put,if_neg u] using keep t e
  · simpa only [put,if_neg (Ne.symm ij)] using cov
#print axioms expanded
end Task
end Direct.Limits
