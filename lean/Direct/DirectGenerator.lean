import DirectLeaves
namespace Direct.Limits
open TCS178 TCS178.OrdSem Observation
set_option autoImplicit false

theorem repeated {X : Type} [Sem X] (a : X) (n) :
    System.Cuts.prod (List.replicate n a) a = pp a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ]
    change a * System.Cuts.prod (List.replicate n a) a = _
    rw [ih]
    simpa only [Nat.zero_add,pp] using (ppAdd a 0 n).symm

namespace Task
variable {M W A : Type} [Sem M] [Sem W] {B : Limits} {S : System M W}
    {b : B.Exact M} (L : Task S b A)
omit [Sem W] in
theorem stabilize {q m : Nat} {w : W} (pos : 1 ≤ q) (le : q ≤ m)
    (ix : Idem ((S.seq m).eval w)) : Idem ((S.seq q).eval w) := by
  unfold Idem
  rw [← S.comm q m pos le,← S.mul q m pos le,ix]

def steps := fac (2^B.diagrams L.j L.r)-1
def price (q : Nat) := System.Cuts.bound S B L.j L.r q L.steps
theorem price_ge (q) : q ≤ L.price q := System.Cuts.large _ _ _ _

theorem splitPower {q m : Nat} {w : W} (pos : 1 ≤ q) (le : L.price q ≤ m)
    (ix : Idem ((S.seq m).eval w)) :
    L.need (L.price q) w ≤ pp (L.need q w) L.steps := by
  let d := L.price q
  have idm := stabilize (Nat.le_trans pos (L.price_ge q)) le ix
  have same (n) : (S.seq d).eval (pp w n) = (S.seq d).eval w := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pp,L.cuts.cat,ih]; exact idm
  have z := L.cuts.splitMany b _ L.hj L.r q pos L.steps d (Nat.le_refl _)
    (List.replicate L.steps w) (by simp) w
  change (S.levels b).Q L.j L.r d _ ≤ System.Cuts.prod _ _ at z
  rw [repeated,List.map_replicate,repeated] at z
  have eq : (S.levels b).Q L.j L.r d (pp w L.steps) = (S.levels b).Q L.j L.r d w := by
    rw [Levels.pointQ,Levels.pointQ]
    have e : ((S.levels b).seq d).eval (pp w L.steps) = ((S.levels b).seq d).eval w :=
      same L.steps
    rw [e]
  rw [eq] at z
  exact z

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
      exact Bag.liftMono _ _ (old _ ij)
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
  have z := L.splitPower (Nat.le_trans L.pos pos) le ix
  obtain ⟨y,jy,iy,keep,cov⟩ := raiseIdem (q' := L.need (L.price q) w) b L.letters.e (L.periodic _) L.hj jg ik ids old obs
    (fun _ h => h.1) z
  rw [Success,L.commute ij]
  refine ⟨_,Stage.fullStep jy ik iy i,?_,?_⟩
  · intro t e
    by_cases u : t = i
    · subst t
      have l : TCS178.L (data (L.actual m).laws) n f i ≤
          TCS178.L (data (L.actual L.k).laws) (L.raiseN n) y i := by
        simp only [TCS178.L,raiseN,put,if_neg ij]
        exact Bag.liftMono _ _ (keep i ij)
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
