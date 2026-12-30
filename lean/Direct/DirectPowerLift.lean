import DirectCover
import DirectPower
namespace Direct.Limits
open TCS178 TCS178.OrdSem Observation
set_option autoImplicit false
variable {M X : Type} [Sem M] [Sem X] {B : Limits} {k r j : Nat} {α : X → M}

theorem facPower {T : Type} [Sem T] (pool : List T) (all : ∀ x, x ∈ pool)
    {b : Nat} (small : pool.length ≤ b) (x : T) : Idem (pp x (fac b-1)) := by
  obtain ⟨i,j,h,u,v⟩ := collide pool (pp x) (fun _ _ => all _)
  have enough : j ≤ fac b :=
    Nat.le_of_dvd (fac_pos b) (fac_div (by omega) (by omega))
  have step (a : Nat) (le : i ≤ a) : pp x (a+(j-i)) = pp x a := by
    induction a with
    | zero =>
      have e : i = 0 := by omega
      subst i; simpa using v.symm
    | succ a ih =>
      by_cases e : i = a+1
      · rw [← e,show i+(j-i) = j by omega]; exact v.symm
      rw [Nat.succ_add,pp,ih (by omega),pp]
  have repeatN (n : Nat) : pp x (fac b-1+(j-i)*n) = pp x (fac b-1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ,← Nat.add_assoc,step _ (by omega),ih]
  obtain ⟨z,e⟩ := fac_div (by omega : 0 < j-i) (by omega : j-i ≤ b)
  have a := repeatN z
  rw [← e] at a
  unfold Idem
  rw [← ppAdd,show fac b-1+(fac b-1)+1 = fac b-1+fac b by omega]
  exact a

theorem raiseIdem {S : B.Stage k α} (p : B.Exact M) (E : UnitInfo M)
    (fin : Periodic (data S.laws)) (hj : j ∈ low B.h)
    {n x f} (jf : Joint S.laws n x f) (ix : Idem x)
    {a : Nat → Bag M B.h} (ia : ∀ i, Idem (a i)) (keep : ∀ i, i ≠ j → a i ≤ f i)
    {q q' : Bag M B.h} (haveQ : q ≤ f j)
    (fit : ∀ t, q'.mem t → B.fits j r t)
    (split : q' ≤ pp q (fac (2^B.diagrams j r)-1)) :
    ∃ g, Joint S.laws n x g ∧ (∀ i, Idem (g i)) ∧ (∀ i, i ≠ j → a i ≤ g i) ∧ q' ≤ g j := by
  let d := fac (2^B.diagrams j r)-1
  obtain ⟨P,b⟩ := Slice.pool (r := r) p hj E
  have id := facPower P.pool P.complete b (B.restrict j r (f j))
  let z := fun i => pp (f i) d
  have jz : Joint S.laws n x z := by
    have h := TCS178.jointPower jf d
    rwa [ppIdem ix] at h
  obtain ⟨m,ig⟩ := fin jz
  have jg := TCS178.jointPower jz m
  rw [ppIdem ix] at jg
  refine ⟨_,jg,ig,fun i e => powerCover (ia _) (powerCover (ia _) (keep i e) d) m,?_⟩
  have s : Idem (B.restrict j r (z j)) := by unfold z; rw [Slice.power]; exact id
  have eq : B.restrict j r (pp (z j) m) = B.restrict j r (z j) := by
    rw [Slice.power,ppIdem s]
  intro t mt
  have mem : (B.restrict j r (pp (z j) m)).bag.mem t := by
    rw [eq]
    exact ⟨fit _ mt,ppMono haveQ d _ (split t mt)⟩
  exact mem.2
#print axioms raiseIdem
end Direct.Limits
