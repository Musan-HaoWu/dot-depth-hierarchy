import DirectSlice
import V7Ideal
namespace Direct.Limits
open TCS178 TCS178.OrdSem
set_option autoImplicit false
variable {M X : Type} [Sem M] [Sem X] {B : Limits} {k r j : Nat} {α : X → M}
variable {S : B.Stage k α} {n : Params} {x : X} {f : Nat → Bag M B.h}

def Same (B : Limits) (j r : Nat) (f g : Nat → Bag M B.h) :=
  (∀ i, i ≠ j → f i = g i) ∧ B.restrict j r (f j) = B.restrict j r (g j)

omit [Sem M] in
theorem Same.set {g : Nat → Bag M B.h} (s : B.Same j r f g)
    {i} (ij : i ≠ j) (a : Bag M B.h) : B.Same j r (put f i a) (put g i a) := by
  constructor
  · intro t tj
    unfold put
    split
    · rfl
    · exact s.1 _ tj
  · simpa only [put,if_neg (Ne.symm ij)] using s.2

theorem Same.times {a b g : Nat → Bag M B.h} (s : B.Same j r f g)
    (p : B.Same j r a b) : B.Same j r (Times f a) (Times g b) := by
  refine ⟨fun i ij => by simp only [Times,s.1 i ij,p.1 i ij],?_⟩
  simp only [Times,Slice.mul,s.2,p.2]

theorem restrictedIdem {t : Bag M B.h} (e : Idem t) : Idem (B.restrict j r t) := by
  unfold Idem at *
  rw [← Slice.mul,e]

namespace Stage
theorem preimage {m : Params} {g : Nat → Bag M B.h}
    (fin : Periodic (data S.laws)) (h : Joint S.laws m x g)
    (same : B.Same j r f g) (ix : Idem x) (id : ∀ i, Idem (f i)) :
    ∃ a, Joint S.laws m x a ∧ B.Same j r f a ∧ ∀ i, Idem (a i) := by
  obtain ⟨t,u⟩ := fin h
  have v := TCS178.jointPower h t
  rw [ppIdem ix] at v
  refine ⟨_,v,⟨?_,?_⟩,u⟩
  · intro i e
    change f i = pp (g i) t
    rw [← same.1 i e,ppIdem (id _)]
  · rw [Slice.power,← same.2,ppIdem (restrictedIdem (id _))]

theorem expValue (grow : B.Growing) (h : Joint S.laws n x f) (lo : r ≤ n j) :
    B.restrict j r (G (data S.laws) n x f j) =
      B.restrict j r (f j) * B.demand S.V k j r x * B.restrict j r (f j) := by
  have d := jointDown _ S.down h j
  unfold G
  rw [Slice.mul,Slice.mul]
  have a : B.restrict j r (L (data S.laws) n f j) = B.restrict j r (f j) :=
    fixLift grow lo d
  rw [a]
  change _ * B.restrict j r (B.truth S.V k x j (n j+1)) * _ = _
  rw [fixTruth grow (by omega)]

theorem stepsRank (grow : B.Growing) (P : Palette (Slice B M j r))
    (h : Joint S.laws n x f) (lo : r ≤ n j) (ix : Idem x) (id : ∀ i, Idem (f i)) :
    let a := B.restrict j r (f j)
    let b := B.restrict j r (G (data S.laws) n x f j)
    a = b ∨ TwoSided.score P a < TwoSided.score P b := by
  intro a b
  by_cases e : a = b
  · exact .inl e
  have ia : a*a = a := restrictedIdem (id j)
  have ib : Idem b := restrictedIdem (Limits.full S.laws h ix id j).2.2
  have val : b = a * B.demand S.V k j r x * a := expValue grow h lo
  refine .inr (TwoSided.rise P ia ib ?_ ?_ e)
  · rw [val,← Sem.assoc,← Sem.assoc,ia]
  · rw [val,Sem.assoc (a * _) a a,ia]

def prev (n : Params) (j : Nat) := put n j (n j-1)
theorem prevInc {i j : Nat} {n : Params} (e : i ≠ j) :
    prev (inc n i) j = inc (prev n j) i := by
  funext a
  by_cases u : a = i
  · subst a; simp [prev,inc,put,e]
  · simp [prev,inc,put,u,Ne.symm e]

theorem prevSelf (n : Params) (j) : prev (inc n j) j = n := by
  funext a
  by_cases e : a = j
  · subst a; simp [prev,inc,put]
  · simp [prev,inc,put,e]

theorem incPrev {j : Nat} {n : Params} (p : 1 ≤ n j) : inc (prev n j) j = n := by
  funext a
  by_cases e : a = j
  · subst a; simp [prev,inc,put,Nat.sub_add_cancel p]
  · simp [prev,inc,put,e]
#print axioms stepsRank
end Stage
end Direct.Limits
