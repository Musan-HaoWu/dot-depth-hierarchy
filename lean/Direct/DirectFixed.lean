import DirectStage
namespace Direct.Limits
set_option autoImplicit false
variable {M X : Type} [TCS178.Sem M] [TCS178.Sem X] {B : Limits} {k : Nat} {α : X → M}
namespace Stage
variable {S T : Stage B k α}
def Agree (S T : Stage B k α) (a : Nat) :=
  ∀ i, a < i → i ≤ B.h → S.V i = T.V i

def Active (B : Limits) (a : Nat) (n : Params) :=
  ∀ i, n i ≠ 0 → a < i ∧ i ≤ B.h

theorem before {a : Nat} {n : Params} {j} (h : Active B a (TCS178.inc n j)) :
    (a < j ∧ j ≤ B.h) ∧ Active B a n := by
  have m := h j (by simp [TCS178.inc,TCS178.put])
  refine ⟨m,?_⟩
  intro i p
  by_cases e : i = j
  · subst i; exact m
  · exact h i (by simpa only [TCS178.inc,TCS178.put,if_neg e] using p)

/-- A derivation with only higher coordinates active does not inspect any
of the remaining views, even at a full expansion. -/
theorem transport {a : Nat} (same : Agree S T a)
    {n x f} (j : Joint S.laws n x f) (active : Active B a n) : Joint T.laws n x f := by
  induction j with
  | diag => exact .diag _ _
  | prod _ _ h g => exact .prod (h active) (g active)
  | lift i _ h => exact .lift i (h (before active).2)
  | @expand n x f i _ x2 f2 ih =>
    obtain ⟨⟨ai,ih'⟩,act⟩ := before active
    have q : (data S.laws).truth x i (n i + 1) = (data T.laws).truth x i (n i + 1) := by
      change B.truth S.V _ _ _ _ = B.truth T.V _ _ _ _
      unfold truth
      rw [same i ai ih']
    have m : TCS178.G (data S.laws) n x f i = TCS178.G (data T.laws) n x f i := by
      rw [TCS178.G,q]; rfl
    rw [m]
    exact .expand _ (ih act) x2 f2

omit [TCS178.Sem M] in
theorem legalHigher {i n : Nat} {l : Letter M} (h : B.legal B.h i n l)
    (j : Nat) (ne : ¬ (i < j ∧ j ≤ B.h)) : l.params j = 0 ∧ (l.req j).length = 0 := by
  generalize B.h = d at h
  cases d with
  | zero => exact False.elim h
  | succ d =>
    rw [legal] at h
    simpa only [if_neg ne] using (h j).1

theorem moveSupply {a i : Nat} (same : Agree S T a) (ai : a ≤ i)
    (x : X) (l : Letter M) (src : S.Supply i x l) : T.Supply i x l := by
  intro n e
  obtain ⟨im,ok,f,jf,keep⟩ := src n e
  refine ⟨im,?_,f,transport same jf ?_,keep⟩
  · intro j v m
    by_cases b : i < j ∧ j ≤ B.h
    · rw [← same j (by omega) b.2]; exact ok _ _ m
    · have empty := List.eq_nil_of_length_eq_zero (legalHigher e _ b).2
      simp [empty] at m
  · intro j hz
    by_cases b : i < j ∧ j ≤ B.h
    · exact ⟨by omega,b.2⟩
    · exact False.elim (hz (legalHigher e _ b).1)

omit [TCS178.Sem M] [TCS178.Sem X] in
theorem viewEq {V W : View X (Letter M)} (le : V.le = W.le)
    (sup : ∀ k x l, V.sup k x l ↔ W.sup k x l) : V = W := by
  have eq := funext (fun k => funext (fun x => funext (fun l => propext (sup k x l))))
  cases V; cases W
  simp only [View.mk.injEq] at *
  exact ⟨le,eq⟩

theorem advance {a : Nat} (h : Agree S T (a+1))
    (le : ∀ i, (S.V i).le = (T.V i).le) : Agree S.next T.next a := by
  intro i ai _
  apply viewEq (V := S.next.V i) (W := T.next.V i) (le i)
  intro _ x l
  exact ⟨moveSupply h ai x l,moveSupply (S := T) (T := S) (a := a+1)
    (fun j aj jh => (h j aj jh).symm) ai x l⟩

variable (B : Limits) (k : Nat) (α : X → M) (hom : ∀ x y, α (x*y) = α x * α y)
    (V : Nat → View X (Letter M))
    (mon : ∀ i u v w t, (V i).le k u v → (V i).le k w t → (V i).le k (u*w) (v*t))

theorem order (d i) : ((build B k α hom V mon d).V i).le = (V i).le := by
  induction d with
  | zero => rfl
  | succ d ih => exact ih

theorem eventually (d a : Nat) (enough : B.h ≤ a + d) :
    Agree (build B k α hom V mon d) (build B k α hom V mon (d+1)) a := by
  induction d generalizing a with
  | zero => intro i ai ih; omega
  | succ d ih =>
    exact advance (ih (a+1) (by omega))
      (fun i => (order B k α hom V mon d i).trans (order B k α hom V mon (d+1) i).symm)

def model := build B k α hom V mon B.h

/-- Supply in the final model uses Joint from this very model. The last
coordinate at parameter zero is still present and must pass its list test. -/
theorem supply_iff (i n : Nat) (lo : 1 ≤ i) (hi : i ≤ B.h)
    (l : Letter M) (ok : B.legal B.h i n l) (x : X) :
    let S := model B k α hom V mon
    (S.V i).sup k x l ↔ l.image = α x ∧
      (∀ j, ∀ t ∈ l.req j, (S.V j).Real k x t) ∧
      ∃ f, Joint S.laws l.params x f ∧
        ∀ j, l.params j ≤ k → ∀ t ∈ l.req j, (f j).mem t := by
  let S := model B k α hom V mon
  have eq : S.V i = S.next.V i := eventually B k α hom V mon B.h 0 (by omega) i lo hi
  change (S.V i).sup k x l ↔ S.Offered i x l
  rw [eq]
  exact ⟨fun h => h n ok,fun h _ _ => h⟩

#print axioms supply_iff
end Stage
end Direct.Limits
