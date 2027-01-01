import DirectRecover
import V7Selection

/-! # Stabilization along a single branch

A branch is a coherent choice of one point at each finite precision.
First stabilize all higher theories on it. The resulting single cutoff
divides every letter into finitely many old data and freely adjoinable
coordinates. The cutoff is independent of the letter. -/

namespace Direct.Requests
set_option autoImplicit false
open Classical
variable {X L : Type} {A : Tower X L} (R : Requests A)
    (fin : A.FiniteRows) (one : A.One)

include fin one in
theorem letters {i : Nat} (hi : i ∈ low A.h)
    (z : Nat → X) (higher : ∀ j ∈ above A.h i, R.P.Stable z [j])
    (path : R.P.E.Path z) :
    ∃ a, 1 ≤ a ∧ ∀ d, a ≤ d → ∀ l, (A.V i).sup a (z a) l → (A.V i).sup d (z d) l := by
  let H := above A.h i
  have within : A.within H := by
    intro j h
    obtain ⟨ji,jh⟩ := mem_above.mp h
    exact ⟨by omega,jh⟩
  obtain ⟨p,hp,fixed⟩ := R.P.union H within higher path
  let b := A.θ p
  obtain ⟨u,hu,old⟩ := R.P.persistent fin path i hi (fun _ => b)
  let a := max u (max b p)
  have pa : p ≤ a := by unfold a; omega
  have ba : b ≤ a := by unfold a; omega
  have ha := Nat.le_trans hp pa
  refine ⟨a,ha,?_⟩
  intro d ad l s
  obtain ⟨il,ih⟩ := low_mem.mp hi
  obtain ⟨ok,im,trueAt,g,jg,small⟩ := (R.supply _ _ _ l il ih ha).mp s
  let I := part H (fun j => R.n l j ≤ b)
  let J := part H (fun j => ¬ R.n l j ≤ b)
  have diff : Disj J I :=
    fun _ e f => (mem_part.mp e).2 (mem_part.mp f).2
  have okJ : A.within J := fun _ e => within _ (mem_part.mp e).1
  have unique : J.Nodup := (above_nodup A.h i).filter _
  obtain ⟨q,dq,extend⟩ := A.add one p d I J (R.n l) hp (by omega) okJ unique diff
    (fun j e => Nat.le_of_not_ge (mem_part.mp e).2)
  let m := Tower.visible I (R.n l)
  have same (j) (hj : j ∈ I) : m j = R.n l j := Tower.visible_eq _ _ hj
  obtain ⟨f,jf,keep⟩ := R.P.reset _ _ _ _ m _ jg
  have source : A.Old i (fun _ => b) a m (z a) f := by
    refine ⟨?_,jf⟩
    intro j
    by_cases h : j ∈ I
    · exact (if_pos (mem_part.mp h).1).mpr (by rw [same _ h]; exact (mem_part.mp h).2)
    · simp [m,Tower.visible,h]
  obtain ⟨t,jt,ft⟩ := old a q (Nat.le_max_left _ _) (by omega) m f source
  have hq : 1 ≤ q := by omega
  obtain ⟨w,jw,tw⟩ := A.project q q I H (R.n l) m _ _ hq (Nat.le_refl _) jt
    (fun j e => ⟨(mem_part.mp e).1,(same j e).symm⟩)
  obtain ⟨v,jv,wv,new⟩ := extend q (z q) w (z p) (Nat.le_refl _) jw
    (fun _ e => fixed q (by omega) _ (mem_part.mp e).1)
  have side (j) (e : j ∈ H) : j ∈ J ++ I := by
    apply List.mem_append.mpr
    by_cases h : R.n l j ≤ b
    · exact .inr (mem_part.mpr ⟨e,h⟩)
    exact .inl (mem_part.mpr ⟨e,h⟩)
  have hd : 1 ≤ d := by omega
  obtain ⟨c,jc,vc⟩ := A.project d d H (J ++ I) (R.n l) (R.n l) _ _ hd
    (Nat.le_refl _) jv (fun j e => ⟨side j e,rfl⟩)
  have labels := R.P.same _ _ _ _ _ _ hd (path d q hd dq) jc
  have all (j) (e : j ∈ H) (t) (r : t ∈ R.req l j) : c j t := by
    apply vc j e
    by_cases h : R.n l j ≤ b
    · have hI : j ∈ I := mem_part.mpr ⟨e,h⟩
      exact wv _ hI _ (tw _ hI _ (ft _ e _ (keep _ e (same _ hI) _
        (small _ e (Nat.le_trans h ba) _ r))))
    have fit := R.fit i l ok j e t r
    exact new _ (mem_part.mpr ⟨e,h⟩) _ fit (R.P.shrink within path hp pa j e _ t fit (trueAt j e t r))
  exact (R.supply i d _ l il ih hd).mpr ⟨ok,(R.P.color _ _ _ ha (path _ _ ha ad)).trans im,
    fun j e t r => (A.sound _ _ _ _ _ hd labels j e).2 _ (all j e t r),
    c,labels,fun j e _ => all j e⟩

include fin one in
theorem stability (i : Nat) (hi : i ∈ low A.h) (z : Nat → X) : R.P.Stable z [i] := by
  have slots : View.Stops R.P.E (A.V i).sup := by
    intro w
    apply R.letters fin one hi w
    intro j m
    obtain ⟨ij,jh⟩ := mem_above.mp m
    exact stability j (low_mem.mpr ⟨by omega,jh⟩) w
  have all := (A.V i).treeStability R.P.E
    (fun p x y => R.P.le p x y i) (fun p d x => R.P.drop p d x i)
    (fun p x y => R.P.keep p x y i) slots
  intro path
  obtain ⟨p,hp,e⟩ := all z path
  refine ⟨p,hp,?_⟩
  intro d pd j hj _ t _ g
  rw [List.mem_singleton.mp hj] at g ⊢
  exact e d pd t g
termination_by A.h-i
decreasing_by omega

#print axioms stability
end Direct.Requests
