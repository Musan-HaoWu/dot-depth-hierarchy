import DirectSchedule
import V7Product

/-!
# The product lemma for adjoining one coordinate

Use words paired with old labels as inputs. Their colours record the
quotient at the reference precision and the old labels exactly. Only the
witness on the output side may enlarge those labels.
-/
namespace Direct.Limits.Task
open TCS178
set_option autoImplicit false
variable {M W A : Type} [Sem M] [Sem W] {B : Limits} {S : System M W}
    {b : B.Exact M} (L : Task S b A)

private theorem finitePool {X : Type} (pool : List X) (all : ∀ x, x ∈ pool) : Finite X :=
  Set.finite_univ_iff.mp (Set.Finite.subset (List.finite_toSet pool) (fun x _ => all x))

private theorem cardPool {X : Type} (pool : List X) (all : ∀ x, x ∈ pool) :
    Nat.card X ≤ pool.length := by
  let f := fun x => (⟨Pool.index pool x,Pool.index_lt (all x)⟩ : Fin pool.length)
  have inj : Function.Injective f := fun x y eq =>
    Pool.index_inj (all x) (all y) (congrArg Fin.val eq)
  simpa only [Nat.card_fin] using Nat.card_le_card_of_injective f inj

private def pointUnit (m : ℕ) : UnitInfo (S.seq m).U where
  one := (S.seq m).eval L.letters.ε.one
  left x := by
    have a := L.cuts.cat m L.letters.ε.one ((S.seq m).rep x)
    rw [L.letters.ε.left,(S.seq m).onto] at a
    exact a.symm
  right x := by
    have a := L.cuts.cat m ((S.seq m).rep x) L.letters.ε.one
    rw [L.letters.ε.right,(S.seq m).onto] at a
    exact a.symm

private def sliceUnit : UnitInfo (Slice B M L.j L.r) where
  one := ⟨B.diag L.j L.r L.letters.e.one,fun _ u => u.1⟩
  left x := Slice.ext (B.units L.letters.e _ _ _ x.fit).2
  right x := Slice.ext (B.units L.letters.e _ _ _ x.fit).1

@[instance_reducible] private def partOrder (X : Type) [OrdSem X] : PartialOrder X where
  le := (· ≤ ·)
  le_refl := OrdSem.refl
  le_trans _ _ _ := OrdSem.trans
  le_antisymm _ _ := OrdSem.anti

private theorem iterSchedule (next : ℕ → ℕ) (q n : ℕ) :
    next^[n] q = schedule next q n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih,schedule]

set_option maxHeartbeats 2500000 in
/-- The concrete instance of the product lemma, with the upper bounds
on cardinalities used by the schedule for the decision procedure. -/
theorem combineProducts (n : Params) {v : Nat} (nv : B.mass n ≤ v) (q) (kq : L.k ≤ q) :
    let d := S.coverBound B L.j L.r L.k v q
    q ≤ d ∧ ∀ x, Generated (L.Good n q) x → L.Good n d x := by
  let Y := Old B M (L.raiseN n) L.j
  let T := Slice B M L.j L.r
  let C := (S.seq L.k).U × Y
  let model : Target (S.seq L.k).U Y T :=
    (L.actual L.k).target b L.letters.e S.all (L.periodic _) L.hj
      (by simpa only [raiseN,put,if_true] using L.room)
  let _ : Monoid Y := monoidOf (Old.unit L.letters.e)
  let _ : Monoid T := monoidOf L.sliceUnit
  let _ : PartialOrder T := partOrder T
  let _ : Monoid W := monoidOf L.letters.ε
  let _ : Monoid (S.seq L.k).U := monoidOf (L.pointUnit L.k)
  let _ : Monoid C := inferInstanceAs (Monoid ((S.seq L.k).U × Y))
  let _ : Finite Y := finitePool model.oldPool model.oldAll
  let _ : Finite T := finitePool model.pool model.all
  let _ : Finite (S.seq L.k).U := finitePool (S.seq L.k).points (S.seq L.k).complete
  let _ : Finite C := inferInstanceAs (Finite ((S.seq L.k).U × Y))
  let D : Products.Tower (W × Y) C T L.k := {
    γ := {
      toFun := fun x => ((S.seq L.k).eval x.1,x.2)
      map_one' := rfl
      map_mul' := fun x y => Prod.ext (L.cuts.cat L.k x.1 y.1) rfl
    }
    Q := fun u => model.Q u.1
    demand := fun t x => ⟨L.need t x.1,fun _ e => e.1⟩
    base := fun x => Slice.ext ((S.levels b).pointQ _ _ _ x.1)
    mono := fun a b => OrdSem.mono a b
    lower := fun _ _ kt tm x => (S.levels b).lowerQ _ _ (L.pos.trans kt) tm x.1
    σ := System.Cuts.next S B L.j L.r
    ge := fun t _ => System.Cuts.reaches _ _ t
    split := fun t kt x y =>
      L.cuts.splitTwo b _ L.hj L.r t _ (L.pos.trans kt) le_rfl x.1 y.1
    R := fun u g => Ready model u.1 u.2 g
    mul := fun a b => readyMul a b
    limit := 1
    pos := Nat.zero_lt_one
    trigger := by
      intro u f h hu hf
      refine ⟨1,Nat.zero_lt_one,le_rfl,?_⟩
      rw [pow_one]
      exact readyCorrection h (congrArg Prod.fst hu) (congrArg Prod.snd hu) hf
  }
  have spec (t : ℕ) (x : W × Y) : L.Good n t x ↔ D.Covered t x := by
    change L.Good n t x ↔ ∃ g, Ready model ((S.seq L.k).eval x.1) x.2 g ∧ L.need t x.1 ≤ g.bag
    constructor
    · rintro ⟨g,h,a,c⟩
      exact ⟨_,⟨_,⟨g,h,rfl,rfl⟩,a⟩,fun _ e => ⟨e.1,c _ e⟩⟩
    · rintro ⟨_,⟨_,⟨g,h,rfl,rfl⟩,a⟩,c⟩
      exact ⟨_,h,a,fun _ e => (c _ e).2⟩
  -- The executable schedule uses cardinality bounds for both the
  -- colour set and the height of the output monoid.
  have large : D.σ^[D.steps * (Nat.log2 (2*D.limit)+1)] q ≤
      S.coverBound B L.j L.r L.k v q := by
    rw [iterSchedule,show D.limit = 1 from rfl,Products.clog_three]
    apply increasing _ (fun t => System.Cuts.reaches _ _ t)
    have old := oldSize b L.letters.e (L.raiseN n) L.j v (by
      intro i m h
      rw [raiseN,put,if_neg h]
      exact Nat.le_trans (Pool.includes (List.mem_map_of_mem (f := n) m)) nv)
    have small : model.pool.length ≤ 2^B.diagrams L.j L.r :=
      (Slice.pool (r := L.r) b L.hj L.letters.e).choose_spec
    have out : Nat.card T ≤ 2^B.diagrams L.j L.r :=
      (cardPool model.pool model.all).trans small
    have size : Nat.card C ≤ (S.seq L.k).points.length * (B.theta v+1)^(B.h+1) := by
      unfold C
      rw [Nat.card_prod]
      exact Nat.mul_le_mul (cardPool _ (S.seq L.k).complete) old
    have pair : Nat.card (C × T) ≤
        ((S.seq L.k).points.length * (B.theta v+1)^(B.h+1)) * 2^B.diagrams L.j L.r := by
      rw [Nat.card_prod]
      exact Nat.mul_le_mul size out
    have H := Nat.mul_le_mul_left 3 pair
    exact Nat.mul_le_mul_right 2 (Nat.add_le_add H
      (Nat.mul_le_mul ((Products.height_le D.mono).trans out) (Nat.add_le_add_right H _)))
  have qt := Products.iter_ge D.σ D.ge q (D.steps * (Nat.log2 (2*D.limit)+1)) kq
  refine ⟨qt.trans large,?_⟩
  intro x gen
  have seq : ∃ xs : List (W × Y), xs ≠ [] ∧ (∀ u ∈ xs, D.Covered q u) ∧ xs.prod = x := by
    induction gen with
    | @leaf x a =>
      exact ⟨[x],by simp,by simpa using (spec q x).mp a,List.prod_singleton⟩
    | @mul x y _ _ ih jh =>
      obtain ⟨xs,ne,u,v⟩ := ih
      obtain ⟨ys,_,w,z⟩ := jh
      exact ⟨xs ++ ys,by simp [ne],fun f m => (List.mem_append.mp m).elim (u _) (w _),
        by rw [List.prod_append,v,z]⟩
  obtain ⟨xs,ne,ok,rfl⟩ := seq
  exact (spec _ _).mpr (D.raise (kq.trans qt) large (D.uniformCoverage kq xs ne ok))

#print axioms combineProducts
end Direct.Limits.Task
