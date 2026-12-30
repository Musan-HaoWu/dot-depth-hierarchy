import Mathlib.Data.Finset.Powerset
import DirectUnit
namespace Direct.Limits
open Shape TCS178 TCS178.OrdSem
set_option autoImplicit false
variable {M X : Type} {B : Limits} {i r : Nat}

structure Slice (B : Limits) (M : Type) (i r : Nat) where
  bag : Bag M B.h
  fit : ∀ d, bag.mem d → B.fits i r d

def restrict (B : Limits) (i r) (f : Bag M B.h) : Slice B M i r :=
  ⟨⟨fun d => B.fits i r d ∧ f.mem d⟩,fun _ m => m.1⟩

/-- Proposition 4.4. Every admissibility inequality below d is retained. -/
theorem admRestrict {d n : Nat} (g : B.Growing) {f : Bag M B.h}
    (a : B.Adm i n f) (dn : d ≤ n) : B.Adm i d (B.restrict i d f).bag := by
  constructor
  · intro t u ht e z
    exact ⟨ht,a.1 t u (fitsMono g _ _ _ _ dn ht) e z.2⟩
  · intro m md t u ht hu e z
    exact ⟨fitsMono g _ _ _ _ md ht,a.2 m (Nat.lt_of_lt_of_le md dn) t u ht hu e z.2⟩

namespace Slice
theorem ext {a b : Slice B M i r} (e : a.bag = b.bag) : a = b := by
  cases a; cases b; congr
theorem same (f : Slice B M i r) : B.restrict i r f.bag = f :=
  ext (Bag.ext (fun _ => ⟨And.right,fun h => ⟨f.fit _ h,h⟩⟩))
variable [Sem M]

instance : OrdSem (Slice B M i r) where
  mul a b := ⟨a.bag*b.bag,by
    rintro t ⟨_,_,e,l,_⟩
    exact (B.shape _ _ e).1.mp (a.fit _ l)⟩
  le a b := a.bag ≤ b.bag
  assoc _ _ _ := ext (Sem.assoc _ _ _)
  refl _ := refl _
  trans a b := trans a b
  anti a b := ext (anti a b)
  mono a b := mono a b

theorem mul (x y : Bag M B.h) :
    B.restrict i r (x*y) = B.restrict i r x * B.restrict i r y := by
  apply ext
  apply Bag.ext
  intro t
  constructor
  · rintro ⟨h,a,b,e,g,k⟩
    exact ⟨a,b,e,⟨(B.shape _ _ e).1.mpr h,g⟩,(B.shape _ _ e).2.mpr h,k⟩
  · rintro ⟨a,b,e,⟨ha,g⟩,_,k⟩
    exact ⟨(B.shape _ _ e).1.mp ha,a,b,e,g,k⟩

theorem cardinality (p : B.Exact M) (m : i ∈ low B.h)
    (P : Palette (Slice B M i r)) :
    P.pool.length = 2^B.diagrams i r := by
  classical
  obtain ⟨ds,g,sz⟩ := (p.active i m r).2
  let F := fun q : Finset (Dia M) => B.restrict i r (Bag.mk (M := M) (· ∈ q))
  have eq : ds.toFinset.powerset.image F = P.pool.toFinset := by
    ext v
    constructor
    · exact fun _ => List.mem_toFinset.mpr (P.complete v)
    · intro _
      let q := ds.toFinset.filter v.bag.mem
      refine Finset.mem_image.mpr ⟨q,Finset.mem_powerset.mpr (Finset.filter_subset _ _),?_⟩
      apply Slice.ext
      apply Bag.ext
      intro d
      change (B.fits i r d ∧ d ∈ q) ↔ v.bag.mem d
      refine ⟨fun h => (Finset.mem_filter.mp h.2).2,fun h => ?_⟩
      exact ⟨v.fit d h,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ((g.full d).mpr (v.fit d h)),h⟩⟩
  have inj : Set.InjOn F ↑ds.toFinset.powerset := by
    intro a ha b hb e
    have lift : ∀ (q : Finset (Dia M)), q ∈ ds.toFinset.powerset → ∀ d,
        (F q).bag.mem d ↔ d ∈ q := by
      intro q h d
      exact ⟨And.right,fun hd => ⟨(g.full d).mp (List.mem_toFinset.mp (Finset.mem_powerset.mp h hd)),hd⟩⟩
    ext d
    rw [← lift a ha d, ← lift b hb d,e]
  rw [← List.toFinset_card_of_nodup P.unique,← eq,Finset.card_image_of_injOn inj,
    Finset.card_powerset,List.toFinset_card_of_nodup g.unique,sz]

theorem pool (p : B.Exact M) (m : i ∈ low B.h) (E : UnitInfo M) :
    ∃ a : Palette (Slice B M i r), a.pool.length ≤ 2^B.diagrams i r := by
  obtain ⟨ds,g,_⟩ := (p.active i m r).2
  let vals := (TCS178.subsets ds).map (fun f => B.restrict i r (Bag.mk (M := M) f))
  have all (a : Slice B M i r) : a ∈ vals := List.mem_map.mpr ⟨a.bag.mem,
    subsetsComplete _ _ (fun t u => (g.full t).mpr (a.fit _ u)),same a⟩
  obtain ⟨xs,h,u⟩ := reduceList (fun _ => True) vals
  let id : Slice B M i r := ⟨B.diag i r E.one,fun _ z => z.1⟩
  have law (a : Slice B M i r) : a*id = a := ext (B.units E i r a.bag a.fit).1
  refine ⟨⟨xs,fun a => (u _).mpr ⟨all a,trivial⟩,h,id,law⟩,?_⟩
  exact Nat.le_of_eq (cardinality p m _)

theorem power (x : Bag M B.h) (n : Nat) :
    B.restrict i r (pp x n) = pp (B.restrict i r x) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pp,mul,ih,pp]

end Slice

variable (g : B.Growing)

include g in
theorem fixLift {n} (rn : r ≤ n) {f : Bag M B.h} (d : B.Down i n f) :
    B.restrict i r (Bag.lift (B.fits i (n+1)) n f) = B.restrict i r f := by
  apply Slice.ext
  apply Bag.ext
  intro t
  constructor
  · rintro ⟨a,_,u,p,e⟩
    exact ⟨a,d _ _ (fitsMono g i _ _ _ rn a) (B.cutSmall i r n rn a e) p⟩
  · rintro ⟨a,b⟩
    exact ⟨a,fitsMono g i _ _ _ (by omega) a,t,b,fixDia _ (fun _ m => Nat.min_eq_left (by omega)) a⟩

def demand (B : Limits) (V : Nat → View X (Letter M)) (k i r : Nat) (x : X) :
    Slice B M i r := ⟨B.truth V k x i r,fun _ m => m.1⟩

include g in
theorem fixTruth {n} (rn : r ≤ n) (V : Nat → View X (Letter M)) (k) (x : X) :
    B.restrict i r (B.truth V k x i n) = B.demand V k i r x := by
  apply Slice.ext
  exact Bag.ext fun _ => ⟨fun m => ⟨m.1,m.2.2⟩,fun m =>
    ⟨m.1,fitsMono g i _ _ _ rn m.1,m.2⟩⟩

include g in
theorem fixDiag {n} (rn : r ≤ n) (s : M) :
    B.restrict i r (B.diag i n s) = B.restrict i r (B.diag i r s) := by
  apply Slice.ext
  exact Bag.ext fun _ => ⟨fun m => ⟨m.1,m.1,m.2.2⟩,fun m =>
    ⟨m.1,fitsMono g i _ _ _ rn m.1,m.2.2⟩⟩
#print axioms Slice.pool
end Direct.Limits
