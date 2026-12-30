import DirectSchedule
import V6Product

/-!
# The product lemma for adjoining one coordinate

At level m the input monoid is the actual quotient times the full old
label monoid. The projection preserves that label exactly. Only the
witness chosen on the output side may enlarge it.
-/
namespace Direct.Products.Tower
set_option autoImplicit false

variable {P : ℕ → Type} [∀ m, Monoid (P m)] {T : Type} [Monoid T] [PartialOrder T]
    {k : ℕ} (D : Tower P T k)

private theorem addSteps (next : ℕ → ℕ) (q h d : ℕ) :
    schedule next (schedule next q h) d = schedule next q (h+d) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [schedule,ih,Nat.add_succ,schedule]

/-- One application of the split for L nonempty pieces takes L-1 binary
steps. The executable bound uses upper estimates of the two cardinalities. -/
theorem scheduled {next : ℕ → ℕ}
    (steps : ∀ t L, D.σ t L = schedule next t (L-1)) (q h : ℕ) :
    D.threshold q h = schedule next q (h*(TCS178.Blocks.bound (Nat.card T)-1)) := by
  induction h with
  | zero => rw [Nat.zero_mul]; rfl
  | succ h ih =>
    rw [threshold,steps,ih,addSteps,Nat.succ_mul]

/-- Pull the conclusion back along products of representatives. This
uses nonempty products only, even when the representative is a unit. -/
theorem onGenerated [Finite T] [Finite (P k)] {X : Type} [TCS178.Sem X]
    (C : ℕ → X → Prop) (ev : ∀ m, X → P m)
    (mul : ∀ m x y, ev m (x*y) = ev m x * ev m y)
    (spec : ∀ t m, k ≤ t → t ≤ m → ∀ x, C t x ↔ D.Covered t (ev m x))
    {q d : ℕ} (kq : k ≤ q) (large : D.threshold q (3*Nat.card (P k)) ≤ d) :
    q ≤ d ∧ ∀ x, Generated (C q) x → C d x := by
  have qt := D.threshold_ge kq (3*Nat.card (P k))
  have qd := qt.trans large
  refine ⟨qd,?_⟩
  intro x gen
  have seq : ∃ xs : List (P d), xs ≠ [] ∧ (∀ u ∈ xs, D.Covered q u) ∧ xs.prod = ev d x := by
    induction gen with
    | @leaf x a =>
      exact ⟨[ev d x],by simp,by simpa using (spec q d kq qd x).mp a,List.prod_singleton⟩
    | @mul x y _ _ ih jh =>
      obtain ⟨xs,ne,u,v⟩ := ih
      obtain ⟨ys,_,w,z⟩ := jh
      exact ⟨xs ++ ys,by simp [ne],fun f m => (List.mem_append.mp m).elim (u _) (w _),
        by rw [List.prod_append,v,z,mul]⟩
  obtain ⟨xs,ne,ok,h⟩ := seq
  have all := D.uniformCoverage (fun m u => D.Covered q (m := m) u) kq
    (fun _ _ _ a => a) d large xs ne ok
  rw [h] at all
  exact (spec d d (kq.trans qd) le_rfl _).mpr (D.raise (kq.trans qt) large le_rfl all)

end Direct.Products.Tower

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

private theorem listStep {X Y : Type} [Monoid X] [Monoid Y] [LE Y]
    (q a : X → Y) {L : ℕ} (cut : ∀ xs : List X, xs.length ≤ L-1 → ∀ z,
      q (xs.foldr (· * ·) z) ≤ (xs.map a).foldr (· * ·) (a z))
    (xs : List X) (pos : 1 ≤ xs.length) (len : xs.length ≤ L) :
    q xs.prod ≤ (xs.map a).prod := by
  have ne : xs ≠ [] := List.ne_nil_of_length_pos pos
  obtain ⟨ys,z,rfl⟩ : ∃ ys z, xs = ys ++ [z] :=
    ⟨xs.dropLast,xs.getLast ne,(List.dropLast_append_getLast ne).symm⟩
  rw [List.length_append,List.length_singleton] at len
  have f {A : Type} [Monoid A] (l : List A) (z : A) :
      (l ++ [z]).prod = l.foldr (· * ·) z := by
    induction l with
    | nil => simp
    | cons _ _ ih => rw [List.cons_append,List.prod_cons,ih,List.foldr_cons]
  rw [f,List.map_append,List.map_singleton,f]
  exact cut ys (by omega) z

omit [Sem W] in
private theorem splitSteps (S : System M W) (B : Limits) (j r t n : ℕ) :
    System.Cuts.bound S B j r t n = schedule (System.Cuts.next S B j r) t n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [System.Cuts.bound,schedule,ih]

private theorem pieces_mono {a b : ℕ} (h : a ≤ b) :
    TCS178.Blocks.bound a - 1 ≤ max 1 (pieces b - 1) := by
  have pow := Nat.pow_le_pow_right (by decide : 0 < 2) h
  have l : TCS178.Blocks.bound a ≤ pieces b :=
    Nat.add_le_add (Nat.mul_le_mul h (Nat.add_le_add_right (Nat.mul_le_mul_left _ pow) _)) pow
  exact le_trans (Nat.sub_le_sub_right l _) (le_max_right _ _)

set_option maxHeartbeats 1500000 in
/-- The concrete instance of the product lemma, with the upper bounds
on cardinalities used by the schedule for the decision procedure. -/
theorem combineProducts (n : Params) {v : Nat} (nv : B.mass n ≤ v) (q) (kq : L.k ≤ q) :
    let d := S.coverBound B L.j L.r L.k v q
    q ≤ d ∧ ∀ x, Generated (L.Good n q) x → L.Good n d x := by
  let Y := Old B M (L.raiseN n) L.j
  let T := Slice B M L.j L.r
  let P := fun m => (S.seq m).U × Y
  let model : Target (S.seq L.k).U Y T :=
    (L.actual L.k).target b L.letters.e S.all (L.periodic _) L.hj
      (by simpa only [raiseN,put,if_true] using L.room)
  let _ : Monoid Y := monoidOf (Old.unit L.letters.e)
  let _ : Monoid T := monoidOf L.sliceUnit
  let _ : PartialOrder T := partOrder T
  let _ : ∀ m, Monoid (S.seq m).U := fun m => monoidOf (L.pointUnit m)
  let _ : ∀ m, Monoid (P m) := fun m => inferInstanceAs (Monoid ((S.seq m).U × Y))
  let _ : Finite Y := finitePool model.oldPool model.oldAll
  let _ : Finite T := finitePool model.pool model.all
  let _ : Finite (S.seq L.k).U := finitePool (S.seq L.k).points (S.seq L.k).complete
  let _ : Finite (P L.k) := inferInstanceAs (Finite ((S.seq L.k).U × Y))
  let ev := fun m (x : W × Y) => ((S.seq m).eval x.1,x.2)
  let Q := fun m (x : P m) => B.demand (L.actual m).V m L.j L.r x.1
  let π := fun t m =>
    if h : L.k ≤ t ∧ t ≤ m then
      ({ toFun := fun x => (S.proj t m x.1,x.2)
         map_one' := Prod.ext (S.comm t m (L.pos.trans h.1) h.2 L.letters.ε.one) rfl
         map_mul' := fun x y => Prod.ext (S.mul t m (L.pos.trans h.1) h.2 x.1 y.1) rfl
       } : P m →* P t)
    else ({ toFun := fun _ => 1, map_one' := rfl,
            map_mul' := fun _ _ => (one_mul _).symm } : P m →* P t)
  have project (t m : ℕ) (kt : L.k ≤ t) (tm : t ≤ m) (x : P m) :
      π t m x = (S.proj t m x.1,x.2) := by
    unfold π
    rw [dif_pos ⟨kt,tm⟩]
    rfl
  have compat (t m : ℕ) (kt : L.k ≤ t) (tm : t ≤ m) (x : W × Y) :
      π t m (ev m x) = ev t x :=
    (project t m kt tm _).trans (Prod.ext (S.comm t m (L.pos.trans kt) tm _) rfl)
  have onto (m) (u : P m) : ∃ x, ev m x = u :=
    ⟨((S.seq m).rep u.1,u.2),Prod.ext ((S.seq m).onto _) rfl⟩
  have need (m) (x : W × Y) : (Q m (ev m x)).bag = L.need m x.1 :=
    ((S.levels b).pointQ _ _ _ _).symm
  let D : Products.Tower P T L.k := {
    proj := π
    identity := by
      intro m km u
      obtain ⟨x,rfl⟩ := onto m u
      exact compat m m km le_rfl x
    compose := by
      intro i t m ki it tm u
      obtain ⟨x,rfl⟩ := onto m u
      rw [compat t m (ki.trans it) tm,compat i t ki it,compat i m ki (it.trans tm)]
    Q := Q
    mono := fun a b => OrdSem.mono a b
    lower := by
      intro t m kt tm u
      obtain ⟨x,rfl⟩ := onto m u
      rw [compat t m kt tm]
      change (Q m (ev m x)).bag ≤ (Q t (ev t x)).bag
      rw [need,need]
      exact (S.levels b).lowerQ _ _ (L.pos.trans kt) tm _
    σ := fun t d => System.Cuts.bound S B L.j L.r t (d-1)
    ge := fun _ _ _ _ => System.Cuts.large _ _ _ _
    split := by
      intro t d kt _ p tp xs pos len
      apply listStep (Q p) (fun u => Q t (π t p u)) _ xs pos len
      intro ys sz z
      have le := (System.Cuts.large (S := S) (B := B) L.j L.r t (d-1)).trans tp
      let F := fun a => B.truth (L.actual t).V t (S.proj t p a) L.j L.r
      have raw := L.cuts.splitOnQuotients b _ L.hj L.r t (L.pos.trans kt) (d-1)
        p tp (ys.map Prod.fst) (by rwa [List.length_map]) z.1
      have coord (l : List (P p)) : (l.foldr (· * ·) z).1 =
          System.Cuts.prod (l.map Prod.fst) z.1 := by
        induction l with
        | nil => rfl
        | cons a l ih =>
          change a.1 * (l.foldr (· * ·) z).1 = a.1 * _
          rw [ih]
          rfl
      have erase (l : List (P p)) :
          ((l.map fun u => Q t (π t p u)).foldr (· * ·) (Q t (π t p z))).bag =
          System.Cuts.prod ((l.map Prod.fst).map F) (F z.1) := by
        induction l with
        | nil =>
          rw [project _ _ kt le]
          rfl
        | cons a l ih =>
          change (Q t (π t p a)).bag *
            ((l.map fun u => Q t (π t p u)).foldr (· * ·) (Q t (π t p z))).bag = _
          rw [ih,project _ _ kt le]
          rfl
      change B.truth (L.actual p).V p (ys.foldr (· * ·) z).1 L.j L.r ≤
        ((ys.map fun u => Q t (π t p u)).foldr (· * ·) (Q t (π t p z))).bag
      rw [coord,erase]
      exact raw
    R := fun u g => Ready model u.1 u.2 g
    mul := fun a b => readyMul a b
    trigger := fun r id ig => oldPower (congrArg Prod.fst id) (congrArg Prod.snd id) ig r
  }
  have spec (t m : ℕ) (kt : L.k ≤ t) (tm : t ≤ m) (x : W × Y) :
      L.Good n t x ↔ D.Covered t (ev m x) := by
    change L.Good n t x ↔ ∃ g, Ready model (π L.k m (ev m x)).1
      (π L.k m (ev m x)).2 g ∧ (Q t (π t m (ev m x))).bag ≤ g.bag
    rw [compat L.k m le_rfl (kt.trans tm),compat t m kt tm,need]
    constructor
    · rintro ⟨g,h,a,c⟩
      exact ⟨_,⟨_,⟨g,h,rfl,rfl⟩,a⟩,fun _ e => ⟨e.1,c _ e⟩⟩
    · rintro ⟨_,⟨_,⟨g,h,rfl,rfl⟩,a⟩,c⟩
      exact ⟨_,h,a,fun _ e => (c _ e).2⟩
  apply D.onGenerated (L.Good n) ev (fun m x y => Prod.ext (L.cuts.cat m _ _) rfl) spec kq
  have steps (t d) : D.σ t d = schedule (System.Cuts.next S B L.j L.r) t (d-1) :=
    splitSteps _ _ _ _ _ _
  rw [D.scheduled steps]
  apply increasing _ (fun t => System.Cuts.reaches _ _ t)
  have old := oldSize b L.letters.e (L.raiseN n) L.j v (by
    intro i m h
    rw [raiseN,put,if_neg h]
    exact Nat.le_trans (Pool.includes (List.mem_map_of_mem (f := n) m)) nv)
  have small : model.pool.length ≤ 2^B.diagrams L.j L.r :=
    (Slice.pool (r := L.r) b L.hj L.letters.e).choose_spec
  have size : Nat.card (P L.k) ≤ (S.seq L.k).points.length * (B.theta v+1)^(B.h+1) := by
    unfold P
    rw [Nat.card_prod]
    exact Nat.mul_le_mul (cardPool _ (S.seq L.k).complete) old
  exact Nat.mul_le_mul (Nat.mul_le_mul_left 3 size)
    (pieces_mono ((cardPool model.pool model.all).trans small))

#print axioms combineProducts
end Direct.Limits.Task
