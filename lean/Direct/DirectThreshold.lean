import V6ProductInstance
namespace Direct.Limits.Task
open TCS178 TCS178.OrdSem
set_option autoImplicit false
variable {M W A : Type} [Sem M] [Sem W] {B : Limits} {S : System M W}
    {b : B.Exact M} (L : Task S b A)

noncomputable def target (n : Params) :
    Target (S.seq L.k).U (Old B M (L.raiseN n) L.j) (Slice B M L.j L.r) :=
  (L.actual L.k).target b L.letters.e S.all (L.periodic _) L.hj
    (by simpa only [raiseN,put,if_true] using L.room)

def unitPoint : UnitInfo (S.seq L.k).U where
  one := (S.seq L.k).eval L.letters.ε.one
  left x := by
    have a := L.cuts.cat L.k L.letters.ε.one ((S.seq L.k).rep x)
    rw [L.letters.ε.left,(S.seq L.k).onto] at a
    exact a.symm
  right x := by
    have a := L.cuts.cat L.k ((S.seq L.k).rep x) L.letters.ε.one
    rw [L.letters.ε.right,(S.seq L.k).onto] at a
    exact a.symm

theorem forest (n : Params) {v : Nat} (nv : B.mass n ≤ v) :
    FF W (L.target n) L.letters.ε (Old.unit L.letters.e) L.unitPoint
      (S.rounds B L.j L.r L.k v) := by
  let N := (S.seq L.k).points.length * (B.theta v+1)^(B.h+1)
  have point : Nat.card (S.seq L.k).U ≤ (S.seq L.k).points.length := by
    let f := fun x => (⟨Pool.index (S.seq L.k).points x,
      Pool.index_lt ((S.seq L.k).complete x)⟩ : Fin (S.seq L.k).points.length)
    have inj : Function.Injective f := fun x y eq =>
      Pool.index_inj ((S.seq L.k).complete x) ((S.seq L.k).complete y) (congrArg Fin.val eq)
    simpa only [Nat.card_fin] using Nat.card_le_card_of_injective f inj
  have size := oldSize b L.letters.e (L.raiseN n) L.j v (by
    intro i m h
    rw [raiseN,put,if_neg h]
    exact Nat.le_trans (Pool.includes (List.mem_map_of_mem (f := n) m)) nv)
  have small : (L.target n).pool.length ≤ 2^B.diagrams L.j L.r :=
    (Slice.pool (r := L.r) b L.hj L.letters.e).choose_spec
  exact simon (L.target n) L.letters.ε (Old.unit L.letters.e) L.unitPoint
    (S.seq L.k).points (S.seq L.k).complete (N := N) (Nat.mul_le_mul point size)
    (Nat.mul_le_mul_left _ (stride_le (L.target n) small))

noncomputable def demand (q : Nat) (w : W) : Slice B M L.j L.r :=
  ⟨L.need q w,fun _ e => e.1⟩

theorem goodSpec (n : Params) (q) (x) :
    L.Good n q x ↔ ∃ t, TCS178.Ready (L.target n) ((S.seq L.k).eval x.1) x.2 t ∧
      L.demand q x.1 ≤ t := by
  constructor
  · rintro ⟨g,h,a,c⟩
    exact ⟨_,⟨_,⟨g,h,rfl,rfl⟩,a⟩,fun _ e => ⟨e.1,c _ e⟩⟩
  · rintro ⟨_,⟨_,⟨g,h,rfl,rfl⟩,a⟩,c⟩
    exact ⟨_,h,a,fun _ e => (c _ e).2⟩

/-- Proposition 6.3 at the scheduled precision, evaluated on the original
quotient elements. Forgetting the slice commutes with a nonempty product. -/
theorem splitList (i : Nat) (ki : L.k ≤ i) (n : Nat) (xs : List W)
    (sz : xs.length ≤ n) (z : W) :
    L.demand (schedule (System.Cuts.next S B L.j L.r) i n) (xs.foldr (· * ·) z) ≤
      (xs.map (L.demand i)).foldr (· * ·) (L.demand i z) := by
  let m := schedule (System.Cuts.next S B L.j L.r) i n
  have eq : System.Cuts.bound S B L.j L.r i n = m := by
    clear sz
    unfold m
    induction n with
    | zero => rfl
    | succ n ih => rw [System.Cuts.bound,schedule,ih]
  have ip := Nat.le_trans L.pos ki
  have im : i ≤ m := Nat.le_trans (System.Cuts.large _ _ _ _) (Nat.le_of_eq eq)
  let D := S.levels b
  let Q := fun a => B.truth (D.seq i).stage.V i (S.proj i m a) L.j L.r
  let ev := (S.seq m).eval
  have raw := L.cuts.splitOnQuotients b _ L.hj L.r i ip n m (Nat.le_of_eq eq)
    (xs.map ev) (by simpa using sz) (ev z)
  have mul (l : List W) : System.Cuts.prod (l.map ev) (ev z) = ev (l.foldr (· * ·) z) := by
    induction l with
    | nil => rfl
    | cons w l ih =>
      change ev w * System.Cuts.prod (l.map ev) (ev z) = (S.seq m).eval (w * _)
      rw [ih,L.cuts.cat]
  have atI (w) : Q (ev w) = (L.demand i w).bag := by
    change B.truth (D.seq i).stage.V i (S.proj i m ((S.seq m).eval w)) _ _ = D.Q _ _ i w
    rw [S.comm i m ip im,Levels.pointQ]
    rfl
  have erase (l : List W) : System.Cuts.prod ((l.map ev).map Q) (Q (ev z)) =
      ((l.map (L.demand i)).foldr (· * ·) (L.demand i z)).bag := by
    induction l with
    | nil => exact atI z
    | cons w l ih =>
      change Q (ev w) * System.Cuts.prod ((l.map ev).map Q) (Q (ev z)) = _
      rw [atI,ih]
      rfl
  change B.truth (D.seq m).stage.V m (System.Cuts.prod (xs.map ev) (ev z)) L.j L.r ≤
    System.Cuts.prod ((xs.map ev).map Q) (Q (ev z)) at raw
  erw [mul xs,erase xs] at raw
  change D.Q L.j L.r m (xs.foldr (· * ·) z) ≤
    ((xs.map (L.demand i)).foldr (· * ·) (L.demand i z)).bag
  rw [Levels.pointQ]
  exact raw

/-- The earlier proof via an input defined on word representatives. -/
theorem combineByForest (n : Params) {v : Nat} (nv : B.mass n ≤ v) (q) (kq : L.k ≤ q) :
    let d := S.coverBound B L.j L.r L.k v q
    q ≤ d ∧ ∀ x, Generated (L.Good n q) x → L.Good n d x := by
  dsimp only [System.coverBound]
  apply fromLeaves (L.target n) L.letters.ε (Old.unit L.letters.e) L.unitPoint
    (L.forest n nv) (S.seq L.k).eval rfl (L.cuts.cat _) L.k L.demand _
    (fun _ _ h le => (S.levels b).lowerQ _ _ (Nat.le_trans L.pos h) le)
    (System.Cuts.next S B L.j L.r) (fun _ => System.Cuts.reaches _ _ _)
    _ L.splitList q kq (L.Good n) (L.goodSpec n) (L.unit n _ kq)
  · intro w
    apply Slice.ext
    exact (S.levels b).pointQ _ _ _ w
  · intro i ki x y
    exact L.cuts.splitTwo b L.j L.hj L.r i _ (Nat.le_trans L.pos ki) (Nat.le_refl _) x y

/-- Section 7 uses the product lemma on the actual quotient and old labels. -/
theorem combine (n : Params) {v : Nat} (nv : B.mass n ≤ v) (q) (kq : L.k ≤ q) :
    let d := S.coverBound B L.j L.r L.k v q
    q ≤ d ∧ ∀ x, Generated (L.Good n q) x → L.Good n d x := by
  exact L.combineProducts n nv q kq

/-- All generators covered at q imply coverage of all joint
elements at the uniform precision d, for every m ≥ d. -/
theorem uniformCoverage (n : Params) (ok : L.OldParams n) {v : Nat} (nv : B.mass n ≤ v)
    (q) (kq : L.k ≤ q) (gens : L.CoveredGenerators n q) :
    let d := S.coverBound B L.j L.r L.k v q
    q ≤ d ∧ L.Extend n d := by
  obtain ⟨e,all⟩ := L.combine n nv q kq
  have kd := Nat.le_trans kq e
  refine ⟨e,?_⟩
  intro m dm w f jf
  obtain ⟨u,s,g⟩ := L.generated jf ok gens (Nat.le_trans e dm)
  exact L.restore kd dm s (L.fromGood (fun i _ t v => (true_label _ jf i t v).1) (all _ g))

theorem step (n : Params) (ok : L.OldParams n) {v : Nat} (nv : B.mass n ≤ v)
    (q) (kq : L.k ≤ q) (prior : L.Prior n q) :
    let d := S.coverBound B L.j L.r L.k v q
    L.k ≤ d ∧ L.Extend n d := by
  obtain ⟨qd,ext⟩ := L.uniformCoverage n ok nv q kq (L.coverGenerators kq prior)
  exact ⟨Nat.le_trans kq qd,ext⟩

theorem preSum (l : List Nat) (n : Params) (i) (m : i ∈ l) :
    (l.map n).sum < (l.map (inc n i)).sum := by
  have mono (l : List Nat) : (l.map n).sum ≤ (l.map (inc n i)).sum := by
    induction l with
    | nil => exact Nat.le_refl _
    | cons a l ih =>
      simp only [List.map_cons,List.sum_cons]
      apply Nat.add_le_add _ ih
      by_cases e : a = i
      · subst a; simp [inc,put]
      · simp [inc,put,e]
  induction l with
  | nil => contradiction
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons]
    by_cases e : a = i
    · subst a
      have h := mono l
      rw [show inc n i i = n i+1 by simp [inc,put]]
      omega
    · have q := ih ((List.mem_cons.mp m).resolve_left (Ne.symm e))
      rw [show inc n i a = n a by simp [inc,put,e]]
      omega

/-- Section 7.4. All predecessors of any vector with mass at most v+1
have mass at most v. Hence one recursive call supplies the common threshold. -/
theorem extend (v : Nat) (n : Params) (ok : L.OldParams n) (nv : B.mass n ≤ v) :
    let d := S.single B L.j L.r L.k v
    L.k ≤ d ∧ L.Extend n d := by
  induction v generalizing n with
  | zero =>
    rw [System.single]
    apply L.step n ok nv L.k (Nat.le_refl _)
    intro i a e
    subst n
    have u := preSum _ a i (L.before ok).2.1
    unfold mass at nv
    omega
  | succ v ih =>
    rw [System.single]
    let t := S.single B L.j L.r L.k v
    have zero : B.mass (fun _ => 0) ≤ v := by simp [mass]
    have kt : L.k ≤ t := (ih _ ⟨rfl,fun _ _ => rfl⟩ zero).1
    apply L.step n ok nv (L.price t) (Nat.le_trans kt (L.price_ge t))
    intro i a e
    subst n
    have u := preSum _ a i (L.before ok).2.1
    have av : B.mass a ≤ v := by unfold mass at nv ⊢; omega
    exact ⟨t,kt,Nat.le_refl _,(ih _ (L.before ok).2.2 av).2⟩
#print axioms extend
end Direct.Limits.Task
