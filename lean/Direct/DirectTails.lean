import DirectEffective
open LanguageBase.Generation LanguageBase.Generation.Ordinary
open LanguageBase.Generation.Effective
namespace DirectTests.Finite
open Precision Primrec
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z]
open Direct Direct.Shape Direct.Pool
open Limits

open Tower
attribute [local instance] asSem

/-- Coordinate zero is padding. Project the output onto the positive grades
to change the unused bound without changing any required entry. -/
theorem padding {A L : Type} (D : Tower A L) (h : 1 ≤ D.h) {p q : Params}
    (c : D.Certificate p) (e : ∀ i ∈ low D.h, q i = p i) : D.Certificate q := by
  have b (i) (m : i ∈ low D.h) : D.bounds q i = D.bounds p i := by
    rw [Tower.bounds,Tower.bounds,e i m]
  have m₁ := low_mem.mpr (show 1 ≤ 1 ∧ 1 ≤ D.h from ⟨le_rfl,h⟩)
  have g := D.large _ (c.1 1 m₁).1
  have k : 1 ≤ D.bounds p 1 := Nat.le_trans (c.1 _ m₁).1 (g.1.le.trans g.2)
  constructor
  · intro j m
    rw [e j m]
    exact ⟨(c.1 j m).1,fun l => by
      rw [b (j+1) (low_mem.mpr ⟨by omega,l⟩)];exact (c.1 j m).2 l⟩
  intro j m n y f w
  have above_low (i) (v : i ∈ above D.h j) : i ∈ low D.h := by
    rw [mem_above] at v;rw [low_mem];omega
  have u : D.Old j (D.bounds p) (p j) n y f := by
    refine ⟨fun i => ?_,by rw [← e j m];exact w.2⟩
    by_cases v : i ∈ above D.h j
    · rw [if_pos v,← b _ (above_low _ v)]
      exact (if_pos v).mp (w.1 i)
    · rw [if_neg v]; exact (if_neg v).mp (w.1 i)
  obtain ⟨x,a,l,r,s,t⟩ := c.2 j m n y f u
  obtain ⟨z,bz,az⟩ := D.project _ _ (low D.h) _ (fill j n (D.bounds q)) _ x a k le_rfl l
    (fun i v => ⟨v,by unfold fill; rw [b _ v]⟩)
  refine ⟨x,z,by rw [b _ m₁];exact bz,r,fun i v d e => az i (above_low i v) d (s i v d e),?_⟩
  intro i v d ft rt
  have l : i ∈ low D.h := low_mem.mpr ⟨(low_mem.mp v).1,(low_mem.mp v).2.trans (low_mem.mp m).2⟩
  rw [b i l] at ft
  rw [e j m] at rt
  exact az i l d (t i v d ft rt)

def tailOK (h n : ℕ) (p : List ℕ) :=
  p.length = h+1 ∧ readList p 0 = 0 ∧ readList p 1 = n ∧
  ∀ i ∈ low h, 1 ≤ readList p i ∧ (i < h → readList p (i+1) < readList p i)

open Classical in
noncomputable def tails (h n : ℕ) :=
  (lists (List.range (n+1)) (h+1)).filter (fun p => decide (tailOK h n p))

theorem tails_pr {h n : X → ℕ} (p : Primrec h) (q : Primrec n) :
    Primrec fun z => tails (h z) (n z) := by
  classical
  unfold tails
  apply prim_filter (lists_pr (list_range.comp (nat_add.comp q (const 1))) (nat_add.comp p (const 1)))
  unfold tailOK
  apply PrimrecPred.and (Primrec.eq.comp (list_length.comp snd) ((nat_add.comp p (const 1)).comp fst))
  apply PrimrecPred.and (Primrec.eq.comp (read_pr snd (const 0)) (const 0))
  apply PrimrecPred.and (Primrec.eq.comp (read_pr snd (const 1)) (q.comp fst))
  apply prim_all ((grades_pr p).comp fst)
  exact (nat_le.comp (const 1) (read_pr (snd.comp fst) snd)).and
    (prim_imp (nat_lt.comp snd (p.comp (fst.comp fst))) (nat_lt.comp
      (read_pr (snd.comp fst) (nat_add.comp snd (const 1))) (read_pr (snd.comp fst) snd)))

theorem tail_exists {A L : Type} (D : Tower A L) (h : 1 ≤ D.h) {p : Params}
    (q : D.Certificate p) : ∃ n, 1 ≤ n ∧ ∃ l ∈ tails D.h n, D.Certificate (readList l) := by
  classical
  let l := (List.range (D.h+1)).map (fun i => if i = 0 then 0 else p i)
  have e (i) (m : i ∈ low D.h) : readList l i = p i := by
    rw [low_mem] at m
    simp [readList,l,show i < D.h+1 by omega,show i ≠ 0 by omega]
  have step (i) (m : i ∈ low D.h) (u : i < D.h) : p (i+1) < p i := by
    have a := D.large _ (q.1 (i+1) (low_mem.mpr ⟨by omega,u⟩)).1
    exact lt_of_lt_of_le a.1 (le_trans a.2 ((q.1 i m).2 u))
  have cmp (i) (a : 1 ≤ i) (b : i ≤ D.h) : p i ≤ p 1 := by
    induction a with
    | refl => exact le_rfl
    | @step i l ih => exact (step i (low_mem.mpr ⟨l,by omega⟩) b).le.trans (ih (by omega))
  have m := low_mem.mpr (show 1 ≤ 1 ∧ 1 ≤ D.h from ⟨le_rfl,h⟩)
  refine ⟨p 1,(q.1 _ m).1,l,List.mem_filter.mpr ⟨?_,decide_eq_true ?_⟩,padding D h q e⟩
  · apply lists_ok _ _ _ (by simp [l])
    intro v r
    obtain ⟨i,t,rfl⟩ := List.mem_map.mp r
    have := List.mem_range.mp t
    apply List.mem_range.mpr
    split
    · omega
    · exact Nat.lt_succ_of_le (cmp i (by omega) (by omega))
  · refine ⟨by simp [l],by simp [l,readList],e _ m,?_⟩
    intro i b
    rw [e i b]
    refine ⟨(q.1 i b).1,fun z => ?_⟩
    rw [e (i+1) (low_mem.mpr ⟨by omega,z⟩)]
    exact step _ b z

def success (x : Input) (p : List ℕ) := ∃ t, attempt x p t

open Classical in
theorem successful_tail (x : Input) (z : ¬ Small x) :
    ∃ n, 1 ≤ n ∧ ∃ p ∈ tails x.2.1 n, success x p := by
  obtain ⟨r,l,_,a|⟨_,h,e,len,s,k⟩⟩ := trialTotal plan x
  · exact False.elim (z a.1)
  let P := plan x z
  let D := (P.R.S.levels P.b).assemble
  have b : D.h = x.2.1 := P.height
  have m : 1 ≤ D.h := by rw [b]; exact h
  obtain ⟨n,hn,p,u,w⟩ := tail_exists D m ((P.R.S.treeCertificate P.b _).mp s)
  have l : p.length = x.2.1+1 := (show tailOK D.h n p from
    of_decide_eq_true (List.mem_filter.mp u).2).1.trans (congrArg Nat.succ b)
  rw [b] at u
  have e₁ : ∃ z : ¬Small x, Accepted x (D.bounds (readList p) 1)
      (plan x z).R (plan x z).B (plan x z).b p :=
    ⟨z,h,e,l,(P.R.S.treeCertificate _ _).mpr w,rfl⟩
  obtain ⟨t,g,_⟩ := attempt_iff.mpr e₁
  exact ⟨n,hn,p,u,t,g⟩
end DirectTests.Finite
