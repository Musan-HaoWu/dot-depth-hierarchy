import DirectConfigure
open LanguageBase.Generation LanguageBase.Generation.Ordinary
open LanguageBase.Generation.Effective
namespace DirectTests.Finite
open Precision Primrec
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z]
open Direct Direct.Shape Direct.Pool
open Limits

open Quotients Tower
attribute [local instance] asSem
variable {x : Input} {L U V : List C} {p t : List ℕ} {j : ℕ}

def target (x : Input) (z : ¬Small x) (p t : List ℕ) (j : ℕ) :=
  let P := plan x z
  let S := P.R.S
  let N := bounds p t
  let k := readList p j
  rowCondition (((S.seq k).level P.B k).stage) (((S.seq (N 1)).level P.B (N 1)).stage)
    j N (canonical S P.b k)

theorem room_at (z : ¬Small x) (v : admissible x p t) (w : nums x p t) (m : j ∈ low x.2.1)
    (i) (l : i ∈ low j) :
    (plan x z).R.S.r (readList p j) ≤ bounds p t i := by
  let P := plan x z
  let B := P.B
  let A := (P.R.S.levels P.b).assemble
  let N := bounds p t
  have pos : decreasing B.h (readList p) N := by rw [show B.h = x.2.1 from P.height];exact v.2.2
  have large (s) (g : 1 ≤ readList p s) :
      readList p s < P.R.S.r (readList p s) ∧ P.R.S.r (readList p s) ≤ N s := by
    unfold N
    rw [bounds_eq z w]
    exact A.large _ g
  have cmp (i j) (lo : 1 ≤ i) (le : i ≤ j) (hi : j ≤ B.h) : N j ≤ N i := by
    induction le with
    | refl => exact Nat.le_refl _
    | @step j m ih =>
      have e := pos j (low_mem.mpr ⟨Nat.le_trans lo m,Nat.le_trans (Nat.le_succ j) hi⟩)
      have h := large _ e.1
      exact Nat.le_trans (e.2 hi)
        (Nat.le_trans (Nat.le_trans (Nat.le_of_lt h.1) h.2) (ih (Nat.le_trans (Nat.le_succ j) hi)))
  obtain ⟨li,ij⟩ := low_mem.mp l
  have e : j ≤ B.h := (low_mem.mp m).2.trans_eq P.height.symm
  exact (large _ (v.2.2 j m).1).2.trans (cmp i j li ij e)

def runAt (x : Input) (p t : List ℕ) (j : ℕ) (L U V : List C) :=
  checkAt (setup x (readList p j) L U p t) (setup x (bounds p t 1) L V p t) j (bounds p t)

theorem run_iff (z : ¬Small x) (v : admissible x p t) (w : nums x p t) (m : j ∈ low x.2.1)
    (a : reps x 0 L) (b : reps x (readList p j) U) (d : reps x (bounds p t 1) V) :
    runAt x p t j L U V ↔ target x z p t j := by
  let P := plan x z
  let B := P.B
  let S := P.R.S
  let k := readList p j
  let K := bounds p t 1
  let c := setup x k L U p t
  let c' := setup x K L V p t
  let F := ((S.seq k).level B k).stage
  let G := ((S.seq K).level B K).stage
  have e : B.h = x.2.1 := P.height
  have h : B.Exact (Carrier x) := P.b
  have link : Link c c' (symbol a) (symbol b) (symbol d) F G j (bounds p t) (canonical S P.b k) := by
    refine ⟨frameSetup p t a b e h,frameSetup p t a d e h,readySetup p t a b e h,
      readySetup p t a d e h,cross d b,by rw [e];exact m,?_,rfl,?_,?_⟩
    · intro i hi
      have l : i ∈ List.range (x.2.1+1) := List.mem_range.mpr (by omega)
      exact (Cost.largest_le (f := bounds p t)).mp (Nat.le_refl _) i l
    · intro i l
      rw [show radius c = S.r k from radius_eq b]
      exact room_at z v w m i l
    · intro i l y
      rw [show radius c = S.r k from radius_eq b]
      exact canonical_peak S P.b (low_mem.mpr ⟨(low_mem.mp l).1,
        (low_mem.mp l).2.trans ((low_mem.mp m).2.trans_eq e.symm)⟩) (v.2.2 _ m).1 y
  exact checkAt_iff link

def performed (x : Input) (p t : List ℕ) (j : ℕ) (r : Prop) :=
  ∃ L U V, reps x 0 L ∧ reps x (readList p j) U ∧ reps x (bounds p t 1) V ∧
    (runAt x p t j L U V ↔ r)

theorem performed_iff (z : ¬Small x) (v : admissible x p t) (w : nums x p t) (m : j ∈ low x.2.1)
    (r : Prop) : performed x p t j r ↔ (target x z p t j ↔ r) := by
  constructor
  · rintro ⟨_,_,_,a,b,d,e⟩
    exact (run_iff z v w m a b d).symm.trans e
  · intro e
    obtain ⟨_,a⟩ := reps_total x 0
    obtain ⟨_,b⟩ := reps_total x (readList p j)
    obtain ⟨_,d⟩ := reps_total x (bounds p t 1)
    exact ⟨_,_,_,a,b,d,(run_iff z v w m a b d).trans e⟩
theorem rows_iff (z : ¬Small x) :
    rowsCheck x p t ↔ ∀ j ∈ low x.2.1, target x z p t j := by
  let P := plan x z
  have e := row_iff P.R.S P.b (readList p) (bounds p t)
  rw [P.height] at e
  exact ⟨fun ⟨_,r⟩ => e.mp r,fun r => ⟨z,e.mpr r⟩⟩
#print axioms run_iff
end DirectTests.Finite
