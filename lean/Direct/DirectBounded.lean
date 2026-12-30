import DirectClosure
namespace Direct
open Pool Tower
set_option autoImplicit false
variable {Y : Type}

theorem Pool.entry (a : Y) (q : Nat → List Y) (I : Grades) (f : Nat → Y)
    (m : f ∈ functions a q I) (i) : if i ∈ I then f i ∈ q i else f i = a := by
  induction I generalizing f with
  | nil => simp [functions] at m; simp [m]
  | cons j I ih =>
    rw [functions] at m
    obtain ⟨y,h,r⟩ := List.mem_flatMap.mp m
    obtain ⟨g,e,rfl⟩ := List.mem_map.mp r
    by_cases eq : i = j
    · subst i; simp [h]
    · simpa [eq] using ih g e

def parameters (h j : Nat) (N : Params) :=
  functions 0 (fun i => List.range (N i+1)) (above h j)
theorem params_iff {h j : Nat} {N n : Params} :
    n ∈ parameters h j N ↔ ∀ i, if i ∈ above h j then n i ≤ N i else n i = 0 := by
  constructor
  · intro p i
    have t := Pool.entry _ _ _ _ p i
    split
    next m => exact Nat.le_of_lt_succ (List.mem_range.mp ((if_pos m).mp t))
    next m => exact (if_neg m).mp t
  · intro p
    exact functions_ok _ _ _ _ (above_nodup _ _)
      (fun i m => List.mem_range.mpr (Nat.lt_succ_of_le ((if_pos m).mp (p i))))
      (fun i m => (if_neg m).mp (p i))

namespace Limits
variable {B : Limits} {j : Nat} {n N : Params}

theorem fitsParams (m : n ∈ parameters B.h j N) (hj : j ≤ B.h) :
    B.boundedN n n ∧ B.boundedN (fill j n N) (fill j n N) := by
  have f (i) (e : i ∉ B.coords) : n i = 0 ∧ fill j n N i = 0 := by
    have big : B.h < i := Nat.le_of_not_lt (fun t => e (List.mem_range.mpr t))
    have v : i ∉ above B.h j := fun t => (Nat.not_le.mpr big) (mem_above.mp t).2
    have z := (if_neg v).mp ((params_iff.mp m) i)
    simp [z,fill,show ¬ i ≤ j by omega]
  exact ⟨fun i => by split; exact Nat.le_refl _; exact (f _ (by assumption)).1,
    fun i => by split; exact Nat.le_refl _; exact (f _ (by assumption)).2⟩

namespace System
variable {M W : Type} [TCS178.Sem M] (S : System M W) (b : B.Exact M)

def job (k : Nat) (n : Params) (x : (S.seq k).U) (f : Nat → Bag M B.h) :=
  ((S.levels b).seq k).stage.closed (B.rows S.values (S.seq k).points n) (n,x,f)
theorem jobIff (k : Nat) (bd : B.boundedN n n) (x : (S.seq k).U) (f : Nat → Bag M B.h) :
    S.job b k n x f ↔ Joint ((S.levels b).seq k).stage.laws n x f :=
  (((S.levels b).seq k).stage.saturation S.all (S.seq k).complete b bd).symm

def scan (p : Params) :=
  let N := (S.levels b).assemble.bounds p
  (∀ j ∈ low B.h, 1 ≤ p j ∧ (j < B.h → N (j+1) ≤ p j)) ∧
  ∀ j ∈ low B.h, ∀ n ∈ parameters B.h j N, ∀ u ∈ (S.seq (p j)).points,
  ∀ f ∈ B.vectors S.values n, S.job b (p j) n u f →
    ∃ x ∈ (S.seq (N 1)).points, ∃ g ∈ B.vectors S.values (fill j n N),
      S.job b (N 1) (fill j n N) x g ∧
      (S.seq (N 1)).ord.img x = (S.seq (p j)).ord.img u ∧
      (∀ i ∈ above B.h j, ∀ t ∈ Pool.diagrams B S.values i (n i), (f i).mem t → (g i).mem t) ∧
      (∀ i ∈ low j, ∀ t ∈ Pool.diagrams B S.values i (N i),
        B.fits i (N i) t → (((S.levels b).seq (p j)).stage.V i).Real (p j) u t → (g i).mem t)
end System
end Limits
end Direct
