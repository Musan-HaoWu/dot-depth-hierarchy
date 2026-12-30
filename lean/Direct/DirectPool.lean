import DirectSaturation
namespace Direct.Limits
set_option autoImplicit false
open Pool Shape
variable {M X : Type} {B : Limits}
abbrev Row (B : Limits) (M X : Type) := Params × X × (Nat → Bag M B.h)
def coords (B : Limits) := List.range (B.h+1)
def boundedN (B : Limits) (cap n : Params) :=
  ∀ i, if i ∈ B.coords then n i ≤ cap i else n i = 0

def vectors (B : Limits) (P : List M) (n : Params) :=
  functions (⟨fun _ => False⟩ : Bag M B.h) (fun i => bags B P i (n i)) B.coords

def rows (B : Limits) (P : List M) (U : List X) (N : Params) : List (Row B M X) :=
  (functions 0 (fun i => List.range (N i+1)) B.coords).flatMap fun n =>
    U.flatMap fun x => (B.vectors P n).map (fun f => (n,x,f))

theorem prior {N n : Params} {i : Nat} (b : B.boundedN N (TCS178.inc n i)) :
    i ∈ B.coords ∧ B.boundedN N n := by
  have u := b i
  simp only [TCS178.inc,TCS178.put,if_true] at u
  have m : i ∈ B.coords := by split at u <;> first | assumption | omega
  refine ⟨m,?_⟩
  intro j
  by_cases e : j = i
  · subst j; rw [if_pos m] at u ⊢; omega
  · simpa only [TCS178.inc,TCS178.put,if_neg e] using b j

namespace Stage
variable [TCS178.Sem M] [TCS178.Sem X] {k : Nat} {α : X → M}
    (S : Stage B k α) {P : List M} {U : List X} {N : Params}
    (yes : ∀ x, x ∈ P) (all : ∀ y, y ∈ U) (exactB : B.Exact M)

include exactB in
theorem outside {n x f} (h : Joint S.laws n x f) (i) (m : i ∉ B.coords) :
    f i = ⟨fun _ => False⟩ := by
  have big : B.h < i := Nat.le_of_not_lt (fun e => m (List.mem_range.mpr e))
  apply Bag.ext
  intro t
  refine ⟨fun p => ?_,False.elim⟩
  obtain ⟨⟨b,r⟩,_⟩ := true_label S.laws h i t p
  cases t
  rw [Rose.All] at r
  rw [slots,cap,exactB.void i big,Nat.mul_zero] at b
  exact False.elim (by omega)

include yes exactB in
theorem vector {n x f} (h : Joint S.laws n x f) : f ∈ B.vectors P n := by
  apply functions_ok _ _ _ _ List.nodup_range
  · exact fun i _ => bags_ok yes _ _ _ (fun t p => (true_label S.laws h i t p).1)
  exact S.outside exactB h

include yes all exactB in
theorem row {n x f} (h : Joint S.laws n x f) (b : B.boundedN N n) :
    (n,x,f) ∈ B.rows P U N := by
  refine List.mem_flatMap.mpr ⟨n,?_,List.mem_flatMap.mpr ⟨x,all x,
    List.mem_map.mpr ⟨_,S.vector yes exactB h,rfl⟩⟩⟩
  exact functions_ok _ _ _ _ List.nodup_range
    (fun i m => List.mem_range.mpr (Nat.lt_succ_of_le ((if_pos m).mp (b i))))
    (fun i m => (if_neg m).mp (b i))

include exactB in
theorem allIdem {n x f} (h : Joint S.laws n x f)
    (g : ∀ j ∈ B.coords, TCS178.Idem (f j)) : ∀ j, TCS178.Idem (f j) := by
  intro j
  by_cases m : j ∈ B.coords
  · exact g _ m
  rw [S.outside exactB h j m]
  apply Bag.ext
  intro t
  exact ⟨fun ⟨_,_,_,a,_⟩ => a, False.elim⟩
end Stage
end Direct.Limits
