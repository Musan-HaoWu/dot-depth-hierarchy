import DirectFixed

/-! Finiteness of the written objects, not just their equivalence classes.
The candidate lists are allowed to contain duplicates and overapproximations. -/
namespace Direct
set_option autoImplicit false
namespace Pool
variable {A : Type}

def lists (P : List A) : Nat → List (List A)
  | 0 => [[]]
  | n+1 => [] :: P.flatMap (fun a => (lists P n).map (a :: ·))

theorem lists_ok (P : List A) (n) (l : List A) (b : l.length ≤ n) (m : ∀ x ∈ l, x ∈ P) :
    l ∈ lists P n := by
  induction n generalizing l with
  | zero =>
    have := List.eq_nil_of_length_eq_zero (by omega : l.length = 0)
    simp [this,lists]
  | succ n ih =>
    cases l with
    | nil => exact List.mem_cons_self
    | cons a l =>
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨a,m a List.mem_cons_self,
        List.mem_map.mpr ⟨l,ih l (by simpa using b) (fun x h => m x (List.mem_cons_of_mem _ h)),rfl⟩⟩)

def functions (fallback : A) (choices : Nat → List A) : Grades → List (Nat → A)
  | [] => [fun _ => fallback]
  | i::is => (choices i).flatMap fun a =>
     (functions fallback choices is).map fun f j => if j = i then a else f j

theorem functions_ok (fallback : A) (choices : Nat → List A) (I : Grades) (f : Nat → A)
    (nd : I.Nodup) (yes : ∀ i ∈ I, f i ∈ choices i)
    (no : ∀ i, i ∉ I → f i = fallback) : f ∈ functions fallback choices I := by
  induction I generalizing f with
  | nil => exact List.mem_singleton.mpr (funext (fun i => no i (by simp)))
  | cons j js ih =>
    obtain ⟨out,rest⟩ := List.nodup_cons.mp nd
    let g := fun i => if i = j then fallback else f i
    have m : g ∈ functions fallback choices js := by
      apply ih g rest
      · intro i mem
        have e : i ≠ j := fun eq => out (eq ▸ mem)
        simpa only [g,if_neg e] using yes i (List.mem_cons_of_mem _ mem)
      · intro i neg
        by_cases h : i = j
        · simp [g,h]
        · simp [g,h,no i (by simp [h,neg])]
    refine List.mem_flatMap.mpr ⟨f j,yes _ List.mem_cons_self,List.mem_map.mpr ⟨g,m,?_⟩⟩
    funext i
    by_cases e : i = j <;> simp [e,g]

open Shape
def trees (P : List A) (n : Nat) : Nat → List (Rose (List A))
  | 0 => []
  | d+1 => (lists P n).flatMap fun a => (lists (trees P n d) n).map (.node a)

theorem total {l : List Nat} (h : ∀ x ∈ l, 0 < x) : l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have p := ih (fun _ m => h _ (List.mem_cons_of_mem _ m))
    have q := h _ List.mem_cons_self
    simp only [List.sum_cons,List.length_cons]; omega

theorem includes {l : List Nat} {x : Nat} (h : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with e|m
    · omega
    · have := ih m; omega

theorem trees_ok {P : List A} {p : A → Prop} (yes : ∀ a, p a → a ∈ P)
    (n d) (t : Rose (List A)) (h : bounded n p t) (b : slots t ≤ d) :
    t ∈ trees P n d := by
  induction d generalizing t with
  | zero =>
    cases t with
    | node l ts =>
      rw [slots] at b
      obtain ⟨_,q⟩ := h
      rw [Rose.All] at q
      omega
  | succ d ih =>
    cases t with
    | node a l =>
      obtain ⟨size,g⟩ := h
      rw [slots] at size b
      rw [Rose.All] at g
      have sz : l.length ≤ (l.map slots).sum := by
        rw [← List.length_map (f := slots)]
        apply total
        intro v m
        obtain ⟨t,h,rfl⟩ := List.mem_map.mp m
        have z := g.2 t h
        cases t
        rw [Rose.All] at z
        rw [slots]
        omega
      refine List.mem_flatMap.mpr ⟨a,lists_ok _ _ _ (by omega)
        (fun x m => yes x (g.1.2 x m)),List.mem_map.mpr ⟨l,lists_ok _ _ _ (by omega) ?_,rfl⟩⟩
      intro t ht
      have sm : slots t ≤ (l.map slots).sum := includes (List.mem_map.mpr ⟨t,ht,rfl⟩)
      exact ih t ⟨by omega,g.2 _ ht⟩ (by omega)

variable {M : Type}
def letters (B : Limits) (P : List M) : Nat → Nat → Nat → List (Letter M)
  | 0, _, _ => []
  | d+1, i, n =>
    P.flatMap (fun s => (functions 0 (fun _ => List.range (n+1)) (above B.h i)).flatMap
      (fun params => (functions [] (fun j =>
        let cap := B.cap j (params j)
        lists (trees (letters B P d j (params j)) cap cap) (B.diagrams j (params j)))
          (above B.h i)).map (Letter.mk s params)))

theorem letters_ok {B : Limits} {P : List M} (yes : ∀ s, s ∈ P)
    (d i n) (a : Letter M) (h : B.legal d i n a) : a ∈ letters B P d i n := by
  induction d generalizing i n a with
  | zero => exact False.elim h
  | succ d ih =>
    rw [Limits.legal] at h
    cases a with
    | mk s m l =>
      have out (j) (nj : j ∉ above B.h i) : m j = 0 ∧ (l j).length = 0 :=
        (if_neg (show ¬ (i < j ∧ j ≤ B.h) from fun e => nj (mem_above.mpr e))).mp (h j).1
      refine List.mem_flatMap.mpr ⟨s,yes s,List.mem_flatMap.mpr ⟨m,
        functions_ok _ _ _ _ (above_nodup _ _) ?_ (fun _ t => (out _ t).1),
        List.mem_map.mpr ⟨l,functions_ok _ _ _ _ (above_nodup _ _) ?_
          (fun _ t => List.eq_nil_of_length_eq_zero (out _ t).2),rfl⟩⟩⟩
      · intro j mj
        exact List.mem_range.mpr (Nat.lt_succ_of_le ((if_pos (mem_above.mp mj)).mp (h j).1))
      · intro j _
        apply lists_ok _ _ _ (h j).2.1
        intro t mt
        have g := (h j).2.2 t mt
        exact trees_ok (ih _ _) _ _ _ g g.1

def diagrams (B : Limits) (P : List M) (i n : Nat) :=
  trees (letters B P B.h i n) (B.cap i n) (B.cap i n)
theorem diagrams_ok {B : Limits} {P : List M} (yes : ∀ s, s ∈ P)
    (i n) (t : Dia M) (h : B.fits i n t) : t ∈ diagrams B P i n :=
  trees_ok (letters_ok yes _ _ _) _ _ _ h h.1

def bags (B : Limits) (P : List M) (i n : Nat) :=
  (TCS178.subsets (diagrams B P i n)).map (Bag.mk (h := B.h))

theorem bags_ok {B : Limits} {P : List M} (yes : ∀ s, s ∈ P)
    (i n) (f : Bag M B.h) (h : ∀ t, f.mem t → B.fits i n t) : f ∈ bags B P i n :=
  List.mem_map.mpr ⟨f.mem,TCS178.subsetsComplete _ _ (fun t u => diagrams_ok yes i n t (h t u)),rfl⟩

end Pool

namespace Limits.Stage
variable {M X : Type} [TCS178.Sem M] [TCS178.Sem X] {B : Limits} {k : Nat} {α : X → M}
    (S : Stage B k α)
open Pool

theorem periodic {P : List M} (yes : ∀ x, x ∈ P)
    (unused : ∀ i n, B.h < i → B.alphabet i n = 0) :
    TCS178.Periodic (data S.laws) := by
  apply TCS178.finiteVectors
  intro n
  let empty : Bag M B.h := ⟨fun _ => False⟩
  refine ⟨functions empty (fun i => bags B P i (n i)) (List.range (B.h+1)),?_⟩
  intro x f hf
  have h (i t) (m : (f i).mem t) := (true_label S.laws hf i t m).1
  apply functions_ok _ _ _ _ List.nodup_range (fun i _ => bags_ok yes _ _ _ (h i))
  intro i outside
  have big := Nat.le_of_not_lt (fun e => outside (List.mem_range.mpr e))
  apply Bag.ext
  intro t
  refine ⟨fun m => ?_,fun w => False.elim w⟩
  obtain ⟨b,r⟩ := h i t m
  cases t
  rw [Rose.All] at r
  rw [Shape.slots,cap,unused i _ big,Nat.mul_zero] at b
  exact False.elim (by omega)
#print axioms periodic
end Limits.Stage
end Direct
