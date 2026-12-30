import DirectFrame
namespace Direct
set_option autoImplicit false
open Shape
variable {X M L : Type}

/-- Exactly the same outer nodes. Only letters may be copied. -/
inductive Aligned (r : L → L → Prop) : Diagram L → Diagram L → Prop where
  | leaf {a b} : Copy r a b → Aligned r (.node a []) (.node b [])
  | cons {a b as' bs u v} : Aligned r (.node a as') (.node b bs) → Aligned r u v →
      Aligned r (.node a (u::as')) (.node b (v::bs))

theorem Aligned.maps {r : L → L → Prop} {u v : Diagram L} (h : Aligned r u v) :
    Maps (Copy r) u v := by
  have step : Copy r u.root v.root ∧
      ∀ t ∈ u.sons, ∃ w ∈ v.sons, Maps (Copy r) t w := by
    induction h with
    | leaf g => exact ⟨g,by simp [Rose.sons]⟩
    | @cons a b as' bs x y _ _ ih jh =>
      refine ⟨ih.1,?_⟩
      simp only [Rose.sons,List.forall_mem_cons]
      constructor
      · refine ⟨_,List.mem_cons_self,?_⟩
        cases x; cases y
        apply Maps.root jh.1
        intro t ht
        obtain ⟨w,m,f⟩ := jh.2 t ht
        exact .dive m f
      · intro t ht
        obtain ⟨w,m,f⟩ := ih.2 t ht
        exact ⟨w,List.mem_cons_of_mem _ m,f⟩
  cases u; cases v
  apply Maps.root step.1
  intro t m
  obtain ⟨w,m',h'⟩ := step.2 t m
  exact .dive m' h'

namespace Limits
variable {B : Limits}
structure Space (B : Limits) (V : Nat → View X (Letter M)) (k r : Nat) where
  pool : List X
  size : 2^pool.length ≤ r
  full : ∀ i ∈ low B.h, ∀ y, ∃ z ∈ pool, (V i).Eqv k z y
  alphabet : Nat → Nat → List (Letter M)
  exactList : ∀ i ∈ low B.h, ∀ n l, l ∈ alphabet i n ↔ B.legal B.h i n l
  bound : ∀ i ∈ low B.h, ∀ n, (alphabet i n).length ≤ B.alphabet i n
  nonempty : ∀ i ∈ low B.h, ∀ n x, ∃ l ∈ alphabet i n, (V i).sup k x l

def Top (B : Limits) (V : Nat → View X (Letter M)) (k i n : Nat) (x : X) (u : Dia M) :=
  B.fits i n u ∧ (V i).Real k x u ∧
    ∀ d : Dia M, d.All (Every (B.legal B.h i n)) → (V i).Real k x d →
      Maps (Copy Eq) d u

variable {k r : Nat} {V : Nat → View X (Letter M)}
theorem Space.canonical (C : Space B V k r) (i) (hi : i ∈ low B.h)
    (n) (rn : r ≤ n+1) (x) : ∃ t, Top B V k i n x t ∧
      (V i).Outer k (C.alphabet i n) ((V i).spine k C.pool) x t := by
  obtain ⟨t,b,w,f,outer⟩ := (V i).unfoldTree k (C.alphabet i n) (C.nonempty i hi n) C.pool
    (C.full i hi) x
  have bd : slots t ≤ B.cap i n := Nat.le_trans b.1
    (Nat.mul_le_mul (Nat.le_trans C.size rn) (C.bound _ hi _))
  refine ⟨t,⟨⟨bd,all_imp _ b.2 (fun _ e => ⟨e.1,fun l m =>
    (C.exactList _ hi _ l).mp (e.2 _ m)⟩)⟩,w,?_⟩,outer⟩
  exact fun d g => f d (all_imp _ g (fun _ e l m => (C.exactList _ hi _ l).mpr (e _ m)))

theorem Space.unbounded (C : Space B V k r) (i) (hi : i ∈ low B.h)
    (n) (rn : r ≤ n+1) (x) : ∃ t, Top B V k i n x t := by
  obtain ⟨t,g,_⟩ := C.canonical i hi n rn x
  exact ⟨t,g⟩

theorem Top.wide {i n x u} (h : Top B V k i n x u) {t : Dia M}
    (g : t.All (Every (B.legal B.h i n))) (w : (V i).Real k x t) :
    into B.h id t u := by
  apply mapsTree (mapsList (P := B.legal B.h i n) ?_) _ _ g (h.2.2 t g w)
  intro a b e l
  subst b
  exact fixLetter _ _ (fun _ _ => rfl) e

open Classical in
theorem Space.align (C : Space B V k r) {i n} (hi : i ∈ low B.h)
    (rep : ∀ z a, B.legal B.h i (n+1) a → (V i).sup k z a →
      ∃ b, B.legal B.h i n b ∧ (V i).sup k z b ∧ Letter.cmp (min · n) B.h a b)
    {xs x u v}
    (big : (V i).Outer k (C.alphabet i (n+1)) xs x u)
    (small : (V i).Outer k (C.alphabet i n) xs x v) :
    Aligned (Letter.cmp (min · n) B.h) u v := by
  induction xs generalizing x u v with
  | nil =>
    rw [View.Outer] at big small
    subst u; subst v
    apply Aligned.leaf
    intro a m
    obtain ⟨ma,h⟩ := List.mem_filter.mp m
    obtain ⟨z,e,sup⟩ := of_decide_eq_true h
    obtain ⟨b,l,q,g⟩ := rep z a ((C.exactList i hi _ a).mp ma) sup
    exact ⟨b,List.mem_filter.mpr ⟨(C.exactList i hi _ b).mpr l,
      decide_eq_true ⟨z,e,q⟩⟩,g⟩
  | cons y ys ih =>
    rw [View.Outer] at big small
    by_cases e : (V i).Prec k x y
    · rw [if_pos e] at big small
      obtain ⟨a,as',p,rfl,h,g⟩ := big
      obtain ⟨b,bs,q,rfl,h',g'⟩ := small
      exact .cons (ih h h') (ih g g')
    · rw [if_neg e] at big small
      exact ih big small

#print axioms Space.unbounded
end Limits
end Direct
