import TCS178

/-!
# Descending chains of principal two-sided ideals

All we need from the carrier is an enumeration and a right identity.
For a monoid, `Divides f g` says exactly that BgB is contained in BfB.
Every strictly decreasing step in `Chain` is between idempotents.
-/
namespace TCS178.TwoSided
open Sem Classical
set_option autoImplicit false

variable {B : Type} [OrdSem B] {e f g : B} {n : Nat}

def Divides (f g : B) : Prop := ∃ a b, g = (a*f)*b

theorem Divides.chain (a : Divides e f) (b : Divides f g) : Divides e g := by
  obtain ⟨x,y,rfl⟩ := a
  obtain ⟨u,v,rfl⟩ := b
  exact ⟨u*x,y*v,by simp only [assoc]⟩

theorem Divides.pre (a : Divides e f) (x : B) : Divides e (x*f) := by
  obtain ⟨u,v,rfl⟩ := a
  exact ⟨x*u,v,by simp only [assoc]⟩

theorem Divides.post (a : Divides e f) (x : B) : Divides e (f*x) := by
  obtain ⟨u,v,rfl⟩ := a
  exact ⟨u,v*x,assoc _ _ _⟩

theorem self (h : Idem f) : Divides f f :=
  ⟨f,f,by rw [show f*f=f from h,h]⟩

/-- Absorption by a different idempotent forces strict ideal descent. -/
theorem descent (P : Palette B) (hg : Idem g) (fg : f*g=g) (gf : g*f=g)
    (ne : f ≠ g) : Divides f g ∧ ¬Divides g f := by
  refine ⟨⟨g,g,by rw [gf];exact hg.symm⟩,?_⟩
  rintro ⟨a,b,h⟩
  have fall := rankRise P hg fg gf ne
  have l := (rankMul P a g).2
  have r := (rankMul P (a*g) b).1
  rw [← h] at r
  omega

inductive Chain : Nat → B → Prop where
  | start {e : B} : Idem e → Chain 0 e
  | step {n : Nat} {e f : B} : Chain n e → Divides e f → ¬Divides f e → Idem f → Chain (n+1) f

theorem Chain.last (c : Chain n f) : Idem f := by
  cases c with
  | start h => exact h
  | step _ _ _ h => exact h

variable (P : Palette B)

noncomputable def ideal (f : B) := P.pool.filter (fun x => decide (Divides f x))

theorem mem (f g : B) : g ∈ ideal P f ↔ Divides f g := by
  simp [ideal,P.complete]

theorem Chain.count (c : Chain n f) : n + (ideal P f).length ≤ P.pool.length := by
  induction c with
  | start => simp only [Nat.zero_add]; exact List.length_filter_le _ _
  | @step i x y a b d _ ih =>
    have nodup : (x :: ideal P y).Nodup := List.nodup_cons.mpr
      ⟨fun m => d ((mem P y x).mp m), P.unique.sublist List.filter_sublist⟩
    have le : x :: ideal P y ⊆ ideal P x := by
      intro z m
      rcases List.mem_cons.mp m with rfl|u
      · exact (mem P _ _).mpr (self a.last)
      · exact (mem P _ _).mpr (b.chain ((mem P _ _).mp u))
    have l := nodup.length_le_of_subset le
    rw [List.length_cons] at l
    omega

private theorem greatest (R : Nat → Prop) (z : R 0) (k : Nat) (b : ∀ i, R i → i ≤ k) :
    ∃ t, R t ∧ ∀ i, R i → i ≤ t := by
  induction k with
  | zero => exact ⟨0,z,b⟩
  | succ k ih =>
    by_cases h : R (k+1)
    · exact ⟨_,h,b⟩
    refine ih fun i a => ?_
    have := b i a
    have u : i ≠ k+1 := by rintro rfl; exact h a
    omega

def Reaches (f : B) (n : Nat) := n=0 ∨ ∃ e, Chain n e ∧ Divides e f

include P in
theorem heightSpec : ∃ t, (∃ e : B, Chain t e) ∧ ∀ i, (∃ e : B, Chain i e) → i ≤ t := by
  refine greatest _ ⟨P.one,.start (P.unit _)⟩ P.pool.length ?_
  rintro i ⟨e,c⟩
  exact Nat.le_trans (Nat.le_add_right _ _) (c.count P)

include P in
theorem scoreSpec (f : B) : ∃ t, Reaches f t ∧ ∀ i, Reaches f i → i ≤ t := by
  apply greatest _ (.inl rfl) P.pool.length
  rintro i (rfl|⟨e,c,_⟩)
  · exact Nat.zero_le _
  exact Nat.le_trans (Nat.le_add_right _ _) (c.count P)

noncomputable def height := (heightSpec P).choose
noncomputable def score (f : B) := (scoreSpec P f).choose

theorem height_exact : (∃ e : B, Chain (height P) e) ∧ ∀ i (e : B), Chain i e → i ≤ height P :=
  ⟨(heightSpec P).choose_spec.1,fun i e c => (heightSpec P).choose_spec.2 i ⟨e,c⟩⟩

theorem bound (f : B) : score P f ≤ height P := by
  have a : Reaches f (score P f) := (scoreSpec P f).choose_spec.1
  rcases a with h|⟨e,c,_⟩
  · rw [h];exact Nat.zero_le _
  exact (height_exact P).2 _ _ c

theorem finite : height P ≤ P.pool.length := by
  obtain ⟨_,a⟩ := (height_exact P).1
  exact Nat.le_trans (Nat.le_add_right _ _) (a.count P)

theorem mul (x y : B) : score P x ≤ score P (x*y) ∧ score P y ≤ score P (x*y) := by
  constructor
  · apply (scoreSpec P (x*y)).choose_spec.2
    rcases (scoreSpec P x).choose_spec.1 with h|⟨e,c,d⟩
    · exact .inl h
    exact .inr ⟨e,c,d.post y⟩
  · apply (scoreSpec P (x*y)).choose_spec.2
    rcases (scoreSpec P y).choose_spec.1 with h|⟨e,c,d⟩
    · exact .inl h
    exact .inr ⟨e,c,d.pre x⟩

theorem rise (hf : Idem f) (hg : Idem g) (fg : f*g=g) (gf : g*f=g)
    (ne : f ≠ g) : score P f < score P g := by
  obtain ⟨p,q⟩ := descent P hg fg gf ne
  obtain ⟨e,c,d⟩ : ∃ e, Chain (score P f) e ∧ Divides e f := by
    rcases (scoreSpec P f).choose_spec.1 with h|j
    · change score P f = 0 at h
      rw [h]; exact ⟨f,.start hf,self hf⟩
    exact j
  apply (scoreSpec P g).choose_spec.2 (score P f+1)
  exact .inr ⟨g,.step c (d.chain p) (fun u => q (u.chain d)) hg,self hg⟩

#print axioms descent
#print axioms height_exact
#print axioms rise
end TCS178.TwoSided
