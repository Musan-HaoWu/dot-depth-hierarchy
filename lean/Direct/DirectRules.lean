import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Submonoid.Membership
import Mathlib.Data.Set.Card
import Mathlib.Algebra.Group.Idempotent
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Choose

/-!
# Linear height for factorization forests

We use the upper J-classes as in Kufleitner, *A Proof of the Factorization
Forest Theorem* (2007). Within one class a cut records a prefix and the
principal right ideal of the next factor. Encoding these pairs back into the
class avoids any assumption on the sizes of Green's H-classes.
-/
namespace Direct.Colour
open Set
set_option autoImplicit false
variable {C X : Type} [Monoid C] [Monoid X]

def height (N : ℕ) := 3 * N

/-- A bound on height, with leaf height zero. There is no empty leaf.
The ordered product is taken in the free monoid when building a tree. -/
inductive Factor (col : X →* C) (s : Set X) : Nat → X → Prop where
  | leaf {h x} : x ∈ s → Factor col s h x
  | two {h x y} : Factor col s h x → Factor col s h y → Factor col s (h+1) (x*y)
  | copies {h e} (l : List X) : 3 ≤ l.length → e*e = e →
      (∀ a ∈ l, col a = e) → (∀ a ∈ l, Factor col s h a) → Factor col s (h+1) l.prod

variable {col : X →* C} {s : Set X}

theorem Factor.grow {h n x} (e : Factor col s h x) (le : h ≤ n) : Factor col s n x := by
  induction e generalizing n with
  | leaf m => exact .leaf m
  | two _ _ ih jh =>
    cases n with
    | zero => omega
    | succ n => exact .two (ih (by omega)) (jh (by omega))
  | copies l big idm p _ ih =>
    cases n with
    | zero => omega
    | succ n => exact .copies l big idm p (fun x m => ih x m (by omega))

namespace Green

def Above (w x : C) : Prop := ∃ a b, w = a * x * b

theorem self (w : C) : Above w w := ⟨1,1,by simp⟩

theorem Above.trans {u v w : C} (h : Above u v) (g : Above v w) : Above u w := by
  obtain ⟨a,b,rfl⟩ := h
  obtain ⟨c,d,rfl⟩ := g
  exact ⟨a*c,d*b,by simp only [mul_assoc]⟩

def band (w : C) : Set C := {x | Above w x ∧ Above x w}
def right (x : C) : Set C := {y | ∃ b, y = x*b}
def left (x : C) : Set C := {y | ∃ a, y = a*x}

theorem memR (x : C) : x ∈ right x := ⟨1,(mul_one _).symm⟩

theorem sameR {x y : C} (u : x ∈ right y) (v : y ∈ right x) : right x = right y := by
  suffices h : ∀ a b : C, a ∈ right b → right a ⊆ right b from
    Set.Subset.antisymm (h _ _ u) (h _ _ v)
  rintro a b ⟨t,rfl⟩ _ ⟨z,rfl⟩
  exact ⟨t*z,mul_assoc _ _ _⟩

section
variable [Finite C]

/-- Stability of the principal right ideal on a J-class. -/
theorem stableR {x y : C} (h : Above x (x*y)) : right (x*y) = right x := by
  refine eq_of_subset_of_ncard_le ?_ ?_
  · rintro _ ⟨t,rfl⟩
    exact ⟨y*t,mul_assoc _ _ _⟩
  obtain ⟨a,b,h⟩ := h
  refine Nat.le_trans (ncard_le_ncard (t := (a * ·) '' right (x*y)) ?_) ncard_image_le
  rintro _ ⟨t,rfl⟩
  exact ⟨x*y*(b*t),⟨_,rfl⟩,by dsimp; rw [← mul_assoc a,← mul_assoc (a * (x*y)),h.symm]⟩

theorem stableL {x y : C} (h : Above y (x*y)) : ∃ b, y = b*(x*y) := by
  suffices e : left (x*y) = left y from
    show y ∈ left (x*y) by rw [e]; exact ⟨1,(one_mul _).symm⟩
  refine eq_of_subset_of_ncard_le ?_ ?_
  · rintro _ ⟨t,rfl⟩
    exact ⟨t*x,(mul_assoc _ _ _).symm⟩
  obtain ⟨a,b,h⟩ := h
  refine Nat.le_trans (ncard_le_ncard (t := (· * b) '' left (x*y)) ?_) ncard_image_le
  rintro _ ⟨t,rfl⟩
  exact ⟨t*a*(x*y),⟨_,rfl⟩,by dsimp; rw [mul_assoc t a,mul_assoc t,h.symm]⟩

abbrev Cut (C : Type) := C × Set C

/-- Each admissible ideal contains a representative t*w left-equivalent to w. -/
def seats (w : C) : Set (Cut C) :=
  {p | right p.1 = right w ∧ ∃ t, right (t*w) = p.2 ∧ ∃ b, b*(t*w) = w}

/-- One choice of representative per ideal. Both coordinates of the cut
can be recovered from t*p by first reading its right ideal. -/
theorem seat_count (w : C) : (seats w).ncard ≤ (band w).ncard := by
  classical
  have pick (A : Set C) : ∃ t : C, (∃ a, right (a*w) = A ∧ ∃ b, b*(a*w) = w) →
      right (t*w) = A ∧ ∃ b, b*(t*w) = w := by
    by_cases h : ∃ a, right (a*w) = A ∧ ∃ b, b*(a*w) = w
    · exact ⟨_,fun _ => h.choose_spec⟩
    exact ⟨1,fun e => (h e).elim⟩
  choose t ht using pick
  let code (p : Cut C) := t p.2 * p.1
  have facts (p : Cut C) (hp : p ∈ seats w) :
      right (code p) = p.2 ∧ code p ∈ band w := by
    obtain ⟨e,f⟩ := hp
    obtain ⟨d,b,hb⟩ := ht p.2 f
    obtain ⟨r,hr⟩ : p.1 ∈ right w := e ▸ memR p.1
    obtain ⟨u,hu⟩ : w ∈ right p.1 := e.symm ▸ memR w
    have a : code p = t p.2 * w * r := by unfold code; rw [hr,mul_assoc]
    have b' : t p.2 * w = code p * u := by unfold code; rw [mul_assoc,← hu]
    exact ⟨(sameR ⟨_,a⟩ ⟨_,b'⟩).trans d,⟨b,u,by rw [mul_assoc,← b',hb]⟩,⟨_,_,a⟩⟩
  refine ncard_le_ncard_of_injOn code (fun p hp => (facts _ hp).2) ?_
  intro p hp q hq eq
  have d := ((facts _ hp).1.symm.trans (congrArg right eq)).trans (facts _ hq).1
  obtain ⟨b,hb⟩ := (ht p.2 hp.2).2
  have undo (a : Cut C) (ha : a ∈ seats w) (e : a.2 = p.2) : b * code a = a.1 := by
    obtain ⟨r,hr⟩ : a.1 ∈ right w := ha.1 ▸ memR a.1
    unfold code
    rw [e,hr,← mul_assoc (t p.2),← mul_assoc b,hb]
  exact Prod.ext (by rw [← undo p hp rfl,eq,undo q hq d.symm]) d

end

/-- Following a path preserves the prefix product and the starting right ideal.
The last field says that the path product is left-divisible by the final prefix. -/
structure Segment (p q : Cut C) (x : C) : Prop where
  advance : p.1 * x = q.1
  back : ∃ u, p.1 = q.1*u
  ideal : right x = p.2
  recover : ∃ b, x = b*q.1

variable {p q r : Cut C} {x y : X} {n : ℕ} {I : Set (Cut C)}

theorem Segment.join {a b : C} (f : Segment p q a) (g : Segment q r b) :
    Segment p r (a*b) := by
  obtain ⟨u,hu⟩ := f.back
  obtain ⟨v,hv⟩ := g.back
  obtain ⟨t,ht⟩ := f.recover
  have hb : a*b = t*r.1 := by rw [ht,mul_assoc,g.advance]
  refine ⟨by rw [← mul_assoc,f.advance,g.advance],⟨v*u,by rw [hu,hv,mul_assoc]⟩,
    Eq.trans (sameR ⟨b,rfl⟩ ⟨v,?_⟩) f.ideal,⟨t,hb⟩⟩
  rw [hb,mul_assoc,← hv,← ht]

theorem Segment.loops {a b : C} (f : Segment p p a) (g : Segment p p b) :
    a*a = a ∧ a = b := by
  obtain ⟨t,h⟩ := f.recover
  have e : a*a = a := by calc
    a*a = t*p.1*a := congrArg (· * a) h
    _ = a := by rw [mul_assoc,f.advance,← h]
  obtain ⟨u,hu⟩ : b ∈ right a := by rw [f.ideal,← g.ideal]; exact memR b
  exact ⟨e,by calc
    a = t*p.1 := h
    _ = t*p.1*b := by rw [mul_assoc,g.advance]
    _ = b := by rw [← h,hu,← mul_assoc,e]⟩

/-- Only the terminal cut, which is never internal, pays for the residual tail. -/
noncomputable def extra (q : Cut C) : ℕ := by
  classical
  exact if q.2 = ∅ then 1 else 0

theorem internal {w : C} (h : p ∈ seats w) : extra p = 0 := by
  obtain ⟨_,t,e,_⟩ := h
  have ne : p.2 ≠ ∅ := by rw [← e]; exact Set.nonempty_iff_ne_empty.mp ⟨_,memR _⟩
  simp [extra,ne]

inductive Walk (col : X →* C) (s : Set X) (n : ℕ) (I : Set (Cut C)) (p : Cut C) :
    Cut C → X → Prop where
  | step {q : Cut C} {x : X} : Segment p q (col x) → Factor col s (n + extra q) x → Walk col s n I p q x
  | snoc {q r : Cut C} {x y : X} : Walk col s n I p q x → q ∈ I → Segment q r (col y) →
      Factor col s (n + extra r) y → Walk col s n I p r (x*y)

theorem Walk.info (h : Walk col s n I p q x) : Segment p q (col x) := by
  induction h with
  | step a _ => exact a
  | snoc _ _ b _ ih => rw [map_mul]; exact ih.join b

/-- Remove the visits to a specified cut, keeping the ordered list of returns. -/
theorem Walk.split (h : Walk col s n (insert r I) p q x) :
    Walk col s n I p q x ∨
    ∃ (a : X) (l : List X) (d : X), Walk col s n I p r a ∧ (∀ b ∈ l, Walk col s n I r r b) ∧
      Walk col s n I r q d ∧ a * List.prod l * d = x := by
  induction h with
  | step f g => exact .inl (.step f g)
  | @snoc u v t z _ m f g ih =>
    rcases mem_insert_iff.mp m with eq|m
    · subst u
      right
      rcases ih with h|⟨a,l,d,ha,hl,hd,rfl⟩
      · exact ⟨t,[],z,h,by simp,.step f g,by simp⟩
      refine ⟨a,l ++ [d],z,ha,?_,.step f g,by simp only [List.prod_append,List.prod_singleton,mul_assoc]⟩
      intro b hb
      rcases List.mem_append.mp hb with k|k
      · exact hl _ k
      · rwa [List.mem_singleton.mp k]
    · rcases ih with h|⟨a,l,d,ha,hl,hd,rfl⟩
      · exact .inl (.snoc h m f g)
      exact .inr ⟨a,l,d*z,ha,hl,.snoc hd m f g,(mul_assoc _ _ _).symm⟩

/-- A nonempty list of returns uses at most one layer. -/
theorem returns {l : List X} (ne : l ≠ [])
    (path : ∀ b ∈ l, Walk col s n I r r b)
    {k : ℕ} (small : ∀ b ∈ l, Factor col s k b) : Factor col s (k+1) l.prod := by
  match l with
  | [] => contradiction
  | [a] => rw [List.prod_singleton]; exact (small a (by simp)).grow (by omega)
  | [a,b] =>
    rw [List.prod_cons,List.prod_singleton]
    exact .two (small a (by simp)) (small b (by simp))
  | a::b::c::l =>
    have f := (path a List.mem_cons_self).info
    exact .copies _ (by simp) (f.loops f).1
      (fun z m => ((path z m).info.loops f).2) small

/-- Eliminate one internal cut at a time. The end surcharge only follows
the last branch. -/
theorem Walk.bound {w : C} (valid : I ⊆ seats w) (fin : I.Finite)
    (h : Walk col s n I p q x) : Factor col s (n + 3*I.ncard + extra q) x := by
  induction I, fin using Set.Finite.induction_on generalizing p q x with
  | empty =>
    cases h with
    | step _ g => simpa using g
    | snoc _ m => exact False.elim m
  | @insert r I hr fi ih =>
    have er := internal (valid (mem_insert r I))
    have less := fun {p q : Cut C} {x : X} (e : Walk col s n I p q x) =>
      ih (fun _ m => valid (mem_insert_of_mem _ m)) e
    rw [ncard_insert_of_notMem hr fi]
    rcases h.split with e|⟨a,l,d,ha,hl,hd,rfl⟩
    · exact (less e).grow (by omega)
    have fa := less ha
    have fd := less hd
    rw [er] at fa
    by_cases emp : l = []
    · rw [emp,List.prod_nil,mul_one]
      exact (Factor.two (fa.grow (Nat.le_add_right _ (extra q))) fd).grow (by omega)
    have mid := returns (k := n+3*I.ncard) emp hl (fun z m => (less (hl z m)).grow (by omega))
    have am := Factor.two (fa.grow (by omega)) mid
    exact (Factor.two (h := n+3*I.ncard+2+extra q) (am.grow (by omega))
      (fd.grow (by omega))).grow (by omega)

/-- At the initial cut there is no prefix to attach. Its returns cost one
level, and attaching the final part costs one more. This also pays for the
extra level of the last edge. -/
theorem Walk.start {w : C} (hp : p ∈ seats w) (eq : extra q = 1)
    (h : Walk col s (n+1) (seats w) p q x) [Finite C] :
    Factor col s (n + 3*(band w).ncard) x := by
  classical
  let S := seats w
  let J := S \ {p}
  have hp' : p ∈ S := hp
  have pos := (ncard_pos (s := S)).2 ⟨p,hp'⟩
  have c : S.ncard ≤ (band w).ncard := seat_count w
  have card : J.ncard = S.ncard - 1 := ncard_sdiff_singleton_of_mem hp'
  have sub : J ⊆ seats w := fun _ m => m.1
  have ep := internal hp
  have e : seats w = insert p J := by
    ext a
    by_cases b : a = p
    · subst a; exact iff_of_true hp (mem_insert _ _)
    simp [J,S,b]
  rw [e] at h
  rcases h.split with a|⟨a,l,d,ha,hl,hd,rfl⟩
  · exact (a.bound sub (toFinite _)).grow (by omega)
  have loops : ∀ z ∈ a::l, Walk col s (n+1) J p p z := by
    intro z hz
    rcases List.mem_cons.mp hz with g|g
    · rwa [g]
    exact hl z g
  have fa := returns (k := n+1+3*J.ncard) (List.cons_ne_nil a l) loops
    (fun z m => ((loops z m).bound sub (toFinite _)).grow (by omega))
  rw [List.prod_cons] at fa
  exact (Factor.two fa ((hd.bound sub (toFinite _)).grow (by omega))).grow (by omega)

end Green
end Direct.Colour
