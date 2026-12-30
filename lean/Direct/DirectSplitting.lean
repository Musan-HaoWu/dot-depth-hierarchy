import DirectQuotient
import DirectVisits
namespace Direct.Limits
open Shape Classical
set_option autoImplicit false
variable {M W A : Type} [TCS178.Sem M] [TCS178.Sem W] {B : Limits}

noncomputable def tally {X : Type} (xs : List X) (p : X → Prop) :=
  (xs.filter (fun x => decide (p x))).length

theorem tallies {X : Type} (xs : List X) {p q : X → Prop} (step : ∀ x, p x → q x) :
    tally xs p ≤ tally xs q ∧
      (tally xs q ≤ tally xs p → ∀ x ∈ xs, q x → p x) := by
  induction xs with
  | nil => simp [tally]
  | cons a xs ih =>
    have f (p : X → Prop) : tally (a::xs) p = tally xs p + if p a then 1 else 0 := by
      by_cases r : p a <;> simp [tally,r]
    rw [f,f]
    by_cases u : p a
    · rw [if_pos u,if_pos (step a u)]
      exact ⟨by omega,fun l x m h => by
        rcases List.mem_cons.mp m with e|e
        · subst x; exact u
        · exact ih.2 (by omega) x e h⟩
    rw [if_neg u]
    by_cases v : q a
    · rw [if_pos v]
      exact ⟨by omega,fun l => False.elim (by omega)⟩
    rw [if_neg v]
    refine ⟨by omega,?_⟩
    intro l x m h
    rcases List.mem_cons.mp m with e|e
    · subst x; contradiction
    · exact ih.2 (by omega) x e h

namespace System
variable {S : System M W}
structure Cuts (S : System M W) (h : Nat) (A : Type) where
  depth : ∀ k, 1 ≤ k → h ≤ (S.seq k).ord.depth
  cat : ∀ k u v, (S.seq k).eval (u*v) = (S.seq k).eval u * (S.seq k).eval v
  words : ∀ k, TCS178.Words A (S.seq k).U
  word_proj : ∀ k m, 1 ≤ k → k ≤ m → ∀ w, S.proj k m ((words m).val w) = (words k).val w
  fiber : ∀ k, 1 ≤ k → ∀ x y w, (words (k+1)).val w = x*y → ∃ a b, w = a++b ∧
    S.proj k (k+1) ((words (k+1)).val a) = S.proj k (k+1) x ∧
    S.proj k (k+1) ((words (k+1)).val b) = S.proj k (k+1) y
  cut : ∀ i ∈ low h, ∀ d, 1 < d → ∀ x y w,
    (S.seq d).ord.le i ((S.seq d).eval (x*y)) ((S.seq d).eval w) →
    ∃ u v, u*v = w ∧
      (S.seq (d-1)).ord.le i ((S.seq (d-1)).eval x) ((S.seq (d-1)).eval u) ∧
      (S.seq (d-1)).ord.le i ((S.seq (d-1)).eval y) ((S.seq (d-1)).eval v)

namespace Cuts
variable (b : B.Exact M) (C : Cuts S B.h A)

include C in
/-- Recover a common cut at k from the cut-pair data at k+1.
The representative and its two factors are still evaluated at m. -/
theorem fiberAt {k m : Nat} (hk : 1 ≤ k) (km : k < m)
    (x y : (S.seq m).U) (w) (e : (C.words m).val w = x*y) :
    ∃ a b, w = a++b ∧ S.proj k m ((C.words m).val a) = S.proj k m x ∧
      S.proj k m ((C.words m).val b) = S.proj k m y := by
  have atNext := C.word_proj (k+1) m (by omega) km w
  rw [e,S.mul _ _ (by omega) km] at atNext
  obtain ⟨a,b,h,p,q⟩ := C.fiber k hk _ _ w atNext.symm
  have comp (z : (S.seq m).U) :
      S.proj k (k+1) (S.proj (k+1) m z) = S.proj k m z := by
    obtain ⟨u,rfl⟩ := (C.words m).onto z
    rw [C.word_proj _ _ (by omega) km,C.word_proj _ _ hk (by omega),
        C.word_proj _ _ hk (by omega)]
  rw [C.word_proj _ _ hk (by omega),comp] at p q
  exact ⟨a,b,h,(C.word_proj _ _ hk (by omega) _).trans p,
    (C.word_proj _ _ hk (by omega) _).trans q⟩

include b C in
/-- Lemma 6.2. First split one representative at m, then project both witnesses to k. -/
theorem jointSplitAt {k m : Nat} (hk : 1 ≤ k) (km : k < m)
    (x y : (S.seq m).U) {n f}
    (h : Joint ((S.seq m).level B m).stage.laws n (x*y) f) :
    ∃ l r, Joint ((S.seq k).level B k).stage.laws n (S.proj k m x) l ∧
       Joint ((S.seq k).level B k).stage.laws n (S.proj k m y) r ∧
       TCS178.Below f (TCS178.Times l r) := by
  let D := S.levels b
  exact Stage.splitJoint D.all D.unused (D.tower k m hk (by omega))
    (C.words m) x y (C.fiberAt hk km x y) h

include C in
theorem slot (i) (hi : i ∈ low B.h) (n q) (pos : 1 ≤ q) (nq : n ≤ q+1)
    (u v) (l : Letter M) (ok : B.legal B.h i n l)
    (e : ((S.levels b).view i).sup (q+1) (u*v) l) :
    ∃ a z, Letter.mul B.h a z l ∧ ((S.levels b).view i).sup q u a ∧
      ((S.levels b).view i).sup q v z := by
  let D := S.levels b
  have high := ((D.seq (q+1)).fixed i hi _ _ ok _).mp e.2
  have mul : (D.seq (q+1)).eval (u*v) = (D.seq (q+1)).eval u * (D.seq (q+1)).eval v :=
    C.cat _ _ _
  rw [mul] at high
  obtain ⟨a,z,r,p,t⟩ := Stage.splitSlot
    (D.tower q (q+1) pos (by omega)) _ _
    (fun h => C.jointSplitAt b pos (Nat.lt_succ_self q) _ _ h) nq ok high
  obtain ⟨la,lz⟩ := B.legalShape _ i n r
  rw [D.comm q (q+1) pos (by omega)] at p t
  exact ⟨a,z,r,⟨⟨n,la.mpr ok⟩,((D.seq q).fixed i hi n a (la.mpr ok) _).mpr p⟩,
      ⟨n,lz.mpr ok⟩,((D.seq q).fixed i hi n z (lz.mpr ok) _).mpr t⟩

noncomputable def passes (i) (hi : i ∈ low B.h) (n q : Nat) (pos : 1 ≤ q) (nq : n ≤ q+1) :
    Visits ((S.levels b).view i) (Letter.mul B.h) (B.legal B.h i n) where
  q := q
  pos := pos
  rank x := tally (S.seq (q+1)).points
    (fun z => (S.seq (q+1)).ord.le i z ((S.seq (q+1)).eval x))
  bound := (S.seq (q+1)).points.length
  max _ := List.length_filter_le .. 
  positive x := by
    apply List.length_pos_of_mem
    exact List.mem_filter.mpr ⟨(S.seq (q+1)).complete _,
      decide_eq_true ((S.seq (q+1)).ord.refl i ((S.seq (q+1)).eval x))⟩
  back x y e p := (S.view_le b i _ y x).mpr
    ((tallies _ (fun z a =>
      (S.seq (q+1)).ord.trans _ z _ _ a ((S.view_le b i _ x y).mp e))).2 p _
      ((S.seq (q+1)).complete _) ((S.seq (q+1)).ord.refl _ _))
  cut d x y w big e := by
    obtain ⟨u,v,rfl,g,l⟩ := C.cut i hi d (by omega) x y w ((S.view_le b _ _ _ _).mp e)
    exact ⟨u,v,rfl,(S.view_le b _ _ _ _).mpr g,(S.view_le b _ _ _ _).mpr l⟩
  down := fun _ _ _ _ l e => (S.levels b).lowerSup i _ _ (by omega) e _ _
  split := C.slot b i hi n q pos nq
end Cuts
end System
end Direct.Limits
