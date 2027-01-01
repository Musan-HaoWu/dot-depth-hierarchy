import DirectUnit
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
  e : UnitInfo M
  ε : UnitInfo W
  image : S.image ε.one = e.one
  mark : Option A → W
  empty : mark none = ε.one
  letters : ∀ w, Generated (fun u => ∃ a, u = mark a) w
  symbol : ∀ k (o : Option A), (words k).val o.toList = (S.seq k).eval (mark o)
  fiber : ∀ k, 1 ≤ k → ∀ (o : Option A) x y w,
    (words (k+1)).val w = x*(words (k+1)).val o.toList*y →
    ∃ a b, w = Direct.Words.join o a b ∧
      S.proj k (k+1) ((words (k+1)).val a) = S.proj k (k+1) x ∧
      S.proj k (k+1) ((words (k+1)).val b) = S.proj k (k+1) y
  cut : ∀ o, ∀ i ∈ low h, ∀ d, 1 < d → ∀ x y w,
    (S.seq d).ord.le i ((S.seq d).eval (x*mark o*y)) ((S.seq d).eval w) →
    ∃ u v, u*mark o*v = w ∧
      (S.seq (d-1)).ord.le i ((S.seq (d-1)).eval x) ((S.seq (d-1)).eval u) ∧
      (S.seq (d-1)).ord.le i ((S.seq (d-1)).eval y) ((S.seq (d-1)).eval v)

namespace Cuts
variable (b : B.Exact M) (C : Cuts S B.h A)

/-- A missing marker is the empty word. In either case exactly
one projection is used for all requests, including nested ones. -/
theorem slot (o : Option A) (i) (hi : i ∈ low B.h) (n q) (pos : 1 ≤ q) (nq : n ≤ q+1)
    (u v) (l : Letter M) (ok : B.legal B.h i n l)
    (e : ((S.levels b).view i).sup (q+1) (u*C.mark o*v) l) :
    ∃ a z, withMiddle (Letter.mul B.h) (single (S.image (C.mark o)) B.h) a z l ∧
      ((S.levels b).view i).sup q u a ∧ ((S.levels b).view i).sup q v z := by
  let D := S.levels b
  let F := S.seq (q+1)
  have high := ((D.seq (q+1)).fixed i hi _ _ ok _).mp e.2
  have mul : (D.seq (q+1)).eval (u*C.mark o*v) =
      F.eval u * (C.words (q+1)).val o.toList * F.eval v := by
    rw [C.symbol]
    exact (C.cat (q+1) (u*C.mark o) v).trans (congrArg (· * F.eval v) (C.cat _ _ _))
  rw [mul] at high
  obtain ⟨a,z,⟨d,w,c,g,t⟩,p,r⟩ := Stage.splitSlot D.all D.unused
    (D.tower q (q+1) pos (by omega)) (C.words (q+1)) o _ _
    (C.fiber q pos o (F.eval u) (F.eval v)) nq ok high
  have aw := (B.legalShape _ i n t).1.mpr ok
  have la := (B.legalShape _ i n g).1.mpr aw
  have lz := (B.legalShape _ i n t).2.mpr ok
  change (D.seq q).stage.Offered i (D.forget q (q+1) ((D.seq (q+1)).eval u)) a at p
  change (D.seq q).stage.Offered i (D.forget q (q+1) ((D.seq (q+1)).eval v)) z at r
  rw [D.comm q (q+1) pos (by omega)] at p r
  have col : (D.seq (q+1)).img ((C.words (q+1)).val o.toList) = S.image (C.mark o) := by
    exact (congrArg (S.seq (q+1)).ord.img (C.symbol _ _)).trans (S.images _ _)
  rw [col] at c
  exact ⟨a,z,⟨d,w,c,g,t⟩,⟨⟨n,la⟩,((D.seq q).fixed i hi n a la _).mpr p⟩,
      ⟨n,lz⟩,((D.seq q).fixed i hi n z lz _).mpr r⟩

noncomputable def passes (o : Option A) (i) (hi : i ∈ low B.h) (n q : Nat) (pos : 1 ≤ q) (nq : n ≤ q+1) :
    Visits ((S.levels b).view i)
      (withMiddle (Letter.mul B.h) (single (S.image (C.mark o)) B.h)) (B.legal B.h i n) where
  q := q
  pos := pos
  ρ := q+1
  ready := Nat.le_succ _
  join := fun x y => x * C.mark o * y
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
    obtain ⟨u,v,rfl,g,l⟩ := C.cut o i hi d (by omega) x y w ((S.view_le b _ _ _ _).mp e)
    exact ⟨u,v,rfl,(S.view_le b _ _ _ _).mpr g,(S.view_le b _ _ _ _).mpr l⟩
  down := fun _ _ _ _ l e => (S.levels b).lowerSup i _ _ (by omega) e _ _
  split := C.slot b o i hi n q pos nq
end Cuts
end System
end Direct.Limits
