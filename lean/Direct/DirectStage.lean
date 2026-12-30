import DirectSupply
namespace Direct.Limits
open Shape
set_option autoImplicit false
variable {M X : Type} [TCS178.Sem M] [TCS178.Sem X] {B : Limits} {k : Nat} {α : X → M}
namespace Stage
variable (S : Stage B k α)

theorem trunc {i d : Nat} {a b : Letter M} (h : B.legal B.h i (d+1) a)
    (u : B.legal B.h i d b) (e : Letter.cmp (min · d) B.h a b)
    (x : X) (p : S.Supply i x b) : S.Supply i x a := by
  intro _ _
  obtain ⟨im,old,f,jf,c⟩ := p d u
  have facts : a.image = b.image ∧ (∀ j, min (a.params j) d = b.params j) ∧
      ∀ j, Copy (into B.h (min · d)) (a.req j) (b.req j) := by
    generalize B.h = t at e ⊢
    cases t with
    | zero => exact False.elim e
    | succ t =>
      rw [Letter.cmp] at e
      refine ⟨e.1,e.2.1,?_⟩
      intro j v hv
      obtain ⟨w,hw,l⟩ := e.2.2 j v hv
      exact ⟨w,hw,into_more _ t l⟩
  obtain ⟨ab,en,cp⟩ := facts
  have step (j) : a.params j = b.params j ∨
      (j ∈ above B.h i ∧ a.params j = b.params j + 1) := by
    have aj := (B.nested _ _ h j).1
    have ej := en j
    by_cases change : a.params j = b.params j
    · exact Or.inl change
    · refine .inr ⟨mem_above.mpr ?_,by omega⟩
      generalize hb : B.h = t at h ⊢
      cases t with
      | zero => exact False.elim h
      | succ t =>
        rw [legal] at h
        have a := (h j).1
        split at a
        · omega
        · omega
  obtain ⟨g,jg,eq⟩ := S.raiseAll _ jf step
  refine ⟨ab.trans im,?_,g,jg,?_⟩
  · intro j v hv
    obtain ⟨w,hw,r⟩ := cp j v hv
    have fv := (B.nested _ _ h j).2 v hv
    have fw := (B.nested _ _ u j).2 w hw
    have aj := (B.nested _ _ h j).1
    have ej := en j
    by_cases le : a.params j ≤ d
    · rw [← ej,Nat.min_eq_left le] at fw
      exact (S.down j _ x v w fv (B.cutSmall _ _ _ le fv r) ⟨fw,old _ _ hw⟩).2
    · rw [show a.params j = d+1 by omega] at fv
      rw [show b.params j = d by omega] at fw
      exact ((data S.laws).liftTrue x j d v ⟨fv,w,⟨fw,old _ _ hw⟩,r⟩).2
  · intro j le v hv
    obtain ⟨w,hw,r⟩ := cp j v hv
    have fv := (B.nested _ _ h j).2 v hv
    have aj := (B.nested _ _ h j).1
    have ej := en j
    have got := c j (by omega) w hw
    by_cases bound : a.params j ≤ d
    · rw [(eq j).1 (by omega)]
      rw [show a.params j = b.params j by omega] at fv
      exact jointDown _ S.down jf j _ _ fv (B.cutSmall _ _ d (by omega) fv r) got
    · rw [(eq j).2 (by omega),show b.params j = d by omega]
      rw [show a.params j = d+1 by omega] at fv
      exact ⟨fv,w,got,r⟩

def nextView (i : Nat) : View X (Letter M) :=
  { S.V i with sup := fun _ x l => S.Supply i x l }

def next : Stage B k α where
  V := S.nextView
  laws := {
    hom := S.laws.hom
    mono := S.laws.mono
    const := S.const
    prod := S.mul
    trunc := fun _ _ _ _ h u e => S.trunc h u e }
  down := by
    rintro i n x t u ht e ⟨hu,r⟩
    refine ⟨ht,(S.nextView i).copy k
      (P := B.legal B.h i n) (Q := B.legal B.h i n) ?_ e
      (all_imp _ ht.2 (fun _ q => q.2)) (all_imp _ hu.2 (fun _ q => q.2)) x r⟩
    exact fun a b ha hb ab y hy _ _ => S.same ha hb ab y hy

/-- No grades are queried at depth zero. Subsequent stages consult exactly
the fragments on strictly higher grades of the preceding stage. -/
def seed (B : Limits) (k : Nat) (α : X → M) (hom : ∀ x y, α (x*y) = α x * α y)
    (V : Nat → View X (Letter M))
    (mon : ∀ i u v w t, (V i).le k u v → (V i).le k w t → (V i).le k (u*w) (v*t)) :
    Stage B k α where
  V i := { V i with sup := fun _ _ _ => True }
  laws := {
    hom := hom
    mono := mon
    const := fun _ _ _ _ => trivial
    prod := fun _ _ _ _ _ _ _ _ _ => trivial
    trunc := fun _ _ _ _ _ _ _ _ _ => trivial }
  down := by
    rintro i n x t u ht _ _
    exact ⟨ht,View.constant _ k x t (all_imp t (allTrue t) (fun _ _ _ _ => trivial))⟩

def build (B : Limits) (k : Nat) (α : X → M) (hom : ∀ x y, α (x*y) = α x * α y)
    (V : Nat → View X (Letter M))
    (mon : ∀ i u v w t, (V i).le k u v → (V i).le k w t → (V i).le k (u*w) (v*t)) :
    Nat → Stage B k α
  | 0 => seed B k α hom V mon
  | d+1 => (build B k α hom V mon d).next
#print axioms build
end Stage
end Direct.Limits
