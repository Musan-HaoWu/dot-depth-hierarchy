import DirectWordCode
open LanguageBase.Generation LanguageBase.Generation.Ordinary
open LanguageBase.Generation.Effective
namespace DirectTests.Finite
open Precision Primrec
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z]

abbrev Key := ℕ × ℕ × C × C
abbrev Grid := List Key

/-- The middle component of a cut is empty or consists of one letter. -/
def cuts (A : List C) (R : C → C → Prop) (u v : C) :=
  ∀ p ∈ A.product (A.product A), p.2.1.length ≤ 1 ∧ p.1 ++ (p.2.1 ++ p.2.2) = u →
    ∃ q ∈ A.product A, q.1 ++ (p.2.1 ++ q.2) = v ∧ R p.1 q.1 ∧ R p.2.2 q.2

/-- Row zero records equality of signatures. Row i+1 records the
one-sided comparison of grade i. Both use the same test for cuts. -/
def entry (x : Input) (A : List C) (T : Grid) (i n : ℕ) (u v : C) :=
  let step := fun s t => (i,n-1,s,t) ∈ T
  (i = 0 ∧ ((n = 0 ∧ action x.2.2.1 u v ∧ action x.2.2.2 u v) ∨
    (0 < n ∧ step u v ∧ cuts A step u v ∧ cuts A step v u))) ∨
  (i = 1 ∧ action x.2.2.2 u v) ∨
  (1 < i ∧ (i-1,n,u,v) ∈ T ∧ (i-1,n,v,u) ∈ T ∧ (n = 0 ∨ cuts A step u v))

def keys (h n : ℕ) (A : List C) : Grid :=
  (List.range (h+1)).product ((List.range (n+1)).product (A.product A))

open Classical in
noncomputable def chart (x : Input) (h n : ℕ) (A : List C) (d : ℕ) : Grid :=
  Nat.rec [] (fun _ T => (keys h n A).filter (fun p =>
    decide (entry x A T p.1 p.2.1 p.2.2.1 p.2.2.2))) d

theorem cuts_pr {A : X → List C} {T : X → Grid} {i n : X → ℕ} {u v : X → C}
    (a : Primrec A) (t : Primrec T) (b : Primrec i) (c : Primrec n)
    (f : Primrec u) (g : Primrec v) :
    PrimrecPred fun x => cuts (A x) (fun s r => (i x,n x,s,r) ∈ T x) (u x) (v x) := by
  unfold cuts
  apply prim_all (product_pr a (product_pr a a))
  apply prim_imp
  · have l : Primrec fun z : X × C × C × C => z.2.1 := fst.comp snd
    exact (nat_le.comp (list_length.comp (fst.comp (snd.comp snd))) (const 1)).and
      (Primrec.eq.comp (list_append.comp l
        (list_append.comp (fst.comp (snd.comp snd)) (snd.comp (snd.comp snd)))) (f.comp fst))
  apply prim_some ((product_pr a a).comp fst)
  have old : Primrec fun z : (X × C × C × C) × C × C => z.1.1 := fst.comp fst
  have p := snd.comp (fst : Primrec (fun z : (X × C × C × C) × C × C => z.1))
  refine PrimrecPred.and (Primrec.eq.comp (list_append.comp (fst.comp snd)
    (list_append.comp (fst.comp (snd.comp p)) (snd.comp snd))) (g.comp old)) ?_
  exact (mem_list.comp (pair (b.comp old) (pair (c.comp old) (pair (fst.comp p) (fst.comp snd))))
    (t.comp old)).and (mem_list.comp (pair (b.comp old)
      (pair (c.comp old) (pair (snd.comp (snd.comp p)) (snd.comp snd)))) (t.comp old))

theorem entry_pr {x : X → Input} {A : X → List C} {T : X → Grid} {i n : X → ℕ} {u v : X → C}
    (z : Primrec x) (a : Primrec A) (t : Primrec T) (b : Primrec i) (c : Primrec n)
    (f : Primrec u) (g : Primrec v) :
    PrimrecPred fun w => entry (x w) (A w) (T w) (i w) (n w) (u w) (v w) := by
  unfold entry
  have m := nat_sub.comp b (const 1)
  have l := nat_sub.comp c (const 1)
  have D := snd.comp (snd.comp z)
  have B := action_pr (snd.comp D) f g
  have K := cuts_pr a t b l f g
  apply PrimrecPred.or
  · exact (Primrec.eq.comp b (const 0)).and (((Primrec.eq.comp c (const 0)).and
      ((action_pr (fst.comp D) f g).and B)).or ((nat_lt.comp (const 0) c).and
        ((mem_list.comp (pair b (pair l (pair f g))) t).and (K.and (cuts_pr a t b l g f)))))
  exact ((Primrec.eq.comp b (const 1)).and B).or ((nat_lt.comp (const 1) b).and
    ((mem_list.comp (pair m (pair c (pair f g))) t).and
      ((mem_list.comp (pair m (pair c (pair g f))) t).and
        ((Primrec.eq.comp c (const 0)).or K))))

theorem chart_pr {z : X → Input} {h n : X → ℕ} {A : X → List C} {d : X → ℕ}
    (z' : Primrec z) (b : Primrec h) (c : Primrec n) (a : Primrec A) (e : Primrec d) :
    Primrec fun x => chart (z x) (h x) (n x) (A x) (d x) := by
  classical
  have p : Primrec fun x => keys (h x) (n x) (A x) :=
    product_pr (list_range.comp (nat_add.comp b (const 1)))
      (product_pr (list_range.comp (nat_add.comp c (const 1))) (product_pr a a))
  let f := fun (x : X) (y : ℕ × Grid) => (keys (h x) (n x) (A x)).filter
    (fun r => decide (entry (z x) (A x) y.2 r.1 r.2.1 r.2.2.1 r.2.2.2))
  have q : Primrec₂ f := by
    change Primrec (fun z : X × ℕ × Grid => f z.1 z.2)
    unfold f
    apply prim_filter (p.comp fst)
    exact entry_pr (z'.comp (fst.comp fst)) (a.comp (fst.comp fst)) (snd.comp (snd.comp fst))
      (fst.comp snd) (fst.comp (snd.comp snd)) (fst.comp (snd.comp (snd.comp snd)))
      (snd.comp (snd.comp (snd.comp snd)))
  exact (nat_rec (const []) q).comp Primrec.id e
end DirectTests.Finite
