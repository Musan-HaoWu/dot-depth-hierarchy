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

def cuts (A : List C) (R : C → C → Prop) (u v : C) :=
  ∀ s ∈ A, ∀ t ∈ A, s ++ t = u →
    ∃ b ∈ A, ∃ c ∈ A, b ++ c = v ∧ R s b ∧ R t c

def entry (A : List C) (T : Grid) (i n : ℕ) (u v : C) :=
  (i = 0 ∧ (u = [] ↔ v = [])) ∨
  (0 < i ∧ (i-1,n,u,v) ∈ T ∧ (i-1,n,v,u) ∈ T ∧
    ((n = 0 ∧ (u.length = 1 → u = v)) ∨
    (0 < n ∧ cuts A (fun s t => (i,n-1,s,t) ∈ T) u v)))

def keys (h n : ℕ) (A : List C) : Grid :=
  (List.range (h+1)).product ((List.range (n+1)).product (A.product A))

open Classical in
noncomputable def chart (h n : ℕ) (A : List C) (d : ℕ) : Grid :=
  Nat.rec [] (fun _ T => (keys h n A).filter (fun p =>
    decide (entry A T p.1 p.2.1 p.2.2.1 p.2.2.2))) d

theorem entry_pr {A : X → List C} {T : X → Grid} {i n : X → ℕ} {u v : X → C}
    (a : Primrec A) (t : Primrec T) (b : Primrec i) (c : Primrec n)
    (f : Primrec u) (g : Primrec v) :
    PrimrecPred fun x => entry (A x) (T x) (i x) (n x) (u x) (v x) := by
  unfold entry cuts
  have m := nat_sub.comp b (const 1)
  have l := nat_sub.comp c (const 1)
  apply PrimrecPred.or ((Primrec.eq.comp b (const 0)).and
    (prim_iff (Primrec.eq.comp f (const [])) (Primrec.eq.comp g (const []))))
  apply PrimrecPred.and (nat_lt.comp (const 0) b)
  apply PrimrecPred.and (mem_list.comp (pair m (pair c (pair f g))) t)
  apply PrimrecPred.and (mem_list.comp (pair m (pair c (pair g f))) t)
  apply PrimrecPred.or ((Primrec.eq.comp c (const 0)).and
    (prim_imp (Primrec.eq.comp (list_length.comp f) (const 1)) (Primrec.eq.comp f g)))
  apply PrimrecPred.and (nat_lt.comp (const 0) c)
  apply prim_all a
  apply prim_all (a.comp fst)
  apply prim_imp (Primrec.eq.comp (list_append.comp (snd.comp fst) snd) (f.comp (fst.comp fst)))
  apply prim_some (a.comp (fst.comp fst))
  apply prim_some (a.comp (fst.comp (fst.comp fst)))
  have y : Primrec (fun x : (((X × C) × C) × C) × C => x.1.1.1.1) :=
    fst.comp (fst.comp (fst.comp fst))
  exact (Primrec.eq.comp (list_append.comp (snd.comp fst) snd) (g.comp y)).and
    ((mem_list.comp (pair (b.comp y) (pair (l.comp y)
      (pair (snd.comp (fst.comp (fst.comp fst))) (snd.comp fst)))) (t.comp y)).and
     (mem_list.comp (pair (b.comp y) (pair (l.comp y)
      (pair (snd.comp (fst.comp fst)) snd))) (t.comp y)))

theorem chart_pr {h n : X → ℕ} {A : X → List C} {d : X → ℕ}
    (b : Primrec h) (c : Primrec n) (a : Primrec A) (e : Primrec d) :
    Primrec fun x => chart (h x) (n x) (A x) (d x) := by
  classical
  have p : Primrec fun x => keys (h x) (n x) (A x) :=
    product_pr (list_range.comp (nat_add.comp b (const 1)))
      (product_pr (list_range.comp (nat_add.comp c (const 1))) (product_pr a a))
  let f := fun (x : X) (y : ℕ × Grid) => (keys (h x) (n x) (A x)).filter
    (fun z => decide (entry (A x) y.2 z.1 z.2.1 z.2.2.1 z.2.2.2))
  have q : Primrec₂ f := by
    change Primrec (fun z : X × ℕ × Grid => f z.1 z.2)
    unfold f
    apply prim_filter (p.comp fst)
    exact entry_pr (a.comp (fst.comp fst)) (snd.comp (snd.comp fst))
      (fst.comp snd) (fst.comp (snd.comp snd)) (fst.comp (snd.comp (snd.comp snd)))
      (snd.comp (snd.comp (snd.comp snd)))
  exact (nat_rec (const []) q).comp Primrec.id e
end DirectTests.Finite
