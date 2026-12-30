import DirectRefinement
open LanguageBase.Generation LanguageBase.Generation.Ordinary
open LanguageBase.Generation.Effective
namespace DirectTests.Finite
open Precision Primrec
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z]

abbrev Pairs := List (C × C)
def testsCode (x : Input) (k : ℕ) (u v : C) :=
  ∀ i < x.2.1+1, test x.1 i (k-1) u v ∧ test x.1 i (k-1) v u
def action (D : Program) (u v : C) :=
  ∀ s ∈ D.states, exec D s u = exec D s v

theorem tests_pr {x : X → Input} {k : X → ℕ} {u v : X → C}
    (p : Primrec x) (b : Primrec k) (f : Primrec u) (g : Primrec v) :
    PrimrecPred fun z => testsCode (x z) (k z) (u z) (v z) := by
  unfold testsCode
  apply prim_all_lt (nat_add.comp (fst.comp (snd.comp p)) (const 1))
  have m := nat_sub.comp b (const 1)
  exact (test_pr ((fst.comp p).comp fst) snd (m.comp fst) (f.comp fst) (g.comp fst)).and
    (test_pr ((fst.comp p).comp fst) snd (m.comp fst) (g.comp fst) (f.comp fst))

theorem action_pr {D : X → Program} {u v : X → C}
    (p : Primrec D) (f : Primrec u) (g : Primrec v) :
    PrimrecPred fun z => action (D z) (u z) (v z) := by
  unfold action
  apply prim_all (states_pr p)
  exact Primrec.eq.comp (exec_pr (p.comp fst) snd (f.comp fst))
    (exec_pr (p.comp fst) snd (g.comp fst))

theorem cuts_pr {A : X → List C} {T : X → Pairs} {u v : X → C}
    (a : Primrec A) (t : Primrec T) (f : Primrec u) (g : Primrec v) :
    PrimrecPred fun x => cuts (A x) (fun s b => (s,b) ∈ T x) (u x) (v x) := by
  unfold cuts
  apply prim_all a
  apply prim_all (a.comp fst)
  apply prim_imp (Primrec.eq.comp (list_append.comp (snd.comp fst) snd) (f.comp (fst.comp fst)))
  apply prim_some (a.comp (fst.comp fst))
  apply prim_some (a.comp (fst.comp (fst.comp fst)))
  have y : Primrec (fun x : (((X × C) × C) × C) × C => x.1.1.1.1) :=
    fst.comp (fst.comp (fst.comp fst))
  exact (Primrec.eq.comp (list_append.comp (snd.comp fst) snd) (g.comp y)).and
    ((mem_list.comp (pair (snd.comp (fst.comp (fst.comp fst))) (snd.comp fst)) (t.comp y)).and
     (mem_list.comp (pair (snd.comp (fst.comp fst)) snd) (t.comp y)))


def checkRow (x : Input) (A : List C) (k : ℕ) (T : Pairs) (u v : C) :=
  testsCode x (k+1) u v ∧ (u,v) ∈ T ∧
    cuts A (fun s b => (s,b) ∈ T) u v ∧ cuts A (fun s b => (s,b) ∈ T) v u

open Classical in
noncomputable def grid (x : Input) (A : List C) (k : ℕ) : Pairs :=
  Nat.rec ((A.product A).filter (fun z =>
    decide (testsCode x 0 z.1 z.2 ∧ action x.2.2 z.1 z.2)))
    (fun i T => (A.product A).filter (fun z => decide (checkRow x A i T z.1 z.2))) k

theorem grid_pr {x : X → Input} {A : X → List C} {k : X → ℕ}
    (p : Primrec x) (a : Primrec A) (b : Primrec k) :
    Primrec fun z => grid (x z) (A z) (k z) := by
  classical
  let F := fun z => ((A z).product (A z)).filter (fun t =>
    decide (testsCode (x z) 0 t.1 t.2 ∧ action (x z).2.2 t.1 t.2))
  let G := fun (z : X) (y : ℕ × Pairs) => ((A z).product (A z)).filter (fun t =>
    decide (checkRow (x z) (A z) y.1 y.2 t.1 t.2))
  have h : Primrec F := by
    unfold F
    apply prim_filter (product_pr a a)
    exact (tests_pr (p.comp fst) (const 0) (fst.comp snd) (snd.comp snd)).and
      (action_pr (snd.comp (snd.comp (p.comp fst))) (fst.comp snd) (snd.comp snd))
  have j : Primrec₂ G := by
    change Primrec (fun z : X × ℕ × Pairs => G z.1 z.2)
    unfold G
    apply prim_filter ((product_pr a a).comp fst)
    unfold checkRow
    apply PrimrecPred.and (tests_pr (p.comp (fst.comp fst))
      (nat_add.comp (fst.comp (snd.comp fst)) (const 1)) (fst.comp snd) (snd.comp snd))
    apply PrimrecPred.and (mem_list.comp snd (snd.comp (snd.comp fst)))
    exact (cuts_pr (a.comp (fst.comp fst)) (snd.comp (snd.comp fst)) (fst.comp snd) (snd.comp snd)).and
      (cuts_pr (a.comp (fst.comp fst)) (snd.comp (snd.comp fst)) (snd.comp snd) (fst.comp snd))
  exact (nat_rec h j).comp Primrec.id b

def equiv (x : Input) (k : ℕ) (u v : C) :=
  (u,v) ∈ grid x (box x.1 (u.length+v.length)) k

theorem equiv_pr {x : X → Input} {k : X → ℕ} {u v : X → C}
    (p : Primrec x) (b : Primrec k) (f : Primrec u) (g : Primrec v) :
    PrimrecPred fun z => equiv (x z) (k z) (u z) (v z) :=
  mem_list.comp (pair f g) (grid_pr p (lists_pr (list_range.comp (fst.comp p))
    (nat_add.comp (list_length.comp f) (list_length.comp g))) b)
end DirectTests.Finite
