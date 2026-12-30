import DirectRepresentatives
import DirectConcrete
open LanguageBase.Generation LanguageBase.Generation.Ordinary
open LanguageBase.Generation.Effective
namespace DirectTests.Finite
open Precision Primrec
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z]

open Quotients

def united (x : Input) (k : ℕ) (L : List C) (s : ℕ × ℕ) :=
  ∃ u ∈ L, ∃ v ∈ L,
    test x.1 x.2.1 (k-1) u v ∧ test x.1 x.2.1 (k-1) v u ∧
    s = (exec x.2.2 x.2.2.1 u,exec x.2.2 x.2.2.1 v)

open Classical in
noncomputable def rows (x : Input) (k : ℕ) (L : List C) : Table :=
  (x.2.2.states.product x.2.2.states).filter (fun s => decide (united x k L s))

theorem united_pr {x : X → Input} {k : X → ℕ} {L : X → List C} {s : X → ℕ × ℕ}
    (p : Primrec x) (b : Primrec k) (l : Primrec L) (q : Primrec s) :
    PrimrecPred fun z => united (x z) (k z) (L z) (s z) := by
  unfold united
  apply prim_some l
  apply prim_some (l.comp fst)
  have r : Primrec (fun z : (X × C) × C => x z.1.1) := p.comp (fst.comp fst)
  have t : Primrec (fun z : (X × C) × C => k z.1.1-1) :=
    nat_sub.comp (b.comp (fst.comp fst)) (const 1)
  have d := snd.comp (snd.comp r)
  exact (test_pr (fst.comp r) (fst.comp (snd.comp r)) t (snd.comp fst) snd).and
    ((test_pr (fst.comp r) (fst.comp (snd.comp r)) t snd (snd.comp fst)).and
    (Primrec.eq.comp (q.comp (fst.comp fst))
      (pair (exec_pr d (fst.comp d) (snd.comp fst)) (exec_pr d (fst.comp d) snd))))

theorem rows_pr {x : X → Input} {k : X → ℕ} {L : X → List C}
    (p : Primrec x) (b : Primrec k) (l : Primrec L) :
    Primrec fun z => rows (x z) (k z) (L z) := by
  classical
  have t := states_pr (snd.comp (snd.comp p))
  unfold rows
  apply prim_filter (product_pr t t)
  exact united_pr (p.comp fst) (b.comp fst) (l.comp fst) snd

variable {x : Input} {k : ℕ} {L : List C}
theorem united_iff (h : reps x k L) (s) : united x k L s ↔ PairAt x k s := by
  rw [pairWords]
  constructor
  · rintro ⟨p,hp,q,hq,f,g,t⟩
    obtain ⟨u,rfl⟩ := (valid_iff _).mp (h.2.1 p hp)
    obtain ⟨v,rfl⟩ := (valid_iff _).mp (h.2.1 q hq)
    rw [output,output] at t
    exact ⟨u,v,agrees_code.mpr ⟨f,g⟩,t⟩
  · rintro ⟨u,v,g,t⟩
    obtain ⟨a,ma,ea⟩ := reps_full h u
    obtain ⟨b,mb,eb⟩ := reps_full h v
    have sameAtom : agrees x k a b := by
      intro S m
      have z : S ∈ testsAt x k := Set.mem_iUnion₂.mpr ⟨x.2.1,Set.mem_Iic.mpr le_rfl,m⟩
      exact ((quotient x k).reads _ _ eb S z).symm.trans
        ((g S m).trans ((quotient x k).reads _ _ ea S z))
    obtain ⟨f,j⟩ := agrees_code.mp sameAtom
    refine ⟨_,ma,_,mb,f,j,?_⟩
    rw [output,output,← (quotient x k).states _ _ ea,← (quotient x k).states _ _ eb]
    exact t

theorem rows_eq (h : reps x k L) : rows x k L = table x k := by
  classical
  have g : united x k L = PairAt x k := funext fun s => propext (united_iff h s)
  unfold rows table
  simp only [g]

theorem table_computable : Computable (fun z : Input × ℕ => table z.1 z.2) := by
  obtain ⟨f,c,e⟩ := representatives
  have m : Primrec (fun z : (Input × ℕ) × List C => rows z.1.1 z.1.2 z.2) :=
    rows_pr (fst.comp fst) (snd.comp fst) snd
  apply (m.to_comp.comp (Computable.id.pair c)).of_eq
  exact fun z => rows_eq (e z)

theorem table_semi {x : X → Input} {k : X → ℕ} {r : X → Table}
    (p : Primrec x) (b : Primrec k) (q : Primrec r) :
    Semi fun z => r z = table (x z) (k z) := by
  let P (z : X) (L : List C) := reps (x z) (k z) L ∧ r z = rows (x z) (k z) L
  have a : PrimrecPred (fun z : X × List C => P z.1 z.2) :=
    (reps_pr (p.comp fst) (b.comp fst) snd).and (Primrec.eq.comp
      (q.comp fst) (rows_pr (p.comp fst) (b.comp fst) snd))
  apply (Semi.ex (D := P) (Semi.prim a)).of_eq
  intro z
  constructor
  · rintro ⟨L,t,g⟩
    exact g.trans (rows_eq t)
  · intro e
    obtain ⟨L,t⟩ := reps_total (x z) (k z)
    exact ⟨L,t,e.trans (rows_eq t).symm⟩
#print axioms table_computable
end DirectTests.Finite
