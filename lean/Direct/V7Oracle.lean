import DirectConclusion
import V7Families

/-! # Evaluating an arbitrary mixed tree on the returned finite model

Each vertex is coded by an incoming grade, an agreement bit and a
colour, here a state of the first program. A root ignores its first
two fields. One finite dynamic program works for all input trees.
-/
open LanguageBase.Generation LanguageBase.Generation.Effective Set
namespace DirectTests.Finite
open Direct Primrec
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Query

abbrev Label := ℕ × Bool × ℕ
abbrev Cell := ℕ × C

def number : Mixed.Tree ℕ → ℕ
  | .node c l => node [Encodable.encode c] (l.map number)

def info (u : ℕ) : Label :=
  (Encodable.decode (((roots u)[0]?).getD 0)).getD (0,false,0)

theorem fields (u : Mixed.Tree ℕ) : info (number u) = u.root := by
  cases u with
  | node c l => simp [info,roots,number,node_view,Rose.root]

theorem smaller {u : Mixed.Tree ℕ} {l} {c : Label} (p : u ∈ l) :
    number u < number (.node c l) := by
  rw [number.eq_1 c l,node,← Encodable.encode_nat (number u)]
  exact (LtList (List.mem_map_of_mem p)).trans_le ((right _ _).trans (right _ _))

def output (x : Input) (m : Data x) := x.2.2.1.output m.1

def step (x : Input) (b : Code) (done : List Cell) (a : Cell) :=
  exec x.2.2.1 x.2.2.1.1 a.2 = (info a.1).2.2 ∧
  ∀ c ∈ sons a.1, ∃ v ∈ b.2,
    nearby x (info c).1 (info c).2.1 b.1 a.2 v ∧ (c,v) ∈ done

def chart (x : Input) (b : Code) (s n : ℕ) :=
  rounds ((List.range (s+1)).product b.2) (step x b) n

def ask (x : Input) (b : Code) (s : ℕ) :=
  ∃ w ∈ b.2, (s,w) ∈ chart x b s (s+1)

variable {Z : Type} [Primcodable Z]
theorem info_pr {u : Z → ℕ} (a : Primrec u) : Primrec fun z => info (u z) :=
  option_getD.comp (Primrec.decode.comp
    (option_getD.comp (list_getElem?.comp (roots_pr a) (const 0)) (const 0))) (const _)

theorem step_pr {x : Z → Input} {b : Z → Code} {l : Z → List Cell} {a : Z → Cell}
    (p : Primrec x) (q : Primrec b) (t : Primrec l) (d : Primrec a) :
    PrimrecPred fun z => step (x z) (b z) (l z) (a z) := by
  unfold step
  have r := fst.comp (snd.comp (snd.comp p))
  apply PrimrecPred.and (Primrec.eq.comp (exec_pr r (fst.comp r) (snd.comp d))
    (snd.comp (snd.comp (info_pr (fst.comp d)))))
  apply prim_all (sons_pr (fst.comp d))
  apply prim_some ((snd.comp q).comp fst)
  have old : Primrec fun z : (Z × ℕ) × C => z.1.1 := fst.comp fst
  have tag : Primrec fun z : (Z × ℕ) × C => info z.1.2 := info_pr (snd.comp fst)
  have f := (p.comp old)
  have m := (fst.comp q).comp old
  have w := (snd.comp d).comp old
  exact ((test_pr f (fst.comp tag) m w snd).and
    (prim_imp (Primrec.eq.comp (fst.comp (snd.comp tag)) (const true))
      (test_pr f (fst.comp tag) m snd w))).and
      (mem_list.comp (pair (snd.comp fst) snd) (t.comp old))

theorem ask_pr {x : Z → Input} {b : Z → Code} {s : Z → ℕ}
    (p : Primrec x) (q : Primrec b) (a : Primrec s) :
    PrimrecPred fun z => ask (x z) (b z) (s z) := by
  have i := nat_add.comp a (const 1)
  have ch : Primrec fun z => chart (x z) (b z) (s z) (s z+1) :=
    rounds_pr (F := fun z => step (x z) (b z))
      (product_pr (list_range.comp i) (snd.comp q))
      (step_pr ((p.comp fst).comp fst) ((q.comp fst).comp fst) (snd.comp fst) snd) i
  exact prim_some (snd.comp q) (mem_list.comp (pair (a.comp fst) snd) (ch.comp fst))

variable {x : Input} {b : Code}
def model (x : Input) (b : Code) := (problem x).model (output x) x.2.1 b.1

abbrev point (x : Input) (b : Code) (u : Word x.1) := (problem x).ev b.1 u.toList

theorem col (x : Input) (b : Code) (u : Word x.1) :
    (model x b).col (point x b u) = exec x.2.2.1 x.2.2.1.1 (code u) := by
  rw [model,point,(problem x).model_color (output x) x.2.1 b.1 u.toList,exec_code]
  exact (Program.recognized _ u).symm

theorem edge (g : ValidModel x b) (u v : Word x.1) (c : Label) :
    nearby x c.1 c.2.1 b.1 (code u) (code v) ↔
      (model x b).le c.1 (point x b u) (point x b v) ∧
      (c.2.1 = true → (model x b).le c.1 (point x b v) (point x b u)) :=
  and_congr (g.tests _ _ _) (imp_congr Iff.rfl (g.tests _ _ _))

theorem all (g : ValidModel x b) (p : (problem x).Point b.1) :
    ∃ v : Word x.1, code v ∈ b.2 ∧ point x b v = p := by
  obtain ⟨w,rfl⟩ := (quotient x b.1).onto p
  obtain ⟨v,m,e⟩ := reps_full g.points w
  exact ⟨v,m,e.symm⟩

theorem correct (g : ValidModel x b) (s n : ℕ) (u : Word x.1) (m : code u ∈ b.2)
    (t : Mixed.Tree ℕ) (size : number t ≤ s) (large : number t < n) :
    ((number t,code u) ∈ chart x b s n ↔ (model x b).Real (point x b u) t) := by
  induction n generalizing u t with
  | zero => omega
  | succ n ih =>
    have inside : (number t,code u) ∈ (List.range (s+1)).product b.2 :=
      List.mem_product.mpr ⟨List.mem_range.mpr (by omega),m⟩
    rw [chart,next_round inside,step]
    simp only [fields,← col x b u]
    cases t with
    | node a l =>
      have kids : sons (number (.node a l)) = l.map number := by rw [sons,number,node_view]
      rw [kids,Mixed.Model.Real]
      refine and_congr Iff.rfl ⟨?_,?_⟩
      · intro h t ht
        obtain ⟨r,k,ed,f⟩ := h _ (List.mem_map_of_mem ht)
        obtain ⟨v,rfl⟩ := (valid_iff _).mp (g.points.2.1 _ k)
        have lt := smaller (c := a) ht
        have a := (edge g u v _).mp ed
        rw [fields] at a
        exact ⟨_,a.1,a.2,(ih v k t (by omega) (by omega)).mp f⟩
      · rintro h _ m'
        obtain ⟨t,ht,rfl⟩ := List.mem_map.mp m'
        obtain ⟨p,l,r,f⟩ := h t ht
        obtain ⟨v,k,rfl⟩ := all g p
        have lt := smaller (c := a) ht
        rw [fields]
        exact ⟨_,k,(edge g u v _).mpr ⟨l,r⟩,(ih v k t (by omega) (by omega)).mpr f⟩

theorem accepts (g : ValidModel x b) (t : Mixed.Tree ℕ) :
    ask x b (number t) ↔ (model x b).Accepts t := by
  constructor
  · rintro ⟨z,m,e⟩
    obtain ⟨u,rfl⟩ := (valid_iff _).mp (g.points.2.1 _ m)
    exact ⟨_,(correct g _ _ u m t le_rfl (Nat.lt_succ_self _)).mp e⟩
  · rintro ⟨p,h⟩
    obtain ⟨u,m,rfl⟩ := all g p
    exact ⟨_,m,(correct g _ _ u m t le_rfl (Nat.lt_succ_self _)).mpr h⟩

theorem finite_tests : ∃ f : Input → Code, Computable f ∧ ∀ x, ValidModel x (f x) ∧
    (problem x).TestModel x.2.1 (f x).1 := by
  obtain ⟨f,c,g⟩ := finite_model
  exact ⟨f,c,fun x => ⟨g x,(problem x).by_finite_tests (g x).exact⟩⟩

theorem decide :
    ∃ P : Input × ℕ → Prop, ComputablePred P ∧ ∀ x t, Mixed.Valid x.2.1 t →
      (P (x,number t) ↔ ∀ F, (problem x).Allowed x.2.1 F →
        ((problem x).byTests (output x) F).Accepts t) := by
  obtain ⟨f,c,g⟩ := finite_tests
  have d : PrimrecPred (fun z : (Input × Code) × ℕ => ask z.1.1 z.1.2 z.2) :=
    ask_pr (fst.comp fst) (snd.comp fst) snd
  let q := fun z : Input × ℕ => ask z.1 (f z.1) z.2
  have p : ComputablePred q :=
    decide_via d ((Computable.fst.pair (c.comp Computable.fst)).pair Computable.snd)
      (fun _ => Iff.rfl)
  refine ⟨q,p,?_⟩
  intro x t v
  exact (accepts (g x).1 t).trans (((g x).2.2 _ (output x) t v).2)

#print axioms finite_tests
#print axioms decide
end Query
end
end DirectTests.Finite
