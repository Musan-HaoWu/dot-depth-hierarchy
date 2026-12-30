import DirectNumbers
namespace Direct.Limits.System
open Tower
set_option autoImplicit false
variable {M W : Type} [TCS178.Sem M] {B : Limits} (S : System M W) (b : B.Exact M)
def checkRows (p N : Params) :=
  ∀ j ∈ low B.h, ∀ n ∈ parameters B.h j N, ∀ u ∈ (S.seq (p j)).points,
  ∀ f ∈ B.vectors S.values n, S.job b (p j) n u f →
    ∃ x ∈ (S.seq (N 1)).points, ∃ g ∈ B.vectors S.values (fill j n N),
      S.job b (N 1) (fill j n N) x g ∧
      (S.seq (N 1)).ord.img x = (S.seq (p j)).ord.img u ∧
      (∀ i ∈ above B.h j, ∀ t ∈ Pool.diagrams B S.values i (n i), (f i).mem t → (g i).mem t) ∧
      (∀ i ∈ low j, (g i).mem
        ((S.levels b).assemble.tree i (p j) ((S.seq (p j)).rep u)))

end Direct.Limits.System
open LanguageBase.Generation LanguageBase.Generation.Ordinary
open LanguageBase.Generation.Effective
namespace DirectTests.Finite
open Precision Primrec
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z]
open Direct Direct.Shape Direct.Pool

attribute [local instance] asSem
theorem read_pr {l : X → List ℕ} {i : X → ℕ} (a : Primrec l) (b : Primrec i) :
    Primrec fun z => readList (l z) (i z) :=
  option_getD.comp (list_getElem?.comp a b) (const 0)

def bounds (p t : List ℕ) (i : ℕ) := readList t (readList p i)
def nums (x : Input) (p t : List ℕ) :=
  ∀ k ∈ 0::p, numeric x k (readList t k)
def decreasing (h : ℕ) (p N : Params) :=
  ∀ j ∈ low h, 1 ≤ p j ∧ (j < h → N (j+1) ≤ p j)
def admissible (x : Input) (p t : List ℕ) :=
  ¬ Small x ∧ p.length = x.2.1+1 ∧ decreasing x.2.1 (readList p) (bounds p t)

theorem small_pr {x : X → Input} (a : Primrec x) : PrimrecPred fun z => Small (x z) :=
  (Primrec.eq.comp (fst.comp a) (const 0)).or (Primrec.eq.comp (fst.comp (snd.comp a)) (const 0))

theorem admissible_pr {x : X → Input} {p t : X → List ℕ}
    (a : Primrec x) (f : Primrec p) (g : Primrec t) :
    PrimrecPred fun z => admissible (x z) (p z) (t z) := by
  unfold admissible decreasing
  have l := fst.comp (snd.comp a)
  apply PrimrecPred.and (small_pr a).not
  apply PrimrecPred.and (Primrec.eq.comp (list_length.comp f) (nat_add.comp l (const 1)))
  apply prim_all (grades_pr l)
  have m : Primrec fun z : X × ℕ => readList (p z.1) z.2 := read_pr (f.comp fst) snd
  exact (nat_le.comp (const 1) m).and (prim_imp (nat_lt.comp snd (l.comp fst))
    (nat_le.comp (read_pr (g.comp fst) (read_pr (f.comp fst) (nat_add.comp snd (const 1)))) m))

theorem nums_semi {x : X → Input} {p t : X → List ℕ} (a : Primrec x) (f : Primrec p)
    (g : Primrec t) : Semi fun z => nums (x z) (p z) (t z) := by
  unfold nums
  apply Semi.all_mem (list_cons.comp (const 0) f)
  exact numeric_semi (a.comp fst) snd (read_pr (g.comp fst) snd)

variable {x : Input} {p t : List ℕ} {k : ℕ}

theorem nums_exist (z : ¬ Small x) (l : List ℕ) : ∃ t, nums x l t := by
  let K := (0::l).sum
  refine ⟨(List.range (K+1)).map (bound x z),fun k m => (numeric_iff z).mpr ?_⟩
  have b : k < K+1 := Nat.lt_succ_of_le (includes m)
  simp [readList,b]
theorem bounds_eq (z : ¬ Small x) (c : nums x p t) :
    bounds p t = ((plan x z).R.S.levels (plan x z).b).assemble.bounds (readList p) := by
  funext i
  have g : readList p i ∈ 0::p := by
    unfold readList
    cases e : p[i]? with
    | none => exact List.mem_cons_self
    | some u => exact List.mem_cons_of_mem 0 (List.mem_iff_getElem?.mpr ⟨i,e⟩)
  exact (numeric_iff z).mp (c _ g)

def rowsCheck (x : Input) (p t : List ℕ) :=
  ∃ z : ¬ Small x, (plan x z).R.S.checkRows (plan x z).b (readList p) (bounds p t)

def attempt (x : Input) (p t : List ℕ) :=
  admissible x p t ∧ nums x p t ∧ rowsCheck x p t

theorem attempt_iff :
    (∃ t, attempt x p t ∧ k = bounds p t 1) ↔
      ∃ z : ¬ Small x, Accepted x k (plan x z).R (plan x z).B (plan x z).b p := by
  constructor
  · rintro ⟨t,⟨⟨z,l,r⟩,m,⟨_,q⟩⟩,e⟩
    rw [bounds_eq z m] at e
    refine ⟨z,by unfold Small at z; omega,(plan x z).height,l,?_,e⟩
    rw [bounds_eq z m] at q r
    unfold decreasing at r
    rw [← (plan x z).height] at r
    exact ⟨r,q⟩
  · rintro ⟨z,_,h,l,⟨r,q⟩,e⟩
    obtain ⟨t,m⟩ := nums_exist z p
    refine ⟨t,⟨⟨z,l,?_⟩,m,z,?_⟩,?_⟩
    · rw [bounds_eq z m,← h]; exact r
    · rw [bounds_eq z m]; exact q
    · rw [bounds_eq z m]; exact e

abbrev Query := Input × List ℕ × List ℕ
def Inner := Semi fun z : Query => attempt z.1 z.2.1 z.2.2
theorem vector_test (s : Inner) : FiniteTest plan := by
  unfold FiniteTest Trial
  apply Semi.and (table_semi (fst.comp fst) (fst.comp (snd.comp fst)) (snd.comp (snd.comp fst)))
  apply Semi.or
  · exact Semi.prim ((small_pr (fst.comp fst)).and
      ((Primrec.eq.comp snd (const [])).and (Primrec.eq.comp (fst.comp (snd.comp fst)) (const 1))))
  · let P := fun (w : (Input × Report) × List ℕ) (t : List ℕ) =>
      attempt w.1.1 w.2 t ∧ w.1.2.1 = bounds w.2 t 1
    have h : Semi (fun z : ((Input × Report) × List ℕ) × List ℕ => P z.1 z.2) := by
      unfold Inner at s
      apply Semi.and (s.comp (pair (fst.comp (fst.comp fst)) (pair (snd.comp fst) snd)))
      exact Semi.prim (Primrec.eq.comp (fst.comp (snd.comp (fst.comp fst)))
        (read_pr snd (read_pr (snd.comp fst) (const 1))))
    exact (Semi.ex (D := P) h).of_eq (fun _ => attempt_iff)

end DirectTests.Finite
