import DirectChartProof
open LanguageBase.Generation LanguageBase.Generation.Ordinary
open LanguageBase.Generation.Effective
namespace DirectTests.Finite
open Direct Primrec
set_option autoImplicit false
set_option maxHeartbeats 600000
variable {X : Type} [Primcodable X] {x : Input} {d : ℕ} {u v : Word x.1}

def query (x : Input) : ℕ → ℕ → Words.Relation (Fin x.1)
  | 0,n => Words.EqAt (problem x).α n
  | i+1,n => Words.rel (problem x).η i n

theorem origin (u v : Word x.1) :
    query x 0 0 u.toList v.toList ↔
      action x.2.2.1 (code u) (code v) ∧ action x.2.2.2 (code u) (code v) := by
  rw [action_iff,action_iff]
  change morphism x u = morphism x v ↔ _
  exact Prod.ext_iff

theorem base_case (n : ℕ) (u v : Word x.1) :
    query x 1 n u.toList v.toList ↔ action x.2.2.2 (code u) (code v) := by
  rw [action_iff]
  change name (x.2.2.2.trans x.1 u) = name (x.2.2.2.trans x.1 v) ↔ _
  exact name_inj.eq_iff

theorem chart_iff {I N i n fuel : ℕ} (hi : i ≤ I) (hn : n ≤ N)
    (hu : (code u).length ≤ d) (hv : (code v).length ≤ d) (time : i+n < fuel) :
    (i,n,code u,code v) ∈ chart x I N (box x.1 d) fuel ↔ query x i n u.toList v.toList := by
  classical
  induction fuel generalizing i n u v with
  | zero => omega
  | succ f ih =>
    have key : (i,n,code u,code v) ∈ keys I N (box x.1 d) := by
      exact List.mem_product.mpr ⟨List.mem_range.mpr (by omega),
        List.mem_product.mpr ⟨List.mem_range.mpr (by omega),List.mem_product.mpr
          ⟨inside u hu,inside v hv⟩⟩⟩
    let T := chart x I N (box x.1 d) f
    change (i,n,code u,code v) ∈ (keys I N (box x.1 d)).filter
      (fun z => decide (entry x (box x.1 d) T z.1 z.2.1 z.2.2.1 z.2.2.2)) ↔ _
    rw [List.mem_filter,decide_eq_true_eq,and_iff_right key]
    change entry x (box x.1 d) T i n (code u) (code v) ↔ _
    have step {m : ℕ} (eq : n = m+1) {s t : Word x.1} (l : (code s).length ≤ d)
        (r : (code t).length ≤ d) :
        cuts (box x.1 d) (fun u v => (i,m,u,v) ∈ T) (code s) (code t) ↔
          Words.Matches (query x i m) s.toList t.toList :=
      cuts_iff l r (fun _ _ a b => ih hi (by omega) a b (by omega))
    cases i with
    | zero =>
      cases n with
      | zero => simpa [entry] using (origin (x := x) u v).symm
      | succ n =>
        simp only [entry,Nat.succ_ne_zero,Nat.succ_pos,Nat.add_sub_cancel,
          Nat.zero_ne_one,Nat.not_lt_zero,false_and,false_or,or_false,true_and]
        rw [step rfl hu hv,step rfl hv hu]
        have pred : (0,n,code u,code v) ∈ T ↔ query x 0 n u.toList v.toList :=
          ih hi (by omega) hu hv (by omega)
        rw [pred]
        exact ⟨fun ⟨a,b,c⟩ => Words.eqAt_succ a b c,
          fun e => ⟨Words.EqAt.prev e,Words.EqAt.cut e,Words.EqAt.cut (Words.EqAt.flip e)⟩⟩
    | succ i =>
      cases i with
      | zero => simpa [entry] using (base_case (x := x) n u v).symm
      | succ i =>
        have prev : (i+1,n,code u,code v) ∈ T ↔ query x (i+1) n u.toList v.toList :=
          ih (by omega) hn hu hv (by omega)
        have rev : (i+1,n,code v,code u) ∈ T ↔ query x (i+1) n v.toList u.toList :=
          ih (by omega) hn hv hu (by omega)
        have n0 : i+2 ≠ 0 := by omega
        have n1 : i+2 ≠ 1 := by omega
        have up : 1 < i+2 := by omega
        simp only [entry,n0,n1,up,false_and,false_or,true_and,Nat.add_sub_cancel,prev,rev]
        cases n with
        | zero => simp only [true_or,and_true]; exact Iff.rfl
        | succ n =>
          simp only [Nat.succ_ne_zero,false_or,Nat.add_sub_cancel]
          rw [step rfl hu hv,← and_assoc]
          exact Iff.rfl

noncomputable def lookup (x : Input) (i n : ℕ) (u v : C) :=
  (i,n,u,v) ∈ chart x i n (box x.1 (u.length + v.length)) (i+n+1)
theorem lookup_pr {x : X → Input} {i n : X → ℕ} {u v : X → C} (b : Primrec x)
    (g : Primrec i) (c : Primrec n) (s : Primrec u) (t : Primrec v) :
    PrimrecPred fun w => lookup (x w) (i w) (n w) (u w) (v w) :=
  mem_list.comp (pair g (pair c (pair s t))) (chart_pr b g c
    (lists_pr (list_range.comp (fst.comp b)) (nat_add.comp (list_length.comp s) (list_length.comp t)))
    (nat_add.comp (nat_add.comp g c) (const 1)))

def test (x : Input) (i k : ℕ) (u v : C) := lookup x (i+1) (k+2) u v
def equiv (x : Input) (k : ℕ) (u v : C) := lookup x 0 (k+2) u v

theorem test_iff (i k) : test x i k (code u) (code v) ↔
    Words.rel (problem x).η i (k+2) u.toList v.toList :=
  chart_iff (x := x) (i := i+1) (n := k+2) le_rfl le_rfl (by omega) (by omega) (by omega)
theorem equiv_iff {k} : equiv x k (code u) (code v) ↔
    (quotient x k).β u = (quotient x k).β v :=
  (chart_iff (x := x) (u := u) (v := v) (d := (code u).length+(code v).length)
    (i := 0) (n := k+2) le_rfl le_rfl (by omega) (by omega) (by omega)).trans
      ((problem x).test (k := k) (u := u.toList) (v := v.toList)).symm

theorem test_pr {x : X → Input} {i k : X → ℕ} {u v : X → C} (b : Primrec x)
    (g : Primrec i) (c : Primrec k) (s : Primrec u) (t : Primrec v) :
    PrimrecPred fun w => test (x w) (i w) (k w) (u w) (v w) :=
  lookup_pr b (nat_add.comp g (const 1)) (nat_add.comp c (const 2)) s t
theorem equiv_pr {x : X → Input} {k : X → ℕ} {u v : X → C} (p : Primrec x)
    (b : Primrec k) (f : Primrec u) (g : Primrec v) :
    PrimrecPred fun z => equiv (x z) (k z) (u z) (v z) :=
  lookup_pr p (const 0) (nat_add.comp b (const 2)) f g

#print axioms equiv_iff
#print axioms test_iff
end DirectTests.Finite
