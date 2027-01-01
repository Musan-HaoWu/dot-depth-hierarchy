import DirectTruncate
namespace Direct
set_option autoImplicit false
open Classical
variable {X M Y : Type}

namespace Pool
noncomputable def index (P : List Y) (v : Y) := P.idxOf v
theorem index_lt {P : List Y} {v : Y} (m : v ∈ P) : index P v < P.length :=
  List.idxOf_lt_length_of_mem m
theorem index_inj {P : List Y} {a b : Y} (m : a ∈ P) (n : b ∈ P)
    (e : index P a = index P b) : a = b := by
  unfold index at e
  have h := List.getElem_idxOf (List.idxOf_lt_length_of_mem m)
  exact h.symm.trans ((congrArg P.get (Fin.ext e : (⟨_,List.idxOf_lt_length_of_mem m⟩ : Fin P.length) =
    ⟨_,List.idxOf_lt_length_of_mem n⟩)).trans (List.getElem_idxOf (List.idxOf_lt_length_of_mem n)))

end Pool

open Pool
namespace Tower
variable {A : Tower X (Letter M)} {B : Limits} {P : List M}

/-- The inactive coordinates are represented by the empty predicate.
This makes the full function a member of the finite row table. -/
theorem rows (yes : ∀ m, m ∈ P)
    (fits : ∀ j N p n x f, A.Old j N p n x f → ∀ i d, f i d →
      i ∈ above A.h j ∧ B.fits i (n i) d) : A.FiniteRows := by
  intro j N _ _
  let H := above A.h j
  let nums := functions 0 (fun i => List.range (N i+1)) H
  let labels := fun n : Params => functions (fun _ : Dia M => False)
    (fun i => TCS178.subsets (diagrams B P i (n i))) H
  refine ⟨nums.flatMap (fun n => (labels n).map (fun f => (n,f))),?_⟩
  intro p n x f h
  have pn : n ∈ nums := functions_ok _ _ _ _ (above_nodup _ _)
    (fun i g => List.mem_range.mpr (Nat.lt_succ_of_le ((if_pos g).mp (h.1 i))))
    (fun i g => (if_neg g).mp (h.1 i))
  have pf : f ∈ labels n := by
    apply functions_ok _ _ _ _ (above_nodup _ _)
    · exact fun i _ => TCS178.subsetsComplete _ _ (fun d hd =>
        diagrams_ok yes _ _ _ (fits _ _ _ _ _ _ h _ _ hd).2)
    · intro i out
      funext d
      exact propext ⟨fun u => out (fits _ _ _ _ _ _ h i d u).1,False.elim⟩
  exact List.mem_flatMap.mpr ⟨_,pn,List.mem_map.mpr ⟨_,pf,rfl⟩⟩

def Legal (B : Limits) (i : Nat) (a : Letter M) := ∃ n, B.legal B.h i n a
def Offers (A : Tower X (Letter M)) (B : Limits) (codeM : M → Nat) :=
  ∀ i k x l, 1 ≤ i → i ≤ A.h → 1 ≤ k →
    ((A.V i).sup k x l ↔ Legal B i l ∧ A.α x = codeM l.image ∧
      (∀ j ∈ above A.h i, ∀ t ∈ l.req j, (A.V j).Real k x t) ∧
      ∃ f, A.joint k (above A.h i) l.params x f ∧
        ∀ j ∈ above A.h i, l.params j ≤ k → ∀ t ∈ l.req j, f j t)

noncomputable def requests (R : Profiles A) (codeM : M → Nat)
    (embed : ∀ i n d, B.fits i n d → (A.F i).fits n d)
    (h : A.Offers B codeM) : Requests A where
  image l := codeM l.image
  n := Letter.params
  req := Letter.req
  legal := Legal B
  P := R
  fit := by
    rintro i l ⟨_,hl⟩ j _ t u
    exact embed j _ t ((B.nested _ _ hl j).2 t u)
  supply := h

theorem search (R : Profiles A) (one : A.One) (yes : ∀ m, m ∈ P) (codeM : M → Nat)
    (embed : ∀ i n d, B.fits i n d → (A.F i).fits n d)
    (h : A.Offers B codeM)
    (fits : ∀ j N p n x f, A.Old j N p n x f → ∀ i d, f i d →
      i ∈ above A.h j ∧ B.fits i (n i) d) : ∃ p, A.Certificate p :=
  certificate (requests R codeM embed h) (rows yes fits) one
#print axioms search
end Tower
end Direct
