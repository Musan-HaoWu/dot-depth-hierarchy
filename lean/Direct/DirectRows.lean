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

def start (P : Nat → List Y) : Nat → Nat
  | 0 => 0
  | n+1 => start P n + (P n).length

theorem startMono (P : Nat → List Y) {n m : Nat} (h : n ≤ m) : start P n ≤ start P m := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [start]; exact Nat.le_trans ih (Nat.le_add_right _ _)

noncomputable def code (P : Nat → List Y) (n : Nat) (v : Y) := start P n + index (P n) v
theorem before {P : Nat → List Y} {n b : Nat} {a : Y} (m : a ∈ P n) (l : n < b) :
    code P n a < start P b := by
  apply Nat.lt_of_lt_of_le _ (startMono P l)
  rw [start]
  exact Nat.add_lt_add_left (index_lt m) _

theorem unpack {P : Nat → List Y} {n k : Nat} {a b : Y} (m : a ∈ P n) (l : b ∈ P k)
    (e : code P n a = code P k b) : n = k ∧ a = b := by
  have nk : n = k := by
    by_cases h : n < k
    · have u := before m h
      rw [e,code] at u
      omega
    by_cases t : k < n
    · have u := before l t
      rw [← e,code] at u
      omega
    omega
  subst k
  exact ⟨rfl,index_inj m l (Nat.add_left_cancel e)⟩

def requestTable (B : Limits) (P : List M) (j n : Nat) :=
  lists (diagrams B P j n) (B.diagrams j n)

theorem requestMem {B : Limits} {P : List M} (yes : ∀ m, m ∈ P)
    {i n : Nat} {a : Letter M} (ha : B.legal B.h i n a) (j : Nat) :
    a.req j ∈ requestTable B P j (a.params j) :=
  lists_ok _ _ _ (Limits.coord ha j).2 (fun t m =>
    diagrams_ok yes _ _ t ((B.nested _ _ ha j).2 _ m))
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
  let T := (List.range A.card).flatMap (fun s =>
    nums.flatMap (fun n => (labels n).map (fun f => (s,n,f))))
  have mem (p n x f) (h : A.Old j N p n x f) : (A.α x,n,f) ∈ T := by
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
    exact List.mem_flatMap.mpr ⟨_,List.mem_range.mpr (A.img x),
      List.mem_flatMap.mpr ⟨_,pn,List.mem_map.mpr ⟨_,pf,rfl⟩⟩⟩
  refine ⟨T.length,fun s n f => index T (s,n,f),fun _ _ _ _ h => index_lt (mem _ _ _ _ h),?_⟩
  intro k p n m v u f g l r e
  exact Prod.mk.inj (index_inj (mem _ _ _ _ l) (mem _ _ _ _ r) e) |>.imp_right Prod.mk.inj

def Legal (B : Limits) (i : Nat) (a : Letter M) := ∃ n, B.legal B.h i n a
def Offers (A : Tower X (Letter M)) (B : Limits) (codeM : M → Nat) :=
  ∀ i k x l, 1 ≤ i → i ≤ A.h → 1 ≤ k →
    ((A.V i).sup k x l ↔ Legal B i l ∧ A.α x = codeM l.image ∧
      (∀ j ∈ above A.h i, ∀ t ∈ l.req j, (A.V j).Real k x t) ∧
      ∃ f, A.joint k (above A.h i) l.params x f ∧
        ∀ j ∈ above A.h i, l.params j ≤ k → ∀ t ∈ l.req j, f j t)

noncomputable def requests (yes : ∀ m, m ∈ P) (codeM : M → Nat)
    (embed : ∀ i n d, B.fits i n d → (A.F i).fits n d)
    (h : A.Offers B codeM) : Requests A where
  image l := codeM l.image
  n := Letter.params
  req := Letter.req
  legal := Legal B
  cod l j := code (requestTable B P j) (l.params j) (l.req j)
  eq := by
    rintro i a b j ⟨_,ha⟩ ⟨_,hb⟩ _
    refine ⟨unpack (requestMem yes ha j) (requestMem yes hb j),?_⟩
    rintro ⟨e,f⟩
    rw [e,f]
  bound := by
    intro i j b _
    exact ⟨start (requestTable B P j) b,fun l hl e => before (requestMem yes hl.choose_spec j) e⟩
  fit := by
    rintro i l ⟨_,hl⟩ j _ t u
    exact embed j _ t ((B.nested _ _ hl j).2 t u)
  supply := h

theorem search (one : A.One) (yes : ∀ m, m ∈ P) (codeM : M → Nat)
    (embed : ∀ i n d, B.fits i n d → (A.F i).fits n d)
    (h : A.Offers B codeM)
    (fits : ∀ j N p n x f, A.Old j N p n x f → ∀ i d, f i d →
      i ∈ above A.h j ∧ B.fits i (n i) d) : ∃ p, A.Certificate p :=
  certificate (requests yes codeM embed h) (rows yes fits) one
#print axioms search
end Tower
end Direct
