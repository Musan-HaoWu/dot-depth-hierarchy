import DirectSupplyProof
open LanguageBase.Generation LanguageBase.Generation.Ordinary
open LanguageBase.Generation.Effective
namespace DirectTests.Finite
open Precision Primrec
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z]
open Direct Direct.Shape Direct.Pool
open Limits

def radius (c : Config) := 2^(points c).length
def realized (c : Config) (i y : ℕ) := realCode c (supplyCode c (ht c)) i y
def oneTree (c : Config) (i y : ℕ) (l : LabelCode) :=
  let r := radius c
  ∃ t ∈ shapes c i r, realized c i y t ∧
    (∀ s ∈ shapes c i r, realized c i y s → mapTest (ht c) r s t) ∧ hit l i t

variable {M U : Type} [TCS178.Sem M] [TCS178.Sem U]
    {B : Limits} {k : ℕ} {α : U → M} {F : Stage B k α}
    {f : M → ℕ} {g : U → ℕ} {c : Config} {T : SupplyTable} {i j n : ℕ}
variable (H : Frame c B f g F) (R : Ready c T f g F)

def peak (B : Limits) (F : Stage B k α) (i : ℕ) (y : U) (r : ℕ) (t : Dia M) :=
  B.fits i r t ∧ (F.V i).Real k y t ∧
    ∀ s, B.fits i r s → (F.V i).Real k y s → into B.h id s t
include H in
theorem compare_iff {s t} (m : i ∈ low B.h) (a : B.fits i n s) (b : B.fits i n t) :
    mapTest (ht c) n (markTree B f B.h s) (markTree B f B.h t) ↔ into B.h id s t := by
  rw [height_eq H,map_iff H.base.inj (fits_actual m a) (fits_actual m b)]
  exact ⟨B.cutSmall _ _ _ le_rfl a,fun e => into_comp _ _ _ _ _ e
    (fixDia _ (fun _ h => Nat.min_eq_left h) b)⟩

include H in
theorem one_iff (v : Ready c (supplyCode c (ht c)) f g F)
    (m : i ∈ low B.h) (y : U) {t : Dia M} (p : peak B F i y (radius c) t)
    (z : radius c ≤ limit c) (l : radius c ≤ n) {w : Bag M B.h} {q : LabelCode}
    (a : describes B f i n (hit q i) w) (d : B.Down i n w) :
    oneTree c i (g y) q ↔ w.mem t := by
  have D := diagrams_spec H.base m (radius c)
  have good (s : Dia M) (e : B.fits i (radius c) s) := fitsMono H.base.count.grow i _ _ s l e
  have ok (s : Dia M) (e : B.fits i (radius c) s) := real_iff H v m y e z
  constructor
  · rintro ⟨u,b,_,all,h⟩
    obtain ⟨s,r,rfl⟩ := D.sound _ b
    have cmp := (compare_iff H m p.1 r).mp (all _ (D.full _ p.1) ((ok _ p.1).mpr p.2.1))
    exact d _ _ (good _ p.1) cmp ((a _ (good _ r)).mp h)
  · intro h
    refine ⟨_,D.full _ p.1,(ok _ p.1).mpr p.2.1,?_,(a _ (good _ p.1)).mpr h⟩
    intro s b r
    obtain ⟨s,e,rfl⟩ := D.sound _ b
    exact (compare_iff H m e p.1).mpr (p.2.2 s e ((ok _ e).mp r))

theorem radius_pr {c : X → Config} (p : Primrec c) : Primrec fun z => radius (c z) :=
  power_pr.comp (const 2) (list_length.comp (points_pr p))
theorem realized_pr {c : X → Config} {i y t : X → ℕ}
    (p : Primrec c) (a : Primrec i) (b : Primrec y) (d : Primrec t) :
    PrimrecPred fun z => realized (c z) (i z) (y z) (t z) :=
  real_pr p (supply_pr p (ht_pr p)) a b d
theorem tree_pr {c : X → Config} {i y : X → ℕ} {l : X → LabelCode}
    (p : Primrec c) (a : Primrec i) (b : Primrec y) (d : Primrec l) :
    PrimrecPred fun z => oneTree (c z) (i z) (y z) (l z) := by
  have t := shapes_pr p a (radius_pr p)
  unfold oneTree
  apply prim_some t
  apply PrimrecPred.and (realized_pr (p.comp fst) (a.comp fst) (b.comp fst) snd)
  apply PrimrecPred.and _ (hit_pr (d.comp fst) (a.comp fst) snd)
  apply prim_all (t.comp fst)
  exact prim_imp (realized_pr (p.comp (fst.comp fst)) (a.comp (fst.comp fst))
    (b.comp (fst.comp fst)) snd) (mapTest_pr ((ht_pr p).comp (fst.comp fst))
    ((radius_pr p).comp (fst.comp fst)) snd (snd.comp fst))
#print axioms one_iff
end DirectTests.Finite
