import DirectRuleMachine
open LanguageBase.Generation LanguageBase.Generation.Ordinary
open LanguageBase.Generation.Effective
namespace DirectTests.Finite
open Precision Primrec
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z]
open Direct Direct.Shape Direct.Pool
open Limits

attribute [local irreducible] enlarge realCode upCode conv
variable {c : X → Config} {T : X → SupplyTable} {r : X → Raw} {l : X → List Raw}
theorem gen_pr (p : Primrec c) (a : Primrec T) (k : Primrec l) (b : Primrec r) :
    PrimrecPred fun z => generate (c z) (T z) (· ∈ l z) (r z) := by
  unfold generate
  apply PrimrecPred.or (mem_list.comp b k)
  apply PrimrecPred.or (start_pr p b)
  apply prim_some (domain_pr p)
  apply PrimrecPred.and (mem_list.comp snd (k.comp fst))
  apply PrimrecPred.or
  · apply prim_some ((domain_pr p).comp fst)
    exact (mem_list.comp snd (k.comp (fst.comp fst))).and
      (productCode_pr (p.comp (fst.comp fst)) (b.comp (fst.comp fst)) (snd.comp fst) snd)
  · have d : PrimrecPred fun z : (X × Raw) × ℕ => byRaise (c z.1.1) (T z.1.1) (r z.1.1) z.1.2 z.2 :=
      raise_pr (p.comp (fst.comp fst)) (a.comp (fst.comp fst)) (b.comp (fst.comp fst))
        (snd.comp fst) snd
    exact (prim_some (P := fun z i => byRaise (c z.1) (T z.1) (r z.1) z.2 i)
      (list_range.comp (nat_add.comp ((ht_pr p).comp fst) (const 1))) d).of_eq (by simp)

theorem joint_pr (p : Primrec c) (a : Primrec T) :
    Primrec fun z => jointCode (c z) (T z) :=
  rounds_pr (F := fun z l => generate (c z) (T z) (· ∈ l)) (domain_pr p)
    (gen_pr (p.comp (fst.comp fst)) (a.comp (fst.comp fst)) (snd.comp fst) snd)
    (list_length.comp (domain_pr p))

def entries (c : Config) : SupplyTable :=
  (low (ht c)).flatMap fun i =>
    ((points c).product (allSlots (ht c) (images c) i (limit c))).map (fun z => (i,z))
def offers (c : Config) (T : SupplyTable) (y a : ℕ) :=
  atImage (color a) y c ∧
  (∀ j ∈ low (ht c), ∀ t ∈ requests a j, realCode c T j y t) ∧
  ∃ r ∈ jointCode c T, point r = y ∧
    (∀ j < ht c+1, heights r j = param a j) ∧
    ∀ j ∈ low (ht c), param a j ≤ depth c → ∀ t ∈ requests a j, hit (mask r) j t

open Classical in
noncomputable def supplyCode (c : Config) (d : ℕ) : SupplyTable :=
  Nat.rec (entries c) (fun _ T => (entries c).filter fun z => decide (offers c T z.2.1 z.2.2)) d
noncomputable def jobs (c : Config) := jointCode c (supplyCode c (ht c))

theorem entries_pr (p : Primrec c) : Primrec fun z => entries (c z) :=
  list_flatMap (grades_pr (ht_pr p)) (list_map (product_pr ((points_pr p).comp fst)
    (allSlots_pr ((ht_pr p).comp fst) ((images_pr p).comp fst) snd ((limit_pr p).comp fst)))
    (pair (snd.comp fst) snd).to₂).to₂

theorem param_pr {a i : X → ℕ} (p : Primrec a) (b : Primrec i) :
    Primrec fun z => param (a z) (i z) := fst.comp (atSlot_pr p b)
theorem req_pr {a i : X → ℕ} (p : Primrec a) (b : Primrec i) :
    Primrec fun z => requests (a z) (i z) := snd.comp (atSlot_pr p b)

theorem offers_pr {y a : X → ℕ} (p : Primrec c) (k : Primrec T) (b : Primrec y) (d : Primrec a) :
    PrimrecPred fun z => offers (c z) (T z) (y z) (a z) := by
  unfold offers
  apply PrimrecPred.and (image_pr p (color_pr d) b)
  apply PrimrecPred.and
  · apply prim_all (grades_pr (ht_pr p))
    apply prim_all (req_pr (d.comp fst) snd)
    exact real_pr (p.comp (fst.comp fst)) (k.comp (fst.comp fst)) (snd.comp fst)
      (b.comp (fst.comp fst)) snd
  apply prim_some (joint_pr p k)
  apply PrimrecPred.and (Primrec.eq.comp (point_pr snd) (b.comp fst))
  apply PrimrecPred.and
  · apply prim_all_lt (nat_add.comp ((ht_pr p).comp fst) (const 1))
    exact Primrec.eq.comp (height_pr (snd.comp fst) snd) (param_pr (d.comp (fst.comp fst)) snd)
  apply prim_all ((grades_pr (ht_pr p)).comp fst)
  apply prim_imp (nat_le.comp (param_pr (d.comp (fst.comp fst)) snd) ((depth_pr p).comp (fst.comp fst)))
  apply prim_all (req_pr (d.comp (fst.comp fst)) snd)
  exact hit_pr (mask_pr (snd.comp (fst.comp fst))) (snd.comp fst) snd

theorem supply_pr {d : X → ℕ} (p : Primrec c) (b : Primrec d) :
    Primrec fun z => supplyCode (c z) (d z) := by
  classical
  let f := fun (x : X) (s : ℕ × SupplyTable) =>
    (entries (c x)).filter fun z => decide (offers (c x) s.2 z.2.1 z.2.2)
  have a : Primrec₂ f := by
    change Primrec (fun z : X × ℕ × SupplyTable => f z.1 z.2)
    unfold f
    apply prim_filter ((entries_pr p).comp fst)
    exact offers_pr (p.comp (fst.comp fst)) (snd.comp (snd.comp fst))
      (fst.comp (snd.comp snd)) (snd.comp (snd.comp snd))
  exact (nat_rec (entries_pr p) a).comp Primrec.id b

theorem jobs_pr (p : Primrec c) : Primrec fun z => jobs (c z) :=
  joint_pr p (supply_pr p (ht_pr p))
#print axioms jobs_pr
end DirectTests.Finite
