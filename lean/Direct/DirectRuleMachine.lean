import DirectJointCode
open LanguageBase.Generation LanguageBase.Generation.Ordinary
open LanguageBase.Generation.Effective
namespace DirectTests.Finite
open Precision Primrec
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z]
open Direct Direct.Shape Direct.Pool
open Limits

attribute [local irreducible] conv enlarge realCode upCode
theorem bits_pr {c : X → Config} {l : X → List ℕ} (a : Primrec c) (b : Primrec l) :
    Primrec fun z => bits (c z) (l z) :=
  list_flatMap (grades_pr (ht_pr a))
    (list_map (shapes_pr (a.comp fst) snd (read_pr (b.comp fst) snd)) (pair (snd.comp fst) snd).to₂).to₂
theorem domain_pr {c : X → Config} (a : Primrec c) : Primrec fun z => domain (c z) := by
  have h : Primrec fun z : X × List ℕ => bits (c z.1) z.2 := bits_pr (a.comp fst) snd
  exact list_flatMap (lists_pr (list_range.comp (nat_add.comp (limit_pr a) (const 1)))
    (nat_add.comp (ht_pr a) (const 1))) (list_map (product_pr ((points_pr a).comp fst)
    (lists_pr h (list_length.comp h))) (pair (snd.comp fst) snd).to₂).to₂

variable {c : X → Config} {r u v : X → Raw} {i : X → ℕ}
theorem height_pr (p : Primrec r) (a : Primrec i) : Primrec fun z => heights (r z) (i z) :=
  read_pr (fst.comp p) a
theorem point_pr (p : Primrec r) : Primrec fun z => point (r z) := fst.comp (snd.comp p)
theorem mask_pr (p : Primrec r) : Primrec fun z => mask (r z) := snd.comp (snd.comp p)

theorem mask_test {P : X → ℕ → ℕ → Prop} (a : Primrec c) (p : Primrec r)
    (q : PrimrecPred fun z : (X × ℕ) × ℕ => P z.1.1 z.1.2 z.2) :
    PrimrecPred fun z => agreesMask (c z) (r z) (P z) := by
  unfold agreesMask
  apply prim_all (grades_pr (ht_pr a))
  apply prim_all (shapes_pr (a.comp fst) snd (height_pr (p.comp fst) snd))
  exact prim_iff (hit_pr ((mask_pr p).comp (fst.comp fst)) (snd.comp fst) snd) q

theorem start_pr (a : Primrec c) (p : Primrec r) :
    PrimrecPred fun z => startCode (c z) (r z) := by
  unfold startCode
  apply mask_test a p
  apply prim_some ((images_pr a).comp (fst.comp fst))
  have l : Primrec fun z : ((X × ℕ) × ℕ) × ℕ => z.1.1.1 := fst.comp (fst.comp fst)
  exact (image_pr (a.comp l) snd ((point_pr p).comp l)).and
    (mono_pr snd ((ht_pr a).comp l) (snd.comp fst))

theorem sameLevel_pr (a : Primrec c) (p : Primrec r) (q : Primrec u) :
    PrimrecPred fun z => sameLevel (c z) (r z) (u z) := by
  unfold sameLevel
  apply prim_all_lt (nat_add.comp (ht_pr a) (const 1))
  exact Primrec.eq.comp (height_pr (p.comp fst) snd) (height_pr (q.comp fst) snd)
theorem raiseLevel_pr (a : Primrec c) (p : Primrec r) (q : Primrec u) (b : Primrec i) :
    PrimrecPred fun z => raiseLevel (c z) (r z) (u z) (i z) := by
  unfold raiseLevel TCS178.inc TCS178.put
  apply prim_all_lt (nat_add.comp (ht_pr a) (const 1))
  exact Primrec.eq.comp (height_pr (p.comp fst) snd)
    (Primrec.ite (Primrec.eq.comp snd (b.comp fst))
      ((nat_add.comp (height_pr q b) (const 1)).comp fst) (height_pr (q.comp fst) snd))

theorem mulMask_pr {t : X → ℕ} (a : Primrec c) (p : Primrec u) (q : Primrec v)
    (b : Primrec i) (d : Primrec t) :
    PrimrecPred fun z => conv (c z) (i z) (heights (u z) (i z))
      (hit (mask (u z)) (i z)) (hit (mask (v z)) (i z)) (t z) :=
  conv_pr (P := fun z => hit (mask (u z)) (i z)) (Q := fun z => hit (mask (v z)) (i z))
    a b (height_pr p b) (hit_pr ((mask_pr p).comp fst) (b.comp fst) snd)
      (hit_pr ((mask_pr q).comp fst) (b.comp fst) snd) d

theorem productCode_pr (a : Primrec c) (p : Primrec r) (q : Primrec u) (d : Primrec v) :
    PrimrecPred fun z => byProduct (c z) (r z) (u z) (v z) := by
  unfold byProduct
  apply PrimrecPred.and (sameLevel_pr a p q)
  apply PrimrecPred.and (sameLevel_pr a q d)
  apply PrimrecPred.and (mulCode_pr (fst.comp a) (depth_pr a) (point_pr q) (point_pr d) (point_pr p))
  apply mask_test a p
  exact mulMask_pr (a.comp (fst.comp fst)) (q.comp (fst.comp fst))
    (d.comp (fst.comp fst)) (snd.comp fst) snd

theorem idem_pr (a : Primrec c) (q : Primrec u) :
    PrimrecPred fun z => idCode (c z) (u z) := by
  unfold idCode
  apply PrimrecPred.and (mulCode_pr (fst.comp a) (depth_pr a) (point_pr q) (point_pr q) (point_pr q))
  apply prim_all (grades_pr (ht_pr a))
  apply prim_all (shapes_pr (a.comp fst) snd (height_pr (q.comp fst) snd))
  exact prim_iff (mulMask_pr (a.comp (fst.comp fst)) (q.comp (fst.comp fst))
    (q.comp (fst.comp fst)) (snd.comp fst) snd) (hit_pr ((mask_pr q).comp (fst.comp fst)) (snd.comp fst) snd)

theorem replace_pr {P : X → ℕ → Prop} (a : Primrec c) (p : Primrec r) (q : Primrec u)
    (b : Primrec i) (g : PrimrecPred fun z : X × ℕ => P z.1 z.2) :
    PrimrecPred fun z => replaced (c z) (r z) (u z) (i z) (P z) := by
  unfold replaced
  apply mask_test a p
  have l : Primrec fun z : (X × ℕ) × ℕ => z.1.1 := fst.comp fst
  have e : PrimrecPred fun z : (X × ℕ) × ℕ => z.1.2 = i z.1.1 :=
    Primrec.eq.comp (snd.comp fst) (b.comp l)
  exact (e.and (g.comp (pair l snd))).or (e.not.and (hit_pr ((mask_pr q).comp l) (snd.comp fst) snd))

theorem raise_pr {T : X → SupplyTable} (a : Primrec c) (l : Primrec T) (p : Primrec r)
    (q : Primrec u) (b : Primrec i) :
    PrimrecPred fun z => byRaise (c z) (T z) (r z) (u z) (i z) := by
  unfold byRaise
  apply PrimrecPred.and (raiseLevel_pr a p q b)
  apply PrimrecPred.and (Primrec.eq.comp (point_pr p) (point_pr q))
  apply PrimrecPred.or
  · apply replace_pr a p q b
    exact up_pr (a.comp fst) ((mask_pr q).comp fst) (b.comp fst) ((height_pr q b).comp fst) snd
  apply PrimrecPred.and (idem_pr a q)
  apply replace_pr a p q b
  exact enlarge_pr (a.comp fst) (l.comp fst) ((mask_pr q).comp fst) ((point_pr q).comp fst)
    (b.comp fst) ((height_pr q b).comp fst) snd
end DirectTests.Finite
