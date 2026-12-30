import DirectRowCheck
open LanguageBase.Generation LanguageBase.Generation.Ordinary
open LanguageBase.Generation.Effective
namespace DirectTests.Finite
open Precision Primrec
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z]
open Direct Direct.Shape Direct.Pool
open Limits
open Tower
attribute [local irreducible] jobs shapes oneTree
def ceilingN (h : ℕ) (p t : List ℕ) :=
  Cost.largest (List.range (h+1)) (bounds p t)
def setup (x : Input) (k : ℕ) (L U : List C) (p t : List ℕ) : Config :=
  (x,k,L.map Encodable.encode,U.map Encodable.encode,ceilingN x.2.1 p t)

variable {c d : X → Config} {j : X → ℕ} {r s : X → Raw} {p t : X → List ℕ}

theorem bounds_pr {i : X → ℕ} (a : Primrec p) (b : Primrec t) (e : Primrec i) :
    Primrec fun z => bounds (p z) (t z) (i z) :=
  read_pr b (read_pr a e)
theorem ceiling_pr {h : X → ℕ} (n : Primrec h) (a : Primrec p) (b : Primrec t) :
    Primrec fun z => ceilingN (h z) (p z) (t z) :=
  list_foldr (h := fun _ z => max z.1 z.2)
    (list_map (list_range.comp (nat_add.comp n (const 1)))
      (bounds_pr (a.comp fst) (b.comp fst) snd).to₂)
    (const 0) (nat_max.comp (fst.comp snd) (snd.comp snd)).to₂

theorem setup_pr {x : X → Input} {u : X → ℕ} {L U : X → List C}
    (q : Primrec x) (m : Primrec u) (l : Primrec L) (v : Primrec U)
    (a : Primrec p) (b : Primrec t) :
    Primrec fun z => setup (x z) (u z) (L z) (U z) (p z) (t z) :=
  pair q (pair m (pair (list_map l (Primrec.encode.comp snd).to₂)
    (pair (list_map v (Primrec.encode.comp snd).to₂) (ceiling_pr (fst.comp (snd.comp q)) a b))))

theorem validOld_pr (l : Primrec c) (m : Primrec j) (a : Primrec p) (b : Primrec t) (u : Primrec r) :
    PrimrecPred fun z => validOld (c z) (j z) (bounds (p z) (t z)) (r z) := by
  unfold validOld
  apply prim_all_lt (nat_add.comp (ht_pr l) (const 1))
  exact (prim_imp (nat_lt.comp (m.comp fst) snd) (nat_le.comp (height_pr (u.comp fst) snd)
    (bounds_pr (a.comp fst) (b.comp fst) snd))).and
    (prim_imp (nat_le.comp snd (m.comp fst)) (Primrec.eq.comp (height_pr (u.comp fst) snd) (const 0)))
theorem extends_pr (l : Primrec c) (m : Primrec j) (a : Primrec p) (b : Primrec t)
    (u : Primrec r) (v : Primrec s) :
    PrimrecPred fun z => extendsTo (c z) (j z) (bounds (p z) (t z)) (r z) (s z) := by
  unfold extendsTo fill
  apply prim_all_lt (nat_add.comp (ht_pr l) (const 1))
  exact Primrec.eq.comp (height_pr (v.comp fst) snd)
    (Primrec.ite (nat_le.comp snd (m.comp fst))
      (bounds_pr (a.comp fst) (b.comp fst) snd) (height_pr (u.comp fst) snd))

theorem above_pr {h : X → ℕ} (a : Primrec h) (b : Primrec j) :
    Primrec fun z => above (h z) (j z) := by
  unfold above
  apply prim_filter (list_range.comp (nat_add.comp a (const 1)))
  exact nat_lt.comp (b.comp fst) snd

theorem copyOld_pr (l : Primrec c) (m : Primrec j) (u : Primrec r) (v : Primrec s) :
    PrimrecPred fun z => copyOld (c z) (j z) (r z) (s z) := by
  unfold copyOld
  apply prim_all (above_pr (ht_pr l) m)
  apply prim_all (shapes_pr (l.comp fst) snd (height_pr (u.comp fst) snd))
  exact prim_imp (hit_pr ((mask_pr u).comp (fst.comp fst)) (snd.comp fst) snd)
    (hit_pr ((mask_pr v).comp (fst.comp fst)) (snd.comp fst) snd)

theorem checkAt_pr (l : Primrec c) (e : Primrec d) (m : Primrec j) (a : Primrec p) (b : Primrec t) :
    PrimrecPred fun z => checkAt (c z) (d z) (j z) (bounds (p z) (t z)) := by
  unfold checkAt
  apply prim_all (jobs_pr l)
  apply prim_imp (validOld_pr (l.comp fst) (m.comp fst) (a.comp fst) (b.comp fst) snd)
  apply prim_some ((jobs_pr e).comp fst)
  have y : Primrec fun z : (X × Raw) × Raw => z.1.1 := fst.comp fst
  apply PrimrecPred.and (extends_pr (l.comp y) (m.comp y) (a.comp y) (b.comp y) (snd.comp fst) snd)
  apply PrimrecPred.and (image_pr (l.comp y) (point_pr snd) (point_pr (snd.comp fst)))
  apply PrimrecPred.and (copyOld_pr (l.comp y) (m.comp y) (snd.comp fst) snd)
  apply prim_all ((grades_pr m).comp y)
  exact tree_pr ((l.comp y).comp fst) snd (point_pr (snd.comp (fst.comp fst))) (mask_pr (snd.comp fst))
#print axioms checkAt_pr
end DirectTests.Finite
