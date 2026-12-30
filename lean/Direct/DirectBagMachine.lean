import DirectBagCodes
open LanguageBase.Generation LanguageBase.Generation.Ordinary
open LanguageBase.Generation.Effective
namespace DirectTests.Finite
open Precision Primrec
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z]
open Direct Direct.Shape Direct.Pool
open Limits

theorem shapes_pr {c : X → Config} {i n : X → ℕ} (p : Primrec c) (a : Primrec i) (b : Primrec n) :
    Primrec fun z => shapes (c z) (i z) (n z) := names_pr (ht_pr p) (images_pr p) a b
theorem hit_pr {l : X → LabelCode} {i n : X → ℕ} (p : Primrec l) (a : Primrec i) (b : Primrec n) :
    PrimrecPred fun z => hit (l z) (i z) (n z) := mem_list.comp (pair a b) p
theorem conv_pr {c : X → Config} {i n t : X → ℕ} {P Q : X → ℕ → Prop}
    (a : Primrec c) (b : Primrec i) (d : Primrec n)
    (u : PrimrecPred fun z : X × ℕ => P z.1 z.2) (v : PrimrecPred fun z : X × ℕ => Q z.1 z.2)
    (w : Primrec t) : PrimrecPred fun z => conv (c z) (i z) (n z) (P z) (Q z) (t z) := by
  unfold conv
  apply prim_some (shapes_pr a b d)
  apply prim_some ((shapes_pr a b d).comp fst)
  exact (prodTest_pr ((fst.comp a).comp (fst.comp fst)) (snd.comp fst) snd (w.comp (fst.comp fst))).and
    ((u.comp fst).and (v.comp (pair (fst.comp fst) snd)))
theorem up_pr {c : X → Config} {l : X → LabelCode} {i n t : X → ℕ}
    (a : Primrec c) (p : Primrec l) (b : Primrec i) (d : Primrec n) (w : Primrec t) :
    PrimrecPred fun z => upCode (c z) (l z) (i z) (n z) (t z) := by
  unfold upCode
  apply prim_some (shapes_pr a b d)
  exact (hit_pr (p.comp fst) (b.comp fst) snd).and
    (mapTest_pr ((ht_pr a).comp fst) (d.comp fst) (w.comp fst) snd)
attribute [local irreducible] conv upCode realCode
theorem enlarge_pr {c : X → Config} {T : X → SupplyTable} {l : X → LabelCode} {x i n t : X → ℕ}
    (a : Primrec c) (r : Primrec T) (p : Primrec l) (s : Primrec x)
    (b : Primrec i) (d : Primrec n) (w : Primrec t) :
    PrimrecPred fun z => enlarge (c z) (T z) (l z) (x z) (i z) (n z) (t z) := by
  unfold enlarge
  let f : X → ℕ → Prop := fun z => upCode (c z) (l z) (i z) (n z)
  let g := fun z => realCode (c z) (T z) (i z) (x z)
  have k : PrimrecPred fun z : X × ℕ => f z.1 z.2 :=
    up_pr (a.comp fst) (p.comp fst) (b.comp fst) (d.comp fst) snd
  have h : PrimrecPred fun z : X × ℕ => g z.1 z.2 :=
    real_pr (a.comp fst) (r.comp fst) (b.comp fst) (s.comp fst) snd
  let j := fun z => conv (c z) (i z) (n z+1) (f z) (g z)
  have e : PrimrecPred fun z : X × ℕ => j z.1 z.2 :=
    conv_pr (X := X × ℕ) (P := fun z => f z.1) (Q := fun z => g z.1) (a.comp fst) (b.comp fst)
      ((nat_add.comp d (const 1)).comp fst) (k.comp (pair (fst.comp fst) snd))
      (h.comp (pair (fst.comp fst) snd)) snd
  exact conv_pr (X := X) (P := j) (Q := f) a b (nat_add.comp d (const 1)) e k w
end DirectTests.Finite
