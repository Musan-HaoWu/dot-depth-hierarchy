import DirectTruthCode
open LanguageBase.Generation LanguageBase.Generation.Ordinary
open LanguageBase.Generation.Effective
namespace DirectTests.Finite
open Precision Primrec
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z]
open Direct Direct.Shape Direct.Pool
open Limits

theorem ht_pr {c : X → Config} (p : Primrec c) :
    Primrec (fun z => ht (c z)) := ((fst.comp snd).comp fst).comp p
theorem depth_pr {c : X → Config} (p : Primrec c) :
    Primrec (fun z => depth (c z)) := (fst.comp snd).comp p
theorem images_pr {c : X → Config} (p : Primrec c) :
    Primrec (fun z => images (c z)) := ((fst.comp snd).comp snd).comp p
theorem points_pr {c : X → Config} (p : Primrec c) :
    Primrec (fun z => points (c z)) := (((fst.comp snd).comp snd).comp snd).comp p
theorem limit_pr {c : X → Config} (p : Primrec c) :
    Primrec (fun z => limit (c z)) := (((snd.comp snd).comp snd).comp snd).comp p
theorem order_pr {c : X → Config} {i u v : X → ℕ} (p : Primrec c)
    (a : Primrec i) (b : Primrec u) (d : Primrec v) :
    PrimrecPred fun z => orderCode (c z) (i z) (u z) (v z) :=
  test_pr (fst.comp (fst.comp p)) a (nat_sub.comp (depth_pr p) (const 1)) (word_pr b) (word_pr d)
theorem image_pr {c : X → Config} {u v : X → ℕ} (p : Primrec c)
    (b : Primrec u) (d : Primrec v) :
    PrimrecPred fun z => atImage (u z) (v z) (c z) :=
  equiv_pr (fst.comp p) (const 0) (word_pr b) (word_pr d)

theorem realStep_pr {c : X → Config} {T : X → SupplyTable} {i : X → ℕ}
    {L : X → List (ℕ × ℕ)} {w : X → ℕ × ℕ} (p : Primrec c) (a : Primrec T)
    (b : Primrec i) (l : Primrec L) (d : Primrec w) :
    PrimrecPred fun z => realStep (c z) (T z) (i z) (L z) (w z) := by
  unfold realStep
  apply prim_some (points_pr p)
  apply PrimrecPred.and (order_pr (p.comp fst) (b.comp fst) (fst.comp (d.comp fst)) snd)
  apply PrimrecPred.and
  · apply prim_all (roots_pr (snd.comp (d.comp fst)))
    apply prim_some ((points_pr p).comp (fst.comp fst))
    have f : Primrec fun z : ((X × ℕ) × ℕ) × ℕ => z.1.1.1 := fst.comp (fst.comp fst)
    exact (order_pr (p.comp f) (b.comp f) (snd.comp (fst.comp fst)) snd).and
      ((order_pr (p.comp f) (b.comp f) snd (snd.comp (fst.comp fst))).and
        (mem_list.comp (pair (b.comp f) (pair snd (snd.comp fst))) (a.comp f)))
  · apply prim_all (sons_pr (snd.comp (d.comp fst)))
    exact mem_list.comp (pair (snd.comp fst) snd) (l.comp (fst.comp fst))
theorem real_pr {c : X → Config} {T : X → SupplyTable} {i u t : X → ℕ}
    (p : Primrec c) (a : Primrec T) (b : Primrec i) (v : Primrec u) (d : Primrec t) :
    PrimrecPred fun z => realCode (c z) (T z) (i z) (u z) (t z) := by
  apply mem_list.comp (pair v d)
  apply rounds_pr (F := fun z => realStep (c z) (T z) (i z))
    (product_pr (points_pr p) (list_range.comp (nat_add.comp d (const 1))))
    _ (nat_add.comp d (const 1))
  exact realStep_pr (p.comp (fst.comp fst)) (a.comp (fst.comp fst)) (b.comp (fst.comp fst))
    (snd.comp fst) snd
end DirectTests.Finite
