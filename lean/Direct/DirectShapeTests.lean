import DirectZipCode
open LanguageBase.Generation LanguageBase.Generation.Ordinary
open LanguageBase.Generation.Effective
namespace DirectTests.Finite
open Precision Primrec
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z]
open Direct Direct.Shape Direct.Pool

def prodStep (x : Input) (l : List Triple) (r : Bool) (a b c : ℕ) :=
  (r = true ∧ mulCode x 0 (color a) (color b) (color c) ∧
    ∀ j < x.2.1+1, param a j = param b j ∧ param a j = param c j ∧
      aligned (triple l false) (requests a j) (requests b j) (requests c j)) ∨
  (r = false ∧ aligned (triple l true) (roots a) (roots b) (roots c) ∧
    aligned (triple l false) (sons a) (sons b) (sons c))
def mapStep (h n : ℕ) (l : List Double) (r : Bool) (a b : ℕ) :=
  (r = true ∧ color a = color b ∧
    ∀ j < h+1, min (param a j) n = param b j ∧
      Copy (double l false) (requests a j) (requests b j)) ∨
  (r = false ∧ ((∃ t ∈ sons b, double l false a t) ∨
    (Copy (double l true) (roots a) (roots b) ∧ ∀ t ∈ sons a, double l false t b)))

noncomputable def triples (x : Input) (n : ℕ) :=
  let R := List.range (n+1)
  rounds ([true,false].product (R.product (R.product R)))
    (fun l r => prodStep x l r.1 r.2.1 r.2.2.1 r.2.2.2)

noncomputable def doubles (h n b : ℕ) :=
  let R := List.range (b+1)
  rounds ([true,false].product (R.product R))
    (fun l r => mapStep h n l r.1 r.2.1 r.2.2)

def prodTest (x : Input) (a b c : ℕ) :=
  triple (triples x (a+b+c) (a+b+c+1)) false a b c
def mapTest (h n a b : ℕ) :=
  double (doubles h n (a+b) (a+b+1)) false a b

theorem prodStep_pr {x : X → Input} {L : X → List Triple} {r : X → Bool} {a b c : X → ℕ}
    (p : Primrec x) (t : Primrec L) (d : Primrec r) (u : Primrec a)
    (v : Primrec b) (w : Primrec c) :
    PrimrecPred fun z => prodStep (x z) (L z) (r z) (a z) (b z) (c z) := by
  unfold prodStep
  apply PrimrecPred.or
  · apply PrimrecPred.and (Primrec.eq.comp d (const true))
    apply PrimrecPred.and (mulCode_pr p (const 0) (color_pr u) (color_pr v) (color_pr w))
    apply prim_all_lt (nat_add.comp (fst.comp (snd.comp p)) (const 1))
    have slotP {s : X → ℕ} (g : Primrec s) :
        Primrec (fun z : X × ℕ => atSlot (s z.1) z.2) := atSlot_pr (g.comp fst) snd
    exact (Primrec.eq.comp (fst.comp (slotP u)) (fst.comp (slotP v))).and
      ((Primrec.eq.comp (fst.comp (slotP u)) (fst.comp (slotP w))).and
        (aligned_pr (t.comp fst) false (snd.comp (slotP u)) (snd.comp (slotP v)) (snd.comp (slotP w))))
  · exact (Primrec.eq.comp d (const false)).and
      ((aligned_pr t true (roots_pr u) (roots_pr v) (roots_pr w)).and
        (aligned_pr t false (sons_pr u) (sons_pr v) (sons_pr w)))

theorem mapStep_pr {h n : X → ℕ} {L : X → List Double} {r : X → Bool} {a b : X → ℕ}
    (p : Primrec h) (m : Primrec n) (t : Primrec L) (d : Primrec r) (u : Primrec a) (v : Primrec b) :
    PrimrecPred fun z => mapStep (h z) (n z) (L z) (r z) (a z) (b z) := by
  unfold mapStep
  apply PrimrecPred.or
  · apply PrimrecPred.and (Primrec.eq.comp d (const true))
    apply PrimrecPred.and (Primrec.eq.comp (color_pr u) (color_pr v))
    apply prim_all_lt (nat_add.comp p (const 1))
    have slotP {s : X → ℕ} (g : Primrec s) :
        Primrec (fun z : X × ℕ => atSlot (s z.1) z.2) := atSlot_pr (g.comp fst) snd
    exact (Primrec.eq.comp (nat_min.comp (fst.comp (slotP u)) (m.comp fst)) (fst.comp (slotP v))).and
      (copy_pr (t.comp fst) false (snd.comp (slotP u)) (snd.comp (slotP v)))
  · apply PrimrecPred.and (Primrec.eq.comp d (const false))
    apply PrimrecPred.or
    · apply prim_some (sons_pr v)
      exact mem_list.comp (pair (const false) (pair (u.comp fst) snd)) (t.comp fst)
    apply PrimrecPred.and (copy_pr t true (roots_pr u) (roots_pr v))
    apply prim_all (sons_pr u)
    exact mem_list.comp (pair (const false) (pair snd (v.comp fst))) (t.comp fst)

theorem prodTest_pr {x : X → Input} {a b c : X → ℕ} (p : Primrec x)
    (u : Primrec a) (v : Primrec b) (w : Primrec c) :
    PrimrecPred fun z => prodTest (x z) (a z) (b z) (c z) := by
  have d := nat_add.comp (nat_add.comp (nat_add.comp u v) w) (const 1)
  have g := list_range.comp d
  apply mem_list.comp (pair (const false) (pair u (pair v w)))
  apply rounds_pr (F := fun x' l (r : Triple) => prodStep (x x') l r.1 r.2.1 r.2.2.1 r.2.2.2)
    (product_pr (const [true,false]) (product_pr g (product_pr g g))) _ d
  exact prodStep_pr (p.comp (fst.comp fst)) (snd.comp fst) (fst.comp snd)
    (fst.comp (snd.comp snd)) (fst.comp (snd.comp (snd.comp snd))) (snd.comp (snd.comp (snd.comp snd)))

theorem mapTest_pr {h n a b : X → ℕ} (p : Primrec h) (m : Primrec n)
    (u : Primrec a) (v : Primrec b) :
    PrimrecPred fun z => mapTest (h z) (n z) (a z) (b z) := by
  have d := nat_add.comp (nat_add.comp u v) (const 1)
  have g := list_range.comp d
  apply mem_list.comp (pair (const false) (pair u v))
  apply rounds_pr (F := fun z l (r : Double) => mapStep (h z) (n z) l r.1 r.2.1 r.2.2)
    (product_pr (const [true,false]) (product_pr g g)) _ d
  exact mapStep_pr (p.comp (fst.comp fst)) (m.comp (fst.comp fst)) (snd.comp fst)
    (fst.comp snd) (fst.comp (snd.comp snd)) (snd.comp (snd.comp snd))
end DirectTests.Finite
