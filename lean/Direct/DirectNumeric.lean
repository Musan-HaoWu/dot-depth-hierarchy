import DirectEnumeration
open LanguageBase.Generation LanguageBase.Generation.Ordinary
open LanguageBase.Generation.Effective
namespace DirectTests.Finite
open Precision Primrec
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z]
open Direct Direct.Shape Direct.Pool

theorem book_pr {E : X → Index} {j n : X → ℕ} (e : Primrec E) (b : Primrec j) (m : Primrec n) :
    Primrec (fun x => book (E x) (j x) (n x)) :=
  option_getD.comp (list_getElem?.comp
    (option_getD.comp (list_getElem?.comp e b) (const [])) m) (const [])

theorem slot_pr {E : X → Index} {n i j : X → ℕ} (e : Primrec E) (m : Primrec n)
    (l : Primrec i) (b : Primrec j) : Primrec (fun x => slot (E x) (n x) (i x) (j x)) := by
  unfold slot
  apply Primrec.ite (nat_lt.comp l b) _ (const _)
  have a : Primrec fun z : X × ℕ => book (E z.1) (j z.1) z.2 :=
    book_pr (e.comp fst) (b.comp fst) snd
  exact list_flatMap (list_range.comp (nat_add.comp m (const 1)))
    (list_map (lists_pr a (list_length.comp a)) (pair (snd.comp fst) snd).to₂).to₂

theorem alphabet_pr {S : X → List ℕ} {E : X → Index} {h i n : X → ℕ}
    (b : Primrec h) (a : Primrec S) (e : Primrec E) (l : Primrec i) (m : Primrec n) :
    Primrec fun x => alphabet (h x) (S x) (E x) (i x) (n x) := by
  have r : Primrec (fun x => combos ((List.range (h x+1)).map (slot (E x) (n x) (i x)))) :=
    combos_pr (list_map (list_range.comp (nat_add.comp b (const 1)))
      (slot_pr (e.comp fst) (m.comp fst) (l.comp fst) snd).to₂)
  exact distinct_pr (list_flatMap a (list_map (r.comp fst)
    (Primrec.encode.comp (pair (snd.comp fst) snd)).to₂).to₂)

theorem group_pr {S : X → List ℕ} {E : X → Index} {h i n : X → ℕ}
    (b : Primrec h) (a : Primrec S) (e : Primrec E) (l : Primrec i) (m : Primrec n) :
    Primrec fun x => group (h x) (S x) (E x) (i x) (n x) := by
  have r := alphabet_pr b a e l m
  exact distinct_pr (forest_pr r (nat_mul.comp (nat_add.comp m (const 1)) (list_length.comp r)))

theorem schedule_pr {S : X → List ℕ} {h n d : X → ℕ}
    (b : Primrec h) (m : Primrec n) (a : Primrec S) (r : Primrec d) :
    Primrec fun x => schedule (h x) (n x) (S x) (d x) := by
  let g := fun (x : X) (z : ℕ × Index) => (List.range (h x+1)).map
    (fun i => (List.range (n x+1)).map (group (h x) (S x) z.2 i))
  have f : Primrec₂ g := by
    have t : Primrec (fun z : (((X × ℕ × Index) × ℕ) × ℕ) => z.1.1.1) :=
      fst.comp (fst.comp fst)
    exact (list_map ((list_range.comp (nat_add.comp b (const 1))).comp fst)
      (list_map ((list_range.comp (nat_add.comp m (const 1))).comp (fst.comp fst))
        (group_pr (b.comp t) (a.comp t) (snd.comp (snd.comp (fst.comp fst)))
          (snd.comp fst) snd).to₂).to₂).to₂
  exact (nat_rec (const []) f).comp Primrec.id r

theorem names_pr {S : X → List ℕ} {h i n : X → ℕ}
    (b : Primrec h) (a : Primrec S) (l : Primrec i) (m : Primrec n) :
    Primrec fun x => names (h x) (S x) (i x) (n x) :=
  book_pr (schedule_pr b m a b) l m

theorem power_pr : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.mp Nat.Primrec.pow
theorem grades_pr {h : X → ℕ} (b : Primrec h) :
    Primrec (fun x => low (h x)) := by
  unfold low above
  apply prim_filter (list_range.comp (nat_add.comp b (const 1)))
  exact nat_lt.comp (const 0) snd

def threshold (h : ℕ) (S : List ℕ) (r : ℕ) :=
  r + Cost.largest (low h) (fun i => 2 ^ (names h S i r).length)
theorem threshold_pr {S : X → List ℕ} {h r : X → ℕ}
    (b : Primrec h) (a : Primrec S) (m : Primrec r) :
    Primrec fun x => threshold (h x) (S x) (r x) :=
  nat_add.comp m (list_foldr (h := fun _ z => max z.1 z.2)
    (list_map (grades_pr b) (power_pr.comp (const 2) (list_length.comp
      (names_pr (b.comp fst) (a.comp fst) snd (m.comp fst)))).to₂)
    (const 0) (nat_max.comp (fst.comp snd) (snd.comp snd)).to₂)
theorem threshold_eq {M : Type} {B : Limits} {f : M → ℕ} {S : List ℕ}
    (u : Function.Injective f) (a : Lists (fun _ => True) f S)
    (e : B.Exact M) (r : ℕ) : threshold B.h S r = B.theta r := by
  unfold threshold Limits.theta Cost.largest
  congr 2
  exact List.map_congr_left (fun i m => congrArg (fun z : ℕ => (2 : ℕ) ^ z)
    (names_spec u a e m r).2)
#print axioms threshold_pr
#print axioms threshold_eq
end DirectTests.Finite
