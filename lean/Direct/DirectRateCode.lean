import DirectVectorTest
import DirectSupport

/-! Uniform computations on a finite input x. The sole unbounded search in these
numerical subroutines is the verified selection of complete quotient tables. -/
open LanguageBase.Generation LanguageBase.Generation.Ordinary
open LanguageBase.Generation.Effective
namespace DirectTests.Finite.Rates
open Direct Direct.Limits Computable
set_option autoImplicit false
set_option maxHeartbeats 350000
noncomputable section
variable {X : Type} [Primcodable X]

def tableAt : Input × ℕ → List C := representatives.choose
theorem tableAt_comp : Computable tableAt := representatives.choose_spec.1
theorem tableAt_spec (x : Input) (k : ℕ) : reps x k (tableAt (x,k)) :=
  representatives.choose_spec.2 (x,k)

def points (x : Input) (k : ℕ) := (tableAt (x,k)).length
def values (x : Input) := (tableAt (x,0)).map Encodable.encode
def radius (x : Input) (p : ℕ) := 2 ^ points x p
def count (x : Input) (i n : ℕ) := (names x.2.1 (values x) i n).length
def slots (x : Input) (i n : ℕ) := (n+1)*(allSlots x.2.1 (values x) i n).length
def theta (x : Input) (n : ℕ) := threshold x.2.1 (values x) n
def minimum (x : Input) (j r : ℕ) := r + 2 ^ count x j r
/-- The precision of a binary cut is independent of the slot budget. -/
def next (x : Input) (_i n k : ℕ) :=
  max k n + 1 + 2 * points x (max k n + 1) + 1
def iter (x : Input) (i n k a : ℕ) : ℕ :=
  Nat.rec k (fun _ d => next x i n d) a
def split (x : Input) (i n k l : ℕ) := iter x i n k (l-1)
def power (x : Input) (j r q : ℕ) :=
  split x j r q (Observation.fac (2 ^ count x j r))
def rounds (x : Input) (j r k v : ℕ) :=
  layers (points x k) x.2.1 (theta x v) (2 ^ count x j r)
def cover (x : Input) (j r k v q : ℕ) := iter x j r q (rounds x j r k v)
def single (x : Input) (j r k v : ℕ) : ℕ :=
  Nat.rec (cover x j r k 0 k)
    (fun t d => cover x j r k (t+1) (power x j r d)) v

def oldMass (h : ℕ) (u : List ℕ) (i : ℕ) :=
  ((low h).map (fun j => if j = i then 0 else readList u j)).sum
def rate (x : Input) (u : List ℕ) (i p k : ℕ) :=
  single x i (radius x p) k (oldMass x.2.1 u i)
def restrictList (u : List ℕ) (I : Grades) :=
  (List.range u.length).map (fun j => if j ∈ I then readList u j else 0)

/-- Read the grades backwards. The unprocessed suffix of the reversed
list consists precisely of the current grade and its predecessors. -/
def backwards (x : Input) (u : List ℕ) (p k : ℕ) (I l : Grades) : ℕ → ℕ :=
  Nat.rec k (fun t q => rate x (restrictList u (l.drop t ++ I)) (readList l t) p q)
def add (x : Input) (u : List ℕ) (p k : ℕ) (I J : Grades) :=
  backwards x u p k I J.reverse J.length

theorem read_restrict (u : List ℕ) (I : Grades) :
    readList (restrictList u I) = Tower.visible I (readList u) := by
  funext i
  by_cases h : i < u.length
  · simp [restrictList,readList,Tower.visible,h]
  · have e : (restrictList u I).length ≤ i := by simp [restrictList]; omega
    simp [readList,Tower.visible,List.getElem?_eq_none e,List.getElem?_eq_none (Nat.le_of_not_lt h)]

theorem add_cons (x : Input) (u : List ℕ) (p k : ℕ) (I : Grades) (i : ℕ) (J : Grades) :
    add x u p k I (i :: J) =
      rate x (restrictList u (i::I)) i p (add x u p k (i::I) J) := by
  have step (l : Grades) (t) (ht : t ≤ l.length) :
      backwards x u p k I (l ++ [i]) t = backwards x u p k (i::I) l t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      have lt : t < l.length := ht
      change rate x (restrictList u ((l ++ [i]).drop t ++ I)) (readList (l ++ [i]) t) p
        (backwards x u p k I (l ++ [i]) t) = rate x (restrictList u (l.drop t ++ i :: I))
        (readList l t) p (backwards x u p k (i::I) l t)
      rw [ih (by omega),List.drop_append_of_le_length (by omega),List.append_assoc]
      simp [readList,List.getElem?_append_left lt]
  rw [add,List.reverse_cons,List.length_cons]
  change rate x (restrictList u ((J.reverse ++ [i]).drop J.length ++ I))
    (readList (J.reverse ++ [i]) J.length) p
    (backwards x u p k I (J.reverse ++ [i]) J.length) = _
  rw [step _ _ (by simp)]
  have g : (J.reverse ++ [i]).drop J.length = [i] := by
    simp
  rw [g]
  simp [readList,add]

theorem height_pr {a : X → ℕ} (ha : Primrec a) :
    Primrec fun x => Colour.height (a x) :=
  Primrec.nat_mul.comp (Primrec.const 3) ha

theorem fac_pr : Primrec Observation.fac := by
  have h : Primrec₂ (fun (_ : ℕ) (z : ℕ × ℕ) => (z.1+1)*z.2) :=
    (Primrec.nat_mul.comp (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.const 1)) (Primrec.snd.comp Primrec.snd)).to₂
  refine (Primrec.nat_rec' Primrec.id (Primrec.const 1) h).of_eq ?_
  intro n
  change Nat.rec (motive := fun _ => ℕ) 1 (fun i (d : ℕ) => (i+1)*d) n = _
  induction n with
  | zero => rfl
  | succ n ih => rw [Observation.fac, ← ih]

theorem pieces_pr : Primrec pieces := by
  have b := power_pr.comp (Primrec.const 2) (Primrec.id (α := ℕ))
  exact Primrec.nat_add.comp (Primrec.nat_mul.comp Primrec.id
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) b) (Primrec.const 1))) b

theorem layers_pr {m h t b : X → ℕ}
    (a : Primrec m) (c : Primrec h) (d : Primrec t) (e : Primrec b) :
    Primrec fun z => layers (m z) (h z) (t z) (b z) :=
  Primrec.nat_mul.comp (height_pr (Primrec.nat_mul.comp a
    (power_pr.comp (Primrec.nat_add.comp d (Primrec.const 1))
      (Primrec.nat_add.comp c (Primrec.const 1)))))
    (Primrec.nat_max.comp (Primrec.const 1)
      (Primrec.nat_sub.comp (pieces_pr.comp e) (Primrec.const 1)))

theorem oldMass_pr {h i : X → ℕ} {u : X → List ℕ}
    (a : Primrec h) (b : Primrec u) (c : Primrec i) :
    Primrec fun z => oldMass (h z) (u z) (i z) := by
  unfold oldMass
  simp only [List.sum_eq_foldr]
  exact Primrec.list_foldr (h := fun _ z => z.1 + z.2)
    (Primrec.list_map (grades_pr a) (Primrec.ite (Primrec.eq.comp Primrec.snd (c.comp Primrec.fst))
      (Primrec.const 0) (read_pr (b.comp Primrec.fst) Primrec.snd)).to₂)
    (Primrec.const 0) (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd)).to₂

variable {x : X → Input} {i n k q l v : X → ℕ}
theorem points_comp (a : Computable x) (b : Computable k) :
    Computable fun z => points (x z) (k z) :=
  Primrec.list_length.to_comp.comp (tableAt_comp.comp (a.pair b))
theorem values_comp (a : Computable x) : Computable fun z => values (x z) :=
  (Primrec.list_map Primrec.id (Primrec.encode.comp Primrec.snd).to₂).to_comp.comp
    (tableAt_comp.comp (a.pair (const 0)))
theorem radius_comp (a : Computable x) (b : Computable k) :
    Computable fun z => radius (x z) (k z) :=
  power_pr.to_comp.comp (const 2) (points_comp a b)

private theorem pull4 {h : X → ℕ} {S : X → List ℕ}
    (f : ℕ → List ℕ → ℕ → ℕ → List ℕ)
    (t : Primrec (fun w : ℕ × List ℕ × ℕ × ℕ => f w.1 w.2.1 w.2.2.1 w.2.2.2))
    (a : Computable h) (b : Computable S) (c : Computable i) (d : Computable n) :
    Computable fun z => f (h z) (S z) (i z) (n z) :=
  t.to_comp.comp (a.pair (b.pair (c.pair d)))

theorem names_comp {h : X → ℕ} {S : X → List ℕ}
    (a : Computable h) (b : Computable S) (c : Computable i) (d : Computable n) :
    Computable fun z => names (h z) (S z) (i z) (n z) := by
  have t : Primrec (fun w : ℕ × List ℕ × ℕ × ℕ =>
      names w.1 w.2.1 w.2.2.1 w.2.2.2) :=
    names_pr Primrec.fst (Primrec.fst.comp Primrec.snd)
      (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  exact pull4 names t a b c d

theorem allSlots_comp {h : X → ℕ} {S : X → List ℕ}
    (a : Computable h) (b : Computable S) (c : Computable i) (d : Computable n) :
    Computable fun z => allSlots (h z) (S z) (i z) (n z) := by
  have t : Primrec (fun w : ℕ × List ℕ × ℕ × ℕ =>
      allSlots w.1 w.2.1 w.2.2.1 w.2.2.2) :=
    allSlots_pr Primrec.fst (Primrec.fst.comp Primrec.snd)
      (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  exact pull4 allSlots t a b c d

theorem count_comp (a : Computable x) (b : Computable i) (c : Computable n) :
    Computable fun z => count (x z) (i z) (n z) :=
  Primrec.list_length.to_comp.comp (names_comp (fst.comp (snd.comp a)) (values_comp a) b c)

theorem slots_comp (a : Computable x) (b : Computable i) (c : Computable n) :
    Computable fun z => slots (x z) (i z) (n z) :=
  Primrec.nat_mul.to_comp.comp (Primrec.nat_add.to_comp.comp c (const 1))
    (Primrec.list_length.to_comp.comp (allSlots_comp (fst.comp (snd.comp a)) (values_comp a) b c))

theorem theta_comp (a : Computable x) (b : Computable n) :
    Computable fun z => theta (x z) (n z) := by
  have h : Primrec (fun w : ℕ × List ℕ × ℕ => threshold w.1 w.2.1 w.2.2) :=
    threshold_pr Primrec.fst (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  exact h.to_comp.comp ((fst.comp (snd.comp a)).pair ((values_comp a).pair b))

theorem minimum_comp (a : Computable x) (b : Computable i) (c : Computable n) :
    Computable fun z => minimum (x z) (i z) (n z) :=
  Primrec.nat_add.to_comp.comp c (power_pr.to_comp.comp (const 2) (count_comp a b c))

theorem next_comp (a : Computable x) (i : X → ℕ) (c : Computable n) (d : Computable k) :
    Computable fun z => next (x z) (i z) (n z) (k z) := by
  have r := Primrec.nat_add.to_comp.comp (Primrec.nat_max.to_comp.comp d c) (const 1)
  exact Primrec.nat_add.to_comp.comp
    (Primrec.nat_add.to_comp.comp r (Primrec.nat_mul.to_comp.comp (const 2) (points_comp a r)))
    (const 1)

theorem iter_comp (a : Computable x) (_b : Computable i) (c : Computable n)
    (d : Computable k) (e : Computable l) :
    Computable fun z => iter (x z) (i z) (n z) (k z) (l z) :=
  Computable.nat_rec (h := fun z p => next (x z) (i z) (n z) p.2) e d
    (next_comp (a.comp fst) (fun p => i p.1) (c.comp fst) (snd.comp snd)).to₂

theorem split_comp (a : Computable x) (b : Computable i) (c : Computable n)
    (d : Computable k) (e : Computable l) :
    Computable fun z => split (x z) (i z) (n z) (k z) (l z) :=
  iter_comp a b c d (Primrec.nat_sub.to_comp.comp e (const 1))

theorem power_comp (a : Computable x) (b : Computable i) (c : Computable n) (d : Computable k) :
    Computable fun z => power (x z) (i z) (n z) (k z) :=
  split_comp a b c d (fac_pr.to_comp.comp (power_pr.to_comp.comp (const 2) (count_comp a b c)))

theorem rounds_comp (a : Computable x) (b : Computable i) (c : Computable n)
    (d : Computable k) (e : Computable v) :
    Computable fun z => rounds (x z) (i z) (n z) (k z) (v z) := by
  have h : Primrec (fun w : ℕ × ℕ × ℕ × ℕ => layers w.1 w.2.1 w.2.2.1 w.2.2.2) :=
    layers_pr Primrec.fst (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  exact h.to_comp.comp ((points_comp a d).pair ((fst.comp (snd.comp a)).pair
    ((theta_comp a e).pair (power_pr.to_comp.comp (const 2) (count_comp a b c)))))

theorem cover_comp (a : Computable x) (b : Computable i) (c : Computable n)
    (d : Computable k) (e : Computable v) (f : Computable q) :
    Computable fun z => cover (x z) (i z) (n z) (k z) (v z) (q z) :=
  iter_comp a b c f (rounds_comp a b c d e)

theorem single_comp (a : Computable x) (b : Computable i) (c : Computable n)
    (d : Computable k) (e : Computable v) :
    Computable fun z => single (x z) (i z) (n z) (k z) (v z) :=
  Computable.nat_rec (h := fun z p => cover (x z) (i z) (n z) (k z) (p.1+1)
    (power (x z) (i z) (n z) p.2)) e (cover_comp a b c d (const 0) d)
    (cover_comp (a.comp fst) (b.comp fst) (c.comp fst) (d.comp fst)
      (Primrec.nat_add.to_comp.comp (fst.comp snd) (const 1))
      (power_comp (a.comp fst) (b.comp fst) (c.comp fst) (snd.comp snd))).to₂

theorem rate_comp {u : X → List ℕ} (a : Computable x) (w : Computable u) (b : Computable i)
    (c : Computable n) (d : Computable k) :
    Computable fun z => rate (x z) (u z) (i z) (n z) (k z) := by
  have h : Primrec (fun t : ℕ × List ℕ × ℕ => oldMass t.1 t.2.1 t.2.2) :=
    oldMass_pr Primrec.fst (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  exact single_comp a b (radius_comp a c) d
    (h.to_comp.comp ((fst.comp (snd.comp a)).pair (w.pair b)))

open Primrec in
theorem restrict_pr {u I : X → List ℕ} (w : Primrec u) (g : Primrec I) :
    Primrec fun z => restrictList (u z) (I z) := by
  have mem : PrimrecPred (fun z : X × ℕ => z.2 ∈ I z.1) :=
    (prim_some (P := fun z i => i = z.2) (g.comp Primrec.fst) (Primrec.eq.comp Primrec.snd (Primrec.snd.comp Primrec.fst))).of_eq
      (by simp)
  exact list_map (list_range.comp (list_length.comp w))
    (Primrec.ite mem (read_pr (w.comp Primrec.fst) Primrec.snd) (Primrec.const 0)).to₂

theorem add_comp {u I J : X → List ℕ} (a : Computable x) (w : Computable u) (c : Computable n)
    (d : Computable k) (f : Computable I) (g : Computable J) :
    Computable fun z => add (x z) (u z) (n z) (k z) (I z) (J z) := by
  let step := fun (z : X) (p : ℕ × ℕ) =>
    rate (x z) (restrictList (u z) ((J z).reverse.drop p.1 ++ I z))
      (readList (J z).reverse p.1) (n z) p.2
  have rd : Primrec (fun t : List ℕ × ℕ => readList t.1.reverse t.2) :=
    read_pr (Primrec.list_reverse.comp Primrec.fst) Primrec.snd
  have mask : Primrec (fun t : List ℕ × List ℕ × ℕ × List ℕ =>
      restrictList t.1 (t.2.1.reverse.drop t.2.2.1 ++ t.2.2.2)) := by
    open Primrec in
      exact restrict_pr Primrec.fst (list_append.comp
        (list_drop.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
          (list_reverse.comp (Primrec.fst.comp Primrec.snd)))
        (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have h : Computable₂ step :=
    (rate_comp (a.comp fst)
      (mask.to_comp.comp ((w.comp fst).pair ((g.comp fst).pair ((fst.comp snd).pair (f.comp fst)))))
      (rd.to_comp.comp ((g.comp fst).pair (fst.comp snd))) (c.comp fst) (snd.comp snd)).to₂
  exact Computable.nat_rec (h := step) (Primrec.list_length.to_comp.comp g) d h
#print axioms single_comp
#print axioms add_comp
end
end DirectTests.Finite.Rates
