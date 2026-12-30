import DirectRateProof
import V6Quotient
import DirectConclusion

/-! The bounds computed on a finite code discharge the proof obligations in
the certificate existence proof. The decision machine does not evaluate these bounds. -/
open LanguageBase.Generation LanguageBase.Generation.Ordinary
open LanguageBase.Generation.Effective
namespace DirectTests.Finite.Rates
open Direct Direct.Limits Quotients
attribute [local instance] asSem
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
variable {x : Input} (z : ¬ Small x)

def inputBound (x : Input) (u : List ℕ) (i r k : ℕ) :=
  single x i r k (oldMass x.2.1 u i)

theorem inputBound_comp {X : Type} [Primcodable X] {a : X → Input}
    {u : X → List ℕ} {i r k : X → ℕ} (ha : Computable a) (hu : Computable u)
    (hi : Computable i) (hr : Computable r) (hk : Computable k) :
    Computable fun w => inputBound (a w) (u w) (i w) (r w) (k w) := by
  have h : Primrec (fun t : ℕ × List ℕ × ℕ => oldMass t.1 t.2.1 t.2.2) :=
    oldMass_pr Primrec.fst (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  exact single_comp ha hi hr hk
    (h.to_comp.comp ((Computable.fst.comp (Computable.snd.comp ha)).pair (hu.pair hi)))

/-- The certificate parameter Θ on the same input code. -/
def parameter (x : Input) (p : ℕ) := theta x (radius x p)

theorem parameter_comp : Computable fun y : Input × ℕ => parameter y.1 y.2 :=
  theta_comp Computable.fst (radius_comp Computable.fst Computable.snd)

theorem parameter_eq (p : ℕ) : parameter x p = bound x z p := by
  rw [parameter,theta_eq z,radius_eq z]; rfl

theorem split_large (i n k l : ℕ) (hi : i ∈ low (plan x z).B.h) :
    k ≤ split x i n k l := by
  rw [split_eq z hi]
  exact System.Cuts.large _ _ _ _

/-- The empty product is the unit label even for l = 0. -/
theorem split_empty (i n k l : ℕ) (hi : i ∈ low (plan x z).B.h) (hk : 1 ≤ k) :
    let P := plan x z
    ∀ m, split x i n k l ≤ m →
      (P.R.S.levels P.b).Q i n m P.a.ε.one ≤ P.B.diag i n P.a.e.one := by
  intro P m ge
  let a := P.R.S.alphabet P.b P.a
  have t := a.diag i hi n m (Nat.le_trans hk (Nat.le_trans (split_large z i n k l hi) ge))
    a.ε.one a.first
  rw [a.image] at t
  exact t

/-- Height a in the paper's recurrence t₀ = q and tₐ₊₁ = Split(tₐ,L). -/
def byHeight (x : Input) (j r q a : ℕ) : ℕ :=
  Nat.rec q (fun _ t => split x j r t (pieces (2 ^ count x j r))) a

theorem byHeight_comp {X : Type} [Primcodable X] {y : X → Input} {j r q a : X → ℕ}
    (f : Computable y) (g : Computable j) (n : Computable r) (b : Computable q)
    (c : Computable a) : Computable fun w => byHeight (y w) (j w) (r w) (q w) (a w) := by
  have len := pieces_pr.to_comp.comp (power_pr.to_comp.comp (Computable.const 2) (count_comp f g n))
  exact Computable.nat_rec (h := fun w p =>
    split (y w) (j w) (r w) p.2 (pieces (2 ^ count (y w) (j w) (r w)))) c b
    (split_comp (f.comp Computable.fst) (g.comp Computable.fst) (n.comp Computable.fst)
      (Computable.snd.comp Computable.snd) (len.comp Computable.fst)).to₂

theorem cover_by_height (x : Input) (j r k v q : ℕ) :
    cover x j r k v q =
      byHeight x j r q (Colour.height (points x k * (theta x v+1)^(x.2.1+1))) := by
  let L := pieces (2 ^ count x j r)
  have big : 2 ≤ L := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 1 ≤ (2 : ℕ)^count x j r from Nat.one_le_pow _ _ (by decide))
    exact Nat.le_trans h (Nat.le_add_left _ _)
  have cat (t l : ℕ) : iter x j r q (t+l) = iter x j r (iter x j r q t) l := by
    induction l with
    | zero => rfl
    | succ l ih =>
      rw [Nat.add_succ]
      exact congrArg (next x j r) ih
  unfold cover rounds layers
  rw [Nat.max_eq_right (show 1 ≤ L-1 by omega)]
  generalize Colour.height (points x k * (theta x v+1)^(x.2.1+1)) = a
  induction a with
  | zero => rw [Nat.zero_mul]; rfl
  | succ a ih =>
    rw [Nat.succ_mul,cat,ih]
    rfl

/-- Section 6.3. A nonempty list consists of a prefix and a last factor. -/
theorem split_correct (i n k l : ℕ) (hi : i ∈ low (plan x z).B.h) (hk : 1 ≤ k) :
    let P := plan x z
    let Q := (P.R.S.levels P.b).Q i n
    ∀ m, split x i n k l ≤ m → ∀ (us : List (Word x.1)), us.length+1 ≤ l →
      ∀ w, Q m (System.Cuts.prod us w) ≤ System.Cuts.prod (us.map (Q k)) (Q k w) := by
  intro P Q m ge us size w
  rw [split_eq z hi] at ge
  exact P.C.splitMany P.b i hi n k hk (l-1) m ge us (by omega) w

theorem quotient_split (i n k l : ℕ) (hi : i ∈ low (plan x z).B.h) (hk : 1 ≤ k) :
    let P := plan x z
    let S := P.R.S
    let D := S.levels P.b
    ∀ m, split x i n k l ≤ m → ∀ (us : List (S.seq m).U), us.length+1 ≤ l →
      ∀ w, let Q := fun a => P.B.truth (D.seq k).stage.V k (S.proj k m a) i n
           P.B.truth (D.seq m).stage.V m (System.Cuts.prod us w) i n ≤
             System.Cuts.prod (us.map Q) (Q w) := by
  intro P S D m ge us size w
  rw [split_eq z hi] at ge
  exact P.C.splitOnQuotients P.b i hi n k hk (l-1) m ge us (by omega) w

/-- Section 7.3. Coverage of the generators at q implies coverage of
all their products at the computed threshold. -/
theorem cover_correct (L : Task (plan x z).R.S (plan x z).b (Fin x.1)) (n : Params)
    (v q : ℕ) (nv : (plan x z).B.mass n ≤ v) (kq : L.k ≤ q) :
    let d := cover x L.j L.r L.k v q
    q ≤ d ∧ ∀ y, Generated (L.Good n q) y → L.Good n d y := by
  rw [cover_eq z L.hj]
  exact L.combine n nv q kq

/-- Lemma 7.5 with both the generator hypothesis and the computed d. -/
theorem generators_correct (L : Task (plan x z).R.S (plan x z).b (Fin x.1)) (n : Params)
    (ok : L.OldParams n) (v q : ℕ) (nv : (plan x z).B.mass n ≤ v) (kq : L.k ≤ q)
    (gens : L.CoveredGenerators n q) :
    let d := cover x L.j L.r L.k v q
    q ≤ d ∧ L.Extend n d := by
  rw [cover_eq z L.hj]
  exact L.uniformCoverage n ok nv q kq gens

/-- Proposition 7.1 for the computed bound, with no N among its inputs. -/
theorem single_correct (u : List ℕ) (i r k : ℕ)
    (hi : i ∈ low (plan x z).B.h) (hk : 1 ≤ k)
    (fresh : readList u i = 0)
    (outside : ∀ j, j ∉ low (plan x z).B.h → readList u j = 0) :
    let P := plan x z
    let S := P.R.S
    let d := inputBound x u i r k
    k ≤ d ∧ ∀ N, minimum x i r ≤ N → ∀ m w f, d ≤ m →
      Joint ((S.seq m).level P.B m).stage.laws (readList u) ((S.seq m).eval w) f →
      ∃ g, Joint ((S.seq k).level P.B k).stage.laws (TCS178.put (readList u) i N)
        ((S.seq k).eval w) g ∧
        (∀ j, j ≠ i → f j ≤ g j) ∧ (S.levels P.b).Q i r m w ≤ g i := by
  let P := plan x z
  have off : System.omitGrade P.B i (readList u) = readList u := by
    funext j
    by_cases e : j = i
    · subst j; simp [System.omitGrade,TCS178.replaceN,fresh]
    · by_cases hj : j ∈ low P.B.h
      · simp [System.omitGrade,TCS178.replaceN,e,hj]
      · simp [System.omitGrade,TCS178.replaceN,e,hj,outside j hj]
  rw [inputBound,single_eq z hi,mass_eq z,off,minimum_eq z hi]
  exact P.R.S.uniformAdjoin P.b P.C (P.R.S.alphabet P.b P.a) i r k hi hk (readList u) fresh outside

abbrev tower := ((plan x z).R.S.levels (plan x z).b).assemble

/-- Lemma 8.1 for the computable bounds on successive visible prefixes. -/
theorem add_correct (u : List ℕ) (p k : ℕ) (I J : Grades) (hp : 1 ≤ p) (hk : 1 ≤ k)
    (ok : (tower z).within J) (uniq : J.Nodup) (dj : Disj J I)
    (bd : ∀ i ∈ J, theta x (radius x p) ≤ readList u i) :
    let A := tower z
    let q := add x u p k I J
    k ≤ q ∧ ∀ m w f y, q ≤ m → A.joint m I (readList u) w f → A.Covers J p y m w →
      ∃ g, A.joint k (J ++ I) (readList u) w g ∧ Retain I f g ∧ A.New J (readList u) p y g := by
  let P := plan x z
  have rateOK := (P.R.S.levels P.b).liftOneAt
    (P.R.S.singleGrade P.b P.C (P.R.S.alphabet P.b P.a))
  have tested (i) (e : i ∈ J) : i ∈ low P.B.h := low_mem.mpr (ok i e)
  rw [add_eq z u p k I J tested]
  apply (tower z).addAt rateOK p k I J (readList u) hp hk ok uniq dj
  intro i e
  have bound := bd i e
  rw [theta_eq z,radius_eq z] at bound
  exact bound

/-- Simultaneous computability as the input automaton, depth, grades,
observation bounds, old parameters and output precision all vary. -/
def Uniform : Prop :=
  (Computable fun z : Input × ℕ => table z.1 z.2) ∧
  (Computable fun t : Input × ℕ × ℕ => minimum t.1 t.2.1 t.2.2) ∧
  (Computable fun t : Input × ℕ × ℕ × ℕ × ℕ =>
    byHeight t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2) ∧
  (Computable fun t : Input × ℕ × ℕ × ℕ × ℕ =>
    split t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2) ∧
  (Computable fun t : Input × ℕ × ℕ × ℕ × ℕ × ℕ =>
    cover t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2) ∧
  (Computable fun t : Input × List ℕ × ℕ × ℕ × ℕ =>
    inputBound t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2) ∧
  (Computable fun t : Input × List ℕ × ℕ × ℕ × List ℕ × List ℕ =>
    add t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2)

open Computable in
theorem uniform : Uniform := by
  refine ⟨table_computable,minimum_comp fst (fst.comp snd) (snd.comp snd),?_,?_,?_,?_,?_⟩
  · exact byHeight_comp fst (fst.comp snd) (fst.comp (snd.comp snd))
      (fst.comp (snd.comp (snd.comp snd))) (snd.comp (snd.comp (snd.comp snd)))
  · exact split_comp fst (fst.comp snd) (fst.comp (snd.comp snd))
      (fst.comp (snd.comp (snd.comp snd))) (snd.comp (snd.comp (snd.comp snd)))
  · exact cover_comp fst (fst.comp snd) (fst.comp (snd.comp snd))
      (fst.comp (snd.comp (snd.comp snd))) (fst.comp (snd.comp (snd.comp (snd.comp snd))))
      (snd.comp (snd.comp (snd.comp (snd.comp snd))))
  · exact inputBound_comp fst (fst.comp snd) (fst.comp (snd.comp snd))
      (fst.comp (snd.comp (snd.comp snd))) (snd.comp (snd.comp (snd.comp snd)))
  · exact add_comp fst (fst.comp snd) (fst.comp (snd.comp snd))
      (fst.comp (snd.comp (snd.comp snd))) (fst.comp (snd.comp (snd.comp (snd.comp snd))))
      (snd.comp (snd.comp (snd.comp (snd.comp snd))))

/-- A finite multiplication table with unit and the images of the letters.
The depth is stored first. No accepting set occurs in this code. -/
abbrev MonoidCode := ℕ × ℕ × List ℕ × List (List ℕ)

def rightAction (c : MonoidCode) : Input :=
  (c.2.2.1.length,c.1,c.2.1,c.2.2.2.map fun row => c.2.2.1.map (readList row))

open Primrec in
theorem action_pr : Primrec rightAction := by
  have letters : Primrec (fun c : MonoidCode => c.2.2.1) := fst.comp (snd.comp snd)
  exact pair (list_length.comp letters) (pair fst (pair (fst.comp snd)
    (list_map (snd.comp (snd.comp snd))
      (list_map (letters.comp fst) (read_pr (snd.comp fst) snd).to₂).to₂)))

structure Encodes {M : Type} [Monoid M] (c : MonoidCode)
    (α : Word (rightAction c).1 →* M) (e : M → ℕ) : Prop where
  injective : Function.Injective e
  unit : e 1 = c.2.1
  letters : ∀ i : Fin (rightAction c).1, readList c.2.2.1 i.val = e (α (FreeMonoid.of i))
  rows : ∀ a, e a < c.2.2.2.length
  mul : ∀ a b, readList (c.2.2.2[e a]?.getD []) (e b) = e (a*b)

theorem action_eval {M : Type} [Monoid M] {c : MonoidCode}
    {α : Word (rightAction c).1 →* M} {e : M → ℕ} (h : Encodes c α e)
    (w : Word (rightAction c).1) : (rightAction c).2.2.eval w = e (α w) := by
  induction w using word_induction with
  | nil => rw [map_one,h.unit]; rfl
  | snoc w i ih =>
    unfold Program.eval at ih ⊢
    rw [run_snoc,ih,map_mul]
    have hi : i.val < c.2.2.1.length := i.isLt
    have ht := h.letters i
    have hm := h.mul (α w) (α (FreeMonoid.of i))
    simp only [readList,List.getElem?_eq_getElem hi,Option.getD_some] at ht
    simp only [rightAction,Program.step,List.getElem?_map]
    erw [List.getElem?_eq_getElem (h.rows (α w))]
    simp only [Option.map_some,Option.getD_some,List.getElem?_map]
    erw [List.getElem?_eq_getElem hi]
    simp only [Option.map_some,Option.getD_some]
    erw [ht]
    simp only [readList,List.getElem?_eq_getElem (h.rows (α w)),Option.getD_some] at hm
    exact hm

def AtPrecision (x : Input) (k : ℕ) {M : Type} (α : Word x.1 → M) (P : Set M) :=
  ∃ u, ∀ a ∈ P, ∃ w, agrees x k u w ∧ α w = a

theorem transferStable {x : Input} {K : ℕ} {M : Type} {α : Word x.1 → M}
    (hp : 1 ≤ K) (tr : Moves x K α) {k : ℕ} (hk : K ≤ k) (P : Set M) :
    AtPrecision x k α P ↔ AtPrecision x K α P := by
  constructor
  · rintro ⟨u,h⟩
    refine ⟨u,?_⟩
    intro a m
    obtain ⟨w,g,b⟩ := h a m
    exact ⟨w,fun _ e => g _ (Precision.refining _ (Nat.sub_le_sub_right hk 1) e),b⟩
  · rintro ⟨u,h⟩
    obtain ⟨v,r⟩ := tr k (Nat.le_trans hp hk) u
    refine ⟨v,?_⟩
    intro a m
    obtain ⟨w,g,b⟩ := h a m
    obtain ⟨y,l,d⟩ := r w g
    exact ⟨y,l,d.trans b⟩

def MonoidTransfer : Prop :=
  ∃ f : MonoidCode → Report × List (List ℕ), Computable f ∧
    ∀ c, let x := rightAction c
         let K := (f c).1.1
         Shared x (f c).1 (f c).2 ∧
         ∀ {M : Type} [Monoid M] (α : Word x.1 →* M) (e : M → ℕ), Encodes c α e →
           Moves x K α ∧ (∀ k, K ≤ k → ∀ P, AtPrecision x k α P ↔ AtPrecision x K α P) ∧
           ∀ u, ∃ row ∈ (f c).2, ∀ a, e a ∈ row ↔ ∃ w, agrees x K u w ∧ α w = a

theorem monoidTransfer : MonoidTransfer := by
  obtain ⟨f,b,h⟩ := sharedTable
  refine ⟨f ∘ rightAction,b.comp action_pr.to_comp,?_⟩
  intro c x K
  have ht := h x
  refine ⟨ht,?_⟩
  intro M inst α e input
  have tr : Moves x K α := by
    intro k hk u
    obtain ⟨v,r⟩ := stateMoves x ht.transfer k hk u
    refine ⟨v,?_⟩
    intro w g
    obtain ⟨y,a,b⟩ := r w g
    exact ⟨y,a,input.injective ((action_eval input y).symm.trans (b.trans (action_eval input w)))⟩
  refine ⟨tr,fun k m => transferStable ht.positive tr m,?_⟩
  intro u
  obtain ⟨row,m,r⟩ := ht.images.2 u
  refine ⟨row,m,?_⟩
  intro a
  rw [r]
  apply exists_congr
  intro w
  exact and_congr Iff.rfl ((iff_of_eq (congrArg (· = e a) (action_eval input w))).trans
    input.injective.eq_iff)

/-- The auxiliary statements below have their own quantifiers in the
paper. They are conclusions as well as tools for the existence proof. -/
def CoverLaws : Prop :=
  ∀ {X L : Type} (A : Tower X L) (J : Grades) (p m k : ℕ) (x y z : X),
    A.Covers J p x p x ∧
    (A.Covers J p x m y → A.Covers J m y k z → A.Covers J p x k z) ∧
    ((∀ i ∈ J, (A.V i).le p x y) → A.Covers J p y p x)

theorem coverage : CoverLaws := fun A _ _ _ _ _ _ _ =>
  ⟨A.covers_refl,A.covers_trans,A.covers_reverse⟩

/-- The parity example, using consecutive powers at an arbitrary depth. -/
theorem parity (x : Input) (a : Fin x.1) :
    {w : Word x.1 | w.length % 2 = 0} ∉ basis (Fin x.1) x.2.1 := by
  intro h
  obtain ⟨m,f⟩ := eventualPowers x (Nat.le_refl _) (FreeMonoid.of a) h
  have eq := (f (m+1) (by omega))
  have len (n : ℕ) : ((FreeMonoid.of a)^n).length = n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ,FreeMonoid.length_mul,FreeMonoid.length_of,ih]
  change ((FreeMonoid.of a)^(m+1)).length % 2 = 0 ↔ ((FreeMonoid.of a)^m).length % 2 = 0 at eq
  rw [len,len] at eq
  omega

/-- The public problem and the uniform machine, together with the exact
computational obligations of the quantitative proof. -/
structure Verified : Prop where
  via_universal_tree {M W : Type} [TCS178.Sem M] {B : Limits}
      (S : System M W) (b : B.Exact M) (pos : 1 ≤ B.h)
      (depth : ∀ k, 1 ≤ k → B.h ≤ (S.seq k).ord.depth)
      (ref : S.Nested B.h) {p} (c : (S.levels b).assemble.Certificate p) :
      let K := (S.levels b).assemble.bounds p 1
      1 ≤ K ∧ S.Transfers B.h K
  split_grade (x : Input) (i j n k l : ℕ) : split x i n k l = split x j n k l
  slot_count : Computable fun t : Input × ℕ × ℕ => slots t.1 t.2.1 t.2.2
  compare_next {x : Input} (z : ¬ Small x) {i : ℕ} (m : i ∈ low (plan x z).B.h) (n k : ℕ)
      (pos : 1 ≤ (plan x z).B.cap i n) :
      next x i n k ≤ max k n + 1 + (2 * points x (max k n + 1) + 1) * slots x i n
  quotient_split {x : Input} (z : ¬ Small x) (i n k l : ℕ) (hi : i ∈ low (plan x z).B.h) (hk : 1 ≤ k) :
      let P := plan x z
      let S := P.R.S
      let D := S.levels P.b
      ∀ m, split x i n k l ≤ m → ∀ (us : List (S.seq m).U), us.length+1 ≤ l →
        ∀ w, let Q := fun a => P.B.truth (D.seq k).stage.V k (S.proj k m a) i n
             P.B.truth (D.seq m).stage.V m (System.Cuts.prod us w) i n ≤
               System.Cuts.prod (us.map Q) (Q w)
  laws : CoverLaws
  parity (x : Input) (a : Fin x.1) :
    {w : Word x.1 | w.length % 2 = 0} ∉ basis (Fin x.1) x.2.1
  restrict {M : Type} {B : Limits} {i n d : ℕ} (g : B.Growing) {f : Bag M B.h}
    (h : B.Adm i n f) (dn : d ≤ n) : B.Adm i d (B.restrict i d f).bag
  monoids : MonoidTransfer
  shared : ∃ f : Input → Report × List (List ℕ), Computable f ∧ ∀ x, Shared x (f x).1 (f x).2
  fixed : AtlasA.TCS6561
  machine : AtlasA.Recursive DirectTests.Finite.fullLanguage
  transfer : ∃ f : Input → ℕ, Computable f ∧
    ∀ (x : Input) (z : ¬ Small x), 1 ≤ f x ∧ (plan x z).R.S.Transfers x.2.1 (f x) ∧
      ∀ k, f x ≤ k → (plan x z).R.S.InFamily x.2.1 k = (plan x z).R.S.InFamily x.2.1 (f x)
  states : ∃ f : Input → ℕ, Computable f ∧ ∀ x, ¬ Small x → 1 ≤ f x ∧
    ∀ k, 1 ≤ k → ∀ u, ∃ v, ∀ w, agrees x (f x) u w →
      ∃ y, agrees x k v y ∧ x.2.2.eval y = x.2.2.eval w
  bounds : Uniform
  certificate_bound : Computable fun t : Input × ℕ => parameter t.1 t.2
  matches_certificate {x : Input} (z : ¬ Small x) (p : ℕ) : parameter x p = bound x z p
  matches_height (x : Input) (j r k v q : ℕ) :
    cover x j r k v q =
      byHeight x j r q (Colour.height (points x k * (theta x v+1)^(x.2.1+1)))
  split_large {x : Input} (z : ¬ Small x) (i n k l : ℕ) (hi : i ∈ low (plan x z).B.h) :
      k ≤ split x i n k l
  split_empty {x : Input} (z : ¬ Small x) (i n k l : ℕ) (hi : i ∈ low (plan x z).B.h) (hk : 1 ≤ k) :
      let P := plan x z
      ∀ m, split x i n k l ≤ m →
        (P.R.S.levels P.b).Q i n m P.a.ε.one ≤ P.B.diag i n P.a.e.one
  split_correct {x : Input} (z : ¬ Small x) (i n k l : ℕ) (hi : i ∈ low (plan x z).B.h) (hk : 1 ≤ k) :
      let P := plan x z
      let Q := (P.R.S.levels P.b).Q i n
      ∀ m, split x i n k l ≤ m → ∀ (us : List (Word x.1)), us.length+1 ≤ l →
        ∀ w, Q m (System.Cuts.prod us w) ≤ System.Cuts.prod (us.map (Q k)) (Q k w)
  cover_correct {x : Input} (z : ¬ Small x) (L : Task (plan x z).R.S (plan x z).b (Fin x.1)) (n : Params)
      (v q : ℕ) (nv : (plan x z).B.mass n ≤ v) (kq : L.k ≤ q) :
      let d := cover x L.j L.r L.k v q
      q ≤ d ∧ ∀ y, Generated (L.Good n q) y → L.Good n d y
  generators_correct {x : Input} (z : ¬ Small x)
      (L : Task (plan x z).R.S (plan x z).b (Fin x.1)) (n : Params)
      (ok : L.OldParams n) (v q : ℕ) (nv : (plan x z).B.mass n ≤ v) (kq : L.k ≤ q)
      (gens : L.CoveredGenerators n q) :
      let d := cover x L.j L.r L.k v q
      q ≤ d ∧ L.Extend n d
  single_correct {x : Input} (z : ¬ Small x) (u : List ℕ) (i r k : ℕ)
      (hi : i ∈ low (plan x z).B.h) (hk : 1 ≤ k)
      (fresh : readList u i = 0)
      (outside : ∀ j, j ∉ low (plan x z).B.h → readList u j = 0) :
      let P := plan x z
      let S := P.R.S
      let d := inputBound x u i r k
      k ≤ d ∧ ∀ N, minimum x i r ≤ N → ∀ m w f, d ≤ m →
        Joint ((S.seq m).level P.B m).stage.laws (readList u) ((S.seq m).eval w) f →
        ∃ g, Joint ((S.seq k).level P.B k).stage.laws (TCS178.put (readList u) i N)
          ((S.seq k).eval w) g ∧
          (∀ j, j ≠ i → f j ≤ g j) ∧ (S.levels P.b).Q i r m w ≤ g i
  add_correct {x : Input} (z : ¬ Small x) (u : List ℕ) (p k : ℕ) (I J : Grades) (hp : 1 ≤ p) (hk : 1 ≤ k)
      (ok : (tower z).within J) (uniq : J.Nodup) (dj : Disj J I)
      (bd : ∀ i ∈ J, theta x (radius x p) ≤ readList u i) :
      let A := tower z
      let q := add x u p k I J
      k ≤ q ∧ ∀ m w f y, q ≤ m → A.joint m I (readList u) w f → A.Covers J p y m w →
        ∃ g, A.joint k (J ++ I) (readList u) w g ∧ Retain I f g ∧ A.New J (readList u) p y g

theorem revised : Verified where
  via_universal_tree S b := S.sound b
  split_grade := split_grade
  slot_count := slots_comp Computable.fst (Computable.fst.comp Computable.snd)
    (Computable.snd.comp Computable.snd)
  compare_next z := compare_next z
  quotient_split z := quotient_split z
  laws := coverage
  parity := parity
  restrict g := admRestrict g
  monoids := monoidTransfer
  shared := sharedTable
  fixed := TCS500.Atlas.TCS6561
  machine := DirectTests.Finite.uniform_machine
  transfer := computed_transfer
  states := state_transfer
  bounds := uniform
  certificate_bound := parameter_comp
  matches_certificate z := parameter_eq z
  matches_height := cover_by_height
  split_large z := split_large z
  split_empty z := split_empty z
  split_correct z := split_correct z
  cover_correct z := cover_correct z
  generators_correct z := generators_correct z
  single_correct z := single_correct z
  add_correct z := add_correct z

#print axioms revised
#print axioms split_correct
#print axioms cover_correct
#print axioms single_correct
#print axioms add_correct
#print axioms uniform
end
end DirectTests.Finite.Rates
