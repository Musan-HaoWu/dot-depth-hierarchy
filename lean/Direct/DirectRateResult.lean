import DirectRateProof

/-! The bounds computed on a finite code discharge the proof obligations in
the certificate existence proof. The decision machine does not evaluate these bounds. -/
open LanguageBase.Generation LanguageBase.Generation.Ordinary
open LanguageBase.Generation.Effective
namespace DirectTests.Finite.Rates
open Direct Direct.Limits Quotients
open scoped Direct.Words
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

/-- Height a in the paper's recurrence t₀ = q and tₐ₊₁ = Split(tₐ,3). -/
def byHeight (x : Input) (j r q a : ℕ) : ℕ :=
  Nat.rec q (fun _ t => split x j r t 3) a

theorem byHeight_comp {X : Type} [Primcodable X] {y : X → Input} {j r q a : X → ℕ}
    (f : Computable y) (g : Computable j) (n : Computable r) (b : Computable q)
    (c : Computable a) : Computable fun w => byHeight (y w) (j w) (r w) (q w) (a w) := by
  exact Computable.nat_rec (h := fun w p =>
    split (y w) (j w) (r w) p.2 3) c b
    (split_comp (f.comp Computable.fst) (g.comp Computable.fst) (n.comp Computable.fst)
      (Computable.snd.comp Computable.snd) (Computable.const 3)).to₂

theorem cover_by_height (x : Input) (j r k v q : ℕ) :
    cover x j r k v q =
      byHeight x j r q (Ranked.Rules.heightBound
        (points x k * (theta x v+1)^(x.2.1+1) * 2^count x j r) (2^count x j r)) := by
  have cat (t l : ℕ) : iter x j r q (t+l) = iter x j r (iter x j r q t) l := by
    induction l with
    | zero => rfl
    | succ l ih =>
      rw [Nat.add_succ]
      exact congrArg (next x j r) ih
  unfold cover rounds layers
  generalize Ranked.Rules.heightBound (points x k * (theta x v+1)^(x.2.1+1) * 2^count x j r)
    (2^count x j r) = a
  induction a with
  | zero => rw [Nat.zero_mul]; rfl
  | succ a ih =>
    rw [Nat.succ_mul,cat,ih]
    rfl

/-- A nonempty list consists of a prefix and a last factor. -/
theorem split_correct (i n k l : ℕ) (hi : i ∈ low (plan x z).B.h) (hk : 1 ≤ k) :
    let P := plan x z
    let Q := (P.S.levels P.b).Q i n
    ∀ m, split x i n k l ≤ m → ∀ (us : List (List (Fin x.1))), us.length+1 ≤ l →
      ∀ w, Q m (System.Cuts.prod us w) ≤ System.Cuts.prod (us.map (Q k)) (Q k w) := by
  intro P Q m ge us size w
  rw [split_eq z hi] at ge
  exact P.C.splitMany P.b i hi n k hk (l-1) m ge us (by omega) w

theorem quotient_split (i n k l : ℕ) (hi : i ∈ low (plan x z).B.h) (hk : 1 ≤ k) :
    let P := plan x z
    let S := P.S
    let D := S.levels P.b
    ∀ m, split x i n k l ≤ m → ∀ (us : List (S.seq m).U), us.length+1 ≤ l →
      ∀ w, let Q := fun a => P.B.truth (D.seq k).stage.V k (S.proj k m a) i n
           P.B.truth (D.seq m).stage.V m (System.Cuts.prod us w) i n ≤
             System.Cuts.prod (us.map Q) (Q w) := by
  intro P S D m ge us size w
  rw [split_eq z hi] at ge
  exact P.C.splitOnQuotients P.b i hi n k hk (l-1) m ge us (by omega) w

/-- Coverage of the generators at q implies coverage of
all their products at the computed threshold. -/
theorem cover_correct (L : Task (plan x z).S (plan x z).b (Fin x.1)) (n : Params)
    (v q : ℕ) (nv : (plan x z).B.mass n ≤ v) (kq : L.k ≤ q) :
    let d := cover x L.j L.r L.k v q
    q ≤ d ∧ ∀ y, Generated (L.Good n q) y → L.Good n d y := by
  rw [cover_eq z L.hj]
  exact L.combine n nv q kq

/-- Uniform extension at the computed depth. -/
theorem generators_correct (L : Task (plan x z).S (plan x z).b (Fin x.1)) (n : Params)
    (ok : L.OldParams n) (v q : ℕ) (nv : (plan x z).B.mass n ≤ v) (kq : L.k ≤ q)
    (gens : L.CoveredGenerators n q) :
    let d := cover x L.j L.r L.k v q
    q ≤ d ∧ L.Extend n d := by
  rw [cover_eq z L.hj]
  exact L.uniformCoverage n ok nv q kq gens

/-- The single-grade bound does not take N as input. -/
theorem single_correct (u : List ℕ) (i r k : ℕ)
    (hi : i ∈ low (plan x z).B.h) (hk : 1 ≤ k)
    (fresh : readList u i = 0)
    (outside : ∀ j, j ∉ low (plan x z).B.h → readList u j = 0) :
    let P := plan x z
    let S := P.S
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
  exact P.S.uniformAdjoin P.b P.C (P.C.alphabet P.b) i r k hi hk (readList u) fresh outside

abbrev tower := ((plan x z).S.levels (plan x z).b).assemble

/-- Several new coordinates at the same time. -/
theorem add_correct (u : List ℕ) (p k : ℕ) (I J : Grades) (hp : 1 ≤ p) (hk : 1 ≤ k)
    (ok : (tower z).within J) (uniq : J.Nodup) (dj : Disj J I)
    (bd : ∀ i ∈ J, theta x (radius x p) ≤ readList u i) :
    let A := tower z
    let q := add x u p k I J
    k ≤ q ∧ ∀ m w f y, q ≤ m → A.joint m I (readList u) w f → A.Covers J p y m w →
      ∃ g, A.joint k (J ++ I) (readList u) w g ∧ Retain I f g ∧ A.New J (readList u) p y g := by
  let P := plan x z
  have rateOK := (P.S.levels P.b).liftOneAt
    (P.S.singleGrade P.b P.C (P.C.alphabet P.b))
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
  Computable tableAt ∧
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
  refine ⟨tableAt_comp,minimum_comp fst (fst.comp snd) (snd.comp snd),?_,?_,?_,?_,?_⟩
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

#print axioms split_correct
#print axioms quotient_split
#print axioms cover_correct
#print axioms single_correct
#print axioms add_correct
#print axioms uniform
end
end DirectTests.Finite.Rates
