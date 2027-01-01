import DirectCover
import V7Seed
namespace Direct.Limits
open TCS178 TCS178.OrdSem
set_option autoImplicit false
variable {M W A : Type} [Sem M] [Sem W] {B : Limits} {S : System M W}

/-- Quotient facts used for the leaves of the single forest. -/
structure Alphabet (S : System M W) (b : B.Exact M) where
  e : UnitInfo M
  ε : UnitInfo W
  short : W → Prop
  first : short ε.one
  letters : ∀ w, Generated short w
  image : S.image ε.one = e.one
  padded : ∀ i ∈ low B.h, ∀ n k, 1 ≤ k → ∀ w, short w →
    let Q := (S.levels b).Q i n
    Q (System.Cuts.start S B i n k) w ≤ Q k ε.one * B.diag i n (S.image w) * Q k ε.one

structure Task (S : System M W) (b : B.Exact M) (A : Type) where
  cuts : S.Cuts B.h A
  letters : Alphabet S b
  j : Nat
  r : Nat
  k : Nat
  num : Nat
  hj : j ∈ low B.h
  pos : 1 ≤ k
  room : r + 2^B.diagrams j r ≤ num

namespace Task
variable {b : B.Exact M} (L : Task S b A)
abbrev actual (_L : Task S b A) (k : Nat) := ((S.seq k).level B k).stage
def raiseN (n : Params) := put n L.j L.num
noncomputable def need (q : Nat) (w : W) := (S.levels b).Q L.j L.r q w
def Success (n : Params) (q : Nat) (w : W) (f : Nat → Bag M B.h) :=
  ∃ g, Joint (L.actual L.k).laws (L.raiseN n) ((S.seq L.k).eval w) g ∧
    (∀ i, i ≠ L.j → f i ≤ g i) ∧ L.need q w ≤ g L.j
def Extend (n : Params) (q : Nat) :=
  ∀ m, q ≤ m → ∀ w f, Joint (L.actual m).laws n ((S.seq m).eval w) f → L.Success n q w f

def Good (n : Params) (q : Nat) (x : W × Old B M (L.raiseN n) L.j) :=
  ∃ g, Joint (L.actual L.k).laws (L.raiseN n) ((S.seq L.k).eval x.1) g ∧
    x.2 ≤ B.old (L.raiseN n) L.j g ∧ L.need q x.1 ≤ g L.j

theorem later {n q t w f} (ok : L.Success n q w f) (pos : 1 ≤ q) (le : q ≤ t) :
    L.Success n t w f := by
  obtain ⟨g,h,c,a⟩ := ok
  exact ⟨g,h,c,trans ((S.levels b).lowerQ _ _ pos le _) a⟩

theorem toGood {n q w f} (ok : L.Success n q w f) :
    L.Good n q (w,B.old (L.raiseN n) L.j f) := by
  obtain ⟨g,h,c,a⟩ := ok
  exact ⟨g,h,fun i e _ m => ⟨m.1,c i e _ m.2⟩,a⟩

theorem fromGood {n : Params} {q w} {f : Nat → Bag M B.h} (fit : ∀ i, i ≠ L.j → ∀ d, (f i).mem d → B.fits i (n i) d)
    (ok : L.Good n q (w,B.old (L.raiseN n) L.j f)) : L.Success n q w f := by
  obtain ⟨g,h,c,a⟩ := ok
  refine ⟨g,h,?_,a⟩
  intro i e d m
  exact (c i e _ ⟨by simpa [raiseN,put,e] using fit _ e _ m,m⟩).2

def diag (B : Limits) (S : System M W) (n : Params) (w : W) := fun i => B.diag i (n i) (S.image w)
def start := System.Cuts.start S B L.j L.r L.k

theorem start_ge : L.k ≤ L.start := System.Cuts.start_ge _ _ _

theorem atomic (n : Params) (q) (le : L.start ≤ q) (w) (short : L.letters.short w) :
    L.Success n q w (diag (B := B) (S := S) n w) := by
  let e := L.letters.ε.one
  let E := L.letters.e
  let N := L.raiseN n
  have lt : L.r < N L.j := by
    have := L.room
    have : 0 < 2^B.diagrams L.j L.r := Nat.pow_pos (by decide)
    simp only [N,raiseN,put,if_true]
    omega
  obtain ⟨f,p,keep,t⟩ := L.cuts.padding b L.letters.ε E L.letters.image L.k N L.j L.r lt
  have h : Joint (L.actual L.k).laws N ((S.seq L.k).eval w)
      (diag (B := B) (S := S) N w) := by
    unfold diag
    rw [← S.images L.k]
    exact .diag _ _
  have j := TCS178.Joint.prod (TCS178.Joint.prod p h) p
  have idw : e*w*e = w := by rw [L.letters.ε.left,L.letters.ε.right]
  erw [← L.cuts.cat L.k e w,← L.cuts.cat L.k (e*w) e,idw] at j
  refine ⟨_,j,?_,?_⟩
  · intro i ne
    change B.diag i (n i) (S.image w) ≤ f i * B.diag i (N i) (S.image w) * f i
    have z := mono (mono (keep i ne) (refl (B.diag i (N i) (S.image w)))) (keep i ne)
    rw [← B.diagMul,← B.diagMul,E.left,E.right] at z
    rw [show N i = n i from if_neg ne] at z ⊢
    exact z
  · have u : B.diag L.j L.r (S.image w) ≤ B.diag L.j (N L.j) (S.image w) :=
      fun d m => ⟨fitsMono b.grow _ _ _ d (Nat.le_of_lt lt) m.1,m.2⟩
    exact trans ((S.levels b).lowerQ L.j L.r (Nat.le_trans L.pos L.start_ge) le w)
      (trans (L.letters.padded L.j L.hj L.r L.k L.pos w short) (mono (mono t u) t))

theorem generatedDiag (n : Params) (q)
    (base : ∀ w, L.letters.short w → L.Success n q w (diag B S n w)) (w : W) :
    Generated (L.Good n q) (w,B.old (L.raiseN n) L.j (diag (B := B) (S := S) n w)) := by
  induction (L.letters.letters w) with
  | leaf s => exact .leaf (L.toGood (base _ s))
  | @mul x y _ _ a d =>
    have img : S.image (x*y) = S.image x*S.image y := by
      rw [← S.images L.k,L.cuts.cat,(S.seq _).ord.mul,S.images,S.images]
    have h : diag (B := B) (S := S) n (x*y) =
        Times (diag (B := B) (S := S) n x) (diag (B := B) (S := S) n y) := by
      funext i
      simp only [diag,img,B.diagMul,Times]
    rw [h,Old.mul]
    exact a.mul d
end Task
end Direct.Limits
