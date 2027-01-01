import DirectSplitting
namespace Direct.Limits
set_option autoImplicit false
open Shape TCS178.OrdSem
variable {M W A : Type} [TCS178.Sem M] [TCS178.Sem W] {B : Limits}
variable (D : Levels B M W)
def Levels.Q (i r k : Nat) (w : W) : Bag M B.h := B.truth D.view k w i r

omit [TCS178.Sem W] in
theorem Levels.lowerQ (i r) {q k} (pos : 1 ≤ k) (le : k ≤ q) (w) :
    D.Q i r q w ≤ D.Q i r k w := by
  rintro d ⟨f,h⟩
  exact ⟨f,View.transport (S := D.view i) (T := D.view i) (m := q) (k := k)
    id (fun _ _ => (D.view i).lower _ _ _ _ pos le) (D.lowerSup _ _ _ pos le) h⟩

omit [TCS178.Sem W] in
theorem Levels.pointQ (i r k) (w) : D.Q i r k w =
    B.truth (D.seq k).stage.V k ((D.seq k).eval w) i r := by
  apply Bag.ext
  intro t
  exact ⟨fun h => ⟨h.1,(D.same i k r w h.1).mp h.2⟩,
    fun h => ⟨h.1,(D.same i k r w h.1).mpr h.2⟩⟩

namespace System.Cuts
variable {S : System M W} (b : B.Exact M) (C : Cuts S B.h A)
/-- For either marker the threshold is ρ + 2|Uρ| − 1 at ρ = max k r + 1. -/
def next (S : System M W) (_B : Limits) (_i r k : Nat) :=
  max k r + 2*(S.seq (max k r+1)).points.length

omit [TCS178.Sem W] in
theorem reaches (i r k) : k ≤ next S B i r k := by unfold next; omega

/-- Project once at each slot, independently of the size of the tree.
The central diagram is exactly constant, also for the empty marker. -/
theorem splitCut (i) (hi : i ∈ low B.h) (r k m) (hk : 1 ≤ k)
    (km : next S B i r k ≤ m) (o : Option A) (u v) :
    let Q := (S.levels b).Q i r
    Q m (u*C.mark o*v) ≤ Q k u * B.diag i r (S.image (C.mark o)) * Q k v := by
  intro Q t h
  let q := max k r
  let V := C.passes b o i hi r q (by unfold q; omega) (by unfold q; omega)
  have room : V.threshold ≤ m := by
    change max k r + 1 + 2*(S.seq (max k r+1)).points.length - 1 ≤ m
    unfold next at km
    omega
  obtain ⟨x,y,prod,l,s⟩ := V.binary _ u v t room (all_imp _ h.1.2 (fun _ z => z.2)) h.2
  obtain ⟨a,w,c,g,e⟩ := middleSlots prod
  have fw := (B.shape _ _ e).1.mpr h.1
  have fx := (B.shape _ _ g).1.mpr fw
  have fa := (B.shape _ _ g).2.mpr fw
  have fy := (B.shape _ _ e).2.mpr h.1
  exact ⟨w,y,e,⟨x,a,g,(S.levels b).lowerQ i r hk (Nat.le_max_left k r) u x ⟨fx,l⟩,fa,c⟩,
    (S.levels b).lowerQ i r hk (Nat.le_max_left k r) v y ⟨fy,s⟩⟩

include C in
theorem splitTwo (i) (hi : i ∈ low B.h) (r k m) (hk : 1 ≤ k) (km : next S B i r k ≤ m)
    (x y) : (S.levels b).Q i r m (x*y) ≤ (S.levels b).Q i r k x * (S.levels b).Q i r k y := by
  have step := C.splitCut b i hi r k m hk km none x y
  have u := B.units C.e i r ((S.levels b).Q i r k x) (fun _ h => h.1)
  dsimp only at step
  rw [C.empty,C.ε.right,C.image,u.1] at step
  exact step

#print axioms splitCut
def bound (S : System M W) (B : Limits) (i r k : Nat) : Nat → Nat
  | 0 => k
  | n+1 => next S B i r (bound S B i r k n)
omit [TCS178.Sem W] in
theorem large (i r k n) : k ≤ bound S B i r k n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => exact Nat.le_trans ih (reaches _ _ _)

def prod {X : Type} [TCS178.Sem X] (l : List X) (last : X) : X := l.foldr (· * ·) last
include C in
theorem splitMany (i) (hi : i ∈ low B.h) (r k) (hk : 1 ≤ k)
    (n m : Nat) (km : bound S B i r k n ≤ m) (l : List W) (sz : l.length ≤ n) (z : W) :
    let q := (S.levels b).Q i r
    q m (prod l z) ≤ prod (l.map (q k)) (q k z) := by
  induction n generalizing l m with
  | zero =>
    rw [List.eq_nil_of_length_eq_zero (by omega : l.length = 0)]
    exact (S.levels b).lowerQ _ _ hk km _
  | succ n ih =>
    cases l with
    | nil => exact (S.levels b).lowerQ _ _ hk (Nat.le_trans (large _ _ _ _) km) _
    | cons x l =>
      have g : k ≤ bound S B i r k n := large i r k n
      exact trans (C.splitTwo b i hi r _ m (Nat.le_trans hk g) km x (prod l z))
        (mono ((S.levels b).lowerQ _ _ hk g x) (ih _ (Nat.le_refl _) l (by simpa using sz)))

include C in
theorem splitOnQuotients (i) (hi : i ∈ low B.h) (r k : Nat) (hk : 1 ≤ k)
    (n m : Nat) (km : bound S B i r k n ≤ m)
    (xs : List (S.seq m).U) (sz : xs.length ≤ n) (last : (S.seq m).U) :
    let D := S.levels b
    let Q := fun a => B.truth (D.seq k).stage.V k (S.proj k m a) i r
    B.truth (D.seq m).stage.V m (prod xs last) i r ≤ prod (xs.map Q) (Q last) := by
  intro D Q
  have le := Nat.le_trans (large (S := S) (B := B) i r k n) km
  have g := C.splitMany b i hi r k hk n m km (xs.map (S.seq m).rep)
    (by simpa) ((S.seq m).rep last)
  have mul (l : List (S.seq m).U) :
      (S.seq m).eval (prod (l.map (S.seq m).rep) ((S.seq m).rep last)) = prod l last := by
    induction l with
    | nil => exact (S.seq m).onto _
    | cons a l ih =>
      change (S.seq m).eval ((S.seq m).rep a * prod (l.map (S.seq m).rep) ((S.seq m).rep last)) =
        a * prod l last
      rw [C.cat, (S.seq m).onto, ih]
  have hQ (a : (S.seq m).U) : (S.levels b).Q i r k ((S.seq m).rep a) = Q a := by
    rw [Levels.pointQ]
    have e : ((S.levels b).seq k).eval ((S.seq m).rep a) = S.proj k m a := by
      change (S.seq k).eval ((S.seq m).rep a) = S.proj k m a
      rw [← S.comm _ _ hk le, (S.seq m).onto]
    rw [e]
  have list : (S.levels b).Q i r k ∘ (S.seq m).rep = Q := funext hQ
  have ve (w : W) : ((S.levels b).seq m).eval w = (S.seq m).eval w := rfl
  dsimp only at g
  rw [List.map_map, list, hQ, Levels.pointQ, ve, mul] at g
  exact g

#print axioms splitOnQuotients
end System.Cuts
end Direct.Limits
