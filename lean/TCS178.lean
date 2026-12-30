import Std

/-!
# TCS178 — checks for the revised proof
Lean 4.33.1, standard library only. The statements below are parametric.
The hypotheses of a lemma are part of its interface. No imported dot-depth
decision theorem is used. See the accompanying check report for scope.
-/
set_option autoImplicit false
namespace TCS178

universe u
class Sem (S : Type u) extends Mul S where
  assoc (a b c : S) : (a*b)*c = a*(b*c)

class OrdSem (B : Type u) extends Sem B, LE B where
  refl (a : B) : a ≤ a
  trans {a b c : B} : a ≤ b → b ≤ c → a ≤ c
  anti {a b : B} : a ≤ b → b ≤ a → a = b
  mono {a b c d : B} : a ≤ b → c ≤ d → a*c ≤ b*d

open Sem OrdSem
section BasicAlgebra
variable {B : Type u}
def Idem [Mul B] (a : B) := a*a = a

-- Exponent m+1. No use of an empty product, including at m = 0.
def pp [Mul B] (a : B) : Nat → B
  | 0 => a
  | n+1 => pp a n * a

theorem ppIdem [Mul B] {a : B} (h : Idem a) (n : Nat) : pp a n = a := by
  induction n with
  | zero => rfl
  | succ _ ih => rw [pp, ih]; exact h

theorem ppMono [OrdSem B] {a b : B} (h : a ≤ b) (n : Nat) :
    pp a n ≤ pp b n := by
  induction n with
  | zero => exact h
  | succ _ ih => exact mono ih h

theorem powerCover [OrdSem B] {a b : B} (ha : Idem a) (h : a ≤ b) (n : Nat) :
    a ≤ pp b n := by
  exact trans (show a ≤ pp a n by rw [ppIdem ha]; exact refl _) (ppMono h n)

section Algebra
variable [OrdSem B] {l q f g : B}

theorem absorb (hl : l ≤ l*l) (h : l ≤ q) (hq : q*q ≤ q) :
    let g := l*q*l
    l ≤ g ∧ g ≤ q ∧ l*g = g ∧ g*l = g ∧ Idem g := by
  let t := l*q*l
  have low : l ≤ t := trans hl (mono (trans hl (mono (refl l) h)) (refl l))
  have high : t ≤ q := trans (mono (trans (mono h (refl q)) hq) h) hq
  have left : l*t = t := by
    unfold t
    apply anti
    · rw [← assoc]
      exact mono (mono (refl l) (trans (mono h (refl q)) hq)) (refl l)
    · rw [← assoc, ← assoc]
      exact mono (mono hl (refl q)) (refl l)
  have right : t*l = t := by
    unfold t
    apply anti
    · rw [assoc, assoc l q, assoc l q]
      exact mono (refl l) (by rw [← assoc]; exact mono (trans (mono (refl q) h) hq) (refl l))
    · rw [assoc (l*q) l l]
      exact mono (refl _) hl
  refine ⟨low, high, left, right, ?_⟩
  change t*t = t
  apply anti
  · have mid : t*(l*q) ≤ l*q := by
      rw [← assoc, right]
      change (l*q*l)*q ≤ l*q
      rw [assoc, assoc]
      exact mono (refl _) (trans (mono (refl _) (trans (mono h (refl _)) hq)) hq)
    exact trans (show t*t ≤ (l*q)*l by
      change t*(l*q*l) ≤ _
      rw [← assoc]
      exact mono mid (refl _)) (refl _)
  · exact trans (show t ≤ l*t by rw [left]; exact refl _) (mono low (refl _))

theorem fullMono {l' q' : B} (hl : l ≤ l') (hq : q ≤ q') :
    l*q*l ≤ l'*q'*l' := mono (mono hl hq) hl

-- Strict inclusion of principal right ideals, the only strict rank step.
theorem strictIdeal (hg : Idem g) (fg : f*g = g) (gf : g*f = g)
    (ne : f ≠ g) :
    (∀ x : B, ∃ y : B, g*x = f*y) ∧ ¬ (∃ b : B, f = g*b) := by
  constructor
  · intro x
    exact ⟨g*x, by rw [← assoc, fg]⟩
  · rintro ⟨b,h⟩
    apply ne
    calc
      f = g*b := h
      _ = (g*g)*b := by rw [show g*g=g from hg]
      _ = g*(g*b) := assoc _ _ _
      _ = g*f := congrArg (g*·) h.symm
      _ = g := gf
end Algebra
end BasicAlgebra
variable {B U V I : Type}

section Joint
variable [Sem U] [Sem V] [OrdSem B] [DecidableEq I]

-- B may be all sets of diagrams of all grades and sizes with the common-shape
-- product. Index and bound restrictions are then imposed by diag and lift.
structure Data (U I B : Type) [Sem U] [OrdSem B] where
  diag : U → I → Nat → B
  lift : I → Nat → B → B
  truth : U → I → Nat → B
  diagMul (x y i n) : diag (x*y) i n = diag x i n * diag y i n
  diagTrue (x i n) : diag x i n ≤ truth x i n
  truthMul (x y i n) : truth x i n * truth y i n ≤ truth (x*y) i n
  liftTrue (x i n) : lift i n (truth x i n) ≤ truth x i (n+1)
  liftMono (i n) {a b} : a ≤ b → lift i n a ≤ lift i n b
  liftMul (i n a b) : lift i n (a*b) ≤ lift i n a * lift i n b

def put {X : Type} (v : I → X) (i : I) (x : X) : I → X :=
  fun j => if j = i then x else v j
def inc (n : I → Nat) (i : I) := put n i (n i + 1)
def Below (b c : I → B) := ∀ i, b i ≤ c i
def Times (b c : I → B) := fun i => b i * c i
def L (D : Data U I B) (n : I → Nat) (b : I → B) (i : I) := D.lift i (n i) (b i)
def G (D : Data U I B) (n : I → Nat) (x : U) (b : I → B) (i : I) :=
  L D n b i * D.truth x i (n i + 1) * L D n b i

-- The expansion is uniquely determined by the full truth set.
inductive Joint (D : Data U I B) :
    (I → Nat) → U → (I → B) → Prop where
  | diag (n x) : Joint D n x (fun i => D.diag x i (n i))
  | prod {n x y b c} : Joint D n x b → Joint D n y c →
      Joint D n (x*y) (Times b c)
  | lift {n x b} (i : I) : Joint D n x b →
      Joint D (inc n i) x (put b i (L D n b i))
  | expand {n x b} (i : I) : Joint D n x b →
      Idem x → (∀ j, Idem (b j)) →
      Joint D (inc n i) x (put b i (G D n x b i))

variable {D : Data U I B} {n : I → Nat} {x : U} {b : I → B}

theorem jointTrue (h : Joint D n x b) :
    ∀ i, b i ≤ D.truth x i (n i) := by
  induction h with
  | diag n x => exact fun i => D.diagTrue x i _
  | @prod n x y b c _ _ ih jh =>
    exact fun i => trans (mono (ih i) (jh i)) (D.truthMul x y i _)
  | @lift n x b i _ ih =>
    intro j
    by_cases e : j = i
    · subst j
      simp only [inc, put, if_true, L]
      exact trans (D.liftMono _ _ (ih i)) (D.liftTrue _ _ _)
    · simpa only [inc, put, if_neg e] using ih j
  | @expand n x b i _ hx _ ih =>
    intro j
    by_cases e : j = i
    · subst j
      simp only [inc, put, if_true]
      let q := D.truth x i (n i + 1)
      have lq : L D n b i ≤ q := trans (D.liftMono _ _ (ih i)) (D.liftTrue _ _ _)
      have qq : q*q ≤ q := by
        have t := D.truthMul x x i (n i + 1)
        rw [show x*x=x from hx] at t
        exact t
      exact trans (mono (trans (mono lq (refl q)) qq) lq) qq
    · simpa only [inc, put, if_neg e] using ih j

theorem zeroCoord (h : Joint D n x b) :
    ∀ i, n i = 0 → b i = D.diag x i 0 := by
  induction h with
  | diag n x => intro i hi; simp only [hi]
  | prod _ _ ih jh =>
    intro i hi
    rw [Times, ih i hi, jh i hi, D.diagMul]
  | lift i _ ih | expand i _ _ _ ih =>
    intro j hj
    by_cases e : j = i
    · simp [inc, put, e] at hj
    · simp only [inc, put, if_neg e] at hj ⊢
      exact ih j hj

theorem jointPower (h : Joint D n x b) (m : Nat) :
    Joint D n (pp x m) (fun i => pp (b i) m) := by
  induction m with
  | zero => exact h
  | succ _ ih => exact Joint.prod ih h

theorem jointAbsorb (h : Joint D n x b) (hx : Idem x)
    (hb : ∀ j, Idem (b j)) (i : I) :
    L D n b i ≤ G D n x b i ∧ Idem (G D n x b i) := by
  have ll : L D n b i ≤ L D n b i * L D n b i := by
    have t := D.liftMul i (n i) (b i) (b i)
    rw [show b i * b i = b i from hb i] at t
    exact t
  have lq := trans (D.liftMono i (n i) (jointTrue h i)) (D.liftTrue x i (n i))
  have qq := D.truthMul x x i (n i + 1)
  rw [show x*x=x from hx] at qq
  have a := absorb ll lq qq
  exact ⟨a.1, a.2.2.2.2⟩

-- A projection (or the identity), with the lower precision allowed more truth.
structure Project (D : Data U I B) (E : Data V I B) where
  map : U → V
  mul (x y) : map (x*y) = map x * map y
  diag (x i m) : D.diag x i m = E.diag (map x) i m
  lift (i m a) : D.lift i m a = E.lift i m a
  truth (x i m) : D.truth x i m ≤ E.truth (map x) i m

-- Only vectors derivable at a fixed bound need a common idempotent power.
def Periodic (E : Data V I B) : Prop :=
  ∀ {n x b}, Joint E n x b → ∃ m : Nat, ∀ i, Idem (pp (b i) m)

theorem projectCover {E : Data V I B} (p : Project D E) (fin : Periodic E)
    (h : Joint D n x b) :
    ∃ c, Joint E n (p.map x) c ∧ Below b c := by
  induction h with
  | diag n x =>
    refine ⟨_, Joint.diag _ _, ?_⟩
    intro i
    simp only [p.diag]
    exact refl _
  | @prod n x y b c _ _ ih jh =>
    obtain ⟨d,hd,bd⟩ := ih
    obtain ⟨f,hf,cf⟩ := jh
    rw [p.mul]
    exact ⟨_, Joint.prod hd hf, fun i => mono (bd i) (cf i)⟩
  | @lift n x b i _ ih =>
    obtain ⟨c,hc,bc⟩ := ih
    refine ⟨_, Joint.lift i hc, ?_⟩
    intro j
    by_cases e : j = i
    · subst j
      simp only [put, if_true, L, p.lift]
      exact E.liftMono _ _ (bc i)
    · simp only [put, if_neg e]; exact bc j
  | @expand n x b i _ hx hb ih =>
    obtain ⟨c,hc,bc⟩ := ih
    obtain ⟨m,hm⟩ := fin hc
    have he : Idem (p.map x) := by
      unfold Idem
      rw [← p.mul, show x*x=x from hx]
    have hp := jointPower hc m
    rw [ppIdem he] at hp
    have bc' : Below b (fun j => pp (c j) m) :=
      fun j => powerCover (hb j) (bc j) m
    refine ⟨_, Joint.expand i hp he hm, ?_⟩
    intro j
    by_cases e : j = i
    · subst j
      simp only [put, if_true]
      unfold G L
      rw [p.lift]
      exact fullMono (E.liftMono _ _ (bc' i)) (p.truth _ _ _)
    · simp only [put, if_neg e]; exact bc' j

end Joint

section Finite
variable {X : Type}

theorem collide (pool : List X) (f : Nat → X)
    (bounded : ∀ i, i ≤ pool.length → f i ∈ pool) :
    ∃ i j, i < j ∧ j ≤ pool.length ∧ f i = f j := by
  classical
  have h := bounded 0 (Nat.zero_le _)
  have pos : 0 < pool.length := List.length_pos_of_mem h
  by_cases hit : ∃ j, 0 < j ∧ j ≤ pool.length ∧ f 0 = f j
  · exact ⟨0,hit⟩
  · have len := List.length_erase_of_mem h
    have step : ∀ i, i ≤ (pool.erase (f 0)).length →
        f (i+1) ∈ pool.erase (f 0) := by
      intro i hi
      have hi' : i+1 ≤ pool.length := by omega
      have ne : f (i+1) ≠ f 0 := fun e => hit ⟨i+1,by omega,hi',e.symm⟩
      exact (List.mem_erase_of_ne ne).mpr (bounded _ hi')
    obtain ⟨i,j,hij,hj,he⟩ := collide (pool.erase (f 0)) (fun k => f (k+1)) step
    exact ⟨i+1,j+1,by omega,by omega,he⟩
termination_by pool.length
decreasing_by omega

theorem ppAdd [Sem B] (x : B) (a b : Nat) :
    pp x (a+b+1) = pp x a * pp x b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [pp, show a + b.succ = a + b + 1 by omega, ih, assoc]; rfl

theorem idemOfRepeat [Sem B] (x : B) (i d : Nat)
    (pos : 0 < d) (e : pp x i = pp x (i+d)) :
    Idem (pp x ((i+1)*d-1)) := by
  have step (a : Nat) (ha : i ≤ a) : pp x a = pp x (a+d) := by
    induction a with
    | zero => have z : i = 0 := by omega
              subst i; exact e
    | succ a ih =>
      by_cases eq : i = a+1
      · subst i; exact e
      · rw [pp, ih (by omega), Nat.succ_add]; rfl
  have steps (a : Nat) (ha : i ≤ a) (k : Nat) : pp x a = pp x (a+k*d) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc]
      exact ih.trans (step _ (by omega))
  let m := (i+1)*d - 1
  have h := Nat.le_mul_of_pos_right (i+1) pos
  change pp x m * pp x m = _
  rw [← ppAdd, show m+m+1 = m+(i+1)*d by unfold m; omega]
  exact (steps m (by unfold m; omega) (i+1)).symm

theorem finiteIdem [Sem B] (pool : List B) (all : ∀ x, x ∈ pool) (x : B) :
    ∃ m, Idem (pp x m) := by
  obtain ⟨i,j,ij,_,he⟩ := collide pool (pp x) (fun n _ => all _)
  exact ⟨_,idemOfRepeat x i (j-i) (by omega) (by rw [show i+(j-i)=j by omega]; exact he)⟩

theorem finiteVectors [Sem U] [OrdSem B] [DecidableEq I] (D : Data U I B)
    (finite : ∀ n, ∃ pool : List (I → B), ∀ x b, Joint D n x b → b ∈ pool) :
    Periodic D := by
  intro n x b h
  obtain ⟨pool,bound⟩ := finite n
  obtain ⟨i,j,ij,_,he⟩ := collide pool (fun m k => pp (b k) m)
    (fun m _ => bound _ _ (jointPower h m))
  refine ⟨(i+1)*(j-i)-1,fun k => idemOfRepeat _ _ _ (by omega) ?_⟩
  rw [show i+(j-i)=j by omega]
  exact congrFun he k

-- Enumerate all predicates on a finite list, without any hidden cardinality lemma.
def subsets (pool : List X) : List (X → Prop) :=
  match pool with
  | [] => [fun _ => False]
  | x::xs => subsets xs ++ (subsets xs).map (fun P y => y = x ∨ P y)

theorem subsetsLength (pool : List X) : (subsets pool).length = 2^pool.length := by
  induction pool with
  | nil => rfl
  | cons x xs ih => simp only [subsets, List.length_append, List.length_map, ih,
      List.length_cons, Nat.pow_succ]; omega

theorem subsetsComplete (pool : List X) (p : X → Prop)
    (hp : ∀ x, p x → x ∈ pool) : p ∈ subsets pool := by
  classical
  induction pool generalizing p with
  | nil =>
    have e : p = fun _ => False := funext fun x => propext
      ⟨fun h => by simpa using hp x h, False.elim⟩
    simp [subsets,e]
  | cons x xs ih =>
    let q := fun y => p y ∧ y ≠ x
    have hq : q ∈ subsets xs := ih q (by
      intro y hy
      exact (List.mem_cons.mp (hp y hy.1)).resolve_left hy.2)
    rw [subsets, List.mem_append]
    by_cases hx : p x
    · right
      exact List.mem_map.mpr ⟨q,hq,funext fun y => propext (by
        change (y = x ∨ p y ∧ y ≠ x) ↔ p y
        by_cases e : y = x <;> simp [e,hx])⟩
    · left
      exact ih p (fun y hy => (List.mem_cons.mp (hp y hy)).resolve_left
        (by intro e; subst y; exact hx hy))

-- Nonempty consecutive intervals [i,j) of a sequence.
inductive Span [Sem B] (a : Nat → B) : Nat → Nat → B → Prop where
  | one (i) : Span a i (i+1) (a i)
  | more {i j x} : Span a i j x → Span a i (j+1) (x * a j)

theorem spanJoin [Sem B] {a : Nat → B} {i j k : Nat} {x y : B}
    (l : Span a i j x) (r : Span a j k y) : Span a i k (x*y) := by
  induction r with
  | one => exact .more l
  | more _ ih => rw [← assoc]; exact .more ih

def Suffix [Sem B] (a : Nat → B) (j : Nat) (x : B) :=
  ∃ i, i < j ∧ Span a i j x

theorem interval [Sem B] (pool : List B) (all : ∀ x, x ∈ pool) (a : Nat → B) :
    ∃ i j x, i < j ∧ j ≤ 2^pool.length ∧ Span a i j x ∧ Idem x := by
  obtain ⟨i,j,ij,hj,h⟩ := collide (subsets pool) (Suffix a)
    (fun _ _ => subsetsComplete pool _ (fun x _ => all x))
  rw [subsetsLength] at hj
  have segment : ∀ n, i < n → ∃ x, Span a i n x := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases he : n = i
      · subst n; exact ⟨_, .one i⟩
      · obtain ⟨x,hx⟩ := ih (by omega)
        exact ⟨_,.more hx⟩
  obtain ⟨x,hx⟩ := segment j ij
  have powers (m : Nat) : Suffix a j (pp x m) := by
    induction m with
    | zero => exact ⟨i,ij,hx⟩
    | succ m ih =>
      rw [← h] at ih
      obtain ⟨k,hk,hs⟩ := ih
      exact ⟨k,by omega,spanJoin hs hx⟩
  obtain ⟨m,hm⟩ := finiteIdem pool all x
  obtain ⟨k,hk,hs⟩ := powers m
  exact ⟨k,j,_,hk,hj,hs,hm⟩
end Finite

section Partition
variable [Sem B]

/-- Lemma 7.4. Both nonempty ends have length at most s. Only a nonempty middle costs a piece. -/
inductive Layout (s : Nat) (a : Nat → B) : Nat → Nat → Nat → Prop where
  | plain {i j} : i ≤ j → Layout s a i j (j-i)
  | block {i j k l x} : i < j → j ≤ k → k < l → j-i ≤ s → l-k ≤ s →
      Span a i j x → Span a k l x → Idem x →
      Layout s a i l ((j-i)+(if j=k then 0 else 1)+(l-k))
  | cat {i j k m n} : Layout s a i j m → Layout s a j k n → Layout s a i k (m+n)

theorem Layout.ordered {s : Nat} {a : Nat → B} {i j n : Nat} (p : Layout s a i j n) :
    i ≤ j := by
  induction p with
  | plain h => exact h
  | block => omega
  | cat => omega

theorem shifted {a : Nat → B} {i j x} (k : Nat)
    (h : Span (fun n => a (k+n)) i j x) : Span a (k+i) (k+j) x := by
  induction h with
  | one => exact .one _
  | more _ ih => exact .more ih

theorem lastIndex (P : Nat → Prop) (l u : Nat) (lu : l ≤ u) (pl : P l) :
    ∃ j, l ≤ j ∧ j ≤ u ∧ P j ∧ ∀ k, j < k → k ≤ u → ¬P k := by
  classical
  induction u with
  | zero => exact ⟨l,by omega,lu,pl,by intros; omega⟩
  | succ u ih =>
    by_cases h : P (u+1)
    · exact ⟨u+1,lu,by omega,h,by intros; omega⟩
    · have lt : l ≤ u := by
        by_cases e : l = u+1
        · subst l; contradiction
        · omega
      obtain ⟨j,lj,ju,pj,m⟩ := ih lt
      refine ⟨j,lj,by omega,pj,?_⟩
      intro k jk ku
      by_cases e : k = u+1
      · exact e ▸ h
      · exact m _ jk (by omega)

/-! # Two short ends around a long interval (Section 7)

We use half-open intervals. After marking a short idempotent interval
in the first s entries, we choose its last disjoint short copy (if any).
This avoids introducing a partition into full groups of s entries.
Removing the common product from the remaining pool justifies the
same count as in the grouped argument. No neutral element is needed.
-/

namespace Blocks
/-- Every plain interval is a sequence of single entries. Each block
retains two nonempty ends with equal idempotent product and counts its
strictly nonempty intervening interval as one piece. -/
inductive Partition (s : Nat) (a : Nat → B) : Nat → Nat → Nat → Prop where
  | plain {i j} : i ≤ j → Partition s a i j (j-i)
  | block {i j k l x} : i < j → j < k → k < l → j-i ≤ s → l-k ≤ s →
      Span a i j x → Span a k l x → Idem x →
      Partition s a i l ((j-i)+1+(l-k))
  | cat {i j k m n} : Partition s a i j m → Partition s a j k n →
      Partition s a i k (m+n)

/-- These partitions work without changing the existing product lemmas. -/
theorem Partition.asLayout {s : Nat} {a : Nat → B} {i j n}
    (p : Partition s a i j n) : Layout s a i j n := by
  induction p with
  | plain le => exact .plain le
  | block ij jk kl l r f g e =>
    simpa only [if_neg (Nat.ne_of_lt jk)] using
      Layout.block ij (Nat.le_of_lt jk) kl l r f g e
  | cat _ _ h k => exact .cat h k

private theorem pieces (s : Nat) (a : Nat → B)
    (find : ∀ l, ∃ i j x, l ≤ i ∧ i < j ∧ j ≤ l+s ∧ Span a i j x ∧ Idem x)
    (u l : Nat) (lu : l ≤ u) (live : List B)
    (avail : ∀ i j x, l ≤ i → i < j → j ≤ u → j ≤ i+s →
      Span a i j x → Idem x → x ∈ live) :
    ∃ m, Partition s a l u m ∧ m ≤ live.length*(2*s+1)+s := by
  classical
  by_cases small : u < l+s
  · exact ⟨_, .plain lu, by omega⟩
  obtain ⟨i,j,x,li,ij,js,hx,idem⟩ := find l
  have member := avail i j x li ij (by omega) (by omega) hx idem
  let P := fun t => t = j ∨ ∃ k, j ≤ k ∧ k < t ∧ t ≤ k+s ∧ Span a k t x
  obtain ⟨t,jt,tu,pt,mx⟩ := lastIndex P j u (by omega) (.inl rfl)
  -- Include the initial singles in the first s pieces, not as a separate group.
  have left : ∃ n, Partition s a l t n ∧ n ≤ 2*s+1 := by
    rcases pt with eq | ⟨k,jk,kt,ks,hk⟩
    · exact ⟨_, .plain (by omega),by omega⟩
    by_cases gap : j < k
    · exact ⟨_, .cat (.plain li) (.block ij gap kt (by omega) (by omega) hx hk idem),
        by omega⟩
    -- The two marks touch. Keep every entry single.
    exact ⟨_, .plain (by omega),by omega⟩
  have next : ∀ i' j' y, t ≤ i' → i' < j' → j' ≤ u → j' ≤ i'+s →
      Span a i' j' y → Idem y → y ∈ live.erase x := by
    intro i' j' y ti' ij' ju' js' h' hy
    have ne : y ≠ x := by
      intro e
      subst y
      exact mx j' (by omega) ju' (.inr ⟨i',by omega,ij',js',h'⟩)
    exact (List.mem_erase_of_ne ne).mpr (avail _ _ _ (by omega) ij' ju' js' h' hy)
  have hl : (live.erase x).length + 1 = live.length := by
    have hp := List.length_pos_of_mem member
    rw [List.length_erase_of_mem member]
    omega
  obtain ⟨n,hn,bn⟩ := left
  obtain ⟨m,hm,bm⟩ := pieces s a find u t tu (live.erase x) next
  refine ⟨_, .cat hn hm, ?_⟩
  rw [← hl,Nat.succ_mul]
  omega
termination_by live.length
decreasing_by omega

def bound (b : Nat) := b * (2 * 2^b + 1) + 2^b

/-- Bounded decomposition into blocks. A duplicate-free enumeration
gives b equal to the cardinality of the semigroup. -/
theorem partition (pool : List B) (all : ∀ x, x ∈ pool) (a : Nat → B) (u : Nat) :
    ∃ m, Partition (2^pool.length) a 0 u m ∧ m ≤ bound pool.length := by
  refine pieces (2^pool.length) a ?_ u 0 (Nat.zero_le _) pool
    (fun _ _ x _ _ _ _ _ _ => all x)
  intro l
  obtain ⟨i,j,x,ij,b,h,e⟩ := interval pool all (fun n => a (l+n))
  exact ⟨l+i,l+j,x,by omega,by omega,by omega,shifted l h,e⟩

theorem partitionLayout (pool : List B) (all : ∀ x, x ∈ pool) (a : Nat → B) (u : Nat) :
    ∃ m, Layout (2^pool.length) a 0 u m ∧ m ≤ bound pool.length := by
  obtain ⟨m,p,h⟩ := partition pool all a u
  exact ⟨m,p.asLayout,h⟩

end Blocks

def limit (pool : List B) := Blocks.bound pool.length

theorem partition (pool : List B) (all : ∀ x, x ∈ pool) (a : Nat → B) (u : Nat) :
    ∃ m, Layout (2^pool.length) a 0 u m ∧ m ≤ limit pool :=
  Blocks.partitionLayout pool all a u
end Partition

section Coverage
variable {Y W : Type} [Sem U] [OrdSem Y] [OrdSem B] [Sem W]

-- V is the observed monoid at the fixed output precision after stabilization.
structure Target (U Y B : Type) [Sem U] [OrdSem Y] [OrdSem B] where
  V : U → Y → B → Prop
  Q : U → B
  oldPool : List Y
  oldAll : ∀ y, y ∈ oldPool
  pool : List B
  all : ∀ f, f ∈ pool
  mul {u v b c f g} : V u b f → V v c g → V (u*v) (b*c) (f*g)
  sound {u b f} : V u b f → f ≤ Q u
  expand {e c f} : V e c f → Idem e → Idem c → Idem f → V e c (f*Q e*f)

variable {M : Target U Y B} {e : U} {b : Y} {f g : B}
def Ready (M : Target U Y B) (e : U) (b : Y) (f : B) :=
  ∃ c, M.V e c f ∧ b ≤ c

theorem readyMul {e' : U} {b' : Y}
    (x : Ready M e b f) (y : Ready M e' b' g) :
    Ready M (e*e') (b*b') (f*g) := by
  obtain ⟨c,hc,bc⟩ := x
  obtain ⟨d,hd,bd⟩ := y
  exact ⟨_,M.mul hc hd,mono bc bd⟩

theorem readySame (he : Idem e) (hb : Idem b)
    (x : Ready M e b f) (y : Ready M e b g) : Ready M e b (f*g) := by
  simpa only [show e*e=e from he,show b*b=b from hb] using readyMul x y

theorem oldPower (he : Idem e) (hb : Idem b) (hf : Idem f)
    (x : Ready M e b f) : Ready M e b (f*M.Q e*f) := by
  obtain ⟨c,hc,bc⟩ := x
  obtain ⟨m,hm⟩ := finiteIdem M.oldPool M.oldAll c
  have h (n) : M.V e (pp c n) f := by
    induction n with
    | zero => exact hc
    | succ _ ih => rw [pp]; simpa only [show e*e=e from he,show f*f=f from hf] using M.mul ih hc
  exact ⟨_, M.expand (h m) he hm hf, powerCover hb bc m⟩

-- A compressed product records exactly the number of nonempty pieces.
inductive Pieces (a : Nat → B) (q : B) : Nat → Nat → Nat → B → Prop where
  | single (i) : Pieces a q i (i+1) 1 (a i)
  | hole {i j} : i < j → Pieces a q i j 1 q
  | enlarge {i j n x y} : Pieces a q i j n x → x ≤ y → Pieces a q i j n y
  | join {i j k m n f g} : Pieces a q i j m f → Pieces a q j k n g →
      Pieces a q i k (m+n) (f*g)

variable {a : Nat → B} {i j k n : Nat}

theorem piecesPos {q : B} (h : Pieces a q i j n f) : i < j ∧ 0 < n := by
  induction h with
  | single => omega
  | hole => omega
  | enlarge => assumption
  | join => omega

theorem spanPieces (h : Span a i j f) (q : B) : Pieces a q i j (j-i) f := by
  induction h with
  | one => simp only [Nat.add_sub_cancel_left]; exact .single _
  | @more j x _ ih =>
    have h := piecesPos ih
    rw [show j+1-i=j-i+1 by omega]
    exact .join ih (.single _)

theorem spanReady (he : Idem e) (hb : Idem b) (h : Span a i j f)
    (r : ∀ t, i ≤ t → t < j → Ready M e b (a t)) : Ready M e b f := by
  induction h with
  | one => exact r _ (by omega) (by omega)
  | @more j x h ih =>
    have hlt := (piecesPos (spanPieces h x)).1
    exact readySame he hb (ih (fun t l u => r t l (by omega))) (r j (by omega) (by omega))

-- Evidence of coverage by at most n compressed pieces. Empty ranges use no unit.
def Packed (M : Target U Y B) (e : U) (b : Y) (a : Nat → B) (i j n : Nat) :=
  i = j ∨ ∃ m f, m ≤ n ∧ Pieces a (M.Q e) i j m f ∧ Ready M e b f

theorem packJoin {m : Nat} (he : Idem e) (hb : Idem b)
    (l : Packed M e b a i j m) (r : Packed M e b a j k n) :
    Packed M e b a i k (m+n) := by
  rcases l with eq|⟨s,x,hs,hx,rx⟩
  · subst i
    rcases r with eq|⟨t,y,ht,hy,ry⟩
    · exact .inl eq
    · exact .inr ⟨_,_,by exact Nat.le_trans ht (by omega),hy,ry⟩
  rcases r with eq|⟨t,y,ht,hy,ry⟩
  · subst k
    exact .inr ⟨s,x,by omega,hx,rx⟩
  exact .inr ⟨s+t,x*y,by omega,.join hx hy,readySame he hb rx ry⟩

theorem packPlain (he : Idem e) (hb : Idem b) (le : i ≤ j)
    (r : ∀ t, i ≤ t → t < j → Ready M e b (a t)) : Packed M e b a i j (j-i) := by
  induction j with
  | zero => exact .inl (by omega)
  | succ j ih =>
    by_cases h : i = j+1
    · exact .inl h
    rw [show j+1-i=j-i+1 by omega]
    exact packJoin he hb (ih (by omega) (fun t l u => r t l (by omega)))
      (.inr ⟨1,_,by omega,.single j,r j (by omega) (by omega)⟩)

theorem packLayout {s : Nat} (he : Idem e) (hb : Idem b) (h : Layout s a i j n)
    (r : ∀ t, i ≤ t → t < j → Ready M e b (a t)) : Packed M e b a i j n := by
  induction h with
  | plain le => exact packPlain he hb le r
  | cat l u ih jh =>
    have := l.ordered
    have := u.ordered
    exact packJoin he hb (ih (fun t lo hi => r t lo (by omega)))
      (jh (fun t lo hi => r t (by omega) hi))
  | @block i j k l x ij jk kl _ _ left right hx =>
    have ready := spanReady he hb left (M := M) (fun t lo hi => r t lo (by omega))
    have pl := spanPieces left (M.Q e)
    have pr := spanPieces right (M.Q e)
    have block := oldPower he hb hx ready
    by_cases eq : j = k
    · subst k
      -- With an empty middle, x*x = x*x*x ≤ x*Q(e)*x.
      have le : x*x ≤ x*M.Q e*x := by
        obtain ⟨_,r',_⟩ := ready
        have z := mono (mono (refl x) (M.sound r')) (refl x)
        rwa [show x*x=x from hx] at z
      exact .inr ⟨j-i+(l-j),_,by simp,.enlarge (.join pl pr) le,block⟩
    · exact .inr ⟨j-i+1+(l-k),_,by simp [eq],.join (.join pl (.hole (by omega))) pr,block⟩

-- W is the input at fixed precision p, including the original label.
-- Level t means t applications of the binary splitting bound starting at t0.
-- The cap prevents using a precision above p.
structure Input (M : Target U Y B) (W : Type) [Sem W] where
  word : W → U
  old : W → Y
  wordMul (x y) : word (x*y) = word x * word y
  oldMul (x y) : old (x*y) = old x * old y
  demand : Nat → W → B
  cap : Nat
  lower {i j : Nat} : i ≤ j → j ≤ cap → ∀ w, demand j w ≤ demand i w
  base (w) : demand 0 w ≤ M.Q (word w)
  splitMany {t d} : d ≤ cap → ∀ xs : List W, t + xs.length ≤ d → ∀ z,
    demand d (xs.foldr (· * ·) z) ≤ (xs.map (demand t)).foldr (· * ·) (demand t z)
  split {t} : t+1 ≤ cap → ∀ x y, demand (t+1) (x*y) ≤ demand t x * demand t y

variable {D : Input M W}
def Covered (D : Input M W) (t : Nat) (w : W) : Prop :=
  ∃ f, Ready M (D.word w) (D.old w) f ∧ D.demand t w ≤ f

-- Half-open ranges in a homogeneous node. Only nonempty ranges matter.
structure Ranges (D : Input M W) (e : U) (b : Y) (u : Nat) where
  val : Nat → Nat → W
  cat {i j k : Nat} : i < j → j < k → k ≤ u → val i k = val i j * val j k
  word {i j : Nat} : i < j → j ≤ u → D.word (val i j) = e
  old {i j : Nat} : i < j → j ≤ u → D.old (val i j) = b

theorem foldPieces {Z : Type} [Sem Z] (xs ys : List Z) (x y : Z) :
    (xs ++ x :: ys).foldr (· * ·) y = xs.foldr (· * ·) x * ys.foldr (· * ·) y := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.cons_append,List.foldr_cons,ih,Sem.assoc]

/-- Flatten the layout at the children's threshold. Every nonempty middle
is a single piece. No precision is consumed at concatenations. -/
theorem listPieces {u t : Nat} (R : Ranges D e b u)
    (single : ∀ z, z < u → D.demand t (R.val z (z+1)) ≤ a z)
    (p : Pieces a (M.Q e) i j n f) (ju : j ≤ u) (cap : t ≤ D.cap) :
    ∃ (xs : List W) (z : W), xs.length + 1 = n ∧ R.val i j = xs.foldr (· * ·) z ∧
      (xs.map (D.demand t)).foldr (· * ·) (D.demand t z) ≤ f := by
  induction p with
  | single i => exact ⟨[],_,rfl,rfl,single i ju⟩
  | @hole i j ij =>
    have h := trans (D.lower (Nat.zero_le _) cap _) (D.base (R.val i j))
    rw [R.word ij ju] at h
    exact ⟨[],_,rfl,rfl,h⟩
  | enlarge _ le ih =>
    obtain ⟨xs,z,len,val,h⟩ := ih ju
    exact ⟨xs,z,len,val,trans h le⟩
  | @join i j k m n x y l r ih jh =>
    have h1 := piecesPos l
    have h2 := piecesPos r
    obtain ⟨xs,s,ls,vs,ds⟩ := ih (by omega)
    obtain ⟨ys,z,lz,vz,dz⟩ := jh ju
    refine ⟨xs ++ s :: ys,z,?_,?_,?_⟩
    · rw [List.length_append,List.length_cons]; omega
    · rw [foldPieces,R.cat h1.1 h2.1 ju,vs,vz]
    · rw [List.map_append,List.map_cons,foldPieces]
      exact mono ds dz

/-- One application of bounded splitting to the entire nonempty list. -/
theorem piecesBound {u t d : Nat} (R : Ranges D e b u)
    (single : ∀ z, z < u → D.demand t (R.val z (z+1)) ≤ a z)
    (p : Pieces a (M.Q e) i j n f) (ju : j ≤ u)
    (room : t+n ≤ d+1) (cap : d ≤ D.cap) : D.demand d (R.val i j) ≤ f := by
  have := (piecesPos p).2
  obtain ⟨xs,z,len,val,h⟩ := listPieces R single p ju (by omega)
  rw [val]
  exact trans (D.splitMany (t := t) cap xs (by omega) z) h

def stride (M : Target U Y B) := max 1 (limit M.pool - 1)

theorem manyCover {u t : Nat} (he : Idem e) (hb : Idem b)
    (R : Ranges D e b u) (hu : 0 < u)
    (children : ∀ i, i < u → Covered D t (R.val i (i+1)))
    (cap : t + stride M ≤ D.cap) : Covered D (t + stride M) (R.val 0 u) := by
  classical
  have choices : ∀ i, ∃ f, i < u → Ready M e b f ∧ D.demand t (R.val i (i+1)) ≤ f := by
    intro i
    by_cases h : i < u
    · obtain ⟨f,rf,df⟩ := children i h
      rw [R.word (by omega) h, R.old (by omega) h] at rf
      exact ⟨_,fun _ => ⟨rf,df⟩⟩
    · exact ⟨M.Q e,fun hu' => False.elim (h hu')⟩
  let a := fun i => Classical.choose (choices i)
  have ha : ∀ i, i < u → Ready M e b (a i) ∧ D.demand t (R.val i (i+1)) ≤ a i :=
    fun i => Classical.choose_spec (choices i)
  obtain ⟨n,layout,bound⟩ := partition M.pool M.all a u
  rcases packLayout he hb layout (M := M) (fun i _ hi => (ha i hi).1) with eq|⟨m,f,mn,p,r⟩
  · omega
  refine ⟨f,?_,?_⟩
  · rw [R.word hu (Nat.le_refl _),R.old hu (Nat.le_refl _)]
    exact r
  · exact piecesBound R (fun i hi => (ha i hi).2) p (Nat.le_refl _)
      (by unfold stride; omega) cap

-- Simon's theorem supplies a tree. Only the *original* colors occur here.
inductive Forest (D : Input M W) (gen : W → Prop) : Nat → W → Prop where
  | leaf {h w} : gen w → Forest D gen h w
  | two {h x y} : Forest D gen h x → Forest D gen h y → Forest D gen (h+1) (x*y)
  | many {h e b u} (R : Ranges D e b u) : 3 ≤ u → Idem e → Idem b →
      (∀ i, i < u → Forest D gen h (R.val i (i+1))) → Forest D gen (h+1) (R.val 0 u)

theorem uniformCover {gen : W → Prop}
    (leaves : ∀ w, gen w → Covered D 0 w)
    {h : Nat} {w : W} (tree : Forest D gen h w) (cap : h * stride M ≤ D.cap) :
    Covered D (h * stride M) w := by
  induction tree with
  | @leaf h w hw =>
    obtain ⟨f,rf,df⟩ := leaves w hw
    exact ⟨f,rf, trans (D.lower (Nat.zero_le _) cap w) df⟩
  | @two h x y _ _ ih jh =>
    rw [Nat.succ_mul] at cap ⊢
    have hc : h * stride M ≤ D.cap := by omega
    obtain ⟨f,rf,df⟩ := ih hc
    obtain ⟨g,rg,dg⟩ := jh hc
    have hs : h * stride M + 1 ≤ h * stride M + stride M :=
      Nat.add_le_add_left (Nat.le_max_left 1 _) _
    refine ⟨f*g,?_,?_⟩
    · rw [D.wordMul,D.oldMul]
      exact readyMul rf rg
    · exact trans (D.lower hs cap _) (trans (D.split (Nat.le_trans hs cap) x y) (mono df dg))
  | @many h e b u R hu he hb _ ih =>
    rw [Nat.succ_mul] at cap ⊢
    exact manyCover he hb R (by omega) (fun i hi => ih i hi (by omega)) cap
end Coverage

section Rank
variable [OrdSem B]
structure Palette (B : Type) [OrdSem B] where
  pool : List B
  complete : ∀ x, x ∈ pool
  unique : pool.Nodup
  one : B
  unit : ∀ x, x*one = x

open Classical in
noncomputable def ideal (P : Palette B) (f : B) :=
  P.pool.filter (fun x => decide (∃ b, x = f*b))

variable (P : Palette B)
theorem inIdeal (f x : B) : x ∈ ideal P f ↔ ∃ b, x = f*b := by
  classical
  simp [ideal, P.complete]

theorem idealUnique (f : B) : (ideal P f).Nodup :=
  P.unique.sublist List.filter_sublist

noncomputable def rank (P : Palette B) (f : B) :=
  P.pool.length + 1 - (ideal P f).length

theorem rankBounds (f : B) : 1 ≤ rank P f ∧ rank P f ≤ P.pool.length := by
  have h : f ∈ ideal P f := (inIdeal P f f).mpr ⟨P.one,(P.unit f).symm⟩
  have l := List.length_pos_of_mem h
  have u : (ideal P f).length ≤ P.pool.length := List.length_filter_le _ _
  unfold rank; omega

theorem rankMul (x y : B) :
    rank P x ≤ rank P (x*y) ∧ rank P y ≤ rank P (x*y) := by
  have a : ideal P (x*y) ⊆ ideal P x := by
    intro z hz
    obtain ⟨t,rfl⟩ := (inIdeal P _ _).mp hz
    exact (inIdeal P _ _).mpr ⟨y*t, assoc _ _ _⟩
  have b : ideal P (x*y) ⊆ (ideal P y).map (x * ·) := by
    intro z hz
    obtain ⟨t,rfl⟩ := (inIdeal P _ _).mp hz
    exact List.mem_map.mpr ⟨y*t, (inIdeal P _ _).mpr ⟨t,rfl⟩,(assoc _ _ _).symm⟩
  have l := (idealUnique P _).length_le_of_subset a
  have r := (idealUnique P _).length_le_of_subset b
  rw [List.length_map] at r
  unfold rank; omega

theorem rankRise {f g : B} (hg : Idem g) (fg : f*g=g) (gf : g*f=g)
    (ne : f ≠ g) : rank P f < rank P g := by
  obtain ⟨incl,sep⟩ := strictIdeal hg fg gf ne
  have nd : (f :: ideal P g).Nodup :=
    List.nodup_cons.mpr ⟨fun h => sep ((inIdeal P _ _).mp h),idealUnique P g⟩
  have sub : f :: ideal P g ⊆ ideal P f := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl|h
    · exact (inIdeal P _ _).mpr ⟨P.one,(P.unit _).symm⟩
    · obtain ⟨t,rfl⟩ := (inIdeal P _ _).mp h
      exact (inIdeal P _ _).mpr (incl t)
  have lt := nd.length_le_of_subset sub
  rw [List.length_cons] at lt
  have u : (ideal P f).length ≤ P.pool.length := List.length_filter_le _ _
  unfold rank; omega

end Rank

section Trees
-- The guard and the middle factor can both contribute an exponential term.
def cost (N w a m : Nat) := (N+1)*3^w + a + m

theorem guardDrop {N w u v a a' m m' : Nat} (hu : u < w) (hv : v < w)
    (ha : a' ≤ N) (hm : m' ≤ m) :
    cost N u a' (cost N v 0 m') < cost N w a m := by
  cases w with
  | zero => omega
  | succ w =>
    have left := Nat.mul_le_mul_left (N+1)
      (Nat.pow_le_pow_right (by decide : 0 < 3) (show u ≤ w by omega))
    have right := Nat.mul_le_mul_left (N+1)
      (Nat.pow_le_pow_right (by decide : 0 < 3) (show v ≤ w by omega))
    have pos := Nat.le_mul_of_pos_right (N+1) (Nat.one_le_pow w 3 (by decide))
    unfold cost
    rw [Nat.pow_succ, ← Nat.mul_assoc]
    omega

theorem propagate {N w u a a' m m' : Nat} (hu : u < w) (ha : a' ≤ N)
    (hm : m' ≤ m) : cost N u a' m' < cost N w a m := by
  have h := guardDrop (N:=N) (a:=a) hu hu ha hm
  unfold cost at *
  omega

theorem middleDrop {N w a m t n : Nat} (ht : t ≤ m) (hn : n ≤ N) :
    t+n < cost N w a m := by
  have pos := Nat.le_mul_of_pos_right (N+1) (Nat.one_le_pow w 3 (by decide))
  unfold cost
  omega

variable {T : Type} [Sem U]
theorem commonRoot (P : U → Prop) (nonempty : ∃ b, P b)
    (closed : ∀ x y, P x → P y → P (x*y))
    (jobs : List T) (supports : U → T → Prop)
    (insert : ∀ t ∈ jobs, ∃ e, P e ∧
      ∀ l r, P l → P r → supports (l*e*r) t) :
    ∃ w, P w ∧ ∀ t ∈ jobs, supports w t := by
  obtain ⟨b,hb⟩ := nonempty
  have aux : ∃ m, P m ∧ ∀ l r, P l → P r → ∀ t ∈ jobs, supports (l*m*r) t := by
    induction jobs with
    | nil => exact ⟨b,hb,by simp⟩
    | cons a tail ih =>
      obtain ⟨e,he,atHead⟩ := insert a (by simp)
      obtain ⟨m,hm,atTail⟩ := ih (fun t ht => insert t (List.mem_cons_of_mem _ ht))
      refine ⟨e*m,closed _ _ he hm,?_⟩
      intro l r hl hr t ht
      rw [← assoc l e m]
      rcases List.mem_cons.mp ht with eq|mem
      · subst t
        rw [assoc (l*e)]
        exact atHead l (m*r) hl (closed _ _ hm hr)
      · exact atTail (l*e) r (closed _ _ hl he) hr t mem
  obtain ⟨m,hm,good⟩ := aux
  exact ⟨b*m*b,closed _ _ (closed _ _ hb hm) hb,good _ _ hb hb⟩

end Trees

section Coordinates
variable [Sem U] [OrdSem B] [DecidableEq I]

def replaceN (mask : I → Bool) (m n : I → Nat) : I → Nat :=
  fun i => if mask i then m i else n i
def replaceB (D : Data U I B) (mask : I → Bool) (m : I → Nat)
    (x : U) (b : I → B) : I → B :=
  fun i => if mask i then D.diag x i (m i) else b i

theorem editCoord {D : Data U I B} (mask : I → Bool) (m : I → Nat)
    {n : I → Nat} {x : U} {b : I → B} (i : I) (g g' : B)
    (h : Joint D (replaceN mask m n) x (replaceB D mask m x b))
    (op : mask i = false → Joint D (inc (replaceN mask m n) i) x
      (put (replaceB D mask m x b) i g'))
    (agree : mask i = false → g = g') :
    Joint D (replaceN mask m (inc n i)) x (replaceB D mask m x (put b i g)) := by
  cases e : mask i with
  | true =>
    have hn : replaceN mask m (inc n i) = replaceN mask m n := by
      funext j; by_cases eq : j = i <;> simp [replaceN,inc,put,eq,e]
    have hb : replaceB D mask m x (put b i g) = replaceB D mask m x b := by
      funext j; by_cases eq : j = i <;> simp [replaceB,put,eq,e]
    rw [hn,hb]; exact h
  | false =>
    have hn : replaceN mask m (inc n i) = inc (replaceN mask m n) i := by
      funext j; by_cases eq : j = i <;> simp [replaceN,inc,put,eq,e]
    have hb : replaceB D mask m x (put b i g) = put (replaceB D mask m x b) i g' := by
      funext j; by_cases eq : j = i <;> simp [replaceB,put,eq,e,agree e]
    rw [hn,hb]; exact op e

-- m=0 forgets any chosen coordinates. Starting at zero, arbitrary m pads them.
theorem reset {D : Data U I B} (mask : I → Bool) (m : I → Nat)
    {n : I → Nat} {x : U} {b : I → B} (h : Joint D n x b) :
    Joint D (replaceN mask m n) x (replaceB D mask m x b) := by
  induction h with
  | diag n x =>
    have e : replaceB D mask m x (fun i => D.diag x i (n i)) =
        fun i => D.diag x i (replaceN mask m n i) := by
      funext i; cases h : mask i <;> simp [replaceB,replaceN,h]
    rw [e]; exact .diag _ _
  | @prod n x y b c _ _ ih jh =>
    have e : replaceB D mask m (x*y) (Times b c) =
        Times (replaceB D mask m x b) (replaceB D mask m y c) := by
      funext i; cases h : mask i <;> simp [replaceB,Times,h,D.diagMul]
    rw [e]; exact .prod ih jh
  | @lift n x b i _ ih =>
    apply editCoord mask m i _ (L D (replaceN mask m n) (replaceB D mask m x b) i) ih
    · exact fun _ => .lift i ih
    · intro h; simp [L,replaceN,replaceB,h]
  | @expand n x b i _ hx hb ih =>
    have idem : ∀ j, Idem (replaceB D mask m x b j) := by
      intro j
      cases e : mask j with
      | false => simpa [replaceB,e] using hb j
      | true =>
        simp only [replaceB,e,if_true,Idem]
        rw [← D.diagMul,show x*x=x from hx]
    apply editCoord mask m i _ (G D (replaceN mask m n) x (replaceB D mask m x b) i) ih
    · exact fun _ => .expand i ih hx idem
    · intro h; simp [G,L,replaceN,replaceB,h]
end Coordinates

section Cuts
variable [Sem U] [Sem V] [OrdSem B] [DecidableEq I] {A : Type}
variable {D : Data U I B} {n : I → Nat} {x : U} {f : I → B}

structure Words (A U : Type) [Sem U] where
  val : List A → U
  cat (s t) : val (s++t) = val s * val t
  onto (u) : ∃ w, val w = u

def Cuts (D : Data U I B) (W : Words A U) (n : I → Nat) (w : List A) (f : I → B) :=
  ∀ a b, w = a++b → ∃ l r, Joint D n (W.val a) l ∧ Joint D n (W.val b) r ∧
    Below f (Times l r)

variable {W : Words A U} {s t : List A}

-- The cut may lie on either side, including at the common boundary.
theorem glue {l r c d : I → B} (cs : Cuts D W n s l) (ct : Cuts D W n t r)
    (left : Joint D n (W.val s) c) (right : Joint D n (W.val t) d)
    (one : Below f (Times l d)) (two : Below f (Times c r)) :
    Cuts D W n (s++t) f := by
  intro a b e
  rcases List.append_eq_append_iff.mp e with ⟨u,rfl,rfl⟩ | ⟨u,rfl,rfl⟩
  · obtain ⟨p,q,hp,hq,pq⟩ := ct u b rfl
    rw [W.cat]
    refine ⟨_,_,.prod left hp,hq,?_⟩
    intro i
    simp only [Times,assoc]
    exact trans (two i) (mono (refl _) (pq i))
  · obtain ⟨p,q,hp,hq,pq⟩ := cs a u rfl
    rw [W.cat]
    refine ⟨_,_,hp,.prod hq right,?_⟩
    intro i
    simp only [Times,← assoc]
    exact trans (one i) (mono (pq i) (refl _))

theorem liftCuts (i : I) (cs : Cuts D W n s f) :
    Cuts D W (inc n i) s (put f i (L D n f i)) := by
  intro a b e
  obtain ⟨p,q,hp,hq,pq⟩ := cs a b e
  refine ⟨_,_,.lift i hp,.lift i hq,?_⟩
  intro j
  by_cases eq : j = i
  · subst j
    simp only [Times,put,if_true,L]
    exact trans (D.liftMono _ _ (pq i)) (D.liftMul _ _ _ _)
  · simp only [Times,put,if_neg eq]; exact pq j

theorem allCuts (W : Words A U) (h : Joint D n x f) :
    ∃ w, W.val w = x ∧ Cuts D W n w f := by
  induction h with
  | diag n x =>
    obtain ⟨w,rfl⟩ := W.onto x
    refine ⟨w,rfl,?_⟩
    rintro a b rfl
    refine ⟨_,_,.diag _ _,.diag _ _,?_⟩
    intro i
    simp only [W.cat, D.diagMul, Times]
    exact refl _
  | prod h k ih jh =>
    obtain ⟨s,rfl,cs⟩ := ih
    obtain ⟨t,rfl,ct⟩ := jh
    exact ⟨s++t,W.cat s t,glue cs ct h k (fun _ => refl _) (fun _ => refl _)⟩
  | lift i _ ih =>
    obtain ⟨w,hw,cs⟩ := ih
    exact ⟨w,hw,liftCuts i cs⟩
  | @expand n x b i h hx hb ih =>
    obtain ⟨w,rfl,cs⟩ := ih
    have ex := Joint.expand i h hx hb
    have cl := liftCuts i cs
    have ll : L D n b i ≤ L D n b i * L D n b i := by
      have eq := D.liftMul i (n i) (b i) (b i)
      rw [show b i * b i = b i from hb i] at eq
      exact eq
    refine ⟨w++w,(W.cat w w).trans hx,glue cl cl ex ex ?_ ?_⟩
    · intro j
      by_cases e : j = i
      · subst j
        simp only [Times,put,if_true,G]
        rw [← assoc (L D n b i) (_ * _),← assoc]
        exact mono (mono ll (refl _)) (refl _)
      · simp only [Times,put,if_neg e,show b j * b j = b j from hb j]
        exact refl _
    · intro j
      by_cases e : j = i
      · subst j
        simp only [Times,put,if_true,G]
        rw [assoc (_ * _) (L D n b i) (L D n b i)]
        exact mono (refl _) ll
      · simp only [Times,put,if_neg e,show b j * b j = b j from hb j]
        exact refl _

-- The fiber condition is exactly the one-step precision dependency.
theorem jointSplit {E : Data V I B} (W : Words A U) (p : Project D E)
    (fin : Periodic E) (u v : U)
    (fiber : ∀ w, W.val w = u*v → ∃ a b, w = a++b ∧
      p.map (W.val a) = p.map u ∧ p.map (W.val b) = p.map v)
    (h : Joint D n (u*v) f) :
    ∃ l r, Joint E n (p.map u) l ∧ Joint E n (p.map v) r ∧
      Below f (Times l r) := by
  obtain ⟨w,hw,cs⟩ := allCuts W h
  obtain ⟨a,b,e,ha,hb⟩ := fiber w hw
  obtain ⟨s,t,hs,ht,st⟩ := cs a b e
  obtain ⟨l,hl,sl⟩ := projectCover p fin hs
  obtain ⟨r,hr,tr⟩ := projectCover p fin ht
  rw [ha] at hl
  rw [hb] at hr
  exact ⟨l,r,hl,hr,fun i => trans (st i) (mono (sl i) (tr i))⟩
end Cuts

section Insertion
variable [Sem U]
-- The insertion lemma from the quotient theory supplies the local comparison.
theorem insertChild (P : U → Prop) (closed : ∀ x y, P x → P y → P (x*y))
    (le : U → U → Prop) (supports : U → Prop)
    (context : ∀ l r x z, le x z → le (l*x*r) (l*z*r))
    (down : ∀ x z, le x z → supports z → supports x)
    (v y : U) (hv : P v) (m : Nat) (ins : le (pp v m) (pp v m*y*pp v m))
    (outer : ∀ a b, P a → P b → supports (a*y*b)) :
    ∃ e, P e ∧ ∀ l r, P l → P r → supports (l*e*r) := by
  have inP (n) : P (pp v n) := by
    induction n with
    | zero => exact hv
    | succ _ ih => exact closed _ _ ih hv
  refine ⟨_,inP m,?_⟩
  intro l r hl hr
  apply down _ _ (context l r _ _ ins)
  have h := outer _ _ (closed _ _ hl (inP m)) (closed _ _ (inP m) hr)
  simpa only [assoc] using h
end Insertion

end TCS178

-- Dependency audit for every named theorem above.
#print axioms TCS178.ppIdem
#print axioms TCS178.ppMono
#print axioms TCS178.powerCover
#print axioms TCS178.absorb
#print axioms TCS178.fullMono
#print axioms TCS178.strictIdeal
#print axioms TCS178.jointTrue
#print axioms TCS178.zeroCoord
#print axioms TCS178.jointPower
#print axioms TCS178.jointAbsorb
#print axioms TCS178.projectCover
#print axioms TCS178.collide
#print axioms TCS178.ppAdd
#print axioms TCS178.idemOfRepeat
#print axioms TCS178.finiteIdem
#print axioms TCS178.finiteVectors
#print axioms TCS178.subsetsLength
#print axioms TCS178.subsetsComplete
#print axioms TCS178.spanJoin
#print axioms TCS178.interval
#print axioms TCS178.Layout.ordered
#print axioms TCS178.shifted
#print axioms TCS178.lastIndex
#print axioms TCS178.Blocks.partition
#print axioms TCS178.partition
#print axioms TCS178.readyMul
#print axioms TCS178.readySame
#print axioms TCS178.oldPower
#print axioms TCS178.piecesPos
#print axioms TCS178.spanPieces
#print axioms TCS178.spanReady
#print axioms TCS178.packJoin
#print axioms TCS178.packPlain
#print axioms TCS178.packLayout
#print axioms TCS178.foldPieces
#print axioms TCS178.listPieces
#print axioms TCS178.piecesBound
#print axioms TCS178.manyCover
#print axioms TCS178.uniformCover
#print axioms TCS178.inIdeal
#print axioms TCS178.idealUnique
#print axioms TCS178.rankBounds
#print axioms TCS178.rankMul
#print axioms TCS178.rankRise
#print axioms TCS178.guardDrop
#print axioms TCS178.propagate
#print axioms TCS178.middleDrop
#print axioms TCS178.commonRoot
#print axioms TCS178.editCoord
#print axioms TCS178.reset
#print axioms TCS178.glue
#print axioms TCS178.liftCuts
#print axioms TCS178.allCuts
#print axioms TCS178.jointSplit
#print axioms TCS178.insertChild
