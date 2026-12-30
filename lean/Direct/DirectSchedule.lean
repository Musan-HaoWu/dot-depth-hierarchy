import DirectGenerated
import DirectSimon

/-! Explicit numerical choices in Sections 6 and 7.
The mass of the old coordinates bounds every old slot parameter.
One and the same choice therefore works for all vectors of mass at most v. -/
namespace Direct.Limits
open TCS178 Shape
set_option autoImplicit false

def mass (B : Limits) (n : Params) := ((low B.h).map n).sum
def pieces (b : Nat) := b * (2 * 2^b + 1) + 2^b
def layers (points h theta b : Nat) :=
  Colour.height (points * (theta+1)^(h+1)) * max 1 (pieces b - 1)

variable {M W A : Type} [Sem M] [Sem W] {B : Limits} {S : System M W}
    {b : B.Exact M}

namespace System
variable (S : System M W) (B : Limits)
def rounds (j r k v : Nat) :=
  layers (S.seq k).points.length B.h (B.theta v) (2^B.diagrams j r)

def coverBound (j r k v q : Nat) :=
  schedule (Cuts.next S B j r) q (S.rounds B j r k v)

def single (j r k : Nat) : Nat → Nat
  | 0 => S.coverBound B j r k 0 k
  | v+1 => S.coverBound B j r k (v+1)
      (Cuts.bound S B j r (single j r k v) (Observation.fac (2^B.diagrams j r)-1))

def omitGrade (B : Limits) (j : Nat) (n : Params) :=
  replaceN (fun i => decide (i = j ∨ i ∉ low B.h)) (fun _ => 0) n

def rate : Tower.Rate := fun n i p k =>
  S.single B i (S.r p) k (B.mass (omitGrade B i n))
end System

theorem oldSize (p : B.Exact M) (E : UnitInfo M) (n : Params) (j v : Nat)
    (small : ∀ i ∈ low B.h, i ≠ j → n i ≤ v) :
    Nat.card (Old B M n j) ≤ (B.theta v+1)^(B.h+1) := by
  classical
  have encode (i : Nat) (hi : i ∈ low B.h) (ne : i ≠ j) :
      ∃ f : Slice B M i (n i) → Fin (B.theta v + 1), Function.Injective f := by
    obtain ⟨a,ha⟩ := Slice.pool (r := n i) p hi E
    have dm := Count.mono ((p.active i hi (n i)).2) ((p.active i hi v).2)
      (fun t => fitsMono p.grow i (n i) v t (small i hi ne))
    have le := Nat.le_trans ha (Nat.pow_le_pow_right (by decide : 0 < 2) dm)
    have top := room (B := B) v i hi
    refine ⟨fun x => ⟨Pool.index a.pool x,?_⟩,?_⟩
    · have := Pool.index_lt (a.complete x)
      omega
    · intro x y e
      exact Pool.index_inj (a.complete x) (a.complete y) (congrArg Fin.val e)
  let code (x : Old B M n j) (i : Fin (B.h+1)) : Fin (B.theta v+1) :=
    if h : i.val ∈ low B.h ∧ i.val ≠ j then
      (encode i.val h.1 h.2).choose (x.get i.val h.2) else 0
  have inj : Function.Injective code := by
    intro x y e
    apply Old.ext
    intro i ne
    by_cases hi : i ∈ low B.h
    · have z := congrFun e (⟨i,Nat.lt_succ_of_le (low_mem.mp hi).2⟩ : Fin (B.h+1))
      simp only [code,dif_pos (And.intro hi ne)] at z
      exact (encode i hi ne).choose_spec z
    · have empty (a : Slice B M i (n i)) (t) : ¬a.bag.mem t := by
        intro ha
        obtain ⟨sz,q⟩ := a.fit _ ha
        have zero : B.alphabet i (n i) = 0 := by
          by_cases pos : i = 0
          · rw [pos]; exact p.atZero _
          · exact p.void i (by rw [low_mem] at hi; omega) _
        cases t
        rw [Rose.All] at q
        rw [slots,cap,zero,Nat.mul_zero] at sz
        omega
      exact Slice.ext (Bag.ext (fun t => iff_of_false (empty _ t) (empty _ t)))
  simpa only [Nat.card_fun,Nat.card_fin] using Nat.card_le_card_of_injective code inj

theorem stride_le {U Y D : Type} [Sem U] [OrdSem Y] [OrdSem D] (T : Target U Y D)
    {b : Nat} (h : T.pool.length ≤ b) : stride T ≤ max 1 (pieces b - 1) := by
  have a := Nat.pow_le_pow_right (by decide : 0 < 2) h
  have e : limit T.pool ≤ pieces b :=
    Nat.add_le_add (Nat.mul_le_mul h (Nat.add_le_add_right (Nat.mul_le_mul_left _ a) _)) a
  exact max_le_max (Nat.le_refl _) (Nat.sub_le_sub_right e _)
end Direct.Limits
