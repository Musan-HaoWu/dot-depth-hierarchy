import DirectSplitting
namespace Direct.Limits
set_option autoImplicit false
open Classical
variable {Y : Type}
structure Operator (Y : Type) where
  next : (Y → Prop) → Y → Prop
  mono : ∀ {p q : Y → Prop}, (∀ y, p y → q y) → ∀ y, next p y → next q y
  keep : ∀ (p : Y → Prop) y, p y → next p y

namespace Operator
variable (D : Operator Y)
def round : Nat → Y → Prop
  | 0 => fun _ => False
  | n+1 => D.next (round n)

theorem more (i j : Nat) (h : i ≤ j) : ∀ y, D.round i y → D.round j y := by
  induction h with
  | refl => exact fun _ p => p
  | step _ ih => exact fun _ p => D.keep _ _ (ih _ p)

/-- Every strict increase consumes at least one previously unseen entry.
Duplicates in the finite list do not affect this upper bound. -/
theorem fixed (l : List Y)
    (supported : ∀ (p : Y → Prop), (∀ y, p y → y ∈ l) → ∀ y, D.next p y → y ∈ l) :
    ∀ y, D.next (D.round l.length) y → D.round l.length y := by
  have stay (i : Nat) : ∀ y, D.round i y → y ∈ l := by
    induction i with
    | zero => exact fun _ e => False.elim e
    | succ _ h => exact supported _ h
  have go (i : Nat) :
      (∀ y, D.round (i+1) y → D.round i y) ∨ i+1 ≤ tally l (D.round (i+1)) := by
    induction i with
    | zero =>
      have b := (tallies l (D.more 0 1 (by omega))).2
      by_cases t : tally l (D.round 1) ≤ tally l (D.round 0)
      · exact .inl (fun y p => b t y (stay _ y p) p)
      exact .inr (Nat.lt_of_le_of_lt (Nat.zero_le _) (Nat.lt_of_not_ge t))
    | succ i ih =>
      rcases ih with e|e
      · exact .inl (D.mono e)
      have b := (tallies l (D.more (i+1) (i+2) (by omega))).2
      by_cases t : tally l (D.round (i+2)) ≤ tally l (D.round (i+1))
      · exact .inl (fun y p => b t y (stay _ y p) p)
      exact .inr (Nat.lt_of_le_of_lt e (Nat.lt_of_not_ge t))
  have top : tally l (D.round (l.length+1)) ≤ l.length := List.length_filter_le _ _
  exact (go l.length).resolve_right (by omega)

theorem least (p : Y → Prop) (closed : ∀ y, D.next p y → p y) (i) :
    ∀ y, D.round i y → p y := by
  induction i with
  | zero => exact fun _ m => False.elim m
  | succ _ ih => exact fun _ e => closed _ (D.mono ih _ e)
end Operator
end Direct.Limits
