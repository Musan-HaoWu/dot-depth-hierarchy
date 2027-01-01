import V7Compression

/-! # The positive idempotent power of a finite monoid element -/

namespace Direct.Products
set_option autoImplicit false
variable {B : Type} [Monoid B]

/-- A collision among the first `card B + 1` powers gives a period `d`.
The last multiple of `d` up to the second index lies in the periodic part. -/
theorem bounded_power [Finite B] (g : B) :
    ∃ r : ℕ, 0 < r ∧ r ≤ Nat.card B ∧ g^r * g^r = g^r := by
  let := Fintype.ofFinite B
  obtain ⟨i,j,ij,hj,eq⟩ := TCS178.collide (Finset.univ : Finset B).toList
    (fun n => g^n) (by simp)
  have size : j ≤ Nat.card B := by simpa [Nat.card_eq_fintype_card] using hj
  let d := j-i
  let r := d * (j/d)
  have hd : 0 < d := Nat.sub_pos_of_lt ij
  have residue := Nat.mod_lt j hd
  have split : r + j%d = j := Nat.div_add_mod j d
  have after : i < r := by omega
  refine ⟨r,by omega,by omega,?_⟩
  have step : g^r * g^d = g^r := by
    obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le after.le
    rw [hn,Nat.add_comm i n,pow_add,mul_assoc,← pow_add,show i+d=j by omega,← eq]
  have repeatStep (t : ℕ) : g^r * (g^d)^t = g^r := by
    induction t with
    | zero => simp
    | succ t ih => rw [pow_succ,← mul_assoc,ih,step]
  simpa only [← pow_mul] using repeatStep (j/d)

/-- Raising both idempotents to the common exponent `r*s` identifies them. -/
theorem unique_power (g : B) {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    (ir : g^r*g^r=g^r) (is' : g^s*g^s=g^s) : g^r = g^s := by
  calc
    g^r = (g^r)^s := ((show IsIdempotentElem (g^r) from ir).pow_eq hs.ne').symm
    _ = (g^s)^r := by rw [← pow_mul,Nat.mul_comm, pow_mul]
    _ = g^s := (show IsIdempotentElem (g^s) from is').pow_eq hr.ne'

/-- Each positive power of a sandwich retains the outer idempotent. -/
theorem absorb_power {f q : B} (hf : f*f=f) {r : ℕ} (hr : 0 < r) :
    f*(f*q*f)^r = (f*q*f)^r ∧ (f*q*f)^r * f = (f*q*f)^r := by
  cases r with
  | zero => contradiction
  | succ n =>
    constructor
    · rw [pow_succ',← mul_assoc,← mul_assoc,← mul_assoc,hf]
    · rw [pow_succ,mul_assoc,mul_assoc (f*q),hf]

#print axioms bounded_power
#print axioms unique_power
#print axioms absorb_power
end Direct.Products
