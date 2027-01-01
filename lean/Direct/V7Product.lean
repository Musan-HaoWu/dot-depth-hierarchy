import V7Balance
import V7Exponent
import V7Height
import V7Pieces

/-!
# Uniform product coverage by idempotent powers

Only a binary cut is assumed. The relation need not accept the first
correction. It need only accept its idempotent positive power. We
construct the rank from B, independently of the demands.
-/
namespace Direct.Products
open Ranked
set_option autoImplicit false

/-- With the default limit, the bounded trigger below says just that
the relation accepts the unique idempotent power. -/
theorem powerTrigger {B : Type} [Monoid B] [Finite B] (g : B) (R : B → Prop) :
    R (g^(bounded_power g).choose) ↔
      ∃ r : ℕ, 0 < r ∧ r ≤ Nat.card B ∧ g^r * g^r = g^r ∧ R (g^r) := by
  obtain ⟨p,b,i⟩ := (bounded_power g).choose_spec
  constructor
  · intro h
    exact ⟨_,p,b,i,h⟩
  · rintro ⟨r,hr,_,ir,h⟩
    rwa [unique_power g p hr i ir]

structure Tower (X C B : Type) [Monoid X] [Monoid C] [Monoid B] [PartialOrder B]
    (k : ℕ) where
  γ : X →* C
  Q : C → B
  demand : ℕ → X → B
  base : ∀ x, demand k x = Q (γ x)
  mono : ∀ {a b c d : B}, a ≤ b → c ≤ d → a*c ≤ b*d
  lower : ∀ t p, k ≤ t → t ≤ p → ∀ u, demand p u ≤ demand t u
  σ : ℕ → ℕ
  ge : ∀ t, k ≤ t → t ≤ σ t
  split : ∀ t, k ≤ t → ∀ x y, demand (σ t) (x*y) ≤ demand t x * demand t y
  R : C → B → Prop
  mul : ∀ {x y g f}, R x g → R y f → R (x*y) (g*f)
  limit : ℕ
  pos : 0 < limit
  trigger : ∀ {e f}, R e f → e*e=e → f*f=f →
    ∃ r : ℕ, 0 < r ∧ r ≤ limit ∧ (f*Q e*f)^r * (f*Q e*f)^r = (f*Q e*f)^r ∧ R e ((f*Q e*f)^r)

namespace Tower
variable {X C B : Type} [Monoid X] [Monoid C] [Monoid B] [PartialOrder B]
    {k t q : ℕ} (D : Tower X C B k)

def Covered (t : ℕ) (u : X) := ∃ g, D.R (D.γ u) g ∧ D.demand t u ≤ g

theorem raise (kt : k ≤ t) (tp : t ≤ q) {u : X} (c : D.Covered t u) : D.Covered q u := by
  obtain ⟨g,r,d⟩ := c
  exact ⟨g,r,(D.lower t q kt tp u).trans d⟩

noncomputable def steps [Finite B] :=
  Rules.heightBound (Nat.card (C × B)) (idealHeight D.mono)


private def depth := Nat.log2 (2*D.limit)+1

private def next (t : ℕ) := D.σ^[D.depth] t

private theorem next_ge (kt : k ≤ t) : t ≤ D.next t :=
  iter_ge D.σ D.ge _ _ kt

private theorem splitAt (kt : k ≤ t) (xs : List X) (pos : 1 ≤ xs.length)
    (len : xs.length ≤ 2*D.limit+1) :
    D.demand (D.next t) xs.prod ≤ (xs.map (D.demand t)).prod :=
  balancedDemand D.demand D.mono D.σ D.ge D.lower D.split t D.depth kt xs pos
    (len.trans (pieces_bound D.limit))

private def Holds (t : ℕ) (u : X) (a : C × B) : Prop :=
  a.1 = D.γ u ∧ D.R a.1 a.2 ∧ D.demand t u ≤ a.2

private theorem product {u v : X} {a c : C × B}
    (kt : k ≤ t) (hu : D.Holds t u a) (hv : D.Holds t v c) :
    D.Holds (D.next t) (u*v) (a*c) := by
  have pos := D.pos
  have cover := D.splitAt kt [u,v] (by simp) (by simp; omega)
  simp only [List.prod_cons,List.prod_nil,mul_one,List.map_cons,List.map_nil] at cover
  exact ⟨by rw [map_mul,← hu.1,← hv.1]; rfl,D.mul hu.2.1 hv.2.1,
    cover.trans (D.mono hu.2.2 hv.2.2)⟩

/-- A homogeneous interval gives its old colour, or a colour of higher
ideal score. The correction need not itself be idempotent. -/
private theorem homogeneous [Finite B] {e : C × B} (idem : e*e = e)
    (kt : k ≤ t) (xs : List X) (big : 3 ≤ xs.length)
    (ok : ∀ x ∈ xs, D.Holds t x e) :
    D.Holds (D.next t) xs.prod e ∨
      ∃ c, D.Holds (D.next t) xs.prod c ∧
        idealScore D.mono e.2 < idealScore D.mono c.2 := by
  have ie : e.1*e.1 = e.1 := congrArg Prod.fst idem
  have hf : e.2*e.2 = e.2 := congrArg Prod.snd idem
  have ne : xs ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil xs ne
  have acc := (ok x hx).2.1
  obtain ⟨r,hr,rl,hi,ready⟩ := D.trigger acc ie hf
  have same (ys : List X) (nz : ys ≠ []) (sub : ∀ y ∈ ys, y ∈ xs) :
      D.γ ys.prod = e.1 := by
    have eq : ∀ y ∈ ys, D.γ y = e.1 := fun y hy => (ok y (sub y hy)).1.symm
    rw [map_list_prod,List.map_eq_replicate_iff.mpr eq,List.prod_replicate]
    exact (show IsIdempotentElem e.1 from ie).pow_eq (by simpa using nz)
  have col := (same xs ne (fun _ a => a)).symm
  have single : ∀ y ∈ xs, D.demand t y ≤ e.2 := fun y hy => (ok y hy).2.2
  by_cases long : 2*r+1 ≤ xs.length
  · have block (ys : List X) (nz : ys ≠ []) (sub : ∀ y ∈ ys, y ∈ xs) :
        D.demand t ys.prod ≤ D.Q e.1 := by
      exact (D.lower _ _ le_rfl kt ys.prod).trans_eq
        ((D.base _).trans (congrArg D.Q (same ys nz sub)))
    obtain ⟨zs,prod,len,h⟩ :=
      alternatingPieces _ D.mono _ _ hf r xs long hr single block
    obtain ⟨fg,gf⟩ := absorb_power (q := D.Q e.1) hf hr
    rw [gf] at h
    have all : D.Holds (D.next t) xs.prod (e.1,(e.2 * D.Q e.1 * e.2)^r) := by
      refine ⟨col,ready,?_⟩
      rw [← prod]
      exact (D.splitAt kt zs (by omega) (by omega)).trans h
    by_cases eq : e.2 = (e.2 * D.Q e.1 * e.2)^r
    · rw [← eq] at all
      exact .inl all
    exact .inr ⟨_,all,score_gain D.mono hf hi fg gf eq⟩
  · exact .inl ⟨col,acc,(D.splitAt kt xs (by omega) (by omega)).trans
      (singlePieces _ D.mono _ hf xs ne single)⟩

private noncomputable def rules [Finite B] (kt : k ≤ q) :
    Rules X (C × B) (idealHeight D.mono) where
  rank a := idealScore D.mono a.2
  bound a := score_bound D.mono a.2
  both a b := score_mul D.mono a.2 b.2
  R n u a := D.Holds (D.next^[n] q) u a
  up := by
    intro i j ij u c r
    have low := kt.trans (iter_ge D.next (fun _ => D.next_ge) q i kt)
    have le : D.next^[i] q ≤ D.next^[j] q := by
      obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le ij
      rw [Nat.add_comm,Function.iterate_add_apply]
      exact iter_ge D.next (fun _ => D.next_ge) _ n low
    exact ⟨r.1,r.2.1,(D.lower _ _ low le u).trans r.2.2⟩
  mul := by
    intro i u v a c r s
    rw [Function.iterate_succ_apply']
    exact D.product (kt.trans (iter_ge D.next (fun _ => D.next_ge) q i kt)) r s
  repeatIdem := by
    intro i e ie xs big r
    rw [Function.iterate_succ_apply']
    exact D.homogeneous ie (kt.trans (iter_ge D.next (fun _ => D.next_ge) q i kt)) xs big r

/-- Uniform product coverage. An arbitrary monoid of inputs can be
used, since only the colours and the observations have to be finite. -/
theorem uniformCoverage [Finite B] [Finite C] (kt : k ≤ q) (xs : List X)
    (ne : xs ≠ []) (leaves : ∀ u ∈ xs, D.Covered q u) :
    D.Covered (D.σ^[D.steps * (Nat.log2 (2*D.limit)+1)] q) xs.prod := by
  have input (x) (hx : x ∈ xs) : ∃ c, (D.rules kt).R 0 x c := by
    obtain ⟨g,r,d⟩ := leaves x hx
    exact ⟨(D.γ x,g),rfl,r,d⟩
  obtain ⟨⟨e,g⟩,h⟩ := (D.rules kt).uniform xs ne input
  rw [zero_add] at h
  change D.Holds (D.next^[D.steps] q) xs.prod (e,g) at h
  obtain ⟨eq,r,d⟩ := h
  rw [Nat.mul_comm,Function.iterate_mul]
  exact ⟨g,by rw [← eq]; exact r,d⟩

#print axioms powerTrigger
#print axioms uniformCoverage
end Tower
end Direct.Products
