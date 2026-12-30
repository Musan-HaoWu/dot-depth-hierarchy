import DirectEndpoint
open LanguageBase.Generation.Effective
namespace DirectTests
open Quotients
set_option autoImplicit false
attribute [local instance] asSem

structure Plan (x : Input) where
  R : Presentation x
  B : Direct.Limits
  height : B.h = x.2.1
  b : B.Exact R.M
  C : R.S.Cuts B.h (Fin x.1)
  a : Direct.Limits.Letters R.S B.h

def Small (x : Input) := x.1 = 0 ∨ x.2.1 = 0
abbrev Plans := ∀ x, ¬ Small x → Plan x

open Classical in
noncomputable def table (x : Input) (k : ℕ) : Table :=
  let s := x.2.2.states
  (s.product s).filter (fun t => decide (PairAt x k t))

theorem tableIff (x : Input) (k : ℕ) (t) : t ∈ table x k ↔ PairAt x k t := by
  classical
  unfold table
  rw [List.mem_filter,decide_eq_true_eq]
  refine ⟨And.right,fun q => ⟨?_,q⟩⟩
  obtain ⟨u,v,_,_,rfl⟩ := q
  exact List.mem_product.mpr ⟨x.2.2.eval_mem _,x.2.2.eval_mem _⟩


theorem pairWords (x : Input) (k : ℕ) (s : ℕ × ℕ) :
    PairAt x k s ↔ ∃ u v, agrees x k u v ∧ s = (x.2.2.eval u,x.2.2.eval v) := by
  constructor
  · rintro ⟨u,v,a,b,e⟩
    refine ⟨_,_,?_,e⟩
    rw [agrees_iff]
    unfold β
    rw [repr_eq,repr_eq]
    exact ⟨a,b⟩
  · rintro ⟨u,v,g,e⟩
    obtain ⟨a,b⟩ := (agrees_iff x k u v).mp g
    refine ⟨_,_,a,b,?_⟩
    rw [(tower x k).states _ u (repr_eq _ _),(tower x k).states _ v (repr_eq _ _)]
    exact e

/-- This relation is on natural-number lists. It specifies just one proposed
vector, with no search over precisions and no reference to future grades. -/
def Trial (P : Plans) (x : Input) (l : List ℕ) (r : Report) :=
  r.2 = table x r.1 ∧
  ((Small x ∧ l = [] ∧ r.1 = 1) ∨
    ∃ z : ¬ Small x, Accepted x r.1 (P x z).R (P x z).B (P x z).b l)

theorem trialSound {P : Plans} {x l r} (t : Trial P x l r) : Checked x r := by
  refine ⟨?_,fun s => by rw [t.1]; exact tableIff x _ s⟩
  rcases t.2 with ⟨small,_,k⟩|⟨_,g⟩
  · exact .inl ⟨small,k⟩
  · exact .inr ⟨_,_,_,_,g⟩

theorem trialTotal (P : Plans) (x : Input) : ∃ r l, Trial P x l r := by
  by_cases z : Small x
  · exact ⟨(1,table x 1),[],rfl,.inl ⟨z,rfl,rfl⟩⟩
  let d := P x z
  let A := (d.R.S.levels d.b).assemble
  obtain ⟨p,c⟩ := d.R.S.certificate d.b d.C (d.R.S.alphabet d.b d.a)
  obtain ⟨l,len,m⟩ := A.finiteVector p c
  let k := A.bounds (Direct.readList l) 1
  have h : 1 ≤ x.2.1 := by unfold Small at z; omega
  exact ⟨(k,table x k),l,rfl,.inr ⟨z,h,d.height,len.trans (congrArg Nat.succ d.height),
    (d.R.S.treeCertificate d.b _).mpr m,rfl⟩⟩

def FiniteTest (P : Plans) : Prop :=
  Semi (fun w : (Input × Report) × List ℕ => Trial P w.1.1 w.2 w.1.2)

#print axioms trialSound
#print axioms trialTotal
end DirectTests
