import DirectInsert

/-! # The rules for a row of branches

The languages of branches are arbitrary predicates. An insertion may
call any row in the table for the joined tree. All other premises have
ordinary finite derivations. The annotation update uses literal
containment because a branch already admits larger annotations. -/
namespace Direct.Rows
open Shape Tower Cost Direct.Insert
set_option autoImplicit false
variable {M Y : Type}
abbrev Lang (M : Type) := Concrete M → Prop

structure Table (M : Type) where
  h : Nat
  N : Params
  live : M → Prop
  base : M → M → Prop
  row : Params → M → Lang M → Prop

namespace Table
variable (T : Table M)

def Permit (A : Lang M) (t : Concrete M) :=
  t.root.grade ∈ low T.h ∧ Sized T.h T.N t ∧ A t

def Accept (A : Lang M) (cs : List (Concrete M)) := ∀ t ∈ cs, T.Permit A t

/-- Only one guard at a time. The chosen supporting row can depend
on the entire old list as well as on the middle factor. -/
def Join (n : Params) (s : M) (A Z : Lang M) (j : Nat) :=
  ∀ t : Concrete M, t.root.grade = j → Sized T.h T.N t → Z t →
    ∀ zs, T.Accept A zs →
      ∃ m B, T.row m t.root.image B ∧ (∀ i ∈ low T.h, m i ≤ T.N i) ∧
        (∀ i, restrictN T.h j m i ≤ t.root.n i) ∧ (∀ u ∈ t.sons, j ≤ u.root.grade) ∧
        (j = 1 → T.base t.root.image s) ∧
        T.Accept B (attach j t (shield T.h j s n zs) zs)

variable [TCS178.Sem M]

def Factor (A B C : Lang M) :=
  ∀ t, C t → ∃ l r, Tree nodeMul l r t ∧ A l ∧ B r

def Sandwich (A Z C : Lang M) (j : Nat) :=
  ∀ t : Concrete M, t.root.grade = j → C t → ∃ l m r u, Tree nodeMul l m u ∧ Tree nodeMul u r t ∧
    A l ∧ A r ∧ Z m

inductive Issued : Params → M → Lang M → Prop
  | constant {n s A} : T.live s → (∀ t : Concrete M, A t → t.All (fun v => v.image = s)) → Issued n s A
  | product {n s u A B C} : Issued n s A → Issued n u B → Factor A B C → Issued n (s*u) C
  | raise {n s A B j} : Issued n s A → (∀ t, B t → A t) → Issued (TCS178.inc n j) s B
  | insert {n s A Z C j} : Issued n s A → s*s = s → Factor A A A →
      (∀ t : Concrete M, t.root.grade ≠ j → C t → A t) → Sandwich A Z C j →
      T.Join n s A Z j → Issued (TCS178.inc n j) s C

def Certified := ∀ n s A, T.row n s A → Within T.h T.N n ∧ T.Issued n s A

structure Target [TCS178.Sem Y] (O : Order Y M) : Prop where
  depth : T.h ≤ O.depth
  limit : ∀ i ∈ low T.h, T.N i ≤ T.N 1
  points : ∃ pool : List Y, ∀ y, y ∈ pool
  images : ∀ s, T.live s → ∃ y, O.img y = s
  zero : ∀ u v, T.base (O.img u) (O.img v) → O.le 0 u v

def CostOf (n : Params) (cs : List (Concrete M)) :=
  total T.h (T.N 1) n cs 1

variable [TCS178.Sem Y] (O : Order Y M)

def Solve (w : Nat) :=
  ∀ n s A, T.row n s A → ∀ cs, T.Accept A cs → T.CostOf n cs < w → O.Done s cs

def Current (w : Nat) (n : Params) (s : M) (A : Lang M) :=
  Within T.h T.N n → ∀ cs, T.Accept A cs → T.CostOf n cs ≤ w → O.Done s cs

def Possible (s : M) (A : Lang M) (d : Params) (y : Y) :=
  O.img y = s ∧ ∀ t, Eligible T.h T.N d t → A t → O.Supports y t

theorem closed {s : M} {A : Lang M} {d : Params} (ss : s*s = s) (ff : Factor A A A)
    (x y : Y) (p : T.Possible O s A d x) (q : T.Possible O s A d y) :
    T.Possible O s A d (x*y) := by
  refine ⟨by rw [O.mul,p.1,q.1,ss],?_⟩
  intro t ht r
  obtain ⟨u,v,e,a,b⟩ := ff t r
  obtain ⟨hu,hv⟩ := Eligible.factors e ht
  exact O.supportedMul e (p.2 _ hu a) (q.2 _ hv b)

end Table
end Direct.Rows
