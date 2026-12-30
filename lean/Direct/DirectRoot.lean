import DirectRead
import V6Witness
namespace Direct
open Shape
set_option autoImplicit false
variable {M X : Type} [TCS178.Sem M] [TCS178.Sem X]

structure Order (X M : Type) [TCS178.Sem M] [TCS178.Sem X] where
  img : X → M
  mul : ∀ x y, img (x*y) = img x * img y
  le : Nat → X → X → Prop
  refl : ∀ j x, le j x x
  trans : ∀ j x y z, le j x y → le j y z → le j x z
  compat : ∀ j x y u v, le j x y → le j u v → le j (x*u) (y*v)
  lower : ∀ i j x y, i < j → le j x y → le i y x
  depth : Nat
  insert : ∀ j, j < depth → ∀ v y, le j y v → ∃ n,
    le (j+1) (TCS178.pp v n) (TCS178.pp v n*y*TCS178.pp v n)

namespace Order
variable (O : Order X M)
def Real (x : X) : Concrete M → Prop
  | .node s cs => O.img x = s.image ∧
      ∀ t ∈ cs, ∃ y, O.le t.root.grade x y ∧ Real y t
def Supports (x : X) (t : Concrete M) := ∃ y, O.le t.root.grade x y ∧ O.Real y t

theorem atRoot {x t} : O.Real x t ↔ O.img x = t.root.image ∧
    ∀ u ∈ t.sons, O.Supports x u := by cases t; rw [Real]; exact Iff.rfl

theorem down {x y : X} {t : Concrete M} (e : O.le t.root.grade x y) (s : O.Supports y t) :
    O.Supports x t := by
  obtain ⟨v,yv,r⟩ := s
  exact ⟨v,O.trans _ _ _ _ e yv,r⟩

theorem realMul {x y : X} {s t u : Concrete M} (e : Tree nodeMul s t u)
    (a : O.Real x s) (b : O.Real y t) : O.Real (x*y) u := by
  cases e with
  | node m l =>
    rw [Real] at a b ⊢
    refine ⟨by rw [O.mul,a.1,b.1]; exact m.2.2.2.2,?_⟩
    intro v hv
    obtain ⟨s,hs,t,ht,p⟩ := unzip l.zip _ hv
    obtain ⟨w,xw,r⟩ := a.2 s hs
    obtain ⟨z,yz,f⟩ := b.2 t ht
    have g := sameGrade p
    rw [g.1] at xw
    rw [g.2] at yz
    exact ⟨_,O.compat _ _ _ _ _ xw yz,realMul p r f⟩
termination_by sizeOf u
decreasing_by
  have lt := List.sizeOf_lt_of_mem hv
  simp_wf; subst_vars; try simp only [Rose.node.sizeOf_spec]
  omega

theorem supportedMul {x y : X} {s t u : Concrete M} (e : Tree nodeMul s t u)
    (a : O.Supports x s) (b : O.Supports y t) : O.Supports (x*y) u := by
  obtain ⟨w,xw,r⟩ := a
  obtain ⟨z,yz,f⟩ := b
  have g := sameGrade e
  rw [g.1] at xw
  rw [g.2] at yz
  exact ⟨_,O.compat _ _ _ _ _ xw yz,O.realMul e r f⟩

theorem numbers {x : X} (t : Concrete M) (c : Nat → Nat) :
    O.Real x (trim c t) ↔ O.Real x t := by
  cases t with
  | node a l =>
    rw [trim,Real,Real]
    constructor
    · rintro ⟨im,k⟩
      refine ⟨im,?_⟩
      intro s hs
      obtain ⟨y,p,h⟩ := k (trim c s) (List.mem_map.mpr ⟨s,hs,rfl⟩)
      rw [trim_grade] at p
      exact ⟨y,p,(numbers s c).mp h⟩
    · rintro ⟨im,k⟩
      refine ⟨im,?_⟩
      intro s hs
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hs
      obtain ⟨y,p,h⟩ := k v hv
      rw [trim_grade]
      exact ⟨y,p,(numbers v c).mpr h⟩
termination_by sizeOf t
decreasing_by
  all_goals
    first | have lt := List.sizeOf_lt_of_mem hv | have lt := List.sizeOf_lt_of_mem hs
    simp_wf; subst_vars; try simp only [Rose.node.sizeOf_spec]
    omega

theorem outer {x : X} (t : Concrete M) (c : Nat → Nat) (h : O.Supports x (trim c t)) :
    O.Supports x t := by
  obtain ⟨y,e,r⟩ := h
  rw [trim_grade] at e
  exact ⟨y,e,(O.numbers t c).mp r⟩

def Readable {h : Nat} (f : Bag M h) (t : Concrete M) := ∃ d, f.mem d ∧ Read t d
def Possible {h : Nat} (s : M) (f : Nat → Bag M h) (keep : Concrete M → Prop) (x : X) :=
  O.img x = s ∧ ∀ t, keep t → Readable (f t.root.grade) t → O.Supports x t

/-- Each listed variant splits into two variants of its own shape. -/
theorem closed {h : Nat} {s : M} {f : Nat → Bag M h} {keep : Concrete M → Prop}
    (ss : s*s = s) (ff : ∀ i, f i * f i = f i)
    (shape : ∀ a b t, Tree nodeMul a b t → keep t → keep a ∧ keep b)
    (x y : X) (p : O.Possible s f keep x) (q : O.Possible s f keep y) :
    O.Possible s f keep (x*y) := by
  refine ⟨by rw [O.mul,p.1,q.1,ss],?_⟩
  rintro t ht ⟨d,m,rd⟩
  rw [← ff t.root.grade] at m
  obtain ⟨a,b,z,l,r⟩ := m
  obtain ⟨u,v,w,su,sv⟩ := rd.product z
  obtain ⟨hu,hv⟩ := shape u v t w ht
  obtain ⟨gu,gv⟩ := sameGrade w
  exact O.supportedMul w (p.2 u hu ⟨a,by rw [gu]; exact l,su⟩)
    (q.2 v hv ⟨b,by rw [gv]; exact r,sv⟩)

/-- Insertion with a guard. A single positive power of v works in every
left and right context from the subsemigroup P. -/
theorem guardInsertion (P : X → Prop) (closed : ∀ a b, P a → P b → P (a*b))
    {j : Nat} (room : j < O.depth) {t l m r u : Concrete M}
    (grade : t.root.grade = j+1) (g : Tree nodeMul l m u) (k : Tree nodeMul u r t)
    (outer : ∀ x, P x → O.Supports x l ∧ O.Supports x r)
    {y v : X} (real : O.Real y m) (hv : P v) (guard : O.le j y v) :
    ∃ n, P (TCS178.pp v n) ∧
      ∀ a c, P a → P c → O.Supports (a * TCS178.pp v n * c) t := by
  obtain ⟨n,ins⟩ := O.insert j room v y guard
  have inside (q : Nat) : P (TCS178.pp v q) := by
    induction q with
    | zero => exact hv
    | succ _ ih => exact closed _ _ ih hv
  let e := TCS178.pp v n
  refine ⟨n,inside n,?_⟩
  intro a c pa pc
  have left := (outer (a*e) (closed _ _ pa (inside n))).1
  have right := (outer (e*c) (closed _ _ (inside n) pc)).2
  have w := O.supportedMul k (O.supportedMul g left ⟨y,O.refl _ _,real⟩) right
  have le := O.compat _ _ _ _ _ (O.compat _ _ _ _ _ (O.refl _ a) ins) (O.refl _ c)
  apply O.down (y := a * (e * y * e) * c) (by rw [grade]; exact le)
  simpa only [TCS178.Sem.assoc] using w

theorem assemble (P : X → Prop) (hp : ∃ b, P b)
    (closed : ∀ a b, P a → P b → P (a*b))
    (jobs : List (Concrete M)) (j : Nat) (room : j < O.depth)
    (middle : ∀ t ∈ jobs, t.root.grade = j+1 ∧
      ∃ l m r u : Concrete M, Tree nodeMul l m u ∧ Tree nodeMul u r t ∧
      (∀ x, P x → O.Supports x l ∧ O.Supports x r) ∧
      ∃ y v, O.Real y m ∧ P v ∧ O.le j y v) :
    ∃ x, P x ∧ ∀ t ∈ jobs, O.Supports x t := by
  apply commonWitnessIn P hp closed jobs (fun t x => O.Supports x t)
  intro t m
  obtain ⟨grade,l,b,r,u,g,k,outer,y,v,real,hv,e⟩ := middle t m
  obtain ⟨n,inside,ok⟩ := O.guardInsertion P closed room grade g k outer real hv e
  exact ⟨TCS178.pp v n,inside,ok⟩
end Order
#print axioms Order.guardInsertion
#print axioms Order.assemble
end Direct
