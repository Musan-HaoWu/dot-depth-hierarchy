import DirectCertificate
import DirectZip
namespace Direct
set_option autoImplicit false
open Shape
variable {M : Type}

/-- A nested letter. The coordinates outside the higher grades are filled by
zeros and empty lists when checking a bound. Repeated requests are retained. -/
inductive Letter (M : Type) where
  | mk (s : M) (n : Params) (requests : Nat → List (Rose (List (Letter M))))

abbrev Dia (M : Type) := Diagram (Letter M)
namespace Letter
def image : Letter M → M | .mk s _ _ => s
def params : Letter M → Params | .mk _ n _ => n
def req : Letter M → Nat → List (Dia M) | .mk _ _ t => t

variable [TCS178.Sem M]

/-- The recursion parameter is the maximum nesting depth, not an observation bound. -/
def mul : Nat → Op (Letter M)
  | 0 => fun _ _ _ => False
  | d+1 => fun a b c =>
      a.image * b.image = c.image ∧ a.params = b.params ∧ a.params = c.params ∧
      ∀ i, Zip (Tree (Zip (mul d))) (a.req i) (b.req i) (c.req i)

def cmp (cut : Nat → Nat) : Nat → Letter M → Letter M → Prop
  | 0 => fun _ _ => False
  | d+1 => fun a b => a.image = b.image ∧
     (∀ i, cut (a.params i) = b.params i) ∧
     ∀ i, Copy (Maps (Copy (cmp cut d))) (a.req i) (b.req i)

theorem assoc (d : Nat) : Assoc (mul (M := M) d) := by
  induction d with
  | zero =>
    constructor <;> intro a b c d w h <;> exact False.elim h
  | succ d ih =>
    have step := assocList (assocTree (assocList ih))
    constructor
    · intro a b c u w ab uc
      rw [mul] at ab uc
      obtain ⟨e,f,g,h⟩ := ab
      obtain ⟨l,m,n,p⟩ := uc
      have sub i := step.1 (h i) (p i)
      let v := fun i => Classical.choose (sub i)
      refine ⟨.mk (b.image*c.image) b.params v,?_,?_⟩
      · rw [mul]
        exact ⟨rfl,f.symm.trans (g.trans m),rfl,fun i => (Classical.choose_spec (sub i)).1⟩
      · rw [mul]
        exact ⟨(TCS178.Sem.assoc _ _ _).symm.trans ((congrArg (· * c.image) e).trans l),
          f,g.trans n,fun i => (Classical.choose_spec (sub i)).2⟩
    · intro a b c u w ab uc
      unfold Shape.flip at ab uc ⊢
      rw [mul] at ab uc
      obtain ⟨e,f,g,h⟩ := ab
      obtain ⟨l,m,n,p⟩ := uc
      have sub i := @step.2 (a.req i) (b.req i) (c.req i) (u.req i) (w.req i) (h i) (p i)
      let v := fun i => Classical.choose (sub i)
      refine ⟨.mk (c.image*b.image) c.params v,?_,?_⟩
      · rw [mul]
        exact ⟨rfl,m.trans g.symm,rfl,fun i => (Classical.choose_spec (sub i)).1⟩
      · rw [mul]
        exact ⟨(TCS178.Sem.assoc _ _ _).trans ((congrArg (c.image * ·) e).trans l),
          (m.trans g.symm).trans f,n,fun i => (Classical.choose_spec (sub i)).2⟩

/-- Pull the factors back through every request list and outer slot map. -/
theorem pull (d : Nat) (cut : Nat → Nat) :
    Pull (mul (M := M) d) (cmp cut d) := by
  induction d with
  | zero => exact fun h => False.elim h
  | succ d ih =>
    intro a x y b z t
    rw [mul] at z
    rw [cmp] at t
    obtain ⟨z0,z1,z2,z3⟩ := z
    obtain ⟨a0,a1,a2⟩ := t
    have step i := pullList (pullTree (pullList ih)) (z3 i) (a2 i)
    let u := fun i => Classical.choose (step i)
    let v := fun i => Classical.choose (Classical.choose_spec (step i))
    have spec i := Classical.choose_spec (Classical.choose_spec (step i))
    refine ⟨.mk x.image a.params u,.mk y.image a.params v,?_,?_,?_⟩
    · rw [mul]; exact ⟨z0.trans a0.symm,rfl,rfl,fun i => (spec i).1⟩
    · rw [cmp]
      exact ⟨rfl,fun i => (a1 i).trans (congrFun z2.symm i),fun i => (spec i).2.1⟩
    · rw [cmp]
      exact ⟨rfl,fun i => (a1 i).trans (congrFun (z2.symm.trans z1) i),fun i => (spec i).2.2⟩
end Letter

def prodD [TCS178.Sem M] (h : Nat) : Op (Dia M) := Tree (Zip (Letter.mul h))
def into (h : Nat) (cut : Nat → Nat) : Dia M → Dia M → Prop :=
  Maps (Copy (Letter.cmp cut h))

theorem factor [TCS178.Sem M] (h d : Nat) :
    Pull (prodD (M := M) h) (into h (min · d)) :=
  pullTree (pullList (Letter.pull h _))

structure Bag (M : Type) (h : Nat) where
  mem : Dia M → Prop
namespace Bag
variable {h : Nat}
instance : LE (Bag M h) := ⟨fun f g => ∀ t, f.mem t → g.mem t⟩
instance [TCS178.Sem M] : Mul (Bag M h) :=
  ⟨fun f g => ⟨fun t => ∃ a b, prodD h a b t ∧ f.mem a ∧ g.mem b⟩⟩
theorem ext {f g : Bag M h} (e : ∀ t, f.mem t ↔ g.mem t) : f = g := by
  cases f; cases g; exact congrArg Bag.mk (funext (fun t => propext (e t)))

instance [TCS178.Sem M] : TCS178.OrdSem (Bag M h) where
  assoc f g k := by
    have law : Assoc (prodD (M := M) h) := assocTree (assocList (Letter.assoc h))
    apply ext
    intro t
    constructor
    · rintro ⟨u,c,e,⟨a,b,r,ha,hb⟩,hc⟩
      obtain ⟨v,x,y⟩ := law.1 r e
      exact ⟨a,v,y,ha,b,c,x,hb,hc⟩
    · rintro ⟨a,v,e,ha,b,c,r,hb,hc⟩
      obtain ⟨u,x,y⟩ := @law.2 c b a v t r e
      exact ⟨u,c,y,⟨a,b,x,ha,hb⟩,hc⟩
  refl _ _ e := e
  trans e f t h := f t (e t h)
  anti e f := ext (fun t => ⟨e t,f t⟩)
  mono e f := by
    rintro t ⟨x,y,p,a,b⟩
    exact ⟨x,y,p,e _ a,f _ b⟩

def lift (fits : Dia M → Prop) (d : Nat) (f : Bag M h) : Bag M h :=
  ⟨fun a => fits a ∧ ∃ b, f.mem b ∧ into h (min · d) a b⟩

theorem liftMono (fits : Dia M → Prop) (d : Nat) {a b : Bag M h} (l : a ≤ b) :
    lift fits d a ≤ lift fits d b := by
  rintro t ⟨q,x,r,m⟩
  exact ⟨q,x,l _ r,m⟩

theorem liftMul [TCS178.Sem M] (fits : Dia M → Prop)
    (shape : ∀ x y z, prodD h x y z → fits z → fits x ∧ fits y)
    (d : Nat) (a b : Bag M h) :
    lift fits d (a*b) ≤ lift fits d a * lift fits d b := by
  rintro t ⟨q,z,⟨x,y,p,u,v⟩,m⟩
  obtain ⟨s,r,e,f,g⟩ := factor h d p m
  have hh := shape _ _ _ e q
  exact ⟨s,r,e,⟨hh.1,x,u,f⟩,hh.2,y,v,g⟩
end Bag
#print axioms factor
#print axioms Bag.liftMul
end Direct
