import DirectSelection

/-! Sections 8.3–8.5. Points are represented by words. Projection to precision d
is the same representative interpreted at d. It need not realize the earlier point. -/
namespace Direct
set_option autoImplicit false
variable {X L : Type}

structure Demand (X : Type) where
  k : Nat
  d : Nat
  x : X
  pos : 1 ≤ k
  kd : k ≤ d

structure View (X L : Type) where
  le : Nat → X → X → Prop
  sup : Nat → X → L → Prop
  refl : ∀ k x, le k x x
  trans : ∀ k a b c, le k a b → le k b c → le k a c
  lower : ∀ k m x y, 1 ≤ k → k ≤ m → le m x y → le k x y

namespace View
variable (V : View X L)
def Eqv (k : Nat) (x y : X) := V.le k x y ∧ V.le k y x

/-- A single class for each node, a separate representative for each slot. -/
def Real (k : Nat) (x : X) : Rose (List L) → Prop
  | .node a ts => ∃ y, V.le k x y ∧
     (∀ l ∈ a, ∃ z, V.Eqv k y z ∧ V.sup k z l) ∧ ∀ t ∈ ts, Real k y t

structure Letter (V : View X L) extends Demand X where
  l : L
  offered : V.sup k x l

def matchL (a b : V.Letter) := b.k ≤ a.d ∨ V.sup a.d b.x a.l

abbrev Annot (V : View X L) := Rose (List V.Letter)
def erase : V.Annot → Rose (List L)
  | .node a ts => .node (a.map Letter.l) (ts.map erase)

def Valid (k d : Nat) (x : X) : V.Annot → Prop
  | .node a ts => ∃ y, V.le k x y ∧
     (∀ l ∈ a, l.k = k ∧ l.d = d ∧ V.Eqv k y l.x) ∧ ∀ t ∈ ts, Valid k d y t

theorem decorate {A B : Type} (f : B → A) (P : B → Prop) (l : List A)
    (h : ∀ a ∈ l, ∃ b, f b = a ∧ P b) :
    ∃ l' : List B, l'.map f = l ∧ ∀ b ∈ l', P b := by
  induction l with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons x xs ih =>
    obtain ⟨y,e,p⟩ := h x List.mem_cons_self
    obtain ⟨ys,ey,py⟩ := ih (fun _ z => h _ (List.mem_cons_of_mem _ z))
    exact ⟨y::ys,by simp [e,ey],by simp [p]; exact py⟩

theorem mark (k d : Nat) (pos : 1 ≤ k) (kd : k ≤ d) (x : X) (t : Rose (List L))
    (h : V.Real k x t) : ∃ u, V.erase u = t ∧ V.Valid k d x u := by
  cases t with
  | node a ts =>
    rw [Real] at h
    obtain ⟨y,xy,l,s⟩ := h
    obtain ⟨b,eb,bv⟩ := decorate (Letter.l (V := V))
      (fun r => r.k = k ∧ r.d = d ∧ V.Eqv k y r.x) a (by
        intro e he
        obtain ⟨z,yz,hz⟩ := l e he
        exact ⟨⟨⟨k,d,z,pos,kd⟩,e,hz⟩,rfl,rfl,rfl,yz⟩)
    obtain ⟨us,eu,uv⟩ := decorate V.erase (V.Valid k d y) ts
      (fun u hu => mark k d pos kd y u (s u hu))
    refine ⟨.node b us,?_,?_⟩
    · rw [erase,eb,eu]
    · rw [Valid]; exact ⟨y,xy,bv,uv⟩
termination_by sizeOf t
decreasing_by
  have w := List.sizeOf_lt_of_mem hu
  simp_wf
  subst_vars; simp only [Rose.node.sizeOf_spec]
  omega

theorem reanchor {k x y t} (xy : V.le k x y) (e : V.Real k y t) : V.Real k x t := by
  cases t with
  | node a b =>
    rw [Real] at *
    obtain ⟨u,yu,rest⟩ := e
    exact ⟨u,V.trans _ _ _ _ xy yu,rest⟩

/-- The root can dive. Earlier slots and child subtrees can independently
reuse a later slot or child subtree, since realization requires no separation. -/
theorem pull {k d k' d' : Nat} {x x' : X} (p : 1 ≤ d) (lt : d < k')
    {t u : V.Annot} (e : Rose.Emb (FamilyMatch V.matchL) t u)
    (ht : V.Valid k d x t) (hu : V.Valid k' d' x' u) :
    V.Real d x' (V.erase t) := by
  rcases Rose.emb_iff.mp e with ⟨v,mem,emb⟩|⟨ls,fs⟩
  · cases u with | node a us =>
    change v ∈ us at mem
    rw [Valid] at hu
    obtain ⟨y,xy,_,cs⟩ := hu
    exact V.reanchor (V.lower _ _ _ _ p (by omega) xy)
      (pull p lt emb ht (cs v mem))
  · cases t with | node a ts =>
    cases u with | node b us =>
    change FamilyMatch V.matchL a b at ls
    change FamilyMatch (Rose.Emb (FamilyMatch V.matchL)) ts us at fs
    rw [Valid] at ht hu
    obtain ⟨y,_,sl,st⟩ := ht
    obtain ⟨z,xz,sr,su⟩ := hu
    rw [erase, Real]
    refine ⟨z,V.lower _ _ _ _ p (by omega) xz,?_,?_⟩
    · intro l hl
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hl
      obtain ⟨v,hv,m⟩ := ls r hr
      obtain ⟨_,rd,_⟩ := sl r hr
      obtain ⟨vk,_,zv,vz⟩ := sr v hv
      refine ⟨v.x,⟨V.lower _ _ _ _ p (by omega) zv,V.lower _ _ _ _ p (by omega) vz⟩,?_⟩
      unfold matchL at m
      rw [rd,vk] at m
      exact m.resolve_left (Nat.not_le.mpr lt)
    · intro t ht
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
      obtain ⟨v,hv,m⟩ := fs u hu
      exact pull p lt m (st u hu) (su v hv)
termination_by sizeOf u
decreasing_by
  all_goals
    first | have w := List.sizeOf_lt_of_mem mem | have w := List.sizeOf_lt_of_mem hv
    simp_wf
    subst_vars; simp only [Rose.node.sizeOf_spec]
    omega

def matchD (tree : Nat → X → Rose (List L)) (a b : Demand X) :=
  b.k ≤ a.d ∨ V.Real a.d b.x (tree a.k a.x)

theorem demandAF (tree : Nat → X → Rose (List L))
    (truth : ∀ k, 1 ≤ k → ∀ x, V.Real k x (tree k x))
    (a : AF V.matchL) : AF (V.matchD tree) := by
  intro x
  have f (i) := V.mark _ _ (x i).pos (x i).kd _ _ (truth _ (x i).pos (x i).x)
  let t := fun i => Classical.choose (f i)
  have h (i) : V.erase (t i) = tree (x i).k (x i).x ∧
      V.Valid (x i).k (x i).d (x i).x (t i) := Classical.choose_spec (f i)
  obtain ⟨i,j,ij,r⟩ := Rose.kruskal (families a) t
  refine ⟨i,j,ij,?_⟩
  by_cases gap : (x i).d < (x j).k
  · right
    rw [← (h i).1]
    exact V.pull (Nat.le_trans (x i).pos (x i).kd) gap r (h i).2 (h j).2
  · exact Or.inl (Nat.le_of_not_lt gap)
end View
end Direct
