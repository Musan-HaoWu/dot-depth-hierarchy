import DirectCut
import V6Splitting
namespace Direct
set_option autoImplicit false
open Shape
variable {X L : Type} [TCS178.Sem X]

/-- Work with word representatives. At a slot, the cut gives a word pair
whose product has the required quotient image. rho is one above the split
output q, and is the precision used to detect strict increases. -/
structure Visits (V : View X L) (z : Op L) (P : L → Prop) where
  q : Nat
  pos : 1 ≤ q
  rank : X → Nat
  bound : Nat
  max : ∀ x, rank x ≤ bound
  positive : ∀ x, 0 < rank x
  back : ∀ x y, V.le (q+1) x y → rank y ≤ rank x → V.le (q+1) y x
  cut : ∀ d x y w, 1 < d → V.le d (x*y) w →
    ∃ u v, u*v = w ∧ V.le (d-1) x u ∧ V.le (d-1) y v
  down : ∀ d m w l, q+1 ≤ d → d ≤ m → V.sup m w l → V.sup d w l
  split : ∀ u v l, P l → V.sup (q+1) (u*v) l →
    ∃ a b, z a b l ∧ V.sup q u a ∧ V.sup q v b

namespace Visits
variable {V : View X L} {z : Op L} {P : L → Prop}
variable (C : Visits V z P)
/-- Keep the supplied point of every occurrence, even for equal letters. -/
def pairs (x y : X) (ls : List V.Letter) :=
  ∀ l ∈ ls, ∃ u v, u*v = l.x ∧ V.Eqv (C.q+1) x u ∧ V.Eqv (C.q+1) y v

/-- The same pair anchors all children at a node. At this stage no
letter has been split. Word equality implies equality after projection. -/
def Compatible (x y : X) : V.Annot → Prop
  | .node a ts => ∃ u v, V.le (C.q+1) x u ∧ V.le (C.q+1) y v ∧
    C.pairs u v a ∧ ∀ t ∈ ts, Compatible u v t

/-- Use the same word at each precision. The comparison depends on
precision, but the maps and the multiplication of representatives do not. -/
def system : SplitSystem (fun _ => X) where
  le {p} := V.le p
  refl := V.refl _
  trans := V.trans _ _ _ _
  mul := (· * ·)
  proj _ := id
  same _ _ := rfl
  comp _ _ _ _ := rfl
  mono h e := V.lower _ _ _ _ h e
  prod _ _ _ _ := rfl
  cut {p} := C.cut p

/-- A positive rank bounded by b permits at most b classes in a chain,
even on the infinite carrier of word representatives. -/
theorem height : C.system.Height (C.q+1) C.bound := by
  intro x n steps
  have rank : n < C.rank x := by
    induction n generalizing x with
    | zero => exact C.positive _
    | succ n ih =>
      rw [SplitSystem.Steps] at steps
      obtain ⟨y,s,yx,xy⟩ := steps
      have := ih y s
      have inc : C.rank y < C.rank x :=
        Nat.lt_of_not_ge (fun e => xy (C.back _ _ yx e))
      omega
  exact Nat.lt_of_lt_of_le rank (C.max _)

def threshold := C.q+1 + 2*C.bound - 1

/-- For an empty list retain the incoming anchor. Otherwise take a
representative of the common class of the slots. -/
private def anchor (x : X) (ls : List V.Letter) : X :=
  (ls.map (fun l => l.x)).headD x

/-- Add one auxiliary slot at each node, so that even a diagram with
empty lists is eligible for the uniform splitting theorem. -/
private def points (x : X) : V.Annot → Rose (List X)
  | .node ls cs => .node (anchor x ls :: ls.map (fun l => l.x))
      (cs.map (points (anchor x ls)))

private theorem above (m : Nat) (x : X) (t : V.Annot) (h : V.Valid m m x t) :
    C.system.Above (p := m) x (points x t) := by
  cases t with
  | node ls cs =>
    rw [View.Valid] at h
    obtain ⟨y,xy,atNode,kids⟩ := h
    have root : V.le m x (anchor x ls) ∧ V.le m (anchor x ls) y ∧
        ∀ l ∈ ls, V.Eqv m (anchor x ls) l.x := by
      cases ls with
      | nil => exact ⟨V.refl _ _,xy,by simp⟩
      | cons a ls =>
        have e := (atNode a List.mem_cons_self).2.2
        refine ⟨V.trans _ _ _ _ xy e.1,e.2,?_⟩
        intro l mem
        have f := (atNode l mem).2.2
        exact ⟨V.trans _ _ _ _ e.2 f.1,V.trans _ _ _ _ f.2 e.1⟩
    rw [points,SplitSystem.Above]
    refine ⟨List.cons_ne_nil _ _,anchor x ls,root.1,?_,?_⟩
    · intro w mw
      rcases List.mem_cons.mp mw with rfl|e
      · exact ⟨V.refl _ _,V.refl _ _⟩
      obtain ⟨l,m,rfl⟩ := List.mem_map.mp e
      exact root.2.2 l m
    intro w mw
    obtain ⟨u,mu,rfl⟩ := List.mem_map.mp mw
    -- Re-anchor the child's validity before forming its auxiliary slots.
    have hv : V.Valid m m (anchor x ls) u := by
      have base := kids u mu
      cases u
      rw [View.Valid] at base ⊢
      obtain ⟨z,yz,rest⟩ := base
      exact ⟨z,V.trans _ _ _ _ root.2.1 yz,rest⟩
    exact above m _ u hv
termination_by sizeOf t
decreasing_by
  have lt := List.sizeOf_lt_of_mem mu
  simp_wf; subst_vars; try simp only [Rose.node.sizeOf_spec]
  omega

private theorem project_eq (m ρ : Nat) (t : Rose (List X)) :
    C.system.project (m := m) ρ t = t := by
  cases t with
  | node ls cs =>
    rw [SplitSystem.project]
    change Rose.node (ls.map id) _ = _
    rw [List.map_id]
    congr 1
    exact List.map_congr_left (g := id) (fun u mu => project_eq m ρ u) |>.trans (List.map_id _)
termination_by sizeOf t
decreasing_by
  have lt := List.sizeOf_lt_of_mem mu
  simp_wf; subst_vars; try simp only [Rose.node.sizeOf_spec]
  omega

/-- Discard the auxiliary slots. Every original slot and every child
has a pair of aligned witnesses in the two output labelings. -/
private theorem unpack (w x y : X) (t : V.Annot) (l r : Rose (List X))
    (p : C.system.Product (C.q+1) l r (points w t))
    (a : C.system.Above (p := C.q+1) x l) (b : C.system.Above (p := C.q+1) y r) :
    C.Compatible x y t := by
  cases t with
  | node ls cs =>
    rw [points] at p
    cases p with
    | node z g =>
      rw [SplitSystem.Above] at a b
      obtain ⟨_,u,xu,hu,cu⟩ := a
      obtain ⟨_,v,yv,hv,cv⟩ := b
      rw [Compatible]
      refine ⟨u,v,xu,yv,?_,?_⟩
      · intro l ml
        obtain ⟨i,mi,j,mj,e⟩ := unzip z l.x
          (List.mem_cons_of_mem _ (List.mem_map_of_mem ml))
        exact ⟨i,j,e,hu i mi,hv j mj⟩
      intro t mt
      obtain ⟨i,mi,j,mj,e⟩ := unzip g.zip (points (anchor w ls) t)
        (List.mem_map_of_mem mt)
      exact unpack (anchor w ls) u v t i j e (cu i mi) (cv j mj)
termination_by sizeOf t
decreasing_by
  have lt := List.sizeOf_lt_of_mem mt
  simp_wf; subst_vars; try simp only [Rose.node.sizeOf_spec]
  omega

theorem tree {m H : Nat} (ht : C.system.Height (C.q+1) H)
    (enough : C.q+1 + 2*H - 1 ≤ m) (x y : X) (t : V.Annot)
    (given : V.Valid m m (x*y) t) : C.Compatible x y t := by
  obtain ⟨l,r,p,a,b⟩ := C.system.uniform (by omega) ht enough x y _
    (C.above m _ t given)
  rw [C.project_eq] at p
  exact C.unpack _ x y t l r p a b

theorem splitLetters (m : Nat) (hm : C.q+1 ≤ m) (x y w : X) (t : V.Annot)
    (good : (V.erase t).All (Every P)) (given : V.Valid m m w t)
    (cuts : C.Compatible x y t) :
    ∃ a b, Tree (Zip z) a b (V.erase t) ∧ V.Real C.q x a ∧ V.Real C.q y b := by
  cases t with
  | node a ts =>
    rw [View.Valid] at given
    obtain ⟨w',_,atNode,sub⟩ := given
    rw [Compatible] at cuts
    obtain ⟨u,v,xu,yv,ps,cs⟩ := cuts
    rw [View.erase,Rose.All] at good
    have root (l) (hl : l ∈ a.map View.Letter.l) :
        ∃ r s, z r s l ∧
          (∃ i, V.Eqv C.q u i ∧ V.sup C.q i r) ∧
          (∃ j, V.Eqv C.q v j ∧ V.sup C.q j s) := by
      have ok := good.1 _ hl
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hl
      obtain ⟨i,j,e,ui,vj⟩ := ps b hb
      have h := b.offered
      rw [(atNode b hb).1] at h
      have keep := C.down _ _ _ _ (Nat.le_refl _) hm h
      rw [← e] at keep
      obtain ⟨r,s,mul,left,right⟩ := C.split i j b.l ok keep
      exact ⟨r,s,mul,⟨i,⟨V.lower _ _ _ _ C.pos (by omega) ui.1,
        V.lower _ _ _ _ C.pos (by omega) ui.2⟩,left⟩,j,⟨V.lower _ _ _ _ C.pos (by omega) vj.1,
        V.lower _ _ _ _ C.pos (by omega) vj.2⟩,right⟩
    obtain ⟨l,r,lz,la,lb⟩ := collect _ _ _ root
    have children (s) (hs : s ∈ ts.map V.erase) :
        ∃ a b, Tree (Zip z) a b s ∧ V.Real C.q u a ∧ V.Real C.q v b := by
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hs
      exact splitLetters m hm u v w' t (good.2 _ (List.mem_map.mpr ⟨t,ht,rfl⟩))
        (sub t ht) (cs t ht)
    obtain ⟨as',bs,k,ra,rb⟩ := collect _ _ _ children
    rw [View.erase]
    refine ⟨_,_,.node lz (toGrove k),?_,?_⟩
    · rw [View.Real]; exact ⟨u,V.lower _ _ _ _ C.pos (by omega) xu,la,ra⟩
    · rw [View.Real]; exact ⟨v,V.lower _ _ _ _ C.pos (by omega) yv,lb,rb⟩
termination_by sizeOf t
decreasing_by
  have lt := List.sizeOf_lt_of_mem ht
  simp_wf; subst_vars; try simp only [Rose.node.sizeOf_spec]
  omega

/-- The height form of binary splitting. -/
theorem binaryHeight {H : Nat} (ht : C.system.Height (C.q+1) H)
    (m : Nat) (x y : X) (t : Diagram L) (enough : C.q+1 + 2*H - 1 ≤ m)
    (good : t.All (Every P)) (e : V.Real m (x*y) t) :
    ∃ a b, Tree (Zip z) a b t ∧ V.Real C.q x a ∧ V.Real C.q y b := by
  have := ht x 0 True.intro
  obtain ⟨u,rfl,h⟩ := V.mark m m (by omega) (Nat.le_refl _) _ t e
  exact C.splitLetters m (by omega) x y _ u good h (C.tree ht enough x y u h)

/-- The machine can use the number of quotient points as a height bound. -/
theorem binary (m : Nat) (x y : X) (t : Diagram L) (enough : C.threshold ≤ m)
    (good : t.All (Every P)) (e : V.Real m (x*y) t) :
    ∃ a b, Tree (Zip z) a b t ∧ V.Real C.q x a ∧ V.Real C.q y b :=
  C.binaryHeight C.height m x y t enough good e
#print axioms binaryHeight
#print axioms binary
end Visits
end Direct
