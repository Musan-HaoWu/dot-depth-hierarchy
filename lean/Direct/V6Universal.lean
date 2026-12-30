import V6Template
import DirectUnfold

/- Section 3. All grades are independent. Same-grade children are
   indexed by representatives, with one child per strictly higher class. -/
namespace Direct.Graded
open Classical
set_option autoImplicit false
variable {M X Y : Type}
namespace Frame
variable (F : Frame X M)

def layer (i : Nat) : View X Unit where
  le _ := F.le i
  refl _ := F.refl i
  trans _ := F.trans i
  lower _ _ _ _ _ _ r := r
  sup _ _ _ := True

noncomputable def peers (i : Nat) (x : X) :=
  F.points.filter (fun y => decide ((F.layer i).Eqv 0 x y))

noncomputable def succs (i : Nat) (x : X) :=
  ((F.layer i).spine 0 F.points).filter (fun y => decide ((F.layer i).Prec 0 x y))

theorem peer {i x y} : y ∈ F.peers i x ↔ F.le i x y ∧ F.le i y x := by
  simp [peers,F.complete]; rfl

theorem next {i x y} (m : y ∈ F.succs i x) : F.le i x y ∧ ¬ F.le i y x :=
  show (F.layer i).Prec 0 x y from of_decide_eq_true (List.mem_filter.mp m).2

theorem reach {i x y} (xy : F.le i x y) (ny : ¬ F.le i y x) :
    ∃ z ∈ F.succs i x, F.le i z y ∧ F.le i y z := by
  obtain ⟨z,m,zy,yz⟩ :=
    (Classical.choose_spec ((F.layer i).classOrder 0 F.points)).2.1 y (F.complete y)
  exact ⟨z,List.mem_filter.mpr ⟨m,decide_eq_true
    ⟨F.trans _ _ _ _ xy yz,fun zx => ny (F.trans _ _ _ _ yz zx)⟩⟩,zy,yz⟩

private theorem filter_drop (p q : X → Bool) (l : List X)
    (pq : ∀ a, p a = true → q a = true)
    (hit : ∃ a ∈ l, q a = true ∧ p a = false) :
    (l.filter p).length < (l.filter q).length := by
  have weak (xs : List X) : (xs.filter p).length ≤ (xs.filter q).length := by
    induction xs with
    | nil => exact Nat.le_refl _
    | cons a xs ih =>
      by_cases e : p a = true
      · simp [e,pq a e,ih]
      · cases h : q a <;> simp [e,h] <;> omega
  induction l with
  | nil => simp at hit
  | cons b l ih =>
    obtain ⟨a,m,e,u⟩ := hit
    rcases List.mem_cons.mp m with rfl|m
    · simpa [e,u] using Nat.lt_succ_of_le (weak l)
    · have h := ih ⟨a,m,e,u⟩
      by_cases t : p b = true
      · simp [t,pq b t,h]
      · cases f : q b <;> simp [t,f] <;> omega

theorem drop {i x y} (m : y ∈ F.succs i x) :
    (F.succs i y).length < (F.succs i x).length := by
  apply filter_drop
  · intro a ha
    exact decide_eq_true ((F.layer i).precTrans 0 _ _ _ (F.next m) (of_decide_eq_true ha))
  · exact ⟨y,(List.mem_filter.mp m).1,(List.mem_filter.mp m).2,
      decide_eq_false (fun h => h.2 (F.refl i _))⟩

noncomputable def univ (h i : Nat) (x : X) : Template M :=
  .node i ((F.peers i x).map fun y => (F.img y,
    (above h i).attach.map fun j => univ h j.val y))
    ((F.succs i x).attach.map fun y => univ h i y.val)
termination_by (h-i, (F.succs i x).length)
decreasing_by
  · have := mem_above.mp j.property
    apply Prod.Lex.left; omega
  · exact Prod.Lex.right _ (F.drop y.property)

theorem grade (h i : Nat) (x : X) : (F.univ h i x).grade = i := by
  rw [univ]; rfl


def memberSlot (F : Frame X M) (h i : Nat) (x : X) (s : M × List (Template M)) : Prop :=
  ∃ y ∈ F.peers i x, s = (F.img y, (above h i).attach.map fun j => F.univ h j.val y)

theorem slots (h i : Nat) (x : X) (s : M × List (Template M)) :
    s ∈ (F.univ h i x).slots ↔ F.memberSlot h i x s := by
  rw [univ]
  simp only [Template.slots,List.mem_map,memberSlot,eq_comm]

theorem kids (h i : Nat) (x : X) (q : Template M) :
    q ∈ (F.univ h i x).kids ↔ ∃ z ∈ F.succs i x, q = F.univ h i z := by
  rw [univ]
  simp [Template.kids,eq_comm]

theorem valid (h i : Nat) (x : X) (hi : i ∈ low h) :
    (F.univ h i x).WF h ∧ F.Models x (F.univ h i x) := by
  constructor
  · rw [Template.WF,F.grade]
    refine ⟨(low_mem.mp hi).1,(low_mem.mp hi).2,?_,?_,?_⟩
    · have a := (F.slots h i x _).mpr ⟨x,F.peer.mpr ⟨F.refl _ _,F.refl _ _⟩,rfl⟩
      intro e
      rw [e] at a
      contradiction
    · intro s m q b
      obtain ⟨y,_,rfl⟩ := (F.slots _ _ _ _).mp m
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp b
      have bj := mem_above.mp j.property
      rw [F.grade]
      exact ⟨bj.1,(valid h j.val y (low_mem.mpr ⟨by omega,bj.2⟩)).1⟩
    · intro q m
      obtain ⟨z,mz,rfl⟩ := (F.kids _ _ _ _).mp m
      exact ⟨F.grade _ _ _,(valid h i z hi).1⟩
  · rw [Models,F.grade]
    refine ⟨x,F.refl _ _,?_,?_⟩
    · intro s m
      obtain ⟨y,r,rfl⟩ := (F.slots _ _ _ _).mp m
      refine ⟨y,(F.peer.mp r).1,(F.peer.mp r).2,rfl,?_⟩
      intro q b
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp b
      have bj := mem_above.mp j.property
      exact (valid h j.val y (low_mem.mpr ⟨by omega,bj.2⟩)).2
    · intro q m
      obtain ⟨z,mz,rfl⟩ := (F.kids _ _ _ _).mp m
      exact (valid h i z hi).2.down (by rw [F.grade]; exact (F.next mz).1)
termination_by (h-i, (F.succs i x).length)
decreasing_by
  all_goals first | exact Prod.Lex.right _ (F.drop mz) | apply Prod.Lex.left; omega


/-- Each tree edge at the outer grade stays at this class or moves
    to one chosen larger class. Changes of grade start at the slot itself. -/
theorem compress {h i : Nat} {x : X} {t : Concrete M}
    (g : Good h i t) (a : F.Supports x t) : (F.univ h i x).Reads t := by
  cases t with
  | node v cs =>
    obtain ⟨y,xy,ry⟩ := a
    rw [Good] at g
    rw [Real] at ry
    change F.le v.grade x y at xy
    rw [g.1] at xy
    have find : ∃ z, (F.univ h i z).Below (F.univ h i x) ∧ y ∈ F.peers i z := by
      by_cases e : F.le i y x
      · exact ⟨x,.self,F.peer.mpr ⟨xy,e⟩⟩
      obtain ⟨z,m,zy,yz⟩ := F.reach xy e
      exact ⟨z,.dive ((F.kids _ _ _ _).mpr ⟨z,m,rfl⟩) .self,F.peer.mpr ⟨zy,yz⟩⟩
    obtain ⟨z,m,r⟩ := find
    rw [Template.Reads,F.grade]
    refine ⟨g.1,_,m,_,(F.slots h i z _).mpr ⟨y,r,rfl⟩,ry.1.symm,?_⟩
    intro u b
    obtain ⟨lo,p⟩ := g.2.2.2 u b
    have su : F.Supports y u := ry.2 u b
    by_cases e : u.root.grade = i
    · rw [e] at p
      exact .inl (compress p (F.down (by rw [e]; exact (F.peer.mp r).1) su))
    have top : u.root.grade ≤ h := by
      cases u
      rw [Good] at p
      exact p.2.2.1
    have j : u.root.grade ∈ above h i := mem_above.mpr ⟨by omega,top⟩
    exact .inr ⟨_,List.mem_map.mpr ⟨⟨_,j⟩,List.mem_attach _ _,rfl⟩,compress p su⟩
termination_by sizeOf t
decreasing_by all_goals
  have lt := List.sizeOf_lt_of_mem b
  simp_wf; subst_vars; try simp only [Rose.node.sizeOf_spec]
  omega

theorem read_univ {h i : Nat} (hi : i ∈ low h) (x : X) (t : Concrete M) :
    (F.univ h i x).Reads t ↔ Good h i t ∧ F.Supports x t := by
  obtain ⟨wf,real⟩ := F.valid h i x hi
  exact ⟨fun r => ⟨by simpa only [F.grade] using r.good wf,real.supports wf r⟩,
    fun a => F.compress a.1 a.2⟩

def Covers (G : Frame Y M) (h i : Nat) (x : X) (y : Y) :=
  ∀ t : Concrete M, Good h i t → F.Supports x t → G.Supports y t

def Palette (G : Frame Y M) (i : Nat) (x : X) (y : Y) :=
  ∀ a, F.le i x a → F.le i a x → ∃ b, G.le i y b ∧ G.le i b y ∧ G.img b = F.img a

variable (G : Frame Y M)

def Refines (G : Frame Y M) (h : Nat) : Prop :=
  ∀ i j, 1 ≤ i → i < j → j ≤ h → ∀ u v, G.le j u v → G.le i v u ∧ G.le i u v

/-- Select the point for the source slot x. This simultaneously retains
    its same-grade children and all entries at strictly higher grades. -/
theorem choose {h i : Nat} {x : X} {y : Y}
    (m : G.Models y (F.univ h i x)) :
    ∃ b, G.le i y b ∧ G.img b = F.img x ∧ F.Palette G i x b ∧
      G.Models b (F.univ h i x) ∧ ∀ j ∈ above h i, G.Models b (F.univ h j x) := by
  rw [Models,F.grade] at m
  obtain ⟨z,yz,slots',kids'⟩ := m
  obtain ⟨b,zb,bz,im,all⟩ := slots' _ ((F.slots h i x _).mpr
    ⟨x,F.peer.mpr ⟨F.refl i x,F.refl i x⟩,rfl⟩)
  refine ⟨b,G.trans _ _ _ _ yz zb,im,?_,?_,?_⟩
  · intro a xa ax
    obtain ⟨d,zd,dz,co,_⟩ := slots' _ ((F.slots h i x _).mpr ⟨a,F.peer.mpr ⟨xa,ax⟩,rfl⟩)
    exact ⟨d,G.trans _ _ _ _ bz zd,G.trans _ _ _ _ dz zb,co⟩
  · rw [Models,F.grade]
    exact ⟨z,bz,slots',kids'⟩
  · intro j hj
    exact all _ (List.mem_map.mpr ⟨⟨j,hj⟩,List.mem_attach _ _,rfl⟩)


/-- Corollary 3.11. Only the target needs refinement. -/
theorem refineFrom {h i : Nat} {x : X} {y : Y} (ref : G.Refines h) (hi : i ∈ low h)
    (start : G.Models y (F.univ h i x)) :
    ∃ b, G.le i y b ∧ G.img b = F.img x ∧
      ∀ j, i ≤ j → j ≤ h → G.Models b (F.univ h j x) ∧ F.Palette G j x b := by
  obtain ⟨z,yz,im,pal,m,up⟩ := F.choose G start
  obtain ⟨lo,cap⟩ := low_mem.mp hi
  by_cases e : i = h
  · refine ⟨z,yz,im,?_⟩
    intro j ij jh
    have : j = i := by omega
    subst j
    exact ⟨m,pal⟩
  have nh : i+1 ∈ low h := low_mem.mpr ⟨by omega,by omega⟩
  obtain ⟨b,zb,img,high⟩ := refineFrom ref nh (up (i+1) (mem_above.mpr ⟨by omega,by omega⟩))
  obtain ⟨bz',zb'⟩ := ref i (i+1) lo (Nat.lt_succ_self _) (by omega) z b zb
  refine ⟨b,G.trans _ _ _ _ yz zb',img,?_⟩
  intro j ij jh
  by_cases q : i = j
  · subst j
    refine ⟨m.down (by rw [F.grade]; exact bz'),?_⟩
    intro a xa ax
    obtain ⟨d,zd,dz,co⟩ := pal _ xa ax
    exact ⟨d,G.trans _ _ _ _ bz' zd,G.trans _ _ _ _ dz zb',co⟩
  exact high j (by omega) jh
termination_by h-i
decreasing_by omega

theorem allGrades {h : Nat} {x : X} {y : Y} (ref : G.Refines h) (pos : 1 ≤ h)
    (start : G.Models y (F.univ h 1 x)) :
    ∃ b, G.le 1 y b ∧ G.img b = F.img x ∧
      ∀ j ∈ low h, G.Models b (F.univ h j x) ∧ F.Covers G h j x b ∧ F.Palette G j x b := by
  obtain ⟨b,yb,co,ok⟩ := F.refineFrom G ref (low_mem.mpr ⟨by omega,pos⟩) start
  refine ⟨b,yb,co,?_⟩
  intro j mem
  obtain ⟨m,pal⟩ := ok j (low_mem.mp mem).1 (low_mem.mp mem).2
  exact ⟨m,fun _ g a => m.supports (F.valid _ _ _ mem).1 (F.compress g a),pal⟩

#print axioms read_univ
#print axioms allGrades
end Frame
end Direct.Graded
