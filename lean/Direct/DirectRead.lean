import DirectCut
namespace Direct
set_option autoImplicit false
open Shape
variable {M D : Type}

structure Node (M : Type) where
  grade : Nat
  image : M
  n : Params

abbrev Concrete (M : Type) := Rose (Node M)
inductive BelowNode : Rose D → Rose D → Prop where
  | self {t} : BelowNode t t
  | dive {t u a l} : u ∈ l → BelowNode t u → BelowNode t (.node a l)

theorem BelowNode.trans {a b c : Rose D} (p : BelowNode a b) (q : BelowNode b c) :
    BelowNode a c := by
  induction q with
  | self => exact p
  | dive m _ h => exact .dive m h

theorem BelowNode.map {a b c : Rose D} {r : D → D → Prop} (p : BelowNode a b)
    (q : Maps r b c) : Maps r a c := by
  induction q generalizing a with
  | dive m _ h => exact .dive m (h p)
  | root e h ih =>
    cases p with
    | self => exact .root e h
    | dive m k => exact ih _ m k

theorem Maps.top {a b : Rose D} {r : D → D → Prop} (p : Shape.Maps r a b) :
    ∃ c, BelowNode c b ∧ r a.root c.root ∧ Shape.Maps r a c := by
  induction p with
  | dive m _ ih =>
    obtain ⟨u,k,p,e⟩ := ih
    exact ⟨u,.dive m k,p,e⟩
  | root c _ => exact ⟨_,.self,c,.root c (by assumption)⟩

def Represents (v : Node M) (l : Letter M) :=
  v.image = l.image ∧ v.n = l.params

/-- Match one skeleton node to a slot. Same-grade children can start at the
same node; higher children independently choose an entry, allowing reuse. -/
def Read : Concrete M → Dia M → Prop
  | .node v cs, t => ∃ d, BelowNode d t ∧ ∃ l ∈ d.root, Represents v l ∧
    ∀ u ∈ cs, (u.root.grade = v.grade ∧ Read u d) ∨
      (v.grade < u.root.grade ∧ ∃ a ∈ l.req u.root.grade, Read u a)

theorem Read.below {x : Concrete M} {a b} (h : Read x a) (e : BelowNode a b) :
    Read x b := by
  cases x
  rw [Read] at h ⊢
  obtain ⟨d,g,w⟩ := h
  exact ⟨d,g.trans e,w⟩

def trim (c : Nat → Nat) : Concrete M → Concrete M
  | .node v l => .node {v with n := fun j => c (v.n j)} (l.map (trim c))

theorem trim_grade (c : Nat → Nat) (t : Concrete M) :
    (trim c t).root.grade = t.root.grade := by cases t; rw [trim]; rfl

theorem trim_id (t : Concrete M) : trim id t = t := by
  cases t with
  | node v cs =>
    rw [trim]
    have h : cs.map (trim id) = cs := List.map_congr_left (g := id)
      (fun x m => trim_id x) |>.trans (List.map_id _)
    rw [h]; rfl
termination_by sizeOf t
decreasing_by
  have lt := List.sizeOf_lt_of_mem m
  simp_wf; subst_vars; try simp only [Rose.node.sizeOf_spec]
  omega

theorem cmpReq {c : Nat → Nat} {d} {a b : Letter M} (h : Letter.cmp c d a b) :
    a.image = b.image ∧ (∀ j, c (a.params j) = b.params j) ∧
      ∀ j, Copy (into d c) (a.req j) (b.req j) := by
  cases d with
  | zero => exact False.elim h
  | succ d =>
    rw [Letter.cmp] at h
    refine ⟨h.1,h.2.1,?_⟩
    intro j x m
    obtain ⟨y,n,e⟩ := h.2.2 j x m
    exact ⟨y,n,into_more c _ e⟩

theorem Read.through {t : Concrete M} {a b : Dia M} {d} {c : Nat → Nat}
    (h : Read t a) (e : into d c a b) : Read (trim c t) b := by
  cases t with
  | node v cs =>
    rw [Read] at h
    obtain ⟨u,f,l,lm,⟨im,par⟩,sub⟩ := h
    obtain ⟨r,g,co,mp⟩ := Maps.top (f.map e)
    obtain ⟨j,m,jl⟩ := co l lm
    obtain ⟨im',par',req⟩ := cmpReq jl
    rw [trim,Read]
    refine ⟨r,g,j,m,⟨im.trans im',funext (fun i => by simp only [par]; exact par' i)⟩,?_⟩
    intro w mw
    obtain ⟨x,mx,rfl⟩ := List.mem_map.mp mw
    rw [trim_grade]
    rcases sub _ mx with ⟨same,rd⟩|⟨lt,y,hy,rd⟩
    · exact .inl ⟨same,through rd mp⟩
    · obtain ⟨y',hy',p⟩ := req _ y hy
      exact .inr ⟨lt,y',hy',through rd p⟩
termination_by sizeOf t
decreasing_by
  all_goals
    have lt' := List.sizeOf_lt_of_mem mx
    simp_wf; subst_vars; try simp only [Rose.node.sizeOf_spec]
    omega

theorem Read.lift {t : Concrete M} {B : Limits} {i n} {f : Bag M B.h}
    (h : ∃ d, (Bag.lift (B.fits i (n+1)) n f).mem d ∧ Read t d) :
    ∃ d, f.mem d ∧ Read (trim (min · n) t) d := by
  obtain ⟨d,⟨_,u,m,e⟩,r⟩ := h
  exact ⟨u,m,r.through e⟩

def nodeMul [TCS178.Sem M] : Op (Node M) := fun a b c =>
  a.grade = c.grade ∧ b.grade = c.grade ∧ a.n = c.n ∧ b.n = c.n ∧ a.image*b.image = c.image

variable [TCS178.Sem M]
theorem selectNode {x y d : Dia M} {h} (p : prodD h x y d) {t} (e : BelowNode t d) :
    ∃ u v, BelowNode u x ∧ BelowNode v y ∧ prodD h u v t := by
  induction e generalizing x y with
  | self => exact ⟨_,_,.self,.self,p⟩
  | dive m _ ih =>
    cases p with
    | node _ k =>
      obtain ⟨a,ha,b,hb,z⟩ := unzip k.zip _ m
      obtain ⟨u,v,r,s,l⟩ := ih z
      exact ⟨u,v,.dive ha r,.dive hb s,l⟩

theorem mulReq {d} {a b c : Letter M} (h : Letter.mul d a b c) :
    a.image*b.image = c.image ∧ a.params = c.params ∧ b.params = c.params ∧
      ∀ j, Zip (prodD d) (a.req j) (b.req j) (c.req j) := by
  cases d with
  | zero => exact False.elim h
  | succ d =>
    rw [Letter.mul] at h
    exact ⟨h.1,h.2.2.1,h.2.1.symm.trans h.2.2.1,
      fun i => zipLift (treeLift (zipLift (prod_more d))) _ _ _ (h.2.2.2 i)⟩

theorem sameGrade {s t u : Concrete M} (h : Tree nodeMul s t u) :
    s.root.grade = u.root.grade ∧ t.root.grade = u.root.grade := by
  cases h with
  | node m _ => exact ⟨m.1,m.2.1⟩

def AtChild (v : Node M) (d : Dia M) (l : Letter M) (u : Concrete M) :=
  (u.root.grade = v.grade ∧ Read u d) ∨
  (v.grade < u.root.grade ∧ ∃ a ∈ l.req u.root.grade, Read u a)

theorem Read.product {t : Concrete M} {d x y : Dia M} {h} (r : Read t d) (e : prodD h x y d) :
    ∃ s u, Tree nodeMul s u t ∧ Read s x ∧ Read u y := by
  cases t with
  | node v cs =>
    rw [Read] at r
    obtain ⟨g,m,l,hl,⟨im,par⟩,sub⟩ := r
    obtain ⟨a,b,ma,mb,z⟩ := selectNode e m
    have zr : Zip (Letter.mul h) a.root b.root g.root := by cases z with | node p _ => exact p
    obtain ⟨p,hp,q,hq,w⟩ := unzip zr l hl
    obtain ⟨u,pn,qn,req⟩ := mulReq w
    let left := {v with image := p.image}
    let right := {v with image := q.image}
    have child (t) (ht : t ∈ cs) :
        ∃ s u, Tree nodeMul s u t ∧ AtChild left a p s ∧ AtChild right b q u := by
      rcases sub _ ht with ⟨same,rd⟩|⟨lt,d',hd,rd⟩
      · obtain ⟨s,u,h,rs,ru⟩ := product rd z
        have g := sameGrade h
        exact ⟨s,u,h,.inl ⟨g.1.trans same,rs⟩,.inl ⟨g.2.trans same,ru⟩⟩
      · obtain ⟨j,hj,k,hk,jk⟩ := unzip (req _) _ hd
        obtain ⟨s,u,h,rs,ru⟩ := product rd jk
        have g := sameGrade h
        exact ⟨s,u,h,.inr ⟨by rw [g.1]; exact lt,j,by rw [g.1]; exact hj,rs⟩,
          .inr ⟨by rw [g.2]; exact lt,k,by rw [g.2]; exact hk,ru⟩⟩
    obtain ⟨ls,rs,f,g1,g2⟩ := collect _ _ cs child
    have root : nodeMul left right v := ⟨rfl,rfl,rfl,rfl,u.trans im.symm⟩
    refine ⟨_,_,.node root (toGrove f),?_,?_⟩
    · rw [Read]; exact ⟨a,ma,p,hp,⟨rfl,par.trans pn.symm⟩,g1⟩
    · rw [Read]; exact ⟨b,mb,q,hq,⟨rfl,par.trans qn.symm⟩,g2⟩
termination_by sizeOf t
decreasing_by
  all_goals
    have w := List.sizeOf_lt_of_mem ht
    simp_wf; subst_vars; try simp only [Rose.node.sizeOf_spec]
    omega
#print axioms Read.lift
#print axioms Read.product
end Direct
