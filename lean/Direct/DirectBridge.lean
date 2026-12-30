import DirectRoot
namespace Direct
open Shape
set_option autoImplicit false
variable {X M : Type}

theorem BelowNode.real {V : View X (Letter M)} {k x} {a b : Dia M}
    (e : BelowNode a b) (h : V.Real k x b) : V.Real k x a := by
  induction e with
  | self => exact h
  | dive m _ ih =>
    rw [View.Real] at h
    obtain ⟨y,xy,_,cs⟩ := h
    exact ih (V.reanchor xy (cs _ m))

theorem BelowNode.all {P : List (Letter M) → Prop} {a b : Dia M}
    (e : BelowNode a b) (h : b.All P) : a.All P := by
  induction e with
  | self => exact h
  | dive m _ ih => rw [Rose.All] at h; exact ih (h.2 _ m)

/-- Values read at a root can use the same occurrence of the same request
more than once. The outer tree has no size bound. -/
def Wide (V : View X (Letter M)) (k : Nat) (P : Letter M → Prop) (x : X) (t : Concrete M) :=
  ∃ d, (d : Dia M).All (Every P) ∧ V.Real k x d ∧ Read t d

theorem chooseRoot {V : View X (Letter M)} {k P x} {v : Node M} {cs}
    (h : Wide V k P x (.node v cs)) :
    ∃ y l, V.le k x y ∧ V.sup k y l ∧ P l ∧ Represents v l ∧
      ∀ t ∈ cs, (t.root.grade = v.grade ∧ Wide V k P y t) ∨
        (v.grade < t.root.grade ∧ ∃ d ∈ l.req t.root.grade, Read t d) := by
  obtain ⟨d,ok,real,r⟩ := h
  rw [Read] at r
  obtain ⟨e,sub,l,hl,rep,cs'⟩ := r
  have w := sub.real real
  have z := sub.all ok
  cases e with
  | node a xs =>
    rw [View.Real] at w
    obtain ⟨u,xu,s,f⟩ := w
    obtain ⟨y,⟨uy,yu⟩,hy⟩ := s l hl
    have zv := z
    rw [Rose.All] at zv
    refine ⟨y,l,V.trans _ _ _ _ xu uy,hy,zv.1 _ hl,rep,?_⟩
    intro t m
    rcases cs' t m with ⟨eq,rd⟩|q
    · exact .inl ⟨eq,_,z,by rw [View.Real]; exact ⟨u,yu,s,f⟩,rd⟩
    · exact .inr q

theorem guardDescription {V : View X (Letter M)} {k} {P : Letter M → Prop} {x y} {v : Node M} {cs}
    {l : Letter M} (p : P l) (rep : Represents v l)
    (xy : V.le k y x) (offer : V.sup k x l)
    (kids : ∀ t ∈ cs, (t.root.grade = v.grade ∧ Wide V k P x t) ∨
      (v.grade < t.root.grade ∧ ∃ d ∈ l.req t.root.grade, Read t d)) :
    Wide V k P y (.node v cs) := by
  let js := cs.filter (fun t => decide (t.root.grade = v.grade))
  have head (t) (m : t ∈ js) : Wide V k P x t := by
    obtain ⟨mem,e⟩ := List.mem_filter.mp m
    have eq := of_decide_eq_true e
    exact ((kids t mem).resolve_right (fun c => by omega)).2
  let pick (t) (u : t ∈ js) := Classical.choose (head t u)
  let ds := js.attach.map (fun z => pick z.val z.property)
  let g := Rose.node [l] ds
  have sub (d : Dia M) (e : d ∈ ds) : d.All (Every P) ∧ V.Real k x d := by
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp e
    have m := Classical.choose_spec (head a.val a.property)
    exact ⟨m.1,m.2.1⟩
  refine ⟨g,?_,?_,?_⟩
  · rw [show g = Rose.node [l] ds from rfl,Rose.All]
    exact ⟨by simp [Every,p],fun _ m => (sub _ m).1⟩
  · rw [show g = Rose.node [l] ds from rfl,View.Real]
    refine ⟨x,xy,?_,fun _ m => (sub _ m).2⟩
    intro a ha
    rw [List.mem_singleton.mp ha]
    exact ⟨x,⟨V.refl _ _,V.refl _ _⟩,offer⟩
  · rw [Read]
    refine ⟨g,.self,l,List.mem_cons_self,rep,?_⟩
    intro t m
    rcases kids _ m with ⟨e,_⟩|r
    · have h : t ∈ js := List.mem_filter.mpr ⟨m,decide_eq_true e⟩
      have mem : pick t h ∈ ds := List.mem_map.mpr ⟨⟨t,h⟩,List.mem_attach _ _,rfl⟩
      exact .inl ⟨e,(Classical.choose_spec (head t h)).2.2.below (.dive mem .self)⟩
    · exact .inr r

namespace Tower
variable (A : Tower X (Letter M))

structure Reading (N : Params) where
  decode : Nat → M
  allowed : Nat → Letter M → Prop
  unbounded : ∀ i ∈ low A.h, ∀ k, 1 ≤ k → ∀ x d,
    (d : Dia M).All (Every (allowed i)) → (A.V i).Real k x d →
    A.r k ≤ N i → ∃ e, (A.F i).fits (N i) e ∧ (A.V i).Real k x e ∧ into A.h id d e
  earlier : ∀ i ∈ low A.h, ∀ k m, 1 ≤ k → k ≤ m → ∀ x l,
    (A.V i).sup m x l → (A.V i).sup k x l
  input : ∀ i ∈ low A.h, ∀ k, 1 ≤ k → ∀ x l, allowed i l → (A.V i).sup k x l →
    (∀ j ∈ above A.h i, N j ≤ k) →
    decode (A.α x) = l.image ∧ ∃ f, A.Old i N k l.params x f ∧
        ∀ j ∈ above A.h i, ∀ t ∈ l.req j, f j t

variable {A} {p : Params}
theorem antitone (c : A.Certificate p) (i j) (lo : 1 ≤ i) (ij : i ≤ j) (hi : j ≤ A.h) :
    A.bounds p j ≤ A.bounds p i := by
  induction ij with
  | refl => exact Nat.le_refl _
  | @step j l ih =>
    have g := c.1 j (low_mem.mpr ⟨Nat.le_trans lo l,Nat.le_trans (Nat.le_succ j) hi⟩)
    have h := A.large (p j) g.1
    exact Nat.le_trans (g.2 hi) (Nat.le_trans (Nat.le_trans (Nat.le_of_lt h.1) h.2) (ih (by omega)))

theorem witness (c : A.Certificate p) (R : A.Reading (A.bounds p))
    (j : Nat) (m : j ∈ low A.h) (u : X) (l : Letter M)
    (ok : R.allowed j l) (s : (A.V j).sup (A.bounds p 1) u l) :
    ∃ x g, A.joint (A.bounds p 1) (low A.h) (fill j l.params (A.bounds p)) x g ∧
      R.decode (A.α x) = l.image ∧ (∀ i ∈ above A.h j, ∀ d ∈ l.req i, g i d) ∧
      ∀ i ∈ low j, ∀ t, Wide (A.V i) (A.bounds p 1) (R.allowed i) u t →
        ∃ d, g i d ∧ Read t d := by
  obtain ⟨lo,hi⟩ := low_mem.mp m
  obtain ⟨pos,bd⟩ := c.1 j m
  have cost := A.large _ pos
  have pk := Nat.le_trans (Nat.le_trans (Nat.le_of_lt cost.1) cost.2) (antitone c 1 j (by omega) lo hi)
  obtain ⟨im,f,jf,req⟩ := R.input j m (p j) pos u l ok (R.earlier _ m _ _ pos pk _ _ s)
    (fun i h => by
      obtain ⟨lt,ih⟩ := mem_above.mp h
      exact Nat.le_trans (antitone c (j+1) i (by omega) lt ih) (bd (by omega)))
  obtain ⟨x,g,jg,eq,keep,new⟩ := c.2 j m l.params u f jf
  refine ⟨x,g,jg,(congrArg R.decode eq).trans im,fun i h d t => keep _ h _ (req _ h _ t),?_⟩
  intro i h t z
  obtain ⟨d,hd,r,rd⟩ := z
  obtain ⟨il,ij⟩ := low_mem.mp h
  have ih := Nat.le_trans ij hi
  have room := Nat.le_trans cost.2 (antitone c i j il ij hi)
  obtain ⟨e,fe,et,into'⟩ := R.unbounded i (low_mem.mpr ⟨il,ih⟩) _ pos u d hd
    (A.down i _ _ _ _ il ih pos pk r) room
  refine ⟨e,new i h e fe et,?_⟩
  have tr := rd.through into'
  rw [trim_id] at tr
  exact tr
#print axioms witness
end Tower
end Direct
