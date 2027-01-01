import GradedTemplate

/-!
One test for all readings of a template. A path consists of complete rounds
of the slot list. Its last point carries the same-grade successors. Each
occurrence of a slot needs its own copies of the higher entries.
-/
namespace Direct.Graded
set_option autoImplicit false
variable {M X A : Type}

namespace Template

/-- A slot with its already expanded higher entries. -/
abbrev Step (M : Type) := M × List (Concrete M)

def rounds (l : List A) : Nat → List A
  | 0 => []
  | n+1 => l ++ rounds l n

theorem mem_rounds {a : A} {l : List A} {n} (e : a ∈ rounds l n) : a ∈ l := by
  induction n with
  | zero => simp [rounds] at e
  | succ n ih => exact (List.mem_append.mp e).elim id ih

/-- At the end of the chain, graft the entire terminal forest. -/
def path (i : Nat) : List (Step M) → List (Concrete M) → List (Concrete M)
  | [], tail => tail
  | s :: l, tail => [.node ⟨i,s.1,fun _ => 0⟩ (s.2 ++ path i l tail)]

theorem path_append (i : Nat) (l k : List (Step M)) (tail : List (Concrete M)) :
    path i (l ++ k) tail = path i l (path i k tail) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.cons_append,path,ih]

/-- Forest-valued so that invalid templates with empty slots need no
arbitrary default color. On well-formed inputs the result is a singleton. -/
def forest (P : Template M) (n : Nat) : List (Concrete M) :=
  path P.grade
    (rounds (P.slots.attach.map fun s =>
       (s.val.1,s.val.2.attach.flatMap fun q => forest q.val n)) n)
    (P.kids.attach.flatMap fun q => forest q.val n)
termination_by sizeOf P
decreasing_by
  · exact entry_smaller (Subtype.property _) (Subtype.property _)
  · exact kid_smaller (Subtype.property _)

theorem singleton {P : Template M} {h n : Nat} (wf : P.WF h) (big : 1 ≤ n) :
    ∃ t, P.forest n = [t] := by
  rw [WF] at wf
  rw [forest]
  cases n with
  | zero => omega
  | succ n =>
    rw [rounds]
    let l : List (Step M) := P.slots.attach.map fun s =>
      (s.val.1,s.val.2.attach.flatMap fun q => forest q.val (n+1))
    have nz : l ≠ [] := by simpa [l] using wf.2.2.1
    change ∃ t, path P.grade (l ++ rounds l n) _ = [t]
    cases e : l with
    | nil => exact False.elim (nz e)
    | cons s l => exact ⟨_,rfl⟩

private theorem read_path {P : Template M} (l : List (Step M)) (tail : List (Concrete M))
    (ok : ∀ s ∈ l, ∃ a ∈ P.slots, s.1 = a.1 ∧
        ∀ u ∈ s.2, ∃ Q ∈ a.2, Q.Reads u)
    (last : ∀ t ∈ tail, P.Reads t) :
    ∀ t ∈ path P.grade l tail, P.Reads t := by
  induction l with
  | nil => exact last
  | cons s l ih =>
    obtain ⟨a,ma,e,high⟩ := ok s List.mem_cons_self
    intro t mt
    rw [path,List.mem_singleton] at mt
    subst t
    rw [Reads]
    refine ⟨rfl,P,.self,a,ma,e,?_⟩
    intro u mu
    rcases List.mem_append.mp mu with m | m
    · exact .inr (high u m)
    exact .inl (ih (fun v mv => ok v (List.mem_cons_of_mem _ mv)) u m)

theorem read_forest {h n : Nat} (P : Template M) (wf : P.WF h) :
    ∀ t ∈ P.forest n, P.Reads t := by
  have p := wf
  rw [WF] at p
  rw [forest]
  apply read_path
  · intro s ms
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp (mem_rounds ms)
    refine ⟨a.val,a.property,rfl,?_⟩
    intro u mu
    obtain ⟨q,_,mq⟩ := List.mem_flatMap.mp mu
    exact ⟨q.val,q.property,read_forest q.val (p.2.2.2.1 _ a.property _ q.property).2 u mq⟩
  intro u mu
  obtain ⟨q,_,mq⟩ := List.mem_flatMap.mp mu
  exact (read_forest q.val (p.2.2.2.2 _ q.property).2 u mq).below
    (.dive q.property .self) wf
termination_by sizeOf P
decreasing_by
  · exact entry_smaller (Subtype.property _) (Subtype.property _)
  · exact kid_smaller (Subtype.property _)
end Template

namespace Frame
open Template Classical
variable (F : Frame X M)

/-- Bound on heights, witnessed by a strictly decreasing positive rank. -/
def Height (n : Nat) : Prop :=
  ∃ r : Nat → X → Nat, (∀ i x, 1 ≤ r i x ∧ r i x ≤ n) ∧
    ∀ i x y, F.le i x y → ¬ F.le i y x → r i y < r i x

private theorem more {p q : X → Prop} (inc : ∀ x, p x → q x) (xs : List X) :
    (xs.filter fun x => decide (p x)).length ≤ (xs.filter fun x => decide (q x)).length ∧
    ((xs.filter fun x => decide (q x)).length ≤ (xs.filter fun x => decide (p x)).length →
       ∀ x ∈ xs, q x → p x) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    by_cases pa : p a
    · simp [pa,inc a pa,ih.1]
      exact ih.2
    by_cases qa : q a
    · simp [pa,qa]; omega
    simp [pa,qa,ih.1]
    exact ih.2

theorem pointHeight : F.Height F.points.length := by
  refine ⟨fun i x => (F.points.filter fun y => decide (F.le i x y)).length,?_,?_⟩
  · intro i x
    refine ⟨?_,List.length_filter_le _ _⟩
    exact List.length_pos_of_mem (a := x)
      (List.mem_filter.mpr ⟨F.complete x,decide_eq_true (F.refl i x)⟩)
  intro i x y xy back
  have cmp := more (p := F.le i y) (q := F.le i x) (fun z => F.trans i x y z xy) F.points
  exact Nat.lt_of_not_ge (fun e => back (cmp.2 e x (F.complete x) (F.refl _ _)))

def AllSupported (x : X) (cs : List (Concrete M)) := ∀ t ∈ cs, F.Supports x t

/-- Split off one round, keeping an interval witness for every occurrence. -/
theorem between (i : Nat) (l : List (Step M)) (tail : List (Concrete M))
    (x : X) (e : F.AllSupported x (path i l tail)) :
    ∃ z, F.le i x z ∧ F.AllSupported z tail ∧
      ∀ a ∈ l, ∃ y, F.le i x y ∧ F.le i y z ∧ F.img y = a.1 ∧ F.AllSupported y a.2 := by
  induction l generalizing x with
  | nil => exact ⟨x,F.refl _ _,e,by simp⟩
  | cons s l ih =>
    rw [path] at e
    obtain ⟨y,xy,real⟩ := e _ List.mem_cons_self
    change F.le i x y at xy
    rw [Real] at real
    obtain ⟨z,yz,r,mem⟩ := ih y (fun t m => real.2 t (List.mem_append.mpr (.inr m)))
    refine ⟨z,F.trans _ _ _ _ xy yz,r,?_⟩
    intro a ma
    rcases List.mem_cons.mp ma with rfl | m
    · exact ⟨y,xy,yz,real.1,fun t m => real.2 t (List.mem_append.mpr (.inl m))⟩
    obtain ⟨u,yu,uz,f⟩ := mem a m
    exact ⟨u,F.trans _ _ _ _ xy yu,uz,f⟩

/-- Choose one constant round and keep support of every terminal child.
Only terminal children of the current grade can be reanchored here. -/
theorem constant_round {n : Nat} (bound : F.Height n)
    (i : Nat) (l : List (Step M)) (tail : List (Concrete M))
    (term : ∀ t ∈ tail, t.root.grade = i)
    (x : X) (e : F.AllSupported x (path i (rounds l n) tail)) :
    ∃ z, F.le i x z ∧ F.AllSupported z tail ∧
      ∀ a ∈ l, ∃ y, F.le i z y ∧ F.le i y z ∧ F.img y = a.1 ∧ F.AllSupported y a.2 := by
  obtain ⟨rank,rk,strict⟩ := bound
  have le := (rk i x).2
  generalize hn : n = k at le e
  clear hn
  induction k generalizing x with
  | zero => have := (rk i x).1; omega
  | succ k ih =>
    rw [rounds,path_append] at e
    obtain ⟨z,xz,r,m⟩ := F.between i _ _ x e
    by_cases zx : F.le i z x
    · obtain ⟨v,zv,tail',_⟩ := F.between i _ _ z r
      refine ⟨x,F.refl _ _,?_,?_⟩
      · intro t mt
        exact F.down (by rw [term t mt]; exact F.trans _ _ _ _ xz zv) (tail' t mt)
      intro a ma
      obtain ⟨y,xy,yz,w⟩ := m _ ma
      exact ⟨y,xy,F.trans _ _ _ _ yz zx,w⟩
    obtain ⟨u,zu,w⟩ := ih z (by have := strict i x z xz zx; omega) r
    exact ⟨u,F.trans _ _ _ _ xz zu,w⟩

/-- In a realization of the expansion, take witnesses only from the
constant round. Use induction on each attached higher entry at that
specific point and on the outer children at the common class. -/
theorem recover {n h : Nat} (bound : F.Height n)
    (P : Template M) (wf : P.WF h) (x : X) (e : F.AllSupported x (P.forest n)) :
    F.Models x P := by
  rw [forest] at e
  rw [WF] at wf
  have term : ∀ t ∈ P.kids.attach.flatMap (fun q => q.val.forest n),
      t.root.grade = P.grade := by
    intro t mt
    obtain ⟨q,_,mq⟩ := List.mem_flatMap.mp mt
    have w := wf.2.2.2.2 q.val q.property
    exact (read_forest _ w.2 t mq).grade.trans w.1
  obtain ⟨z,xz,kids,slots⟩ := F.constant_round bound P.grade _ _ term x e
  rw [Models]
  refine ⟨z,xz,?_,?_⟩
  · intro s ms
    obtain ⟨y,zy,yz,c,r⟩ :=
      slots _ (List.mem_map.mpr ⟨⟨s,ms⟩,List.mem_attach _ _,rfl⟩)
    refine ⟨y,zy,yz,c,?_⟩
    intro q mq
    apply recover bound q (wf.2.2.2.1 s ms q mq).2 y
    intro t mt
    exact r t (List.mem_flatMap.mpr ⟨⟨q,mq⟩,List.mem_attach _ _,mt⟩)
  intro q mq
  apply recover bound q (wf.2.2.2.2 q mq).2 z
  intro t mt
  exact kids t (List.mem_flatMap.mpr ⟨⟨q,mq⟩,List.mem_attach _ _,mt⟩)
termination_by sizeOf P
decreasing_by
  · exact entry_smaller ms mq
  · exact kid_smaller mq

/-- All readings and the single test agree for every target of bounded
height. The test only depends on the template and the height bound. -/
theorem expansion_iff {n h : Nat} (bound : F.Height n)
    {P : Template M} (wf : P.WF h) (x : X) :
    F.Models x P ↔ F.AllSupported x (P.forest n) :=
  ⟨fun e t mt => e.supports wf (P.read_forest wf t mt), F.recover bound P wf x⟩

theorem readings_iff {h : Nat} {P : Template M} (wf : P.WF h) (x : X) :
    F.Models x P ↔ ∀ t, P.Reads t → F.Supports x t := by
  refine ⟨fun e _ => e.supports wf,fun all => ?_⟩
  exact (F.expansion_iff F.pointHeight wf x).mpr fun t mt => all t (P.read_forest wf t mt)

theorem test_height {h n : Nat} {P : Template M} (wf : P.WF h) (big : 1 ≤ n) :
    ∃ t, P.forest n = [t] ∧ Good h P.grade t ∧ P.Reads t ∧
      ∀ (Y : Type) (G : Frame Y M), G.Height n → ∀ y, G.Models y P ↔ G.Supports y t := by
  obtain ⟨t,eq⟩ := P.singleton wf big
  have a : P.Reads t := P.read_forest wf _ (by rw [eq]; exact List.mem_cons_self)
  refine ⟨t,eq,a.good wf,a,?_⟩
  intro Y G hg y
  rw [G.expansion_iff hg wf,eq]
  simp [AllSupported]

theorem test_tree {P : Template M} {h : Nat} (wf : P.WF h) [Nonempty X] :
    ∃ t, Good h P.grade t ∧ P.Reads t ∧ ∀ x, F.Models x P ↔ F.Supports x t := by
  have big := List.length_pos_of_mem (F.complete (Classical.choice ‹Nonempty X›))
  obtain ⟨t,_,g,r,all⟩ := test_height wf big
  exact ⟨t,g,r,all X F F.pointHeight⟩

#print axioms test_height
#print axioms readings_iff

end Frame
end Direct.Graded
