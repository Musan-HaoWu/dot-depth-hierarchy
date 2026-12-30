import DirectTruth
namespace Direct.Shape
set_option autoImplicit false
variable {D : Type} {r s t : D → D → Prop}

def Compose (r s t : D → D → Prop) :=
  ∀ a b c, r a b → s b c → t a c

theorem composeList (h : Compose r s t) : Compose (Copy r) (Copy s) (Copy t) := by
  intro a b c f g x m
  obtain ⟨y,n,e⟩ := f x m
  obtain ⟨z,k,u⟩ := g y n
  exact ⟨z,k,h _ _ _ e u⟩

theorem composeTree (h : Compose r s t) : Compose (Maps r) (Maps s) (Maps t) := by
  intro a b c f g
  induction g generalizing a with
  | dive mem _ ih => exact .dive mem (ih _ f)
  | @root x xs y ys e subs ih =>
    generalize eb : Rose.node x xs = b at f
    induction f with
    | dive mem _ _ => cases eb; exact ih _ mem _ (by assumption)
    | root p _ recu =>
      cases eb
      exact .root (h _ _ _ p e) (fun u hu => recu u hu rfl)

theorem mapsList {P : D → Prop}
    (h : ∀ a b, P a → r a b → s a b)
    (a b : List D) (p : Every P a) (f : Copy r a b) : Copy s a b := by
  intro x m
  obtain ⟨u,v,w⟩ := f x m
  exact ⟨u,v,h x _ (p x m) w⟩

theorem mapsTree {P : D → Prop} (h : ∀ a b, P a → r a b → s a b)
    (a b : Rose D) (p : Rose.All P a) (f : Maps r a b) : Maps s a b := by
  induction f with
  | dive m _ ih => exact .dive m (ih p)
  | root c _ ih =>
    rw [Rose.All] at p
    exact .root (h _ _ p.1 c) (fun u m => ih _ m (p.2 _ m))

theorem constCopy {P : D → Prop} (h : ∀ a b, r a b → P b → P a)
    (a b : List D) (f : Copy r a b) (p : Every P b) : Every P a := by
  intro x m
  obtain ⟨u,v,w⟩ := f x m
  exact h _ _ w (p _ v)

theorem constMap {P : D → Prop} (h : ∀ a b, r a b → P b → P a)
    (a b : Rose D) (f : Maps r a b) (p : Rose.All P b) : Rose.All P a := by
  induction f with
  | dive m _ ih =>
    rw [Rose.All] at p
    exact ih (p.2 _ m)
  | root c _ ih =>
    have g := p
    rw [Rose.All] at p ⊢
    exact ⟨h _ _ c p.1,fun u m => ih _ m g⟩

theorem zipLift {z w : Op D} (h : ∀ a b c, z a b c → w a b c)
    (a b c) (g : Zip z a b c) : Zip w a b c := by
  induction g with
  | nil => exact .nil
  | cons m _ ih => exact .cons (h _ _ _ m) ih

theorem treeLift {z w : Op D} (h : ∀ a b c, z a b c → w a b c)
    (a b c) (g : Tree z a b c) : Tree w a b c := by
  cases g with
  | node m l =>
    have aux {x y t} (e : Zip (Tree z) x y t)
        (f : ∀ d ∈ x, ∀ b c, Tree z d b c → Tree w d b c) : Grove w x y t := by
      induction e with
      | nil => exact .nil
      | cons m _ ih =>
        exact .cons (f _ List.mem_cons_self _ _ m) (ih (fun _ mem => f _ (List.mem_cons_of_mem _ mem)))
    exact .node (h _ _ _ m) (aux l.zip (fun _ mem _ _ t => treeLift h _ _ _ t))
termination_by sizeOf a
decreasing_by
  have lt := List.sizeOf_lt_of_mem mem
  simp_wf; subst_vars; try simp only [Rose.node.sizeOf_spec]
  omega
end Direct.Shape

namespace Direct
open Shape
set_option autoImplicit false
variable {M : Type}
theorem cmp_comp (d : Nat) (c : Nat → Nat) :
    Compose (Letter.cmp (M := M) id d) (Letter.cmp c d) (Letter.cmp c d) := by
  induction d with
  | zero => exact fun _ _ _ e => False.elim e
  | succ d ih =>
    intro a b t x y
    rw [Letter.cmp] at x y ⊢
    exact ⟨x.1.trans y.1,fun i => (congrArg c (x.2.1 i)).trans (y.2.1 i),
      fun i => composeList (composeTree (composeList ih)) _ _ _ (x.2.2 i) (y.2.2 i)⟩

theorem into_comp (d : Nat) (c : Nat → Nat) :
    Compose (into (M := M) d id) (into d c) (into d c) :=
  composeTree (composeList (cmp_comp d c))

theorem single_copy (s : M) (d : Nat) (c : Nat → Nat) :
    ∀ a b, Letter.cmp c d a b → single s d b → single s d a := by
  induction d with
  | zero => exact fun _ _ e => False.elim e
  | succ d ih =>
    intro a b e h
    rw [Letter.cmp] at e
    rw [single] at h ⊢
    exact ⟨e.1.trans h.1,fun i => constCopy (constMap (constCopy ih)) _ _ (e.2.2 i) (h.2 i)⟩

theorem single_more (s : M) (d : Nat) :
    ∀ l, single s d l → single s (d+1) l := by
  induction d with
  | zero => exact fun _ e => False.elim e
  | succ d ih =>
    intro a h
    rw [single] at h ⊢
    exact ⟨h.1,fun i t m => all_imp t (h.2 i t m) (fun _ f x z => ih x (f _ z))⟩

theorem prod_more [TCS178.Sem M] (d : Nat) :
    ∀ a b c, Letter.mul (M := M) d a b c → Letter.mul (d+1) a b c := by
  induction d with
  | zero => exact fun _ _ _ e => False.elim e
  | succ d ih =>
    intro a b c h
    rw [Letter.mul] at h ⊢
    exact ⟨h.1,h.2.1,h.2.2.1,fun i => zipLift (treeLift (zipLift ih)) _ _ _ (h.2.2.2 i)⟩

theorem cmp_more (c : Nat → Nat) (d : Nat) :
    ∀ a b, Letter.cmp (M := M) c d a b → Letter.cmp c (d+1) a b := by
  induction d with
  | zero => exact fun _ _ e => False.elim e
  | succ d ih =>
    intro a b e
    rw [Letter.cmp] at e ⊢
    have step u v (m : Copy (Letter.cmp (M := M) c d) u v) : Copy (Letter.cmp c (d+1)) u v := by
      intro x hx
      obtain ⟨y,hy,r⟩ := m x hx
      exact ⟨y,hy,ih x y r⟩
    refine ⟨e.1,e.2.1,?_⟩
    intro i t ht
    obtain ⟨u,hu,g⟩ := e.2.2 i t ht
    have all : ∀ r : Dia M, r.All (fun _ => True) := by
      intro r
      induction r using Rose.rec (motive_2 := fun l => Every (Rose.All (fun _ => True)) l) with
      | node a l h => rw [Rose.All]; exact ⟨trivial,h⟩
      | nil => simp [Every]
      | cons a l h t => simp only [Every,List.forall_mem_cons]; exact ⟨h,t⟩
    exact ⟨u,hu,mapsTree (P := fun _ => True) (fun _ _ _ => step _ _) t u (all t) g⟩
end Direct
