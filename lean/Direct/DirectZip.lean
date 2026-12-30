import DirectAF
import TCS178

/-! Same-shape products. These combinators act on all written positions;
identification of positions is allowed only when comparing diagrams. -/
namespace Direct
namespace Shape
set_option autoImplicit false
variable {D : Type}
abbrev Op (D : Type) := D → D → D → Prop

inductive Zip (z : Op D) : Op (List D) where
  | nil : Zip z [] [] []
  | cons {x y w xs ys ws} : z x y w → Zip z xs ys ws → Zip z (x::xs) (y::ys) (w::ws)

mutual
inductive Tree (z : Op D) : Op (Rose D) where
  | node {x y w xs ys ws} : z x y w → Grove z xs ys ws →
    Tree z (.node x xs) (.node y ys) (.node w ws)
inductive Grove (z : Op D) : Op (List (Rose D)) where
  | nil : Grove z [] [] []
  | cons {x y w xs ys ws} : Tree z x y w → Grove z xs ys ws →
    Grove z (x::xs) (y::ys) (w::ws)
end

variable {z : Op D}
theorem Grove.zip {a b c} (h : Grove z a b c) : Zip (Tree z) a b c := by
  cases h with
  | nil => exact .nil
  | cons e l => exact .cons e l.zip
termination_by a.length
decreasing_by simp

theorem toGrove {a b c} (h : Zip (Tree z) a b c) : Grove z a b c := by
  induction h with
  | nil => exact .nil
  | cons e _ ih => exact .cons e ih

def Forward (z : Op D) := ∀ {a b c d w}, z a b d → z d c w → ∃ v, z b c v ∧ z a v w
def flip (z : Op D) : Op D := fun x y v => z y x v
def Assoc (z : Op D) := Forward z ∧ Forward (flip z)

theorem forwardList {a b c d w : List D} (h : Zip z a b d) (g : Zip z d c w)
    (step : ∀ x ∈ a, ∀ y t s r, z x y s → z s t r → ∃ v, z y t v ∧ z x v r) :
    ∃ v, Zip z b c v ∧ Zip z a v w := by
  induction h generalizing c w with
  | nil => cases g; exact ⟨[],.nil,.nil⟩
  | cons l _ ih =>
    cases g with
    | cons e f =>
      obtain ⟨v,p,q⟩ := step _ List.mem_cons_self _ _ _ _ l e
      obtain ⟨u,r,s⟩ := ih f (fun x m => step x (List.mem_cons_of_mem _ m))
      exact ⟨_,.cons p r,.cons q s⟩

theorem forwardTree (h : Forward z) : Forward (Tree z) := by
  intro a b c d w ab dc
  cases ab with
  | @node x y t xs ys ts e l =>
    cases dc with
    | node f r =>
      obtain ⟨v,p,q⟩ := h e f
      obtain ⟨u,g,k⟩ := forwardList l.zip r.zip (fun _ m _ _ _ _ s t => forwardTree h s t)
      exact ⟨_,.node p (toGrove g),.node q (toGrove k)⟩
termination_by a => sizeOf a
decreasing_by
  have lt := List.sizeOf_lt_of_mem m
  simp_wf; subst_vars; simp only [Rose.node.sizeOf_spec]; omega

theorem swapList {z' : Op D} {a b c} (h : Zip z a b c)
    (e : ∀ x ∈ a, ∀ y w, z x y w → z' y x w) : Zip z' b a c := by
  induction h with
  | nil => exact .nil
  | cons m _ ih => exact .cons (e _ List.mem_cons_self _ _ m) (ih (fun _ k => e _ (List.mem_cons_of_mem _ k)))

theorem swapTree {z' : Op D} (e : ∀ x y w, z x y w → z' y x w)
    {a b c} (h : Tree z a b c) : Tree z' b a c := by
  cases h with
  | node m l =>
    exact .node (e _ _ _ m) (toGrove (swapList l.zip (fun _ k _ _ t => swapTree e t)))
termination_by sizeOf a
decreasing_by
  have lt := List.sizeOf_lt_of_mem k
  simp_wf; subst_vars; try simp only [Rose.node.sizeOf_spec]
  omega

theorem assocList (h : Assoc z) : Assoc (Zip z) := by
  have sw : ∀ {a b c}, Zip z a b c → Zip (flip z) b a c := fun p => swapList p (fun _ _ _ _ t => t)
  have bk : ∀ {a b c}, Zip (flip z) a b c → Zip z b a c := fun p => swapList p (fun _ _ _ _ t => t)
  refine ⟨fun p q => forwardList p q (fun _ _ _ _ _ _ => h.1),?_⟩
  intro a b c d w p q
  obtain ⟨v,u,t⟩ := forwardList (sw p) (sw q) (fun _ _ _ _ _ _ => h.2)
  exact ⟨v,bk u,bk t⟩

theorem assocTree (h : Assoc z) : Assoc (Tree z) := by
  have sw : ∀ {a b c}, Tree z a b c → Tree (flip z) b a c := fun p => swapTree (fun _ _ _ t => t) p
  have bk : ∀ {a b c}, Tree (flip z) a b c → Tree z b a c := fun p => swapTree (fun _ _ _ t => t) p
  refine ⟨forwardTree h.1,?_⟩
  intro a b c d w p q
  obtain ⟨v,u,t⟩ := forwardTree h.2 (sw p) (sw q)
  exact ⟨v,bk u,bk t⟩

def Pull (z : Op D) (r : D → D → Prop) :=
  ∀ {a x y b}, z x y b → r a b → ∃ u v, z u v a ∧ r u x ∧ r v y
def Copy (r : D → D → Prop) (a b : List D) := ∀ x ∈ a, ∃ y ∈ b, r x y

/-- A map may collapse adjacent nodes, permute siblings and skip ancestors. -/
inductive Maps (r : D → D → Prop) : Rose D → Rose D → Prop where
  | dive {a b y ys} : b ∈ ys → Maps r a b → Maps r a (.node y ys)
  | root {x xs y ys} : r x y → (∀ a ∈ xs, Maps r a (.node y ys)) →
      Maps r (.node x xs) (.node y ys)

theorem unzip {x y b} (h : Zip z x y b) : ∀ t ∈ b, ∃ u ∈ x, ∃ v ∈ y, z u v t := by
  induction h with
  | nil => simp
  | cons m _ ih =>
    intro t mem
    rcases List.mem_cons.mp mem with e|e
    · subst t; exact ⟨_,List.mem_cons_self,_,List.mem_cons_self,m⟩
    · obtain ⟨u,hu,v,hv,l⟩ := ih t e
      exact ⟨u,List.mem_cons_of_mem _ hu,v,List.mem_cons_of_mem _ hv,l⟩

theorem collect (p q : D → Prop) (l : List D)
    (h : ∀ a ∈ l, ∃ u v, z u v a ∧ p u ∧ q v) :
    ∃ us vs, Zip z us vs l ∧ (∀ u ∈ us, p u) ∧ (∀ v ∈ vs, q v) := by
  induction l with
  | nil => exact ⟨[],[],.nil,by simp,by simp⟩
  | cons a t ih =>
    obtain ⟨u,v,e,hp,hq⟩ := h a List.mem_cons_self
    obtain ⟨l,r,m,p',q'⟩ := ih (fun _ k => h _ (List.mem_cons_of_mem _ k))
    exact ⟨u::l,v::r,.cons e m,by simp [hp]; exact p',by simp [hq]; exact q'⟩

theorem pullList {r : D → D → Prop} (f : Pull z r) : Pull (Zip z) (Copy r) := by
  intro a x y b l h
  apply collect (fun u => ∃ v ∈ x, r u v) (fun v => ∃ w ∈ y, r v w) a
  intro t ht
  obtain ⟨w,hw,m⟩ := h t ht
  obtain ⟨x',hx,y',hy,p⟩ := unzip l _ hw
  obtain ⟨u,v,e,bx,by'⟩ := f p m
  exact ⟨u,v,e,⟨_,hx,bx⟩,_,hy,by'⟩

theorem pullTree {r : D → D → Prop} (f : Pull z r) : Pull (Tree z) (Maps r) := by
  intro a x y b l h
  induction h generalizing x y with
  | dive mem _ ih =>
    cases l with
    | node _ k =>
      obtain ⟨x',hx,y',hy,m⟩ := unzip k.zip _ mem
      obtain ⟨u,v,e,s,t⟩ := ih m
      exact ⟨u,v,e,.dive hx s,.dive hy t⟩
  | @root a ts b us c _ ih =>
    cases l with
    | node p g =>
      obtain ⟨u,v,e,s,t⟩ := f p c
      obtain ⟨l,r,m,xs,ys⟩ := collect _ _ ts (fun _ h => ih _ h (.node p g))
      exact ⟨_,_,.node e (toGrove m),.root s xs,.root t ys⟩
end Shape
end Direct
