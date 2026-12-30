import DirectZip

/-! # Uniform splitting on a tree (Section 6)

The carriers may vary with precision. No words, grades, monoid laws,
or compatibility of multiplication with the order are assumed.
A projection is used only at a positive target precision no higher
than the source. Its other values are immaterial.
-/

namespace Direct
open Shape
set_option autoImplicit false

structure SplitSystem (X : Nat → Type) where
  le : {p : Nat} → X p → X p → Prop
  refl : ∀ {p} (x : X p), le x x
  trans : ∀ {p} {x y z : X p}, le x y → le y z → le x z
  mul : {p : Nat} → X p → X p → X p
  proj : (q : Nat) → {p : Nat} → X p → X q
  same : ∀ {p} (x : X p), 1 ≤ p → proj p x = x
  comp : ∀ {r q p} (x : X p), 1 ≤ r → r ≤ q → q ≤ p → proj r (proj q x) = proj r x
  mono : ∀ {q p} {x y : X p}, 1 ≤ q → q ≤ p → le x y → le (proj q x) (proj q y)
  prod : ∀ {q p} (x y : X p), 1 ≤ q → q ≤ p →
    proj q (mul x y) = mul (proj q x) (proj q y)
  cut : ∀ {p} (u v w : X p), 1 < p → le (mul u v) w →
    ∃ a b : X (p-1), mul a b = proj (p-1) w ∧
      le (proj (p-1) u) a ∧ le (proj (p-1) v) b

namespace SplitSystem
variable {X : Nat → Type} (S : SplitSystem X)
variable {ρ H m : Nat}

def Eqv {p} (x y : X p) := S.le x y ∧ S.le y x

/-- A chain with n strict steps (n+1 classes), ending at x. -/
def Steps {p} (x : X p) : Nat → Prop
  | 0 => True
  | n+1 => ∃ a, Steps a n ∧ S.le a x ∧ ¬ S.le x a

/-- Any upper bound on the number of classes in a chain suffices,
in particular the exact height of the quotient order. -/
def Height (ρ H : Nat) := ∀ (x : X ρ) (n : Nat), S.Steps x n → n < H

open Classical in
private theorem countChain (n : Nat) (x : X ρ) (c : S.Steps x n)
    (points : List (X ρ)) (below : ∀ a, S.le a x → a ∈ points) :
    n < points.length := by
  induction n generalizing x points with
  | zero => exact List.length_pos_of_mem (below x (S.refl _))
  | succ n ih =>
    rw [Steps] at c
    obtain ⟨a,t,ax,xa⟩ := c
    let l := points.filter fun b => decide (¬ S.le x b)
    have small : l.length < points.length := by
      apply List.length_filter_lt_length_iff_exists.mpr
      exact ⟨x,below x (S.refl _),by simp [S.refl x]⟩
    have old : n < l.length := by
      apply ih a t
      intro b ba
      exact List.mem_filter.mpr ⟨below b (S.trans ba ax),
        decide_eq_true (fun xb => xa (S.trans xb ba))⟩
    omega

private theorem tighten [Nonempty (X ρ)] (h : S.Height ρ H) :
    ∃ k, k ≤ H ∧ S.Height ρ k ∧ ∃ x, S.Steps (p := ρ) x (k-1) := by
  induction H with
  | zero =>
    obtain ⟨x⟩ := ‹Nonempty (X ρ)›
    have := h x 0 True.intro
    omega
  | succ n ih =>
    by_cases last : ∃ x, S.Steps (p := ρ) x n
    · exact ⟨n+1,Nat.le_refl _,h,last⟩
    have short : S.Height ρ n := by
      intro x i s
      have := h x i s
      have ne : i ≠ n := fun e => last ⟨x,e ▸ s⟩
      omega
    obtain ⟨k,b,a,c⟩ := ih short
    exact ⟨k,by omega,a,c⟩

/-- On a nonempty finite carrier the height bound can be taken to be
the actual maximum, witnessed by a chain of H classes. -/
theorem exactHeight [Nonempty (X ρ)] (points : List (X ρ)) (all : ∀ x, x ∈ points) :
    ∃ H, H ≤ points.length ∧ S.Height ρ H ∧ ∃ x, S.Steps (p := ρ) x (H-1) :=
  S.tighten (ρ := ρ) (H := points.length)
    (fun x n s => S.countChain n x s points (fun y _ => all y))

theorem steps_mono {x y : X ρ} {n} (s : S.Steps x n) (xy : S.le x y) :
    S.Steps y n := by
  cases n with
  | zero => exact True.intro
  | succ n =>
    rw [Steps] at s ⊢
    obtain ⟨a,t,ax,xa⟩ := s
    exact ⟨a,t,S.trans ax xy,fun ya => xa (S.trans xy ya)⟩

/-- The auxiliary point c may be any member of the common class of
the slots. Every child is anchored at this same class. -/
def Above {p} (a : X p) : Rose (List (X p)) → Prop
  | .node ls cs => ls ≠ [] ∧ ∃ c, S.le a c ∧
      (∀ x ∈ ls, S.Eqv c x) ∧ ∀ t ∈ cs, Above c t

theorem weaken {x y : X ρ} {t} (xy : S.le x y) (a : S.Above y t) : S.Above x t := by
  cases t
  rw [Above] at a ⊢
  obtain ⟨ne,c,yc,b,d⟩ := a
  exact ⟨ne,c,S.trans xy yc,b,d⟩

def project (ρ : Nat) : Rose (List (X m)) → Rose (List (X ρ))
  | .node ls cs => .node (ls.map (S.proj ρ)) (cs.map (project ρ))

def Product (ρ : Nat) : Op (Rose (List (X ρ))) :=
  Tree (Zip (fun a b w => S.mul a b = w))

private theorem nonempty {D : Type} {z : Op D} {a b c} (u : Zip z a b c)
    (ne : c ≠ []) : a ≠ [] ∧ b ≠ [] := by
  cases u with
  | nil => contradiction
  | cons => exact ⟨by simp,by simp⟩

/-- The extra unit of precision pays for taking all cuts in the last
round simultaneously. A failed round extends one of the two chains.
A successful round passes d unchanged to every child. -/
private theorem splitAux (pos : 1 ≤ ρ) (ht : S.Height ρ H)
    (t : Rose (List (X m))) (w : X m) (above : S.Above w t)
    (d : Nat) (dm : d ≤ m) (u v : X d) (anc : S.le (S.mul u v) (S.proj d w))
    (r s : Nat) (left : S.Steps (S.proj ρ u) r) (right : S.Steps (S.proj ρ v) s)
    (room : ρ + 2*H - 1 ≤ d + r + s) :
    ∃ l k, S.Product ρ l k (S.project ρ t) ∧
      S.Above (S.proj ρ u) l ∧ S.Above (S.proj ρ v) k := by
  have large : ρ < d := by
    have := ht _ _ left
    have := ht _ _ right
    omega
  cases t with
  | node ls cs =>
    rw [Above] at above
    obtain ⟨ne,c,wc,eq,kids⟩ := above
    have cur := S.trans anc (S.mono (by omega) dm wc)
    have cuts (x : X m) (ex : S.Eqv c x) :
        ∃ a b : X (d-1), S.mul a b = S.proj (d-1) x ∧
          S.le (S.proj ρ u) (S.proj ρ a) ∧ S.le (S.proj ρ v) (S.proj ρ b) := by
      obtain ⟨a,b,e,f,g⟩ := S.cut u v (S.proj d x) (by omega)
        (S.trans cur (S.mono (by omega) dm ex.1))
      have f' := S.mono pos (show ρ ≤ d-1 by omega) f
      have g' := S.mono pos (show ρ ≤ d-1 by omega) g
      rw [S.comp u pos (by omega) (by omega)] at f'
      rw [S.comp v pos (by omega) (by omega)] at g'
      exact ⟨a,b,e.trans (S.comp x (by omega) (by omega) dm),f',g'⟩
    by_cases more : ∃ a b : X (d-1), S.le (S.mul a b) (S.proj (d-1) c) ∧
        S.le (S.proj ρ u) (S.proj ρ a) ∧ S.le (S.proj ρ v) (S.proj ρ b) ∧
        (¬ S.le (S.proj ρ a) (S.proj ρ u) ∨ ¬ S.le (S.proj ρ b) (S.proj ρ v))
    · obtain ⟨a,b,e,ua,vb,strict⟩ := more
      have inc : ∃ i j, S.Steps (S.proj ρ a) i ∧ S.Steps (S.proj ρ b) j ∧
          ρ + 2*H - 1 ≤ d-1 + i + j := by
        rcases strict with au|bv
        · exact ⟨r+1,s,by rw [Steps]; exact ⟨_,left,ua,au⟩,S.steps_mono right vb,by omega⟩
        · exact ⟨r,s+1,S.steps_mono left ua,by rw [Steps]; exact ⟨_,right,vb,bv⟩,by omega⟩
      obtain ⟨i,j,sa,sb,paid⟩ := inc
      have again : S.Above c (.node ls cs) := by
        rw [Above]
        exact ⟨ne,c,S.refl _,eq,kids⟩
      obtain ⟨l,k,z,f,g⟩ := splitAux pos ht (.node ls cs) c again (d-1)
        (by omega) a b e i j sa sb paid
      exact ⟨l,k,z,S.weaken ua f,S.weaken vb g⟩
    have slots (w' : X ρ) (m' : w' ∈ ls.map (S.proj ρ)) :
        ∃ a b, S.mul a b = w' ∧ S.Eqv (S.proj ρ u) a ∧ S.Eqv (S.proj ρ v) b := by
      obtain ⟨x,mx,rfl⟩ := List.mem_map.mp m'
      obtain ⟨a,b,e,ua,vb⟩ := cuts x (eq x mx)
      have good : S.le (S.mul a b) (S.proj (d-1) c) := by
        rw [e]
        exact S.mono (by omega) (by omega) (eq x mx).2
      refine ⟨S.proj ρ a,S.proj ρ b,?_,⟨ua,?_⟩,vb,?_⟩
      · rw [← S.prod a b pos (by omega),e,S.comp x pos (by omega) (by omega)]
      · exact Classical.byContradiction fun au => more ⟨a,b,good,ua,vb,.inl au⟩
      · exact Classical.byContradiction fun bv => more ⟨a,b,good,ua,vb,.inr bv⟩
    obtain ⟨l,k,z,f,g⟩ := collect (z := fun a b w => S.mul a b = w) _ _ _ slots
    obtain ⟨nl,nk⟩ := nonempty z (by simpa using ne)
    have children (t' : Rose (List (X ρ))) (mt : t' ∈ cs.map (S.project ρ)) :
        ∃ a b, S.Product ρ a b t' ∧ S.Above (S.proj ρ u) a ∧ S.Above (S.proj ρ v) b := by
      obtain ⟨t,mtx,rfl⟩ := List.mem_map.mp mt
      exact splitAux pos ht t c (kids t mtx) d dm u v cur r s left right room
    obtain ⟨as',bs,zs,fs,gs⟩ := collect _ _ _ children
    rw [project]
    refine ⟨.node l as',.node k bs,.node z (toGrove zs),?_,?_⟩
    · rw [Above]
      exact ⟨nl,_,S.refl _,f,fs⟩
    · rw [Above]
      exact ⟨nk,_,S.refl _,g,gs⟩
termination_by (sizeOf t,d)
decreasing_by
  · subst_vars
    apply Prod.Lex.right
    omega
  · apply Prod.Lex.left
    have lt := List.sizeOf_lt_of_mem mtx
    simp_wf; subst_vars; try simp only [Rose.node.sizeOf_spec]
    omega

/-- Uniform splitting at the height bound of Section 6. The product
uses Zip at slots and at children, preserving all positions. -/
theorem uniform (pos : 1 ≤ ρ) (ht : S.Height ρ H) (enough : ρ + 2*H - 1 ≤ m)
    (u v : X m) (t : Rose (List (X m))) (above : S.Above (S.mul u v) t) :
    ∃ l k, S.Product ρ l k (S.project ρ t) ∧
      S.Above (S.proj ρ u) l ∧ S.Above (S.proj ρ v) k := by
  have := ht (S.proj ρ u) 0 True.intro
  have hm : 1 ≤ m := by omega
  exact S.splitAux pos ht t _ above m (Nat.le_refl _) u v
    (by rw [S.same _ hm]; exact S.refl _) 0 0 True.intro True.intro enough

#print axioms exactHeight
#print axioms uniform
end SplitSystem
end Direct
