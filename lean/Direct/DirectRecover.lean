import DirectTower
namespace Direct
set_option autoImplicit false
variable {X L : Type}

def above (h i : Nat) := (List.range (h+1)).filter (fun j => decide (i < j))
theorem mem_above {h i j} : j ∈ above h i ↔ i < j ∧ j ≤ h := by
  simp [above]; omega
theorem above_nodup (h i) : (above h i).Nodup := List.nodup_range.filter _

open Classical in
noncomputable def part (H : Grades) (I : Nat → Prop) :=
  H.filter (fun j => decide (I j))
theorem mem_part {H I i} : i ∈ part H I ↔ i ∈ H ∧ I i := by simp [part]

def low (j : Nat) := above j 0

theorem low_mem {i j} : i ∈ low j ↔ 1 ≤ i ∧ i ≤ j := mem_above

namespace Tower
variable (A : Tower X L)

def Old (j : Nat) (N : Params) (p : Nat) (n : Params) (u : X) (f : Labels L) :=
  (∀ i, if i ∈ above A.h j then n i ≤ N i else n i = 0) ∧
  A.joint p (above A.h j) n u f

def FiniteRows :=
  ∀ j N, 1 ≤ j → j ≤ A.h → ∃ pool : List (Params × Labels L),
    ∀ p n u f, A.Old j N p n u f → (n,f) ∈ pool

end Tower

/-- All predicates depend only on a finite observation at a given
precision. A change to an unused budget can discard that coordinate. -/
structure Profiles (A : Tower X L) where
  E : Resolution X
  color : ∀ p x y, 1 ≤ p → E.tag p x = E.tag p y → A.α x = A.α y
  le : ∀ p x y i, 1 ≤ p → E.tag p x = E.tag p y → (A.V i).le p x y
  keep : ∀ p x y i l, 1 ≤ p → E.tag p x = E.tag p y →
    (A.V i).sup p x l → (A.V i).sup p y l
  drop : ∀ p d x i l, 1 ≤ p → p ≤ d → (A.V i).sup d x l → (A.V i).sup p x l
  same : ∀ p x y I n f, 1 ≤ p → E.tag p x = E.tag p y →
    A.joint p I n x f → A.joint p I n y f
  reset : ∀ p x H n m f, A.joint p H n x f → ∃ g, A.joint p H m x g ∧
    ∀ i ∈ H, m i = n i → ∀ t, f i t → g i t

structure Requests (A : Tower X L) where
  image : L → Nat
  n : L → Params
  req : L → Nat → List (Diagram L)
  legal : Nat → L → Prop
  P : Profiles A
  fit : ∀ i l, legal i l → ∀ j ∈ above A.h i, ∀ t ∈ req l j, (A.F j).fits (n l j) t
  supply : ∀ i k x l, 1 ≤ i → i ≤ A.h → 1 ≤ k →
    ((A.V i).sup k x l ↔ legal i l ∧ A.α x = image l ∧
      (∀ j ∈ above A.h i, ∀ t ∈ req l j, (A.V j).Real k x t) ∧
      ∃ f, A.joint k (above A.h i) (n l) x f ∧
        ∀ j ∈ above A.h i, n l j ≤ k → ∀ t ∈ req l j, f j t)

namespace Profiles
variable {A : Tower X L} (P : Profiles A) {z : Nat → X}
def Stable (P : Profiles A) (z : Nat → X) (J : Grades) :=
  P.E.Path z → ∃ p, 1 ≤ p ∧ ∀ d, p ≤ d → A.Covers J p (z p) d (z d)

theorem shrink {p d : Nat} {J : Grades} (ok : A.within J) (path : P.E.Path z)
    (hp : 1 ≤ p) (pd : p ≤ d) : A.Covers J d (z d) p (z p) :=
  A.covers_trans (A.covers_down ok hp pd (A.covers_refl (p := d) (x := z d)))
    (A.covers_reverse (fun i _ => P.le _ _ _ i hp (path _ _ hp pd).symm))

theorem union (J : Grades) (ok : A.within J)
    (each : ∀ i ∈ J, P.Stable z [i]) : P.Stable z J := by
  intro path
  induction J with
  | nil => exact ⟨1,Nat.le_refl _,fun _ _ _ m => by cases m⟩
  | cons i J ih =>
    have mi := ok i List.mem_cons_self
    have vi : A.within [i] := fun _ e => List.mem_singleton.mp e ▸ mi
    have vj : A.within J := fun _ e => ok _ (List.mem_cons_of_mem _ e)
    obtain ⟨p,hp,f⟩ := each i List.mem_cons_self path
    obtain ⟨q,hq,g⟩ := ih vj (fun _ m => each _ (List.mem_cons_of_mem _ m))
    refine ⟨max p q,by omega,?_⟩
    intro d hd a ma
    rcases List.mem_cons.mp ma with rfl|e
    · exact A.covers_trans (P.shrink vi path hp (Nat.le_max_left p q))
        (f d (by omega)) _ List.mem_cons_self
    exact A.covers_trans (P.shrink vj path hq (Nat.le_max_right p q)) (g d (by omega)) _ e

/-- On one branch, every bounded set of old demands which survives
long enough can be met at every later precision. -/
theorem persistent (fin : A.FiniteRows) (path : P.E.Path z)
    (i) (hi : i ∈ low A.h) (N : Params) :
    ∃ p, 1 ≤ p ∧ ∀ a d, p ≤ a → a ≤ d → ∀ n f, A.Old i N a n (z a) f →
      ∃ g, A.joint d (above A.h i) n (z d) g ∧ Retain (above A.h i) f g := by
  obtain ⟨pool,all⟩ := fin i N (low_mem.mp hi).1 (low_mem.mp hi).2
  let I := above A.h i
  let hit := fun k (b : Params × Labels L) =>
    ∃ g, A.joint k I b.1 (z k) g ∧ Retain I b.2 g
  have lower (a d) (ha : 1 ≤ a) (ad : a ≤ d) (b) (h : hit d b) : hit a b := by
    obtain ⟨g,j,r⟩ := h
    obtain ⟨f,t,u⟩ := A.project a d I I b.1 b.1 _ _ ha ad j (fun _ e => ⟨e,rfl⟩)
    exact ⟨f,P.same _ _ _ _ _ _ ha (path _ _ ha ad) t,fun i m d h => u _ m d (r _ m d h)⟩
  obtain ⟨p,hp,up⟩ := settle pool hit lower
  exact ⟨p,hp,fun a d u v n f o => up a d u v _ (all _ _ _ _ o) ⟨f,o.2,fun _ _ _ m => m⟩⟩

end Profiles
end Direct
