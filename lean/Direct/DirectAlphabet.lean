import DirectCount
namespace Direct.Limits
set_option autoImplicit false
open Shape Levels
variable {M X : Type} {B : Limits}

theorem atomic (s : M) (i) (hi : i ∈ low B.h) (n) :
    B.legal B.h i n (topLetter s) := by
  apply construct hi (fun _ _ => ⟨rfl,rfl⟩)
  exact fun _ _ => ⟨Nat.zero_le _,Nat.zero_le _,fun _ m => by cases m⟩

theorem Exact.nonzero (p : B.Exact M) (s : M) (i) (hi : i ∈ low B.h) (n) :
    1 ≤ B.diagrams i n := by
  obtain ⟨⟨a,u,e⟩,⟨ds,q,v⟩⟩ := p.active i hi n
  have legal := atomic s i hi n
  have pos := List.length_pos_of_mem ((u.full _).mpr legal)
  have b : B.fits i n (.node [topLetter s] []) := by
    constructor
    · simp only [slots,List.length_singleton,List.map_nil,List.sum_nil,Nat.add_zero]
      rw [cap,← e]
      exact Nat.mul_pos (Nat.succ_pos _) pos
    · rw [Rose.All]
      exact ⟨⟨by simp,fun _ m => List.mem_singleton.mp m ▸ legal⟩,by simp⟩
  rw [← v]
  exact List.length_pos_of_mem ((q.full _).mpr b)

variable [TCS178.Sem X] [TCS178.Sem M] {k : Nat} {α : X → M}
theorem Stage.atom (S : Stage B k α) (i : Nat) (hi : i ∈ low B.h) (x : X) :
    (S.V i).sup k x (topLetter (α x)) := by
  have h := (low_mem.mp hi)
  apply S.laws.const
  suffices ∀ d : Nat, 1 ≤ d → single (α x) d (topLetter (α x)) from this B.h (by omega)
  intro d p
  cases d with
  | zero => omega
  | succ d =>
    rw [single]
    exact ⟨rfl,fun _ _ m => by cases m⟩

noncomputable def Exact.space (p : B.Exact M) (S : Stage B k α)
    (xs : List X) (full : ∀ x, x ∈ xs) : Space B S.V k (2^xs.length) := by
  let a := fun i n => if h : i ∈ low B.h then Classical.choose (p.active i h n).1 else []
  have spec (i) (hi : i ∈ low B.h) (n) :
      Enumerates (B.legal B.h i n) (a i n) ∧ (a i n).length = B.alphabet i n := by
    unfold a
    rw [dif_pos hi]
    exact Classical.choose_spec (p.active i hi n).1
  exact ⟨xs,Nat.le_refl _,fun i _ x => ⟨x,full x,(S.V i).refl _ _,(S.V i).refl _ _⟩,
    a,fun i m n => (spec i m n).1.full,
    fun i m n => Nat.le_of_eq (spec i m n).2,fun i m n x =>
      ⟨_,((spec i m n).1.full _).mpr (atomic (α x) i m n),S.atom i m x⟩⟩

def theta (B : Limits) (r : Nat) :=
  r + Cost.largest (low B.h) (fun i => 2 ^ B.diagrams i r)
theorem room (r i : Nat) (m : i ∈ low B.h) : r+2^B.diagrams i r ≤ theta B r :=
  Nat.add_le_add_left (((Cost.largest_le (f := fun i => 2 ^ B.diagrams i r)).mp (Nat.le_refl _)) _ m) _
#print axioms Exact.nonzero
end Direct.Limits
