import GradedExpand
import GradedUniversal

/-! Universal trees and common roots, Sections 3.4 and 5.8. -/
namespace Direct.Graded.Frame
set_option autoImplicit false
variable {M X Y : Type} (F : Frame X M) (G : Frame Y M)
variable {h i : Nat}

theorem universal (hi : i ∈ low h) (x : X) (y : Y) :
    F.Covers G h i x y ↔ G.Models y (F.univ h i x) := by
  rw [G.readings_iff (F.valid _ _ _ hi).1]
  constructor
  · intro s t r
    obtain ⟨g,f⟩ := (F.read_univ hi x t).mp r
    exact s t g f
  · exact fun all t g f => all t (F.compress g f)

/-- A single ordinary tree suffices. The input bound is the number of
    listed target points, and the same test works at every target anchor. -/
theorem oneTree (hi : i ∈ low h) (x : X) [Nonempty Y] :
    ∃ t, (F.univ h i x).forest G.points.length = [t] ∧ Good h i t ∧ F.Supports x t ∧
      ∀ y, F.Covers G h i x y ↔ G.Supports y t := by
  have n := List.length_pos_of_mem (G.complete (Classical.choice ‹Nonempty Y›))
  obtain ⟨t,e,_,r,u⟩ := test_height (F.valid _ _ _ hi).1 n
  exact ⟨t,e,(F.read_univ hi x t |>.mp r).1,(F.read_univ hi x t |>.mp r).2,
    fun y => (F.universal G hi x y).trans (u Y G G.pointHeight y)⟩

/-- Grade zero records a prescribed root. No grade-zero comparison is used. -/
def RootTree (h : Nat) (t : Concrete M) :=
  t.root.grade = 0 ∧ ∀ s ∈ t.sons, Good h s.root.grade s

theorem fixedRoot (h : Nat) (x : X) (y : Y) :
    (∀ t, RootTree h t → F.Real x t → G.Real y t) ↔
      G.img y = F.img x ∧ ∀ i ∈ low h, G.Models y (F.univ h i x) := by
  let root (ts : List (Concrete M)) := Rose.node (Node.mk 0 (F.img x) (fun _ => 0)) ts
  constructor
  · intro a
    refine ⟨(G.atRoot.mp (a (root []) ⟨rfl,by simp [root,Rose.sons]⟩
      (F.atRoot.mpr ⟨rfl,by simp [root,Rose.sons]⟩))).1,?_⟩
    intro i hi
    apply (F.universal G hi x y).mp
    intro t gt sup
    have e : t.root.grade = i := by cases t; rw [Good] at gt; exact gt.1
    have v := a (root [t]) ⟨rfl,by simpa [root,Rose.sons,e] using gt⟩
      (F.atRoot.mpr ⟨rfl,by simpa [root,Rose.sons] using sup⟩)
    exact (G.atRoot.mp v).2 t List.mem_cons_self
  · rintro ⟨im,m⟩ t ok tr
    apply G.atRoot.mpr
    refine ⟨im.trans (F.atRoot.mp tr).1,?_⟩
    intro s mem
    have p := ok.2 s mem
    have hs : s.root.grade ∈ low h := by
      cases s
      rw [Good] at p
      exact low_mem.mpr ⟨p.2.1,p.2.2.1⟩
    exact (F.universal G hs x y).mpr (m _ hs) _ p ((F.atRoot.mp tr).2 s mem)

/-- Combine the pure test and the root improvement. It suffices to realize
    one source reading in the target, with no constraint on the initial color. -/
theorem singleRoot [Nonempty Y] (pos : 1 ≤ h) (ref : G.Refines h) (x : X)
    (solve : ∀ t, Good h 1 t → F.Supports x t → ∃ y, G.Supports y t) :
    ∃ y, G.img y = F.img x ∧ (∀ t, RootTree h t → F.Real x t → G.Real y t) ∧
      ∀ i ∈ low h, F.Covers G h i x y ∧ F.Palette G i x y := by
  have hi : 1 ∈ low h := low_mem.mpr ⟨Nat.le_refl _,pos⟩
  obtain ⟨t,_,g,a,un⟩ := F.oneTree G hi x
  obtain ⟨y,sy⟩ := solve t g a
  obtain ⟨b,_,im,ready⟩ := F.allGrades G ref pos ((F.universal G hi x y).mp ((un y).mpr sy))
  exact ⟨b,im,(F.fixedRoot G h x b).mpr ⟨im,fun i m => (ready i m).1⟩,
    fun i m => (ready i m).2⟩

#print axioms universal
#print axioms oneTree
#print axioms fixedRoot
#print axioms singleRoot
end Direct.Graded.Frame
