import V6Expand
import V6Universal

/-! # The single repeated chain (Section 5.7)

The template has a single node without higher entries. No refinement
relation between grades, or even a multiplication on colors, is required.
-/
namespace Direct.Graded
set_option autoImplicit false
variable {M X Y : Type} {h i : Nat} {ss : List M}

namespace Template

def colorNode (i : Nat) (ss : List M) : Template M :=
  .node i (ss.map fun a => (a,[])) []

theorem colorNode_wf (hi : i ∈ low h) (ne : ss ≠ []) : (colorNode i ss).WF h := by
  obtain ⟨pos,upper⟩ := low_mem.mp hi
  rw [WF]
  refine ⟨pos,upper,by simpa [colorNode,slots] using ne,?_,by simp [colorNode,kids]⟩
  intro s ms
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp ms
  simp

/-- Literally n consecutive copies of the given list, with no branches. -/
theorem colorNode_forest (i : Nat) (ss : List M) (n : Nat) :
    (colorNode i ss).forest n =
      path i (rounds (ss.map fun a => (a,[])) n) [] := by
  rw [forest]
  simp [colorNode,grade,kids,slots]
  rw [List.attach_map_val (f := fun s : M × List (Template M) =>
    (s.1,s.2.flatMap fun q => q.forest n)),List.map_map]
  rfl

end Template

namespace Frame
open Template
variable (F : Frame X M) (G : Frame Y M)

private theorem distinct (l : List M) : ∃ t : List M, t.Nodup ∧ ∀ a, a ∈ t ↔ a ∈ l := by
  induction l with
  | nil => exact ⟨[],.nil,fun _ => Iff.rfl⟩
  | cons a l ih =>
    obtain ⟨t,n,eq⟩ := ih
    by_cases m : a ∈ t
    · refine ⟨t,n,?_⟩
      intro b
      rw [List.mem_cons,← eq]
      exact ⟨Or.inr,fun d => d.elim (fun e => e.symm ▸ m) id⟩
    exact ⟨a::t,List.nodup_cons.mpr ⟨m,n⟩,fun b => by simp only [List.mem_cons,eq]⟩

theorem colorList (i : Nat) (x : X) :
    ∃ ss : List M, ss ≠ [] ∧ ss.Nodup ∧
      ∀ a, a ∈ ss ↔ ∃ z, F.le i x z ∧ F.le i z x ∧ F.img z = a := by
  obtain ⟨ss,n,eq⟩ := distinct ((F.peers i x).map F.img)
  have m : F.img x ∈ ss := (eq _).mpr
    (List.mem_map.mpr ⟨x,F.peer.mpr ⟨F.refl i x,F.refl i x⟩,rfl⟩)
  refine ⟨ss,List.ne_nil_of_mem m,n,?_⟩
  intro a
  simp only [eq,List.mem_map,F.peer,and_assoc]

theorem recoverColors {y : Y} {t : Concrete M} (pos : 1 ≤ i) (ne : ss ≠ [])
    (one : (colorNode i ss).forest G.points.length = [t]) (e : G.Supports y t) :
    ∃ z, G.le i y z ∧ ∀ a ∈ ss, ∃ b, G.le i z b ∧ G.le i b z ∧ G.img b = a := by
  have wf := colorNode_wf (h := i) (low_mem.mpr ⟨pos,Nat.le_refl _⟩) ne
  have model := G.recover G.pointHeight _ wf y (by
    rw [one]
    exact fun _ m => (List.mem_singleton.mp m).symm ▸ e)
  rw [Models] at model
  obtain ⟨z,yz,slots',_⟩ := model
  refine ⟨z,yz,?_⟩
  intro a ma
  obtain ⟨b,zb,bz,im,_⟩ := slots' (a,[]) (List.mem_map.mpr ⟨a,ma,rfl⟩)
  exact ⟨b,zb,bz,im⟩

/-- The selected target class covers the entire image of the source
class. The argument works even if a color occurs more than once. -/
theorem repeatedChain {x : X} {y : Y} {t : Concrete M} (pos : 1 ≤ i)
    (colors : ∀ a, a ∈ ss ↔ ∃ z, F.le i x z ∧ F.le i z x ∧ F.img z = a)
    (one : (colorNode i ss).forest G.points.length = [t]) (e : G.Supports y t) :
    ∃ z, G.le i y z ∧ F.Palette G i x z := by
  have ne := List.ne_nil_of_mem ((colors _).mpr ⟨x,F.refl i x,F.refl i x,rfl⟩)
  obtain ⟨z,yz,all⟩ := G.recoverColors pos ne one e
  exact ⟨z,yz,fun a xa ax => all _ ((colors _).mpr ⟨a,xa,ax,rfl⟩)⟩

#print axioms colorList
#print axioms repeatedChain

end Frame
end Direct.Graded
