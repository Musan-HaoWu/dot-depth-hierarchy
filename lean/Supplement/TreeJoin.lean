import V6Test

/-! # Joining finitely many failed root tests

The target need not refine its preorders. The proof uses only finiteness
of the target, with no restriction on the size of the color set.
-/

namespace Direct.Graded.Stability
set_option autoImplicit false

theorem joinRoot {X Y M : Type} (F : Frame X M) (G : Frame Y M) (h : Nat)
    (all : ∀ t, Frame.RootTree h t → (∃ x, F.Real x t) → ∃ y, G.Real y t) (u : X) :
    ∃ y, G.img y = F.img u ∧
      (∀ t, Frame.RootTree h t → F.Real u t → G.Real y t) ∧
      ∀ i ∈ low h, F.Covers G h i u y := by
  let root (ts : List (Concrete M)) := Rose.node (Node.mk 0 (F.img u) (fun _ => 0)) ts
  have common : ∃ y, ∀ t, Frame.RootTree h t → F.Real u t → G.Real y t := by
    apply Classical.byContradiction
    intro no
    -- Choose one failure per target point, including wrong-colored points.
    have misses (y : Y) : ∃ t, Frame.RootTree h t ∧ F.Real u t ∧ ¬ G.Real y t := by
      apply Classical.byContradiction
      intro none
      exact no ⟨y,fun t ok r => Classical.byContradiction fun m => none ⟨t,ok,r,m⟩⟩
    let bad := fun y => Classical.choose (misses y)
    have failure (y) : Frame.RootTree h (bad y) ∧ F.Real u (bad y) ∧ ¬ G.Real y (bad y) :=
      Classical.choose_spec (misses y)
    -- Replace the roots by a single copy of their common source color.
    let cs := G.points.flatMap (fun y => (bad y).sons)
    have ok : Frame.RootTree h (root cs) := by
      refine ⟨rfl,?_⟩
      intro t mt
      obtain ⟨y,_,m⟩ := List.mem_flatMap.mp (show t ∈ cs from mt)
      exact (failure y).1.2 t m
    have r : F.Real u (root cs) := by
      refine F.atRoot.mpr ⟨rfl,?_⟩
      intro t mt
      obtain ⟨y,_,m⟩ := List.mem_flatMap.mp (show t ∈ cs from mt)
      exact (F.atRoot.mp (failure y).2.1).2 t m
    obtain ⟨y,real⟩ := all (root cs) ok ⟨u,r⟩
    obtain ⟨color,children⟩ := G.atRoot.mp real
    apply (failure y).2.2
    exact G.atRoot.mpr ⟨color.trans (F.atRoot.mp (failure y).2.1).1,
      fun t m => children t (List.mem_flatMap.mpr ⟨y,G.complete y,m⟩)⟩
  obtain ⟨y,keeps⟩ := common
  have image : G.img y = F.img u :=
    (G.atRoot.mp (keeps (root []) ⟨rfl,by simp [root,Rose.sons]⟩
      (F.atRoot.mpr ⟨rfl,by simp [root,Rose.sons]⟩))).1
  refine ⟨y,image,keeps,?_⟩
  intro i _ t good supported
  have grade : t.root.grade = i := by cases t; rw [Good] at good; exact good.1
  have e := keeps (root [t]) ⟨rfl,by simpa [root,Rose.sons,grade] using good⟩
    (F.atRoot.mpr ⟨rfl,by simpa [root,Rose.sons] using supported⟩)
  exact (G.atRoot.mp e).2 t List.mem_cons_self

#print axioms joinRoot
end Direct.Graded.Stability
