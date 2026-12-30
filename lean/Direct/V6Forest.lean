import V6Test

/- A grade-zero root is pinned to one witness before any child is
   interpreted. Mixed-grade forests can thus test one common point. -/
namespace Direct.Graded
set_option autoImplicit false
variable {M X : Type}

def rootTest (s : M) (ps : List (Template M)) (n : Nat) : Concrete M :=
  .node ⟨0,s,fun _ => 0⟩ (ps.flatMap (fun P => P.forest n))

theorem rootTest_good {h : Nat} (s : M) (ps : List (Template M)) (n : Nat)
    (wf : ∀ P ∈ ps, P.WF h) : Frame.RootTree h (rootTest s ps n) := by
  refine ⟨rfl,?_⟩
  intro u m
  obtain ⟨P,mp,m⟩ := List.mem_flatMap.mp m
  have r := P.read_forest (wf _ mp) u m
  rw [r.grade]
  exact r.good (wf _ mp)

namespace Frame
variable (F : Frame X M)

theorem rootTest_iff {n h : Nat} (bound : F.Height n)
    (s : M) (ps : List (Template M)) (wf : ∀ P ∈ ps, P.WF h) (x : X) :
    F.Real x (rootTest s ps n) ↔
      F.img x = s ∧ ∀ P ∈ ps, F.Models x P := by
  rw [F.atRoot]
  constructor
  · rintro ⟨col,all⟩
    refine ⟨col,?_⟩
    intro P mp
    exact F.recover bound _ (wf _ mp) _ (fun t m => all t (List.mem_flatMap.mpr ⟨P,mp,m⟩))
  rintro ⟨col,real⟩
  refine ⟨col,?_⟩
  intro t m
  obtain ⟨P,mp,m⟩ := List.mem_flatMap.mp m
  exact (F.expansion_iff bound (wf _ mp) x).mp (real P mp) t m

theorem forest_iff {n h : Nat} (bound : F.Height n)
    (s : M) (ps : List (Template M)) (wf : ∀ P ∈ ps, P.WF h) (x : X) :
    F.Real x (rootTest s ps n) ↔
      F.img x = s ∧ ∀ P ∈ ps, ∀ t, P.Reads t → F.Supports x t := by
  rw [F.rootTest_iff bound s ps wf]
  exact and_congr_right (fun _ => forall_congr' (fun P =>
    forall_congr' (fun m => F.readings_iff (wf P m) x)))

/-- Corollary 3.10. A single pinned test works simultaneously at all
target points. Only the target needs the height hypothesis. -/
theorem pinnedTest {Y : Type} (G : Frame Y M) {n : Nat} (bound : G.Height n)
    (h : Nat) (x : X) :
    let T := rootTest (F.img x) ((low h).map (fun i => F.univ h i x)) n
    RootTree h T ∧ F.Real x T ∧
      ∀ y, G.Real y T ↔ ∀ t, RootTree h t → F.Real x t → G.Real y t := by
  let ps := (low h).map (fun i => F.univ h i x)
  have both : ∀ P ∈ ps, P.WF h ∧ F.Models x P := by
    intro P mp
    obtain ⟨i,m,rfl⟩ := List.mem_map.mp mp
    exact F.valid _ _ _ m
  have wf := fun P m => (both P m).1
  refine ⟨rootTest_good _ ps n wf, F.atRoot.mpr ⟨rfl,?_⟩,?_⟩
  · intro t mt
    obtain ⟨P,mp,m⟩ := List.mem_flatMap.mp mt
    exact (both P mp).2.supports (wf P mp) (P.read_forest (wf P mp) t m)
  intro y
  rw [F.fixedRoot G,G.rootTest_iff bound _ ps wf]
  simp [ps]
#print axioms pinnedTest
#print axioms forest_iff
end Frame
end Direct.Graded
