import V6Test

/-! # Compressing a single grade for almost-fullness

Keep the same-grade edges as a tree. The label at each point records
the color and all strict grade increases starting at that point.
-/
namespace Direct.Graded.Stability
set_option autoImplicit false
variable {M : Type}

def Valid (h i : Nat) (s : Concrete M) :=
  i < s.root.grade ∧ Good h s.root.grade s

def Match (h i : Nat) (s t : Concrete M) :=
  Valid h i s → Valid h i t → ∀ {X : Type} (F : Frame X M) (x : X),
    F.Supports x t → F.Supports x s

private theorem smaller {s t : Concrete M} (m : s ∈ t.sons) : sizeOf s < sizeOf t := by
  cases t with
  | node v cs =>
    change s ∈ cs at m
    have := List.sizeOf_lt_of_mem m
    simp only [Rose.node.sizeOf_spec]
    omega

def layer (i : Nat) (s : Concrete M) : Rose (M × List (Concrete M)) :=
  .node (s.root.image,s.sons.filter fun u => decide (i < u.root.grade))
    ((s.sons.filter fun u => decide (u.root.grade = i)).attach.map fun u => layer i u.val)
termination_by sizeOf s
decreasing_by exact smaller (List.mem_filter.mp u.property).1

private theorem good_parts {h i : Nat} {s : Concrete M} (g : Good h i s) :
    s.root.grade = i ∧ ∀ u ∈ s.sons, i ≤ u.root.grade ∧ Good h u.root.grade u := by
  cases s
  rw [Good] at g
  exact ⟨g.1,g.2.2.2⟩

private theorem root_eq (i : Nat) (s : Concrete M) :
    (layer i s).root = (s.root.image,s.sons.filter fun u => decide (i < u.root.grade)) := by
  rw [layer]; rfl

private theorem child {i : Nat} {s : Concrete M} {q : Rose (M × List (Concrete M))} :
    q ∈ (layer i s).sons ↔ ∃ u ∈ s.sons, u.root.grade = i ∧ q = layer i u := by
  rw [layer]
  simp [Rose.sons,eq_comm,and_assoc]

/-- Diving below a target root uses transitivity at the current
grade. At a root match, all higher entries start at one common point. -/
theorem layer_sound {h i : Nat} {s t : Concrete M} (gs : Good h i s) (gt : Good h i t)
    (e : Rose.Emb (fun a b : M × List (Concrete M) =>
      a.1 = b.1 ∧ FamilyMatch (Match h i) a.2 b.2) (layer i s) (layer i t))
    {X : Type} (F : Frame X M) (x : X) (sup : F.Supports x t) : F.Supports x s := by
  obtain ⟨sg,sk⟩ := good_parts gs
  obtain ⟨tg,tk⟩ := good_parts gt
  obtain ⟨y,xy,ry⟩ := sup
  obtain ⟨image,below⟩ := F.atRoot.mp ry
  rw [tg] at xy
  rcases Rose.emb_iff.mp e with ⟨q,m,emb⟩|⟨⟨same,high⟩,low⟩
  · obtain ⟨v,mv,vg,rfl⟩ := child.mp m
    have gv := (tk _ mv).2
    rw [vg] at gv
    exact F.down (by rw [sg]; exact xy) (layer_sound gs gv emb F y (below v mv))
  · rw [root_eq,root_eq] at same high
    refine ⟨y,by rw [sg]; exact xy,F.atRoot.mpr ⟨image.trans same.symm,?_⟩⟩
    intro u mu
    obtain ⟨le,gu⟩ := sk u mu
    by_cases ug : u.root.grade = i
    · have a : layer i u ∈ (layer i s).sons := child.mpr ⟨u,mu,ug,rfl⟩
      obtain ⟨q,m,emb⟩ := low _ a
      obtain ⟨v,mv,vg,rfl⟩ := child.mp m
      have gv := (tk _ mv).2
      rw [vg] at gv
      rw [ug] at gu
      exact layer_sound gu gv emb F y (below v mv)
    · have lt : i < u.root.grade := by omega
      obtain ⟨v,m,r⟩ := high u (List.mem_filter.mpr ⟨mu,decide_eq_true lt⟩)
      obtain ⟨mv,vg⟩ := List.mem_filter.mp m
      exact r ⟨lt,gu⟩ ⟨of_decide_eq_true vg,(tk v mv).2⟩ F y (below v mv)
termination_by sizeOf t
decreasing_by all_goals exact smaller mv

#print axioms layer_sound
end Direct.Graded.Stability
