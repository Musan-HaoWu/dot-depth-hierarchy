import DirectDiagonal

/-! A marked product takes two varying factors and a restricted middle
factor. It suffices to check this independently at each written slot. -/

namespace Direct.Shape
set_option autoImplicit false
variable {X : Type} {z : Op X} {P : X → Prop}

def withMiddle (z : Op X) (P : X → Prop) : Op X :=
  fun a b c => ∃ m u, P m ∧ z a m u ∧ z u b c

theorem middleList {a b c} (h : Zip (withMiddle z P) a b c) :
    withMiddle (Zip z) (Every P) a b c := by
  induction h with
  | nil => exact ⟨[],[],by simp [Every],.nil,.nil⟩
  | cons h _ ih =>
    obtain ⟨m,u,p,v,w⟩ := h
    obtain ⟨ms,us,ps,l,r⟩ := ih
    exact ⟨m::ms,u::us,List.forall_mem_cons.mpr ⟨p,ps⟩,.cons v l,.cons w r⟩

theorem middleTree {r : Op X} (step : ∀ a b c, r a b c → withMiddle z P a b c)
    {a b c} (h : Tree r a b c) : withMiddle (Tree z) (Rose.All P) a b c := by
  induction h using Tree.rec (motive_2 := fun xs ys zs _ =>
    withMiddle (Grove z) (Every (Rose.All P)) xs ys zs) with
  | node h _ ih =>
    obtain ⟨m,u,p,v,w⟩ := step _ _ _ h
    obtain ⟨ms,us,ps,l,r⟩ := ih
    refine ⟨.node m ms,.node u us,?_,.node v l,.node w r⟩
    rw [Rose.All]
    exact ⟨p,ps⟩
  | nil => exact ⟨[],[],by simp [Every],.nil,.nil⟩
  | cons _ _ ih jh =>
    obtain ⟨m,u,p,v,w⟩ := ih
    obtain ⟨ms,us,ps,l,r⟩ := jh
    exact ⟨m::ms,u::us,List.forall_mem_cons.mpr ⟨p,ps⟩,.cons v l,.cons w r⟩

theorem middleSlots {a b c}
    (h : Tree (Zip (withMiddle z P)) a b c) :
    withMiddle (Tree (Zip z)) (Rose.All (Every P)) a b c :=
  middleTree (fun _ _ _ e => middleList e) h

end Direct.Shape
