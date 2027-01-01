import DirectWordCode

/-! # Presenting a finite morphism as a transition table

The table for right multiplication has the same kernel as the morphism,
even if the latter is not onto. Neither minimality nor reachability of
all numbered states is required. -/
open LanguageBase.Generation LanguageBase.Generation.Effective Set
namespace DirectTests.Finite
set_option autoImplicit false
noncomputable section
variable {M : Type} [Monoid M] [Finite M] {k : ℕ}

theorem right_action (α : Word k →* M) :
    ∃ (D : Program) (name : M → ℕ), Function.Injective name ∧
      (∀ w : Word k, D.eval w = name (α w)) ∧
      ∀ u v : Word k, D.trans k u = D.trans k v ↔ α u = α v := by
  let _ := Fintype.ofFinite M
  let e := Fintype.equivFin M
  let label := fun q => (e q).val
  let δ := fun (q : M) (a : Fin k) => q * α (FreeMonoid.of a)
  let row := fun i => List.ofFn fun a => label (δ (e.symm i) a)
  let D : Program := (label 1, List.ofFn row)
  have step (q : M) (a : Fin k) : D.step (label q) a.val = label (δ q a) := by
    change ((List.ofFn row)[(e q).val]?.getD [])[a.val]?.getD 0 = _
    simp [row,(e q).isLt,a.isLt]
  have execAll (q : M) (u : Word k) : run D.step (label q) u = label (q * α u) := by
    induction u using word_induction with
    | nil => simp
    | snoc u a ih =>
      rw [run_snoc,ih,step,map_mul,← mul_assoc]
  have used : ∀ s ∈ D.states, ∃ q, s = label q := by
    intro s h
    rcases List.mem_cons.mp h with rfl|b
    · exact ⟨1,rfl⟩
    rcases List.mem_cons.mp b with rfl|z
    · let i : Fin (Fintype.card M) := ⟨0,Nat.lt_of_le_of_lt (Nat.zero_le _) (e 1).isLt⟩
      exact ⟨e.symm i,by simp [label,i]⟩
    obtain ⟨l,m,h⟩ := List.mem_flatten.mp z
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp m
    obtain ⟨a,rfl⟩ := List.mem_ofFn.mp h
    exact ⟨δ (e.symm i) a,rfl⟩
  have inj : Function.Injective label := fun _ _ h => e.injective (Fin.ext h)
  have start (w : Word k) : D.eval w = label (α w) := by
    change run D.step (label 1) w = _
    rw [execAll,one_mul]
  refine ⟨D,label,inj,start,?_⟩
  intro u v
  constructor
  · intro h
    apply inj
    rw [← start,← start,Program.recognized,Program.recognized,h]
  · intro h
    apply (action_iff D u v).mp
    intro s hs
    obtain ⟨q,rfl⟩ := used _ hs
    rw [exec_code,exec_code,execAll,execAll,h]

#print axioms right_action
end
end DirectTests.Finite
