import DirectDecrease
namespace Direct
open Shape Tower Cost Order
set_option autoImplicit false
variable {M Y : Type}

variable [TCS178.Sem M]
theorem sizedPair {a b t : Concrete M} {h N} (e : Tree nodeMul a b t) (p : Sized h N t) :
    Sized h N a ∧ Sized h N b := by
  let P := fun v : Node M => v.grade ≤ h ∧ ∀ j ∈ above h v.grade, v.n j ≤ N j
  have w : Keeps nodeMul P := by
    intro u v s r
    unfold P
    rw [r.1,r.2.1,r.2.2.1,r.2.2.2.1]
    exact ⟨Iff.rfl,Iff.rfl⟩
  exact ⟨(keepsTree (z := nodeMul) (P := P) w e).1.mpr p,(keepsTree (z := nodeMul) (P := P) w e).2.mpr p⟩

def Jobs {h : Nat} (N : Params) (f : Nat → Bag M h) (cs : List (Concrete M)) :=
  ∀ t ∈ cs, t.root.grade ∈ low h ∧ Sized h N t ∧ Readable (f t.root.grade) t

/-- All shapes with the same bound on their cost are interchangeable
for the induction. In particular this class is closed under factors. -/
def Eligible (h : Nat) (N d : Params) (t : Concrete M) :=
  t.root.grade ∈ low h ∧ Sized h N t ∧ ∀ i, t.root.grade = i → weight h (N 1) t i ≤ d i

variable {h : Nat} {N d : Params} {f : Nat → Bag M h} {cs : List (Concrete M)}

omit [TCS178.Sem M] in
theorem Jobs.eligible (p : Jobs N f cs) {t} (m : t ∈ cs) :
    Eligible h N (peak h (N 1) cs) t :=
  ⟨(p _ m).1,(p _ m).2.1,fun _ => atMost _ _ m⟩

theorem Eligible.factors {s t u : Concrete M} (e : Tree nodeMul s t u)
    (a : Eligible h N d u) : Eligible h N d s ∧ Eligible h N d t := by
  obtain ⟨l,r⟩ := sameGrade e
  obtain ⟨ls,rs⟩ := sizedPair e a.2.1
  exact ⟨⟨l.symm ▸ a.1,ls,fun i eq => Nat.le_trans (factorWeights _ _ e i).1
    (a.2.2 i (l.symm.trans eq))⟩,
    ⟨r.symm ▸ a.1,rs,fun i eq => Nat.le_trans (factorWeights _ _ e i).2
    (a.2.2 i (r.symm.trans eq))⟩⟩

omit [TCS178.Sem M] in
theorem Eligible.peaks (v : ∀ t ∈ cs, Eligible h N d t) (i) :
    peak h (N 1) cs i ≤ d i :=
  (peak_le _ _).mpr (fun t m e => (v t m).2.2 i e)

/-- To impose any family of constraints on finitely many candidates,
keep one failed test for each candidate which fails at all. -/
theorem finiteTests {X : Type} (pool : List Y) (want : X → Prop) (pass : Y → X → Prop) :
    ∃ tests : List X, (∀ t ∈ tests, want t) ∧
      ∀ y ∈ pool, (∀ t ∈ tests, pass y t) → ∀ t, want t → pass y t := by
  induction pool with
  | nil => exact ⟨[],by simp⟩
  | cons y ys ih =>
    obtain ⟨l,g,p⟩ := ih
    by_cases h : ∃ t, want t ∧ ¬pass y t
    · obtain ⟨u,q,r⟩ := h
      refine ⟨u::l,List.forall_mem_cons.mpr ⟨q,g⟩,?_⟩
      intro a m w
      rcases List.mem_cons.mp m with rfl|e
      · exact False.elim (r (w _ List.mem_cons_self))
      exact p _ e (fun _ z => w _ (List.mem_cons_of_mem u z))
    · refine ⟨l,g,?_⟩
      intro a m w
      rcases List.mem_cons.mp m with rfl|e
      · exact fun t z => Classical.byContradiction (fun bad => h ⟨t,z,bad⟩)
      exact p _ e w

namespace Order
variable [TCS178.Sem Y] (O : Order Y M)

def Done (s : M) (cs : List (Concrete M)) :=
  ∃ y, O.img y = s ∧ ∀ t ∈ cs, O.Supports y t
end Order
end Direct
