import DirectDecrease
namespace Direct
open Shape Tower Cost Order
set_option autoImplicit false
variable {M Y : Type}

theorem sizedTrim {t : Concrete M} {h N} (p : Sized h N t) (m) :
    Sized h N (trim (min · m) t) := by
  cases t with
  | node v cs =>
    rw [Sized,Rose.All] at p
    rw [Sized,trim,Rose.All]
    refine ⟨⟨p.1.1,fun j e => Nat.le_trans (Nat.min_le_left _ _) (p.1.2 j e)⟩,?_⟩
    intro u f
    obtain ⟨s,k,rfl⟩ := List.mem_map.mp f
    exact sizedTrim (p.2 _ k) m
termination_by sizeOf t
decreasing_by
  have lt := List.sizeOf_lt_of_mem k
  simp_wf; subst_vars; try simp only [Rose.node.sizeOf_spec]
  omega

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

/-- Old jobs are closed under taking either product factor and reducing
the numbers. Neither operation changes positions or incoming grades. -/
inductive Variant (cs : List (Concrete M)) : Concrete M → Prop where
  | start {t} : t ∈ cs → Variant cs t
  | left {a b t} : Tree nodeMul a b t → Variant cs t → Variant cs a
  | right {a b t} : Tree nodeMul a b t → Variant cs t → Variant cs b
  | cut {t} (n : Nat) : Variant cs t → Variant cs (trim (min · n) t)

def Jobs {h : Nat} (N : Params) (f : Nat → Bag M h) (cs : List (Concrete M)) :=
  ∀ t ∈ cs, t.root.grade ∈ low h ∧ Sized h N t ∧ Readable (f t.root.grade) t

namespace Jobs
variable {h : Nat} {N : Params} {f : Nat → Bag M h} {cs : List (Concrete M)}
theorem variant (p : Jobs N f cs) {t} (e : Variant cs t) :
    t.root.grade ∈ low h ∧ Sized h N t ∧
    ∀ i, t.root.grade = i → weight h (N 1) t i ≤ peak h (N 1) cs i := by
  induction e with
  | start m => exact ⟨(p _ m).1,(p _ m).2.1,fun _ => atMost _ _ m⟩
  | left e _ ih =>
    have w := (sameGrade e).1
    exact ⟨w.symm ▸ ih.1,(sizedPair e ih.2.1).1,
      fun i eq => Nat.le_trans (factorWeights _ _ e i).1 (ih.2.2 i (w.symm.trans eq))⟩
  | right e _ ih =>
    have w := (sameGrade e).2
    exact ⟨w.symm ▸ ih.1,(sizedPair e ih.2.1).2,
      fun i eq => Nat.le_trans (factorWeights _ _ e i).2 (ih.2.2 i (w.symm.trans eq))⟩
  | cut n _ ih =>
    rw [trim_grade]
    exact ⟨ih.1,sizedTrim ih.2.1 _,fun i eq => Nat.le_trans (trimmed _ _ _ _ i) (ih.2.2 i eq)⟩

theorem peaks (p : Jobs N f cs) {ds} (v : ∀ t ∈ ds, Variant cs t) (i) :
    peak h (N 1) ds i ≤ peak h (N 1) cs i :=
  (peak_le _ _).mpr (fun t m e => (p.variant (v t m)).2.2 i e)

end Jobs

namespace Variant

/-- Ordered positions and incoming grades are unchanged by both operations. -/
def skeleton : Concrete M → Rose Nat
  | .node a cs => .node a.grade (cs.map skeleton)

omit [TCS178.Sem M] in
theorem root (t : Concrete M) : (skeleton t).root = t.root.grade := by
  cases t; rw [skeleton]; rfl

theorem factors {s t u : Concrete M} (e : Tree nodeMul s t u) :
    skeleton s = skeleton u ∧ skeleton t = skeleton u := by
  cases e with
  | @node x y z xs ys zs d l =>
    have aux {a b v : List (Concrete M)} (g : Zip (Tree nodeMul) a b v)
        (sub : ∀ u ∈ v, ∀ s t, Tree nodeMul s t u →
          skeleton s = skeleton u ∧ skeleton t = skeleton u) :
        a.map skeleton = v.map skeleton ∧ b.map skeleton = v.map skeleton := by
      induction g with
      | nil => exact ⟨rfl,rfl⟩
      | cons p _ ih =>
        have r := sub _ List.mem_cons_self _ _ p
        have q := ih (fun _ m => sub _ (List.mem_cons_of_mem _ m))
        simp only [List.map_cons,r.1,r.2,q.1,q.2,and_self]
    have r := aux l.zip (fun _ m _ _ e => factors e)
    rw [skeleton,skeleton,skeleton,d.1,d.2.1,r.1,r.2]
    exact ⟨rfl,rfl⟩
termination_by sizeOf u
decreasing_by
  have lt := List.sizeOf_lt_of_mem m
  simp_wf; subst_vars; try simp only [Rose.node.sizeOf_spec]
  omega

omit [TCS178.Sem M] in
theorem truncated (c : Nat → Nat) (t : Concrete M) : skeleton (trim c t) = skeleton t := by
  cases t with
  | node v cs =>
    rw [trim,skeleton,skeleton,List.map_map]
    exact congrArg (Rose.node v.grade) (List.map_congr_left (fun t m => truncated c t))
termination_by sizeOf t
decreasing_by
  have lt := List.sizeOf_lt_of_mem m
  simp_wf; subst_vars; try simp only [Rose.node.sizeOf_spec]
  omega

theorem position {cs : List (Concrete M)} {t} (v : Variant cs t) :
    skeleton t ∈ cs.map skeleton := by
  induction v with
  | start m => exact List.mem_map_of_mem m
  | left h _ ih => rwa [(factors h).1]
  | right h _ ih => rwa [(factors h).2]
  | cut n _ ih => rwa [truncated]

/-- A readable node gets its entire annotation from one of these slots. -/
def labels : Dia M → List (Letter M)
  | .node a cs => a ++ cs.flatMap labels

omit [TCS178.Sem M] in
theorem label {u d : Dia M} (b : BelowNode u d) {l} (m : l ∈ u.root) :
    l ∈ labels d := by
  induction b with
  | self => cases u; rw [labels]; exact List.mem_append_left _ m
  | dive h _ ih => rw [labels]; exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,h,ih⟩)

theorem family {U V : Type} (p : U → V → Prop) (xs : List U)
    (one : ∀ x ∈ xs, ∃ a : List V, ∀ y, p x y → y ∈ a) :
    ∃ a : List V, ∀ x ∈ xs, ∀ y, p x y → y ∈ a := by
  induction xs with
  | nil => exact ⟨[],by simp⟩
  | cons x xs ih =>
    obtain ⟨s,f⟩ := one _ List.mem_cons_self
    obtain ⟨r,g⟩ := ih (fun _ m => one _ (List.mem_cons_of_mem _ m))
    refine ⟨s++r,?_⟩
    intro t m y h
    rcases List.mem_cons.mp m with rfl|m
    · exact List.mem_append_left _ (f y h)
    · exact List.mem_append_right _ (g _ m y h)

omit [TCS178.Sem M] in
theorem childLists (p : Concrete M → Prop) (ss : List (Rose Nat))
    (one : ∀ u ∈ ss, ∃ a : List (Concrete M), ∀ t, skeleton t = u → p t → t ∈ a) :
    ∃ a : List (List (Concrete M)), ∀ ts, ts.map skeleton = ss → (∀ t ∈ ts, p t) → ts ∈ a := by
  induction ss with
  | nil =>
    refine ⟨[[]],?_⟩
    intro ts e _
    simp only [List.map_eq_nil_iff] at e
    exact e ▸ List.mem_cons_self
  | cons u ss ih =>
    obtain ⟨s,f⟩ := one _ List.mem_cons_self
    obtain ⟨r,g⟩ := ih (fun _ m => one _ (List.mem_cons_of_mem _ m))
    refine ⟨s.flatMap (fun t => r.map (List.cons t)),?_⟩
    rintro (_|⟨t,ts⟩) e q
    · contradiction
    obtain ⟨e,d⟩ := List.cons.inj e
    exact List.mem_flatMap.mpr ⟨t,f _ e (q _ List.mem_cons_self),
      List.mem_map_of_mem (g _ d (fun _ m => q _ (List.mem_cons_of_mem _ m)))⟩

omit [TCS178.Sem M] in
/-- For fixed positions and finitely many diagrams there are finitely
many readable trees. The same slot may be used at several positions. -/
theorem readings (s : Rose Nat) (ds : List (Dia M)) :
    ∃ a : List (Concrete M), ∀ t, skeleton t = s → (∃ d ∈ ds, Read t d) → t ∈ a := by
  cases s with
  | node i ss =>
    let ls := ds.flatMap labels
    let pool (j : Nat) := ds ++ ls.flatMap (fun l => l.req j)
    let p := fun t : Concrete M => ∃ d ∈ pool t.root.grade, Read t d
    obtain ⟨cs,ok⟩ := childLists p ss (by
      intro u m
      obtain ⟨a,r⟩ := readings u (pool u.root)
      refine ⟨a,?_⟩
      intro t e h
      apply r _ e
      rwa [← e,root])
    refine ⟨ls.flatMap (fun l => cs.map (Rose.node (⟨i,l.image,l.params⟩ : Node M))),?_⟩
    rintro ⟨v,ts⟩ e ⟨d,md,h⟩
    rw [skeleton] at e
    obtain ⟨gr,sh⟩ := Rose.node.inj e
    rw [Read] at h
    obtain ⟨b,sub,l,lm,⟨im,par⟩,ch⟩ := h
    have ml : l ∈ ls := List.mem_flatMap.mpr ⟨_,md,label sub lm⟩
    have good : ts ∈ cs := by
      apply ok _ sh
      intro t m
      rcases ch t m with ⟨_,rd⟩|⟨_,z,mz,rd⟩
      · exact ⟨_,List.mem_append_left _ md,rd.below sub⟩
      · exact ⟨_,List.mem_append_right _ (List.mem_flatMap.mpr ⟨l,ml,mz⟩),rd⟩
    refine List.mem_flatMap.mpr ⟨l,ml,List.mem_map.mpr ⟨ts,good,?_⟩⟩
    rw [← gr,← im,← par]
termination_by sizeOf s
decreasing_by
  have lt := List.sizeOf_lt_of_mem m
  simp_wf; subst_vars; try simp only [Rose.node.sizeOf_spec]
  omega

end Variant

namespace Order
variable [TCS178.Sem Y] (O : Order Y M)

def Done (s : M) (cs : List (Concrete M)) :=
  ∃ y, O.img y = s ∧ ∀ t ∈ cs, O.Supports y t
end Order
end Direct
