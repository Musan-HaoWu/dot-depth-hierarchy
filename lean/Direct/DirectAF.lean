import Std

/-! Section 8.2. Almost-full relations. No transitivity hypothesis is used. -/
namespace Direct
set_option autoImplicit false
variable {X : Type}

def AF (R : X → X → Prop) : Prop :=
  ∀ x : Nat → X, ∃ i j, i < j ∧ R (x i) (x j)
def Often (S : Nat → Prop) : Prop := ∀ n, ∃ i, n ≤ i ∧ S i
def Incr (f : Nat → Nat) := ∀ i j, i < j → f i < f j

theorem climb (f : Nat → Nat) (h : ∀ n, f n < f (n+1)) : Incr f := by
  intro i j lt
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases eq : i = j
    · subst j; exact h i
    · exact Nat.lt_trans (ih (by omega)) (h j)

private theorem subsequence {S : Nat → Prop} (h : Often S) :
    ∃ f, Incr f ∧ ∀ i, S (f i) := by
  let next := fun n => Classical.choose (h n)
  have pick (n) : n ≤ next n ∧ S (next n) := Classical.choose_spec (h n)
  let f := Nat.rec (motive := fun _ => Nat) (next 0) (fun _ i => next (i+1))
  refine ⟨f,climb f (fun i => (pick (f i+1)).1),?_⟩
  rintro (_|i)
  · exact (pick 0).2
  · exact (pick (f i+1)).2

private theorem frequent (l : List X) (p : Nat → X → Prop)
    (h : Often (fun j => ∃ x ∈ l, p j x)) : ∃ x ∈ l, Often (fun j => p j x) := by
  induction l with
  | nil => obtain ⟨_,_,_,m,_⟩ := h 0; cases m
  | cons x l ih =>
    by_cases q : Often (fun j => p j x)
    · exact ⟨x,List.mem_cons_self,q⟩
    obtain ⟨m,hm⟩ := Classical.not_forall.mp q
    obtain ⟨y,hy,r⟩ := ih (by
      intro n
      obtain ⟨j,hj,y,hy,r⟩ := h (max n m)
      rcases List.mem_cons.mp hy with rfl|e
      · exact False.elim (hm ⟨j,by omega,r⟩)
      · exact ⟨j,by omega,y,e,r⟩)
    exact ⟨y,List.mem_cons_of_mem _ hy,r⟩

/-- In a bad sequence of finite families, choose one failed test at each
retained index and keep only later indices at which it fails. -/
theorem failedTests (tests : Nat → List X) (passes : Nat → X → Nat → Prop)
    (bad : ∀ i j, i < j → ¬ ∀ x ∈ tests i, passes i x j) :
    ∃ f, Incr f ∧ ∃ x : Nat → X, (∀ i, x i ∈ tests (f i)) ∧
      ∀ i j, i < j → ¬ passes (f i) (x i) (f j) := by
  let A := {S : Nat → Prop // Often S}
  have step (S : A) : ∃ i, S.val i ∧ ∃ x ∈ tests i,
      Often (fun j => S.val j ∧ i < j ∧ ¬ passes i x j) := by
    obtain ⟨i,_,hi⟩ := S.property 0
    refine ⟨i,hi,frequent _ (fun j x => S.val j ∧ i < j ∧ ¬ passes i x j) ?_⟩
    intro n
    obtain ⟨j,hj,sj⟩ := S.property (max n (i+1))
    have lt : i < j := by omega
    obtain ⟨x,hx⟩ := Classical.not_forall.mp (bad i j lt)
    obtain ⟨mem,fail⟩ := Classical.not_imp.mp hx
    exact ⟨j,by omega,x,mem,sj,lt,fail⟩
  let first := fun S => Classical.choose (step S)
  let test := fun S => Classical.choose (Classical.choose_spec (step S)).2
  have pick (S : A) : test S ∈ tests (first S) ∧
      Often (fun j => S.val j ∧ first S < j ∧ ¬ passes (first S) (test S) j) :=
    Classical.choose_spec (Classical.choose_spec (step S)).2
  let seq := Nat.rec (motive := fun _ => A)
    ⟨fun _ => True,fun n => ⟨n,Nat.le_refl _,trivial⟩⟩ (fun _ S => ⟨_,(pick S).2⟩)
  let f := fun i => first (seq i)
  have keep (i j) (le : i ≤ j) : (seq i).val (f j) := by
    suffices ∀ u, (seq j).val u → (seq i).val u from
      this _ (Classical.choose_spec (step (seq j))).1
    induction le with
    | refl => exact fun _ h => h
    | step _ ih => exact fun u h => ih u h.1
  exact ⟨f,fun i j h => (keep (i+1) j h).2.1,fun i => test (seq i),
    fun i => (pick (seq i)).1,fun i j h => (keep (i+1) j h).2.2⟩

def Every (P : X → Prop) (l : List X) := ∀ x ∈ l, P x

/-- Entries may be reordered and the same target may be used repeatedly. -/
def FamilyMatch (R : X → X → Prop) (l r : List X) := ∀ x ∈ l, ∃ y ∈ r, R x y

theorem families {R : X → X → Prop} (a : AF R) : AF (FamilyMatch R) := by
  intro s
  apply Classical.byContradiction
  intro bad
  obtain ⟨_,_,x,mem,fail⟩ := failedTests s (fun _ x j => ∃ y ∈ s j, R x y)
    (fun i j lt h => bad ⟨i,j,lt,h⟩)
  obtain ⟨i,j,lt,r⟩ := a x
  exact fail i j lt ⟨_,mem j,r⟩

/-- One forward pair suffices for all grades, including the empty list. -/
theorem many {G : Type} (L : List G) (R : G → X → X → Prop)
    (a : ∀ g ∈ L, AF (R g)) :
    AF (fun x y => ∀ g ∈ L, R g x y) := by
  intro s
  apply Classical.byContradiction
  intro bad
  obtain ⟨f,_,x,mem,fail⟩ := failedTests (fun _ => L) (fun i g j => R g (s i) (s j))
    (fun i j lt h => bad ⟨i,j,lt,h⟩)
  obtain ⟨g,hg,h⟩ := frequent L (fun i g => x i = g) (fun n => ⟨n,Nat.le_refl _,_,mem n,rfl⟩)
  obtain ⟨u,inc,eq⟩ := subsequence h
  obtain ⟨i,j,lt,r⟩ := a g hg (fun i => s (f (u i)))
  exact fail _ _ (inc i j lt) (by rw [eq]; exact r)

theorem least (f : X → Nat) (P : X → Prop) (e : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, P y → f x ≤ f y := by
  obtain ⟨x,h⟩ := e
  suffices ∀ n, ∀ z, f z = n → P z → ∃ x, P x ∧ ∀ y, P y → f x ≤ f y from
    this _ x rfl h
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro z eq p
    by_cases drop : ∃ y, P y ∧ f y < n
    · obtain ⟨y,q,lt⟩ := drop
      exact ih _ lt _ rfl q
    · exact ⟨z,p,fun y q => Nat.le_of_not_lt (fun t => drop ⟨y,q,eq ▸ t⟩)⟩

def Bad (R : X → X → Prop) (s : Nat → X) := ∀ i j, i < j → ¬ R (s i) (s j)

/-- Minimize each term among infinite bad continuations of the fixed prefix. -/
theorem minimal {R : X → X → Prop} (h : ¬ AF R) (w : X → Nat) :
    ∃ s, Bad R s ∧ ∀ i t, Bad R t → (∀ k, k < i → t k = s k) → w (s i) ≤ w (t i) := by
  obtain ⟨s,hbad⟩ := Classical.not_forall.mp h
  have b : Bad R s := fun i j lt rel => hbad ⟨i,j,lt,rel⟩
  let Z := {s // Bad R s}
  have sel (n : Nat) (u : Z) :=
    least (fun z : Z => w (z.val n)) (fun z => ∀ k, k < n → z.val k = u.val k)
      ⟨u,fun _ _ => rfl⟩
  let v := Nat.rec (motive := fun _ => Z) ⟨s,b⟩ (fun n u => Classical.choose (sel n u))
  let f := fun n => (v (n+1)).val n
  have keep (i j) (lt : i < j) : (v j).val i = f i := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases e : i = j
      · subst j; rfl
      · have a : i < j := by omega
        exact ((Classical.choose_spec (sel j (v j))).1 i a).trans (ih a)
  refine ⟨f,?_,?_⟩
  · intro i j lt r
    apply (v (j+1)).property i j lt
    rw [keep i (j+1) (by omega),keep j (j+1) (by omega)]
    exact r
  · intro i t bt ht
    exact (Classical.choose_spec (sel i (v i))).2 ⟨t,bt⟩
      (fun k hk => (ht k hk).trans (keep k _ hk).symm)

inductive Rose (X : Type) where
  | node (a : X) (ts : List (Rose X))
namespace Rose
def root : Rose X → X | .node x _ => x
def sons : Rose X → List (Rose X) | .node _ l => l
theorem eta (t : Rose X) : t = node t.root t.sons := by cases t; rfl
def All (P : X → Prop) : Rose X → Prop
  | .node x l => P x ∧ ∀ t ∈ l, All P t

theorem son_smaller {u t : Rose X} (m : u ∈ t.sons) : sizeOf u < sizeOf t := by
  cases t with
  | node a l =>
    change u ∈ l at m
    have h := List.sizeOf_lt_of_mem m
    simp only [Rose.node.sizeOf_spec]
    omega

/-- Match below the target root, or match the roots and choose a target
child independently for each source child. -/
def Emb (R : X → X → Prop) (s t : Rose X) : Prop :=
  let below := fun v => ∃ u : {u // u ∈ t.sons}, Emb R v u.val
  below s ∨ (R s.root t.root ∧ ∀ v ∈ s.sons, below v)
termination_by sizeOf t
decreasing_by exact son_smaller (Subtype.property _)

theorem emb_iff {R : X → X → Prop} {s t : Rose X} :
    Emb R s t ↔ (∃ u ∈ t.sons, Emb R s u) ∨ R s.root t.root ∧ FamilyMatch (Emb R) s.sons t.sons := by
  rw [Emb]
  simp only [Subtype.exists,exists_prop,FamilyMatch]

/-- The weak tree theorem. Each node offers one root test and one test
per child. A bad subsequence of child tests contradicts minimality. -/
theorem kruskal {R : X → X → Prop} (a : AF R) : AF (Emb R) := by
  apply Classical.byContradiction
  intro h
  obtain ⟨s,bad,mini⟩ := minimal h sizeOf
  let tests := fun i => none :: (s i).sons.map some
  let passes := fun i (v : Option (Rose X)) j => match v with
    | none => R (s i).root (s j).root
    | some t => ∃ u ∈ (s j).sons, Emb R t u
  obtain ⟨f,inc,x,mem,fail⟩ := failedTests tests passes (by
    intro i j lt all
    refine bad i j lt (emb_iff.mpr (.inr ⟨all none List.mem_cons_self,?_⟩))
    intro t ht
    exact all (some t) (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨t,ht,rfl⟩)))
  by_cases roots : Often (fun i => x i = none)
  · obtain ⟨u,strict,eq⟩ := subsequence roots
    obtain ⟨i,j,lt,r⟩ := a (fun i => (s (f (u i))).root)
    exact fail _ _ (strict i j lt) (by rw [eq]; exact r)
  obtain ⟨n,hn⟩ := Classical.not_forall.mp roots
  have child (i) : ∃ t ∈ (s (f (n+i))).sons, some t = x (n+i) := by
    rcases List.mem_cons.mp (mem (n+i)) with e|m
    · exact False.elim (hn ⟨_,by omega,e⟩)
    · exact List.mem_map.mp m
  let t := fun i => Classical.choose (child i)
  have sub (i) : t i ∈ (s (f (n+i))).sons ∧ some (t i) = x (n+i) :=
    Classical.choose_spec (child i)
  have tail : Bad (Emb R) t := by
    intro i j lt e
    apply fail (n+i) (n+j) (by omega)
    rw [← (sub i).2]
    exact ⟨_,(sub j).1,e⟩
  let z := fun i => if i < f n then s i else t (i - f n)
  have splice : Bad (Emb R) z := by
    intro i j lt
    unfold z
    split
    · split
      · exact bad _ _ lt
      · intro e
        have le : f n ≤ f (n+(j-f n)) := by
          by_cases eq : j = f n
          · simp [eq]
          · exact Nat.le_of_lt (inc _ _ (by omega))
        exact bad i _ (by omega) (emb_iff.mpr (.inl ⟨_,(sub _).1,e⟩))
    · split
      · omega
      · exact tail _ _ (by omega)
  have le := mini (f n) z splice (fun k hk => if_pos hk)
  have small := son_smaller (sub 0).1
  simp [z] at le
  simp only [Nat.add_zero] at small
  exact Nat.not_le.mpr small le
end Rose
#print axioms Rose.kruskal
#print axioms many
end Direct
