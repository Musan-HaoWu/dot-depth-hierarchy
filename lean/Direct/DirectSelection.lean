import DirectAF
namespace Direct.Selection
set_option autoImplicit false
theorem pigeon {A : Type} (level color : A → Nat) (c : Nat)
    (h : ∀ n, ∃ a, n ≤ level a ∧ color a < c) :
    ∃ b, ∀ n, ∃ a, n ≤ level a ∧ color a = b := by
  induction c with
  | zero =>
    obtain ⟨a,_,ha⟩ := h 0
    omega
  | succ k ih =>
    by_cases q : ∀ n, ∃ a, n ≤ level a ∧ color a = k
    · exact ⟨k,q⟩
    have t : ∃ n, ¬ ∃ a, n ≤ level a ∧ color a = k := Classical.not_forall.mp q
    obtain ⟨m,hm⟩ := t
    apply ih
    intro n
    obtain ⟨a,e,f⟩ := h (max n m)
    have ne : color a ≠ k := fun he => hm ⟨a,by omega,he⟩
    exact ⟨a,by omega,by omega⟩


variable {G : Type}

theorem restrictColor (P : Nat → Prop) (h : Often P)
    (c : Nat → Nat) (b : Nat) (bd : ∀ i, P i → c i < b) :
    ∃ a, Often (fun t => P t ∧ c t = a) := by
  have u : ∀ m, ∃ t : {i // P i}, m ≤ t.val ∧ c t.val < b := by
    intro m
    obtain ⟨i,le,hi⟩ := h m
    exact ⟨⟨i,hi⟩,le,bd i hi⟩
  obtain ⟨a,f⟩ := pigeon (fun t : {i // P i} => t.val) (fun t => c t.val) b u
  refine ⟨a,?_⟩
  intro m
  obtain ⟨i,le,eq⟩ := f m
  exact ⟨i.val,le,i.property,eq⟩

def Fixed (P : Nat → Prop) (c : Nat → Nat) := ∃ a, ∀ t, P t → c t = a
def Grows (P : Nat → Prop) (n : Nat → Nat) :=
  ∀ b, ∃ m, ∀ i, P i → m ≤ i → b ≤ n i
/-- Pass to a subsequence where each bounded request is fixed,
and every other parameter eventually exceeds every prescribed bound. -/
theorem thin (L : List G) (n c : G → Nat → Nat)
    (finite : ∀ g b, ∃ B, ∀ i, n g i < b → c g i < B)
    (P : Nat → Prop) (h : Often P) :
    ∃ S, Often S ∧ (∀ i, S i → P i) ∧
        ∀ g ∈ L, Fixed S (c g) ∨ Grows S (n g) := by
  induction L generalizing P with
  | nil => exact ⟨P,h,fun _ a => a,by simp⟩
  | cons g l ih =>
    have take : ∃ Q, Often Q ∧ (∀ i, Q i → P i) ∧ (Fixed Q (c g) ∨ Grows Q (n g)) := by
      by_cases grow : Grows P (n g)
      · exact ⟨P,h,fun _ a => a,Or.inr grow⟩
      obtain ⟨b,hb⟩ := Classical.not_forall.mp grow
      have ht : Often (fun i => P i ∧ n g i < b) := by
        intro m
        obtain ⟨i,hi⟩ := Classical.not_forall.mp (fun hm => hb ⟨m,hm⟩)
        have pi : P i := Classical.byContradiction (fun u => hi (fun hp => False.elim (u hp)))
        have le : m ≤ i := Classical.byContradiction (fun u => hi (fun _ e => False.elim (u e)))
        exact ⟨i,le,pi,Nat.lt_of_not_ge (fun z => hi (fun _ _ => z))⟩
      obtain ⟨B,bd⟩ := finite g b
      obtain ⟨a,ha⟩ := restrictColor _ ht (c g) B (fun i e => bd i e.2)
      exact ⟨_,ha,fun _ s => s.1.1,Or.inl ⟨a,fun _ s => s.2⟩⟩
    obtain ⟨Q,hq,sub,e⟩ := take
    obtain ⟨S,hs,sub',rest⟩ := ih Q hq
    refine ⟨S,hs,fun i s => sub i (sub' i s),?_⟩
    intro a mem
    rcases List.mem_cons.mp mem with rfl|f
    · rcases e with ⟨b,hb⟩|he
      · exact Or.inl ⟨b,fun i s => hb i (sub' i s)⟩
      · right
        intro b
        obtain ⟨m,hm⟩ := he b
        exact ⟨m,fun i s => hm i (sub' i s)⟩
    · exact rest _ f

theorem simultaneous (L : List G) (T : G → Nat → Prop)
    (ev : ∀ g ∈ L, ∃ m, ∀ i, m ≤ i → T g i) :
    ∃ m, ∀ i, m ≤ i → ∀ g ∈ L, T g i := by
  induction L with
  | nil => exact ⟨0,by simp⟩
  | cons g l ih =>
    obtain ⟨a,h⟩ := ev g (by simp)
    obtain ⟨b,k⟩ := ih (fun g m => ev g (List.mem_cons_of_mem _ m))
    refine ⟨max a b,?_⟩
    intro i e v hv
    rcases List.mem_cons.mp hv with rfl|m
    · exact h i (by omega)
    · exact k i (by omega) _ m
#print axioms thin

/-- Lemma 8.4. Choose p before the record and q afterwards.
We encode all lists at a fixed bound by a finite initial segment of Nat. -/
theorem letters (L : List G) (n c : G → Nat → Nat)
    (finite : ∀ g b, ∃ B, ∀ i, n g i < b → c g i < B)
    (param : ∀ g i j, c g i = c g j → n g i = n g j)
    (s k d θ : Nat → Nat) (sb : Nat) (sbnd : ∀ i, s i < sb)
    (kd : ∀ i, k i ≤ d i)
    (M : Nat → Nat → Prop) (auto : ∀ i j, k j ≤ d i → M i j)
    (add : (G → Prop) → Nat → Nat → Nat)
    (cost : ∀ I p r, 1 ≤ p → (∀ g ∈ L, ¬ I g → θ p ≤ n g r) → d r ≤ add I p r)
    (cover : (G → Prop) → Nat → Nat → Nat → Nat → Prop)
    (demandAF : ∀ (I : G → Prop) (p q r : Nat → Nat),
      (∀ i, 1 ≤ p i ∧ p i ≤ k (r i) ∧ p i ≤ q i) →
      ∃ i j, i < j ∧ (p j ≤ q i ∨ cover I (p i) (r i) (q i) (r j)))
    (recover : ∀ (I : G → Prop) p i j, 1 ≤ p → p ≤ k i → s i = s j →
       (∀ g ∈ L, I g → c g i = c g j ∧ n g i ≤ p) →
       (∀ g ∈ L, ¬ I g → θ p ≤ n g i) →
       add I p i < k j → cover I p i (add I p i) j → M i j) :
    ∃ i j, i < j ∧ M i j := by
  apply Classical.byContradiction
  intro bad
  have sep : ∀ i j, i < j → d i < k j :=
    fun i j lt => Nat.lt_of_not_ge (fun le => bad ⟨i,j,lt,auto i j le⟩)
  have high (i) : i ≤ k i := by
    induction i with
    | zero => omega
    | succ i ih =>
      have := sep i (i+1) (by omega)
      have := kd i
      omega
  obtain ⟨a,ha⟩ := restrictColor (fun _ => True) (fun m => ⟨m,by omega,trivial⟩)
    s sb (fun i _ => sbnd i)
  obtain ⟨S,hs,sub,split⟩ := thin L n c finite _ ha
  let I := fun g => Fixed S (c g)
  have agree (g) (h : I g) (i j) (hi : S i) (hj : S j) : c g i = c g j := by
    obtain ⟨_,f⟩ := h
    exact (f i hi).trans (f j hj).symm
  obtain ⟨t,_,st⟩ := hs 0
  obtain ⟨m,hm⟩ := simultaneous L (fun g p => n g t ≤ p)
      (fun g _ => ⟨_,fun _ h => h⟩)
  let B := max 1 m
  let Good := fun p i => S i ∧ ∀ g ∈ L, ¬ I g → θ p ≤ n g i
  have choose (p a : Nat) : ∃ i, a ≤ i ∧ p ≤ k i ∧ Good p i := by
    have ev : ∀ g ∈ L, ∃ l, ∀ i, l ≤ i → S i → ¬ I g → θ p ≤ n g i := by
      intro g mem
      rcases split g mem with f|grow
      · exact ⟨0,fun _ _ _ ng => False.elim (ng f)⟩
      · obtain ⟨l,e⟩ := grow (θ p)
        exact ⟨l,fun i le si _ => e i si le⟩
    obtain ⟨l,e⟩ := simultaneous L _ ev
    obtain ⟨i,hi,si⟩ := hs (max a (max p l))
    exact ⟨i,by omega,Nat.le_trans (by omega) (high i),si,fun g h => e i (by omega) g h si⟩
  let r := fun p a => Classical.choose (choose p a)
  have spec p a : a ≤ r p a ∧ p ≤ k (r p a) ∧ Good p (r p a) :=
    Classical.choose_spec (choose p a)
  let seq : Nat → Nat × Nat := Nat.rec (motive := fun _ => Nat × Nat) (B,r B 0)
    (fun _ z => let p := add I z.1 z.2 + 1; (p,r p (z.2+1)))
  let u := fun i => (seq i).2
  let p := fun i => (seq i).1
  let q := fun i => add I (p i) (u i)
  have ok (i) : p i ≤ k (u i) ∧ Good (p i) (u i) := by
    cases i with
    | zero => exact (spec B 0).2
    | succ j => exact (spec (q j+1) (u j+1)).2
  have price (i) (h : B ≤ p i) : p i ≤ q i :=
    Nat.le_trans (ok i).1 (Nat.le_trans (kd _)
      (cost I _ _ (Nat.le_trans (Nat.le_max_left _ _) h) (ok i).2.2))
  have above (i) : B ≤ p i := by
    induction i with
    | zero => exact Nat.le_refl _
    | succ i ih => exact Nat.le.step (Nat.le_trans ih (price i ih))
  have pq (i) := price i (above i)
  have inc (i j : Nat) (lt : i < j) : u i < u j ∧ q i < p j := by
    induction j with
    | zero => omega
    | succ j ih =>
      have f : u j < u (j+1) := (spec (q j+1) (u j+1)).1
      have w : q j < p (j+1) := Nat.lt_succ_self _
      by_cases e : i = j
      · subst i; exact ⟨f,w⟩
      · obtain ⟨e1,e2⟩ := ih (by omega)
        exact ⟨Nat.lt_trans e1 f, Nat.lt_trans e2 (Nat.lt_of_le_of_lt (pq j) w)⟩
  have pos i : 1 ≤ p i := Nat.le_trans (Nat.le_max_left _ _) (above i)
  obtain ⟨i,j,h,rel⟩ := demandAF I p q u (fun i => ⟨pos i,(ok i).1,pq i⟩)
  obtain ⟨ij,gap⟩ := inc i j h
  have si := (ok i).2.1
  have sj := (ok j).2.1
  apply bad
  refine ⟨u i,u j,ij, recover I (p i) _ _ (pos i) (ok i).1
    ((sub _ si).2.trans (sub _ sj).2.symm) ?_ (ok i).2.2
    (Nat.lt_of_lt_of_le gap (ok j).1) (rel.resolve_left (Nat.not_le.mpr gap))⟩
  intro g mem f
  refine ⟨agree g f _ _ si sj,?_⟩
  rw [param g _ _ (agree g f _ _ si st)]
  exact hm _ (Nat.le_trans (Nat.le_max_right _ _) (above i)) g mem
#print axioms letters

private structure Failure {X : Nat → Type} {c : Nat} (A : ∀ p, X p → Fin c → Prop)
    (R : ∀ p, X p → ∀ d, X d → Prop) where
  p : Nat
  d : Nat
  x : X p
  b : Fin c
  pos : 1 ≤ p
  pd : p ≤ d
  mem : A p x b
  fails : ¬ ∃ y, A d y b ∧ R p x d y

/-- Bad intervals. No transitivity of R or coherence of the projections
is needed. The sets at different precisions may have different types. -/
theorem badIntervals {X : Nat → Type} {c : Nat}
    (proj : ∀ d k, 1 ≤ d → d ≤ k → X k → X d)
    (A : ∀ p, X p → Fin c → Prop) (R : ∀ p, X p → ∀ d, X d → Prop)
    (preserve : ∀ d k hd dk x b, A k x b → A d (proj d k hd dk x) b)
    (matchPair : ∀ (p d : Nat → Nat) (x : ∀ i, X (p i))
      (pos : ∀ i, 1 ≤ p i) (pd : ∀ i, p i ≤ d i)
      (gap : ∀ i j, i < j → d i < p j),
      ∃ i j, ∃ e : i < j, R (p i) (x i) (d i)
        (proj (d i) (p j) (Nat.le_trans (pos i) (pd i)) (Nat.le_of_lt (gap i j e)) (x j))) :
    ∃ p₀, 1 ≤ p₀ ∧ ∀ p, p₀ ≤ p → ∀ d, p ≤ d → ∀ x b, A p x b →
      ∃ y, A d y b ∧ R p x d y := by
  apply Classical.byContradiction
  intro no
  have unbounded (n : Nat) : ∃ t : Failure A R, n ≤ t.p ∧ t.b.val < c := by
    apply Classical.byContradiction
    intro bound
    apply no
    refine ⟨max 1 n,Nat.le_max_left _ _,?_⟩
    intro p lo d pd x b m
    apply Classical.byContradiction
    intro fail
    exact bound ⟨⟨p,d,x,b,Nat.le_trans (Nat.le_max_left _ _) lo,pd,m,fail⟩,
      Nat.le_trans (Nat.le_max_right _ _) lo,b.isLt⟩
  obtain ⟨s,often⟩ := pigeon Failure.p (fun t => t.b.val) c unbounded
  let get := fun n => Classical.choose (often n)
  have pick (n : Nat) : n ≤ (get n).p ∧ (get n).b.val = s := Classical.choose_spec (often n)
  let seq := Nat.rec (motive := fun _ => Failure A R) (get 1) (fun _ t => get (t.d+1))
  have step (i : Nat) : (seq i).d < (seq (i+1)).p := (pick ((seq i).d+1)).1
  have inc := climb (fun i => (seq i).p) (fun i => Nat.lt_of_le_of_lt (seq i).pd (step i))
  have gap (i j : Nat) (e : i < j) : (seq i).d < (seq j).p := by
    by_cases h : j = i+1
    · subst j; exact step i
    exact Nat.lt_trans (step i) (inc (i+1) j (by omega))
  have color (i : Nat) : (seq i).b.val = s := by
    cases i with
    | zero => exact (pick 1).2
    | succ i => exact (pick ((seq i).d+1)).2
  obtain ⟨i,j,e,r⟩ := matchPair (fun i => (seq i).p) (fun i => (seq i).d)
    (fun i => (seq i).x) (fun i => (seq i).pos) (fun i => (seq i).pd) gap
  have m := preserve _ _ (Nat.le_trans (seq i).pos (seq i).pd)
    (Nat.le_of_lt (gap i j e)) _ _ (seq j).mem
  rw [show (seq j).b = (seq i).b from Fin.ext ((color j).trans (color i).symm)] at m
  exact (seq i).fails ⟨_,m,r⟩

#print axioms badIntervals
end Direct.Selection
