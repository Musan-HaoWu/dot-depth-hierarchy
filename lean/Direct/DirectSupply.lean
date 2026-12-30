import DirectAdmissible
namespace Direct.Limits
open Shape
set_option autoImplicit false
variable {M X : Type} [TCS178.Sem M] [TCS178.Sem X] {B : Limits} {k : Nat} {α : X → M}
structure Stage (B : Limits) (k : Nat) (α : X → M) where
  V : Nat → View X (Letter M)
  laws : B.Slots V k α
  down : ∀ i n x, B.Down i n (B.truth V k x i n)
namespace Stage
variable (S : Stage B k α)

def Offered (_i : Nat) (x : X) (l : Letter M) :=
  l.image = α x ∧
  (∀ j, ∀ t ∈ l.req j, (S.V j).Real k x t) ∧
  ∃ f, Joint S.laws l.params x f ∧
    ∀ j, l.params j ≤ k → ∀ t ∈ l.req j, (f j).mem t

/-- We totalize outside the union of all finite alphabets. Bounded diagrams
only see the first branch. Shape invariance makes the complement stable. -/
def Supply (i : Nat) (x : X) (l : Letter M) :=
  ∀ n, B.legal B.h i n l → S.Offered i x l

theorem const (i : Nat) (x : X) (l : Letter M) (e : single (α x) B.h l) :
    S.Supply i x l := by
  intro n h
  have core : l.image = α x ∧ ∀ j t, t ∈ l.req j →
      t.All (Every (single (α x) B.h)) := by
    generalize B.h = d at e ⊢
    cases d with
    | zero => exact False.elim e
    | succ d =>
      rw [single] at e
      exact ⟨e.1,fun j t m => all_imp t (e.2 j t m)
        (fun _ p a g => single_more _ _ _ (p a g))⟩
  have cover (j) (t) (m : t ∈ l.req j) :
      (B.diag j (l.params j) (α x)).mem t :=
    ⟨(B.nested _ _ h j).2 _ m,core.2 j t m⟩
  exact ⟨core.1,fun j t m => ((data S.laws).diagTrue x j _ _ (cover j t m)).2,
    _,.diag _ _,fun j _ t m => cover j t m⟩

theorem mul (i : Nat) (a b c : Letter M) (m : Letter.mul B.h a b c) (x y)
    (p : S.Supply i x a) (q : S.Supply i y b) : S.Supply i (x*y) c := by
  intro n nc
  obtain ⟨ea,ta,f,jf,hf⟩ := p n ((B.legalShape _ _ _ m).1.mpr nc)
  obtain ⟨eb,tb,g,jg,hg⟩ := q n ((B.legalShape _ _ _ m).2.mpr nc)
  have facts : a.image * b.image = c.image ∧ a.params = b.params ∧ a.params = c.params ∧
      ∀ j, Zip (prodD B.h) (a.req j) (b.req j) (c.req j) := by
    generalize B.h = d at m ⊢
    cases d with
    | zero => exact False.elim m
    | succ d =>
      rw [Letter.mul] at m
      exact ⟨m.1,m.2.1,m.2.2.1,fun j => zipLift (treeLift (zipLift (prod_more d)))
        _ _ _ (m.2.2.2 j)⟩
  obtain ⟨e,ab,ac,t⟩ := facts
  have bc := ab.symm.trans ac
  rw [ac] at jf
  rw [bc] at jg
  refine ⟨by rw [← e,ea,eb,S.laws.hom],?_,_,.prod jf jg,?_⟩
  · intro j d hd
    obtain ⟨u,hu,v,hv,r⟩ := unzip (t j) _ hd
    exact (S.V j).times k (S.laws.mono j) (S.laws.prod j) r x y (ta j u hu) (tb j v hv)
  · intro j le d hd
    obtain ⟨u,hu,v,hv,r⟩ := unzip (t j) _ hd
    exact ⟨u,v,r,hf j (by rw [ac]; exact le) u hu,hg j (by rw [bc]; exact le) v hv⟩

theorem raiseAll {n n' : Params} (js : Grades) {x f} (jf : Joint S.laws n x f)
    (change : ∀ i, n' i = n i ∨ (i ∈ js ∧ n' i = n i + 1)) :
    ∃ g, Joint S.laws n' x g ∧ ∀ i,
      (n' i = n i → g i = f i) ∧
      (n' i = n i + 1 → g i = (data S.laws).lift i (n i) (f i)) := by
  induction js generalizing n f with
  | nil =>
    have e : n' = n := funext (fun i => (change i).resolve_right (by simp))
    subst n'
    exact ⟨f,jf,fun i => ⟨fun _ => rfl,by omega⟩⟩
  | cons j js ih =>
    rcases change j with q|⟨_,q⟩
    · apply ih jf
      intro i
      by_cases eq : i = j
      · subst i; exact .inl q
      · rcases change i with h|⟨mem,h⟩
        · exact .inl h
        · exact .inr ⟨(List.mem_cons.mp mem).resolve_left eq,h⟩
    · obtain ⟨g,jg,eq⟩ := ih (.lift j jf) (by
        intro i
        by_cases e : i = j
        · subst i; left; simp [TCS178.inc,TCS178.put,q]
        · simp only [TCS178.inc,TCS178.put,if_neg e]
          rcases change i with h|⟨mem,h⟩
          · exact .inl h
          · exact .inr ⟨(List.mem_cons.mp mem).resolve_left e,h⟩)
      refine ⟨g,jg,?_⟩
      intro i
      by_cases e : i = j
      · subst i
        have a := (eq j).1 (by simp [q,TCS178.inc,TCS178.put])
        exact ⟨by omega,fun _ => by simpa only [TCS178.put,if_true,TCS178.L] using a⟩
      · simpa only [TCS178.inc,TCS178.put,if_neg e] using eq i

theorem same {i n m : Nat} {a b : Letter M} (h : B.legal B.h i n a)
    (u : B.legal B.h i m b) (e : Letter.cmp id B.h a b)
    (x : X) (p : S.Supply i x b) : S.Offered i x a := by
  obtain ⟨im,old,f,jf,c⟩ := p m u
  have facts : a.image = b.image ∧ a.params = b.params ∧
      ∀ j, Copy (into B.h id) (a.req j) (b.req j) := by
    generalize B.h = d at e ⊢
    cases d with
    | zero => exact False.elim e
    | succ d =>
      rw [Letter.cmp] at e
      refine ⟨e.1,funext (fun i => e.2.1 i),?_⟩
      intro j t ht
      obtain ⟨v,hv,k⟩ := e.2.2 j t ht
      exact ⟨v,hv,into_more _ d k⟩
  obtain ⟨ab,en,cp⟩ := facts
  rw [← en] at jf c
  refine ⟨ab.trans im,?_,f,jf,?_⟩
  · intro j t ht
    obtain ⟨v,hv,r⟩ := cp j t ht
    exact (S.down j (a.params j) x t v ((B.nested _ _ h _).2 _ ht) r
      ⟨by rw [en]; exact (B.nested _ _ u _).2 _ hv,old j v hv⟩).2
  · intro j le t ht
    obtain ⟨v,hv,r⟩ := cp j t ht
    exact jointDown _ S.down jf j t v ((B.nested _ _ h _).2 _ ht) r (c j le v hv)

end Stage
end Direct.Limits
