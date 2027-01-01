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

/-- Reusing an old family at any larger allowance preserves the
entire family, including requests at all other grades. -/
theorem raiseOne {n : Params} {x f} (jf : Joint S.laws n x f) (j w : Nat)
    (le : n j ≤ w) :
    ∃ g, Joint S.laws (TCS178.put n j w) x g ∧ TCS178.Below f g := by
  induction le with
  | refl =>
    have e : TCS178.put n j (n j) = n := by
      funext i
      by_cases h : i = j <;> simp [TCS178.put,h]
    rw [e]
    exact ⟨_,jf,fun _ => TCS178.OrdSem.refl _⟩
  | @step a _ ih =>
    obtain ⟨g,jg,keep⟩ := ih
    have e : TCS178.inc (TCS178.put n j a) j = TCS178.put n j (a+1) := by
      funext i
      by_cases h : i = j <;> simp [TCS178.inc,TCS178.put,h]
    have up := TCS178.Joint.lift j jg
    rw [e] at up
    refine ⟨_,up,fun i => ?_⟩
    by_cases ij : i = j
    · subst i
      rw [TCS178.put,if_pos rfl]
      intro t ht
      have got := keep j t ht
      have fit := (true_label _ jg j _ got).1
      exact ⟨fitsMono B.alphabetMono _ _ _ _ (Nat.le_succ _) fit,t,got,fixDia fit⟩
    · simpa only [TCS178.put,if_neg ij] using keep i

theorem raiseAll {n n' : Params} (js : Grades) {x f} (jf : Joint S.laws n x f)
    (le : ∀ i, n i ≤ n' i) (change : ∀ i, n' i ≠ n i → i ∈ js) :
    ∃ g, Joint S.laws n' x g ∧ TCS178.Below f g := by
  induction js generalizing n f with
  | nil =>
    have e : n' = n := funext (fun i => Classical.byContradiction
      (fun p => List.not_mem_nil (change i p)))
    subst n'
    exact ⟨_,jf,fun _ => TCS178.OrdSem.refl _⟩
  | cons j js ih =>
    obtain ⟨g,jg,fg⟩ := S.raiseOne jf j _ (le j)
    obtain ⟨v,jv,gv⟩ := ih jg (by
      intro i
      by_cases e : i = j
      · simp [TCS178.put,e]
      · simpa only [TCS178.put,if_neg e] using le i) (by
        intro i diff
        by_cases e : i = j
        · simp [TCS178.put,e] at diff
        · rw [TCS178.put,if_neg e] at diff
          exact (List.mem_cons.mp (change i diff)).resolve_left e)
    exact ⟨_,jv,fun i => TCS178.OrdSem.trans (fg i) (gv i)⟩

theorem same {i n m : Nat} {a b : Letter M} (h : B.legal B.h i n a)
    (u : B.legal B.h i m b) (e : Letter.cmp B.h a b)
    (x : X) (p : S.Supply i x b) : S.Offered i x a := by
  obtain ⟨im,old,f,jf,c⟩ := p m u
  have facts : a.image = b.image ∧ (∀ j, b.params j ≤ a.params j) ∧
      ∀ j, Copy (into B.h) (a.req j) (b.req j) := by
    generalize B.h = d at e ⊢
    cases d with
    | zero => exact False.elim e
    | succ d =>
      rw [Letter.cmp] at e
      refine ⟨e.1,e.2.1,?_⟩
      intro j t ht
      obtain ⟨v,hv,k⟩ := e.2.2 j t ht
      exact ⟨v,hv,into_more d k⟩
  obtain ⟨ab,en,cp⟩ := facts
  obtain ⟨g,jg,keep⟩ := S.raiseAll (above B.h i) jf en (by
    intro j ne
    apply mem_above.mpr
    have lt := Nat.lt_of_le_of_ne (en j) (Ne.symm ne)
    generalize eq : B.h = d at h ⊢
    cases d with
    | zero => exact False.elim h
    | succ d =>
      rw [legal] at h
      have f := (h j).1
      split at f <;> omega)
  refine ⟨ab.trans im,?_,g,jg,?_⟩
  · intro j t ht
    obtain ⟨v,hv,r⟩ := cp j t ht
    have fit := fitsMono B.alphabetMono _ _ _ _ (en j) ((B.nested _ _ u _).2 _ hv)
    exact (S.down j (a.params j) x t v ((B.nested _ _ h _).2 _ ht) r ⟨fit,old j v hv⟩).2
  · intro j le t ht
    obtain ⟨v,hv,r⟩ := cp j t ht
    exact jointDown _ S.down jg j t v ((B.nested _ _ h _).2 _ ht) r
      (keep j _ (c j (Nat.le_trans (en j) le) v hv))

end Stage
end Direct.Limits
