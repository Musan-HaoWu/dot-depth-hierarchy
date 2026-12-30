import DirectBridge

namespace Direct.Tower
set_option autoImplicit false
variable {X M : Type} {A : Tower X (Letter M)} {p : Params}
abbrev Family (M : Type) := Labels (Letter M)

def Sized (h : Nat) (N : Params) (t : Concrete M) :=
  t.All (fun v => v.grade ≤ h ∧ ∀ j ∈ above h v.grade, v.n j ≤ N j)

def Child (f : Family M) (i : Nat) (t : Concrete M) :=
  t.root.grade = i ∧ ∃ d, f i d ∧ Read t d

def restrictN (h q : Nat) (n : Params) : Params :=
  fun i => if i ∈ above h q then n i else 0

def Rooted (h : Nat) (s : M) (n : Params) (f : Family M) (q : Nat) (t : Concrete M) :=
  t.root.grade = q ∧ t.root.image = s ∧ t.root.n = restrictN h q n ∧
    ∀ u ∈ t.sons, u.root.grade ∈ low h ∧ q ≤ u.root.grade ∧ Child f u.root.grade u

/-- The guard letter lists the members of the old labels. It is chosen
once for the old joint element, independently of the guard's children. -/
def Listed (A : Tower X (Letter M)) (p : Params) (R : A.Reading (A.bounds p))
    (x : X) (f : Family M) (n : Params) (q : Nat) :=
  ∃ l, R.allowed q l ∧ (A.V q).sup (A.bounds p 1) x l ∧
    l.image = R.decode (A.α x) ∧ l.params = restrictN A.h q n ∧
      ∀ i ∈ above A.h q, ∀ d, f i d → d ∈ l.req i

theorem allGuards {R : A.Reading (A.bounds p)} {q : Nat} {x y : X} {f n}
    (l : Listed A p R x f n q)
    (yx : (A.V q).le (A.bounds p 1) y x)
    (old : ∀ t, Sized A.h (A.bounds p) t → Child f q t → Wide (A.V q) (A.bounds p 1) (R.allowed q) x t)
    (t : Concrete M) (size : Sized A.h (A.bounds p) t) (g : Rooted A.h (R.decode (A.α x)) n f q t) :
    Wide (A.V q) (A.bounds p 1) (R.allowed q) y t := by
  cases t with
  | node v cs =>
    rw [Sized,Rose.All] at size
    obtain ⟨l,a,b,c,d,e⟩ := l
    obtain ⟨gr,im,num,children⟩ := g
    change v.grade = q at gr
    refine guardDescription a ⟨im.trans c.symm,num.trans d.symm⟩ yx b ?_
    intro u m
    obtain ⟨hi,lo,read⟩ := children u m
    by_cases eq : u.root.grade = q
    · exact .inl ⟨eq.trans gr.symm,old u (size.2 u m) (eq ▸ read)⟩
    · obtain ⟨_,z,mem,rd⟩ := read
      have h := (low_mem.mp hi).2
      exact .inr ⟨by omega,z,e _ (mem_above.mpr ⟨by omega,h⟩) z mem,rd⟩

/-- The only order facts used here are reversal at smaller grades
and preservation of the grade-zero projection. -/
theorem oneChoice (c : A.Certificate p) (R : A.Reading (A.bounds p))
    (δ : M → Nat) (j : Nat) (hj : j ∈ low A.h)
    (x : X) (f : Family M) (n : Params) (t : Concrete M)
    (grade : t.root.grade = j) (hi : ∀ u ∈ t.sons, u.root.grade ≤ A.h)
    (middle : Wide (A.V j) (A.bounds p 1) (R.allowed j) x t)
    (lower : ∀ y, (A.V j).le (A.bounds p 1) x y →
       δ (R.decode (A.α y)) = δ (R.decode (A.α x)) ∧ ∀ i ∈ low (j-1), (A.V i).le (A.bounds p 1) y x)
    (old : ∀ i ∈ low (j-1), ∀ t, Sized A.h (A.bounds p) t → Child f i t →
       Wide (A.V i) (A.bounds p 1) (R.allowed i) x t)
    (list : 1 < j → Listed A p R x f n (j-1)) :
    ∃ z g m, A.joint (A.bounds p 1) (low A.h) m z g ∧
      (∀ i ∈ low A.h, m i ≤ A.bounds p i) ∧ Rooted A.h (R.decode (A.α z)) m g j t ∧
      δ (R.decode (A.α z)) = δ (R.decode (A.α x)) ∧
      (∀ i ∈ low (j-2), ∀ a, Sized A.h (A.bounds p) a → Child f i a → Child g i a) ∧
      (1 < j → ∀ a, Sized A.h (A.bounds p) a → Rooted A.h (R.decode (A.α x)) n f (j-1) a → Child g (j-1) a) := by
  cases t with
  | node v cs =>
    change v.grade = j at grade
    obtain ⟨y,l,xy,s,ok,rep,kids⟩ := chooseRoot middle
    obtain ⟨z,g,jg,im,req,add⟩ := witness c R j hj y l ok s
    obtain ⟨delt,rev⟩ := lower y xy
    obtain ⟨lo,top⟩ := low_mem.mp hj
    obtain ⟨pos,bound⟩ := c.1 j hj
    have pk := Nat.le_trans (Nat.le_of_lt (A.large _ pos).1)
      (Nat.le_trans (A.large _ pos).2 (antitone c 1 j (by omega) lo top))
    obtain ⟨image,_,⟨bd,_⟩,_⟩ := R.input j hj _ pos _ _ ok (R.earlier _ hj _ _ pos pk _ _ s)
      (fun i h => by
        obtain ⟨lt,ih⟩ := mem_above.mp h
        exact Nat.le_trans (antitone c (j+1) i (by omega) lt ih) (bound (by omega)))
    refine ⟨z,g,_,jg,?_,?_,by rw [im,← image]; exact delt,?_,?_⟩
    · intro i h
      unfold fill
      split
      · exact Nat.le_refl _
      · have e := bd i
        rwa [if_pos (mem_above.mpr ⟨by omega,(low_mem.mp h).2⟩)] at e
    · refine ⟨grade,rep.1.trans im.symm,rep.2.trans ?_,?_⟩
      · funext i
        unfold restrictN fill
        have e := bd i
        by_cases a : i ∈ above A.h j
        · rw [if_pos a,if_neg (Nat.not_le.mpr (mem_above.mp a).1)]
        · rw [if_neg a] at e ⊢
          exact e
      intro u m
      have h := hi u m
      rcases kids u m with ⟨eq,w⟩|⟨lt,e,a,b⟩
      · have eq' := eq.trans grade
        exact ⟨eq' ▸ hj,by omega,rfl,by rw [eq']; exact add j (low_mem.mpr ⟨lo,by omega⟩) u w⟩
      · exact ⟨low_mem.mpr ⟨by omega,h⟩,by omega,rfl,e,req _ (mem_above.mpr ⟨by omega,h⟩) _ a,b⟩
    · intro i m a sa b
      obtain ⟨il,iu⟩ := low_mem.mp m
      have h : i ∈ low (j-1) := low_mem.mpr ⟨il,by omega⟩
      obtain ⟨d,od,r,rd⟩ := old i h a sa b
      exact ⟨b.1,add _ (low_mem.mpr ⟨il,by omega⟩) a ⟨_,od,(A.V i).reanchor (rev i h) r,rd⟩⟩
    · intro big a sa b
      have h : j-1 ∈ low (j-1) := low_mem.mpr ⟨by omega,by omega⟩
      exact ⟨b.1,add _ (low_mem.mpr ⟨by omega,by omega⟩) a
        (allGuards (list big) (rev _ h) (old _ h) a sa b)⟩

#print axioms oneChoice
end Direct.Tower
