import DirectQuotient
namespace Direct
open Shape
set_option autoImplicit false
variable {L M : Type}

structure Neutral (z : Op L) (P Q : L → Prop) : Prop where
  hit : ∀ a, Q a → ∃ e, P e ∧ z a e a ∧ z e a a
  right : ∀ a b c, z a b c → P b → a = c
  left : ∀ a b c, z a b c → P a → b = c

namespace Neutral
variable {z : Op L} {P Q : L → Prop}
theorem list (h : Neutral z P Q) : Neutral (Zip z) (Every P) (Every Q) where
  hit := by
    intro a
    induction a with
    | nil => exact fun _ => ⟨[],by simp [Every],.nil,.nil⟩
    | cons a l ih =>
      intro q
      rw [Every,List.forall_mem_cons] at q
      obtain ⟨b,p,x,y⟩ := h.hit a q.1
      obtain ⟨s,r,u,v⟩ := ih q.2
      exact ⟨b::s,by rw [Every,List.forall_mem_cons]; exact ⟨p,r⟩,.cons x u,.cons y v⟩
  right := by
    intro _ _ _ e
    induction e with
    | nil => exact fun _ => rfl
    | cons e _ ih =>
      intro q
      rw [Every,List.forall_mem_cons] at q
      rw [h.right _ _ _ e q.1,ih q.2]
  left := by
    intro _ _ _ e
    induction e with
    | nil => exact fun _ => rfl
    | cons e _ ih =>
      intro q
      rw [Every,List.forall_mem_cons] at q
      rw [h.left _ _ _ e q.1,ih q.2]

theorem tree (h : Neutral z P Q) : Neutral (Tree z) (Rose.All P) (Rose.All Q) := by
  constructor
  · intro t
    induction t using Rose.rec (motive_2 := fun cs => Every (Rose.All Q) cs →
       ∃ es, Every (Rose.All P) es ∧ Grove z cs es cs ∧ Grove z es cs cs) with
    | node x cs ih =>
      intro ok
      rw [Rose.All] at ok
      obtain ⟨a,p,r,l⟩ := h.hit _ ok.1
      obtain ⟨es,q,u,v⟩ := ih ok.2
      exact ⟨.node a es,by rw [Rose.All]; exact ⟨p,q⟩,.node r u,.node l v⟩
    | nil => exact ⟨[],by simp [Every],.nil,.nil⟩
    | cons t l ih jh ok =>
      rw [Every,List.forall_mem_cons] at ok
      obtain ⟨u,p,r,s⟩ := ih ok.1
      obtain ⟨a,q,v,w⟩ := jh ok.2
      exact ⟨u::a,by rw [Every,List.forall_mem_cons]; exact ⟨p,q⟩,.cons r v,.cons s w⟩
  · intro a b c e
    induction e using Tree.rec (motive_2 := fun xs ys zs _ => Every (Rose.All P) ys → xs = zs) with
    | node e _ ih =>
      intro p
      rw [Rose.All] at p
      rw [h.right _ _ _ e p.1,ih p.2]
    | nil => exact rfl
    | cons _ _ ih jh p =>
      rw [Every,List.forall_mem_cons] at p
      rw [ih p.1,jh p.2]
  · intro a b c e
    induction e using Tree.rec (motive_2 := fun xs ys zs _ => Every (Rose.All P) xs → ys = zs) with
    | node e _ ih =>
      intro p
      rw [Rose.All] at p
      rw [h.left _ _ _ e p.1,ih p.2]
    | nil => exact rfl
    | cons _ _ ih jh p =>
      rw [Every,List.forall_mem_cons] at p
      rw [ih p.1,jh p.2]
end Neutral

inductive Generated {Z : Type} [TCS178.Sem Z] (p : Z → Prop) : Z → Prop where
  | leaf {z} : p z → Generated p z
  | mul {x y} : Generated p x → Generated p y → Generated p (x*y)

structure UnitInfo (M : Type) [TCS178.Sem M] where
  one : M
  left : ∀ a, one*a = a
  right : ∀ a, a*one = a

variable [TCS178.Sem M]
namespace Limits
variable (B : Limits) (E : UnitInfo M)

theorem neutral (d i n : Nat) :
    Neutral (Letter.mul d) (single E.one d) (B.legal d i n) := by
  induction d generalizing i n with
  | zero => exact ⟨fun _ h => False.elim h,fun _ _ _ e => False.elim e,fun _ _ _ e => False.elim e⟩
  | succ d ih =>
    have step j m := (ih j m).list.tree.list
    constructor
    · intro a p
      rw [legal] at p
      have pick (j) := (step j (a.params j)).hit (a.req j)
        (fun _ k => all_imp _ ((p j).2.2 _ k).2 (fun _ u => u.2))
      let q := fun j => Classical.choose (pick j)
      have spec j := Classical.choose_spec (pick j)
      refine ⟨.mk E.one a.params q,?_,?_,?_⟩
      · rw [single]; exact ⟨rfl,fun j => (spec j).1⟩
      · rw [Letter.mul]; exact ⟨E.right _,rfl,rfl,fun j => (spec j).2.1⟩
      · rw [Letter.mul]; exact ⟨E.left _,rfl,rfl,fun j => (spec j).2.2⟩
    · intro a b c m s
      rw [Letter.mul] at m
      rw [single] at s
      have e := m.1
      rw [s.1,E.right] at e
      have r := funext (fun j => (step j 0).right _ _ _ (m.2.2.2 j) (s.2 j))
      have f := m.2.2.1
      cases a; cases c
      simp only [Letter.image,Letter.params,Letter.req] at e f r
      rw [e,f,r]
    · intro a b c m s
      rw [Letter.mul] at m
      rw [single] at s
      have e := m.1
      rw [s.1,E.left] at e
      have r := funext (fun j => (step j 0).left _ _ _ (m.2.2.2 j) (s.2 j))
      have f := m.2.1.symm.trans m.2.2.1
      cases b; cases c
      simp only [Letter.image,Letter.params,Letter.req] at e f r
      rw [e,f,r]

theorem units (i n : Nat) (f : Bag M B.h) (valid : ∀ t, f.mem t → B.fits i n t) :
    f * B.diag i n E.one = f ∧ B.diag i n E.one * f = f := by
  have h := (B.neutral E B.h i n).list.tree
  have hit (t) (m : f.mem t) := h.hit t (all_imp _ (valid t m).2 (fun _ p => p.2))
  constructor
  · apply Bag.ext
    intro t
    constructor
    · rintro ⟨a,b,g,l,_,r⟩
      rw [← h.right _ _ _ g r]; exact l
    · intro p
      obtain ⟨e,v,z,_⟩ := hit t p
      exact ⟨t,e,z,p,(B.shape _ _ z).2.mpr (valid _ p),v⟩
  · apply Bag.ext
    intro t
    constructor
    · rintro ⟨a,b,g,⟨_,l⟩,r⟩
      rw [← h.left _ _ _ g l]; exact r
    · intro p
      obtain ⟨e,v,_,z⟩ := hit t p
      exact ⟨e,t,z,⟨(B.shape _ _ z).1.mpr (valid _ p),v⟩,p⟩
#print axioms units
end Limits
end Direct
