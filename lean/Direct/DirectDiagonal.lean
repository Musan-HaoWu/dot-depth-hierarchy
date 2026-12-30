import DirectBounds
namespace Direct
set_option autoImplicit false
namespace Shape
variable {D : Type} {z : Op D} {p q r : D → Prop}

def Exact (z : Op D) (p q r : D → Prop) :=
  (∀ a b c, z a b c → p a → q b → r c) ∧
  (∀ c, r c → ∃ a b, z a b c ∧ p a ∧ q b)

theorem exactList (e : Exact z p q r) :
    Exact (Zip z) (Every p) (Every q) (Every r) := by
  refine ⟨?_,fun l h => collect p q l (fun t ht => e.2 t (h t ht))⟩
  intro a b c t ha hb w hw
  obtain ⟨u,hu,v,hv,k⟩ := unzip t w hw
  exact e.1 u v w k (ha u hu) (hb v hv)

theorem exactTree (e : Exact z p q r) : Exact (Tree z) (Rose.All p) (Rose.All q) (Rose.All r) := by
  constructor
  · intro a b c
    induction c using Rose.rec (motive_2 := fun cs =>
      ∀ as' bs, Grove z as' bs cs → Every (Rose.All p) as' → Every (Rose.All q) bs →
      Every (Rose.All r) cs) generalizing a b with
    | node t ts ih =>
      intro h ha hb
      cases h with
      | node s l =>
        rw [Rose.All] at ha hb ⊢
        exact ⟨e.1 _ _ _ s ha.1 hb.1,ih _ _ l ha.2 hb.2⟩
    | nil => exact fun a m => by simp at m
    | cons t ts it il =>
      rename_i as' bs h ha hb
      cases h with
      | cons x y =>
        simp only [Every,List.forall_mem_cons] at ha hb ⊢
        exact ⟨it _ _ x ha.1 hb.1,il _ _ y ha.2 hb.2⟩
  · intro c
    induction c using Rose.rec (motive_2 := fun cs => Every (Rose.All r) cs →
      ∃ as' bs, Grove z as' bs cs ∧ Every (Rose.All p) as' ∧ Every (Rose.All q) bs) with
    | node t ts ih =>
      intro ht
      rw [Rose.All] at ht
      obtain ⟨x,y,m,a,b⟩ := e.2 t ht.1
      obtain ⟨l,u,s,f,g⟩ := ih ht.2
      exact ⟨_,_,.node m s,by rw [Rose.All]; exact ⟨a,f⟩,by rw [Rose.All]; exact ⟨b,g⟩⟩
    | nil => exact ⟨[],[],.nil,by simp [Every],by simp [Every]⟩
    | cons t ts it il =>
      rename_i h
      simp only [Every,List.forall_mem_cons] at h
      obtain ⟨x,y,m,a,b⟩ := it h.1
      obtain ⟨l,u,s,f,g⟩ := il h.2
      exact ⟨_,_,.cons m s,by simp only [Every,List.forall_mem_cons]; exact ⟨a,f⟩,
        by simp only [Every,List.forall_mem_cons]; exact ⟨b,g⟩⟩
end Shape
open Shape
variable {M : Type} [TCS178.Sem M]
def single (s : M) : Nat → Letter M → Prop
  | 0, _ => False
  | d+1, l => l.image = s ∧ ∀ j, Every (Rose.All (Every (single s d))) (l.req j)

theorem singleMul (a b : M) (d : Nat) :
    Exact (Letter.mul d) (single a d) (single b d) (single (a*b) d) := by
  induction d with
  | zero => exact ⟨fun _ _ _ e => False.elim e,fun _ e => False.elim e⟩
  | succ d ih =>
    have z := exactList (exactTree (exactList ih))
    constructor
    · intro x y t m hx hy
      rw [single] at hx hy ⊢
      rw [Letter.mul] at m
      exact ⟨m.1.symm.trans (by rw [hx.1,hy.1]),
        fun j => z.1 _ _ _ (m.2.2.2 j) (hx.2 j) (hy.2 j)⟩
    · intro t ht
      rw [single] at ht
      have s j := z.2 _ (ht.2 j)
      let l := fun i => Classical.choose (s i)
      let r := fun i => Classical.choose (Classical.choose_spec (s i))
      have f j := Classical.choose_spec (Classical.choose_spec (s j))
      refine ⟨.mk a t.params l,.mk b t.params r,?_,?_,?_⟩
      · rw [Letter.mul]; exact ⟨ht.1.symm,rfl,rfl,fun j => (f j).1⟩
      · rw [single]; exact ⟨rfl,fun j => (f j).2.1⟩
      · rw [single]; exact ⟨rfl,fun j => (f j).2.2⟩

namespace Limits
variable (B : Limits)
def diag (i n : Nat) (s : M) : Bag M B.h :=
  ⟨fun t => B.fits i n t ∧ Rose.All (Every (single s B.h)) t⟩

theorem diagMul (i n : Nat) (a b : M) :
    B.diag i n (a*b) = B.diag i n a * B.diag i n b := by
  have e := exactTree (exactList (singleMul a b B.h))
  apply Bag.ext
  intro t
  constructor
  · rintro ⟨fit,h⟩
    obtain ⟨u,v,m,hu,hv⟩ := e.2 _ h
    exact ⟨u,v,m,⟨(B.shape _ _ m).1.mpr fit,hu⟩,(B.shape _ _ m).2.mpr fit,hv⟩
  · rintro ⟨u,v,m,⟨fu,hu⟩,_,hv⟩
    exact ⟨(B.shape _ _ m).1.mp fu,e.1 _ _ _ m hu hv⟩
end Limits
#print axioms Limits.diagMul
end Direct
