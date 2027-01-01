import DirectIsolated
namespace Direct.Limits.System
open TCS178
set_option autoImplicit false
variable {M W : Type} [Sem M] (S : System M W)

def InFamily (h k : Nat) (F : M → Prop) :=
  ∃ x, ∀ a, F a → S.Img h k x a

def Pure (h k : Nat) (F : M → Prop) :=
  ∀ x a b, S.Img h k x a → S.Img h k x b → (F a ↔ F b)

def Decided (h k : Nat) (F : M → Prop) :=
  ∀ x y, (S.seq k).ord.le h ((S.seq k).eval x) ((S.seq k).eval y) →
    (S.seq k).ord.le h ((S.seq k).eval y) ((S.seq k).eval x) →
    (F (S.image x) ↔ F (S.image y))

variable {h K k : Nat}

theorem pure_iff (F : M → Prop) : S.Pure h k F ↔ S.Decided h k F := by
  constructor
  · intro p x y a b
    exact p _ _ _ ⟨_,(S.seq k).ord.refl _ _,(S.seq k).ord.refl _ _,S.images k x⟩
      ⟨_,a,b,S.images k y⟩
  · rintro e x a b ⟨u,xu,ux,rfl⟩ ⟨v,xv,vx,rfl⟩
    have l := e ((S.seq k).rep u) ((S.seq k).rep v)
    rw [← S.images k,← S.images k,(S.seq k).onto,(S.seq k).onto] at l
    exact l ((S.seq k).ord.trans _ _ _ _ ux xv) ((S.seq k).ord.trans _ _ _ _ vx xu)

theorem criterion (pos : 1 ≤ K) (T : S.Transfers h K) (F : M → Prop) :
    (∃ k, 1 ≤ k ∧ S.Decided h k F) ↔ S.Pure h K F := by
  constructor
  · rintro ⟨k,hk,d⟩ x a b p q
    obtain ⟨y,m⟩ := T k hk x
    exact (S.pure_iff F).mpr d y a b (m a p) (m b q)
  · exact fun q => ⟨K,pos,(S.pure_iff F).mp q⟩

theorem stable (pos : 1 ≤ K) (T : S.Transfers h K) (ge : K ≤ k) :
    S.InFamily h k = S.InFamily h K := by
  funext F
  apply propext
  constructor
  · rintro ⟨x,f⟩
    refine ⟨S.proj K k x,?_⟩
    intro a p
    obtain ⟨u,s,t,e⟩ := f a p
    exact ⟨_,S.le K k pos ge _ _ _ s,S.le K k pos ge _ _ _ t,(S.preserves K k pos ge u).trans e⟩
  · rintro ⟨x,f⟩
    obtain ⟨y,m⟩ := T k (Nat.le_trans pos ge) x
    exact ⟨y,fun a p => m a (f a p)⟩

#print axioms criterion
#print axioms stable
end Direct.Limits.System
