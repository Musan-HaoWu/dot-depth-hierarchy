import V7RowSound
namespace Direct.Limits
open Shape Tower Cost Order Direct.Insert
set_option autoImplicit false
variable {M X Y : Type} [TCS178.Sem M] [TCS178.Sem X] [TCS178.Sem Y] {B : Limits}
  {N : Params} {α : X → M}

abbrev visible (B : Limits) (f : Nat → Bag M B.h) := Levels.mask (B := B) (low B.h) f

omit [TCS178.Sem M] in
theorem ready_iff {f : Nat → Bag M B.h} {cs} :
    Ready B.h N (visible B f) cs ↔ Jobs N f cs := by
  constructor
  · intro a t m
    obtain ⟨i,s,_,d,⟨_,r⟩,b⟩ := a _ m
    exact ⟨i,s,d,r,b⟩
  · intro a t m
    obtain ⟨i,s,d,r,b⟩ := a _ m
    exact ⟨i,s,rfl,d,⟨i,r⟩,b⟩

structure RealData (S : Stage B (N 1) α) (O : Order Y M) where
  depth : B.h ≤ O.depth
  limit : ∀ i ∈ low B.h, N i ≤ N 1
  points : ∃ pool : List Y, ∀ y, y ∈ pool
  images : ∀ x, ∃ y, O.img y = α x
  insert : ∀ n x b j, Joint S.laws n x b → j ∈ low B.h →
    Within B.h N (TCS178.inc n j) → ∀ t : Concrete M, t.root.grade = j → Sized B.h N t →
    Readable (B.truth S.V (N 1) x j (n j+1)) t →
    ∃ z g m, Joint S.laws m z g ∧ (∀ i ∈ low B.h, m i ≤ N i) ∧
      Rooted B.h (α z) m (visible B g) j t ∧
      (∀ y v, O.img y = α z → O.img v = α x → O.le 0 y v) ∧
      (∀ i ∈ low (j-2), ∀ a, Sized B.h N a → Child (visible B b) i a → Child (visible B g) i a) ∧
      (1 < j → ∀ a, Sized B.h N a → Rooted B.h (α x) n (visible B b) (j-1) a →
        Child (visible B g) (j-1) a)

namespace RealData
variable {S : Stage B (N 1) α} {O : Order Y M}
theorem split {n x b j t} (p : Readable (TCS178.G (data S.laws) n x b j) t) :
    ∃ l m r u : Concrete M, Tree nodeMul l m u ∧ Tree nodeMul u r t ∧
      Readable (b j) l ∧ Readable (b j) r ∧
      Readable (B.truth S.V (N 1) x j (n j+1)) m := by
  obtain ⟨d,⟨a,c,g,⟨v,w,h,ll,qq⟩,rr⟩,rd⟩ := p
  obtain ⟨u,r,e,ru,rt⟩ := rd.product g
  obtain ⟨l,m,f,lt,mt⟩ := ru.product h
  exact ⟨l,m,r,u,f,e,Read.lift (B := B) (i := j) ⟨v,ll,lt⟩,
    Read.lift (B := B) (i := j) ⟨c,rr,rt⟩,w,qq,mt⟩

end RealData
end Direct.Limits
