import DirectDescribe
namespace Direct.Limits.Levels
set_option autoImplicit false
open Shape Tower
variable {M W : Type} [TCS178.Sem M] {B : Limits} (D : Levels B M W)
    {p : Params}

theorem relevant (N : Params) {x : W} {i n k : Nat} {t : Concrete M} {d : Dia M}
    (small : n ≤ N i) (grade : t.root.grade = i) (size : Sized B.h N t)
    (fits : B.fits i n d) (tr : (D.view i).Real k x d) (rd : Read t d) :
    Wide (D.view i) k (allowed (B := B) N i) x t :=
  describe small grade size ⟨d,all_imp _ fits.2 (fun _ w => w.2),tr,rd⟩

/-- Lemma on a common choice for the middle factor. All old labels and
the middle truth set now refer to the concrete finite quotient. -/
theorem middle (table : Tables B M) (c : (D.assemble).Certificate p)
    (δ : M → Nat) (i) (hi : i ∈ low B.h)
    {x : W} {f : Family M} {n : Params}
    (j : D.relation ((D.assemble).bounds p 1) (low B.h) n x f)
    (bd : ∀ a ∈ low B.h, n a ≤ (D.assemble).bounds p a)
    (room : n i+1 ≤ (D.assemble).bounds p i)
    (t : Concrete M) (gr : t.root.grade = i) (sz : Sized B.h ((D.assemble).bounds p) t)
    (rd : ∃ d, B.fits i (n i+1) d ∧ (D.view i).Real ((D.assemble).bounds p 1) x d ∧ Read t d)
    (lower : ∀ y, (D.view i).le ((D.assemble).bounds p 1) x y →
       δ (D.image y) = δ (D.image x) ∧ ∀ a ∈ low (i-1), (D.view a).le ((D.assemble).bounds p 1) y x) :
    let N := (D.assemble).bounds p
    ∃ z g m, D.relation (N 1) (low B.h) m z g ∧
      (∀ a ∈ low B.h, m a ≤ N a) ∧ Rooted B.h (D.image z) m g i t ∧
      δ (D.image z) = δ (D.image x) ∧
      (∀ a ∈ low (i-2), ∀ v, Sized B.h N v → Child f a v → Child g a v) ∧
      (1 < i → ∀ v, Sized B.h N v → Rooted B.h (D.image x) n f (i-1) v → Child g (i-1) v) := by
  let A := D.assemble
  let N := A.bounds p
  let R := D.reading N (D.image x)
  have eq (y) : R.decode (A.α y) = D.image y := D.decoded N (D.image x) y
  obtain ⟨d,h,rt,read⟩ := rd
  have w := D.relevant N room gr sz h rt read
  have lim (u) (m : u ∈ t.sons) : u.root.grade ≤ B.h := by
    cases t
    rw [Sized,Rose.All] at sz
    have g := sz.2 _ m
    cases u
    rw [Rose.All] at g
    exact g.1.1
  have ih := (low_mem.mp hi).2
  have old (a) (mem : a ∈ low (i-1)) (v) (s : Sized B.h N v) (u : Child f a v) :
      Wide (D.view a) (N 1) (R.allowed a) x v := by
    obtain ⟨lo,up⟩ := low_mem.mp mem
    have q : a ∈ low B.h := low_mem.mpr ⟨lo,by omega⟩
    obtain ⟨e,b,m,r⟩ := u
    obtain ⟨ft,tr⟩ := (D.sound j a q).2 b m
    exact D.relevant N (bd a q) e s ft tr r
  have lowOrder (y) (e : (D.view i).le (N 1) x y) :
      δ (R.decode (A.α y)) = δ (R.decode (A.α x)) ∧
      ∀ a ∈ low (i-1), (D.view a).le (N 1) y x := by
    rw [eq,eq]; exact lower y e
  obtain ⟨z,g,m,jg,bm,root,delta,keep,guard⟩ :=
    oneChoice c R δ i hi x f n t gr lim w lowOrder old (fun big =>
      D.listGuard table c (D.image x) j bd (i-1) (low_mem.mpr ⟨by omega,by omega⟩))
  change Rooted B.h (R.decode (A.α z)) m g i t at root
  change δ (R.decode (A.α z)) = δ (R.decode (A.α x)) at delta
  rw [eq] at root
  rw [eq,eq] at delta
  refine ⟨z,g,m,jg,bm,root,delta,keep,?_⟩
  intro big v s a
  apply guard big v s
  change Rooted B.h (R.decode (A.α x)) n f (i-1) v
  rw [eq]; exact a
#print axioms middle
end Direct.Limits.Levels
