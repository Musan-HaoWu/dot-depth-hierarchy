import DirectPair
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
  tables : Levels.Tables B M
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
def Solve (S : Stage B (N 1) α) (O : Order Y M) (w : Nat) :=
  ∀ n x b, Joint S.laws n x b → Within B.h N n →
    ∀ cs, Jobs N b cs → total B.h (N 1) n cs 1 < w → O.Done (α x) cs

theorem call {w} (ih : Solve S O w) {n x b} (jb : Joint S.laws n x b)
    (bd : ∀ i ∈ low B.h, n i ≤ N i) (cs)
    (jobs : Ready B.h N (visible B b) cs)
    (lt : total B.h (N 1) n cs 1 < w) : O.Done (α x) cs := by
  let r := fun i => decide (i ∉ low B.h)
  let n' := TCS178.replaceN r (fun _ => 0) n
  have jr := TCS178.reset r (fun _ => 0) jb
  have good : Within B.h N n' := by
    intro i
    by_cases a : i ∈ low B.h
    · simpa [n',TCS178.replaceN,r,a] using bd i a
    · simp [n',TCS178.replaceN,r,a]
  apply ih _ _ _ jr good cs
  · intro t m
    obtain ⟨a,v,_,d,⟨_,p⟩,q⟩ := jobs t m
    exact ⟨a,v,d,by simpa [TCS178.replaceB,r,a] using p,q⟩
  · apply Nat.lt_of_le_of_lt _ lt
    apply mono
    · intro i l u
      simp [TCS178.replaceN,r,low_mem.mpr (And.intro l u)]
    · exact fun _ _ _ => Nat.le_refl _

theorem split {n x b j t} (p : Readable (TCS178.G (data S.laws) n x b j) t) :
    ∃ l m r u : Concrete M, Tree nodeMul l m u ∧ Tree nodeMul u r t ∧
      Readable (b j) (trim (min · (n j)) l) ∧ Readable (b j) (trim (min · (n j)) r) ∧
      Readable (B.truth S.V (N 1) x j (n j+1)) m := by
  obtain ⟨d,⟨a,c,g,⟨v,w,h,ll,qq⟩,rr⟩,rd⟩ := p
  obtain ⟨u,r,e,ru,rt⟩ := rd.product g
  obtain ⟨l,m,f,lt,mt⟩ := ru.product h
  exact ⟨l,m,r,u,f,e,Read.lift (B := B) (i := j) ⟨v,ll,lt⟩,
    Read.lift (B := B) (i := j) ⟨c,rr,rt⟩,w,qq,mt⟩

variable (R : RealData S O)
include R in
/-- Build exactly the readable variants of the old children. Only their
ordered positions and grades are fixed. Every old diagram is allowed. -/
theorem oldVariants {n x b} (jb : Joint S.laws n x b) (cs : List (Concrete M)) :
    ∃ zs : List (Concrete M), ∀ t, t ∈ zs ↔
      Variant cs t ∧ t.root.grade ∈ low B.h ∧ Readable (b t.root.grade) t := by
  classical
  let wants := fun t : Concrete M =>
    Variant cs t ∧ t.root.grade ∈ low B.h ∧ Readable (b t.root.grade) t
  obtain ⟨ps,good⟩ := Variant.family (fun s t => Variant.skeleton t = s ∧ wants t)
      (cs.map Variant.skeleton) (by
    intro s _
    by_cases hi : s.root ∈ low B.h
    · obtain ⟨ds,_,all⟩ := R.tables _ hi (n s.root)
      obtain ⟨a,mem⟩ := Variant.readings s ds
      refine ⟨a,?_⟩
      rintro t ⟨e,_,_,d,p,q⟩
      have g : t.root.grade = s.root := by rw [← e,Variant.root]
      apply mem _ e
      rw [g] at p
      exact ⟨d,all _ (true_label _ jb _ _ p).1,q⟩
    · refine ⟨[],?_⟩
      rintro t ⟨e,_,m,_⟩
      exact False.elim (hi (by rw [← e,Variant.root]; exact m)))
  refine ⟨ps.filter (fun t => decide (wants t)),?_⟩
  intro t
  rw [List.mem_filter,decide_eq_true_eq]
  exact ⟨And.right,fun h => ⟨good _ (Variant.position h.1) _ ⟨rfl,h⟩,h⟩⟩

include R in
theorem oldList {n x b j cs w} (ih : Solve S O w) (jb : Joint S.laws n x b)
    (bd : Within B.h N (TCS178.inc n j))
    (p : Jobs N (TCS178.put b j (TCS178.G (data S.laws) n x b j)) cs)
    (le : total B.h (N 1) (TCS178.inc n j) cs 1 ≤ w) :
    ∃ zs, Ready B.h N (visible B b) zs ∧ O.Done (α x) zs ∧
      (∀ i, peak B.h (N 1) zs i ≤ peak B.h (N 1) cs i) ∧
      ∀ y, Roots O (α x) zs y → O.Possible (α x) b (Variant cs) y := by
  obtain ⟨hj,_,old⟩ := bd.before
  obtain ⟨zs,eq⟩ := R.oldVariants jb cs
  have g (t) (m : t ∈ zs) := (eq t).mp m
  have q : Jobs N b zs := fun t m =>
    ⟨(p.variant (g _ m).1).1,(p.variant (g _ m).1).2.1,(g _ m).2.2⟩
  have less := p.peaks (fun _ m => (g _ m).1)
  have lt := decreaseOld R.limit hj old.bound less
  exact ⟨zs,ready_iff.mpr q,ih _ _ _ jb old zs q (Nat.lt_of_lt_of_le lt le),less,
    fun y r => ⟨r.1,fun _ v s => r.2 _ ((eq _).mpr ⟨v,(p.variant v).1,s⟩)⟩⟩
end RealData
end Direct.Limits
