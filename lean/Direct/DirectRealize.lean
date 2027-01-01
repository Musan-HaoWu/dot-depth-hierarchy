import DirectPremises

/-! # Constructing rows from the joint relation

Multiplication and relabelling are read one branch at a time. An
insertion supplies the whole joined tree, including its single guard. -/
namespace Direct.Limits.RealData
open Shape Tower Cost Order Direct.Insert Rows
set_option autoImplicit false
variable {M X Y : Type} [TCS178.Sem M] [TCS178.Sem X] [TCS178.Sem Y] {B : Limits}
  {N : Params} {α : X → M} {S : Stage B (N 1) α} {O : Order Y M}
  (R : RealData S O)

def lang {h} (b : Nat → Bag M h) : Lang M := fun t =>
  t.root.grade ∈ low h ∧ Readable (b t.root.grade) t

def table (S : Stage B (N 1) α) (O : Order Y M) : Table M where
  h := B.h
  N := N
  live s := ∃ x, α x = s
  base s t := ∀ y v, O.img y = s → O.img v = t → O.le 0 y v
  row n s A := Within B.h N n ∧ ∃ x b, Joint S.laws n x b ∧ α x = s ∧ lang b = A

theorem enter {n x b} (h : Joint S.laws n x b) (bd : ∀ i ∈ low B.h, n i ≤ N i) :
    ∃ m, (table S O).row m (α x) (lang b) ∧ ∀ i ∈ low B.h, m i = n i := by
  let r := fun i => decide (i ∉ low B.h)
  let m := TCS178.replaceN r (fun _ => 0) n
  have jr := TCS178.reset r (fun _ => 0) h
  have e (i) (l : i ∈ low B.h) : m i = n i := by simp [m,TCS178.replaceN,r,l]
  refine ⟨m,⟨?_,x,_,jr,rfl,?_⟩,e⟩
  · intro i
    by_cases a : i ∈ low B.h
    · rw [if_pos a,e i a]; exact bd _ a
    · simp [m,TCS178.replaceN,r,a]
  · funext t
    apply propext
    unfold lang
    apply and_congr_right
    intro l
    simp [TCS178.replaceB,r,l]

theorem factors {h} (f g : Nat → Bag M h) :
    Table.Factor (lang f) (lang g) (lang (TCS178.Times f g)) := by
  rintro t ⟨a,d,⟨r,s,l,u,v⟩,rd⟩
  obtain ⟨j,k,z,rr,ss⟩ := rd.product l
  obtain ⟨gj,gk⟩ := sameGrade z
  exact ⟨j,k,z,⟨by rwa [gj],r,by rw [gj]; exact u,rr⟩,by rwa [gk],s,by rw [gk]; exact v,ss⟩

include R in
theorem join {n x b j} (h : Joint S.laws n x b) (bd : Within B.h N (TCS178.inc n j)) :
    (table S O).Join n (α x) (lang b)
      (Readable (B.truth S.V (N 1) x j (n j+1))) j := by
  intro t gr sz mid zs old
  obtain ⟨hj,_,sm⟩ := bd.before
  have jh := (low_mem.mp hj).2
  obtain ⟨z,g,m,jg,size,root,zero,keep,guard⟩ := R.insert n x b j h hj bd t gr sz mid
  obtain ⟨u,entry,eq⟩ := enter (O := O) jg size
  have prior : Ready B.h N (visible B b) zs :=
    ready_iff.mpr (fun a l => ⟨(old a l).1,(old a l).2.1,(old a l).2.2.2⟩)
  refine ⟨u,lang g,by rw [root.2.1];exact entry,fun i l => by rw [eq i l];exact size _ l,
    ?_,fun _ l => (root.2.2.2 _ l).2.1,fun _ => by rw [root.2.1];exact zero,?_⟩
  · intro i
    have e : restrictN B.h j u i = restrictN B.h j m i := by
      unfold restrictN
      by_cases a : i ∈ above B.h j
      · obtain ⟨l,r⟩ := mem_above.mp a
        rw [if_pos a,if_pos a,eq i (low_mem.mpr ⟨by omega,r⟩)]
      rw [if_neg a,if_neg a]
    exact e.symm ▸ root.2.2.1 i
  · have cond : Ready B.h N (visible B g) (attach j t (shield B.h j (α x) n zs) zs) := by
      intro a mem
      rcases parts.mp mem with p|⟨big,rfl⟩|⟨q,l⟩
      · have d := root.2.2.2 a p
        have k : Sized B.h N a := by
          cases t
          rw [Sized,Rose.All] at sz
          exact sz.2 a p
        exact ⟨d.1,k,d.2.2⟩
      · obtain ⟨d,e⟩ := capShield (s := α x) hj prior sm.bound
        exact ⟨show j-1 ∈ low B.h from low_mem.mpr ⟨by omega,by omega⟩,d,guard big _ d e⟩
      · obtain ⟨r,d,e⟩ := prior a q
        have il := (low_mem.mp r).1
        exact ⟨r,d,keep _ (low_mem.mpr ⟨il,by omega⟩) _ d e⟩
    intro a l
    have v := ready_iff.mp cond a l
    exact ⟨v.1,v.2.1,v.1,v.2.2⟩

include R in
theorem build {n x b} (h : Joint S.laws n x b) (bd : Within B.h N n) :
    (table S O).Issued n (α x) (lang b) := by
  induction h with
  | diag n x =>
    refine .constant ⟨x,rfl⟩ ?_
    rintro t ⟨_,d,⟨_,all⟩,rd⟩
    exact constantRead rd all
  | @prod n x y b f _ _ l r =>
    rw [S.laws.hom]
    exact .product (l bd) (r bd) (factors b f)
  | @lift n x b j h ih =>
    apply Table.Issued.raise (ih bd.before.2.2)
    rintro t ⟨a,u⟩
    refine ⟨a,?_⟩
    by_cases e : t.root.grade = j
    · rw [e,TCS178.put,if_pos rfl] at u
      rw [e]
      exact Read.lift (B := B) (i := j) u
    simpa only [TCS178.put,if_neg e] using u
  | @expand n x b j h xx ff ih =>
    have e : TCS178.Times b b = b := funext ff
    have a := factors b b
    rw [e] at a
    refine .insert (ih bd.before.2.2) ((S.laws.hom _ _).symm.trans (congrArg α xx))
      a ?_ ?_ (R.join h bd)
    · intro t ne f
      exact ⟨f.1,by simpa only [TCS178.put,if_neg ne] using f.2⟩
    rintro t eq ⟨p,v⟩
    rw [eq,TCS178.put,if_pos rfl] at v
    obtain ⟨l,m,r,u,f,g,a,d,k⟩ := split v
    have gl := ((sameGrade f).1.trans (sameGrade g).1).trans eq
    have gr := (sameGrade g).2.trans eq
    rw [eq] at p
    exact ⟨l,m,r,u,f,g,⟨by rwa [gl],by rw [gl];exact a⟩,⟨by rwa [gr],by rw [gr];exact d⟩,k⟩

include R in
theorem certified : (table S O).Certified := by
  rintro n _ _ ⟨u,x,b,h,rfl,rfl⟩
  exact ⟨u,R.build h u⟩

theorem target (R : RealData S O) : (table S O).Target O where
  depth := R.depth
  limit := R.limit
  points := R.points
  images := by rintro _ ⟨x,rfl⟩;exact R.images x
  zero _ _ g := g _ _ rfl rfl

include R in
theorem simultaneous {n x b} (h : Joint S.laws n x b) (bd : ∀ i ∈ low B.h, n i ≤ N i) :
    ∃ y, O.Possible (α x) b
      (fun t => t.root.grade ∈ low B.h ∧ Sized B.h N t) y := by
  obtain ⟨_,entry,_⟩ := enter (O := O) h bd
  obtain ⟨y,c,g⟩ := Table.sound R.target R.certified entry
  exact ⟨y,c,fun t z s => g t ⟨z.1,z.2,z.1,s⟩⟩

include R in
theorem finite {n x b} (h : Joint S.laws n x b) (bd : ∀ i ∈ low B.h, n i ≤ N i)
    (t : Concrete M) (sz : Sized B.h N t) (root : Rooted B.h (α x) n (visible B b) 0 t) :
    ∃ y, O.Real y t := by
  obtain ⟨y,im,r⟩ := R.simultaneous h bd
  refine ⟨y,O.atRoot.mpr ⟨im.trans root.2.1.symm,?_⟩⟩
  intro t' m
  obtain ⟨hi,_,_,d,mem,q⟩ := root.2.2.2 t' m
  apply r t' _ ⟨d,mem.2,q⟩
  cases t
  rw [Sized,Rose.All] at sz
  exact ⟨hi,sz.2 t' m⟩

#print axioms simultaneous
#print axioms finite
end Direct.Limits.RealData
