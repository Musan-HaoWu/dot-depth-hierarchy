import DirectPremises
namespace Direct.Limits.RealData
open Shape Tower Cost Order Direct.Insert
set_option autoImplicit false
variable {M X Y : Type} [TCS178.Sem M] [TCS178.Sem X] [TCS178.Sem Y] {B : Limits}
  {N : Params} {α : X → M} {S : Stage B (N 1) α} {O : Order Y M}
  (R : RealData S O)

include R in
theorem expansion {n x b j cs w} (ih : Solve S O w) (jb : Joint S.laws n x b)
    (idem : TCS178.Idem x) (ff : ∀ i, TCS178.Idem (b i))
    (bd : Within B.h N (TCS178.inc n j))
    (p : Jobs N (TCS178.put b j (TCS178.G (data S.laws) n x b j)) cs)
    (le : total B.h (N 1) (TCS178.inc n j) cs 1 ≤ w) : O.Done (α x) cs := by
  let P := O.Possible (α x) b (Variant cs)
  obtain ⟨hj,_,small⟩ := bd.before
  obtain ⟨zs,ready,done,peaks,roots⟩ := R.oldList ih jb bd p le
  have hp : ∃ y, P y := by
    obtain ⟨y,g,h⟩ := done
    exact ⟨y,roots y ⟨g,h⟩⟩
  have ss : α x * α x = α x := (S.laws.hom _ _).symm.trans (congrArg α idem)
  have closed : ∀ y z, P y → P z → P (y*z) :=
    O.closed ss ff (fun _ _ _ e v => ⟨.left e v,.right e v⟩)
  let ts := cs.filter (fun t => decide (t.root.grade = j))
  suffices ∃ y, P y ∧ ∀ t ∈ ts, O.Supports y t by
    obtain ⟨y,a,u⟩ := this
    refine ⟨y,a.1,?_⟩
    intro t m
    by_cases e : t.root.grade = j
    · exact u t (List.mem_filter.mpr ⟨m,decide_eq_true e⟩)
    exact a.2 t (.start m) (by simpa only [TCS178.put,if_neg e] using (p t m).2.2)
  have dh := R.depth
  obtain ⟨jl,jh⟩ := low_mem.mp hj
  apply O.assemble P hp closed ts (j-1) (by omega)
  intro t mt
  obtain ⟨mem,eq⟩ := List.mem_filter.mp mt
  have gr := of_decide_eq_true eq
  have lo := (low_mem.mp hj).1
  have read := (p t mem).2.2
  rw [gr,TCS178.put,if_pos rfl] at read
  obtain ⟨l,m,r,u,f,e,lr,rr,mid⟩ := split read
  have va : Variant cs u := .left e (.start mem)
  have vl : Variant cs l := .left f va
  have vm : Variant cs m := .right f va
  have vr : Variant cs r := .right e (.start mem)
  have gl := ((sameGrade f).1.trans (sameGrade e).1).trans gr
  have gm := ((sameGrade f).2.trans (sameGrade e).1).trans gr
  have gR := (sameGrade e).2.trans gr
  refine ⟨by omega,l,m,r,u,f,e,?_,?_⟩
  · intro y a
    exact ⟨O.outer l (min · (n j)) (a.2 _ (.cut _ vl) (by rw [trim_grade,gl]; exact lr)),
      O.outer r (min · (n j)) (a.2 _ (.cut _ vr) (by rw [trim_grade,gR]; exact rr))⟩
  obtain ⟨_,sz,light⟩ := p.variant vm
  obtain ⟨z,g,v,jg,size,root,zero,keep,guard⟩ := R.insert n x b j jb hj bd m gm sz mid
  obtain ⟨y,k,rm,hk,yk⟩ := pair O hj R.limit (light _ gm) peaks ready small.bound
    done sz size root zero keep guard (fun ds tasks lt =>
      call ih jg size ds tasks (Nat.lt_of_lt_of_le lt le))
  exact ⟨y,k,rm,roots k hk,yk⟩

include R in
theorem solve (w : Nat) : Solve S O w := by
  induction w with
  | zero => intro _ _ _ _ _ _ _ lt; omega
  | succ w ih =>
    intro n x b h
    induction h with
    | diag n x =>
      intro _ cs jobs _
      obtain ⟨y,img⟩ := R.images x
      refine ⟨y,img,?_⟩
      intro v m
      obtain ⟨_,_,d,⟨_,all⟩,rd⟩ := jobs _ m
      exact ⟨y,O.refl _ _,O.constant (by rw [img]; exact constantRead rd all)⟩
    | @prod n x y b f _ _ left right =>
      intro bd cs jobs le
      obtain ⟨a,d,e,u,v,r,s⟩ := jobs.product
      have aa := mono B.h (N 1) (i := 1) (n := n) (n' := n)
        (fun _ _ _ => Nat.le_refl _) (fun i _ _ => r i)
      have dd := mono B.h (N 1) (i := 1) (n := n) (n' := n)
        (fun _ _ _ => Nat.le_refl _) (fun i _ _ => s i)
      rw [S.laws.hom]
      exact O.product e (left bd a u (Nat.lt_of_le_of_lt aa le))
        (right bd d v (Nat.lt_of_le_of_lt dd le))
    | @lift n x b j h _ =>
      intro bd cs jobs le
      obtain ⟨hj,_,small⟩ := bd.before
      obtain ⟨ds,q,less,pass⟩ := Jobs.lift (B := B) (j := j) (z := n j) (f := b) O jobs
      have lt := decreaseOld R.limit hj small.bound less
      obtain ⟨y,eq,u⟩ := ih _ _ _ h small ds q (Nat.lt_of_lt_of_le lt (Nat.le_of_lt_succ le))
      exact ⟨y,eq,pass _ u⟩
    | @expand n x b j h xx ff _ =>
      intro bd cs jobs le
      exact R.expansion ih h xx ff bd jobs (Nat.le_of_lt_succ le)

include R in
theorem finite {n x b} (h : Joint S.laws n x b) (bd : ∀ i ∈ low B.h, n i ≤ N i)
    (t : Concrete M) (sz : Sized B.h N t) (root : Rooted B.h (α x) n (visible B b) 0 t) :
    ∃ y, O.Real y t := by
  have jobs : Ready B.h N (visible B b) t.sons := by
    intro u m
    obtain ⟨hi,_,q⟩ := root.2.2.2 u m
    refine ⟨hi,?_,q⟩
    cases t
    rw [Sized,Rose.All] at sz
    exact sz.2 u m
  let w := total B.h (N 1) n t.sons 1
  obtain ⟨y,im,r⟩ := call (R.solve (w+1)) h bd t.sons jobs (Nat.lt_succ_self _)
  exact ⟨y,O.atRoot.mpr ⟨im.trans root.2.1.symm,r⟩⟩

#print axioms finite
end Direct.Limits.RealData
