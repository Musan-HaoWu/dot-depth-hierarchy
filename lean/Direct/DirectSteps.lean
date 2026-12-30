import DirectJobs
namespace Direct
open Shape Tower Cost Order
set_option autoImplicit false
variable {M X Y : Type}

theorem constantRead {t : Concrete M} {d s n} (r : Read t d)
    (z : d.All (Every (single s n))) : t.All (fun v => v.image = s) := by
  cases t with
  | node v cs =>
    rw [Read] at r
    obtain ⟨a,p,l,m,rep,kids⟩ := r
    have all := p.all z
    have u : single s n l := by
      cases a
      rw [Rose.All] at all
      exact all.1 l m
    cases n with
    | zero => exact False.elim u
    | succ n =>
      rw [single] at u
      rw [Rose.All]
      refine ⟨rep.1.trans u.1,?_⟩
      intro w h
      rcases kids _ h with ⟨_,q⟩|⟨_,d,f,q⟩
      · exact constantRead q all
      · exact constantRead q (u.2 _ d f)
termination_by sizeOf t
decreasing_by
  all_goals
    have lt := List.sizeOf_lt_of_mem h
    simp_wf; subst_vars; try simp only [Rose.node.sizeOf_spec]
    omega

variable [TCS178.Sem Y] [TCS178.Sem M] (O : Order Y M)
theorem Order.constant {y : Y} {t : Concrete M} (p : t.All (fun v => v.image = O.img y)) :
    O.Real y t := by
  cases t with
  | node a cs =>
    rw [Rose.All] at p
    rw [Order.Real]
    exact ⟨p.1.symm,fun _ m => ⟨y,O.refl _ _,Order.constant (p.2 _ m)⟩⟩
termination_by sizeOf t
decreasing_by
  have lt := List.sizeOf_lt_of_mem m
  simp_wf; subst_vars; try simp only [Rose.node.sizeOf_spec]
  omega

variable {h : Nat} {N : Params} {n : Params} {cs : List (Concrete M)}

theorem Jobs.product {f g : Nat → Bag M h} (p : Jobs N (TCS178.Times f g) cs) :
    ∃ a b, Zip (Tree nodeMul) a b cs ∧ Jobs N f a ∧ Jobs N g b ∧
      (∀ i, peak h (N 1) a i ≤ peak h (N 1) cs i) ∧ ∀ i, peak h (N 1) b i ≤ peak h (N 1) cs i := by
  let Q := fun (f : Nat → Bag M h) (t : Concrete M) => Variant cs t ∧ Readable (f t.root.grade) t
  obtain ⟨a,b,e,aa,bb⟩ := collect (z := Tree nodeMul) (Q f) (Q g) cs (fun t m => by
    obtain ⟨_,_,d,⟨r,s,l,u,v⟩,rd⟩ := p t m
    obtain ⟨j,k,z,rr,ss⟩ := rd.product l
    obtain ⟨gj,gk⟩ := sameGrade z
    exact ⟨j,k,z,⟨.left z (.start m),r,by rw [gj]; exact u,rr⟩,
      .right z (.start m),s,by rw [gk]; exact v,ss⟩)
  have useQ (f) (a) (ok : ∀ t ∈ a, Q f t) : Jobs N f a :=
    fun _ m => ⟨(p.variant (ok _ m).1).1,(p.variant (ok _ m).1).2.1,(ok _ m).2⟩
  exact ⟨a,b,e,useQ f a aa,useQ g b bb,p.peaks (fun _ m => (aa _ m).1),
    p.peaks (fun _ m => (bb _ m).1)⟩

theorem Order.product {a b : List (Concrete M)} {s t}
    (e : Zip (Tree nodeMul) a b cs) (p : O.Done s a) (q : O.Done t b) :
    O.Done (s*t) cs := by
  obtain ⟨x,sx,f⟩ := p
  obtain ⟨y,ty,g⟩ := q
  refine ⟨x*y,by rw [O.mul,sx,ty],?_⟩
  intro u mu
  obtain ⟨v,hv,w,hw,l⟩ := unzip e _ mu
  exact O.supportedMul l (f _ hv) (g _ hw)

def Within (h : Nat) (N n : Params) :=
  ∀ i, if i ∈ low h then n i ≤ N i else n i = 0

theorem Within.before {j} (a : Within h N (TCS178.inc n j)) :
    j ∈ low h ∧ n j+1 ≤ N j ∧ Within h N n := by
  have b := a j
  simp only [TCS178.inc,TCS178.put,if_true] at b
  by_cases m : j ∈ low h
  · rw [if_pos m] at b
    refine ⟨m,b,?_⟩
    intro i
    by_cases e : i = j
    · subst i; rw [if_pos m]; omega
    · simpa only [TCS178.inc,TCS178.put,if_neg e] using a i
  · rw [if_neg m] at b; omega

theorem Within.bound (p : Within h N n) : ∀ i ∈ low h, n i ≤ N i :=
  fun i m => (if_pos m).mp (p i)

omit [TCS178.Sem M] in
theorem decreaseOld (limit : ∀ i ∈ low h, N i ≤ N 1) {j} (m : j ∈ low h)
    (bd : ∀ i ∈ low h, n i ≤ N i) {ds : List (Concrete M)}
    (sm : ∀ i, peak h (N 1) ds i ≤ peak h (N 1) cs i) :
    total h (N 1) n ds 1 < total h (N 1) (TCS178.inc n j) cs 1 := by
  obtain ⟨lo,hi⟩ := low_mem.mp m
  apply drop _ _ lo hi
  · apply reduce _ _ hi
    · simp [TCS178.inc,TCS178.put]
    · intro i l _
      simp [TCS178.inc,TCS178.put,show i ≠ j by omega]
    · exact fun i _ _ => sm i
  · intro i il iu
    have u : i ∈ low h := low_mem.mpr ⟨il,by omega⟩
    exact Nat.le_trans (bd _ u) (limit _ u)
  · exact fun i _ _ => sm i

theorem Jobs.lift {B : Limits} {f : Nat → Bag M B.h} {j z}
    (p : Jobs N (TCS178.put f j (Bag.lift (B.fits j (z+1)) z (f j))) cs) :
    ∃ ds, Jobs N f ds ∧ (∀ i, peak B.h (N 1) ds i ≤ peak B.h (N 1) cs i) ∧
      ∀ y, (∀ t ∈ ds, O.Supports y t) → ∀ t ∈ cs, O.Supports y t := by
  let cut := fun t : Concrete M => if t.root.grade = j then trim (min · z) t else t
  have v (t) (m : t ∈ cs) : Variant cs (cut t) := by
    unfold cut; split
    · exact .cut _ (.start m)
    · exact .start m
  refine ⟨cs.map cut,?_,p.peaks (fun t m => by
    obtain ⟨_,u,rfl⟩ := List.mem_map.mp m
    exact v _ u),?_⟩
  · intro t m
    obtain ⟨a,u,rfl⟩ := List.mem_map.mp m
    obtain ⟨g,s,_⟩ := p.variant (v a u)
    refine ⟨g,s,?_⟩
    have r := (p a u).2.2
    unfold cut
    split
    next e =>
      rw [trim_grade,e]
      rw [e,TCS178.put,if_pos rfl] at r
      exact Read.lift r
    next e => simpa only [TCS178.put,if_neg e] using r
  · intro y r t m
    have u := r (cut t) (List.mem_map.mpr ⟨t,m,rfl⟩)
    unfold cut at u
    split at u
    · exact O.outer _ _ u
    · exact u
end Direct
