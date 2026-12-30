import V6Gap

/-! # The supply obstruction inside an arbitrary stage

Only the two specified colors and the local comparisons between v and
v*a are used. The semigroups may have other elements, in particular
an extra identity corresponding to the empty word.
-/
namespace Direct.Limits.ParityStage
open Shape
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {M X : Type}

def plain (s : M) : Letter M := .mk s (fun _ => 0) (fun _ => [])
def D (s : M) : Dia M := .node [plain s] []
def request (e o : M) (r : Nat) : Letter M :=
  .mk o (TCS178.put (fun _ => 0) 2 r) (fun i => if i = 2 then [D e] else [])

variable [TCS178.Sem M] [TCS178.Sem X] {B : Limits} {k : Nat} {α : X → M}
    (S : Stage B k α) (fix : S.Fixed) (hh : B.h = 2)
    (cap : ∀ r, 1 ≤ B.cap 2 r) (count : ∀ r, 1 ≤ B.diagrams 2 r)

include hh in
theorem real {x y : X} {s : M} (cmp : (S.V 2).le k x y) (color : α y = s) :
    (S.V 2).Real k x (D s) := by
  subst s
  have a : (S.V 2).sup k y (plain (α y)) := S.laws.const _ _ _ (by
    simp [hh,single,plain,Letter.image,Letter.req,Every])
  rw [D,View.Real]
  refine ⟨y,cmp,?_,by simp⟩
  simp only [List.forall_mem_singleton]
  exact ⟨y,⟨(S.V 2).refl k _,(S.V 2).refl k _⟩,a⟩

include hh in
theorem mul {a b c : M} (prod : a*b = c) : prodD B.h (D a) (D b) (D c) := by
  rw [hh]
  exact .node (.cons ⟨prod,rfl,rfl,fun _ => .nil⟩ .nil) .nil

omit [TCS178.Sem M] in
include hh in
theorem truncate (s : M) : into B.h (min · 0) (D s) (D s) := by
  rw [hh]
  apply Maps.root _ (by simp)
  intro x hx
  obtain rfl := List.mem_singleton.mp hx
  exact ⟨_,List.mem_singleton_self _,rfl,fun _ => rfl,fun _ _ h => by cases h⟩

omit [TCS178.Sem M] in
include hh cap in
theorem fits (s : M) (n : Nat) : B.fits 2 n (D s) := by
  have leg : B.legal B.h 2 n (plain s) := by
    apply construct (low_mem.mpr ⟨by omega,by omega⟩) (by intros; exact ⟨rfl,rfl⟩)
    intro j hj
    have := mem_above.mp hj
    omega
  exact ⟨by simpa [D,slots] using cap n,by simp [D,Rose.All,Every,leg]⟩

omit [TCS178.Sem M] in
include hh cap in
theorem diagonal (s : M) (n : Nat) : (B.diag 2 n s).mem (D s) :=
  ⟨fits hh cap s n,by simp [hh,D,Rose.All,Every,single,plain,Letter.image,Letter.req]⟩

omit [TCS178.Sem M] in
include hh cap count in
theorem legal (e o : M) (r : Nat) : B.legal B.h 1 r (request e o r) := by
  apply construct (low_mem.mpr ⟨by omega,by omega⟩)
  · intro j out
    have ne : j ≠ 2 := by intro eq; exact out (mem_above.mpr ⟨by omega,by omega⟩)
    simp [request,Letter.params,Letter.req,TCS178.put,ne]
  intro j hj
  have := mem_above.mp hj
  have eq : j = 2 := by omega
  subst j
  simp [request,Letter.params,Letter.req,TCS178.put,count r,fits hh cap]

include fix hh cap count

/-- At bound zero no alternative point, even of the same color, can
supply this letter. -/
theorem noZero {e o : M} (ne : e ≠ o) (z : X) :
    ¬ (S.V 1).sup k z (request e o 0) := by
  intro l
  have ok : 1 ∈ low B.h := low_mem.mpr ⟨by omega,by omega⟩
  obtain ⟨im,_,f,j,got⟩ := (fix _ ok _ _ (legal hh cap count e o 0) z).mp l
  change o = α z at im
  have m := got 2 (Nat.zero_le k) (D e) List.mem_cons_self
  rw [TCS178.zeroCoord j 2 rfl] at m
  have a : (B.diag 2 0 (α z)).mem (D e) := m
  have b := a.2
  simp [hh,D,Rose.All,Every,single,plain,Letter.image,Letter.req] at b
  exact ne (b.trans im.symm)

/-- Failure at every anchor follows from failure for every supplier. -/
theorem noRepair {e o : M} (ne : e ≠ o) (x : X) :
    ¬ (S.V 1).Real k x (.node [request e o 0] []) := by
  intro h
  rw [View.Real] at h
  obtain ⟨y,_,slots,_⟩ := h
  obtain ⟨z,_,given⟩ := slots _ List.mem_cons_self
  exact noZero S fix hh cap count ne z given

/-- Full expansion at v, followed by multiplication by the diagonal at a,
places the even singleton in the grade-two label at v*a. -/
theorem obstruction (v a : X) (idem : v*v = v)
    (forward : (S.V 2).le k v (v*a)) (back : (S.V 2).le k (v*a) v)
    (ne : α v ≠ α a) (eo : α v * α a = α a) (oe : α a * α v = α a)
    (oo : α a * α a = α v) :
    (S.V 2).Real k (v*a) (D (α v)) ∧
    ¬ (S.V 1).sup k (v*a) (request (α v) (α a) 0) ∧
    (S.V 1).sup k (v*a) (request (α v) (α a) 1) := by
  have ok : 1 ∈ low B.h := low_mem.mpr ⟨by omega,by omega⟩
  have color : α (v*a) = α a := (S.laws.hom v a).trans eo
  have above := real S hh back rfl
  refine ⟨above,noZero S fix hh cap count ne _,?_⟩
  apply (fix _ ok _ _ (legal hh cap count _ _ 1) (v*a)).mpr
  let n : Params := fun _ => 0
  let A := data S.laws
  let f := fun i => A.diag v i (n i)
  have diag0 : TCS178.Joint A n v f := .diag _ _
  have idf (i) : TCS178.Idem (f i) := by
    have h := (A.diagMul v v i 0).symm
    rw [idem] at h
    exact h
  have grow := full S.laws diag0 idem idf 2
  have j := TCS178.Joint.prod grow.1 (.diag _ a)
  refine ⟨color.symm,?_,_,j,?_⟩
  · intro i t m
    simp only [request,Letter.req] at m
    split at m
    · rename_i e; subst i
      obtain rfl := List.mem_singleton.mp m
      exact above
    · cases m
  intro i _ t m
  simp only [request,Letter.req] at m
  split at m
  · rename_i e; subst i
    obtain rfl := List.mem_singleton.mp m
    let l := Bag.lift (B.fits 2 1) 0 (B.diag 2 0 (α v))
    let q := B.truth S.V k v 2 1
    have left : l.mem (D (α v)) :=
      ⟨fits hh cap _ _,_,diagonal hh cap _ _,truncate hh _⟩
    have mid : q.mem (D (α a)) := ⟨fits hh cap _ _,real S hh forward color⟩
    change ((l*q*l)*B.diag 2 1 (α a)).mem (D (α v))
    exact ⟨D (α a),D (α a),mul hh oo,
      ⟨D (α a),D (α v),mul hh oe,
        ⟨D (α v),D (α a),mul hh eo,left,mid⟩,left⟩,diagonal hh cap _ _⟩
  · cases m

/-- The nonzero request also realizes its singleton diagram, while the
zero request fails for every anchor and every possible supplier. -/
theorem strict (v a : X) (idem : v*v = v)
    (forward : (S.V 2).le k v (v*a)) (back : (S.V 2).le k (v*a) v)
    (ne : α v ≠ α a) (eo : α v * α a = α a) (oe : α a * α v = α a)
    (oo : α a * α a = α v) :
    (S.V 2).Real k (v*a) (D (α v)) ∧
    (∀ x, ¬ (S.V 1).Real k x (.node [request (α v) (α a) 0] [])) ∧
    (S.V 1).Real k (v*a) (.node [request (α v) (α a) 1] []) := by
  obtain ⟨r,_,yes⟩ := obstruction S fix hh cap count v a idem forward back ne eo oe oo
  refine ⟨r,noRepair S fix hh cap count ne,?_⟩
  rw [View.Real]
  refine ⟨v*a,(S.V 1).refl k _,?_,by simp⟩
  simp only [List.forall_mem_singleton]
  exact ⟨v*a,⟨(S.V 1).refl k _,(S.V 1).refl k _⟩,yes⟩

#print axioms strict
#print axioms obstruction
#print axioms noRepair
end Direct.Limits.ParityStage
