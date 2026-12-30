import DirectTruncate
import DirectReplace

/-! A two-colour instance of the supply obstruction in Section 4.
Use a full preorder and the parity group.  This example concerns the
abstract joint construction, with no assumptions about word quotients. -/
namespace Direct.Limits.Gap
open Shape
set_option autoImplicit false
set_option maxHeartbeats 1300000

local instance : TCS178.Sem Bool where
  mul := Bool.xor
  assoc a b c := by cases a <;> cases b <;> cases c <;> rfl

def plain (s : Bool) : Letter Bool := .mk s (fun _ => 0) (fun _ => [])
def D (s : Bool) : Dia Bool := .node [plain s] []
def request (r : Nat) : Letter Bool :=
  .mk true (TCS178.put (fun _ => 0) 2 r) (fun i => if i = 2 then [D false] else [])

def V (_i : Nat) : View Bool (Letter Bool) where
  le _ _ _ := True
  sup _ _ _ := True
  refl _ _ := trivial
  trans _ _ _ _ _ _ := trivial
  lower _ _ _ _ _ _ _ := trivial

variable (B : Limits) (k : Nat)

def stage := Stage.model B k (id : Bool → Bool) (fun _ _ => rfl) V
  (fun _ _ _ _ _ _ _ => trivial)

theorem real (hh : B.h = 2) (x s : Bool) : ((stage B k).V 2).Real k x (D s) := by
  let T := stage B k
  have cmp : (T.V 2).le k x s := by
    have eq := Stage.order B k (id : Bool → Bool) (fun _ _ => rfl) V
      (fun _ _ _ _ _ _ _ => trivial) B.h 2
    exact (congrArg (fun r : Nat → Bool → Bool → Prop => r k x s) eq).mpr trivial
  have a : (T.V 2).sup k s (plain s) := T.laws.const _ _ _ (by
    simp [hh,single,plain,Letter.image,Letter.req,Every])
  rw [D,View.Real]
  refine ⟨s,cmp,?_,by simp⟩
  simp only [List.forall_mem_singleton]
  exact ⟨s,⟨(T.V 2).refl k _,(T.V 2).refl k _⟩,a⟩

theorem mul (hh : B.h = 2) (a b : Bool) : prodD B.h (D a) (D b) (D (a*b)) := by
  rw [hh]
  exact .node (.cons ⟨rfl,rfl,rfl,fun _ => .nil⟩ .nil) .nil

theorem truncate (hh : B.h = 2) :
    into B.h (min · 0) (D false) (D false) := by
  rw [hh]
  apply Maps.root _ (by simp)
  intro x hx
  obtain rfl := List.mem_singleton.mp hx
  exact ⟨_,List.mem_singleton_self _,rfl,fun _ => rfl,fun _ _ h => by cases h⟩

variable (hh : B.h = 2) (cap : ∀ r, 1 ≤ B.cap 2 r) (count : ∀ r, 1 ≤ B.diagrams 2 r)
include hh cap

theorem fits (s : Bool) (n : Nat) : B.fits 2 n (D s) := by
  have leg : B.legal B.h 2 n (plain s) := by
    apply construct (low_mem.mpr ⟨by omega,by omega⟩) (by intros; exact ⟨rfl,rfl⟩)
    intro j hj
    have := mem_above.mp hj
    omega
  exact ⟨by simpa [D,slots] using cap n,by simp [D,Rose.All,Every,leg]⟩

theorem diagonal (s : Bool) (n : Nat) : (B.diag 2 n s).mem (D s) :=
  ⟨fits B hh cap s n,by simp [hh,D,Rose.All,Every,single,plain,Letter.image,Letter.req]⟩

include count
theorem legal (r : Nat) : B.legal B.h 1 r (request r) := by
  apply construct (low_mem.mpr ⟨by omega,by omega⟩)
  · intro j out
    have ne : j ≠ 2 := by intro e; exact out (mem_above.mpr ⟨by omega,by omega⟩)
    simp [request,Letter.params,Letter.req,TCS178.put,ne]
  intro j hj
  have := mem_above.mp hj
  have e : j = 2 := by omega
  subst j
  simp [request,Letter.params,Letter.req,TCS178.put,count r,fits B hh cap]

theorem obstruction :
    ((stage B k).V 2).Real k true (D false) ∧
    ¬ ((stage B k).V 1).sup k true (request 0) ∧
    ((stage B k).V 1).sup k true (request 1) := by
  let S := stage B k
  have fix : S.Fixed := Stage.fixedModel _ _ _ _ _ _
  have ok : 1 ∈ low B.h := low_mem.mpr ⟨by omega,by omega⟩
  refine ⟨real B k hh _ _,?_,?_⟩
  · intro l
    obtain ⟨_,_,f,j,got⟩ := (fix _ ok _ _ (legal B hh cap count 0) true).mp l
    have m := got 2 (Nat.zero_le k) (D false) List.mem_cons_self
    rw [TCS178.zeroCoord j 2 rfl] at m
    have a : (B.diag 2 0 true).mem (D false) := m
    have b := a.2
    simp [hh,D,Rose.All,Every,single,plain,Letter.image] at b
  apply (fix _ ok _ _ (legal B hh cap count 1) true).mpr
  let n : Params := fun _ => 0
  let A := data S.laws
  let f := fun i => A.diag false i (n i)
  have diag0 : TCS178.Joint A n false f := .diag _ _
  have idem (i) : TCS178.Idem (f i) := (A.diagMul false false i 0).symm
  have grow := full S.laws diag0 (by rfl) idem 2
  have j := TCS178.Joint.prod grow.1 (.diag _ true)
  refine ⟨rfl,?_,_,j,?_⟩
  · intro i t m
    simp only [request, Letter.req] at m
    split at m
    · rename_i e; subst i
      obtain rfl := List.mem_singleton.mp m
      exact real B k hh _ _
    · cases m
  intro i _ t m
  simp only [request,Letter.req] at m
  split at m
  · rename_i e; subst i
    obtain rfl := List.mem_singleton.mp m
    let l := Bag.lift (B.fits 2 1) 0 (B.diag 2 0 false)
    let q := B.truth S.V k false 2 1
    have a : l.mem (D false) := ⟨fits B hh cap _ _,_,diagonal B hh cap _ _,truncate B hh⟩
    have b : q.mem (D true) := ⟨fits B hh cap _ _,real B k hh _ _⟩
    change ((l*q*l)*B.diag 2 1 true).mem (D false)
    exact ⟨D true,D true,mul B hh true true,
      ⟨D true,D false,mul B hh true false,
        ⟨D false,D true,mul B hh false true,a,b⟩,a⟩,diagonal B hh cap _ _⟩
  · cases m

/-- No change of witness point can repair the failed zero-bound request. -/
theorem strict :
    ((stage B k).V 2).Real k true (D false) ∧
    (∀ x, ¬ ((stage B k).V 1).Real k x (.node [request 0] [])) ∧
    ((stage B k).V 1).Real k true (.node [request 1] []) := by
  obtain ⟨r,no,yes⟩ := obstruction B k hh cap count
  let S := stage B k
  have fix : S.Fixed := Stage.fixedModel _ _ _ _ _ _
  have ok : 1 ∈ low B.h := low_mem.mpr ⟨by omega,by omega⟩
  refine ⟨r,?_,?_⟩
  · intro x t
    rw [View.Real] at t
    obtain ⟨y,_,slots,_⟩ := t
    obtain ⟨z,_,given⟩ := slots _ List.mem_cons_self
    have e : true = z := ((fix _ ok _ _ (legal B hh cap count 0) z).mp given).1
    subst z
    exact no given
  rw [View.Real]
  refine ⟨true,(S.V 1).refl k _,?_,by simp⟩
  simp only [List.forall_mem_singleton]
  exact ⟨true,⟨(S.V 1).refl k _,(S.V 1).refl k _⟩,yes⟩

#print axioms strict
#print axioms obstruction
end Direct.Limits.Gap
