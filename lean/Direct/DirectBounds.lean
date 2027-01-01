import DirectDiagram
namespace Direct
set_option autoImplicit false
namespace Shape
variable {D : Type} {z : Op D}
theorem sizes {a b c} (l : Zip z a b c) : a.length = c.length ∧ b.length = c.length := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons _ _ ih => simp [ih]

def Keeps (z : Op D) (P : D → Prop) :=
  ∀ {a b c}, z a b c → (P a ↔ P c) ∧ (P b ↔ P c)

theorem both {P Q : D → Prop} (h : Keeps z P) (k : Keeps z Q) :
    Keeps z (fun x => P x ∧ Q x) :=
  fun e => ⟨and_congr (h e).1 (k e).1,and_congr (h e).2 (k e).2⟩

theorem keepsList {P : D → Prop} (h : Keeps z P) : Keeps (Zip z) (Every P) := by
  intro a b c e
  induction e with
  | nil => exact ⟨Iff.rfl,Iff.rfl⟩
  | cons e _ ih =>
    simp only [Every,List.forall_mem_cons] at *
    exact ⟨and_congr (h e).1 ih.1,and_congr (h e).2 ih.2⟩

theorem keepsTree {P : D → Prop} (h : Keeps z P) : Keeps (Tree z) (Rose.All P) := by
  intro a b c e
  cases e with
  | node m l =>
    have step {a b c : List (Rose D)} (r : Zip (Tree z) a b c)
        (ih : ∀ t ∈ a, ∀ u v, Tree z t u v →
            (t.All P ↔ v.All P) ∧ (u.All P ↔ v.All P)) :
        (Every (Rose.All P) a ↔ Every (Rose.All P) c) ∧
        (Every (Rose.All P) b ↔ Every (Rose.All P) c) := by
      induction r with
      | nil => exact ⟨Iff.rfl,Iff.rfl⟩
      | cons e _ k =>
        have head := ih _ List.mem_cons_self _ _ e
        have tail := k (fun _ m => ih _ (List.mem_cons_of_mem _ m))
        simp only [Every,List.forall_mem_cons] at *
        exact ⟨and_congr head.1 tail.1,and_congr head.2 tail.2⟩
    have r := step l.zip (fun _ mem _ _ e => keepsTree h e)
    simp only [Rose.All]
    exact ⟨and_congr (h m).1 r.1,and_congr (h m).2 r.2⟩
termination_by a => sizeOf a
decreasing_by
  have lt := List.sizeOf_lt_of_mem mem
  simp_wf; subst_vars; try simp only [Rose.node.sizeOf_spec]
  omega

def slots : Rose (List D) → Nat
  | .node a l => a.length + (l.map slots).sum

theorem slotsEq {a b c} (e : Tree (Zip z) a b c) : slots a = slots c ∧ slots b = slots c := by
  cases e with
  | node m r =>
    have step {a b c} (l : Zip (Tree (Zip z)) a b c)
        (ih : ∀ t ∈ a, ∀ u v, Tree (Zip z) t u v → slots t = slots v ∧ slots u = slots v) :
        (a.map slots).sum = (c.map slots).sum ∧ (b.map slots).sum = (c.map slots).sum := by
      induction l with
      | nil => exact ⟨rfl,rfl⟩
      | cons w _ k =>
        have head := ih _ List.mem_cons_self _ _ w
        have tail := k (fun _ m => ih _ (List.mem_cons_of_mem _ m))
        simp [head,tail]
    have q := step r.zip (fun _ mem _ _ e => slotsEq e)
    simp only [slots,(sizes m).1,(sizes m).2,q.1,q.2,and_self]
termination_by sizeOf a
decreasing_by
  have lt := List.sizeOf_lt_of_mem mem
  simp_wf; subst_vars; try simp only [Rose.node.sizeOf_spec]
  omega

def bounded (s : Nat) (P : D → Prop) (t : Rose (List D)) :=
  slots t ≤ s ∧ t.All (fun l => 0 < l.length ∧ Every P l)
theorem keepsBounded (s : Nat) {P : D → Prop} (h : Keeps z P) :
    Keeps (Tree (Zip z)) (bounded s P) := by
  apply both
  · intro a b c e; simp only [(slotsEq e).1,(slotsEq e).2,iff_self,and_self]
  · apply keepsTree; apply both
    · intro a b c e; simp only [(sizes e).1,(sizes e).2,iff_self,and_self]
    · exact keepsList (z := z) (P := P) h
end Shape

open Shape
/-- The two cardinalities are those of the alphabet and the diagram set.
Their enumeration is separate from the same-shape laws. -/
structure Limits where
  h : Nat
  alphabet : Nat → Nat → Nat
  diagrams : Nat → Nat → Nat
  alphabetMono : ∀ i n m, n ≤ m → alphabet i n ≤ alphabet i m

namespace Limits
variable {M : Type} (B : Limits)
def cap (i n : Nat) := (n+1)*B.alphabet i n

def legal : Nat → Nat → Nat → Letter M → Prop
  | 0, _, _, _ => False
  | d+1, i, n, l => ∀ j,
    (if i < j ∧ j ≤ B.h then l.params j ≤ n
     else l.params j = 0 ∧ (l.req j).length = 0) ∧
    (l.req j).length ≤ B.diagrams j (l.params j) ∧
    Every (bounded (B.cap j (l.params j)) (legal d j (l.params j))) (l.req j)

def fits (i n : Nat) : Dia M → Prop := bounded (B.cap i n) (B.legal B.h i n)

variable [TCS178.Sem M]
theorem legalShape (d i n) :
    Keeps (Letter.mul (M := M) d) (B.legal d i n) := by
  induction d generalizing i n with
  | zero => intro a b c e; exact False.elim e
  | succ d ih =>
    intro a b c e
    rw [Letter.mul] at e
    obtain ⟨_,ab,ac,req⟩ := e
    have bc := ab.symm.trans ac
    rw [legal,legal,legal]
    constructor
    · apply forall_congr'
      intro j
      simp only [ac,(sizes (req j)).1]
      apply and_congr Iff.rfl
      exact and_congr Iff.rfl (keepsList (z := Tree (Zip (Letter.mul (M := M) d))) (P := bounded (B.cap j (c.params j)) (B.legal d j (c.params j))) (keepsBounded (z := Letter.mul d) (P := B.legal d j (c.params j)) _ (ih _ _)) (req j)).1
    · apply forall_congr'
      intro j
      simp only [bc,(sizes (req j)).2]
      apply and_congr Iff.rfl
      exact and_congr Iff.rfl (keepsList (z := Tree (Zip (Letter.mul (M := M) d))) (P := bounded (B.cap j (c.params j)) (B.legal d j (c.params j))) (keepsBounded (z := Letter.mul d) (P := B.legal d j (c.params j)) _ (ih _ _)) (req j)).2

theorem shape (i n) : Keeps (prodD (M := M) B.h) (B.fits i n) :=
  keepsBounded (z := Letter.mul (M := M) B.h) (P := B.legal B.h i n) (B.cap i n) (B.legalShape _ _ _)

theorem lift_product (i d) (a b : Bag M B.h) :
    Bag.lift (B.fits i (d+1)) (a*b) ≤
      Bag.lift (B.fits i (d+1)) a * Bag.lift (B.fits i (d+1)) b :=
  Bag.liftMul _ (fun _ _ _ z h => ⟨(B.shape i _ z).1.mpr h,(B.shape i _ z).2.mpr h⟩) a b
end Limits
#print axioms Limits.lift_product
end Direct
