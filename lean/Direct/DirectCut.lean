import DirectProject
import V7Interleave
namespace Direct
open Shape
set_option autoImplicit false
namespace Shape
variable {D : Type} {z w : Op D} {P : D → Prop}

theorem restrictList (s : ∀ x y t, z x y t → P t → w x y t)
    (x y t) (e : Zip z x y t) (p : Every P t) : Zip w x y t := by
  induction e with
  | nil => exact .nil
  | cons m _ ih =>
    exact .cons (s _ _ _ m (p _ List.mem_cons_self))
      (ih (fun _ g => p _ (List.mem_cons_of_mem _ g)))

theorem restrictTree (s : ∀ x y t, z x y t → P t → w x y t)
    (x y t) (e : Tree z x y t) (p : Rose.All P t) : Tree w x y t := by
  cases e with
  | node m l =>
    rw [Rose.All] at p
    have aux {a b c} (r : Zip (Tree z) a b c) (h : Every (Rose.All P) c)
        (f : ∀ d ∈ c, ∀ u v, Tree z u v d → d.All P → Tree w u v d) : Grove w a b c := by
      induction r with
      | nil => exact .nil
      | cons m _ ih =>
        exact .cons (f _ List.mem_cons_self _ _ m (h _ List.mem_cons_self)) (ih
          (fun _ n => h _ (List.mem_cons_of_mem _ n)) (fun _ n => f _ (List.mem_cons_of_mem _ n)))
    exact .node (s _ _ _ m p.1) (aux l.zip p.2
      (fun _ mem _ _ m g => restrictTree s _ _ _ m g))
termination_by sizeOf t
decreasing_by
  have lt := List.sizeOf_lt_of_mem mem
  simp_wf; subst_vars; try simp only [Rose.node.sizeOf_spec]
  omega
end Shape

theorem all_both {L : Type} {P Q R : L → Prop} (t : Rose L)
    (h : t.All P) (g : t.All Q) (f : ∀ l, P l → Q l → R l) : t.All R := by
  cases t with
  | node a ts =>
    rw [Rose.All] at h g ⊢
    exact ⟨f a h.1 g.1,fun u hu => all_both u (h.2 u hu) (g.2 u hu) f⟩
termination_by sizeOf t
decreasing_by
  have lt := List.sizeOf_lt_of_mem hu
  simp_wf; subst_vars; try simp only [Rose.node.sizeOf_spec]
  omega

namespace Limits
variable {M X Y A : Type} [TCS178.Sem M] [TCS178.Sem X] [TCS178.Sem Y]
  {B : Limits} {m k : Nat} {α : X → M} {β : Y → M}

theorem reduce (h d : Nat) : ∀ i n a b (c : Letter M),
    Letter.mul h a b c → B.legal d i n c → Letter.mul d a b c := by
  induction d generalizing h with
  | zero => exact fun _ _ _ _ _ _ e => False.elim e
  | succ d ih =>
    intro i n a b c t p
    cases h with
    | zero => exact False.elim t
    | succ h =>
      rw [legal] at p
      rw [Letter.mul] at t ⊢
      refine ⟨t.1,t.2.1,t.2.2.1,?_⟩
      intro j
      apply restrictList (P := bounded (B.cap j (c.params j)) (B.legal d j (c.params j)))
        _ _ _ _ (t.2.2.2 j) (p j).2.2
      intro u v w l e
      exact restrictTree (restrictList (ih h j _)) _ _ _ l
        (all_imp _ e.2 (fun _ r => r.2))

theorem cutLetter {i n : Nat} {l : Letter M} (hl : B.legal B.h i n l)
    {x y : M} (img : x*y = l.image) (p q : Nat → Bag M B.h)
    (haveAll : ∀ j, ∀ t ∈ l.req j, (p j * q j).mem t) :
    ∃ a b, Letter.mul B.h a b l ∧ a.image = x ∧ b.image = y ∧
      (∀ j, ∀ t ∈ a.req j, (p j).mem t) ∧ ∀ j, ∀ t ∈ b.req j, (q j).mem t := by
  have f j := collect (z := prodD B.h) (p j).mem (q j).mem (l.req j) (haveAll j)
  let u := fun j => Classical.choose (f j)
  let v := fun j => Classical.choose (Classical.choose_spec (f j))
  have t j := Classical.choose_spec (Classical.choose_spec (f j))
  refine ⟨.mk x l.params u,.mk y l.params v,?_,rfl,rfl,fun j => (t j).2.1,fun j => (t j).2.2⟩
  have high : Letter.mul (B.h+1) (.mk x l.params u) (.mk y l.params v) l := by
    rw [Letter.mul]
    exact ⟨img,rfl,rfl,fun j => (t j).1⟩
  exact reduce _ _ _ _ _ _ _ high hl

omit [TCS178.Sem M] in
theorem trimSingle (s : M) (d e : Nat) {i n : Nat} {l : Letter M}
    (h : B.legal d i n l) (q : single s e l) : single s d l := by
  induction d generalizing e i n l with
  | zero => exact False.elim h
  | succ d ih =>
    cases e with
    | zero => exact False.elim q
    | succ e =>
      rw [legal] at h
      rw [single] at q ⊢
      refine ⟨q.1,fun j t m => ?_⟩
      exact all_both t ((h j).2.2 t m).2 (q.2 j t m)
        (fun _ z w a g => ih e (z.2 a g) (w a g))

namespace Stage
variable {S : Stage B m α} {T : Stage B k β} {f : X → Y}
  {P : List M} (yes : ∀ x, x ∈ P) (unused : ∀ i n, B.h < i → B.alphabet i n = 0)

include yes unused in
/-- At a prescribed position every request factors with the same
middle colour. This holds for every nesting depth in the requests. -/
theorem splitSlot (p : Projection S T f) (W : TCS178.Words A X) (o : Option A) (x y : X)
    (fiber : ∀ w, W.val w = x*W.val o.toList*y → ∃ a b, w = Direct.Words.join o a b ∧
      f (W.val a) = f x ∧ f (W.val b) = f y)
    {i n} (nm : n ≤ m) {l : Letter M} (hl : B.legal B.h i n l)
    (h : S.Offered i (x*W.val o.toList*y) l) :
    ∃ a b, withMiddle (Letter.mul B.h) (single (α (W.val o.toList)) B.h) a b l ∧
      T.Offered i (f x) a ∧ T.Offered i (f y) b := by
  obtain ⟨im,_,g,jg,gc⟩ := h
  have up : ∀ x i k, (data S.laws).lift i k ((data S.laws).diag x i k) ≤
      (data S.laws).diag x i (k+1) := by
    rintro x i k t ⟨ft,u,⟨_,hu⟩,e⟩
    exact ⟨ft,constMap (constCopy (single_copy (α x) B.h)) _ _ e hu⟩
  obtain ⟨r,s,jr,js,rs⟩ := TCS178.jointSplit up W p.map (T.periodic yes unused) o x y fiber jg
  let c := α (W.val o.toList)
  let z := fun j => B.diag j (l.params j) c
  obtain ⟨u,b,e,iu,ib,ru,sb⟩ := cutLetter hl
    (show (β (f x)*c)*β (f y) = l.image by
      unfold c; rw [p.im,p.im,← S.laws.hom,← S.laws.hom,im])
    (fun j => r j * z j) s
    (fun j t ht => rs j t (gc j (Nat.le_trans (B.nested _ _ hl _).1 nm) _ ht))
  have ok := (B.legalShape _ i n e).1.mpr hl
  obtain ⟨a,d,mul,ia,id,ra,zd⟩ := cutLetter ok iu.symm r z ru
  have mono : single c (B.h+1) d := by
    rw [single]
    exact ⟨id,fun j t h => (zd _ t h).2⟩
  have same {a b d : Letter M} (w : Letter.mul B.h a b d) :
      a.params = d.params ∧ b.params = d.params := by
    generalize B.h = dep at w
    cases dep with
    | zero => exact False.elim w
    | succ dep =>
      rw [Letter.mul] at w
      exact ⟨w.2.2.1,w.2.1.symm.trans w.2.2.1⟩
  refine ⟨a,b,⟨d,u,trimSingle c _ _ ((B.legalShape _ i n mul).2.mpr ok) mono,mul,e⟩,
    ⟨ia,fun j t ht => (true_label _ jr _ _ (ra j t ht)).2,r,?_,fun j _ => ra j⟩,
    ib,fun j t ht => (true_label _ js _ _ (sb j t ht)).2,s,?_,fun j _ => sb j⟩
  · rw [(same mul).1,(same e).1]; exact jr
  · rw [(same e).2]; exact js
#print axioms splitSlot
end Stage
end Limits
end Direct
