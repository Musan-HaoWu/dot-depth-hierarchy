import DirectGuardData

namespace Direct.View
open Shape
set_option autoImplicit false
variable {X L : Type} (V : View X L) (k : Nat)
def Prec (a b : X) := V.le k a b ∧ ¬V.le k b a

theorem precTrans (a b c) (u : V.Prec k a b) (v : V.Prec k b c) : V.Prec k a c :=
  ⟨V.trans _ _ _ _ u.1 v.1,fun h => u.2 (V.trans _ _ _ _ v.1 h)⟩

theorem sorted (xs : List X) :
    ∃ ys, (ys : List X).length = xs.length ∧
      (∀ z, z ∈ ys ↔ z ∈ xs) ∧ ys.Pairwise (fun a b => ¬V.Prec k b a) := by
  have ins (x : X) (l : List X) (h : l.Pairwise (fun a b => ¬V.Prec k b a)) :
      ∃ ys, (ys : List X).length = l.length + 1 ∧
        (∀ z, z ∈ ys ↔ z = x ∨ z ∈ l) ∧ ys.Pairwise (fun a b => ¬V.Prec k b a) := by
    induction l with
    | nil => exact ⟨[x],by simp⟩
    | cons a l ih =>
      obtain ⟨f,r⟩ := List.pairwise_cons.mp h
      by_cases e : V.Prec k x a
      · refine ⟨x::a::l,rfl,by simp,List.pairwise_cons.mpr ⟨?_,h⟩⟩
        intro z m p
        rcases List.mem_cons.mp m with m|m
        · subst z; exact e.2 p.1
        · exact f _ m (V.precTrans k _ _ _ p e)
      obtain ⟨ys,l1,l2,l3⟩ := ih r
      refine ⟨a::ys,by simp [l1],?_,List.pairwise_cons.mpr ⟨?_,l3⟩⟩
      · intro z
        simp only [List.mem_cons,l2]
        exact or_left_comm
      · intro z m
        rcases (l2 z).mp m with u|u
        · subst z; exact e
        · exact f _ u
  induction xs with
  | nil => exact ⟨[],by simp⟩
  | cons x l ih =>
    obtain ⟨ys,e,p,o⟩ := ih
    obtain ⟨zs,f,q,w⟩ := ins x ys o
    exact ⟨zs,by simp [f,e],by simp [q,p],w⟩

def Exhaust (xs : List X) (x : X) :=
  ∀ y, V.Prec k x y → ∃ z ∈ xs, V.Eqv k z y

variable (alphabet : List L)
def Accepts (x : X) (u : Diagram L) :=
  ∀ d : Diagram L, d.All (Every (· ∈ alphabet)) → V.Real k x d → Maps (Copy Eq) d u

def HeadOK (x : X) (u : Diagram L) :=
  ∀ l ∈ alphabet, ∀ z, V.Eqv k x z → V.sup k z l → l ∈ u.root

theorem finish {u : Diagram L} {x : X} (head : V.HeadOK k alphabet x u)
    (strict : ∀ y, V.Prec k x y → V.Accepts k alphabet y u) :
    V.Accepts k alphabet x u := by
  intro d ok r
  cases d with
  | node a cs =>
    rw [Rose.All] at ok
    rw [Real] at r
    obtain ⟨y,xy,s,children⟩ := r
    by_cases yx : V.le k y x
    · cases u with
      | node b ds =>
        refine .root ?_ (fun t m => finish head strict _ (ok.2 _ m)
          (V.reanchor xy (children _ m)))
        intro l m
        obtain ⟨z,eq,sup⟩ := s _ m
        exact ⟨l,head _ (ok.1 _ m) _ ⟨V.trans _ _ _ _ xy eq.1,
          V.trans _ _ _ _ eq.2 yx⟩ sup,rfl⟩
    · exact strict y ⟨xy,yx⟩ _ (by rw [Rose.All]; exact ok)
        (by rw [Real]; exact ⟨y,V.refl _ _,s,children⟩)
termination_by d => sizeOf d
decreasing_by
  have lt := List.sizeOf_lt_of_mem m
  simp_wf; subst_vars; try simp only [Rose.node.sizeOf_spec]
  omega

def At (x : X) (t : Diagram L) :=
  (∀ l ∈ t.root, ∃ z, V.Eqv k x z ∧ V.sup k z l) ∧ ∀ v ∈ t.sons, V.Real k x v

theorem atReal {x : X} {t : Diagram L} (g : V.At k x t) : V.Real k x t := by
  cases t
  rw [Real]
  exact ⟨x,V.refl _ _,g⟩

def GoodTree (xs : List X) (x : X) (t : Diagram L) :=
  bounded (2^xs.length * alphabet.length) (· ∈ alphabet) t ∧
  V.At k x t ∧ V.HeadOK k alphabet x t ∧
  ∀ z ∈ xs, V.Prec k x z → V.Exhaust k xs z → V.Accepts k alphabet z t

theorem complete {xs : List X} {x : X} {t : Diagram L}
    (g : V.GoodTree k alphabet xs x t) (all : V.Exhaust k xs x) :
    V.Accepts k alphabet x t := by
  apply V.finish k alphabet g.2.2.1
  intro y xy d a r
  obtain ⟨z,m,e⟩ := all y xy
  have xz : V.Prec k x z :=
    ⟨V.trans _ _ _ _ xy.1 e.2,fun h => xy.2 (V.trans _ _ _ _ e.2 h)⟩
  exact g.2.2.2 z m xz (fun b f => all b (V.precTrans k _ _ _ xz f))
    d a (V.reanchor e.1 r)

theorem bigger {r : List L → List L → Prop} {t : Diagram L} {a cs} (u : Diagram L)
    (f : Maps r t (.node a cs)) : Maps r t (.node a (u::cs)) := by
  generalize eq : Rose.node a cs = z at f
  induction f with
  | dive m _ _ =>
    cases eq
    exact .dive (List.mem_cons_of_mem _ m) (by assumption)
  | root b _ ih =>
    cases eq
    exact .root b (fun v mv => ih v mv rfl)

/-- Each grade uses a fixed linear extension, independently of the alphabet
bound. Equivalent points contribute one class to that extension. -/
theorem classes (xs : List X) (order : xs.Pairwise (fun a b => ¬ V.Prec k b a)) :
    ∃ ys : List X, ys.length ≤ xs.length ∧
      (∀ y ∈ ys, y ∈ xs) ∧
      (∀ y ∈ xs, ∃ z ∈ ys, V.Eqv k z y) ∧
      ys.Pairwise (fun a b => ¬V.Prec k b a ∧ ¬V.Eqv k a b) := by
  induction xs with
  | nil => exact ⟨[],by simp⟩
  | cons a xs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp order
    obtain ⟨ys,l,sub,full,ord⟩ := ih tail
    by_cases dup : ∃ z ∈ ys, V.Eqv k z a
    · refine ⟨ys,by simp; omega,fun y m => List.mem_cons_of_mem _ (sub y m),?_,ord⟩
      intro y m
      rcases List.mem_cons.mp m with rfl|h
      · exact dup
      · exact full _ h
    · refine ⟨a::ys,by simpa using l,?_,?_,List.pairwise_cons.mpr ⟨?_,ord⟩⟩
      · intro y m
        exact List.mem_cons.mpr ((List.mem_cons.mp m).imp_right (sub y))
      · intro y m
        rcases List.mem_cons.mp m with rfl|h
        · exact ⟨_,List.mem_cons_self,V.refl _ _,V.refl _ _⟩
        · obtain ⟨z,hz,e⟩ := full y h
          exact ⟨z,List.mem_cons_of_mem _ hz,e⟩
      · exact fun y m => ⟨head _ (sub _ m),fun e => dup ⟨_,m,e.2,e.1⟩⟩

theorem classOrder (pool : List X) :
    ∃ ys : List X, ys.length ≤ pool.length ∧
      (∀ y ∈ pool, ∃ z ∈ ys, V.Eqv k z y) ∧
      ys.Pairwise (fun a b => ¬V.Prec k b a ∧ ¬V.Eqv k a b) := by
  obtain ⟨xs,sz,mem,ord⟩ := V.sorted k pool
  obtain ⟨ys,le,_,full,h⟩ := V.classes k xs ord
  exact ⟨ys,by omega,fun y m => full y ((mem y).mpr m),h⟩

noncomputable def spine (pool : List X) := Classical.choose (V.classOrder k pool)

open Classical in
/-- Record the exact outer nodes of the chain tree. -/
def Outer : List X → X → Diagram L → Prop
  | [], x, t => t = .node (alphabet.filter fun l =>
      decide (∃ z, V.Eqv k x z ∧ V.sup k z l)) []
  | y::ys, x, t => if V.Prec k x y then
      ∃ a cs u, t = .node a (u::cs) ∧ Outer ys x (.node a cs) ∧ Outer ys y u
    else Outer ys x t

open Classical in
theorem build (nonempty : ∀ x, ∃ l ∈ alphabet, V.sup k x l)
    (xs : List X) (order : xs.Pairwise (fun a b => ¬V.Prec k b a)) (x : X) :
    ∃ t, V.GoodTree k alphabet xs x t ∧ V.Outer k alphabet xs x t := by
  induction xs generalizing x with
  | nil =>
    let P := fun l => ∃ z, V.Eqv k x z ∧ V.sup k z l
    let a := alphabet.filter (fun l => decide (P l))
    have mem (l : L) : l ∈ a ↔ l ∈ alphabet ∧ P l := by simp [a]
    have pos : 0 < a.length := by
      obtain ⟨l,m,p⟩ := nonempty x
      exact List.length_pos_of_mem ((mem _).mpr ⟨m,x,⟨V.refl _ _,V.refl _ _⟩,p⟩)
    refine ⟨.node a [],⟨⟨?_,?_⟩,?_,?_,by simp⟩,by rw [Outer]⟩
    · simpa [slots] using (List.length_filter_le (fun l => decide (P l)) alphabet)
    · rw [Rose.All]
      exact ⟨⟨pos,fun _ h => ((mem _).mp h).1⟩,by simp⟩
    · exact ⟨fun _ h => ((mem _).mp h).2,by simp [Rose.sons]⟩
    · exact fun l m z e h => (mem _).mpr ⟨m,z,e,h⟩
  | cons y ys ih =>
    obtain ⟨small,tail⟩ := List.pairwise_cons.mp order
    obtain ⟨t,gt,ot⟩ := ih tail x
    have sub (z) (m : z ∈ ys) (all : V.Exhaust k (y::ys) z) : V.Exhaust k ys z := by
      intro w zw
      obtain ⟨u,h,e⟩ := all w zw
      rcases List.mem_cons.mp h with p|p
      · subst u
        exact False.elim (small z m ⟨V.trans _ _ _ _ zw.1 e.2,
          fun r => zw.2 (V.trans _ _ _ _ e.2 r)⟩)
      · exact ⟨u,p,e⟩
    have double : (2:Nat)^(y::ys).length * alphabet.length =
        2^ys.length * alphabet.length + 2^ys.length * alphabet.length := by
      rw [List.length_cons,Nat.pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc,Nat.two_mul]
    by_cases xy : V.Prec k x y
    · obtain ⟨u,gu,ou⟩ := ih tail y
      cases t with
      | node a cs =>
        obtain ⟨⟨s,h⟩,r,l,f⟩ := gt
        rw [Rose.All] at h
        obtain ⟨p,kids⟩ := r
        refine ⟨.node a (u::cs),⟨⟨?_,?_⟩,?_,l,?_⟩,by
          rw [Outer,if_pos xy]; exact ⟨a,cs,u,rfl,ot,ou⟩⟩
        · have su := gu.1.1
          rw [slots] at s
          rw [double,slots,List.map_cons,List.sum_cons]
          omega
        · rw [Rose.All]
          exact ⟨h.1,by simp only [List.forall_mem_cons]; exact ⟨gu.1.2,h.2⟩⟩
        · refine ⟨p,?_⟩
          change ∀ v ∈ u::cs, V.Real k x v
          simp only [List.forall_mem_cons]
          exact ⟨V.reanchor xy.1 (V.atReal k gu.2.1),kids⟩
        · intro z m xz e d hd rd
          rcases List.mem_cons.mp m with rfl|r
          · have ex : V.Exhaust k ys z := by
              intro w zw
              obtain ⟨u,m,a⟩ := e _ zw
              rcases List.mem_cons.mp m with rfl|m
              · exact False.elim (zw.2 a.2)
              · exact ⟨u,m,a⟩
            exact .dive List.mem_cons_self (V.complete k alphabet gu ex d hd rd)
          · exact bigger u (f z r xz (sub z r e) d hd rd)
    · refine ⟨t,⟨⟨?_,gt.1.2⟩,gt.2.1,gt.2.2.1,?_⟩,by rwa [Outer,if_neg xy]⟩
      · rw [double]; exact Nat.le_trans gt.1.1 (Nat.le_add_right _ _)
      · intro z m xz e
        rcases List.mem_cons.mp m with rfl|r
        · contradiction
        · exact gt.2.2.2 z r xz (sub z r e)

/-- The strict-chain construction uses at most 2^|U| alphabet lists.
The input diagram in Accepts has no outer size restriction. -/
theorem unfoldTree (nonempty : ∀ x, ∃ l ∈ alphabet, V.sup k x l)
    (pool : List X) (full : ∀ y, ∃ z ∈ pool, V.Eqv k z y) (x : X) :
    ∃ t, bounded (2^pool.length * alphabet.length) (· ∈ alphabet) t ∧
      V.Real k x t ∧ V.Accepts k alphabet x t ∧ V.Outer k alphabet (V.spine k pool) x t := by
  let ys := V.spine k pool
  obtain ⟨sz,mem,h⟩ := Classical.choose_spec (V.classOrder k pool)
  obtain ⟨t,g,outer⟩ := V.build k alphabet nonempty ys (h.imp (fun e => e.1)) x
  refine ⟨t,⟨Nat.le_trans g.1.1 (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide : 0 < 2) sz)),g.1.2⟩,
    V.atReal k g.2.1,V.complete k alphabet g ?_,outer⟩
  intro y _
  obtain ⟨z,m,r⟩ := full y
  obtain ⟨a,ha,e⟩ := mem z m
  exact ⟨a,ha,V.trans _ _ _ _ e.1 r.1,V.trans _ _ _ _ r.2 e.2⟩
#print axioms unfoldTree
end Direct.View
