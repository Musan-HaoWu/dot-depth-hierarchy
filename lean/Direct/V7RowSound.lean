import V7Row

/-! # Soundness before construction

No bound on the number, sizes or branching degrees of the requested
trees occurs in this theorem. The target is finite. -/
namespace Direct.Rows.Table
open Shape Tower Cost Direct.Insert
set_option autoImplicit false
variable {M Y : Type} [TCS178.Sem M] [TCS178.Sem Y]
    {T : Table M} {O : Order Y M} {w j : Nat} {s : M} {n : Params} {A B C Z : Lang M}

omit [TCS178.Sem M] in
private theorem permitted {cs : List (Concrete M)} (p : T.Accept A cs) {t} (m : t ∈ cs) :
    Eligible T.h T.N (peak T.h (T.N 1) cs) t :=
  ⟨(p _ m).1,(p _ m).2.1,fun _ => atMost _ _ m⟩

private theorem product {v : M} (h : Factor A B C)
    (l : T.Current O w n s A) (r : T.Current O w n v B) : T.Current O w n (s*v) C := by
  intro bd cs p le
  let Q := fun (f : Lang M) (t : Concrete M) =>
    Eligible T.h T.N (peak T.h (T.N 1) cs) t ∧ f t
  obtain ⟨a,b,e,aa,bb⟩ := collect (z := Tree nodeMul) (Q A) (Q B) cs (fun t m => by
    obtain ⟨u,v,z,f,g⟩ := h t (p _ m).2.2
    obtain ⟨s,t⟩ := Eligible.factors z (permitted p m)
    exact ⟨u,v,z,⟨s,f⟩,t,g⟩)
  have old {F : Lang M} {d : M} (f : T.Current O w n d F)
      (ds) (g : ∀ t ∈ ds, Q F t) : O.Done d ds := by
    refine f bd ds (fun t m => ⟨(g t m).1.1,(g t m).1.2.1,(g t m).2⟩) ?_
    apply Nat.le_trans _ le
    exact mono T.h (T.N 1) (fun _ _ _ => Nat.le_refl _)
      (fun i _ _ => Eligible.peaks (cs := ds) (fun t m => (g t m).1) i)
  exact O.product e (old l a aa) (old r b bb)

variable (d : T.Target O)
include d in
private theorem insertion (ih : T.Solve O w) (prior : T.Current O w n s A)
    (ss : s*s = s) (ff : Factor A A A) (keep : ∀ t : Concrete M, t.root.grade ≠ j → C t → A t)
    (split : Sandwich A Z C j) (join : T.Join n s A Z j) : T.Current O w (TCS178.inc n j) s C := by
  intro bd cs p le
  obtain ⟨hj,_,sm⟩ := bd.before
  obtain ⟨lo,hi⟩ := low_mem.mp hj
  let cap := peak T.h (T.N 1) cs
  let P := T.Possible O s A cap
  obtain ⟨pool,all⟩ := d.points
  obtain ⟨zs,good,full⟩ := finiteTests pool
    (fun t => Eligible T.h T.N cap t ∧ A t) O.Supports
  have ready : T.Accept A zs :=
    fun t m => ⟨(good t m).1.1,(good t m).1.2.1,(good t m).2⟩
  have old := Eligible.peaks (cs := zs) (d := cap) (fun t m => (good t m).1)
  have restore (v) (c : O.img v = s) (g : ∀ t ∈ zs, O.Supports v t) : P v :=
    ⟨c,fun t a b => full v (all _) g t ⟨a,b⟩⟩
  obtain ⟨a,ma,sa⟩ := prior sm zs ready
    (Nat.le_trans (Nat.le_of_lt (decreaseOld d.limit hj sm.bound old)) le)
  let ts := cs.filter (fun t => decide (t.root.grade = j))
  suffices ∃ y, P y ∧ ∀ t ∈ ts, O.Supports y t by
    obtain ⟨y,g,e⟩ := this
    refine ⟨y,g.1,?_⟩
    intro t mt
    by_cases q : t.root.grade = j
    · exact e t (List.mem_filter.mpr ⟨mt,decide_eq_true q⟩)
    exact g.2 t (permitted p mt) (keep t q (p t mt).2.2)
  have depth := d.depth
  apply O.assemble P ⟨a,restore a ma sa⟩ (T.closed O ss ff) ts (j-1) (by omega)
  intro t mt
  obtain ⟨mem,eq⟩ := List.mem_filter.mp mt
  have gr := of_decide_eq_true eq
  obtain ⟨l,m,r,u,f,e,al,ar,mid⟩ := split t gr (p t mem).2.2
  obtain ⟨va,vr⟩ := Eligible.factors e (permitted p mem)
  obtain ⟨vl,vm⟩ := Eligible.factors f va
  have gm := ((sameGrade f).2.trans (sameGrade e).1).trans gr
  refine ⟨by omega,l,m,r,u,f,e,fun y q => ⟨q.2 _ vl al,q.2 _ vr ar⟩,?_⟩
  obtain ⟨b,U,entry,small,num,children,zero,req⟩ := join m gm vm.2.1 mid zs ready
  have lt := dropInsert (s := s) (n := n) hj d.limit (vm.2.2 _ gm) old small num children
  obtain ⟨y,c,g⟩ := ih _ _ _ entry _ req (Nat.lt_of_lt_of_le lt le)
  have real : O.Real y m := O.atRoot.mpr ⟨c,fun t t' => g _ (parts.mpr (.inl t'))⟩
  by_cases big : 1 < j
  · obtain ⟨v,l,r⟩ := g (shield T.h j s n zs) (parts.mpr (.inr (.inl ⟨big,rfl⟩)))
    obtain ⟨im,q⟩ := O.atRoot.mp r
    refine ⟨y,v,real,restore _ im ?_,l⟩
    intro t ht
    by_cases b : t.root.grade < j-1
    · exact O.down (O.lower _ (j-1) _ _ b l) (g _ (parts.mpr (.inr (.inr ⟨ht,b⟩))))
    exact q _ (aboveShield.mpr ⟨ht,by omega⟩)
  · refine ⟨y,a,real,restore a ma sa,?_⟩
    rw [show j-1 = 0 by omega]
    apply d.zero
    rw [c,ma]
    exact zero (by omega)

include d in
theorem solve (cert : T.Certified) (w : Nat) : T.Solve O w := by
  induction w with
  | zero => intro _ _ _ _ _ _ e; omega
  | succ w ih =>
    have inner {n s A} (r : T.Issued n s A) : T.Current O w n s A := by
      induction r with
      | constant live uniform =>
        intro _ cs a _
        obtain ⟨y,c⟩ := d.images _ live
        exact ⟨y,c,fun t m => ⟨y,O.refl _ _,O.constant (by rw [c]; exact uniform t (a _ m).2.2)⟩⟩
      | product _ _ f l r => exact product f l r
      | raise _ keep call =>
        intro bd cs h le
        obtain ⟨j,_,prev⟩ := bd.before
        exact call prev cs (fun t m => ⟨(h t m).1,(h t m).2.1,keep _ (h t m).2.2⟩)
          (Nat.le_trans (Nat.le_of_lt (decreaseOld d.limit j prev.bound
            (fun _ => Nat.le_refl _))) le)
      | insert _ idem ff keep split join call => exact insertion d ih call idem ff keep split join
    intro n s A row cs req lt
    obtain ⟨bd,g⟩ := cert _ _ _ row
    exact inner g bd cs req (Nat.le_of_lt_succ lt)

include d in
theorem sound (cert : T.Certified) (entry : T.row n s A) :
    ∃ y, O.img y = s ∧ ∀ t, T.Permit A t → O.Supports y t := by
  obtain ⟨pool,all⟩ := d.points
  obtain ⟨cs,h,hit⟩ := finiteTests pool (T.Permit A) O.Supports
  obtain ⟨y,c,g⟩ := solve d cert (T.CostOf n cs+1) n s A entry cs h (Nat.lt_succ_self _)
  exact ⟨y,c,hit y (all _) g⟩

#print axioms sound
end Direct.Rows.Table
