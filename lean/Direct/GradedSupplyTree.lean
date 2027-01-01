import DirectSearch

/-!
# Reading directly from a supplied universal tree

The input bound only limits letters and their nested requests. The outer
tree need not fit the slot bound. The direct recursion in `supplyTree_step`
keeps the annotation of every *used* position, without inspecting the
remaining slots for certificate bounds.
-/

namespace Direct
open Shape
set_option autoImplicit false

/-- Select the actual supplier for the root occurrence, retaining the
whole subdiagram for any same-grade continuations. -/
theorem Read.slot {X M : Type} {V : View X (Letter M)} {k x}
    {P : Letter M → Prop} {d : Dia M} {v : Node M} {cs : List (Concrete M)}
    (rd : Read (.node v cs) d) (valid : d.All (Every P)) (real : V.Real k x d) :
    ∃ y l e, V.le k x y ∧ V.sup k y l ∧ P l ∧ Represents v l ∧
      (e : Dia M).All (Every P) ∧ V.Real k y e ∧
      ∀ u ∈ cs, (u.root.grade = v.grade ∧ Read u e) ∨
        (v.grade < u.root.grade ∧ ∃ a ∈ l.req u.root.grade, Read u a) := by
  rw [Read] at rd
  obtain ⟨e,below,l,m,rep,kids⟩ := rd
  have r := below.real real
  have legal := below.all valid
  cases e with
  | node a ds =>
    rw [View.Real] at r
    obtain ⟨z,xz,slots,next⟩ := r
    obtain ⟨y,⟨zy,yz⟩,s⟩ := slots l m
    refine ⟨y,l,.node a ds,V.trans k _ _ _ xz zy,s,?_,rep,legal,?_,kids⟩
    · rw [Rose.All] at legal
      exact legal.1 _ m
    · rw [View.Real]
      exact ⟨z,yz,slots,next⟩

end Direct

namespace Direct.Limits.Levels
open Shape Tower
set_option autoImplicit false
variable {M W : Type} [TCS178.Sem M] {B : Limits} (D : Levels B M W)
variable {k i : Nat} (hk : 1 ≤ k) (hi : i ∈ low B.h)

include hi in
private theorem growTree (n : Nat) (x : W) :
    let V := (D.seq k).stage.V i
    let C := D.space k hk
    ∃ U : Dia M, bounded (2^C.pool.length * (C.alphabet i n).length)
        (· ∈ C.alphabet i n) U ∧
      V.Real k ((D.seq k).eval x) U ∧
      V.Accepts k (C.alphabet i n) ((D.seq k).eval x) U ∧
      V.Outer k (C.alphabet i n) (V.spine k C.pool) ((D.seq k).eval x) U :=
  ((D.seq k).stage.V i).unfoldTree k ((D.space k hk).alphabet i n)
    ((D.space k hk).nonempty i hi n) (D.space k hk).pool
    ((D.space k hk).full i hi) ((D.seq k).eval x)

/-- One class node for each strict path, even below the threshold at
which the entire tree first fits into a single bounded diagram. -/
noncomputable def supplyTree (n : Nat) (x : W) : Dia M :=
  Classical.choose (D.growTree hk hi n x)

theorem supplyTree_spec (n : Nat) (x : W) :
    let V := (D.seq k).stage.V i
    let C := D.space k hk
    let U := D.supplyTree hk hi n x
    V.Outer k (C.alphabet i n) (V.spine k C.pool) ((D.seq k).eval x) U ∧
      U.All (Every (B.legal B.h i n)) ∧ (D.view i).Real k x U ∧
      (D.r k ≤ n + 1 → B.fits i n U) ∧
      ∀ d : Dia M, d.All (Every (B.legal B.h i n)) → (D.view i).Real k x d →
        into B.h d U := by
  let C := D.space k hk
  let U := D.supplyTree hk hi n x
  obtain ⟨bd,r,accepts,outer⟩ := Classical.choose_spec (D.growTree hk hi n x)
  have legal : U.All (Every (B.legal B.h i n)) :=
    all_imp _ bd.2 (fun _ e l m => (C.exactList i hi n l).mp (e.2 l m))
  refine ⟨outer,legal,(D.sameReal _ _ _ _ _ legal).mpr r,?_,?_⟩
  · intro room
    have sz : slots U ≤ B.cap i n := Nat.le_trans bd.1
      (Nat.mul_le_mul (Nat.le_trans C.size room) (C.bound i hi n))
    exact ⟨sz,all_imp _ bd.2 (fun _ e => ⟨e.1,fun l m =>
      (C.exactList i hi n l).mp (e.2 l m)⟩)⟩
  · intro d ok real
    have maps : Maps (Copy Eq) d U :=
      accepts d (all_imp _ ok (fun _ p l m => (C.exactList i hi n l).mpr (p l m)))
        ((D.sameReal _ _ _ _ _ ok).mp real)
    apply mapsTree (mapsList (P := B.legal B.h i n) ?_) _ _ ok maps
    intro a b h e
    subst b
    exact fixLetter _ h

/-- Same-grade children continue above the chosen supplier. Each
higher-grade child selects an entry of that very supplier's letter. -/
theorem supplyTree_step (N : Params) (x : W) {v : Node M} {cs : List (Concrete M)}
    (gr : v.grade = i) (sz : Sized B.h N (.node v cs)) :
    Read (.node v cs) (D.supplyTree hk hi (N i) x) ↔
      ∃ y l, (D.view i).le k x y ∧ (D.view i).sup k y l ∧
        allowed (B := B) N i l ∧ Represents v l ∧
        ∀ u ∈ cs, (u.root.grade = i ∧ Read u (D.supplyTree hk hi (N i) y)) ∨
          (i < u.root.grade ∧ ∃ d ∈ l.req u.root.grade, Read u d) := by
  rw [Sized,Rose.All] at sz
  obtain ⟨_,legal,real,_,maps⟩ := D.supplyTree_spec hk hi (N i) x
  constructor
  · intro w
    obtain ⟨y,l,e,xy,s,p,r,ve,re,c⟩ := w.slot legal real
    refine ⟨y,l,xy,s,⟨p,?_⟩,r,?_⟩
    · intro j m
      exact Nat.le_trans (r.2 j) (sz.1.2 j (by rwa [gr]))
    intro u m
    rcases c u m with ⟨eq,rec⟩|⟨lt,rest⟩
    · have h := rec.through ((D.supplyTree_spec hk hi (N i) y).2.2.2.2 e ve re)
      exact .inl ⟨eq.trans gr,h⟩
    exact .inr ⟨by omega,rest⟩
  · rintro ⟨y,l,xy,s,p,r,c⟩
    -- A single successor containing every same-grade continuation
    -- suffices, regardless of the number of children of the reading.
    let U := D.supplyTree hk hi (N i) y
    let e := Rose.node [l] [U]
    obtain ⟨_,vy,ry,_⟩ := D.supplyTree_spec hk hi (N i) y
    have ok : e.All (Every (B.legal B.h i (N i))) := by
      rw [show e = Rose.node [l] [U] from rfl,Rose.All]
      exact ⟨fun a m => (List.mem_singleton.mp m).symm ▸ p.1,
        fun d m => (List.mem_singleton.mp m).symm ▸ vy⟩
    have re : (D.view i).Real k x e := by
      rw [show e = Rose.node [l] [U] from rfl,View.Real]
      refine ⟨y,xy,?_,fun d m => (List.mem_singleton.mp m).symm ▸ ry⟩
      intro a m
      rw [List.mem_singleton.mp m]
      exact ⟨y,⟨(D.view i).refl _ _,(D.view i).refl _ _⟩,s⟩
    have rd : Read (.node v cs) e := by
      rw [Read]
      refine ⟨e,.self,l,List.mem_cons_self,r,?_⟩
      intro u m
      rcases c u m with ⟨eq,rec⟩|⟨lt,rest⟩
      · exact .inl ⟨eq.trans gr.symm,rec.below (.dive List.mem_cons_self .self)⟩
      exact .inr ⟨by omega,rest⟩
    have h := rd.through (maps e ok re)
    exact h

#print axioms supplyTree_spec
#print axioms supplyTree_step
end Direct.Limits.Levels
