import DirectCut
import V7Binary
namespace Direct
set_option autoImplicit false
open Shape
variable {X L : Type}

/-- Work with word representatives. At a slot, the cut gives a word pair
whose product has the required quotient image. The operation may also concatenate at a marked letter.
Detect strict increases at precision ρ. Split the slots at precision q. -/
structure Visits (V : View X L) (z : Op L) (P : L → Prop) where
  q : Nat
  pos : 1 ≤ q
  ρ : Nat
  ready : q ≤ ρ
  join : X → X → X
  rank : X → Nat
  bound : Nat
  max : ∀ x, rank x ≤ bound
  positive : ∀ x, 0 < rank x
  back : ∀ x y, V.le ρ x y → rank y ≤ rank x → V.le ρ y x
  cut : ∀ d x y w, 1 < d → V.le d (join x y) w →
    ∃ u v, join u v = w ∧ V.le (d-1) x u ∧ V.le (d-1) y v
  down : ∀ d m w l, ρ ≤ d → d ≤ m → V.sup m w l → V.sup d w l
  split : ∀ u v l, P l → V.sup ρ (join u v) l →
    ∃ a b, z a b l ∧ V.sup q u a ∧ V.sup q v b

namespace Visits
variable {V : View X L} {z : Op L} {P : L → Prop}
variable (C : Visits V z P)
def scales (V : View X L) : Lifting.Levels (fun _ => X) where
  ord i := ⟨V.le i,V.refl i,V.trans i _ _ _⟩
  proj _ := id
  same _ _ := rfl
  comp _ _ _ _ := rfl
  mono h e := V.lower _ _ _ _ h e

def cuts : Lifting.Binary (scales V) (scales V) (scales V) where
  mul := C.join
  project _ _ _ _ := rfl
  cut {p} := C.cut p

theorem height : ((scales V).ord C.ρ).Height C.bound := by
  intro n x steps
  have rank : n < C.rank x := by
    induction steps with
    | start => exact C.positive _
    | @rise n x y _ xy yx ih =>
      have inc : C.rank x < C.rank y :=
        Nat.lt_of_not_ge (fun e => yx (C.back _ _ xy e))
      omega
  exact Nat.lt_of_lt_of_le rank (C.max _)

def threshold := C.ρ + 2*C.bound - 1

/-- Slot occurrences retain their suppliers. No auxiliary slots are needed. -/
def Compatible (x y : X) (t : V.Annot) :=
  (((scales V).ord C.ρ).prod ((scales V).ord C.ρ)).Assign
    (fun s : V.Letter => s.x) (fun a z => C.join a.1 a.2 = z) (x,y) t

theorem above (m : Nat) (x : X) (t : V.Annot) (h : V.Valid m m x t) :
    ((scales V).ord m).Above (fun s : V.Letter => s.x) x t := by
  cases t with
  | node a ts =>
    rw [View.Valid] at h
    obtain ⟨y,e,b,k⟩ := h
    rw [Lifting.Order.Above]
    exact ⟨y,e,fun t m => (b _ m).2.2,fun t mt => above _ _ t (k t mt)⟩
termination_by sizeOf t
decreasing_by
  have lt := List.sizeOf_lt_of_mem mt
  simp_wf; subst_vars; try simp only [Rose.node.sizeOf_spec]
  omega

theorem tree {m H : Nat} (ht : ((scales V).ord C.ρ).Height H)
    (enough : C.ρ + 2*H - 1 ≤ m) (x y : X) (t : V.Annot)
    (given : V.Valid m m (C.join x y) t) : C.Compatible x y t :=
  C.cuts.uniform (Nat.le_trans C.pos C.ready) ht ht (by omega) x y _
    t (above m _ t given)

theorem splitLetters (m : Nat) (hm : C.ρ ≤ m) (x y w : X) (t : V.Annot)
    (good : (V.erase t).All (Every P)) (given : V.Valid m m w t)
    (cuts : C.Compatible x y t) :
    ∃ a b, Tree (Zip z) a b (V.erase t) ∧ V.Real C.q x a ∧ V.Real C.q y b := by
  cases t with
  | node a ts =>
    rw [View.Valid] at given
    obtain ⟨w',_,atNode,sub⟩ := given
    unfold Compatible at cuts
    rw [Lifting.Order.Assign] at cuts
    obtain ⟨⟨u,v⟩,⟨xu,yv⟩,ps,cs⟩ := cuts
    rw [View.erase,Rose.All] at good
    have root (l) (hl : l ∈ a.map View.Letter.l) :
        ∃ r s, z r s l ∧
          (∃ i, V.Eqv C.q u i ∧ V.sup C.q i r) ∧
          (∃ j, V.Eqv C.q v j ∧ V.sup C.q j s) := by
      have ok := good.1 _ hl
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hl
      obtain ⟨⟨i,j⟩,e,⟨ui,vj⟩,iu,jv⟩ := ps b hb
      change C.join i j = b.x at e
      have h := b.offered
      rw [(atNode b hb).1] at h
      have keep := C.down _ _ _ _ (Nat.le_refl _) hm h
      rw [← e] at keep
      obtain ⟨r,s,mul,left,right⟩ := C.split i j b.l ok keep
      exact ⟨r,s,mul,⟨i,⟨V.lower _ _ _ _ C.pos C.ready ui,
        V.lower _ _ _ _ C.pos C.ready iu⟩,left⟩,j,⟨V.lower _ _ _ _ C.pos C.ready vj,
        V.lower _ _ _ _ C.pos C.ready jv⟩,right⟩
    obtain ⟨l,r,lz,la,lb⟩ := collect _ _ _ root
    have children (s) (hs : s ∈ ts.map V.erase) :
        ∃ a b, Tree (Zip z) a b s ∧ V.Real C.q u a ∧ V.Real C.q v b := by
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hs
      exact splitLetters m hm u v w' t (good.2 _ (List.mem_map.mpr ⟨t,ht,rfl⟩))
        (sub t ht) (cs t ht)
    obtain ⟨as',bs,k,ra,rb⟩ := collect _ _ _ children
    rw [View.erase]
    refine ⟨_,_,.node lz (toGrove k),?_,?_⟩
    · rw [View.Real]; exact ⟨u,V.lower _ _ _ _ C.pos C.ready xu,la,ra⟩
    · rw [View.Real]; exact ⟨v,V.lower _ _ _ _ C.pos C.ready yv,lb,rb⟩
termination_by sizeOf t
decreasing_by
  have lt := List.sizeOf_lt_of_mem ht
  simp_wf; subst_vars; try simp only [Rose.node.sizeOf_spec]
  omega

/-- The height form of binary splitting. -/
theorem binaryHeight {H : Nat} (ht : ((scales V).ord C.ρ).Height H)
    (m : Nat) (x y : X) (t : Diagram L) (enough : C.ρ + 2*H - 1 ≤ m)
    (good : t.All (Every P)) (e : V.Real m (C.join x y) t) :
    ∃ a b, Tree (Zip z) a b t ∧ V.Real C.q x a ∧ V.Real C.q y b := by
  have := ht 0 x (.start x)
  have hr := Nat.le_trans C.pos C.ready
  obtain ⟨u,rfl,h⟩ := V.mark m m (by omega) (Nat.le_refl _) _ t e
  exact C.splitLetters m (by omega) x y _ u good h (C.tree ht enough x y u h)

/-- The machine can use the number of quotient points as a height bound. -/
theorem binary (m : Nat) (x y : X) (t : Diagram L) (enough : C.threshold ≤ m)
    (good : t.All (Every P)) (e : V.Real m (C.join x y) t) :
    ∃ a b, Tree (Zip z) a b t ∧ V.Real C.q x a ∧ V.Real C.q y b :=
  C.binaryHeight C.height m x y t enough good e
#print axioms binaryHeight
#print axioms binary
end Visits
end Direct
