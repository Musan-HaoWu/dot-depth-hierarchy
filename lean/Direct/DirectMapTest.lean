import DirectProductTest
open LanguageBase.Generation LanguageBase.Generation.Ordinary
open LanguageBase.Generation.Effective
namespace DirectTests.Finite
open Precision Primrec
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z]
open Direct Direct.Shape Direct.Pool

variable {M : Type} {B : Limits} {f : M → ℕ}
theorem existsMap {U V : Type} {f : U → V} {l : List U} {P : V → Prop} :
    (∃ y ∈ l.map f, P y) ↔ ∃ x ∈ l, P (f x) := by
  constructor
  · rintro ⟨_,m,e⟩
    obtain ⟨x,n,rfl⟩ := List.mem_map.mp m
    exact ⟨x,n,e⟩
  · rintro ⟨x,m,e⟩; exact ⟨_,List.mem_map_of_mem m,e⟩
theorem maps_step {r : M → M → Prop} {a b : M} {s t} :
    Maps r (.node a s) (.node b t) ↔
      (∃ y ∈ t, Maps r (.node a s) y) ∨ (r a b ∧ ∀ x ∈ s, Maps r x (.node b t)) := by
  constructor
  · intro p
    cases p with
    | dive m g => exact .inl ⟨_,m,g⟩
    | root p q => exact .inr ⟨p,q⟩
  · rintro (⟨_,m,g⟩|⟨p,q⟩)
    · exact .dive m g
    · exact .root p q

theorem map_spec (h : Function.Injective f) (B : Limits) (k m n : ℕ) :
    let T := doubles B.h k m n
    (∀ d a b, active B d a → active B d b →
      stamp B f d a + stamp B f d b ≤ m →
      stamp B f d a + stamp B f d b < n →
      (double T true (stamp B f d a) (stamp B f d b) ↔ Letter.cmp (min · k) d a b)) ∧
    ∀ d a b, actual B d a → actual B d b →
      markTree B f d a + markTree B f d b ≤ m →
      markTree B f d a + markTree B f d b < n →
      (double T false (markTree B f d a) (markTree B f d b) ↔ into d (min · k) a b) := by
  induction n with
  | zero => exact ⟨fun _ _ _ _ _ _ w => by omega,fun _ _ _ _ _ _ w => by omega⟩
  | succ n ih =>
    have step (r : Bool) (a b) (z : a+b ≤ m) :
        double (doubles B.h k m (n+1)) r a b ↔ mapStep B.h k (doubles B.h k m n) r a b :=
      next_round (F := fun l (t : Double) => mapStep B.h k l t.1 t.2.1 t.2.2)
        (n := n) (a := (r,a,b))
        (D := [true,false].product ((List.range (m+1)).product (List.range (m+1))))
        (List.mem_product.mpr ⟨by cases r <;> simp,
          List.mem_product.mpr ⟨List.mem_range.mpr (by omega),List.mem_range.mpr (by omega)⟩⟩)
    constructor
    · intro d a b p q g w
      cases d with
      | zero => exact False.elim (active_zero p)
      | succ d =>
        rw [step _ _ _ g,Letter.cmp]
        simp only [mapStep,true_and,Bool.true_eq_false,false_and,or_false]
        have color' (a) : color (stamp B f (d+1) a) = f a.image := color_eq
        rw [color',color',h.eq_iff]
        apply and_congr_right
        intro _
        have sub (j) :
            Copy (double (doubles B.h k m n) false) (requests (stamp B f (d+1) a) j)
              (requests (stamp B f (d+1) b) j) ↔
            Copy (into d (min · k)) (a.req j) (b.req j) := by
          rw [req_eq p,req_eq q]
          apply copy_map
          intro s l t v
          have sa := req_small (f := f) p l
          have tb := req_small (f := f) q v
          exact ih.2 d s t (deeper p l) (deeper q v) (by omega) (by omega)
        simp only [param_eq p,param_eq q,sub]
        constructor
        · intro e
          have all (j : ℕ) : min (a.params j) k = b.params j ∧
              Copy (into d (min · k)) (a.req j) (b.req j) := by
            by_cases z : j ≤ B.h
            · exact e j (by omega)
            simp [(outside p z).1,(outside q z).1,(outside p z).2,Copy]
          exact ⟨fun j => (all j).1,fun j => (all j).2⟩
        · exact fun e j _ => ⟨e.1 j,e.2 j⟩
    · rintro d ⟨a,s⟩ ⟨b,t⟩ p q g w
      obtain ⟨pa,ps⟩ := actual_node.mp p
      obtain ⟨qb,qt⟩ := actual_node.mp q
      rw [step _ _ _ g,into,maps_step]
      simp only [mapStep,Bool.false_eq_true,false_and,false_or,true_and,markTree,root_eq,sons_eq,
        List.forall_mem_map,existsMap]
      apply or_congr
      · apply exists_congr
        intro y
        apply and_congr_right
        intro l
        have by' : markTree B f d y < markTree B f d (.node b t) := son_lt l
        exact ih.2 d _ _ p (qt _ l) (by omega) (by omega)
      apply and_congr
      · apply copy_map
        intro x l y v
        have ax : stamp B f d x < markTree B f d (.node a s) := root_lt l
        have by' : stamp B f d y < markTree B f d (.node b t) := root_lt v
        exact ih.1 d x y (pa _ l) (qb _ v) (by omega) (by omega)
      · apply forall_congr'
        intro x
        apply forall_congr'
        intro l
        have ax : markTree B f d x < markTree B f d (.node a s) := son_lt l
        exact ih.2 d _ _ (ps _ l) q (by omega) (by omega)

theorem map_iff (h : Function.Injective f) {a b} (p : actual B B.h a) (q : actual B B.h b) (k : ℕ) :
    mapTest B.h k (markTree B f B.h a) (markTree B f B.h b) ↔ into B.h (min · k) a b :=
  (map_spec h B k _ _).2 _ _ _ p q le_rfl (Nat.lt_succ_self _)
#print axioms prod_iff
#print axioms map_iff
end DirectTests.Finite
