import DirectShapeTests
open LanguageBase.Generation LanguageBase.Generation.Ordinary
open LanguageBase.Generation.Effective
namespace DirectTests.Finite
open Precision Primrec
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z]
open Direct Direct.Shape Direct.Pool

variable {M : Type} [TCS178.Sem M] {B : Limits} {x : Input} {f : M → ℕ}

omit [TCS178.Sem M] in
theorem tree_step {r : Op M} {a b c : M} {s t u} :
    Tree r (.node a s) (.node b t) (.node c u) ↔ r a b c ∧ Zip (Tree r) s t u := by
  constructor
  · intro p; cases p with | node h g => exact ⟨h,g.zip⟩
  · exact fun p => .node p.1 (toGrove p.2)

def reflects (x : Input) (f : M → ℕ) :=
  ∀ a b c, mulCode x 0 (f a) (f b) (f c) ↔ a*b = c

theorem prod_spec (h : reflects x f) (height : B.h = x.2.1) (m n : ℕ) :
    let T := triples x m n
    (∀ d a b c, active B d a → active B d b → active B d c →
      stamp B f d a + stamp B f d b + stamp B f d c ≤ m →
      stamp B f d a + stamp B f d b + stamp B f d c < n →
      (triple T true (stamp B f d a) (stamp B f d b) (stamp B f d c) ↔ Letter.mul d a b c)) ∧
    ∀ d a b c, actual B d a → actual B d b → actual B d c →
      markTree B f d a + markTree B f d b + markTree B f d c ≤ m →
      markTree B f d a + markTree B f d b + markTree B f d c < n →
      (triple T false (markTree B f d a) (markTree B f d b) (markTree B f d c) ↔ prodD d a b c) := by
  induction n with
  | zero => exact ⟨fun _ _ _ _ _ _ _ _ w => by omega,fun _ _ _ _ _ _ _ _ w => by omega⟩
  | succ n ih =>
    have step (r : Bool) (a b c) (z : a+b+c ≤ m) :
        triple (triples x m (n+1)) r a b c ↔ prodStep x (triples x m n) r a b c :=
      next_round (F := fun l (t : Triple) => prodStep x l t.1 t.2.1 t.2.2.1 t.2.2.2)
        (n := n) (a := (r,a,b,c))
        (D := [true,false].product ((List.range (m+1)).product
          ((List.range (m+1)).product (List.range (m+1)))))
        (List.mem_product.mpr ⟨by cases r <;> simp,
        List.mem_product.mpr ⟨List.mem_range.mpr (by omega),
          List.mem_product.mpr ⟨List.mem_range.mpr (by omega),List.mem_range.mpr (by omega)⟩⟩⟩)
    constructor
    · intro d a b c p q r g w
      cases d with
      | zero => exact False.elim (active_zero p)
      | succ d =>
        rw [step _ _ _ _ g,Letter.mul]
        simp only [prodStep,← height,true_and,Bool.true_eq_false,false_and,or_false]
        have color' (a) : color (stamp B f (d+1) a) = f a.image := color_eq
        rw [color',color',color',h]
        apply and_congr_right
        intro _
        have sub (j) :
            aligned (triple (triples x m n) false) (requests (stamp B f (d+1) a) j)
              (requests (stamp B f (d+1) b) j) (requests (stamp B f (d+1) c) j) ↔
            Zip (prodD d) (a.req j) (b.req j) (c.req j) := by
          rw [req_eq p,req_eq q,req_eq r]
          apply aligned_map
          intro s l t k u e
          have sa := req_small (f := f) p l
          have tb := req_small (f := f) q k
          have uc := req_small (f := f) r e
          exact ih.2 d s t u (deeper p l) (deeper q k) (deeper r e) (by omega) (by omega)
        simp only [param_eq p,param_eq q,param_eq r,sub]
        constructor
        · intro e
          have all (j : ℕ) : a.params j = b.params j ∧ a.params j = c.params j ∧
              Zip (prodD d) (a.req j) (b.req j) (c.req j) := by
            by_cases z : j ≤ B.h
            · exact e j (by omega)
            rw [(outside p z).1,(outside q z).1,(outside r z).1,
              (outside p z).2,(outside q z).2,(outside r z).2]
            exact ⟨rfl,rfl,.nil⟩
          exact ⟨funext (fun j => (all j).1),funext (fun j => (all j).2.1),fun j => (all j).2.2⟩
        · exact fun e j _ => ⟨congrFun e.1 j,congrFun e.2.1 j,e.2.2 j⟩
    · rintro d ⟨a,s⟩ ⟨b,t⟩ ⟨c,u⟩ p q r g w
      obtain ⟨pa,ps⟩ := actual_node.mp p
      obtain ⟨qb,qt⟩ := actual_node.mp q
      obtain ⟨rc,ru⟩ := actual_node.mp r
      rw [step _ _ _ _ g,prodD,tree_step]
      simp only [prodStep,Bool.false_eq_true,false_and,false_or,true_and,markTree,root_eq,sons_eq]
      apply and_congr
      · apply aligned_map
        intro x l y k z e
        have ax : stamp B f d x < markTree B f d (.node a s) := root_lt l
        have by' : stamp B f d y < markTree B f d (.node b t) := root_lt k
        have cz : stamp B f d z < markTree B f d (.node c u) := root_lt e
        exact ih.1 d x y z (pa _ l) (qb _ k) (rc _ e) (by omega) (by omega)
      · apply aligned_map
        intro x l y k z e
        have ax : markTree B f d x < markTree B f d (.node a s) := son_lt l
        have by' : markTree B f d y < markTree B f d (.node b t) := son_lt k
        have cz : markTree B f d z < markTree B f d (.node c u) := son_lt e
        exact ih.2 d x y z (ps _ l) (qt _ k) (ru _ e) (by omega) (by omega)
theorem prod_iff (h : reflects x f) (height : B.h = x.2.1) {a b c}
    (p : actual B B.h a) (q : actual B B.h b) (r : actual B B.h c) :
    prodTest x (markTree B f B.h a) (markTree B f B.h b) (markTree B f B.h c) ↔ prodD B.h a b c :=
  (prod_spec h height _ _).2 _ _ _ _ p q r le_rfl (Nat.lt_succ_self _)
end DirectTests.Finite
