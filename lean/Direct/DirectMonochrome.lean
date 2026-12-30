import DirectRecursor
open LanguageBase.Generation LanguageBase.Generation.Ordinary
open LanguageBase.Generation.Effective
namespace DirectTests.Finite
open Precision Primrec
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z]
open Direct Direct.Shape Direct.Pool

open Limits
variable {M : Type} {B : Limits} {d i j n : ℕ}

def active (B : Limits) (d : ℕ) (a : Letter M) :=
  ∃ i n, 1 ≤ i ∧ i ≤ B.h ∧ B.h < i+d ∧ B.legal B.h i n a
def actual (B : Limits) (d : ℕ) (t : Dia M) := t.All (Every (active B d))
theorem fits_actual {t : Dia M} (m : i ∈ low B.h) (p : B.fits i n t) : actual B B.h t := by
  obtain ⟨l,u⟩ := low_mem.mp m
  exact all_imp t p.2 (fun _ g a k => ⟨i,n,l,u,by omega,g.2 a k⟩)
theorem actual_node {a : List (Letter M)} {l} :
    actual B d (.node a l) ↔ Every (active B d) a ∧ ∀ t ∈ l, actual B d t := by
  rw [actual,Rose.All]; exact Iff.rfl
theorem deeper {a : Letter M} {t} (p : active B (d+1) a) (m : t ∈ a.req j) :
    actual B d t := by
  obtain ⟨i,n,_,_,s,g⟩ := p
  obtain ⟨l,u⟩ := aboveSlot g m
  exact all_imp _ ((B.nested _ _ g j).2 _ m).2
    (fun _ e b r => ⟨j,a.params j,by omega,u,by omega,e.2 b r⟩)
theorem outside {a : Letter M} (p : active B d a) (m : ¬j ≤ B.h) :
    a.params j = 0 ∧ a.req j = [] := by
  obtain ⟨i,n,_,_,_,g⟩ := p
  exact emptyOutside g (fun e => m (mem_above.mp e).2)
theorem active_zero {a : Letter M} (p : active B 0 a) : False := by
  obtain ⟨_,_,_,_,_,_⟩ := p
  omega

abbrev MonoCell := Bool × ℕ
def monoStep (s h : ℕ) (p : List MonoCell) (a : MonoCell) :=
  (a.1 = true ∧ color a.2 = s ∧ ∀ j < h+1, ∀ t ∈ requests a.2 j, (false,t) ∈ p) ∨
  (a.1 = false ∧ (∀ u ∈ roots a.2, (true,u) ∈ p) ∧ ∀ t ∈ sons a.2, (false,t) ∈ p)

noncomputable def monoList (s h b : ℕ) := rounds ([true,false].product (List.range (b+1))) (monoStep s h)
def monoCheck (s h t : ℕ) := (false,t) ∈ monoList s h t (t+1)

theorem mono_pr {s h t : X → ℕ} (p : Primrec s) (a : Primrec h) (b : Primrec t) :
    PrimrecPred fun x => monoCheck (s x) (h x) (t x) := by
  apply mem_list.comp (pair (const false) b)
  apply rounds_pr (F := fun x => monoStep (s x) (h x))
    (product_pr (const [true,false]) (list_range.comp (nat_add.comp b (const 1))))
    _ (nat_add.comp b (const 1))
  unfold monoStep
  apply PrimrecPred.or
  · apply PrimrecPred.and (Primrec.eq.comp (fst.comp snd) (const true))
    apply PrimrecPred.and (Primrec.eq.comp (color_pr (snd.comp snd)) (p.comp (fst.comp fst)))
    apply prim_all_lt (nat_add.comp (a.comp (fst.comp fst)) (const 1))
    apply prim_all (snd.comp (atSlot_pr (snd.comp (snd.comp fst)) snd))
    exact mem_list.comp (pair (const false) snd) (snd.comp (fst.comp (fst.comp fst)))
  · apply PrimrecPred.and (Primrec.eq.comp (fst.comp snd) (const false))
    apply PrimrecPred.and
    · apply prim_all (roots_pr (snd.comp snd))
      exact mem_list.comp (pair (const true) snd) (snd.comp (fst.comp fst))
    · apply prim_all (sons_pr (snd.comp snd))
      exact mem_list.comp (pair (const false) snd) (snd.comp (fst.comp fst))

variable {f : M → ℕ}
abbrev stamp (B : Limits) (f : M → ℕ) (d : ℕ) := spell f B.h d
abbrev markTree (B : Limits) (f : M → ℕ) (d : ℕ) := tree (stamp B f d)

theorem mono_spec (u : Function.Injective f) (s : M) (B : Limits) (b l : ℕ) :
    let T := monoList (f s) B.h b l
    (∀ d a, active B d a → stamp B f d a ≤ b → stamp B f d a < l →
      ((true,stamp B f d a) ∈ T ↔ single s d a)) ∧
    ∀ d t, actual B d t → markTree B f d t ≤ b → markTree B f d t < l →
      ((false,markTree B f d t) ∈ T ↔ t.All (Every (single s d))) := by
  induction l with
  | zero => exact ⟨fun _ _ _ _ w => by omega,fun _ _ _ _ w => by omega⟩
  | succ l ih =>
    have step (r : Bool) (t : ℕ) (k : t ≤ b) :
        (r,t) ∈ monoList (f s) B.h b (l+1) ↔ monoStep (f s) B.h (monoList (f s) B.h b l) (r,t) :=
      next_round (List.mem_product.mpr ⟨by cases r <;> simp,List.mem_range.mpr (by omega)⟩)
    constructor
    · intro d a p q z
      cases d with
      | zero => exact False.elim (active_zero p)
      | succ d =>
        rw [step _ _ q]
        simp only [monoStep,stamp,color_eq,u.eq_iff,true_and,Bool.true_eq_false,false_and,or_false,single]
        apply and_congr_right
        intro _
        have sub (j) (r : j ≤ B.h) (t) (m : t ∈ a.req j) :=
          ih.2 d t (deeper p m) (Nat.le_trans (req_lt (f := f) (d := d) r m).le q)
            (Nat.lt_of_lt_of_le (req_lt r m) (Nat.le_of_lt_succ z))
        constructor
        · intro w j t m
          by_cases r : j ≤ B.h
          · have v := w j (by omega)
            rw [requests,atSlot_eq r] at v
            exact (sub j r t m).mp (v _ (List.mem_map_of_mem m))
          rw [(outside p r).2] at m; contradiction
        · intro w j r
          have h : j ≤ B.h := by omega
          rw [requests,atSlot_eq h]
          intro y m
          obtain ⟨t,e,rfl⟩ := List.mem_map.mp m
          exact (sub _ h _ e).mpr (w _ _ e)
    · rintro d ⟨a,ts⟩ p q z
      rw [step _ _ q]
      obtain ⟨g,c⟩ := actual_node.mp p
      simp only [monoStep,markTree,root_eq,sons_eq,Bool.false_eq_true,false_and,false_or,
        true_and,Rose.All,List.forall_mem_map]
      apply and_congr
      · apply forall_congr'
        intro x
        apply forall_congr'
        intro m
        have lt : stamp B f d x < markTree B f d (.node a ts) := root_lt m
        exact ih.1 _ _ (g x m) (by omega) (by omega)
      · apply forall_congr'
        intro x
        apply forall_congr'
        intro m
        have lt : markTree B f d x < markTree B f d (.node a ts) := son_lt m
        exact ih.2 _ _ (c x m) (by omega) (by omega)
theorem mono_iff (u : Function.Injective f) (s : M) {t} (p : actual B B.h t) :
    monoCheck (f s) B.h (markTree B f B.h t) ↔ t.All (Every (single s B.h)) :=
  (mono_spec u s B _ _).2 _ _ p le_rfl (Nat.lt_succ_self _)
end DirectTests.Finite
