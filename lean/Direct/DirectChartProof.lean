import DirectChart
open LanguageBase.Generation LanguageBase.Generation.Ordinary
open LanguageBase.Generation.Effective
namespace DirectTests.Finite
open Precision Primrec
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z]

open Set
variable {a d : ℕ} {u v : Word a}
theorem shortCode (w : Word a) :
    (code w).length = 1 ↔ ∃ b : Fin a, w = FreeMonoid.of b := by
  constructor
  · intro p
    rw [code,List.length_map] at p
    obtain ⟨b,g⟩ := List.length_eq_one_iff.mp p
    exact ⟨b,FreeMonoid.toList.injective g⟩
  · rintro ⟨b,rfl⟩
    exact rfl

def splits (P : Word a → Word a → Prop) (u v : Word a) :=
  ∀ s t, s*t = u → ∃ b c, b*c = v ∧ P s b ∧ P t c

theorem cuts_iff {R : C → C → Prop} {P : Word a → Word a → Prop}
    (hu : (code u).length ≤ d) (hv : (code v).length ≤ d)
    (h : ∀ s t : Word a, (code s).length ≤ d → (code t).length ≤ d →
      (R (code s) (code t) ↔ P s t)) :
    cuts (box a d) R (code u) (code v) ↔ splits P u v := by
  constructor
  · rintro f s t rfl
    rw [catCode,List.length_append] at hu
    obtain ⟨p,_,q,_,pq,l,r⟩ := f _ (inside s (by omega)) _ (inside t (by omega)) (catCode s t).symm
    obtain ⟨b,c,rfl,rfl,rfl⟩ := splitCode pq
    rw [catCode,List.length_append] at hv
    exact ⟨b,c,rfl,(h s b (by omega) (by omega)).mp l,(h t c (by omega) (by omega)).mp r⟩
  · intro f p _ q _ e
    obtain ⟨s,t,rfl,rfl,rfl⟩ := splitCode e
    obtain ⟨b,c,rfl,l,r⟩ := f s t rfl
    rw [catCode,List.length_append] at hu hv
    exact ⟨_,inside b (by omega),_,inside c (by omega),(catCode b c).symm,
      (h s b (by omega) (by omega)).mpr l,(h t c (by omega) (by omega)).mpr r⟩

theorem pos_iff (i n : ℕ) :
    Theory (pos (Fin a) (i+1) n) u v ↔
    Theory (pos (Fin a) i n) u v ∧ Theory (pos (Fin a) i n) v u ∧
      ((n = 0 ∧ ((code u).length = 1 → code u = code v)) ∨
       (0 < n ∧ splits (Theory (pos (Fin a) (i+1) (n-1))) u v)) := by
  constructor
  · intro p
    refine ⟨descend p,lower (Nat.lt_succ_self _) p,?_⟩
    cases n with
    | zero =>
      refine .inl ⟨rfl,fun e => ?_⟩
      obtain ⟨b,rfl⟩ := (shortCode u).mp e
      have q : v = FreeMonoid.of b := p _ (marker b i 0) rfl
      rw [q]
    | succ n =>
      refine .inr ⟨by omega,?_⟩
      rintro s t rfl
      exact cut i n s t v p
  · rintro ⟨p,q,r⟩
    have base : Theory (B (Fin a) i n) u v := by
      cases i with
      | zero => exact p
      | succ j => exact BoolExpr.theory.mpr ⟨p,q⟩
    cases n with
    | zero =>
      have s := (r.resolve_right (fun h => by omega)).2
      apply lat_theory
      rintro L (g|⟨b,rfl⟩) e
      · exact base L g e
      change u = FreeMonoid.of b at e
      exact (inject (s ((shortCode u).mpr ⟨b,e⟩))).symm.trans e
    | succ n =>
      have s := (r.resolve_left (fun h => by omega)).2
      apply lat_theory
      rintro L (g|⟨_,m,_,t,rfl⟩) e
      · exact base L g e
      obtain ⟨w,l,z,k,g⟩ := e
      obtain ⟨b,c,f,h,j⟩ := s w z g
      exact ⟨b,h _ m l,c,j _ t k,f⟩

theorem chart_iff {I N i n fuel : ℕ} (hi : i ≤ I) (hn : n ≤ N)
    (hu : (code u).length ≤ d) (hv : (code v).length ≤ d) (time : i+n < fuel) :
    (i,n,code u,code v) ∈ chart I N (box a d) fuel ↔ Theory (pos (Fin a) i n) u v := by
  classical
  induction fuel generalizing i n u v with
  | zero => omega
  | succ f ih =>
    have key : (i,n,code u,code v) ∈ keys I N (box a d) := by
      exact List.mem_product.mpr ⟨List.mem_range.mpr (by omega),
        List.mem_product.mpr ⟨List.mem_range.mpr (by omega),List.mem_product.mpr
          ⟨inside u hu,inside v hv⟩⟩⟩
    let T := chart I N (box a d) f
    change (i,n,code u,code v) ∈ (keys I N (box a d)).filter
      (fun z => decide (entry (box a d) T z.1 z.2.1 z.2.2.1 z.2.2.2)) ↔ _
    rw [List.mem_filter,decide_eq_true_eq,and_iff_right key]
    change entry (box a d) T i n (code u) (code v) ↔ _
    cases i with
    | zero =>
      change entry _ _ 0 n _ _ ↔ Theory (initial _) u v
      have z (w : Word a) : code w = [] ↔ w = 1 := ⟨fun e => inject e,fun e => e ▸ rfl⟩
      simp [entry,initial_theory,z]
    | succ i =>
      rw [pos_iff]
      simp only [entry,Nat.succ_ne_zero, false_and, false_or, Nat.succ_pos,
        true_and,Nat.add_sub_cancel,T,ih (i := i) (by omega) hn hu hv (by omega),
        ih (i := i) (by omega) hn hv hu (by omega)]
      cases n with
      | zero => simp
      | succ n =>
        simp only [Nat.succ_ne_zero,false_and,false_or,Nat.succ_pos,true_and,Nat.add_sub_cancel]
        rw [cuts_iff (P := Theory (pos (Fin a) (i+1) n)) hu hv
          (fun s t l r => ih hi (by omega) l r (by omega))]

noncomputable def test (a i n : ℕ) (u v : C) :=
  (i,n,u,v) ∈ chart i n (box a (u.length + v.length)) (i+n+1)
theorem test_iff (i n) : test a i n (code u) (code v) ↔ Theory (pos (Fin a) i n) u v :=
  chart_iff le_rfl le_rfl (by omega) (by omega) (by omega)

theorem test_pr {a i n : X → ℕ} {u v : X → C} (b : Primrec a)
    (g : Primrec i) (c : Primrec n) (s : Primrec u) (t : Primrec v) :
    PrimrecPred fun x => test (a x) (i x) (n x) (u x) (v x) :=
  mem_list.comp (pair g (pair c (pair s t))) (chart_pr g c (lists_pr (list_range.comp b)
    (nat_add.comp (list_length.comp s) (list_length.comp t))) (nat_add.comp
      (nat_add.comp g c) (const 1)))
end DirectTests.Finite
