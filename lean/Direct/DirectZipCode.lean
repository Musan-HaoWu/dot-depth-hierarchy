import DirectMonochrome
open LanguageBase.Generation LanguageBase.Generation.Ordinary
open LanguageBase.Generation.Effective
namespace DirectTests.Finite
open Precision Primrec
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z]
open Direct Direct.Shape Direct.Pool

open Limits
variable {A : Type}
def aligned (R : ℕ → ℕ → ℕ → Prop) (a b c : List ℕ) :=
  a.length = c.length ∧ b.length = c.length ∧
  ∀ i < c.length, R (readList a i) (readList b i) (readList c i)
theorem aligned_map {R : ℕ → ℕ → ℕ → Prop} {r : Op A} {f : A → ℕ}
    {a b c : List A}
    (p : ∀ x ∈ a, ∀ y ∈ b, ∀ z ∈ c, R (f x) (f y) (f z) ↔ r x y z) :
    aligned R (a.map f) (b.map f) (c.map f) ↔ Zip r a b c := by
  induction a generalizing b c with
  | nil =>
    cases b <;> cases c <;> simp [aligned]
    · exact Zip.nil
    all_goals intro h; cases h
  | cons x a ih =>
    cases b with
    | nil =>
      cases c <;> simp [aligned] <;> intro h <;> cases h
    | cons y b =>
      cases c with
      | nil => simp [aligned]; intro h; cases h
      | cons z c =>
        have h := p x List.mem_cons_self y List.mem_cons_self z List.mem_cons_self
        have t := ih (b := b) (c := c) (fun _ m _ n _ l => p _ (List.mem_cons_of_mem _ m)
          _ (List.mem_cons_of_mem _ n) _ (List.mem_cons_of_mem _ l))
        constructor
        · rintro ⟨e,d,l⟩
          exact .cons (h.mp (l 0 (Nat.succ_pos _))) (t.mp
            ⟨Nat.succ.inj e,Nat.succ.inj d,fun i m => l (i+1) (Nat.succ_lt_succ m)⟩)
        · intro g
          cases g with
          | cons k p =>
            obtain ⟨e,d,l⟩ := t.mpr p
            refine ⟨congrArg Nat.succ e,congrArg Nat.succ d,?_⟩
            rintro (_|i) m
            · exact h.mpr k
            · exact l i (Nat.lt_of_succ_lt_succ m)

theorem copy_map {R : ℕ → ℕ → Prop} {r : A → A → Prop} {f : A → ℕ} {a b : List A}
    (p : ∀ x ∈ a, ∀ y ∈ b, R (f x) (f y) ↔ r x y) :
    Copy R (a.map f) (b.map f) ↔ Copy r a b := by
  constructor
  · intro g x m
    obtain ⟨_,n,w⟩ := g _ (List.mem_map_of_mem m)
    obtain ⟨y,t,rfl⟩ := List.mem_map.mp n
    exact ⟨y,t,(p _ m _ t).mp w⟩
  · intro e _ g
    obtain ⟨x,m,rfl⟩ := List.mem_map.mp g
    obtain ⟨y,t,w⟩ := e x m
    exact ⟨_,List.mem_map_of_mem t,(p _ m _ t).mpr w⟩

abbrev Triple := Bool × ℕ × ℕ × ℕ
abbrev Double := Bool × ℕ × ℕ
def triple (l : List Triple) (r : Bool) (x y z : ℕ) := (r,x,y,z) ∈ l
def double (l : List Double) (r : Bool) (x y : ℕ) := (r,x,y) ∈ l

theorem aligned_pr {T : X → List Triple} {a b c : X → List ℕ}
    (t : Primrec T) (r : Bool) (u : Primrec a) (v : Primrec b) (w : Primrec c) :
    PrimrecPred fun x => aligned (triple (T x) r) (a x) (b x) (c x) := by
  unfold aligned
  apply PrimrecPred.and (Primrec.eq.comp (list_length.comp u) (list_length.comp w))
  apply PrimrecPred.and (Primrec.eq.comp (list_length.comp v) (list_length.comp w))
  apply prim_all_lt (list_length.comp w)
  exact mem_list.comp (pair (const r) (pair (read_pr (u.comp fst) snd)
    (pair (read_pr (v.comp fst) snd) (read_pr (w.comp fst) snd)))) (t.comp fst)

theorem copy_pr {T : X → List Double} {a b : X → List ℕ}
    (t : Primrec T) (r : Bool) (u : Primrec a) (v : Primrec b) :
    PrimrecPred fun x => Copy (double (T x) r) (a x) (b x) := by
  unfold Copy
  apply prim_all u
  apply prim_some (v.comp fst)
  exact mem_list.comp (pair (const r) (pair (snd.comp fst) snd)) (t.comp (fst.comp fst))

variable {M : Type} {B : Limits} {d j : ℕ} {a : Letter M} {f : M → ℕ}
theorem req_eq (p : active B (d+1) a) :
    requests (stamp B f (d+1) a) j = (a.req j).map (markTree B f d) := by
  by_cases m : j ≤ B.h
  · rw [requests,stamp,atSlot_eq m]
  · simp [requests,atSlot,label,stamp,spell,(outside p m).2,
      show (List.range (B.h+1))[j]? = none from List.getElem?_eq_none (by simp;omega)]
theorem param_eq (p : active B (d+1) a) :
    param (stamp B f (d+1) a) j = a.params j := by
  by_cases m : j ≤ B.h
  · rw [param,stamp,atSlot_eq m]
  · simp [param,atSlot,label,stamp,spell,(outside p m).1,
      show (List.range (B.h+1))[j]? = none from List.getElem?_eq_none (by simp;omega)]
theorem req_small {t} (p : active B (d+1) a) (m : t ∈ a.req j) :
    markTree B f d t < stamp B f (d+1) a := by
  obtain ⟨_,_,_,_,_,e⟩ := p
  exact req_lt (aboveSlot e m).2 m
end DirectTests.Finite
