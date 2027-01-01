import V7Machine
import DirectCodes
open LanguageBase.Generation LanguageBase.Generation.Ordinary
open LanguageBase.Generation.Effective
namespace DirectTests.Finite
open Precision Primrec
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z]

abbrev C := List ℕ

theorem product_pr {A : X → List Y} {B : X → List Z} (a : Primrec A) (b : Primrec B) :
    Primrec fun x => (A x).product (B x) :=
  list_flatMap a (list_map (b.comp fst) (pair (snd.comp fst) snd).to₂).to₂

theorem lists_pr {P : X → List Y} {n : X → ℕ} (p : Primrec P) (m : Primrec n) :
    Primrec fun x => Direct.Pool.lists (P x) (n x) := by
  let f : X → ℕ × List (List Y) → List (List Y) :=
    fun x s => [] :: (P x).flatMap (fun a => s.2.map (a :: ·))
  have t : Primrec₂ f :=
    (list_cons.comp (const []) (list_flatMap (p.comp fst)
      (list_map (snd.comp (snd.comp fst)) (list_cons.comp (snd.comp fst) snd).to₂).to₂)).to₂
  apply ((nat_rec (const [[]]) t).comp Primrec.id m).of_eq
  intro x
  generalize n x = k
  induction k with
  | zero => rfl
  | succ k ih => simp only [Direct.Pool.lists, f, id_eq] at *; rw [ih]

theorem step_pr {D : X → Program} {s a : X → ℕ} (d : Primrec D)
    (u : Primrec s) (b : Primrec a) :
    Primrec (fun x => (D x).step (s x) (a x)) :=
  option_getD.comp (list_getElem?.comp
    (option_getD.comp (list_getElem?.comp (snd.comp d) u) (const [])) b) (const 0)

theorem states_pr {D : X → Program} (d : Primrec D) :
    Primrec (fun x => (D x).states) :=
  list_cons.comp (fst.comp d) (list_cons.comp (const 0) (list_flatten.comp (snd.comp d)))

def exec (D : Program) (s : ℕ) (u : C) := u.foldl D.step s
theorem exec_pr {D : X → Program} {s : X → ℕ} {u : X → C}
    (d : Primrec D) (a : Primrec s) (b : Primrec u) :
    Primrec fun x => exec (D x) (s x) (u x) :=
  list_foldl (h := fun x z => (D x).step z.1 z.2) b a
    (step_pr (d.comp fst) (fst.comp snd) (snd.comp snd)).to₂

variable {a : ℕ}
def code (u : Word a) : C := u.toList.map Fin.val

@[simp] theorem nil : code (1 : Word a) = [] := rfl
@[simp] theorem letter (b : Fin a) : code (FreeMonoid.of b) = [b.val] := rfl
@[simp] theorem catCode (u v : Word a) : code (u*v) = code u ++ code v := by
  simp [code]
theorem exec_code (D : Program) (s : ℕ) (u : Word a) :
    exec D s (code u) = run D.step s u := by simp [exec,code,run,List.foldl_map]
theorem output (D : Program) (u : Word a) :
    exec D D.1 (code u) = D.eval u := exec_code _ _ _

theorem inject : Function.Injective (@code a) := by
  intro u v e
  exact FreeMonoid.toList.injective (List.map_injective_iff.mpr Fin.val_injective e)
theorem splitCode {l r : C} {w : Word a} (h : l ++ r = code w) :
    ∃ u v : Word a, u*v = w ∧ code u = l ∧ code v = r := by
  obtain ⟨s,t,g,f,d⟩ := List.append_eq_map_iff.mp h
  exact ⟨FreeMonoid.ofList s,FreeMonoid.ofList t,
    FreeMonoid.toList.injective g.symm, f,d⟩
def valid (a : ℕ) (l : C) := ∀ i ∈ l, i < a
theorem valid_iff (l : C) : valid a l ↔ ∃ u : Word a, code u = l := by
  constructor
  · intro h
    induction l with
    | nil => exact ⟨1,rfl⟩
    | cons b l ih =>
      obtain ⟨v,rfl⟩ := ih (fun i m => h i (List.mem_cons_of_mem _ m))
      exact ⟨FreeMonoid.of (⟨b,h b List.mem_cons_self⟩ : Fin a) * v,rfl⟩
  · rintro ⟨u,rfl⟩ i m
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp m
    exact b.isLt

def box (a n : ℕ) := Direct.Pool.lists (List.range a) n
theorem inside (w : Word a) {n} (h : (code w).length ≤ n) : code w ∈ box a n :=
  Direct.Pool.lists_ok _ _ _ h (fun i m => List.mem_range.mpr
    ((valid_iff _).mpr ⟨w,rfl⟩ i m))
def action (D : Program) (u v : C) :=
  ∀ s ∈ D.states, exec D s u = exec D s v

theorem action_pr {D : X → Program} {u v : X → C}
    (p : Primrec D) (f : Primrec u) (g : Primrec v) :
    PrimrecPred fun z => action (D z) (u z) (v z) := by
  unfold action
  apply prim_all (states_pr p)
  exact Primrec.eq.comp (exec_pr (p.comp fst) snd (f.comp fst))
    (exec_pr (p.comp fst) snd (g.comp fst))

theorem act_run {a : ℕ} (D : Program) (s : D.State) (w : Word a) :
    ((D.trans a w).act s).val = run D.step s.val w := by
  induction w using word_induction with
  | nil => rw [map_one]; rfl
  | snoc u b ih =>
    rw [run_snoc,← ih,map_mul,Program.trans,FreeMonoid.lift_eval_of]
    rfl

theorem action_iff {a : ℕ} (D : Program) (s t : Word a) :
    action D (code s) (code t) ↔ D.trans a s = D.trans a t := by
  constructor
  · intro p
    have e : (D.trans a s).act = (D.trans a t).act := by
      funext i
      apply Subtype.ext
      rw [act_run,act_run,← exec_code,← exec_code]
      exact p i.val i.property
    exact congrArg Action.mk e
  · intro e i hi
    rw [exec_code,exec_code,← act_run D (⟨i,hi⟩ : D.State),
      ← act_run D (⟨i,hi⟩ : D.State), e]

end DirectTests.Finite
