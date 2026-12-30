import DirectTreeCodes
open LanguageBase.Generation LanguageBase.Generation.Ordinary
open LanguageBase.Generation.Effective
namespace DirectTests.Finite
open Precision Primrec
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z]
open Direct Direct.Shape Direct.Pool

variable {A D : Type}
def combos (R : List (List D)) : List (List D) :=
  R.foldr (fun l k => l.flatMap (fun a => k.map (a :: ·))) [[]]
theorem combos_pr {r : X → List (List Y)} (p : Primrec r) :
    Primrec (fun x => combos (r x)) :=
  list_foldr (h := fun (_ : X) (z : List Y × List (List Y)) => z.1.flatMap fun a => z.2.map (a :: ·)) p (const [[]])
    (list_flatMap (fst.comp snd)
      (list_map (snd.comp (snd.comp fst)) (list_cons.comp (snd.comp fst) snd).to₂).to₂).to₂

theorem combine {I : List ℕ} {g : ℕ → List D} {f : ℕ → D}
    (p : ∀ i ∈ I, f i ∈ g i) : I.map f ∈ combos (I.map g) := by
  induction I with
  | nil => exact List.mem_cons_self
  | cons i I ih =>
    exact List.mem_flatMap.mpr ⟨_,p i List.mem_cons_self,List.mem_map.mpr
      ⟨_,ih (fun j m => p j (List.mem_cons_of_mem _ m)),rfl⟩⟩

theorem separate {I : List ℕ} {g : ℕ → List D} (u : I.Nodup)
    {l : List D} (p : l ∈ combos (I.map g)) (f : ℕ → A → D) (P : ℕ → A → Prop)
    (sound : ∀ i ∈ I, ∀ d ∈ g i, ∃ a, P i a ∧ f i a = d) (a₀ : A) :
    ∃ r : ℕ → A, (∀ i ∈ I, P i (r i)) ∧ (∀ i, i ∉ I → r i = a₀) ∧
      I.map (fun i => f i (r i)) = l := by
  induction I generalizing l with
  | nil =>
    have e : l = [] := List.mem_singleton.mp p
    exact ⟨fun _ => a₀,by simp,fun _ _ => rfl,e.symm⟩
  | cons i I ih =>
    obtain ⟨no,u⟩ := List.nodup_cons.mp u
    change l ∈ (g i).flatMap (fun a => (combos (I.map g)).map (a :: ·)) at p
    obtain ⟨d,m,t⟩ := List.mem_flatMap.mp p
    obtain ⟨a,h,rfl⟩ := sound _ List.mem_cons_self d m
    obtain ⟨l,w,rfl⟩ := List.mem_map.mp t
    obtain ⟨r,b,c,e⟩ := ih u w (fun j k => sound j (List.mem_cons_of_mem _ k))
    refine ⟨fun j => if j = i then a else r j,?_,?_,?_⟩
    · intro j n
      rcases List.mem_cons.mp n with rfl|n
      · simpa
      · have z : j ≠ i := fun e => no (e ▸ n)
        simpa only [if_neg z] using b j n
    · intro j n
      simp only [List.mem_cons,not_or] at n
      exact (if_neg n.1).trans (c j n.2)
    · simp only [List.map_cons,if_true]
      apply congrArg (List.cons _)
      refine Eq.trans (List.map_congr_left ?_) e
      intro j m
      simp only [if_neg (show j ≠ i from fun e => no (e ▸ m))]

theorem stabilize {M : Type} {B : Limits} {i n r s : ℕ} {l : Letter M}
    (p : B.legal r i n l) (hi : 1 ≤ i) (top : i ≤ B.h) (d : B.h < i + s) :
    B.legal s i n l := by
  induction r generalizing s i n l with
  | zero => exact False.elim p
  | succ r ih =>
    cases s with
    | zero => omega
    | succ s =>
      rw [Limits.legal] at p ⊢
      intro j
      refine ⟨(p j).1,(p j).2.1,?_⟩
      intro t m
      have big : i < j ∧ j ≤ B.h := by
        by_contra e
        have z := List.eq_nil_of_length_eq_zero ((if_neg e).mp (p j).1).2
        rw [z] at m; contradiction
      obtain ⟨g,h⟩ := (p j).2.2 t m
      exact ⟨g,all_imp _ h (fun _ q => ⟨q.1,fun a w =>
        ih (q.2 a w) (by omega) (by omega) (by omega)⟩)⟩

end DirectTests.Finite
