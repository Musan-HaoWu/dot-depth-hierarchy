import DirectTransitions
open LanguageBase.Generation LanguageBase.Generation.Ordinary
open LanguageBase.Generation.Effective
namespace DirectTests.Finite
open Precision Primrec
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z]
open Direct Direct.Shape Direct.Pool
open Limits
open TCS178

def generate (c : Config) (T : SupplyTable) (p : Raw → Prop) (r : Raw) :=
  p r ∨ startCode c r ∨ ∃ u ∈ domain c, p u ∧
    ((∃ v ∈ domain c, p v ∧ byProduct c r u v) ∨
      ∃ i < ht c+1, byRaise c T r u i)

noncomputable def jointCode (c : Config) (T : SupplyTable) :=
  rounds (domain c) (fun l => generate c T (· ∈ l)) (domain c).length

def saturate (c : Config) (T : SupplyTable) : Operator Raw where
  next p r := p r ∨ r ∈ domain c ∧ generate c T p r
  keep _ _ := Or.inl
  mono := by
    intro p q e r h
    rcases h with a|⟨m,a|a|⟨u,b,d,g⟩⟩
    · exact .inl (e _ a)
    · exact .inl (e _ a)
    · exact .inr ⟨m,.inr (.inl a)⟩
    refine .inr ⟨m,.inr (.inr ⟨u,b,e _ d,?_⟩)⟩
    rcases g with ⟨v,l,t,w⟩|a
    · exact .inl ⟨v,l,e _ t,w⟩
    · exact .inr a

variable {M U : Type} [TCS178.Sem M] [TCS178.Sem U]
    {B : Limits} {k : ℕ} {α : U → M} {F : Stage B k α}
    {f : M → ℕ} {g : U → ℕ} {c : Config} {T : SupplyTable} {i j n : ℕ}
variable (H : Frame c B f g F) (R : Ready c T f g F)
variable {r : Raw}

theorem joint_eq (c : Config) (T : SupplyTable) (n : ℕ) :
    (saturate c T).round n = (fun r => r ∈ rounds (domain c) (fun l => generate c T (· ∈ l)) n) := by
  classical
  induction n with
  | zero => exact funext (fun _ => propext ⟨False.elim,fun m => False.elim (List.not_mem_nil m)⟩)
  | succ n ih =>
    let L := rounds (domain c) (fun l => generate c T (· ∈ l)) n
    have sub : ∀ u ∈ L, u ∈ domain c := by
      intro u m
      unfold L rounds at m
      cases n with
      | zero => exact False.elim (List.not_mem_nil m)
      | succ n => exact (List.mem_filter.mp m).1
    rw [Operator.round,ih]
    funext r
    change (r ∈ L ∨ r ∈ domain c ∧ generate c T (· ∈ L) r) =
      (r ∈ (domain c).filter (fun t => decide (generate c T (· ∈ L) t)))
    rw [List.mem_filter,decide_eq_true_eq]
    exact propext ⟨fun p => p.elim (fun h => ⟨sub _ h,.inl h⟩) id,Or.inr⟩

theorem fixedCode (m : r ∈ domain c) (a : generate c T (· ∈ jointCode c T) r) :
    r ∈ jointCode c T := by
  have h := (saturate c T).fixed (domain c) (fun _ e _ p => p.elim (e _) And.left) r
  rw [joint_eq] at h
  exact h (.inr ⟨m,a⟩)

include H R in
theorem joint_sound (t : r ∈ jointCode c T) : r ∈ domain c ∧ genuine f g F r := by
  have h : (saturate c T).round (domain c).length r := by rw [joint_eq]; exact t
  refine (saturate c T).least (fun r => r ∈ domain c ∧ genuine f g F r) ?_ _ _ h
  intro z p
  rcases p with a|⟨m,a|a|⟨u,b,⟨_,y,s,j,e,q⟩,w⟩⟩
  · exact a
  · exact a
  · obtain ⟨y,_,e⟩ := H.all.sound _ (inDomain m).2
    exact ⟨m,y,_,.diag _ _,e.symm,(start_iff H e.symm).mp a⟩
  refine ⟨m,?_⟩
  rcases w with ⟨v,l,⟨_,y',s',j',e',q'⟩,m₁,m₂,d,k⟩|⟨i,li,m₁,pt,g₁⟩
  · have h₁ := (sameLevel_iff m b).mp m₁
    have h₂ := (sameLevel_iff b l).mp m₂
    rw [e,e'] at d
    have g := (prod_mask H h₁ h₂ q q').mp k
    rw [← h₂] at j'
    unfold genuine
    rw [h₁]
    exact ⟨_,_,.prod j j',(point_mult H m _ _).mp d,g⟩
  · have l := (raiseLevel_iff m b li).mp m₁
    unfold genuine
    rw [l]
    rcases g₁ with a|⟨d,a⟩
    · exact ⟨_,_,.lift i j,pt.trans e,(lift_code H l j q).mp a⟩
    obtain ⟨ix,iy⟩ := (idem_code H j e q).mp d
    exact ⟨_,_,.expand i j ix iy,pt.trans e,
      (grow_code H R m l j e q).mp a⟩

theorem prev_limit {N : Params} (b : limited c (inc N i)) :
    i < ht c+1 ∧ limited c N := by
  have a := b i
  simp only [inc,put,if_true] at a
  refine ⟨by omega,fun j => ?_⟩
  by_cases m : j = i
  · subst j; exact ⟨by omega,fun _ => by omega⟩
  · simpa only [inc,put,if_neg m] using b j

include H R in
theorem joint_complete {N y s} (j : Joint F.laws N y s)
    (m : r ∈ domain c) (a : represents B f g r N y s) : r ∈ jointCode c T := by
  induction j generalizing r with
  | diag n x =>
    obtain ⟨e,v,h⟩ := a
    subst n
    exact fixedCode m (.inr (.inl ((start_iff H v).mpr h)))
  | @prod n x y f' g' j k ih ik =>
    obtain ⟨e,v,h⟩ := a
    subst n
    obtain ⟨u,b,u₀,ux,uf⟩ := enough H (inDomain m).1 x f'
    obtain ⟨w,l,w₀,wy,wg⟩ := enough H (inDomain m).1 y g'
    have j₁ := ih b ⟨u₀,ux,uf⟩
    have j₂ := ik l ⟨w₀,wy,wg⟩
    refine fixedCode m (.inr (.inr ⟨u,b,j₁,.inl ⟨w,l,j₂,(sameLevel_iff m b).mpr u₀.symm,
      (sameLevel_iff b l).mpr (u₀.trans w₀.symm),?_,?_⟩⟩))
    · rw [ux,wy]; exact (point_mult H m x y).mpr v
    · have h₁ : records B f (heights u) (mask u) f' := u₀.symm ▸ uf
      have h₂ : records B f (heights w) (mask w) g' := w₀.symm ▸ wg
      apply (prod_mask H u₀.symm (u₀.trans w₀.symm) h₁ h₂).mpr
      rw [u₀]; exact h
  | @lift n x s i j ih =>
    obtain ⟨e,v,h⟩ := a
    have d := (inDomain m).1
    rw [e] at d
    obtain ⟨l,k⟩ := prev_limit d
    obtain ⟨u,b,u₀,ux,uf⟩ := enough H k x s
    have j₁ := ih b ⟨u₀,ux,uf⟩
    subst n
    exact fixedCode m (.inr (.inr ⟨u,b,j₁,.inr ⟨i,l,(raiseLevel_iff m b l).mpr e,
      v.trans ux.symm,.inl ((lift_code H e j uf).mpr h)⟩⟩))
  | @expand n x s i j ix iy ih =>
    obtain ⟨e,v,h⟩ := a
    have d := (inDomain m).1
    rw [e] at d
    obtain ⟨l,k⟩ := prev_limit d
    obtain ⟨u,b,u₀,ux,uf⟩ := enough H k x s
    have j₁ := ih b ⟨u₀,ux,uf⟩
    subst n
    exact fixedCode m (.inr (.inr ⟨u,b,j₁,.inr ⟨i,l,(raiseLevel_iff m b l).mpr e,
      v.trans ux.symm,.inr ⟨(idem_code H j ux uf).mpr ⟨ix,iy⟩,
        (grow_code H R m e j ux uf).mpr h⟩⟩⟩))
#print axioms joint_sound
#print axioms joint_complete
end DirectTests.Finite
