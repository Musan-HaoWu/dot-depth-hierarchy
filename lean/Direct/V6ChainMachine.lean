import DirectConclusion
import V6TopChain

/-! The shorter proof in Section 5.7 suffices for both machine statements.
This file uses the original finite report search with the new top-grade
chain proof. It makes no call to the branching argument of Section 5.8. -/
open Set LanguageBase.Generation LanguageBase.Generation.Ordinary
open LanguageBase.Generation.Effective
namespace DirectTests
open Precision Quotients
attribute [local instance] asSem
set_option autoImplicit false
variable (x : Input) (K : ℕ)

theorem certifiedByChain (p : Certified x K) :
    1 ≤ K ∧ ∀ F : List ℕ, accepts x.1 (x.2.2,F) ∈ basis (Fin x.1) x.2.1 ↔ Clean x K F := by
  rcases p with ⟨z,rfl⟩|⟨R,B,b,l,h,e,_,c,rfl⟩
  · have small : Transfer x 1 := by
      rcases z with pos|zero
      · have only (u : Word x.1) : u = 1 := by
          induction u using word_induction with
          | nil => rfl
          | snoc w a _ => have lt := a.isLt; omega
        refine fun k _ u => ⟨u,fun w _ => ⟨w,?_,rfl⟩⟩
        rw [only w,only u]
        exact fun _ _ => Iff.rfl
      refine fun k _ u => ⟨u,fun w f => ⟨w,?_,rfl⟩⟩
      unfold agrees at *
      rw [zero] at f ⊢
      exact f
    exact ⟨le_rfl,classCriterion x small⟩
  · have d : ∀ k, 1 ≤ k → B.h ≤ (R.S.seq k).ord.depth := by rw [e]; exact R.depth
    obtain ⟨hp,_,pq,t⟩ := R.S.chainSufficiency b (by omega) d ((R.S.treeCertificate b _).mp c)
    have k := Nat.le_trans hp pq
    exact ⟨k,R.correct k (by rw [← e]; exact t)⟩

theorem correctByChain {r} (p : Checked x r) (F : List ℕ) :
    accepts x.1 (x.2.2,F) ∈ basis (Fin x.1) x.2.1 ↔ check r.2 F := by
  rw [(certifiedByChain x r.1 p.1).2 F]
  constructor
  · intro e s m
    obtain ⟨u,v,a,b,rfl⟩ := (p.2 s).mp m
    exact e u v a b
  · intro e u v a b
    exact e _ ((p.2 _).mpr ⟨u,v,a,b,rfl⟩)

end DirectTests
namespace DirectTests.Finite
open LanguageBase Precision Primrec Quotients
set_option autoImplicit false
set_option maxHeartbeats 1800000

theorem chainReports :
    ∃ f : Input → Report, Computable f ∧ ∀ x, Checked x (f x) := by
  obtain ⟨n,c,h⟩ := first_batch
  obtain ⟨r,d,u⟩ := select_total (P := selected) selected_semi selected_total
  refine ⟨fun x => r (x,n x),d.comp (Computable.id.pair c),fun x => ?_⟩
  have tr : ∃ p, Trial plan x p (r (x,n x)) := by
    rcases u (x,n x) with a|a|⟨_,_,a⟩
    · exact False.elim (a (h x).1)
    · exact ⟨_,a⟩
    · exact ⟨_,a⟩
  obtain ⟨p,t⟩ := tr
  exact trialSound t

theorem chainCriterionJob (p : Job) {r : Report}
    (t : Checked (p.1,p.2.1,p.2.2.1) r) : member p ↔ check r.2 p.2.2.2 :=
  correctByChain (p.1,p.2.1,p.2.2.1) t p.2.2.2

theorem memberByChain : ComputablePred member := by
  obtain ⟨f,comp,good⟩ := chainReports
  let i : Job → Input := fun p => (p.1,p.2.1,p.2.2.1)
  have ip : Primrec i := pair fst (pair (fst.comp snd) (fst.comp (snd.comp snd)))
  let a := fun p : Job => ((f (i p)).2,p.2.2.2)
  have ca : Computable a := (Computable.snd.comp (comp.comp ip.to_comp)).pair
    (snd.comp (snd.comp snd)).to_comp
  obtain ⟨b,bc,be⟩ := ComputablePred.computable_iff.mp checkPrim.computablePred
  apply ComputablePred.computable_iff.mpr
  refine ⟨b ∘ a,bc.comp ca,funext fun p => propext ?_⟩
  refine (chainCriterionJob p (good (i p))).trans ?_
  exact congrFun be (a p) ▸ Iff.rfl


open AtlasA
theorem fullByChain : ComputablePred fullLanguage := by
  classical
  let a := fun w : Bits => codeNat (Target.field w).1 ++ (Target.field w).2 = w
  have p : PrimrecPred a := Primrec.eq.comp (list_append.comp
    (Target.codeNat_pr.comp (fst.comp Target.field_pr)) (snd.comp Target.field_pr)) Primrec.id
  have q := Target.universal memberByChain
  refine ⟨inferInstance,?_⟩
  apply (p.decide.to_comp.cond (q.decide.comp Target.field_pr.to_comp) (Computable.const false)).of_eq
  intro w
  apply Bool.eq_iff_iff.mpr
  by_cases h : a w
  · simp [h,full_iff,show codeNat (Target.field w).1 ++ (Target.field w).2 = w from h]
  · simp [h,full_iff,show ¬ codeNat (Target.field w).1 ++ (Target.field w).2 = w from h]

theorem uniformByChain : AtlasA.Recursive fullLanguage :=
  AtlasMachine.compile _ fullByChain
#print axioms memberByChain
#print axioms uniformByChain
end DirectTests.Finite

theorem TCS500.Atlas.TCS6561ByChain : AtlasA.TCS6561 :=
  LanguageBase.Target.transfer LanguageBase.AtlasMachine.compile DirectTests.Finite.memberByChain
#print axioms TCS500.Atlas.TCS6561ByChain
