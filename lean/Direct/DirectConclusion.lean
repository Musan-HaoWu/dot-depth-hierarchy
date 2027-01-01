import V7Compute
import DirectCompiler

/-! # Uniform decision procedures and the public machine statement -/
open LanguageBase.Generation LanguageBase.Generation.Ordinary
open LanguageBase.Generation.Effective Set
namespace DirectTests.Finite
open Direct Primrec LanguageBase
set_option autoImplicit false
set_option maxHeartbeats 1300000

theorem decide_via {X Y : Type} [Primcodable X] [Primcodable Y] {f : X → Y} {P : X → Prop}
    {Q : Y → Prop} (d : PrimrecPred Q) (c : Computable f) (ok : ∀ a, P a ↔ Q (f a)) :
    ComputablePred P := by
  obtain ⟨b,bc,be⟩ := ComputablePred.computable_iff.mp d.computablePred
  apply ComputablePred.computable_iff.mpr
  refine ⟨b ∘ f,bc.comp c,funext fun p => propext ?_⟩
  exact (ok p).trans (congrFun be (f p) ▸ Iff.rfl)

abbrev MemberJob := Input × Bool × List ℕ
def belongs (p : MemberJob) :=
  accepts p.1.1 (p.1.2.2.1,p.2.2) ∈ layer p.1 p.1.2.1 p.2.1

theorem membership : ComputablePred belongs := by
  obtain ⟨t,c,h⟩ := tables
  have g : Primrec (fun p : MemberJob => (p.1,p.1.2.1,p.2.1)) :=
    pair fst (pair (fst.comp (snd.comp fst)) (fst.comp snd))
  exact decide_via check_pr ((c.comp g.to_comp).pair (snd.comp snd).to_comp)
    (fun p => (h _ _ _ (Nat.le_refl p.1.2.1)).member p.2.2)

abbrev CoverJob := Input × Bool × List ℕ × List (List ℕ)
def coverQuery (p : CoverJob) :=
  let x := p.1
  let H := p.2.2.2
  Words.Covering (layer x x.2.1 p.2.1) (stateOf x ⁻¹' {v | v ∈ p.2.2.1})
    (fun j : {L // L ∈ H} => stateOf x ⁻¹' {v | v ∈ j.val})

def checkCover (T : List Row) (L : List ℕ) (H : List (List ℕ)) :=
  ∀ a ∈ T, a.1 ∈ L → ∃ E ∈ H, ∀ v ∈ a.2, v ∉ E

theorem cover_pr : PrimrecPred (fun z : List Row × List ℕ × List (List ℕ) =>
    checkCover z.1 z.2.1 z.2.2) := by
  unfold checkCover
  apply prim_all fst
  apply prim_imp (mem_list.comp (fst.comp snd) (fst.comp (snd.comp fst)))
  apply prim_some (snd.comp (snd.comp fst))
  apply prim_all (snd.comp (snd.comp fst))
  exact (mem_list.comp snd (snd.comp fst)).not

theorem covering : ComputablePred coverQuery := by
  obtain ⟨t,c,h⟩ := tables
  have g : Primrec (fun p : CoverJob => (p.1,p.1.2.1,p.2.1)) :=
    pair fst (pair (fst.comp (snd.comp fst)) (fst.comp snd))
  apply decide_via cover_pr ((c.comp g.to_comp).pair (snd.comp snd).to_comp)
  intro p
  let x := p.1
  have u := (h x _ p.2.1 (Nat.le_refl _)).cover {v | v ∈ p.2.2.1}
    (fun j : {L // L ∈ p.2.2.2} => {v | v ∈ j.val})
  refine u.trans ?_
  unfold checkCover
  exact forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    ⟨fun ⟨j,l⟩ => ⟨j.val,j.property,l⟩,fun ⟨_,m,l⟩ => ⟨⟨_,m⟩,l⟩⟩

theorem ordered_member : ComputablePred member := by
  obtain ⟨t,c,h⟩ := tables
  have g : Primrec (fun p : Job => (ordinary p,p.2.1,true)) :=
    pair ordinary_pr (pair (fst.comp snd) (const true))
  apply decide_via check_pr ((c.comp g.to_comp).pair (snd.comp (snd.comp snd)).to_comp)
  intro p
  have z := (h (ordinary p) p.2.1 true (Nat.le_refl _)).member p.2.2.2
  change accepts p.1 p.2.2 ∈ Words.level (problem (ordinary p)).η p.2.1 ↔ _ at z
  rw [ordinary_level] at z
  exact z

#print axioms membership
#print axioms covering

open AtlasA
def fullLanguage (w : Bits) := ∃ h v, w = codeNat h ++ v ∧ Target.language h v
theorem full_iff (w : Bits) :
    fullLanguage w ↔
      (codeNat (Target.field w).1 ++ (Target.field w).2 = w ∧
        Target.language (Target.field w).1 (Target.field w).2) := by
  constructor
  · rintro ⟨h,v,rfl,m⟩
    rw [Target.field_code]; exact ⟨rfl,m⟩
  · exact fun e => ⟨_,_,e.1.symm,e.2⟩

theorem full_computable : ComputablePred fullLanguage := by
  classical
  let a := fun w : Bits => codeNat (Target.field w).1 ++ (Target.field w).2 = w
  have p : PrimrecPred a := Primrec.eq.comp (list_append.comp
    (Target.codeNat_pr.comp (fst.comp Target.field_pr)) (snd.comp Target.field_pr)) Primrec.id
  have q := Target.universal ordered_member
  refine ⟨inferInstance,?_⟩
  apply (p.decide.to_comp.cond (q.decide.comp Target.field_pr.to_comp) (Computable.const false)).of_eq
  intro w
  apply Bool.eq_iff_iff.mpr
  by_cases h : a w
  · simp [h,full_iff,show codeNat (Target.field w).1 ++ (Target.field w).2 = w from h]
  · simp [h,full_iff,show ¬ codeNat (Target.field w).1 ++ (Target.field w).2 = w from h]

theorem uniform_machine : AtlasA.Recursive fullLanguage :=
  AtlasMachine.compile _ full_computable
#print axioms ordered_member
#print axioms uniform_machine
end DirectTests.Finite

theorem TCS500.Atlas.TCS6561 : AtlasA.TCS6561 :=
  LanguageBase.Target.transfer LanguageBase.AtlasMachine.compile DirectTests.Finite.ordered_member
#print axioms TCS500.Atlas.TCS6561
