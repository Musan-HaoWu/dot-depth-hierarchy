import DirectFamilies
import DirectFirst
open LanguageBase.Generation LanguageBase.Generation.Ordinary
open LanguageBase.Generation.Effective
namespace DirectTests.Finite
open Precision Primrec Quotients
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z]
open Direct Direct.Shape Direct.Pool
open Limits

open LanguageBase
attribute [local instance] asSem
def selected (z : Input × ℕ) (r : Report) :=
  ¬ batch z.1 z.2 ∨ Trial plan z.1 [] r ∨
  ∃ p ∈ tails z.1.2.1 (z.2+1), Trial plan z.1 p r

theorem trial_semi {x : X → Input} {p : X → List ℕ} {r : X → Report}
    (a : Primrec x) (b : Primrec p) (c : Primrec r) :
    Semi fun z => Trial plan (x z) (p z) (r z) :=
  Semi.comp uniform_test (pair (pair a c) b)

theorem selected_semi : Semi fun z : (Input × ℕ) × Report => selected z.1 z.2 := by
  unfold selected
  apply Semi.or (batch_neg (fst.comp fst) (snd.comp fst))
  apply Semi.or (trial_semi (fst.comp fst) (const []) snd)
  apply Semi.some_mem (tails_pr (fst.comp (snd.comp (fst.comp fst)))
    (nat_add.comp (snd.comp fst) (const 1)))
  exact trial_semi (fst.comp (fst.comp fst)) snd (snd.comp fst)

theorem selected_total (z : Input × ℕ) : ∃ r, selected z r := by
  by_cases e : batch z.1 z.2
  · rcases e with h|⟨p,m,t,a⟩
    · exact ⟨(1,table z.1 1),.inr (.inl ⟨rfl,.inl ⟨h,rfl,rfl⟩⟩)⟩
    · let k := bounds p t 1
      exact ⟨(k,table z.1 k),.inr (.inr ⟨p,m,rfl,.inr (attempt_iff.mp ⟨t,a,rfl⟩)⟩)⟩
  · exact ⟨(1,[]),.inl e⟩

/-- The machine uses the first successful positive leading precision.
A successful tail in that finite batch suffices. -/
theorem ordered_transfer :
    ∃ f : Input → Report, Computable f ∧ ∀ x, Checked x (f x) ∧ (Small x → (f x).1 = 1) ∧
      ∀ z : ¬ Small x, 1 ≤ (f x).1 ∧ (plan x z).R.S.Transfers x.2.1 (f x).1 := by
  obtain ⟨n,c,h⟩ := first_batch
  obtain ⟨r,d,u⟩ := select_total (P := selected) selected_semi selected_total
  refine ⟨fun x => r (x,n x),d.comp (Computable.id.pair c),fun x => ?_⟩
  have tr : ∃ p, Trial plan x p (r (x,n x)) := by
    rcases u (x,n x) with a|a|⟨_,_,a⟩
    · exact False.elim (a (h x).1)
    · exact ⟨_,a⟩
    · exact ⟨_,a⟩
  obtain ⟨p,t⟩ := tr
  refine ⟨trialSound t,?_,fun z => ?_⟩
  · intro small
    rcases t.2 with h|h
    · exact h.2.2
    · exact False.elim (h.1 small)
  rcases t.2 with ⟨s,_,_⟩|⟨_,hp,e,_,a,b⟩
  · exact False.elim (z s)
  let P := plan x z
  have depth : ∀ k, 1 ≤ k → P.B.h ≤ (P.R.S.seq k).ord.depth := by
    rw [P.height]
    exact P.R.depth
  have hp' : 1 ≤ P.B.h := by rw [P.height]; exact hp
  have good := P.R.S.sound P.b hp' depth (by rw [P.height]; exact P.R.nested) ((P.R.S.treeCertificate P.b _).mp a)
  change 1 ≤ (r (x,n x)).1 ∧ P.R.S.Transfers x.2.1 (r (x,n x)).1
  rw [b, ← P.height]
  exact good

section Images
variable (x : Input) {K : ℕ}

theorem concreteMoves (z : ¬ Small x) (hp : 1 ≤ K)
    (t : (plan x z).R.S.Transfers x.2.1 K) : Moves x K (β x 0) := by
  let R := (plan x z).R
  intro k hk u
  obtain ⟨v,p⟩ := t k hk ((R.S.seq K).eval u)
  refine ⟨(R.S.seq k).rep v,?_⟩
  intro w g
  obtain ⟨a,b⟩ := (R.reads _ hp u w).mp g
  obtain ⟨y,vy,yv,m⟩ := p (R.S.image w) ⟨_,a,b,R.S.images _ _⟩
  refine ⟨(R.S.seq k).rep y,?_,?_⟩
  · rw [R.reads _ hk,(R.S.seq k).onto,(R.S.seq k).onto]
    exact ⟨vy,yv⟩
  · change R.S.image _ = R.S.image w
    rw [← R.S.images k,(R.S.seq k).onto]
    exact m


theorem smallMoves (h : Small x) (K : ℕ) : Moves x K (β x 0) := by
  intro k _ u
  refine ⟨u,fun w e => ⟨w,?_,rfl⟩⟩
  rcases h with empty|zero
  · have only (v : Word x.1) : v = 1 := by
      induction v using word_induction with
      | nil => rfl
      | snoc v a _ => have := a.isLt; omega
    rw [only w,only u]
    exact fun _ _ => Iff.rfl
  · unfold agrees at *
    rw [zero] at e ⊢
    exact e

theorem stateMoves (t : Moves x K (β x 0)) : Moves x K (fun w => x.2.2.eval w) := by
  intro k hk u
  obtain ⟨v,h⟩ := t k hk u
  refine ⟨v,?_⟩
  intro w e
  obtain ⟨z,y,g⟩ := h w e
  exact ⟨z,y,(quotient x 0).states _ _ g⟩

/- The state-pair test in Section 9.4 can be recovered from the rows
of Section 9. Equal rows may be repeated in the finite list. -/
open Classical in
noncomputable def imageRow (k : ℕ) (L : List C) (u : C) : List ℕ :=
  (L.filter fun v => decide (test x.1 x.2.1 (k-1) u v ∧ test x.1 x.2.1 (k-1) v u)).map
    (exec x.2.2 x.2.2.1)

theorem imageRows_pr {x : X → Input} {k : X → ℕ} {L : X → List C}
    (p : Primrec x) (b : Primrec k) (l : Primrec L) :
    Primrec fun z => (L z).map (imageRow (x z) (k z) (L z)) := by
  classical
  apply list_map l
  change Primrec (fun a : X × C => imageRow (x a.1) (k a.1) (L a.1) a.2)
  unfold imageRow
  have r : Primrec (fun z : (X × C) × C => x z.1.1) := p.comp (fst.comp fst)
  have t : Primrec (fun z : (X × C) × C => k z.1.1-1) :=
    nat_sub.comp (b.comp (fst.comp fst)) (const 1)
  have d := snd.comp (snd.comp r)
  apply list_map _ (exec_pr d (fst.comp d) snd).to₂
  apply prim_filter (l.comp fst)
  exact (test_pr (fst.comp r) (fst.comp (snd.comp r)) t (snd.comp fst) snd).and
    (test_pr (fst.comp r) (fst.comp (snd.comp r)) t snd (snd.comp fst))

def ClassTable (k : ℕ) (rs : List (List ℕ)) : Prop :=
  (∀ r ∈ rs, ∃ u, ∀ s, s ∈ r ↔ ∃ w, agrees x k u w ∧ x.2.2.eval w = s) ∧
  ∀ u, ∃ r ∈ rs, ∀ s, s ∈ r ↔ ∃ w, agrees x k u w ∧ x.2.2.eval w = s

theorem imageRow_iff {k : ℕ} {L : List C} (h : reps x k L) (u : Word x.1) (s : ℕ) :
    s ∈ imageRow x k L (code u) ↔ ∃ w, agrees x k u w ∧ x.2.2.eval w = s := by
  classical
  unfold imageRow
  rw [List.mem_map]
  constructor
  · rintro ⟨q,m,e⟩
    obtain ⟨mq,ok⟩ := List.mem_filter.mp m
    obtain ⟨v,rfl⟩ := (valid_iff _).mp (h.2.1 q mq)
    exact ⟨v,agrees_code.mpr (of_decide_eq_true ok),(output _ v).symm.trans e⟩
  · rintro ⟨w,same,rfl⟩
    obtain ⟨v,mv,e⟩ := reps_full h w
    have g : agrees x k u v := by
      intro S m
      have z : S ∈ testsAt x k := Set.mem_iUnion₂.mpr ⟨x.2.1,Set.mem_Iic.mpr le_rfl,m⟩
      exact ((quotient x k).reads _ _ e S z).symm.trans (same S m)
    exact ⟨_,List.mem_filter.mpr ⟨mv,decide_eq_true (agrees_code.mp g)⟩,
      (output _ v).trans ((quotient x k).states _ _ e).symm⟩

theorem fullRows {k : ℕ} {L : List C} (h : reps x k L) :
    ClassTable x k (L.map (imageRow x k L)) := by
  constructor
  · intro r m
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp m
    obtain ⟨v,rfl⟩ := (valid_iff _).mp (h.2.1 c hc)
    exact ⟨v,imageRow_iff x h v⟩
  · intro u
    obtain ⟨v,mv,e⟩ := reps_full h u
    refine ⟨_,List.mem_map.mpr ⟨_,mv,rfl⟩,?_⟩
    intro s
    rw [imageRow_iff x h v]
    apply exists_congr
    intro w
    refine and_congr ?_ Iff.rfl
    change (∀ S ∈ B (Fin x.1) x.2.1 (k-1), w ∈ S ↔ v ∈ S) ↔
      (∀ S ∈ B (Fin x.1) x.2.1 (k-1), w ∈ S ↔ u ∈ S)
    apply forall_congr'
    intro S
    apply forall_congr'
    intro m
    have z : S ∈ testsAt x k := Set.mem_iUnion₂.mpr ⟨x.2.1,Set.mem_Iic.mpr le_rfl,m⟩
    exact iff_congr Iff.rfl ((quotient x k).reads _ _ e S z).symm

theorem ClassTable.tuple {k : ℕ} {rs : List (List ℕ)}
    (h : ClassTable x k rs) (t : Moves x k (fun w => x.2.2.eval w))
    {I T : Type} (f : ℕ → T) (s : I → T) :
    pointlike x.2.1 (fun w : Word x.1 => f (x.2.2.eval w)) s ↔
    ∃ r ∈ rs, ∀ i, ∃ v ∈ r, f v = s i := by
  rw [pointlikeIff x t]
  constructor
  · rintro ⟨u,hit⟩
    obtain ⟨r,m,e⟩ := h.2 u
    refine ⟨r,m,?_⟩
    intro i
    obtain ⟨w,g,b⟩ := hit i
    exact ⟨_,(e _).mpr ⟨w,g,rfl⟩,b⟩
  · rintro ⟨r,m,hit⟩
    obtain ⟨u,e⟩ := h.1 r m
    refine ⟨u,?_⟩
    intro i
    obtain ⟨v,mv,b⟩ := hit i
    obtain ⟨w,g,rfl⟩ := (e v).mp mv
    exact ⟨w,g,b⟩

theorem ClassTable.cover {k : ℕ} {rs : List (List ℕ)}
    (h : ClassTable x k rs) (t : Moves x k (fun w => x.2.2.eval w))
    {I : Type} (P : Set ℕ) (Q : I → Set ℕ) :
    Separating x (fun w => x.2.2.eval w ∈ P) (fun i w => x.2.2.eval w ∈ Q i) ↔
    ¬ ∃ r ∈ rs, (∃ v ∈ r, v ∈ P) ∧ ∀ i, ∃ v ∈ r, v ∈ Q i := by
  refine (coverIff x t P Q).trans (not_congr ?_)
  constructor
  · rintro ⟨u,⟨w,a,b⟩,hit⟩
    obtain ⟨r,m,e⟩ := h.2 u
    refine ⟨r,m,⟨_,(e _).mpr ⟨w,a,rfl⟩,b⟩,?_⟩
    intro i
    obtain ⟨y,g,c⟩ := hit i
    exact ⟨_,(e _).mpr ⟨y,g,rfl⟩,c⟩
  · rintro ⟨r,m,⟨v,mv,c⟩,hit⟩
    obtain ⟨u,e⟩ := h.1 r m
    obtain ⟨w,g,rfl⟩ := (e v).mp mv
    refine ⟨u,⟨w,g,c⟩,?_⟩
    intro i
    obtain ⟨y,my,b⟩ := hit i
    obtain ⟨z,a,rfl⟩ := (e y).mp my
    exact ⟨z,a,b⟩

theorem ClassTable.pairs {k : ℕ} {rs : List (List ℕ)} (h : ClassTable x k rs)
    (s : ℕ × ℕ) : PairAt x k s ↔ ∃ r ∈ rs, s.1 ∈ r ∧ s.2 ∈ r := by
  rw [pairWords]
  constructor
  · rintro ⟨u,v,g,rfl⟩
    obtain ⟨r,m,e⟩ := h.2 u
    exact ⟨r,m,(e _).mpr ⟨u,fun _ _ => Iff.rfl,rfl⟩,(e _).mpr ⟨v,g,rfl⟩⟩
  · rintro ⟨r,m,a,b⟩
    obtain ⟨u,e⟩ := h.1 r m
    obtain ⟨v,g,l⟩ := (e _).mp a
    obtain ⟨w,j,r'⟩ := (e _).mp b
    exact ⟨v,w,fun S h => (j S h).trans (g S h).symm,Prod.ext l.symm r'.symm⟩

structure Shared (r : Report) (rs : List (List ℕ)) : Prop where
  certified : Certified x r.1
  positive : 1 ≤ r.1
  base : Small x → r.1 = 1
  images : ClassTable x r.1 rs
  pairs : ∀ s, s ∈ r.2 ↔ ∃ a ∈ rs, s.1 ∈ a ∧ s.2 ∈ a
  transfer : Moves x r.1 (β x 0)
  tuples {I T : Type} (f : ℕ → T) (s : I → T) :
    pointlike x.2.1 (fun w : Word x.1 => f (x.2.2.eval w)) s ↔
    ∃ a ∈ rs, ∀ i, ∃ v ∈ a, f v = s i
  covers {I : Type} (P : Set ℕ) (Q : I → Set ℕ) :
    Separating x (fun w => x.2.2.eval w ∈ P) (fun i w => x.2.2.eval w ∈ Q i) ↔
    ¬ ∃ a ∈ rs, (∃ v ∈ a, v ∈ P) ∧ ∀ i, ∃ v ∈ a, v ∈ Q i

end Images

/-- One computable precision and one list of rows before the output map,
tuple, accepting set, or family of languages is supplied. -/
theorem sharedTable :
    ∃ f : Input → Report × List (List ℕ), Computable f ∧ ∀ x, Shared x (f x).1 (f x).2 := by
  obtain ⟨f,c,h⟩ := ordered_transfer
  obtain ⟨l,d,g⟩ := representatives
  have a := Computable.id.pair (Computable.fst.comp c)
  have q : Primrec (fun z : (Input × ℕ) × List C =>
    z.2.map (imageRow z.1.1 z.1.2 z.2)) := imageRows_pr (fst.comp fst) (snd.comp fst) snd
  refine ⟨_,c.pair (q.to_comp.comp (a.pair (d.comp a))),?_⟩
  intro x
  obtain ⟨valid,small,big⟩ := h x
  have pos := (certifiedSound x _ valid.1).1
  have tr : Moves x (f x).1 (β x 0) := by
    by_cases z : Small x
    · exact smallMoves x z _
    · exact concreteMoves x z pos (big z).2
  have ht := fullRows x (g (x,(f x).1))
  have st := stateMoves x tr
  exact ⟨valid.1,pos,small,ht,fun s => (valid.2 s).trans (ht.pairs x s),tr,
    ht.tuple x st,ht.cover x st⟩


theorem ordered_reports :
    ∃ f : Input → Report, Computable f ∧ ∀ x, Checked x (f x) := by
  obtain ⟨f,c,h⟩ := sharedTable
  exact ⟨fun x => (f x).1,Computable.fst.comp c,fun x =>
    ⟨(h x).certified,fun s => ((h x).pairs s).trans ((h x).images.pairs x s).symm⟩⟩

/-- Theorem 1.3 on the finite presentation used by the algorithm. -/
theorem computed_transfer :
    ∃ f : Input → ℕ, Computable f ∧
    ∀ (x : Input) (z : ¬ Small x), 1 ≤ f x ∧ (plan x z).R.S.Transfers x.2.1 (f x) ∧
      ∀ k, f x ≤ k → (plan x z).R.S.InFamily x.2.1 k = (plan x z).R.S.InFamily x.2.1 (f x) := by
  obtain ⟨f,c,h⟩ := ordered_transfer
  refine ⟨fun x => (f x).1,Computable.fst.comp c,?_⟩
  intro x z
  obtain ⟨pos,tr⟩ := (h x).2.2 z
  exact ⟨pos,tr,fun _ ge => (plan x z).R.S.stable pos tr ge⟩

/-- All states in the source row are realized within a single target class. -/
theorem state_transfer :
    ∃ f : Input → ℕ, Computable f ∧ ∀ x, ¬ Small x → 1 ≤ f x ∧
      ∀ k, 1 ≤ k → ∀ u, ∃ v, ∀ w, agrees x (f x) u w →
        ∃ y, agrees x k v y ∧ x.2.2.eval y = x.2.2.eval w := by
  obtain ⟨f,c,h⟩ := computed_transfer
  refine ⟨f,c,?_⟩
  intro x z
  obtain ⟨hp,t,_⟩ := h x z
  exact ⟨hp,stateMoves x (concreteMoves x z hp t)⟩

theorem ordered_member : ComputablePred member := by
  obtain ⟨f,comp,good⟩ := ordered_reports
  let i : Job → Input := fun p => (p.1,p.2.1,p.2.2.1)
  have ip : Primrec i := pair fst (pair (fst.comp snd) (fst.comp (snd.comp snd)))
  let a := fun p : Job => ((f (i p)).2,p.2.2.2)
  have ca : Computable a := (Computable.snd.comp (comp.comp ip.to_comp)).pair
    (snd.comp (snd.comp snd)).to_comp
  obtain ⟨b,bc,be⟩ := ComputablePred.computable_iff.mp checkPrim.computablePred
  apply ComputablePred.computable_iff.mpr
  refine ⟨b ∘ a,bc.comp ca,funext fun p => propext ?_⟩
  refine (jobCriterion p (good (i p))).trans ?_
  exact congrFun be (a p) ▸ Iff.rfl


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
