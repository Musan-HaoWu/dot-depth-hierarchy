import DirectKernelProof
open LanguageBase.Generation LanguageBase.Generation.Ordinary
open LanguageBase.Generation.Effective
namespace DirectTests.Finite
open Precision Primrec
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z]

open Quotients

noncomputable def reprWord {x : Input} {k} (q : Q x k) (t : q.M) :=
  (q.onto t).choose

theorem repr_eq {x : Input} {k} (q : Q x k) (t : q.M) :
    q.β (reprWord q t) = t := (q.onto t).choose_spec

theorem nodup_pr {A : X → List Y} (a : Primrec A) :
    PrimrecPred fun x => (A x).Nodup := by
  let P (x : X) := ∀ i < (A x).length, ∀ j < (A x).length,
    (A x)[i]? = (A x)[j]? → i = j
  have t : PrimrecPred P := by
    unfold P
    apply prim_all_lt (list_length.comp a)
    apply prim_all_lt ((list_length.comp a).comp fst)
    have b : Primrec fun z : (X × ℕ) × ℕ => A z.1.1 := a.comp (fst.comp fst)
    exact prim_imp (Primrec.eq.comp (list_getElem?.comp b (snd.comp fst))
      (list_getElem?.comp b snd)) (Primrec.eq.comp (snd.comp fst) snd)
  apply t.of_eq
  intro z
  rw [List.nodup_iff_injective_getElem]
  constructor
  · intro f i j e
    apply Fin.ext
    apply f i i.isLt j j.isLt
    rw [List.getElem?_eq_getElem i.isLt,List.getElem?_eq_getElem j.isLt]
    exact congrArg some e
  · intro f i hi j hj e
    rw [List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj] at e
    exact congrArg Fin.val (f (a₁ := ⟨i,hi⟩) (a₂ := ⟨j,hj⟩) (Option.some.inj e))

def reps (x : Input) (k : ℕ) (L : List C) :=
  L.Nodup ∧ (∀ u ∈ L, valid x.1 u) ∧
  (∀ u ∈ L, ∀ v ∈ L, equiv x k u v → u = v) ∧
  (∃ u ∈ L, equiv x k [] u) ∧
  ∀ u ∈ L, ∀ a < x.1, ∃ v ∈ L, equiv x k (u ++ [a]) v

theorem reps_pr {x : X → Input} {k : X → ℕ} {L : X → List C}
    (p : Primrec x) (b : Primrec k) (l : Primrec L) :
    PrimrecPred fun z => reps (x z) (k z) (L z) := by
  unfold reps valid
  apply PrimrecPred.and (nodup_pr l)
  apply PrimrecPred.and
  · apply prim_all l
    apply prim_all snd
    exact nat_lt.comp snd ((fst.comp p).comp (fst.comp fst))
  apply PrimrecPred.and
  · apply prim_all l
    apply prim_all (l.comp fst)
    exact prim_imp (equiv_pr (p.comp (fst.comp fst)) (b.comp (fst.comp fst))
      (snd.comp fst) snd) (Primrec.eq.comp (snd.comp fst) snd)
  apply PrimrecPred.and
  · apply prim_some l
    exact equiv_pr (p.comp fst) (b.comp fst) (const []) snd
  apply prim_all l
  apply prim_all_lt ((fst.comp p).comp fst)
  apply prim_some (l.comp (fst.comp fst))
  exact equiv_pr (p.comp (fst.comp (fst.comp fst))) (b.comp (fst.comp (fst.comp fst)))
    (list_append.comp (snd.comp (fst.comp fst)) (list_cons.comp (snd.comp fst) (const []))) snd

variable {x : Input} {k : ℕ} {L : List C}

theorem reps_full (h : reps x k L) (w : Word x.1) :
    ∃ u : Word x.1, code u ∈ L ∧ (quotient x k).β w = (quotient x k).β u := by
  induction w using word_induction with
  | nil =>
    obtain ⟨a,m,g⟩ := h.2.2.2.1
    obtain ⟨u,rfl⟩ := (valid_iff _).mp (h.2.1 a m)
    exact ⟨u,m,equiv_iff.mp g⟩
  | snoc w a ih =>
    obtain ⟨u,m,e⟩ := ih
    obtain ⟨s,l,p⟩ := h.2.2.2.2 _ m a a.isLt
    obtain ⟨v,rfl⟩ := (valid_iff _).mp (h.2.1 _ l)
    refine ⟨v,l,?_⟩
    rw [map_mul,e,← map_mul,← equiv_iff,catCode,letter]
    exact p

theorem reps_total (x : Input) (k : ℕ) : ∃ L, reps x k L := by
  let q := quotient x k
  let f := fun a => code (reprWord q a)
  have inj : Function.Injective f := by
    intro s t e
    have r := congrArg q.β (inject e)
    rwa [repr_eq,repr_eq] at r
  let L := (enum q.M).map f
  have mem (a : q.M) : f a ∈ L := List.mem_map_of_mem (enumAll a)
  refine ⟨L,(Finset.nodup_toList _).map inj,?_,?_,?_,?_⟩
  · intro u m
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp m
    exact (valid_iff _).mpr ⟨_,rfl⟩
  · intro u m v l e
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp m
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp l
    have g := equiv_iff.mp e
    rw [repr_eq,repr_eq] at g
    exact congrArg f g
  · exact ⟨_,mem (q.β 1),(equiv_iff (x := x) (k := k) (u := 1) (v := reprWord q (q.β 1))).mpr (repr_eq q _).symm⟩
  · intro u m i hi
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp m
    let w := reprWord q a * FreeMonoid.of (⟨i,hi⟩ : Fin x.1)
    refine ⟨_,mem (q.β w),?_⟩
    have p : equiv x k (code w) (f (q.β w)) := equiv_iff.mpr (repr_eq _ _).symm
    rw [show code w = f a ++ [i] from catCode _ _] at p
    exact p

theorem reps_length (h : reps x k L) : L.length = Nat.card (quotient x k).M := by
  let q := quotient x k
  choose w hw using (show ∀ u ∈ L, ∃ t : Word x.1, code t = u from
    fun u m => (valid_iff _).mp (h.2.1 u m))
  let F := fun s : Fin L.length => q.β (w (L.get s) (L.get_mem s))
  have b : Function.Bijective F := by
    constructor
    · intro i j e
      apply (List.nodup_iff_injective_get.mp h.1)
      apply h.2.2.1 _ (L.get_mem i) _ (L.get_mem j)
      have t := (equiv_iff (x := x) (k := k) (u := w _ (L.get_mem i))
        (v := w _ (L.get_mem j))).mpr e
      rwa [hw,hw] at t
    · intro a
      obtain ⟨t,rfl⟩ := q.onto a
      obtain ⟨u,m,e⟩ := reps_full h t
      obtain ⟨i,r⟩ := List.mem_iff_get.mp m
      have l : w _ (L.get_mem i) = u := inject ((hw _ _).trans r)
      exact ⟨i,(congrArg q.β l).trans e.symm⟩
  exact (Nat.card_fin _).symm.trans (Nat.card_congr (Equiv.ofBijective F b))

theorem representatives :
    ∃ f : Input × ℕ → List C, Computable f ∧ ∀ z, reps z.1 z.2 (f z) :=
  select_total (X := Input × ℕ) (Y := List C) (P := fun z L => reps z.1 z.2 L)
    (.prim (reps_pr (X := (Input × ℕ) × List C) (fst.comp fst) (snd.comp fst) snd)) (fun z => reps_total z.1 z.2)
#print axioms representatives
end DirectTests.Finite
