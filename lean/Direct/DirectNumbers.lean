import DirectNumeric
open LanguageBase.Generation LanguageBase.Generation.Ordinary
open LanguageBase.Generation.Effective
namespace DirectTests.Finite
open Precision Primrec
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z]
open Direct Direct.Shape Direct.Pool

open Quotients
attribute [local instance] asSem
variable {x : Input} {L : List C} {k : ℕ}

theorem repr_exists (a : reps x k L) (m : (quotient x k).M) :
    ∃ w, code w ∈ L ∧ (quotient x k).β w = m := by
  obtain ⟨w,rfl⟩ := (quotient x k).onto m
  obtain ⟨u,l,e⟩ := reps_full a w
  exact ⟨u,l,e.symm⟩

noncomputable def rep (a : reps x k L) (m : (quotient x k).M) :=
  (repr_exists a m).choose
theorem inRep (a : reps x k L) (m : (quotient x k).M) :
    code (rep a m) ∈ L := (repr_exists a m).choose_spec.1
theorem rep_eq (a : reps x k L) (m : (quotient x k).M) :
    (quotient x k).β (rep a m) = m := (repr_exists a m).choose_spec.2

noncomputable def symbol (a : reps x k L) (m : (quotient x k).M) :=
  Encodable.encode (code (rep a m))

theorem symbol_inj (a : reps x k L) : Function.Injective (symbol a) := by
  intro m n h
  have p := inject (Encodable.encode_injective (α := C) h)
  exact (rep_eq a m).symm.trans ((congrArg (quotient x k).β p).trans (rep_eq a n))

theorem symbols (a : reps x k L) :
    Lists (fun _ => True) (symbol a) (L.map Encodable.encode) := by
  constructor
  · intro t m
    obtain ⟨c,r,rfl⟩ := List.mem_map.mp m
    obtain ⟨w,rfl⟩ := (valid_iff _).mp (a.2.1 c r)
    refine ⟨(quotient x k).β w,trivial,congrArg Encodable.encode ?_⟩
    exact a.2.2.1 _ (inRep a _) _ r (equiv_iff.mpr (rep_eq a _))
  · exact fun m _ => List.mem_map_of_mem (inRep a m)

def decodeWord (n : ℕ) : C := (Encodable.decode n).getD []
theorem decode_symbol (a : reps x k L) (m) : decodeWord (symbol a m) = code (rep a m) := by
  simp [decodeWord,symbol]

def mulCode (x : Input) (k s t u : ℕ) :=
  equiv x k (decodeWord s ++ decodeWord t) (decodeWord u)
theorem mulCode_iff (a : reps x k L) (m n p) :
    mulCode x k (symbol a m) (symbol a n) (symbol a p) ↔ m*n = p := by
  rw [mulCode,decode_symbol,decode_symbol,decode_symbol,← catCode,equiv_iff,map_mul,
    rep_eq,rep_eq,rep_eq]

theorem word_pr {n : X → ℕ} (b : Primrec n) : Primrec fun z => decodeWord (n z) :=
  option_getD.comp (Primrec.decode.comp b) (const [])

theorem mulCode_pr {x : X → Input} {k s t u : X → ℕ}
    (a : Primrec x) (b : Primrec k) (c : Primrec s) (d : Primrec t) (e : Primrec u) :
    PrimrecPred fun z => mulCode (x z) (k z) (s z) (t z) (u z) :=
  equiv_pr a b (list_append.comp (word_pr c) (word_pr d)) (word_pr e)

noncomputable def bound (x : Input) (z : ¬ Small x) (k : ℕ) :=
  let P := plan x z
  (P.R.S.levels P.b).assemble.θ k

theorem bound_eq (z : ¬ Small x) (a : reps x 0 L) {T} (b : reps x k T) :
    threshold x.2.1 (L.map Encodable.encode) (2^T.length) = bound x z k := by
  let P := plan x z
  have e : P.B.Exact (Carrier x) := P.b
  have h : threshold P.B.h (L.map Encodable.encode) (2^T.length) =
      P.B.theta (2^T.length) := threshold_eq (symbol_inj a) (symbols a) e _
  rw [P.height] at h
  rw [h,reps_length b,← enumLength]
  rfl

def numeric (x : Input) (k N : ℕ) :=
  ∃ L T, reps x 0 L ∧ reps x k T ∧
    N = threshold x.2.1 (L.map Encodable.encode) (2^T.length)

theorem numeric_iff {N : ℕ} (z : ¬ Small x) :
    numeric x k N ↔ N = bound x z k := by
  constructor
  · rintro ⟨L,T,a,b,rfl⟩
    exact bound_eq z a b
  · intro p
    obtain ⟨L,a⟩ := reps_total x 0
    obtain ⟨T,b⟩ := reps_total x k
    exact ⟨L,T,a,b,p.trans (bound_eq z a b).symm⟩

theorem numeric_semi {x : X → Input} {k N : X → ℕ}
    (a : Primrec x) (b : Primrec k) (c : Primrec N) :
    Semi fun z => numeric (x z) (k z) (N z) := by
  unfold numeric
  apply Semi.ex
  apply Semi.ex
  have v : Primrec (fun z : (X × List C) × List C => x z.1.1) := a.comp (fst.comp fst)
  apply Semi.prim
  apply PrimrecPred.and (reps_pr v (const 0) (snd.comp fst))
  apply PrimrecPred.and (reps_pr v (b.comp (fst.comp fst)) snd)
  exact Primrec.eq.comp (c.comp (fst.comp fst))
    (threshold_pr (fst.comp (snd.comp v)) (list_map (snd.comp fst) (Primrec.encode.comp snd).to₂)
      (power_pr.comp (const 2) (list_length.comp snd)))
#print axioms bound_eq
#print axioms numeric_semi
end DirectTests.Finite
