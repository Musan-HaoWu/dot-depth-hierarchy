import DirectRowMachine
open LanguageBase.Generation LanguageBase.Generation.Ordinary
open LanguageBase.Generation.Effective
namespace DirectTests.Finite
open Precision Primrec
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z]
open Direct Direct.Shape Direct.Pool
open Limits

open Quotients Tower
attribute [local instance] asSem
variable {x : Input} {k m : ℕ} {L U V : List C} {p t : List ℕ} {B : Limits}

theorem cross (b : reps x k U) (d : reps x m V) (u v) :
    atImage (symbol b u) (symbol d v) (setup x m L V p t) ↔
      π x 0 k u = π x 0 m v := by
  change equiv x 0 (decodeWord (symbol b u)) (decodeWord (symbol d v)) ↔ _
  rw [decode_symbol,decode_symbol,equiv_iff]
  have l (j : ℕ) {T} (a : reps x j T) (y) :
      (quotient x 0).β (rep a y) = π x 0 j y := by
    have h := πβ x (Nat.zero_le j) (rep a y)
    change π x 0 j ((quotient x j).β (rep a y)) = _ at h
    rw [rep_eq] at h
    exact h.symm
  rw [l _ b,l _ d]

theorem frameSetup (p t : List ℕ) (b : reps x 0 L) (d : reps x k U)
    (e : B.h = x.2.1) (a : B.Exact (Carrier x)) :
    Frame (setup x k L U p t) B (symbol b) (symbol d) (((seq x k).level B k).stage) := by
  refine ⟨⟨e,a,symbol_inj b,symbols b,mulCode_iff b⟩,rfl,symbol_inj d,symbols d,?_,?_,
    cross d d,mulCode_iff d⟩
  · intro i _ u v
    rw [(seq x k).agrees]
    change test x i k (decodeWord (symbol d u)) (decodeWord (symbol d v)) ↔
      (problem x).le k i u v
    rw [decode_symbol,decode_symbol,test_iff,← (problem x).le_ev]
    change (problem x).le k i ((quotient x k).β (rep d u)) ((quotient x k).β (rep d v)) ↔ _
    rw [rep_eq,rep_eq]
  · intro u v
    rw [cross]
    change π x 0 0 u = _ ↔ u = π x 0 k v
    rw [πzero x u]

theorem readySetup (p t : List ℕ) (b : reps x 0 L) (d : reps x k U)
    (e : B.h = x.2.1) (a : B.Exact (Carrier x)) :
    let c := setup x k L U p t
    Ready c (supplyCode c (ht c)) (symbol b) (symbol d) (((seq x k).level B k).stage) :=
  ready_model B k (seq x k).ord.img (seq x k).ord.mul (seq x k).base (seq x k).ord.compat
    (frameSetup p t b d e a)

theorem radius_eq (b : reps x k U) :
    radius (setup x k L U p t) = 2^(seq x k).points.length := by
  change (2 : ℕ)^(U.map Encodable.encode).length = 2^(enum (quotient x k).M).length
  rw [List.length_map,enumLength,reps_length b]

variable {A W : Type} [TCS178.Sem A] (S : System A W) (a : B.Exact A)
noncomputable def canonical (k i : ℕ) (u : (S.seq k).U) :=
  (S.levels a).assemble.tree i k ((S.seq k).rep u)
theorem canonical_peak {i k : ℕ} (m : i ∈ low B.h) (p : 1 ≤ k) (u : (S.seq k).U) :
    peak B (((S.seq k).level B k).stage) i u (S.r k) (canonical S a k i u) := by
  let D := S.levels a
  let w := (S.seq k).rep u
  have e (t : Dia A) (b : B.fits i (S.r k) t) :
      (D.view i).Real k w t ↔ (((S.seq k).level B k).stage.V i).Real k u t := by
    rw [D.same i k _ w b]
    change (((S.seq k).level B k).stage.V i).Real k ((S.seq k).eval w) t ↔ _
    unfold w;rw [(S.seq k).onto]
  obtain ⟨l,h⟩ := low_mem.mp m
  have base := D.assemble.univ i k w l h p
  have b := base.size _ le_rfl
  exact ⟨b,(e _ b).mp (base.true_tree _ le_rfl),
    fun t z g => base.universal _ le_rfl t z ((e _ z).mpr g)⟩

theorem row_iff (p N : Params) :
    S.checkRows a p N ↔ ∀ j ∈ low B.h,
      rowCondition (((S.seq (p j)).level B (p j)).stage)
        (((S.seq (N 1)).level B (N 1)).stage) j N (canonical S a (p j)) := by
  constructor
  · intro e j m n d y f v
    obtain ⟨bn,bf⟩ := fitsParams d (low_mem.mp m).2
    obtain ⟨z,_,g,_,w,h,k,s⟩ := e j m n d y ((S.seq _).complete _) f
      (((S.seq _).level B _).stage.vector S.all a v) ((S.jobIff a _ bn y f).mpr v)
    exact ⟨z,g,(S.jobIff a _ bf z g).mp w,h,fun i q t r =>
      k i q t (diagrams_ok S.all _ _ _ (true_label _ v i t r).1) r,s⟩
  · intro e j m n d y _ f _ v
    obtain ⟨bn,bf⟩ := fitsParams d (low_mem.mp m).2
    obtain ⟨z,g,w,h,k,s⟩ := e j m n d y f ((S.jobIff a _ bn y f).mp v)
    exact ⟨z,(S.seq _).complete _,g,((S.seq _).level B _).stage.vector S.all a w,
      (S.jobIff a _ bf z g).mpr w,h,fun i q t _ => k i q t,s⟩
#print axioms frameSetup
#print axioms canonical_peak
#print axioms row_iff
end DirectTests.Finite
