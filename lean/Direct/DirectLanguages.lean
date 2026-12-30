import TCS178
/- 
Derived from Hao Wu and Liangran Zhao, DotDepth.lean, Apache-2.0.
Source commit 01266a86f00fb88eb4fa0327baec102c4b018d7c.
Extracted only the language, finite automata, and word-model results.
Adapted for the TCS178 Lean project. See NOTICE.md and CHANGES.md.
-/
import Mathlib.Computability.TuringMachine.ToPartrec
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finite.Prod
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Submonoid.Membership
import Mathlib.Data.Set.Card
import Mathlib.Algebra.Group.PUnit
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Semigroup
import Mathlib.Topology.Clopen
import Mathlib.Logic.Equiv.List
import Mathlib.Computability.RE
import Mathlib.Computability.Primrec.List
import Mathlib.Tactic.Choose
import Mathlib.Data.List.Sublists
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.Algebra.Group.Idempotent
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.Preorder.Finite
import Mathlib.Data.Fintype.Pi
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Order.Zorn
import Mathlib.Tactic.FinCases
import Mathlib.Data.Set.Basic
import Mathlib.Data.Finite.Defs
import Mathlib.Data.List.OfFn
import Std
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Data.Finite.Set
import Mathlib.Order.WellFoundedSet
import Mathlib.Order.UpperLower.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Topology.Algebra.Monoid.Defs
import Mathlib.Topology.Separation.Profinite
import Mathlib.Topology.Metrizable.CompletelyMetrizable
import Mathlib.Order.WellQuasiOrder
import Mathlib.Order.Filter.Finite
import Mathlib.Data.Set.Finite.List
import Mathlib.Order.WellFounded
import Mathlib.Topology.Separation.Regular
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Fin.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.Computability.DFA

/- Generation.Quotients -/
section DDUnit013

/-!
# Finite quotients, separation and compact representatives

Finite quotients are implemented as finite-valued homomorphisms with clopen
fibres. They need not be onto. A point-separating family suffices.
-/

open Set

namespace LanguageBase.Generation

universe u

variable {X Y : Type u} [Monoid X] [TopologicalSpace X]

structure Test (X : Type u) [Monoid X] [TopologicalSpace X] where
  Carrier : Type u
  [mon : Monoid Carrier]
  [fin : Finite Carrier]
  hom : X →* Carrier
  clopen (a : Carrier) : IsClopen {x | hom x = a}

attribute [instance] Test.mon Test.fin

/-- Continuous finite monoid tests distinguish points. -/
def Separated (X : Type u) [Monoid X] [TopologicalSpace X] : Prop :=
  ∀ x y : X, x ≠ y → ∃ p : Test X, p.hom x ≠ p.hom y

namespace Test

instance : Nonempty (Test X) :=
  ⟨{ Carrier := PUnit.{u+1}
     hom := 1
     clopen := fun a => by
       have h : {x : X | (1 : X →* PUnit.{u+1}) x = a} = univ :=
         eq_univ_of_forall fun _ => Subsingleton.elim _ _
       rw [h]
       exact isClopen_univ }⟩

def join (p q : Test X) : Test X where
  Carrier := p.Carrier × q.Carrier
  hom := p.hom.prod q.hom
  clopen a := by
    have e : {x | (p.hom.prod q.hom) x = a} =
        {x | p.hom x = a.1} ∩ {x | q.hom x = a.2} := by
      ext x
      exact Prod.ext_iff
    rw [e]
    exact (p.clopen _).inter (q.clopen _)

def Refines (q p : Test X) := ∀ ⦃x y⦄, q.hom x = q.hom y → p.hom x = p.hom y

theorem join_left (p q : Test X) : (p.join q).Refines p :=
  fun _ _ h => congrArg Prod.fst h

theorem join_right (p q : Test X) : (p.join q).Refines q :=
  fun _ _ h => congrArg Prod.snd h

private theorem apart_open (p : Test X) : IsOpen {z : X × X | p.hom z.1 ≠ p.hom z.2} := by
  apply isOpen_iff_forall_mem_open.mpr
  intro z hz
  refine ⟨_,?_,((p.clopen (p.hom z.1)).prod (p.clopen (p.hom z.2))).isOpen,⟨rfl,rfl⟩⟩
  rintro ⟨x,y⟩ ⟨hx,hy⟩ eq
  exact hz (hx.symm.trans (eq.trans hy))

/-- Separate two disjoint compact sets simultaneously by one finite test. -/
theorem distinguish (sep : Separated X) {K L : Set X} (hK : IsCompact K)
    (hL : IsCompact L) (disj : Disjoint K L) :
    ∃ p : Test X, ∀ x ∈ K, ∀ y ∈ L, p.hom x ≠ p.hom y := by
  let D := fun p : Test X => {z : X × X | p.hom z.1 ≠ p.hom z.2}
  have cover : K ×ˢ L ⊆ ⋃ p, D p := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    have ne : x ≠ y := by
      rintro rfl
      exact disjoint_left.mp disj hx hy
    exact mem_iUnion.mpr (sep x y ne)
  have dir : Directed (· ⊆ ·) D := by
    intro p q
    exact ⟨p.join q,fun _ h e => h (p.join_left q e),fun _ h e => h (p.join_right q e)⟩
  obtain ⟨p,hp⟩ := (hK.prod hL).elim_directed_cover D apart_open cover dir
  exact ⟨p,fun x hx y hy => hp (show (x,y) ∈ K ×ˢ L from ⟨hx,hy⟩)⟩

/-- A finite family of pairs. For pairs whose images meet, the actual sets
must meet. This is the direction used to transfer a whole middle label. -/
theorem simultaneous (sep : Separated X) (p : Test X) {ι : Type*} [Finite ι]
    (K L : ι → Set X) (hK : ∀ i, IsCompact (K i)) (hL : ∀ i, IsCompact (L i)) :
    ∃ q : Test X, q.Refines p ∧ ∀ i, ∀ x ∈ K i, ∀ y ∈ L i, q.hom x = q.hom y →
      ∃ z, z ∈ K i ∧ z ∈ L i := by
  have aux : ∀ S : Set ι, ∃ q : Test X, q.Refines p ∧
      ∀ i ∈ S, ∀ x ∈ K i, ∀ y ∈ L i, q.hom x = q.hom y →
        ∃ z, z ∈ K i ∧ z ∈ L i := by
    intro S
    induction S, Set.toFinite S using Set.Finite.induction_on with
    | empty => exact ⟨p,fun _ _ h => h, by simp⟩
    | @insert i S _ _ ih =>
      obtain ⟨q,hq,old⟩ := ih
      by_cases good : ∃ z, z ∈ K i ∧ z ∈ L i
      · refine ⟨q,hq,?_⟩
        intro j hj
        rcases mem_insert_iff.mp hj with rfl | hj
        · exact fun _ _ _ _ _ => good
        · exact old _ hj
      · have d : Disjoint (K i) (L i) :=
          disjoint_left.mpr fun z hz hl => good ⟨z,hz,hl⟩
        obtain ⟨r,hr⟩ := distinguish sep (hK i) (hL i) d
        refine ⟨q.join r,fun _ _ eq => hq (q.join_left r eq),?_⟩
        intro j hj x hx y hy eq
        rcases mem_insert_iff.mp hj with rfl | hj
        · exact (hr x hx y hy (q.join_right r eq)).elim
        · exact old j hj x hx y hy (q.join_left r eq)
  obtain ⟨q,hq,ok⟩ := aux univ
  exact ⟨q,hq,fun i => ok i (mem_univ _)⟩

variable [Monoid Y] [Finite Y] [TopologicalSpace Y] [DiscreteTopology Y]

/-- Retain a discrete control coordinate exactly. -/
def withControl (p : Test X) (Y : Type u) [Monoid Y] [Finite Y]
    [TopologicalSpace Y] [DiscreteTopology Y] : Test (X × Y) where
  Carrier := p.Carrier × Y
  hom := p.hom.prodMap (MonoidHom.id Y)
  clopen a := by
    have e : {x | (p.hom.prodMap (MonoidHom.id Y)) x = a} =
        {x | p.hom x = a.1} ×ˢ ({a.2} : Set Y) := by
      ext x
      exact Prod.ext_iff
    rw [e]
    exact (p.clopen _).prod ⟨isClosed_discrete _,isOpen_discrete _⟩

theorem separated_prod (sep : Separated X) : Separated (X × Y) := by
  rintro ⟨x,i⟩ ⟨y,j⟩ ne
  by_cases eq : x = y
  · obtain ⟨p⟩ := (inferInstance : Nonempty (Test X))
    exact ⟨p.withControl Y, fun h => ne (Prod.ext eq (congrArg (fun z : p.Carrier × Y => z.2) h))⟩
  · obtain ⟨p,hp⟩ := sep x y eq
    exact ⟨p.withControl Y, fun h => hp (congrArg Prod.fst h)⟩

end Test

variable {B : Type*} [PartialOrder B]

/-- Every fixed lower bound is closed. For a finite product of power monoids
this follows by intersecting the individual closed membership sets. -/
def ClosedValues (Q : X → B) : Prop := ∀ b, IsClosed {x | b ≤ Q x}

namespace ClosedValues

variable {Q : X → B} (closed : ClosedValues Q)
include closed

omit [Monoid X] in
theorem bad_closed [Finite B] (b : B) : IsClosed {x | ¬ Q x ≤ b} := by
  have eq : {x | ¬ Q x ≤ b} = ⋃ c ∈ {c | ¬ c ≤ b}, {x | c ≤ Q x} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion]
    exact ⟨fun h => ⟨Q x,h,le_rfl⟩,fun ⟨_,h,k⟩ le => h (k.trans le)⟩
  rw [eq]
  exact (Set.toFinite _).isClosed_biUnion fun _ _ => closed _

variable [CompactSpace X]

theorem test_at [Finite B] (sep : Separated X) (x : X) :
    ∃ p : Test X, ∀ z, p.hom z = p.hom x → Q z ≤ Q x := by
  have disj : Disjoint {z | ¬ Q z ≤ Q x} {x} := by
    apply disjoint_left.mpr
    rintro z hz rfl
    exact hz le_rfl
  obtain ⟨p,hp⟩ := Test.distinguish sep (closed.bad_closed _).isCompact isCompact_singleton disj
  exact ⟨p,fun z eq => by
    by_contra bad
    exact hp z bad x rfl eq⟩

/-- A compact relation pairing each point in K with a dominating label
realised somewhere in K. No continuity of Q is required. -/
theorem representatives [Finite B] [TopologicalSpace B] (sep : Separated X)
    {K : Set X} (hK : IsCompact K) :
    ∃ R : Set (X × B), IsCompact R ∧ Prod.fst '' R = K ∧
      ∀ a ∈ R, Q a.1 ≤ a.2 ∧ ∃ x ∈ K, Q x = a.2 := by
  choose p hp using fun x : K => closed.test_at sep x.val
  let U := fun x : K => {z | (p x).hom z = (p x).hom x.val}
  have cl : ∀ x, IsClopen (U x) := fun x => (p x).clopen _
  have cover : K ⊆ ⋃ x, U x := fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩,rfl⟩
  obtain ⟨F,hF⟩ := hK.elim_finite_subcover U (fun x => (cl x).isOpen) cover
  let A (x : K) := (fun z => (z,Q x.val)) '' (K ∩ U x)
  refine ⟨⋃ x ∈ F, A x, ?_, ?_, ?_⟩
  · exact F.isCompact_biUnion (fun x _ => (hK.inter_right (cl x).isClosed).image
      (continuous_id.prodMk continuous_const))
  · ext z
    constructor
    · rintro ⟨a,ha,rfl⟩
      obtain ⟨x,hx⟩ := mem_iUnion.mp ha
      obtain ⟨_,y,hy,rfl⟩ := mem_iUnion.mp hx
      exact hy.1
    · intro hz
      obtain ⟨x,hx⟩ := mem_iUnion.mp (hF hz)
      obtain ⟨hf,hu⟩ := mem_iUnion.mp hx
      exact ⟨(z,Q x.val),mem_iUnion.mpr ⟨x,mem_iUnion.mpr ⟨hf,z,⟨hz,hu⟩,rfl⟩⟩,rfl⟩
  · intro a ha
    obtain ⟨x,hx⟩ := mem_iUnion.mp ha
    obtain ⟨_,y,hy,rfl⟩ := mem_iUnion.mp hx
    exact ⟨hp x y hy.2, x.val, x.prop, rfl⟩

end ClosedValues

end LanguageBase.Generation

end DDUnit013


/- Generation.Words -/
namespace LanguageBase.Generation
open Set
abbrev words {X : Type*} [Monoid X] (s : Set X) : Set X := (Submonoid.closure s : Set X)
variable {X : Type*} [Monoid X] [TopologicalSpace X] [CompactSpace X]
theorem Test.inside (sep : Separated X) {U : Set X} (openU : IsOpen U) {x : X} (hx : x ∈ U) :
    ∃ p : Test X, ∀ z, p.hom z = p.hom x → z ∈ U := by
  have d : Disjoint Uᶜ {x} := by
    apply disjoint_left.mpr
    rintro y hy rfl
    exact hy hx
  obtain ⟨p,hp⟩ := Test.distinguish sep openU.isClosed_compl.isCompact isCompact_singleton d
  exact ⟨p,fun z eq => by
    by_contra no
    exact hp z no x rfl eq⟩

end LanguageBase.Generation

section DDUnit014

/-!
# Word monoid operations for §2

The hierarchy will use the actual clopen subsets of a compact word monoid.
A marked product can be peeled at either end because cuts are comparable
and the letter markers are indivisible. No cancellation is assumed for
arbitrary pseudowords.
-/

open Set
open scoped Pointwise

namespace LanguageBase.Generation

/-- Structural properties used before any hierarchy of tests is defined. -/
structure WordModel (A U : Type*) [Monoid U] [TopologicalSpace U] [ContinuousMul U] where
  letter : A → U
  separated : Separated U
  generated : (Submonoid.closure (range letter)).topologicalClosure = ⊤
  cuts : ∀ u v x y : U, u*v = x*y →
    ∃ t, (u=x*t ∧ y=t*v) ∨ (x=u*t ∧ v=t*y)
  openCuts : IsOpenMap (fun p : U × U => p.1*p.2)
  unitCut : ∀ x y : U, 1 = x*y → x = 1 ∧ y = 1
  markerCut : ∀ (a : A) (x y : U), letter a = x*y → x = 1 ∨ y = 1
  nonempty : ∀ a, letter a ≠ 1
  unitOpen : IsOpen ({1} : Set U)
  markerOpen : ∀ a, IsOpen ({letter a} : Set U)

variable {A U : Type*} [Monoid U] [TopologicalSpace U] [ContinuousMul U]

namespace WordModel

variable (W : WordModel A U)

include W in
theorem dense {K : Set U} (closed : IsClosed K)
    (start : words (range W.letter) ⊆ K) (x : U) : x ∈ K := by
  have hx : x ∈ (Submonoid.closure (range W.letter)).topologicalClosure := by
    rw [W.generated]
    trivial
  exact closure_minimal start closed hx

include W in
theorem head [Finite A] [T2Space U] [CompactSpace U] {x : U} (hx : x ≠ 1) :
    ∃ a y, W.letter a * y = x := by
  let F := fun a => range (fun y => W.letter a * y)
  let K := ({1} : Set U) ∪ ⋃ a, F a
  have closed : IsClosed K := isClosed_singleton.union
    (isClosed_iUnion_of_finite fun a =>
      (isCompact_range (show Continuous (fun y => W.letter a * y) from
        continuous_const.mul continuous_id)).isClosed)
  have start : words (range W.letter) ⊆ K := by
    intro w hw
    change w ∈ Submonoid.closure (range W.letter) at hw
    induction hw using Submonoid.closure_induction_left with
    | one => exact .inl rfl
    | mul_left u hu v _ _ =>
      obtain ⟨a,rfl⟩ := hu
      exact .inr (mem_iUnion.mpr ⟨a,v,rfl⟩)
  exact mem_iUnion.mp ((W.dense closed start x).resolve_left hx)

include W in
theorem clopen_product [T2Space U] [CompactSpace U] {S T : Set U}
    (s : IsClopen S) (t : IsClopen T) : IsClopen (S*T) := by
  refine ⟨(s.isClosed.isCompact.mul t.isClosed.isCompact).isClosed,?_⟩
  rw [← Set.image_mul_prod]
  exact W.openCuts _ (s.isOpen.prod t.isOpen)

theorem marker_left {a b : A} {x y : U} (eq : W.letter a * x = W.letter b * y) :
    W.letter a = W.letter b ∧ x = y := by
  obtain ⟨t,⟨ha,hy⟩ | ⟨hb,hx⟩⟩ := W.cuts _ _ _ _ eq
  · have e := (W.markerCut _ _ _ ha).resolve_left (W.nonempty b)
    rw [e,mul_one] at ha
    rw [e,one_mul] at hy
    exact ⟨ha,hy.symm⟩
  · have e := (W.markerCut _ _ _ hb).resolve_left (W.nonempty a)
    rw [e,mul_one] at hb
    rw [e,one_mul] at hx
    exact ⟨hb.symm,hx⟩

theorem marker_right {a b : A} {x y : U} (eq : x * W.letter a = y * W.letter b) :
    W.letter a = W.letter b ∧ x = y := by
  obtain ⟨t,⟨hx,hb⟩ | ⟨hy,ha⟩⟩ := W.cuts _ _ _ _ eq
  · have e := (W.markerCut _ _ _ hb).resolve_right (W.nonempty a)
    rw [e,one_mul] at hb
    rw [e,mul_one] at hx
    exact ⟨hb.symm,hx⟩
  · have e := (W.markerCut _ _ _ ha).resolve_right (W.nonempty b)
    rw [e,one_mul] at ha
    rw [e,mul_one] at hy
    exact ⟨ha,hy.symm⟩

def mark (S : Set U) (a : A) (T : Set U) : Set U := S * {W.letter a} * T

theorem mem_mark {S T : Set U} {a : A} {x : U} :
    x ∈ W.mark S a T ↔ ∃ l ∈ S, ∃ r ∈ T, l * W.letter a * r = x := by
  constructor
  · rintro ⟨_,⟨l,hl,y,hy,rfl⟩,r,hr,rfl⟩
    exact ⟨l,hl,r,hr,by rw [mem_singleton_iff.mp hy]⟩
  · rintro ⟨l,hl,r,hr,rfl⟩
    exact ⟨_,⟨l,hl,_,rfl,rfl⟩,r,hr,rfl⟩

def leftQ (b : A) (S : Set U) := {x | W.letter b * x ∈ S}

def rightQ (b : A) (S : Set U) := {x | x * W.letter b ∈ S}

/-- Letter quotients consume the outer gap, or the adjacent marker if
the corresponding outer gap accepts the empty word. -/
theorem leftQ_mark (S T : Set U) (a b : A) :
    W.leftQ b (W.mark S a T) =
      W.mark (W.leftQ b S) a T ∪ {x | (1 ∈ S ∧ W.letter b = W.letter a) ∧ x ∈ T} := by
  ext x
  constructor
  · intro hx
    obtain ⟨l,hl,r,hr,eq⟩ := W.mem_mark.mp hx
    rw [mul_assoc] at eq
    obtain ⟨t,⟨el,ex⟩ | ⟨eb,er⟩⟩ := W.cuts _ _ _ _ eq
    · left
      exact W.mem_mark.mpr ⟨t,show W.letter b * t ∈ S from el ▸ hl,r,hr,by rw [mul_assoc,ex]⟩
    · rcases W.markerCut _ _ _ eb with e | e
      · subst l
        rw [one_mul] at eb
        rw [← eb] at er
        obtain ⟨ab,rx⟩ := W.marker_left er
        exact .inr ⟨⟨hl,ab.symm⟩,rx ▸ hr⟩
      · subst t
        rw [mul_one] at eb
        rw [one_mul] at er
        left
        refine W.mem_mark.mpr ⟨1,?_,r,hr,by rw [one_mul,er]⟩
        change W.letter b * 1 ∈ S
        rwa [mul_one,eb]
  · rintro (hx | ⟨⟨one,e⟩,ht⟩)
    · obtain ⟨l,hl,r,hr,rfl⟩ := W.mem_mark.mp hx
      exact W.mem_mark.mpr ⟨_,hl,r,hr,by simp only [mul_assoc]⟩
    · exact W.mem_mark.mpr ⟨1,one,x,ht,by rw [one_mul,e]⟩

theorem rightQ_mark (S T : Set U) (a b : A) :
    W.rightQ b (W.mark S a T) =
      W.mark S a (W.rightQ b T) ∪ {x | (1 ∈ T ∧ W.letter b = W.letter a) ∧ x ∈ S} := by
  ext x
  constructor
  · intro hx
    obtain ⟨l,hl,r,hr,eq⟩ := W.mem_mark.mp hx
    obtain ⟨t,⟨el,eb⟩ | ⟨ex,er⟩⟩ := W.cuts _ _ _ _ eq
    · rcases W.markerCut _ _ _ eb with e | e
      · subst t
        rw [one_mul] at eb
        rw [mul_one] at el
        left
        refine W.mem_mark.mpr ⟨l,hl,1,?_,by rw [mul_one,el]⟩
        change 1 * W.letter b ∈ T
        rwa [one_mul,eb]
      · subst r
        rw [mul_one] at eb
        rw [← eb] at el
        obtain ⟨ab,lx⟩ := W.marker_right el
        exact .inr ⟨⟨hr,ab.symm⟩,lx ▸ hl⟩
    · left
      exact W.mem_mark.mpr ⟨l,hl,t,show t * W.letter b ∈ T from er ▸ hr,ex.symm⟩
  · rintro (hx | ⟨⟨one,e⟩,hs⟩)
    · obtain ⟨l,hl,r,hr,rfl⟩ := W.mem_mark.mp hx
      exact W.mem_mark.mpr ⟨l,hl,_,hr,by simp only [mul_assoc]⟩
    · exact W.mem_mark.mpr ⟨x,hs,1,one,by rw [mul_one,e]⟩

end WordModel
end LanguageBase.Generation

end DDUnit014


/- Generation.Families -/
section DDUnit015

/-!
# Compact test families, products and cuts

Closure under letter quotients gives compatibility for *all* pseudoword
contexts by density. A local intersection property suffices for compact
cut lifting. A second use of the same compactness argument splits an
individual true test into two tests at any given factorization.
-/

open Set
open scoped Pointwise

namespace LanguageBase.Generation

abbrev Tests (U : Type*) := Set (Set U)

variable {A U : Type*}

def Theory (F : Tests U) (x y : U) : Prop := ∀ S ∈ F, x ∈ S → y ∈ S

theorem Theory.refl (F : Tests U) (x : U) : Theory F x x := fun _ _ h => h

theorem Theory.trans {F : Tests U} {x y z : U}
    (h : Theory F x y) (k : Theory F y z) : Theory F x z :=
  fun S hs hx => k S hs (h S hs hx)

/-- Closure under finite intersections is needed only locally at one
specified point. -/
def LocalMeet (F : Tests U) : Prop :=
  ∀ S ∈ F, ∀ T ∈ F, ∀ x ∈ S, x ∈ T → ∃ D ∈ F, x ∈ D ∧ D ⊆ S ∩ T

/-- At each true product choose two individual tests whose product
is contained in the given test. -/
def LocalSplit [Monoid U] (F : Tests U) : Prop :=
  ∀ S ∈ F, ∀ x y, x*y ∈ S → ∃ L ∈ F, ∃ R ∈ F, x ∈ L ∧ y ∈ R ∧ L*R ⊆ S

namespace WordModel

variable [Monoid U] [TopologicalSpace U] [ContinuousMul U]

structure Family (W : WordModel A U) (F : Tests U) : Prop where
  none : ∅ ∈ F
  all : univ ∈ F
  unit : {1} ∈ F
  clopen : ∀ S ∈ F, IsClopen S
  left : ∀ b S, S ∈ F → W.leftQ b S ∈ F
  right : ∀ b S, S ∈ F → W.rightQ b S ∈ F

namespace Family

variable {W : WordModel A U} {F : Tests U} (G : W.Family F)

include G

theorem closed : IsClosed {z : U × U | Theory F z.1 z.2} := by
  have eq : {z : U × U | Theory F z.1 z.2} =
      ⋂ S ∈ F, (Prod.fst ⁻¹' Sᶜ ∪ Prod.snd ⁻¹' S) := by
    ext z
    simp [Theory,imp_iff_not_or]
  rw [eq]
  exact isClosed_biInter fun S h => ((G.clopen _ h).compl.isClosed.preimage
    continuous_fst).union ((G.clopen _ h).isClosed.preimage continuous_snd)

theorem left_mul {x y : U} (h : Theory F x y) (u : U) : Theory F (u*x) (u*y) := by
  have cl : IsClosed {z : U | Theory F (z*x) (z*y)} := G.closed.preimage
    ((continuous_id.mul continuous_const).prodMk (continuous_id.mul continuous_const))
  apply W.dense cl _ u
  intro w hw
  change w ∈ Submonoid.closure (range W.letter) at hw
  change Theory F (w*x) (w*y)
  induction hw using Submonoid.closure_induction_left with
  | one => rwa [one_mul,one_mul]
  | mul_left z hz w _ ih =>
    obtain ⟨b,rfl⟩ := hz
    rw [mul_assoc,mul_assoc]
    exact fun S hs hx => ih _ (G.left b S hs) hx

theorem right_mul {x y : U} (h : Theory F x y) (u : U) : Theory F (x*u) (y*u) := by
  have cl : IsClosed {z : U | Theory F (x*z) (y*z)} := G.closed.preimage
    ((continuous_const.mul continuous_id).prodMk (continuous_const.mul continuous_id))
  apply W.dense cl _ u
  intro w hw
  change w ∈ Submonoid.closure (range W.letter) at hw
  change Theory F (x*w) (y*w)
  induction hw using Submonoid.closure_induction_right with
  | one => rwa [mul_one,mul_one]
  | mul_right w _ z hz ih =>
    obtain ⟨b,rfl⟩ := hz
    rw [← mul_assoc,← mul_assoc]
    exact fun S hs hx => ih _ (G.right b S hs) hx

theorem compat {x y u v : U} (h : Theory F x u) (k : Theory F y v) :
    Theory F (x*y) (u*v) :=
  (G.right_mul h y).trans (G.left_mul k u)

variable [CompactSpace U]

/-- Every separately tested pair can be realised jointly in the compact
constraint K once each side has local binary meets. -/
theorem realize_pair (meet : LocalMeet F) {x y : U}
    {K : Set (U × U)} (cl : IsClosed K)
    (each : ∀ L ∈ F, ∀ R ∈ F, x ∈ L → y ∈ R →
      ∃ z ∈ K, z.1 ∈ L ∧ z.2 ∈ R) :
    ∃ z ∈ K, Theory F x z.1 ∧ Theory F y z.2 := by
  let I := {p : Set U × Set U // p.1 ∈ F ∧ p.2 ∈ F ∧ x ∈ p.1 ∧ y ∈ p.2}
  let basic : I := ⟨(univ,univ),G.all,G.all,mem_univ _,mem_univ _⟩
  let : Nonempty I := ⟨basic⟩
  let D := fun i : I => K ∩ (i.val.1 ×ˢ i.val.2)
  have closedD : ∀ i, IsClosed (D i) := fun i =>
    cl.inter ((G.clopen _ i.prop.1).isClosed.prod (G.clopen _ i.prop.2.1).isClosed)
  have nonempty : ∀ i, (D i).Nonempty :=
    fun i => each _ i.prop.1 _ i.prop.2.1 i.prop.2.2.1 i.prop.2.2.2
  have dir : Directed (· ⊇ ·) D := by
    intro i j
    obtain ⟨L,hL,hx,ls⟩ := meet _ i.prop.1 _ j.prop.1 x i.prop.2.2.1 j.prop.2.2.1
    obtain ⟨R,hR,hy,rs⟩ := meet _ i.prop.2.1 _ j.prop.2.1 y i.prop.2.2.2 j.prop.2.2.2
    exact ⟨⟨(L,R),hL,hR,hx,hy⟩,
      fun _ h => ⟨h.1,(ls h.2.1).1,(rs h.2.2).1⟩,
      fun _ h => ⟨h.1,(ls h.2.1).2,(rs h.2.2).2⟩⟩
  obtain ⟨z,hz⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    D dir nonempty (fun i => (closedD i).isCompact) closedD
  have all := mem_iInter.mp hz
  exact ⟨z,(all basic).1,fun S hS hx => (all ⟨(S,univ),hS,G.all,hx,mem_univ _⟩).2.1,
    fun T hT hy => (all ⟨(univ,T),G.all,hT,mem_univ _,hy⟩).2.2⟩

theorem split (meet : LocalMeet F) : LocalSplit F := by
  intro S hs x y hxy
  by_contra fail
  let K := {z : U × U | z.1*z.2 ∉ S}
  have cl : IsClosed K :=
    (G.clopen _ hs).compl.isClosed.preimage (continuous_fst.mul continuous_snd)
  have each : ∀ L ∈ F, ∀ R ∈ F, x ∈ L → y ∈ R → ∃ z ∈ K, z.1 ∈ L ∧ z.2 ∈ R := by
    intro L hL R hR hx hy
    have no : ¬ L*R ⊆ S := fun sub => fail ⟨L,hL,R,hR,hx,hy,sub⟩
    obtain ⟨_,⟨l,hl,r,hr,rfl⟩,bad⟩ := not_subset.mp no
    exact ⟨(l,r),bad,hl,hr⟩
  obtain ⟨z,bad,hx,hy⟩ := G.realize_pair meet cl each
  exact bad (G.compat hx hy _ hs hxy)

theorem cuts [T2Space U] (meet : LocalMeet F)
    (mul : ∀ S ∈ F, ∀ T ∈ F, S*T ∈ F)
    {x y w : U} (h : Theory F (x*y) w) :
    ∃ b c, Theory F x b ∧ Theory F y c ∧ b*c = w := by
  let K := {z : U × U | z.1*z.2 = w}
  have cl : IsClosed K := isClosed_eq (continuous_fst.mul continuous_snd) continuous_const
  have each : ∀ L ∈ F, ∀ R ∈ F, x ∈ L → y ∈ R → ∃ z ∈ K, z.1 ∈ L ∧ z.2 ∈ R := by
    intro L hL R hR hx hy
    obtain ⟨l,hl,r,hr,eq⟩ := h _ (mul _ hL _ hR) ⟨x,hx,y,hy,rfl⟩
    exact ⟨(l,r),eq,hl,hr⟩
  obtain ⟨z,eq,hx,hy⟩ := G.realize_pair meet cl each
  exact ⟨z.1,z.2,hx,hy,eq⟩

end Family
end WordModel
end LanguageBase.Generation

end DDUnit015


/- Generation.Polynomial -/
section DDUnit016

/-!
# Polynomial closure over a Boolean basis

The constructors generate exactly gaps, finite unions and marked products.
Ordinary (unmarked) multiplication is derived from the first letter of
the right factor and the corresponding left quotient.
-/

open Set
open scoped Pointwise

namespace LanguageBase.Generation.WordModel

variable {A U : Type*} [Monoid U] [TopologicalSpace U] [ContinuousMul U]

inductive Poly (W : WordModel A U) (F : Tests U) : Set U → Prop
  | gap {S} (h : S ∈ F) : Poly W F S
  | union {S T} (s : Poly W F S) (t : Poly W F T) : Poly W F (S ∪ T)
  | marked {S T} (a : A) (s : Poly W F S) (t : Poly W F T) : Poly W F (W.mark S a T)

def pol (W : WordModel A U) (F : Tests U) : Tests U := {S | W.Poly F S}

variable {W : WordModel A U} {F : Tests U} {S T : Set U} (G : W.Family F)

namespace Poly

theorem member (s : W.Poly F S) : S ∈ W.pol F := s

include G in
theorem gate (s : W.Poly F S) (P : Prop) : W.Poly F {x | P ∧ x ∈ S} := by
  by_cases h : P
  · simpa [h] using s
  · simpa [h] using (Poly.gap (W := W) G.none)

include G in
theorem left (s : W.Poly F S) (b : A) : W.Poly F (W.leftQ b S) := by
  induction s with
  | gap h => exact .gap (G.left b _ h)
  | union _ _ ih ih' => exact .union ih ih'
  | marked a _ t ih _ =>
    rw [W.leftQ_mark]
    exact .union (.marked a ih t) (t.gate G _)

include G in
theorem right (s : W.Poly F S) (b : A) : W.Poly F (W.rightQ b S) := by
  induction s with
  | gap h => exact .gap (G.right b _ h)
  | union _ _ ih ih' => exact .union ih ih'
  | marked a s _ _ ih =>
    rw [W.rightQ_mark]
    exact .union (.marked a s ih) (s.gate G _)

include G in
theorem marker (a : A) : W.Poly F {W.letter a} := by
  have h := Poly.marked (W := W) a (Poly.gap G.unit) (Poly.gap G.unit)
  change W.Poly F ((1 : Set U) * {W.letter a} * 1) at h
  rwa [one_mul,mul_one] at h

include G in
theorem finite_union {ι : Type*} [Finite ι] {f : ι → Set U}
    (h : ∀ i, W.Poly F (f i)) : W.Poly F (⋃ i, f i) := by
  have aux : ∀ J : Set ι, W.Poly F (⋃ i ∈ J, f i) := by
    intro J
    induction J, Set.toFinite J using Set.Finite.induction_on with
    | empty => simpa using (Poly.gap (W := W) G.none)
    | @insert a J _ _ ih =>
      rw [Set.biUnion_insert]
      exact .union (h a) ih
  simpa using aux univ

variable [T2Space U] [CompactSpace U]

include G in
theorem family : W.Family (W.pol F) := by
  refine ⟨Poly.gap G.none,Poly.gap G.all,Poly.gap G.unit,?_,
    fun a _ h => Poly.left G h a,fun a _ h => Poly.right G h a⟩
  intro L h
  change W.Poly F L at h
  induction h with
  | gap h => exact G.clopen _ h
  | union _ _ ih ih' => exact ih.union ih'
  | marked a _ _ ih ih' =>
    exact W.clopen_product (W.clopen_product ih ⟨isClosed_singleton,W.markerOpen a⟩) ih'

variable [Finite A]

include G in
theorem mul (s : W.Poly F S) (t : W.Poly F T) : W.Poly F (S*T) := by
  have eq : S*T = {x | 1 ∈ T ∧ x ∈ S} ∪ ⋃ a, W.mark S a (W.leftQ a T) := by
    ext x
    constructor
    · rintro ⟨u,hu,v,hv,rfl⟩
      change u*v ∈ _
      by_cases empty : v = 1
      · subst v
        rw [mul_one]
        exact .inl ⟨hv,hu⟩
      obtain ⟨a,y,rfl⟩ := W.head empty
      exact .inr (mem_iUnion.mpr ⟨a,W.mem_mark.mpr ⟨u,hu,y,hv,mul_assoc _ _ _⟩⟩)
    · rintro (⟨one,hx⟩ | h)
      · exact ⟨x,hx,1,one,mul_one _⟩
      obtain ⟨a,ha⟩ := mem_iUnion.mp h
      obtain ⟨u,hu,v,hv,rfl⟩ := W.mem_mark.mp ha
      exact ⟨u,hu,W.letter a * v,hv,(mul_assoc _ _ _).symm⟩
  rw [eq]
  exact .union (s.gate G _) (finite_union G (fun a => .marked a s (t.left G a)))

include G in
/-- A useful induction principle with ordinary products and single
letters, derived for the original marked syntax. -/
theorem induction {P : Set U → Prop} (s : W.Poly F S)
    (gapCase : ∀ L ∈ F, P L)
    (letterCase : ∀ a, P {W.letter a})
    (unionCase : ∀ L R, L ∈ W.pol F → R ∈ W.pol F → P L → P R → P (L ∪ R))
    (mulCase : ∀ L R, L ∈ W.pol F → R ∈ W.pol F → P L → P R → P (L*R)) : P S := by
  induction s with
  | gap h => exact gapCase _ h
  | union s t ih ih' => exact unionCase _ _ s t ih ih'
  | marked a s t ih ih' =>
    have m := marker G a
    exact mulCase _ _ (mul G s m) t (mulCase _ _ s m ih (letterCase a)) ih'

end Poly

end LanguageBase.Generation.WordModel

end DDUnit016


/- Generation.Boolean -/
section DDUnit017

/-!
# Boolean test families and the emptiness basis
-/

open Set

namespace LanguageBase.Generation

variable {A U : Type*}

/-- Boolean closure, including the empty language. -/
inductive BoolExpr (F : Tests U) : Set U → Prop
  | none : BoolExpr F ∅
  | atom {S} (h : S ∈ F) : BoolExpr F S
  | neg {S} (h : BoolExpr F S) : BoolExpr F Sᶜ
  | union {S T} (s : BoolExpr F S) (t : BoolExpr F T) : BoolExpr F (S ∪ T)

def boolean (F : Tests U) : Tests U := {S | BoolExpr F S}

variable {F : Tests U} {S T : Set U}

namespace BoolExpr

theorem inter (s : BoolExpr F S) (t : BoolExpr F T) : BoolExpr F (S ∩ T) := by
  simpa only [compl_union,compl_compl] using (s.neg.union t.neg).neg

theorem meet (F : Tests U) : LocalMeet (boolean F) :=
  fun _ hs _ ht _ hx hy => ⟨_,inter hs ht,⟨hx,hy⟩,Subset.rfl⟩

theorem theory {x y : U} : Theory (boolean F) x y ↔ Theory F x y ∧ Theory F y x := by
  constructor
  · intro h
    refine ⟨fun S hs hx => h _ (.atom hs : BoolExpr F S) hx,?_⟩
    intro S hs hy
    by_contra no
    exact (show y ∈ Sᶜ from h _ ((BoolExpr.atom hs).neg) no) hy
  · rintro ⟨xy,yx⟩ S hs
    suffices x ∈ S ↔ y ∈ S from this.mp
    change BoolExpr F S at hs
    induction hs with
    | none => exact iff_of_false id id
    | atom h => exact ⟨xy _ h,yx _ h⟩
    | neg _ ih => exact not_congr ih
    | union _ _ ih ih' => exact or_congr ih ih'

theorem preimage {f : U → U} (base : ∀ L ∈ F, BoolExpr F (f ⁻¹' L))
    (h : BoolExpr F S) : BoolExpr F (f ⁻¹' S) := by
  induction h with
  | none => exact .none
  | atom h => exact base _ h
  | neg _ ih => exact .neg ih
  | union _ _ ih ih' => exact .union ih ih'

end BoolExpr

/-- Boolean closure of the empty-word singleton. -/
def initial (U : Type*) [One U] : Tests U := boolean {{1}}

theorem initial_theory [One U] {x y : U} :
    Theory (initial U) x y ↔ (x = 1 ↔ y = 1) := by
  rw [initial,BoolExpr.theory]
  simp [Theory,iff_iff_implies_and_implies]

theorem initial_cases [One U] {S : Set U} (s : S ∈ initial U) :
    S = ∅ ∨ S = {1} ∨ S = ({1} : Set U)ᶜ ∨ S = univ := by
  have eq : ∀ x y, (x = (1 : U) ↔ y = 1) → x ∈ S → y ∈ S :=
    fun _ _ h => initial_theory.mpr h _ s
  by_cases one : (1 : U) ∈ S
  · by_cases other : ∃ x ∈ S, x ≠ (1 : U)
    · obtain ⟨x,hx,ne⟩ := other
      right; right; right
      apply eq_univ_of_forall
      intro y
      by_cases hy : y = 1
      · rwa [hy]
      exact eq _ _ (iff_of_false ne hy) hx
    · exact .inr (.inl (Subset.antisymm
        (fun x hx => mem_singleton_iff.mpr (Classical.byContradiction fun ne => other ⟨x,hx,ne⟩))
        (singleton_subset_iff.mpr one)))
  · rcases S.eq_empty_or_nonempty with h | ⟨x,hx⟩
    · exact .inl h
    right; right; left
    ext y
    have ne : x ≠ 1 := fun e => one (e ▸ hx)
    exact ⟨fun hy e => one ((mem_singleton_iff.mp e) ▸ hy),
      fun hy => eq _ _ (iff_of_false ne hy) hx⟩

namespace WordModel

variable [Monoid U] [TopologicalSpace U] [ContinuousMul U] {W : WordModel A U}

theorem boolean_family (unit : {1} ∈ F) (cl : ∀ S ∈ F, IsClopen S)
    (left : ∀ b S, S ∈ F → BoolExpr F (W.leftQ b S))
    (right : ∀ b S, S ∈ F → BoolExpr F (W.rightQ b S)) :
    W.Family (boolean F) := by
  refine ⟨BoolExpr.none,?_,BoolExpr.atom unit,?_,?_,?_⟩
  · have h := (BoolExpr.none (F := F)).neg
    rwa [compl_empty] at h
  · intro D h
    change BoolExpr F D at h
    induction h with
    | none => exact isClopen_empty
    | atom h => exact cl _ h
    | neg _ ih => exact ih.compl
    | union _ _ ih ih' => exact ih.union ih'
  · intro b S h
    exact BoolExpr.preimage (f := (W.letter b * ·)) (left b) h
  · intro b S h
    exact BoolExpr.preimage (f := (· * W.letter b)) (right b) h

theorem Family.boolean {F : Tests U} (G : W.Family F) : W.Family (Generation.boolean F) :=
  boolean_family G.unit G.clopen
    (fun b S h => .atom (G.left b S h)) (fun b S h => .atom (G.right b S h))

theorem initial_family [T2Space U] (W : WordModel A U) : W.Family (initial U) := by
  refine boolean_family (mem_singleton _) ?_ ?_ ?_
  · rintro _ h
    rw [mem_singleton_iff.mp h]
    exact ⟨isClosed_singleton,W.unitOpen⟩
  · intro b S h
    have eq : W.leftQ b S = ∅ := by
      rw [mem_singleton_iff.mp h]
      apply eq_empty_of_forall_notMem
      intro x hx
      exact W.nonempty b (W.unitCut _ _ (mem_singleton_iff.mp hx).symm).1
    rw [eq]
    exact .none
  · intro b S h
    have eq : W.rightQ b S = ∅ := by
      rw [mem_singleton_iff.mp h]
      apply eq_empty_of_forall_notMem
      intro x hx
      exact W.nonempty b (W.unitCut _ _ (mem_singleton_iff.mp hx).symm).2
    rw [eq]
    exact .none

end WordModel
end LanguageBase.Generation

end DDUnit017


/- Generation.Ordinary -/
section DDUnit018

/-!
# Ordinary dot-depth syntax

A product is a finite sequence of gaps and individual letter markers.
A polynomial is a finite union of such products. Boolean expressions are
formed relative to the set of all ordinary words. No topology or compact
word model occurs in these definitions.
-/

open Set
open scoped Pointwise

namespace LanguageBase.Generation.Ordinary

variable {A : Type*}

abbrev Languages (A : Type*) := Tests (FreeMonoid A)

inductive Pattern (F : Languages A) : Set (FreeMonoid A) → Prop
  | gap {S} (h : S ∈ F) : Pattern F S
  | cons {S T} (a : A) (first : S ∈ F) (rest : Pattern F T) :
      Pattern F (S * {FreeMonoid.of a} * T)

inductive Polynomial (F : Languages A) : Set (FreeMonoid A) → Prop
  | none : Polynomial F ∅
  | single {S} (h : Pattern F S) : Polynomial F S
  | union {S T} (s : Polynomial F S) (t : Polynomial F T) : Polynomial F (S ∪ T)

def pol (F : Languages A) : Languages A := {S | Polynomial F S}

def basis (A : Type*) : ℕ → Languages A
  | 0 => initial (FreeMonoid A)
  | i+1 => boolean (pol (basis A i))

def positive (A : Type*) : ℕ → Languages A
  | 0 => initial (FreeMonoid A)
  | i+1 => pol (basis A i)

variable {F : Languages A} {S T : Set (FreeMonoid A)}

theorem Pattern.mark (a : A) (s : Pattern F S) (t : Pattern F T) :
    Pattern F (S * {FreeMonoid.of a} * T) := by
  induction s with
  | gap h => exact .cons a h t
  | cons b h _ ih =>
    rw [mul_assoc,mul_assoc]
    exact .cons b h (by rwa [← mul_assoc])

theorem Polynomial.mark (a : A) (s : Polynomial F S) (t : Polynomial F T) :
    Polynomial F (S * {FreeMonoid.of a} * T) := by
  induction s with
  | none => simpa using (Polynomial.none (F := F))
  | single h =>
    induction t with
    | none => simpa using (Polynomial.none (F := F))
    | single k => exact .single (h.mark a k)
    | union _ _ ih ih' => rw [Set.mul_union]; exact .union ih ih'
  | union _ _ ih ih' =>
    rw [Set.union_mul,Set.union_mul]
    exact .union ih ih'

/-- The induction principle used by the finite automaton certificates. -/
theorem Polynomial.induct {P : Set (FreeMonoid A) → Prop}
    (empty : P ∅) (gap : ∀ L ∈ F, P L)
    (join : ∀ L R, P L → P R → P (L ∪ R))
    (mark : ∀ a : A, ∀ L R, P L → P R → P (L * {FreeMonoid.of a} * R))
    (s : Polynomial F S) : P S := by
  induction s with
  | none => exact empty
  | single h =>
    induction h with
    | gap h => exact gap _ h
    | cons a first _ ih => exact mark a _ _ (gap _ first) ih
  | union _ _ ih ih' => exact join _ _ ih ih'

def pointlike {I M : Type*} (i : ℕ) (f : FreeMonoid A → M) (m : I → M) : Prop :=
  ∀ S : Languages A, S.Finite → S ⊆ basis A i → ∃ w : I → FreeMonoid A,
    (∀ j, f (w j) = m j) ∧ ∀ j k, ∀ T ∈ S, w j ∈ T ↔ w k ∈ T

end LanguageBase.Generation.Ordinary

end DDUnit018


/- Generation.Automata -/
section DDUnit023

/-!
# Natural-number codes for finite automata and orbit certificates

A machine code contains its initial state, a list of transition rows and
a list of accepting states. Missing entries go to state zero. Every code
is total, and every run stays in a finite set even for a sparse input.
A common finite inductive invariant certifies a universal word property.
-/

open Set

namespace LanguageBase.Generation.Effective

abbrev Program := ℕ × List (List ℕ)
abbrev Machine := Program × List ℕ
abbrev Word (k : ℕ) := FreeMonoid (Fin k)

variable {S : Type} {k : ℕ}

theorem word_induction {A : Type*} {P : FreeMonoid A → Prop} (w : FreeMonoid A)
    (nil : P 1) (snoc : ∀ u a, P u → P (u * FreeMonoid.of a)) : P w := by
  change P (FreeMonoid.ofList w.toList)
  induction w.toList using List.reverseRecOn with
  | nil => exact nil
  | append_singleton l a ih => exact snoc _ _ ih

def run (δ : S → ℕ → S) (x : S) (w : Word k) : S :=
  w.toList.foldl (fun s a => δ s a.val) x

@[simp] theorem run_one (δ : S → ℕ → S) (x : S) :
    run δ x (1 : Word k) = x := rfl

theorem run_mul (δ : S → ℕ → S) (x : S) (u v : Word k) :
    run δ x (u*v) = run δ (run δ x u) v := by
  simp only [run,FreeMonoid.toList_mul,List.foldl_append]

@[simp] theorem run_snoc (δ : S → ℕ → S) (x : S) (u : Word k) (a : Fin k) :
    run δ x (u * FreeMonoid.of a) = δ (run δ x u) a.val := by rw [run_mul]; rfl

/-- A finite inductive invariant for all words over the specified alphabet. -/
def Orbit (k : ℕ) (δ : S → ℕ → S) (x : S) (P : S → Prop) : Prop :=
  ∃ L : List S, x ∈ L ∧ ∀ s ∈ L, P s ∧ ∀ a < k, δ s a ∈ L

theorem orbit_iff {δ : S → ℕ → S} {x : S} {P : S → Prop}
    (fin : (range (run (k := k) δ x)).Finite) :
    Orbit k δ x P ↔ ∀ w : Word k, P (run δ x w) := by
  constructor
  · rintro ⟨L,start,step⟩ w
    have mem : run δ x w ∈ L := by
      induction w using word_induction with
      | nil => exact start
      | snoc u a ih =>
        rw [run_snoc]
        exact (step _ ih).2 _ a.isLt
    exact (step _ mem).1
  · intro h
    classical
    let L := fin.toFinset.toList
    have eq : ∀ s, s ∈ L ↔ s ∈ range (run (k := k) δ x) := by simp [L]
    refine ⟨L,(eq x).mpr ⟨1,rfl⟩,?_⟩
    intro s hs
    obtain ⟨w,rfl⟩ := (eq _).mp hs
    refine ⟨h w,fun a ha => (eq _).mpr ⟨w * FreeMonoid.of ⟨a,ha⟩,?_⟩⟩
    exact run_snoc _ _ _ _

namespace Program

def step (D : Program) (s a : ℕ) : ℕ := ((D.2[s]?).getD [])[a]?.getD 0

def eval (D : Program) (w : Word k) : ℕ := run D.step D.1 w

def states (D : Program) : List ℕ := D.1 :: 0 :: D.2.flatten

theorem start_mem (D : Program) : D.1 ∈ D.states := List.mem_cons_self

theorem step_mem (D : Program) (s a : ℕ) : D.step s a ∈ D.states := by
  unfold step states
  cases h : D.2[s]? with
  | none => simp
  | some l =>
    simp only [Option.getD_some]
    cases g : l[a]? with
    | none => simp
    | some t =>
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_flatten.mpr ⟨l,List.mem_iff_getElem?.mpr ⟨s,h⟩,
          List.mem_iff_getElem?.mpr ⟨a,g⟩⟩))

@[simp] theorem eval_one (D : Program) : D.eval (1 : Word k) = D.1 := rfl

@[simp] theorem eval_snoc (D : Program) (u : Word k) (a : Fin k) :
    D.eval (u * FreeMonoid.of a) = D.step (D.eval u) a.val := run_snoc _ _ _ _

theorem eval_mem (D : Program) (w : Word k) : D.eval w ∈ D.states := by
  induction w using word_induction with
  | nil => exact D.start_mem
  | snoc _ _ _ => rw [eval_snoc]; exact D.step_mem _ _

theorem finite_eval (D : Program) : (range (D.eval (k := k))).Finite := by
  apply D.states.finite_toSet.subset
  rintro _ ⟨w,rfl⟩
  exact D.eval_mem w

end Program

def accepts (k : ℕ) (D : Machine) : Set (Word k) := {w | D.1.eval w ∈ D.2}

/-- Ordinary finite-state machines can be encoded in this format.
Only existence of a code is used for completeness of the enumeration. -/
theorem finite_table {Q : Type} [Finite Q] (x : Q) (δ : Q → Fin k → Q) :
    ∃ (D : Program) (code : Q → ℕ), Function.Injective code ∧
      D.1 = code x ∧ ∀ q a, D.step (code q) a.val = code (δ q a) := by
  let := Fintype.ofFinite Q
  let e := Fintype.equivFin Q
  let code := fun q => (e q).val
  let rows := List.ofFn (fun i => List.ofFn fun a => code (δ (e.symm i) a))
  refine ⟨(code x,rows),code,fun _ _ h => e.injective (Fin.ext h),rfl,?_⟩
  intro q a
  change ((rows[(e q).val]?).getD [])[a.val]?.getD 0 = _
  simp [rows,(e q).isLt,a.isLt]

end LanguageBase.Generation.Effective

end DDUnit023


/- Generation.Splits -/
section DDUnit024

/-!
# Recording all nonempty-left splits in a finite monoid

The empty-left split is read separately from the right component. Omitting
it from the stored set makes the empty set the off-diagonal entry of the
identity, without imposing restrictions on the carrier.
-/

open Set

namespace LanguageBase.Generation.ProWords

variable {A M N : Type*}

theorem ordinary_cuts {u v x y : FreeMonoid A} (eq : u*v = x*y) :
    ∃ t, (u=x*t ∧ y=t*v) ∨ (x=u*t ∧ v=t*y) := by
  have e : u.toList ++ v.toList = x.toList ++ y.toList := congrArg FreeMonoid.toList eq
  rcases List.append_eq_append_iff.mp e with ⟨l,h⟩ | ⟨l,h⟩
  · exact ⟨FreeMonoid.ofList l,.inr h⟩
  · exact ⟨FreeMonoid.ofList l,.inl h⟩

theorem ordinary_unit {u v : FreeMonoid A} (eq : u*v = 1) : u = 1 ∧ v = 1 := by
  have e : u.toList ++ v.toList = [] := congrArg FreeMonoid.toList eq
  exact List.append_eq_nil_iff.mp e

@[ext] structure Splits (M N : Type*) where
  left : M
  right : N
  cuts : Set (M × N)

namespace Splits

instance [Finite M] [Finite N] : Finite (Splits M N) :=
  Finite.of_injective (fun x => (x.left,x.right,x.cuts)) (by
    rintro ⟨a,b,c⟩ ⟨d,e,f⟩ h
    simpa using h)

variable [Monoid M] [Monoid N]

def times (x y : Splits M N) : Splits M N where
  left := x.left * y.left
  right := x.right * y.right
  cuts := (fun z => (z.1,z.2*y.right)) '' x.cuts ∪
          (fun z => (x.left*z.1,z.2)) '' y.cuts

instance : Monoid (Splits M N) where
  one := ⟨1,1,∅⟩
  mul := times
  one_mul := by
    intro x
    change times ⟨1,1,∅⟩ x = x
    apply Splits.ext <;> simp [times]
  mul_one := by
    intro x
    change times x ⟨1,1,∅⟩ = x
    apply Splits.ext <;> simp [times]
  mul_assoc := by
    intro x y z
    change times (times x y) z = times x (times y z)
    apply Splits.ext <;> simp [times,image_union,image_image,union_assoc,mul_assoc]

variable (f : FreeMonoid A →* M) (g : FreeMonoid A →* N)

def read (w : FreeMonoid A) : Splits M N where
  left := f w
  right := g w
  cuts := {p | ∃ u v, u ≠ 1 ∧ u*v = w ∧ (f u,g v) = p}

theorem read_one : read f g 1 = 1 := by
  apply Splits.ext (map_one f) (map_one g)
  apply eq_empty_of_forall_notMem
  rintro _ ⟨u,v,ne,e,_⟩
  exact ne (ordinary_unit e).1

theorem read_mul (x y : FreeMonoid A) : read f g (x*y) = read f g x * read f g y := by
  apply Splits.ext (map_mul f _ _) (map_mul g _ _)
  ext p
  constructor
  · rintro ⟨u,v,ne,e,rfl⟩
    obtain ⟨t,⟨eu,ey⟩ | ⟨ex,ev⟩⟩ := ordinary_cuts e
    · by_cases ht : t = 1
      · rw [ht,mul_one] at eu
        rw [ht,one_mul] at ey
        left
        refine ⟨(f u,g 1),⟨u,1,ne,by rw [mul_one,eu],rfl⟩,?_⟩
        change (f u,g 1 * g y) = _
        rw [map_one,one_mul,ey]
      · right
        refine ⟨(f t,g v),⟨t,v,ht,ey.symm,rfl⟩,?_⟩
        change (f x * f t,g v) = _
        rw [eu,map_mul]
    · left
      refine ⟨(f u,g t),⟨u,t,ne,ex.symm,rfl⟩,?_⟩
      change (f u,g t * g y) = _
      rw [ev,map_mul]
  · rintro (⟨_,⟨u,v,ne,e,rfl⟩,rfl⟩ | ⟨_,⟨u,v,ne,e,rfl⟩,rfl⟩)
    · refine ⟨u,v*y,ne,by rw [← mul_assoc,e],?_⟩
      rw [map_mul]
      rfl
    · refine ⟨x*u,v,fun h => ne (ordinary_unit h).2,by rw [mul_assoc,e],?_⟩
      rw [map_mul]
      rfl

def encode : FreeMonoid A →* Splits M N :=
  ⟨⟨read f g,read_one f g⟩,read_mul f g⟩

theorem recognizes (S : Set M) (T : Set N) (w : FreeMonoid A) :
    ((1 ∈ S ∧ (encode f g w).right ∈ T) ∨
      ∃ p ∈ (encode f g w).cuts, p.1 ∈ S ∧ p.2 ∈ T) ↔
      ∃ u v, u*v = w ∧ f u ∈ S ∧ g v ∈ T := by
  constructor
  · rintro (⟨h,k⟩ | ⟨_,⟨u,v,_,e,rfl⟩,h,k⟩)
    · exact ⟨1,w,one_mul _,by rwa [map_one],k⟩
    · exact ⟨u,v,e,h,k⟩
  · rintro ⟨u,v,rfl,h,k⟩
    by_cases ne : u = 1
    · rw [ne,map_one] at h
      rw [ne,one_mul]
      exact .inl ⟨h,k⟩
    · exact .inr ⟨_,⟨u,v,ne,rfl,rfl⟩,h,k⟩

end Splits
end LanguageBase.Generation.ProWords

end DDUnit024


/- Generation.Cover -/
section DDUnit029

/-!
# Boolean partitions, covering, and pointlike tuples

The argument is entirely finitary. A failed list of tests gives a cover
by its Boolean atoms. In the converse direction any finite cover can
itself serve as the list of tests.
-/

open Set

namespace LanguageBase.Generation.Ordinary

variable {A M I : Type*}

theorem basis_empty (A : Type*) (i : ℕ) : ∅ ∈ basis A i := by
  cases i <;> exact BoolExpr.none

theorem basis_union {i : ℕ} {S T : Set (FreeMonoid A)} (s : S ∈ basis A i)
    (t : T ∈ basis A i) : S ∪ T ∈ basis A i := by
  cases i <;> exact BoolExpr.union s t

theorem basis_compl {i : ℕ} {S : Set (FreeMonoid A)} (s : S ∈ basis A i) :
    Sᶜ ∈ basis A i := by
  cases i <;> exact BoolExpr.neg s

theorem basis_inter {i : ℕ} {S T : Set (FreeMonoid A)} (s : S ∈ basis A i)
    (t : T ∈ basis A i) : S ∩ T ∈ basis A i := by
  cases i <;> exact BoolExpr.inter s t

theorem basis_univ (A : Type*) (i : ℕ) : univ ∈ basis A i := by
  simpa using basis_compl (basis_empty A i)

theorem basis_sUnion {i : ℕ} {F : Languages A} (fin : F.Finite) (sub : F ⊆ basis A i) :
    ⋃₀ F ∈ basis A i := by
  induction F,fin using Set.Finite.induction_on with
  | empty => simpa using basis_empty A i
  | @insert L F _ _ ih =>
    rw [sUnion_insert]
    exact basis_union (sub (mem_insert _ _)) (ih (Subset.trans (subset_insert _ _) sub))

def atom (F : Languages A) (x : FreeMonoid A) : Set (FreeMonoid A) :=
  {y | ∀ S ∈ F, y ∈ S ↔ x ∈ S}

theorem atom_basis {i : ℕ} {F : Languages A} (fin : F.Finite) (sub : F ⊆ basis A i)
    (x : FreeMonoid A) : atom F x ∈ basis A i := by
  induction F,fin using Set.Finite.induction_on with
  | empty => simpa [atom] using basis_univ A i
  | @insert L F _ _ ih =>
    have hl := sub (mem_insert L F)
    have h := ih (Subset.trans (subset_insert _ _) sub)
    by_cases hx : x ∈ L
    · have eq : atom (insert L F) x = L ∩ atom F x := by ext y; simp [atom,hx]
      exact eq.symm ▸ basis_inter hl h
    · have eq : atom (insert L F) x = Lᶜ ∩ atom F x := by ext y; simp [atom,hx]
      exact eq.symm ▸ basis_inter (basis_compl hl) h

theorem atom_finite {F : Languages A} (fin : F.Finite) : (range (atom F)).Finite := by
  let := fin.to_subtype
  let code := fun x : FreeMonoid A => {S : F | x ∈ S.val}
  let fibre := fun D : Set F => {x | code x = D}
  apply (Set.finite_range fibre).subset
  rintro _ ⟨x,rfl⟩
  refine ⟨code x,?_⟩
  ext y
  exact ⟨fun h L hl => Set.ext_iff.mp h ⟨L,hl⟩,fun h => Set.ext fun L => h _ L.prop⟩

/-- A finite family of level-i languages covering every word, with each
piece disjoint from at least one of the specified target languages. -/
def cover (i : ℕ) (D : I → Set (FreeMonoid A)) : Prop :=
  ∃ F : Languages A, F.Finite ∧ F ⊆ basis A i ∧
    (∀ x, ∃ L ∈ F, x ∈ L) ∧ ∀ L ∈ F, ∃ j, Disjoint L (D j)

def jointMatch (F : Languages A) (D : I → Set (FreeMonoid A)) : Prop :=
  ∃ w : I → FreeMonoid A, (∀ j, w j ∈ D j) ∧ ∀ j k, ∀ T ∈ F, w j ∈ T ↔ w k ∈ T

theorem cover_iff (i : ℕ) (D : I → Set (FreeMonoid A)) :
    cover i D ↔ ∃ F : Languages A, F.Finite ∧ F ⊆ basis A i ∧ ¬jointMatch F D := by
  constructor
  · rintro ⟨F,fin,sub,all,miss⟩
    refine ⟨F,fin,sub,?_⟩
    rintro ⟨w,hw,h⟩
    obtain ⟨L,hL,_⟩ := all 1
    obtain ⟨k,_⟩ := miss L hL
    obtain ⟨S,hS,hin⟩ := all (w k)
    obtain ⟨j,hj⟩ := miss S hS
    exact disjoint_left.mp hj ((h k j S hS).mp hin) (hw j)
  · rintro ⟨F,fin,sub,no⟩
    refine ⟨range (atom F),atom_finite fin,range_subset_iff.mpr (atom_basis fin sub),
      fun x => ⟨_,mem_range_self x,fun _ _ => Iff.rfl⟩,?_⟩
    rintro _ ⟨x,rfl⟩
    by_contra! h
    have meet : ∀ j, ∃ y ∈ atom F x, y ∈ D j := fun j => not_disjoint_iff.mp (h j)
    choose w hw hD using meet
    exact no ⟨w,hD,fun j k T hT => (hw j T hT).trans (hw k T hT).symm⟩

/-- A negative tuple certificate is exactly a finite cover of this form. -/
theorem not_pointlike_iff (i : ℕ) (f : FreeMonoid A → M) (m : I → M) :
    ¬pointlike i f m ↔ cover i (fun j => {w | f w = m j}) := by
  rw [cover_iff]
  constructor
  · intro no
    by_contra! h
    exact no (fun F fin sub => h F fin sub)
  · rintro ⟨F,fin,sub,no⟩ h
    exact no (h F fin sub)

/-- The simultaneous version used for covering, allowing any collection
of accepting subsets of a common finite recognizer. -/
theorem obstruction_iff [Finite M] [Finite I] (i : ℕ) (f : FreeMonoid A → M)
    (D : I → Set M) :
    (∃ m : I → M, (∀ j, m j ∈ D j) ∧ pointlike i f m) ↔
      ¬cover i (fun j => f ⁻¹' D j) := by
  rw [cover_iff]
  constructor
  · rintro ⟨m,hm,h⟩ ⟨F,fin,sub,no⟩
    obtain ⟨w,hw,eq⟩ := h F fin sub
    exact no ⟨w,fun j => show f (w j) ∈ D j from (hw j).symm ▸ hm j,eq⟩
  · intro no
    by_contra! h
    have each : ∀ m : I → M, ∃ F : Languages A, F.Finite ∧ F ⊆ basis A i ∧
        ((∀ j, m j ∈ D j) → ¬jointMatch F (fun j => {w | f w = m j})) := by
      intro m
      by_cases good : ∀ j, m j ∈ D j
      · obtain ⟨F,fin,sub,fail⟩ := (cover_iff i _).mp ((not_pointlike_iff i f m).mp (h m good))
        exact ⟨F,fin,sub,fun _ => fail⟩
      · exact ⟨∅,finite_empty,empty_subset _,fun a => (good a).elim⟩
    choose F fin sub fail using each
    refine no ⟨⋃ m, F m,finite_iUnion fin,iUnion_subset sub,?_⟩
    rintro ⟨w,hw,eq⟩
    exact fail (fun j => f (w j)) hw ⟨w,fun _ => rfl,
      fun j k T ht => eq j k T (mem_iUnion.mpr ⟨_,ht⟩)⟩

end LanguageBase.Generation.Ordinary

end DDUnit029


/- Generation.Completion -/
section DDUnit033

/-!
# A concrete free profinite word monoid

The index type stays small by transporting finite monoids onto Fin n.
The closure of the diagonal contains precisely the points approximable
by ordinary words on every finite family of coordinates. Every morphism
to a finite monoid is already one of those coordinates up to transport.
-/

open Set

namespace LanguageBase.Generation.ProWords

structure Code (A : Type) where
  size : ℕ
  algebra : Monoid (Fin size)
  letters : A → Fin size

variable {A : Type}

namespace Code

/-- A type synonym keeps the transported multiplication local to this code. -/
def Val (c : Code A) := Fin c.size

instance (c : Code A) : Monoid c.Val := c.algebra
instance (c : Code A) : Finite c.Val := inferInstanceAs (Finite (Fin c.size))
instance (c : Code A) : TopologicalSpace c.Val := ⊥
instance (c : Code A) : DiscreteTopology c.Val := ⟨rfl⟩
instance (c : Code A) : ContinuousMul c.Val := ⟨continuous_of_discreteTopology⟩

def morph (c : Code A) : FreeMonoid A →* c.Val :=
  FreeMonoid.lift (show A → c.Val from c.letters)

end Code

abbrev Ambient (A : Type) := ∀ c : Code A, c.Val

def diagonal : FreeMonoid A →* Ambient A := MonoidHom.pi Code.morph

def hull (A : Type) : Submonoid (Ambient A) :=
  (MonoidHom.mrange (diagonal (A := A))).topologicalClosure

abbrev Space (A : Type) := ↥(hull A)

instance (A : Type) : CompactSpace (Space A) :=
  isCompact_iff_compactSpace.mp (Submonoid.isClosed_topologicalClosure _).isCompact

def embed : FreeMonoid A →* Space A where
  toFun w := ⟨diagonal w,subset_closure ⟨w,rfl⟩⟩
  map_mul' x y := Subtype.ext (map_mul diagonal x y)
  map_one' := Subtype.ext (map_one diagonal)

theorem dense : DenseRange (embed (A := A)) := by
  intro x
  rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image,← range_comp]
  exact x.prop

def proj (c : Code A) : Space A →* c.Val where
  toFun x := x.val c
  map_mul' _ _ := rfl
  map_one' := rfl

theorem proj_continuous (c : Code A) : Continuous (proj c) :=
  (continuous_apply c).comp continuous_subtype_val

theorem separated : Separated (Space A) := by
  intro x y ne
  obtain ⟨c,h⟩ : ∃ c : Code A, x.val c ≠ y.val c := by
    by_contra! h
    exact ne (Subtype.ext (funext h))
  exact ⟨{ Carrier := c.Val
           hom := proj c
           clopen := fun a => (isClopen_discrete {a}).preimage (proj_continuous c) },h⟩

/-- The extension is given by projection and transport back to the original
finite monoid. No topology on the codomain is needed in the statement. -/
theorem extend {N : Type} [Monoid N] [Finite N] (f : FreeMonoid A →* N) :
    ∃ q : Space A →* N, (∀ a, IsClopen {x | q x = a}) ∧ q.comp embed = f := by
  let := Fintype.ofFinite N
  let e := (Fintype.equivFin N).symm
  let c : Code A := ⟨Fintype.card N,e.monoid,fun a => e.symm (f (FreeMonoid.of a))⟩
  let iso : c.Val ≃* N := e.mulEquiv
  refine ⟨iso.toMonoidHom.comp (proj c),fun a =>
    (isClopen_discrete {v : c.Val | iso v = a}).preimage (proj_continuous c),?_⟩
  apply FreeMonoid.hom_eq
  intro a
  change iso (c.morph (FreeMonoid.of a)) = _
  rw [Code.morph,FreeMonoid.lift_eval_of]
  exact e.apply_symm_apply _

theorem unique {N : Type} [Monoid N] {q r : Space A →* N}
    (cq : ∀ a, IsClopen {x | q x = a}) (cr : ∀ a, IsClopen {x | r x = a})
    (eq : q.comp embed = r.comp embed) : q = r := by
  apply DFunLike.ext
  intro x
  obtain ⟨w,hq,hr⟩ := dense.exists_mem_open ((cq (q x)).isOpen.inter (cr (r x)).isOpen)
    ⟨x,rfl,rfl⟩
  exact hq.symm.trans ((DFunLike.congr_fun eq w).trans hr)

end LanguageBase.Generation.ProWords

end DDUnit033


/- Generation.ClopenProduct -/
section DDUnit035

/-!
# Products in the concrete profinite word monoid

The finite split monoid recognizes the trace of a clopen product on
ordinary words. Density in each factor and compactness of the product
identify the recognizing clopen set on the whole completion.
-/

open Set
open scoped Pointwise

namespace LanguageBase.Generation

theorem Test.recognize {X : Type*} [Monoid X] [TopologicalSpace X] [CompactSpace X]
    (sep : Separated X) {S : Set X} (s : IsClopen S) :
    ∃ p : Test X, ∃ E : Set p.Carrier, ∀ z, p.hom z ∈ E ↔ z ∈ S := by
  obtain ⟨p,hp⟩ := Test.distinguish sep s.isClosed.isCompact s.compl.isClosed.isCompact
    disjoint_compl_right
  refine ⟨p,p.hom '' S,fun z => ⟨?_,fun h => mem_image_of_mem _ h⟩⟩
  rintro ⟨x,hx,e⟩
  by_contra no
  exact hp x hx z no e

namespace ProWords

variable {A : Type}

theorem from_words {S T : Set (Space A)} (s : IsOpen S) (t : IsClosed T)
    (h : ∀ w, embed w ∈ S → embed w ∈ T) : S ⊆ T := by
  intro x hx
  by_contra no
  obtain ⟨w,hw,hn⟩ := dense.exists_mem_open (s.inter t.isOpen_compl) ⟨x,hx,no⟩
  exact hn (h w hw)

theorem via_finite {X N : Type*} [TopologicalSpace X] [Finite N] {f : X → N}
    (fib : ∀ a, IsClopen {x | f x = a}) (P : N → Prop) :
    IsClopen {x | P (f x)} := by
  have eq : {x | P (f x)} = ⋃ a ∈ {a | P a}, {x | f x = a} := by
    ext x
    simp
  rw [eq]
  exact (Set.toFinite _).isClopen_biUnion (fun _ _ => fib _)

variable {S T : Set (Space A)}

private theorem recognize_product (s : IsClopen S) (t : IsClopen T) :
    ∃ K : Set (Space A), IsClopen K ∧ ∀ w,
      embed w ∈ K ↔ ∃ u v, u*v = w ∧ embed u ∈ S ∧ embed v ∈ T := by
  obtain ⟨p,D,hD⟩ := Test.recognize separated s
  obtain ⟨q,E,hE⟩ := Test.recognize separated t
  let f := p.hom.comp embed
  let g := q.hom.comp embed
  obtain ⟨r,cl,eq⟩ := extend (Splits.encode f g)
  let P := fun z : Splits p.Carrier q.Carrier =>
    (1 ∈ D ∧ z.right ∈ E) ∨ ∃ h ∈ z.cuts, h.1 ∈ D ∧ h.2 ∈ E
  refine ⟨_,via_finite cl P,?_⟩
  intro w
  change P ((r.comp embed) w) ↔ _
  rw [eq]
  refine (Splits.recognizes f g D E w).trans ?_
  simp only [f,g,MonoidHom.comp_apply,hD,hE]

theorem product (s : IsClopen S) (t : IsClopen T) :
    IsClopen (S*T) ∧ ∀ w, embed w ∈ S*T ↔
      ∃ u v, u*v = w ∧ embed u ∈ S ∧ embed v ∈ T := by
  obtain ⟨K,cl,h⟩ := recognize_product s t
  have inc : K ⊆ S*T := by
    apply from_words cl.isOpen (s.isClosed.isCompact.mul t.isClosed.isCompact).isClosed
    intro w hw
    obtain ⟨u,v,rfl,hu,hv⟩ := (h w).mp hw
    exact ⟨_,hu,_,hv,(map_mul embed _ _).symm⟩
  have rev : S*T ⊆ K := by
    rintro _ ⟨x,hx,y,hy,rfl⟩
    refine from_words s.isOpen (cl.isClosed.preimage
      (show Continuous (fun z => z*y) from continuous_id.mul continuous_const)) ?_ hx
    intro u hu
    refine from_words t.isOpen (cl.isClosed.preimage
      (show Continuous (fun z => embed u*z) from continuous_const.mul continuous_id)) ?_ hy
    intro v hv
    change embed u * embed v ∈ K
    rw [← map_mul]
    exact (h _).mpr ⟨u,v,rfl,hu,hv⟩
  rw [Subset.antisymm rev inc]
  exact ⟨cl,h⟩

theorem trace_product (s : IsClopen S) (t : IsClopen T) :
    embed ⁻¹' (S*T) = (embed ⁻¹' S) * (embed ⁻¹' T) := by
  ext w
  rw [mem_preimage,(product s t).2]
  constructor
  · rintro ⟨u,v,e,hu,hv⟩
    exact ⟨u,hu,v,hv,e⟩
  · rintro ⟨u,hu,v,hv,e⟩
    exact ⟨u,v,e,hu,hv⟩

theorem rectangle {K : Set (Space A × Space A)} (openK : IsOpen K)
    {x y : Space A} (h : (x,y) ∈ K) :
    ∃ S T, IsClopen S ∧ IsClopen T ∧ x ∈ S ∧ y ∈ T ∧ S ×ˢ T ⊆ K := by
  obtain ⟨U,V,o,u,hx,hy,sub⟩ := isOpen_prod_iff.mp openK _ _ h
  obtain ⟨p,hp⟩ := Test.inside separated o hx
  obtain ⟨q,hq⟩ := Test.inside separated u hy
  exact ⟨_,_,p.clopen (p.hom x),q.clopen (q.hom y),rfl,rfl,
    fun z hz => sub ⟨hp z.1 hz.1,hq z.2 hz.2⟩⟩

theorem open_mul : IsOpenMap (fun p : Space A × Space A => p.1*p.2) := by
  intro K openK
  apply isOpen_iff_forall_mem_open.mpr
  rintro _ ⟨⟨x,y⟩,h,rfl⟩
  obtain ⟨S,T,s,t,hx,hy,sub⟩ := rectangle openK h
  refine ⟨_,?_,(product s t).1.isOpen,⟨x,hx,y,hy,rfl⟩⟩
  rintro _ ⟨u,hu,v,hv,rfl⟩
  exact ⟨(u,v),sub ⟨hu,hv⟩,rfl⟩

end ProWords
end LanguageBase.Generation

end DDUnit035


/- Generation.Short -/
section DDUnit036

/-!
# Isolating the empty word and single letters

A finite quotient retains exactly the words of length zero or one and
merges all longer words into one element. This controls cuts at these
points even when both factors initially range over the full completion.
-/

open Set

namespace LanguageBase.Generation.ProWords

inductive Short (A : Type)
  | empty
  | letter (a : A)
  | long

variable {A : Type}

namespace Short

private def code : Short A → Option (Option A)
  | empty => none
  | letter a => some (some a)
  | long => some none

instance [Finite A] : Finite (Short A) :=
  Finite.of_injective code (by intro x y; cases x <;> cases y <;> simp [code])

def times : Short A → Short A → Short A
  | empty,x => x
  | x,empty => x
  | _,_ => long

instance : Monoid (Short A) where
  one := empty
  mul := times
  one_mul := by intro x; cases x <;> rfl
  mul_one := by intro x; cases x <;> rfl
  mul_assoc := by intro x y z; cases x <;> cases y <;> cases z <;> rfl

theorem unit {x y : Short A} (h : x*y = 1) : x = 1 ∧ y = 1 := by
  change times x y = empty at h
  cases x <;> cases y <;> simp [times] at h
  exact ⟨rfl,rfl⟩

theorem indivisible {a : A} {x y : Short A} (h : x*y = letter a) : x = 1 ∨ y = 1 := by
  change times x y = letter a at h
  cases x <;> cases y <;> simp [times] at h <;> first | left; rfl | right; rfl

def read : FreeMonoid A →* Short A := FreeMonoid.lift letter

theorem read_of (a : A) : read (FreeMonoid.of a) = letter a := FreeMonoid.lift_eval_of _ _

theorem read_unit {w : FreeMonoid A} (h : read w = 1) : w = 1 := by
  induction w using FreeMonoid.inductionOn' with
  | one => rfl
  | of_mul a w _ =>
    rw [map_mul,read_of] at h
    exact False.elim (by cases (unit h).1)

theorem read_letter {w : FreeMonoid A} {a : A} (h : read w = letter a) : w = FreeMonoid.of a := by
  induction w using FreeMonoid.inductionOn' with
  | one => rw [map_one] at h; cases h
  | of_mul b w _ =>
    rw [map_mul,read_of] at h
    have e := (indivisible h).resolve_left (by intro k; cases k)
    rw [e,mul_one] at h
    rw [read_unit e,mul_one,letter.inj h]

end Short

def letter (a : A) : Space A := embed (FreeMonoid.of a)

variable [Finite A]

noncomputable def short : Space A →* Short A := (extend Short.read).choose

theorem short_clopen (b : Short A) : IsClopen {x | short x = b} :=
  (extend Short.read).choose_spec.1 b

theorem short_embed (w : FreeMonoid A) : short (embed w) = Short.read w :=
  DFunLike.congr_fun (extend Short.read).choose_spec.2 w

theorem short_letter (a : A) : short (letter a) = Short.letter a :=
  (short_embed _).trans (Short.read_of _)

theorem short_unit_fibre : {x : Space A | short x = 1} = {1} := by
  apply Subset.antisymm
  · apply from_words (short_clopen _).isOpen isClosed_singleton
    intro w hw
    have e := Short.read_unit ((short_embed w).symm.trans hw)
    rw [e,map_one]
    rfl
  · exact singleton_subset_iff.mpr (map_one short)

theorem short_letter_fibre (a : A) : {x : Space A | short x = Short.letter a} = {letter a} := by
  apply Subset.antisymm
  · apply from_words (short_clopen _).isOpen isClosed_singleton
    intro w hw
    have e := Short.read_letter ((short_embed w).symm.trans hw)
    rw [e]
    rfl
  · exact singleton_subset_iff.mpr (short_letter _)

theorem one_of_short {x : Space A} (h : short x = 1) : x = 1 := by
  change x ∈ {x : Space A | short x = 1} at h
  rw [short_unit_fibre] at h
  exact h

theorem unit_open : IsOpen ({1} : Set (Space A)) := by
  rw [← short_unit_fibre]
  exact (short_clopen _).isOpen

theorem letter_open (a : A) : IsOpen ({letter a} : Set (Space A)) := by
  rw [← short_letter_fibre]
  exact (short_clopen _).isOpen

theorem unit_cut (x y : Space A) (eq : 1 = x*y) : x = 1 ∧ y = 1 := by
  have e : short x * short y = 1 := by rw [← map_mul,← eq,map_one]
  exact ⟨one_of_short (Short.unit e).1,one_of_short (Short.unit e).2⟩

theorem marker_cut (a : A) (x y : Space A) (eq : letter a = x*y) : x = 1 ∨ y = 1 := by
  have e : short x * short y = Short.letter a := by rw [← map_mul,← eq,short_letter]
  exact (Short.indivisible e).imp one_of_short one_of_short

theorem letter_nonempty (a : A) : letter a ≠ 1 := by
  intro h
  have e := short_letter a
  rw [h,map_one] at e
  cases e

theorem letter_injective : Function.Injective (letter (A := A)) := by
  intro a b h
  exact Short.letter.inj ((short_letter a).symm.trans ((congrArg short h).trans (short_letter b)))

end LanguageBase.Generation.ProWords

end DDUnit036


/- Generation.Comparable -/
section DDUnit037

/-!
# Comparable cuts in the concrete completion

Comparability is a closed existential condition. If two cuts failed it,
small clopen rectangles around both cuts would still fail it. Their two
products are open and meet at the common pseudoword, hence contain the
same ordinary word, whose two cuts are comparable.
-/

open Set
open scoped Pointwise

namespace LanguageBase.Generation.ProWords

section Closed

variable {U : Type*} [Monoid U] [TopologicalSpace U] [ContinuousMul U]
    [T2Space U] [CompactSpace U]

def comparable (U : Type*) [Monoid U] : Set ((U × U) × (U × U)) :=
  {z | ∃ t, (z.1.1=z.2.1*t ∧ z.2.2=t*z.1.2) ∨ (z.2.1=z.1.1*t ∧ z.1.2=t*z.2.2)}

theorem comparable_closed : IsClosed (comparable U) := by
  let X := ((U × U) × (U × U)) × U
  let a := fun x : X => x.1.1.1
  let b := fun x : X => x.1.1.2
  let c := fun x : X => x.1.2.1
  let d := fun x : X => x.1.2.2
  let t := fun x : X => x.2
  have ha : Continuous a := continuous_fst.fst.fst
  have hb : Continuous b := continuous_fst.fst.snd
  have hc : Continuous c := continuous_fst.snd.fst
  have hd : Continuous d := continuous_fst.snd.snd
  have ht : Continuous t := continuous_snd
  let K := {x : X | (a x=c x*t x ∧ d x=t x*b x) ∨ (c x=a x*t x ∧ b x=t x*d x)}
  have closed : IsClosed K :=
    ((isClosed_eq ha (hc.mul ht)).inter (isClosed_eq hd (ht.mul hb))).union
    ((isClosed_eq hc (ha.mul ht)).inter (isClosed_eq hb (ht.mul hd)))
  have eq : comparable U = Prod.fst '' K := by
    ext z
    constructor
    · rintro ⟨v,hv⟩
      exact ⟨(z,v),hv,rfl⟩
    · rintro ⟨⟨z,v⟩,h,rfl⟩
      exact ⟨v,h⟩
  rw [eq]
  exact (closed.isCompact.image continuous_fst).isClosed

end Closed

variable {A : Type}

theorem cuts (u v x y : Space A) (eq : u*v = x*y) :
    ∃ t, (u=x*t ∧ y=t*v) ∨ (x=u*t ∧ v=t*y) := by
  change ((u,v),(x,y)) ∈ comparable (Space A)
  by_contra no
  obtain ⟨K,L,ok,ol,hk,hl,sub⟩ :=
    isOpen_prod_iff.mp comparable_closed.isOpen_compl (u,v) (x,y) no
  obtain ⟨S,T,s,t,hu,hv,st⟩ := rectangle ok hk
  obtain ⟨P,Q,p,q,hx,hy,pq⟩ := rectangle ol hl
  obtain ⟨w,hs,hp⟩ := dense.exists_mem_open
    ((product s t).1.isOpen.inter (product p q).1.isOpen)
    ⟨u*v,⟨u,hu,v,hv,rfl⟩,⟨x,hx,y,hy,eq.symm⟩⟩
  obtain ⟨a,b,ab,ha,hb⟩ := (product s t).2 w |>.mp hs
  obtain ⟨c,d,cd,hc,hd⟩ := (product p q).2 w |>.mp hp
  apply sub (show ((embed a,embed b),(embed c,embed d)) ∈ K ×ˢ L from
    ⟨st ⟨ha,hb⟩,pq ⟨hc,hd⟩⟩)
  obtain ⟨z,⟨e,f⟩ | ⟨e,f⟩⟩ := ordinary_cuts (ab.trans cd.symm)
  · exact ⟨embed z,.inl ⟨by rw [e,map_mul],by rw [f,map_mul]⟩⟩
  · exact ⟨embed z,.inr ⟨by rw [e,map_mul],by rw [f,map_mul]⟩⟩

end LanguageBase.Generation.ProWords

end DDUnit037


/- Generation.Intersection -/
section DDUnit038

/-!
# Local refinements and intersections of marked products

First split one test on a prescribed cut. Then merge any two true tests
by induction on the first: at its product node, split the second along
the displayed cut and merge each side separately. The base case with
a gap uses the same argument with the roles interchanged.
-/

open Set
open scoped Pointwise

namespace LanguageBase.Generation.WordModel.Poly

variable {A U : Type*} [Monoid U] [TopologicalSpace U] [ContinuousMul U]
    [T2Space U] [CompactSpace U] [Finite A]
    {W : WordModel A U} {F : Tests U} (G : W.Family F)

include G

/-- Split any marked product along any cut of an element it accepts. -/
theorem split (basis : LocalMeet F) : LocalSplit (W.pol F) := by
  intro S hs
  let P (D : Set U) := ∀ x y, x * y ∈ D →
    ∃ L ∈ W.pol F, ∃ R ∈ W.pol F, x ∈ L ∧ y ∈ R ∧ L * R ⊆ D
  refine Poly.induction G (P := P) hs ?_ ?_ ?_ ?_
  · intro D hd x y xy
    obtain ⟨L,hL,R,hR,hx,hy,incl⟩ := G.split basis _ hd x y xy
    exact ⟨L,Poly.gap hL,R,Poly.gap hR,hx,hy,incl⟩
  · intro a x y h
    have eq := mem_singleton_iff.mp h
    rcases W.markerCut a x y eq.symm with rfl | rfl
    · rw [one_mul] at eq
      exact ⟨1,Poly.gap G.unit,_,marker G a,rfl,eq,by rw [one_mul]⟩
    · rw [mul_one] at eq
      exact ⟨_,marker G a,1,Poly.gap G.unit,eq,rfl,by rw [mul_one]⟩
  · rintro _ _ _ _ ih ih' x y (h | h)
    · obtain ⟨L,hL,R,hR,hx,hy,sub⟩ := ih _ _ h
      exact ⟨L,hL,R,hR,hx,hy,sub.trans subset_union_left⟩
    · obtain ⟨L,hL,R,hR,hx,hy,sub⟩ := ih' _ _ h
      exact ⟨L,hL,R,hR,hx,hy,sub.trans subset_union_right⟩
  · rintro L R hL hR ih ih' x y ⟨l,hl,r,hr,eq⟩
    obtain ⟨t,⟨hx,er⟩ | ⟨el,hy⟩⟩ := W.cuts x y l r eq.symm
    · obtain ⟨B,hB,C,hC,ht,hc,sub⟩ := ih' t y (er ▸ hr)
      exact ⟨L*B,mul G hL hB,C,hC,⟨l,hl,t,ht,hx.symm⟩,hc,
        by rw [mul_assoc]; exact Set.mul_subset_mul Subset.rfl sub⟩
    · obtain ⟨B,hB,C,hC,hb,ht,sub⟩ := ih x t (el ▸ hl)
      exact ⟨B,hB,C*R,mul G hC hR,hb,⟨t,ht,r,hr,hy.symm⟩,
        by rw [← mul_assoc]; exact Set.mul_subset_mul sub Subset.rfl⟩

omit G [Monoid U] [TopologicalSpace U] [ContinuousMul U] [T2Space U]
    [CompactSpace U] [Finite A] in
private def Merge (H : Tests U) (S T : Set U) : Prop :=
  ∀ x ∈ S, x ∈ T → ∃ D ∈ H, x ∈ D ∧ D ⊆ S ∩ T

/-- The right-hand family can be either the old basis or its polynomial
closure. Only local splitting on that side is required. -/
private theorem merge (H : Tests U) (decomp : LocalSplit H)
    (base : ∀ S ∈ F, ∀ T ∈ H, Merge (W.pol F) S T) :
    ∀ S ∈ W.pol F, ∀ T ∈ H, Merge (W.pol F) S T := by
  intro S hs
  let P (D : Set U) := ∀ T ∈ H, Merge (W.pol F) D T
  refine Poly.induction G (P := P) hs base ?_ ?_ ?_
  · intro a T _ x hx ht
    exact ⟨_,marker G a,hx,fun z hz => ⟨hz,by rwa [mem_singleton_iff.mp hz,
      ← mem_singleton_iff.mp hx]⟩⟩
  · rintro _ _ _ _ ih ih' T hT x (hx | hx) ht
    · obtain ⟨D,hD,xd,sub⟩ := ih T hT x hx ht
      exact ⟨D,hD,xd,fun _ h => ⟨.inl (sub h).1,(sub h).2⟩⟩
    · obtain ⟨D,hD,xd,sub⟩ := ih' T hT x hx ht
      exact ⟨D,hD,xd,fun _ h => ⟨.inr (sub h).1,(sub h).2⟩⟩
  · rintro L R _ _ ih ih' T hT x ⟨l,hl,r,hr,rfl⟩ ht
    obtain ⟨B,hB,C,hC,hb,hc,bc⟩ := decomp T hT l r ht
    obtain ⟨D,hD,hd,d⟩ := ih B hB l hl hb
    obtain ⟨E,hE,he,e⟩ := ih' C hC r hr hc
    exact ⟨D*E,mul G hD hE,⟨l,hd,r,he,rfl⟩,
      subset_inter (Set.mul_subset_mul (d.trans inter_subset_left) (e.trans inter_subset_left))
        ((Set.mul_subset_mul (d.trans inter_subset_right) (e.trans inter_subset_right)).trans bc)⟩

theorem meet (basis : LocalMeet F) : LocalMeet (W.pol F) := by
  have old := merge G F (G.split basis) (by
    intro S hs T ht x hx hy
    obtain ⟨D,hD,hd,sub⟩ := basis S hs T ht x hx hy
    exact ⟨D,Poly.gap hD,hd,sub⟩)
  apply merge G (W.pol F) (split G basis)
  intro S hs T ht x hx hy
  obtain ⟨D,hD,hd,sub⟩ := old T ht S hs x hy hx
  exact ⟨D,hD,hd,by rwa [inter_comm]⟩

/-- Compactness turns the local intersections into actual finite unions
of marked expressions. -/
theorem inter (basis : LocalMeet F) {S T : Set U} (hs : W.Poly F S) (ht : W.Poly F T) :
    W.Poly F (S ∩ T) := by
  let I := {D : Set U // D ∈ W.pol F ∧ D ⊆ S ∩ T}
  have cover : S ∩ T ⊆ ⋃ d : I, d.val := by
    intro x hx
    obtain ⟨D,hD,hd,sub⟩ := meet G basis S hs T ht x hx.1 hx.2
    exact mem_iUnion.mpr ⟨⟨D,hD,sub⟩,hd⟩
  have fam := family G
  have compact := ((fam.clopen S hs).isClosed.inter (fam.clopen T ht).isClosed).isCompact
  obtain ⟨K,sub⟩ := compact.elim_finite_subcover (fun d : I => d.val)
    (fun d => (fam.clopen _ d.prop.1).isOpen) cover
  have eq : S ∩ T = ⋃ i : K, i.val.val := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp (sub hx)
      obtain ⟨ik,xi⟩ := mem_iUnion.mp hi
      exact mem_iUnion.mpr ⟨⟨i,ik⟩,xi⟩
    · exact iUnion_subset fun i => i.val.prop.2
  rw [eq]
  exact finite_union G fun i : K => i.val.prop.1

theorem cut_lifting (basis : LocalMeet F) {x y w : U} (h : Theory (W.pol F) (x*y) w) :
    ∃ b c, Theory (W.pol F) x b ∧ Theory (W.pol F) y c ∧ b*c = w :=
  (family G).cuts (meet G basis) (fun _ s _ t => mul G s t) h

end LanguageBase.Generation.WordModel.Poly

end DDUnit038


/- Generation.Hierarchy -/
section DDUnit039

/-!
# The alternating marked and Boolean levels

The positive relation starts at 1. Its value at 0 is defined as equality
of the base theory, so that descent and induction statements are uniform.
-/

open Set
open scoped Pointwise

namespace LanguageBase.Generation.WordModel

variable {A U : Type*} [Monoid U] [TopologicalSpace U] [ContinuousMul U]

def basis (W : WordModel A U) : ℕ → Tests U
  | 0 => initial U
  | i+1 => boolean (W.pol (W.basis i))

def positive (W : WordModel A U) : ℕ → Tests U
  | 0 => initial U
  | i+1 => W.pol (W.basis i)

/-- The positive preorder; no order on U has to be chosen globally. -/
def rel (W : WordModel A U) (i : ℕ) := Theory (W.positive i)

variable (W : WordModel A U)

theorem rel_refl (i : ℕ) (x : U) : W.rel i x x := Theory.refl _ _

theorem rel_trans {i : ℕ} {x y z : U} (xy : W.rel i x y) (yz : W.rel i y z) :
    W.rel i x z := Theory.trans xy yz

@[instance_reducible] def order (i : ℕ) : Preorder U where
  le := W.rel i
  le_refl := W.rel_refl i
  le_trans := fun _ _ _ => W.rel_trans

theorem boolean_iff (i : ℕ) {x y : U} :
    Theory (W.basis i) x y ↔ W.rel i x y ∧ W.rel i y x := by
  cases i with
  | zero =>
    change Theory (initial U) x y ↔ Theory (initial U) x y ∧ Theory (initial U) y x
    rw [initial_theory,initial_theory]
    exact ⟨fun h => ⟨h,h.symm⟩,fun h => h.1⟩
  | succ i => exact BoolExpr.theory

theorem previous {i : ℕ} {x y : U} (h : W.rel (i+1) x y) :
    Theory (W.basis i) x y :=
  fun _ hs => h _ (Poly.gap hs)

theorem lower {i j : ℕ} (lt : i < j) {x y : U} (h : W.rel j x y) :
    W.rel i x y ∧ W.rel i y x := by
  induction j with
  | zero => omega
  | succ j ih =>
    have step := (W.boolean_iff _).mp (W.previous h)
    rcases Nat.lt_succ_iff.mp lt |>.eq_or_lt with rfl | smaller
    · exact step
    · exact ih smaller step.1

theorem base_iff {i : ℕ} {x y : U} (h : W.rel i x y) : (x = 1 ↔ y = 1) := by
  cases i with
  | zero => exact initial_theory.mp h
  | succ i => exact initial_theory.mp (W.lower (Nat.zero_lt_succ i) h).1

theorem basis_meet (i : ℕ) : LocalMeet (W.basis i) := by
  cases i <;> exact BoolExpr.meet _

variable [T2Space U] [CompactSpace U]

theorem basis_family (i : ℕ) : W.Family (W.basis i) := by
  induction i with
  | zero => exact W.initial_family
  | succ i ih => exact (Poly.family ih).boolean

theorem positive_family (i : ℕ) : W.Family (W.positive i) := by
  cases i with
  | zero => exact W.initial_family
  | succ i => exact Poly.family (W.basis_family i)

theorem rel_closed (i : ℕ) : IsClosed {z : U × U | W.rel i z.1 z.2} :=
  (W.positive_family i).closed

theorem rel_mul {i : ℕ} {x y u v : U} (h : W.rel i x u) (k : W.rel i y v) :
    W.rel i (x*y) (u*v) :=
  (W.positive_family i).compat h k

theorem basis_mul {i : ℕ} {x y u v : U} (h : Theory (W.basis i) x u)
    (k : Theory (W.basis i) y v) : Theory (W.basis i) (x*y) (u*v) :=
  (W.basis_family i).compat h k

variable [Finite A]

theorem rel_cuts {i : ℕ} (pos : 0 < i) {x y w : U} (h : W.rel i (x*y) w) :
    ∃ b c, W.rel i x b ∧ W.rel i y c ∧ b*c = w := by
  cases i with
  | zero => omega
  | succ i => exact Poly.cut_lifting (W.basis_family i) (W.basis_meet i) h

theorem singleton {i : ℕ} (pos : 0 < i) {x : U} (finite : x ∈ words (range W.letter)) :
    {x} ∈ W.positive i := by
  cases i with
  | zero => omega
  | succ i =>
    have G := W.basis_family i
    change x ∈ Submonoid.closure (range W.letter) at finite
    change W.Poly (W.basis i) {x}
    induction finite using Submonoid.closure_induction_left with
    | one => exact .gap G.unit
    | mul_left u hu x _ ih =>
      obtain ⟨a,rfl⟩ := hu
      rw [← Set.singleton_mul_singleton]
      exact Poly.mul G (Poly.marker G a) ih

theorem isolated {i : ℕ} (pos : 0 < i) {x y : U} (finite : x ∈ words (range W.letter))
    (h : W.rel i x y) : y = x := h _ (W.singleton pos finite) rfl

end LanguageBase.Generation.WordModel

end DDUnit039


namespace LanguageBase.Generation.WordModel
variable {A U : Type*} [Monoid U] [TopologicalSpace U] [ContinuousMul U]
    (W : WordModel A U)
def word : FreeMonoid A →* U := FreeMonoid.lift W.letter

@[simp] theorem word_of (a : A) : W.word (FreeMonoid.of a) = W.letter a :=
  FreeMonoid.lift_eval_of _ _

end LanguageBase.Generation.WordModel

/- Generation.Model -/
section DDUnit053

/-!
# The free profinite word model

This instantiates all word monoid assumptions. The only parameter is a
finite alphabet. A finite ordinary morphism gives a continuous morphism
on this same model, so refinements do not change the ambient space.
-/

open Set
open scoped Pointwise

namespace LanguageBase.Generation.ProWords

variable {A : Type}

theorem lift_letter : FreeMonoid.lift (letter (A := A)) = embed := by
  apply FreeMonoid.hom_eq
  intro a
  exact FreeMonoid.lift_eval_of _ _

theorem generated : (Submonoid.closure (range (letter (A := A)))).topologicalClosure = ⊤ := by
  rw [← FreeMonoid.mrange_lift,lift_letter]
  apply top_unique
  intro x _
  exact dense x

variable [Finite A]

def model (A : Type) [Finite A] : WordModel A (Space A) where
  letter := letter
  separated := separated
  generated := generated
  cuts := cuts
  openCuts := open_mul
  unitCut := unit_cut
  markerCut := marker_cut
  nonempty := letter_nonempty
  unitOpen := unit_open
  markerOpen := letter_open

theorem model_word : (model A).word = embed := lift_letter

theorem embed_one {w : FreeMonoid A} (h : embed w = 1) : w = 1 :=
  Short.read_unit (by rw [← short_embed,h,map_one])

theorem embed_injective : Function.Injective (embed (A := A)) := by
  intro u
  induction u using FreeMonoid.inductionOn' with
  | one =>
    intro v h
    rw [map_one] at h
    exact (embed_one h.symm).symm
  | of_mul a u ih =>
    intro v
    induction v using FreeMonoid.inductionOn' with
    | one =>
      intro h
      rw [map_one] at h
      exact embed_one h
    | of_mul b v _ =>
      intro h
      rw [map_mul,map_mul] at h
      obtain ⟨eq,e⟩ := (model A).marker_left (a := a) (b := b) h
      rw [letter_injective eq,ih e]

theorem embed_singleton (w : FreeMonoid A) : IsClopen {embed w} := by
  induction w using FreeMonoid.inductionOn' with
  | one =>
    rw [map_one]
    exact ⟨isClosed_singleton,unit_open⟩
  | of_mul a w ih =>
    rw [map_mul,← Set.singleton_mul_singleton]
    exact (product (show IsClopen {letter a} from ⟨isClosed_singleton,letter_open a⟩) ih).1

section Extensions
omit [Finite A]

variable {N : Type} [Monoid N] [Finite N]

noncomputable def extension (f : FreeMonoid A →* N) : Space A →* N :=
  (extend f).choose

theorem extension_clopen (f : FreeMonoid A →* N) (a : N) :
    IsClopen {x | extension f x = a} := (extend f).choose_spec.1 a

theorem extension_embed (f : FreeMonoid A →* N) (w : FreeMonoid A) :
    extension f (embed w) = f w := DFunLike.congr_fun (extend f).choose_spec.2 w

theorem extension_range (f : FreeMonoid A →* N) : range (extension f) = range f := by
  ext a
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨w,hw⟩ := dense.exists_mem_open (extension_clopen f (extension f x)).isOpen ⟨x,rfl⟩
    exact ⟨w,(extension_embed f w).symm.trans hw⟩
  · rintro ⟨w,rfl⟩
    exact ⟨_,extension_embed f w⟩

theorem extension_onto {f : FreeMonoid A →* N} (onto : Function.Surjective f) :
    Function.Surjective (extension f) := by
  intro a
  obtain ⟨w,rfl⟩ := onto a
  exact ⟨_,extension_embed f w⟩

/-- An emptiness test encoded by the ordinary morphism remains valid. -/
theorem extension_empty (f : FreeMonoid A →* N) (P : N → Prop)
    (test : ∀ w, P (f w) ↔ w = 1) (x : Space A) : P (extension f x) ↔ x = 1 := by
  constructor
  · intro hx
    refine from_words (T := {1}) (via_finite (extension_clopen f) P).isOpen isClosed_singleton ?_ hx
    intro w h
    change P (extension f (embed w)) at h
    rw [extension_embed,test] at h
    rw [h,map_one]
    rfl
  · rintro rfl
    rw [map_one]
    simpa using (test 1).mpr rfl

end Extensions
end LanguageBase.Generation.ProWords

end DDUnit053


/- Generation.Trace -/
section DDUnit054

/-!
# Exact correspondence between ordinary tests and clopen tests

Both directions hold at every level. The polynomial step uses the full
ordinary trace theorem for products. It does not identify a profinite
factor of an ordinary word by an unproved cancellation principle.
-/

open Set
open scoped Pointwise

namespace LanguageBase.Generation.ProWords

variable {A : Type}

def traces (F : Tests (Space A)) : Ordinary.Languages A :=
  (fun S => embed ⁻¹' S) '' F

theorem trace_boolean (F : Tests (Space A)) : traces (boolean F) = boolean (traces F) := by
  ext L
  constructor
  · rintro ⟨S,hS,rfl⟩
    change BoolExpr F S at hS
    change BoolExpr (traces F) _
    induction hS with
    | none => exact .none
    | atom h => exact .atom ⟨_,h,rfl⟩
    | neg _ ih => exact .neg ih
    | union _ _ ih ih' => exact .union ih ih'
  · intro h
    change BoolExpr (traces F) L at h
    induction h with
    | none => exact ⟨∅,BoolExpr.none,rfl⟩
    | atom h =>
      obtain ⟨S,hS,rfl⟩ := h
      exact ⟨S,BoolExpr.atom hS,rfl⟩
    | neg _ ih =>
      obtain ⟨S,hS,rfl⟩ := ih
      exact ⟨Sᶜ,BoolExpr.neg hS,rfl⟩
    | union _ _ ih ih' =>
      obtain ⟨S,hS,rfl⟩ := ih
      obtain ⟨T,hT,rfl⟩ := ih'
      exact ⟨S ∪ T,BoolExpr.union hS hT,rfl⟩

theorem trace_initial [Finite A] : traces (initial (Space A)) = initial (FreeMonoid A) := by
  rw [initial,initial,trace_boolean]
  congr 1
  rw [traces,image_singleton]
  congr 1
  ext w
  exact ⟨embed_one,fun h => by rw [mem_singleton_iff.mp h]; exact map_one _⟩

variable [Finite A]

theorem trace_mark {S T : Set (Space A)} (a : A) (s : IsClopen S) (t : IsClopen T) :
    embed ⁻¹' ((model A).mark S a T) =
      (embed ⁻¹' S) * {FreeMonoid.of a} * (embed ⁻¹' T) := by
  have cl : IsClopen ({(model A).letter a} : Set (Space A)) :=
    ⟨isClosed_singleton,letter_open a⟩
  have eq : embed ⁻¹' {(model A).letter a} = {FreeMonoid.of a} := by
    ext w
    change embed w = embed (FreeMonoid.of a) ↔ w = FreeMonoid.of a
    exact ⟨fun h => embed_injective h,fun h => congrArg embed h⟩
  rw [WordModel.mark,trace_product (product s cl).1 t,trace_product s cl,eq]

theorem trace_pol {F : Tests (Space A)} (G : (model A).Family F) :
    traces ((model A).pol F) = Ordinary.pol (traces F) := by
  ext L
  have cl := (WordModel.Poly.family G).clopen
  constructor
  · rintro ⟨S,hS,rfl⟩
    change (model A).Poly F S at hS
    change Ordinary.Polynomial (traces F) _
    induction hS with
    | gap h => exact .single (.gap ⟨_,h,rfl⟩)
    | union _ _ ih ih' => exact .union ih ih'
    | marked a s t ih ih' =>
      dsimp only
      rw [trace_mark a (cl _ s) (cl _ t)]
      exact ih.mark a ih'
  · intro h
    change Ordinary.Polynomial (traces F) L at h
    refine Ordinary.Polynomial.induct (P := fun S => S ∈ traces ((model A).pol F))
      ?_ ?_ ?_ ?_ h
    · exact ⟨∅,WordModel.Poly.gap G.none,rfl⟩
    · rintro _ ⟨S,hS,rfl⟩
      exact ⟨S,WordModel.Poly.gap hS,rfl⟩
    · rintro _ _ ⟨S,hS,rfl⟩ ⟨T,hT,rfl⟩
      exact ⟨_,WordModel.Poly.union hS hT,rfl⟩
    · rintro a _ _ ⟨S,hS,rfl⟩ ⟨T,hT,rfl⟩
      exact ⟨_,WordModel.Poly.marked a hS hT,trace_mark a (cl _ hS) (cl _ hT)⟩

theorem trace_basis (i : ℕ) : traces ((model A).basis i) = Ordinary.basis A i := by
  induction i with
  | zero => exact trace_initial
  | succ i ih =>
    rw [WordModel.basis,Ordinary.basis,trace_boolean,trace_pol ((model A).basis_family i),ih]

theorem trace_positive (i : ℕ) :
    traces ((model A).positive i) = Ordinary.positive A i := by
  cases i with
  | zero => exact trace_initial
  | succ i =>
    rw [WordModel.positive,Ordinary.positive,trace_pol ((model A).basis_family i),trace_basis]

end LanguageBase.Generation.ProWords

end DDUnit054


/- Generation.Regular -/
section DDUnit055

/-!
# Finite monoid recognizers, clopen sets and the concrete DFA encoding

The transformations act on the right, matching the order in which the
transition table consumes letters. An ordinary Boolean or positive test
therefore has a code in the same format as an input DFA.
-/

open Set

namespace LanguageBase.Generation.Effective

variable {k : ℕ}

structure Action (S : Type) where
  act : S → S

instance {S : Type} : Monoid (Action S) where
  mul x y := ⟨fun s => y.act (x.act s)⟩
  one := ⟨id⟩
  one_mul := by intro x; rfl
  mul_one := by intro x; rfl
  mul_assoc := by intro x y z; rfl

instance {S : Type} [Finite S] : Finite (Action S) :=
  Finite.of_injective Action.act (by rintro ⟨f⟩ ⟨g⟩ h; exact congrArg Action.mk h)

namespace Program

def State (D : Program) := {s : ℕ // s ∈ D.states}

instance (D : Program) : Finite D.State := D.states.finite_toSet

def trans (D : Program) (k : ℕ) : Word k →* Action D.State :=
  FreeMonoid.lift fun a => ⟨fun s => ⟨D.step s.val a.val,D.step_mem _ _⟩⟩

def output (D : Program) (m : Action D.State) : ℕ :=
  (m.act ⟨D.1,D.start_mem⟩).val

theorem recognized (D : Program) (w : Word k) : D.eval w = D.output (D.trans k w) := by
  induction w using word_induction with
  | nil => rw [map_one]; rfl
  | snoc w a ih =>
    rw [eval_snoc,ih,map_mul,trans,FreeMonoid.lift_eval_of]
    rfl

end Program

theorem machine_of_morphism {M : Type} [Monoid M] [Finite M] (f : Word k →* M) (F : Set M) :
    ∃ D : Machine, accepts k D = f ⁻¹' F := by
  classical
  obtain ⟨D,code,inj,start,step⟩ :=
    finite_table (1 : M) (fun s (a : Fin k) => s * f (FreeMonoid.of a))
  have eval : ∀ w : Word k, D.eval w = code (f w) := by
    intro w
    induction w using word_induction with
    | nil => rw [Program.eval_one,start,map_one]
    | snoc w a ih => rw [Program.eval_snoc,ih,map_mul,step]
  let L := ((Set.toFinite F).image code).toFinset.toList
  have mem : ∀ t, t ∈ L ↔ t ∈ code '' F := by simp [L]
  refine ⟨(D,L),?_⟩
  ext w
  change D.eval w ∈ L ↔ f w ∈ F
  rw [eval,mem]
  exact ⟨by rintro ⟨s,hs,e⟩; rwa [← inj e],mem_image_of_mem _⟩

open ProWords

theorem machine_iff_clopen (L : Set (Word k)) :
    (∃ D : Machine, accepts k D = L) ↔
      ∃ S : Set (Space (Fin k)), IsClopen S ∧ embed ⁻¹' S = L := by
  constructor
  · rintro ⟨⟨D,F⟩,rfl⟩
    refine ⟨_,via_finite (extension_clopen (D.trans k)) (fun q => D.output q ∈ F),?_⟩
    ext w
    change D.output (extension (D.trans k) (embed w)) ∈ F ↔ D.eval w ∈ F
    rw [extension_embed,D.recognized]
  · rintro ⟨S,cl,rfl⟩
    obtain ⟨p,F,test⟩ := Test.recognize separated cl
    obtain ⟨D,e⟩ := machine_of_morphism (p.hom.comp embed) F
    exact ⟨D,e.trans (Set.ext fun _ => test _)⟩

theorem machine_of_basis {i : ℕ} {L : Set (Word k)} (h : L ∈ Ordinary.basis (Fin k) i) :
    ∃ D : Machine, accepts k D = L := by
  rw [← trace_basis] at h
  obtain ⟨S,hS,rfl⟩ := h
  exact (machine_iff_clopen _).mpr ⟨S,((model _).basis_family i).clopen _ hS,rfl⟩

theorem machine_of_positive {i : ℕ} {L : Set (Word k)}
    (h : L ∈ Ordinary.positive (Fin k) i) : ∃ D : Machine, accepts k D = L := by
  rw [← trace_positive] at h
  obtain ⟨S,hS,rfl⟩ := h
  exact (machine_iff_clopen _).mpr ⟨S,((model _).positive_family i).clopen _ hS,rfl⟩

end LanguageBase.Generation.Effective

end DDUnit055

