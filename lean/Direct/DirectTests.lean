/- Adapted from the TCS178 Precision, DepthBound, Quotients, Derivatives and Insertion files.
Retains only positive tests, word quotients and their elementary laws. -/
import DirectLanguages
/-!
The finite positive tests of equation (2) in the manuscript.
The Lean index n denotes precision n+1. Grades start at zero.
-/
open Set LanguageBase.Generation LanguageBase.Generation.Ordinary
open scoped Pointwise
namespace DirectTests.Precision

variable {A : Type} {L R : Set (FreeMonoid A)} {F G : Languages A}

inductive Lat (F : Languages A) : Set (FreeMonoid A) → Prop
  | empty : Lat F ∅
  | full : Lat F univ
  | gen {X} : X ∈ F → Lat F X
  | join {X Y} : Lat F X → Lat F Y → Lat F (X ∪ Y)
  | meet {X Y} : Lat F X → Lat F Y → Lat F (X ∩ Y)

def stage (prev : ℕ → Languages A) : ℕ → Languages A
  | 0 => {L | Lat (prev 0 ∪ range (fun a : A => {FreeMonoid.of a})) L}
  | n+1 => {L | Lat (prev (n+1) ∪ (stage prev n * stage prev n)) L}

def B (A : Type) : ℕ → ℕ → Languages A
  | 0 => fun _ => initial (FreeMonoid A)
  | i+1 => fun n => boolean (stage (B A i) n)

abbrev H (A : Type) (i n : ℕ) := stage (B A i) n

theorem bool_mono (sub : F ⊆ G) : boolean F ⊆ boolean G := by
  intro L h
  change BoolExpr F L at h
  induction h with
  | none => exact BoolExpr.none
  | atom a => exact BoolExpr.atom (sub a)
  | neg _ ih => exact BoolExpr.neg ih
  | union _ _ ih jh => exact BoolExpr.union ih jh

theorem bool_fin (fin : F.Finite) : (boolean F).Finite := by
  let atoms := range (atom F)
  apply ((atom_finite fin).powerset.image (fun S => ⋃₀ S)).subset
  intro L h
  use {T ∈ atoms | T ⊆ L}
  refine ⟨fun _ ht => ht.1,Subset.antisymm (sUnion_subset (fun _ ht => ht.2)) ?_⟩
  intro w hw
  refine mem_sUnion.mpr ⟨atom F w,⟨⟨w,rfl⟩,?_⟩,fun _ _ => Iff.rfl⟩
  intro v hv
  have t : Theory (boolean F) w v := BoolExpr.theory.mpr
    ⟨fun T ht => (hv T ht).mpr,fun T ht => (hv T ht).mp⟩
  exact t _ h hw

theorem lat_fin (fin : F.Finite) : {L | Lat F L}.Finite := by
  apply (bool_fin fin).subset
  intro L h
  change Lat F L at h
  induction h with
  | empty => exact BoolExpr.none
  | full => change BoolExpr F univ; simpa using (BoolExpr.none (F := F)).neg
  | gen a => exact BoolExpr.atom a
  | join _ _ s t => exact BoolExpr.union s t
  | meet _ _ s t => exact BoolExpr.inter s t

theorem stage_fin [Finite A] {prev : ℕ → Languages A}
    (fin : ∀ n, (prev n).Finite) (n : ℕ) : (stage prev n).Finite := by
  induction n with
  | zero => exact lat_fin ((fin 0).union (finite_range _))
  | succ n ih => exact lat_fin ((fin _).union (ih.mul ih))

theorem finite [Finite A] (i n : ℕ) : (B A i n).Finite := by
  induction i generalizing n with
  | zero => exact bool_fin (finite_singleton _)
  | succ i ih => exact bool_fin (stage_fin ih n)

variable {i n m : ℕ}

theorem gap (h : L ∈ B A i n) : L ∈ H A i n := by
  cases n <;> exact Lat.gen (.inl h)

theorem eps (i n : ℕ) : ({1} : Set (FreeMonoid A)) ∈ B A i n := by
  induction i with
  | zero => exact BoolExpr.atom rfl
  | succ i ih => exact BoolExpr.atom (gap ih)

theorem cat (s : L ∈ H A i n) (t : R ∈ H A i n) :
    L * R ∈ H A i (n+1) := Lat.gen (.inr ⟨_,s,_,t,rfl⟩)

theorem increasing (i : ℕ) : Monotone (H A i) := by
  apply monotone_nat_of_le_succ
  intro n L h
  simpa using cat h (gap (eps i n))

theorem refining (i : ℕ) : Monotone (B A i) := by
  cases i with
  | zero => exact fun _ _ _ => Subset.rfl
  | succ i => exact fun _ _ le => bool_mono (increasing i le)

theorem marker (a : A) (i n : ℕ) : {FreeMonoid.of a} ∈ H A i n :=
  increasing i (Nat.zero_le n) (show {FreeMonoid.of a} ∈ H A i 0 from
    Lat.gen (.inr ⟨a,rfl⟩))

theorem mark (a : A) (s : L ∈ H A i n) (t : R ∈ H A i n) :
    L * {FreeMonoid.of a} * R ∈ H A i (n+2) :=
  cat (cat s (marker a _ _)) (increasing _ (Nat.le_succ _) t)

end DirectTests.Precision
namespace DirectTests.Precision
variable {A : Type} {i n : ℕ} {L R : Set (FreeMonoid A)}
theorem H_empty (i n : ℕ) : ∅ ∈ H A i n := by
  cases n <;> exact Lat.empty

theorem H_union (h : L ∈ H A i n) (g : R ∈ H A i n) : L ∪ R ∈ H A i n := by
  cases n <;> exact Lat.join h g

end DirectTests.Precision
open LanguageBase.Generation LanguageBase.Generation.Ordinary LanguageBase.Generation.Effective
open Set
open scoped Pointwise
namespace DirectTests.Precision
variable {A : Type} {F G : Languages A} {S T : Set (FreeMonoid A)}

def DL (a : A) (S : Set (FreeMonoid A)) := {v | FreeMonoid.of a * v ∈ S}
def DR (a : A) (S : Set (FreeMonoid A)) := {v | v * FreeMonoid.of a ∈ S}
def ClosedAt (F : Languages A) (a : A) (S : Set (FreeMonoid A)) :=
  DL a S ∈ F ∧ DR a S ∈ F
def ClosedTests (F : Languages A) := ∀ a, ∀ S ∈ F, ClosedAt F a S

theorem split_letter {a : A} {u v : FreeMonoid A} (e : u*v = FreeMonoid.of a) :
    u = 1 ∨ v = 1 := by
  have h := congrArg FreeMonoid.length e
  rw [FreeMonoid.length_mul,FreeMonoid.length_of] at h
  rw [← FreeMonoid.length_eq_zero,← FreeMonoid.length_eq_zero]
  omega

theorem letter_left (a : A) (S T : Set (FreeMonoid A)) [Decidable (1 ∈ S)] :
    DL a (S*T) = DL a S * T ∪ (if 1 ∈ S then DL a T else ∅) := by
  ext w
  constructor
  · rintro ⟨x,hx,y,hy,e⟩
    obtain ⟨t,⟨h,g⟩|⟨h,g⟩⟩ := ProWords.ordinary_cuts e.symm
    · rcases split_letter h.symm with rfl|rfl
      · right
        rw [if_pos hx]
        rw [one_mul] at h
        rw [← h] at g
        rw [g] at hy
        exact hy
      · left
        rw [mul_one] at h
        rw [one_mul] at g
        exact ⟨1,by simpa [DL,h] using hx,_,hy,by simp [g]⟩
    · exact Or.inl ⟨t,(by rw [h] at hx; exact hx),_,hy,g.symm⟩
  · rintro (⟨x,hx,y,hy,rfl⟩|hw)
    · exact ⟨_,hx,_,hy,mul_assoc _ _ _⟩
    · split at hw
      · exact ⟨1,by assumption,_,hw,one_mul _⟩
      · exact hw.elim

theorem letter_right (a : A) (S T : Set (FreeMonoid A)) [Decidable (1 ∈ T)] :
    DR a (S*T) = S * DR a T ∪ (if 1 ∈ T then DR a S else ∅) := by
  ext w
  constructor
  · rintro ⟨x,hx,y,hy,e⟩
    obtain ⟨t,⟨h,g⟩|⟨h,g⟩⟩ := ProWords.ordinary_cuts e.symm
    · exact Or.inl ⟨_,hx,t,(by rw [g] at hy; exact hy),h.symm⟩
    · rcases split_letter g.symm with rfl|rfl
      · left
        rw [mul_one] at h
        rw [one_mul] at g
        exact ⟨_,hx,1,by simpa [DR,g] using hy,by simp [h]⟩
      · right
        rw [if_pos hy]
        rw [mul_one] at g
        rw [← g] at h
        rw [h] at hx
        exact hx
  · rintro (⟨x,hx,y,hy,rfl⟩|hw)
    · exact ⟨_,hx,_,hy,(mul_assoc _ _ _).symm⟩
    · split at hw
      · exact ⟨_,hw,1,by assumption,mul_one _⟩
      · exact hw.elim

theorem bool_closed (h : ∀ a, ∀ S ∈ F, ClosedAt (boolean F) a S) :
    ClosedTests (boolean F) := by
  intro a S hS
  change BoolExpr F S at hS
  induction hS with
  | none => exact ⟨BoolExpr.none,BoolExpr.none⟩
  | atom hs => exact h a _ hs
  | neg _ ih => exact ⟨BoolExpr.neg ih.1,BoolExpr.neg ih.2⟩
  | union _ _ ih jh => exact ⟨BoolExpr.union ih.1 jh.1,BoolExpr.union ih.2 jh.2⟩

theorem lat_closed (h : ∀ a, ∀ S ∈ F, ClosedAt {T | Lat F T} a S) :
    ClosedTests {T | Lat F T} := by
  intro a S hS
  change Lat F S at hS
  induction hS with
  | empty => exact ⟨Lat.empty,Lat.empty⟩
  | full => exact ⟨Lat.full,Lat.full⟩
  | gen hs => exact h a _ hs
  | join _ _ ih jh => exact ⟨Lat.join ih.1 jh.1,Lat.join ih.2 jh.2⟩
  | meet _ _ ih jh => exact ⟨Lat.meet ih.1 jh.1,Lat.meet ih.2 jh.2⟩

theorem letter_ne_one (a : A) : FreeMonoid.of a ≠ 1 := by
  intro e
  have h := congrArg FreeMonoid.length e
  simp at h

theorem marker_deriv (a b : A) (emp : ∅ ∈ F) (unit : {1} ∈ F) :
    ClosedAt F a {FreeMonoid.of b} := by
  by_cases e : a = b
  · subst b
    have l : DL a {FreeMonoid.of a} = {1} := by
      ext v
      change FreeMonoid.of a * v = FreeMonoid.of a ↔ v = 1
      exact ⟨fun h => mul_left_cancel (h.trans (mul_one _).symm),by rintro rfl; simp⟩
    have r : DR a {FreeMonoid.of a} = {1} := by
      ext v
      change v * FreeMonoid.of a = FreeMonoid.of a ↔ v = 1
      exact ⟨fun h => mul_right_cancel (h.trans (one_mul _).symm),by rintro rfl; simp⟩
    exact ⟨l.symm ▸ unit,r.symm ▸ unit⟩
  · have l : DL a {FreeMonoid.of b} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro v hv
      change FreeMonoid.of a * v = FreeMonoid.of b at hv
      have u := (split_letter hv).resolve_left (letter_ne_one _)
      rw [u,mul_one] at hv
      exact e (FreeMonoid.of_injective hv)
    have r : DR a {FreeMonoid.of b} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro v hv
      change v * FreeMonoid.of a = FreeMonoid.of b at hv
      have u := (split_letter hv).resolve_right (letter_ne_one _)
      rw [u,one_mul] at hv
      exact e (FreeMonoid.of_injective hv)
    exact ⟨l.symm ▸ emp,r.symm ▸ emp⟩

theorem positive_closed {i : ℕ} (prev : ∀ n, ClosedTests (B A i n)) (n : ℕ) :
    ClosedTests (H A i n) := by
  classical
  induction n with
  | zero =>
    apply lat_closed (F := B A i 0 ∪ range (fun a : A => {FreeMonoid.of a}))
    rintro a _ (h | ⟨b,rfl⟩)
    · exact ⟨gap (prev _ a _ h).1,gap (prev _ a _ h).2⟩
    · exact marker_deriv a b (H_empty i 0) (gap (eps i 0))
  | succ n ih =>
    apply lat_closed (F := B A i (n+1) ∪ H A i n * H A i n)
    rintro a _ (h | ⟨S,hS,T,hT,rfl⟩)
    · exact ⟨gap (prev _ a _ h).1,gap (prev _ a _ h).2⟩
    have s := ih a S hS
    have t := ih a T hT
    change ClosedAt (H A i (n+1)) a (S*T)
    unfold ClosedAt
    rw [letter_left,letter_right]
    constructor
    · apply H_union (cat s.1 hT)
      split
      · exact increasing i (Nat.le_succ _) t.1
      · exact H_empty _ _
    · apply H_union (cat hS t.2)
      split
      · exact increasing i (Nat.le_succ _) s.2
      · exact H_empty _ _

theorem closed_B (i n : ℕ) : ClosedTests (B A i n) := by
  induction i generalizing n with
  | zero =>
    apply bool_closed (F := {{1}})
    rintro a _ rfl
    have l : DL a {1} = ∅ := eq_empty_iff_forall_notMem.mpr
      (fun _ h => letter_ne_one a (ProWords.ordinary_unit h).1)
    have r : DR a {1} = ∅ := eq_empty_iff_forall_notMem.mpr
      (fun _ h => letter_ne_one a (ProWords.ordinary_unit h).2)
    rw [ClosedAt,l,r]
    exact ⟨BoolExpr.none,BoolExpr.none⟩
  | succ i ih =>
    apply bool_closed (F := H A i n)
    intro a S h
    have s := positive_closed ih n a S h
    exact ⟨BoolExpr.atom s.1,BoolExpr.atom s.2⟩

theorem context (cl : ClosedTests F) {u v : FreeMonoid A} (h : Theory F u v)
    (l r : FreeMonoid A) : Theory F (l*u*r) (l*v*r) := by
  have left : Theory F (l*u) (l*v) := by
    induction l using word_induction generalizing u v with
    | nil => simpa using h
    | snoc w a ih =>
      have c : Theory F (FreeMonoid.of a*u) (FreeMonoid.of a*v) :=
        fun _ ht => h _ (cl a _ ht).1
      rw [mul_assoc,mul_assoc]
      exact ih c
  induction r using word_induction with
  | nil => simpa using left
  | snoc w a ih =>
    rw [← mul_assoc,← mul_assoc]
    exact fun _ ht => ih _ (cl a _ ht).2

end DirectTests.Precision
open Set LanguageBase.Generation LanguageBase.Generation.Ordinary
open LanguageBase.Generation.Effective
open scoped Pointwise
namespace DirectTests
open Precision
set_option autoImplicit false
variable {A : Type} {i n : ℕ} {u v : FreeMonoid A}

theorem reaches {L : Set (FreeMonoid A)} (p : L ∈ basis A i) :
    ∃ n, L ∈ B A i n := by
  induction i generalizing L with
  | zero => exact ⟨0,p⟩
  | succ i ih =>
    have poly {L} (g : Polynomial (basis A i) L) : ∃ n, L ∈ H A i n := by
      apply Polynomial.induct (P := fun U => ∃ n, U ∈ H A i n) _ _ _ _ g
      · exact ⟨0,H_empty _ _⟩
      · intro U q
        obtain ⟨n,f⟩ := ih q
        exact ⟨n,gap f⟩
      · rintro U V ⟨m,f⟩ ⟨n,e⟩
        exact ⟨max m n,H_union (increasing i (le_max_left _ _) f) (increasing i (le_max_right _ _) e)⟩
      · rintro a U V ⟨m,f⟩ ⟨n,e⟩
        exact ⟨max m n+2,mark a (increasing i (le_max_left _ _) f) (increasing i (le_max_right _ _) e)⟩
    change BoolExpr (pol (basis A i)) L at p
    induction p with
    | none => exact ⟨0,BoolExpr.none⟩
    | atom q =>
      obtain ⟨n,f⟩ := poly q
      exact ⟨n,BoolExpr.atom f⟩
    | neg _ r =>
      obtain ⟨n,f⟩ := r
      exact ⟨n,BoolExpr.neg f⟩
    | union _ _ r s =>
      obtain ⟨m,f⟩ := r
      obtain ⟨n,e⟩ := s
      exact ⟨max m n,BoolExpr.union (refining (i+1) (le_max_left _ _) f)
        (refining (i+1) (le_max_right _ _) e)⟩

namespace Precision
open ProWords
variable {S T : Set (FreeMonoid A)} {F : Languages A}

/-- Splitting at a marked position. Each of the two original lists of
markers determines which gaps are crossed and which marker, if any, coincides. -/
def Rect (F : Languages A) (L : Set (FreeMonoid A)) (a : A) :=
  ∃ D : Set (Set (FreeMonoid A) × Set (FreeMonoid A)), D.Finite ∧
    (∀ d ∈ D, d.1 ∈ F ∧ d.2 ∈ F) ∧ ∀ u v, u * FreeMonoid.of a * v ∈ L ↔
      ∃ d ∈ D, u ∈ d.1 ∧ v ∈ d.2

theorem mark_mem {a : A} {w : FreeMonoid A} :
    w ∈ S * {FreeMonoid.of a} * T ↔
    ∃ s ∈ S, ∃ t ∈ T, s * FreeMonoid.of a * t = w := by
  constructor
  · rintro ⟨_,⟨s,hs,_,rfl,rfl⟩,t,ht,rfl⟩
    exact ⟨s,hs,t,ht,rfl⟩
  · rintro ⟨s,hs,t,ht,rfl⟩
    exact ⟨_,⟨s,hs,_,rfl,rfl⟩,t,ht,rfl⟩

private theorem splitHead (w : FreeMonoid A) :
    w = 1 ∨ ∃ a v, w = FreeMonoid.of a * v := by
  change FreeMonoid.ofList w.toList = 1 ∨ ∃ a v, FreeMonoid.ofList w.toList = FreeMonoid.of a * v
  cases w.toList with
  | nil => exact .inl rfl
  | cons a l => exact .inr ⟨a,FreeMonoid.ofList l,rfl⟩

theorem interleave {a b : A} {u v s t : FreeMonoid A}
    (e : s * FreeMonoid.of b * t = u * FreeMonoid.of a * v) :
    (a = b ∧ u = s ∧ v = t) ∨
    (∃ w, s = u * FreeMonoid.of a * w ∧ v = w * FreeMonoid.of b * t) ∨
    ∃ w, u = s * FreeMonoid.of b * w ∧ t = w * FreeMonoid.of a * v := by
  rw [mul_assoc,mul_assoc] at e
  obtain ⟨w,⟨p,q⟩|⟨p,q⟩⟩ := ordinary_cuts e
  · rcases splitHead w with rfl|⟨c,w,rfl⟩
    · rw [mul_one] at p
      rw [one_mul] at q
      obtain ⟨h,g⟩ := List.cons.inj (show a :: v.toList = b :: t.toList from congrArg FreeMonoid.toList q)
      exact .inl ⟨h,p.symm,FreeMonoid.toList.injective g⟩
    · obtain ⟨h,g⟩ := List.cons.inj (show a :: v.toList = c :: (w * (FreeMonoid.of b * t)).toList from
        congrArg FreeMonoid.toList q)
      subst c
      exact .inr (.inl ⟨w,p.trans (mul_assoc _ _ _).symm,
        (FreeMonoid.toList.injective g).trans (mul_assoc _ _ _).symm⟩)
  · rcases splitHead w with rfl|⟨c,w,rfl⟩
    · rw [mul_one] at p
      rw [one_mul] at q
      obtain ⟨h,g⟩ := List.cons.inj (show b :: t.toList = a :: v.toList from congrArg FreeMonoid.toList q)
      exact .inl ⟨h.symm,p,(FreeMonoid.toList.injective g).symm⟩
    · obtain ⟨h,g⟩ := List.cons.inj (show b :: t.toList = c :: (w * (FreeMonoid.of a * v)).toList from
        congrArg FreeMonoid.toList q)
      subst c
      exact .inr (.inr ⟨w,p.trans (mul_assoc _ _ _).symm,
        (FreeMonoid.toList.injective g).trans (mul_assoc _ _ _).symm⟩)

variable [Finite A]

theorem gapRect (prev : ∀ n, B A i n ⊆ basis A i) (h : S ∈ basis A i) (a : A) :
    Rect (basis A i) S a := by
  obtain ⟨n,m⟩ := reaches h
  let F := B A i n
  let U := range (atom F)
  have fin : U.Finite := atom_finite (finite i n)
  let D := {p : Set (FreeMonoid A) × Set (FreeMonoid A) |
    p ∈ U ×ˢ U ∧ ∃ u ∈ p.1, ∃ v ∈ p.2, u * FreeMonoid.of a * v ∈ S}
  have good : U ⊆ basis A i := by
    rintro _ ⟨x,rfl⟩
    exact atom_basis (finite _ _) (prev n) x
  refine ⟨D,(fin.prod fin).subset (fun _ h => h.1),fun d e => ⟨good e.1.1,good e.1.2⟩,?_⟩
  intro u v
  constructor
  · intro h
    exact ⟨(atom F u,atom F v),⟨⟨⟨u,rfl⟩,⟨v,rfl⟩⟩,u,fun _ _ => Iff.rfl,v,fun _ _ => Iff.rfl,h⟩,
      fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩
  · rintro ⟨⟨_,_⟩,⟨⟨⟨x,rfl⟩,⟨y,rfl⟩⟩,s,hs,t,ht,g⟩,hu,hv⟩
    have l : Theory F s u := fun V e => ((hs V e).trans (hu V e).symm).mp
    have r : Theory F t v := fun V e => ((ht V e).trans (hv V e).symm).mp
    have k := context (closed_B i n) l 1 (FreeMonoid.of a * t)
    have j := context (closed_B i n) r (u * FreeMonoid.of a) 1
    rw [one_mul,one_mul,← mul_assoc,← mul_assoc] at k
    rw [mul_one,mul_one] at j
    exact j _ m (k _ m g)

theorem polyRect (prev : ∀ n, B A i n ⊆ basis A i) (h : Polynomial (basis A i) S)
    (a : A) : Rect (pol (basis A i)) S a := by
  classical
  have aux (L) (m : Polynomial (basis A i) L) :
      Polynomial (basis A i) L ∧ Rect (pol (basis A i)) L a := by
    apply Polynomial.induct (P := fun R =>
      Polynomial (basis A i) R ∧ Rect (pol (basis A i)) R a) _ _ _ _ m
    · exact ⟨.none,∅,by simp⟩
    · intro L hL
      obtain ⟨d,f,g,z⟩ := gapRect prev hL a
      exact ⟨.single (.gap hL),d,f,fun e p => ⟨Polynomial.single (.gap (g e p).1),
        Polynomial.single (.gap (g e p).2)⟩,z⟩
    · rintro L R ⟨l,d,f,g,z⟩ ⟨r,e,f',g',z'⟩
      refine ⟨l.union r,d ∪ e,f.union f',fun w m => m.elim (g w) (g' w),?_⟩
      intro u v
      simp only [mem_union,z,z',or_and_right,exists_or]
    · rintro b L R ⟨l,d,f,g,z⟩ ⟨r,e,f',g',z'⟩
      let left := fun p : Set (FreeMonoid A) × Set (FreeMonoid A) =>
        (p.1,p.2 * {FreeMonoid.of b} * R)
      let right := fun p : Set (FreeMonoid A) × Set (FreeMonoid A) =>
        (L * {FreeMonoid.of b} * p.1,p.2)
      let eq := {p : Set (FreeMonoid A) × Set (FreeMonoid A) | p = (L,R) ∧ a = b}
      have fin : eq.Finite := (finite_singleton (L,R)).subset (fun _ m => m.1)
      refine ⟨Polynomial.mark b l r,eq ∪ left '' d ∪ right '' e,
        (fin.union (f.image _)).union (f'.image _),?_,?_⟩
      · rintro _ ((⟨rfl,_⟩|⟨p,hp,rfl⟩)|⟨p,hp,rfl⟩)
        · exact ⟨l,r⟩
        · exact ⟨(g p hp).1,Polynomial.mark b (g p hp).2 r⟩
        · exact ⟨Polynomial.mark b l (g' p hp).1,(g' p hp).2⟩
      intro u v
      rw [mark_mem]
      constructor
      · rintro ⟨s,hs,t,ht,both⟩
        rcases interleave both with ⟨rfl,rfl,rfl⟩|⟨w,rfl,rfl⟩|⟨w,rfl,rfl⟩
        · exact ⟨(L,R),.inl (.inl ⟨rfl,rfl⟩),hs,ht⟩
        · obtain ⟨p,hp,q,k⟩ := (z _ _).mp hs
          exact ⟨left p,.inl (.inr ⟨_,hp,rfl⟩),q,mark_mem.mpr ⟨_,k,_,ht,rfl⟩⟩
        · obtain ⟨p,hp,q,k⟩ := (z' _ _).mp ht
          exact ⟨right p,.inr ⟨_,hp,rfl⟩,mark_mem.mpr ⟨_,hs,_,q,rfl⟩,k⟩
      · rintro ⟨_,((⟨rfl,rfl⟩|⟨p,hp,rfl⟩)|⟨p,hp,rfl⟩),hu,hv⟩
        · exact ⟨_,hu,_,hv,rfl⟩
        · obtain ⟨w,hw,t,ht,rfl⟩ := mark_mem.mp hv
          exact ⟨_,(z u w).mpr ⟨p,hp,hu,hw⟩,t,ht,by simp only [mul_assoc]⟩
        · obtain ⟨s,hs,w,hw,rfl⟩ := mark_mem.mp hu
          exact ⟨s,hs,_,(z' w v).mpr ⟨p,hp,hw,hv⟩,by simp only [mul_assoc]⟩
  exact (aux S h).2

omit [Finite A] in
theorem polyUnion {Y : Type} {D : Set Y} (fin : D.Finite)
    (f : Y → Set (FreeMonoid A)) (p : ∀ y ∈ D, Polynomial F (f y)) :
    Polynomial F (⋃ y ∈ D, f y) := by
  induction D,fin using Set.Finite.induction_on with
  | empty => simp; exact .none
  | @insert y d _ _ ih =>
    rw [biUnion_insert]
    exact .union (p y (mem_insert _ _)) (ih (fun z m => p _ (mem_insert_of_mem _ m)))

omit [Finite A] in
theorem shuffle {G : Languages A} (spl : ∀ T ∈ G, ∀ a, Rect G T a)
    (base : ∀ S ∈ F, ∀ T ∈ G, Polynomial F (S ∩ T)) (h : Polynomial F S) :
    ∀ T ∈ G, Polynomial F (S ∩ T) := by
  apply Polynomial.induct (P := fun L => ∀ T ∈ G, Polynomial F (L ∩ T)) _ base _ _ h
  · intro T _
    rw [empty_inter]
    exact .none
  · intro L R l r T m
    rw [union_inter_distrib_right]
    exact .union (l T m) (r T m)
  · intro a L R l r T m
    obtain ⟨d,fin,ok,cut⟩ := spl T m a
    let f := fun p : Set (FreeMonoid A) × Set (FreeMonoid A) =>
      (L ∩ p.1) * {FreeMonoid.of a} * (R ∩ p.2)
    have eq : L * {FreeMonoid.of a} * R ∩ T = ⋃ p ∈ d, f p := by
      ext w
      constructor
      · rintro ⟨e,t⟩
        obtain ⟨u,hu,v,hv,rfl⟩ := mark_mem.mp e
        obtain ⟨p,hp,g,j⟩ := (cut _ _).mp t
        exact mem_iUnion₂.mpr ⟨p,hp,mark_mem.mpr ⟨u,⟨hu,g⟩,v,⟨hv,j⟩,rfl⟩⟩
      · intro g
        obtain ⟨p,hp,b⟩ := mem_iUnion₂.mp g
        obtain ⟨u,⟨hu,q⟩,v,⟨hv,z⟩,rfl⟩ := mark_mem.mp b
        exact ⟨mark_mem.mpr ⟨_,hu,_,hv,rfl⟩,(cut _ _).mpr ⟨p,hp,q,z⟩⟩
    rw [eq]
    exact polyUnion fin f (fun _ p => Polynomial.mark a (l _ (ok _ p).1) (r _ (ok _ p).2))

theorem polyClosed (prev : ∀ n, B A i n ⊆ basis A i) :
    ClosedTests (pol (basis A i)) := by
  intro a S h
  obtain ⟨D,fin,ok,s⟩ := polyRect prev h a
  constructor
  · have e : DL a S = ⋃ p ∈ {p ∈ D | 1 ∈ p.1}, p.2 := by
      ext w
      simpa only [DL,mem_ofPred_eq,mem_iUnion,exists_prop,and_assoc,one_mul] using s 1 w
    rw [e]
    exact polyUnion (fin.subset (fun _ t => t.1)) Prod.snd (fun p m => (ok p m.1).2)
  · have e : DR a S = ⋃ p ∈ {p ∈ D | 1 ∈ p.2}, p.1 := by
      ext w
      simpa only [DR,mem_ofPred_eq,mem_iUnion,exists_prop,and_assoc,mul_one,and_comm,and_left_comm]
        using s w 1
    rw [e]
    exact polyUnion (fin.subset (fun _ t => t.1)) Prod.fst (fun p m => (ok p m.1).1)

variable {L R : Set (FreeMonoid A)}
theorem poly_ops (prev : ∀ n, B A i n ⊆ basis A i)
    (s : L ∈ positive A (i+1)) (t : R ∈ positive A (i+1)) :
    L ∩ R ∈ positive A (i+1) ∧ L * R ∈ positive A (i+1) := by
  classical
  change Polynomial (basis A i) L at s
  change Polynomial (basis A i) R at t
  constructor
  · apply shuffle (G := pol (basis A i)) (fun _ h => polyRect prev h) _ s R t
    intro S hs T ht
    rw [inter_comm]
    exact shuffle (G := basis A i) (fun _ h => gapRect prev h)
      (fun _ a _ b => .single (.gap (basis_inter a b))) ht _ hs
  · let f := fun a => L * {FreeMonoid.of a} * DL a R
    have q := polyUnion (F := basis A i) (Set.finite_univ (α := A)) f
      (fun a _ => Polynomial.mark a s ((polyClosed prev) a R t).1)
    have eq : L * R = (⋃ a ∈ (univ : Set A), f a) ∪ (if 1 ∈ R then L else ∅) := by
      ext w
      constructor
      · rintro ⟨u,g,v,h,rfl⟩
        rcases splitHead v with rfl|⟨a,w,rfl⟩
        · exact .inr (by simpa only [mul_one,if_pos h] using g)
        · exact .inl (mem_iUnion₂.mpr ⟨a,mem_univ _,mark_mem.mpr ⟨_,g,w,h,mul_assoc _ _ _⟩⟩)
      · rintro (e|e)
        · obtain ⟨a,_,m⟩ := mem_iUnion₂.mp e
          obtain ⟨u,hu,v,hv,rfl⟩ := mark_mem.mp m
          exact ⟨_,hu,_,hv,(mul_assoc _ _ _).symm⟩
        · split at e
          · exact ⟨_,e,1,by assumption,mul_one _⟩
          · exact e.elim
    rw [eq]
    refine Polynomial.union q ?_
    split
    · exact s
    · exact Polynomial.none

theorem lat_sound (prev : ∀ n, B A i n ⊆ basis A i) (sub : F ⊆ positive A (i+1)) (h : Lat F L) :
    L ∈ positive A (i+1) := by
  induction h with
  | empty => exact Polynomial.none
  | full => exact Polynomial.single (.gap (basis_univ _ _))
  | gen a => exact sub a
  | join _ _ s t => exact Polynomial.union s t
  | meet _ _ s t => exact (poly_ops prev s t).1

theorem positive_sound (prev : ∀ n, B A i n ⊆ basis A i) (n : ℕ) :
    H A i n ⊆ positive A (i+1) := by
  induction n with
  | zero =>
    intro L h
    apply lat_sound prev _ (show Lat (B A i 0 ∪ range (fun a : A => {FreeMonoid.of a})) L from h)
    rintro _ (hl|⟨a,rfl⟩)
    · exact Polynomial.single (.gap (prev 0 hl))
    have e : Polynomial (basis A i) {1} := .single (.gap (prev 0 (eps i 0)))
    change Polynomial (basis A i) _
    simpa using Polynomial.mark a e e
  | succ n ih =>
    intro L h
    apply lat_sound prev _ (show Lat (B A i (n+1) ∪ H A i n * H A i n) L from h)
    rintro _ (hl|⟨_,s,_,t,rfl⟩)
    · exact Polynomial.single (.gap (prev _ hl))
    · exact (poly_ops prev (ih s) (ih t)).2

theorem sound (i n : ℕ) : B A i n ⊆ basis A i := by
  induction i generalizing n with
  | zero => exact Subset.rfl
  | succ i ih => exact bool_mono (positive_sound ih n)

end Precision
end DirectTests

/-!
A simultaneous finite monoid quotient for every grade. At the next stage
the production of every product of two old fibres is also observed.
All monoids here are restricted to the actual images of words.
-/
open LanguageBase.Generation LanguageBase.Generation.Ordinary
open LanguageBase.Generation.Effective Set
open scoped Pointwise
namespace DirectTests
abbrev Input := ℕ × ℕ × Program
namespace Quotients

def testsAt (x : Input) (k : ℕ) : Languages (Fin x.1) :=
  ⋃ i ∈ Set.Iic x.2.1, Precision.B (Fin x.1) i (k-1)

theorem testsAt_finite (x : Input) (k : ℕ) : (testsAt x k).Finite :=
  (Set.finite_Iic _).biUnion (fun _ _ => Precision.finite _ _)

theorem testsAt_level {x : Input} {k : ℕ} {L : Set (Word x.1)}
    (h : L ∈ testsAt x k) : ∃ D, accepts x.1 D = L := by
  obtain ⟨i,_,hi⟩ := mem_iUnion₂.mp h
  exact machine_of_basis (Precision.sound i _ hi)

structure Q (x : Input) (k : ℕ) where
  M : Type
  [mon : Monoid M]
  [fin : Finite M]
  β : Word x.1 →* M
  onto : Function.Surjective β
  states : ∀ u v, β u = β v → x.2.2.eval u = x.2.2.eval v
  reads : ∀ u v, β u = β v → ∀ L ∈ testsAt x k, u ∈ L ↔ v ∈ L

attribute [instance] Q.mon Q.fin
variable {x : Input} {k l : ℕ}

def Reads (q : Q x k) (F : Languages (Fin x.1)) :=
  ∀ u v, q.β u = q.β v → ∀ L ∈ F, u ∈ L ↔ v ∈ L

theorem construct (x : Input) (k : ℕ) (F : Languages (Fin x.1))
    (fin : F.Finite) (reg : ∀ L ∈ F, ∃ D, accepts x.1 D = L) :
    ∃ q : Q x k, Reads q F := by
  classical
  let G := testsAt x k ∪ F
  have gfin : G.Finite := (testsAt_finite _ _).union fin
  let := gfin.to_subtype
  have mach : ∀ L : G, ∃ D, accepts x.1 D = L.val := by
    intro L
    rcases L.prop with h|h
    · exact testsAt_level h
    · exact reg _ h
  choose d hd using mach
  let f := (x.2.2.trans x.1).prod (MonoidHom.pi (fun L : G => (d L).1.trans x.1))
  let b := f.mrangeRestrict
  have state : ∀ u v, b u = b v → x.2.2.eval u = x.2.2.eval v := by
    intro u v e
    have ef : f u = f v := congrArg Subtype.val e
    rw [Program.recognized,Program.recognized (w := v)]
    exact congrArg x.2.2.output (congrArg Prod.fst ef)
  have read : ∀ u v, b u = b v → ∀ L ∈ G, u ∈ L ↔ v ∈ L := by
    intro u v e L hL
    have ef : f u = f v := congrArg Subtype.val e
    let j : G := ⟨L,hL⟩
    have eq : (d j).1.trans x.1 u = (d j).1.trans x.1 v := congrFun (congrArg Prod.snd ef) j
    have em : accepts x.1 (d j) = L := hd j
    rw [← em]
    change (d j).1.eval u ∈ (d j).2 ↔ (d j).1.eval v ∈ (d j).2
    rw [Program.recognized,Program.recognized (w := v),eq]
  refine ⟨⟨_,b,?_,state,fun u v e L hL => read u v e L (.inl hL)⟩,
    fun u v e L hL => read u v e L (.inr hL)⟩
  rintro ⟨y,w,hw⟩
  exact ⟨w,Subtype.ext hw⟩

def fibre (q : Q x k) (a : q.M) : Set (Word x.1) := {w | q.β w = a}

def extras (q : Q x k) : Languages (Fin x.1) :=
  range (fibre q) ∪ (range (fibre q) * range (fibre q))

theorem extras_fin (q : Q x k) : (extras q).Finite :=
  (finite_range _).union ((finite_range _).mul (finite_range _))

theorem regular_fibre (q : Q x k) (a : q.M) : ∃ D, accepts x.1 D = fibre q a :=
  machine_of_morphism q.β {a}

theorem extras_reg (q : Q x k) : ∀ L ∈ extras q, ∃ D, accepts x.1 D = L := by
  rintro _ (⟨a,rfl⟩|⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,rfl⟩)
  · exact regular_fibre q a
  obtain ⟨S,s,hs⟩ := (machine_iff_clopen _).mp (regular_fibre q a)
  obtain ⟨T,t,ht⟩ := (machine_iff_clopen _).mp (regular_fibre q b)
  exact (machine_iff_clopen _).mpr
    ⟨S*T,(ProWords.product s t).1,by rw [ProWords.trace_product s t,hs,ht]⟩

theorem successor (q : Q x k) : ∃ z : Q x (k+1), Reads z (extras q) :=
  construct x (k+1) _ (extras_fin q) (extras_reg q)

noncomputable def tower (x : Input) : ∀ k, Q x k
  | 0 => (construct x 0 ∅ finite_empty (by simp)).choose
  | n+1 => (successor (tower x n)).choose

theorem next_reads (x : Input) (k : ℕ) :
    Reads (tower x (k+1)) (extras (tower x k)) :=
  (successor (tower x k)).choose_spec

def Refines (z : Q x l) (q : Q x k) : Prop :=
  ∀ u v, z.β u = z.β v → q.β u = q.β v

theorem refines (x : Input) {k l : ℕ} (le : k ≤ l) :
    Refines (tower x l) (tower x k) := by
  induction le with
  | refl => exact fun _ _ h => h
  | @step n _ ih =>
    intro u v e
    apply ih
    exact (next_reads x n u v e _ (.inl (mem_range_self ((tower x n).β v)))).mpr rfl

noncomputable def reprWord (q : Q x k) (a : q.M) : Word x.1 := (q.onto a).choose

theorem repr_eq (q : Q x k) (a : q.M) : q.β (reprWord q a) = a := (q.onto a).choose_spec

noncomputable def project (z : Q x l) (q : Q x k) (h : Refines z q) : z.M →* q.M where
  toFun a := q.β (reprWord z a)
  map_one' := by
    have e := h _ 1 ((repr_eq z 1).trans (map_one z.β).symm)
    exact e.trans (map_one _)
  map_mul' a b := by
    have e := h (reprWord z (a*b)) (reprWord z a * reprWord z b)
      (by rw [repr_eq,map_mul,repr_eq,repr_eq])
    exact e.trans (map_mul _ _ _)

theorem project_beta (z : Q x l) (q : Q x k) (h : Refines z q) (w : Word x.1) :
    project z q h (z.β w) = q.β w := h _ _ (repr_eq _ _)

theorem recover_cut (z : Q x l) (q : Q x k) (read : Reads z (extras q))
    (u v : z.M) (w : Word x.1) (h : z.β w = u*v) :
    ∃ a b, w = a*b ∧ q.β a = q.β (reprWord z u) ∧ q.β b = q.β (reprWord z v) := by
  let a := reprWord z u
  let b := reprWord z v
  have e : z.β w = z.β (a*b) := by rw [h,map_mul,repr_eq,repr_eq]
  have eq := read w _ e _ (Or.inr ⟨_,mem_range_self (q.β a),_,mem_range_self (q.β b),rfl⟩)
  obtain ⟨s,hs,t,ht,st⟩ := eq.mpr ⟨a,rfl,b,rfl,rfl⟩
  exact ⟨s,t,st.symm,hs,ht⟩

theorem project_comp {m : ℕ} (z : Q x m) (q : Q x l) (p : Q x k)
    (a : Refines z q) (b : Refines q p) (c : Refines z p) (u : z.M) :
    project q p b (project z q a u) = project z p c u := by
  obtain ⟨w,rfl⟩ := z.onto u
  rw [project_beta,project_beta,project_beta]

theorem projection_onto (z : Q x l) (q : Q x k) (h : Refines z q) :
    Function.Surjective (project z q h) := by
  intro u
  obtain ⟨w,rfl⟩ := q.onto u
  exact ⟨z.β w,project_beta _ _ _ _⟩

end Quotients
end DirectTests
open LanguageBase.Generation LanguageBase.Generation.Ordinary LanguageBase.Generation.Effective
open Set
open scoped Pointwise
namespace DirectTests.Precision
open Quotients
variable {A : Type} {F G : Languages A} {x : Input} {k n i : ℕ}

theorem lat_theory {u v : FreeMonoid A} (h : Theory F u v) :
    Theory {S | Lat F S} u v := by
  intro S hs
  change Lat F S at hs
  induction hs with
  | empty => exact id
  | full => exact id
  | gen s => exact h _ s
  | join _ _ s t => exact fun hw => hw.imp s t
  | meet _ _ s t => exact fun hw => ⟨s hw.1,t hw.2⟩

variable (q : Q x k) {u v : Word x.1}

theorem sameH (idx : i+1 ≤ x.2.1) (size : n ≤ k-1) (e : q.β u = q.β v) :
    Theory (H (Fin x.1) i n) u v := by
  intro S hs
  exact (q.reads u v e S (mem_iUnion₂.mpr ⟨i+1,mem_Iic.mpr idx,
    BoolExpr.atom (increasing i size hs)⟩)).mp

theorem insert_step {E Y : Word x.1} (idx : i+1 ≤ x.2.1)
    (ee : q.β E * q.β E = q.β E) (size : n ≤ k-1)
    (agree : Theory (B (Fin x.1) i n) E (E*Y*E)) :
    Theory (H (Fin x.1) i n) E (E*Y*E) := by
  induction n with
  | zero =>
    rw [H,stage]
    apply lat_theory
    rintro L (hl|⟨a,rfl⟩) h
    · exact agree _ hl h
    · have hit := sameH q idx size (show q.β E = q.β (E*E) by rw [map_mul,ee])
        _ (marker a i 0) h
      change E = FreeMonoid.of a at h
      change E*E = FreeMonoid.of a at hit
      have bad := split_letter hit
      exact (letter_ne_one a (h ▸ bad.elim id id)).elim
  | succ n ih =>
    have useE := ih (by omega) (fun L hL => agree L (refining i (Nat.le_succ n) hL))
    have cl : ClosedTests (H (Fin x.1) i n) := positive_closed (closed_B i) n
    rw [H,stage]
    apply lat_theory
    rintro L (hl|⟨P,hP,R,hR,rfl⟩) h
    · exact agree _ hl h
    have ht : P*R ∈ H (Fin x.1) i (n+1) := cat hP hR
    have hit := sameH q idx size (show q.β E = q.β (E*E) by rw [map_mul,ee]) _ ht h
    obtain ⟨a,ha,b,hb,e⟩ := hit
    obtain ⟨t,⟨hae,hbe⟩|⟨hae,hbe⟩⟩ := ProWords.ordinary_cuts e.symm
    · have hc : t*(E*Y*E) ∈ R := by
        rw [hbe] at hb
        simpa using context cl useE t 1 R hR (by simpa using hb)
      have eq : q.β (a*(t*(E*Y*E))) = q.β (E*Y*E) := by
        rw [← mul_assoc,← hae,← mul_assoc,← mul_assoc]
        simp only [map_mul,ee]
      exact sameH q idx size eq _ ht ⟨_,ha,_,hc,rfl⟩
    · have hc : E*Y*E*t ∈ P := by
        rw [hae] at ha
        simpa using context cl useE 1 t P hP (by simpa using ha)
      have eq : q.β (E*Y*E*t*b) = q.β (E*Y*E) := by
        rw [mul_assoc,← hbe,mul_assoc]
        simp only [map_mul,ee]
      exact sameH q idx size eq _ ht ⟨_,hc,_,hb,rfl⟩

def pos (A : Type) : ℕ → ℕ → Languages A
  | 0,n => B A 0 n
  | j+1,n => H A j n

theorem closed_pos (i n : ℕ) : ClosedTests (pos A i n) := by
  cases i with
  | zero => exact closed_B _ _
  | succ j => exact positive_closed (closed_B j) n

theorem same_pos (idx : i ≤ x.2.1) (size : n ≤ k-1) (e : q.β u = q.β v) :
    Theory (pos (Fin x.1) i n) u v := by
  cases i with
  | zero =>
    intro L hl
    exact (q.reads _ _ e L (mem_iUnion₂.mpr ⟨0,mem_Iic.mpr idx,hl⟩)).mp
  | succ j => exact sameH q idx size e

theorem descend {a b : FreeMonoid A} (h : Theory (pos A (i+1) n) a b) :
    Theory (pos A i n) a b := by
  have lo : Theory (B A i n) a b := fun _ ht => h _ (gap ht)
  cases i with
  | zero => exact lo
  | succ j => exact fun _ ht => lo _ (BoolExpr.atom ht)

theorem cycle {X : Word x.1} {m : ℕ} (hm : 0 < m)
    (idx : i ≤ x.2.1) (size : n ≤ k-1)
    (ee : q.β (X^m) * q.β (X^m) = q.β (X^m))
    (h : Theory (pos (Fin x.1) i n) (X^m) (X^m*X*X^m)) :
    Theory (pos (Fin x.1) i n) (X^m*X*X^m) (X^m) := by
  let E := X^m
  let F := pos (Fin x.1) i n
  have eq : q.β (E*X*E) = q.β (E*X) := by
    have comm : X*E = E*X := by simp only [E,← pow_succ,← pow_succ']
    rw [mul_assoc,comm,← mul_assoc,map_mul,map_mul q.β E E,ee,map_mul]
  have start : Theory F E (E*X) := h.trans (same_pos q idx size eq)
  have go : ∀ d : ℕ, Theory F (E*X) (E*X^(d+1)) := by
    intro d
    induction d with
    | zero => simpa using Theory.refl F (E*X)
    | succ d ih =>
      apply ih.trans
      have a := context (closed_pos i n) start 1 (X^(d+1))
      simpa only [one_mul,mul_assoc,← pow_succ'] using a
  obtain ⟨d,hd⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have g := go d
  change m = d+1 at hd
  rw [← hd] at g
  exact (same_pos q idx size eq).trans (g.trans (same_pos q idx size
    (show q.β (E*E) = q.β E by rw [map_mul]; exact ee)))

theorem insertion {X Y : Word x.1} {m : ℕ} (hm : 0 < m)
    (size : n ≤ k-1) (ee : q.β (X^m) * q.β (X^m) = q.β (X^m))
    (idx : i+1 ≤ x.2.1) (h : Theory (pos (Fin x.1) i n) Y X) :
    Theory (H (Fin x.1) i n) (X^m) (X^m*Y*X^m) := by
  induction i with
  | zero =>
    apply insert_step q idx ee size
    have unit : X^m = 1 ↔ X^m*Y*X^m = 1 := by
      constructor
      · intro e
        have ux : X = 1 := by
          obtain ⟨d,hd⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
          rw [hd,pow_succ] at e
          exact (ProWords.ordinary_unit e).2
        have uy : Y = 1 := by
          by_contra ne
          exact (h _ (BoolExpr.neg (BoolExpr.atom (show ({1} : Set (Word x.1)) ∈ {{1}} from rfl)))
            ne) ux
        rw [e,uy,one_mul,one_mul]
      · intro e
        exact (ProWords.ordinary_unit e).2
    apply BoolExpr.theory.mpr
    constructor
    · rintro _ rfl
      exact unit.mp
    · rintro _ rfl
      exact unit.mpr
  | succ i ih =>
    have first := ih (by omega) (descend h)
    have last := context (closed_pos (i+1) n) h (X^m) (X^m)
    have back := cycle q hm (show i+1 ≤ x.2.1 by omega) size ee (first.trans last)
    exact insert_step q idx ee size (BoolExpr.theory.mpr ⟨first,last.trans back⟩)

theorem factorial_power {M : Type} [Monoid M] [Finite M] (a : M) :
    let m := (Nat.card M).factorial
    a^m * a^m = a^m := by
  classical
  let := Fintype.ofFinite M
  let pool := (Finset.univ : Finset M).toList
  have len : pool.length = Nat.card M := by simp [pool,Nat.card_eq_fintype_card]
  obtain ⟨i,j,lt,bnd,e⟩ := TCS178.collide pool (fun d => a^d) (by simp [pool])
  rw [len] at bnd
  let m := (Nat.card M).factorial
  have im : i ≤ m := lt.le.trans (bnd.trans (Nat.self_le_factorial _))
  have eq : a^m * a^(j-i) = a^m := by
    have h : a^i * a^(j-i) = a^i := by
      rw [← pow_add,Nat.add_sub_of_le lt.le]
      exact e.symm
    calc
      _ = (a^(m-i) * a^i) * a^(j-i) := by rw [← pow_add a (m-i) i,Nat.sub_add_cancel im]
      _ = _ := by rw [mul_assoc,h,← pow_add,Nat.sub_add_cancel im]
  have many : ∀ d : ℕ, a^m * (a^(j-i))^d = a^m := by
    intro d
    induction d with
    | zero => simp
    | succ d ih => rw [pow_succ,← mul_assoc,ih,eq]
  obtain ⟨d,hd⟩ := Nat.dvd_factorial (show 0 < j-i by omega) (show j-i ≤ Nat.card M by omega)
  have ans := many d
  rw [← pow_mul,← hd] at ans
  exact ans

theorem exact_insertion {X Y : Word x.1} (idx : i+1 ≤ x.2.1)
    (h : Theory (pos (Fin x.1) i (k-1)) Y X) :
    let E := X^(Nat.card q.M).factorial
    Theory (H (Fin x.1) i (k-1)) E (E*Y*E) := by
  apply insertion q (Nat.factorial_pos _) le_rfl _ idx h
  rw [map_pow]
  exact factorial_power (q.β X)

theorem powers (X : Word x.1) (idx : i+1 ≤ x.2.1) :
    let m := (Nat.card q.M).factorial
    ∀ L ∈ B (Fin x.1) (i+1) (k-1), X^m ∈ L ↔ X^(m+1) ∈ L := by
  let m := (Nat.card q.M).factorial
  let E := X^m
  have ee : q.β E * q.β E = q.β E := by
    unfold E
    rw [map_pow]
    exact factorial_power _
  have eq : q.β (E*X*E) = q.β (X^(m+1)) := by
    have comm : X*E = E*X := by simp only [E,← pow_succ,← pow_succ']
    rw [pow_succ,mul_assoc,comm,← mul_assoc,map_mul,map_mul q.β E E,ee,map_mul]
  have forward := exact_insertion q (X := X) idx (Theory.refl _ _)
  have back := cycle q (Nat.factorial_pos _) idx (n := k-1) le_rfl ee forward
  have f : Theory (H (Fin x.1) i (k-1)) E (X^(m+1)) :=
    forward.trans (sameH q idx le_rfl eq)
  have g : Theory (H (Fin x.1) i (k-1)) (X^(m+1)) E :=
    (sameH q idx le_rfl eq.symm).trans back
  exact fun L h => ⟨BoolExpr.theory.mpr ⟨f,g⟩ L h,BoolExpr.theory.mpr ⟨g,f⟩ L h⟩

end DirectTests.Precision

#print axioms DirectTests.Precision.exact_insertion
#print axioms DirectTests.Precision.powers
