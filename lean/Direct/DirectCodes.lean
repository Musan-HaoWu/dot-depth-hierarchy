/- Extracted from Hao Wu and Liangran Zhao, DotDepth.lean, Apache-2.0,
commit 01266a86f00fb88eb4fa0327baec102c4b018d7c. Reorganized the general
machine compiler, encoding lemmas and language definitions for this project.
See also the parent project's NOTICE.md and LICENSE. -/
import DirectLanguages
import Definitions.hex_ec.hex_7f.Def_TCS500_A_Automata
namespace LanguageBase.Generation.Effective
abbrev Job := ℕ × ℕ × Machine
def member (p : Job) : Prop := accepts p.1 p.2.2 ∈ Ordinary.basis (Fin p.1) p.2.1
end LanguageBase.Generation.Effective
/- Generation.ListSyntax -/
section DDUnit019

/-!
# The dot-depth hierarchy on ordinary lists

A marked product consists of a sequence of gaps from the preceding
integer level, separated by single alphabet symbols. Products can have
zero markers. Polynomial closure takes finite unions. Boolean closure
adds ordinary complementation in the full set of lists.
-/

open Set
open scoped Pointwise

namespace LanguageBase.Generation.ListDD

variable {A B : Type*}

abbrev Languages (A : Type*) := Set (Set (List A))

def mark (L : Set (List A)) (a : A) (R : Set (List A)) : Set (List A) :=
  {w | ∃ u ∈ L, ∃ v ∈ R, u ++ [a] ++ v = w}

inductive Product (F : Languages A) : Set (List A) → Prop
  | gap {L} (h : L ∈ F) : Product F L
  | cons {L R} (a : A) (first : L ∈ F) (rest : Product F R) : Product F (mark L a R)

inductive Polynomial (F : Languages A) : Set (List A) → Prop
  | empty : Polynomial F ∅
  | product {L} (h : Product F L) : Polynomial F L
  | union {L R} (l : Polynomial F L) (r : Polynomial F R) : Polynomial F (L ∪ R)

inductive Boolean (F : Languages A) : Set (List A) → Prop
  | empty : Boolean F ∅
  | test {L} (h : L ∈ F) : Boolean F L
  | complement {L} (h : Boolean F L) : Boolean F Lᶜ
  | union {L R} (l : Boolean F L) (r : Boolean F R) : Boolean F (L ∪ R)

def DD (A : Type*) : ℕ → Languages A
  | 0 => {∅,{[]},({[]} : Set (List A))ᶜ,univ}
  | h+1 => {L | Boolean {T | Polynomial (DD A h) T} L}

def pointlike {I M : Type*} (h : ℕ) (f : List A → M) (m : I → M) : Prop :=
  ∀ F : Languages A, F.Finite → F ⊆ DD A h → ∃ w : I → List A,
    (∀ i, f (w i) = m i) ∧ ∀ i j, ∀ L ∈ F, w i ∈ L ↔ w j ∈ L

def cover {I : Type*} (h : ℕ) (D : I → Set (List A)) : Prop :=
  ∃ F : Languages A, F.Finite ∧ F ⊆ DD A h ∧
    (∀ x, ∃ L ∈ F, x ∈ L) ∧ ∀ L ∈ F, ∃ j, Disjoint L (D j)

def separates (h : ℕ) (L R : Set (List A)) : Prop :=
  ∃ S ∈ DD A h, L ⊆ S ∧ Disjoint S R

/-- Renumber the letters and use the free monoid representation. -/
def word (e : A ≃ B) : List A ≃ FreeMonoid B :=
  (Equiv.listEquivOfEquiv e).trans FreeMonoid.ofList

variable (e : A ≃ B)

@[simp] theorem word_nil : word e [] = 1 := rfl

@[simp] theorem word_singleton (a : A) : word e [a] = FreeMonoid.of (e a) := rfl

@[simp] theorem word_append (u v : List A) : word e (u ++ v) = word e u * word e v := by
  change FreeMonoid.ofList ((u ++ v).map e) =
    FreeMonoid.ofList (u.map e) * FreeMonoid.ofList (v.map e)
  rw [List.map_append]
  rfl

def pull (F : Ordinary.Languages B) : Languages A := (fun S => word e ⁻¹' S) '' F

theorem pull_mark (L R : Set (FreeMonoid B)) (a : A) :
    word e ⁻¹' (L * {FreeMonoid.of (e a)} * R) =
      mark (word e ⁻¹' L) a (word e ⁻¹' R) := by
  ext w
  constructor
  · rintro ⟨_,⟨u,hu,t,ht,rfl⟩,v,hv,eq⟩
    obtain ⟨x,rfl⟩ := (word e).surjective u
    obtain ⟨y,rfl⟩ := (word e).surjective v
    refine ⟨x,hu,y,hv,(word e).injective ?_⟩
    rw [word_append,word_append,word_singleton,← mem_singleton_iff.mp ht]
    exact eq
  · rintro ⟨x,hx,y,hy,rfl⟩
    rw [mem_preimage,word_append,word_append,word_singleton]
    exact ⟨_,⟨word e x,hx,_,rfl,rfl⟩,word e y,hy,rfl⟩

theorem pull_boolean (F : Ordinary.Languages B) :
    pull e (boolean F) = {L | Boolean (pull e F) L} := by
  ext L
  constructor
  · rintro ⟨S,hS,rfl⟩
    change BoolExpr F S at hS
    change Boolean (pull e F) _
    induction hS with
    | none => exact .empty
    | atom h => exact .test ⟨_,h,rfl⟩
    | neg _ ih => exact .complement ih
    | union _ _ ih ih' => exact .union ih ih'
  · intro h
    change Boolean (pull e F) L at h
    induction h with
    | empty => exact ⟨∅,BoolExpr.none,rfl⟩
    | test h =>
      obtain ⟨S,hS,rfl⟩ := h
      exact ⟨S,BoolExpr.atom hS,rfl⟩
    | complement _ ih =>
      obtain ⟨S,hS,rfl⟩ := ih
      exact ⟨Sᶜ,BoolExpr.neg hS,rfl⟩
    | union _ _ ih ih' =>
      obtain ⟨S,hS,rfl⟩ := ih
      obtain ⟨T,hT,rfl⟩ := ih'
      exact ⟨S ∪ T,BoolExpr.union hS hT,rfl⟩

theorem pull_product (F : Ordinary.Languages B) :
    pull e {S | Ordinary.Pattern F S} = {L | Product (pull e F) L} := by
  ext L
  constructor
  · rintro ⟨S,hS,rfl⟩
    change Ordinary.Pattern F S at hS
    change Product (pull e F) _
    induction hS with
    | gap h => exact .gap ⟨_,h,rfl⟩
    | cons b first _ ih =>
      obtain ⟨a,rfl⟩ := e.surjective b
      dsimp only
      rw [pull_mark]
      exact .cons a ⟨_,first,rfl⟩ ih
  · intro h
    change Product (pull e F) L at h
    induction h with
    | gap h =>
      obtain ⟨S,hS,rfl⟩ := h
      exact ⟨S,Ordinary.Pattern.gap hS,rfl⟩
    | cons a first _ ih =>
      obtain ⟨S,hS,rfl⟩ := first
      obtain ⟨T,hT,rfl⟩ := ih
      exact ⟨_,Ordinary.Pattern.cons (e a) hS hT,pull_mark e S T a⟩

theorem pull_polynomial (F : Ordinary.Languages B) :
    pull e (Ordinary.pol F) = {L | Polynomial (pull e F) L} := by
  ext L
  constructor
  · rintro ⟨S,hS,rfl⟩
    change Ordinary.Polynomial F S at hS
    change Polynomial (pull e F) _
    induction hS with
    | none => exact .empty
    | single h => exact .product (show _ ∈ {L | Product (pull e F) L} from
        (pull_product e F) ▸ (show _ ∈ pull e {L | Ordinary.Pattern F L} from ⟨_,h,rfl⟩))
    | union _ _ ih ih' => exact .union ih ih'
  · intro h
    change Polynomial (pull e F) L at h
    induction h with
    | empty => exact ⟨∅,Ordinary.Polynomial.none,rfl⟩
    | @product L h =>
      have h' : L ∈ pull e {S | Ordinary.Pattern F S} := by rw [pull_product]; exact h
      obtain ⟨S,hS,rfl⟩ := h'
      exact ⟨_,Ordinary.Polynomial.single hS,rfl⟩
    | union _ _ ih ih' =>
      obtain ⟨S,hS,rfl⟩ := ih
      obtain ⟨T,hT,rfl⟩ := ih'
      exact ⟨S ∪ T,Ordinary.Polynomial.union hS hT,rfl⟩

theorem pull_zero : pull e (initial (FreeMonoid B)) = DD A 0 := by
  have one : word e ⁻¹' {1} = {[]} := by
    ext x
    exact ⟨fun h => (word e).injective (show word e x = word e [] from h),
      fun h => congrArg (word e) (mem_singleton_iff.mp h)⟩
  ext L
  rw [DD]
  simp only [mem_insert_iff,mem_singleton_iff]
  constructor
  · rintro ⟨S,hS,rfl⟩
    dsimp only
    rcases initial_cases hS with rfl | rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inl one)
    · exact .inr (.inr (.inl (congrArg Compl.compl one)))
    · exact .inr (.inr (.inr rfl))
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨∅,BoolExpr.none,rfl⟩
    · exact ⟨{1},BoolExpr.atom rfl,one⟩
    · exact ⟨{1}ᶜ,BoolExpr.neg (.atom rfl),congrArg Compl.compl one⟩
    · exact ⟨∅ᶜ,BoolExpr.neg .none,by simp⟩

theorem pull_basis (h : ℕ) : pull e (Ordinary.basis B h) = DD A h := by
  induction h with
  | zero => exact pull_zero e
  | succ h ih =>
    rw [Ordinary.basis,DD,pull_boolean,pull_polynomial,ih]

theorem member_iff (h : ℕ) (L : Set (FreeMonoid B)) :
    word e ⁻¹' L ∈ DD A h ↔ L ∈ Ordinary.basis B h := by
  rw [← pull_basis]
  constructor
  · rintro ⟨S,hS,eq⟩
    have e' : S = L := (word e).surjective.preimage_injective eq
    exact e' ▸ hS
  · exact fun h => ⟨_,h,rfl⟩

end LanguageBase.Generation.ListDD

end DDUnit019


/- Target.Syntax -/
section DDUnit020

/-! Exact correspondence with the public TCS500 integer levels, including the
empty union and products with zero markers. -/

namespace LanguageBase.Target
open AtlasA Generation.ListDD

variable {a : ℕ}

private theorem concat_cons (L : AtlasA.Language a) (xs : List (AtlasA.Language a))
    (w : AtlasA.Word a) : concatLang (L :: xs) w ↔
    ∃ u v, L u ∧ concatLang xs v ∧ u ++ v = w := by
  constructor
  · rintro ⟨parts, h, rfl⟩
    cases h with
    | cons h t => exact ⟨_,_,h,⟨_,t,rfl⟩,rfl⟩
  · rintro ⟨u,v,hu,⟨parts,hp,rfl⟩,rfl⟩
    exact ⟨u :: parts,.cons hu hp,rfl⟩

private theorem marked_nil (L : AtlasA.Language a) : marked L [] = L := by
  funext w
  apply propext
  constructor
  · rintro ⟨parts, h, rfl⟩
    cases h with
    | cons h t =>
      cases t
      simpa using h
  · intro h
    exact ⟨[w],.cons h .nil,by simp⟩

private theorem marked_cons (L R : AtlasA.Language a) (c : Fin a)
    (tail : List (Fin a × AtlasA.Language a)) :
    marked L ((c,R) :: tail) = mark L c (marked R tail) := by
  funext w
  apply propext
  change concatLang (L :: (fun u => u=[c]) :: R ::
    tail.flatMap (fun (b,K) => [fun u => u=[b],K])) w ↔ _
  rw [concat_cons]
  constructor
  · rintro ⟨u,v,hu,hv,rfl⟩
    obtain ⟨_,z,rfl,hz,rfl⟩ := (concat_cons _ _ _).mp hv
    exact ⟨u,hu,z,hz,List.append_assoc _ _ _⟩
  · rintro ⟨u,hu,v,hv,rfl⟩
    exact ⟨u,[c] ++ v,hu,(concat_cons _ _ _).mpr ⟨_,v,rfl,hv,rfl⟩,
      (List.append_assoc _ _ _).symm⟩

private abbrev Piece (a : ℕ) := AtlasA.Language a × List (Fin a × AtlasA.Language a)

private def Gaps (F : Languages (Fin a)) (p : Piece a) :=
  p.1 ∈ F ∧ ∀ e ∈ p.2, e.2 ∈ F

private def sumPieces (ps : List (Piece a)) : Set (List (Fin a)) :=
  fun w => ∃ p ∈ ps, marked p.1 p.2 w

private theorem sum_nil : sumPieces ([] : List (Piece a)) = ∅ := by
  funext w
  apply propext
  exact iff_of_false (fun ⟨_,h,_⟩ => List.not_mem_nil h) id

private def Poly (F : Languages (Fin a)) (K : AtlasA.Language a) :=
  ∃ ps : List (Piece a), (∀ p ∈ ps, Gaps F p) ∧ K = sumPieces ps

private theorem onePiece {F : Languages (Fin a)} (p : Piece a) (h : Gaps F p) :
    Product F (marked p.1 p.2) := by
  rcases p with ⟨L,tail⟩
  dsimp only
  induction tail generalizing L with
  | nil => rw [marked_nil]; exact .gap h.1
  | cons p tail ih =>
    obtain ⟨c,R⟩ := p
    rw [marked_cons]
    exact .cons c h.1 (ih R ⟨h.2 _ List.mem_cons_self,
      fun e he => h.2 _ (List.mem_cons_of_mem _ he)⟩)

private theorem fromProduct {F : Languages (Fin a)} {K : Set (List (Fin a))}
    (h : Product F K) : ∃ p : Piece a, Gaps F p ∧ K = marked p.1 p.2 := by
  induction h with
  | @gap L h => exact ⟨(L,[]),⟨h,by simp⟩,(marked_nil L).symm⟩
  | @cons L R c h _ ih =>
    obtain ⟨⟨R',tail⟩,hg,rfl⟩ := ih
    refine ⟨(L,(c,R') :: tail),⟨h,?_⟩,(marked_cons _ _ _ _).symm⟩
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact hg.1
    · exact hg.2 _ he

private theorem poly_iff (F : Languages (Fin a)) (K : AtlasA.Language a) :
    Poly F K ↔ Polynomial F K := by
  constructor
  · rintro ⟨ps,h,rfl⟩
    induction ps with
    | nil =>
      rw [sum_nil]
      exact .empty
    | cons p ps ih =>
      have eq : sumPieces (p :: ps) = Set.union (marked p.1 p.2) (sumPieces ps) := by
        funext w
        apply propext
        change (∃ q ∈ p :: ps, marked q.1 q.2 w) ↔ marked p.1 p.2 w ∨ sumPieces ps w
        simp [sumPieces]
      rw [eq]
      exact .union (.product (onePiece p (h _ List.mem_cons_self)))
        (ih fun q hq => h q (List.mem_cons_of_mem _ hq))
  · intro h
    induction h with
    | empty => exact ⟨[],by simp,sum_nil.symm⟩
    | product h =>
      obtain ⟨p,hp,rfl⟩ := fromProduct h
      exact ⟨[p],by simpa using hp,by funext w; simp [sumPieces]⟩
    | union _ _ ih ih' =>
      obtain ⟨ps,hp,rfl⟩ := ih
      obtain ⟨qs,hq,rfl⟩ := ih'
      refine ⟨ps ++ qs,fun p h => (List.mem_append.mp h).elim (hp p) (hq p),?_⟩
      funext w
      apply propext
      change ((sumPieces ps w) ∨ (sumPieces qs w)) ↔ sumPieces (ps ++ qs) w
      simp only [sumPieces,List.mem_append]
      grind

private theorem bool_iff (F : Languages (Fin a)) (L : AtlasA.Language a) :
    BoolClose (Poly F) L ↔ Boolean {K | Polynomial F K} L := by
  constructor
  · intro h
    induction h with
    | base h => exact .test ((poly_iff _ _).mp h)
    | neg _ ih => exact .complement ih
    | disj _ _ ih ih' => exact .union ih ih'
  · intro h
    induction h with
    | empty => exact .base ((poly_iff _ _).mpr .empty)
    | test h => exact .base ((poly_iff _ _).mpr h)
    | complement _ ih => exact .neg ih
    | union _ _ ih ih' => exact .disj ih ih'

theorem dotDepth_iff (k : ℕ) (L : AtlasA.Language a) :
    dotDepth k L ↔ (show Set (List (Fin a)) from L) ∈ DD (Fin a) k := by
  induction k generalizing L with
  | zero =>
    rw [dotDepth,DD]
    rfl
  | succ k ih =>
    rw [dotDepth,DD]
    simp only [ih]
    exact bool_iff _ _

end LanguageBase.Target

end DDUnit020


/- Generation.Semi -/
section DDUnit021

/-!
# Effective searches for finite evidence

Semi P means that a primitive recursive relation checks a natural-number
witness for P. It implies Mathlib's REPred by actual unbounded search.
Closure under list quantifiers lets a proof certificate contain subsidiary
finite certificates without fixing one bound for all inputs.
-/

namespace LanguageBase.Generation.Effective

open Primrec

variable {X Y : Type} [Primcodable X] [Primcodable Y]

def Semi (P : X → Prop) : Prop :=
  ∃ R : X → ℕ → Prop, PrimrecRel R ∧ ∀ x, P x ↔ ∃ n, R x n

theorem prim_filter {L : X → List Y} {P : X → Y → Prop} [DecidableRel P]
    (l : Primrec L) (p : PrimrecPred fun z : X × Y => P z.1 z.2) :
    Primrec (fun x => (L x).filter (fun y => decide (P x y))) :=
  p.primrecRel.swap.listFilter.comp l Primrec.id

theorem mem_list : PrimrecRel (fun (x : X) (l : List X) => x ∈ l) :=
  (Primrec.eq.exists_mem_list.swap).of_eq (by simp)

theorem prim_iff {P Q : X → Prop} (p : PrimrecPred P) (q : PrimrecPred Q) :
    PrimrecPred (fun x => P x ↔ Q x) :=
  ((p.and q).or (p.not.and q.not)).of_eq (by intro x; tauto)

theorem prim_imp {P Q : X → Prop} (p : PrimrecPred P) (q : PrimrecPred Q) :
    PrimrecPred (fun x => P x → Q x) :=
  (p.not.or q).of_eq (by intro x; tauto)

theorem prim_all {L : X → List Y} {P : X → Y → Prop}
    (l : Primrec L) (p : PrimrecPred fun z : X × Y => P z.1 z.2) :
    PrimrecPred (fun x => ∀ y ∈ L x, P x y) :=
  p.primrecRel.swap.forall_mem_list.comp l Primrec.id

theorem prim_some {L : X → List Y} {P : X → Y → Prop}
    (l : Primrec L) (p : PrimrecPred fun z : X × Y => P z.1 z.2) :
    PrimrecPred (fun x => ∃ y ∈ L x, P x y) :=
  p.primrecRel.swap.exists_mem_list.comp l Primrec.id

theorem prim_all_lt {bound : X → ℕ} {P : X → ℕ → Prop}
    (b : Primrec bound) (p : PrimrecPred fun z : X × ℕ => P z.1 z.2) :
    PrimrecPred (fun x => ∀ n < bound x, P x n) :=
  (prim_all (P := P) (list_range.comp b) p).of_eq (by simp)

namespace Semi

variable {P Q : X → Prop}

theorem re (h : Semi P) : REPred P := by
  obtain ⟨R,pr,spec⟩ := h
  classical
  have search : Partrec (fun x => Nat.rfind fun n => Part.some (decide (R x n))) :=
    Partrec.rfind pr.decide.to_comp.partrec
  apply search.dom_re.of_eq
  intro x
  rw [spec]
  refine Iff.trans (@Nat.rfind_dom (fun n => Part.some (decide (R x n)))) ?_
  simp

theorem computable (pos : Semi P) (neg : Semi fun x => ¬P x) : ComputablePred P :=
  ComputablePred.computable_iff_re_compl_re'.mpr ⟨pos.re,neg.re⟩

theorem prim (h : PrimrecPred P) : Semi P :=
  ⟨fun x _ => P x,h.comp fst,fun _ => ⟨fun hx => ⟨0,hx⟩,fun h => h.choose_spec⟩⟩

theorem of_eq (h : Semi P) (eq : ∀ x, P x ↔ Q x) : Semi Q := by
  obtain ⟨R,r,s⟩ := h
  exact ⟨R,r,fun x => (eq x).symm.trans (s x)⟩

theorem comp {f : Y → X} (h : Semi P) (g : Primrec f) : Semi (fun y => P (f y)) := by
  obtain ⟨R,r,s⟩ := h
  exact ⟨fun y n => R (f y) n,r.comp (g.comp fst) snd,fun y => s _⟩

protected theorem and (p : Semi P) (q : Semi Q) : Semi (fun x => P x ∧ Q x) := by
  obtain ⟨R,r,hr⟩ := p
  obtain ⟨S,s,hs⟩ := q
  refine ⟨fun x n => R x n.unpair.1 ∧ S x n.unpair.2,
    (r.comp fst (fst.comp (unpair.comp snd))).and (s.comp fst (snd.comp (unpair.comp snd))),?_⟩
  intro x
  dsimp only
  rw [hr,hs]
  constructor
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    exact ⟨Nat.pair a b,by simpa using And.intro ha hb⟩
  · rintro ⟨_,ha,hb⟩
    exact ⟨⟨_,ha⟩,⟨_,hb⟩⟩

protected theorem or (p : Semi P) (q : Semi Q) : Semi (fun x => P x ∨ Q x) := by
  obtain ⟨R,r,hr⟩ := p
  obtain ⟨S,s,hs⟩ := q
  refine ⟨fun x n => R x n ∨ S x n,(r.comp fst snd).or (s.comp fst snd),?_⟩
  intro x
  dsimp only
  rw [hr,hs,exists_or]

theorem ex {D : X → Y → Prop} (h : Semi fun z : X × Y => D z.1 z.2) :
    Semi (fun x => ∃ y, D x y) := by
  cases isEmpty_or_nonempty Y with
  | inl he =>
    apply prim
    exact (Primrec.eq.comp (const 0) (const 1)).of_eq (by simp)
  | inr ne =>
    let := Classical.inhabited_of_nonempty ne
    obtain ⟨R,r,hr⟩ := h
    let read := fun n => (Encodable.decode (α := Y) n).getD default
    have pr : Primrec read := option_getD_default.comp Primrec.decode
    refine ⟨fun x n => R (x,read n.unpair.1) n.unpair.2,
      r.comp (pair fst (pr.comp (fst.comp (unpair.comp snd)))) (snd.comp (unpair.comp snd)),?_⟩
    intro x
    constructor
    · rintro ⟨y,hy⟩
      obtain ⟨k,hk⟩ := (hr (x,y)).mp hy
      exact ⟨Nat.pair (Encodable.encode y) k,by simpa [read] using hk⟩
    · rintro ⟨k,hk⟩
      exact ⟨_,(hr _).mpr ⟨_,hk⟩⟩

theorem some_mem {L : X → List Y} {D : X → Y → Prop} (l : Primrec L)
    (h : Semi fun z : X × Y => D z.1 z.2) :
    Semi (fun x => ∃ y ∈ L x, D x y) :=
  ex ((prim (mem_list.comp snd (l.comp fst))).and h)

omit [Primcodable Y] in
private theorem list_bound {D : Y → ℕ → Prop} (L : List Y) :
    (∀ y ∈ L, ∃ n, D y n) ↔ ∃ b, ∀ y ∈ L, ∃ n < b, D y n := by
  constructor
  · induction L with
    | nil => exact fun _ => ⟨0,by simp⟩
    | cons a L ih =>
      intro h
      obtain ⟨n,hn⟩ := h a (by simp)
      obtain ⟨b,hb⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
      refine ⟨b+n+1,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨n,by omega,hn⟩
      · obtain ⟨k,hk,ok⟩ := hb y hy
        exact ⟨k,by omega,ok⟩
  · rintro ⟨b,h⟩ y hy
    obtain ⟨n,_,hn⟩ := h y hy
    exact ⟨n,hn⟩

theorem all_mem {L : X → List Y} {D : X → Y → Prop} (l : Primrec L)
    (h : Semi fun z : X × Y => D z.1 z.2) :
    Semi (fun x => ∀ y ∈ L x, D x y) := by
  obtain ⟨R,r,hr⟩ := h
  have step : PrimrecRel (fun (y : Y) (u : X × ℕ) => ∃ n < u.2, R (u.1,y) n) :=
    (r.swap.exists_mem_list.comp (list_range.comp (snd.comp snd))
      (pair (fst.comp snd) fst)).of_eq (by simp)
  refine ⟨fun x b => ∀ y ∈ L x, ∃ n < b, R (x,y) n,
    step.forall_mem_list.comp (l.comp fst) Primrec.id,?_⟩
  intro x
  refine Iff.trans ?_ (list_bound (D := fun y => R (x,y)) (L x))
  exact forall_congr' fun y => forall_congr' fun _ => hr (x,y)

end Semi
end LanguageBase.Generation.Effective

end DDUnit021


/- Target.DFA -/
section DDUnit059

/-! A finite, nondependent representation of the official indexed DFA.
All fields can be read or checked by primitive recursive functions.
A final-state list is obtained from the bitmap, independently of reachability. -/

namespace LanguageBase.Target
open Generation Generation.Effective Primrec
open AtlasA (Bits dotDepth)

abbrev Frame := ℕ × ℕ × ℕ × List (List ℕ) × Bits

def dataOf {a n} (D : AtlasA.DFA a n) : Frame :=
  (a,n,D.initial.val,List.ofFn (fun q => List.ofFn fun s => (D.step q s).val),
    List.ofFn D.final)

def valid (r : Frame) : Prop :=
  0 < r.1 ∧ r.2.2.1 < r.2.1 ∧ r.2.2.2.1.length = r.2.1 ∧
  (∀ row ∈ r.2.2.2.1, row.length = r.1 ∧ ∀ t ∈ row, t < r.2.1) ∧
  r.2.2.2.2.length = r.2.1

theorem valid_pr : PrimrecPred valid := by
  have n : Primrec (fun r : Frame => r.2.1) := fst.comp snd
  have rows : Primrec (fun r : Frame => r.2.2.2.1) := fst.comp (snd.comp (snd.comp snd))
  have flags : Primrec (fun r : Frame => r.2.2.2.2) := snd.comp (snd.comp (snd.comp snd))
  unfold valid
  apply PrimrecPred.and (nat_lt.comp (const 0) fst)
  apply PrimrecPred.and (nat_lt.comp (fst.comp (snd.comp snd)) n)
  apply PrimrecPred.and (Primrec.eq.comp (list_length.comp rows) n)
  apply PrimrecPred.and _ (Primrec.eq.comp (list_length.comp flags) n)
  apply prim_all rows
  apply PrimrecPred.and (Primrec.eq.comp (list_length.comp snd) (fst.comp fst))
  exact prim_all snd (nat_lt.comp snd (n.comp (fst.comp fst)))

theorem valid_data {a n} (D : AtlasA.DFA a n) (ha : 0 < a) : valid (dataOf D) := by
  refine ⟨ha,D.initial.isLt,List.length_ofFn,?_,List.length_ofFn⟩
  intro row h
  obtain ⟨q,rfl⟩ := List.mem_ofFn.mp h
  refine ⟨List.length_ofFn,?_⟩
  intro t ht
  obtain ⟨c,rfl⟩ := List.mem_ofFn.mp ht
  exact (D.step q c).isLt

private def entry {α : Type} {n : ℕ} (l : List α) (h : l.length = n) (i : Fin n) : α :=
  l.get ⟨i.val,h.symm ▸ i.isLt⟩

private theorem tabulate {α : Type} {n : ℕ} (l : List α) (h : l.length = n) :
    List.ofFn (entry l h) = l := by
  subst n
  exact List.ofFn_get _

private theorem entry_mem {α : Type} {n : ℕ} (l : List α) (h : l.length = n) (i : Fin n) :
    entry l h i ∈ l := List.get_mem _ _

theorem data_of_valid {r : Frame} (h : valid r) :
    ∃ (a n : ℕ) (D : AtlasA.DFA a n), 0 < a ∧ r = dataOf D := by
  rcases r with ⟨a,n,q,rows,flags⟩
  change 0 < a ∧ q < n ∧ rows.length = n ∧
    (∀ row ∈ rows, row.length = a ∧ ∀ t ∈ row, t < n) ∧ flags.length = n at h
  obtain ⟨ha,hq,hrows,hvalid,hflags⟩ := h
  let row := entry rows hrows
  have hr (i : Fin n) := hvalid (row i) (entry_mem _ _ _)
  let step : Fin n → Fin a → Fin n := fun i j =>
    ⟨entry (row i) (hr i).1 j,(hr i).2 _ (entry_mem _ _ _)⟩
  let D : AtlasA.DFA a n := ⟨⟨q,hq⟩,step,entry flags hflags⟩
  have r : List.ofFn (fun i => List.ofFn fun j => (step i j).val) = rows := by
    calc
      _ = List.ofFn row := congrArg List.ofFn (funext fun i => tabulate (row i) (hr i).1)
      _ = rows := tabulate _ _
  refine ⟨a,n,D,ha,?_⟩
  change (a,n,q,rows,flags) =
    (a,n,q,List.ofFn (fun i => List.ofFn fun j => (step i j).val),List.ofFn (entry flags hflags))
  rw [r,tabulate]

def finalList (bits : Bits) : List ℕ :=
  (List.range bits.length).filter fun i => decide (bits[i]? = some true)

def machine (r : Frame) : Machine := ((r.2.2.1,r.2.2.2.1),finalList r.2.2.2.2)

def job (k : ℕ) (r : Frame) : Job := (r.1,k,machine r)

theorem finalList_pr : Primrec finalList :=
  prim_filter (P := fun bits i => bits[i]? = some true)
    (list_range.comp list_length) (Primrec.eq.comp (list_getElem?.comp fst snd) (const (some true)))

theorem machine_pr : Primrec machine :=
  pair (pair (fst.comp (snd.comp snd)) (fst.comp (snd.comp (snd.comp snd))))
    (finalList_pr.comp (snd.comp (snd.comp (snd.comp snd))))

theorem job_pr : Primrec₂ job := (pair (fst.comp snd) (pair fst (machine_pr.comp snd))).to₂

variable {a n : ℕ} (D : AtlasA.DFA a n)

theorem step_data (q : Fin n) (s : Fin a) :
    (machine (dataOf D)).1.step q.val s.val = (D.step q s).val := by
  simp [machine,dataOf,Program.step,q.isLt,s.isLt]

theorem eval_data (w : List (Fin a)) :
    (machine (dataOf D)).1.eval (ListDD.word (Equiv.refl _) w) = (w.foldl D.step D.initial).val := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w c ih =>
    rw [ListDD.word_append,ListDD.word_singleton,Program.eval_snoc,ih,List.foldl_append]
    exact step_data D _ c

theorem final_data (q : Fin n) : q.val ∈ (machine (dataOf D)).2 ↔ D.final q = true := by
  simp [machine,dataOf,finalList,q.isLt]

theorem accepts_data :
    ListDD.word (Equiv.refl _) ⁻¹' accepts a (machine (dataOf D)) =
      (show Set (List (Fin a)) from D.accepts) := by
  ext w
  change (machine (dataOf D)).1.eval (ListDD.word (Equiv.refl _) w) ∈ (machine (dataOf D)).2 ↔
    D.final (w.foldl D.step D.initial) = true
  rw [eval_data,final_data]

theorem member_data (k : ℕ) : member (job k (dataOf D)) ↔ dotDepth k D.accepts := by
  rw [dotDepth_iff,← accepts_data,ListDD.member_iff]
  rfl

end LanguageBase.Target

end DDUnit059


/- Target.Prefix -/
section DDUnit060

/-! A total primitive recursive parser for the public binary natural-number
fields. A later exact re-encoding check rejects malformed inputs. -/

namespace LanguageBase.Target
open Primrec
open AtlasA (Bits bin pack codeNat)

private theorem pow_pr : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.mp Nat.Primrec.pow

private theorem log_pr : Primrec Nat.log2 := by
  apply Primrec.of_graph
  · exact ⟨_,Primrec.id,fun n => Nat.log2_le_self n⟩
  have two : Primrec (fun z : ℕ × ℕ => 2 ^ z.2) := pow_pr.comp (const 2) snd
  have p : PrimrecPred (fun z : ℕ × ℕ =>
      (z.1 = 0 ∧ z.2 = 0) ∨ (2 ^ z.2 ≤ z.1 ∧ z.1 < 2 ^ (z.2+1))) :=
    ((Primrec.eq.comp fst (const 0)).and (Primrec.eq.comp snd (const 0))).or
      ((nat_le.comp two fst).and (nat_lt.comp fst (pow_pr.comp (const 2) (succ.comp snd))))
  apply p.primrecRel.of_eq
  intro n i
  by_cases hn : n = 0
  · subst n
    have pos : 0 < 2^i := Nat.two_pow_pos i
    simp [Nat.not_le.mpr pos,eq_comm]
  · simp [hn,Nat.log2_eq_iff hn]

private theorem bit_pr : Primrec₂ Nat.testBit := by
  have p : PrimrecPred (fun z : ℕ × ℕ => z.1 / 2^z.2 % 2 = 1) :=
    Primrec.eq.comp (nat_mod.comp (nat_div.comp fst (pow_pr.comp (const 2) snd)) (const 2))
      (const 1)
  exact p.decide.to₂.of_eq (fun _ _ => Nat.testBit_eq_decide_div_mod_eq.symm)

theorem bin_pr : Primrec bin :=
  list_map (list_reverse.comp (list_range.comp (succ.comp log_pr))) bit_pr

private theorem ones_pr : Primrec (fun n => List.replicate n true) := by
  have h : Primrec (fun n => (List.range n).map (Function.const ℕ true)) :=
    list_map list_range (const true).to₂
  exact h.of_eq fun n => by rw [List.map_const,List.length_range]

theorem codeNat_pr : Primrec codeNat :=
  list_append.comp (ones_pr.comp (list_length.comp bin_pr))
    (list_cons.comp (const false) bin_pr)

theorem bin_injective : Function.Injective bin := by
  intro n m h
  have l : n.log2+1 = m.log2+1 := by simpa [bin] using congrArg List.length h
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < m.log2+1
  · unfold bin at h
    rw [l] at h
    exact List.map_inj_left.mp h _ (List.mem_reverse.mpr (List.mem_range.mpr hi))
  · have hm := Nat.le_of_not_gt hi
    have hn := l.le.trans hm
    rw [Nat.testBit_lt_two_pow (Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) hn)),
      Nat.testBit_lt_two_pow (Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) hm))]

def number (x : Bits) : ℕ := Nat.findGreatest (fun i => bin i = x) (2 ^ x.length)

theorem number_pr : Primrec number :=
  nat_findGreatest (pow_pr.comp (const 2) list_length)
    (Primrec.eq.comp (bin_pr.comp snd) fst).primrecRel

@[simp] theorem number_bin (n : ℕ) : number (bin n) = n := by
  have bound : n ≤ 2 ^ (bin n).length := by simpa [bin] using (Nat.lt_log2_self (n := n)).le
  exact bin_injective (Nat.findGreatest_spec (P := fun i => bin i = bin n) bound rfl)

def field (x : Bits) : ℕ × Bits :=
  let n := x.idxOf false
  let body := x.drop (n+1)
  (number (body.take n), body.drop n)

theorem field_pr : Primrec field := by
  have width : Primrec (fun x : Bits => x.idxOf false) := list_idxOf.comp (const false) Primrec.id
  have body : Primrec (fun x : Bits => x.drop (x.idxOf false + 1)) :=
    list_drop.comp (succ.comp width) Primrec.id
  exact pair (number_pr.comp (list_take.comp width body)) (list_drop.comp width body)

private theorem header (n : ℕ) (x : Bits) :
    (List.replicate n true ++ false :: x).idxOf false = n ∧
    (List.replicate n true ++ false :: x).drop (n+1) = x := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.replicate_succ,List.cons_append,List.idxOf_cons_ne _ (by decide : true ≠ false),
      List.drop_succ_cons,ih.1,ih.2]
    exact ⟨trivial,trivial⟩

@[simp] theorem field_code (n : ℕ) (xs : Bits) : field (codeNat n ++ xs) = (n,xs) := by
  unfold field codeNat pack
  rw [List.append_assoc,List.cons_append]
  dsimp only
  rw [(header _ _).1,(header _ _).2,List.take_left,List.drop_left,number_bin]

end LanguageBase.Target

end DDUnit060


/- Target.Blocks -/
section DDUnit061

/-! Reading a specified number of consecutive fields, then a specified
number of rows of fields. Both sizes are arbitrary inputs. -/

namespace LanguageBase.Target
open Primrec
open AtlasA (Bits codeNat)

def many {α : Type} (f : Bits → α × Bits) (n : ℕ) (x : Bits) : List α × Bits :=
  Nat.rec (motive := fun _ => List α × Bits) ([],x)
    (fun _ r => (r.1 ++ [(f r.2).1],(f r.2).2)) n

theorem many_pr {X α : Type} [Primcodable X] [Primcodable α] {f : X → Bits → α × Bits}
    {n : X → ℕ} {x : X → Bits} (pf : Primrec₂ f) (pn : Primrec n) (px : Primrec x) :
    Primrec (fun z => many (f z) (n z) (x z)) := by
  have g : Primrec (fun p : X × ℕ × List α × Bits => f p.1 p.2.2.2) :=
    pf.comp fst (snd.comp (snd.comp snd))
  exact nat_rec' (h := fun z p => (p.2.1 ++ [(f z p.2.2).1],(f z p.2.2).2))
    pn (pair (const []) px) (pair
      (list_concat.comp (fst.comp (snd.comp snd)) (fst.comp g)) (snd.comp g)).to₂

theorem many_read {α : Type} (f : Bits → α × Bits) (g : α → Bits)
    (h : ∀ a t, f (g a ++ t) = (a,t)) (l : List α) (t : Bits) :
    many f l.length (l.flatMap g ++ t) = (l,t) := by
  induction l using List.reverseRecOn generalizing t with
  | nil => rfl
  | append_singleton l a ih =>
    rw [List.length_append,List.length_singleton,List.flatMap_append,List.flatMap_singleton,
      List.append_assoc]
    change ((many f l.length (l.flatMap g ++ (g a ++ t))).1 ++
      [(f (many f l.length (l.flatMap g ++ (g a ++ t))).2).1],
      (f (many f l.length (l.flatMap g ++ (g a ++ t))).2).2) = _
    rw [ih]
    dsimp only
    rw [h]

def readRow (a : ℕ) : Bits → List ℕ × Bits := many field a
def readRows (a n : ℕ) : Bits → List (List ℕ) × Bits := many (readRow a) n
def putRow (row : List ℕ) : Bits := row.flatMap codeNat
def putRows (rows : List (List ℕ)) : Bits := rows.flatMap putRow

theorem readRow_pr : Primrec₂ readRow :=
  (many_pr (field_pr.comp snd).to₂ fst snd).to₂

theorem readRows_pr {X : Type} [Primcodable X] {a n : X → ℕ} {x : X → Bits}
    (pa : Primrec a) (pn : Primrec n) (px : Primrec x) :
    Primrec (fun z => readRows (a z) (n z) (x z)) :=
  many_pr (readRow_pr.comp (pa.comp fst) snd).to₂ pn px

theorem putRow_pr : Primrec putRow := list_flatMap Primrec.id (codeNat_pr.comp snd).to₂

theorem putRows_pr : Primrec putRows := list_flatMap Primrec.id (putRow_pr.comp snd).to₂

theorem readRow_putRow (l : List ℕ) (t : Bits) : readRow l.length (putRow l ++ t) = (l,t) :=
  many_read _ _ field_code l t

theorem readRows_putRows {a : ℕ} (rows : List (List ℕ)) (t : Bits)
    (hw : ∀ row ∈ rows, row.length = a) :
    readRows a rows.length (putRows rows ++ t) = (rows,t) := by
  induction rows using List.reverseRecOn generalizing t with
  | nil => rfl
  | append_singleton rs r ih =>
    have hr : r.length = a := hw _ (by simp)
    have h := ih (putRow r ++ t) fun s hs => hw _ (List.mem_append.mpr (Or.inl hs))
    unfold readRows putRows at *
    rw [List.length_append,List.length_singleton,List.flatMap_append,List.flatMap_singleton,
      List.append_assoc]
    let z := many (readRow a) rs.length (rs.flatMap putRow ++ (putRow r ++ t))
    change (z.1 ++ [(readRow a z.2).1],(readRow a z.2).2) = _
    change z = (rs,putRow r ++ t) at h
    rw [h]
    dsimp only
    rw [← hr,readRow_putRow]

end LanguageBase.Target

end DDUnit061


/- Target.Parser -/
section DDUnit062

/-! Exact recognition of the range of the public DFA code. The parser is
total. Checking both validity and literal re-encoding handles arbitrary
strings, including noncanonical number fields or extra/truncated data. -/

namespace LanguageBase.Target
open Primrec
open AtlasA (Bits codeNat)

def emit (r : Frame) : Bits :=
  codeNat r.1 ++ (codeNat r.2.1 ++ (codeNat r.2.2.1 ++ (putRows r.2.2.2.1 ++ r.2.2.2.2)))

theorem emit_pr : Primrec emit :=
  list_append.comp (codeNat_pr.comp fst) (list_append.comp (codeNat_pr.comp (fst.comp snd))
    (list_append.comp (codeNat_pr.comp (fst.comp (snd.comp snd)))
      (list_append.comp (putRows_pr.comp (fst.comp (snd.comp (snd.comp snd))))
        (snd.comp (snd.comp (snd.comp snd))))))

theorem emit_data {a n} (D : AtlasA.DFA a n) : emit (dataOf D) = D.code := by
  simp only [emit,dataOf,putRows,putRow,AtlasA.DFA.code,List.flatMap_def,List.map_ofFn,
    Function.comp_def,List.append_assoc]

def parse (x : Bits) : Frame :=
  let a := field x
  let n := field a.2
  let q := field n.2
  let body := readRows a.1 n.1 q.2
  (a.1,n.1,q.1,body)

theorem parse_pr : Primrec parse := by
  have n := field_pr.comp (snd.comp field_pr)
  have q := field_pr.comp (snd.comp n)
  exact pair (fst.comp field_pr) (pair (fst.comp n) (pair (fst.comp q)
    (readRows_pr (fst.comp field_pr) (fst.comp n) (snd.comp q))))

theorem parse_emit {r : Frame} (size : r.2.2.2.1.length = r.2.1)
    (width : ∀ row ∈ r.2.2.2.1, row.length = r.1) : parse (emit r) = r := by
  have h := readRows_putRows _ r.2.2.2.2 width
  rw [size] at h
  simp only [parse,emit,field_code,h]

theorem parse_data {a n} (D : AtlasA.DFA a n) : parse D.code = dataOf D := by
  rw [← emit_data]
  refine parse_emit List.length_ofFn ?_
  intro row h
  obtain ⟨q,rfl⟩ := List.mem_ofFn.mp h
  exact List.length_ofFn

def legal (x : Bits) : Prop := valid (parse x) ∧ emit (parse x) = x

theorem legal_pr : PrimrecPred legal :=
  (valid_pr.comp parse_pr).and (Primrec.eq.comp (emit_pr.comp parse_pr) Primrec.id)

theorem legal_iff (x : Bits) :
    legal x ↔ ∃ (a n : ℕ) (D : AtlasA.DFA a n), 0 < a ∧ x = D.code := by
  constructor
  · rintro ⟨h,he⟩
    obtain ⟨a,n,D,ha,hd⟩ := data_of_valid h
    exact ⟨a,n,D,ha,he.symm.trans ((congrArg emit hd).trans (emit_data D))⟩
  · rintro ⟨a,n,D,ha,rfl⟩
    rw [legal,parse_data]
    exact ⟨valid_data D ha,emit_data D⟩

end LanguageBase.Target

end DDUnit062


/- Target.Endpoint -/
section DDUnit063

/-! The TCS500 prefix language (including rejection of malformed inputs)
is computable in the standard Mathlib sense as soon as the uniform
ordinary-word membership theorem is supplied. The transfer to the AtlasA
machine model is kept explicit. -/

namespace LanguageBase.Target
open Generation.Effective
open AtlasA (Bits dotDepth)

def language (k : ℕ) (x : Bits) : Prop :=
  ∃ (a n : ℕ) (D : AtlasA.DFA a n), 0 < a ∧ x = D.code ∧ dotDepth k D.accepts

theorem language_iff (k : ℕ) (x : Bits) :
    language k x ↔ legal x ∧ member (job k (parse x)) := by
  rw [legal_iff]
  constructor
  · rintro ⟨a,n,D,ha,rfl,h⟩
    exact ⟨⟨a,n,D,ha,rfl⟩,by rw [parse_data,member_data]; exact h⟩
  · rintro ⟨⟨a,n,D,ha,rfl⟩,h⟩
    rw [parse_data,member_data] at h
    exact ⟨a,n,D,ha,rfl,h⟩

theorem on_code {a n : ℕ} (D : AtlasA.DFA a n) (ha : 0 < a) (k : ℕ) :
    language k D.code ↔ dotDepth k D.accepts := by
  have ok : legal D.code := (legal_iff _).mpr ⟨a,n,D,ha,rfl⟩
  rw [language_iff,and_iff_right ok,parse_data,member_data]

theorem rejects (k : ℕ) (x : Bits) (h : ¬legal x) : ¬language k x :=
  fun yes => h ((language_iff k x).mp yes).1

private theorem guarded {X Y : Type} [Primcodable X] [Primcodable Y]
    {p : X → Prop} {f : X → Y} {q : Y → Prop}
    (hp : PrimrecPred p) (hf : Primrec f) (hq : ComputablePred q) :
    ComputablePred (fun x => p x ∧ q (f x)) := by
  classical
  refine ⟨inferInstance,?_⟩
  apply (hp.decide.to_comp.cond (hq.decide.comp hf.to_comp) (Computable.const false)).of_eq
  intro x
  by_cases h : p x <;> simp [h]

theorem universal (h : ComputablePred member) :
    ComputablePred (fun z : ℕ × Bits => language z.1 z.2) := by
  apply (guarded (legal_pr.comp Primrec.snd)
    (job_pr.comp Primrec.fst (parse_pr.comp Primrec.snd)) h).of_eq
  exact fun z => (language_iff z.1 z.2).symm

theorem coded (h : ComputablePred member) (k : ℕ) :
    ComputablePred (fun x => ∃ (a n : Nat) (D : AtlasA.DFA a n),
      0 < a ∧ x = D.code ∧ dotDepth k D.accepts) := by
  apply (guarded legal_pr (job_pr.comp (Primrec.const k) parse_pr) h).of_eq
  exact fun x => (language_iff k x).symm

theorem transfer (compile : ∀ p : Bits → Prop, ComputablePred p → AtlasA.Recursive p)
    (h : ComputablePred member) : AtlasA.TCS6561 :=
  fun k => compile _ (coded h k)

end LanguageBase.Target

end DDUnit063


namespace LanguageBase.Generation.Effective
open Primrec
/- Search lemma adapted from the parent file EffectiveTable.lean. -/
theorem select_total {X Y : Type} [Primcodable X] [Primcodable Y] [Inhabited Y]
    {P : X → Y → Prop} (semi : Semi (fun z : X × Y => P z.1 z.2))
    (total : ∀ x, ∃ y, P x y) :
    ∃ f : X → Y, Computable f ∧ ∀ x, P x (f x) := by
  classical
  obtain ⟨R,r,hr⟩ := semi
  let val := fun n : ℕ => (Encodable.decode (α := Y) n.unpair.1).getD default
  have vp : Primrec val := option_getD.comp (Primrec.decode.comp (fst.comp unpair)) (const default)
  let test := fun x n => R (x,val n) n.unpair.2
  have tp : PrimrecRel test := r.comp (pair fst (vp.comp snd)) (snd.comp (unpair.comp snd))
  let search := fun x => Nat.rfind fun n => Part.some (decide (test x n))
  have sc : Partrec search := Partrec.rfind tp.decide.to_comp.partrec
  have dom : ∀ x, (search x).Dom := by
    intro x
    obtain ⟨y,hy⟩ := total x
    obtain ⟨n,hn⟩ := (hr (x,y)).mp hy
    apply Nat.rfind_dom.mpr
    refine ⟨Nat.pair (Encodable.encode y) n,?_,?_⟩
    · simp [test,val,hn]
    · intro m _
      exact Part.some_dom _
  let code := fun x => (search x).get (dom x)
  have hc : ∀ x, code x ∈ search x := fun x => Part.get_mem _
  refine ⟨fun x => val (code x),vp.to_comp.comp (sc.of_eq_tot hc),?_⟩
  intro x
  have good := Nat.rfind_spec (hc x)
  apply (hr (x,val (code x))).mpr
  exact ⟨(code x).unpair.2,by simpa [test] using good⟩

end LanguageBase.Generation.Effective
