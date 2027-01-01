import V7Positive
import DirectRepresentatives

/-! # Finite rows for both kinds of level

A row records the output at its root and all outputs in its neighbourhood.
The same input program may be used for any number of accepting sets. -/
open LanguageBase.Generation LanguageBase.Generation.Ordinary
open LanguageBase.Generation.Effective Set
namespace DirectTests.Finite
open Direct Primrec
set_option autoImplicit false
set_option maxHeartbeats 900000
variable {X : Type} [Primcodable X]
abbrev Row := ℕ × List ℕ

def hood (x : Input) (i : ℕ) (sym : Bool) : Words.Neighborhood (Fin x.1) :=
  if sym then Words.block (problem x).η i else Words.up (problem x).η i

def layer (x : Input) (i : ℕ) (sym : Bool) : Languages (Fin x.1) :=
  if sym then Words.level (problem x).η i else
    match i with
    | 0 => Words.level (problem x).η 0
    | j+1 => pol (Words.level (problem x).η j)

def stateOf (x : Input) : Word x.1 → ℕ := x.2.2.1.eval

def nearby (x : Input) (i : ℕ) (sym : Bool) (k : ℕ) (u v : C) :=
  test x i k u v ∧ (sym = true → test x i k v u)

open Classical in
noncomputable def imageRow (x : Input) (i : ℕ) (sym : Bool) (k : ℕ) (L : List C) (u : C) : Row :=
  let f := exec x.2.2.1 x.2.2.1.1
  (f u,(L.filter fun v => decide (nearby x i sym k u v)).map f)

theorem rows_pr {x : X → Input} {i k : X → ℕ} {sym : X → Bool} {L : X → List C}
    (p : Primrec x) (g : Primrec i) (a : Primrec sym) (b : Primrec k) (l : Primrec L) :
    Primrec fun z => (L z).map (imageRow (x z) (i z) (sym z) (k z) (L z)) := by
  classical
  apply list_map l
  change Primrec (fun z : X × C => imageRow (x z.1) (i z.1) (sym z.1) (k z.1) (L z.1) z.2)
  unfold imageRow
  have u : Primrec (fun z : X × C => z.1) := fst
  have d := fst.comp (snd.comp (snd.comp (p.comp u)))
  apply pair (exec_pr d (fst.comp d) snd)
  apply list_map _ (exec_pr (d.comp fst) ((fst.comp d).comp fst) snd).to₂
  apply prim_filter (l.comp fst)
  have old : Primrec (fun z : (X × C) × C => z.1.1) := fst.comp fst
  exact (test_pr (p.comp old) (g.comp old) (b.comp old) (snd.comp fst) snd).and
    (prim_imp (Primrec.eq.comp (a.comp old) (const true))
      (test_pr (p.comp old) (g.comp old) (b.comp old) snd (snd.comp fst)))

variable {x : Input} {i k : ℕ} {sym : Bool} {L : List C} {u v s t : Word x.1}

theorem nearby_iff :
    nearby x i sym k (code u) (code v) ↔ v ∈ hood x i sym (k+2) u := by
  rw [nearby,test_iff,test_iff]
  cases sym <;> simp [hood,Words.block,Words.up,Words.Both]

theorem same_output (e : β x k u = β x k v) : stateOf x u = stateOf x v := by
  unfold stateOf
  rw [Program.recognized,Program.recognized]
  exact congrArg x.2.2.1.output (congrArg Prod.fst (reads x e))

theorem same_neighbourhood (e : β x k u = β x k s) (f : β x k v = β x k t) :
    v ∈ hood x i sym (k+2) u ↔ t ∈ hood x i sym (k+2) s := by
  have r (a b : Word x.1) : Words.rel (problem x).η i (k+2) a.toList b.toList ↔
      (problem x).le k i (β x k a) (β x k b) := ((problem x).le_ev _ _ _ _).symm
  cases sym <;> simp only [hood, Bool.false_eq_true, if_false, if_true, Words.block, Words.up,
    Words.Both, mem_ofPred_eq,r,e,f]

def Describes (x : Input) (i : ℕ) (sym : Bool) (k : ℕ) (w : Word x.1) (r : Row) :=
  stateOf x w = r.1 ∧ ∀ s, s ∈ r.2 ↔ s ∈ stateOf x '' hood x i sym (k+2) w

theorem image_ok (h : reps x k L) (i : ℕ) (sym : Bool) (e : β x k u = β x k v) :
    Describes x i sym k u (imageRow x i sym k L (code v)) := by
  classical
  have z (w : Word x.1) : exec x.2.2.1 x.2.2.1.1 (code w) = stateOf x w :=
    exec_code _ _ _
  refine ⟨(same_output e).trans (z v).symm,fun m => ?_⟩
  unfold imageRow
  simp only [List.mem_map,mem_image]
  constructor
  · rintro ⟨q,mq,sq⟩
    obtain ⟨mem,g⟩ := List.mem_filter.mp mq
    obtain ⟨w,rfl⟩ := (valid_iff _).mp (h.2.1 _ mem)
    exact ⟨w,(same_neighbourhood e rfl).mpr (nearby_iff.mp (of_decide_eq_true g)),(z w).symm.trans sq⟩
  · rintro ⟨w,mw,rfl⟩
    obtain ⟨a,ma,eq⟩ := reps_full h w
    exact ⟨_,List.mem_filter.mpr ⟨ma,decide_eq_true (nearby_iff.mpr
      ((same_neighbourhood e eq).mp mw))⟩,(z a).trans (same_output eq).symm⟩

structure Rows (x : Input) (i : ℕ) (sym : Bool) (k : ℕ) (T : List Row) : Prop where
  sound : ∀ r ∈ T, ∃ w, Describes x i sym k w r
  full : ∀ w, ∃ r ∈ T, Describes x i sym k w r

theorem rows_ok (h : reps x k L) (i : ℕ) (sym : Bool) :
    Rows x i sym k (L.map (imageRow x i sym k L)) where
  sound := by
    intro r m
    obtain ⟨q,mq,rfl⟩ := List.mem_map.mp m
    obtain ⟨w,rfl⟩ := (valid_iff _).mp (h.2.1 _ mq)
    exact ⟨w,image_ok h i sym rfl⟩
  full := by
    intro u
    obtain ⟨v,m,e⟩ := reps_full h u
    exact ⟨_,List.mem_map.mpr ⟨_,m,rfl⟩,image_ok h i sym e⟩

#print axioms rows_pr
#print axioms rows_ok
end DirectTests.Finite
