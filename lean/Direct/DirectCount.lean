import DirectTargets
namespace Direct.Limits
open Shape
set_option autoImplicit false
variable {M Y : Type}

structure Enumerates (P : Y → Prop) (l : List Y) : Prop where
  unique : l.Nodup
  full : ∀ y, y ∈ l ↔ P y

def Count (P : Y → Prop) (n : Nat) := ∃ l, Enumerates P l ∧ l.length = n

theorem reduceList (P : Y → Prop) (l : List Y) :
    ∃ k : List Y, k.Nodup ∧ ∀ y, y ∈ k ↔ y ∈ l ∧ P y := by
  induction l with
  | nil => exact ⟨[],by simp⟩
  | cons a l ih =>
    obtain ⟨k,u,f⟩ := ih
    by_cases g : P a ∧ a ∉ k
    · refine ⟨a::k,List.nodup_cons.mpr ⟨g.2,u⟩,?_⟩
      intro y
      simp only [List.mem_cons,f]
      by_cases e : y = a
      · simp [e,g.1]
      · simp [e]
    · refine ⟨k,u,?_⟩
      intro y
      rw [List.mem_cons]
      by_cases e : y = a
      · subst y
        simp only [true_or,true_and]
        exact ⟨fun m => ((f _).mp m).2,fun p => Classical.byContradiction (fun z => g ⟨p,z⟩)⟩
      · simp [e,f]

theorem countFinite (P : Y → Prop) (l : List Y) (h : ∀ a, P a → a ∈ l) :
    ∃ n, Count P n := by
  obtain ⟨k,u,f⟩ := reduceList P l
  exact ⟨_,k,⟨u,fun a => (f a).trans ⟨And.right,fun e => ⟨h a e,e⟩⟩⟩,rfl⟩

theorem Count.mono {P Q : Y → Prop} {m n} (a : Count P m) (b : Count Q n)
    (incl : ∀ y, P y → Q y) : m ≤ n := by
  obtain ⟨k,e,rfl⟩ := a
  obtain ⟨l,f,rfl⟩ := b
  exact e.unique.length_le_of_subset (fun z t => (f.full z).mpr (incl z ((e.full z).mp t)))

structure AgreeAbove (B C : Limits) (j : Nat) : Prop where
  height : B.h = C.h
  letters : ∀ i, j < i → B.alphabet i = C.alphabet i
  diagrams : ∀ i, j < i → B.diagrams i = C.diagrams i

variable {B C : Limits} {j : Nat}
theorem AgreeAbove.flip (p : AgreeAbove B C j) : AgreeAbove C B j :=
  ⟨p.height.symm,fun _ h => (p.letters _ h).symm,fun _ h => (p.diagrams _ h).symm⟩

theorem agreeLegal (p : AgreeAbove B C j) (d : Nat) {i n} (ji : j ≤ i)
    {l : Letter M} (u : B.legal d i n l) : C.legal d i n l := by
  induction d generalizing i n l with
  | zero => exact False.elim u
  | succ d ih =>
    rw [legal] at u ⊢
    intro a
    have e := u a
    rw [p.height] at e
    refine ⟨e.1,?_⟩
    by_cases g : i < a
    · have h : j < a := by omega
      rw [← p.diagrams a h]
      refine ⟨e.2.1,?_⟩
      intro t m
      obtain ⟨r,z⟩ := e.2.2 t m
      refine ⟨?_,all_imp _ z (fun _ w => ⟨w.1,fun _ q => ih (by omega) (w.2 _ q)⟩)⟩
      rwa [cap,← p.letters a h]
    · have a0 := e.1
      rw [if_neg (fun h => g h.1)] at a0
      simp [List.eq_nil_of_length_eq_zero a0.2,Every]

theorem agreeAlphabet (p : AgreeAbove B C j) {i n} (ji : j ≤ i) :
    B.legal (M := M) B.h i n = C.legal C.h i n := by
  rw [p.height]
  exact funext (fun _ => propext ⟨agreeLegal p _ ji,agreeLegal p.flip _ ji⟩)

theorem agreeDiagram (p : AgreeAbove B C j) {i n} (ji : j ≤ i)
    (a : B.alphabet i = C.alphabet i) : B.fits (M := M) i n = C.fits i n := by
  unfold fits cap
  rw [a,agreeAlphabet p ji]

def ExactAt (B : Limits) (M : Type) (i : Nat) :=
  ∀ n, Count (B.legal (M := M) B.h i n) (B.alphabet i n) ∧
    Count (B.fits (M := M) i n) (B.diagrams i n)

theorem ExactAt.transfer {i} (a : B.ExactAt M i) (p : AgreeAbove B C j)
    (h : j < i) : C.ExactAt M i := by
  intro n
  have u := a n
  rwa [agreeAlphabet p (Nat.le_of_lt h),agreeDiagram p (Nat.le_of_lt h) (p.letters _ h),
    p.letters _ h,p.diagrams _ h] at u

variable {P : List M}
theorem addGrade (yes : ∀ s, s ∈ P) (B : Limits) (i) :
    ∃ C, AgreeAbove B C i ∧ C.ExactAt M i ∧ (0 < i → ∀ n, B.alphabet 0 n = C.alphabet 0 n) := by
  have u (n) := countFinite (B.legal B.h i n) (Pool.letters B P B.h i n) (Pool.letters_ok yes _ _ _)
  let E := {B with
    alphabet := fun j => if j = i then fun n => Classical.choose (u n) else B.alphabet j
    alphabetMono := by
      intro j n m nm
      by_cases ji : j = i
      · simp only [if_pos ji]
        exact Count.mono (Classical.choose_spec (u n)) (Classical.choose_spec (u m))
          (fun _ h => widen nm h)
      · simp only [if_neg ji]
        exact B.alphabetMono j n m nm}
  have v (n) := countFinite (E.fits i n) (Pool.diagrams E P i n) (Pool.diagrams_ok yes i n)
  let C := {E with diagrams := fun j => if j = i then fun n => Classical.choose (v n) else E.diagrams j}
  have p : AgreeAbove B C i := ⟨rfl,fun j m => by simp [C,E,show j ≠ i by omega],
    fun j m => by simp [C,E,show j ≠ i by omega]⟩
  have q : AgreeAbove E C i := ⟨rfl,fun _ _ => rfl,p.diagrams⟩
  refine ⟨C,p,fun n => ?_,fun pos n => by simp [C,E,show 0 ≠ i by omega]⟩
  rw [← agreeAlphabet p (Nat.le_refl i),← agreeDiagram q (Nat.le_refl i) rfl]
  have g : C.alphabet i n = Classical.choose (u n) := by simp [C,E]
  have b : C.diagrams i n = Classical.choose (v n) := by simp [C]
  rw [g,b]
  exact ⟨Classical.choose_spec (u n),Classical.choose_spec (v n)⟩

structure Exact (B : Limits) (M : Type) : Prop where
  active : ∀ i ∈ low B.h, ExactAt B M i
  atZero : ∀ n, B.alphabet 0 n = 0
  void : ∀ i, B.h < i → ∀ n, B.alphabet i n = 0

theorem counts (yes : ∀ s, s ∈ P) (h : Nat) :
    ∃ B : Limits, B.h = h ∧ B.Exact M := by
  have go (d) (hd : d ≤ h) : ∃ B : Limits, B.h = h ∧
      (∀ n, B.alphabet 0 n = 0) ∧ (∀ i, h-d < i → i ≤ h → B.ExactAt M i) ∧
      ∀ i, h < i → ∀ n, B.alphabet i n = 0 := by
    induction d with
    | zero =>
      exact ⟨⟨h,fun _ _ => 0,fun _ _ => 0,fun _ _ _ _ => Nat.le_refl _⟩,rfl,fun _ => rfl,fun _ l r => False.elim (by omega),fun _ _ _ => rfl⟩
    | succ d ih =>
      obtain ⟨B,b,zero,done,out⟩ := ih (by omega)
      obtain ⟨C,a,fix,keepZero⟩ := addGrade yes B (h-d)
      refine ⟨C,a.height.symm.trans b,?_,?_,?_⟩
      · intro n
        exact (keepZero (by omega) n).symm.trans (zero n)
      · intro i l r
        by_cases e : i = h-d
        · rw [e]; exact fix
        · exact (done i (by omega) r).transfer a (by omega)
      · intro i m n
        rw [← a.letters i (by omega)]; exact out _ m _
  obtain ⟨B,b,zero,e,q⟩ := go h (by omega)
  exact ⟨B,b,fun i m => by
    obtain ⟨l,u⟩ := low_mem.mp m; exact e i (by omega) (by omega),
    zero,fun i l => q i (by omega)⟩

theorem Exact.grow (p : B.Exact M) : B.Growing := by
  intro i n m e
  by_cases a : i ∈ low B.h
  · exact Count.mono ((p.active i a) n).1 ((p.active i a) m).1 (fun _ => widen e)
  · have l : i = 0 ∨ B.h < i := by rw [low_mem] at a; omega
    rcases l with rfl|l
    · rw [p.atZero]; exact Nat.zero_le _
    · rw [p.void _ l]; exact Nat.zero_le _

theorem Exact.tables (p : B.Exact M) : Levels.Tables B M := by
  intro i m n
  obtain ⟨ds,h,r⟩ := ((p.active i m) n).2
  exact ⟨ds,Nat.le_of_eq r,fun _ e => (h.full _).mpr e⟩

#print axioms counts
end Direct.Limits
