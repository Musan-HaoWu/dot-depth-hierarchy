import DirectLetterCodes
open LanguageBase.Generation LanguageBase.Generation.Ordinary
open LanguageBase.Generation.Effective
namespace DirectTests.Finite
open Precision Primrec
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z]
open Direct Direct.Shape Direct.Pool

variable {M : Type} {B : Limits} {i n d : ℕ} {f : M → ℕ} {S : List ℕ} {E : Index}

theorem Lists.clean {P : M → Prop} {g : M → ℕ} {s : List ℕ}
    (l : Lists P g s) : Lists P g s.dedup :=
  ⟨fun y m => l.sound y (List.mem_dedup.mp m),fun t e => List.mem_dedup.mpr (l.full t e)⟩

theorem alphabet_spec (a : Lists (fun _ => True) f S)
    (lo : 1 ≤ i) (hi : i ≤ B.h)
    (h : ∀ j, i < j → j ≤ B.h → ∀ m ≤ n, Known B f E d j m) :
    Lists (B.legal B.h i n) (spell f B.h (d+1)) (alphabet B.h S E i n) := by
  let I := List.range (B.h+1)
  have yes (j) (m : j ∈ I) : j ≤ B.h := Nat.le_of_lt_succ (List.mem_range.mp m)
  have g (j) (m : j ∈ I) := slot_spec (yes j m) (fun u => h j u (yes j m))
  apply Lists.clean
  constructor
  · intro y w
    obtain ⟨s,m,t⟩ := List.mem_flatMap.mp w
    obtain ⟨b,_,rfl⟩ := a.sound _ m
    obtain ⟨v,p,rfl⟩ := List.mem_map.mp t
    obtain ⟨r,inside,out,rfl⟩ := separate List.nodup_range p (slotMap B f d) (slotOK B i n)
      (fun j m => (g j m).sound) (0,[])
    refine ⟨.mk b (fun j => (r j).1) (fun j => (r j).2),(legal_iff lo hi).mpr ?_,rfl⟩
    intro j
    change slotOK B i n j (r j)
    by_cases z : j ∈ I
    · exact inside j z
    · have big : B.h < j := by simp [I] at z;omega
      rw [out j z,slotOK,if_neg (fun p => by omega)]
  · intro l m
    refine List.mem_flatMap.mpr ⟨_,a.full l.image trivial,?_⟩
    let r := fun j => (l.params j,l.req j)
    refine List.mem_map.mpr ⟨I.map (fun j => slotMap B f d j (r j)),?_,rfl⟩
    exact combine (fun j t => (g j t).full _ ((legal_iff lo hi).mp m j))

def group (h : ℕ) (S : List ℕ) (E : Index) (i n : ℕ) :=
  let A := alphabet h S E i n
  (forest A ((n+1)*A.length)).dedup

def schedule (h t : ℕ) (S : List ℕ) (d : ℕ) : Index :=
  Nat.rec [] (fun _ E => (List.range (h+1)).map
    (fun i => (List.range (t+1)).map (group h S E i))) d

theorem book_next {t : ℕ} (hi : i ≤ B.h) (m : n ≤ t) :
    book (schedule B.h t S (d+1)) i n =
    group B.h S (schedule B.h t S d) i n := by
  change book ((List.range (B.h+1)).map
    (fun j => (List.range (t+1)).map (group B.h S (schedule B.h t S d) j))) i n = _
  simp [book,show i < B.h+1 by omega,show n < t+1 by omega]

theorem computed (u : Function.Injective f) (a : Lists (fun _ => True) f S)
    (e : B.Exact M) (t d : ℕ) (lo : 1 ≤ i) (hi : i ≤ B.h) (enough : B.h < i+d)
    (le : n ≤ t) : Known B f (schedule B.h t S d) d i n := by
  induction d generalizing i n with
  | zero => omega
  | succ d ih =>
    let E := schedule B.h t S d
    let A := alphabet B.h S E i n
    have g : Lists (B.legal B.h i n) (spell f B.h (d+1)) A :=
      alphabet_spec a lo hi (fun j l r m k => ih (by omega) r (by omega) (by omega))
    obtain ⟨lc,dc⟩ := e.active i (low_mem.mpr ⟨lo,hi⟩) n
    have inj := spell_unique (n := n) u (d+1) lo hi enough
    have len : A.length = B.alphabet i n := by
      have w := g.card inj lc
      rwa [show A.dedup = A from List.dedup_eq_self.mpr (List.nodup_dedup _)] at w
    have ds : Lists (B.fits i n) (tree (spell f B.h (d+1))) (forest A ((n+1)*A.length)) := by
      rw [len]; exact g.forest _
    have uniq : OneToOne (B.fits i n) (tree (spell f B.h (d+1))) :=
      fun _ _ r s => uniqueTree inj r.2 s.2
    unfold Known
    rw [book_next hi le]
    exact ⟨ds.clean,ds.card uniq dc⟩

def names (h : ℕ) (S : List ℕ) (i n : ℕ) := book (schedule h n S h) i n

theorem names_spec (u : Function.Injective f) (a : Lists (fun _ => True) f S)
    (e : B.Exact M) (m : i ∈ low B.h) (n : ℕ) :
    Lists (B.fits i n) (tree (spell f B.h B.h)) (names B.h S i n) ∧
      (names B.h S i n).length = B.diagrams i n := by
  obtain ⟨lo,hi⟩ := low_mem.mp m
  exact computed u a e n B.h lo hi (by omega) le_rfl
#print axioms names_spec
end DirectTests.Finite
