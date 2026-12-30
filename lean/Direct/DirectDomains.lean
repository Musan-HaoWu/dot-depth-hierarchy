import DirectBagCodes
open LanguageBase.Generation LanguageBase.Generation.Ordinary
open LanguageBase.Generation.Effective
namespace DirectTests.Finite
open Precision Primrec
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z]
open Direct Direct.Shape Direct.Pool
open Limits

abbrev Raw := List ℕ × ℕ × LabelCode
def heights (r : Raw) : Params := readList r.1
def point (r : Raw) := r.2.1
def mask (r : Raw) := r.2.2
def bits (c : Config) (p : List ℕ) :=
  (low (ht c)).flatMap fun i => (shapes c i (readList p i)).map (fun t => (i,t))
def domain (c : Config) :=
  (lists (List.range (limit c+1)) (ht c+1)).flatMap fun p =>
    let l := bits c p
    ((points c).product (lists l l.length)).map (fun v => (p,v))

def limited (c : Config) (N : Params) :=
  ∀ i, N i ≤ limit c ∧ (ht c < i → N i = 0)

theorem listed {A : Type} {s : List A} {n} {l : List A} (m : l ∈ lists s n) :
    l.length ≤ n ∧ ∀ y ∈ l, y ∈ s := by
  induction n generalizing l with
  | zero =>
    simp only [lists,List.mem_singleton] at m
    simp [m]
  | succ n ih =>
    rw [lists] at m
    rcases List.mem_cons.mp m with rfl|e
    · simp
    obtain ⟨a,p,u⟩ := List.mem_flatMap.mp e
    obtain ⟨t,z,rfl⟩ := List.mem_map.mp u
    obtain ⟨q,k⟩ := ih z
    exact ⟨by simpa using q,fun y m => (List.mem_cons.mp m).elim (fun g => g.symm ▸ p) (k y)⟩

theorem inDomain {r : Raw} {c : Config} (m : r ∈ domain c) :
    limited c (heights r) ∧ point r ∈ points c := by
  obtain ⟨p,a,b⟩ := List.mem_flatMap.mp m
  obtain ⟨⟨u,l⟩,t,rfl⟩ := List.mem_map.mp b
  obtain ⟨e,h⟩ := listed a
  refine ⟨?_,(List.mem_product.mp t).1⟩
  intro i
  change readList p i ≤ _ ∧ (_ → readList p i = _)
  unfold readList
  cases g : p[i]? with
  | none => simp
  | some n =>
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp g
    exact ⟨Nat.le_of_lt_succ (List.mem_range.mp (h _ (List.mem_iff_getElem?.mpr ⟨i,g⟩))),
      fun z => False.elim (by omega)⟩

variable {M U : Type} [TCS178.Sem M] [TCS178.Sem U]
    {B : Limits} {k : ℕ} {α : U → M} {F : Stage B k α}
    {f : M → ℕ} {g : U → ℕ} {c : Config} {T : SupplyTable} {i j n : ℕ}
variable (H : Frame c B f g F) (R : Ready c T f g F)

def represents (B : Limits) (f : M → ℕ) (g : U → ℕ) (r : Raw) (N : Params) (y : U)
    (s : ℕ → Bag M B.h) :=
  heights r = N ∧ point r = g y ∧ records B f N (mask r) s
def genuine (f : M → ℕ) (g : U → ℕ) (F : Stage B k α) (r : Raw) :=
  ∃ y s, Joint F.laws (heights r) y s ∧ point r = g y ∧ records B f (heights r) (mask r) s

include H in
theorem enough {N : Params} (q : limited c N) (y : U) (s : ℕ → Bag M B.h) :
    ∃ r ∈ domain c, represents B f g r N y s := by
  classical
  let p := (List.range (ht c+1)).map N
  have e : readList p = N := by
    funext i
    by_cases w : i ≤ ht c
    · simp [p,readList,show i < ht c+1 by omega]
    · rw [(q i).2 (by omega),readList,List.getElem?_eq_none (by simp [p]; omega)]
      rfl
  have hp : p ∈ lists (List.range (limit c+1)) (ht c+1) := by
    apply lists_ok _ _ _ (by simp [p])
    intro t m
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
    exact List.mem_range.mpr (Nat.lt_succ_of_le (q i).1)
  let useBit := fun z : ℕ × ℕ => ∃ t, B.fits z.1 (N z.1) t ∧
    markTree B f B.h t = z.2 ∧ (s z.1).mem t
  let l := (bits c p).filter (fun z => decide (useBit z))
  have lm : l ∈ lists (bits c p) (bits c p).length :=
    lists_ok _ _ _ (List.length_filter_le _ _) (fun _ m => (List.mem_filter.mp m).1)
  refine ⟨(p,g y,l), List.mem_flatMap.mpr ⟨_,hp,List.mem_map.mpr
    ⟨(g y,l),List.mem_product.mpr ⟨H.all.full _ trivial,lm⟩,rfl⟩⟩,e,rfl,?_⟩
  intro i m t b
  change (i,markTree B f B.h t) ∈ l ↔ _
  have mi : i ∈ low (ht c) := by rw [show ht c = B.h from H.base.height.symm]; exact m
  have h : (i,markTree B f B.h t) ∈ bits c p := by
    refine List.mem_flatMap.mpr ⟨i,mi,?_⟩
    rw [e]
    exact List.mem_map_of_mem ((diagrams_spec H.base m _).full _ b)
  unfold l
  rw [List.mem_filter,decide_eq_true_eq,and_iff_right h]
  constructor
  · rintro ⟨v,d,z,k⟩
    have l : v = t := mark_unique H.base m _ _ _ d b z
    exact l ▸ k
  · exact fun z => ⟨t,b,rfl,z⟩
end DirectTests.Finite
