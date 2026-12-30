import DirectDomains
import DirectBagMachine
open LanguageBase.Generation LanguageBase.Generation.Ordinary
open LanguageBase.Generation.Effective
namespace DirectTests.Finite
open Precision Primrec
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z]
open Direct Direct.Shape Direct.Pool
open Limits
open TCS178
def agreesMask (c : Config) (r : Raw) (P : ℕ → ℕ → Prop) :=
  ∀ j ∈ low (ht c), ∀ t ∈ shapes c j (heights r j), hit (mask r) j t ↔ P j t
def startCode (c : Config) (r : Raw) := agreesMask c r
  (fun _ t => ∃ a ∈ images c, atImage a (point r) c ∧ monoCheck a (ht c) t)
def sameLevel (c : Config) (r v : Raw) :=
  ∀ j < ht c+1, heights r j = heights v j
def raiseLevel (c : Config) (r u : Raw) (i : ℕ) :=
  ∀ j < ht c+1, heights r j = inc (heights u) i j
def byProduct (c : Config) (r u v : Raw) :=
  sameLevel c r u ∧ sameLevel c u v ∧ mulCode c.1 (depth c) (point u) (point v) (point r) ∧
  agreesMask c r (fun i => conv c i (heights u i) (hit (mask u) i) (hit (mask v) i))
def idCode (c : Config) (u : Raw) :=
  mulCode c.1 (depth c) (point u) (point u) (point u) ∧
  ∀ i ∈ low (ht c), ∀ t ∈ shapes c i (heights u i),
    conv c i (heights u i) (hit (mask u) i) (hit (mask u) i) t ↔ hit (mask u) i t

def replaced (c : Config) (r u : Raw) (i : ℕ) (P : ℕ → Prop) :=
  agreesMask c r (fun j t => (j = i ∧ P t) ∨ (j ≠ i ∧ hit (mask u) j t))
def byRaise (c : Config) (T : SupplyTable) (r u : Raw) (i : ℕ) :=
  raiseLevel c r u i ∧ point r = point u ∧
    (replaced c r u i (upCode c (mask u) i (heights u i)) ∨
      (idCode c u ∧ replaced c r u i (enlarge c T (mask u) (point u) i (heights u i))))

variable {M U : Type} [TCS178.Sem M] [TCS178.Sem U]
    {B : Limits} {k : ℕ} {α : U → M} {F : Stage B k α}
    {f : M → ℕ} {g : U → ℕ} {c : Config} {T : SupplyTable} {i j n : ℕ}
variable (H : Frame c B f g F) (R : Ready c T f g F)

variable {r u v : Raw}
theorem sameLevel_iff (a : r ∈ domain c) (b : u ∈ domain c) :
    sameLevel c r u ↔ heights r = heights u := by
  constructor
  · intro e
    funext j
    by_cases l : j < ht c+1
    · exact e _ l
    · rw [((inDomain a).1 j).2 (by omega),((inDomain b).1 j).2 (by omega)]
  · exact fun e j _ => congrFun e j
theorem raiseLevel_iff (a : r ∈ domain c) (b : u ∈ domain c) (l : i < ht c+1) :
    raiseLevel c r u i ↔ heights r = inc (heights u) i := by
  constructor
  · intro e
    funext j
    by_cases g : j < ht c+1
    · exact e _ g
    · rw [((inDomain a).1 j).2 (by omega),inc,put,if_neg (show j ≠ i by omega)]
      exact (((inDomain b).1 j).2 (by omega)).symm
  · exact fun e j _ => congrFun e j

include H
theorem point_mult (m : r ∈ domain c) (a b : U) :
    mulCode c.1 (depth c) (g a) (g b) (point r) ↔ point r = g (a*b) := by
  obtain ⟨z,_,e⟩ := H.all.sound _ (inDomain m).2
  rw [← e,H.mul,H.inj.eq_iff,eq_comm]
theorem agree_iff {P : ℕ → ℕ → Prop} {N : Params} {s : ℕ → Bag M B.h}
    (e : heights r = N) (g₁ : ∀ j ∈ low B.h, describes B f j (N j) (P j) (s j)) :
    agreesMask c r P ↔ records B f N (mask r) s := by
  unfold agreesMask
  rw [e,show ht c = B.h from H.base.height.symm]
  constructor
  · intro b i m t p
    exact (b i m _ ((diagrams_spec H.base m _).full _ p)).trans (g₁ i m t p)
  · intro b i m t p
    obtain ⟨t,h,rfl⟩ := (diagrams_spec H.base m _).sound _ p
    exact (b i m t h).trans (g₁ i m t h).symm

theorem start_iff {y : U} (e : point r = g y) :
    startCode c r ↔ records B f (heights r) (mask r)
      (fun i => (data F.laws).diag y i (heights r i)) := by
  unfold startCode
  rw [e]
  exact agree_iff H rfl (fun _ m => diag_ok H m _ _)

theorem prod_mask {s t : ℕ → Bag M B.h} (e : heights r = heights u)
    (l : heights u = heights v) (p : records B f (heights u) (mask u) s)
    (q : records B f (heights v) (mask v) t) :
    agreesMask c r (fun i => conv c i (heights u i) (hit (mask u) i) (hit (mask v) i)) ↔
      records B f (heights u) (mask r) (Times s t) := by
  rw [← l] at q
  exact agree_iff H e (fun _ m => conv_ok H m (p _ m) (q _ m))

theorem replace_iff {s : ℕ → Bag M B.h} {w : Bag M B.h} {P : ℕ → Prop}
    (e : heights r = inc (heights u) i) (p : records B f (heights u) (mask u) s)
    (q : i ∈ low B.h → describes B f i (heights u i+1) P w) :
    replaced c r u i P ↔ records B f (inc (heights u) i) (mask r) (put s i w) := by
  apply agree_iff H e
  intro j m t h
  by_cases z : j = i
  · subst j
    simp only [put,if_true,inc] at h
    simpa [put] using q m t h
  · simp only [inc,put,if_neg z] at h
    simpa [put,z] using p j m t h

theorem idem_code {s : ℕ → Bag M B.h} {y : U}
    (z : Joint F.laws (heights u) y s) (e : point u = g y)
    (p : records B f (heights u) (mask u) s) :
    idCode c u ↔ Idem y ∧ ∀ j, Idem (s j) := by
  unfold idCode
  rw [e,H.mul]
  exact and_congr Iff.rfl (idem_iff H p z)

theorem lift_code {s : ℕ → Bag M B.h} {y : U} (e : heights r = inc (heights u) i)
    (z : Joint F.laws (heights u) y s) (p : records B f (heights u) (mask u) s) :
    replaced c r u i (upCode c (mask u) i (heights u i)) ↔
      records B f (inc (heights u) i) (mask r)
        (put s i (TCS178.L (data F.laws) (heights u) s i)) :=
  replace_iff H e p (fun m => up_ok H m (p i m) (fun t h => (true_label _ z _ t h).1))

include R in
theorem grow_code {s : ℕ → Bag M B.h} {y : U} (m : r ∈ domain c)
    (e : heights r = inc (heights u) i) (z : Joint F.laws (heights u) y s)
    (v : point u = g y) (p : records B f (heights u) (mask u) s) :
    replaced c r u i (enlarge c T (mask u) (point u) i (heights u i)) ↔
      records B f (inc (heights u) i) (mask r)
        (put s i (G (data F.laws) (heights u) y s i)) := by
  have d := ((inDomain m).1 i).1
  rw [e,inc,put,if_pos rfl] at d
  rw [v]
  exact replace_iff H e p (fun g => enlarge_ok H R g p z d)
end DirectTests.Finite
