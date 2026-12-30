import DirectOneTree
open LanguageBase.Generation LanguageBase.Generation.Ordinary
open LanguageBase.Generation.Effective
namespace DirectTests.Finite
open Precision Primrec
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z]
open Direct Direct.Shape Direct.Pool
open Limits
open Tower
def validOld (c : Config) (j : ℕ) (N : Params) (r : Raw) :=
  ∀ i < ht c+1, (j < i → heights r i ≤ N i) ∧ (i ≤ j → heights r i = 0)
def extendsTo (c : Config) (j : ℕ) (N : Params) (r s : Raw) :=
  ∀ i < ht c+1, heights s i = fill j (heights r) N i
def copyOld (c : Config) (j : ℕ) (r s : Raw) :=
  ∀ i ∈ above (ht c) j, ∀ t ∈ shapes c i (heights r i), hit (mask r) i t → hit (mask s) i t
def checkAt (c d : Config) (j : ℕ) (N : Params) :=
  ∀ r ∈ jobs c, validOld c j N r →
    ∃ s ∈ jobs d, extendsTo c j N r s ∧ atImage (point s) (point r) c ∧ copyOld c j r s ∧
      ∀ i ∈ low j, oneTree c i (point r) (mask s)

variable {M U : Type} [TCS178.Sem M] [TCS178.Sem U]
    {B : Limits} {k : ℕ} {α : U → M} {F : Stage B k α}
    {f : M → ℕ} {g : U → ℕ} {c : Config} {T : SupplyTable} {i j n : ℕ}
variable (H : Frame c B f g F) (R : Ready c T f g F)

variable {W : Type} [TCS178.Sem W] {l : ℕ} {β' : W → M} {G : Stage B l β'}
    {g' : W → ℕ} {d : Config} {D : ℕ → U → Dia M} {N : Params}

def rowCondition (F : Stage B k α) (G : Stage B l β') (j : ℕ) (N : Params)
    (D : ℕ → U → Dia M) :=
  ∀ n ∈ parameters B.h j N, ∀ u s, Joint F.laws n u s →
    ∃ v t, Joint G.laws (fill j n N) v t ∧ β' v = α u ∧
      (∀ i ∈ above B.h j, ∀ a, (s i).mem a → (t i).mem a) ∧
      ∀ i ∈ low j, (t i).mem (D i u)

structure Link (c d : Config) (f : M → ℕ) (g : U → ℕ) (g' : W → ℕ)
    (F : Stage B k α) (G : Stage B l β') (j : ℕ) (N : Params) (D : ℕ → U → Dia M) : Prop where
  src : Frame c B f g F
  dst : Frame d B f g' G
  sr : Ready c (supplyCode c (ht c)) f g F
  dr : Ready d (supplyCode d (ht d)) f g' G
  cross : ∀ v u, atImage (g' v) (g u) c ↔ β' v = α u
  height : j ∈ low B.h
  bounded : ∀ i ≤ B.h, N i ≤ limit c
  equal : limit c = limit d
  space : ∀ i ∈ low j, radius c ≤ N i
  trees : ∀ i ∈ low j, ∀ u, peak B F i u (radius c) (D i u)

variable (A : Link c d f g g' F G j N D) {r s : Raw}
include A
theorem old_iff (a : r ∈ domain c) :
    validOld c j N r ↔ heights r ∈ parameters B.h j N := by
  rw [params_iff,validOld,height_eq A.src]
  constructor
  · intro q i
    split
    next h =>
      obtain ⟨l,v⟩ := mem_above.mp h
      exact (q i (by omega)).1 l
    next h =>
      by_cases l : i ≤ B.h
      · exact (q i (by omega)).2 (by rw [mem_above] at h;omega)
      · exact ((inDomain a).1 i).2 (by rw [height_eq A.src];omega)
  · intro p i m
    exact ⟨fun h => (if_pos (mem_above.mpr ⟨h,by omega⟩)).mp (p i),
      fun h => (if_neg (fun e => Nat.not_lt.mpr h (mem_above.mp e).1)).mp (p i)⟩

theorem fill_iff (a : r ∈ domain c) (b : s ∈ domain d) :
    extendsTo c j N r s ↔ heights s = fill j (heights r) N := by
  constructor
  · intro e
    funext i
    by_cases m : i < ht c+1
    · exact e i m
    have hc := height_eq A.src
    have hd := height_eq A.dst
    have hj := (low_mem.mp A.height).2
    rw [fill,if_neg (show ¬ i ≤ j by omega),((inDomain a).1 i).2 (by omega),
      ((inDomain b).1 i).2 (by omega)]
  · exact fun e i _ => congrFun e i

theorem limits_ok {a} (p : a ∈ parameters B.h j N) :
    limited c a ∧ limited d (fill j a N) := by
  have oh := (low_mem.mp A.height).2
  have z (i) : a i ≤ limit c ∧ (B.h < i → a i = 0) := by
    have v := params_iff.mp p i
    split at v
    next m =>
      have e := (mem_above.mp m).2
      exact ⟨v.trans (A.bounded i e),fun _ => by omega⟩
    next => exact ⟨by omega,fun _ => v⟩
  refine ⟨fun i => by rw [height_eq A.src];exact z i,fun i => ?_⟩
  rw [height_eq A.dst,← A.equal,fill]
  split
  · exact ⟨A.bounded i (by omega),fun _ => by omega⟩
  · exact z i

theorem copy_iff {y : U} {u v : ℕ → Bag M B.h} (h : Joint F.laws (heights r) y u)
    (p : records B f (heights r) (mask r) u) (q : records B f (fill j (heights r) N) (mask s) v) :
    copyOld c j r s ↔ ∀ i ∈ above B.h j, ∀ a, (u i).mem a → (v i).mem a := by
  rw [copyOld,height_eq A.src]
  have r' (i) (m : i ∈ above B.h j) : i ∈ low B.h := by
    rw [mem_above] at m; rw [low_mem];omega
  have eq (i) (m : i ∈ above B.h j) :
      describes B f i (heights r i) (hit (mask s) i) (v i) := by
    have e := q i (r' i m)
    rw [fill,if_neg (Nat.not_le.mpr (mem_above.mp m).1)] at e
    exact e
  constructor
  · intro b i m t a
    have z := (true_label _ h i t a).1
    exact (eq i m t z).mp (b _ m _ ((diagrams_spec A.src.base (r' i m) _).full _ z)
      ((p i (r' i m) t z).mpr a))
  · intro b i m t a
    obtain ⟨w,z,rfl⟩ := (diagrams_spec A.src.base (r' i m) (heights r i)).sound _ a
    exact fun e => (eq i m w z).mpr (b i m w ((p i (r' i m) w z).mp e))

theorem new_iff {n : Params} {y : W} {v : ℕ → Bag M B.h}
    (h : Joint G.laws (fill j n N) y v) (q : records B f (fill j n N) (mask s) v) (u : U) :
    (∀ i ∈ low j, oneTree c i (g u) (mask s)) ↔ ∀ i ∈ low j, (v i).mem (D i u) := by
  apply forall_congr'
  intro i
  apply forall_congr'
  intro m
  obtain ⟨lo,hi⟩ := low_mem.mp m
  have top := Nat.le_trans hi (low_mem.mp A.height).2
  have z := G.jointAdm A.dst.base.count.grow h i
  have e := q i (low_mem.mpr ⟨lo,top⟩)
  rw [fill,if_pos hi] at e z
  exact one_iff A.src A.sr (low_mem.mpr ⟨lo,top⟩) u (A.trees i m u)
    ((A.space i m).trans (A.bounded i top)) (A.space i m) e z.1

theorem checkAt_iff : checkAt c d j N ↔ rowCondition F G j N D := by
  constructor
  · intro h n m y u j₁
    obtain ⟨r,a,e,x,q⟩ := enough A.src (limits_ok A m).1 y u
    have k := joint_complete A.src A.sr j₁ a ⟨e,x,q⟩
    subst n
    obtain ⟨s,b,l,f₁,v,w⟩ := h r k ((old_iff A a).mpr m)
    obtain ⟨s₀,z,t,j₂,g₁,p⟩ := joint_sound A.dst A.dr b
    have eq := (fill_iff A a s₀).mp l
    rw [eq] at j₂ p
    rw [x,g₁] at f₁
    rw [x] at w
    exact ⟨z,t,j₂,(A.cross z y).mp f₁,(copy_iff A j₁ q p).mp v,(new_iff A j₂ p y).mp w⟩
  · intro h r b e
    obtain ⟨r₀,y,u,j₁,x,q⟩ := joint_sound A.src A.sr b
    have m := (old_iff A r₀).mp e
    obtain ⟨z,t,j₂,im,k,w⟩ := h _ m y u j₁
    obtain ⟨s,a,l,d₀,p⟩ := enough A.dst (limits_ok A m).2 z t
    refine ⟨s,joint_complete A.dst A.dr j₂ a ⟨l,d₀,p⟩,(fill_iff A r₀ a).mpr l,?_,
      (copy_iff A j₁ q p).mpr k,?_⟩
    · rw [d₀,x]; exact (A.cross _ _).mpr im
    · rw [x]; exact (new_iff A j₂ p y).mpr w
#print axioms checkAt_iff
end DirectTests.Finite
