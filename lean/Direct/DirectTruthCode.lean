import DirectSupport
open LanguageBase.Generation LanguageBase.Generation.Ordinary
open LanguageBase.Generation.Effective
namespace DirectTests.Finite
open Precision Primrec
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z]
open Direct Direct.Shape Direct.Pool
open Limits

abbrev Config := Input × ℕ × List ℕ × List ℕ × ℕ
abbrev SupplyTable := List (ℕ × ℕ × ℕ)
def ht (c : Config) := c.1.2.1
def depth (c : Config) := c.2.1
def images (c : Config) := c.2.2.1
def points (c : Config) := c.2.2.2.1
def limit (c : Config) := c.2.2.2.2
def orderCode (c : Config) (i p q : ℕ) :=
  test c.1.1 i (depth c - 1) (decodeWord p) (decodeWord q)
def atImage (a b : ℕ) (c : Config) := equiv c.1 0 (decodeWord a) (decodeWord b)
def realStep (c : Config) (T : SupplyTable) (i : ℕ) (p : List (ℕ × ℕ)) (w : ℕ × ℕ) :=
  ∃ y ∈ points c, orderCode c i w.1 y ∧
    (∀ l ∈ roots w.2, ∃ z ∈ points c, orderCode c i y z ∧ orderCode c i z y ∧ (i,z,l) ∈ T) ∧
    ∀ t ∈ sons w.2, (y,t) ∈ p
noncomputable def realList (c : Config) (T : SupplyTable) (i t : ℕ) :=
  rounds ((points c).product (List.range (t+1))) (realStep c T i)
def realCode (c : Config) (T : SupplyTable) (i u t : ℕ) :=
  (u,t) ∈ realList c T i t (t+1)

variable {M U : Type} [TCS178.Sem M] [TCS178.Sem U]
    {B : Limits} {k : ℕ} {α : U → M} {F : Stage B k α}
    {f : M → ℕ} {g : U → ℕ} {c : Config} {T : SupplyTable} {i j n : ℕ}

structure Frame (c : Config) (B : Limits) {M U : Type} [TCS178.Sem M] [TCS178.Sem U]
    {k : ℕ} {α : U → M} (f : M → ℕ) (g : U → ℕ) (F : Stage B k α) : Prop where
  base : AlphabetData B c.1 M f (images c)
  precision : depth c = k
  inj : Function.Injective g
  all : Lists (fun _ => True) g (points c)
  order : ∀ i ∈ low B.h, ∀ a b, orderCode c i (g a) (g b) ↔ (F.V i).le k a b
  image : ∀ a b, atImage (f a) (g b) c ↔ a = α b
  sameImage : ∀ a b, atImage (g a) (g b) c ↔ α a = α b
  mul : ∀ a b z, mulCode c.1 (depth c) (g a) (g b) (g z) ↔ a*b = z

def Ready (c : Config) (T : SupplyTable) (f : M → ℕ) (g : U → ℕ) (F : Stage B k α) :=
  ∀ i ∈ low B.h, ∀ a, B.legal B.h i (limit c) a → ∀ y,
    (i,g y,stamp B f B.h a) ∈ T ↔ (F.V i).sup k y a
variable (H : Frame c B f g F) (R : Ready c T f g F)
include H R
theorem real_spec (m : i ∈ low B.h) (u : U) (t : Dia M)
    (p : t.All (Every (B.legal B.h i (limit c)))) (b r : ℕ)
    (size : markTree B f B.h t ≤ b) (time : markTree B f B.h t < r) :
    (g u,markTree B f B.h t) ∈ realList c T i b r ↔ (F.V i).Real k u t := by
  induction r generalizing u t with
  | zero => omega
  | succ r ih =>
    have mem : (g u,markTree B f B.h t) ∈ (points c).product (List.range (b+1)) :=
      List.mem_product.mpr ⟨H.all.full _ trivial,List.mem_range.mpr (by omega)⟩
    unfold realList
    rw [next_round mem]
    cases t with
    | node a l =>
      rw [Rose.All] at p
      have sub (y : U) (v) (e : v ∈ l) :
          (g y,markTree B f B.h v) ∈ realList c T i b r ↔ (F.V i).Real k y v := by
        have z : markTree B f B.h v < markTree B f B.h (.node a l) := son_lt e
        exact ih y v (p.2 v e) (by omega) (by omega)
      simp only [realStep,markTree,root_eq,sons_eq,List.forall_mem_map,View.Real]
      constructor
      · rintro ⟨v,d,h,s,w⟩
        obtain ⟨y,_,rfl⟩ := H.all.sound _ d
        refine ⟨y,(H.order i m u y).mp h,?_,fun t e => (sub y _ e).mp (w _ e)⟩
        intro a e
        obtain ⟨z,q,h₁,h₂,j⟩ := s a e
        obtain ⟨v,_,rfl⟩ := H.all.sound _ q
        exact ⟨v,⟨(H.order i m _ _).mp h₁,(H.order i m _ _).mp h₂⟩,(R i m a (p.1 a e) v).mp j⟩
      · rintro ⟨y,h,s,w⟩
        refine ⟨_,H.all.full y trivial,(H.order i m u y).mpr h,?_,
          fun t e => (sub y _ e).mpr (w _ e)⟩
        intro a e
        obtain ⟨v,⟨h₁,h₂⟩,j⟩ := s a e
        exact ⟨_,H.all.full v trivial,(H.order i m _ _).mpr h₁,
          (H.order i m _ _).mpr h₂,(R i m a (p.1 a e) v).mpr j⟩

theorem real_iff (m : i ∈ low B.h) (u : U) {t} (p : B.fits i n t) (d : n ≤ limit c) :
    realCode c T i (g u) (markTree B f B.h t) ↔ (F.V i).Real k u t :=
  real_spec H R m u t (all_imp _ p.2 (fun _ q _ e => widen d (q.2 _ e))) _ _ le_rfl
    (Nat.lt_succ_self _)
end DirectTests.Finite
