import DirectTruthMachine
open LanguageBase.Generation LanguageBase.Generation.Ordinary
open LanguageBase.Generation.Effective
namespace DirectTests.Finite
open Precision Primrec
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z]
open Direct Direct.Shape Direct.Pool
open Limits

def shapes (c : Config) (i n : ℕ) := names (ht c) (images c) i n
abbrev LabelCode := List (ℕ × ℕ)
def hit (l : LabelCode) (i t : ℕ) := (i,t) ∈ l
def conv (c : Config) (i n : ℕ) (p q : ℕ → Prop) (t : ℕ) :=
  ∃ a ∈ shapes c i n, ∃ b ∈ shapes c i n, prodTest c.1 a b t ∧ p a ∧ q b
def upCode (c : Config) (l : LabelCode) (i n t : ℕ) :=
  ∃ a ∈ shapes c i n, hit l i a ∧ mapTest (Finite.ht c) n t a
def enlarge (c : Config) (T : SupplyTable) (l : LabelCode) (x i n : ℕ) :=
  let p := upCode c l i n
  conv c i (n+1) (conv c i (n+1) p (realCode c T i x)) p

variable {M U : Type} [TCS178.Sem M] [TCS178.Sem U]
    {B : Limits} {k : ℕ} {α : U → M} {F : Stage B k α}
    {f : M → ℕ} {g : U → ℕ} {c : Config} {T : SupplyTable} {i j n : ℕ}
variable (H : Frame c B f g F) (R : Ready c T f g F)

def describes (B : Limits) (f : M → ℕ) (i n : ℕ) (p : ℕ → Prop) (s : Bag M B.h) :=
  ∀ t, B.fits i n t → (p (markTree B f B.h t) ↔ s.mem t)
def records (B : Limits) (f : M → ℕ) (N : Params) (l : LabelCode) (s : ℕ → Bag M B.h) :=
  ∀ i ∈ low B.h, describes B f i (N i) (hit l i) (s i)
variable {l : LabelCode} {a b : Bag M B.h} {p q : ℕ → Prop}

include H in
theorem conv_ok (m : i ∈ low B.h)
    (u : describes B f i n p a) (v : describes B f i n q b) :
    describes B f i n (conv c i n p q) (a*b) := by
  intro t ht
  have D := diagrams_spec H.base m n
  have mul {s r} (e : B.fits i n s) (d : B.fits i n r) :=
    prod_iff H.base.mul H.base.height (fits_actual m e) (fits_actual m d) (fits_actual m ht)
  constructor
  · rintro ⟨_,y,_,z,r,g,h⟩
    obtain ⟨s,e,rfl⟩ := D.sound _ y
    obtain ⟨w,d,rfl⟩ := D.sound _ z
    exact ⟨s,w,(mul e d).mp r,(u s e).mp g,(v w d).mp h⟩
  · rintro ⟨s,w,r,g,h⟩
    obtain ⟨e,d⟩ := B.shape i n r
    have hs := e.mpr ht
    have hw := d.mpr ht
    exact ⟨_,D.full _ hs,_,D.full _ hw,(mul hs hw).mpr r,(u s hs).mpr g,(v w hw).mpr h⟩

include H in
theorem up_ok (m : i ∈ low B.h) (u : describes B f i n (hit l i) a)
    (bd : ∀ t, a.mem t → B.fits i n t) :
    describes B f i (n+1) (upCode c l i n) (Bag.lift (B.fits i (n+1)) n a) := by
  intro t ht
  have D := diagrams_spec H.base m n
  have j {w} (hw : B.fits i n w) :
      mapTest (Finite.ht c) n (markTree B f B.h t) (markTree B f B.h w) ↔ into B.h (min · n) t w := by
    rw [show Finite.ht c = B.h from H.base.height.symm]
    exact map_iff H.base.inj (fits_actual m ht) (fits_actual m hw) _
  constructor
  · rintro ⟨_,y,g,h⟩
    obtain ⟨s,e,rfl⟩ := D.sound _ y
    exact ⟨ht,s,(u s e).mp g,(j e).mp h⟩
  · rintro ⟨_,s,g,h⟩
    exact ⟨_,D.full s (bd s g),(u s (bd s g)).mpr g,(j (bd s g)).mpr h⟩

include H in
theorem diag_ok (m : i ∈ low B.h) (y : U) (n : ℕ) :
    describes B f i n (fun t => ∃ s ∈ images c, atImage s (g y) c ∧ monoCheck s (ht c) t)
      ((data F.laws).diag y i n) := by
  intro t ht
  rw [show Finite.ht c = B.h from H.base.height.symm]
  have l := mono_iff H.base.inj (α y) (fits_actual m ht)
  constructor
  · rintro ⟨_,p,e,z⟩
    obtain ⟨s,_,rfl⟩ := H.base.all.sound _ p
    rw [(H.image _ _).mp e] at z
    exact ⟨ht,l.mp z⟩
  · rintro ⟨_,h⟩
    exact ⟨_,H.base.all.full (α y) trivial,(H.image _ _).mpr rfl,l.mpr h⟩

variable {N : Params} {s : ℕ → Bag M B.h} {y : U}
include H R in
theorem enlarge_ok (m : i ∈ low B.h) (u : records B f N l s) (g₁ : Joint F.laws N y s)
    (d : N i+1 ≤ limit c) :
    describes B f i (N i+1) (enlarge c T l (g y) i (N i)) (TCS178.G (data F.laws) N y s i) := by
  have lift := up_ok H m (u i m) (fun t r => (true_label _ g₁ i t r).1)
  have truth : describes B f i (N i+1) (realCode c T i (g y))
      ((data F.laws).truth y i (N i+1)) := by
    intro t h
    exact (real_iff H R m y h d).trans (and_iff_right h).symm
  exact conv_ok H m (conv_ok H m lift truth) lift

include H in
theorem idem_iff (u : records B f N l s) (g₁ : Joint F.laws N y s) :
    (∀ i ∈ low (ht c), ∀ t ∈ shapes c i (N i),
      conv c i (N i) (hit l i) (hit l i) t ↔ hit l i t) ↔ ∀ i, TCS178.Idem (s i) := by
  rw [show ht c = B.h from H.base.height.symm]
  have eq (i) (m : i ∈ low B.h) (t) (p : B.fits i (N i) t) :=
    conv_ok H m (u i m) (u i m) t p
  constructor
  · intro z i
    apply Bag.ext
    intro t
    by_cases e : B.fits i (N i) t
    · have m : i ∈ low B.h := by
        by_contra h
        have zero : B.alphabet i (N i) = 0 := by
          rw [low_mem] at h
          by_cases g : i = 0
          · rw [g,H.base.count.atZero]
          · exact H.base.count.void _ (by omega) _
        obtain ⟨size,r⟩ := e
        cases t
        rw [Rose.All] at r
        rw [slots,cap,zero,Nat.mul_zero] at size
        omega
      exact (eq i m t e).symm.trans ((z i m _ ((diagrams_spec H.base m _).full t e)).trans (u i m t e))
    · constructor
      · rintro ⟨a,b,p,g,_⟩
        exact False.elim (e ((B.shape _ _ p).1.mp (true_label _ g₁ i a g).1))
      · exact fun g => False.elim (e (true_label _ g₁ i t g).1)
  · intro z i m t p
    obtain ⟨w,r,rfl⟩ := (diagrams_spec H.base m (N i)).sound _ p
    exact (eq i m w r).trans (by rw [show s i*s i = s i from z i];exact (u i m w r).symm)
end DirectTests.Finite
