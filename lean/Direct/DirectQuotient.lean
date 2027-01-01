import DirectAlphabet
namespace Direct.Limits
open Shape
set_option autoImplicit false
structure QuotientData (M W : Type) [TCS178.Sem M] where
  U : Type
  sem : TCS178.Sem U
  ord : @Order U M _ sem
  points : List U
  complete : ∀ x, x ∈ points
  unique : points.Nodup
  eval : W → U
  rep : U → W
  onto : ∀ a, eval (rep a) = a

variable {M W : Type} [TCS178.Sem M] {B : Limits}
instance (Q : QuotientData M W) : TCS178.Sem Q.U := Q.sem

namespace QuotientData
variable (Q : QuotientData M W)
def base (i : Nat) : View Q.U (Letter M) where
  le _ := Q.ord.le i
  sup _ _ _ := True
  refl _ := Q.ord.refl i
  trans _ := Q.ord.trans i
  lower _ _ _ _ _ _ e := e

def level (B : Limits) (k : Nat) : Level B M W k where
  U := Q.U
  sem := Q.sem
  img := Q.ord.img
  eval := Q.eval
  rep := Q.rep
  section_eq := Q.onto
  stage := Stage.model B k Q.ord.img Q.ord.mul Q.base Q.ord.compat
  fixed := Stage.fixedModel B k Q.ord.img Q.ord.mul Q.base Q.ord.compat

theorem agrees (B : Limits) (k i : Nat) :
    ((Q.level B k).stage.V i).le k = Q.ord.le i :=
  congrFun (Stage.order B k Q.ord.img Q.ord.mul Q.base Q.ord.compat B.h i) k
end QuotientData

structure System (M W : Type) [TCS178.Sem M] where
  seq : Nat → QuotientData M W
  values : List M
  all : ∀ x, x ∈ values
  first : M
  image : W → M
  images : ∀ k x, (seq k).ord.img ((seq k).eval x) = image x
  δ : M → Nat
  zero : ∀ k, 1 ≤ k → ∀ x y, (seq k).ord.le 0 x y ↔
      δ ((seq k).ord.img x) = δ ((seq k).ord.img y)
  proj : ∀ k m, (seq m).U → (seq k).U
  comm : ∀ k m, 1 ≤ k → k ≤ m → ∀ w, proj k m ((seq m).eval w) = (seq k).eval w
  mul : ∀ k m, 1 ≤ k → k ≤ m → ∀ x y, proj k m (x*y) = proj k m x * proj k m y
  le : ∀ k m, 1 ≤ k → k ≤ m → ∀ i x y, (seq m).ord.le i x y →
      (seq k).ord.le i (proj k m x) (proj k m y)
  size : ∀ k, 1 ≤ k → k < 2^(seq k).points.length

namespace System
variable (S : System M W) (b : B.Exact M)
theorem preserves (k m) (hk : 1 ≤ k) (l : k ≤ m) (x) :
    (S.seq k).ord.img (S.proj k m x) = (S.seq m).ord.img x := by
  have t := S.comm k m hk l ((S.seq m).rep x)
  rw [(S.seq m).onto] at t
  rw [t,S.images,← S.images m,(S.seq m).onto]

def r (k : Nat) := 2^(S.seq k).points.length

noncomputable def levels : Levels B M W where
  seq k := (S.seq k).level B k
  points k := (S.seq k).points
  allPoints k := (S.seq k).complete
  image := S.image
  img := S.images
  forget := S.proj
  tower k m hk l :=
    Stage.projectModel S.all (fun i n g => b.void i g n)
      (S.seq m).ord.img (S.seq k).ord.img (S.seq m).ord.mul (S.seq k).ord.mul
      (S.seq m).base (S.seq k).base (S.seq m).ord.compat (S.seq k).ord.compat
      l (S.mul k m hk l) (S.preserves k m hk l) (S.le k m hk l)
  comm := S.comm
  values := S.values
  all := S.all
  unused i n h := b.void i h n
  growing := b.grow
  positive := b.nonzero S.first
  r := S.r
  θ k := B.theta (S.r k)
  big k hk := ⟨S.size k hk,Nat.le_add_right _ _⟩
  space k _ := b.space ((S.seq k).level B k).stage (S.seq k).points (S.seq k).complete

theorem view_le (i k) (x y : W) :
    ((S.levels b).view i).le k x y ↔
      (S.seq k).ord.le i ((S.seq k).eval x) ((S.seq k).eval y) := by
  change (((S.seq k).level B k).stage.V i).le k _ _ ↔ _
  rw [(S.seq k).agrees]; rfl

theorem reversal : (S.levels b).Reversal S.δ := by
  intro k hk j m x y h
  have e := (S.view_le b j k x y).mp h
  constructor
  · change S.δ (S.image y) = S.δ (S.image x)
    rw [← S.images k,← S.images k]
    exact (S.zero _ hk _ _).mp ((S.seq k).ord.lower _ _ _ _ (low_mem.mp m).1 e)
  · intro i g
    have j0 := (low_mem.mp m).1
    have up := (low_mem.mp g).2
    exact (S.view_le b i k y x).mpr ((S.seq k).ord.lower i j _ _ (by omega) e)

theorem output (k) (hk : 1 ≤ k) (depth : B.h ≤ (S.seq k).ord.depth) : (S.levels b).Output S.δ (S.seq k).ord where
  depth := depth
  finite := ⟨(S.seq k).points,(S.seq k).complete⟩
  images w := ⟨(S.seq k).eval w,S.images _ _⟩
  zero _ _ e := (S.zero k hk _ _).mpr e

end System
end Direct.Limits
