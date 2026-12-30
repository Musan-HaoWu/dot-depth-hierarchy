import DirectRows
namespace Direct
set_option autoImplicit false
open Shape
variable {X Y L : Type}

/-- Only letters occurring on legal source diagrams have to be transported. -/
theorem View.mapReal {S : View X L} {T : View Y L} {m k : Nat} (f : X → Y)
    {P : L → Prop}
    (le : ∀ x y, S.le m x y → T.le k (f x) (f y))
    (sup : ∀ x l, P l → S.sup m x l → T.sup k (f x) l)
    {t : Diagram L} {x} (p : t.All (Every P)) (h : S.Real m x t) : T.Real k (f x) t := by
  cases t with
  | node a ts =>
    rw [Rose.All] at p
    rw [Real] at h ⊢
    obtain ⟨y,xy,slots,cs⟩ := h
    refine ⟨f y,le _ _ xy,?_,fun u hu => mapReal f le sup (p.2 _ hu) (cs _ hu)⟩
    intro l hl
    obtain ⟨z,⟨yz,zy⟩,s⟩ := slots l hl
    exact ⟨f z,⟨le _ _ yz,le _ _ zy⟩,sup z _ (p.1 _ hl) s⟩
termination_by sizeOf t
decreasing_by
  have lt := List.sizeOf_lt_of_mem hu
  simp_wf; subst_vars; try simp only [Rose.node.sizeOf_spec]
  omega

namespace Limits
variable {M W : Type} [TCS178.Sem M] {B : Limits}

/-- A separate finite quotient carrier is allowed at every precision.
Word representatives are used only for comparing different precisions. -/
structure Level (B : Limits) (M W : Type) [TCS178.Sem M] (k : Nat) where
  U : Type
  sem : TCS178.Sem U
  img : U → M
  eval : W → U
  rep : U → W
  section_eq : ∀ x, eval (rep x) = x
  stage : @Stage M U _ sem B k img
  fixed : @Stage.Fixed U M sem _ B k img stage

instance {k} (C : Level B M W k) : TCS178.Sem C.U := C.sem

structure Levels (B : Limits) (M W : Type) [TCS178.Sem M] where
  seq : (k : Nat) → Level B M W k
  image : W → M
  img : ∀ k w, (seq k).img ((seq k).eval w) = image w
  forget : ∀ k m, (seq m).U → (seq k).U
  tower : ∀ k m, 1 ≤ k → k ≤ m →
    Stage.Projection (seq m).stage (seq k).stage (forget k m)
  comm : ∀ k m, 1 ≤ k → k ≤ m → ∀ w, forget k m ((seq m).eval w) = (seq k).eval w
  values : List M
  all : ∀ s, s ∈ values
  unused : ∀ i n, B.h < i → B.alphabet i n = 0
  growing : B.Growing
  positive : ∀ i ∈ low B.h, ∀ n, 1 ≤ B.diagrams i n
  r : Nat → Nat
  θ : Nat → Nat
  big : ∀ k, 1 ≤ k → k < r k ∧ r k ≤ θ k
  space : ∀ k, 1 ≤ k → Space B (seq k).stage.V k (r k)

namespace Levels
variable (D : Levels B M W)
def view (i : Nat) : View W (Letter M) where
  le k x y := ((D.seq k).stage.V i).le k ((D.seq k).eval x) ((D.seq k).eval y)
  sup k x l := Tower.Legal B i l ∧ ((D.seq k).stage.V i).sup k ((D.seq k).eval x) l
  refl k _ := ((D.seq k).stage.V i).refl _ _
  trans k _ _ _ := ((D.seq k).stage.V i).trans _ _ _ _
  lower k m x y hk km e := by
    have h := (D.tower k m hk km).le i _ _ e
    rwa [D.comm k m hk km x,D.comm k m hk km y] at h

theorem lowerSup (i k m) (hk : 1 ≤ k) (km : k ≤ m) (w l) (p : (D.view i).sup m w l) :
    (D.view i).sup k w l := by
  have u := (D.tower k m hk km).sup i _ _ p.2
  rw [D.comm k m hk km] at u
  exact ⟨p.1,u⟩

theorem sameReal (i k n) (x : W) (d : Dia M) (ok : d.All (Every (B.legal B.h i n))) :
    (D.view i).Real k x d ↔ ((D.seq k).stage.V i).Real k ((D.seq k).eval x) d := by
  constructor
  · exact View.transport (S := D.view i) (T := (D.seq k).stage.V i) (m := k) (k := k) (D.seq k).eval (fun _ _ h => h) (fun _ _ h => h.2)
  · intro p
    have eq := (D.seq k).section_eq
    have f := View.mapReal (T := D.view i) (k := k) (D.seq k).rep
      (fun a b h => by
        change ((D.seq k).stage.V i).le k _ _ at h
        change ((D.seq k).stage.V i).le k ((D.seq k).eval _) ((D.seq k).eval _)
        rwa [eq,eq])
      (fun x l g h => by
        refine ⟨⟨n,g⟩,?_⟩
        rwa [eq]) ok p
    apply (D.view i).reanchor _ f
    change ((D.seq k).stage.V i).le k _ ((D.seq k).eval _)
    rw [eq]
    exact ((D.seq k).stage.V i).refl _ _

theorem same (i k n) (x : W) {d : Dia M} (ok : B.fits i n d) :
    (D.view i).Real k x d ↔ ((D.seq k).stage.V i).Real k ((D.seq k).eval x) d :=
  D.sameReal i k n x d (all_imp _ ok.2 (fun _ e => e.2))

theorem viewGood (i k n x) : Universal.Good (frame D.growing i) ((D.view i).Real k x) n := by
  have h := (D.seq k).stage.trueGood D.growing i n ((D.seq k).eval x)
  exact ⟨fun _ _ a b m p => (D.same i k n x a).mpr (h.1 _ _ a b m ((D.same i k n x b).mp p)),
    fun j lt _ _ a b m p => (D.same i k (j+1) x a).mpr
      (h.2 j lt _ _ a b m ((D.same i k j x b).mp p))⟩

theorem base (i k x) (hi : i ∈ low B.h) (hk : 1 ≤ k) :
    ∃ U, Universal.Base (frame D.growing i) ((D.view i).Real k x) (D.r k) U := by
  obtain ⟨U,h⟩ := Stage.base (D.seq k).fixed (D.space k hk) D.growing D.positive
    (D.big k hk).1 i hi ((D.seq k).eval x)
  refine ⟨U,fun n b => (D.same i k n x (h.size _ b)).mpr (h.true_tree n b),
    h.size,fun n b _ f g => h.universal n b _ f ((D.same i k n x f).mp g),h.trunc,?_⟩
  intro n rn d hd
  rw [D.same i k (n+1) x hd, h.lift_eq n rn d hd]
  constructor
  · rintro ⟨u,hu,r,e⟩
    exact ⟨u,hu,(D.same i k n x hu).mpr r,e⟩
  · rintro ⟨u,hu,r,e⟩
    exact ⟨u,hu,(D.same i k n x hu).mp r,e⟩
#print axioms base
end Levels
end Limits
end Direct
