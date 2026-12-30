import DirectStabilize
namespace Direct.Limits
set_option autoImplicit false
open TCS178 TCS178.OrdSem
variable {M X : Type} {B : Limits} {k r j : Nat} {n : Params}

/-- All coordinates except j, with their true parameter bounds. -/
structure Old (B : Limits) (M : Type) (n : Params) (j : Nat) where
  get : (i : Nat) → i ≠ j → Slice B M i (n i)

def old (B : Limits) (n : Params) (j : Nat) (b : Nat → Bag M B.h) : Old B M n j :=
  ⟨fun i _ => B.restrict i (n i) (b i)⟩

namespace Old
theorem ext {x y : Old B M n j} (e : ∀ i h, x.get i h = y.get i h) : x = y := by
  cases x; cases y
  exact congrArg Old.mk (funext (fun _ => funext (fun _ => e _ _)))

theorem finite (p : B.Exact M) {values : List M} (all : ∀ s, s ∈ values) :
    ∃ l : List (Old B M n j), ∀ x, x ∈ l := by
  let empty : Bag M B.h := ⟨fun _ => False⟩
  let F := Pool.functions empty (fun i => Pool.bags B values i (n i)) (List.range (B.h+1))
  refine ⟨F.map (B.old n j),?_⟩
  intro x
  let line := fun i => if h : i ≠ j then (x.get i h).bag else empty
  have valid (i t) (u : (line i).mem t) : B.fits i (n i) t := by
    unfold line at u
    split at u
    next e => exact (x.get _ e).fit _ u
    next => contradiction
  refine List.mem_map.mpr ⟨line,?_,ext (fun i h => ?_)⟩
  · apply Pool.functions_ok _ _ _ _ List.nodup_range (fun i _ => Pool.bags_ok all _ _ _ (valid i))
    intro i m
    have hi := Nat.le_of_not_lt (fun l => m (List.mem_range.mpr l))
    apply Bag.ext
    intro t
    refine ⟨fun a => ?_,False.elim⟩
    obtain ⟨sz,z⟩ := valid i t a
    cases t
    rw [Rose.All] at z
    rw [Shape.slots,cap,p.void _ hi,Nat.mul_zero] at sz
    exact False.elim (by omega)
  · change B.restrict _ _ (line i) = _
    rw [show line i = (x.get i h).bag from dif_pos h]
    exact Slice.same _

variable [Sem M]
instance : OrdSem (Old B M n j) where
  mul a b := ⟨fun i h => a.get i h * b.get i h⟩
  le a b := ∀ i h, a.get i h ≤ b.get i h
  assoc _ _ _ := ext (fun _ _ => Sem.assoc _ _ _)
  refl _ _ _ := refl _
  trans a b _ _ := trans (a _ _) (b _ _)
  anti a b := ext (fun _ _ => anti (a _ _) (b _ _))
  mono a b _ _ := mono (a _ _) (b _ _)

theorem mul (f g : Nat → Bag M B.h) :
    B.old n j (Times f g) = B.old n j f * B.old n j g :=
  ext (fun _ _ => Slice.mul _ _)

theorem power (f : Nat → Bag M B.h) (t : Nat) :
    B.old n j (fun i => pp (f i) t) = pp (B.old n j f) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change B.old n j (Times (fun i => pp (f i) t) f) = _
    rw [mul,ih,pp]

def unit (E : UnitInfo M) : UnitInfo (Old B M n j) where
  one := ⟨fun i _ => ⟨B.diag i (n i) E.one,fun _ f => f.1⟩⟩
  left x := ext (fun i h => Slice.ext (B.units E i _ _ (x.get i h).fit).2)
  right x := ext (fun i h => Slice.ext (B.units E i _ _ (x.get i h).fit).1)
end Old

namespace Stage
variable [Sem M] [Sem X] {α : X → M} (S : B.Stage k α)
def Seen (n : Params) (j r : Nat) (x : X) (y : Old B M n j) (g : Slice B M j r) :=
  ∃ f, Joint S.laws n x f ∧ B.old n j f = y ∧ B.restrict j r (f j) = g

theorem idempotentPreimage {x y g} (fin : Periodic (data S.laws))
    (h : S.Seen n j r x y g) (ix : Idem x) (iy : Idem y) (ig : Idem g) :
    ∃ f, Joint S.laws n x f ∧ B.old n j f = y ∧ B.restrict j r (f j) = g ∧ ∀ i, Idem (f i) := by
  obtain ⟨f,jf,rfl,rfl⟩ := h
  obtain ⟨m,id⟩ := fin jf
  have jp := TCS178.jointPower jf m
  rw [ppIdem ix] at jp
  exact ⟨_,jp,(Old.power f m).trans (ppIdem iy m), (Slice.power _ m).trans (ppIdem ig m),id⟩

theorem expandSeen (p : B.Exact M) (E : UnitInfo M)
    (fin : Periodic (data S.laws)) (hj : j ∈ low B.h) (room : r+2^B.diagrams j r ≤ n j)
    {x y g} (h : S.Seen n j r x y g) (ix : Idem x) (iy : Idem y) (ig : Idem g) :
    S.Seen n j r x y (g * B.demand S.V k j r x * g) := by
  obtain ⟨f,jf,old,obs,id⟩ := S.idempotentPreimage fin h ix iy ig
  obtain ⟨a,ja,s,q⟩ := stationary p E fin jf ix id hj room
  exact ⟨a,ja,(Old.ext (fun i u => congrArg (B.restrict _ _) (s i u))).trans old,
    by rw [q,obs]⟩

noncomputable def target (p : B.Exact M) (E : UnitInfo M)
    {values : List M} (all : ∀ s, s ∈ values) (fin : Periodic (data S.laws))
    (hj : j ∈ low B.h) (room : r+2^B.diagrams j r ≤ n j) :
    Target X (Old B M n j) (Slice B M j r) where
  V := S.Seen n j r
  Q := B.demand S.V k j r
  oldPool := Classical.choose (Old.finite p all)
  oldAll := Classical.choose_spec (Old.finite p all)
  pool := (Classical.choose (Slice.pool p hj E)).pool
  all := (Classical.choose (Slice.pool p hj E)).complete
  mul := by
    rintro _ _ _ _ _ _ ⟨f,jf,rfl,rfl⟩ ⟨g,jg,rfl,rfl⟩
    exact ⟨_,.prod jf jg,Old.mul f g,Slice.mul _ _⟩
  sound := by
    rintro _ _ _ ⟨f,jf,_,rfl⟩ t ⟨ft,mt⟩
    exact ⟨ft,(true_label _ jf _ _ mt).2⟩
  expand := S.expandSeen p E fin hj room
#print axioms expandSeen
end Stage
end Direct.Limits
