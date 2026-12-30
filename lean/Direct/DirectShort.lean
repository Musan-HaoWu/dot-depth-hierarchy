import DirectRepeat
namespace Direct.Limits
open Shape TCS178
set_option autoImplicit false
variable {M W X : Type} [Sem M] [Sem W] [Sem X] {B : Limits} {k : Nat}

omit [Sem M] [Sem X] in
theorem flat (V : View X (Letter M)) (x : X) (P R : Letter M → Prop)
    (alone : ∀ y, V.le k x y → x = y)
    (step : ∀ l, P l → V.sup k x l → R l)
    (d : Dia M) (fit : d.All (Every P)) (real : V.Real k x d) : d.All (Every R) := by
  cases d with
  | node ls ts =>
    rw [Rose.All] at fit ⊢
    rw [View.Real] at real
    obtain ⟨y,xy,req,cs⟩ := real
    have e := alone y xy
    subst y
    refine ⟨?_,fun t m => flat V x P R alone step t (fit.2 t m) (cs t m)⟩
    intro l p
    obtain ⟨z,xz,g⟩ := req l p
    have f := alone z xz.1
    subst z
    exact step l (fit.1 l p) g
termination_by sizeOf d
decreasing_by
  have lt := List.sizeOf_lt_of_mem m
  simp_wf; subst_vars; try simp only [Rose.node.sizeOf_spec]
  omega

namespace Stage
variable {α : X → M} (D : Stage B k α)

theorem isolated (fix : D.Fixed) (x : X)
    (alone : ∀ j ∈ low B.h, ∀ y, (D.V j).le k x y → x = y)
    (d i) (hi : i ∈ low B.h) (room : B.h < i+d) (n) (t : Dia M)
    (fit : B.fits i n t) (r : (D.V i).Real k x t) :
    t.All (Every (single (α x) d)) := by
  induction d generalizing i n t with
  | zero => have := (low_mem.mp hi).2; omega
  | succ d ih =>
    refine flat (D.V i) x (B.legal B.h i n) _ (alone i hi) ?_ t (all_imp _ fit.2 (fun _ v => v.2)) r
    intro l h p
    obtain ⟨a,tr,_⟩ := (fix i hi n l h x).mp p
    rw [single]
    refine ⟨a,?_⟩
    intro j u m
    have valid : j ∈ above B.h i := by
      by_cases z : j ∈ above B.h i
      · exact z
      rw [(emptyOutside h z).2] at m
      contradiction
    obtain ⟨ij,jh⟩ := mem_above.mp valid
    exact ih j (low_mem.mpr ⟨by omega,jh⟩) (by omega) (l.params j) u
      ((B.nested i n h j).2 u m) (tr j u m)
end Stage

structure Letters (S : System M W) (h : Nat) where
  e : UnitInfo M
  ε : UnitInfo W
  short : W → Prop
  first : short ε.one
  letters : ∀ w, Generated short w
  image : S.image ε.one = e.one
  alone : ∀ k, 1 ≤ k → ∀ i ∈ low h, ∀ w, short w → ∀ y,
    (S.seq k).ord.le i ((S.seq k).eval w) y → (S.seq k).eval w = y

namespace System
variable (S : System M W) (b : B.Exact M)

def alphabet (a : Letters S B.h) : Alphabet S b where
  e := a.e
  ε := a.ε
  short := a.short
  first := a.first
  letters := a.letters
  image := a.image
  diag := by
    intro i hi n k hk w sh d q
    let D := (S.seq k).level B k
    have r := ((S.levels b).same i k n w q.1).mp q.2
    have al (j) (m : j ∈ low B.h) (y) (le : (D.stage.V j).le k (D.eval w) y) :
        D.eval w = y := by
      rw [(S.seq k).agrees B k j] at le
      exact a.alone k hk j m w sh y le
    refine ⟨q.1,?_⟩
    rw [← S.images k]
    have pos := (low_mem.mp hi).1
    exact D.stage.isolated D.fixed (D.eval w) al B.h i hi (by omega) n d q.1 r
end System
#print axioms Stage.isolated
end Direct.Limits
