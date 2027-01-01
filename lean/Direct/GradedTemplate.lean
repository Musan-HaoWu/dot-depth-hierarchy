import GradedBase

/- Slotted trees. A higher-grade entry belongs to a particular slot.
   The order of slots is used for expansion, never for realization. -/
namespace Direct.Graded
set_option autoImplicit false
variable {M X : Type}

inductive Template (M : Type) where
  | node (i : Nat) (slots : List (M × List (Template M))) (kids : List (Template M))

namespace Template

def grade : Template M → Nat | .node i _ _ => i
def slots : Template M → List (M × List (Template M)) | .node _ s _ => s
def kids : Template M → List (Template M) | .node _ _ k => k

theorem kid_smaller {P Q : Template M} (e : Q ∈ P.kids) : sizeOf Q < sizeOf P := by
  cases P with
  | node i s k =>
    have := List.sizeOf_lt_of_mem (show Q ∈ k from e)
    simp only [Template.node.sizeOf_spec]
    omega

theorem entry_smaller {P Q : Template M} {s : M × List (Template M)}
    (e : s ∈ P.slots) (m : Q ∈ s.2) : sizeOf Q < sizeOf P := by
  cases P with
  | node i l k =>
    have a := List.sizeOf_lt_of_mem (show s ∈ l from e)
    have b := List.sizeOf_lt_of_mem m
    cases s
    simp only [Prod.mk.sizeOf_spec] at a
    simp only at b
    simp only [Template.node.sizeOf_spec]
    omega

def WF (P : Template M) (h : Nat) : Prop :=
  1 ≤ P.grade ∧ P.grade ≤ h ∧ P.slots ≠ [] ∧
  (∀ s ∈ P.slots, ∀ q ∈ s.2, P.grade < q.grade ∧ WF q h) ∧
  (∀ q ∈ P.kids, q.grade = P.grade ∧ WF q h)
termination_by sizeOf P
decreasing_by
  · exact entry_smaller ‹_ ∈ P.slots› ‹_ ∈ _›
  · exact kid_smaller ‹_ ∈ P.kids›

inductive Below : Template M → Template M → Prop where
  | self {P} : Below P P
  | dive {P Q R} : R ∈ P.kids → Below Q R → Below Q P

def Reads (P : Template M) : Concrete M → Prop
  | .node v cs => v.grade = P.grade ∧ ∃ Q, Below Q P ∧ ∃ s ∈ Q.slots, v.image = s.1 ∧
      ∀ t ∈ cs, Reads Q t ∨ ∃ R ∈ s.2, Reads R t
end Template

def Frame.Models (F : Frame X M) (x : X) (P : Template M) : Prop :=
  ∃ z, F.le P.grade x z ∧
    (∀ s ∈ P.slots, ∃ y, F.le P.grade z y ∧ F.le P.grade y z ∧ F.img y = s.1 ∧
      ∀ q ∈ s.2, F.Models y q) ∧
    ∀ q ∈ P.kids, F.Models z q
termination_by sizeOf P
decreasing_by
  · exact Template.entry_smaller ‹_ ∈ P.slots› ‹_ ∈ _›
  · exact Template.kid_smaller ‹_ ∈ P.kids›

variable {P Q R : Template M} {h : Nat} {t : Concrete M}

theorem Template.Below.trans (e : Q.Below P) (d : P.Below R) : Q.Below R := by
  induction d with
  | self => exact e
  | dive m _ ih => exact .dive m (ih e)

theorem Template.Below.wf (e : Q.Below P) (p : P.WF h) : Q.grade = P.grade ∧ Q.WF h := by
  induction e with
  | self => exact ⟨rfl,p⟩
  | dive m _ ih =>
    rw [WF] at p
    have d := p.2.2.2.2 _ m
    obtain ⟨g,w⟩ := ih d.2
    exact ⟨g.trans d.1,w⟩

theorem Template.Reads.grade (r : P.Reads t) : t.root.grade = P.grade := by
  cases t
  rw [Reads] at r
  exact r.1

theorem Template.Reads.below (r : Q.Reads t) (e : Q.Below P) (p : P.WF h) :
    P.Reads t := by
  cases t
  rw [Reads] at r ⊢
  obtain ⟨g,R,d,w⟩ := r
  exact ⟨g.trans (e.wf p).1,R,d.trans e,w⟩

theorem Template.Reads.good {P : Template M} {t : Concrete M} (r : P.Reads t) (p : P.WF h) : Good h P.grade t := by
  cases t with
  | node v cs =>
    rw [Reads] at r
    obtain ⟨g,Q,d,s,m,_,children⟩ := r
    obtain ⟨qg,q⟩ := d.wf p
    rw [WF] at p q
    rw [Good]
    refine ⟨g,p.1,p.2.1,?_⟩
    intro t mt
    rcases children t mt with k | ⟨R,a,k⟩
    · have good := Template.Reads.good k (by rwa [WF])
      rw [k.grade,qg]
      rw [qg] at good
      exact ⟨Nat.le_refl _,good⟩
    obtain ⟨lt,wf⟩ := q.2.2.2.1 s m R a
    rw [k.grade,← qg]
    exact ⟨Nat.le_of_lt lt,Template.Reads.good k wf⟩
termination_by sizeOf t
decreasing_by all_goals
  have lt := List.sizeOf_lt_of_mem mt
  simp_wf; subst_vars; try simp only [Rose.node.sizeOf_spec]
  omega

namespace Frame
variable {F : Frame X M} {x y : X}

theorem Models.down (r : F.Models y P) (e : F.le P.grade x y) : F.Models x P := by
  rw [Models] at r ⊢
  obtain ⟨z,a,b⟩ := r
  exact ⟨z,F.trans _ _ _ _ e a,b⟩

theorem Models.below (r : F.Models x P) (e : Q.Below P) (p : P.WF h) : F.Models x Q := by
  induction e with
  | self => exact r
  | dive m _ ih =>
    rw [Models] at r
    rw [Template.WF] at p
    obtain ⟨z,xz,_,cs⟩ := r
    obtain ⟨g,w⟩ := p.2.2.2.2 _ m
    apply ih ((cs _ m).down (by rwa [g])) w

theorem Models.supports {x : X} {P : Template M} {t : Concrete M} (r : F.Models x P) (p : P.WF h) (a : P.Reads t) :
    F.Supports x t := by
  cases t with
  | node v cs =>
    rw [Template.Reads] at a
    obtain ⟨g,Q,d,s,m,col,children⟩ := a
    obtain ⟨qg,q⟩ := d.wf p
    have w := r.below d p
    rw [Models] at w
    obtain ⟨z,xz,slots,kids⟩ := w
    obtain ⟨y,zy,yz,c,entries⟩ := slots s m
    have g' : v.grade = Q.grade := g.trans qg.symm
    have act : F.Models y Q := by
      rw [Models]
      exact ⟨z,yz,slots,kids⟩
    refine ⟨y,?_,?_⟩
    · change F.le v.grade x y
      rw [g']
      exact F.trans _ _ _ _ xz zy
    rw [Real]
    refine ⟨c.trans col.symm,?_⟩
    intro u mu
    rcases children u mu with k | ⟨R,a,k⟩
    · exact Models.supports act q k
    rw [Template.WF] at q
    exact Models.supports (entries R a) (q.2.2.2.1 s m R a).2 k
termination_by sizeOf t
decreasing_by all_goals
  have lt := List.sizeOf_lt_of_mem mu
  simp_wf; subst_vars; try simp only [Rose.node.sizeOf_spec]
  omega

end Frame
end Direct.Graded
