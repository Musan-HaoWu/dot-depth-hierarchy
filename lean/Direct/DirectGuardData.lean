import DirectReading

namespace Direct.Tower
set_option autoImplicit false
variable {X M : Type} {A : Tower X (Letter M)} {p : Params}
abbrev Family (M : Type) := Labels (Letter M)

def Sized (h : Nat) (N : Params) (t : Concrete M) :=
  t.All (fun v => v.grade ≤ h ∧ ∀ j ∈ above h v.grade, v.n j ≤ N j)

def Child (f : Family M) (i : Nat) (t : Concrete M) :=
  t.root.grade = i ∧ ∃ d, f i d ∧ Read t d

def restrictN (h q : Nat) (n : Params) : Params :=
  fun i => if i ∈ above h q then n i else 0

def Rooted (h : Nat) (s : M) (n : Params) (f : Family M) (q : Nat) (t : Concrete M) :=
  t.root.grade = q ∧ t.root.image = s ∧ (∀ i, restrictN h q n i ≤ t.root.n i) ∧
    ∀ u ∈ t.sons, u.root.grade ∈ low h ∧ q ≤ u.root.grade ∧ Child f u.root.grade u

/-- The guard letter lists the members of the old labels. It is chosen
once for the old joint element, independently of the guard's children. -/
def Listed (A : Tower X (Letter M)) (p : Params) (R : A.Reading (A.bounds p))
    (x : X) (f : Family M) (n : Params) (q : Nat) :=
  ∃ l, R.allowed q l ∧ (A.V q).sup (A.bounds p 1) x l ∧
    l.image = R.decode (A.α x) ∧ l.params = restrictN A.h q n ∧
      ∀ i ∈ above A.h q, ∀ d, f i d → d ∈ l.req i

end Direct.Tower
