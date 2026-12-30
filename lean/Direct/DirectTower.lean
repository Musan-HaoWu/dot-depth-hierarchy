import DirectMatch
namespace Direct
namespace Universal
set_option autoImplicit false
variable {D : Type}
structure Frame (D : Type) where
  fits : Nat → D → Prop
  cut : Nat → D → D → Prop
  le : D → D → Prop
  mono : ∀ i j d, i ≤ j → fits i d → fits j d
  trans : ∀ a b c, le a b → le b c → le a c
  cut_le : ∀ n a b c, le a b → cut n b c → cut n a c

def Good (F : Frame D) (P : D → Prop) (n : Nat) :=
  (∀ d e, F.fits n d → F.fits n e → F.le d e → P e → P d) ∧
  ∀ m, m < n → ∀ d e, F.fits (m+1) d → F.fits m e → F.cut m d e → P e → P d

structure Base (F : Frame D) (T : D → Prop) (r : Nat) (U : Nat → D) : Prop where
  true_tree : ∀ n, r ≤ n → T (U n)
  size : ∀ n, r ≤ n → F.fits n (U n)
  universal : ∀ n, r ≤ n → ∀ d, F.fits n d → T d → F.le d (U n)
  trunc : ∀ n, r ≤ n → F.cut n (U (n+1)) (U n)
  /-- Lemma 4.12, pointwise form of the truth-set equality. -/
  lift_eq : ∀ n, r ≤ n → ∀ d, F.fits (n+1) d →
    (T d ↔ ∃ e, F.fits n e ∧ T e ∧ F.cut n d e)

variable {F : Frame D} {T : D → Prop} {r : Nat} {U : Nat → D}

theorem finite_test (b : Base F T r U) (P : D → Prop) (n : Nat)
    (valid : Good F P n) (rn : r ≤ n) :
    (∀ d, F.fits n d → T d → P d) ↔ P (U r) := by
  constructor
  · exact fun f => f _ (F.mono _ _ _ rn (b.size r (by omega))) (b.true_tree r (by omega))
  · intro hp
    have step (m : Nat) (lo : r ≤ m) (hi : m ≤ n) : ∀ d, F.fits m d → T d → P d := by
      induction m with
      | zero =>
        have h : r = 0 := by omega
        subst r
        intro d hd td
        exact valid.1 _ _ (F.mono _ _ _ hi hd) (F.mono _ _ _ hi (b.size _ lo)) (b.universal 0 lo d hd td) hp
      | succ m ih =>
        intro d hd td
        by_cases e : r = m+1
        · subst r
          exact valid.1 _ _ (F.mono _ _ _ hi hd) (F.mono _ _ _ hi (b.size _ lo)) (b.universal _ lo _ hd td) hp
        have rm : r ≤ m := by omega
        obtain ⟨e,he,te,cut⟩ := (b.lift_eq m rm d hd).mp td
        exact valid.2 m (by omega) _ _ hd he cut (ih rm (by omega) e he te)
    exact step n rn (by omega)

theorem point_test (b : Base F T r U) (Y : D → Prop) (ad : ∀ n, Good F Y n) :
    (∀ m d, F.fits m d → T d → Y d) ↔ Y (U r) := by
  constructor
  · exact fun f => f r _ (b.size r (by omega)) (b.true_tree r (by omega))
  · intro h m d hm t
    exact (finite_test b Y (max r m) (ad _) (by omega)).mpr h d
      (F.mono m _ _ (by omega) hm) t
#print axioms finite_test
#print axioms point_test
end Universal
open Universal
set_option autoImplicit false
abbrev Params := Nat → Nat
abbrev Diagram (L : Type) := Rose (List L)
abbrev Labels (L : Type) := Nat → Diagram L → Prop
abbrev Grades := List Nat

def Retain {L : Type} (I : Grades) (f g : Labels L) :=
  ∀ i ∈ I, ∀ t, f i t → g i t
def Disj (I J : Grades) := ∀ i ∈ I, i ∉ J

/-- The quotients use word representatives at every precision. A mask names the
non-omitted coordinates, including any explicit zero coordinate. -/
structure Tower (X L : Type) where
  h : Nat
  V : Nat → View X L
  α : X → Nat
  card : Nat
  img : ∀ x, α x < card
  F : Nat → Frame (Diagram L)
  r : Nat → Nat
  θ : Nat → Nat
  large : ∀ p, 1 ≤ p → p < r p ∧ r p ≤ θ p
  U : Nat → Nat → X → Nat → Diagram L
  univ : ∀ i p x, 1 ≤ i → i ≤ h → 1 ≤ p →
    Base (F i) ((V i).Real p x) (r p) (U i p x)
  ad : ∀ i k x n, 1 ≤ i → i ≤ h → 1 ≤ k → Good (F i) ((V i).Real k x) n
  down : ∀ i k m x t, 1 ≤ i → i ≤ h → 1 ≤ k → k ≤ m →
    (V i).Real m x t → (V i).Real k x t
  joint : Nat → Grades → Params → X → Labels L → Prop
  sound : ∀ k I n x f, 1 ≤ k → joint k I n x f → ∀ i ∈ I,
    Good (F i) (f i) (n i) ∧ ∀ t, f i t → (V i).Real k x t
  project : ∀ k m I H n n' x f, 1 ≤ k → k ≤ m → joint m H n' x f →
    (∀ i ∈ I, i ∈ H ∧ n i = n' i) →
    ∃ g, joint k I n x g ∧ Retain I f g

namespace Tower
variable {X L : Type} (A : Tower X L)
abbrev Rate := Params → Nat → Nat → Nat → Nat
def OneAt (rate : Rate) := ∀ (i p k : Nat) (I : Grades) (n : Params), 1 ≤ i → i ≤ A.h →
    1 ≤ p → 1 ≤ k → i ∉ I → A.θ p ≤ n i →
    let q := rate n i p k
    k ≤ q ∧ ∀ m x f, q ≤ m → A.joint m I n x f →
      ∃ g, A.joint k (i::I) n x g ∧ Retain I f g ∧
        ∀ t, (A.F i).fits (A.r p) t → (A.V i).Real m x t → g i t

def One := ∃ rate, A.OneAt rate

/-- The last extension is assigned its input precision first. -/
def visible (I : Grades) (n : Params) : Params := fun j => if j ∈ I then n j else 0

theorem visible_eq (I : Grades) (n : Params) {j : Nat} (h : j ∈ I) :
    visible I n j = n j := if_pos h

/-- At a step only the old grades and the current grade are present.
The one-grade rate omits the current grade when it computes the old mass. -/
def addBound (rate : Rate) (n : Params) (p k : Nat) : Grades → Grades → Nat
  | _, [] => k
  | I, i :: js => rate (visible (i::I) n) i p (addBound rate n p k (i::I) js)

def within (J : Grades) := ∀ i ∈ J, 1 ≤ i ∧ i ≤ A.h
def tree (i p : Nat) (x : X) := A.U i p x (A.r p)
def TreeCovers (J : Grades) (p : Nat) (u : X) (k : Nat) (x : X) :=
  ∀ i ∈ J, (A.V i).Real k x (A.tree i p u)

/-- Coverage is inclusion of the entire theories, including diagrams beyond r. -/
def Covers (J : Grades) (p : Nat) (u : X) (m : Nat) (x : X) :=
  ∀ i ∈ J, ∀ n t, (A.F i).fits n t → (A.V i).Real p u t → (A.V i).Real m x t

section
variable {J : Grades} {p m k : Nat} {x y z : X}
theorem covers_refl : A.Covers J p x p x := fun _ _ _ _ _ h => h
theorem covers_trans (a : A.Covers J p x m y) (b : A.Covers J m y k z) :
    A.Covers J p x k z := fun i hi n d hd t => b i hi n d hd (a i hi n d hd t)
theorem covers_reverse (le : ∀ i ∈ J, (A.V i).le p x y) : A.Covers J p y p x :=
  fun i hi _ _ _ t => (A.V i).reanchor (le i hi) t
end

/-- Lemma 4.13 for a set of grades. -/
theorem covers_iff {J : Grades} {p m : Nat} {u x : X}
    (ok : A.within J) (hp : 1 ≤ p) (hm : 1 ≤ m) :
    A.Covers J p u m x ↔ A.TreeCovers J p u m x := by
  have step i (hi : i ∈ J) := point_test (A.univ i p u (ok i hi).1 (ok i hi).2 hp)
    ((A.V i).Real m x) (fun n => A.ad i m x n (ok i hi).1 (ok i hi).2 hm)
  exact ⟨fun h i hi => (step i hi).mp (h i hi),fun h i hi => (step i hi).mpr (h i hi)⟩

def New (J : Grades) (n : Params) (p : Nat) (u : X) (g : Labels L) :=
  ∀ i ∈ J, ∀ t, (A.F i).fits (n i) t → (A.V i).Real p u t → g i t

/-- Full theory inclusion survives projection of the target point. -/
theorem covers_down {J : Grades} {p m q : Nat} {u x : X}
    (ok : A.within J) (hq : 1 ≤ q) (qm : q ≤ m) (h : A.Covers J p u m x) :
    A.Covers J p u q x := by
  apply A.covers_trans h
  intro i hi a t fit real
  exact A.down i q m x t (ok i hi).1 (ok i hi).2 hq qm real

/-- Lemma 8.1. Thresholds are chosen in reverse order. Every old coordinate
is retained by inclusion, also when the set of new grades is empty. -/
theorem addAt {rate : Rate} (one : A.OneAt rate) (p k : Nat) (I J : Grades) (n : Params)
    (hp : 1 ≤ p) (hk : 1 ≤ k) (ok : A.within J) (uniq : J.Nodup)
    (dj : Disj J I) (bd : ∀ i ∈ J, A.θ p ≤ n i) :
    let q := addBound rate n p k I J
    k ≤ q ∧ ∀ m x f u, q ≤ m → A.joint m I n x f → A.Covers J p u m x →
      ∃ g, A.joint k (J ++ I) n x g ∧ Retain I f g ∧ A.New J n p u g := by
  induction J generalizing I with
  | nil =>
    refine ⟨Nat.le_refl _,?_⟩
    intro m x f u km jf _
    obtain ⟨g,hg,fg⟩ := A.project k m I I n n x f hk km jf (fun i hi => ⟨hi,rfl⟩)
    exact ⟨g,hg,fg,fun i hi => by simp at hi⟩
  | cons i js ih =>
    obtain ⟨lo,hi⟩ := ok i List.mem_cons_self
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp uniq
    let w := addBound rate n p k (i::I) js
    obtain ⟨kw,tail⟩ := ih (i::I) (fun j h => ok _ (List.mem_cons_of_mem _ h)) nd
      (by
        intro j jm m
        rcases List.mem_cons.mp m with e|m
        · subst j; exact ne jm
        · exact dj j (List.mem_cons_of_mem _ jm) m)
      (fun j h => bd _ (List.mem_cons_of_mem _ h))
    have hw := Nat.le_trans hk kw
    have bn := bd i List.mem_cons_self
    let current := visible (i::I) n
    have same (j) (h : j ∈ i::I) : current j = n j := visible_eq _ _ h
    obtain ⟨wq,step⟩ := one i p w I current lo hi hp hw (dj i List.mem_cons_self)
      (by rw [same _ List.mem_cons_self]; exact bn)
    refine ⟨Nat.le_trans kw wq,?_⟩
    intro m x f u qm jf cv
    -- Project to the first threshold before adjoining the head grade.
    have hq := Nat.le_trans hw wq
    obtain ⟨f₀,j₀,ff₀⟩ := A.project _ m I I current n x f hq qm jf
      (fun j h => ⟨h,same j (List.mem_cons_of_mem _ h)⟩)
    have cv₀ := A.covers_down ok hq qm cv
    have trees := (A.covers_iff ok hp hq).mp cv₀
    obtain ⟨z,jz,fz,got⟩ := step _ x f₀ (Nat.le_refl _) j₀
    obtain ⟨g,jg,zg⟩ := A.project w w (i::I) (i::I) n current x z hw (Nat.le_refl _) jz
      (fun j h => ⟨h,(same j h).symm⟩)
    have fg : Retain I f₀ g := fun j h t e =>
      zg j (List.mem_cons_of_mem _ h) t (fz j h t e)
    have base := A.univ i p u lo hi hp
    have req := (finite_test base (g i) (n i) (A.sound w _ n x g hw jg i List.mem_cons_self).1
      (Nat.le_trans (A.large p hp).2 bn)).mpr
      (zg i List.mem_cons_self _ (got _ (base.size _ (Nat.le_refl _)) (trees _ List.mem_cons_self)))
    have rest := A.covers_down ok hw wq cv₀
    obtain ⟨t,jt,gt,tt⟩ := tail w x g u (Nat.le_refl _) jg
      (fun j hj => rest j (List.mem_cons_of_mem i hj))
    obtain ⟨v,jv,tv⟩ := A.project k k ((i::js) ++ I) _ n n x t hk (Nat.le_refl _) jt (by
      intro a ha
      simp only [List.mem_append,List.mem_cons] at ha ⊢
      exact ⟨by rcases ha with (e|e)|e <;> simp [e],trivial⟩)
    refine ⟨v,jv,fun a ha d hd => tv a (List.mem_append_right _ ha) d
      (gt a (List.mem_cons_of_mem _ ha) d (fg a ha d (ff₀ a ha d hd))),?_⟩
    intro a ha d fd td
    apply tv a (List.mem_append_left _ ha)
    rcases List.mem_cons.mp ha with e|e
    · subst a; exact gt i List.mem_cons_self d (req d fd td)
    · exact tt a e d fd td

theorem add (one : A.One) (p k : Nat) (I J : Grades) (n : Params)
    (hp : 1 ≤ p) (hk : 1 ≤ k) (ok : A.within J) (uniq : J.Nodup)
    (dj : Disj J I) (bd : ∀ i ∈ J, A.θ p ≤ n i) :
    ∃ q, k ≤ q ∧ ∀ m x f u, q ≤ m → A.joint m I n x f → A.Covers J p u m x →
      ∃ g, A.joint k (J ++ I) n x g ∧ Retain I f g ∧ A.New J n p u g := by
  obtain ⟨rate,h⟩ := one
  exact ⟨addBound rate n p k I J, A.addAt h p k I J n hp hk ok uniq dj bd⟩
end Tower
end Direct
