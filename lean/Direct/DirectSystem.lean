import DirectLevels
namespace Direct.Limits.Levels
set_option autoImplicit false
open Shape
variable {M W : Type} [TCS178.Sem M] {B : Limits} (D : Levels B M W)

def mask (I : Grades) (b : Nat → Bag M B.h) : Tower.Family M :=
  fun i t => i ∈ I ∧ (b i).mem t
def relation (k : Nat) (I : Grades) (n : Params) (w : W) (f : Tower.Family M) :=
  ∃ b, Joint (D.seq k).stage.laws n ((D.seq k).eval w) b ∧ f = mask (B := B) I b

/-- Parameters at invisible coordinates can be changed independently.
Resetting them preserves the visible labels exactly. -/
theorem mask_iff {k : Nat} {I : Grades} {n n' : Params} {w : W} {f : Tower.Family M}
    (eq : ∀ i ∈ I, n i = n' i) :
    D.relation k I n w f ↔ D.relation k I n' w f := by
  suffices go : ∀ a a' : Params, (∀ i ∈ I, a i = a' i) →
      D.relation k I a w f → D.relation k I a' w f from
    ⟨go n n' eq,go n' n (fun i m => (eq i m).symm)⟩
  rintro a a' same ⟨b,jb,rfl⟩
  -- Only positive visible coordinates require stored labels. A visible
  -- zero is fixed by the word point, even if we regenerate it.
  let r := fun i => decide (i ∉ I ∨ a i = 0)
  have e : TCS178.replaceN r a' a = a' := by
    funext i
    by_cases d : i ∈ I
    · simp [TCS178.replaceN,r,d,same i d]
    · simp [TCS178.replaceN,r,d]
  have jr := TCS178.reset r a' jb
  rw [e] at jr
  refine ⟨_,jr,?_⟩
  funext i t
  by_cases d : i ∈ I
  · by_cases z : a i = 0
    · have base := TCS178.zeroCoord jb i z
      simp [mask,TCS178.replaceB,r,← same i d,z,base]
    · simp [mask,TCS178.replaceB,r,d,z]
  · simp [mask,d]

theorem project {k m : Nat} {I H : Grades} {n n' : Params} {w : W} {f : Tower.Family M}
    (hk : 1 ≤ k) (km : k ≤ m) (h : D.relation m H n' w f)
    (keep : ∀ i ∈ I, i ∈ H ∧ n i = n' i) :
    ∃ g, D.relation k I n w g ∧ Retain I f g := by
  obtain ⟨b,jb,rfl⟩ := h
  obtain ⟨c,jc,bc⟩ := (D.tower k m hk km).cover D.all D.unused jb
  rw [D.comm k m hk km w] at jc
  have same : D.relation k I n' w (mask (B := B) I c) := ⟨_,jc,rfl⟩
  refine ⟨_,(D.mask_iff (n' := n) (fun i m => (keep i m).2.symm)).mp same,?_⟩
  intro i u t p
  exact ⟨u,bc _ t p.2⟩

theorem sound {k I n x f} (h : D.relation k I n x f) (i) (u : i ∈ I) :
    Universal.Good (frame D.growing i) (f i) (n i) ∧
      ∀ t, f i t → B.fits i (n i) t ∧ (D.view i).Real k x t := by
  obtain ⟨b,jb,rfl⟩ := h
  have adm := ((D.seq k).stage.jointAdm D.growing jb i).good D.growing
  have eq : mask (B := B) I b i = (b i).mem := by funext t; simp [mask,u]
  rw [eq]
  refine ⟨adm,?_⟩
  intro t m
  obtain ⟨fit,real⟩ := true_label _ jb i t m
  exact ⟨fit,(D.same i k (n i) x fit).mpr real⟩

/-- The one-grade statement has the concrete full joint relation at both ends.
The word component is the image of the same word at each precision. -/
def OneAt (rate : Tower.Rate) :=
  ∀ (i p k : Nat) (I : Grades) (n : Params), 1 ≤ i → i ≤ B.h →
    1 ≤ p → 1 ≤ k → i ∉ I → D.θ p ≤ n i →
    let q := rate n i p k
    k ≤ q ∧ ∀ m w b, q ≤ m →
      Joint (D.seq m).stage.laws n ((D.seq m).eval w) b →
      ∃ c, Joint (D.seq k).stage.laws n ((D.seq k).eval w) c ∧
        (∀ j ∈ I, ∀ t, (b j).mem t → (c j).mem t) ∧
        ∀ t, B.fits i (D.r p) t →
          ((D.seq m).stage.V i).Real m ((D.seq m).eval w) t → (c i).mem t

def One := ∃ rate, D.OneAt rate

noncomputable def universal (i k : Nat) (x : W) (n : Nat) : Dia M :=
  if h : i ∈ low B.h ∧ 1 ≤ k then Classical.choose (D.base _ _ x h.1 h.2) n
  else .node [] []

noncomputable def assemble : Tower W (Letter M) where
  h := B.h
  V := D.view
  α x := Pool.index D.values (D.image x)
  card := D.values.length
  img x := Pool.index_lt (D.all _)
  F := frame D.growing
  r := D.r
  θ := D.θ
  large := D.big
  U := D.universal
  univ := by
    intro i p x lo hi pos
    have m := low_mem.mpr (And.intro lo hi)
    have e : D.universal i p x = Classical.choose (D.base _ _ x m pos) := by
      funext n; unfold universal; rw [dif_pos ⟨m,pos⟩]
    rw [e]
    exact Classical.choose_spec (D.base _ _ x m pos)
  ad := fun i k x n _ _ _ => D.viewGood i k n x
  down := fun i k m _ _ _ _ hk km h => View.transport (T := D.view i) (m := m) (k := k)
    id (fun _ _ => (D.view i).lower k m _ _ hk km) (D.lowerSup i k m hk km) h
  joint := D.relation
  sound := fun _ _ _ _ _ _ h i m =>
    ⟨(D.sound h i m).1,fun _ p => ((D.sound h i m).2 _ p).2⟩
  project := fun _ _ _ _ _ _ _ _ hk km => D.project hk km

theorem liftOneAt {rate : Tower.Rate} (one : D.OneAt rate) : D.assemble.OneAt rate := by
    intro i p k I n lo hi hp hk new bd
    obtain ⟨kq,step⟩ := one i p k I n lo hi hp hk new bd
    refine ⟨kq,?_⟩
    rintro m x _ qm ⟨b,jb,rfl⟩
    obtain ⟨c,jc,old,add⟩ := step m x b qm jb
    exact ⟨_,⟨_,jc,rfl⟩,fun j g t h => ⟨List.mem_cons_of_mem _ g,old j g t h.2⟩,
      fun t f r => ⟨List.mem_cons_self,add t f ((D.same i m _ x f).mp r)⟩⟩

theorem liftOne (one : D.One) : D.assemble.One := by
  obtain ⟨rate,h⟩ := one
  exact ⟨rate,D.liftOneAt h⟩

#print axioms project
end Direct.Limits.Levels
