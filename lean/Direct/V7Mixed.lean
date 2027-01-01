import GradedTest

/-! # From increasing positive branches to arbitrary mixed comparisons

For each grade choose a maximal class still supporting all the relevant
branches. Refinement keeps the choices already made. This construction
does not use a semigroup. The same relation works for every tree. -/
namespace Direct.Graded.Frame
open Shape
set_option autoImplicit false
variable {M X Y : Type} {F : Frame X M} {G : Frame Y M} {h i : Nat}
    {x a : X} {y b : Y}

theorem Covers.move (g : F.Covers G h i x y) (l : F.le i x a) (r : G.le i b y) :
    F.Covers G h i a b := by
  intro t w s
  have e : t.root.grade = i := by
    cases t with
    | node v cs => rw [Good] at w; exact w.1
  exact G.down (by rw [e];exact r) (g t w (F.down (by rw [e];exact l) s))

def Top (F : Frame X M) (G : Frame Y M) (h i) (x : X) (y : Y) :=
  F.Covers G h i x y ∧ ∀ z, G.le i y z → F.Covers G h i x z → G.le i z y

theorem Top.move (g : F.Top G h i x y) (l : F.le i x a) (l' : F.le i a x)
    (r : G.le i y b) (r' : G.le i b y) : F.Top G h i a b :=
  ⟨g.1.move l r',fun z bz c => G.trans _ _ _ _ (g.2 z (G.trans _ _ _ _ r bz)
    (c.move l' (G.refl _ _))) r⟩

theorem maximize {y : Y} (g : F.Covers G h i x y) : ∃ z, G.le i y z ∧ F.Top G h i x z := by
  classical
  by_cases e : ∃ z, G.le i y z ∧ F.Covers G h i x z ∧ ¬G.le i z y
  · obtain ⟨z,l,c,n⟩ := e
    obtain ⟨v,m,vz,_⟩ := G.reach l n
    obtain ⟨w,r,a⟩ := maximize (c.move (F.refl i x) vz)
    exact ⟨w,G.trans _ _ _ _ (G.next m).1 r,a⟩
  exact ⟨y,G.refl _ _,g,fun z l c => Classical.byContradiction fun n => e ⟨z,l,c,n⟩⟩
termination_by (G.succs i y).length
decreasing_by exact G.drop m

theorem normalize {i : Nat} {y : Y} (ref : G.Refines h) (lo : 1 ≤ i) (hi : i ≤ h)
    (g : F.Covers G h i x y) :
    ∃ b, G.le i y b ∧ G.img b = F.img x ∧ ∀ j, i ≤ j → j ≤ h → F.Top G h j x b := by
  have good := low_mem.mpr (show 1 ≤ i ∧ i ≤ h from ⟨lo,hi⟩)
  obtain ⟨z,yz,t⟩ := maximize g
  obtain ⟨w,zw,c,_,v,u⟩ := F.choose G ((F.universal G good _ _).mp t.1)
  have wz := t.2 w zw ((F.universal G good _ _).mpr v)
  have next := t.move (F.refl i x) (F.refl i x) zw wz
  have yw := G.trans _ _ _ _ yz zw
  by_cases e : i = h
  · refine ⟨w,yw,c,?_⟩
    intro j ij jh
    have eq : j = i := by omega
    exact eq.symm ▸ next
  have jh : i+1 ≤ h := by omega
  have start := (F.universal G (low_mem.mpr ⟨Nat.succ_pos i,jh⟩) x w).mpr
    (u (i+1) (mem_above.mpr ⟨by omega,jh⟩))
  obtain ⟨b,wb,m,high⟩ := normalize ref (Nat.succ_pos i) jh start
  obtain ⟨l,r⟩ := ref i (i+1) lo (Nat.lt_succ_self _) jh w b wb
  refine ⟨b,G.trans _ _ _ _ yw r,m,?_⟩
  intro j ij le
  by_cases a : j = i
  · subst j
    exact next.move (F.refl i x) (F.refl i x) r l
  exact high j (by omega) le
termination_by h-i
decreasing_by omega

def Sim (F : Frame X M) (G : Frame Y M) (h : Nat) (x : X) (y : Y) :=
  G.img y = F.img x ∧ ∀ i ∈ low h, F.Top G h i x y

theorem Sim.step (r : F.Sim G h x y) (rf : F.Refines h) (rg : G.Refines h)
    (hi : i ∈ low h) (l : F.le i x a) :
    ∃ b, G.le i y b ∧ (F.le i a x → G.le i b y) ∧ F.Sim G h a b := by
  obtain ⟨lo,cap⟩ := low_mem.mp hi
  have c := r.2 i hi
  obtain ⟨b,yb,m,all⟩ := normalize rg lo cap (c.1.move l (G.refl i y))
  refine ⟨b,yb,fun ax => c.2 _ yb ((all i (Nat.le_refl _) cap).1.move ax (G.refl i b)),m,?_⟩
  intro j hj
  obtain ⟨p,q⟩ := low_mem.mp hj
  by_cases u : i ≤ j
  · exact all j u q
  obtain ⟨ax,xa⟩ := rf j i p (by omega) cap _ _ l
  obtain ⟨by',yb'⟩ := rg j i p (by omega) cap _ _ yb
  exact (r.2 j hj).move xa ax yb' by'

theorem free [Nonempty Y] (pos : 1 ≤ h) (rg : G.Refines h)
    (solve : ∀ t, Good h 1 t → F.Supports x t → ∃ y, G.Supports y t) :
    ∃ y, F.Sim G h x y := by
  obtain ⟨t,_,g,a,u⟩ := F.oneTree G (low_mem.mpr ⟨Nat.le_refl 1,pos⟩) x
  obtain ⟨y,s⟩ := solve t g a
  obtain ⟨b,_,c,p⟩ := normalize rg (Nat.le_refl 1) pos ((u y).mpr s)
  exact ⟨b,c,fun j m => p j (low_mem.mp m).1 (low_mem.mp m).2⟩

#print axioms Sim.step
#print axioms free
end Direct.Graded.Frame
