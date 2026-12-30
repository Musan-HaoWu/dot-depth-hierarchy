import DirectAdjoin
namespace Direct.Limits
open Classical TCS178
set_option autoImplicit false
variable {M X W : Type} [Sem M] [Sem X] {B : Limits}

def blocks (l : List M) : Nat → List M
  | 0 => []
  | n+1 => l ++ blocks l n

omit [Sem M] in
theorem memBlocks {a : M} {l : List M} {n} (p : a ∈ blocks l n) : a ∈ l := by
  induction n with
  | zero => simp [blocks] at p
  | succ n ih => exact (List.mem_append.mp p).elim id ih

variable (O : Direct.Order X M) (h : Nat)
def together (x : X) (a : M) := ∃ y, O.le h x y ∧ O.le h y x ∧ O.img y = a

theorem between (l t : List M) (y : X) (c : O.Chain h y (l ++ t)) :
    ∃ z, O.le h y z ∧ O.Chain h z t ∧
      ∀ a ∈ l, ∃ u, O.le h y u ∧ O.le h u z ∧ O.img u = a := by
  induction l generalizing y with
  | nil => exact ⟨y,O.refl _ _,c,by simp⟩
  | cons a l ih =>
    rw [List.cons_append,Direct.Order.Chain] at c
    obtain ⟨u,yu,ua,r⟩ := c
    obtain ⟨z,uz,q,e⟩ := ih _ r
    refine ⟨z,O.trans _ _ _ _ yu uz,q,?_⟩
    intro b m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨u,yu,uz,ua⟩
    obtain ⟨w,uw,wz,wb⟩ := e b m
    exact ⟨w,O.trans _ _ _ _ yu uw,wz,wb⟩

/-- Count the true positive tests. A strict step makes at least one
previously false test true, so only finitely many copies can change. -/
noncomputable def rankAt (ts : List (W → Prop)) (w : W) :=
  tally ts (fun T => T ∈ ts ∧ T w)

theorem constantBlock (ts : List (W → Prop)) (rep : X → W)
    (comp : ∀ u v, O.le h u v ↔ ∀ T ∈ ts, T (rep u) → T (rep v))
    (l : List M) (n : Nat) (y : X) (c : O.Chain h y (blocks l n))
    (big : ts.length < rankAt ts (rep y) + n) :
    ∃ z, ∀ a ∈ l, together O h z a := by
  induction n generalizing y with
  | zero =>
    have b : rankAt ts (rep y) ≤ ts.length := List.length_filter_le _ _
    omega
  | succ n ih =>
    obtain ⟨z,yz,r,m⟩ := between O h l (blocks l n) y c
    by_cases p : rankAt ts (rep z) ≤ rankAt ts (rep y)
    · have back := (tallies ts (p := fun T => T ∈ ts ∧ T (rep y))
        (q := fun T => T ∈ ts ∧ T (rep z))
        (fun T a => ⟨a.1,(comp y z).mp yz T a.1 a.2⟩)).2 p
      have zy := (comp z y).mpr (fun T ht u => (back T ht ⟨ht,u⟩).2)
      refine ⟨y,?_⟩
      intro a e
      obtain ⟨u,yu,uz,f⟩ := m a e
      exact ⟨u,yu,O.trans _ _ _ _ uz zy,f⟩
    exact ih z r (by omega)

namespace System
variable (S : System M W) (b : B.Exact M)
def Img (i k : Nat) (x : (S.seq k).U) (a : M) := together (S.seq k).ord i x a

theorem at_iff (k) (x : W) (a : M) :
    (S.levels b).AtImage k x a ↔ S.Img B.h k ((S.seq k).eval x) a := by
  constructor
  · rintro ⟨y,⟨p,q⟩,m⟩
    exact ⟨_,(S.view_le b _ _ _ _).mp p,(S.view_le b _ _ _ _).mp q,(S.images k y).trans m⟩
  · rintro ⟨y,p,q,m⟩
    refine ⟨(S.seq k).rep y,⟨(S.view_le b _ _ _ _).mpr ?_,(S.view_le b _ _ _ _).mpr ?_⟩,?_⟩
    · rwa [(S.seq k).onto]
    · rwa [(S.seq k).onto]
    · change S.image _ = _
      rwa [← S.images k,(S.seq k).onto]

def Transfers (i K : Nat) := ∀ k, 1 ≤ k → ∀ x, ∃ y, ∀ a, S.Img i K x a → S.Img i k y a

/-- The concrete presentation supplies the finite positive tests at grade h. -/
def PositiveTests (h : Nat) :=
  ∀ k, 1 ≤ k → ∃ ts : List (W → Prop), ∀ u v, (S.seq k).ord.le h u v ↔
    ∀ T ∈ ts, T ((S.seq k).rep u) → T ((S.seq k).rep v)

theorem transferOfChains (tests : S.PositiveTests B.h) (K : Nat)
    (c : ∀ k, 1 ≤ k → ∀ (x : W) (s : M) (l : List M),
      (∀ a ∈ s::l, (S.levels b).AtImage K x a) →
        ∃ y, (S.seq k).ord.img y = s ∧ (S.seq k).ord.Chain B.h y l) :
    S.Transfers B.h K := by
  intro k hk x
  let l := S.values.filter (fun a => decide (S.Img B.h K x a))
  have mem (a) : a ∈ l ↔ S.Img B.h K x a := by simp [l,S.all]
  obtain ⟨xs,comp⟩ := tests k hk
  have good (a) (m : a ∈ (S.seq K).ord.img x :: blocks l (xs.length + 1)) :
      (S.levels b).AtImage K ((S.seq K).rep x) a := by
    rw [S.at_iff b,(S.seq K).onto]
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨x,(S.seq K).ord.refl _ _,(S.seq K).ord.refl _ _,rfl⟩
    exact (mem _).mp (memBlocks m)
  obtain ⟨y,_,r⟩ := c k hk _ _ _ good
  obtain ⟨z,g⟩ := constantBlock _ _ xs (S.seq k).rep comp l (xs.length + 1) y r (by omega)
  exact ⟨z,fun a e => g a ((mem _).mpr e)⟩
/-- v5 Lemma 1.5, from transfer to a chain in one target class. -/
theorem chainsOfTransfer {K : Nat} (T : S.Transfers B.h K) :
    ∀ k, 1 ≤ k → ∀ (x : W) (s : M) (l : List M),
      (∀ a ∈ s::l, (S.levels b).AtImage K x a) →
        ∃ y, (S.seq k).ord.img y = s ∧ (S.seq k).ord.Chain B.h y l := by
  intro k hk x s l a
  obtain ⟨z,hz⟩ := T k hk ((S.seq K).eval x)
  have t (c) (hc : c ∈ s::l) := hz c ((S.at_iff b _ _ _).mp (a _ hc))
  have go (r : List M) (hr : ∀ c ∈ r, S.Img B.h k z c)
      (y) (hy : (S.seq k).ord.le B.h y z) : (S.seq k).ord.Chain B.h y r := by
    induction r generalizing y with
    | nil => trivial
    | cons d ds ih =>
      obtain ⟨v,zv,vz,e⟩ := hr _ List.mem_cons_self
      exact ⟨v,(S.seq k).ord.trans _ _ _ _ hy zv,e,ih (fun c m => hr c (List.mem_cons_of_mem _ m)) v vz⟩
  obtain ⟨v,_,vz,e⟩ := t _ List.mem_cons_self
  exact ⟨v,e,go l (fun c m => t c (List.mem_cons_of_mem _ m)) v vz⟩

/-- The two equivalent criteria apply to the same K. -/
theorem chainCriterion (tests : S.PositiveTests B.h) (K : Nat) :
    S.Transfers B.h K ↔ ∀ k, 1 ≤ k → ∀ (x : W) (s : M) (l : List M),
      (∀ a ∈ s::l, (S.levels b).AtImage K x a) →
        ∃ y, (S.seq k).ord.img y = s ∧ (S.seq k).ord.Chain B.h y l :=
  ⟨S.chainsOfTransfer b, S.transferOfChains b tests K⟩
#print axioms transferOfChains
end System
end Direct.Limits
