import DirectUnfold

namespace Direct
set_option autoImplicit false
open Shape Universal
variable {M X L : Type}

theorem maps_self {P : L → Prop} {r : L → L → Prop} (step : ∀ l, P l → r l l)
    (t : Rose L) (ok : t.All P) : Maps r t t := by
  cases t with
  | node a cs =>
    rw [Rose.All] at ok
    exact .root (step _ ok.1) (fun v m => .dive m (maps_self step v (ok.2 _ m)))
termination_by sizeOf t
decreasing_by
  have h := List.sizeOf_lt_of_mem m
  simp_wf; subst_vars; try simp only [Rose.node.sizeOf_spec]
  omega

namespace Limits
variable {B : Limits}

/-- Syntactic truncation on the left of a map. The truncated source
need not itself satisfy the target bound. -/
theorem fixLetter (d : Nat) (c : Nat → Nat) {i n : Nat} {l : Letter M}
    (small : ∀ m, m ≤ n → c m = m) (h : B.legal d i n l) : Letter.cmp c d l l := by
  induction d generalizing i n l with
  | zero => exact False.elim h
  | succ d ih =>
    rw [legal] at h
    have b (j) : l.params j ≤ n := by
      have g := (h j).1
      split at g <;> omega
    rw [Letter.cmp]
    refine ⟨rfl,fun j => small _ (b j),?_⟩
    intro j a m
    refine ⟨a,m,maps_self ?_ a ((h j).2.2 a m).2⟩
    intro s g z u
    exact ⟨z,u,ih (fun _ e => small _ (Nat.le_trans e (b j))) (g.2 _ u)⟩

theorem fixDia (c : Nat → Nat) {i n} {t : Dia M}
    (small : ∀ m, m ≤ n → c m = m) (h : B.fits i n t) : into B.h c t t :=
  maps_self (fun _ e l m => ⟨l,m,fixLetter _ _ small (e.2 _ m)⟩) _ h.2

theorem widen {d i n m} {l : Letter M} (nm : n ≤ m) (h : B.legal d i n l) :
    B.legal d i m l := by
  cases d with
  | zero => exact False.elim h
  | succ d =>
    rw [legal] at h ⊢
    intro j
    refine ⟨?_,(h j).2⟩
    have a := (h j).1
    by_cases e : i < j ∧ j ≤ B.h
    · rw [if_pos e] at a ⊢
      exact Nat.le_trans a nm
    · rwa [if_neg e] at a ⊢

def Growing (B : Limits) := ∀ i n m, n ≤ m → B.alphabet i n ≤ B.alphabet i m

theorem fitsMono (g : B.Growing) (i n m) (t : Dia M) (nm : n ≤ m) (h : B.fits i n t) :
    B.fits i m t :=
  ⟨Nat.le_trans h.1 (Nat.mul_le_mul (Nat.succ_le_succ nm) (g _ _ _ nm)),
    all_imp _ h.2 (fun _ a => ⟨a.1,fun _ k => widen nm (a.2 _ k)⟩)⟩

def frame (g : B.Growing) (i : Nat) : Frame (Dia M) where
  fits := B.fits i
  cut m := into B.h (min · m)
  le := into B.h id
  mono := fitsMono g i
  trans := into_comp _ _
  cut_le _ := into_comp _ _

def Adm (B : Limits) (i n : Nat) (f : Bag M B.h) :=
  B.Down i n f ∧ ∀ m, m < n → ∀ t u, B.fits i (m+1) t → B.fits i m u →
    into B.h (min · m) t u → f.mem u → f.mem t

theorem Adm.good {i n} {f : Bag M B.h} (g : B.Growing) (a : B.Adm i n f) :
    Good (frame g i) f.mem n :=
  ⟨fun t u ht _ => a.1 t u ht,a.2⟩

theorem admLift (g : B.Growing) {i n} {f : Bag M B.h} (a : B.Adm i n f) :
    B.Adm i (n+1) (Bag.lift (B.fits i (n+1)) n f) := by
  refine ⟨downLift _ _ _,?_⟩
  rintro m lt t u ht hu e ⟨_,v,hv,p⟩
  have uf := a.1 _ _ (fitsMono g i m n u (by omega) hu)
    (B.cutSmall i m n (by omega) hu p) hv
  refine ⟨fitsMono g i _ _ _ lt ht,?_⟩
  by_cases eq : m = n
  · subst m; exact ⟨_,uf,e⟩
  exact ⟨_,a.2 m (by omega) _ _ ht hu e uf,
    fixDia _ (fun _ h => Nat.min_eq_left (by omega)) ht⟩

variable [TCS178.Sem M] [TCS178.Sem X]
theorem admMul {i n} {f g : Bag M B.h} (a : B.Adm i n f) (b : B.Adm i n g) :
    B.Adm i n (f*g) := by
  refine ⟨downMul a.1 b.1,?_⟩
  rintro m lt t u ht hu e ⟨r,s,w,rf,sg⟩
  obtain ⟨x,y,p,l,q⟩ := factor _ _ w e
  obtain ⟨a1,a2⟩ := B.shape _ _ p
  obtain ⟨b1,b2⟩ := B.shape _ _ w
  exact ⟨x,y,p,a.2 _ lt _ _ (a1.mpr ht) (b1.mpr hu) l rf,
    b.2 _ lt _ _ (a2.mpr ht) (b2.mpr hu) q sg⟩

namespace Stage
variable {k : Nat} {α : X → M} (S : Stage B k α)
theorem trueGood (g : B.Growing) (i n x) :
    Good (frame g i) ((S.V i).Real k x) n := by
  constructor
  · intro t u ft fu e r
    exact (S.down i n x t u ft e ⟨fu,r⟩).2
  · intro m _ t u ft fu e r
    exact ((data S.laws).liftTrue x i m t ⟨ft,u,⟨fu,r⟩,e⟩).2

theorem trueAdm (g : B.Growing) (i n x) : B.Adm i n (B.truth S.V k x i n) := by
  refine ⟨S.down i n x,?_⟩
  intro m lt t u ft fu e r
  exact ⟨fitsMono g i _ _ _ lt ft,(S.trueGood g i n x).2 m lt t u ft fu e r.2⟩

theorem jointAdm (g : B.Growing) {n x f} (h : Joint S.laws n x f) :
    ∀ i, B.Adm i (n i) (f i) := by
  induction h with
  | @diag n x =>
    intro i
    refine ⟨downDiag _ _ _,?_⟩
    intro m lt t u ft _ e r
    exact ⟨fitsMono g i _ _ _ lt ft,constMap (constCopy (single_copy _ _ _)) _ _ e r.2⟩
  | prod _ _ ih jh => exact fun i => admMul (ih i) (jh i)
  | @lift n y b i _ ih =>
    intro j
    by_cases e : j = i
    · subst j
      simp only [TCS178.inc,TCS178.put,if_true]
      exact admLift g (ih i)
    · simpa only [TCS178.inc,TCS178.put,if_neg e] using ih j
  | @expand n y b i _ _ _ ih =>
    intro j
    by_cases e : j = i
    · subst j
      simp only [TCS178.inc,TCS178.put,if_true]
      exact admMul (admMul (admLift g (ih i)) (S.trueAdm g i _ y)) (admLift g (ih i))
    · simpa only [TCS178.inc,TCS178.put,if_neg e] using ih j
#print axioms jointAdm
end Stage
end Limits
end Direct
