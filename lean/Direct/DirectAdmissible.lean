import DirectMaps
namespace Direct
open Shape
set_option autoImplicit false
variable {M X : Type}
theorem allTrue (t : Dia M) : t.All (fun _ => True) := by
  induction t using Rose.rec (motive_2 := fun l => Every (Rose.All (fun _ => True)) l) with
  | node a l h => rw [Rose.All]; exact ⟨trivial,h⟩
  | nil => simp [Every]
  | cons a l h t => simp only [Every,List.forall_mem_cons]; exact ⟨h,t⟩

theorem into_more (c : Nat → Nat) (d : Nat) {a b : Dia M} (h : into d c a b) :
    into (d+1) c a b :=
  mapsTree (P := fun _ => True) (fun _ _ _ e x hx => by
    obtain ⟨y,hy,t⟩ := e x hx
    exact ⟨y,hy,cmp_more c d x y t⟩) a b (allTrue a) h

namespace Limits
variable (B : Limits)
theorem deeper (d : Nat) : ∀ i n (l : Letter M),
    B.legal d i n l → B.legal (d+1) i n l := by
  induction d with
  | zero => exact fun _ _ _ h => False.elim h
  | succ d ih =>
    intro i n l h
    rw [legal] at h ⊢
    intro j
    exact ⟨(h j).1,(h j).2.1,fun t m => ⟨((h j).2.2 t m).1,
      all_imp t ((h j).2.2 t m).2 (fun _ e => ⟨e.1,fun u hu => ih _ _ u (e.2 u hu)⟩)⟩⟩

theorem nested (i n : Nat) {l : Letter M} (h : B.legal B.h i n l) (j : Nat) :
    l.params j ≤ n ∧ ∀ t ∈ l.req j, B.fits j (l.params j) t := by
  unfold fits
  generalize e : B.h = d at h ⊢
  cases d with
  | zero => exact False.elim h
  | succ d =>
    rw [legal] at h
    have m := (h j).1
    refine ⟨by split at m <;> omega,?_⟩
    intro t ht
    have z := (h j).2.2 t ht
    exact ⟨z.1,all_imp t z.2 (fun _ a => ⟨a.1,fun l k => B.deeper d _ _ l (a.2 l k)⟩)⟩

theorem cut_small (d : Nat) (m : Nat) : ∀ i n (l b : Letter M), n ≤ m →
    B.legal d i n l → Letter.cmp (min · m) d l b → Letter.cmp id d l b := by
  induction d with
  | zero => exact fun _ _ _ _ _ h => False.elim h
  | succ d ih =>
    intro i n l b nm h t
    rw [legal] at h
    rw [Letter.cmp] at t ⊢
    have bound (j) : l.params j ≤ m := by
      have a := (h j).1
      split at a <;> omega
    refine ⟨t.1,fun j => (Nat.min_eq_left (bound j)).symm.trans (t.2.1 j),?_⟩
    intro j a ha
    obtain ⟨u,hu,f⟩ := t.2.2 j a ha
    have g := ((h j).2.2 a ha).2
    exact ⟨u,hu,mapsTree (mapsList (fun x y => ih j _ x y (bound j))) a u
      (all_imp _ g (fun _ e => e.2)) f⟩

theorem cutSmall (i n m) {t u : Dia M} (nm : n ≤ m) (fit : B.fits i n t)
    (e : into B.h (min · m) t u) : into B.h id t u :=
  mapsTree (mapsList (fun x y => B.cut_small _ _ i _ x y nm)) t u
    (all_imp _ fit.2 (fun _ p => p.2)) e

variable {B} [TCS178.Sem X] [TCS178.Sem M] {k : Nat} {V : Nat → View X (Letter M)} {α : X → M}
def Down (B : Limits) (i n : Nat) (f : Bag M B.h) :=
  ∀ t u, B.fits i n t → into B.h id t u → f.mem u → f.mem t

theorem downMul {i n : Nat} {f g : Bag M B.h}
    (a : B.Down i n f) (b : B.Down i n g) : B.Down i n (f*g) := by
  rintro t u ht e ⟨x,y,m,p,q⟩
  obtain ⟨r,s,v,c,d⟩ := pullTree (pullList (Letter.pull B.h id)) m e
  obtain ⟨o,w⟩ := B.shape _ _ v
  exact ⟨r,s,v,a _ _ (o.mpr ht) c p,b _ _ (w.mpr ht) d q⟩

omit [TCS178.Sem M] in
theorem downLift (i n) (f : Bag M B.h) :
    B.Down i (n+1) (Bag.lift (B.fits i (n+1)) n f) := by
  rintro t u ht e ⟨_,y,q,g⟩
  exact ⟨ht,y,q,into_comp _ _ _ _ _ e g⟩

omit [TCS178.Sem M] in
theorem downDiag (i n) (a : M) : B.Down i n (B.diag i n a) := by
  rintro t u ht e ⟨_,hu⟩
  exact ⟨ht,constMap (constCopy (single_copy a B.h id)) _ _ e hu⟩

theorem jointDown (s : B.Slots V k α)
    (dn : ∀ i n x, B.Down i n (B.truth V k x i n))
    {n x f} (h : Joint s n x f) : ∀ i, B.Down i (n i) (f i) := by
  induction h with
  | diag => exact fun _ => downDiag _ _ _
  | prod _ _ ih jh => exact fun i => downMul (ih i) (jh i)
  | @lift n y b i _ ih =>
    intro j
    by_cases e : j = i
    · subst j
      simp only [TCS178.inc,TCS178.put,if_true]
      exact downLift _ _ _
    · simpa only [TCS178.inc,TCS178.put,if_neg e] using ih j
  | @expand n y b i _ _ _ ih =>
    intro j
    by_cases e : j = i
    · subst j
      simp only [TCS178.inc,TCS178.put,if_true]
      exact downMul (downMul (downLift _ _ _) (dn i _ y)) (downLift _ _ _)
    · simpa only [TCS178.inc,TCS178.put,if_neg e] using ih j
end Limits
end Direct
