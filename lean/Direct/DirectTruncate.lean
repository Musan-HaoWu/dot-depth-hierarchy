import DirectReplace
namespace Direct.Limits.Stage
set_option autoImplicit false
open Shape Universal
variable {X M : Type} [TCS178.Sem X] [TCS178.Sem M] {B : Limits} {k r : Nat}
    {α : X → M} {S : Stage B k α}

def Fixed (S : Stage B k α) :=
  ∀ i ∈ low B.h, ∀ n l, B.legal B.h i n l → ∀ x,
    ((S.V i).sup k x l ↔ S.Offered i x l)

theorem fixedModel (B : Limits) (k : Nat) (α : X → M) (hom : ∀ x y, α (x*y) = α x * α y)
    (V : Nat → View X (Letter M))
    (mon : ∀ i u v w t, (V i).le k u v → (V i).le k w t → (V i).le k (u*w) (v*t)) :
    (model B k α hom V mon).Fixed :=
  fun i m n l h x => supply_iff B k α hom V mon i n (low_mem.mp m).1 (low_mem.mp m).2 l h x

def Change (S : Stage B k α) (i n : Nat) :=
  ∀ z a, B.legal B.h i (n+1) a → (S.V i).sup k z a →
    ∃ b, B.legal B.h i n b ∧ (S.V i).sup k z b ∧ Letter.cmp (min · n) B.h a b

/-- For a changed coordinate, its new number still exceeds the precision.
The old joint witness can therefore be reset exactly on those coordinates. -/
theorem replaceAt (fix : S.Fixed) {n i : Nat} (kn : k < n) (hi : i ∈ low B.h)
    (higher : ∀ j ∈ above B.h i, ∀ z,
      ∃ t, B.fits j n t ∧ (S.V j).Real k z t ∧ 1 ≤ B.diagrams j n ∧
        ∀ d, B.fits j (n+1) d → (S.V j).Real k z d → into B.h (min · n) d t) :
    S.Change i n := by
  intro x a ha sa
  obtain ⟨im,rt,f,jf,old⟩ := (fix i hi _ a ha x).mp sa
  let H := above B.h i
  let pick := fun j (m : j ∈ H) => Classical.choose (higher j m x)
  have spec (j) (m : j ∈ H) := Classical.choose_spec (higher j m x)
  let req := fun j => if m : j ∈ H then
    if n < a.params j then [pick j m] else a.req j else []
  let b := Letter.mk a.image (fun j => min (a.params j) n) req
  have par (j) : b.params j = min (a.params j) n := rfl
  have list (j) : b.req j = req j := rfl
  have off (j) (o : j ∉ H) : b.params j = 0 ∧ b.req j = [] := by
    rw [par,list,(emptyOutside ha o).1]; simp [req,o]
  have keep (j) (m : j ∈ H) (e : a.params j ≤ n) :
      b.params j = a.params j ∧ b.req j = a.req j := by
    rw [par,list]; simp [req,m,Nat.min_eq_left e,Nat.not_lt.mpr e]
  have change (j) (m : j ∈ H) (e : n < a.params j) :
      b.params j = n ∧ b.req j = [pick j m] ∧ a.params j = n+1 := by
    have h := (B.nested _ _ ha j).1
    rw [par,list]; simp only [req,dif_pos m,if_pos e,Nat.min_eq_right (Nat.le_of_lt e)]; exact ⟨trivial,trivial,by omega⟩
  have hb : B.legal B.h i n b := by
    apply construct hi off
    intro j m
    by_cases h : a.params j ≤ n
    · obtain ⟨p,w⟩ := keep _ m h
      rw [p,w]
      exact ⟨h,(coord ha j).2,(B.nested _ _ ha j).2⟩
    · obtain ⟨p,w,_⟩ := change _ m (by omega)
      rw [p,w]
      exact ⟨by omega,(spec j m).2.2.1,fun _ e => List.mem_singleton.mp e ▸ (spec j m).1⟩
  refine ⟨b,hb,(fix i hi _ b hb x).mpr ⟨im,?_,?_⟩,Limits.compare ha rfl (fun _ => rfl) ?_⟩
  · intro j t mt
    by_cases m : j ∈ H
    · by_cases e : a.params j ≤ n
      · rw [(keep _ m e).2] at mt
        exact rt j _ mt
      · rw [(change _ m (by omega)).2.1] at mt
        rw [List.mem_singleton.mp mt]
        exact (spec j m).2.1
    · rw [(off _ m).2] at mt; contradiction
  · let mask := fun j => decide (n < a.params j)
    have p : TCS178.replaceN mask (fun _ => n) a.params = b.params := by
      funext j
      simp only [TCS178.replaceN,mask,decide_eq_true_eq,par]
      split <;> omega
    have jf' := TCS178.reset mask (fun _ => n) jf
    rw [p] at jf'
    refine ⟨_,jf',?_⟩
    intro j le t mt
    rw [par] at le
    have h : a.params j ≤ k := by omega
    have sm : a.params j ≤ n := by omega
    by_cases m : j ∈ H
    · rw [(keep _ m sm).2] at mt
      simp only [TCS178.replaceB,mask,decide_eq_true_eq,if_neg (Nat.not_lt.mpr sm)]
      exact old j h t mt
    · rw [(off _ m).2] at mt; contradiction
  · intro j d md
    have fit := (B.nested _ _ ha j).2 d md
    by_cases m : j ∈ H
    · by_cases h : a.params j ≤ n
      · rw [(keep _ m h).2]
        exact ⟨d,md,fixDia _ (fun _ e => Nat.min_eq_left (Nat.le_trans e h)) fit⟩
      · obtain ⟨_,w,e⟩ := change _ m (by omega)
        rw [w]; rw [e] at fit
        exact ⟨_,List.mem_cons_self,(spec _ m).2.2.2 d fit (rt _ _ md)⟩
    · rw [(emptyOutside ha m).2] at md; contradiction

theorem allChange (fix : S.Fixed) (space : Space B S.V k r)
    (nz : ∀ i ∈ low B.h, ∀ n, 1 ≤ B.diagrams i n) (kr : k < r) {n} (rn : r ≤ n) :
    ∀ i ∈ low B.h, S.Change i n := by
  have go (d) : ∀ i ∈ low B.h, B.h < i+d → S.Change i n := by
    induction d with
    | zero => intro i h; have := (low_mem.mp h).2; simp; omega
    | succ d ih =>
      intro i hi room
      apply replaceAt fix (by omega) hi
      intro j m x
      obtain ⟨ij,jh⟩ := mem_above.mp m
      have hj := low_mem.mpr (show 1 ≤ j ∧ j ≤ B.h from ⟨by omega,jh⟩)
      obtain ⟨u,h,outer⟩ := space.canonical j hj n (by omega) x
      obtain ⟨v,g,outer'⟩ := space.canonical j hj (n+1) (by omega) x
      have cut := (space.align hj (ih j hj (by omega)) outer' outer).maps
      refine ⟨u,h.1,h.2.1,nz _ hj _,?_⟩
      intro d fit real
      exact into_comp _ _ _ _ _ (g.wide (all_imp _ fit.2 (fun _ a => a.2)) real) cut
  exact fun i hi => go (B.h+1) i hi (by omega)

/-- Lemma 4.12. The cut itself need not fit the smaller bound.
The smaller universal tree is a legal witness for the lift. -/
theorem truthLift {i n : Nat} {x : X} {u v : Dia M}
    (small : Top B S.V k i n x u) (large : Top B S.V k i (n+1) x v)
    (trunc : into B.h (min · n) v u) :
    B.truth S.V k x i (n+1) = Bag.lift (B.fits i (n+1)) n (B.truth S.V k x i n) := by
  apply TCS178.OrdSem.anti
  · intro d h
    have e := large.wide (all_imp _ h.1.2 (fun _ a => a.2)) h.2
    exact ⟨h.1,u,⟨small.1,small.2.1⟩,into_comp _ _ _ _ _ e trunc⟩
  · exact (data S.laws).liftTrue x i n

theorem base (fix : S.Fixed) (space : Space B S.V k r) (g : B.Growing)
    (nz : ∀ i ∈ low B.h, ∀ n, 1 ≤ B.diagrams i n) (kr : k < r)
    (i) (hi : i ∈ low B.h) (x) :
    ∃ U, Base (frame g i) ((S.V i).Real k x) r U := by
  let pick := fun n => space.canonical i hi (max r n) (by omega) x
  let U := fun n => Classical.choose (pick n)
  have spec (n) (rn : r ≤ n) : Top B S.V k i n x (U n) ∧
      (S.V i).Outer k (space.alphabet i n) ((S.V i).spine k space.pool) x (U n) := by
    have a : Top B S.V k i (max r n) x (U n) ∧
        (S.V i).Outer k (space.alphabet i (max r n)) ((S.V i).spine k space.pool) x (U n) :=
      Classical.choose_spec (pick n)
    rwa [Nat.max_eq_right rn] at a
  have h (n) (rn : r ≤ n) := (spec n rn).1
  have cut (n) (a : r ≤ n) : into B.h (min · n) (U (n+1)) (U n) :=
    (space.align hi (allChange fix space nz kr a i hi)
      (spec (n+1) (by omega)).2 (spec n a).2).maps
  refine ⟨U,fun _ a => (h _ a).2.1,fun _ a => (h _ a).1,
    fun n b _ fit w => (h _ b).wide (all_imp _ fit.2 (fun _ t => t.2)) w,cut,?_⟩
  intro n rn d fit
  have eq := truthLift (S := S) (h n rn) (h (n+1) (by omega)) (cut n rn)
  constructor
  · intro real
    have t : (B.truth S.V k x i (n+1)).mem d := ⟨fit,real⟩
    rw [eq] at t
    obtain ⟨_,u,⟨hu,w⟩,e⟩ := t
    exact ⟨u,hu,w,e⟩
  · rintro ⟨u,hu,w,e⟩
    have t : (B.truth S.V k x i (n+1)).mem d := by
      rw [eq]
      exact ⟨fit,u,⟨hu,w⟩,e⟩
    exact t.2

#print axioms truthLift
#print axioms base
end Direct.Limits.Stage
