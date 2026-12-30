import DirectForest
open TCS178
namespace Direct.Colour
set_option autoImplicit false
variable {U Y B C W : Type} [Sem U] [OrdSem Y] [OrdSem B] [Monoid W] [Monoid C]
local instance asSem : Sem W where
  mul := (· * ·)
  assoc := mul_assoc
variable {M : Target U Y B} {D : Input M W}
def partProd (l : List W) (i j : Nat) := ((l.drop i).take (j-i)).prod

theorem cat {i j k : Nat} (l : List W) (ij : i < j) (jk : j < k) :
    partProd l i k = partProd l i j * partProd l j k := by
  unfold partProd
  rw [show k-i = (j-i)+(k-j) by omega,List.take_add,List.prod_append,
    List.drop_drop,show i+(j-i) = j by omega]

theorem head (l : List W) (i : Nat) (hi : i < l.length) :
    partProd l i (i+1) ∈ l := by
  unfold partProd
  rw [show i+1-i=1 by omega,List.drop_eq_getElem_cons hi]
  simp only [List.take_succ_cons,List.take_zero,List.prod_singleton]
  exact List.getElem_mem _

theorem whole (l : List W) : partProd l 0 l.length = l.prod := by simp [partProd]

theorem colPart (c : W →* C) {e : C} (id : e*e = e) (l : List W)
    (const : ∀ x ∈ l, c x = e) (i j) (ij : i < j) (hi : j ≤ l.length) :
    c (partProd l i j) = e := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases t : i = j
    · subst i; exact const _ (head l j hi)
    · rw [cat l (by omega : i < j) (by omega : j < j+1),map_mul,ih (by omega) (by omega),
        const _ (head l j hi),id]

/-- Equality of the original colours fixes both old coordinates. -/
def Reads (D : Input M W) (c : W →* C) :=
  ∀ a b, c a = c b → D.word a = D.word b ∧ D.old a = D.old b

theorem repeatNode {gen : W → Prop} {c : W →* C} (read : Reads D c)
    {h : Nat} {e : C} (idem : e*e = e) (l : List W) (big : 3 ≤ l.length)
    (const : ∀ x ∈ l, c x = e) (sub : ∀ x ∈ l, Forest D gen h x) :
    Forest D gen (h+1) l.prod := by
  let a := partProd l 0 1
  have ca : c a = e := const _ (head l 0 (by omega))
  have id := read (a*a) a (by rw [map_mul,ca,idem])
  rw [D.wordMul,D.oldMul] at id
  let r : Ranges D (D.word a) (D.old a) l.length := {
    val := partProd l
    cat := fun ij jk _ => cat l ij jk
    word := fun ij jk => (read _ _ ((colPart c idem l const _ _ ij jk).trans ca.symm)).1
    old := fun ij jk => (read _ _ ((colPart c idem l const _ _ ij jk).trans ca.symm)).2 }
  rw [← whole l]
  exact .many r big id.1 id.2 (fun i hi => sub _ (head l i hi))

theorem splitAt {A Z : Type} (c : A → Z) (l : List A) (a b : List Z)
    (e : l.map c = a ++ b) :
    ∃ u v, u ++ v = l ∧ u.map c = a ∧ v.map c = b := by
  exact ⟨l.take a.length,l.drop a.length,List.take_append_drop _ _,
    by rw [List.map_take,e]; simp,by rw [List.map_drop,e]; simp⟩

theorem inkProd (c : W →* C) (l : List W) :
    ink C (FreeMonoid.ofList (l.map c)) = c l.prod := by
  induction l with
  | nil => simp [ink]
  | cons a l ih =>
    rw [List.prod_cons,map_mul,List.map_cons,show FreeMonoid.ofList (c a :: l.map c) =
      FreeMonoid.of (c a) * FreeMonoid.ofList (l.map c) from rfl,map_mul,ih]
    simp [ink]

theorem blocks (c : W →* C) (gen : W → Prop) (P : W → Prop)
    (gs : List (FreeMonoid C)) (l : List W) (e : l.map c = gs.prod.toList)
    (base : ∀ w ∈ l, gen w)
    (step : ∀ a ∈ gs, ∀ r : List W, (∀ x ∈ r, gen x) → r.map c = a.toList → P r.prod) :
    ∃ r : List W, r.prod = l.prod ∧ r.length = gs.length ∧ ∀ w ∈ r, P w := by
  induction gs generalizing l with
  | nil =>
    have emp : l = [] := List.map_eq_nil_iff.mp e
    exact ⟨[],by rw [emp],by simp⟩
  | cons a gs ih =>
    rw [List.prod_cons,FreeMonoid.toList_mul] at e
    obtain ⟨u,v,rfl,hu,hv⟩ := splitAt c l _ _ e
    obtain ⟨r,p,len,q⟩ := ih v hv (fun _ m => base _ (List.mem_append_right _ m))
      (fun _ m => step _ (List.mem_cons_of_mem _ m))
    refine ⟨u.prod::r,by rw [List.prod_cons,p,List.prod_append],by simp [len],?_⟩
    intro w m
    rcases List.mem_cons.mp m with f|f
    · subst w
      exact step _ List.mem_cons_self u (fun _ m => base _ (List.mem_append_left _ m)) hu
    · exact q _ f

theorem interpret {gen : W → Prop} {c : W →* C} (read : Reads D c)
    {h : Nat} {a} (f : Factor (ink C) (palette C) h a) (l : List W)
    (g : ∀ w ∈ l, gen w) (e : l.map c = a.toList) : Forest D gen h l.prod := by
  induction f generalizing l with
  | leaf m =>
    obtain ⟨a,rfl⟩ := m
    have len : l.length = 1 := by simpa using congrArg List.length e
    obtain ⟨x,ex⟩ := List.length_eq_one_iff.mp len
    rw [ex,List.prod_singleton]
    exact .leaf (g _ (by simp [ex]))
  | two _ _ ih jh =>
    rw [FreeMonoid.toList_mul] at e
    obtain ⟨u,v,rfl,hu,hv⟩ := splitAt c l _ _ e
    rw [List.prod_append]
    exact .two (ih _ (fun _ m => g _ (List.mem_append_left _ m)) hu)
      (jh _ (fun _ m => g _ (List.mem_append_right _ m)) hv)
  | @copies h a gs big idm fixed _ ih =>
    obtain ⟨r,p,len,q⟩ := blocks c gen (fun x => c x = a ∧ Forest D gen h x) gs l e g (by
      intro w hw v vg vc
      refine ⟨?_,ih w hw v vg vc⟩
      rw [← inkProd,vc,FreeMonoid.ofList_toList,fixed _ hw])
    rw [← p]
    exact repeatNode read idm r (by omega) (fun _ m => (q _ m).1) (fun _ m => (q _ m).2)

/-- The bound is uniform in the precision-dependent input monoid W.
No verifier, regular language over trees or secondary colouring is used. -/
theorem once (C : Type) [Monoid C] (M : Target U Y B) {h : Nat}
    (trees : ForestBound C h) :
    ∀ (W : Type) [Monoid W] (D : Input M W) (c : W →* C) (gen : W → Prop),
      Reads D c → gen 1 → (∀ w, gen w → Covered D 0 w) → h * stride M ≤ D.cap →
        ∀ l : List W, (∀ w ∈ l, gen w) → Covered D (h * stride M) l.prod := by
  intro W _ D c gen read one leaves cap l gs
  apply uniformCover leaves _ cap
  by_cases empty : l = []
  · rw [empty,List.prod_nil]; exact .leaf one
  exact interpret read (trees (l.map c) (by simpa using empty)) l gs rfl
#print axioms once
end Direct.Colour
