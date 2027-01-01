import DirectSystem
namespace Direct.Limits.Levels
set_option autoImplicit false
open Shape
variable {M W : Type} [TCS178.Sem M] {B : Limits} (D : Levels B M W)

theorem offers : (D.assemble).Offers B (Pool.index D.values) := by
  intro i k x l lo hi _
  have mem : i ∈ low B.h := low_mem.mpr ⟨lo,hi⟩
  have outside {n} (hl : B.legal B.h i n l) (j) (t) (m : t ∈ l.req j) : j ∈ above B.h i := by
    by_cases e : j ∈ above B.h i
    · exact e
    · rw [(emptyOutside hl e).2] at m; contradiction
  constructor
  · rintro ⟨⟨n,h⟩,s⟩
    obtain ⟨im,tr,b,jb,hold⟩ := ((D.seq k).fixed i mem n l h _).mp s
    rw [D.img] at im
    refine ⟨⟨n,h⟩,congrArg (Pool.index D.values) im.symm,?_,_,⟨_,jb,rfl⟩,?_⟩
    · intro j _ t m
      exact (D.same _ _ _ x ((B.nested _ _ h j).2 t m)).mpr (tr _ t m)
    · exact fun j e le t m => ⟨e,hold j le t m⟩
  · rintro ⟨⟨n,h⟩,im,tr,_,⟨b,jb,rfl⟩,hold⟩
    have eq : D.image x = l.image := Pool.index_inj (D.all _) (D.all _) im
    refine ⟨⟨n,h⟩,((D.seq k).fixed i mem n l h _).mpr
      ⟨eq.symm.trans (D.img _ _).symm,?_,b,jb,?_⟩⟩
    · intro j t m
      exact (D.same _ _ _ x ((B.nested _ _ h j).2 t m)).mp (tr j (outside h _ _ m) t m)
    · exact fun j le t m => (hold j (outside h _ _ m) le t m).2

noncomputable def profiles : Profiles D.assemble where
  E :=
    { tag := fun p x => Pool.index (D.points p) ((D.seq p).eval x)
      bound := fun p => (D.points p).length
      size := fun _ _ => Pool.index_lt (D.allPoints _ _)
      lower := by
        intro p d hp pd x y e
        have h := Pool.index_inj (D.allPoints _ _) (D.allPoints _ _) e
        have r := congrArg (D.forget p d) h
        rw [D.comm _ _ hp pd,D.comm _ _ hp pd] at r
        exact congrArg (Pool.index _) r }
  color := by
    intro p x y _ e
    have r := Pool.index_inj (D.allPoints p _) (D.allPoints p _) e
    have t := congrArg (D.seq p).img r
    rw [D.img,D.img] at t
    exact congrArg (Pool.index D.values) t
  le := by
    intro p x y i _ e
    have r : (D.seq p).eval x = (D.seq p).eval y :=
      Pool.index_inj (D.allPoints p _) (D.allPoints p _) e
    change ((D.seq p).stage.V i).le p _ _
    rw [r]
    exact ((D.seq p).stage.V i).refl p _
  keep := by
    intro p x y i l _ e h
    have r : (D.seq p).eval x = (D.seq p).eval y :=
      Pool.index_inj (D.allPoints p _) (D.allPoints p _) e
    exact ⟨h.1,r ▸ h.2⟩
  drop := fun _ _ _ _ _ hp pd => D.lowerSup _ _ _ hp pd _ _
  same := by
    rintro p x y I n f _ e ⟨c,jc,rfl⟩
    have r : (D.seq p).eval x = (D.seq p).eval y :=
      Pool.index_inj (D.allPoints p _) (D.allPoints p _) e
    exact ⟨_,r ▸ jc,rfl⟩
  reset := by
    rintro p x H n m f ⟨c,jc,rfl⟩
    let r := fun i => decide (m i ≠ n i)
    have h := TCS178.reset r m jc
    have a : TCS178.replaceN r m n = m := by
      funext i
      by_cases e : m i = n i <;> simp [r,TCS178.replaceN,e]
    rw [a] at h
    refine ⟨_,⟨_,h,rfl⟩,?_⟩
    intro i hi eq t v
    exact ⟨hi,by simpa [r,TCS178.replaceB,eq] using v.2⟩

/-- All other ingredients follow from the finite quotients. -/
theorem existsCertificate (one : D.One) : ∃ p, (D.assemble).Certificate p := by
  apply Tower.search D.profiles (D.liftOne one) D.all (Pool.index D.values) (fun _ _ _ e => e) (D.offers)
  intro j N p n x f h i d e
  obtain ⟨_,b,hb,rfl⟩ := h
  exact ⟨e.1,(true_label _ hb _ _ e.2).1⟩

/-- Legal certificate letters use the separate bound of each higher grade. -/
def allowed (N : Params) (i : Nat) (l : Letter M) :=
  B.legal B.h i (N i) l ∧ ∀ j ∈ above B.h i, l.params j ≤ N j

theorem wide (N : Params) (i) (hi : i ∈ low B.h) (k : Nat) (hk : 1 ≤ k)
    (x : W) (d : Dia M) (h : d.All (Every (allowed (B := B) N i)))
    (rd : (D.view i).Real k x d) (room : D.r k ≤ N i) :
    ∃ e, B.fits i (N i) e ∧ (D.view i).Real k x e ∧ into B.h d e := by
  obtain ⟨e,g⟩ := (D.space k hk).unbounded i hi (N i) (by omega) ((D.seq k).eval x)
  have legal := all_imp d h (fun _ t l m => (t l m).1)
  exact ⟨e,g.1,(D.same _ _ _ x g.1).mpr g.2.1,
    g.wide legal ((D.sameReal _ _ _ _ _ legal).mp rd)⟩

noncomputable def reading (N : Params) (defaultM : M) :
    (D.assemble).Reading N where
  decode i := D.values[i]?.getD defaultM
  allowed := allowed (B := B) N
  unbounded := D.wide N
  earlier := fun i _ k m => D.lowerSup i k m
  input := by
    intro i hi k hk x l hl s upper
    obtain ⟨_,im,_,f,jf,c⟩ := (D.offers i k x l (low_mem.mp hi).1 (low_mem.mp hi).2 hk).mp s
    refine ⟨?_,f,⟨?_,jf⟩,fun j m t u => c j m (Nat.le_trans (hl.2 j m) (upper j m)) t u⟩
    · rw [im]
      have a := D.all l.image
      open Classical in
        exact show D.values[List.idxOf l.image D.values]?.getD defaultM = l.image from by
          rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem a),List.getElem_idxOf]
          rfl
    · intro j
      split
      · exact hl.2 _ (by assumption)
      · exact (emptyOutside hl.1 (by assumption)).1

#print axioms existsCertificate
end Direct.Limits.Levels
