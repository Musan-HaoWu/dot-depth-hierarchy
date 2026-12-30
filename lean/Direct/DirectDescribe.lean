import DirectSearch
namespace Direct.Limits.Levels
set_option autoImplicit false
open Shape Tower
variable {M W : Type} [TCS178.Sem M] {B : Limits}

omit [TCS178.Sem M] in
theorem describe {i k n : Nat} {N : Params} (le : n ≤ N i)
    {V : View W (Letter M)} {x : W} {t : Concrete M} (gr : t.root.grade = i)
    (sz : Sized B.h N t) (raw : Wide V k (B.legal B.h i n) x t) :
    Wide V k (allowed (B := B) N i) x t := by
  cases t with
  | node v cs =>
    obtain ⟨y,l,xy,s,leg,rep,kids⟩ := chooseRoot raw
    rw [Sized,Rose.All] at sz
    change v.grade = i at gr
    have a : allowed (B := B) N i l := by
      refine ⟨widen le leg,?_⟩
      intro j m
      rw [← rep.2]
      exact sz.1.2 j (by rw [gr]; exact m)
    refine guardDescription a rep xy s ?_
    intro u m
    rcases kids u m with ⟨e,h⟩|h
    · exact .inl ⟨e,describe le (e.trans gr) (sz.2 _ m) h⟩
    · exact .inr h
termination_by sizeOf t
decreasing_by
  have lt := List.sizeOf_lt_of_mem m
  simp_wf; subst_vars; try simp only [Rose.node.sizeOf_spec]
  omega

variable (D : Levels B M W)
theorem decoded (N : Params) (s : M) (w) :
    (D.reading N s).decode ((D.assemble).α w) = D.image w := by
  open Classical in
    exact show D.values[List.idxOf (D.image w) D.values]?.getD s = D.image w from by
      rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem (D.all _)),List.getElem_idxOf]
      rfl

def Tables (B : Limits) (M : Type) :=
  ∀ i ∈ low B.h, ∀ n, ∃ ds : List (Dia M),
    ds.length ≤ B.diagrams i n ∧ ∀ d, B.fits i n d → d ∈ ds

open Classical in
omit [TCS178.Sem M] in
theorem listing (table : Tables B M) (j) (h : j ∈ low B.h) (n) (f : Dia M → Prop)
    (fit : ∀ d, f d → B.fits j n d) :
    ∃ ds : List (Dia M), ds.length ≤ B.diagrams j n ∧ ∀ d, d ∈ ds ↔ f d := by
  obtain ⟨ds,b,e⟩ := table j h n
  refine ⟨ds.filter (fun t => decide (f t)),Nat.le_trans (List.length_filter_le ..) b,?_⟩
  intro d
  simp only [List.mem_filter,decide_eq_true_eq]
  exact ⟨And.right,fun w => ⟨e d (fit d w),w⟩⟩

theorem listGuard (table : Tables B M)
    {p} (c : (D.assemble).Certificate p) (defaultM : M)
    {x : W} {f : Family M} {n : Params}
    (j : D.relation ((D.assemble).bounds p 1) (low B.h) n x f)
    (bd : ∀ i ∈ low B.h, n i ≤ (D.assemble).bounds p i)
    (q) (m : q ∈ low B.h) :
    Listed (D.assemble) p (D.reading ((D.assemble).bounds p) defaultM) x f n q := by
  let A := D.assemble
  let N := A.bounds p
  let H := above B.h q
  let u := restrictN B.h q n
  obtain ⟨lo,hi⟩ := low_mem.mp m
  have hk : 1 ≤ N 1 := by
    have b := c.1 1 (low_mem.mpr ⟨by omega,by change 1 ≤ B.h; omega⟩)
    exact Nat.le_trans b.1 (Nat.le_trans (Nat.le_of_lt (A.large _ b.1).1) (A.large _ b.1).2)
  have incl (i) (g : i ∈ H) : i ∈ low B.h := by
    obtain ⟨l,h⟩ := mem_above.mp g
    exact low_mem.mpr ⟨by omega,h⟩
  have num (i) (g : i ∈ H) : u i = n i := if_pos g
  have read (i) (g : i ∈ H) := listing table i (incl _ g) (n i) (f i)
    (fun d h => ((D.sound j _ (incl _ g)).2 d h).1)
  let req := fun i => if g : i ∈ H then Classical.choose (read i g) else []
  let l := Letter.mk (D.image x) u req
  have spec (i) (g : i ∈ H) :
      (l.req i).length ≤ B.diagrams i (n i) ∧ ∀ d, d ∈ l.req i ↔ f i d := by
    change (req i).length ≤ _ ∧ ∀ d, d ∈ req i ↔ _
    unfold req
    rw [dif_pos g]
    exact Classical.choose_spec (read i g)
  have param (i) (g : i ∈ H) : l.params i = n i := num _ g
  have bound (i) (g : i ∈ H) : l.params i ≤ N i :=
    (param _ g).symm ▸ bd i (incl _ g)
  have ok : B.legal B.h q (N q) l := by
    apply construct m
    · intro i g
      change u i = 0 ∧ req i = []
      exact ⟨if_neg g,dif_neg g⟩
    · intro i g
      obtain ⟨lt,h⟩ := mem_above.mp g
      rw [param i g]
      exact ⟨Nat.le_trans (bd i (incl _ g)) (antitone c q i lo (by omega) h),
        (spec i g).1,fun t r => ((D.sound j i (incl _ g)).2 t ((spec i g).2 t |>.mp r)).1⟩
  obtain ⟨b,jb,keep⟩ := D.project (I := H) (n := u) hk (Nat.le_refl _) j
    (fun i g => ⟨incl i g,num i g⟩)
  refine ⟨l,⟨ok,bound⟩,?_,(D.decoded N defaultM x).symm,rfl,
    fun i g d e => ((spec i g).2 d).mpr e⟩
  apply (D.offers q (N 1) x l lo hi hk).mpr
  refine ⟨⟨_,ok⟩,rfl,?_,b,jb,?_⟩
  · exact fun i g t r => ((D.sound j _ (incl i g)).2 t (((spec i g).2 t).mp r)).2
  · exact fun i g _ t r => keep i g t (((spec i g).2 t).mp r)

#print axioms listGuard
end Direct.Limits.Levels
