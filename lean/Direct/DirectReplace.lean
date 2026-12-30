import DirectUniversal
namespace Direct.Limits
open Shape
set_option autoImplicit false
variable {M X : Type} {B : Limits}

theorem coord {i n : Nat} {l : Letter M} (h : B.legal B.h i n l) (j : Nat) :
    (if i < j ∧ j ≤ B.h then l.params j ≤ n else l.params j = 0 ∧ (l.req j).length = 0) ∧
    (l.req j).length ≤ B.diagrams j (l.params j) := by
  generalize eq : B.h = d at h
  cases d with
  | zero => exact False.elim h
  | succ d =>
    rw [legal] at h
    rw [← eq]
    exact ⟨(h j).1,(h j).2.1⟩

theorem depth (d : Nat) {i n : Nat} {l : Letter M} (hi : i ≤ B.h)
    (room : B.h < i+d) (h : B.legal B.h i n l) : B.legal d i n l := by
  induction d generalizing i n l with
  | zero => omega
  | succ d ih =>
    rw [legal]
    intro j
    refine ⟨(coord h j).1,(coord h j).2,?_⟩
    intro t m
    have p := (coord h j).1
    have valid : i < j ∧ j ≤ B.h := by
      by_cases e : i < j ∧ j ≤ B.h
      · exact e
      · rw [if_neg e] at p
        exact False.elim ((List.ne_nil_of_mem m) (List.eq_nil_of_length_eq_zero p.2))
    have ft := (B.nested i n h j).2 _ m
    exact ⟨ft.1,all_imp _ ft.2 (fun _ u => ⟨u.1,fun _ r =>
      ih valid.2 (by omega) (u.2 _ r)⟩)⟩

theorem shortCmp (c : Nat → Nat) (d e : Nat) {i n : Nat} {a b : Letter M}
    (h : B.legal d i n a) (m : Letter.cmp c e a b) : Letter.cmp c d a b := by
  induction d generalizing e i n a b with
  | zero => exact False.elim h
  | succ d ih =>
    cases e with
    | zero => exact False.elim m
    | succ e =>
      rw [legal] at h
      rw [Letter.cmp] at m ⊢
      refine ⟨m.1,m.2.1,?_⟩
      intro j t u
      obtain ⟨s,r,z⟩ := m.2.2 j _ u
      exact ⟨_,r,mapsTree (mapsList (fun _ _ => ih e)) _ _
        (all_imp _ ((h j).2.2 t u).2 (fun _ q => q.2)) z⟩

theorem emptyOutside {i n : Nat} {l : Letter M} (h : B.legal B.h i n l) {j : Nat}
    (out : j ∉ above B.h i) : l.params j = 0 ∧ l.req j = [] := by
  have w := (coord h j).1
  rw [if_neg (fun e => out (mem_above.mpr e))] at w
  exact ⟨w.1,List.eq_nil_of_length_eq_zero w.2⟩

theorem construct {i n : Nat} {l : Letter M} (mem : i ∈ low B.h)
    (outside : ∀ j, j ∉ above B.h i → l.params j = 0 ∧ l.req j = [])
    (inside : ∀ j ∈ above B.h i, l.params j ≤ n ∧
      (l.req j).length ≤ B.diagrams j (l.params j) ∧ ∀ d ∈ l.req j, B.fits j (l.params j) d) :
    B.legal B.h i n l := by
  obtain ⟨lo,hi⟩ := low_mem.mp mem
  obtain ⟨d,eq⟩ : ∃ d, B.h = d+1 := ⟨B.h-1,by omega⟩
  rw [eq,legal]
  intro j
  by_cases e : j ∈ above B.h i
  · obtain ⟨ij,jh⟩ := mem_above.mp e
    obtain ⟨bd,sz,f⟩ := inside j e
    rw [if_pos ⟨ij,jh⟩]
    exact ⟨bd,sz,fun t m => ⟨(f t m).1,all_imp _ (f t m).2 (fun _ w =>
      ⟨w.1,fun a r => depth d jh (by omega) (w.2 a r)⟩)⟩⟩
  · obtain ⟨a,b⟩ := outside j e
    simp [a,b,Every]

theorem compare {i n : Nat} {a b : Letter M} {c : Nat → Nat}
    (h : B.legal B.h i n a) (im : a.image = b.image)
    (params : ∀ j, c (a.params j) = b.params j)
    (cp : ∀ j, Copy (into B.h c) (a.req j) (b.req j)) :
    Letter.cmp c B.h a b := by
  generalize eq : B.h = d at h ⊢
  cases d with
  | zero => exact False.elim h
  | succ d =>
    rw [legal] at h
    rw [Letter.cmp]
    refine ⟨im,params,?_⟩
    intro j t ht
    obtain ⟨s,m,u⟩ := cp j t ht
    exact ⟨s,m,mapsTree (mapsList (fun _ _ => shortCmp c d B.h)) _ _
      (all_imp _ ((h j).2.2 t ht).2 (fun _ w => w.2)) u⟩

end Direct.Limits
