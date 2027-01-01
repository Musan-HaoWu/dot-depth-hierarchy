/- The polynomial closure arguments are adapted from the TCS178
precision file. They apply to any base with finite rectangle decompositions. -/
import DirectLanguages

open Set LanguageBase.Generation LanguageBase.Generation.Ordinary
open LanguageBase.Generation.Effective
open scoped Pointwise

namespace DirectTests
/-- Alphabet size, height, input automaton and base automaton. -/
abbrev Input := ℕ × ℕ × Program × Program

namespace Precision
open ProWords
variable {A : Type} {F G : Languages A} {S T : Set (FreeMonoid A)}

/-- Splitting at a marked position. Each of the two original lists of
markers determines which gaps are crossed and which marker, if any, coincides. -/
def Rect (F : Languages A) (L : Set (FreeMonoid A)) (a : A) :=
  ∃ D : Set (Set (FreeMonoid A) × Set (FreeMonoid A)), D.Finite ∧
    (∀ d ∈ D, d.1 ∈ F ∧ d.2 ∈ F) ∧ ∀ u v, u * FreeMonoid.of a * v ∈ L ↔
      ∃ d ∈ D, u ∈ d.1 ∧ v ∈ d.2

theorem mark_mem {a : A} {w : FreeMonoid A} :
    w ∈ S * {FreeMonoid.of a} * T ↔
    ∃ s ∈ S, ∃ t ∈ T, s * FreeMonoid.of a * t = w := by
  constructor
  · rintro ⟨_,⟨s,hs,_,rfl,rfl⟩,t,ht,rfl⟩
    exact ⟨s,hs,t,ht,rfl⟩
  · rintro ⟨s,hs,t,ht,rfl⟩
    exact ⟨_,⟨s,hs,_,rfl,rfl⟩,t,ht,rfl⟩

private theorem splitHead (w : FreeMonoid A) :
    w = 1 ∨ ∃ a v, w = FreeMonoid.of a * v := by
  change FreeMonoid.ofList w.toList = 1 ∨ ∃ a v, FreeMonoid.ofList w.toList = FreeMonoid.of a * v
  cases w.toList with
  | nil => exact .inl rfl
  | cons a l => exact .inr ⟨a,FreeMonoid.ofList l,rfl⟩

theorem interleave {a b : A} {u v s t : FreeMonoid A}
    (e : s * FreeMonoid.of b * t = u * FreeMonoid.of a * v) :
    (a = b ∧ u = s ∧ v = t) ∨
    (∃ w, s = u * FreeMonoid.of a * w ∧ v = w * FreeMonoid.of b * t) ∨
    ∃ w, u = s * FreeMonoid.of b * w ∧ t = w * FreeMonoid.of a * v := by
  rw [mul_assoc,mul_assoc] at e
  obtain ⟨w,⟨p,q⟩|⟨p,q⟩⟩ := ordinary_cuts e
  · rcases splitHead w with rfl|⟨c,w,rfl⟩
    · rw [mul_one] at p
      rw [one_mul] at q
      obtain ⟨h,g⟩ := List.cons.inj (show a :: v.toList = b :: t.toList from congrArg FreeMonoid.toList q)
      exact .inl ⟨h,p.symm,FreeMonoid.toList.injective g⟩
    · obtain ⟨h,g⟩ := List.cons.inj (show a :: v.toList = c :: (w * (FreeMonoid.of b * t)).toList from
        congrArg FreeMonoid.toList q)
      subst c
      exact .inr (.inl ⟨w,p.trans (mul_assoc _ _ _).symm,
        (FreeMonoid.toList.injective g).trans (mul_assoc _ _ _).symm⟩)
  · rcases splitHead w with rfl|⟨c,w,rfl⟩
    · rw [mul_one] at p
      rw [one_mul] at q
      obtain ⟨h,g⟩ := List.cons.inj (show b :: t.toList = a :: v.toList from congrArg FreeMonoid.toList q)
      exact .inl ⟨h.symm,p,(FreeMonoid.toList.injective g).symm⟩
    · obtain ⟨h,g⟩ := List.cons.inj (show b :: t.toList = c :: (w * (FreeMonoid.of a * v)).toList from
        congrArg FreeMonoid.toList q)
      subst c
      exact .inr (.inr ⟨w,p.trans (mul_assoc _ _ _).symm,
        (FreeMonoid.toList.injective g).trans (mul_assoc _ _ _).symm⟩)

theorem polyRect (rect : ∀ U ∈ F, ∀ a, Rect F U a) (h : Polynomial F S)
    (a : A) : Rect (pol F) S a := by
  classical
  have aux (L) (m : Polynomial F L) :
      Polynomial F L ∧ Rect (pol F) L a := by
    apply Polynomial.induct (P := fun R =>
      Polynomial F R ∧ Rect (pol F) R a) _ _ _ _ m
    · exact ⟨.none,∅,by simp⟩
    · intro L hL
      obtain ⟨d,f,g,z⟩ := rect _ hL a
      exact ⟨.single (.gap hL),d,f,fun e p => ⟨Polynomial.single (.gap (g e p).1),
        Polynomial.single (.gap (g e p).2)⟩,z⟩
    · rintro L R ⟨l,d,f,g,z⟩ ⟨r,e,f',g',z'⟩
      refine ⟨l.union r,d ∪ e,f.union f',fun w m => m.elim (g w) (g' w),?_⟩
      intro u v
      simp only [mem_union,z,z',or_and_right,exists_or]
    · rintro b L R ⟨l,d,f,g,z⟩ ⟨r,e,f',g',z'⟩
      let left := fun p : Set (FreeMonoid A) × Set (FreeMonoid A) =>
        (p.1,p.2 * {FreeMonoid.of b} * R)
      let right := fun p : Set (FreeMonoid A) × Set (FreeMonoid A) =>
        (L * {FreeMonoid.of b} * p.1,p.2)
      let eq := {p : Set (FreeMonoid A) × Set (FreeMonoid A) | p = (L,R) ∧ a = b}
      have fin : eq.Finite := (finite_singleton (L,R)).subset (fun _ m => m.1)
      refine ⟨Polynomial.mark b l r,eq ∪ left '' d ∪ right '' e,
        (fin.union (f.image _)).union (f'.image _),?_,?_⟩
      · rintro _ ((⟨rfl,_⟩|⟨p,hp,rfl⟩)|⟨p,hp,rfl⟩)
        · exact ⟨l,r⟩
        · exact ⟨(g p hp).1,Polynomial.mark b (g p hp).2 r⟩
        · exact ⟨Polynomial.mark b l (g' p hp).1,(g' p hp).2⟩
      intro u v
      rw [mark_mem]
      constructor
      · rintro ⟨s,hs,t,ht,both⟩
        rcases interleave both with ⟨rfl,rfl,rfl⟩|⟨w,rfl,rfl⟩|⟨w,rfl,rfl⟩
        · exact ⟨(L,R),.inl (.inl ⟨rfl,rfl⟩),hs,ht⟩
        · obtain ⟨p,hp,q,k⟩ := (z _ _).mp hs
          exact ⟨left p,.inl (.inr ⟨_,hp,rfl⟩),q,mark_mem.mpr ⟨_,k,_,ht,rfl⟩⟩
        · obtain ⟨p,hp,q,k⟩ := (z' _ _).mp ht
          exact ⟨right p,.inr ⟨_,hp,rfl⟩,mark_mem.mpr ⟨_,hs,_,q,rfl⟩,k⟩
      · rintro ⟨_,((⟨rfl,rfl⟩|⟨p,hp,rfl⟩)|⟨p,hp,rfl⟩),hu,hv⟩
        · exact ⟨_,hu,_,hv,rfl⟩
        · obtain ⟨w,hw,t,ht,rfl⟩ := mark_mem.mp hv
          exact ⟨_,(z u w).mpr ⟨p,hp,hu,hw⟩,t,ht,by simp only [mul_assoc]⟩
        · obtain ⟨s,hs,w,hw,rfl⟩ := mark_mem.mp hu
          exact ⟨s,hs,_,(z' w v).mpr ⟨p,hp,hw,hv⟩,by simp only [mul_assoc]⟩
  exact (aux S h).2

theorem polyUnion {Y : Type} {D : Set Y} (fin : D.Finite)
    (f : Y → Set (FreeMonoid A)) (p : ∀ y ∈ D, Polynomial F (f y)) :
    Polynomial F (⋃ y ∈ D, f y) := by
  induction D,fin using Set.Finite.induction_on with
  | empty => simp; exact .none
  | @insert y d _ _ ih =>
    rw [biUnion_insert]
    exact .union (p y (mem_insert _ _)) (ih (fun z m => p _ (mem_insert_of_mem _ m)))

theorem shuffle {G : Languages A} (spl : ∀ T ∈ G, ∀ a, Rect G T a)
    (base : ∀ S ∈ F, ∀ T ∈ G, Polynomial F (S ∩ T)) (h : Polynomial F S) :
    ∀ T ∈ G, Polynomial F (S ∩ T) := by
  apply Polynomial.induct (P := fun L => ∀ T ∈ G, Polynomial F (L ∩ T)) _ base _ _ h
  · intro T _
    rw [empty_inter]
    exact .none
  · intro L R l r T m
    rw [union_inter_distrib_right]
    exact .union (l T m) (r T m)
  · intro a L R l r T m
    obtain ⟨d,fin,ok,cut⟩ := spl T m a
    let f := fun p : Set (FreeMonoid A) × Set (FreeMonoid A) =>
      (L ∩ p.1) * {FreeMonoid.of a} * (R ∩ p.2)
    have eq : L * {FreeMonoid.of a} * R ∩ T = ⋃ p ∈ d, f p := by
      ext w
      constructor
      · rintro ⟨e,t⟩
        obtain ⟨u,hu,v,hv,rfl⟩ := mark_mem.mp e
        obtain ⟨p,hp,g,j⟩ := (cut _ _).mp t
        exact mem_iUnion₂.mpr ⟨p,hp,mark_mem.mpr ⟨u,⟨hu,g⟩,v,⟨hv,j⟩,rfl⟩⟩
      · intro g
        obtain ⟨p,hp,b⟩ := mem_iUnion₂.mp g
        obtain ⟨u,⟨hu,q⟩,v,⟨hv,z⟩,rfl⟩ := mark_mem.mp b
        exact ⟨mark_mem.mpr ⟨_,hu,_,hv,rfl⟩,(cut _ _).mpr ⟨p,hp,q,z⟩⟩
    rw [eq]
    exact polyUnion fin f (fun _ p => Polynomial.mark a (l _ (ok _ p).1) (r _ (ok _ p).2))

variable {L R : Set (FreeMonoid A)}
theorem pol_inter (rect : ∀ U ∈ F, ∀ a, Rect F U a)
    (meet : ∀ ⦃U V⦄, U ∈ F → V ∈ F → U ∩ V ∈ F)
    (s : Polynomial F L) (t : Polynomial F R) : Polynomial F (L ∩ R) := by
  apply shuffle (G := pol F) (fun _ h => polyRect rect h) _ s R t
  intro S hs T ht
  rw [inter_comm]
  exact shuffle (G := F) (fun _ h => rect _ h)
    (fun _ a _ b => .single (.gap (meet a b))) ht _ hs

end Precision
end DirectTests
