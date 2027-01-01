import V7Hierarchy
import V7Positions

/-! # The cut comparison is exactly the polynomial preorder -/
namespace Direct.Words
open LanguageBase.Generation LanguageBase.Generation.Ordinary
open TCS178 Set DirectTests.Precision
open scoped Pointwise
set_option autoImplicit false
variable {A M : Type} {L R : Lang A}

/-- A finite family of conjuncts with a fixed seed. -/
theorem meets {P : Lang A → Prop} (seed : P L)
    (meet : ∀ ⦃U V⦄, P U → P V → P (U ∩ V))
    {S : Set (Lang A)} (fin : S.Finite) (each : ∀ U ∈ S, P U) :
    P {x | x ∈ L ∧ ∀ U ∈ S, x ∈ U} := by
  induction S,fin using Set.Finite.induction_on with
  | empty => simpa
  | @insert a s _ _ ih =>
    have g := meet (ih (fun U m => each U (mem_insert_of_mem _ m))) (each a (mem_insert _ _))
    exact (show {x | x ∈ L ∧ ∀ U ∈ s, x ∈ U} ∩ a = {x | x ∈ L ∧ ∀ U ∈ Insert.insert a s, x ∈ U} by
      ext w; simp [and_assoc,and_left_comm,and_comm]) ▸ g

namespace Input
variable [Finite A] [Finite M] (X : Input A M) {i : Nat}

/-- The preceding grade is a union of finite congruence algebras. -/
def Complete (i : Nat) := ∀ n L, Sat X.η i n L → L ∈ level X.η i

theorem rectangles (c : X.Complete i) (h : L ∈ level X.η i) (a : A) :
    Rect (level X.η i) L a := by
  obtain ⟨n,s⟩ := sound X.basis _ _ h
  let B := block X.η i n
  let D := {p : Lang A × Lang A | ∃ u v, p = (B u,B v) ∧ u*FreeMonoid.of a*v ∈ L}
  have e := X.finiteBlocks i n
  refine ⟨D,(e.prod e).subset ?_,?_,?_⟩
  · rintro _ ⟨u,v,rfl,_⟩
    exact ⟨⟨u,rfl⟩,⟨v,rfl⟩⟩
  · rintro _ ⟨u,v,rfl,_⟩
    exact ⟨c n _ (block_sat X.basis u),c n _ (block_sat X.basis v)⟩
  intro u v
  have g := ((series X.basis i).law n).both
  constructor
  · intro l
    exact ⟨(B u,B v),⟨u,v,rfl,l⟩,g.refl _,g.refl _⟩
  rintro ⟨_,⟨x,y,rfl,m⟩,l,r⟩
  exact (s _ _ (g.mul (g.mul l (g.refl _)) r)).mp m

theorem inter (c : X.Complete i) (l : Polynomial (level X.η i) L)
    (r : Polynomial (level X.η i) R) : Polynomial (level X.η i) (L ∩ R) :=
  pol_inter (fun _ g => X.rectangles c g) (fun _ _ => level_meet) l r

/-- The lower-grade class and one marked product per position suffice. -/
theorem principal (c : X.Complete i) (n) (x : FreeMonoid A) :
    Polynomial (level X.η i) (up X.η (i+1) n x) := by
  induction n generalizing x with
  | zero => exact .single (.gap (c 0 _ (block_sat X.basis x)))
  | succ n ih =>
    let U := up X.η (i+1) n
    let T := {L : Lang A | ∃ (a : A) (s t : FreeMonoid A),
      x.toList = join (some a) s.toList t.toList ∧ L = U s * {FreeMonoid.of a} * U t}
    have d := X.finiteUp (i+1) n
    have fin : T.Finite := by
      let F := fun p : A × Lang A × Lang A => p.2.1 * {FreeMonoid.of p.1} * p.2.2
      apply (((Set.finite_univ (α := A)).prod (d.prod d)).image F).subset
      rintro _ ⟨a,s,t,_,rfl⟩
      exact ⟨(a,U s,U t),⟨mem_univ _,⟨s,rfl⟩,⟨t,rfl⟩⟩,rfl⟩
    have all : ∀ L ∈ T, Polynomial (level X.η i) L := by
      rintro _ ⟨a,s,t,_,rfl⟩
      exact Polynomial.mark a (ih s) (ih t)
    have eq : up X.η (i+1) (n+1) x =
        {y | y ∈ block X.η i (n+1) x ∧ ∀ L ∈ T, y ∈ L} := by
      ext y
      change rel X.η (i+1) (n+1) x.toList y.toList ↔ _
      rw [at_positions X.basis]
      constructor
      · rintro ⟨b,h⟩
        refine ⟨b,?_⟩
        rintro _ ⟨a,s,t,e,rfl⟩
        obtain ⟨u,v,f,l,r⟩ := h a _ _ e
        exact mark_mem.mpr ⟨FreeMonoid.ofList u,l,FreeMonoid.ofList v,r,
          FreeMonoid.toList.injective ((marked a _ _).trans f.symm)⟩
      rintro ⟨b,h⟩
      refine ⟨b,?_⟩
      intro a s t e
      let u := FreeMonoid.ofList s
      let v := FreeMonoid.ofList t
      obtain ⟨w,l,z,r,rfl⟩ := mark_mem.mp (h (U u * {FreeMonoid.of a} * U v) ⟨a,u,v,e,rfl⟩)
      exact ⟨w.toList,z.toList,marked a w z,l,r⟩
    rw [eq]
    exact meets (P := Polynomial (level X.η i))
      (.single (.gap (c (n+1) _ (block_sat X.basis x))))
      (fun _ _ => X.inter c) fin all

#print axioms principal
end Input
end Direct.Words
