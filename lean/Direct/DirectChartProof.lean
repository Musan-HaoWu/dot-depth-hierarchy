import DirectChart
open LanguageBase.Generation LanguageBase.Generation.Ordinary
open LanguageBase.Generation.Effective
namespace DirectTests.Finite
open Direct Primrec
set_option autoImplicit false
set_option maxHeartbeats 600000
variable {X : Type} [Primcodable X] {a d : ℕ}

def middle (b : Option (Fin a)) : C := b.toList.map Fin.val

theorem middle_inj : Function.Injective (@middle a) := by
  intro u v e
  have g : u.toList = v.toList := List.map_injective_iff.mpr Fin.val_injective e
  cases u <;> cases v <;> simp_all

theorem middle_short (b : Option (Fin a)) : (middle b).length ≤ 1 := by
  cases b <;> simp [middle]

theorem encode_split (x : Word a) (b : Option (Fin a)) (s t : List (Fin a))
    (h : x.toList = Words.join b s t) :
    code (FreeMonoid.ofList s) ++ (middle b ++ code (FreeMonoid.ofList t)) = code x := by
  simp only [code,middle,h,Words.join,List.map_append,FreeMonoid.toList_ofList]

theorem decode_split {w : Word a} {s m t : C}
    (l : m.length ≤ 1) (e : s ++ (m ++ t) = code w) :
    ∃ (b : Option (Fin a)) (u v : Word a), w.toList = Words.join b u.toList v.toList ∧
      code u = s ∧ middle b = m ∧ code v = t := by
  obtain ⟨x,y,g,p,f⟩ := List.append_eq_map_iff.mp e
  obtain ⟨z,r,h,k,j⟩ := List.append_eq_map_iff.mp f.symm
  have zl : z.length ≤ 1 := by simpa [← k] using l
  obtain ⟨b,rfl⟩ : ∃ b : Option (Fin a), b.toList = z := by
    cases z with
    | nil => exact ⟨none,rfl⟩
    | cons c z =>
      have q : z = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at zl; omega)
      exact ⟨some c,by rw [q]; rfl⟩
  exact ⟨b,FreeMonoid.ofList x,FreeMonoid.ofList r,by rw [g,h];rfl,p,k,j⟩

theorem bounded {s m t : C} {w : Word a} (le : (code w).length ≤ d)
    (e : s++(m++t) = code w) : s.length ≤ d ∧ m.length ≤ d ∧ t.length ≤ d := by
  rw [← e,List.length_append,List.length_append] at le
  omega

theorem cuts_iff {R : C → C → Prop} {P : Words.Relation (Fin a)} {u v : Word a}
    (hu : (code u).length ≤ d) (hv : (code v).length ≤ d)
    (ok : ∀ s t : Word a, (code s).length ≤ d → (code t).length ≤ d →
      (R (code s) (code t) ↔ P s.toList t.toList)) :
    cuts (box a d) R (code u) (code v) ↔ Words.Matches P u.toList v.toList := by
  constructor
  · intro l b s t w
    let x := FreeMonoid.ofList s
    let y := FreeMonoid.ofList t
    have e := encode_split u b s t w
    obtain ⟨xs,bs,ys⟩ := bounded hu e
    have mem : (code x,middle b,code y) ∈ (box a d).product ((box a d).product (box a d)) :=
      List.mem_product.mpr ⟨inside x xs,List.mem_product.mpr
        ⟨inside (FreeMonoid.ofList b.toList) bs,inside y ys⟩⟩
    obtain ⟨⟨z,r⟩,_,eq,p,q⟩ := l _ mem ⟨middle_short b,e⟩
    obtain ⟨a',v₁,v₂,g,rfl,h,rfl⟩ := decode_split (middle_short b) eq
    have := middle_inj h
    subst a'
    obtain ⟨sz,_,sr⟩ := bounded hv eq
    exact ⟨_,_,g,(ok x v₁ xs sz).mp p,(ok y v₂ ys sr).mp q⟩
  · rintro l ⟨s,m,t⟩ _ ⟨len,e⟩
    obtain ⟨b,x,y,u',rfl,rfl,rfl⟩ := decode_split (w := u) (s := s) (m := m) (t := t) len e
    obtain ⟨xs,_,ys⟩ := bounded hu e
    obtain ⟨z,r,g,p,q⟩ := l b _ _ u'
    let z' := FreeMonoid.ofList z
    let r' := FreeMonoid.ofList r
    have eq := encode_split v b z r g
    obtain ⟨sz,_,sr⟩ := bounded hv eq
    exact ⟨(code z',code r'),List.mem_product.mpr ⟨inside z' sz,inside r' sr⟩,eq,
      (ok x z' xs sz).mpr p,(ok y r' ys sr).mpr q⟩

end DirectTests.Finite
