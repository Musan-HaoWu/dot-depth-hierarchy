import V7Cuts

/-!
# Local laws of the word comparisons

Two intact copies suffice for insertion: either comparison cut leaves
one copy intact, including a cut exactly between the copies.
-/
namespace Direct.Words
set_option autoImplicit false
variable {A D : Type} {η : List A → D} (ok : Compatible η)
variable {i n : Nat} {x y : List A}

include ok in
theorem insert (id : Both (rel η (i+1) n) x (x++x))
    (p : Both (rel η i n) x (x++y++x)) : rel η (i+1) n x (x++y++x) := by
  induction n with
  | zero => exact p
  | succ n ih =>
    have r := series ok (i+1)
    have t := series ok i
    have old := ih ⟨r.prev _ _ _ id.1,r.prev _ _ _ id.2⟩
      ⟨t.prev _ _ _ p.1,t.prev _ _ _ p.2⟩
    let z := x++y++x
    have k := r.law (n+1)
    have right : rel η (i+1) (n+1) (x++z) z := by
      simpa only [z,List.append_assoc] using (k.mul (k.mul id.2 (k.refl y)) (k.refl x))
    have left : rel η (i+1) (n+1) (z++x) z := by
      simpa only [z,List.append_assoc] using (k.mul (k.refl (x++y)) id.2)
    refine ⟨p,?_⟩
    intro a u v h
    obtain ⟨b,c,q,l,g⟩ := cuts id.1 a u v h
    have law := r.law n
    rcases locate q with ⟨w,e,rfl⟩|⟨w,e,rfl⟩
    · obtain ⟨s,t',f,ls,rt⟩ := cuts right a b (w++z) (by rw [e]; simp [join])
      exact ⟨s,t',f,law.trans l ls,law.trans g (law.trans (law.mul (law.refl w) old) rt)⟩
    · obtain ⟨s,t',f,ls,rt⟩ := cuts left a (z++w) c (by rw [e]; simp [join])
      exact ⟨s,t',f,law.trans l (law.trans (law.mul old (law.refl w)) ls),law.trans g rt⟩

/-- At depth n even the first positive grade tests length at least n. -/
theorem long (h : rel η (i+1) n x y) (l : n ≤ x.length) : n ≤ y.length := by
  induction n generalizing x y with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    cases x with
    | nil => simp at l
    | cons a xs =>
      obtain ⟨u,v,rfl,_,e⟩ := cuts h (some a) [] xs rfl
      have := ih e (by simpa using l)
      simp [join]; omega

#print axioms insert
end Direct.Words
