import DirectProducts

/-! A diagonal letter can be padded on both sides by the empty word.
The padding is paid for by a single expansion, at any grade.
This is useful for bases whose positive tests do not isolate letters. -/
namespace Direct.Limits
open TCS178 TCS178.OrdSem
set_option autoImplicit false
variable {M W A : Type} [Sem M] [Sem W] {B : Limits} {S : System M W}

namespace System.Cuts
def start (S : System M W) (B : Limits) (i r k : Nat) :=
  next S B i r k

omit [Sem W] in
theorem start_ge (i r k : Nat) : k ≤ start S B i r k := by
  unfold start next
  omega

variable (b : B.Exact M) (C : Cuts S B.h A)
    (ε : UnitInfo W) (E : UnitInfo M) (im : S.image ε.one = E.one)

include C im in
theorem padding (k : Nat) (n : Params) (j r : Nat) (lt : r < n j) :
    ∃ f, Joint ((S.seq k).level B k).stage.laws n ((S.seq k).eval ε.one) f ∧
      (∀ i, i ≠ j → B.diag i (n i) E.one ≤ f i) ∧
        (S.levels b).Q j r k ε.one ≤ f j := by
  let x := (S.seq k).eval ε.one
  let m := put n j (n j-1)
  have mj : m j = n j-1 := if_pos rfl
  have eq : inc m j = n := by
    funext i
    by_cases h : i = j
    · subst i
      rw [inc,put,if_pos rfl,mj]
      omega
    · simp [inc,put,m,h]
  let T := ((S.seq k).level B k).stage
  let a := fun i => B.diag i (m i) E.one
  have h : Joint T.laws m x a := by
    unfold a
    rw [← im,← S.images k]
    exact .diag _ _
  have ex : Idem x := by
    unfold Idem x
    rw [← C.cat,ε.left]
  have fa : ∀ i, Idem (a i) := by
    intro i
    unfold Idem a
    rw [← B.diagMul,E.left]
  have t := TCS178.Joint.expand j h ex fa
  rw [eq] at t
  refine ⟨_,t,?_,?_⟩
  · intro i ne
    simp only [put,if_neg ne,a,m]
    exact refl _
  rw [put,if_pos rfl]
  let Q := (S.levels b).Q j r k ε.one
  let U := B.diag j r E.one
  have un := B.units E j r Q (fun _ z => z.1)
  let d := data T.laws
  have keep : U ≤ L d m a j := by
    rintro u ⟨ok,s⟩
    exact ⟨fitsMono b.grow j r (m j+1) u (by omega) ok,u,
      ⟨fitsMono b.grow j r (m j) u (by omega) ok,s⟩,fixDia ok⟩
  have wait : Q ≤ d.truth x j (m j+1) := by
    unfold Q
    rw [Levels.pointQ]
    exact fun u z => ⟨fitsMono b.grow j r (m j+1) u (by omega) z.1,z.2⟩
  have z : U * Q * U ≤ G d m x a j := mono (mono keep wait) keep
  rw [show U * Q = Q from un.2,show Q * U = Q from un.1] at z
  exact z

end System.Cuts
end Direct.Limits
