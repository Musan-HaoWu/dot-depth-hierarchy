import DirectThreshold
namespace Direct.Limits
open Shape TCS178 TCS178.OrdSem
set_option autoImplicit false
variable {M W A : Type} [Sem M] [Sem W] {B : Limits} {S : System M W}
    {b : B.Exact M}

/-- Proposition 7.1. The indicated d is fixed before the new bound N.
At the least allowed N we use the one-forest argument, then lift only j. -/
theorem System.uniformAdjoin (S : System M W) (b : B.Exact M)
    (C : S.Cuts B.h A) (a : Alphabet S b) (j r k : Nat)
    (hj : j ∈ low B.h) (hk : 1 ≤ k) (n : Params)
    (fresh : n j = 0) (inactive : ∀ i, i ∉ low B.h → n i = 0) :
    let d := S.single B j r k (B.mass n)
    k ≤ d ∧ ∀ N, r + 2 ^ B.diagrams j r ≤ N →
      ∀ m w f, d ≤ m →
      Joint ((S.seq m).level B m).stage.laws n ((S.seq m).eval w) f →
      ∃ g, Joint ((S.seq k).level B k).stage.laws (put n j N) ((S.seq k).eval w) g ∧
        (∀ i, i ≠ j → f i ≤ g i) ∧ (S.levels b).Q j r m w ≤ g j := by
  let L : Task S b A := ⟨C,a,j,r,k,r + 2 ^ B.diagrams j r,hj,hk,le_rfl⟩
  obtain ⟨kd,base⟩ := L.extend (B.mass n) n ⟨fresh,inactive⟩ (Nat.le_refl _)
  refine ⟨kd,?_⟩
  intro N hN m w f dm jf
  induction N, hN using Nat.le_induction with
  | base => exact L.later (base m dm w f jf) (Nat.le_trans hk kd) dm
  | succ N h ih =>
    have rN : r ≤ N := Nat.le_trans (Nat.le_add_right _ _) h
    obtain ⟨g,jg,keep,add⟩ := ih
    have e : inc (put n j N) j = put n j (N+1) := by
      funext i
      by_cases hi : i = j <;> simp [inc,put,hi]
    have jg' := TCS178.Joint.lift j jg
    rw [e] at jg'
    refine ⟨_,jg',?_,?_⟩
    · intro i hi
      simpa only [put,if_neg hi] using keep i hi
    · intro t mt
      simp only [put,if_true,TCS178.L,data]
      exact ⟨fitsMono b.grow j r (N+1) t (Nat.le.step rN) mt.1,t,add t mt,
        fixDia _ (fun _ h' => Nat.min_eq_left (Nat.le_trans h' rN)) mt.1⟩

#print axioms System.uniformAdjoin

namespace Task
variable (L : Task S b A)

theorem adjoin (n : Params) (size : n L.j = L.num) :
    let q := S.single B L.j L.r L.k (B.mass (System.omitGrade B L.j n))
    L.k ≤ q ∧ ∀ m w f, q ≤ m →
      Joint (L.actual m).laws n ((S.seq m).eval w) f →
      ∃ g, Joint (L.actual L.k).laws n ((S.seq L.k).eval w) g ∧
        (∀ i, i ≠ L.j → f i ≤ g i) ∧ L.need m w ≤ g L.j := by
  let off := fun i => decide (i = L.j ∨ i ∉ low B.h)
  let a := replaceN off (fun _ => 0) n
  have valid : L.OldParams a := by
    exact ⟨by simp [a,replaceN,off],fun i h => by simp [a,replaceN,off,h]⟩
  obtain ⟨kq,z⟩ := S.uniformAdjoin b L.cuts L.letters L.j L.r L.k L.hj L.pos a
    valid.1 valid.2
  refine ⟨kq,?_⟩
  intro m w f qm jf
  have t := TCS178.reset off (fun _ => 0) jf
  obtain ⟨g,jg,keep,new⟩ := z L.num L.room m w _ qm t
  let out := fun i => decide (i ∉ low B.h)
  have eq : replaceN out n (L.raiseN a) = n := by
    funext i
    by_cases hi : i ∈ low B.h
    · by_cases e : i = L.j
      · subst i; simp [replaceN,out,raiseN,put,hi,size]
      · simp [replaceN,out,raiseN,put,hi,e,a,off]
    · simp [replaceN,out,hi]
  have final := TCS178.reset out n jg
  unfold raiseN at eq
  rw [eq] at final
  refine ⟨_,final,?_,?_⟩
  · intro i e
    by_cases hi : i ∈ low B.h
    · simpa only [replaceB,off,out,decide_eq_true_eq,if_neg (show ¬(i ∉ low B.h) from fun z => z hi),
        if_neg (show ¬(i = L.j ∨ i ∉ low B.h) from fun v => (v.elim e (· hi)))] using keep i e
    · intro d u
      obtain ⟨⟨sz,legal⟩,_⟩ := true_label _ jf _ _ u
      have zero : B.alphabet i (n i) = 0 := by
        by_cases z : i = 0
        · rw [z]; exact b.atZero _
        · exact b.void i (by rw [low_mem] at hi; omega) _
      cases d
      rw [Rose.All] at legal
      rw [slots,cap,zero,Nat.mul_zero] at sz
      omega
  · simpa [need,replaceB,out,L.hj] using new

end Task

namespace System
variable (S : System M W) (b : B.Exact M) (C : Cuts S B.h A) (a : Alphabet S b)

include C a in
theorem singleGrade : (S.levels b).OneAt (S.rate B) := by
  intro j p k I n pos hi _ hk outside large
  have mj : j ∈ low B.h := low_mem.mpr ⟨pos,hi⟩
  let L : Task S b A := ⟨C,a,j,S.r p,k,n j,mj,hk,Nat.le_trans (room _ _ mj) large⟩
  obtain ⟨kq,z⟩ := L.adjoin n rfl
  refine ⟨kq,?_⟩
  intro m w f qm jf
  obtain ⟨g,h,old,add⟩ := z m w f qm jf
  refine ⟨g,h,fun i e => old i (fun eq => outside ((show i = j from eq) ▸ e)),?_⟩
  intro t ft tr
  exact add _ ⟨ft,((S.levels b).same j m _ w ft).mpr tr⟩
#print axioms singleGrade
end System
end Direct.Limits
