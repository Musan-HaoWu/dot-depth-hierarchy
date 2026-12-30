import DirectSupplyMachine
open LanguageBase.Generation LanguageBase.Generation.Ordinary
open LanguageBase.Generation.Effective
namespace DirectTests.Finite
open Precision Primrec
set_option autoImplicit false
set_option maxHeartbeats 370000
variable {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z]
open Direct Direct.Shape Direct.Pool
open Limits
variable {M U : Type} [TCS178.Sem M] [TCS178.Sem U]
    {B : Limits} {k : ℕ} {α : U → M} {F : Stage B k α}
    {f : M → ℕ} {g : U → ℕ} {c : Config} {T : SupplyTable} {i j n : ℕ}
variable (H : Frame c B f g F) (R : Ready c T f g F)

variable {a : Letter M}
include H
theorem height_eq : ht c = B.h := H.base.height.symm

theorem all_entries (m : i ∈ low B.h) (p : B.legal B.h i (limit c) a) (y : U) :
    (i,g y,stamp B f B.h a) ∈ entries c := by
  have h : i ∈ low (ht c) := (height_eq H).symm ▸ m
  exact List.mem_flatMap.mpr ⟨_,h,List.mem_map.mpr
    ⟨_,List.mem_product.mpr ⟨H.all.full y trivial,(slots_spec H.base m _).full _ p⟩,rfl⟩⟩

theorem params_limited (p : B.legal B.h i (limit c) a) : limited c a.params := by
  intro j
  rw [height_eq H]
  exact ⟨(B.nested _ _ p j).1,fun l => (emptyOutside p (fun e => by
    have := (mem_above.mp e).2;omega)).1⟩

theorem offer_heights {r : Raw} (p : B.legal B.h i (limit c) a) (m : i ∈ low B.h)
    (r₀ : r ∈ domain c) :
    (∀ j < ht c+1, heights r j = param (stamp B f B.h a) j) ↔ heights r = a.params := by
  simp only [(full_slot (f := f) (legal_active m p) _).2.1]
  constructor
  · intro h
    funext j
    by_cases z : j < ht c+1
    · exact h _ z
    rw [((inDomain r₀).1 j).2 (by omega),((params_limited H p) j).2 (by omega)]
  · exact fun e j _ => congrFun e j

include R in
theorem offers_iff (m : i ∈ low B.h) (p : B.legal B.h i (limit c) a) (y : U) :
    offers c T (g y) (stamp B f B.h a) ↔ F.Offered i y a := by
  have e := full_slot (f := f) (legal_active m p)
  have h (j t) (u : t ∈ a.req j) : j ∈ low B.h := by
    obtain ⟨l,r⟩ := aboveSlot p u
    exact low_mem.mpr ⟨by omega,r⟩
  have s (j t) (u : t ∈ a.req j) :=
    real_iff H R (h j t u) y ((B.nested _ _ p j).2 t u) (B.nested _ _ p j).1
  unfold offers Stage.Offered
  rw [(e 0).1,H.image]
  apply and_congr_right
  intro _
  apply and_congr
  · simp only [height_eq H,(e _).2.2,List.forall_mem_map]
    exact ⟨fun q j t u => (s j t u).mp (q j (h j t u) t u),
      fun q j _ t u => (s j t u).mpr (q j t u)⟩
  constructor
  · rintro ⟨r,q,d,l,z⟩
    obtain ⟨r₀,v,w,jv,v₀,cov⟩ := joint_sound H R q
    have he := (offer_heights H p m r₀).mp l
    have eq := H.inj (v₀.symm.trans d)
    subst v
    rw [he] at jv cov
    refine ⟨w,jv,fun j b t u => ?_⟩
    have g₀ := z j (by rw [height_eq H];exact h j t u)
    rw [(e j).2.1,H.precision,(e j).2.2] at g₀
    exact (cov j (h j t u) _ ((B.nested _ _ p j).2 t u)).mp
      (g₀ b _ (List.mem_map_of_mem u))
  · rintro ⟨w,jv,cov⟩
    obtain ⟨r,r₀,he,d,v⟩ := enough H (params_limited H p) y w
    refine ⟨r,joint_complete H R jv r₀ ⟨he,d,v⟩,d,(offer_heights H p m r₀).mpr he,?_⟩
    intro j _
    rw [(e j).2.1,H.precision,(e j).2.2]
    intro b _ u
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp u
    exact (v j (h j t ht) _ ((B.nested _ _ p j).2 t ht)).mpr (cov j b t ht)

open Classical in
omit H in
theorem supply_succ (d : ℕ) : supplyCode c (d+1) = (entries c).filter
    (fun v => decide (offers c (supplyCode c d) v.2.1 v.2.2)) := by rfl

attribute [local irreducible] offers jointCode

include R in
theorem ready_next {d : ℕ} (z : T = supplyCode c d) :
    Ready c (supplyCode c (d+1)) f g F.next := by
  classical
  subst T
  intro i m a p y
  rw [supply_succ,List.mem_filter,decide_eq_true_eq,and_iff_right (all_entries H m p y)]
  change offers c (supplyCode c d) (g y) (stamp B f B.h a) ↔ F.Supply i y a
  rw [offers_iff H R m p y]
  exact ⟨fun e _ _ => e,fun e => e _ p⟩

omit H in
theorem ready_model (B : Limits) (k : ℕ) (α : U → M) (hom : ∀ x y, α (x*y) = α x * α y)
    (V : ℕ → View U (Letter M))
    (mon : ∀ i u v w t, (V i).le k u v → (V i).le k w t → (V i).le k (u*w) (v*t))
    (p : Frame c B f g (Stage.model B k α hom V mon)) :
    Ready c (supplyCode c (ht c)) f g (Stage.model B k α hom V mon) := by
  have m (d) : Frame c B f g (Stage.build B k α hom V mon d) := by
    refine ⟨p.base,p.precision,p.inj,p.all,?_,p.image,p.sameImage,p.mul⟩
    intro i l y z
    rw [Stage.order]
    have h := p.order i l y z
    unfold Stage.model at h
    rw [Stage.order] at h
    exact h
  have e (d) : Ready c (supplyCode c d) f g (Stage.build B k α hom V mon d) := by
    induction d with
    | zero => exact fun i a t u y => ⟨fun _ => trivial,fun _ => all_entries p a u y⟩
    | succ d ih => exact ready_next (m _) ih rfl
  rw [height_eq p]
  exact e _
#print axioms ready_model
end DirectTests.Finite
