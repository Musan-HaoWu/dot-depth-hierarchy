import DirectMapTest
open LanguageBase.Generation LanguageBase.Generation.Ordinary
open LanguageBase.Generation.Effective
namespace DirectTests.Finite
open Precision Primrec
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z]
open Direct Direct.Shape Direct.Pool

open Limits
variable {M : Type} {f : M → ℕ} {B : Limits} {d i n : ℕ}
theorem tree_same {A : Type} {P : A → Prop} {u v : A → ℕ} (g : ∀ a, P a → u a = v a)
    {t : Rose (List A)} (p : t.All (Every P)) : tree u t = tree v t := by
  cases t with
  | node a l =>
    rw [Rose.All] at p
    rw [tree,tree]
    exact congrArg₂ node (List.map_congr_left (fun _ m => g _ (p.1 _ m)))
      (List.map_congr_left (fun x m => tree_same g (p.2 x m)))
termination_by sizeOf t
decreasing_by
  have lt := List.sizeOf_lt_of_mem m
  simp_wf; subst_vars; try simp only [Rose.node.sizeOf_spec]
  omega

theorem stable_code {a} (p : active B d a) :
    stamp B f d a = stamp B f (d+1) a := by
  induction d generalizing a with
  | zero => exact False.elim (active_zero p)
  | succ d ih =>
    unfold stamp
    rw [spell.eq_2,spell.eq_2 f B.h (d+1)]
    apply congrArg Encodable.encode
    apply congrArg (Prod.mk _)
    apply List.map_congr_left
    intro j _
    apply congrArg (Prod.mk _)
    exact List.map_congr_left (fun t m => tree_same (fun _ g => ih g) (deeper p m))

theorem legal_active {a : Letter M} (m : i ∈ low B.h) (p : B.legal B.h i n a) :
    active B B.h a := by
  obtain ⟨l,u⟩ := low_mem.mp m
  exact ⟨i,n,l,u,by omega,p⟩

theorem full_slot {a : Letter M} (p : active B B.h a) (j : ℕ) :
    color (stamp B f B.h a) = f a.image ∧
    param (stamp B f B.h a) j = a.params j ∧
    requests (stamp B f B.h a) j = (a.req j).map (markTree B f B.h) := by
  have q : active B (B.h+1) a := by
    obtain ⟨i,n,l,u,_,e⟩ := p
    exact ⟨i,n,l,u,by omega,e⟩
  rw [stable_code p]
  exact ⟨color_eq,param_eq q,req_eq q⟩

def allSlots (h : ℕ) (S : List ℕ) (i b : ℕ) :=
  alphabet h S (schedule h b S h) i b

theorem allSlots_pr {h i b : X → ℕ} {S : X → List ℕ} (a : Primrec h) (l : Primrec S)
    (c : Primrec i) (e : Primrec b) :
    Primrec fun z => allSlots (h z) (S z) (i z) (b z) :=
  alphabet_pr a l (schedule_pr a e l a) c e

structure AlphabetData (B : Limits) (x : Input) (M : Type) [TCS178.Sem M]
    (f : M → ℕ) (S : List ℕ) : Prop where
  height : B.h = x.2.1
  count : B.Exact M
  inj : Function.Injective f
  all : Lists (fun _ => True) f S
  mul : reflects x f

variable [TCS178.Sem M] {x : Input} {S : List ℕ} (A : AlphabetData B x M f S)
include A
theorem slots_spec (m : i ∈ low B.h) (b : ℕ) :
    Lists (B.legal B.h i b) (stamp B f B.h) (allSlots x.2.1 S i b) := by
  obtain ⟨l,u⟩ := low_mem.mp m
  rw [← A.height]
  have w := alphabet_spec (B := B) (n := b) (E := schedule B.h b S B.h)
    A.all l u (d := B.h) (fun j v y _ t => computed A.inj A.all A.count b B.h (by omega)
      y (by omega) t)
  constructor
  · intro z r
    obtain ⟨a,g,rfl⟩ := w.sound _ r
    exact ⟨a,g,stable_code (legal_active m g)⟩
  · intro a g
    rw [stable_code (legal_active m g)]
    exact w.full a g
theorem diagrams_spec (m : i ∈ low B.h) (n : ℕ) :
    Lists (B.fits i n) (markTree B f B.h) (names x.2.1 S i n) := by
  rw [← A.height]
  exact (names_spec A.inj A.all A.count m n).1

theorem mark_unique (m : i ∈ low B.h) (n : ℕ) :
    OneToOne (B.fits i n) (markTree B f B.h) := by
  obtain ⟨l,u⟩ := low_mem.mp m
  exact fun _ _ r s => uniqueTree (spell_unique (n := n) A.inj B.h l u (by omega)) r.2 s.2
end DirectTests.Finite
