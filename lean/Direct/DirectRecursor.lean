import DirectVectorTest
open LanguageBase.Generation LanguageBase.Generation.Ordinary
open LanguageBase.Generation.Effective
namespace DirectTests.Finite
open Precision Primrec
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z]
open Direct Direct.Shape Direct.Pool

variable {A : Type} [Primcodable A]
open Classical in
noncomputable def rounds (D : List A) (F : List A → A → Prop) (n : ℕ) : List A :=
  Nat.rec [] (fun _ p => D.filter (fun x => decide (F p x))) n
theorem rounds_pr {D : X → List A} {F : X → List A → A → Prop} {n : X → ℕ}
    (a : Primrec D)
    (b : PrimrecPred fun z : (X × List A) × A => F z.1.1 z.1.2 z.2) (c : Primrec n) :
    Primrec fun x => rounds (D x) (F x) (n x) := by
  classical
  let g := fun (x : X) (s : ℕ × List A) => (D x).filter fun y => decide (F x s.2 y)
  have h : Primrec₂ g := by
    change Primrec (fun z : X × ℕ × List A => g z.1 z.2)
    unfold g
    apply prim_filter (a.comp fst)
    exact b.comp (pair (pair (fst.comp fst) (snd.comp (snd.comp fst))) snd)
  exact (nat_rec (const []) h).comp Primrec.id c

omit [Primcodable A] in
theorem next_round {D : List A} {F : List A → A → Prop} {n : ℕ} {a : A}
    (m : a ∈ D) : a ∈ rounds D F (n+1) ↔ F (rounds D F n) a := by
  classical
  change a ∈ D.filter (fun y => decide (F (rounds D F n) y)) ↔ _
  rw [List.mem_filter,decide_eq_true_eq,and_iff_right m]

def label (a : ℕ) : ℕ × List Slot := (Encodable.decode a).getD (0,[])
def color (a : ℕ) := (label a).1
def atSlot (a i : ℕ) : Slot := ((label a).2[i]?).getD (0,[])
def param (a i : ℕ) := (atSlot a i).1
def requests (a i : ℕ) := (atSlot a i).2
def roots (t : ℕ) := (unpack t).2.1
def sons (t : ℕ) := (unpack t).2.2
theorem roots_pr {t : X → ℕ} (a : Primrec t) :
    Primrec fun x => roots (t x) := fst.comp (snd.comp (unpack_pr a))
theorem sons_pr {t : X → ℕ} (a : Primrec t) :
    Primrec fun x => sons (t x) := snd.comp (snd.comp (unpack_pr a))
theorem label_pr {t : X → ℕ} (a : Primrec t) :
    Primrec fun x => label (t x) := option_getD.comp (Primrec.decode.comp a) (const _)
theorem color_pr {t : X → ℕ} (a : Primrec t) :
    Primrec fun x => color (t x) := fst.comp (label_pr a)
theorem atSlot_pr {t i : X → ℕ} (a : Primrec t) (b : Primrec i) :
    Primrec fun x => atSlot (t x) (i x) :=
  option_getD.comp (list_getElem?.comp (snd.comp (label_pr a)) b) (const _)
theorem left {U V : Type} [Encodable U] [Encodable V] (a : U) (b : V) :
    Encodable.encode a ≤ Encodable.encode (a,b) := by
  rw [Encodable.encode_prod_val]; exact Nat.left_le_pair _ _
theorem right {U V : Type} [Encodable U] [Encodable V] (a : U) (b : V) :
    Encodable.encode b ≤ Encodable.encode (a,b) := by
  rw [Encodable.encode_prod_val]; exact Nat.right_le_pair _ _
theorem LtList {U : Type} [Encodable U] {a : U} {l : List U} (m : a ∈ l) :
    Encodable.encode a < Encodable.encode l := by
  induction l with
  | nil => contradiction
  | cons b l ih =>
    rw [Encodable.encode_list_cons]
    rcases List.mem_cons.mp m with rfl|h
    · exact Nat.lt_succ_of_le (Nat.left_le_pair _ _)
    · exact Nat.lt_succ_of_le (Nat.le_trans (ih h).le (Nat.right_le_pair _ _))

variable {M : Type} {B : Limits} {f : M → ℕ} {h d i n j : ℕ}
theorem root_eq {u : List M} {l} :
    roots (tree f (.node u l)) = u.map f := by rw [roots,tree,node_view]
theorem sons_eq {u : List M} {l} :
    sons (tree f (.node u l)) = l.map (tree f) := by rw [sons,tree,node_view]
theorem root_lt {l : List M} {a : M} {ts} (p : a ∈ l) :
    f a < tree f (.node l ts) := by
  rw [tree,node,← Encodable.encode_nat (f a)]
  exact (LtList (List.mem_map_of_mem p)).trans_le ((left _ _).trans (right _ _))
theorem son_lt {l : List M} {t : Rose (List M)} {ts} (p : t ∈ ts) :
    tree f t < tree f (.node l ts) := by
  rw [tree.eq_1 f l ts,node,← Encodable.encode_nat (tree f t)]
  exact (LtList (List.mem_map_of_mem p)).trans_le ((right _ _).trans (right _ _))

theorem color_eq {a : Letter M} :
    color (spell f h (d+1) a) = f a.image := by simp [color,label,spell]

theorem atSlot_eq {a : Letter M} (r : j ≤ h) :
    atSlot (spell f h (d+1) a) j = (a.params j,(a.req j).map (tree (spell f h d))) := by
  simp [atSlot,label,spell,show j < h+1 by omega]

theorem req_lt {a : Letter M} {t} (r : j ≤ h) (m : t ∈ a.req j) :
    tree (spell f h d) t < spell f h (d+1) a := by
  let F := fun l => (a.params l,(a.req l).map (tree (spell f h d)))
  have z : Encodable.encode (tree (spell f h d) t) < Encodable.encode (F j) :=
    (LtList (List.mem_map_of_mem m)).trans_le (right _ _)
  rw [Encodable.encode_nat] at z
  exact z.trans ((LtList (List.mem_map_of_mem (f := F)
    (List.mem_range.mpr (show j < h+1 by omega)))).trans_le (right _ _))

theorem aboveSlot {a : Letter M} {t} (p : B.legal B.h i n a) (m : t ∈ a.req j) :
    i < j ∧ j ≤ B.h := by
  by_contra e
  rw [(Limits.emptyOutside p (fun z => e (mem_above.mp z))).2] at m
  contradiction
end DirectTests.Finite
