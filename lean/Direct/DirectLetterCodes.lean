import DirectVectors
open LanguageBase.Generation LanguageBase.Generation.Ordinary
open LanguageBase.Generation.Effective
namespace DirectTests.Finite
open Precision Primrec
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z]
open Direct Direct.Shape Direct.Pool

variable {M : Type} {B : Limits} {i j n d : ℕ} {f : M → ℕ}
abbrev Slot := ℕ × List ℕ
abbrev Index := List (List (List ℕ))

def book (E : Index) (j m : ℕ) := (((E[j]?).getD [])[m]?).getD []
def slot (E : Index) (n i j : ℕ) : List Slot :=
  if i < j then (List.range (n+1)).flatMap fun m =>
    let A := book E j m
    (lists A A.length).map (fun r => (m,r))
  else [(0,[])]

def alphabet (h : ℕ) (S : List ℕ) (E : Index) (i n : ℕ) :=
  (S.flatMap fun s => (combos ((List.range (h+1)).map (slot E n i))).map
    (fun r => Encodable.encode (s,r))).dedup

def spell (f : M → ℕ) (h : ℕ) : ℕ → Letter M → ℕ
  | 0 => fun _ => 0
  | d+1 => fun a => Encodable.encode (f a.image,
      (List.range (h+1)).map (fun j => (a.params j,(a.req j).map (tree (spell f h d)))))

def slotOK (B : Limits) (i n j : ℕ) (r : ℕ × List (Dia M)) :=
  if i < j ∧ j ≤ B.h then
    r.1 ≤ n ∧ r.2.length ≤ B.diagrams j r.1 ∧ Every (B.fits j r.1) r.2
  else r = (0,[])

theorem legal_iff {a : Letter M} (lo : 1 ≤ i) (top : i ≤ B.h) :
    B.legal B.h i n a ↔ ∀ j, slotOK B i n j (a.params j,a.req j) := by
  constructor
  · intro e j
    unfold slotOK
    split
    next p =>
      have q := B.nested _ _ e j
      have m : (a.req j).length ≤ B.diagrams j (a.params j) := by
        generalize B.h = d at e
        cases d with
        | zero => exact False.elim e
        | succ d => rw [Limits.legal] at e; exact (e j).2.1
      exact ⟨q.1,m,q.2⟩
    next p =>
      exact Prod.ext (Limits.emptyOutside e (fun z => p (mem_above.mp z))).1
        (Limits.emptyOutside e (fun z => p (mem_above.mp z))).2
  · intro e
    have eq : B.h = (B.h-1)+1 := by omega
    rw [show B.legal B.h i n a = B.legal (B.h-1+1) i n a by rw [← eq]]
    rw [Limits.legal]
    intro j
    have g := e j
    unfold slotOK at g
    split
    next p =>
      rw [if_pos p] at g
      refine ⟨g.1,g.2.1,?_⟩
      intro t m
      obtain ⟨l,r⟩ := g.2.2 t m
      exact ⟨l,all_imp _ r (fun _ q => ⟨q.1,fun _ z =>
        stabilize (q.2 _ z) (by omega) p.2 (by omega)⟩)⟩
    next p =>
      rw [if_neg p,Prod.mk.injEq] at g
      simp [g.1,g.2,Every]

theorem spell_unique (u : Function.Injective f) (d : ℕ) (lo : 1 ≤ i)
    (top : i ≤ B.h) (size : B.h < i+d) : OneToOne (B.legal B.h i n) (spell f B.h d) := by
  induction d generalizing i n with
  | zero => omega
  | succ d ih =>
    intro a b p q e
    rw [spell] at e
    obtain ⟨im,rs⟩ := Prod.mk.inj (Encodable.encode_injective e)
    have r (j) : a.params j = b.params j ∧ a.req j = b.req j := by
      by_cases m : i < j ∧ j ≤ B.h
      · have k := List.map_inj_left.mp rs j (List.mem_range.mpr (by omega))
        obtain ⟨eq,h⟩ := Prod.mk.inj k
        refine ⟨eq,mapUnique ?_ h⟩
        intro t ht v hv z
        have s := (B.nested _ _ p j).2 _ ht
        have w := (B.nested _ _ q j).2 _ hv
        rw [← eq] at w
        exact uniqueTree (ih (i := j) (n := a.params j) (by omega) m.2 (by omega))
          s.2 w.2 z
      · have s := Limits.emptyOutside p (fun z => m (mem_above.mp z))
        have t := Limits.emptyOutside q (fun z => m (mem_above.mp z))
        exact ⟨s.1.trans t.1.symm,s.2.trans t.2.symm⟩
    have aeq := u im
    have b1 := funext (fun j => (r j).1)
    have b2 := funext (fun j => (r j).2)
    cases a; cases b; exact (Letter.mk.injEq ..).mpr ⟨aeq,b1,b2⟩

def Known (B : Limits) (f : M → ℕ) (E : Index) (d j m : ℕ) :=
  Lists (B.fits j m) (tree (spell f B.h d)) (book E j m) ∧
    (book E j m).length = B.diagrams j m
def slotMap (B : Limits) (f : M → ℕ) (d : ℕ) (_ : ℕ) (r : ℕ × List (Dia M)) : Slot :=
  (r.1,r.2.map (tree (spell f B.h d)))

theorem slot_spec {E : Index} (top : j ≤ B.h)
    (e : i < j → ∀ m ≤ n, Known B f E d j m) :
    Lists (slotOK B i n j) (slotMap B f d j) (slot E n i j) := by
  by_cases z : i < j
  · rw [slot,if_pos z,show @slotOK M B i n j = fun r =>
      r.1 ≤ n ∧ r.2.length ≤ B.diagrams j r.1 ∧ Every (B.fits j r.1) r.2 from
      funext (fun r => if_pos ⟨z,top⟩)]
    constructor
    · intro t g
      obtain ⟨m,b,k⟩ := List.mem_flatMap.mp g
      have r : m ≤ n := Nat.le_of_lt_succ (List.mem_range.mp b)
      obtain ⟨l,lm,rfl⟩ := List.mem_map.mp k
      obtain ⟨u,⟨a,c⟩,rfl⟩ := ((e z m r).1.words _).sound _ lm
      exact ⟨(m,u),⟨r,a.trans_eq (e z m r).2,c⟩,rfl⟩
    · rintro ⟨m,u⟩ ⟨r,a,c⟩
      exact List.mem_flatMap.mpr ⟨m,List.mem_range.mpr (Nat.lt_succ_of_le r),
        List.mem_map.mpr ⟨_,((e z m r).1.words _).full u
          ⟨a.trans_eq (e z m r).2.symm,c⟩,rfl⟩⟩
  · rw [slot,if_neg z,show @slotOK M B i n j = fun r => r = (0,[]) from
      funext (fun r => if_neg (fun p => z p.1))]
    constructor
    · intro t g
      exact ⟨(0,[]),rfl,(List.mem_singleton.mp g).symm⟩
    · rintro _ rfl; exact List.mem_cons_self
end DirectTests.Finite
