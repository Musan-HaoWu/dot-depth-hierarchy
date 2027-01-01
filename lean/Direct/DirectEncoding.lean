import DirectRepresentatives
import V7Plan
open LanguageBase.Generation LanguageBase.Generation.Ordinary
open LanguageBase.Generation.Effective
namespace DirectTests.Finite
open Precision Primrec
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z]
open Direct Direct.Shape Direct.Pool

variable {A D : Type}
structure Lists (P : A → Prop) (f : A → D) (s : List D) : Prop where
  sound : ∀ y ∈ s, ∃ a, P a ∧ f a = y
  full : ∀ a, P a → f a ∈ s
def OneToOne (P : A → Prop) (f : A → D) :=
  ∀ a b, P a → P b → f a = f b → a = b

theorem mapUnique {f : A → D} {l r : List A}
    (h : ∀ a ∈ l, ∀ b ∈ r, f a = f b → a = b) (e : l.map f = r.map f) : l = r := by
  induction l generalizing r with
  | nil => simpa using e.symm
  | cons a l ih =>
    cases r with
    | nil => simp at e
    | cons b r =>
      rw [List.map_cons,List.map_cons,List.cons.injEq] at e
      exact congrArg₂ List.cons (h a List.mem_cons_self b List.mem_cons_self e.1)
        (ih (fun s m t n => h _ (List.mem_cons_of_mem _ m) _ (List.mem_cons_of_mem _ n)) e.2)

theorem Lists.words {P : A → Prop} {f : A → D} {s : List D} (h : Lists P f s)
    (n : ℕ) : Lists (fun l : List A => l.length ≤ n ∧ Every P l) (List.map f) (lists s n) := by
  constructor
  · intro l m
    induction n generalizing l with
    | zero =>
      simp only [lists,List.mem_singleton] at m
      exact ⟨[],⟨le_rfl,by simp [Every]⟩,m.symm⟩
    | succ n ih =>
      rw [lists] at m
      rcases List.mem_cons.mp m with rfl|e
      · exact ⟨[],⟨Nat.zero_le _,by simp [Every]⟩,rfl⟩
      obtain ⟨a,p,t⟩ := List.mem_flatMap.mp e
      obtain ⟨b,g,rfl⟩ := h.sound a p
      obtain ⟨u,j,rfl⟩ := List.mem_map.mp t
      obtain ⟨v,⟨q,k⟩,rfl⟩ := ih _ j
      exact ⟨b::v,⟨by simpa using q,by simp [Every,g]; exact k⟩,rfl⟩
  · rintro l ⟨g,k⟩
    apply lists_ok _ _ _ (by simpa using g)
    intro x m
    obtain ⟨y,r,rfl⟩ := List.mem_map.mp m
    exact h.full _ (k y r)

theorem distinct_pr [DecidableEq Y] {l : X → List Y} (p : Primrec l) :
    Primrec fun x => (l x).dedup := by
  let f := fun (_ : X) (z : Y × List Y) => if z.1 ∈ z.2 then z.2 else z.1::z.2
  have m : Primrec₂ f := (Primrec.ite (mem_list.comp (fst.comp snd) (snd.comp snd))
    (snd.comp snd) (list_cons.comp (fst.comp snd) (snd.comp snd))).to₂
  apply (list_foldr p (const []) m).of_eq
  intro x
  induction l x with
  | nil => rfl
  | cons a l ih => rw [List.dedup_cons,List.foldr_cons,ih]; simp [f]

theorem Lists.card [DecidableEq D] {P : A → Prop} {f : A → D} {s : List D}
    (h : Lists P f s) (u : OneToOne P f) {n} (c : Limits.Count P n) :
    s.dedup.length = n := by
  obtain ⟨l,v,rfl⟩ := c
  have k : (l.map f).Nodup := by
    rw [List.nodup_iff_injective_get]
    intro i j e
    have hi : i.val < l.length := by simpa using i.isLt
    have hj : j.val < l.length := by simpa using j.isLt
    have b : f l[i.val] = f l[j.val] := by
      simp only [List.get_eq_getElem,List.getElem_map] at e
      exact e
    have a : l[i.val] = l[j.val] :=
      u _ _ ((v.full _).mp (List.getElem_mem _)) ((v.full _).mp (List.getElem_mem _)) b
    have d := (List.nodup_iff_injective_getElem.mp v.unique)
      (a₁ := ⟨i.val,by simpa using i.isLt⟩) (a₂ := ⟨j.val,by simpa using j.isLt⟩) a
    exact Fin.ext (congrArg (@Fin.val l.length) d)
  have eq : s.dedup.length = (l.map f).length := by
    apply Nat.le_antisymm
    · apply (List.nodup_dedup _).length_le_of_subset
      intro x m
      obtain ⟨a,g,rfl⟩ := h.sound x (List.mem_dedup.mp m)
      exact List.mem_map_of_mem ((v.full _).mpr g)
    · apply k.length_le_of_subset
      intro x m
      obtain ⟨a,g,rfl⟩ := List.mem_map.mp m
      exact List.mem_dedup.mpr (h.full _ ((v.full _).mp g))
  exact eq.trans (List.length_map _)

abbrev NodeData := ℕ × List ℕ × List ℕ
def unpack (n : ℕ) : NodeData := (Encodable.decode n).getD (0,[],[])
def amount (cs : List ℕ) := (cs.map (fun c => (unpack c).1)).sum
def node (a cs : List ℕ) := Encodable.encode (a.length + amount cs,a,cs)
def tree (f : A → ℕ) : Rose (List A) → ℕ
  | .node a cs => node (a.map f) (cs.map (tree f))

theorem node_view (a ts) :
    unpack (node a ts) = (a.length + amount ts,a,ts) := by simp [unpack,node]
theorem size_tree (f : A → ℕ) (t : Rose (List A)) :
    (unpack (tree f t)).1 = slots t := by
  cases t with
  | node a l =>
    rw [tree,node_view,slots]
    change (a.map f).length + amount (l.map (tree f)) = _
    rw [List.length_map,amount,List.map_map]
    exact congrArg (a.length + ·) (congrArg List.sum
      (List.map_congr_left (fun w _ => size_tree f w)))
termination_by sizeOf t
decreasing_by
  have lt := List.sizeOf_lt_of_mem (by assumption : w ∈ l)
  simp_wf; omega
theorem amount_tree (f : A → ℕ) (ts : List (Rose (List A))) :
    amount (ts.map (tree f)) = (ts.map slots).sum := by simp [amount,List.map_map,Function.comp_def,size_tree]
end DirectTests.Finite
