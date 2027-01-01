import DirectEncoding
open LanguageBase.Generation LanguageBase.Generation.Ordinary
open LanguageBase.Generation.Effective
namespace DirectTests.Finite
open Precision Primrec
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z]
open Direct Direct.Shape Direct.Pool

theorem unpack_pr {n : X → ℕ} (p : Primrec n) : Primrec (fun x => unpack (n x)) :=
  option_getD.comp (Primrec.decode.comp p) (const _)
theorem amount_pr {L : X → List ℕ} (p : Primrec L) :
    Primrec (fun x => amount (L x)) := by
  have t : Primrec (fun x => (L x).map (fun c => (unpack c).1)) :=
    list_map p (fst.comp (unpack_pr snd)).to₂
  apply (list_foldr (h := fun _ z => z.1 + z.2) t (const 0)
    (nat_add.comp (fst.comp snd) (snd.comp snd)).to₂).of_eq
  intro x
  unfold amount
  generalize (L x).map _ = l
  induction l <;> simp_all only [List.foldr_cons,List.foldr_nil,List.sum_nil,List.sum_cons]
theorem node_pr {a l : X → List ℕ} (p : Primrec a) (q : Primrec l) :
    Primrec fun x => node (a x) (l x) :=
  Primrec.encode.comp (pair (nat_add.comp (list_length.comp p) (amount_pr q)) (pair p q))

def grow (s : List ℕ) (n : ℕ) (l : List ℕ) :=
  (((lists s n).product (lists l n)).filter
    (fun z => decide (0 < z.1.length ∧ z.1.length + amount z.2 ≤ n))).map
    (fun z => node z.1 z.2)
def forest (s : List ℕ) (n : ℕ) : List ℕ :=
  Nat.rec [] (fun i l => grow s (i+1) l) n

theorem grow_pr {s l : X → List ℕ} {n : X → ℕ} (p : Primrec s) (b : Primrec n) (q : Primrec l) :
    Primrec fun x => grow (s x) (n x) (l x) := by
  unfold grow
  refine list_map ?_ (node_pr (fst.comp snd) (snd.comp snd)).to₂
  apply prim_filter (product_pr (lists_pr p b) (lists_pr q b))
  exact (nat_lt.comp (const 0) (list_length.comp (fst.comp snd))).and
    (nat_le.comp (nat_add.comp (list_length.comp (fst.comp snd))
      (amount_pr (snd.comp snd))) (b.comp fst))
theorem forest_pr {s : X → List ℕ} {n : X → ℕ} (p : Primrec s) (b : Primrec n) :
    Primrec fun x => forest (s x) (n x) :=
  (nat_rec (g := fun x z => grow (s x) (z.1+1) z.2) (const [])
    (grow_pr (p.comp fst) (nat_add.comp (fst.comp snd) (const 1)) (snd.comp snd)).to₂).comp
      Primrec.id b

variable {A : Type} {f : A → ℕ} {P : A → Prop} {s : List ℕ}
theorem mass {l : List (Rose (List A))}
    (g : ∀ t ∈ l, t.All (fun a => 0 < a.length ∧ Every P a)) :
    l.length ≤ (l.map slots).sum := by
  rw [← List.length_map (f := slots)]
  apply total
  intro v m
  obtain ⟨t,h,rfl⟩ := List.mem_map.mp m
  have z := g t h
  cases t
  rw [Rose.All] at z
  rw [slots]
  omega

theorem Lists.forest (h : Lists P f s) (n : ℕ) :
    Lists (Shape.bounded n P) (tree f) (Finite.forest s n) := by
  induction n with
  | zero =>
    constructor
    · intro _ t; exact False.elim (List.not_mem_nil t)
    · rintro t ⟨size,g⟩
      cases t
      rw [Rose.All] at g
      rw [slots] at size
      omega
  | succ n ih =>
    constructor
    · intro t e
      change t ∈ grow s (n+1) (Finite.forest s n) at e
      obtain ⟨⟨p,q⟩,m,rfl⟩ := List.mem_map.mp e
      obtain ⟨d,c⟩ := List.mem_filter.mp m
      obtain ⟨ma,ml⟩ := List.mem_product.mp d
      obtain ⟨a,⟨_,ra⟩,rfl⟩ := (h.words _).sound _ ma
      obtain ⟨l,⟨_,rl⟩,rfl⟩ := (ih.words _).sound _ ml
      simp only [decide_eq_true_eq,List.length_map,amount_tree] at c
      exact ⟨.node a l,⟨by rw [slots];exact c.2,by
        rw [Rose.All]; exact ⟨⟨c.1,ra⟩,fun v m => (rl _ m).2⟩⟩,tree.eq_1 ..⟩
    · rintro ⟨a,l⟩ ⟨size,g⟩
      rw [Rose.All] at g
      rw [slots] at size
      have b := mass g.2
      have q : Every (Shape.bounded n P) l := by
        intro t mt
        have d : slots t ≤ (l.map slots).sum := includes (List.mem_map.mpr ⟨t,mt,rfl⟩)
        exact ⟨by omega,g.2 _ mt⟩
      change tree f _ ∈ grow s (n+1) (Finite.forest s n)
      refine List.mem_map.mpr ⟨(a.map f,l.map (tree f)),List.mem_filter.mpr ⟨?_,?_⟩,(tree.eq_1 ..).symm⟩
      · exact List.mem_product.mpr ⟨(h.words _).full _ ⟨by omega,g.1.2⟩,
          (ih.words _).full _ ⟨by omega,q⟩⟩
      · simpa only [decide_eq_true_eq,List.length_map,amount_tree] using And.intro g.1.1 size

theorem uniqueTree (h : OneToOne P f) {t u : Rose (List A)}
    (p : t.All (fun a => 0 < a.length ∧ Every P a))
    (q : u.All (fun a => 0 < a.length ∧ Every P a))
    (e : tree f t = tree f u) : t = u := by
  cases t with
  | node a l =>
    cases u with
    | node b r =>
      rw [Rose.All] at p q
      rw [tree,tree] at e
      have w := congrArg unpack e
      rw [node_view,node_view] at w
      have k := congrArg Prod.snd w
      exact congrArg₂ Rose.node
        (mapUnique (f := f) (l := a) (r := b)
          (fun x m y n => h _ _ (p.1.2 x m) (q.1.2 y n)) (congrArg Prod.fst k))
        (mapUnique (f := tree f) (l := l) (r := r)
          (fun x m y n z => uniqueTree h (p.2 _ m) (q.2 _ n) z) (congrArg Prod.snd k))
termination_by sizeOf t
decreasing_by
  have lt := List.sizeOf_lt_of_mem m
  simp_wf; subst_vars; try simp only [Rose.node.sizeOf_spec]
  omega
end DirectTests.Finite
