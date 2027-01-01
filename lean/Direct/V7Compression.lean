import DirectForest

/-!
# Ranked multiplication

A version of the existence of bounded-height computations for finite
colours. Only a bound on the number of strict rank changes is used.
The ambient monoid of inputs can be infinite. See the discussion of
Colcombet's computation trees in the manuscript.
-/
namespace Direct.Ranked
open Colour
set_option autoImplicit false
variable {X C : Type} [Monoid X] [Monoid C]

/-- At a repeated idempotent, one can either keep its colour or advance
strictly. The relation at stage n need not be functional. -/
structure Rules (X C : Type) [Monoid X] [Monoid C] (b : ℕ) where
  rank : C → ℕ
  bound : ∀ c, rank c ≤ b
  both : ∀ a c, max (rank a) (rank c) ≤ rank (a*c)
  R : ℕ → X → C → Prop
  up : ∀ {i j}, i ≤ j → ∀ {x c}, R i x c → R j x c
  mul : ∀ {i x y a c}, R i x a → R i y c → R (i+1) (x*y) (a*c)
  repeatIdem : ∀ {i e}, e*e = e → ∀ xs : List X, 3 ≤ xs.length →
    (∀ x ∈ xs, R i x e) → R (i+1) xs.prod e ∨
      ∃ c, R (i+1) xs.prod c ∧ rank e < rank c

variable {b n t : ℕ} (S : Rules X C b)

namespace Rules

def atLeast (n t : ℕ) (x : X) := ∃ c, S.R n x c ∧ t ≤ S.rank c

def quiet (n t : ℕ) (w : List X) :=
  ∀ l : List X, l <:+: w → l ≠ [] → ¬ S.atLeast n (t+1) l.prod

theorem atLeast.up {S : Rules X C b} {i j t : ℕ} {x : X}
    (a : S.atLeast i t x) (ij : i ≤ j) : S.atLeast j t x := by
  obtain ⟨c,h,r⟩ := a
  exact ⟨c,S.up ij h,r⟩

private theorem quiet.at {S : Rules X C b} {u w : List X}
    (q : S.quiet n t w) (a : u <:+: w) {i : ℕ} (le : i ≤ n) : S.quiet i t u :=
  fun l h ne p => q l (h.trans a) ne (p.up le)

private theorem ordinary (col : FreeMonoid X →* C) (A : Set (FreeMonoid X))
    (base : ∀ u ∈ A, u.toList ≠ [] ∧ S.R n u.toList.prod (col u) ∧ t ≤ S.rank (col u))
    {h : ℕ} {w : FreeMonoid X} (tree : Factor col A h w)
    (q : S.quiet (n+h) t w.toList) :
    w.toList ≠ [] ∧ S.R (n+h) w.toList.prod (col w) ∧ t ≤ S.rank (col w) := by
  induction tree with
  | leaf a =>
    obtain ⟨ne,r,i⟩ := base _ a
    exact ⟨ne,S.up (by omega) r,i⟩
  | @two h x y _ _ ih jh =>
    rw [FreeMonoid.toList_mul] at q ⊢
    obtain ⟨a,u,r⟩ := ih (q.at ⟨[],y.toList,by simp⟩ (by omega))
    obtain ⟨_,v,_⟩ := jh (q.at ⟨x.toList,[],by simp⟩ (by omega))
    rw [List.prod_append,map_mul,← Nat.add_assoc]
    exact ⟨by simp [a],S.mul u v,r.trans ((le_max_left _ _).trans (S.both _ _))⟩
  | @copies h e parts big id same children ih =>
    have child (u) (m : u ∈ parts) :
        u.toList ≠ [] ∧ S.R (n+h) u.toList.prod e ∧ t ≤ S.rank e := by
      have sub : u.toList <:+: parts.prod.toList := by
        obtain ⟨l,r,eq⟩ := List.append_of_mem m
        rw [eq,List.prod_append,List.prod_cons,FreeMonoid.toList_mul,FreeMonoid.toList_mul]
        exact ⟨l.prod.toList,r.prod.toList,by simp⟩
      simpa only [same _ m] using ih u m (q.at sub (by omega))
    have ne : parts ≠ [] := List.ne_nil_of_length_pos (by omega)
    obtain ⟨u,mem⟩ := List.exists_mem_of_ne_nil _ ne
    obtain ⟨une,_,rk⟩ := child u mem
    have nonempty : parts.prod.toList ≠ [] := by
      obtain ⟨l,r,eq⟩ := List.append_of_mem mem
      rw [eq,List.prod_append,List.prod_cons,FreeMonoid.toList_mul,FreeMonoid.toList_mul]
      simp [une]
    have value : col parts.prod = e := by
      rw [map_list_prod,List.map_eq_replicate_iff.mpr same,List.prod_replicate]
      exact (show IsIdempotentElem e from id).pow_eq (by omega)
    have prod : (parts.map (fun v => v.toList.prod)).prod = parts.prod.toList.prod := by
      clear q base same ih child big ne mem value nonempty children
      induction parts with
      | nil => rfl
      | cons a l ih => simp only [List.map_cons,List.prod_cons,FreeMonoid.toList_mul,List.prod_append,ih]
    have res := S.repeatIdem (i := n+h) id (parts.map (fun v => v.toList.prod))
      (by simpa using big) (by
        intro a m
        obtain ⟨v,hv,rfl⟩ := List.mem_map.mp m
        exact (child v hv).2.1)
    rw [prod,Nat.add_assoc] at res
    rcases res with ok|⟨c,hc,lt⟩
    · exact ⟨nonempty,by rwa [value],by rwa [value]⟩
    · exact (q _ (List.infix_refl _) nonempty ⟨c,hc,by omega⟩).elim

variable [Finite C]

/-- Simon's theorem is used only on words with no shorter proof of
strict progress in any nonempty interval. -/
private theorem quietWord {l : List X} (ne : l ≠ [])
    (input : ∀ x ∈ l, S.atLeast n t x)
    (q : S.quiet (n+3*Nat.card C) t l) :
    S.atLeast (n+3*Nat.card C) t l.prod := by
  classical
  have pick (x : X) : ∃ c, x ∈ l → S.R n x c ∧ t ≤ S.rank c := by
    by_cases h : x ∈ l
    · obtain ⟨c,r,a⟩ := input x h
      exact ⟨c,fun _ => ⟨r,a⟩⟩
    · exact ⟨1,fun p => (h p).elim⟩
  choose f hf using pick
  let col := FreeMonoid.lift f
  let A := FreeMonoid.of '' {x | x ∈ l}
  have base : ∀ u ∈ A, u.toList ≠ [] ∧ S.R n u.toList.prod (col u) ∧ t ≤ S.rank (col u) := by
    rintro u ⟨a,m,rfl⟩
    simpa [col] using hf a m
  have tr := Green.byClass col A (Nat.card C) (l.map FreeMonoid.of)
    (by simpa using ne) (by
      intro a m
      obtain ⟨x,h,rfl⟩ := List.mem_map.mp m
      exact ⟨x,h,rfl⟩) (Set.ncard_le_card _)
  have fwd : (l.map FreeMonoid.of).prod.toList = l := by
    clear input q ne base tr hf
    induction l with
    | nil => rfl
    | cons a l ih => simp [ih]
  have ok := S.ordinary col A base tr (by rwa [fwd])
  rw [fwd] at ok
  exact ⟨_,ok.2⟩
omit [Finite C] in
private theorem firstGain {l : List X} (bad : ¬ S.quiet n t l) :
    ∃ a v z, l = a ++ v ++ z ∧ v ≠ [] ∧ S.quiet n t a ∧ S.atLeast n (t+1) v.prod := by
  classical
  let P (i : ℕ) := ∃ a v z, l = a ++ v ++ z ∧ a.length = i ∧ v ≠ [] ∧ S.atLeast n (t+1) v.prod
  have some : ∃ i, P i := by
    by_contra neg
    apply bad
    rintro v ⟨a,z,h⟩ ne r
    exact neg ⟨_,a,v,z,h.symm,rfl,ne,r⟩
  obtain ⟨a,v,z,h,len,ne,r⟩ := Nat.find_spec some
  refine ⟨a,v,z,h,ne,?_,r⟩
  rintro w ⟨u,b,eq⟩ nw rw
  have lt : u.length < Nat.find some := by
    rw [← len,← eq,List.length_append,List.length_append]
    have := List.length_pos_of_ne_nil nw
    omega
  exact Nat.find_min some lt ⟨u,w,b ++ v ++ z,by rw [h,← eq]; simp [List.append_assoc],rfl,nw,rw⟩

omit [Finite C] in
private theorem joinLeft {u v : X} (a : S.atLeast n (t+1) u) (b : S.atLeast n t v) :
    S.atLeast (n+1) (t+1) (u*v) := by
  obtain ⟨x,h,r⟩ := a
  obtain ⟨y,h',_⟩ := b
  exact ⟨_,S.mul h h',r.trans ((le_max_left _ _).trans (S.both x y))⟩

omit [Finite C] in
private theorem joinRight {u v : X} (a : S.atLeast n t u) (b : S.atLeast n (t+1) v) :
    S.atLeast (n+1) (t+1) (u*v) := by
  obtain ⟨x,h,_⟩ := a
  obtain ⟨y,h',r⟩ := b
  exact ⟨_,S.mul h h',r.trans ((le_max_right _ _).trans (S.both x y))⟩

/-- Absorb each intervening quiet word into the next improving interval.
Only the final tail is attached to the preceding interval. -/
private theorem divide (l : List X) (ne : l ≠ []) (data : ∀ x ∈ l, S.atLeast n t x) :
    let N := n + 3*Nat.card C
    S.atLeast N t l.prod ∨
    ∃ xs : List X, xs ≠ [] ∧ xs.prod = l.prod ∧ ∀ x ∈ xs, S.atLeast (N+2) (t+1) x := by
  intro N
  by_cases q : S.quiet N t l
  · exact .inl (S.quietWord ne data q)
  right
  obtain ⟨a,v,z,eq,nv,qa,gain⟩ := S.firstGain q
  have left : S.atLeast (N+1) (t+1) (a ++ v).prod := by
    by_cases na : a = []
    · rw [na,List.nil_append]
      exact gain.up (by omega)
    rw [List.prod_append]
    apply S.joinRight _ gain
    exact S.quietWord na (by
      intro x m
      apply data x
      rw [eq]
      exact List.mem_append_left _ (List.mem_append_left _ m)) qa
  rw [eq,List.prod_append]
  by_cases nz : z = []
  · rw [nz,List.prod_nil,mul_one]
    exact ⟨[(a ++ v).prod],by simp,List.prod_singleton,by simpa using left.up (Nat.le_succ _)⟩
  have tail : ∀ x ∈ z, S.atLeast n t x := by
    intro x m
    apply data x
    rw [eq]
    exact List.mem_append_right _ m
  have len : z.length < l.length := by
    rw [eq,List.length_append,List.length_append]
    have := List.length_pos_of_ne_nil nv
    omega
  rcases divide z nz tail with endp|⟨xs,_,prod,high⟩
  · have u := S.joinLeft left (endp.up (show N ≤ N+1 by omega))
    exact ⟨[_],by simp,List.prod_singleton,by simpa only [List.mem_singleton,forall_eq] using u⟩
  · exact ⟨(a ++ v).prod :: xs,by simp,by rw [List.prod_cons,prod],by
      intro x m
      rcases List.mem_cons.mp m with rfl|a
      · exact left.up (Nat.le_succ _)
      · exact high x a⟩
termination_by l.length

/-- The extra height depends only on the number of colours and the
available rank differences, regardless of word length. -/
def heightBound (count b : ℕ) := 3*count + b * (3*count+2)

private theorem ranked (d n t : ℕ) (room : b ≤ t+d)
    (xs : List X) (ne : xs ≠ []) (data : ∀ x ∈ xs, S.atLeast n t x) :
    ∃ c, S.R (n+heightBound (Nat.card C) d) xs.prod c := by
  induction d generalizing n t xs with
  | zero =>
    rcases S.divide xs ne data with ⟨c,h,_⟩|⟨ys,hy,_,hs⟩
    · exact ⟨c,S.up (by simp [heightBound]) h⟩
    obtain ⟨y,m⟩ := List.exists_mem_of_ne_nil _ hy
    obtain ⟨c,_,r⟩ := hs y m
    have := S.bound c
    omega
  | succ d ih =>
    rcases S.divide xs ne data with ⟨c,h,_⟩|⟨ys,hy,eq,hs⟩
    · exact ⟨c,S.up (by unfold heightBound; omega) h⟩
    obtain ⟨c,h⟩ := ih _ (t+1) (by omega) _ hy hs
    rw [← eq]
    exact ⟨c,S.up (by unfold heightBound; rw [Nat.succ_mul d]; omega) h⟩

theorem uniform (l : List X) (ne : l ≠ []) (data : ∀ x ∈ l, ∃ c, S.R n x c) :
    ∃ c, S.R (n+heightBound (Nat.card C) b) l.prod c := by
  apply S.ranked b n 0 (by omega) l ne
  intro x m
  obtain ⟨c,u⟩ := data x m
  exact ⟨c,u,Nat.zero_le _⟩

#print axioms uniform
end Rules
end Direct.Ranked
