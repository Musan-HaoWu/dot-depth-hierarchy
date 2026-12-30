import DirectPool
namespace Direct.Limits.Stage
open TCS178
set_option autoImplicit false
variable {M X : Type} [Sem M] [Sem X] {B : Limits} {k : Nat} {α : X → M}
    (S : Stage B k α) (L : List (Row B M X))

def step (p : Row B M X → Prop) (r : Row B M X) : Prop :=
  p r ∨ r ∈ L ∧
    (r.2.2 = (fun i => (data S.laws).diag r.2.1 i (r.1 i)) ∨
      ∃ u ∈ L, p u ∧ (
        (∃ v ∈ L, p v ∧ u.1 = v.1 ∧ r = (u.1,u.2.1*v.2.1,Times u.2.2 v.2.2)) ∨
        (∃ i ∈ B.coords, r = (inc u.1 i,u.2.1,put u.2.2 i (TCS178.L (data S.laws) u.1 u.2.2 i))) ∨
        (∃ i ∈ B.coords, Idem u.2.1 ∧ (∀ j ∈ B.coords, Idem (u.2.2 j)) ∧
          r = (inc u.1 i,u.2.1,put u.2.2 i (G (data S.laws) u.1 u.2.1 u.2.2 i)))))

def updates : Operator (Row B M X) where
  next := S.step L
  keep _ _ := Or.inl
  mono := by
    intro p q pq r e
    rcases e with a|⟨m,a|⟨u,s,f,t⟩⟩
    · exact .inl (pq _ a)
    · exact .inr ⟨m,.inl a⟩
    refine .inr ⟨m,.inr ⟨u,s,pq u f,?_⟩⟩
    rcases t with ⟨v,d,g,l,w⟩|t
    · exact .inl ⟨v,d,pq v g,l,w⟩
    exact .inr t

def closed := (S.updates L).round L.length

theorem finalStep (r) (p : S.step L (S.closed L) r) : S.closed L r :=
  (S.updates L).fixed L (fun _ h _ e => e.elim (h _) And.left) r p

variable {P : List M} {U : List X} {N : Params}
    (yes : ∀ x, x ∈ P) (all : ∀ y, y ∈ U) (exactB : B.Exact M)

include exactB in
theorem closedSound (r : Row B M X) (m : S.closed L r) :
    Joint S.laws r.1 r.2.1 r.2.2 := by
  refine (S.updates L).least (fun e => Joint S.laws e.1 e.2.1 e.2.2) ?_ _ _ m
  intro z e
  rcases e with h|⟨_,h|⟨⟨n,x,f⟩,_,h,u⟩⟩
  · exact h
  · rw [h]; exact .diag _ _
  rcases u with ⟨⟨l,y,g⟩,_,q,eq,rfl⟩|⟨i,_,rfl⟩|⟨i,_,ix,fi,rfl⟩
  · change n = l at eq; subst l
    exact .prod h q
  · exact .lift i h
  · exact .expand i h ix (S.allIdem exactB h fi)

include yes all exactB in
theorem closedComplete {n x f} (j : Joint S.laws n x f) (b : B.boundedN N n) :
    S.closed (B.rows P U N) (n,x,f) := by
  induction j with
  | diag n x =>
    exact S.finalStep _ _ (.inr ⟨S.row yes all exactB (.diag _ _) b,.inl rfl⟩)
  | @prod n x y f g h q ih iq =>
    exact S.finalStep _ _ (.inr ⟨S.row yes all exactB (.prod h q) b,
      .inr ⟨_,S.row yes all exactB h b,ih b,.inl ⟨_,S.row yes all exactB q b,iq b,rfl,rfl⟩⟩⟩)
  | lift i h ih =>
    obtain ⟨m,t⟩ := prior b
    exact S.finalStep _ _ (.inr ⟨S.row yes all exactB (.lift i h) b,
      .inr ⟨_,S.row yes all exactB h t,ih t,.inr (.inl ⟨_,m,rfl⟩)⟩⟩)
  | expand i h ix fi ih =>
    obtain ⟨m,t⟩ := prior b
    exact S.finalStep _ _ (.inr ⟨S.row yes all exactB (.expand i h ix fi) b,
      .inr ⟨_,S.row yes all exactB h t,ih t,
        .inr (.inr ⟨_,m,ix,fun j _ => fi j,rfl⟩)⟩⟩)

include yes all exactB in
theorem saturation {n x f} (b : B.boundedN N n) :
    Joint S.laws n x f ↔ S.closed (B.rows P U N) (n,x,f) :=
  ⟨fun j => S.closedComplete yes all exactB j b,S.closedSound _ exactB _⟩
#print axioms saturation
end Direct.Limits.Stage
