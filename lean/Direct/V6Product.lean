import DirectRanges
import TCS178

/-!
# Uniform coverage of nonempty products

The argument uses only a tower of projected monoids, monotone demands,
bounded splitting, and an operation on idempotent pairs. The precision
changes once per forest level, independently of the arity of a node.
-/
namespace Direct.Products
open Colour
set_option autoImplicit false

/-- Only indices at least `k` and projections to coarser levels are used. -/
structure Tower (P : ℕ → Type) [∀ m, Monoid (P m)] (B : Type) [Monoid B]
    [PartialOrder B] (k : ℕ) where
  proj : ∀ t m, P m →* P t
  identity : ∀ m, k ≤ m → ∀ u, proj m m u = u
  compose : ∀ q t m, k ≤ q → q ≤ t → t ≤ m → ∀ u, proj q t (proj t m u) = proj q m u
  Q : ∀ m, P m → B
  mono : ∀ {a b c d : B}, a ≤ b → c ≤ d → a*c ≤ b*d
  lower : ∀ t m, k ≤ t → t ≤ m → ∀ u, Q m u ≤ Q t (proj t m u)
  σ : ℕ → ℕ → ℕ
  ge : ∀ t L, k ≤ t → 1 ≤ L → t ≤ σ t L
  split : ∀ t L, k ≤ t → 1 ≤ L → ∀ p, σ t L ≤ p → ∀ xs : List (P p),
    1 ≤ xs.length → xs.length ≤ L →
    Q p xs.prod ≤ (xs.map (fun x => Q t (proj t p x))).prod
  R : P k → B → Prop
  mul : ∀ {x y g f}, R x g → R y f → R (x*y) (g*f)
  trigger : ∀ {e g}, R e g → e*e = e → g*g = g → R e (g * Q k e * g)

variable {P : ℕ → Type} [∀ m, Monoid (P m)] {B : Type} [Monoid B] [PartialOrder B]
    {k : ℕ} (D : Tower P B k)

namespace Tower
variable {m t t₀ p : ℕ}

def demand (t m : ℕ) (u : P m) := D.Q t (D.proj t m u)

def Covered (t : ℕ) {m : ℕ} (u : P m) :=
  ∃ g, D.R (D.proj k m u) g ∧ D.demand t m u ≤ g

theorem demand_mono (kt : k ≤ t) (tp : t ≤ p) (pm : p ≤ m) (u : P m) :
    D.demand p m u ≤ D.demand t m u := by
  have a := D.lower t p kt tp (D.proj p m u)
  rwa [D.compose t p m kt tp pm] at a

theorem raise (kt : k ≤ t) (tp : t ≤ p) (pm : p ≤ m) {u : P m}
    (c : D.Covered t u) : D.Covered p u := by
  obtain ⟨g,r,d⟩ := c
  exact ⟨g,r,(D.demand_mono kt tp pm u).trans d⟩

/-- Project to the splitting precision before cutting the product. -/
theorem splitAt {L : ℕ} (kt : k ≤ t) (pm : D.σ t L ≤ m)
    (xs : List (P m)) (pos : 1 ≤ xs.length) (len : xs.length ≤ L) :
    D.demand (D.σ t L) m xs.prod ≤ (xs.map (D.demand t m)).prod := by
  have l := pos.trans len
  have tp := D.ge t L kt l
  have a := D.split t L kt l _ (le_refl _) (xs.map (D.proj (D.σ t L) m))
    (by rwa [List.length_map]) (by rwa [List.length_map])
  rw [← map_list_prod,List.map_map] at a
  simp only [Function.comp_def,D.compose t _ _ kt tp pm] at a
  exact a

theorem two {L : ℕ} (large : 2 ≤ L) (kt : k ≤ t) (pm : D.σ t L ≤ m)
    {u v : P m} (x : D.Covered t u) (y : D.Covered t v) :
    D.Covered (D.σ t L) (u*v) := by
  obtain ⟨f,rf,h⟩ := x
  obtain ⟨g,rg,j⟩ := y
  have a := D.splitAt kt pm [u,v] (by simp) large
  simp only [List.prod_cons,List.prod_nil,mul_one,List.map_cons,List.map_nil] at a
  exact ⟨f*g,by rw [map_mul]; exact D.mul rf rg,a.trans (D.mono h j)⟩

/-- Nonempty pieces in their original order, before applying the split. -/
private def Grouping (t : ℕ) {m : ℕ} (xs : List (P m)) (i j n : ℕ) (g : B) :=
  i < j ∧ 0 < n ∧ ∃ ws : List (P m), ws.length = n ∧
    ws.prod = partProd xs i j ∧ (ws.map (D.demand t m)).prod ≤ g

variable {xs : List (P m)} {i j l n r : ℕ} {f g : B}

private theorem concat (a : D.Grouping t xs i j n f) (b : D.Grouping t xs j l r g) :
    D.Grouping t xs i l (n+r) (f*g) := by
  obtain ⟨ij,p,us,h,u,v⟩ := a
  obtain ⟨jl,q,vs,a,w,z⟩ := b
  refine ⟨ij.trans jl,by omega,us ++ vs,by rw [List.length_append,h,a],?_,?_⟩
  · rw [List.prod_append,u,w,cat xs ij jl]
  · rw [List.map_append,List.prod_append]
    exact D.mono v z

private theorem piece (ij : i < j) (h : D.demand t m (partProd xs i j) ≤ g) :
    D.Grouping t xs i j 1 g :=
  ⟨ij,by decide,[partProd xs i j],rfl,List.prod_singleton,by simpa using h⟩

private theorem mul_same {e : P k} (id : e*e = e) (u : D.R e f) (v : D.R e g) :
    D.R e (f*g) := by simpa only [id] using D.mul u v

local instance asSem {A : Type} [Monoid A] : TCS178.Sem A where
  mul := (· * ·)
  assoc := mul_assoc

variable {a : ℕ → B} {e : P k}

/-- Keep the contributions of all single factors in an end of a block. -/
private theorem spanGroup (id : e*e = e)
    (hs : ∀ i, i < xs.length → D.R e (a i) ∧ D.demand t m (partProd xs i (i+1)) ≤ a i)
    (s : TCS178.Span a i j g) (endpt : j ≤ xs.length) :
    D.R e g ∧ D.Grouping t xs i j (j-i) g := by
  induction s with
  | one =>
    obtain ⟨r,d⟩ := hs i endpt
    exact ⟨r,by rw [Nat.add_sub_cancel_left]; exact D.piece (by omega) d⟩
  | @more j x _ ih =>
    obtain ⟨r,d⟩ := hs j endpt
    obtain ⟨u,v⟩ := ih (by omega)
    have := v.1
    rw [show j+1-i=j-i+1 by omega]
    exact ⟨D.mul_same id u r,D.concat v (D.piece (by omega) d)⟩

private theorem spanExists {A : Type} [Monoid A] (a : ℕ → A) (ij : i < j) :
    ∃ x, TCS178.Span a i j x := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases h : i = j
    · subst j
      exact ⟨_,.one i⟩
    obtain ⟨_,u⟩ := ih (by omega)
    exact ⟨_,.more u⟩

/-- The nonempty middle has color e. It costs one piece and only the
projection inequality is applied to it. No soundness assumption on R
and no splitting step internal to the partition are required. -/
private theorem collect {s : ℕ} (id : e*e = e)
    (colors : ∀ u ∈ xs, D.proj k m u = e) (kt : k ≤ t) (tm : t ≤ m)
    (hs : ∀ i, i < xs.length → D.R e (a i) ∧ D.demand t m (partProd xs i (i+1)) ≤ a i)
    (layout : TCS178.Blocks.Partition s a i j n) (endpt : j ≤ xs.length) :
    (i = j ∧ n = 0) ∨ ∃ g, D.R e g ∧ D.Grouping t xs i j n g := by
  induction layout with
  | @plain i j le =>
    by_cases h : i = j
    · exact Or.inl ⟨h,by omega⟩
    obtain ⟨x,span⟩ := spanExists a (show i < j by omega)
    exact Or.inr ⟨x,D.spanGroup id hs span endpt⟩
  | @block i j b l x _ jb bl _ _ fst snd ix =>
    obtain ⟨rx,left⟩ := D.spanGroup id hs fst (by omega)
    have right := (D.spanGroup id hs snd endpt).2
    have mid : D.demand t m (partProd xs j b) ≤ D.Q k e := by
      have h := D.demand_mono (le_refl k) kt tm (partProd xs j b)
      unfold demand at h
      rwa [colPart _ id xs colors j b jb (by omega)] at h
    exact Or.inr ⟨_,D.trigger rx id ix,D.concat (D.concat left (D.piece jb mid)) right⟩
  | cat _ b ih jh =>
    have := b.asLayout.ordered
    rcases ih (by omega) with ⟨rfl,rfl⟩|⟨f,u,v⟩
    · rw [zero_add]
      exact jh endpt
    rcases jh endpt with ⟨rfl,rfl⟩|⟨g,w,z⟩
    · exact Or.inr ⟨f,u,v⟩
    exact Or.inr ⟨_,D.mul_same id u w,D.concat v z⟩

variable [Finite B]

private theorem boundTwo (A : Type) [Monoid A] [Finite A] :
    2 ≤ TCS178.Blocks.bound (Nat.card A) := by
  have pos : 0 < Nat.card A := Nat.card_pos
  have high : 2 ≤ 2 ^ Nat.card A := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) pos
  unfold TCS178.Blocks.bound
  omega

private theorem many (kt : k ≤ t) (pm : D.σ t (TCS178.Blocks.bound (Nat.card B)) ≤ m)
    (id : e*e = e) (big : 3 ≤ xs.length) (colors : ∀ u ∈ xs, D.proj k m u = e)
    (children : ∀ u ∈ xs, D.Covered t u) :
    D.Covered (D.σ t (TCS178.Blocks.bound (Nat.card B))) xs.prod := by
  classical
  have avail (i : ℕ) : ∃ g, i < xs.length → D.R e g ∧
      D.demand t m (partProd xs i (i+1)) ≤ g := by
    by_cases h : i < xs.length
    · obtain ⟨g,rf,d⟩ := children _ (Colour.head xs i h)
      rw [colors _ (Colour.head xs i h)] at rf
      exact ⟨g,fun _ => ⟨rf,d⟩⟩
    · exact ⟨1,fun u => (h u).elim⟩
  choose a ha using avail
  let _ := Fintype.ofFinite B
  let pool : List B := Finset.univ.toList
  have card : pool.length = Nat.card B := by simp [pool,Nat.card_eq_fintype_card]
  obtain ⟨n,layout,bound⟩ := TCS178.Blocks.partition pool (by simp [pool]) a xs.length
  rw [card] at bound
  have nonempty : 1 ≤ TCS178.Blocks.bound (Nat.card B) := (by decide : 1 ≤ 2).trans (boundTwo B)
  have tm := (D.ge t _ kt nonempty).trans pm
  rcases D.collect id colors kt tm ha layout (le_refl _) with ⟨_,_⟩|⟨g,r,_,pos,ws,len,val,d⟩
  · omega
  rw [whole] at val
  have a := (D.splitAt kt pm ws (by omega) (by omega)).trans d
  rw [val] at a
  refine ⟨g,?_,a⟩
  have c := colPart _ id xs colors 0 xs.length (by omega) (le_refl _)
  rw [whole] at c
  rwa [c]

/-- The constant piece bound L is used at every level, including binary nodes. -/
noncomputable def threshold (t₀ : ℕ) : ℕ → ℕ
  | 0 => t₀
  | h+1 => D.σ (threshold t₀ h) (TCS178.Blocks.bound (Nat.card B))

theorem threshold_ge (kt : k ≤ t₀) (h : ℕ) : t₀ ≤ D.threshold t₀ h := by
  induction h with
  | zero => exact le_refl _
  | succ h ih =>
    exact ih.trans (D.ge _ _ (kt.trans ih) ((by decide : 1 ≤ 2).trans (boundTwo B)))

private theorem prev (kt : k ≤ t₀) {h : ℕ} (hm : D.threshold t₀ (h+1) ≤ m) :
    D.threshold t₀ h ≤ m :=
  (D.ge _ _ (kt.trans (D.threshold_ge kt h)) ((by decide : 1 ≤ 2).trans (boundTwo B))).trans hm

private theorem forest {h : ℕ} {a : FreeMonoid (P k)}
    (gen : P m → Prop) (kt : k ≤ t₀) (leaf : ∀ u, gen u → D.Covered t₀ u)
    (tree : Factor (ink (P k)) (palette (P k)) h a) (hm : D.threshold t₀ h ≤ m)
    (xs : List (P m)) (gs : ∀ u ∈ xs, gen u) (c : xs.map (D.proj k m) = a.toList) :
    D.Covered (D.threshold t₀ h) xs.prod := by
  induction tree generalizing xs with
  | leaf m =>
    obtain ⟨a,rfl⟩ := m
    have len : xs.length = 1 := by simpa using congrArg List.length c
    obtain ⟨u,rfl⟩ := List.length_eq_one_iff.mp len
    rw [List.prod_singleton]
    exact D.raise kt (D.threshold_ge kt _) hm (leaf _ (gs u List.mem_cons_self))
  | @two h _ _ _ _ ih jh =>
    rw [FreeMonoid.toList_mul] at c
    obtain ⟨u,v,rfl,hu,hv⟩ := Colour.splitAt _ xs _ _ c
    rw [List.prod_append]
    exact D.two (boundTwo B) (kt.trans (D.threshold_ge kt h)) hm
      (ih (D.prev kt hm) u (fun _ m => gs _ (List.mem_append_left _ m)) hu)
      (jh (D.prev kt hm) v (fun _ m => gs _ (List.mem_append_right _ m)) hv)
  | @copies h e parts big id fixed _ ih =>
    obtain ⟨us,eq,len,ok⟩ := Colour.blocks (D.proj k m) gen
      (fun x => D.proj k m x = e ∧ D.Covered (D.threshold t₀ h) x) parts xs c gs (by
        intro w hw v vg vc
        refine ⟨?_,ih w hw (D.prev kt hm) v vg vc⟩
        rw [← inkProd,vc,FreeMonoid.ofList_toList,fixed _ hw])
    rw [← eq]
    exact D.many (kt.trans (D.threshold_ge kt h)) hm id (by omega)
      (fun u m => (ok u m).1) (fun u m => (ok u m).2)

variable [Finite (P k)]

/-- Uniform coverage of products (Section 7). The generators may vary
arbitrarily with precision. No relation between different Γ m is assumed.
The conclusion includes a generator equal to the unit via a singleton. -/
theorem uniformCoverage (Γ : ∀ m, P m → Prop) (kt : k ≤ t₀)
    (leaves : ∀ m, t₀ ≤ m → ∀ u, Γ m u → D.Covered t₀ u) :
    let H := 3 * Nat.card (P k)
    ∀ m, D.threshold t₀ H ≤ m → ∀ xs : List (P m), xs ≠ [] →
      (∀ u ∈ xs, Γ m u) → D.Covered (D.threshold t₀ H) xs.prod := by
  intro H m hm xs ne gs
  have tree := simon_linear (P k) (xs.map (D.proj k m)) (by simpa using ne)
  exact D.forest (Γ m) kt (leaves m ((D.threshold_ge kt H).trans hm)) tree hm xs gs rfl

#print axioms uniformCoverage
end Tower
end Direct.Products
