import V6Quotient

/-! # Pointlike tuples and separating covers at all grades

The only assumption on word tests in this abstract quotient layer is
the definition below: a test is determined by the answers at some
positive precision. The class predicates form a finite family at each
precision. Tuple indices may repeat values, and an empty index type
is allowed for both tuples and covers.
-/

namespace Direct.Limits.System
open Classical
set_option autoImplicit false
variable {M W : Type} [TCS178.Sem M] (S : System M W)

/-- The inverse image of one grade-i class. -/
def classTest (i k : Nat) (x : (S.seq k).U) (w : W) :=
  (S.seq k).ord.le i x ((S.seq k).eval w) ∧ (S.seq k).ord.le i ((S.seq k).eval w) x

def respects (i k : Nat) (P : W → Prop) :=
  ∀ x w u, S.classTest i k x w → S.classTest i k x u → (P w ↔ P u)

def levelTest (i : Nat) (P : W → Prop) := ∃ k, 1 ≤ k ∧ S.respects i k P

theorem classTest_self (i k : Nat) (w : W) :
    S.classTest i k ((S.seq k).eval w) w :=
  ⟨(S.seq k).ord.refl _ _, (S.seq k).ord.refl _ _⟩

theorem classTest_level (i k : Nat) (hk : 1 ≤ k) (x : (S.seq k).U) :
    S.levelTest i (S.classTest i k x) := by
  refine ⟨k,hk,?_⟩
  let O := (S.seq k).ord
  have move (y : (S.seq k).U) (u v : W)
      (a : S.classTest i k y u) (b : S.classTest i k y v)
      (r : S.classTest i k x u) : S.classTest i k x v :=
    ⟨O.trans _ _ _ _ r.1 (O.trans _ _ _ _ a.2 b.1),
     O.trans _ _ _ _ b.2 (O.trans _ _ _ _ a.1 r.2)⟩
  exact fun y u v a b => ⟨move y u v a b,move y v u b a⟩

theorem classTest_image (i k : Nat) (x : (S.seq k).U) (a : M) :
    S.Img i k x a ↔ ∃ w, S.classTest i k x w ∧ S.image w = a := by
  constructor
  · rintro ⟨y,xy,yx,rfl⟩
    refine ⟨(S.seq k).rep y,?_,?_⟩
    · rw [classTest,(S.seq k).onto]
      exact ⟨xy,yx⟩
    · rw [← S.images k,(S.seq k).onto]
  · rintro ⟨w,⟨xy,yx⟩,rfl⟩
    exact ⟨_,xy,yx,S.images k w⟩

theorem upgrade_test {i p q : Nat} {P : W → Prop} (hp : 1 ≤ p) (le : p ≤ q)
    (test : S.respects i p P) : S.respects i q P := by
  have move {z : (S.seq q).U} {w : W} (e : S.classTest i q z w) :
      S.classTest i p (S.proj p q z) w := by
    rw [classTest,← S.comm p q hp le w]
    exact ⟨S.le p q hp le _ _ _ e.1,S.le p q hp le _ _ _ e.2⟩
  exact fun _ w u a b => test _ w u (move a) (move b)

/-- A finite family always has a common precision. -/
theorem tests_together (i : Nat) (tests : List (W → Prop))
    (ok : ∀ L ∈ tests, S.levelTest i L) :
    ∃ k, 1 ≤ k ∧ ∀ L ∈ tests, S.respects i k L := by
  induction tests with
  | nil => exact ⟨1,Nat.le_refl _,by simp⟩
  | cons a tests ih =>
    obtain ⟨p,hp,u⟩ := ok a List.mem_cons_self
    obtain ⟨q,hq,v⟩ := ih (fun L m => ok L (List.mem_cons_of_mem _ m))
    refine ⟨max p q,by omega,?_⟩
    intro L m
    rcases List.mem_cons.mp m with rfl|e
    · exact S.upgrade_test hp (by omega) u
    · exact S.upgrade_test hq (by omega) (v _ e)

variable {I T : Type}

/-- Ordinary pointlikeness for the output g composed with the image map. -/
def tuplePointlike (i : Nat) (g : M → T) (s : I → T) :=
  ∀ tests : List (W → Prop), (∀ L ∈ tests, S.levelTest i L) →
    ∃ w : I → W, (∀ a, g (S.image (w a)) = s a) ∧
      ∀ a b, ∀ L ∈ tests, L (w a) ↔ L (w b)

def tupleInRow (i k : Nat) (g : M → T) (s : I → T) :=
  ∃ x, ∀ j, ∃ a, S.Img i k x a ∧ g a = s j

theorem tuple_iff [Nonempty W] {i K : Nat} (hk : 1 ≤ K) (tr : S.Transfers i K)
    (g : M → T) (s : I → T) :
    S.tuplePointlike i g s ↔ S.tupleInRow i K g s := by
  constructor
  · intro pt
    let tests := (S.seq K).points.map (S.classTest i K)
    have ok : ∀ L ∈ tests, S.levelTest i L := by
      intro L m
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp m
      exact S.classTest_level _ _ hk x
    obtain ⟨w,values,agree⟩ := pt tests ok
    by_cases nonempty : Nonempty I
    · let j := Classical.choice nonempty
      let x := (S.seq K).eval (w j)
      have mem : S.classTest i K x ∈ tests := List.mem_map.mpr ⟨x,(S.seq K).complete _,rfl⟩
      refine ⟨x,?_⟩
      intro a
      exact ⟨_,(S.classTest_image _ _ _ _).mpr ⟨w a,
        (agree j a _ mem).mp (S.classTest_self _ _ _),rfl⟩,values a⟩
    · exact ⟨(S.seq K).eval (Classical.choice ‹Nonempty W›),
        fun j => False.elim (nonempty ⟨j⟩)⟩
  · rintro ⟨x,contains⟩ tests ok
    obtain ⟨k,positive,all⟩ := S.tests_together i tests ok
    obtain ⟨y,move⟩ := tr k positive x
    have choices (j : I) : ∃ w, S.classTest i k y w ∧ g (S.image w) = s j := by
      obtain ⟨a,hit,eq⟩ := contains j
      obtain ⟨w,inClass,value⟩ := (S.classTest_image _ _ _ _).mp (move a hit)
      exact ⟨w,inClass,(congrArg g value).trans eq⟩
    let w := fun j => Classical.choose (choices j)
    have hw (j) := Classical.choose_spec (choices j)
    exact ⟨w,fun j => (hw j).2,fun a b L m => all _ m y _ _ (hw a).1 (hw b).1⟩

/-- Cover a language recognized by P. Each member misses at least one of
the languages recognized by the predicates Q j. -/
def separatingCover (i : Nat) (P : M → Prop) (Q : I → M → Prop) :=
  ∃ tests : List (W → Prop), (∀ L ∈ tests, S.levelTest i L) ∧
    (∀ w, P (S.image w) → ∃ L ∈ tests, L w) ∧
    ∀ L ∈ tests, ∃ j, ∀ w, L w → ¬ Q j (S.image w)

def rowHits (i k : Nat) (x : (S.seq k).U) (P : M → Prop) :=
  ∃ a, S.Img i k x a ∧ P a

theorem rowHits_iff (i k : Nat) (x : (S.seq k).U) (P : M → Prop) :
    S.rowHits i k x P ↔ ∃ w, S.classTest i k x w ∧ P (S.image w) := by
  constructor
  · rintro ⟨a,hit,pa⟩
    obtain ⟨w,inClass,rfl⟩ := (S.classTest_image _ _ _ _).mp hit
    exact ⟨w,inClass,pa⟩
  · rintro ⟨w,inClass,pa⟩
    exact ⟨_,(S.classTest_image _ _ _ _).mpr ⟨w,inClass,rfl⟩,pa⟩

theorem separating_iff {i K : Nat} (hk : 1 ≤ K) (tr : S.Transfers i K)
    (P : M → Prop) (Q : I → M → Prop) :
    S.separatingCover i P Q ↔
      ¬ ∃ x, S.rowHits i K x P ∧ ∀ j, S.rowHits i K x (Q j) := by
  constructor
  · rintro ⟨tests,legal,cover,miss⟩ ⟨x,hit,others⟩
    obtain ⟨k,positive,all⟩ := S.tests_together i tests legal
    obtain ⟨y,move⟩ := tr k positive x
    have transfer (L : M → Prop) (a : S.rowHits i K x L) :
        ∃ w, S.classTest i k y w ∧ L (S.image w) := by
      obtain ⟨b,e,f⟩ := a
      exact (S.rowHits_iff i k _ _).mp ⟨b,move b e,f⟩
    obtain ⟨w,inClass,pw⟩ := transfer P hit
    obtain ⟨L,mem,lw⟩ := cover w pw
    obtain ⟨j,empty⟩ := miss L mem
    obtain ⟨v,same,qv⟩ := transfer _ (others j)
    exact empty v ((all L mem y w v inClass same).mp lw) qv
  · intro no
    let selected := (S.seq K).points.filter fun x => decide (S.rowHits i K x P)
    refine ⟨selected.map (S.classTest i K),?_,?_,?_⟩
    · intro L m
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp m
      exact S.classTest_level _ _ hk x
    · intro w pw
      let x := (S.seq K).eval w
      have hit : S.rowHits i K x P :=
        (S.rowHits_iff _ _ _ _).mpr ⟨w,S.classTest_self _ _ _,pw⟩
      have m : x ∈ selected := List.mem_filter.mpr ⟨(S.seq K).complete _,decide_eq_true hit⟩
      exact ⟨_,List.mem_map.mpr ⟨x,m,rfl⟩,S.classTest_self _ _ _⟩
    · intro L mem
      obtain ⟨x,m,rfl⟩ := List.mem_map.mp mem
      have hit : S.rowHits i K x P := of_decide_eq_true (List.mem_filter.mp m).2
      obtain ⟨j,miss⟩ := Classical.not_forall.mp (fun all => no ⟨x,hit,all⟩)
      exact ⟨j,fun w u v => miss ((S.rowHits_iff _ _ _ _).mpr ⟨w,u,v⟩)⟩

theorem levelTest_iff (i : Nat) (P : M → Prop) :
    S.levelTest i (fun w => P (S.image w)) ↔ ∃ k, 1 ≤ k ∧ S.Decided i k P := by
  constructor
  · rintro ⟨k,positive,all⟩
    exact ⟨k,positive,fun w v a b => all _ w v (S.classTest_self i k w) ⟨a,b⟩⟩
  · rintro ⟨k,positive,decided⟩
    refine ⟨k,positive,?_⟩
    intro x w v a b
    exact decided w v ((S.seq k).ord.trans _ _ _ _ a.2 b.1)
      ((S.seq k).ord.trans _ _ _ _ b.2 a.1)

/-- Corollary 9.3. All tests use the same p_h, and the same finite
quotient works for every accepting predicate and output map. Nonemptiness
of W is used only for the empty tuple. -/
theorem allRowTests [Nonempty W] {B : Limits} (b : B.Exact M) (pos : 1 ≤ B.h)
    (depth : ∀ k, 1 ≤ k → B.h ≤ (S.seq k).ord.depth)
    (ref : S.Nested B.h) {p : Params} (c : (S.levels b).assemble.Certificate p) :
    ∀ i ∈ low B.h,
      (∀ P, S.levelTest i (fun w => P (S.image w)) ↔ S.Pure i (p B.h) P) ∧
      (∀ (I T : Type) (g : M → T) (s : I → T),
        S.tuplePointlike i g s ↔ S.tupleInRow i (p B.h) g s) ∧
      ∀ (I : Type) (P : M → Prop) (Q : I → M → Prop),
        S.separatingCover i P Q ↔
          ¬ ∃ x, S.rowHits i (p B.h) x P ∧ ∀ j, S.rowHits i (p B.h) x (Q j) := by
  intro i hi
  obtain ⟨hk,all⟩ := S.allLevels b pos depth ref c
  obtain ⟨tr,_,membership⟩ := all i hi
  exact ⟨fun P => (S.levelTest_iff i P).trans (membership P),
    fun _ _ => S.tuple_iff hk tr,fun _ => S.separating_iff hk tr⟩

#print axioms tuple_iff
#print axioms separating_iff
#print axioms allRowTests

end Direct.Limits.System
