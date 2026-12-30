import V6Universal
import V6Test

/-! # The class-pair test of Section 3.5

A cell uses a representative of each class. Its value is unchanged by
replacing either representative. In the local recurrence the selected
target class is common to *all* source slots. At one slot a single
point must work for all higher-grade queries.
-/

namespace Direct.Graded.Frame
open Classical
set_option autoImplicit false
variable {M X Y : Type} (F : Frame X M) (G : Frame Y M)

def cell (h i : Nat) (x : X) (y : Y) : Prop := G.Models y (F.univ h i x)

/-- Replacing an index does not affect the positions of strict successors. -/
theorem succs_eq {i : Nat} {x x' : X} (xx' : F.le i x x') (x'x : F.le i x' x) :
    F.succs i x = F.succs i x' := by
  unfold succs
  apply congrArg (fun p => ((F.layer i).spine 0 F.points).filter p)
  funext a
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_iff,decide_eq_true_iff]
  exact ⟨fun h => ⟨F.trans _ _ _ _ x'x h.1,fun e => h.2 (F.trans _ _ _ _ e x'x)⟩,
    fun h => ⟨F.trans _ _ _ _ xx' h.1,fun e => h.2 (F.trans _ _ _ _ e xx')⟩⟩

theorem univ_eq {i : Nat} {x x' : X} (xx' : F.le i x x') (x'x : F.le i x' x)
    (h : Nat) : F.univ h i x = F.univ h i x' := by
  have above' (a) : F.le i x a ↔ F.le i x' a :=
    ⟨F.trans _ _ _ _ x'x, F.trans _ _ _ _ xx'⟩
  have below' (a) : F.le i a x ↔ F.le i a x' :=
    ⟨fun e => F.trans _ _ _ _ e xx', fun e => F.trans _ _ _ _ e x'x⟩
  have eqv : F.peers i x = F.peers i x' := by
    unfold peers
    apply congrArg (fun p => F.points.filter p)
    funext a
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_iff,decide_eq_true_iff]
    simp [View.Eqv, layer, above', below']
  have strict := F.succs_eq xx' x'x
  rw [univ, univ.eq_1 F h i x',eqv,strict]

theorem cell_congr {h i : Nat} {x x' : X} {y y' : Y}
    (xx' : F.le i x x') (x'x : F.le i x' x)
    (yy' : G.le i y y') (y'y : G.le i y' y) :
    F.cell G h i x y ↔ F.cell G h i x' y' := by
  unfold cell
  rw [F.univ_eq xx' x'x]
  exact ⟨fun m => m.down (by rw [F.grade]; exact y'y),
    fun m => m.down (by rw [F.grade]; exact yy')⟩

def step (h : Nat) (R : Nat → X → Y → Prop) (i : Nat) (x : X) (y : Y) :=
  ∃ z, G.le i y z ∧
    (∀ a, F.le i x a → F.le i a x →
      ∃ b, G.le i z b ∧ G.le i b z ∧ G.img b = F.img a ∧
        ∀ j ∈ above h i, R j a b) ∧
    ∀ x', F.le i x x' → ¬ F.le i x' x → R i x' z

theorem cell_iff (h i : Nat) (x : X) (y : Y) :
    F.cell G h i x y ↔ F.step G h (F.cell G h) i x y := by
  unfold cell step
  rw [Models,F.grade]
  constructor
  · rintro ⟨z,yz,slots',kids'⟩
    refine ⟨z,yz,?_,?_⟩
    · intro a xa ax
      obtain ⟨b,zb,bz,col,entries⟩ := slots' _ ((F.slots h i x _).mpr
        ⟨a,F.peer.mpr ⟨xa,ax⟩,rfl⟩)
      exact ⟨b,zb,bz,col, fun j m => entries _
        (List.mem_map.mpr ⟨⟨j,m⟩,List.mem_attach _ _,rfl⟩)⟩
    · intro x' hx back
      obtain ⟨u,mu,ux,xu⟩ := F.reach hx back
      rw [← F.univ_eq ux xu]
      exact kids' _ ((F.kids h i x _).mpr ⟨u,mu,rfl⟩)
  · rintro ⟨z,yz,slots',kids'⟩
    refine ⟨z,yz,?_,?_⟩
    · intro s m
      obtain ⟨a,ma,rfl⟩ := (F.slots _ _ _ _).mp m
      obtain ⟨b,zb,bz,col,entries⟩ := slots' a (F.peer.mp ma).1 (F.peer.mp ma).2
      refine ⟨b,zb,bz,col,?_⟩
      intro q mq
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp mq
      exact entries _ j.property
    · intro q mq
      obtain ⟨u,mu,rfl⟩ := (F.kids _ _ _ _).mp mq
      exact kids' u (F.next mu).1 (F.next mu).2


noncomputable def indexRank (h i : Nat) (x : X) :=
  (h-i)*(F.points.length + 1) + (F.succs i x).length

theorem succs_length (i : Nat) (x : X) : (F.succs i x).length ≤ F.points.length :=
  Nat.le_trans (List.length_filter_le _ _)
    (Classical.choose_spec ((F.layer i).classOrder 0 F.points)).1

theorem indexRank_up {h i j : Nat} (ij : i < j) (jh : j ≤ h) (x a : X) :
    F.indexRank h j a < F.indexRank h i x := by
  have b := F.succs_length j a
  have m := Nat.mul_le_mul_right (F.points.length+1)
    (show (h-j)+1 ≤ h-i by omega)
  rw [Nat.add_mul, Nat.one_mul] at m
  unfold indexRank
  omega

theorem indexRank_next {h i : Nat} {x a : X} (xa : F.le i x a) (ax : ¬ F.le i a x) :
    F.indexRank h i a < F.indexRank h i x := by
  obtain ⟨u,m,ua,au⟩ := F.reach xa ax
  have d := F.drop m
  rw [F.succs_eq ua au] at d
  exact Nat.add_lt_add_left d _

theorem indexRank_bound {h i : Nat} (hi : i ∈ low h) (x : X) :
    F.indexRank h i x < h * (F.points.length+1) := by
  have b := F.succs_length i x
  obtain ⟨pos,upper⟩ := low_mem.mp hi
  have m := Nat.mul_le_mul_right (F.points.length+1) (show (h-i)+1 ≤ h by omega)
  rw [Nat.add_mul, Nat.one_mul] at m
  unfold indexRank
  omega

/-- The executable part takes comparison tables, with no classical
decisions required to run it. A true entry is stored as its index. -/
structure Comparisons (F : Frame X M) where
  cmp : Nat → X → X → Bool
  spec : ∀ i x y, cmp i x y = true ↔ F.le i x y

variable (f : F.Comparisons) (g : G.Comparisons)

def indices (h : Nat) : List (Nat × X × Y) :=
  (List.range h).flatMap fun k => F.points.flatMap fun a =>
    G.points.map fun b => (k+1,a,b)

theorem index_mem {h i : Nat} (hi : i ∈ low h) (x : X) (y : Y) :
    (i,x,y) ∈ F.indices G h := by
  obtain ⟨lo,up⟩ := low_mem.mp hi
  refine List.mem_flatMap.mpr ⟨i-1,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_flatMap.mpr ⟨x,F.complete x,?_⟩
  refine List.mem_map.mpr ⟨y,G.complete y,?_⟩
  simp [Nat.sub_add_cancel lo]

theorem index_count (h : Nat) :
    (F.indices G h).length = h * F.points.length * G.points.length := by
  have const {A : Type} (l : List A) (q : Nat) :
      (l.map (fun _ => q)).sum = l.length*q := by
    induction l with
    | nil => simp
    | cons a l ih => simp [ih,Nat.add_mul,Nat.add_comm]
  simp [indices, List.length_flatMap, Nat.mul_assoc, const]

variable [DecidableEq X] [DecidableEq Y] [DecidableEq M]

def query (h : Nat) (R : List (Nat × X × Y)) (i : Nat) (x : X) (y : Y) : Bool :=
  G.points.any fun z => g.cmp i y z &&
    (F.points.all fun a => !(f.cmp i x a && f.cmp i a x) ||
      G.points.any fun b => g.cmp i z b && g.cmp i b z && decide (G.img b = F.img a) &&
        (above h i).all fun j => decide ((j,a,b) ∈ R)) &&
    F.points.all fun a => !(f.cmp i x a && !f.cmp i a x) || decide ((i,a,z) ∈ R)

theorem query_spec (h : Nat) (R : List (Nat × X × Y)) (i : Nat) (x : X) (y : Y) :
    F.query G f g h R i x y = true ↔ F.step G h (fun j a b => (j,a,b) ∈ R) i x y := by
  simp [query, step, List.any_eq_true, List.all_eq_true, F.complete, G.complete,
    f.spec, g.spec, Bool.eq_false_iff, and_assoc, or_iff_not_imp_left]


/-- A synchronous round reads only the preceding finite table. -/
def table (h : Nat) : Nat → List (Nat × X × Y)
  | 0 => []
  | n+1 =>
      let previous := table h n
      (F.indices G h).filter (fun a => F.query G f g h previous a.1 a.2.1 a.2.2)

theorem table_size (h n : Nat) :
    (F.table G f g h n).length ≤ h * F.points.length * G.points.length := by
  cases n with
  | zero => simp [table]
  | succ n =>
    rw [table, ← F.index_count G h]
    exact List.length_filter_le _ _

omit [DecidableEq X] [DecidableEq Y] [DecidableEq M] in
theorem step_eq {h i : Nat} {x : X} {y : Y} {R S : Nat → X → Y → Prop}
    (hi : i ∈ low h)
    (earlier : ∀ j ∈ low h, ∀ a b, F.indexRank h j a < F.indexRank h i x →
      (R j a b ↔ S j a b)) :
    F.step G h R i x y ↔ F.step G h S i x y := by
  unfold step
  apply exists_congr
  intro z
  apply and_congr Iff.rfl
  apply and_congr
  · apply forall_congr'
    intro a
    apply forall_congr'
    intro _
    apply forall_congr'
    intro _
    apply exists_congr
    intro b
    apply and_congr Iff.rfl
    apply and_congr Iff.rfl
    apply and_congr Iff.rfl
    apply forall_congr'
    intro j
    apply forall_congr'
    intro m
    obtain ⟨ij,jh⟩ := mem_above.mp m
    exact earlier j (low_mem.mpr ⟨by omega,jh⟩) a b (F.indexRank_up ij jh x a)
  · apply forall_congr'
    intro x'
    apply forall_congr'
    intro xx'
    apply forall_congr'
    intro back
    exact earlier i hi x' z (F.indexRank_next xx' back)

/-- Every entry of rank below the round counter has already stabilized. -/
theorem table_spec (h n : Nat) {i : Nat} (hi : i ∈ low h) (x : X) (y : Y)
    (bound : F.indexRank h i x < n) :
    (i,x,y) ∈ F.table G f g h n ↔ F.cell G h i x y := by
  induction n generalizing i x y with
  | zero => omega
  | succ n ih =>
    rw [table,List.mem_filter, and_iff_right (F.index_mem G hi x y)]
    rw [F.query_spec G f g,F.cell_iff G h i x y]
    exact F.step_eq G hi (fun _ m a b lt => ih m a b (Nat.lt_of_lt_of_le lt (Nat.le_of_lt_succ bound)))

def evaluate (h i : Nat) (x : X) (y : Y) : Bool :=
  decide ((i,x,y) ∈ F.table G f g h (h*(F.points.length+1)))

theorem evaluate_iff (h i : Nat) (hi : i ∈ low h) (x : X) (y : Y) :
    F.evaluate G f g h i x y = true ↔ G.Models y (F.univ h i x) := by
  rw [evaluate,decide_eq_true_iff]
  exact F.table_spec G f g h _ hi x y (F.indexRank_bound hi x)

/-- The Boolean lookup is equivalent to inclusion of every finite tree. -/
theorem table_covers (h i : Nat) (hi : i ∈ low h) (x : X) (y : Y) :
    F.evaluate G f g h i x y = true ↔ F.Covers G h i x y :=
  (F.evaluate_iff G f g h i hi x y).trans (F.universal G hi x y).symm

#print axioms cell_iff
#print axioms cell_congr
#print axioms table_covers
#print axioms evaluate_iff
#print axioms table_size
end Direct.Graded.Frame
