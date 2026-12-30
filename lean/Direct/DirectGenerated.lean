import DirectGenerator
namespace Direct.Limits.Task
open TCS178 TCS178.OrdSem
set_option autoImplicit false
variable {M W A : Type} [Sem M] [Sem W] {B : Limits} {S : System M W}
    {b : B.Exact M} (L : Task S b A)

/-- Old parameters vanish at the omitted coordinate and outside the mask. -/
def OldParams (n : Params) := n L.j = 0 ∧ ∀ i, i ∉ low B.h → n i = 0

theorem before {i n} (ok : L.OldParams (inc n i)) :
    i ≠ L.j ∧ i ∈ low B.h ∧ L.OldParams n := by
  have a : inc n i i = n i + 1 := by simp [inc,put]
  have ij : i ≠ L.j := fun e => by subst i; have := ok.1; omega
  have m : i ∈ low B.h := Classical.byContradiction (fun e => by have := ok.2 i e; omega)
  exact ⟨ij,m,by simpa only [inc,put,if_neg (Ne.symm ij)] using ok.1,
    fun t u => by simpa only [inc,put,if_neg (show t ≠ i from fun e => u (e ▸ m))] using ok.2 t u⟩

def Prior (n : Params) (q : Nat) :=
  ∀ i, ∀ n', n = inc n' i → ∃ t, L.k ≤ t ∧ L.price t ≤ q ∧ L.Extend n' t

/-- The three kinds of generators in Γ, including the empty word.
Success uses the demand at q, independently of the input precision m. -/
def CoveredGenerators (n : Params) (q : Nat) :=
  (∀ w, L.letters.short w → L.Success n q w (diag B S n w)) ∧
  ∀ m, q ≤ m → ∀ n' i, n = inc n' i → i ≠ L.j → i ∈ low B.h →
    ∀ w f, Joint (L.actual m).laws n' ((S.seq m).eval w) f →
      L.Success n q w (put f i (TCS178.L (data (L.actual m).laws) n' f i)) ∧
      (Idem ((S.seq m).eval w) → (∀ t, Idem (f t)) →
       L.Success n q w (put f i (G (data (L.actual m).laws) n' ((S.seq m).eval w) f i)))

/-- Section 7.4. Use the induction hypothesis only to cover the generators. -/
theorem coverGenerators {n : Params} {q : Nat} (kq : L.k ≤ q)
    (prior : L.Prior n q) : L.CoveredGenerators n q := by
  refine ⟨L.atomic n q kq,?_⟩
  intro m qm a i eq ij _ w f h
  obtain ⟨t,kt,pq,sub⟩ := prior i a eq
  have tm := Nat.le_trans pq qm
  have tq := Nat.le_trans (L.price_ge t) pq
  have premise := sub m (Nat.le_trans tq qm) w f h
  rw [eq]
  exact ⟨L.later (L.lifted (m := m) ij premise) (Nat.le_trans L.pos kt) tq,
    fun ix ids => L.later (L.expanded ij premise kt tm ix ids)
      (Nat.le_trans (Nat.le_trans L.pos kt) (L.price_ge t)) pq⟩

/-- From the generator hypothesis to a product of covered factors. -/
theorem generated {m q n x f} (h : Joint (L.actual m).laws n x f)
    (ok : L.OldParams n) (gens : L.CoveredGenerators n q) (qm : q ≤ m) :
    ∃ w, (S.seq m).eval w = x ∧ Generated (L.Good n q) (w,B.old (L.raiseN n) L.j f) := by
  induction h with
  | diag n x =>
    let w := (S.seq m).rep x
    have e : S.image w = (S.seq m).ord.img x := by
      exact (S.images m w).symm.trans (congrArg (S.seq m).ord.img ((S.seq m).onto x))
    have g := L.generatedDiag n _ gens.1 w
    unfold Task.diag at g
    rw [e] at g
    exact ⟨w,(S.seq m).onto x,g⟩
  | @prod n x y c d _ _ ih jh =>
    obtain ⟨u,rfl,a⟩ := ih ok gens
    obtain ⟨v,rfl,b⟩ := jh ok gens
    rw [Old.mul]
    exact ⟨u*v,L.cuts.cat m _ _,a.mul b⟩
  | @lift n x f i h _ =>
    obtain ⟨w,rfl⟩ : ∃ w, (S.seq m).eval w = x := ⟨_,(S.seq m).onto _⟩
    obtain ⟨ne,hi,_⟩ := L.before ok
    exact ⟨w,rfl,.leaf (L.toGood (gens.2 m qm n i rfl ne hi w f h).1)⟩
  | @expand n x f i h ix ids _ =>
    obtain ⟨w,rfl⟩ : ∃ w, (S.seq m).eval w = x := ⟨_,(S.seq m).onto _⟩
    obtain ⟨ne,hi,_⟩ := L.before ok
    exact ⟨w,rfl,.leaf (L.toGood ((gens.2 m qm n i rfl ne hi w f h).2 ix ids))⟩

theorem restore {n d m w u f} (kd : L.k ≤ d) (dm : d ≤ m)
    (e : (S.seq m).eval u = (S.seq m).eval w)
    (h : L.Success n d u f) : L.Success n d w f := by
  obtain ⟨g,a,c,v⟩ := h
  have same (k) (p : 1 ≤ k) (le : k ≤ m) :
      (S.seq k).eval u = (S.seq k).eval w := by rw [← S.comm k m p le,← S.comm k m p le,e]
  rw [same L.k L.pos (Nat.le_trans kd dm)] at a
  have q : L.need d u = L.need d w := by
    unfold need
    rw [Levels.pointQ,Levels.pointQ]
    have eq : ((S.levels b).seq d).eval u = ((S.levels b).seq d).eval w :=
      same d (Nat.le_trans L.pos kd) dm
    rw [eq]
  rw [q] at v
  exact ⟨g,a,c,v⟩
#print axioms generated
end Direct.Limits.Task
