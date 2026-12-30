/- Extracted from Hao Wu and Liangran Zhao, DotDepth.lean, Apache-2.0,
commit 01266a86f00fb88eb4fa0327baec102c4b018d7c. Reorganized the general
machine compiler, encoding lemmas and language definitions for this project.
See also the parent project's NOTICE.md and LICENSE. -/
import DirectLanguages
import Definitions.hex_ec.hex_7f.Def_TCS500_A_Automata
/- AtlasMachine.Fuel -/
section DDUnit001

/-!
# The official AtlasA machine, runs with enough fuel

The work tapes are two-sided. The copy of the input has endmarkers and
its head is clamped just as in the specification. We never write to the
output port and use only deterministic table entries. We only require
existence of a halting time, without an estimate on that time.
-/

namespace LanguageBase.AtlasMachine
noncomputable section

open AtlasA Turing Turing.PartrecToTM2
open scoped Classical

abbrev Control (M : TM) := Fin (M.states+1)
abbrev Sym (M : TM) := Fin (M.symbols+1)
abbrev Index (M : TM) := Fin M.tapes
abbrev Cmd (M : TM) := Operation (Control M) (Sym M) (Index M)
abbrev Snap (M : TM) := Index M → Sym M

variable {M : TM} {x : Bits} {s : Config M} {b : Bool}

def scan (s : Config M) : Snap M := fun i => s.tape i (s.head i)

def nextPos (x : Bits) (p : ℤ) (dir : Motion) : ℤ :=
  max 0 (min ((x.length+1 : ℕ) : ℤ) (shift p dir))

def advance (x : Bits) (s : Config M) (q : Control M) (dir : Motion)
    (w : Snap M) (d : Index M → Motion) : Config M :=
  let head i := shift (s.head i) (d i)
  {q, p := nextPos x s.p dir,head
   tape := fun i j => if j = s.head i then w i else s.tape i j
   lo := fun i => min (s.lo i) (head i)
   hi := fun i => max (s.hi i) (head i)
   trail := s.trail, outRev := s.outRev}

def Ends (x : Bits) (s : Config M) (b : Bool) : Prop :=
  ∀ oracle, ∃ t r, M.exec x oracle t s = some r ∧ r.yes = b

theorem done (h : M.table s.q (symbolAt x s.p) (scan s) = .one (.halt b)) :
    Ends x s b := by
  intro o
  refine ⟨1,⟨b,spaceUsed s,s.trail,s.outRev.reverse⟩,?_,rfl⟩
  rw [TM.exec]
  unfold scan at h
  rw [h]

theorem more {q : Control M} {dir : Motion} {w : Snap M} {d : Index M → Motion}
    (h : M.table s.q (symbolAt x s.p) (scan s) = .one (.step q dir w d none))
    (end' : Ends x (advance x s q dir w d) b) : Ends x s b := by
  intro o
  obtain ⟨t,r,eq,e⟩ := end' o
  refine ⟨t+1,r,?_,e⟩
  rw [TM.exec]
  unfold scan at h
  rw [h]
  exact eq

theorem fuel_unique (det : Deterministic M) {o : ℕ → Bool} {i j : ℕ} {a b : Result}
    (ha : M.exec x o i s = some a) (hb : M.exec x o j s = some b) : a = b := by
  induction i generalizing j s with
  | zero => cases ha
  | succ i ih =>
    cases j with
    | zero => cases hb
    | succ j =>
      obtain ⟨op,e⟩ := det s.q (symbolAt x s.p) (scan s)
      unfold scan at e
      rw [TM.exec,e] at ha hb
      cases op with
      | halt b => exact Option.some.inj (ha.symm.trans hb)
      | step q dir w d emit => exact ih ha hb

theorem recursive_of_ends (M : TM) (det : Deterministic M) (L : Lang)
    (answer : ∀ x, ∃ b, Ends x (initial M) b ∧ (L x ↔ b = true)) : Recursive L := by
  refine ⟨M,fun _ => det,?_⟩
  intro x
  obtain ⟨b,end',correct⟩ := answer x
  refine ⟨?_,correct.trans ?_⟩
  · intro o
    obtain ⟨t,r,h,_⟩ := end' o
    exact ⟨t,r,h,by simp [within]⟩
  · constructor
    · intro e
      obtain ⟨t,r,h,hb⟩ := end' (fun _ => false)
      exact ⟨_,t,r,h,hb.trans e⟩
    · rintro ⟨o,j,r,h,hr⟩
      obtain ⟨i,a,ha,e⟩ := end' o
      rw [← e,fuel_unique det ha h]
      exact hr

end
end LanguageBase.AtlasMachine

end DDUnit001


/- AtlasMachine.Source -/
section DDUnit002

/-!
# A small interface of actions on the four work tapes

Each logical work tape contains a stack. The current cell holds its
top, so removing an element requires one transition, while adding one
requires a move followed by a write. A run carries a proof that every
control location it uses belongs to the chosen finite support.
-/

namespace LanguageBase.AtlasMachine
noncomputable section

open AtlasA Turing Turing.PartrecToTM2
open scoped Classical

abbrev Store := K' → List Γ'
abbrev Tops := K' → Option Γ'
abbrev empty : Store := fun _ => []

def tops (z : Store) : Tops := fun i => (z i).head?

inductive Action
  | keep
  | push (i : K') (a : Γ')
  | pop (i : K')

def Action.apply : Action → Store → Store
  | .keep, z => z
  | .push i a, z => Function.update z i (a :: z i)
  | .pop i, z => Function.update z i (z i).tail

inductive Op (Q : Type)
  | halt (b : Bool)
  | step (next : Q) (dir : Motion) (act : Action)

structure Program (Q : Type) where
  start : Q
  support : Set Q
  finite : support.Finite
  command : Q → InSym → Tops → Op Q

variable {Q : Type}

inductive Runs (P : Program Q) (x : Bits) : Q → ℤ → Store → Bool → Prop where
  | stop {q p z b} (valid : q ∈ P.support)
      (cmd : P.command q (symbolAt x p) (tops z) = .halt b) : Runs P x q p z b
  | step {q p z b r dir act} (valid : q ∈ P.support)
      (cmd : P.command q (symbolAt x p) (tops z) = .step r dir act)
      (rest : Runs P x r (nextPos x p dir) (act.apply z) b) : Runs P x q p z b

theorem Runs.in_support {P : Program Q} {x : Bits} {q : Q} {p : ℤ} {z : Store} {b : Bool}
    (h : Runs P x q p z b) : q ∈ P.support := by
  cases h with
  | stop valid _ => exact valid
  | step valid _ _ => exact valid

/-- An arbitrary finite support can be encoded in positive names,
with the designated starting value represented by zero. -/
structure Names (Q : Type) (start : Q) (S : Set Q) where
  width : ℕ
  code : Q → Fin (width+1)
  decode : Fin (width+1) → Q
  zero : code start = 0
  read : ∀ q ∈ S, decode (code q) = q

def Names.make {S : Set Q} (start : Q) (finite : S.Finite) : Names Q start S :=
  let := finite.fintype
  let e := Fintype.equivFin (↥S)
  {width := Fintype.card (↥S)
   code := fun a => if a=start then 0 else if h : a ∈ S then (e ⟨a,h⟩).succ else 0
   decode := Fin.cases start (fun i => (e.symm i).val)
   zero := by simp
   read := by
    intro q h
    by_cases hs : q=start
    · simp [hs]
    · simp [hs,h]}

inductive Phase (Q : Type)
  | enter (q : Q)
  | fill (q : Q) (i : K') (a : Γ')

/-- All four stacks of the particular mathlib simulator. -/
def key : Fin 4 ≃ K' where
  toFun := ![K'.main,K'.rev,K'.aux,K'.stack]
  invFun := fun i => match i with
    | .main => 0
    | .rev => 1
    | .aux => 2
    | .stack => 3
  left_inv := by decide
  right_inv := by intro i; cases i <;> rfl

def phases (P : Program Q) : Set (Phase Q) :=
  Phase.enter '' P.support ∪
    (fun t : Q × K' × Γ' => Phase.fill t.1 t.2.1 t.2.2) '' (P.support ×ˢ Set.univ)

theorem phases_finite (P : Program Q) : (phases P).Finite := by
  let := Fintype.ofEquiv (Fin 4) key
  exact (P.finite.image _).union ((P.finite.prod (Set.finite_univ)).image _)

def names (P : Program Q) := Names.make (Phase.enter P.start) (phases_finite P)

def alphabet := Names.make (none : Option Γ') (Set.finite_univ)

end
end LanguageBase.AtlasMachine

end DDUnit002


/- AtlasMachine.Machine -/
section DDUnit003

/-!
# A finite transition table

A phase plus a stack symbol and a stack name fit in finite control.
The zero control code starts the program, and zero on a work tape
represents an empty stack. A push uses a private second phase.
-/

namespace LanguageBase.AtlasMachine
noncomputable section

open AtlasA Turing Turing.PartrecToTM2
open scoped Classical

abbrev Token := Fin (alphabet.width+1)
abbrev Reading := Fin 4 → Token
abbrev Moves := Fin 4 → Motion

def look (t : Reading) : Tops := fun i => alphabet.decode (t (key.symm i))

def still : Moves := fun _ => .stay

def moveOne (k : K') (d : Motion) : Moves :=
  fun i => if key i = k then d else .stay

def writeOne (t : Reading) (k : K') (a : Γ') : Reading :=
  fun i => if key i = k then alphabet.code (some a) else t i

def remove (z : Tops) (k : K') : Moves :=
  moveOne k (if (z k).isSome then .left else .stay)

variable {Q : Type} (P : Program Q)

abbrev State := Fin ((names P).width+1)
abbrev Instruction := Operation (State P) Token (Fin 4)

def translate (t : Reading) : Op Q → Instruction P
  | .halt b => .halt b
  | .step q d .keep => .step ((names P).code (.enter q)) d t still none
  | .step q d (.push i a) =>
      .step ((names P).code (.fill q i a)) d t (moveOne i .right) none
  | .step q d (.pop i) => .step ((names P).code (.enter q)) d t (remove (look t) i) none

def instruction (q : Phase Q) (b : InSym) (t : Reading) : Instruction P :=
  match q with
  | .enter a => translate P t (P.command a b (look t))
  | .fill r i a => .step ((names P).code (.enter r)) .stay (writeOne t i a) still none

abbrev machine : TM where
  states := (names P).width
  symbols := alphabet.width
  tapes := 4
  table q b t := .one (instruction P ((names P).decode q) b t)

theorem deterministic : Deterministic (machine P) := fun _ _ _ => ⟨_,rfl⟩

theorem on_entry {q : Q} (h : q ∈ P.support) (b : InSym) (t : Reading) :
    (machine P).table ((names P).code (.enter q)) b t =
      .one (translate P t (P.command q b (look t))) := by
  have hm : Phase.enter q ∈ phases P := Or.inl ⟨_,h,rfl⟩
  have eq := (names P).read _ hm
  exact congrArg (fun u => Branch.one (instruction P u b t)) eq

theorem on_fill {q : Q} (h : q ∈ P.support) (i : K') (a : Γ') (b : InSym) (t : Reading) :
    (machine P).table ((names P).code (.fill q i a)) b t =
      .one (.step ((names P).code (.enter q)) .stay (writeOne t i a) still none) := by
  have hm : Phase.fill q i a ∈ phases P := Or.inr ⟨(q,i,a),⟨h,Set.mem_univ _⟩,rfl⟩
  have eq := (names P).read _ hm
  exact congrArg (fun u => Branch.one (instruction P u b t)) eq

end
end LanguageBase.AtlasMachine

end DDUnit003


/- AtlasMachine.Tape -/
section DDUnit004

/-!
# Stack invariant, including the empty-stack test

Only cells at and below the head represent the stack. A removed item
may thus leave a stale cell above the head. Pushing rewrites this cell
before any normal instruction can see it.
-/

namespace LanguageBase.AtlasMachine
noncomputable section

open AtlasA Turing Turing.PartrecToTM2
open scoped Classical

variable {Q : Type} {P : Program Q}

def cells (s : Config (machine P)) (i : Fin 4) (j : ℤ) : Token := s.tape i j

def pos (s : Config (machine P)) (i : Fin 4) : ℤ := s.head i

def Holds (s : Config (machine P)) (z : Store) : Prop :=
  ∀ (i : Fin 4) (d : ℕ), cells s i (pos s i - d) = alphabet.code ((z (key i))[d]?)

variable {s : Config (machine P)} {x : Bits} {z : Store} {dir : Motion} {q : State P}
    {a : Γ'} {k : K'}

theorem Holds.visible (h : Holds s z) : look (scan s) = tops z := by
  funext i
  have t := h (key.symm i) 0
  simp only [cells,pos,Nat.cast_zero,sub_zero,key.apply_symm_apply] at t
  change alphabet.decode (s.tape (key.symm i) (s.head (key.symm i))) = (z i).head?
  rw [t]
  exact (alphabet.read _ (Set.mem_univ _)).trans (by cases z i <;> rfl)

theorem initial_holds (P : Program Q) : Holds (initial (machine P)) empty := by
  intro i d
  change 0 = alphabet.code (([] : List Γ')[d]?)
  rw [List.getElem?_eq_none (by simp),alphabet.zero]

theorem same_tape (x : Bits) (s : Config (machine P)) (q : State P) (dir : Motion)
    (m : Moves) (i : Fin 4) (j : ℤ) :
    cells (advance x s q dir (scan s) m) i j = cells s i j := by
  change (if j=pos s i then cells s i (pos s i) else cells s i j) = cells s i j
  split
  · next he => rw [he]
  · rfl

theorem moved (x : Bits) (s : Config (machine P)) (q : State P) (dir : Motion)
    (w : Reading) (m : Moves) (i : Fin 4) :
    pos (advance x s q dir w m) i = shift (pos s i) (m i) := rfl

theorem Holds.keep (h : Holds s z) :
    Holds (advance x s q dir (scan s) still) z := by
  intro i d
  rw [same_tape]
  exact h i d

private theorem pop_cell (f : ℤ → Token) (p : ℤ) (l : List Γ')
    (h : ∀ i : ℕ, f (p-i) = alphabet.code l[i]?) (d : ℕ) :
    f (shift p (if l.head?.isSome then .left else .stay) - d) = alphabet.code l.tail[d]? := by
  cases l with
  | nil => exact h d
  | cons a t =>
    change f (p - 1 - d) = alphabet.code (t[d]?)
    rw [show p - 1 - (d : ℤ) = p - ((d+1 : ℕ) : ℤ) by omega]
    exact h (d+1)

theorem Holds.pop (h : Holds s z) :
    Holds (advance x s q dir (scan s) (remove (tops z) k)) (Action.apply (.pop k) z) := by
  intro i d
  erw [same_tape,moved,Action.apply]
  by_cases eq : key i = k
  · subst k
    rw [Function.update_self]
    simp only [remove,tops,moveOne,ite_true]
    exact pop_cell (cells s i) (pos s i) (z (key i)) (h i) d
  · rw [Function.update_of_ne eq]
    simp only [remove,moveOne,if_neg eq]
    exact h i d

def pushed (x : Bits) (s : Config (machine P)) (q r : State P) (dir : Motion)
    (k : K') (a : Γ') : Config (machine P) :=
  let u := advance x s q dir (scan s) (moveOne k .right)
  advance x u r .stay (writeOne (scan u) k a) still

theorem after_push (x : Bits) (s : Config (machine P)) (q r : State P)
    (dir : Motion) (k : K') (a : Γ') (i : Fin 4) (j : ℤ) :
    cells (pushed x s q r dir k a) i j =
      if key i = k ∧ j = pos s i + 1 then alphabet.code (some a) else cells s i j := by
  let u := advance x s q dir (scan s) (moveOne k .right)
  change (if j=pos u i then
    (if key i = k then alphabet.code (some a) else cells u i (pos u i)) else cells u i j) = _
  unfold u
  erw [same_tape,same_tape,moved]
  by_cases he : key i = k
  · simp [he,moveOne,shift]
  · simp only [he,false_and,if_false]
    split
    · next eq => rw [eq]
    · rfl

theorem Holds.push {r : State P} (h : Holds s z) :
    Holds (pushed x s q r dir k a) (Action.apply (.push k a) z) := by
  intro i d
  have loc : pos (pushed x s q r dir k a) i =
      shift (pos s i) (moveOne k .right i) := rfl
  rw [loc,after_push,Action.apply]
  by_cases eq : key i = k
  · subst k
    rw [Function.update_self]
    simp only [moveOne,ite_true,shift,true_and]
    cases d with
    | zero => simp
    | succ d =>
      rw [if_neg (by omega),show pos s i + 1 - ((d+1 : ℕ) : ℤ) = pos s i - d by omega]
      exact h i d
  · rw [Function.update_of_ne eq]
    simp only [moveOne,eq,if_false,false_and]
    exact h i d

end
end LanguageBase.AtlasMachine

end DDUnit004


/- AtlasMachine.Run -/
section DDUnit005

/-!
# Simulation of abstract runs on the specified multitape machine
-/

namespace LanguageBase.AtlasMachine
noncomputable section

open AtlasA Turing Turing.PartrecToTM2
open scoped Classical

variable {Q : Type} {P : Program Q} {x : Bits} {q : Q} {p : ℤ} {z : Store}
    {s : Config (machine P)} {b : Bool}

theorem next_stay (x : Bits) (p : ℤ) (d : Motion) :
    nextPos x (nextPos x p d) .stay = nextPos x p d := by
  simp only [nextPos,shift]
  omega

theorem op_eq (valid : q ∈ P.support) (at_q : s.q = (names P).code (.enter q))
    (at_p : s.p = p) (h : Holds s z) :
    (machine P).table s.q (symbolAt x s.p) (scan s) =
      .one (translate P (scan s) (P.command q (symbolAt x p) (tops z))) := by
  rw [at_q,at_p,on_entry P valid,h.visible]

theorem Runs.ends (r : Runs P x q p z b) (at_q : s.q = (names P).code (.enter q))
    (at_p : s.p = p) (h : Holds s z) : Ends x s b := by
  induction r generalizing s with
  | stop valid cmd =>
    apply done
    rw [op_eq valid at_q at_p h,cmd]
    rfl
  | @step q p z b y d a valid cmd rest ih =>
    have e := op_eq (x := x) valid at_q at_p h
    rw [cmd] at e
    subst p
    cases a with
    | keep =>
      rw [translate] at e
      exact more e (ih rfl rfl h.keep)
    | pop k =>
      rw [translate,h.visible] at e
      exact more e (ih rfl rfl h.pop)
    | push k a =>
      rw [translate] at e
      apply more e
      let u := advance x s ((names P).code (.fill y k a)) d (scan s) (moveOne k .right)
      have fill := on_fill P rest.in_support k a (symbolAt x u.p) (scan u)
      exact more (s := u) fill (ih rfl (next_stay x _ _) h.push)

theorem realize (P : Program Q) (L : Lang)
    (answer : ∀ x, ∃ b, Runs P x P.start 0 empty b ∧ (L x ↔ b = true)) :
    Recursive L := by
  apply recursive_of_ends (machine P) (deterministic P)
  intro x
  obtain ⟨b,h,e⟩ := answer x
  exact ⟨b,h.ends (names P).zero.symm rfl (initial_holds P),e⟩

end
end LanguageBase.AtlasMachine

end DDUnit005


/- InputBits.Basic -/
section DDUnit006

/-!
A high sentinel bit makes the binary representation of a Boolean list unambiguous,
including when the last input bits are zero.
-/

namespace LanguageBase.InputBits

open Turing.PartrecToTM2

/-- Little-endian input, with a final high bit `1`. -/
def toNat : List Bool → ℕ
  | [] => 1
  | b :: bs => 2 * toNat bs + b.toNat

/-- The input alphabet embedded in the stack machine alphabet. -/
def bit (b : Bool) : Γ' := if b then Γ'.bit1 else Γ'.bit0

private theorem toPosNum (x : List Bool) :
    ∃ n : PosNum, (n : ℕ) = toNat x ∧ trPosNum n = x.map bit ++ [Γ'.bit1] := by
  induction x with
  | nil => exact ⟨.one, rfl, rfl⟩
  | cons b bs ih =>
    obtain ⟨n, hn, ht⟩ := ih
    cases b
    · refine ⟨.bit0 n, ?_, ?_⟩
      · simp only [PosNum.cast_bit0, hn, toNat, two_mul, Bool.toNat_false, Nat.add_zero]
      · exact congrArg (Γ'.bit0 :: ·) ht
    · refine ⟨.bit1 n, ?_, ?_⟩
      · simp only [PosNum.cast_bit1, hn, toNat, two_mul, Bool.toNat_true]
      · exact congrArg (Γ'.bit1 :: ·) ht

/-- The machine reads the original input bits in order, followed by the sentinel. -/
theorem trNat_toNat (x : List Bool) :
    trNat (toNat x) = x.map bit ++ [Γ'.bit1] := by
  obtain ⟨n, hn, ht⟩ := toPosNum x
  rw [← hn, trNat, PosNum.of_to_nat]
  exact ht

private theorem toNat_pos (x : List Bool) : 0 < toNat x := by
  induction x with
  | nil => exact Nat.zero_lt_one
  | cons b bs ih => rw [toNat]; omega

private def fromNat (n : ℕ) : List Bool :=
  if n ≤ 1 then [] else n.bodd :: fromNat n.div2
termination_by n
decreasing_by rw [Nat.div2_val]; omega

private theorem fromNat_toNat (x : List Bool) : fromNat (toNat x) = x := by
  induction x with
  | nil => rw [toNat, fromNat, if_pos (le_refl 1)]
  | cons b bs ih =>
    have h : ¬ toNat (b :: bs) ≤ 1 := by
      have := toNat_pos bs
      rw [toNat]
      omega
    rw [fromNat, if_neg h, toNat, ← Nat.bit_val, Nat.bodd_bit, Nat.div2_bit, ih]

open Primrec in
private theorem primrec_fromNat : Primrec fromNat := by
  let step (_ : Unit) (xs : List (List Bool)) : Option (List Bool) :=
    if xs.length ≤ 1 then some [] else
      xs[xs.length.div2]?.map (List.cons xs.length.bodd)
  have hs : Primrec₂ step := by
    exact to₂ <| ite (nat_le.comp (list_length.comp snd) (const 1)) (const (some [])) <|
      option_map (list_getElem?.comp snd (nat_div2.comp (list_length.comp snd)))
        (list_cons.comp (nat_bodd.comp (list_length.comp (snd.comp fst))) snd).to₂
  refine (nat_strong_rec (fun _ : Unit => fromNat) hs ?_).comp (const ()) .id
  intro _ n
  simp only [step, List.length_map, List.length_range]
  rw [fromNat.eq_1 n]
  split
  · rfl
  · have h : n.div2 < n := by rw [Nat.div2_val]; omega
    simp [h]

open scoped Classical in
/-- Compile a computable Boolean-list predicate to a unary input, unary output program. -/
theorem exists_code {p : List Bool → Prop} (hp : ComputablePred p) :
    ∃ c : Turing.ToPartrec.Code, ∀ x : List Bool,
      c.eval [toNat x] = Part.some [if p x then 1 else 0] := by
  have hf : Computable (fun n => if p (fromNat n) then (1 : ℕ) else 0) := by
    simpa only [Bool.cond_decide] using
      Computable.cond (hp.decide.comp primrec_fromNat.to_comp)
        (Computable.const (1 : ℕ)) (Computable.const 0)
  obtain ⟨c, hc⟩ := Turing.ToPartrec.Code.exists_code (Nat.Partrec'.part_iff₁.mpr hf.partrec)
  refine ⟨c, fun x => ?_⟩
  have h := hc ⟨[toNat x], rfl⟩
  change c.eval [toNat x] = Part.some [if p (fromNat (toNat x)) then 1 else 0] at h
  rwa [fromNat_toNat] at h

end LanguageBase.InputBits

end DDUnit006


/- AtlasMachine.Drive -/
section DDUnit007

/-!
# A finite-control interpreter for the stack-machine program

Run to the right marker once. Push a terminator and a high bit, then
scan backwards. The main stack now holds the exact number representation
of the original input. During computation the input head remains at zero.
-/

namespace LanguageBase.AtlasMachine
noncomputable section

open AtlasA Turing Turing.PartrecToTM2
open scoped Classical

abbrev Code := Turing.ToPartrec.Code
abbrev St := TM2.Stmt (fun _ : K' => Γ') Λ' (Option Γ')
abbrev Frame := TM2.Cfg (fun _ : K' => Γ') Λ' (Option Γ')

inductive PC
  | seek
  | sentinel
  | rewind
  | run (q : Option St) (s : Option Γ')

def active (c : Code) := TM2.stmts tr (codeSupp c .halt)

def support (c : Code) : Set PC :=
  {PC.seek, PC.sentinel, PC.rewind} ∪
    (fun z : Option St × Option Γ' => PC.run z.1 z.2) '' ((↑(active c)) ×ˢ Set.univ)

theorem support_finite (c : Code) : (support c).Finite := by
  apply Set.Finite.union
  · exact (Set.finite_singleton _).insert _ |>.insert _
  · exact (((active c).finite_toSet.prod Set.finite_univ).image _)

def drive (s : Option Γ') (z : Tops) : St → Op PC
  | .push k f q => .step (.run (some q) s) .stay (.push k (f s))
  | .peek k f q => .step (.run (some q) (f s (z k))) .stay .keep
  | .pop k f q => .step (.run (some q) (f s (z k))) .stay (.pop k)
  | .load f q => .step (.run (some q) (f s)) .stay .keep
  | .branch f q r => .step (.run (some (cond (f s) q r)) s) .stay .keep
  | .goto f => .step (.run (some (tr (f s))) s) .stay .keep
  | .halt => .step (.run none s) .stay .keep

def control (c : Code) : PC → InSym → Tops → Op PC
  | .seek, .right, _ => .step .sentinel .stay (.push .main .cons)
  | .seek, _, _ => .step .seek .right .keep
  | .sentinel, _, _ => .step .rewind .left (.push .main .bit1)
  | .rewind, .bit b, _ => .step .rewind .left (.push .main (InputBits.bit b))
  | .rewind, _, _ => .step (.run (some (tr (trNormal c .halt))) none) .stay .keep
  | .run (some q) s, _, z => drive s z q
  | .run none _, _, z => .halt (decide (z .main = some .bit1))

def reader (c : Code) : Program PC :=
  ⟨.seek, support c, support_finite c, control c⟩

theorem run_mem {c : Code} {q : Option St} {s : Option Γ'} (h : q ∈ active c) :
    PC.run q s ∈ (reader c).support :=
  Or.inr ⟨(q,s),⟨h,Set.mem_univ _⟩,rfl⟩

theorem enter_mem {c : Code} {l : Λ'} (h : l ∈ codeSupp c .halt) :
    some (tr l) ∈ active c :=
  Finset.some_mem_insertNone.mpr (Finset.mem_biUnion.mpr ⟨_,h,TM2.stmts₁_self⟩)

theorem zero_stays (x : Bits) : nextPos x 0 .stay = 0 := by
  simp [nextPos,shift]

def Executes (c : Code) (x : Bits) (g : Frame) (b : Bool) :=
  Runs (reader c) x (.run (g.l.map tr) g.var) 0 g.stk b

end
end LanguageBase.AtlasMachine

end DDUnit007


/- AtlasMachine.Execute -/
section DDUnit008

/-!
# Backward transfer of terminating stack-machine runs
-/

namespace LanguageBase.AtlasMachine
noncomputable section

open AtlasA Turing Turing.PartrecToTM2
open scoped Classical

variable {c : Code} {x : Bits} {b : Bool}

theorem run_step {u v : PC} {z : Store} {op : Action} (h : u ∈ (reader c).support)
    (e : control c u (symbolAt x 0) (tops z) = .step v .stay op)
    (hr : Runs (reader c) x v 0 (op.apply z) b) :
    Runs (reader c) x u 0 z b :=
  Runs.step h e (by rw [zero_stays]; exact hr)

theorem execute_stmt (q : St) (s : Option Γ') (z : Store) (hm : some q ∈ active c)
    (hr : Executes c x (TM2.stepAux q s z) b) :
    Runs (reader c) x (.run (some q) s) 0 z b := by
  induction q generalizing s z with
  | push k f q ih =>
    refine run_step (run_mem hm) rfl (ih _ _ ?_ hr)
    exact TM2.stmts_trans (by simp [TM2.stmts₁, TM2.stmts₁_self]) hm
  | peek k f q ih =>
    refine run_step (run_mem hm) rfl (ih _ _ ?_ hr)
    exact TM2.stmts_trans (by simp [TM2.stmts₁, TM2.stmts₁_self]) hm
  | pop k f q ih =>
    refine run_step (run_mem hm) rfl (ih _ _ ?_ hr)
    exact TM2.stmts_trans (by simp [TM2.stmts₁, TM2.stmts₁_self]) hm
  | load f q ih =>
    refine run_step (run_mem hm) rfl (ih _ _ ?_ hr)
    exact TM2.stmts_trans (by simp [TM2.stmts₁, TM2.stmts₁_self]) hm
  | branch f l r hl hr' =>
    refine run_step (run_mem hm) rfl ?_
    rw [TM2.stepAux] at hr
    cases t : f s
    · simp only [t,cond_false] at hr ⊢
      exact hr' _ _ (TM2.stmts_trans (by simp [TM2.stmts₁, TM2.stmts₁_self]) hm) hr
    · simp only [t,cond_true] at hr ⊢
      exact hl _ _ (TM2.stmts_trans (by simp [TM2.stmts₁, TM2.stmts₁_self]) hm) hr
  | goto f => exact run_step (run_mem hm) rfl hr
  | halt => exact run_step (run_mem hm) rfl hr

theorem execute_reaches {g g' : Frame}
    (steps : StateTransition.Reaches (TM2.step tr) g g')
    (last : Executes c x g' b) (initial : g.l ∈ Finset.insertNone (codeSupp c .halt)) :
    Executes c x g b := by
  let : Inhabited Λ' := ⟨trNormal c .halt⟩
  induction steps using Relation.ReflTransGen.head_induction_on with
  | refl => exact last
  | @head a a' h _ ih =>
    have hr := ih (TM2.step_supports tr (tr_supports c .halt) h initial)
    rcases a with ⟨_|l,s,z⟩
    · change none = some a' at h
      contradiction
    · change some (TM2.stepAux (tr l) s z) = some a' at h
      have := Option.some.inj h
      subst a'
      exact execute_stmt _ _ _ (enter_mem (Finset.some_mem_insertNone.mp initial)) hr

theorem execute_halt (c : Code) (x : Bits) (b : Bool) :
    Executes c x (halt [b.toNat]) b := by
  refine Runs.stop (run_mem ?_) ?_
  · exact Finset.none_mem_insertNone
  · change Op.halt (decide ((trList [b.toNat]).head? = some Γ'.bit1)) = Op.halt b
    cases b
    · simp
    · have h : trNat 1 = [Γ'.bit1] := InputBits.trNat_toNat []
      simp [h]

theorem execute_eval {v : List ℕ} (e : c.eval v = Part.some [b.toNat]) (x : Bits) :
    Executes c x (init c v) b := by
  have he : halt [b.toNat] ∈ StateTransition.eval (TM2.step tr) (init c v) := by
    rw [tr_eval,e]
    exact ⟨trivial,rfl⟩
  exact execute_reaches (StateTransition.mem_eval.mp he).1 (execute_halt c x b)
    (Finset.some_mem_insertNone.mpr (tr_supports c .halt).1)

end
end LanguageBase.AtlasMachine

end DDUnit008


/- AtlasMachine.Read -/
section DDUnit009

/-!
# Loading arbitrary bit strings through endmarked input
-/

namespace LanguageBase.AtlasMachine
noncomputable section

open AtlasA Turing Turing.PartrecToTM2
open scoped Classical

variable {c : Code} {x : Bits} {b : Bool}

theorem left_end (x : Bits) : symbolAt x 0 = .left := by
  simp [symbolAt]

theorem bit_at {i : ℕ} (h : i < x.length) :
    symbolAt x (↑(i+1 : ℕ)) = .bit x[i] := by
  simp [symbolAt, List.getElem?_eq_getElem h]

theorem right_end (x : Bits) : symbolAt x (↑(x.length+1 : ℕ)) = .right := by
  simp [symbolAt]

def stack (l : List Γ') : Store := K'.elim l [] [] []

theorem stack_push (l : List Γ') (a : Γ') :
    Action.apply (.push .main a) (stack l) = stack (a::l) :=
  K'.elim_update_main

def loaded (x : Bits) : Store := stack (x.map InputBits.bit ++ [.bit1,.cons])

theorem init_stack (x : Bits) :
    stack (trList [InputBits.toNat x]) = loaded x := by
  simp [loaded,trList,InputBits.trNat_toNat]

theorem rewind {i : ℕ} (hi : i ≤ x.length)
    (end' : Executes c x (init c [InputBits.toNat x]) b) :
    Runs (reader c) x PC.rewind (↑i) (loaded (x.drop i)) b := by
  induction i with
  | zero =>
    rw [List.drop_zero, Nat.cast_zero, ← init_stack]
    apply run_step (by simp [reader,support])
      (v := .run (some (tr (trNormal c .halt))) none) (op := .keep)
    · rw [left_end]
      rfl
    · exact end'
  | succ i ih =>
    refine Runs.step (by simp [reader,support]) (r := .rewind)
      (dir := .left) (act := .push .main (InputBits.bit x[i])) ?_ ?_
    · change control _ _ _ _ = _
      rw [bit_at hi]
      rfl
    · have hpos : nextPos x (↑(i+1 : ℕ)) .left = i := by
        simp only [nextPos, shift]
        omega
      have ht := ih (by omega)
      rw [List.drop_eq_getElem_cons (show i < x.length from hi)] at ht
      rw [hpos]
      unfold loaded
      rw [stack_push]
      exact ht

theorem reached_end (end' : Executes c x (init c [InputBits.toNat x]) b) :
    Runs (reader c) x .seek (↑(x.length+1 : ℕ)) empty b := by
  have ez : empty = stack [] := by funext i; cases i <;> rfl
  rw [ez]
  refine Runs.step (by simp [reader,support]) (r := .sentinel)
    (dir := .stay) (act := .push .main .cons) ?_ ?_
  · rw [right_end]
    rfl
  refine Runs.step (by simp [reader,support]) (r := .rewind)
    (dir := .left) (act := .push .main .bit1) rfl ?_
  have hpos : nextPos x (nextPos x (↑(x.length+1 : ℕ)) .stay) .left = x.length := by
    simp only [nextPos, shift]
    omega
  rw [hpos,stack_push,stack_push]
  have hr := rewind le_rfl end'
  rw [List.drop_length] at hr
  exact hr

theorem seek {i : ℕ} (hi : i ≤ x.length+1)
    (end' : Executes c x (init c [InputBits.toNat x]) b) :
    Runs (reader c) x .seek (↑i) empty b := by
  induction hi using Nat.decreasingInduction with
  | self => exact reached_end end'
  | of_succ j hj ih =>
    refine Runs.step (by simp [reader,support]) (r := .seek)
      (dir := .right) (act := .keep) ?_ ?_
    · cases j with
      | zero => rw [Nat.cast_zero,left_end]; rfl
      | succ j => rw [bit_at (show j < x.length by omega)]; rfl
    · have hpos : nextPos x (↑j) .right = ↑(j+1 : ℕ) := by
        simp only [nextPos,shift]
        omega
      rw [hpos]
      exact ih

end
end LanguageBase.AtlasMachine

end DDUnit009


/- AtlasMachine.Compiler -/
section DDUnit010

/-!
# An unconditional compiler to the endmarked input, multitape model

Correctness holds on all Boolean lists. Neither the empty list nor the
occurrence of zero bits at the high end of a word is an exceptional case.
-/

namespace LanguageBase.AtlasMachine
noncomputable section

open AtlasA Turing Turing.PartrecToTM2
open scoped Classical

theorem compile (p : Bits → Prop) (h : ComputablePred p) : Recursive p := by
  obtain ⟨c,hc⟩ := InputBits.exists_code h
  apply realize (reader c) p
  intro x
  refine ⟨decide (p x),?_,by simp⟩
  have he : c.eval [InputBits.toNat x] = Part.some [(decide (p x)).toNat] := by
    rw [hc]
    by_cases h : p x <;> simp [h]
  exact seek (i := 0) (Nat.zero_le _) (execute_eval he x)

end
end LanguageBase.AtlasMachine

end DDUnit010

