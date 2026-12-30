import DirectCover
import DirectRanges
namespace Direct
open TCS178
set_option autoImplicit false
variable {U W Y T : Type} [Sem U] [Sem W] [OrdSem Y] [OrdSem T]

@[instance_reducible] def monoidOf {A : Type} [Sem A] (e : UnitInfo A) : Monoid A where
  mul := (· * ·)
  one := e.one
  mul_assoc := Sem.assoc
  one_mul := e.left
  mul_one := e.right

theorem simon (M : Target U Y T) (E : UnitInfo W) (F : UnitInfo Y) (G : UnitInfo U)
    (pool : List U) (all : ∀ x, x ∈ pool) {N d : Nat}
    (cols : Nat.card U * Nat.card Y ≤ N)
    (capOk : Colour.height N * stride M ≤ d) : FF W M E F G d := by
  let _ : Monoid U := monoidOf G
  let _ : Monoid W := monoidOf E
  let _ : Monoid Y := monoidOf F
  let _ : Finite U := Set.finite_univ_iff.mp
    (Set.Finite.subset (List.finite_toSet pool) (fun x _ => all x))
  let _ : Finite Y := Set.finite_univ_iff.mp
    (Set.Finite.subset (List.finite_toSet M.oldPool) (fun x _ => M.oldAll x))
  have size : Nat.card (U × Y) ≤ N := by rwa [Nat.card_prod]
  have actual := Nat.le_trans (Colour.boundedHeight (d := stride M) size) capOk
  have b := Colour.once (U × Y) M (Colour.simon_linear (U × Y))
  intro D cap old id unit x hx
  let col : (W × Y) →* U × Y := {
    toFun a := (D.word a,D.old a)
    map_one' := Prod.ext id (old _)
    map_mul' a b := Prod.ext (D.wordMul a b) (D.oldMul a b)
  }
  have read : Colour.Reads D col :=
    fun a b e => ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩
  have l : ∃ l : List (W × Y), (∀ a ∈ l, Covered D 0 a) ∧ l.prod = x := by
    induction hx with
    | leaf h => exact ⟨[_],by simpa using h, List.prod_singleton⟩
    | mul _ _ l r =>
      obtain ⟨a,p,rfl⟩ := l
      obtain ⟨b,q,rfl⟩ := r
      exact ⟨a++b,fun x m => (List.mem_append.mp m).elim (p _) (q _),List.prod_append⟩
  obtain ⟨l,p,rfl⟩ := l
  obtain ⟨f,rf,df⟩ := b _ D col (Covered D 0) read unit (fun _ t => t)
    (cap ▸ actual) l p
  exact ⟨f,rf,OrdSem.trans (D.lower actual (Nat.le_of_eq cap.symm) _) df⟩
#print axioms simon
end Direct
