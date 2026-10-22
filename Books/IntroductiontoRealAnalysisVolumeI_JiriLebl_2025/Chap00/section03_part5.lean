module

public import ReasLib.SetTheory.Cardinal.Basic
public import ReasLib.Data.Nat.Even
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Data.Rat.Denumerable
public import Mathlib.Logic.Equiv.Set
public import Mathlib.Data.Set.Basic
public import Mathlib.Logic.Function.Basic

@[expose] public section
section Chap00
section Section03

universe u v
variable {α : Type u} (A : Type u) (B : Type v) (S T : Set α) (n : ℕ)

/- Definition 0.3.26: Sets have the same cardinality when there is a bijection
between them, represented by `Nonempty (A ≃ B)`. -/
#check (Cardinal.lift_mk_eq' (α := A) (β := B) :
  Cardinal.lift.{v, u} (Cardinal.mk A) = Cardinal.lift.{u, v} (Cardinal.mk B) ↔
    Nonempty (A ≃ B))

/-- The cardinality class of a set `A` is the collection of all sets bijective to `A`. -/
def cardinalityClass (A : Type u) : Set (Type u) :=
  {B | Nonempty (A ≃ B)}

#check (Cardinal.mk : Type u → Cardinal.{u})

/- Definition 0.3.27: Cardinality `n` means equivalence with `Fin n`, including
`n = 0`. Finiteness means that such an `n` exists, and infinitude is its negation. -/
#check (Cardinal.mk_eq_nat_iff (α := Subtype S) (n := n) :
  Cardinal.mk (Subtype S) = n ↔ Nonempty (Subtype S ≃ Fin n))

#check (finite_iff_exists_equiv_fin (α := Subtype S) :
  Set.Finite S ↔ ∃ n : ℕ, Nonempty (Subtype S ≃ Fin n))
#check (Set.Infinite : Set α → Prop)
#check (Set.not_finite (s := S) : ¬ Set.Finite S ↔ Set.Infinite S)

/- Definition 0.3.28: The inequality `|A| ≤ |B|` means there is an injection
`A → B`. An embedding bundles exactly a function and its injectivity proof.
Strict inequality additionally excludes any equivalence between the types. -/
#check (Cardinal.lift_mk_le' (α := A) (β := B) :
  Cardinal.lift.{v, u} (Cardinal.mk A) ≤ Cardinal.lift.{u, v} (Cardinal.mk B) ↔
    Nonempty (A ↪ B))

#check (Cardinal.exists_injective_and_not_equiv_iff_lift_mk_lt (A := A) (B := B) :
  ((∃ f : A → B, Function.Injective f) ∧ ¬ Nonempty (A ≃ B)) ↔
    Cardinal.lift.{v, u} (Cardinal.mk A) < Cardinal.lift.{u, v} (Cardinal.mk B))

/- Definition 0.3.29: A set is countably infinite when it is equivalent to ℕ.
It is countable when finite or countably infinite, and uncountable otherwise. -/
#check (Cardinal.nonempty_equiv_nat_iff (A := Subtype S) :
  Nonempty (Subtype S ≃ ℕ) ↔ Cardinal.mk (Subtype S) = Cardinal.aleph0)

#check (finite_or_nonempty_equiv_nat_iff_countable (A := Subtype S) :
  (Set.Finite S ∨ Nonempty (Subtype S ≃ ℕ)) ↔ Countable (Subtype S))
#check (Set.countable_coe_iff (s := S) : Countable (Subtype S) ↔ Set.Countable S)
#check (not_countable_iff (α := Subtype S) :
  ¬ Set.Countable S ↔ Uncountable (Subtype S))

/- Example 0.3.30: The even naturals `{n : ℕ | Even n}` have the same cardinality
as ℕ, via the prescribed doubling map `n ↦ 2 * n`. -/
#check (Nat.evenEquiv : ℕ ≃ {n : ℕ // Even n})

#check (Even : Set ℕ)
#check (Nat.two_mul_even_bijective :
  Function.Bijective
    (fun n : ℕ => (⟨2 * n, even_two_mul n⟩ : {m : ℕ // Even m})))
#check (Nat.evenEquiv_apply : ∀ n : ℕ, (Nat.evenEquiv n).val = 2 * n)
#check (Nat.evenEquiv.symm : {n : ℕ // Even n} ≃ ℕ)

/- Example 0.3.31: The Cartesian product ℕ × ℕ is countably infinite. The
universal-set subtype equivalence identifies the original set with that type. -/
#check (Nat.pairEquiv : ℕ × ℕ ≃ ℕ)

#check (Equiv.Set.univ (ℕ × ℕ) : Subtype (Set.univ : Set (ℕ × ℕ)) ≃ ℕ × ℕ)

/- Example 0.3.32: The rational numbers are countably infinite. The universal-set
subtype equivalence identifies the original set of all rationals with ℚ. -/
#check (Denumerable.eqv ℚ : ℚ ≃ ℕ)

#check (Equiv.Set.univ ℚ : Subtype (Set.univ : Set ℚ) ≃ ℚ)

/- Definition 0.3.33: The power set of `S` is the set of all its subsets. -/
#check (Set.powerset : Set α → Set (Set α))

#check (Set.mem_powerset_iff T S : T ∈ 𝒫 S ↔ T ⊆ S)

/- Theorem 0.3.34 (Cantor): Every type has strictly smaller cardinality than its
power set; in particular, there is no surjection onto its power set. -/
#check (Cardinal.cantor (Cardinal.mk A) : Cardinal.mk A < 2 ^ Cardinal.mk A)

#check (Cardinal.mk_set (α := A) : Cardinal.mk (Set A) = 2 ^ Cardinal.mk A)
#check (Function.cantor_surjective : ∀ f : A → Set A, ¬ Function.Surjective f)

end Section03
end Chap00

end
