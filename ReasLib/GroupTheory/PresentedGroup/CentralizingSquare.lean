module

public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup

@[expose] public section

universe u

namespace CentralizingSquare

/-- The two generators of the presentation with relation `x⁻¹ y² x = y²`. -/
inductive CentralizingSquareGenerator
  | x
  | y
  deriving DecidableEq

open CentralizingSquareGenerator

/-- The relator `x⁻¹ y² x y⁻²` defining the presentation. -/
abbrev relator : FreeGroup CentralizingSquareGenerator :=
  (FreeGroup.of x)⁻¹ * FreeGroup.of y ^ (2 : ℕ) * FreeGroup.of x * (FreeGroup.of y ^ (2 : ℕ))⁻¹

/-- The presented group `<x, y | x⁻¹ y² x = y²>`. -/
abbrev Group : Type := PresentedGroup ({relator} : Set (FreeGroup CentralizingSquareGenerator))

/-- The image of the generator `x` in the presented group. -/
abbrev x : Group := PresentedGroup.of CentralizingSquareGenerator.x

/-- The image of the generator `y` in the presented group. -/
abbrev y : Group := PresentedGroup.of CentralizingSquareGenerator.y

/-- The element `z = xy` in the presented group. -/
abbrev z : Group := x * y

/-- The normal closure of `x` in the presented group. -/
abbrev normalClosureX : Subgroup Group := Subgroup.normalClosure ({x} : Set Group)

/-- The normal closure of `z = xy` in the presented group. -/
abbrev normalClosureZ : Subgroup Group := Subgroup.normalClosure ({z} : Set Group)

/-- The normal closure of `x` has a free basis indexed by `Fin 2`. -/
theorem x_normalClosure_has_basis_fin_two :
    Nonempty (FreeGroupBasis (Fin 2) normalClosureX) := sorry

/-- The normal closure of `z = xy` has a free basis indexed by `Fin 2`. -/
theorem z_normalClosure_has_basis_fin_two :
    Nonempty (FreeGroupBasis (Fin 2) normalClosureZ) := sorry

/-- The intersection of the normal closures of `x` and `z = xy` is the commutator subgroup. -/
theorem x_normalClosure_inf_z_normalClosure_eq_commutator :
    normalClosureX ⊓ normalClosureZ = commutator Group := sorry

/-- The commutator subgroup has a free basis indexed by an infinite type. -/
theorem commutator_has_infinite_free_basis :
    ∃ ι : Type u, Infinite ι ∧ Nonempty (FreeGroupBasis ι (commutator Group)) := sorry

end CentralizingSquare
