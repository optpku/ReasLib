module

public import Mathlib.Data.Real.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs

open scoped Pointwise

namespace AffineSubspace

universe u

variable {X : Type u} [AddCommGroup X] [Module ℝ X]

/-- The carrier of the direction of a nonempty affine subspace of a real vector space
is the set of pairwise differences of its points. Translating that direction through
any point of the affine subspace recovers its carrier. -/
public theorem direction_eq_vsub_set_and_translate
    (C : AffineSubspace ℝ X) (hC : (C : Set X).Nonempty) :
    (C.direction : Set X) = (C : Set X) -ᵥ (C : Set X) ∧
    ∀ ⦃x : X⦄, x ∈ C → (C : Set X) = (fun v ↦ v +ᵥ x) '' (C.direction : Set X) := by
  refine ⟨coe_direction_eq_vsub_set hC, ?_⟩
  intro x hx
  ext y
  constructor
  · intro hy
    exact ⟨y -ᵥ x, vsub_mem_direction hy hx, vsub_vadd y x⟩
  · rintro ⟨v, hv, rfl⟩
    exact vadd_mem_of_mem_direction hv hx

end AffineSubspace
