module

public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs

public section

open Affine
open scoped RealInnerProductSpace

namespace AffineSubspace

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable [AffineSpace V P]

/-- If `xbar ∈ S` and the inner product of `y -ᵥ xbar` with every displacement
`x -ᵥ xbar` for `x ∈ S` is nonpositive, then `y -ᵥ xbar` is orthogonal to
the direction subspace of `S`. -/
theorem mem_direction_orthogonal_of_inner_vsub_nonpos
    {S : AffineSubspace ℝ P} {xbar y : P} (hxbar : xbar ∈ S)
    (h_nonpos : ∀ x ∈ S, ⟪y -ᵥ xbar, x -ᵥ xbar⟫ ≤ (0 : ℝ)) :
    y -ᵥ xbar ∈ S.directionᗮ := by
  rw [Submodule.mem_orthogonal']
  intro z hz
  have h_plus : ⟪y -ᵥ xbar, z⟫ ≤ (0 : ℝ) := by
    simpa only [vadd_vsub] using
      h_nonpos (z +ᵥ xbar) (vadd_mem_of_mem_direction hz hxbar)
  have h_minus : (0 : ℝ) ≤ ⟪y -ᵥ xbar, z⟫ := by
    have h_neg : -⟪y -ᵥ xbar, z⟫ ≤ (0 : ℝ) := by
      simpa only [vadd_vsub, inner_neg_right] using
        h_nonpos ((-z) +ᵥ xbar)
          (vadd_mem_of_mem_direction (Submodule.neg_mem _ hz) hxbar)
    exact neg_nonpos.mp h_neg
  exact le_antisymm h_plus h_minus

/-- If `xbar ∈ S` and `y -ᵥ xbar ∈ S.directionᗮ`, then the inner product of
`y -ᵥ xbar` with `x -ᵥ xbar` vanishes for every `x ∈ S`. -/
theorem inner_vsub_eq_zero_of_mem_direction_orthogonal
    {S : AffineSubspace ℝ P} {xbar y : P} (hxbar : xbar ∈ S)
    (hy : y -ᵥ xbar ∈ S.directionᗮ) :
    ∀ x ∈ S, ⟪y -ᵥ xbar, x -ᵥ xbar⟫ = (0 : ℝ) := by
  intro x hx
  exact Submodule.inner_left_of_mem_orthogonal (vsub_mem_direction hx hxbar) hy

/-- If `xbar ∈ S` and the inner product of `y -ᵥ xbar` with `x -ᵥ xbar` is
nonpositive for every `x ∈ S`, then that inner product vanishes for every
`x ∈ S`. -/
theorem inner_vsub_eq_zero_of_inner_vsub_nonpos
    {S : AffineSubspace ℝ P} {xbar y : P} (hxbar : xbar ∈ S)
    (h_nonpos : ∀ x ∈ S, ⟪y -ᵥ xbar, x -ᵥ xbar⟫ ≤ (0 : ℝ)) :
    ∀ x ∈ S, ⟪y -ᵥ xbar, x -ᵥ xbar⟫ = (0 : ℝ) :=
  inner_vsub_eq_zero_of_mem_direction_orthogonal hxbar
    (mem_direction_orthogonal_of_inner_vsub_nonpos hxbar h_nonpos)

end AffineSubspace
