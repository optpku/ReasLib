/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Nullspace components in inverse problems

For a bounded linear forward map on a real Hilbert space, the nullspace
component of an input is its orthogonal projection onto the kernel. The
remaining component is the projection onto the kernel's orthogonal
complement and produces the same forward data as the original input.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 7.
-/

public section

noncomputable section

namespace FilterRegularization

universe u v

variable {H : Type u} {F : Type v}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The nullspace component of `fTrue` with respect to `K` is the orthogonal projection of `fTrue`
onto `K.ker`. -/
@[expose]
def nullspaceComponent (K : H →L[ℝ] F) (fTrue : H) : H :=
  K.ker.starProjection fTrue

/-- The nullspace component is the `K.ker`-projection `K.ker.starProjection fTrue`. -/
theorem nullspaceComponent_eq_starProjection (K : H →L[ℝ] F) (fTrue : H) :
    nullspaceComponent K fTrue = K.ker.starProjection fTrue := by
  rfl

/-- The nullspace component is the residual after subtracting from `fTrue` its orthogonal
projection onto the orthogonal complement of `K.ker`. -/
theorem nullspaceComponent_eq_sub_orthogonalProjection (K : H →L[ℝ] F) (fTrue : H) :
    nullspaceComponent K fTrue = fTrue - K.kerᗮ.starProjection fTrue := by
  -- Re-express the kernel projection using the standard orthogonal splitting.
  rw [nullspaceComponent_eq_starProjection]
  exact eq_sub_iff_add_eq.mpr (K.ker.starProjection_add_starProjection_orthogonal fTrue)

/-- The nullspace component of `x` belongs to the kernel of `K`. -/
theorem nullspaceComponent_mem_ker (K : H →L[ℝ] F) (x : H) :
    nullspaceComponent K x ∈ K.ker := by
  rw [nullspaceComponent_eq_starProjection]
  exact K.ker.starProjection_apply_mem x

/-- Subtracting the nullspace component of `x` leaves a vector orthogonal to the kernel of `K`. -/
theorem sub_nullspaceComponent_mem_kerOrthogonal (K : H →L[ℝ] F) (x : H) :
    x - nullspaceComponent K x ∈ K.kerᗮ := by
  rw [nullspaceComponent_eq_starProjection]
  exact Submodule.sub_starProjection_mem_orthogonal (K := K.ker) x

/-- Removing the orthogonal projection of `x` onto the kernel of `K` leaves `K x` unchanged. -/
theorem map_sub_nullspaceComponent (K : H →L[ℝ] F) (x : H) :
    K (x - nullspaceComponent K x) = K x := by
  have hNull : K (nullspaceComponent K x) = 0 :=
    LinearMap.mem_ker.mp (nullspaceComponent_mem_ker K x)
  rw [map_sub, hNull, sub_zero]

end FilterRegularization
