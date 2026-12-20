/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Coordinate rotations in complex Euclidean space

Multiplication by a complex number of norm one is a real linear isometry
of the complex plane. Applying such a rotation independently in each
coordinate gives a real linear isometry equivalence of complex Euclidean
space, acting at coordinate `h` by multiplication by `c h`.
-/

@[expose] public section

noncomputable section

namespace Complex

/-- Multiplication by a complex coefficient of norm one is a real orthogonal map. -/
def unitRotation (c : ℂ) (hc : ‖c‖ = 1) : ℂ ≃ₗᵢ[ℝ] ℂ :=
  rotation (⟨c, mem_sphere_zero_iff_norm.mpr hc⟩ : Circle)

/-- The real rotation acts by left multiplication by its complex coefficient. -/
@[simp]
theorem unitRotation_apply (c : ℂ) (hc : ‖c‖ = 1) (z : ℂ) :
    unitRotation c hc z = c * z :=
  rotation_apply (⟨c, mem_sphere_zero_iff_norm.mpr hc⟩ : Circle) z

end Complex

namespace EuclideanSpace

variable {K : Type*}

/-- Independent plane rotations act orthogonally on the stacked real and imaginary
parts of the complex coordinates. -/
def diagonalRotation [Fintype K] (c : K → ℂ) (hc : ∀ h, ‖c h‖ = 1) :
    EuclideanSpace ℂ K ≃ₗᵢ[ℝ] EuclideanSpace ℂ K :=
  LinearIsometryEquiv.piLpCongrRight 2 (fun h ↦ Complex.unitRotation (c h) (hc h))

/-- At coordinate `h`, the diagonal rotation multiplies by the coefficient `c h`. -/
@[simp]
theorem diagonalRotation_apply [Fintype K] (c : K → ℂ) (hc : ∀ h, ‖c h‖ = 1)
    (x : EuclideanSpace ℂ K) (h : K) :
    diagonalRotation c hc x h = c h * x h :=
  Complex.unitRotation_apply (c h) (hc h) (x h)

end EuclideanSpace
