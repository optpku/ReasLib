/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.QuasiNewton.Secant
public import ReasLib.Analysis.Matrix.FrobeniusRankOne
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Matrix.Hermitian
import ReasLib.Analysis.InnerProductSpace.RelativeError
import Mathlib.Tactic.Linarith

/-!
# Relative error in the inverse secant equation

For symmetric invertible `M`, a relative bound on the discrepancy between
`M y` and `M⁻¹ s` gives two-sided bounds on the secant pairing `sᵀ y`.
This yields positive curvature when the relative error is less than one and
`M⁻¹ s` is nonzero. A stronger residual bound controls the Frobenius norm
after right multiplication by either a symmetric or a mixed rank-one correction
to the identity.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*,
  Chapter 5.
-/

public section

open scoped InnerProductSpace Matrix.Norms.Frobenius

namespace QuasiNewton

variable {n : ℕ}

/-- If `M` is symmetric and nonsingular and `‖M y - M⁻¹ s‖ ≤ β * ‖M⁻¹ s‖`,
then the pairing `s ⬝ᵥ y` lies between `(1 - β) * ‖M⁻¹ s‖ ^ 2` and
`(1 + β) * ‖M⁻¹ s‖ ^ 2`. The pairing is the inner product of `M⁻¹ s` and `M y`. -/
theorem dotProduct_bounds_of_inverse_secant_residual
    (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsSymm) (hMdet : IsUnit M.det)
    (β : ℝ)
    (s y : EuclideanSpace ℝ (Fin n))
    (hres : ‖M.toEuclideanLin y - (M⁻¹).toEuclideanLin s‖ ≤ β * ‖(M⁻¹).toEuclideanLin s‖) :
    (1 - β) * ‖(M⁻¹).toEuclideanLin s‖ ^ 2 ≤ dotProduct s y ∧
      dotProduct s y ≤ (1 + β) * ‖(M⁻¹).toEuclideanLin s‖ ^ 2 := by
  have hHermitian : M.IsHermitian := by
    exact Matrix.isHermitian_iff_isSymm.mpr hM
  have hSymmLin : M.toEuclideanLin.IsSymmetric :=
    (Matrix.isSymmetric_toEuclideanLin_iff (A := M)).2 hHermitian
  have hinv_apply : M.toEuclideanLin ((M⁻¹).toEuclideanLin s) = s := by
    -- Apply `ofLp` once so the inverse relation becomes the matrix identity `M * M⁻¹ = 1`.
    apply WithLp.ofLp_injective
    have hmul :
        (M * M⁻¹).mulVec s.ofLp = (1 : Matrix (Fin n) (Fin n) ℝ).mulVec s.ofLp := by
      simpa using congrArg (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A.mulVec s.ofLp) (Matrix.mul_nonsing_inv M hMdet)
    simpa [Matrix.ofLp_toLpLin (p := (2 : ENNReal)) (q := (2 : ENNReal)), Matrix.mulVec_mulVec]
      using hmul
  have hpair : dotProduct s y = ⟪(M⁻¹).toEuclideanLin s, M.toEuclideanLin y⟫_ℝ := by
    -- Transport the textbook scalar pairing through symmetry of `M.toEuclideanLin`.
    calc
      dotProduct s y = ⟪s, y⟫_ℝ := by simp [PiLp.inner_apply, dotProduct, mul_comm]
      _ = ⟪M.toEuclideanLin ((M⁻¹).toEuclideanLin s), y⟫_ℝ := by rw [hinv_apply]
      _ = ⟪(M⁻¹).toEuclideanLin s, M.toEuclideanLin y⟫_ℝ := by
        simpa using hSymmLin ((M⁻¹).toEuclideanLin s) y
  simpa [hpair] using
    InnerProductSpace.real_inner_bounds_of_norm_sub_le ((M⁻¹).toEuclideanLin s) (M.toEuclideanLin y) β hres

/-- For symmetric nonsingular `M`, a nonzero `M⁻¹ s` and an inverse-secant residual
`‖M y - M⁻¹ s‖ ≤ β * ‖M⁻¹ s‖` with `β < 1` imply the curvature condition for `s, y`. -/
theorem curvature_of_inverse_secant_residual
    (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsSymm) (hMdet : IsUnit M.det)
    (β : ℝ) (hβ : β < 1)
    (s y : EuclideanSpace ℝ (Fin n))
    (hres : ‖M.toEuclideanLin y - (M⁻¹).toEuclideanLin s‖ ≤ β * ‖(M⁻¹).toEuclideanLin s‖)
    (hMs : (M⁻¹).toEuclideanLin s ≠ 0) :
    satisfiesCurvatureCondition s y := by
  have hbounds :=
    dotProduct_bounds_of_inverse_secant_residual M hM hMdet β s y hres
  have hnorm_pos : 0 < ‖(M⁻¹).toEuclideanLin s‖ := norm_pos_iff.mpr hMs
  have hcoef_pos : 0 < 1 - β := by
    linarith
  have hlower_pos : 0 < (1 - β) * ‖(M⁻¹).toEuclideanLin s‖ ^ 2 := by
    exact mul_pos hcoef_pos (pow_pos hnorm_pos 2)
  -- The lower curvature bound is strictly positive, so the curvature condition holds.
  exact satisfiesCurvatureCondition_iff_dotProduct_pos.mpr <|
    lt_of_lt_of_le hlower_pos hbounds.1

/-- For symmetric nonsingular `M`, a nonzero `M⁻¹ s` and an inverse-secant residual
`‖M y - M⁻¹ s‖ ≤ β * ‖M⁻¹ s‖` with `β < 1` imply strict positivity of `s ⬝ᵥ y`. -/
theorem dotProduct_pos_of_inverse_secant_residual
    (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsSymm) (hMdet : IsUnit M.det)
    (β : ℝ) (hβ : β < 1)
    (s y : EuclideanSpace ℝ (Fin n))
    (hres : ‖M.toEuclideanLin y - (M⁻¹).toEuclideanLin s‖ ≤ β * ‖(M⁻¹).toEuclideanLin s‖)
    (hMs : (M⁻¹).toEuclideanLin s ≠ 0) :
    0 < dotProduct s y := by
  exact satisfiesCurvatureCondition_iff_dotProduct_pos.mp <|
    curvature_of_inverse_secant_residual M hM hMdet β hβ s y hres hMs

/-- For symmetric nonsingular `M`, a nonzero `M⁻¹ s` and an inverse-secant residual
`‖M y - M⁻¹ s‖ ≤ β * ‖M⁻¹ s‖` with `β < 1` make the update denominator `y ⬝ᵥ s` nonzero. -/
theorem dotProduct_ne_zero_of_inverse_secant_residual
    (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsSymm) (hMdet : IsUnit M.det)
    (β : ℝ) (hβ : β < 1)
    (s y : EuclideanSpace ℝ (Fin n))
    (hres : ‖M.toEuclideanLin y - (M⁻¹).toEuclideanLin s‖ ≤ β * ‖(M⁻¹).toEuclideanLin s‖)
    (hMs : (M⁻¹).toEuclideanLin s ≠ 0) :
    dotProduct y s ≠ 0 := by
  exact ne_of_gt <| by
    simpa [dotProduct_comm] using
      dotProduct_pos_of_inverse_secant_residual M hM hMdet β hβ s y hres hMs

/-- For symmetric nonsingular `M` and `β ∈ [0, 1 / 3]`, the relative inverse-secant
residual bound for nonzero `u = M⁻¹ s` ensures that right multiplication by
`I - (y ⬝ᵥ s)⁻¹ uuᵀ` has Frobenius bound `√(1 - α * θ ^ 2) * ‖E‖`, with
`α = (1 - 2 * β) / (1 - β ^ 2)` and `θ = ‖E u‖ / (‖E‖ * ‖u‖)`. -/
theorem frobenius_norm_right_mul_self_of_inverse_secant_residual
    (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsSymm) (hMdet : IsUnit M.det)
    (β : ℝ) (hβ : β ∈ Set.Icc (0 : ℝ) (1 / 3))
    (s y : EuclideanSpace ℝ (Fin n))
    (hres : ‖M.toEuclideanLin y - (M⁻¹).toEuclideanLin s‖ ≤ β * ‖(M⁻¹).toEuclideanLin s‖)
    (hMs : (M⁻¹).toEuclideanLin s ≠ 0)
    (E : Matrix (Fin n) (Fin n) ℝ) :
    ‖E *
        (1 - (dotProduct y s)⁻¹ •
          Matrix.vecMulVec ((M⁻¹).toEuclideanLin s) ((M⁻¹).toEuclideanLin s))‖ ≤
      Real.sqrt
          (1 - ((1 - 2 * β) / (1 - β ^ 2)) *
            (‖E.toEuclideanLin ((M⁻¹).toEuclideanLin s)‖ / (‖E‖ * ‖(M⁻¹).toEuclideanLin s‖)) ^
              2) * ‖E‖ := by
  obtain ⟨hlower, hupper⟩ := dotProduct_bounds_of_inverse_secant_residual M hM hMdet β s y hres
  rw [dotProduct_comm s y] at hlower hupper
  exact Matrix.frobenius_norm_right_mul_rank_one_self_le E ((M⁻¹).toEuclideanLin s)
    β (dotProduct y s) hβ hMs hlower hupper

/-- Under the relative inverse-secant residual bound for symmetric nonsingular `M`,
`β ∈ [0, 1 / 3]`, and nonzero `u = M⁻¹ s`, replacing the right vector in the self
correction by `v = M y` adds `((1 - β)⁻¹ * ‖v - u‖ / ‖u‖) * ‖E‖` to its Frobenius bound. -/
theorem frobenius_norm_right_mul_mixed_of_inverse_secant_residual
    (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsSymm) (hMdet : IsUnit M.det)
    (β : ℝ) (hβ : β ∈ Set.Icc (0 : ℝ) (1 / 3))
    (s y : EuclideanSpace ℝ (Fin n))
    (hres : ‖M.toEuclideanLin y - (M⁻¹).toEuclideanLin s‖ ≤ β * ‖(M⁻¹).toEuclideanLin s‖)
    (hMs : (M⁻¹).toEuclideanLin s ≠ 0)
    (E : Matrix (Fin n) (Fin n) ℝ) :
    ‖E *
        (1 - (dotProduct y s)⁻¹ •
          Matrix.vecMulVec ((M⁻¹).toEuclideanLin s) (M.toEuclideanLin y))‖ ≤
      (Real.sqrt
            (1 - ((1 - 2 * β) / (1 - β ^ 2)) *
              (‖E.toEuclideanLin ((M⁻¹).toEuclideanLin s)‖ / (‖E‖ * ‖(M⁻¹).toEuclideanLin s‖)) ^
                2) +
          (1 - β)⁻¹ * ‖M.toEuclideanLin y - (M⁻¹).toEuclideanLin s‖ /
            ‖(M⁻¹).toEuclideanLin s‖) * ‖E‖ := by
  obtain ⟨hlower, hupper⟩ := dotProduct_bounds_of_inverse_secant_residual M hM hMdet β s y hres
  rw [dotProduct_comm s y] at hlower hupper
  exact Matrix.frobenius_norm_right_mul_rank_one_mixed_le E ((M⁻¹).toEuclideanLin s) (M.toEuclideanLin y)
    β (dotProduct y s) hβ hMs hlower hupper

end QuasiNewton
