/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Matrix.Norm
public import ReasLib.Analysis.Normed.VectorNorm
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Lower bounds for the action of an invertible matrix

A matrix bound consistent with a vector norm gives a lower bound on the norm of
`A *ᵥ x` for an invertible real square matrix `A`. The estimate divides the norm of
`x` by the matrix bound on `A⁻¹`. A separate version applies when the matrix bound
is itself a matrix norm.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 1.
-/

public section

namespace Matrix

/-- For a nonsingular real square matrix `A`, a vector norm `v`, and a matrix bound `N`
consistent with `v`, the quotient `v x / N A⁻¹` is a lower bound for `v (A *ᵥ x)`.
If `N A⁻¹ = 0`, this lower bound is zero by total division. -/
theorem div_inv_bound_le_mulVec
    {n : ℕ} (v : (Fin n → ℝ) → ℝ) (N : Matrix (Fin n) (Fin n) ℝ → ℝ)
    (hv : IsVectorNorm v) (hCons : MatrixNormConsistent v v N)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsUnit A) (x : Fin n → ℝ) :
    v x / N A⁻¹ ≤ v (A *ᵥ x) := by
  have hInvMul : A⁻¹ * A = 1 := nonsing_inv_mul A ((isUnit_iff_isUnit_det A).mp hA)
  have hAx : v x ≤ N A⁻¹ * v (A *ᵥ x) := by
    simpa only [mulVec_mulVec, hInvMul, one_mulVec] using hCons.mulVec_le A⁻¹ (A *ᵥ x)
  by_cases hpos : 0 < N A⁻¹
  · exact (div_le_iff₀ hpos).2 <| by
      simpa only [mul_comm] using hAx
  · have hdiv : v x / N A⁻¹ ≤ 0 :=
      div_nonpos_of_nonneg_of_nonpos (hv.nonneg _) (not_lt.1 hpos)
    exact hdiv.trans (hv.nonneg _)

/-- For a nonsingular real square matrix `A`, a vector norm `v`, and a matrix norm `N`
consistent with `v`, the quotient `v x / N A⁻¹` is a lower bound for `v (A *ᵥ x)`. -/
theorem div_inv_norm_le_mulVec
    {n : ℕ} (v : (Fin n → ℝ) → ℝ) (N : Matrix (Fin n) (Fin n) ℝ → ℝ)
    (hv : IsVectorNorm v) (_hNorm : IsMatrixNorm N) (hCons : MatrixNormConsistent v v N)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsUnit A) (x : Fin n → ℝ) :
    v x / N A⁻¹ ≤ v (A *ᵥ x) :=
  div_inv_bound_le_mulVec v N hv hCons A hA x

end Matrix
