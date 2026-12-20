/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Entropy
public import ReasLib.Analysis.Matrix.OperatorNorm
import ReasLib.Optimization.Duality.PrimalDualGap
public import ReasLib.Analysis.Convex.StandardSimplex

/-!
# Entropy smoothing bounds for simplex matrix games

An intermediate smoothed primal value splits the primal-dual gap into a smoothing
error and a residual gap. Under the stated entropy budget and residual bound
`r`, the gap belongs to `[0, 4 ‖A‖ / √(N (N + 1)) + r]`, where the norm is
the Euclidean operator norm of the game matrix. The spectral version expresses
the norm as the square root of the supremum of the spectrum of `Aᵀ * A`.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*
  (2004), Chapter 6.
-/

public section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace SimplexMatrixGame

variable {m n : ℕ+} (A : Matrix (Fin (m : ℕ)) (Fin (n : ℕ)) ℝ)
variable (f fμ₂ : standardSimplex ℝ (Fin (n : ℕ)) → ℝ) (φ : standardSimplex ℝ (Fin (m : ℕ)) → ℝ)
variable (N : ℕ) (xHat : standardSimplex ℝ (Fin (n : ℕ))) (uHat : standardSimplex ℝ (Fin (m : ℕ))) {μ₂ r : ℝ}

/-- The simplex matrix-game primal-dual gap at `(xHat, uHat)` lies in
`[0, 4 ‖A‖ / √(N (N + 1)) + r]` if `fμ₂ xHat` lies between `φ uHat` and `f xHat`,
the residual smoothed gap is at most `r`, and the normalized entropy budget covers
`f xHat - fμ₂ xHat` and equals the displayed operator-norm quotient. -/
theorem gap_mem_Icc_of_entropy_norm_bound
    (happrox :
      f xHat - μ₂ * sSup (Set.range (normalizedEntropyProxFunction m)) ≤ fμ₂ xHat)
    (hφ_le : φ uHat ≤ fμ₂ xHat)
    (hsmoothed_gap : fμ₂ xHat - φ uHat ≤ r)
    (hfμ₂_le : fμ₂ xHat ≤ f xHat)
    (hscale :
      μ₂ * sSup (Set.range (normalizedEntropyProxFunction m)) =
        (4 * ‖A‖) / Real.sqrt ((N : ℝ) * ((N : ℝ) + 1)))
    :
    f xHat - φ uHat ∈ Set.Icc 0
      (((4 * ‖A‖) / Real.sqrt ((N : ℝ) * ((N : ℝ) + 1))) + r) := by
  simpa only [hscale] using
    (ReasLib.Optimization.Duality.gap_mem_Icc_of_smoothed_lower_approximation
      (μ₂ := μ₂) (D₂ := sSup (Set.range (normalizedEntropyProxFunction m)))
      happrox hφ_le hsmoothed_gap hfμ₂_le)

/-- The simplex matrix-game primal-dual gap at `(xHat, uHat)` lies between zero and
`4 * sqrt (sSup (spectrum ℝ (Aᵀ * A))) / sqrt (N (N + 1)) + r` if `fμ₂ xHat` lies
between `φ uHat` and `f xHat`, the residual smoothed gap is at most `r`, and the
normalized entropy budget covers `f xHat - fμ₂ xHat` and equals
`4 ‖A‖ / √(N (N + 1))`. -/
theorem gap_mem_Icc_of_entropy_spectral_bound
    (happrox :
      f xHat - μ₂ * sSup (Set.range (normalizedEntropyProxFunction m)) ≤ fμ₂ xHat)
    (hφ_le : φ uHat ≤ fμ₂ xHat)
    (hsmoothed_gap : fμ₂ xHat - φ uHat ≤ r)
    (hfμ₂_le : fμ₂ xHat ≤ f xHat)
    (hscale :
      μ₂ * sSup (Set.range (normalizedEntropyProxFunction m)) =
        (4 * ‖A‖) / Real.sqrt ((N : ℝ) * ((N : ℝ) + 1)))
    :
    f xHat - φ uHat ∈ Set.Icc 0
      ((4 * Real.sqrt (sSup (spectrum ℝ (Aᵀ * A)))) /
        Real.sqrt ((N : ℝ) * ((N : ℝ) + 1)) + r) := by
  simpa only [Matrix.l2_opNorm_eq_sqrt_sSup_spectrum_transpose_mul_self A] using
    gap_mem_Icc_of_entropy_norm_bound
      A f fμ₂ φ N xHat uHat happrox hφ_le hsmoothed_gap hfμ₂_le hscale

/-- If `φ uHat ≤ fμ₂ xHat ≤ f xHat`, the residual smoothed gap is at most `r`, and
the normalized entropy budget covers `f xHat - fμ₂ xHat` and equals
`4 ‖A‖ / √(N (N + 1))`, then the simplex matrix-game primal-dual gap is nonnegative
and bounded above by the Gram-spectrum estimate plus `r`. -/
theorem gap_nonneg_le_of_entropy_spectral_bound
    (happrox :
      f xHat - μ₂ * sSup (Set.range (normalizedEntropyProxFunction m)) ≤ fμ₂ xHat)
    (hφ_le : φ uHat ≤ fμ₂ xHat)
    (hsmoothed_gap : fμ₂ xHat - φ uHat ≤ r)
    (hfμ₂_le : fμ₂ xHat ≤ f xHat)
    (hscale :
      μ₂ * sSup (Set.range (normalizedEntropyProxFunction m)) =
        (4 * ‖A‖) / Real.sqrt ((N : ℝ) * ((N : ℝ) + 1)))
    :
    0 ≤ f xHat - φ uHat ∧
      f xHat - φ uHat ≤
        (4 * Real.sqrt (sSup (spectrum ℝ (Aᵀ * A)))) /
          Real.sqrt ((N : ℝ) * ((N : ℝ) + 1)) + r := by
  exact Set.mem_Icc.mp
    (gap_mem_Icc_of_entropy_spectral_bound
      A f fμ₂ φ N xHat uHat happrox hφ_le hsmoothed_gap hfμ₂_le hscale)

end SimplexMatrixGame
