/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.Gradient.Hessian.Matrix
public import ReasLib.Optimization.Algorithms.Newton.LocalConvergence

/-!
# Local quadratic convergence of Euclidean Newton iteration

For a critical point `xStar` with Hessian matrix bounded below by `μ I` and
an `M`-Lipschitz Hessian, a Newton orbit starting within distance
`2 μ / (3 M)` stays in that closed ball and has a nonsingular Hessian at
every iterate. At distance `r` from `xStar`, the next error is at most
`M r² / (2 (μ - M r))`.

## References

* Yurii Nesterov, *Lectures on Convex Optimization*, 2nd ed. (2018), Chapter 5
-/

public section

open scoped Gradient

namespace Newton

/-- Let `f` be twice continuously differentiable on real Euclidean space with an
`M`-Lipschitz Hessian, where `M > 0`. Suppose `xStar` is critical, `μ > 0`, and the Hessian
matrix at `xStar` minus `μ` times the identity is positive semidefinite. The Newton orbit
started in the closed ball of radius `2 μ / (3 M)` about `xStar` stays in that ball, has a
nonsingular Hessian at every iterate, and satisfies the quadratic one-step error estimate. -/
theorem localOrbit_mem_ball_and_quadratic_error_bound_of_posSemidef
    {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (xStar x0 : EuclideanSpace ℝ (Fin n))
    {μ : ℝ} {M : NNRealˣ} (hf : f ∈ Set.ofPred (HasLipschitzContinuousHessian M))
    (hcrit : ∇ f xStar = 0) (hμ : 0 < μ)
    (hessian_lower : (ConvexAnalysis.hessian f xStar - μ • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef)
    (hx0 : ‖x0 - xStar‖ ≤ localRadius μ M) :
    let traj := localOrbit hμ hf hcrit
      (by simpa only [hessian_def] using
        ConvexAnalysis.isPositive_hessian_sub_smul_one_of_posSemidef hessian_lower) hx0
    (∀ k, ‖traj k - xStar‖ ≤ localRadius μ M) ∧
      (∀ k, (_root_.hessian f (traj k)).det ≠ 0) ∧
      ∀ k, ‖traj (k + 1) - xStar‖ ≤
        ((M : ℝ) * ‖traj k - xStar‖ ^ (2 : ℕ)) /
          (2 * (μ - (M : ℝ) * ‖traj k - xStar‖)) := by
  have hHstar :
      (fderiv ℝ (∇ f) xStar -
        μ • (1 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))).IsPositive := by
    simpa only [hessian_def] using
      ConvexAnalysis.isPositive_hessian_sub_smul_one_of_posSemidef hessian_lower
  simpa only [hessian_def] using
    localOrbit_mem_ball_and_quadratic_error_bound hμ hf hcrit hHstar hx0

end Newton
