module

public import ReasLib.Analysis.Calculus.Gradient.Hessian.Matrix
public import ReasLib.Optimization.Algorithms.Newton.LocalConvergence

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
