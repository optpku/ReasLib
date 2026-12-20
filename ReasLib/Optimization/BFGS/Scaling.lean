/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.BFGS.Trajectory
public import ReasLib.Optimization.LineSearch.Scaling
public import ReasLib.Optimization.QuasiNewton

/-!
# Dilation of exact-line-search BFGS trajectories

For a nonzero scalar `c`, dilating the iterates by `c` transports a BFGS
trajectory for `F` to one for the objective `x ↦ c^2 * F (c⁻¹ • x)`.
The exact line-search step sizes and Hessian approximations are shared by the
two runs.

## References

* Benqi Liu, Chenyi Li, and Zaiwen Wen,
  *The Minimum Q-Order of BFGS with Exact Line Search Is One* (2026).
-/

public section

universe u

namespace BFGS.IsTrajectory

/-- A nonzero scalar dilation transports an exact-line-search BFGS trajectory while
retaining its Hessian matrices and selected step sizes. -/
theorem scale {ι : Type u} [Fintype ι] [DecidableEq ι]
    {F : EuclideanSpace ℝ ι → ℝ} {B₀ : Matrix ι ι ℝ}
    {x : ℕ → EuclideanSpace ℝ ι} {B : ℕ → Matrix ι ι ℝ} {α : ℕ → ℝ}
    (hRun : IsTrajectory F B₀ x B α) {c : ℝ} (hc : c ≠ 0) :
    IsTrajectory (Scale.objective c F) B₀ (fun k ↦ c • x k) B α := by
  -- Expose the six trajectory laws once, preserving the initial matrix and positivity verbatim.
  rw [isTrajectory_iff] at hRun ⊢
  rcases hRun with ⟨hInitial, hDifferentiable, hPosDef, hExact, hStep, hUpdate⟩
  refine ⟨hInitial, Scale.objective_differentiable c hDifferentiable, hPosDef, ?_, ?_, ?_⟩
  · intro k
    -- The scaled gradient and search direction each contribute the same factor `c`.
    simpa only [Scale.gradient_objective_of_completeSpace hc hDifferentiable,
      inv_smul_smul₀ hc,
      searchDirection_smul] using (hExact k).quadraticScale hc
  · intro k
    -- Scalar multiplication transports the original iterate recurrence term by term.
    rw [Scale.gradient_objective_of_completeSpace hc hDifferentiable, inv_smul_smul₀ hc,
      searchDirection_smul]
    simpa only [smul_add, smul_smul, mul_comm] using
      congrArg (fun z ↦ c • z) (hStep k)
  · intro k
    -- Both secant vectors are scalar multiples, so update homogeneity restores `B (k + 1)`.
    rw [Scale.gradient_objective_of_completeSpace hc hDifferentiable,
      inv_smul_smul₀ hc, Scale.gradient_objective_of_completeSpace hc hDifferentiable,
      inv_smul_smul₀ hc]
    simp only [← smul_sub, update_smul hc]
    exact hUpdate k

end BFGS.IsTrajectory
