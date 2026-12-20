/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.LeastSquares
public import ReasLib.Optimization.Algorithms.TrustRegion.ApproximateSolution
public import ReasLib.Optimization.Algorithms.TrustRegion.LeastSquares

/-!
# Trust-region Levenberg–Marquardt runs

Each active iteration approximately minimizes the linearized least-squares
model within a trial radius. The ratio of actual to predicted reduction
determines acceptance. Rejected trials shrink the radius and are retried at
the same iterate. An accepted boundary step with sufficiently high agreement
expands the radius up to a cap. The run laws imply feasibility and strictly
positive predicted reduction for the trial steps at active iterations.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 7.
-/

@[expose] public section

noncomputable section

namespace LevenbergMarquardt

variable {m n : ℕ}

/-- The stopping-test norm at `x` is the norm of the Gauss–Newton vector `J(x)ᵀ r(x)`
for the supplied matrix field `J` and residual map `r`. -/
def gradientNorm
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (J : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖leastSquaresGradientOfJacobian J r x‖

/-- A trust-region Levenberg–Marquardt run for the
nonlinear least-squares objective attached to `r` and matrix field `J` consists of an initial
point `x₀`, an outer radius bound `ΔBar`, an initial trust-region radius `Δ₀ ∈ (0, ΔBar)`,
parameters `ε ≥ 0`, `0 < η₁ ≤ η₂ < 1`, `0 < γ₁ < 1 < γ₂`, and an approximate-solution fraction
`β₂ ∈ (0, 1]`, together with a sequence of accepted iterates `x k`, outer trust-region radii
`Δ k`, inner retry radii `trialRadius k j`, trial steps `step k j`, and acceptance indices
`acceptIndex k`. At every active outer iteration with `ε < ‖J(x_k)ᵀ r(x_k)‖`, the inner
attempt `j = 0` starts with radius `Δ_k`, and each trial is measured against the least-squares
trust-region subproblem built from `J (x k)`, `r (x k)`, and `trialRadius k j`. The
Gauss–Newton gradient `J(x_k)ᵀ r(x_k)` and the trial radius are the subproblem coefficients, from which
feasibility and strict positivity of the predicted reduction are derived. Rejected trials satisfy `ρ_(k,j) < η₁` and
update the next retry radius by `γ₁ * trialRadius k j`, the accepted trial `j = acceptIndex k`
satisfies `η₁ ≤ ρ_(k,j)`, the next iterate is `x_(k + 1) = x_k + s_(k,j)`, and the next outer
radius is `min (γ₂ * trialRadius k j) ΔBar` exactly when
`η₂ ≤ ρ_(k,j)` with `‖s_(k,j)‖ = trialRadius k j`, otherwise `trialRadius k j`. -/
structure TrustRegionRun
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (J : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ) where
  ε : ℝ
  η1 : ℝ
  η2 : ℝ
  γ1 : ℝ
  γ2 : ℝ
  β₂ : ℝ
  x0 : EuclideanSpace ℝ (Fin n)
  ΔBar : ℝ
  Δ0 : ℝ
  x : ℕ → EuclideanSpace ℝ (Fin n)
  Δ : ℕ → ℝ
  acceptIndex : ℕ → ℕ
  trialRadius : ℕ → ℕ → ℝ
  step : ℕ → ℕ → EuclideanSpace ℝ (Fin n)
  epsilon_nonneg : 0 ≤ ε
  eta1_pos : 0 < η1
  eta1_le_eta2 : η1 ≤ η2
  eta2_lt_one : η2 < 1
  gamma1_mem : γ1 ∈ Set.Ioo (0 : ℝ) 1
  gamma2_gt_one : 1 < γ2
  beta2_mem : β₂ ∈ Set.Ioc (0 : ℝ) 1
  deltaBar_pos : 0 < ΔBar
  delta0_mem : Δ0 ∈ Set.Ioo (0 : ℝ) ΔBar
  x_zero : x 0 = x0
  delta_zero : Δ 0 = Δ0
  delta_mem (k : ℕ) : Δ k ∈ Set.Ioc (0 : ℝ) ΔBar
  trialRadius_initial (k : ℕ)
      (_ : ε < gradientNorm r J (x k)) :
      trialRadius k 0 = Δ k
  attempt_radius_mem (k j : ℕ)
      (_ : ε < gradientNorm r J (x k))
      (_ : j ≤ acceptIndex k) :
      trialRadius k j ∈ Set.Ioc (0 : ℝ) ΔBar
  attempt_isApproximateSolution (k j : ℕ)
      (hk : ε < gradientNorm r J (x k))
      (hj : j ≤ acceptIndex k) :
      (TrustRegionSubproblem.ofLeastSquares
          (J (x k)) (r (x k)) (trialRadius k j)
          (attempt_radius_mem k j hk hj).1).isApproximateSolution
        β₂ (step k j)
  rejected_ratio_lt_eta1 (k j : ℕ)
      (hk : ε < gradientNorm r J (x k))
      (hj : j < acceptIndex k) :
      (TrustRegionSubproblem.ofLeastSquares
          (J (x k)) (r (x k)) (trialRadius k j)
          (attempt_radius_mem k j hk (Nat.le_of_lt hj)).1).reductionRatio
          (x k) (nonlinearLeastSquaresObjective r) (step k j) <
        η1
  rejected_radius_update (k j : ℕ)
      (_ : ε < gradientNorm r J (x k))
      (_ : j < acceptIndex k) :
      trialRadius k (j + 1) = γ1 * trialRadius k j
  accepted_ratio_ge_eta1 (k : ℕ)
      (hk : ε < gradientNorm r J (x k)) :
      η1 ≤
        (TrustRegionSubproblem.ofLeastSquares
            (J (x k)) (r (x k)) (trialRadius k (acceptIndex k))
            (attempt_radius_mem k (acceptIndex k) hk (le_rfl)).1).reductionRatio
          (x k) (nonlinearLeastSquaresObjective r) (step k (acceptIndex k))
  iterate_update (k : ℕ)
      (_ : ε < gradientNorm r J (x k)) :
      x (k + 1) = x k + step k (acceptIndex k)
  radius_update (k : ℕ) (hk : ε < gradientNorm r J (x k)) :
      Δ (k + 1) =
        if
          η2 ≤
              (TrustRegionSubproblem.ofLeastSquares
                  (J (x k)) (r (x k)) (trialRadius k (acceptIndex k))
                  (attempt_radius_mem k (acceptIndex k) hk (le_rfl)).1).reductionRatio
                (x k) (nonlinearLeastSquaresObjective r) (step k (acceptIndex k)) ∧
            ‖step k (acceptIndex k)‖ = trialRadius k (acceptIndex k)
        then
          min (γ2 * trialRadius k (acceptIndex k)) ΔBar
        else
          trialRadius k (acceptIndex k)

namespace TrustRegionRun

/-- The sequence of accepted iterates recorded by the run. -/
def iterates
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {J : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ}
    (A : TrustRegionRun r J) : ℕ → EuclideanSpace ℝ (Fin n) :=
  A.x

/-- The algorithm has terminated at iteration `k` when the stopping test
`‖J(x_k)ᵀ r(x_k)‖ ≤ ε` holds. -/
def terminatedAt
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {J : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ}
    (A : TrustRegionRun r J) (k : ℕ) : Prop :=
  gradientNorm r J (A.x k) ≤ A.ε

/-- The outer iteration `k` is active exactly when the stopping test has not fired. -/
def activeAt
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {J : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ}
    (A : TrustRegionRun r J) (k : ℕ) : Prop :=
  A.ε < gradientNorm r J (A.x k)

/-- The least-squares subproblem for an active attempt, determined by `J (x k)`, `r (x k)`, and the
retry radius `trialRadius k j`. -/
def subproblem
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {J : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ}
    (A : TrustRegionRun r J) (k j : ℕ)
    (hk : A.activeAt k) (hj : j ≤ A.acceptIndex k) : TrustRegionSubproblem n :=
  TrustRegionSubproblem.ofLeastSquares
    (J (A.x k)) (r (A.x k)) (A.trialRadius k j) (A.attempt_radius_mem k j hk hj).1

/-- The subproblem for an active attempt has radius `trialRadius k j`. -/
theorem subproblem_radius
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {J : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ}
    (A : TrustRegionRun r J) (k j : ℕ)
    (hk : A.activeAt k) (hj : j ≤ A.acceptIndex k) :
    (A.subproblem k j hk hj).radius = A.trialRadius k j :=
  rfl

/-- The subproblem for an active attempt has gradient `J(x_k)ᵀ r(x_k)`. -/
theorem subproblem_gradient
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {J : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ}
    (A : TrustRegionRun r J) (k j : ℕ)
    (hk : A.activeAt k) (hj : j ≤ A.acceptIndex k) :
    (A.subproblem k j hk hj).gradient =
      trustRegionLevenbergMarquardtGradient (J (A.x k)) (r (A.x k)) :=
  rfl

/-- Expanding `terminatedAt` gives the stopping inequality `‖J_kᵀ r_k‖ ≤ ε`. -/
theorem terminatedAt_iff
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {J : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ}
    (A : TrustRegionRun r J) (k : ℕ) :
    A.terminatedAt k ↔
      gradientNorm r J (A.x k) ≤ A.ε :=
  Iff.rfl

/-- Expanding `activeAt` gives the active-iteration inequality `ε < ‖J_kᵀ r_k‖`. -/
theorem activeAt_iff
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {J : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ}
    (A : TrustRegionRun r J) (k : ℕ) :
    A.activeAt k ↔
      A.ε < gradientNorm r J (A.x k) :=
  Iff.rfl

/-- Every active inner attempt recorded by the algorithm satisfies the approximate-solution
predicate for its least-squares subproblem. -/
theorem step_isApproximateSolution_of_activeAt
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {J : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ}
    (A : TrustRegionRun r J) (k j : ℕ)
    (hk : A.activeAt k) (hj : j ≤ A.acceptIndex k) :
    (A.subproblem k j hk hj).isApproximateSolution A.β₂ (A.step k j) :=
  A.attempt_isApproximateSolution k j hk hj

/-- Each trial step through acceptance at an active iteration is feasible for its
least-squares trust-region subproblem. -/
theorem step_mem_feasibleSet_of_activeAt
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {J : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ}
    (A : TrustRegionRun r J) (k j : ℕ)
    (hk : A.activeAt k) (hj : j ≤ A.acceptIndex k) :
    A.step k j ∈ (A.subproblem k j hk hj).feasibleSet :=
  (TrustRegionSubproblem.isApproximateSolution_iff
      (A.subproblem k j hk hj) A.β₂ (A.step k j)).1
    (A.step_isApproximateSolution_of_activeAt k j hk hj) |>.1

/-- Each trial step through acceptance at an active iteration has norm at most its retry radius. -/
theorem step_norm_le_trialRadius_of_activeAt
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {J : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ}
    (A : TrustRegionRun r J) (k j : ℕ)
    (hk : A.activeAt k) (hj : j ≤ A.acceptIndex k) :
    ‖A.step k j‖ ≤ A.trialRadius k j := by
  have hfeasible := A.step_mem_feasibleSet_of_activeAt k j hk hj
  have hnorm :
      ‖A.step k j‖ ≤ (A.subproblem k j hk hj).radius :=
    (TrustRegionSubproblem.mem_feasibleSet_iff (A.subproblem k j hk hj) (A.step k j)).1 hfeasible
  simpa [A.subproblem_radius k j hk hj] using hnorm

/-- Each trial step through acceptance at an active iteration has strictly positive
predicted reduction because the Gauss–Newton gradient has positive norm. -/
theorem predictedReduction_pos_of_activeAt
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {J : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ}
    (A : TrustRegionRun r J) (k j : ℕ)
    (hk : A.activeAt k) (hj : j ≤ A.acceptIndex k) :
    0 < (A.subproblem k j hk hj).predictedReduction (A.step k j) := by
  have hsubgrad : 0 < ‖(A.subproblem k j hk hj).gradient‖ := by
    rw [A.subproblem_gradient k j hk hj]
    exact lt_of_le_of_lt A.epsilon_nonneg hk
  exact (A.subproblem k j hk hj).predictedReduction_pos_of_isApproximateSolution
    A.β₂ (A.step k j) A.beta2_mem hsubgrad
    (A.step_isApproximateSolution_of_activeAt k j hk hj)

end TrustRegionRun

end LevenbergMarquardt
