/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import ReasLib.Optimization.LeastSquares.NormalEquation
import ReasLib.Optimization.Algorithms.TrustRegion.LeastSquares
import ReasLib.Optimization.Algorithms.TrustRegion.Optimality

/-!
# Levenberg–Marquardt steps and the least-squares trust region

A feasible step globally minimizes half the squared linearized residual norm
on a ball of positive radius exactly when it has a nonnegative multiplier
satisfying the shifted normal equation and complementary slackness. A solution
of the normal equation with positive damping minimizes the model on the ball
whose radius is the norm of that step.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 7.
-/

public section

open Matrix

variable {m n : ℕ}

/-- A scalar `μ` is a Levenberg–Marquardt trust-region multiplier for the step `sk` with
Jacobian `J`, residual `r`, and radius `Δ` if it is nonnegative, satisfies stationarity
through the regularized normal equation, is complementary to the radius slack, and the
step is feasible. -/
structure IsLevenbergMarquardtTrustRegionMultiplier
    (J : Matrix (Fin m) (Fin n) ℝ) (r : EuclideanSpace ℝ (Fin m))
    (Δ : ℝ) (sk : EuclideanSpace ℝ (Fin n)) (μ : ℝ) : Prop where
  nonneg : 0 ≤ μ
  stationarity : solvesLevenbergMarquardtNormalEquation J (Jᵀ.mulVec r) μ sk
  complementarySlackness : μ * (Δ - ‖sk‖) = 0
  feasible : ‖sk‖ ≤ Δ

/-- Construct a Levenberg–Marquardt trust-region multiplier certificate from
nonnegativity, normal-equation stationarity, complementary slackness, and step feasibility. -/
def IsLevenbergMarquardtTrustRegionMultiplier.ofClauses
    {J : Matrix (Fin m) (Fin n) ℝ} {r : EuclideanSpace ℝ (Fin m)}
    {Δ : ℝ} {sk : EuclideanSpace ℝ (Fin n)} {μ : ℝ}
    (hnonneg : 0 ≤ μ)
    (hstationarity : solvesLevenbergMarquardtNormalEquation J (Jᵀ.mulVec r) μ sk)
    (hcomplementary : μ * (Δ - ‖sk‖) = 0) (hfeasible : ‖sk‖ ≤ Δ) :
    IsLevenbergMarquardtTrustRegionMultiplier J r Δ sk μ where
  nonneg := hnonneg
  stationarity := hstationarity
  complementarySlackness := hcomplementary
  feasible := hfeasible

/-- The Levenberg–Marquardt trust-region multiplier predicate is equivalent to the
conjunction of nonnegativity, stationarity, complementary slackness, and step feasibility. -/
theorem isLevenbergMarquardtTrustRegionMultiplier_iff
    (J : Matrix (Fin m) (Fin n) ℝ) (r : EuclideanSpace ℝ (Fin m))
    (Δ : ℝ) (sk : EuclideanSpace ℝ (Fin n)) (μ : ℝ) :
    IsLevenbergMarquardtTrustRegionMultiplier J r Δ sk μ ↔
      0 ≤ μ ∧
        solvesLevenbergMarquardtNormalEquation J (Jᵀ.mulVec r) μ sk ∧
        μ * (Δ - ‖sk‖) = 0 ∧
        ‖sk‖ ≤ Δ := by
  constructor
  · intro hμ
    exact ⟨hμ.nonneg, hμ.stationarity, hμ.complementarySlackness, hμ.feasible⟩
  · rintro ⟨hnonneg, hstationarity, hcomplementary, hfeasible⟩
    exact IsLevenbergMarquardtTrustRegionMultiplier.ofClauses
      hnonneg hstationarity hcomplementary hfeasible

namespace LevenbergMarquardt

/-- The shifted least-squares Hessian `Jᵀ J + μ I` is positive semidefinite for `μ ≥ 0`. -/
private theorem shiftedHessian_ofLeastSquares_posSemidef
    (J : Matrix (Fin m) (Fin n) ℝ) (r : EuclideanSpace ℝ (Fin m)) (Δ : ℝ) (hΔ : 0 < Δ)
    {μ : ℝ} (hμ : 0 ≤ μ) :
    ((TrustRegionSubproblem.ofLeastSquares J r Δ hΔ).shiftedHessian μ).PosSemidef := by
  -- Combine the Gram-matrix positivity with the positive semidefiniteness of `μ I`.
  have hgram : (Jᵀ * J : Matrix (Fin n) (Fin n) ℝ).PosSemidef := by
    simpa using Matrix.posSemidef_conjTranspose_mul_self J
  have hone : (1 : Matrix (Fin n) (Fin n) ℝ).PosSemidef := Matrix.PosSemidef.one
  have hidentity : (μ • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef :=
    hone.smul hμ
  simpa [TrustRegionSubproblem.shiftedHessian, TrustRegionSubproblem.ofLeastSquares]
    using hgram.add hidentity

/-- Existence of a Levenberg–Marquardt multiplier is equivalent to existence of a scalar
satisfying the quadratic trust-region optimality conditions for the least-squares model,
including positive semidefiniteness of the shifted Hessian. -/
private theorem exists_multiplier_iff_quadratic
    (J : Matrix (Fin m) (Fin n) ℝ) (r : EuclideanSpace ℝ (Fin m)) (Δ : ℝ) (hΔ : 0 < Δ) (sk : EuclideanSpace ℝ (Fin n)) :
    (∃ μ : ℝ, IsLevenbergMarquardtTrustRegionMultiplier J r Δ sk μ) ↔
      ∃ μ : ℝ,
        0 ≤ μ ∧
        ((TrustRegionSubproblem.ofLeastSquares J r Δ hΔ).shiftedHessian μ).mulVec sk.ofLp =
          -(TrustRegionSubproblem.ofLeastSquares J r Δ hΔ).gradient.ofLp ∧
        ‖sk‖ ≤ (TrustRegionSubproblem.ofLeastSquares J r Δ hΔ).radius ∧
        μ * ((TrustRegionSubproblem.ofLeastSquares J r Δ hΔ).radius - ‖sk‖) = 0 ∧
        ((TrustRegionSubproblem.ofLeastSquares J r Δ hΔ).shiftedHessian μ).PosSemidef := by
  constructor
  · rintro ⟨μ, hμ⟩
    obtain ⟨hμ_nonneg, hnormal, hcomplementary, hfeasible⟩ :=
      (isLevenbergMarquardtTrustRegionMultiplier_iff J r Δ sk μ).mp hμ
    have hstationarity :
        ((TrustRegionSubproblem.ofLeastSquares J r Δ hΔ).shiftedHessian μ).mulVec sk.ofLp =
          -(TrustRegionSubproblem.ofLeastSquares J r Δ hΔ).gradient.ofLp := by
      rw [TrustRegionSubproblem.gradient_ofLeastSquares_ofLp]
      exact (solvesLevenbergMarquardtNormalEquation_iff J (Jᵀ.mulVec r.ofLp) μ sk.ofLp).mp
        hnormal
    have hfeasible' : ‖sk‖ ≤ (TrustRegionSubproblem.ofLeastSquares J r Δ hΔ).radius := by
      simpa [TrustRegionSubproblem.ofLeastSquares] using hfeasible
    have hcomplementary' :
        μ * ((TrustRegionSubproblem.ofLeastSquares J r Δ hΔ).radius - ‖sk‖) = 0 := by
      simpa [TrustRegionSubproblem.ofLeastSquares] using hcomplementary
    have hpsd :
        ((TrustRegionSubproblem.ofLeastSquares J r Δ hΔ).shiftedHessian μ).PosSemidef :=
      shiftedHessian_ofLeastSquares_posSemidef J r Δ hΔ hμ_nonneg
    exact ⟨μ, hμ_nonneg, hstationarity, hfeasible', hcomplementary', hpsd⟩
  · rintro ⟨μ, hμ_nonneg, hstationarity, hfeasible, hcomplementary, _hpsd⟩
    have hstationarity' :
        solvesLevenbergMarquardtNormalEquation J (Jᵀ.mulVec r.ofLp) μ sk.ofLp := by
      rw [TrustRegionSubproblem.gradient_ofLeastSquares_ofLp] at hstationarity
      exact (solvesLevenbergMarquardtNormalEquation_iff J (Jᵀ.mulVec r.ofLp) μ sk.ofLp).mpr
        hstationarity
    have hfeasible' : ‖sk‖ ≤ Δ := by
      simpa [TrustRegionSubproblem.ofLeastSquares] using hfeasible
    have hcomplementary' : μ * (Δ - ‖sk‖) = 0 := by
      simpa [TrustRegionSubproblem.ofLeastSquares] using hcomplementary
    exact ⟨μ, (isLevenbergMarquardtTrustRegionMultiplier_iff J r Δ sk μ).mpr
      ⟨hμ_nonneg, hstationarity', hcomplementary', hfeasible'⟩⟩

/-- On the closed ball of positive radius `Δ` centered at zero, a step `sk` is feasible
and globally minimizes half the squared norm of `J s + r` if and only if it admits a
nonnegative Levenberg–Marquardt multiplier satisfying shifted normal-equation stationarity,
complementary slackness, and norm feasibility. -/
theorem isMinOn_ball_iff_exists_multiplier
    (J : Matrix (Fin m) (Fin n) ℝ) (r : EuclideanSpace ℝ (Fin m)) (Δ : ℝ) (hΔ : 0 < Δ) (sk : EuclideanSpace ℝ (Fin n)) :
    (sk ∈ Metric.closedBall 0 Δ ∧
        IsMinOn
          (fun s : EuclideanSpace ℝ (Fin n) ↦ ((1 : ℝ) / 2) * ‖Matrix.toEuclideanLin J s + r‖ ^ (2 : ℕ))
          (Metric.closedBall 0 Δ) sk) ↔
      ∃ μ : ℝ, IsLevenbergMarquardtTrustRegionMultiplier J r Δ sk μ := by
  calc
    (sk ∈ Metric.closedBall 0 Δ ∧
        IsMinOn
          (fun s : EuclideanSpace ℝ (Fin n) ↦ ((1 : ℝ) / 2) * ‖Matrix.toEuclideanLin J s + r‖ ^ (2 : ℕ))
          (Metric.closedBall 0 Δ) sk) ↔
        (TrustRegionSubproblem.ofLeastSquares J r Δ hΔ).IsSolution sk := by
          simpa using
            (TrustRegionSubproblem.isSolution_ofLeastSquares_iff J r Δ hΔ sk).symm
    _ ↔ ∃ μ : ℝ,
        0 ≤ μ ∧
        ((TrustRegionSubproblem.ofLeastSquares J r Δ hΔ).shiftedHessian μ).mulVec sk.ofLp =
          -(TrustRegionSubproblem.ofLeastSquares J r Δ hΔ).gradient.ofLp ∧
        ‖sk‖ ≤ (TrustRegionSubproblem.ofLeastSquares J r Δ hΔ).radius ∧
        μ * ((TrustRegionSubproblem.ofLeastSquares J r Δ hΔ).radius - ‖sk‖) = 0 ∧
        ((TrustRegionSubproblem.ofLeastSquares J r Δ hΔ).shiftedHessian μ).PosSemidef := by
          rw [TrustRegionSubproblem.isSolution_iff_exists_multiplier]
    _ ↔ ∃ μ : ℝ, IsLevenbergMarquardtTrustRegionMultiplier J r Δ sk μ := by
          simpa using (exists_multiplier_iff_quadratic J r Δ hΔ sk).symm

/-- If `sk` solves the regularized normal equation with positive damping `μ`, then `μ`
is a Levenberg–Marquardt trust-region multiplier for `sk` at radius `‖sk‖`. -/
theorem multiplier_self_of_normalEquation
    (J : Matrix (Fin m) (Fin n) ℝ) (r : EuclideanSpace ℝ (Fin m)) (μ : ℝ)
    (sk : EuclideanSpace ℝ (Fin n)) (hμ : 0 < μ)
    (hsk : (Jᵀ * J + μ • (1 : Matrix (Fin n) (Fin n) ℝ)).mulVec sk.ofLp =
      -(Jᵀ.mulVec r.ofLp)) :
    IsLevenbergMarquardtTrustRegionMultiplier J r ‖sk‖ sk μ :=
  IsLevenbergMarquardtTrustRegionMultiplier.ofClauses (le_of_lt hμ)
    ((solvesLevenbergMarquardtNormalEquation_residual_iff J r.ofLp μ sk.ofLp).mpr hsk)
    (by simp) le_rfl

/-- Every real-valued function on Euclidean space attains a minimum on a radius-zero
closed ball at its center. -/
private lemma isMinOn_closedBall_zeroRadius
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    IsMinOn f (Metric.closedBall x 0) x := by
  simp [Metric.closedBall_zero, isMinOn_iff]

/-- If `sk` solves `(Jᵀ J + μ I) sk = -Jᵀ r` with positive damping `μ`, then it globally
minimizes half the squared Euclidean residual norm `‖J s + r‖²` on the closed ball
centered at zero of radius `‖sk‖`. -/
theorem isMinOn_ball_of_normalEquation
    (J : Matrix (Fin m) (Fin n) ℝ) (r : EuclideanSpace ℝ (Fin m)) (μ : ℝ)
    (sk : EuclideanSpace ℝ (Fin n)) (hμ : 0 < μ)
    (hsk : (Jᵀ * J + μ • (1 : Matrix (Fin n) (Fin n) ℝ)).mulVec sk.ofLp =
      -(Jᵀ.mulVec r.ofLp)) :
    IsMinOn
      (fun s : EuclideanSpace ℝ (Fin n) ↦
        ((1 : ℝ) / 2) * ‖Matrix.toEuclideanLin J s + r‖ ^ (2 : ℕ))
      (Metric.closedBall 0 ‖sk‖) sk := by
  by_cases hzero : ‖sk‖ = 0
  · -- At radius zero the feasible set consists only of the zero step.
    have hsk_zero : sk = 0 := norm_eq_zero.mp hzero
    simpa only [hsk_zero, norm_zero] using
      isMinOn_closedBall_zeroRadius
        (f := fun s : EuclideanSpace ℝ (Fin n) ↦
          ((1 : ℝ) / 2) * ‖Matrix.toEuclideanLin J s + r‖ ^ (2 : ℕ))
        (x := (0 : EuclideanSpace ℝ (Fin n)))
  · have hΔ : 0 < ‖sk‖ := lt_of_le_of_ne (norm_nonneg sk) (Ne.symm hzero)
    exact ((isMinOn_ball_iff_exists_multiplier J r ‖sk‖ hΔ sk).mpr
      ⟨μ, multiplier_self_of_normalEquation J r μ sk hμ hsk⟩).2

end LevenbergMarquardt

end
