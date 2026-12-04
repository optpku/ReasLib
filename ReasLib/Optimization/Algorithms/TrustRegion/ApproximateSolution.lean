/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

module

public import ReasLib.Optimization.Algorithms.TrustRegion.CauchyPoint
import Mathlib.Tactic.NormNum

/-!
# Approximate solutions of trust-region subproblems

A feasible step qualifies by attaining a quadratic model value at most
that of the Cauchy point or by achieving a prescribed fraction of the
Cauchy decrease. For a fraction in `(0, 1]`, either condition gives a
lower bound on predicted reduction in terms of the gradient norm, the
radius, and the Hessian operator norm.

When the Hessian operator norm vanishes, the bound uses the full radius.
A nonzero gradient then gives strictly positive predicted reduction, as
it does in the case of a nonzero Hessian operator norm.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 6.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.L2Operator

variable {n : ℕ}

namespace TrustRegionSubproblem

/-- A step satisfies the Cauchy model upper bound if its quadratic-model value is at most
the value at the Cauchy point. Equivalently, its predicted reduction is at least the
predicted reduction at the Cauchy point. -/
def hasCauchyModelUpperBound
    (P : TrustRegionSubproblem n) (step : EuclideanSpace ℝ (Fin n)) : Prop :=
  P.quadraticModel step ≤ P.quadraticModel P.cauchyPoint

/-- A step achieves a fraction `β₂` of the Cauchy decrease if its predicted reduction
is at least `β₂` times the predicted reduction at the Cauchy point. -/
def hasFractionCauchyDecrease
    (P : TrustRegionSubproblem n) (β₂ : ℝ) (step : EuclideanSpace ℝ (Fin n)) : Prop :=
  β₂ * P.predictedReduction P.cauchyPoint ≤ P.predictedReduction step

/-- An approximate trust-region solution is a feasible step that either has quadratic-model
value at most the Cauchy point's value or achieves a fraction `β₂` of the Cauchy decrease. -/
def isApproximateSolution
    (P : TrustRegionSubproblem n) (β₂ : ℝ) (step : EuclideanSpace ℝ (Fin n)) : Prop :=
  step ∈ P.feasibleSet ∧
    (P.hasCauchyModelUpperBound step ∨ P.hasFractionCauchyDecrease β₂ step)

/-- A step is an approximate trust-region solution if and only if it is feasible and
satisfies either the Cauchy model upper bound or the fractional Cauchy decrease condition. -/
theorem isApproximateSolution_iff
    (P : TrustRegionSubproblem n) (β₂ : ℝ) (step : EuclideanSpace ℝ (Fin n)) :
    P.isApproximateSolution β₂ step ↔
      step ∈ P.feasibleSet ∧
        (P.hasCauchyModelUpperBound step ∨ P.hasFractionCauchyDecrease β₂ step) :=
  Iff.rfl

/-- A step with quadratic-model value at most the Cauchy point's value has predicted
reduction at least as large as that at the Cauchy point. -/
theorem predictedReduction_cauchyPoint_le_of_hasCauchyModelUpperBound
    (P : TrustRegionSubproblem n) (step : EuclideanSpace ℝ (Fin n))
    (hstep : P.hasCauchyModelUpperBound step) :
    P.predictedReduction P.cauchyPoint ≤ P.predictedReduction step := by
  simpa only [TrustRegionSubproblem.predictedReduction_eq] using
    sub_le_sub_left hstep (P.quadraticModel 0)

/-- For `β₂ ∈ (0, 1]`, a step achieving a fraction `β₂` of the Cauchy decrease has predicted
reduction at least half the product of `β₂`, the gradient norm, and the minimum of the
radius and the gradient norm divided by the Hessian operator norm. The bound is zero when
the Hessian operator norm vanishes, by total division in Lean. -/
theorem predictedReductionLowerBound_of_hasFractionCauchyDecrease
    (P : TrustRegionSubproblem n) (β₂ : ℝ) (step : EuclideanSpace ℝ (Fin n))
    (hβ₂ : β₂ ∈ Set.Ioc (0 : ℝ) 1)
    (hstep : P.hasFractionCauchyDecrease β₂ step) :
    (1 / 2 : ℝ) * β₂ * ‖P.gradient‖ * min P.radius (‖P.gradient‖ / P.hessianOperatorNorm) ≤
      P.predictedReduction step := by
  have hscaled :
      (if hB : P.hessianOperatorNorm = 0 then
          (1 / 2 : ℝ) * β₂ * ‖P.gradient‖ * P.radius
        else
          (1 / 2 : ℝ) * β₂ * ‖P.gradient‖ *
            min P.radius (‖P.gradient‖ / P.hessianOperatorNorm)) ≤
        P.predictedReduction step :=
    le_trans (P.cauchyPointPredictedReductionLowerBoundScaled β₂ hβ₂.1.le) hstep
  by_cases hB : P.hessianOperatorNorm = 0
  · have hnonneg :
        0 ≤ (1 / 2 : ℝ) * β₂ * ‖P.gradient‖ * P.radius :=
      mul_nonneg
        (mul_nonneg (mul_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ)) hβ₂.1.le) (norm_nonneg _))
        P.radius_pos.le
    have hmin :
        min P.radius (‖P.gradient‖ / P.hessianOperatorNorm) = 0 := by
      rw [hB, div_zero]
      exact min_eq_right P.radius_pos.le
    calc
      (1 / 2 : ℝ) * β₂ * ‖P.gradient‖ * min P.radius (‖P.gradient‖ / P.hessianOperatorNorm)
          = 0 := by rw [hmin]; simp
      _ ≤ (1 / 2 : ℝ) * β₂ * ‖P.gradient‖ * P.radius := hnonneg
      _ ≤ P.predictedReduction step := by simpa [hB] using hscaled
  · simpa [hB] using hscaled

/-- If `β₂ ∈ (0, 1]` and a step achieves a fraction `β₂` of the Cauchy decrease, then
there is a factor `β ∈ (0, 1]` such that the predicted reduction `q(0) - q(step)` is
at least `β` times the gradient norm times the minimum of the trust-region radius and
the gradient norm divided by the Hessian operator norm. -/
theorem exists_predictedReductionFactor_of_hasFractionCauchyDecrease
    (P : TrustRegionSubproblem n) (β₂ : ℝ) (step : EuclideanSpace ℝ (Fin n))
    (hβ₂ : β₂ ∈ Set.Ioc (0 : ℝ) 1)
    (hstep : P.hasFractionCauchyDecrease β₂ step) :
    ∃ β ∈ Set.Ioc (0 : ℝ) 1,
      β * ‖P.gradient‖ * min P.radius (‖P.gradient‖ / P.hessianOperatorNorm) ≤
        P.predictedReduction step := by
  refine ⟨(1 / 2 : ℝ) * β₂, ⟨?_, ?_⟩, ?_⟩
  · exact mul_pos (by norm_num) hβ₂.1
  · calc
      (1 / 2 : ℝ) * β₂ ≤ (1 / 2 : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hβ₂.2 (by norm_num)
      _ ≤ 1 := by norm_num
  · exact P.predictedReductionLowerBound_of_hasFractionCauchyDecrease β₂ step hβ₂ hstep

/-- For `β₂ ∈ (0, 1]`, an approximate trust-region solution has predicted reduction
`q(0) - q(step)` at least half the product of `β₂`, the gradient norm, and the minimum
of the radius and the gradient norm divided by the Hessian operator norm. When the
Hessian operator norm vanishes, the bound uses the full radius. -/
theorem predictedReductionLowerBound_ofApproximateSolution
    (P : TrustRegionSubproblem n) (β₂ : ℝ) (step : EuclideanSpace ℝ (Fin n))
    (hβ₂ : β₂ ∈ Set.Ioc (0 : ℝ) 1)
    (hstep : P.isApproximateSolution β₂ step) :
    P.predictedReduction step ≥
      if _ : P.hessianOperatorNorm = 0 then
        (1 / 2 : ℝ) * β₂ * ‖P.gradient‖ * P.radius
      else
        (1 / 2 : ℝ) * β₂ * ‖P.gradient‖ *
          min P.radius (‖P.gradient‖ / P.hessianOperatorNorm) := by
  have hcauchy_lower_nonneg :
      0 ≤
        if hB : P.hessianOperatorNorm = 0 then
          (1 / 2 : ℝ) * ‖P.gradient‖ * P.radius
        else
          (1 / 2 : ℝ) * ‖P.gradient‖ *
            min P.radius (‖P.gradient‖ / P.hessianOperatorNorm) := by
    by_cases hB : P.hessianOperatorNorm = 0
    · simpa [hB] using
        mul_nonneg (mul_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ)) (norm_nonneg _))
          P.radius_pos.le
    · have hnormB_nonneg : 0 ≤ P.hessianOperatorNorm := by
        simp [TrustRegionSubproblem.hessianOperatorNorm_eq]
      have hquot_nonneg : 0 ≤ ‖P.gradient‖ / P.hessianOperatorNorm :=
        div_nonneg (norm_nonneg _) hnormB_nonneg
      have hmin_nonneg :
          0 ≤ min P.radius (‖P.gradient‖ / P.hessianOperatorNorm) :=
        le_min P.radius_pos.le hquot_nonneg
      simpa [hB] using
        mul_nonneg (mul_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ)) (norm_nonneg _))
          hmin_nonneg
  have hcauchy_nonneg : 0 ≤ P.predictedReduction P.cauchyPoint :=
    le_trans hcauchy_lower_nonneg P.cauchyPointPredictedReductionLowerBound
  have hβ₂_mul_cauchy_le :
      β₂ * P.predictedReduction P.cauchyPoint ≤ P.predictedReduction P.cauchyPoint := by
    simpa using mul_le_mul_of_nonneg_right hβ₂.2 hcauchy_nonneg
  rcases hstep with ⟨_, hstep | hstep⟩
  · exact le_trans
      (P.cauchyPointPredictedReductionLowerBoundScaled β₂ hβ₂.1.le)
      (le_trans hβ₂_mul_cauchy_le <|
        P.predictedReduction_cauchyPoint_le_of_hasCauchyModelUpperBound step hstep)
  · exact le_trans
      (P.cauchyPointPredictedReductionLowerBoundScaled β₂ hβ₂.1.le) hstep

/-- For `β₂ ∈ (0, 1]` and a positive gradient norm, an approximate trust-region step
has strictly positive predicted reduction. -/
theorem predictedReduction_pos_of_isApproximateSolution
    (P : TrustRegionSubproblem n) (β₂ : ℝ) (step : EuclideanSpace ℝ (Fin n))
    (hβ₂ : β₂ ∈ Set.Ioc (0 : ℝ) 1)
    (hgrad : 0 < ‖P.gradient‖)
    (hstep : P.isApproximateSolution β₂ step) :
    0 < P.predictedReduction step := by
  have hbound := P.predictedReductionLowerBound_ofApproximateSolution β₂ step hβ₂ hstep
  have hlower_pos :
      0 <
        if hB : P.hessianOperatorNorm = 0 then
          (1 / 2 : ℝ) * β₂ * ‖P.gradient‖ * P.radius
        else
          (1 / 2 : ℝ) * β₂ * ‖P.gradient‖ *
            min P.radius (‖P.gradient‖ / P.hessianOperatorNorm) := by
    by_cases hB : P.hessianOperatorNorm = 0
    · simpa [hB] using
        mul_pos
          (mul_pos (mul_pos (by norm_num : 0 < (1 / 2 : ℝ)) hβ₂.1) hgrad)
          P.radius_pos
    · have hnormB_nonneg : 0 ≤ P.hessianOperatorNorm := by
        simp [TrustRegionSubproblem.hessianOperatorNorm_eq]
      have hnormB_pos : 0 < P.hessianOperatorNorm :=
        lt_of_le_of_ne hnormB_nonneg (Ne.symm hB)
      have hquot_pos : 0 < ‖P.gradient‖ / P.hessianOperatorNorm :=
        div_pos hgrad hnormB_pos
      have hmin_pos : 0 < min P.radius (‖P.gradient‖ / P.hessianOperatorNorm) :=
        lt_min P.radius_pos hquot_pos
      simpa [hB] using
        mul_pos
          (mul_pos (mul_pos (by norm_num : 0 < (1 / 2 : ℝ)) hβ₂.1) hgrad)
          hmin_pos
  exact lt_of_lt_of_le hlower_pos hbound

/-- For `β₂ ∈ (0, 1]`, a feasible step satisfying either Cauchy acceptance condition has
predicted reduction at least half the product of `β₂`, the gradient norm, and the minimum
of the radius and the gradient norm divided by the Hessian operator norm. When the
Hessian operator norm vanishes, the bound uses the full radius. -/
theorem predictedReductionLowerBound_of_feasible_and_branch
    (P : TrustRegionSubproblem n) (β₂ : ℝ) (step : EuclideanSpace ℝ (Fin n))
    (hβ₂ : β₂ ∈ Set.Ioc (0 : ℝ) 1)
    (hstep_feasible : step ∈ P.feasibleSet)
    (hstep_branch :
      P.hasCauchyModelUpperBound step ∨ P.hasFractionCauchyDecrease β₂ step) :
    P.predictedReduction step ≥
      if _ : P.hessianOperatorNorm = 0 then
        (1 / 2 : ℝ) * β₂ * ‖P.gradient‖ * P.radius
      else
        (1 / 2 : ℝ) * β₂ * ‖P.gradient‖ *
          min P.radius (‖P.gradient‖ / P.hessianOperatorNorm) :=
  P.predictedReductionLowerBound_ofApproximateSolution β₂ step hβ₂
    ⟨hstep_feasible, hstep_branch⟩

end TrustRegionSubproblem
