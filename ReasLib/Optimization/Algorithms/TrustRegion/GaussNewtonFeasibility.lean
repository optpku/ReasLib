/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.TrustRegion.LinearizedFeasibility
public import ReasLib.Optimization.Constraints.Violation
public import Mathlib.Order.Filter.Extr

/-!
# Gauss–Newton steps for linearized feasibility

The residual objective is the Euclidean norm of the coordinatewise negative
part of the affine constraint residual. A Gauss–Newton step minimizes this
objective and has least norm among its minimizers. Feasibility of the
positively scaled inequality-only trust region forces the unscaled residual
at this step to vanish. Given a step with zero residual, scaled feasibility
is equivalent to its scaled norm being within the trust-region radius.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 13.
-/

@[expose] public section

namespace ReasLib.Optimization.TrustRegion

open ReasLib.Optimization.Constraints

noncomputable section

variable {m n : ℕ}

/-- The Gauss–Newton residual objective is the Euclidean norm of the coordinatewise negative
part of the affine residual. -/
def gaussNewtonResidual
    (ck : EuclideanSpace ℝ (Fin m)) (Ak : Matrix (Fin n) (Fin m) ℝ)
    (d : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖coordinateNegPart (linearizedResidual ck Ak d)‖

/-- The Gauss–Newton residual at `d` equals `‖(ck + Akᵀ d)⁻‖₂`, with the negative part taken
coordinatewise. -/
theorem gaussNewtonResidual_eq
    (ck : EuclideanSpace ℝ (Fin m)) (Ak : Matrix (Fin n) (Fin m) ℝ)
    (d : EuclideanSpace ℝ (Fin n)) :
    gaussNewtonResidual ck Ak d =
      ‖coordinateNegPart (linearizedResidual ck Ak d)‖ :=
  rfl

/-- A Gauss–Newton step globally minimizes the Euclidean norm of the coordinatewise negative part
of `ck + Akᵀ d` and has minimum Euclidean norm among all global minimizers. -/
def IsGaussNewtonStep
    (ck : EuclideanSpace ℝ (Fin m)) (Ak : Matrix (Fin n) (Fin m) ℝ)
    (dGN : EuclideanSpace ℝ (Fin n)) : Prop :=
  IsMinOn (gaussNewtonResidual ck Ak) Set.univ dGN ∧
    ∀ d : EuclideanSpace ℝ (Fin n),
      IsMinOn (gaussNewtonResidual ck Ak) Set.univ d → ‖dGN‖ ≤ ‖d‖

/-- A Gauss–Newton step globally minimizes the residual objective. -/
theorem IsGaussNewtonStep.isMinOn
    {ck : EuclideanSpace ℝ (Fin m)} {Ak : Matrix (Fin n) (Fin m) ℝ}
    {dGN : EuclideanSpace ℝ (Fin n)} (h : IsGaussNewtonStep ck Ak dGN) :
    IsMinOn (gaussNewtonResidual ck Ak) Set.univ dGN :=
  h.1

/-- A Gauss–Newton step has norm at most that of any global minimizer of the residual objective. -/
theorem IsGaussNewtonStep.norm_le_of_isMinOn
    {ck : EuclideanSpace ℝ (Fin m)} {Ak : Matrix (Fin n) (Fin m) ℝ}
    {dGN : EuclideanSpace ℝ (Fin n)} (h : IsGaussNewtonStep ck Ak dGN)
    (d : EuclideanSpace ℝ (Fin n)) (hd : IsMinOn (gaussNewtonResidual ck Ak) Set.univ d) :
    ‖dGN‖ ≤ ‖d‖ :=
  h.2 d hd

/-- A Gauss–Newton step is a global objective minimizer with least norm among global
objective minimizers. -/
theorem isGaussNewtonStep_iff_isMinOn
    (ck : EuclideanSpace ℝ (Fin m)) (Ak : Matrix (Fin n) (Fin m) ℝ)
    (dGN : EuclideanSpace ℝ (Fin n)) :
    IsGaussNewtonStep ck Ak dGN ↔
      IsMinOn (gaussNewtonResidual ck Ak) Set.univ dGN ∧
        ∀ d : EuclideanSpace ℝ (Fin n),
          ∀ _ : IsMinOn (gaussNewtonResidual ck Ak) Set.univ d,
            ‖dGN‖ ≤ ‖d‖ := Iff.rfl

/-- A Gauss–Newton step has objective value at most that of every step and norm at most that
of every step with globally minimal objective value. -/
theorem isGaussNewtonStep_iff
    (ck : EuclideanSpace ℝ (Fin m)) (Ak : Matrix (Fin n) (Fin m) ℝ)
    (dGN : EuclideanSpace ℝ (Fin n)) :
    IsGaussNewtonStep ck Ak dGN ↔
      (∀ d : EuclideanSpace ℝ (Fin n),
        gaussNewtonResidual ck Ak dGN ≤
          gaussNewtonResidual ck Ak d) ∧
        ∀ d : EuclideanSpace ℝ (Fin n),
          (∀ d' : EuclideanSpace ℝ (Fin n),
            gaussNewtonResidual ck Ak d ≤
              gaussNewtonResidual ck Ak d') →
            ‖dGN‖ ≤ ‖d‖ := by
  simpa [isMinOn_univ_iff] using
    (isGaussNewtonStep_iff_isMinOn ck Ak dGN)

/-- The Gauss–Newton residual objective vanishes exactly when every affine residual coordinate
is nonnegative. -/
theorem gaussNewtonResidual_eq_zero_iff
    (ck : EuclideanSpace ℝ (Fin m)) (Ak : Matrix (Fin n) (Fin m) ℝ)
    (d : EuclideanSpace ℝ (Fin n)) :
    gaussNewtonResidual ck Ak d = 0 ↔
      ∀ i : Fin m, 0 ≤ linearizedResidual ck Ak d i := by
  rw [gaussNewtonResidual_eq, norm_eq_zero]
  constructor
  · intro h i
    have hi := congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v i) h
    change coordinateNegPart (linearizedResidual ck Ak d) i = 0 at hi
    rw [coordinateNegPart_apply] at hi
    exact negPart_eq_zero.mp hi
  · intro h
    ext i
    change coordinateNegPart (linearizedResidual ck Ak d) i = 0
    rw [coordinateNegPart_apply]
    exact negPart_eq_zero.mpr (h i)

/-- If the inequality-only Euclidean trust region is feasible at positive scale `θk`, then
a Gauss–Newton step satisfies the unscaled inequalities `0 ≤ ck + Akᵀ dGN`. -/
theorem gaussNewtonStep_feasible_of_scaledFeasible
    (ck : EuclideanSpace ℝ (Fin m)) (Ak : Matrix (Fin n) (Fin m) ℝ) (θk Δk : ℝ)
    (dGN : EuclideanSpace ℝ (Fin n))
    (hθk : 0 < θk)
    (hGN : IsGaussNewtonStep ck Ak dGN)
    (hFeasible : ∃ d : EuclideanSpace ℝ (Fin n), d ∈ scaledFeasibleSet l2Norm 0 Δk θk ck Ak) :
    ∀ i : Fin m, 0 ≤ linearizedResidual ck Ak dGN i := by
  rcases hFeasible with ⟨d, hdmem⟩
  rcases (mem_scaledFeasibleSet_l2_zero_iff ck Ak θk Δk d).1 hdmem with
    ⟨_, hlin⟩
  -- Rescale the feasible point into an unscaled competitor with zero residual objective.
  have hcompetitorZero :
      gaussNewtonResidual ck Ak (θk⁻¹ • d) = 0 := by
    rw [gaussNewtonResidual_eq_zero_iff]
    intro i
    have hcoord :
        linearizedResidual ck Ak (θk⁻¹ • d) i =
          θk⁻¹ * linearizedResidual (θk • ck) Ak d i := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v i)
        (linearizedResidual_inv_smul ck Ak θk d hθk.ne')
    rw [hcoord]
    exact mul_nonneg (inv_nonneg.mpr hθk.le) (hlin i)
  -- Compare the Gauss-Newton minimizer against that zero-objective competitor.
  have hminGN :
      gaussNewtonResidual ck Ak dGN ≤
        gaussNewtonResidual ck Ak (θk⁻¹ • d) := by
    exact (isMinOn_univ_iff.mp hGN.isMinOn) (θk⁻¹ • d)
  have hobjectiveNonneg : 0 ≤ gaussNewtonResidual ck Ak dGN := by
    rw [gaussNewtonResidual_eq]
    exact norm_nonneg _
  have hobjectiveZero : gaussNewtonResidual ck Ak dGN = 0 := by
    rw [hcompetitorZero] at hminGN
    exact le_antisymm hminGN hobjectiveNonneg
  exact (gaussNewtonResidual_eq_zero_iff ck Ak dGN).mp hobjectiveZero

/-- Given a Gauss–Newton step satisfying the unscaled inequalities and a positive scale `θk`,
the scaled inequality-only Euclidean trust region is nonempty exactly when `θk * ‖dGN‖ ≤ Δk`. -/
theorem scaledFeasible_iff_gaussNewtonStep_norm
    (ck : EuclideanSpace ℝ (Fin m)) (Ak : Matrix (Fin n) (Fin m) ℝ) (θk Δk : ℝ)
    (dGN : EuclideanSpace ℝ (Fin n))
    (hθk : 0 < θk)
    (hGN : IsGaussNewtonStep ck Ak dGN)
    (hdGN_feasible : ∀ i : Fin m, 0 ≤ linearizedResidual ck Ak dGN i) :
    (∃ d : EuclideanSpace ℝ (Fin n), d ∈ scaledFeasibleSet l2Norm 0 Δk θk ck Ak) ↔
      θk * ‖dGN‖ ≤ Δk := by
  constructor
  · rintro ⟨d, hdmem⟩
    rcases (mem_scaledFeasibleSet_l2_zero_iff ck Ak θk Δk d).1 hdmem with
      ⟨hdNorm, hlin⟩
    -- Rescale the feasible point to get a zero-objective minimizer of the unscaled problem.
    have hcompetitorZero :
        gaussNewtonResidual ck Ak (θk⁻¹ • d) = 0 := by
      rw [gaussNewtonResidual_eq_zero_iff]
      intro i
      have hcoord :
          linearizedResidual ck Ak (θk⁻¹ • d) i =
            θk⁻¹ * linearizedResidual (θk • ck) Ak d i := by
        simpa using congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v i)
          (linearizedResidual_inv_smul ck Ak θk d hθk.ne')
      rw [hcoord]
      exact mul_nonneg (inv_nonneg.mpr hθk.le) (hlin i)
    have hcompetitorMin :
        IsMinOn (gaussNewtonResidual ck Ak) Set.univ (θk⁻¹ • d) := by
      rw [isMinOn_univ_iff]
      intro d'
      rw [hcompetitorZero]
      rw [gaussNewtonResidual_eq]
      exact norm_nonneg _
    have hnormMin :
        ‖dGN‖ ≤ ‖(θk⁻¹) • d‖ :=
      hGN.norm_le_of_isMinOn (θk⁻¹ • d) hcompetitorMin
    have hscaledNorm :
        ‖(θk⁻¹) • d‖ = θk⁻¹ * ‖d‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hθk.le)]
    have hmulNorm :
        θk * ‖dGN‖ ≤ ‖d‖ := by
      rw [hscaledNorm] at hnormMin
      have hmul := mul_le_mul_of_nonneg_left hnormMin hθk.le
      rwa [← mul_assoc, mul_inv_cancel₀ hθk.ne', one_mul] at hmul
    exact le_trans hmulNorm hdNorm
  · intro hbound
    refine ⟨θk • dGN, ?_⟩
    rw [mem_scaledFeasibleSet_l2_zero_iff]
    refine ⟨?_, ?_⟩
    · -- The trust-region inequality is exactly the stated scalar bound after norm scaling.
      simpa [norm_smul, Real.norm_of_nonneg hθk.le] using hbound
    · intro i
      -- The scaled residual stays nonnegative because both `θk` and the unscaled residual are.
      have hcoord :
          linearizedResidual (θk • ck) Ak (θk • dGN) i =
            θk * linearizedResidual ck Ak dGN i := by
        simpa using congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v i)
          (linearizedResidual_smul ck Ak θk dGN)
      rw [hcoord]
      exact mul_nonneg hθk.le (hdGN_feasible i)

end
end ReasLib.Optimization.TrustRegion

end
