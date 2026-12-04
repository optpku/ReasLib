/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Optimization.NonnegativeOrthant.CriticalPoint
public import ReasLib.Analysis.InnerProductSpace.OrthantProjection
public import ReasLib.Optimization.Algorithms.GradientDescent.Projected

/-!
# Projected-gradient stationarity on the nonnegative orthant

A critical point on the orthant is fixed by every projected-gradient step with
positive step size. Coordinatewise, a positive coordinate has zero gradient,
and a zero coordinate with nonnegative gradient is projected back to zero.
The fixed-point equation also holds at feasible local minimizers under the
first-order hypotheses.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems* (2002), Chapter 9.
-/

public section

noncomputable section

namespace NonnegativeOrthant

variable {n : ℕ}
variable {J : EuclideanSpace ℝ (Fin n) → ℝ}
variable {fStar : EuclideanSpace ℝ (Fin n)}

/-- Each coordinate of an orthant critical point is fixed by the positive-step
gradient update followed by clipping at zero. -/
private lemma criticalCoordinateMaxSubEqSelf
    (hcrit : IsCriticalPoint J fStar)
    (τ : ℝ)
    (hτ : 0 < τ)
    (i : Fin n) :
    max (fStar i - τ * gradient J fStar i) 0 = fStar i := by
  -- Split on whether the `i`-th gradient coordinate vanishes.
  by_cases hgrad0 : gradient J fStar i = 0
  · -- When the gradient coordinate is zero, the clipping formula reduces to feasibility.
    simpa [hgrad0] using (max_eq_left (hcrit.feasible i) : max (fStar i) 0 = fStar i)
  · -- Otherwise gradient nonnegativity upgrades to strict positivity, forcing `fStar i = 0`.
    have hgrad_pos : 0 < gradient J fStar i := by
      exact lt_of_le_of_ne (hcrit.gradientNonneg i) (by simpa [eq_comm] using hgrad0)
    have hfzero : fStar i = 0 := hcrit.eq_zero_of_gradient_pos hgrad_pos
    have hsub_nonpos : fStar i - τ * gradient J fStar i ≤ 0 := by
      rw [hfzero]
      exact sub_nonpos.mpr (mul_nonneg hτ.le hgrad_pos.le)
    simpa [hfzero] using
      (max_eq_right hsub_nonpos : max (fStar i - τ * gradient J fStar i) 0 = 0)

namespace IsCriticalPoint

/-- A critical point for the nonnegative-orthant problem is fixed by every
positive-step projected-gradient update built from `projector n`. -/
theorem update_eq_self
    (hcrit : IsCriticalPoint J fStar)
    (τ : ℝ)
    (hτ : 0 < τ) :
    GradientProjection.update (projector n) J τ fStar = fStar := by
  -- Express the update as projection after subtracting the scaled gradient.
  rw [GradientProjection.update_eq_projector_sub_smul_gradient]
  -- Compare the two vectors coordinatewise through the orthant max formula.
  ext i
  rw [projector_apply_eq_max, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  exact criticalCoordinateMaxSubEqSelf hcrit τ hτ i

/-- An orthant critical point equals the projection of itself minus any positive
step size times its gradient. -/
theorem eq_projector_step
    (hcrit : IsCriticalPoint J fStar)
    (τ : ℝ)
    (hτ : 0 < τ) :
    fStar = projector n (fStar - τ • gradient J fStar) := by
  simpa [GradientProjection.update_eq_projector_sub_smul_gradient] using
    (hcrit.update_eq_self τ hτ).symm

end IsCriticalPoint

/-- A feasible local minimizer `fStar` of a continuously differentiable objective `J`
on the nonnegative orthant satisfies
`fStar = projector n (fStar - τ • gradient J fStar)` for every `τ > 0`. -/
theorem eq_projector_step_of_isLocalMinOn
    (hJ : ContDiff ℝ 1 J)
    (hfStar : fStar ∈ dual_problem_feasible_set n)
    (hmin : IsLocalMinOn J (dual_problem_feasible_set n) fStar)
    (τ : ℝ)
    (hτ : 0 < τ) :
    fStar = projector n (fStar - τ • gradient J fStar) :=
  (isCriticalPoint_of_isLocalMinOn hJ hfStar hmin).eq_projector_step τ hτ

end NonnegativeOrthant
