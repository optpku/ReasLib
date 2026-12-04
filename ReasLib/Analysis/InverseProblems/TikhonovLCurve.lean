/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.InverseProblems.LCurve
public import ReasLib.Optimization.Applications.Tikhonov

/-!
# The Tikhonov L-curve

For finite-dimensional Tikhonov regularization, the L-curve pairs the logarithm
of the squared discrepancy with the logarithm of the squared reconstruction
norm. `Tikhonov.IsLCurveParameter` expresses the corner criterion as
maximization of signed curvature over the positive regularization parameters.

The curvature identity specializes the general energy formula to these
coordinates, assuming positive, twice continuously differentiable energies,
a positive solution-energy derivative, and the stipulated relations between the
residual and solution derivatives.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems* (2002), Chapter 7.
-/

@[expose] public section

noncomputable section

namespace Tikhonov

universe u v

variable {m : Type u} {n : Type v}
variable [Fintype m] [DecidableEq m]
variable [Fintype n] [DecidableEq n]

/-- The squared residual energy `R(α) = ‖r_α‖^2` for the Tikhonov L-curve. -/
def lCurveResidualSq (K : Matrix m n ℝ) (d : EuclideanSpace ℝ m) : ℝ → ℝ :=
  fun α ↦ discrepancy K d α ^ 2

/-- The Tikhonov residual energy at `α` is the squared discrepancy. -/
theorem lCurveResidualSq_eq_discrepancy_sq
    (K : Matrix m n ℝ) (d : EuclideanSpace ℝ m) (α : ℝ) :
    lCurveResidualSq K d α = discrepancy K d α ^ 2 := by
  simp [lCurveResidualSq]

/-- The logarithmic residual coordinate `X(α) = log R(α)` for the Tikhonov L-curve. -/
def lCurveLogResidualSq (K : Matrix m n ℝ) (d : EuclideanSpace ℝ m) : ℝ → ℝ :=
  LCurve.logEnergy (lCurveResidualSq K d)

/-- The logarithmic residual coordinate at `α` is the real logarithm of the residual energy. -/
theorem lCurveLogResidualSq_eq
    (K : Matrix m n ℝ) (d : EuclideanSpace ℝ m) (α : ℝ) :
    lCurveLogResidualSq K d α = Real.log (lCurveResidualSq K d α) := by
  -- Unfold the owner wrapper once to expose the logarithmic residual coordinate.
  simpa [lCurveLogResidualSq] using LCurve.logEnergy_apply (lCurveResidualSq K d) α

/-- The logarithmic residual coordinate at `α` is the real logarithm of the squared discrepancy. -/
theorem lCurveLogResidualSq_eq_log_discrepancy_sq
    (K : Matrix m n ℝ) (d : EuclideanSpace ℝ m) (α : ℝ) :
    lCurveLogResidualSq K d α = Real.log (discrepancy K d α ^ 2) := by
  -- First rewrite to the residual-energy wrapper, then expose its defining square.
  rw [lCurveLogResidualSq_eq, lCurveResidualSq_eq_discrepancy_sq]

/-- The squared solution energy `S(α) = ‖f_α‖^2` for the Tikhonov L-curve. -/
def lCurveSolutionSq (K : Matrix m n ℝ) (d : EuclideanSpace ℝ m) : ℝ → ℝ :=
  fun α ↦ ‖reconstruction K α d‖ ^ 2

/-- The Tikhonov solution energy at `α` is the squared norm of the reconstruction. -/
theorem lCurveSolutionSq_eq (K : Matrix m n ℝ) (d : EuclideanSpace ℝ m)
    (α : ℝ) :
    lCurveSolutionSq K d α = ‖reconstruction K α d‖ ^ 2 := by
  simp [lCurveSolutionSq]

/-- The logarithmic solution coordinate `Y(α) = log S(α)` for the Tikhonov L-curve. -/
def lCurveLogSolutionSq (K : Matrix m n ℝ) (d : EuclideanSpace ℝ m) : ℝ → ℝ :=
  LCurve.logEnergy (lCurveSolutionSq K d)

/-- The logarithmic solution coordinate at `α` is the real logarithm of the solution energy. -/
theorem lCurveLogSolutionSq_eq
    (K : Matrix m n ℝ) (d : EuclideanSpace ℝ m) (α : ℝ) :
    lCurveLogSolutionSq K d α = Real.log (lCurveSolutionSq K d α) := by
  -- Unfold the owner wrapper once to expose the logarithmic solution coordinate.
  simpa [lCurveLogSolutionSq] using LCurve.logEnergy_apply (lCurveSolutionSq K d) α

/-- The logarithmic solution coordinate at `α` is the real logarithm of the squared
reconstruction norm. -/
theorem lCurveLogSolutionSq_eq_log_reconstruction_norm_sq
    (K : Matrix m n ℝ) (d : EuclideanSpace ℝ m) (α : ℝ) :
    lCurveLogSolutionSq K d α = Real.log (‖reconstruction K α d‖ ^ 2) := by
  -- First rewrite to the solution-energy wrapper, then expose its defining norm square.
  rw [lCurveLogSolutionSq_eq, lCurveSolutionSq_eq]

/-- The signed curvature `κ(α)` of the logarithmic residual and solution coordinates
of the Tikhonov L-curve. -/
def lCurveCurvature (K : Matrix m n ℝ) (d : EuclideanSpace ℝ m) : ℝ → ℝ :=
  LCurve.curvatureOfLogs (lCurveLogResidualSq K d) (lCurveLogSolutionSq K d)

/-- The Tikhonov L-curve curvature at `α` is the signed curvature of its two logarithmic coordinates. -/
theorem lCurveCurvature_eq (K : Matrix m n ℝ) (d : EuclideanSpace ℝ m)
    (α : ℝ) :
    lCurveCurvature K d α =
      LCurve.curvatureOfLogs (lCurveLogResidualSq K d) (lCurveLogSolutionSq K d) α := by
  simp [lCurveCurvature]

/-- The Tikhonov L-curve criterion at `α` compares its curvature to the curvature at every
positive parameter. -/
def IsLCurveParameter (K : Matrix m n ℝ) (d : EuclideanSpace ℝ m) (α : ℝ) :
    Prop :=
  LCurve.IsCornerParameter (lCurveCurvature K d) α

/-- A Tikhonov parameter `α` satisfies the L-curve criterion exactly when the signed curvature
of its logarithmic residual and solution coordinates at `α` is at least its value at every
positive parameter. -/
theorem IsLCurveParameter_iff (K : Matrix m n ℝ) (d : EuclideanSpace ℝ m)
    (α : ℝ) :
    IsLCurveParameter K d α ↔
      IsMaxOn (lCurveCurvature K d) (Set.Ioi (0 : ℝ)) α := by
  simpa [IsLCurveParameter] using LCurve.IsCornerParameter_iff (lCurveCurvature K d) α

/-- If the Tikhonov energies are positive and twice continuously differentiable at `α`,
with positive solution-energy derivative and residual-energy derivatives satisfying
`R' = -α S'` and `R'' = -(S' + α S'')`, the signed L-curve curvature equals the energy formula. -/
theorem lCurveCurvature_eq_curvatureFromEnergies_of_solutionDeriv_pos
    (K : Matrix m n ℝ) (d : EuclideanSpace ℝ m) (α : ℝ)
    (hR_smooth : ContDiffAt ℝ 2 (lCurveResidualSq K d) α)
    (hS_smooth : ContDiffAt ℝ 2 (lCurveSolutionSq K d) α)
    (hR_pos : 0 < lCurveResidualSq K d α)
    (hS_pos : 0 < lCurveSolutionSq K d α)
    (hS'_pos : 0 < deriv (lCurveSolutionSq K d) α)
    (hR' :
      deriv (lCurveResidualSq K d) α = -α * deriv (lCurveSolutionSq K d) α)
    (hR'' :
      iteratedDeriv 2 (lCurveResidualSq K d) α =
        -(deriv (lCurveSolutionSq K d) α +
          α * iteratedDeriv 2 (lCurveSolutionSq K d) α)) :
    lCurveCurvature K d α =
      LCurve.curvatureFromEnergies
        (lCurveResidualSq K d) (lCurveSolutionSq K d) α := by
  simpa only [lCurveCurvature_eq, lCurveLogResidualSq, lCurveLogSolutionSq] using
    LCurve.curvatureOfLogs_eq_curvatureFromEnergies_of_solutionDeriv_pos
      (lCurveResidualSq K d) (lCurveSolutionSq K d) α
      hR_smooth hS_smooth hR_pos hS_pos hS'_pos hR' hR''

end Tikhonov
